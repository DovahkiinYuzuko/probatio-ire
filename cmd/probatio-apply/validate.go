package main

import (
	"fmt"
	"math"
	"probatio-ire/runtime/rt"
	"regexp"
	"strconv"
	"strings"
	"sync"
)

const maxRegexCacheEntries = 512

var (
	regexCacheMu sync.RWMutex
	regexCache   = make(map[string]*regexp.Regexp)
)

func compileCachedRegexp(pattern string) (*regexp.Regexp, error) {
	regexCacheMu.RLock()
	re, ok := regexCache[pattern]
	regexCacheMu.RUnlock()
	if ok {
		return re, nil
	}
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil, err
	}
	regexCacheMu.Lock()
	if existing, exists := regexCache[pattern]; exists {
		regexCacheMu.Unlock()
		return existing, nil
	}
	if len(regexCache) >= maxRegexCacheEntries {
		clear(regexCache)
	}
	regexCache[pattern] = re
	regexCacheMu.Unlock()
	return re, nil
}

func validateSchema(root pathGetter, rule schemaRule) error {
	var errs []string
	for _, f := range rule.Fields {
		node, exists := root.GetPath(f.Path)
		if !exists {
			if !f.Optional {
				errs = append(errs, f.Path+": missing required field")
			}
			continue
		}
		if node.Kind == rt.JSONNull {
			if !f.Optional {
				errs = append(errs, f.Path+": null is not allowed for non-optional field")
			}
			continue
		}
		if msg := validateFieldNode(node, f); msg != "" {
			errs = append(errs, msg)
		}
	}
	if len(errs) > 0 {
		return fmt.Errorf("%s", strings.Join(errs, "; "))
	}
	return nil
}

func validateFieldNode(node *rt.JsonNode, f fieldRule) string {
	switch f.Base {
	case "string":
		if node.Kind != rt.JSONString {
			return f.Path + ": expected string"
		}
		v := node.Str
		if f.IsUnion {
			found := false
			for _, lit := range f.StringLiterals {
				if v == lit {
					found = true
					break
				}
			}
			if !found {
				return fmt.Sprintf("%s: %q is not an allowed union member", f.Path, v)
			}
		}
		for _, c := range f.Constraints {
			if msg := checkStringConstraint(f.Path, v, c); msg != "" {
				return msg
			}
		}
	case "int":
		if node.Kind != rt.JSONNumber {
			return f.Path + ": expected integer"
		}
		iv, err := strconv.ParseInt(string(node.Raw), 10, 64)
		if err != nil {
			return f.Path + ": invalid int64 " + string(node.Raw)
		}
		if f.IsUnion {
			found := false
			for _, lit := range f.IntLiterals {
				if iv == lit {
					found = true
					break
				}
			}
			if !found {
				return fmt.Sprintf("%s: %d is not an allowed union member", f.Path, iv)
			}
		}
		for _, c := range f.Constraints {
			if c.Kind == "range" {
				if c.MinInt == nil || c.MaxInt == nil {
					return f.Path + ": incomplete int range rule"
				}
				if iv < *c.MinInt || iv > *c.MaxInt {
					return fmt.Sprintf("%s: value %d outside %d..%d", f.Path, iv, *c.MinInt, *c.MaxInt)
				}
			} else {
				return fmt.Sprintf("%s: unsupported int constraint %q", f.Path, c.Kind)
			}
		}
	case "float64":
		if node.Kind != rt.JSONNumber {
			return f.Path + ": expected number"
		}
		fv, err := strconv.ParseFloat(string(node.Raw), 64)
		if err != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
			return f.Path + ": invalid float64 " + string(node.Raw)
		}
		if f.IsUnion {
			found := false
			for _, lit := range f.FloatLiterals {
				if fv == lit {
					found = true
					break
				}
			}
			if !found {
				return fmt.Sprintf("%s: %g is not an allowed union member", f.Path, fv)
			}
		}
		for _, c := range f.Constraints {
			if c.Kind == "range" {
				if c.MinFlt == nil || c.MaxFlt == nil {
					return f.Path + ": incomplete float range rule"
				}
				if math.IsNaN(fv) || fv < *c.MinFlt || fv > *c.MaxFlt {
					return fmt.Sprintf("%s: value %g outside %g..%g", f.Path, fv, *c.MinFlt, *c.MaxFlt)
				}
			} else {
				return fmt.Sprintf("%s: unsupported float64 constraint %q", f.Path, c.Kind)
			}
		}
	case "bool":
		if node.Kind != rt.JSONBool {
			return f.Path + ": expected bool"
		}
		if f.IsUnion {
			found := false
			for _, lit := range f.BoolLiterals {
				if node.Bool == lit {
					found = true
					break
				}
			}
			if !found {
				return fmt.Sprintf("%s: %v is not an allowed union member", f.Path, node.Bool)
			}
		}
	default:
		return fmt.Sprintf("%s: unsupported base type %q", f.Path, f.Base)
	}
	return ""
}

func checkStringConstraint(path, v string, c constraintRule) string {
	switch c.Kind {
	case "nonempty":
		if v == "" {
			return path + ": must not be empty"
		}
	case "len":
		if c.MinInt == nil || c.MaxInt == nil {
			return path + ": incomplete len rule"
		}
		n := rt.RuneLen(v)
		if n < *c.MinInt || n > *c.MaxInt {
			return fmt.Sprintf("%s: length %d outside %d..%d", path, n, *c.MinInt, *c.MaxInt)
		}
	case "min_len":
		if c.MinInt == nil {
			return path + ": incomplete min_len rule"
		}
		n := rt.RuneLen(v)
		if n < *c.MinInt {
			return fmt.Sprintf("%s: length %d below min_len %d", path, n, *c.MinInt)
		}
	case "max_len":
		if c.MaxInt == nil {
			return path + ": incomplete max_len rule"
		}
		n := rt.RuneLen(v)
		if n > *c.MaxInt {
			return fmt.Sprintf("%s: length %d above max_len %d", path, n, *c.MaxInt)
		}
	case "pattern":
		re, err := compileCachedRegexp(c.Arg)
		if err != nil {
			return fmt.Sprintf("%s: invalid regex pattern %q: %v", path, c.Arg, err)
		}
		if !re.MatchString(v) {
			return fmt.Sprintf("%s: value %q does not match pattern %q", path, v, c.Arg)
		}
	case "contains":
		if !strings.Contains(v, c.Arg) {
			return fmt.Sprintf("%s: value %q missing substring %q", path, v, c.Arg)
		}
	case "prefix":
		if !strings.HasPrefix(v, c.Arg) {
			return fmt.Sprintf("%s: value %q missing prefix %q", path, v, c.Arg)
		}
	case "suffix":
		if !strings.HasSuffix(v, c.Arg) {
			return fmt.Sprintf("%s: value %q missing suffix %q", path, v, c.Arg)
		}
	default:
		return fmt.Sprintf("%s: unsupported string constraint %q", path, c.Kind)
	}
	return ""
}
