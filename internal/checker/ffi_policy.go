package checker

import (
	"sort"
	"strings"

	"probatio-ire/internal/types"
)

func isForbiddenFFIPkg(pkg string) bool {
	switch pkg {
	case "C", "unsafe", "reflect", "syscall", "syscall/js", "plugin", "os/exec",
		"runtime", "sync", "sync/atomic", "internal",
		"net", "net/http", "net/rpc", "net/smtp", "net/textproto", "net/mail":
		return true
	}
	if strings.HasPrefix(pkg, "runtime/") || strings.HasPrefix(pkg, "net/http/") {
		return true
	}
	for _, seg := range strings.Split(pkg, "/") {
		if seg == "internal" {
			return true
		}
	}
	return false
}

func isForbiddenOpaquePkg(pkg string) bool {
	if isForbiddenFFIPkg(pkg) {
		return true
	}
	switch pkg {
	case "runtime", "runtime/cgo", "os", "sync", "sync/atomic":
		return true
	}
	if strings.HasPrefix(pkg, "runtime/") || strings.HasPrefix(pkg, "internal/") || pkg == "internal" {
		return true
	}
	return false
}

func isAllowedImmutableOpaqueValue(pkg, typ string) bool {
	switch pkg + "." + typ {
	case "time.Time", "time.Duration",
		"net/netip.Addr", "net/netip.AddrPort", "net/netip.Prefix":
		return true
	}
	return false
}

func isSupportedExternContainerIntHint(t *types.Type, goHint string) bool {
	if t == nil {
		return true
	}
	switch t.Kind {
	case types.KOption, types.KResult:
		return isSupportedExternContainerIntHint(t.Elem, goHint)
	case types.KList:
		if t.Elem != nil && t.Elem.Kind == types.KInt {
			switch goHint {
			case "", "int", "[]int", "int64", "[]int64":
				return true
			default:
				return false
			}
		}
		return goHint == ""
	case types.KMap:
		if t.Elem != nil && t.Elem.Kind == types.KInt {
			switch goHint {
			case "", "int", "map[string]int", "int64", "map[string]int64":
				return true
			default:
				return false
			}
		}
		return goHint == ""
	default:
		return true
	}
}

func isFFIContainerElem(t *types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Kind {
	case types.KString, types.KInt, types.KFloat, types.KBool, types.KBytes, types.KUint64:
		return true
	}
	return false
}

func isFFIValueType(t *types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Kind {
	case types.KString, types.KInt, types.KFloat, types.KBool, types.KBytes, types.KUint64, types.KOpaque:
		return true
	case types.KList, types.KMap:
		return isFFIContainerElem(t.Elem)
	}
	return false
}

func isFFIParamType(t *types.Type) bool {
	if t == nil {
		return false
	}
	return t.Kind == types.KNamed || isFFIValueType(t)
}

func isFFIReturnType(t *types.Type) bool {
	if t == nil {
		return false
	}
	if t.Kind == types.KUnit || isFFIValueType(t) {
		return true
	}
	if t.Kind == types.KResult {
		return t.Elem != nil && t.Elem.Kind == types.KNamed
	}
	return false
}

// ActiveExternNames returns all user-declared externs plus any imported stdlib externs called in CallGraph.
func (cp *CheckedProgram) ActiveExternNames() []string {
	used := make(map[string]bool)
	for _, callees := range cp.CallGraph {
		for _, c := range callees {
			if _, ok := cp.Externs[c]; ok {
				used[c] = true
			}
		}
	}
	var out []string
	for _, name := range cp.ExternOrder {
		ex := cp.Externs[name]
		if !ex.FromStdlib || used[name] {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

// ActiveOpaqueNames returns all user-declared opaque types plus any imported stdlib opaque types referenced.
func (cp *CheckedProgram) ActiveOpaqueNames() []string {
	used := make(map[string]bool)
	var mark func(t *types.Type)
	mark = func(t *types.Type) {
		if t == nil {
			return
		}
		if t.Kind == types.KOpaque {
			used[t.Name] = true
		}
		mark(t.Elem)
		for _, f := range t.Fields {
			mark(f.Type)
		}
	}
	for _, st := range cp.Structs {
		mark(st)
	}
	for _, ci := range cp.Consts {
		mark(ci.Type)
	}
	for _, name := range cp.ActiveExternNames() {
		ex := cp.Externs[name]
		for _, p := range ex.Params {
			mark(p)
		}
		mark(ex.Return)
	}
	for _, fi := range cp.Funcs {
		for _, p := range fi.Params {
			mark(p)
		}
		mark(fi.Return)
	}
	for _, t := range cp.ExprTypes {
		mark(t)
	}
	for _, t := range cp.VarTypes {
		mark(t)
	}
	var out []string
	for _, name := range cp.OpaqueOrder {
		if !cp.OpaqueFromStdlib[name] || used[name] {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

func isValidGoImportPath(pkg string) bool {
	if pkg == "" || strings.HasPrefix(pkg, "/") || strings.HasSuffix(pkg, "/") || strings.Contains(pkg, "//") {
		return false
	}
	segs := strings.Split(pkg, "/")
	if strings.Contains(segs[0], ".") {
		return false
	}
	for _, seg := range segs {
		if seg == "." || seg == ".." {
			return false
		}
	}
	for _, r := range pkg {
		if r <= 0x20 || r == 0x7f || strings.ContainsRune(`!"#$%&'()*,:;<=>?[\]^{|}`, r) || r == '`' {
			return false
		}
	}
	return true
}
