package puritycore

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"strings"

	"probatio-ire/runtime/rt"
)

func loadWaiversFile(path string) (map[string][]WaiverEntry, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read waivers: %w", err)
	}
	if _, err := rt.ParseStrictJSON(raw); err != nil {
		return nil, fmt.Errorf("parse waivers (strict JSON): %w", err)
	}
	var wf WaiverFile
	dec := json.NewDecoder(strings.NewReader(string(raw)))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&wf); err != nil {
		return nil, fmt.Errorf("parse waivers: %w", err)
	}
	var trailing any
	if err := dec.Decode(&trailing); err != io.EOF {
		return nil, fmt.Errorf("parse waivers: unexpected trailing JSON data")
	}
	if wf.Version != 1 {
		return nil, fmt.Errorf("unsupported waiver file version %d (expected 1)", wf.Version)
	}
	out := make(map[string][]WaiverEntry)
	for _, w := range wf.Waivers {
		out[w.Symbol] = append(out[w.Symbol], w)
	}
	return out, nil
}

func (s *scanner) checkWaiver(lp *loadedPkg, key string, paramCount int) (funcResult, bool, string) {
	entries := s.waivers[key]
	if len(entries) == 0 {
		return funcResult{}, false, ""
	}
	var lastReject string
	for _, w := range entries {
		if w.GoVersion != s.opts.GoVersion {
			lastReject = fmt.Sprintf("waiver rejected for %s: go_version %q != %q", key, w.GoVersion, s.opts.GoVersion)
			s.addRejection(lastReject)
			continue
		}
		if w.GOOS != s.opts.GOOS || w.GOARCH != s.opts.GOARCH {
			lastReject = fmt.Sprintf("waiver rejected for %s: platform %s/%s != %s/%s", key, w.GOOS, w.GOARCH, s.opts.GOOS, s.opts.GOARCH)
			s.addRejection(lastReject)
			continue
		}
		if w.Status != PureTotal && w.Status != PurePartial {
			lastReject = fmt.Sprintf("waiver rejected for %s: status %q is not PURE_TOTAL/PURE_PARTIAL", key, w.Status)
			s.addRejection(lastReject)
			continue
		}
		if strings.TrimSpace(w.Justification) == "" {
			lastReject = fmt.Sprintf("waiver rejected for %s: justification must not be empty", key)
			s.addRejection(lastReject)
			continue
		}
		if w.ReadOnlyParams == nil {
			lastReject = fmt.Sprintf("waiver rejected for %s: read_only_params must be explicitly specified", key)
			s.addRejection(lastReject)
			continue
		}
		if len(w.ReadOnlyParams) != paramCount {
			lastReject = fmt.Sprintf("waiver rejected for %s: read_only_params length %d != parameter count %d", key, len(w.ReadOnlyParams), paramCount)
			s.addRejection(lastReject)
			continue
		}
		if len(w.FileSHA256) == 0 {
			lastReject = fmt.Sprintf("waiver rejected for %s: file_sha256 map must not be empty", key)
			s.addRejection(lastReject)
			continue
		}
		if len(w.FileSHA256) != len(lp.files) {
			lastReject = fmt.Sprintf("waiver rejected for %s: file_sha256 covers %d of %d package files", key, len(w.FileSHA256), len(lp.files))
			s.addRejection(lastReject)
			continue
		}
		matched := true
		for fname, wantHash := range w.FileSHA256 {
			gotHash, ok := lp.files[fname]
			if !ok {
				lastReject = fmt.Sprintf("waiver rejected for %s: file %q missing in package", key, fname)
				s.addRejection(lastReject)
				matched = false
				break
			}
			if !strings.EqualFold(gotHash, wantHash) {
				lastReject = fmt.Sprintf("waiver rejected for %s: sha256 mismatch on %s", key, fname)
				s.addRejection(lastReject)
				matched = false
				break
			}
		}
		if matched {
			var ro []bool
			if paramCount > 0 {
				ro = append([]bool(nil), w.ReadOnlyParams...)
			}
			return funcResult{
				status:         w.Status,
				readOnlyParams: ro,
				reason:         "waived: " + w.Justification,
				waived:         true,
				deps:           []string{lp.importPath},
			}, true, ""
		}
	}
	return funcResult{}, false, lastReject
}

func (s *scanner) applyWaiver(lp *loadedPkg, key string, paramCount int, allowWaiver bool, res funcResult) funcResult {
	if !allowWaiver {
		return res
	}
	if wres, ok, wReject := s.checkWaiver(lp, key, paramCount); ok {
		if res.status == Inconclusive || res.status == Conditional {
			return wres
		}
		if res.status == Impure {
			msg := fmt.Sprintf("waiver rejected for %s: cannot waive definitively IMPURE symbol", key)
			s.addRejection(msg)
			if res.reason != "" {
				res.reason += "; " + msg
			} else {
				res.reason = msg
			}
			return res
		}
	} else if wReject != "" {
		if statusRank(res.status) >= statusRank(Conditional) {
			if res.reason != "" {
				res.reason += "; " + wReject
			} else {
				res.reason = wReject
			}
		}
	}
	return res
}

func (s *scanner) addRejection(msg string) {
	if !s.rejectedSeen[msg] {
		s.rejectedSeen[msg] = true
		s.waiverRejections = append(s.waiverRejections, msg)
	}
}
