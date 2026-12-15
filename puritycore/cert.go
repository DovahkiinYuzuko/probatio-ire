package puritycore

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"hash"
	"sort"
	"strconv"
	"strings"
)

// PurityCertVersion is the canonical encoding version for inductive purity summary certificates.
const PurityCertVersion = 1

// PurityCert is a deterministic, tamper-evident summary certificate for an analyzed Go symbol.
type PurityCert struct {
	Version        int      `json:"version"`
	Status         string   `json:"status"`
	DirectCallees  []string `json:"direct_callees,omitempty"`
	ReadOnlyParams []bool   `json:"read_only_params,omitempty"`
	MutatesGlobals bool     `json:"mutates_globals"`
	EscapesGlobals bool     `json:"escapes_globals"`
	SummarySHA256  string   `json:"summary_sha256"`
}

func writeCertLenPrefixed(h hash.Hash, s string) {
	_, _ = fmt.Fprintf(h, "%d:%s|", len(s), s)
}

func canonicalSortedUnique(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	cp := append([]string(nil), in...)
	sort.Strings(cp)
	out := cp[:0]
	for _, s := range cp {
		if len(out) == 0 || out[len(out)-1] != s {
			out = append(out, s)
		}
	}
	return out
}

// ComputeSummarySHA256 computes a deterministic canonical length-prefixed SHA-256 hex digest
// covering every semantic field of c (excluding SummarySHA256 itself).
func (c *PurityCert) ComputeSummarySHA256() string {
	h := sha256.New()
	writeCertLenPrefixed(h, "probatio-ire.purity-cert")
	writeCertLenPrefixed(h, strconv.Itoa(c.Version))
	writeCertLenPrefixed(h, c.Status)
	callees := canonicalSortedUnique(c.DirectCallees)
	writeCertLenPrefixed(h, strconv.Itoa(len(callees)))
	for _, callee := range callees {
		writeCertLenPrefixed(h, callee)
	}
	writeCertLenPrefixed(h, strconv.Itoa(len(c.ReadOnlyParams)))
	for _, ro := range c.ReadOnlyParams {
		if ro {
			writeCertLenPrefixed(h, "1")
		} else {
			writeCertLenPrefixed(h, "0")
		}
	}
	if c.MutatesGlobals {
		writeCertLenPrefixed(h, "1")
	} else {
		writeCertLenPrefixed(h, "0")
	}
	if c.EscapesGlobals {
		writeCertLenPrefixed(h, "1")
	} else {
		writeCertLenPrefixed(h, "0")
	}
	return hex.EncodeToString(h.Sum(nil))
}

func buildPurityCert(status string, directCallees map[string]bool, roParams []bool, mutatesGlobals, escapesGlobals bool) *PurityCert {
	var callees []string
	if len(directCallees) > 0 {
		callees = make([]string, 0, len(directCallees))
		for k, ok := range directCallees {
			if ok {
				callees = append(callees, k)
			}
		}
		sort.Strings(callees)
	}
	var ro []bool
	if len(roParams) > 0 {
		ro = append([]bool(nil), roParams...)
	}
	cert := &PurityCert{
		Version:        PurityCertVersion,
		Status:         status,
		DirectCallees:  callees,
		ReadOnlyParams: ro,
		MutatesGlobals: mutatesGlobals,
		EscapesGlobals: escapesGlobals,
	}
	cert.SummarySHA256 = cert.ComputeSummarySHA256()
	return cert
}

// VerifyPurityCert checks cert's canonical SHA-256 digest and every semantic field against derived.
// A nil cert is accepted for backwards compatibility with legacy lockfiles lacking certs.
func VerifyPurityCert(cert *PurityCert, derived RecheckResult) error {
	if cert == nil {
		return nil
	}
	if cert.Version != PurityCertVersion {
		return fmt.Errorf("unsupported cert version %d (expected %d)", cert.Version, PurityCertVersion)
	}
	wantSHA := cert.ComputeSummarySHA256()
	if !strings.EqualFold(cert.SummarySHA256, wantSHA) {
		return fmt.Errorf("summary_sha256 mismatch (got %q, computed %q)", cert.SummarySHA256, wantSHA)
	}
	if cert.Status != derived.Status {
		return fmt.Errorf("status mismatch (cert=%s, derived=%s)", cert.Status, derived.Status)
	}
	if len(cert.ReadOnlyParams) != len(derived.ReadOnlyParams) {
		return fmt.Errorf("read_only_params length mismatch (cert=%d, derived=%d)", len(cert.ReadOnlyParams), len(derived.ReadOnlyParams))
	}
	for i := range derived.ReadOnlyParams {
		if cert.ReadOnlyParams[i] != derived.ReadOnlyParams[i] {
			return fmt.Errorf("read_only_params[%d] mismatch (cert=%t, derived=%t)", i, cert.ReadOnlyParams[i], derived.ReadOnlyParams[i])
		}
	}
	if cert.MutatesGlobals != derived.MutatesGlobals {
		return fmt.Errorf("mutates_globals mismatch (cert=%t, derived=%t)", cert.MutatesGlobals, derived.MutatesGlobals)
	}
	if cert.EscapesGlobals != derived.EscapesGlobals {
		return fmt.Errorf("escapes_globals mismatch (cert=%t, derived=%t)", cert.EscapesGlobals, derived.EscapesGlobals)
	}
	gotCallees := canonicalSortedUnique(cert.DirectCallees)
	var derivedCallees []string
	for c, ok := range derived.DirectCallees {
		if ok {
			derivedCallees = append(derivedCallees, c)
		}
	}
	sort.Strings(derivedCallees)
	if len(gotCallees) != len(derivedCallees) {
		return fmt.Errorf("direct_callees mismatch (cert=%v, derived=%v)", gotCallees, derivedCallees)
	}
	for i := range derivedCallees {
		if gotCallees[i] != derivedCallees[i] {
			return fmt.Errorf("direct_callees mismatch (cert=%v, derived=%v)", gotCallees, derivedCallees)
		}
	}
	return nil
}
