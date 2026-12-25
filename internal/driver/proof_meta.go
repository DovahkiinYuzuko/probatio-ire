package driver

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/smt"
	"probatio-ire/runtime/rt"
)

type verifiedProofLock struct {
	pl     *smt.ProofLock
	rawSHA string
}

func buildPlanProofMetaFromVerified(v *verifiedProofLock) *rt.PlanProofMeta {
	if v == nil || v.pl == nil {
		return nil
	}
	pl := v.pl
	meta := &rt.PlanProofMeta{
		Verifier:        pl.Solver,
		Logic:           pl.Logic,
		ProofLockSHA256: v.rawSHA,
		VerifiedVCs:     len(pl.Entries),
		KernelChecked:   smt.IsLeanBVSolver(pl.Solver),
		Signed:          pl.Signature != "",
		KeyID:           pl.KeyID,
	}
	if pl.LeanProof != nil {
		meta.LeanToolchain = pl.LeanProof.Toolchain
		if len(pl.LeanProof.Axioms) > 0 {
			meta.Axioms = append([]string(nil), pl.LeanProof.Axioms...)
		}
	}
	return meta
}

func attachProofMetaToPlanFile(planPath string, v *verifiedProofLock) []diag.Diagnostic {
	if planPath == "" || v == nil || v.pl == nil {
		return nil
	}
	meta := buildPlanProofMetaFromVerified(v)
	planRaw, err := os.ReadFile(planPath)
	if err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  fmt.Sprintf("failed to read generated plan %q for proof_meta: %v", planPath, err),
		}}
	}
	// Parse strictly first to reject duplicate keys or trailing bytes before rewriting.
	if _, err := rt.ParseStrictJSON(planRaw); err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  fmt.Sprintf("failed to strictly parse generated plan %q for proof_meta: %v", planPath, err),
		}}
	}
	var doc rt.PlanDoc
	if err := json.Unmarshal(planRaw, &doc); err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  fmt.Sprintf("failed to decode generated plan %q for proof_meta: %v", planPath, err),
		}}
	}
	doc.ProofMeta = meta
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(doc); err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  fmt.Sprintf("failed to encode plan %q with proof_meta: %v", planPath, err),
		}}
	}
	if err := rt.WriteFileAtomic(planPath, buf.Bytes(), 0644); err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  fmt.Sprintf("failed to atomically write plan %q with proof_meta: %v", planPath, err),
		}}
	}
	return nil
}
