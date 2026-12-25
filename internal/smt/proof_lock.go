package smt

import (
	"bytes"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"os"
	"probatio-ire/runtime/rt"
)

// LeanProofMeta records Lean 4 `bv_decide` verification provenance and axiom classes.
type LeanProofMeta = rt.LeanProofMeta

// ProofLock records SHA-256 digests of SMT-LIB2 QF_BV verification conditions
// discharged by an external solver or Lean 4 `bv_decide` so `emit-go` and `build`
// can safely omit redundant runtime arithmetic overflow/division traps only when
// VCs match verbatim.
type ProofLock = rt.ProofLock

// ProofLockEntry pins one solver-proved SMT verification condition.
type ProofLockEntry = rt.ProofLockEntry

// proofLockKeyFingerprint returns the deterministic 32-hex key identifier matching witness.KeyFingerprint.
func proofLockKeyFingerprint(pub ed25519.PublicKey) string {
	return rt.Ed25519KeyFingerprint(pub)
}

func proofLockTranscript(pl ProofLock) []byte {
	return rt.ProofLockTranscript(pl)
}

// SignProofLock signs pl with priv using Ed25519 and sets KeyID and Signature.
func SignProofLock(pl *ProofLock, priv ed25519.PrivateKey) error {
	if pl == nil {
		return fmt.Errorf("proof lock is nil")
	}
	if len(priv) != ed25519.PrivateKeySize {
		return fmt.Errorf("invalid ed25519 private key length")
	}
	if len(pl.Entries) == 0 {
		return fmt.Errorf("cannot sign empty proof lock: entries must be non-empty")
	}
	pub := priv.Public().(ed25519.PublicKey)
	pl.KeyID = proofLockKeyFingerprint(pub)
	sig := ed25519.Sign(priv, proofLockTranscript(*pl))
	pl.Signature = base64.StdEncoding.EncodeToString(sig)
	return nil
}

// VerifyProofLockSignature validates pl's Ed25519 signature and key fingerprint against pub.
func VerifyProofLockSignature(pl *ProofLock, pub ed25519.PublicKey) error {
	return rt.VerifyProofLockSignature(pl, pub)
}

// FormatProofLockJSON encodes a ProofLock deterministically as formatted JSON.
func FormatProofLockJSON(pl ProofLock) ([]byte, error) {
	if pl.Entries == nil {
		pl.Entries = []ProofLockEntry{}
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(pl); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

// LoadProofLock strictly parses and validates a proof.lock.json file using
// rt.ParseStrictJSON (rejecting duplicate keys, trailing bytes, unknown fields,
// invalid digests, and non-PROVED entries).
func LoadProofLock(path string) (*ProofLock, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read proof lock %q: %w", path, err)
	}
	return LoadProofLockBytes(path, raw)
}

// LoadProofLockBytes strictly parses and validates raw proof.lock.json bytes
// without re-reading the filesystem (avoiding TOCTOU when callers also hash raw).
func LoadProofLockBytes(path string, raw []byte) (*ProofLock, error) {
	return rt.LoadProofLockBytes(path, raw)
}

func isLowerSHA256Hex(s string) bool {
	return rt.IsLowerSHA256Hex(s)
}
