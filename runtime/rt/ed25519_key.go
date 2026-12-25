package rt

import (
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"fmt"
	"strings"
)

const (
	// Ed25519KeyFormatVersion is the canonical schema version for Ed25519 key bundles.
	Ed25519KeyFormatVersion = 1
	// Ed25519Algorithm is the canonical algorithm identifier for Ed25519 key bundles.
	Ed25519Algorithm = "ed25519"
)

// PublicKeyFile is the serialized Ed25519 verification key bundle shared across
// detached witness tickets and proof.lock.json verification.
type PublicKeyFile struct {
	Version      int    `json:"version"`
	Algorithm    string `json:"alg"`
	KeyID        string `json:"key_id"`
	PublicKeyB64 string `json:"public_key_b64"`
}

// Ed25519KeyFingerprint derives the deterministic 32-hex key identifier from an Ed25519 public key.
func Ed25519KeyFingerprint(pub ed25519.PublicKey) string {
	sum := sha256.Sum256(pub)
	return hex.EncodeToString(sum[:16])
}

// IsLowerKeyIDHex reports whether s is a 32-character lowercase hexadecimal Ed25519 key fingerprint.
func IsLowerKeyIDHex(s string) bool {
	if len(s) != 32 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}

// LoadPublicKeyFileBytes strictly parses and validates an Ed25519 PublicKeyFile
// from raw bytes without touching the filesystem.
func LoadPublicKeyFileBytes(label string, raw []byte) (ed25519.PublicKey, string, error) {
	root, err := ParseStrictJSON(raw)
	if err != nil {
		return nil, "", fmt.Errorf("public key %s: invalid JSON: %w", label, err)
	}
	if root.Kind != JSONObject {
		return nil, "", fmt.Errorf("public key %s: root must be a JSON object", label)
	}
	var kf PublicKeyFile
	for _, f := range root.Fields {
		switch f.Key {
		case "version":
			v, e := DecodeInt(f.Node, "public_key.version")
			if e != nil {
				return nil, "", fmt.Errorf("public key %s: %w", label, e)
			}
			kf.Version = int(v)
		case "alg":
			s, e := DecodeString(f.Node, "public_key.alg")
			if e != nil {
				return nil, "", fmt.Errorf("public key %s: %w", label, e)
			}
			kf.Algorithm = s
		case "key_id":
			s, e := DecodeString(f.Node, "public_key.key_id")
			if e != nil {
				return nil, "", fmt.Errorf("public key %s: %w", label, e)
			}
			kf.KeyID = s
		case "public_key_b64":
			s, e := DecodeString(f.Node, "public_key.public_key_b64")
			if e != nil {
				return nil, "", fmt.Errorf("public key %s: %w", label, e)
			}
			kf.PublicKeyB64 = s
		default:
			return nil, "", fmt.Errorf("public key %s: unknown field %q", label, f.Key)
		}
	}
	if kf.Version != Ed25519KeyFormatVersion || kf.Algorithm != Ed25519Algorithm {
		return nil, "", fmt.Errorf("public key %s: unsupported version/alg (%d/%s)", label, kf.Version, kf.Algorithm)
	}
	if strings.TrimSpace(kf.PublicKeyB64) == "" {
		return nil, "", fmt.Errorf("public key %s: missing public_key_b64", label)
	}
	pubBytes, err := base64.StdEncoding.DecodeString(kf.PublicKeyB64)
	if err != nil || len(pubBytes) != ed25519.PublicKeySize {
		return nil, "", fmt.Errorf("public key %s: invalid ed25519 public key length", label)
	}
	pub := ed25519.PublicKey(pubBytes)
	kid := Ed25519KeyFingerprint(pub)
	if kf.KeyID != "" && kf.KeyID != kid {
		return nil, "", fmt.Errorf("public key %s: key_id mismatch", label)
	}
	return pub, kid, nil
}
