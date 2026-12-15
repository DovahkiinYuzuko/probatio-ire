// Package witness implements optional, zero-dependency Ed25519-signed detached
// proof tickets (.witness.json) so verified facts and single-use approvals can
// travel safely across separate processes, actors, and timestamps.
package witness

import (
	"bytes"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"time"

	"probatio-ire/runtime/rt"
)

const (
	FormatVersion       = 1
	Algorithm           = "ed25519"
	transcriptMagic     = "probatio-ire-witness-v1"
	maxWitnessFileBytes = 32 * 1024 * 1024
)

// PrivateKeyFile is the serialized Ed25519 signing key bundle.
type PrivateKeyFile struct {
	Version       int    `json:"version"`
	Algorithm     string `json:"alg"`
	KeyID         string `json:"key_id"`
	PrivateKeyB64 string `json:"private_key_b64"`
	PublicKeyB64  string `json:"public_key_b64"`
}

// PublicKeyFile is the serialized Ed25519 verification key bundle.
type PublicKeyFile struct {
	Version      int    `json:"version"`
	Algorithm    string `json:"alg"`
	KeyID        string `json:"key_id"`
	PublicKeyB64 string `json:"public_key_b64"`
}

// Ticket represents a signed, state-bound witness artifact (.witness.json).
type Ticket struct {
	Version   int               `json:"version"`
	TicketID  string            `json:"ticket_id"`
	Tag       string            `json:"tag"`
	BoundKey  string            `json:"bound_key,omitempty"`
	Issuer    string            `json:"issuer"`
	IssuedAt  string            `json:"issued_at"`
	ExpiresAt string            `json:"expires_at,omitempty"`
	Consumes  bool              `json:"consumes,omitempty"`
	Files     map[string]string `json:"files,omitempty"`      // relSlashPath -> sha256 hex
	ReadFiles map[string]string `json:"read_files,omitempty"` // schemaName -> relSlashPath
	Reads     map[string]string `json:"reads,omitempty"`      // "Schema.key" -> raw JSON literal
	Proves    string            `json:"proves,omitempty"`
	KeyID     string            `json:"key_id"`
	Signature string            `json:"signature"`
}

// MintRequest defines inputs for issuing a new detached witness ticket.
type MintRequest struct {
	Tag       string
	BoundKey  string
	Issuer    string
	TTL       time.Duration
	Now       time.Time
	Consumes  bool
	BaseDir   string
	Files     []string          // relative slash (or native relative) paths under BaseDir
	ReadFiles map[string]string // optional schema -> relative path mapping
	Reads     map[string]string // optional "Schema.key" -> raw JSON literal
	Proves    string
}

// VerifyOptions controls verification of a detached witness ticket.
type VerifyOptions struct {
	BaseDir        string
	Now            time.Time
	LedgerPath     string
	Consume        bool
	ExpectTag      string
	ExpectBoundKey string
}

// VerifyResult reports verified ticket details cleanly for CLI / JSON output.
type VerifyResult struct {
	OK           bool     `json:"ok"`
	TicketID     string   `json:"ticket_id"`
	Tag          string   `json:"tag"`
	BoundKey     string   `json:"bound_key,omitempty"`
	Issuer       string   `json:"issuer"`
	KeyID        string   `json:"key_id"`
	Consumes     bool     `json:"consumes"`
	ConsumedNow  bool     `json:"consumed_now"`
	FilesChecked int      `json:"files_checked"`
	ReadsChecked int      `json:"reads_checked"`
	ProvesStatus string   `json:"proves_status,omitempty"`
	Errors       []string `json:"errors,omitempty"`
}

// KeyFingerprint derives the deterministic 32-hex key identifier from an Ed25519 public key.
func KeyFingerprint(pub ed25519.PublicKey) string {
	sum := sha256.Sum256(pub)
	return hex.EncodeToString(sum[:16])
}

// GenerateKeypair creates a fresh Ed25519 private/public key pair.
func GenerateKeypair() (*PrivateKeyFile, *PublicKeyFile, error) {
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		return nil, nil, fmt.Errorf("generate ed25519 keypair: %w", err)
	}
	kid := KeyFingerprint(pub)
	pubB64 := base64.StdEncoding.EncodeToString(pub)
	privB64 := base64.StdEncoding.EncodeToString(priv)
	return &PrivateKeyFile{
		Version:       FormatVersion,
		Algorithm:     Algorithm,
		KeyID:         kid,
		PrivateKeyB64: privB64,
		PublicKeyB64:  pubB64,
	}, &PublicKeyFile{
		Version:      FormatVersion,
		Algorithm:    Algorithm,
		KeyID:        kid,
		PublicKeyB64: pubB64,
	}, nil
}

// SavePrivateKey writes a PrivateKeyFile with restrictive permissions (0600).
func SavePrivateKey(outPath string, k *PrivateKeyFile) error {
	return writeJSONAtomic(outPath, k, 0600)
}

// SavePublicKey writes a PublicKeyFile with standard read permissions (0644).
func SavePublicKey(outPath string, k *PublicKeyFile) error {
	return writeJSONAtomic(outPath, k, 0644)
}

// LoadPrivateKey reads and validates an Ed25519 PrivateKeyFile.
func LoadPrivateKey(inPath string) (ed25519.PrivateKey, string, error) {
	raw, err := os.ReadFile(inPath)
	if err != nil {
		return nil, "", err
	}
	if _, err := rt.ParseStrictJSON(raw); err != nil {
		return nil, "", fmt.Errorf("private key %s: invalid JSON: %w", inPath, err)
	}
	var kf PrivateKeyFile
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&kf); err != nil {
		return nil, "", fmt.Errorf("private key %s: %w", inPath, err)
	}
	if kf.Version != FormatVersion || kf.Algorithm != Algorithm {
		return nil, "", fmt.Errorf("private key %s: unsupported version/alg (%d/%s)", inPath, kf.Version, kf.Algorithm)
	}
	privBytes, err := base64.StdEncoding.DecodeString(kf.PrivateKeyB64)
	if err != nil || len(privBytes) != ed25519.PrivateKeySize {
		return nil, "", fmt.Errorf("private key %s: invalid ed25519 private key length", inPath)
	}
	priv := ed25519.PrivateKey(privBytes)
	pub := priv.Public().(ed25519.PublicKey)
	kid := KeyFingerprint(pub)
	if kf.KeyID != "" && kf.KeyID != kid {
		return nil, "", fmt.Errorf("private key %s: key_id mismatch", inPath)
	}
	if kf.PublicKeyB64 != "" {
		pubBytes, err := base64.StdEncoding.DecodeString(kf.PublicKeyB64)
		if err != nil || !bytes.Equal(pubBytes, pub) {
			return nil, "", fmt.Errorf("private key %s: public key does not match private key", inPath)
		}
	}
	return priv, kid, nil
}

// LoadPublicKey reads and validates an Ed25519 PublicKeyFile.
func LoadPublicKey(inPath string) (ed25519.PublicKey, string, error) {
	raw, err := os.ReadFile(inPath)
	if err != nil {
		return nil, "", err
	}
	if _, err := rt.ParseStrictJSON(raw); err != nil {
		return nil, "", fmt.Errorf("public key %s: invalid JSON: %w", inPath, err)
	}
	var kf PublicKeyFile
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&kf); err != nil {
		return nil, "", fmt.Errorf("public key %s: %w", inPath, err)
	}
	if kf.Version != FormatVersion || kf.Algorithm != Algorithm {
		return nil, "", fmt.Errorf("public key %s: unsupported version/alg (%d/%s)", inPath, kf.Version, kf.Algorithm)
	}
	pubBytes, err := base64.StdEncoding.DecodeString(kf.PublicKeyB64)
	if err != nil || len(pubBytes) != ed25519.PublicKeySize {
		return nil, "", fmt.Errorf("public key %s: invalid ed25519 public key length", inPath)
	}
	pub := ed25519.PublicKey(pubBytes)
	kid := KeyFingerprint(pub)
	if kf.KeyID != "" && kf.KeyID != kid {
		return nil, "", fmt.Errorf("public key %s: key_id mismatch", inPath)
	}
	return pub, kid, nil
}

// NormalizeRelSlash normalizes a relative path (accepting Windows separators on input)
// and rejects absolute paths, NUL bytes, and traversal segments.
func NormalizeRelSlash(p string) (string, error) {
	if p == "" {
		return "", errors.New("empty relative file path")
	}
	if strings.ContainsRune(p, 0) {
		return "", fmt.Errorf("path %q contains NUL byte", p)
	}
	if strings.HasPrefix(p, "/") || strings.HasPrefix(p, `\`) || (len(p) >= 2 && p[1] == ':') {
		return "", fmt.Errorf("path %q must be relative", p)
	}
	slash := strings.ReplaceAll(p, `\`, "/")
	for _, seg := range strings.Split(slash, "/") {
		if seg == "" || seg == "." || seg == ".." {
			return "", fmt.Errorf("path %q contains non-canonical segment %q", p, seg)
		}
	}
	cleaned := path.Clean(slash)
	if cleaned == "." || cleaned == ".." || strings.HasPrefix(cleaned, "../") || strings.HasPrefix(cleaned, "/") {
		return "", fmt.Errorf("path %q escapes base directory", p)
	}
	return cleaned, nil
}

func readFileInRoot(root *os.Root, relSlash string) ([]byte, error) {
	fi, err := root.Lstat(relSlash)
	if err != nil {
		return nil, err
	}
	if fi.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("symlink refused: %s", relSlash)
	}
	if !fi.Mode().IsRegular() {
		return nil, fmt.Errorf("non-regular file refused: %s", relSlash)
	}
	f, err := root.Open(relSlash)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	data, err := io.ReadAll(io.LimitReader(f, maxWitnessFileBytes+1))
	if err != nil {
		return nil, err
	}
	if len(data) > maxWitnessFileBytes {
		return nil, fmt.Errorf("file %s exceeds 32 MiB limit", relSlash)
	}
	return data, nil
}

// canonicalTranscript returns a length-prefixed, unambiguous byte slice signed by Ed25519.
func canonicalTranscript(t *Ticket) []byte {
	var buf bytes.Buffer
	writeField := func(label, val string) {
		buf.WriteString(strconv.Itoa(len(label)))
		buf.WriteByte(':')
		buf.WriteString(label)
		buf.WriteByte('=')
		buf.WriteString(strconv.Itoa(len(val)))
		buf.WriteByte(':')
		buf.WriteString(val)
		buf.WriteByte(';')
	}
	writeMap := func(label string, m map[string]string) {
		keys := make([]string, 0, len(m))
		for k := range m {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		writeField(label+".count", strconv.Itoa(len(keys)))
		for _, k := range keys {
			writeField(label+".k", k)
			writeField(label+".v", m[k])
		}
	}
	writeField("magic", transcriptMagic)
	writeField("version", strconv.Itoa(t.Version))
	writeField("ticket_id", t.TicketID)
	writeField("tag", t.Tag)
	writeField("bound_key", t.BoundKey)
	writeField("issuer", t.Issuer)
	writeField("issued_at", t.IssuedAt)
	writeField("expires_at", t.ExpiresAt)
	writeField("consumes", strconv.FormatBool(t.Consumes))
	writeMap("files", t.Files)
	writeMap("read_files", t.ReadFiles)
	writeMap("reads", t.Reads)
	writeField("proves", t.Proves)
	writeField("key_id", t.KeyID)
	return buf.Bytes()
}

// MintTicket builds and signs a new detached witness ticket bound to the current file SHA-256 hashes.
func MintTicket(priv ed25519.PrivateKey, req MintRequest) (*Ticket, error) {
	if len(priv) != ed25519.PrivateKeySize {
		return nil, errors.New("invalid ed25519 private key")
	}
	tag := strings.TrimSpace(req.Tag)
	if tag == "" {
		return nil, errors.New("tag name is required")
	}
	issuer := strings.TrimSpace(req.Issuer)
	if issuer == "" {
		return nil, errors.New("issuer is required")
	}
	if req.TTL < 0 {
		return nil, errors.New("ttl must be non-negative")
	}
	now := req.Now
	if now.IsZero() {
		now = time.Now().UTC()
	} else {
		now = now.UTC()
	}
	var nonce [16]byte
	if _, err := rand.Read(nonce[:]); err != nil {
		return nil, fmt.Errorf("generate ticket nonce: %w", err)
	}
	baseDir := req.BaseDir
	if baseDir == "" {
		baseDir = "."
	}
	var root *os.Root
	if len(req.Files) > 0 || len(req.ReadFiles) > 0 {
		canonBase, err := filepath.EvalSymlinks(baseDir)
		if err != nil {
			return nil, fmt.Errorf("resolve base dir %s: %w", baseDir, err)
		}
		root, err = os.OpenRoot(canonBase)
		if err != nil {
			return nil, fmt.Errorf("open base dir %s: %w", canonBase, err)
		}
		defer root.Close()
	}
	var filesMap map[string]string
	hashFile := func(rawPath string) (string, error) {
		rel, err := NormalizeRelSlash(rawPath)
		if err != nil {
			return "", err
		}
		data, err := readFileInRoot(root, rel)
		if err != nil {
			return "", fmt.Errorf("read %s: %w", rel, err)
		}
		if len(data) > 32*1024*1024 {
			return "", fmt.Errorf("file %s exceeds 32 MiB limit", rel)
		}
		sum := sha256.Sum256(data)
		if filesMap == nil {
			filesMap = make(map[string]string)
		}
		filesMap[rel] = hex.EncodeToString(sum[:])
		return rel, nil
	}
	for _, f := range req.Files {
		if _, err := hashFile(f); err != nil {
			return nil, err
		}
	}
	var readFiles map[string]string
	if len(req.ReadFiles) > 0 {
		readFiles = make(map[string]string, len(req.ReadFiles))
		for schema, f := range req.ReadFiles {
			if strings.TrimSpace(schema) == "" || strings.Contains(schema, ".") {
				return nil, fmt.Errorf("invalid schema name %q", schema)
			}
			rel, err := hashFile(f)
			if err != nil {
				return nil, err
			}
			readFiles[schema] = rel
		}
	}
	var reads map[string]string
	if len(req.Reads) > 0 {
		reads = make(map[string]string, len(req.Reads))
		for k, v := range req.Reads {
			if !strings.Contains(k, ".") {
				return nil, fmt.Errorf("read key %q must be formatted as Schema.path", k)
			}
			if _, err := rt.ParseStrictJSON([]byte(v)); err != nil {
				return nil, fmt.Errorf("read %s value is not strict JSON: %w", k, err)
			}
			reads[k] = strings.TrimSpace(v)
		}
	}
	if strings.TrimSpace(req.Proves) != "" && len(reads) > 0 {
		env := make(map[string][]byte, len(reads))
		for k, v := range reads {
			env[k] = []byte(v)
		}
		ok, supported, err := rt.EvalSimpleProves(req.Proves, env)
		if err != nil {
			return nil, fmt.Errorf("evaluate proves %q: %w", req.Proves, err)
		}
		if supported && !ok {
			return nil, fmt.Errorf("cannot mint ticket: proves predicate %q evaluates to false", req.Proves)
		}
	}
	for k := range reads {
		schema, _, _ := strings.Cut(k, ".")
		if _, ok := readFiles[schema]; !ok {
			return nil, fmt.Errorf("read %s references schema %q missing from read_files", k, schema)
		}
	}
	pub := priv.Public().(ed25519.PublicKey)
	t := &Ticket{
		Version:   FormatVersion,
		TicketID:  hex.EncodeToString(nonce[:]),
		Tag:       tag,
		BoundKey:  req.BoundKey,
		Issuer:    issuer,
		IssuedAt:  now.Format(time.RFC3339Nano),
		Consumes:  req.Consumes,
		Files:     filesMap,
		ReadFiles: readFiles,
		Reads:     reads,
		Proves:    strings.TrimSpace(req.Proves),
		KeyID:     KeyFingerprint(pub),
	}
	if req.TTL > 0 {
		t.ExpiresAt = now.Add(req.TTL).Format(time.RFC3339Nano)
	}
	sig := ed25519.Sign(priv, canonicalTranscript(t))
	t.Signature = base64.StdEncoding.EncodeToString(sig)
	return t, nil
}

// SaveTicket serializes t cleanly to outPath with mode 0644 (0600 if sensitive reads present).
func SaveTicket(outPath string, t *Ticket) error {
	perm := os.FileMode(0644)
	if len(t.Reads) > 0 {
		perm = 0600
	}
	return writeJSONAtomic(outPath, t, perm)
}

// LoadTicket strictly parses a .witness.json file.
func LoadTicket(inPath string) (*Ticket, error) {
	raw, err := os.ReadFile(inPath)
	if err != nil {
		return nil, err
	}
	if _, err := rt.ParseStrictJSON(raw); err != nil {
		return nil, fmt.Errorf("ticket %s: invalid strict JSON: %w", inPath, err)
	}
	var t Ticket
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&t); err != nil {
		return nil, fmt.Errorf("ticket %s: %w", inPath, err)
	}
	return &t, nil
}

// VerifyTicket validates signature, key_id, timestamp expiry, bound file digests,
// bound read field values (supporting JSON, .env, TOML, and YAML via rt.ParseDocument),
// proves predicate expression, and optional single-use nonce consumption.
func VerifyTicket(pub ed25519.PublicKey, t *Ticket, opts VerifyOptions) VerifyResult {
	res := VerifyResult{
		TicketID: t.TicketID,
		Tag:      t.Tag,
		BoundKey: t.BoundKey,
		Issuer:   t.Issuer,
		KeyID:    t.KeyID,
		Consumes: t.Consumes,
	}
	fail := func(format string, args ...any) VerifyResult {
		res.OK = false
		res.Errors = append(res.Errors, fmt.Sprintf(format, args...))
		return res
	}
	if len(pub) != ed25519.PublicKeySize {
		return fail("invalid ed25519 public key")
	}
	if t.Version != FormatVersion {
		return fail("unsupported ticket version %d", t.Version)
	}
	if t.TicketID == "" || t.Tag == "" || t.Issuer == "" {
		return fail("ticket missing required ticket_id, tag, or issuer")
	}
	if opts.ExpectTag != "" && t.Tag != opts.ExpectTag {
		return fail("expected tag %q, got %q", opts.ExpectTag, t.Tag)
	}
	if opts.ExpectBoundKey != "" && t.BoundKey != opts.ExpectBoundKey {
		return fail("expected bound_key %q, got %q", opts.ExpectBoundKey, t.BoundKey)
	}
	wantKID := KeyFingerprint(pub)
	if t.KeyID != wantKID {
		return fail("key_id mismatch: expected %s, got %s", wantKID, t.KeyID)
	}
	sig, err := base64.StdEncoding.DecodeString(t.Signature)
	if err != nil || len(sig) != ed25519.SignatureSize {
		return fail("malformed ed25519 signature")
	}
	if !ed25519.Verify(pub, canonicalTranscript(t), sig) {
		return fail("invalid ed25519 signature")
	}
	now := opts.Now
	if now.IsZero() {
		now = time.Now().UTC()
	} else {
		now = now.UTC()
	}
	issued, err := time.Parse(time.RFC3339Nano, t.IssuedAt)
	if err != nil {
		return fail("invalid issued_at timestamp: %v", err)
	}
	if issued.After(now.Add(5 * time.Minute)) {
		return fail("ticket issued_at %s is in the future", t.IssuedAt)
	}
	if t.ExpiresAt != "" {
		exp, err := time.Parse(time.RFC3339Nano, t.ExpiresAt)
		if err != nil {
			return fail("invalid expires_at timestamp: %v", err)
		}
		if now.After(exp) {
			return fail("ticket expired at %s", t.ExpiresAt)
		}
	}
	baseDir := opts.BaseDir
	if baseDir == "" {
		baseDir = "."
	}
	fileBytes := make(map[string][]byte, len(t.Files))
	if len(t.Files) > 0 || len(t.ReadFiles) > 0 {
		canonBase, err := filepath.EvalSymlinks(baseDir)
		if err != nil {
			return fail("resolve base dir %s: %v", baseDir, err)
		}
		root, err := os.OpenRoot(canonBase)
		if err != nil {
			return fail("open base dir %s: %v", canonBase, err)
		}
		defer root.Close()

		fileKeys := make([]string, 0, len(t.Files))
		for k := range t.Files {
			fileKeys = append(fileKeys, k)
		}
		sort.Strings(fileKeys)
		for _, rel := range fileKeys {
			norm, err := NormalizeRelSlash(rel)
			if err != nil || norm != rel {
				return fail("invalid file path %q in ticket", rel)
			}
			raw, err := readFileInRoot(root, rel)
			if err != nil {
				return fail("read bound file %s: %v", rel, err)
			}
			sum := sha256.Sum256(raw)
			gotHex := hex.EncodeToString(sum[:])
			if gotHex != t.Files[rel] {
				return fail("bound file %s changed (expected sha256 %s, got %s)", rel, t.Files[rel], gotHex)
			}
			fileBytes[rel] = raw
			res.FilesChecked++
		}
	}

	docs := make(map[string]rt.VerbatimDoc, len(t.ReadFiles))
	if len(t.ReadFiles) > 0 {
		schemas := make([]string, 0, len(t.ReadFiles))
		for s := range t.ReadFiles {
			schemas = append(schemas, s)
		}
		sort.Strings(schemas)
		for _, s := range schemas {
			rel := t.ReadFiles[s]
			raw, ok := fileBytes[rel]
			if !ok {
				return fail("read_files schema %q references unpinned file %q", s, rel)
			}
			doc, err := rt.ParseDocument(rel, raw)
			if err != nil {
				return fail("parse bound schema file %s: %v", rel, err)
			}
			docs[s] = doc
		}
	}

	env := make(map[string][]byte, len(t.Reads))
	if len(t.Reads) > 0 {
		rkeys := make([]string, 0, len(t.Reads))
		for k := range t.Reads {
			rkeys = append(rkeys, k)
		}
		sort.Strings(rkeys)
		for _, rk := range rkeys {
			wantRaw := t.Reads[rk]
			if _, err := rt.ParseStrictJSON([]byte(wantRaw)); err != nil {
				return fail("invalid JSON literal for read %s: %v", rk, err)
			}
			dot := strings.IndexByte(rk, '.')
			if dot <= 0 || dot == len(rk)-1 {
				return fail("invalid read key %q", rk)
			}
			schema, field := rk[:dot], rk[dot+1:]
			doc, hasDoc := docs[schema]
			if !hasDoc {
				return fail("bound read %s references schema %q missing from read_files", rk, schema)
			}
			node, found := doc.GetPath(field)
			if !found {
				return fail("bound read %s no longer exists in %s", rk, t.ReadFiles[schema])
			}
			gotKey := rt.CanonicalTagKey(rt.JsonVal{Raw: node.Bytes()})
			wantKey := rt.CanonicalTagKey(rt.JsonVal{Raw: []byte(wantRaw)})
			if gotKey != wantKey {
				return fail("bound read %s changed (expected %s, got %s)", rk, wantRaw, string(node.Bytes()))
			}
			env[rk] = []byte(wantRaw)
			res.ReadsChecked++
		}
	}

	if t.Proves != "" {
		ok, supported, err := rt.EvalSimpleProves(t.Proves, env)
		if err != nil {
			res.ProvesStatus = "error"
			return fail("evaluate proves %q: %v", t.Proves, err)
		}
		if !supported {
			res.ProvesStatus = "unsupported"
			return fail("proves predicate %q uses unsupported expression syntax", t.Proves)
		} else if !ok {
			res.ProvesStatus = "false"
			return fail("proves predicate %q evaluated to false", t.Proves)
		} else {
			res.ProvesStatus = "true"
		}
	}

	if opts.Consume && !t.Consumes {
		return fail("cannot consume non-consumable ticket %s (consumes=false)", t.TicketID)
	}
	if t.Consumes {
		if strings.TrimSpace(opts.LedgerPath) == "" {
			return fail("single-use ticket requires --ledger <path>")
		}
		if opts.Consume {
			if err := consumeInLedger(opts.LedgerPath, t.TicketID, now); err != nil {
				return fail("%v", err)
			}
			res.ConsumedNow = true
		} else {
			used, when, err := isConsumedInLedger(opts.LedgerPath, t.TicketID)
			if err != nil {
				return fail("read ledger %s: %v", opts.LedgerPath, err)
			}
			if used {
				return fail("ticket %s was already consumed at %s", t.TicketID, when)
			}
		}
	}

	res.OK = true
	return res
}

type nonceLedger struct {
	Version  int               `json:"version"`
	Consumed map[string]string `json:"consumed"`
}

func resolveLedgerPath(ledgerPath string, createDir bool) (string, error) {
	abs, err := filepath.Abs(ledgerPath)
	if err != nil {
		return "", err
	}
	clean := filepath.Clean(abs)
	parent := filepath.Dir(clean)
	if createDir {
		if err := os.MkdirAll(parent, 0755); err != nil {
			return "", err
		}
	}
	canonParent, err := filepath.EvalSymlinks(parent)
	if err != nil {
		if !createDir && errors.Is(err, os.ErrNotExist) {
			return clean, nil
		}
		return "", err
	}
	canonPath := filepath.Join(filepath.Clean(canonParent), filepath.Base(clean))
	if fi, lerr := os.Lstat(canonPath); lerr == nil {
		if fi.Mode()&os.ModeSymlink != 0 {
			return "", fmt.Errorf("ledger %s must not be a symlink", ledgerPath)
		}
	} else if !errors.Is(lerr, os.ErrNotExist) {
		return "", lerr
	}
	return canonPath, nil
}

func isConsumedInLedger(ledgerPath, ticketID string) (bool, string, error) {
	canonPath, err := resolveLedgerPath(ledgerPath, false)
	if err != nil {
		return false, "", err
	}
	raw, err := os.ReadFile(canonPath)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return false, "", nil
		}
		return false, "", err
	}
	if _, err := rt.ParseStrictJSON(raw); err != nil {
		return false, "", fmt.Errorf("invalid ledger JSON: %w", err)
	}
	var l nonceLedger
	if err := json.Unmarshal(raw, &l); err != nil {
		return false, "", err
	}
	when, ok := l.Consumed[ticketID]
	return ok, when, nil
}

func consumeInLedger(ledgerPath, ticketID string, now time.Time) error {
	canonPath, err := resolveLedgerPath(ledgerPath, true)
	if err != nil {
		return err
	}
	locks, err := rt.AcquireFileLocks([]string{canonPath}, 5*time.Second)
	if err != nil {
		return fmt.Errorf("lock ledger %s: %w", ledgerPath, err)
	}
	defer locks.Release()

	l := nonceLedger{Version: FormatVersion, Consumed: make(map[string]string)}
	if raw, err := os.ReadFile(canonPath); err == nil {
		if _, perr := rt.ParseStrictJSON(raw); perr != nil {
			return fmt.Errorf("invalid ledger JSON: %w", perr)
		}
		if uerr := json.Unmarshal(raw, &l); uerr != nil {
			return fmt.Errorf("decode ledger JSON: %w", uerr)
		}
		if l.Consumed == nil {
			l.Consumed = make(map[string]string)
		}
	} else if !errors.Is(err, os.ErrNotExist) {
		return err
	}
	if when, exists := l.Consumed[ticketID]; exists {
		return fmt.Errorf("ticket %s was already consumed at %s", ticketID, when)
	}
	l.Version = FormatVersion
	l.Consumed[ticketID] = now.UTC().Format(time.RFC3339Nano)
	return writeJSONAtomic(canonPath, &l, 0600)
}

func writeJSONAtomic(outPath string, v any, perm os.FileMode) error {
	abs, err := filepath.Abs(outPath)
	if err != nil {
		return err
	}
	dir := filepath.Dir(abs)
	if err := os.MkdirAll(dir, 0755); err != nil {
		return err
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(v); err != nil {
		return err
	}
	tmp, err := os.CreateTemp(dir, ".probatio-witness-*.tmp")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	cleanup := func() {
		_ = os.Chmod(tmpName, 0600)
		_ = os.Remove(tmpName)
	}
	if _, err := tmp.Write(buf.Bytes()); err != nil {
		_ = tmp.Close()
		cleanup()
		return err
	}
	if err := tmp.Sync(); err != nil {
		_ = tmp.Close()
		cleanup()
		return err
	}
	if err := tmp.Close(); err != nil {
		cleanup()
		return err
	}
	_ = os.Chmod(tmpName, perm)
	if err := os.Rename(tmpName, abs); err != nil {
		// On Windows replacing an existing read-only target fails until writable.
		_ = os.Chmod(abs, 0600)
		if err2 := os.Rename(tmpName, abs); err2 != nil {
			cleanup()
			return err
		}
		_ = os.Chmod(abs, perm)
	}
	return nil
}
