package smt

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"probatio-ire/runtime/rt"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

// LeanBVSolverName is the canonical solver identifier used when discharging QF_BV
// verification conditions with Lean 4's `bv_decide` (LRAT certificate reflection).
const LeanBVSolverName = rt.LeanBVSolverName

// LeanBVTCBNote explicitly documents the trust boundary of `bv_decide`.
const LeanBVTCBNote = "No external SMT solver trust; Lean compiler/runtime remains in TCB via _native.bv_decide axioms when SAT/LRAT reflection is used"

const (
	defaultLeanBVTimeout     = 60 * time.Second
	defaultLeanBVUnitTimeout = 180 * time.Second
)

// LeanBVPhase enumerates the explicit FSM states of a Lean 4 `bv_decide` verification run.
type LeanBVPhase string

const (
	LeanBVIdle           LeanBVPhase = "idle"
	LeanBVRendered       LeanBVPhase = "rendered"
	LeanBVCompiling      LeanBVPhase = "compiling"
	LeanBVCheckingAxioms LeanBVPhase = "checking_axioms"
	LeanBVVerified       LeanBVPhase = "verified"
	LeanBVRefuted        LeanBVPhase = "refuted"
	LeanBVFailed         LeanBVPhase = "failed"
	LeanBVTimedOut       LeanBVPhase = "timed_out"
)

var leanBVTransitions = map[LeanBVPhase][]LeanBVPhase{
	LeanBVIdle:           {LeanBVRendered, LeanBVFailed},
	LeanBVRendered:       {LeanBVCompiling, LeanBVFailed},
	LeanBVCompiling:      {LeanBVCheckingAxioms, LeanBVRefuted, LeanBVTimedOut, LeanBVFailed},
	LeanBVCheckingAxioms: {LeanBVVerified, LeanBVFailed},
	LeanBVVerified:       {},
	LeanBVRefuted:        {},
	LeanBVFailed:         {},
	LeanBVTimedOut:       {},
}

type leanBVMachine struct {
	phase LeanBVPhase
}

func (m *leanBVMachine) transition(next LeanBVPhase) error {
	allowed := leanBVTransitions[m.phase]
	for _, a := range allowed {
		if a == next {
			m.phase = next
			return nil
		}
	}
	return fmt.Errorf("invalid lean-bv FSM transition: %s -> %s", m.phase, next)
}

// IsLeanBVSolver reports whether solverBin selects the Lean 4 `bv_decide` backend.
// Only the exact canonical basename is accepted so version suffixes cannot bypass checks.
func IsLeanBVSolver(solverBin string) bool {
	return rt.IsLeanBVSolver(solverBin)
}

// FindLeanProjectDir locates `formal/lean` containing `lakefile.toml` and `lean-toolchain`.
// PROBATIO_LEAN_DIR overrides discovery when set.
func FindLeanProjectDir() (string, error) {
	if env := strings.TrimSpace(os.Getenv("PROBATIO_LEAN_DIR")); env != "" {
		abs, err := filepath.Abs(env)
		if err != nil {
			return "", fmt.Errorf("resolve PROBATIO_LEAN_DIR %q: %w", env, err)
		}
		if isLeanProjectDir(abs) {
			return abs, nil
		}
		return "", fmt.Errorf("PROBATIO_LEAN_DIR %q does not contain lakefile.toml and lean-toolchain", abs)
	}
	var starts []string
	if wd, err := os.Getwd(); err == nil {
		starts = append(starts, wd)
	}
	if exe, err := os.Executable(); err == nil {
		starts = append(starts, filepath.Dir(exe))
	}
	seen := make(map[string]bool)
	for _, start := range starts {
		dir := start
		for {
			if seen[dir] {
				break
			}
			seen[dir] = true
			cand := filepath.Join(dir, "formal", "lean")
			if isLeanProjectDir(cand) {
				return cand, nil
			}
			parent := filepath.Dir(dir)
			if parent == dir {
				break
			}
			dir = parent
		}
	}
	return "", fmt.Errorf("could not locate formal/lean project directory (set PROBATIO_LEAN_DIR)")
}

func isLeanProjectDir(dir string) bool {
	lf, err := os.Stat(filepath.Join(dir, "lakefile.toml"))
	if err != nil || lf.IsDir() {
		return false
	}
	tc, err := os.Stat(filepath.Join(dir, "lean-toolchain"))
	if err != nil || tc.IsDir() {
		return false
	}
	return true
}

func readLeanToolchain(projectDir string) (string, error) {
	raw, err := os.ReadFile(filepath.Join(projectDir, "lean-toolchain"))
	if err != nil {
		return "", fmt.Errorf("read lean-toolchain: %w", err)
	}
	tc := strings.TrimSpace(string(raw))
	if tc == "" {
		return "", fmt.Errorf("lean-toolchain is empty")
	}
	return tc, nil
}

func readLeanSourceSHA256(projectDir string, elem ...string) (string, error) {
	parts := append([]string{projectDir}, elem...)
	p := filepath.Join(parts...)
	raw, err := os.ReadFile(p)
	if err != nil {
		return "", fmt.Errorf("read %s: %w", filepath.Join(elem...), err)
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

// LeanSupportInfo records the toolchain and SHA-256 digests pinning the
// Lean helper, soundness, and project manifest files used by `lean-bv-decide`.
type LeanSupportInfo struct {
	Toolchain           string
	PreludeSHA256       string
	PreludeCoreSHA256   string
	CoreSoundnessSHA256 string
	LakefileSHA256      string
	LakeManifestSHA256  string
}

func (s LeanSupportInfo) fingerprint() string {
	h := sha256.New()
	for _, p := range []string{s.Toolchain, s.PreludeSHA256, s.PreludeCoreSHA256, s.CoreSoundnessSHA256, s.LakefileSHA256, s.LakeManifestSHA256} {
		fmt.Fprintf(h, "%d:%s\n", len(p), p)
	}
	return hex.EncodeToString(h.Sum(nil))
}

var (
	leanBuiltMu          sync.Mutex
	leanBuiltFingerprint = make(map[string]string)
)

func ensureLeanPreludeBuilt(ctx context.Context, projectDir, lakeBin string, info LeanSupportInfo) error {
	fp := info.fingerprint()
	leanBuiltMu.Lock()
	if leanBuiltFingerprint[projectDir] == fp {
		leanBuiltMu.Unlock()
		return nil
	}
	leanBuiltMu.Unlock()

	outBuf := &lockedCapBuffer{max: 256 * 1024}
	errBuf := &lockedCapBuffer{max: 256 * 1024}
	if err := runManagedProcess(ctx, lakeBin, []string{"build", "Probatio.Prelude"}, projectDir, strings.NewReader(""), outBuf, errBuf); err != nil {
		msg := strings.TrimSpace(outBuf.String() + "\n" + errBuf.String())
		if msg != "" {
			return fmt.Errorf("lake build Probatio.Prelude: %w\n%s", err, msg)
		}
		return fmt.Errorf("lake build Probatio.Prelude: %w", err)
	}
	leanBuiltMu.Lock()
	leanBuiltFingerprint[projectDir] = fp
	leanBuiltMu.Unlock()
	return nil
}

// ReadLeanSupportInfo returns the toolchain and SHA-256 digests pinning the
// Lean helper, soundness, and Lake configuration files used by `lean-bv-decide`.
func ReadLeanSupportInfo(projectDir string) (LeanSupportInfo, error) {
	toolchain, err := readLeanToolchain(projectDir)
	if err != nil {
		return LeanSupportInfo{}, err
	}
	preludeSHA, err := readLeanSourceSHA256(projectDir, "Probatio", "Prelude.lean")
	if err != nil {
		return LeanSupportInfo{}, err
	}
	preludeCoreSHA, err := readLeanSourceSHA256(projectDir, "Probatio", "PreludeCore.lean")
	if err != nil {
		return LeanSupportInfo{}, err
	}
	coreSoundnessSHA, err := readLeanSourceSHA256(projectDir, "Probatio", "CoreBVSoundness.lean")
	if err != nil {
		return LeanSupportInfo{}, err
	}
	lakefileSHA, err := readLeanSourceSHA256(projectDir, "lakefile.toml")
	if err != nil {
		return LeanSupportInfo{}, err
	}
	lakeManifestSHA, err := readLeanSourceSHA256(projectDir, "lake-manifest.json")
	if err != nil {
		return LeanSupportInfo{}, err
	}
	return LeanSupportInfo{
		Toolchain:           toolchain,
		PreludeSHA256:       preludeSHA,
		PreludeCoreSHA256:   preludeCoreSHA,
		CoreSoundnessSHA256: coreSoundnessSHA,
		LakefileSHA256:      lakefileSHA,
		LakeManifestSHA256:  lakeManifestSHA,
	}, nil
}

type bvSort int

const (
	bvSortInvalid bvSort = iota
	bvSortBool
	bvSort64
	bvSort128
)

func (s bvSort) leanType() string {
	switch s {
	case bvSortBool:
		return "Bool"
	case bvSort64:
		return "BitVec 64"
	case bvSort128:
		return "BitVec 128"
	default:
		return ""
	}
}

type leanExpr struct {
	code string
	sort bvSort
}

type leanIdentMap struct {
	toLean map[string]string
	used   map[string]bool
}

func newLeanIdentMap() *leanIdentMap {
	return &leanIdentMap{
		toLean: make(map[string]string),
		used:   make(map[string]bool),
	}
}

var leanReserved = map[string]bool{
	"import": true, "namespace": true, "end": true, "open": true,
	"def": true, "theorem": true, "lemma": true, "axiom": true, "sorry": true, "admit": true,
	"by": true, "let": true, "in": true, "if": true, "then": true, "else": true, "bif": true,
	"match": true, "with": true, "fun": true, "where": true, "have": true, "show": true,
	"return": true, "do": true, "true": true, "false": true, "Type": true, "Prop": true,
	"Bool": true, "BitVec": true, "Int": true, "Nat": true, "String": true,
	"private": true, "public": true, "protected": true, "section": true, "variable": true,
}

func sanitizeLeanIdent(raw string) string {
	var b strings.Builder
	for i := 0; i < len(raw); i++ {
		c := raw[i]
		isAlpha := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
		isDigit := c >= '0' && c <= '9'
		if isAlpha || isDigit || c == '_' {
			b.WriteByte(c)
		} else {
			fmt.Fprintf(&b, "_x%02x_", c)
		}
	}
	s := b.String()
	if s == "" {
		s = "v"
	}
	if s[0] >= '0' && s[0] <= '9' {
		s = "v_" + s
	}
	if leanReserved[s] || strings.HasPrefix(s, "h_") {
		s = "v_" + s
	}
	return s
}

func (m *leanIdentMap) getOrAlloc(smtName string) string {
	if existing, ok := m.toLean[smtName]; ok {
		return existing
	}
	base := sanitizeLeanIdent(smtName)
	cand := base
	for i := 1; m.used[cand]; i++ {
		cand = fmt.Sprintf("%s_%d", base, i)
	}
	m.used[cand] = true
	m.toLean[smtName] = cand
	return cand
}

type leanDecl struct {
	smtName  string
	leanName string
	sort     bvSort
}

type leanTranslateCtx struct {
	idents      *leanIdentMap
	sorts       map[string]bvSort
	decls       []leanDecl
	usedHelpers map[string]bool
}

func newLeanTranslateCtx() *leanTranslateCtx {
	return &leanTranslateCtx{
		idents:      newLeanIdentMap(),
		sorts:       make(map[string]bvSort),
		usedHelpers: make(map[string]bool),
	}
}

func parseSMTSort(raw string) (bvSort, error) {
	s := strings.TrimSpace(raw)
	if s == "Bool" {
		return bvSortBool, nil
	}
	parts, err := splitTopLevelSexpsStrict(s)
	if err != nil {
		return bvSortInvalid, fmt.Errorf("malformed SMT sort %q: %w", s, err)
	}
	if len(parts) == 3 && parts[0] == "_" && parts[1] == "BitVec" {
		switch parts[2] {
		case "64":
			return bvSort64, nil
		case "128":
			return bvSort128, nil
		default:
			return bvSortInvalid, fmt.Errorf("unsupported BitVec width %q (only 64 and 128 are supported)", parts[2])
		}
	}
	return bvSortInvalid, fmt.Errorf("unsupported SMT sort %q for lean-bv-decide", s)
}

var reservedLeanPreludeSymbols = map[string]bool{
	"min_i64_128": true, "max_i64_128": true, "in_i64": true, "sext64": true,
	"add_ok": true, "sub_ok": true, "mul_ok": true, "neg_ok": true, "div_ok": true, "mod_ok": true,
	"minI64_128": true, "maxI64_128": true, "minI64Int": true, "maxI64Int": true, "inI64Int": true,
	"inI64": true, "addOk": true, "subOk": true, "mulOk": true, "negOk": true, "divOk": true, "modOk": true,
	"smtSdiv": true, "smtSrem": true,
	"true": true, "false": true,
}

func (c *leanTranslateCtx) parseDeclareConst(stmt string) error {
	parts, err := splitTopLevelSexpsStrict(stmt)
	if err != nil {
		return fmt.Errorf("malformed declaration %q: %w", stmt, err)
	}
	if len(parts) != 3 || parts[0] != "declare-const" {
		return fmt.Errorf("unsupported declaration %q", stmt)
	}
	name := parts[1]
	if reservedLeanPreludeSymbols[name] {
		return fmt.Errorf("declare-const %q collides with reserved prelude symbol", name)
	}
	sort, err := parseSMTSort(parts[2])
	if err != nil {
		return fmt.Errorf("declare-const %s: %w", name, err)
	}
	if _, dup := c.sorts[name]; dup {
		return fmt.Errorf("duplicate declare-const %q", name)
	}
	leanName := c.idents.getOrAlloc(name)
	c.sorts[name] = sort
	c.decls = append(c.decls, leanDecl{smtName: name, leanName: leanName, sort: sort})
	return nil
}

func (c *leanTranslateCtx) parseAssert(stmt string) (leanExpr, error) {
	parts, err := splitTopLevelSexpsStrict(stmt)
	if err != nil {
		return leanExpr{}, fmt.Errorf("malformed assertion %q: %w", stmt, err)
	}
	if len(parts) != 2 || parts[0] != "assert" {
		return leanExpr{}, fmt.Errorf("unsupported assertion %q", stmt)
	}
	expr, err := c.translateExpr(parts[1])
	if err != nil {
		return leanExpr{}, err
	}
	if expr.sort != bvSortBool {
		return leanExpr{}, fmt.Errorf("assertion expression must be Bool, got %s", expr.sort.leanType())
	}
	return expr, nil
}

var leanDecBVRe = regexp.MustCompile(`^[0-9]+$`)

// leanHelperDirectDeps is the single source of truth for Probatio.Prelude helper dependencies.
// Transitive helper expansion is derived from this map via markHelper.
var leanHelperDirectDeps = map[string][]string{
	"addOk":      {"inI64", "sext64"},
	"subOk":      {"inI64", "sext64"},
	"mulOk":      {"inI64", "sext64"},
	"modOk":      {"divOk"},
	"inI64":      {"minI64_128", "maxI64_128"},
	"negOk":      nil,
	"divOk":      nil,
	"sext64":     nil,
	"minI64_128": nil,
	"maxI64_128": nil,
	"smtSdiv":    nil,
	"smtSrem":    nil,
}

func (c *leanTranslateCtx) markHelper(name string) {
	if name == "" || c.usedHelpers[name] {
		return
	}
	c.usedHelpers[name] = true
	for _, dep := range leanHelperDirectDeps[name] {
		c.markHelper(dep)
	}
}

type leanUnaryOpSpec struct {
	argSort   bvSort
	anyBV     bool
	retSort   bvSort // bvSortInvalid means preserve arg sort
	helper    string
	template  string
	errTarget string
}

type leanBinaryOpSpec struct {
	argSort   bvSort
	anyBV     bool
	matchSame bool
	retSort   bvSort // bvSortInvalid means preserve arg sort
	helper    string
	template  string // formatted with (a, b) or (b, a) when swapArgs is true
	swapArgs  bool
	errTarget string
}

var leanUnaryOps = map[string]leanUnaryOpSpec{
	"sext64": {argSort: bvSort64, retSort: bvSort128, helper: "sext64", template: "(Probatio.Prelude.sext64 %s)", errTarget: "BitVec 64"},
	"in_i64": {argSort: bvSort128, retSort: bvSortBool, helper: "inI64", template: "(Probatio.Prelude.inI64 %s)", errTarget: "BitVec 128"},
	"neg_ok": {argSort: bvSort64, retSort: bvSortBool, helper: "negOk", template: "(Probatio.Prelude.negOk %s)", errTarget: "BitVec 64"},
	"bvneg":  {anyBV: true, retSort: bvSortInvalid, template: "(- %s)", errTarget: "BitVec"},
	"not":    {argSort: bvSortBool, retSort: bvSortBool, template: "(!%s)", errTarget: "Bool"},
}

var leanBinaryOps = map[string]leanBinaryOpSpec{
	"add_ok": {argSort: bvSort64, retSort: bvSortBool, helper: "addOk", template: "(Probatio.Prelude.addOk %s %s)", errTarget: "(BitVec 64, BitVec 64)"},
	"sub_ok": {argSort: bvSort64, retSort: bvSortBool, helper: "subOk", template: "(Probatio.Prelude.subOk %s %s)", errTarget: "(BitVec 64, BitVec 64)"},
	"mul_ok": {argSort: bvSort64, retSort: bvSortBool, helper: "mulOk", template: "(Probatio.Prelude.mulOk %s %s)", errTarget: "(BitVec 64, BitVec 64)"},
	"div_ok": {argSort: bvSort64, retSort: bvSortBool, helper: "divOk", template: "(Probatio.Prelude.divOk %s %s)", errTarget: "(BitVec 64, BitVec 64)"},
	"mod_ok": {argSort: bvSort64, retSort: bvSortBool, helper: "modOk", template: "(Probatio.Prelude.modOk %s %s)", errTarget: "(BitVec 64, BitVec 64)"},
	"bvadd":  {anyBV: true, matchSame: true, retSort: bvSortInvalid, template: "(%s + %s)", errTarget: "matching BitVec args"},
	"bvsub":  {anyBV: true, matchSame: true, retSort: bvSortInvalid, template: "(%s - %s)", errTarget: "matching BitVec args"},
	"bvmul":  {anyBV: true, matchSame: true, retSort: bvSortInvalid, template: "(%s * %s)", errTarget: "matching BitVec args"},
	"bvsdiv": {argSort: bvSort64, retSort: bvSort64, helper: "smtSdiv", template: "(Probatio.Prelude.smtSdiv %s %s)", errTarget: "(BitVec 64, BitVec 64)"},
	"bvsrem": {argSort: bvSort64, retSort: bvSort64, helper: "smtSrem", template: "(Probatio.Prelude.smtSrem %s %s)", errTarget: "(BitVec 64, BitVec 64)"},
	"bvslt":  {anyBV: true, matchSame: true, retSort: bvSortBool, template: "(BitVec.slt %s %s)", errTarget: "matching BitVec args"},
	"bvsle":  {anyBV: true, matchSame: true, retSort: bvSortBool, template: "(BitVec.sle %s %s)", errTarget: "matching BitVec args"},
	"bvsgt":  {anyBV: true, matchSame: true, retSort: bvSortBool, template: "(BitVec.slt %s %s)", swapArgs: true, errTarget: "matching BitVec args"},
	"bvsge":  {anyBV: true, matchSame: true, retSort: bvSortBool, template: "(BitVec.sle %s %s)", swapArgs: true, errTarget: "matching BitVec args"},
	"=":      {matchSame: true, retSort: bvSortBool, template: "(%s == %s)", errTarget: "matching supported sorts"},
}

func isBVSort(s bvSort) bool {
	return s == bvSort64 || s == bvSort128
}

func (c *leanTranslateCtx) translateExactArgs(head string, args []string, want int) ([]leanExpr, error) {
	if len(args) != want {
		return nil, fmt.Errorf("%s expects %d arg(s), got %d", head, want, len(args))
	}
	out := make([]leanExpr, want)
	for i, raw := range args {
		ex, err := c.translateExpr(raw)
		if err != nil {
			return nil, err
		}
		out[i] = ex
	}
	return out, nil
}

func (c *leanTranslateCtx) translateMinBoolArgs(head string, args []string, min int) ([]leanExpr, error) {
	if len(args) < min {
		return nil, fmt.Errorf("%s expects at least %d arg(s), got %d", head, min, len(args))
	}
	out := make([]leanExpr, len(args))
	for i, raw := range args {
		ex, err := c.translateExpr(raw)
		if err != nil {
			return nil, err
		}
		if ex.sort != bvSortBool {
			return nil, fmt.Errorf("%s arg %d expects Bool, got %s", head, i, ex.sort.leanType())
		}
		out[i] = ex
	}
	return out, nil
}

func (c *leanTranslateCtx) translateAtom(s string) (leanExpr, error) {
	switch s {
	case "true":
		return leanExpr{code: "true", sort: bvSortBool}, nil
	case "false":
		return leanExpr{code: "false", sort: bvSortBool}, nil
	case "min_i64_128":
		c.markHelper("minI64_128")
		return leanExpr{code: "minI64_128", sort: bvSort128}, nil
	case "max_i64_128":
		c.markHelper("maxI64_128")
		return leanExpr{code: "maxI64_128", sort: bvSort128}, nil
	}
	if strings.HasPrefix(s, "#x") || strings.HasPrefix(s, "#X") {
		hexBody := s[2:]
		if len(hexBody) == 16 {
			if _, err := strconv.ParseUint(hexBody, 16, 64); err != nil {
				return leanExpr{}, fmt.Errorf("invalid 64-bit hex literal %q: %w", s, err)
			}
			return leanExpr{code: fmt.Sprintf("0x%s#64", strings.ToLower(hexBody)), sort: bvSort64}, nil
		}
		if len(hexBody) == 32 {
			for i := 0; i < len(hexBody); i++ {
				ch := hexBody[i]
				if !((ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F')) {
					return leanExpr{}, fmt.Errorf("invalid 128-bit hex literal %q", s)
				}
			}
			return leanExpr{code: fmt.Sprintf("0x%s#128", strings.ToLower(hexBody)), sort: bvSort128}, nil
		}
		return leanExpr{}, fmt.Errorf("unsupported hex bitvector literal width for %q", s)
	}
	if strings.HasPrefix(s, "#b") || strings.HasPrefix(s, "#B") {
		binBody := s[2:]
		for i := 0; i < len(binBody); i++ {
			if binBody[i] != '0' && binBody[i] != '1' {
				return leanExpr{}, fmt.Errorf("invalid binary bitvector literal %q", s)
			}
		}
		switch len(binBody) {
		case 64:
			return leanExpr{code: fmt.Sprintf("0b%s#64", binBody), sort: bvSort64}, nil
		case 128:
			return leanExpr{code: fmt.Sprintf("0b%s#128", binBody), sort: bvSort128}, nil
		default:
			return leanExpr{}, fmt.Errorf("unsupported binary bitvector literal width %d for %q", len(binBody), s)
		}
	}
	sort, ok := c.sorts[s]
	if !ok {
		return leanExpr{}, fmt.Errorf("unknown SMT symbol %q", s)
	}
	return leanExpr{code: c.idents.getOrAlloc(s), sort: sort}, nil
}

func (c *leanTranslateCtx) translateUnarySpec(head string, spec leanUnaryOpSpec, args []string) (leanExpr, error) {
	xs, err := c.translateExactArgs(head, args, 1)
	if err != nil {
		return leanExpr{}, err
	}
	a := xs[0]
	if spec.anyBV {
		if !isBVSort(a.sort) {
			return leanExpr{}, fmt.Errorf("%s expects %s, got %s", head, spec.errTarget, a.sort.leanType())
		}
	} else if a.sort != spec.argSort {
		return leanExpr{}, fmt.Errorf("%s expects %s, got %s", head, spec.errTarget, a.sort.leanType())
	}
	c.markHelper(spec.helper)
	ret := spec.retSort
	if ret == bvSortInvalid {
		ret = a.sort
	}
	return leanExpr{code: fmt.Sprintf(spec.template, a.code), sort: ret}, nil
}

func (c *leanTranslateCtx) translateBinarySpec(head string, spec leanBinaryOpSpec, args []string) (leanExpr, error) {
	xs, err := c.translateExactArgs(head, args, 2)
	if err != nil {
		return leanExpr{}, err
	}
	a, b := xs[0], xs[1]
	valid := true
	if spec.anyBV {
		valid = isBVSort(a.sort) && (!spec.matchSame || a.sort == b.sort)
	} else if spec.matchSame {
		valid = a.sort == b.sort && a.sort != bvSortInvalid
	} else {
		valid = a.sort == spec.argSort && b.sort == spec.argSort
	}
	if !valid {
		return leanExpr{}, fmt.Errorf("%s expects %s, got (%s, %s)", head, spec.errTarget, a.sort.leanType(), b.sort.leanType())
	}
	c.markHelper(spec.helper)
	ret := spec.retSort
	if ret == bvSortInvalid {
		ret = a.sort
	}
	lhs, rhs := a.code, b.code
	if spec.swapArgs {
		lhs, rhs = rhs, lhs
	}
	return leanExpr{code: fmt.Sprintf(spec.template, lhs, rhs), sort: ret}, nil
}

func (c *leanTranslateCtx) translateExpr(raw string) (leanExpr, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return leanExpr{}, fmt.Errorf("empty SMT expression")
	}
	if !strings.HasPrefix(s, "(") {
		return c.translateAtom(s)
	}

	parts, err := splitTopLevelSexpsStrict(s)
	if err != nil {
		return leanExpr{}, fmt.Errorf("malformed SMT list expression %q: %w", s, err)
	}
	if len(parts) == 0 {
		return leanExpr{}, fmt.Errorf("empty SMT list expression %q", s)
	}
	head := parts[0]
	args := parts[1:]

	// Indexed literal (_ bvN W)
	if head == "_" && len(args) == 2 && strings.HasPrefix(args[0], "bv") {
		dec := strings.TrimPrefix(args[0], "bv")
		if !leanDecBVRe.MatchString(dec) {
			return leanExpr{}, fmt.Errorf("invalid indexed bitvector literal %q", s)
		}
		switch args[1] {
		case "64":
			return leanExpr{code: fmt.Sprintf("(BitVec.ofNat 64 %s)", dec), sort: bvSort64}, nil
		case "128":
			return leanExpr{code: fmt.Sprintf("(BitVec.ofNat 128 %s)", dec), sort: bvSort128}, nil
		default:
			return leanExpr{}, fmt.Errorf("unsupported indexed bitvector width %q", args[1])
		}
	}

	// Indexed operator ((_ sign_extend 64) x)
	if strings.HasPrefix(head, "(") {
		opParts, opErr := splitTopLevelSexpsStrict(head)
		if opErr != nil {
			return leanExpr{}, fmt.Errorf("malformed indexed SMT operator %q: %w", head, opErr)
		}
		if len(opParts) == 3 && opParts[0] == "_" && opParts[1] == "sign_extend" && opParts[2] == "64" && len(args) == 1 {
			xs, err := c.translateExactArgs(head, args, 1)
			if err != nil {
				return leanExpr{}, err
			}
			if xs[0].sort != bvSort64 {
				return leanExpr{}, fmt.Errorf("sign_extend 64 expects BitVec 64, got %s", xs[0].sort.leanType())
			}
			return leanExpr{code: fmt.Sprintf("(%s.signExtend 128)", xs[0].code), sort: bvSort128}, nil
		}
		return leanExpr{}, fmt.Errorf("unsupported indexed SMT operator %q", head)
	}

	if spec, ok := leanUnaryOps[head]; ok {
		return c.translateUnarySpec(head, spec, args)
	}
	if spec, ok := leanBinaryOps[head]; ok {
		return c.translateBinarySpec(head, spec, args)
	}

	switch head {
	case "and", "or":
		xs, err := c.translateMinBoolArgs(head, args, 1)
		if err != nil {
			return leanExpr{}, err
		}
		if len(xs) == 1 {
			return xs[0], nil
		}
		op := "&&"
		if head == "or" {
			op = "||"
		}
		codes := make([]string, len(xs))
		for i, x := range xs {
			codes[i] = x.code
		}
		return leanExpr{code: "(" + strings.Join(codes, " "+op+" ") + ")", sort: bvSortBool}, nil
	case "=>":
		xs, err := c.translateMinBoolArgs(head, args, 2)
		if err != nil {
			return leanExpr{}, err
		}
		acc := xs[len(xs)-1].code
		for i := len(xs) - 2; i >= 0; i-- {
			acc = fmt.Sprintf("((!%s) || %s)", xs[i].code, acc)
		}
		return leanExpr{code: acc, sort: bvSortBool}, nil
	case "ite":
		xs, err := c.translateExactArgs(head, args, 3)
		if err != nil {
			return leanExpr{}, err
		}
		if xs[0].sort != bvSortBool {
			return leanExpr{}, fmt.Errorf("ite condition expects Bool, got %s", xs[0].sort.leanType())
		}
		if xs[1].sort != xs[2].sort || xs[1].sort == bvSortInvalid {
			return leanExpr{}, fmt.Errorf("ite branches must share sort, got (%s, %s)", xs[1].sort.leanType(), xs[2].sort.leanType())
		}
		return leanExpr{code: fmt.Sprintf("(bif %s then %s else %s)", xs[0].code, xs[1].code, xs[2].code), sort: xs[1].sort}, nil
	}
	return leanExpr{}, fmt.Errorf("unsupported SMT operator %q for lean-bv-decide", head)
}

func sortedHelperNames(set map[string]bool) []string {
	if len(set) == 0 {
		return nil
	}
	order := []string{"addOk", "subOk", "mulOk", "negOk", "divOk", "modOk", "inI64", "sext64", "minI64_128", "maxI64_128", "smtSdiv", "smtSrem"}
	var out []string
	for _, k := range order {
		if set[k] {
			out = append(out, k)
		}
	}
	return out
}

func leanTheoremName(idx int, vcID string, single bool) string {
	if single {
		// Keep single-VC theorem names invariant to VC ID renumbering so
		// `lean_vc_file_sha256` matches Pass 2 multiset matching in proof_lock_verify.go.
		return "vc_0"
	}
	return fmt.Sprintf("vc_%d_%s", idx, sanitizeLeanIdent(vcID))
}

// RenderLeanBVFile translates a QF_BV FuncUnit and selected VCs into a standalone
// Lean 4 source file verified by `bv_decide` with `#print axioms` checks.
func RenderLeanBVFile(u *FuncUnit, vcs []VC) (src string, thmNames []string, shaHex string, err error) {
	if u == nil {
		return "", nil, "", fmt.Errorf("nil FuncUnit")
	}
	if !u.Supported {
		return "", nil, "", fmt.Errorf("unsupported FuncUnit %q", u.Name)
	}
	if u.Logic != "" && u.Logic != "QF_BV" {
		return "", nil, "", fmt.Errorf("lean-bv-decide only supports QF_BV (got %q)", u.Logic)
	}
	if len(vcs) == 0 {
		return "", nil, "", fmt.Errorf("no VCs to render")
	}
	ctx := newLeanTranslateCtx()
	for _, d := range u.Decls {
		if err := ctx.parseDeclareConst(d); err != nil {
			return "", nil, "", fmt.Errorf("func %s decl: %w", u.Name, err)
		}
	}
	assumps := make([]leanExpr, 0, len(u.Assumptions))
	for _, a := range u.Assumptions {
		ex, err := ctx.parseAssert(a)
		if err != nil {
			return "", nil, "", fmt.Errorf("func %s assumption: %w", u.Name, err)
		}
		assumps = append(assumps, ex)
	}
	var b strings.Builder
	b.WriteString("import Std.Tactic.BVDecide\n")
	b.WriteString("import Probatio.Prelude\n\n")
	b.WriteString("open Probatio.Prelude\n\n")

	thmNames = make([]string, 0, len(vcs))
	for i, vc := range vcs {
		savedHelpers := make(map[string]bool, len(ctx.usedHelpers))
		for k, v := range ctx.usedHelpers {
			savedHelpers[k] = v
		}
		goal, err := ctx.translateExpr(vc.Formula)
		if err != nil {
			return "", nil, "", fmt.Errorf("func %s vc %s: %w", u.Name, vc.ID, err)
		}
		if goal.sort != bvSortBool {
			return "", nil, "", fmt.Errorf("func %s vc %s must be Bool, got %s", u.Name, vc.ID, goal.sort.leanType())
		}
		thm := leanTheoremName(i, vc.ID, len(vcs) == 1)
		thmNames = append(thmNames, thm)
		fmt.Fprintf(&b, "theorem %s", thm)
		for _, d := range ctx.decls {
			fmt.Fprintf(&b, " (%s : %s)", d.leanName, d.sort.leanType())
		}
		for ai, a := range assumps {
			fmt.Fprintf(&b, " (h_%d : %s = true)", ai, a.code)
		}
		fmt.Fprintf(&b, " : %s = true := by\n", goal.code)
		helpers := sortedHelperNames(ctx.usedHelpers)
		if len(helpers) > 0 {
			qualified := make([]string, len(helpers))
			for hi, hn := range helpers {
				qualified[hi] = "Probatio.Prelude." + hn
			}
			fmt.Fprintf(&b, "  unfold %s at *\n", strings.Join(qualified, " "))
		}
		b.WriteString("  bv_decide\n\n")
		fmt.Fprintf(&b, "#print axioms %s\n\n", thm)
		ctx.usedHelpers = savedHelpers
	}
	src = b.String()
	sum := sha256.Sum256([]byte(src))
	return src, thmNames, hex.EncodeToString(sum[:]), nil
}

// ParseAndValidateLeanAxioms parses `#print axioms <thm>` lines from Lean stdout
// and rejects missing reports, sorryAx, Lean.ofReduceBool, Lean.trustCompiler,
// and any axiom outside standard {propext, Classical.choice, Quot.sound} or
// `<thm>._native.bv_decide.ax_<...>`.
func ParseAndValidateLeanAxioms(stdout string, expectedThms []string, allowNativeBVDecide bool) (map[string][]string, []string, error) {
	depsRe := regexp.MustCompile(`(?m)^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]`)
	noneRe := regexp.MustCompile(`(?m)^'([^']+)'\s+does not depend on any axioms`)
	parsed := make(map[string][]string, len(expectedThms))
	seen := make(map[string]bool, len(expectedThms))
	for _, m := range depsRe.FindAllStringSubmatch(stdout, -1) {
		name := strings.TrimSpace(m[1])
		if seen[name] {
			return nil, nil, fmt.Errorf("duplicate `#print axioms` output for theorem %q", name)
		}
		seen[name] = true
		body := strings.TrimSpace(m[2])
		if body == "" {
			parsed[name] = []string{}
			continue
		}
		parts := strings.Split(body, ",")
		var axs []string
		for _, p := range parts {
			ax := strings.TrimSpace(p)
			if ax != "" {
				axs = append(axs, ax)
			}
		}
		parsed[name] = axs
	}
	for _, m := range noneRe.FindAllStringSubmatch(stdout, -1) {
		name := strings.TrimSpace(m[1])
		if seen[name] {
			return nil, nil, fmt.Errorf("duplicate `#print axioms` output for theorem %q", name)
		}
		seen[name] = true
		parsed[name] = []string{}
	}

	categories := make(map[string]bool)
	for _, thm := range expectedThms {
		axs, ok := parsed[thm]
		if !ok {
			return nil, nil, fmt.Errorf("missing `#print axioms` output for theorem %q", thm)
		}
		for _, ax := range axs {
			cat, err := classifyAllowedLeanAxiom(thm, ax, allowNativeBVDecide)
			if err != nil {
				return nil, nil, fmt.Errorf("theorem %q: %w", thm, err)
			}
			categories[cat] = true
		}
	}
	summary := make([]string, 0, len(categories))
	for k := range categories {
		summary = append(summary, k)
	}
	sort.Strings(summary)
	return parsed, summary, nil
}

var nativeBVDecideAxRe = regexp.MustCompile(`^([A-Za-z0-9_.]+)\._native\.bv_decide\.ax_[0-9]+(?:_[0-9]+)*$`)

func classifyAllowedLeanAxiom(thm, ax string, allowNativeBVDecide bool) (string, error) {
	switch ax {
	case "propext", "Classical.choice", "Quot.sound":
		return ax, nil
	case "sorryAx":
		return "", fmt.Errorf("forbidden axiom %q (incomplete proof)", ax)
	case "Lean.ofReduceBool", "Lean.trustCompiler":
		return "", fmt.Errorf("forbidden compiler trust axiom %q", ax)
	}
	if m := nativeBVDecideAxRe.FindStringSubmatch(ax); m != nil {
		if !allowNativeBVDecide {
			return "", fmt.Errorf("disallowed native bv_decide axiom %q in pure-kernel target", ax)
		}
		owner := m[1]
		if owner == thm {
			return "_native.bv_decide", nil
		}
		return "", fmt.Errorf("mismatched bv_decide axiom owner %q for theorem %q", owner, thm)
	}
	return "", fmt.Errorf("disallowed axiom %q", ax)
}

// ValidateLeanAxiomCategoryList validates normalized axiom category names stored
// in proof.lock.json (`lean_proof.axioms`).
func ValidateLeanAxiomCategoryList(cats []string, allowNativeBVDecide bool) error {
	return rt.ValidateLeanAxiomCategoryList(cats, allowNativeBVDecide)
}

func runLeanBVFile(ctx context.Context, projectDir string, src string, thms []string) (phase LeanBVPhase, axioms []string, detail string) {
	fsm := &leanBVMachine{phase: LeanBVIdle}
	step := func(next LeanBVPhase, msg string) (LeanBVPhase, []string, string) {
		if err := fsm.transition(next); err != nil {
			return LeanBVFailed, nil, fmt.Sprintf("%s (%v)", msg, err)
		}
		return fsm.phase, nil, msg
	}
	if err := fsm.transition(LeanBVRendered); err != nil {
		return LeanBVFailed, nil, err.Error()
	}
	lakeBin, err := exec.LookPath("lake")
	if err != nil {
		return step(LeanBVFailed, "lake binary not found in PATH: "+err.Error())
	}
	tmpDir, err := os.MkdirTemp("", "probatio-lean-bv-*")
	if err != nil {
		return step(LeanBVFailed, "create temp dir: "+err.Error())
	}
	defer func() { _ = os.RemoveAll(tmpDir) }()

	leanFile := filepath.Join(tmpDir, "CheckVC.lean")
	if err := os.WriteFile(leanFile, []byte(strings.ReplaceAll(src, "\r\n", "\n")), 0600); err != nil {
		return step(LeanBVFailed, "write temp lean file: "+err.Error())
	}

	if err := fsm.transition(LeanBVCompiling); err != nil {
		return LeanBVFailed, nil, err.Error()
	}
	rctx, cancel := context.WithTimeout(ctx, defaultLeanBVTimeout)
	defer cancel()

	outBuf := &lockedCapBuffer{max: 1024 * 1024}
	errBuf := &lockedCapBuffer{max: 1024 * 1024}
	runErr := runManagedProcess(rctx, lakeBin, []string{"env", "lean", leanFile}, projectDir, strings.NewReader(""), outBuf, errBuf)

	combinedOut := outBuf.String()
	combinedErr := errBuf.String()
	combined := combinedOut
	if combinedErr != "" {
		if combined != "" {
			combined += "\n"
		}
		combined += combinedErr
	}

	if outBuf.Truncated() || errBuf.Truncated() {
		return step(LeanBVFailed, "lean bv_decide output exceeded capture limit (truncated)")
	}
	if errors.Is(rctx.Err(), context.DeadlineExceeded) {
		return step(LeanBVTimedOut, fmt.Sprintf("lean bv_decide timed out after %s", defaultLeanBVTimeout))
	}
	if errors.Is(rctx.Err(), context.Canceled) {
		return step(LeanBVFailed, "lean bv_decide canceled")
	}
	if runErr != nil {
		low := strings.ToLower(combined)
		if strings.Contains(low, "the prover found a counterexample") && !strings.Contains(low, "potentially spurious counterexample") {
			return step(LeanBVRefuted, strings.TrimSpace(combined))
		}
		return step(LeanBVFailed, fmt.Sprintf("lean bv_decide failed: %v\n%s", runErr, strings.TrimSpace(combined)))
	}
	if err := fsm.transition(LeanBVCheckingAxioms); err != nil {
		return LeanBVFailed, nil, err.Error()
	}
	_, cats, axErr := ParseAndValidateLeanAxioms(combinedOut, thms, true)
	if axErr != nil {
		return step(LeanBVFailed, "axiom check failed: "+axErr.Error())
	}
	if err := fsm.transition(LeanBVVerified); err != nil {
		return LeanBVFailed, nil, err.Error()
	}
	return fsm.phase, cats, ""
}

func extractLeanCounterexample(detail string) map[string]string {
	ce := make(map[string]string)
	inAssignment := false
	lines := strings.Split(detail, "\n")
	for _, line := range lines {
		trim := strings.TrimSpace(line)
		low := strings.ToLower(trim)
		if strings.Contains(low, "consider the following assignment:") {
			inAssignment = true
			continue
		}
		if !inAssignment {
			continue
		}
		if trim == "" || strings.HasPrefix(trim, "error:") || strings.HasPrefix(trim, "warning:") {
			break
		}
		if strings.HasPrefix(trim, "h_") {
			continue
		}
		lhs, rhs, ok := strings.Cut(trim, "=")
		if !ok {
			break
		}
		lhs = strings.TrimSpace(lhs)
		rhs = strings.TrimSpace(rhs)
		if lhs == "" || rhs == "" || strings.ContainsAny(lhs, " \t()") {
			continue
		}
		ce[lhs] = rhs
	}
	if len(ce) == 0 {
		return nil
	}
	return ce
}

// CheckUnitLeanBV verifies all QF_BV VCs in u using Lean 4's `bv_decide`.
// It attempts a single batched Lean invocation per FuncUnit first, then falls
// back to per-VC checking when a batch may contain a mix of proved/refuted VCs.
func CheckUnitLeanBV(ctx context.Context, u *FuncUnit) FuncResult {
	res := FuncResult{
		Name:      u.Name,
		Supported: u.Supported,
		VCCount:   len(u.VCs),
	}
	if !u.Supported {
		res.Status = "UNVERIFIED"
		res.Reasons = append([]string(nil), u.Reasons...)
		return res
	}
	if u.Logic != "" && u.Logic != "QF_BV" {
		res.Status = "UNVERIFIED"
		res.Reasons = []string{fmt.Sprintf("lean-bv-decide only supports QF_BV (got %s)", u.Logic)}
		return res
	}
	if len(u.VCs) == 0 {
		res.Status = "PROVED"
		return res
	}
	projectDir, err := FindLeanProjectDir()
	if err != nil {
		res.Status = "UNVERIFIED"
		res.Reasons = []string{err.Error()}
		return res
	}
	supportInfo, err := ReadLeanSupportInfo(projectDir)
	if err != nil {
		res.Status = "UNVERIFIED"
		res.Reasons = []string{err.Error()}
		return res
	}
	res.SolverVersion = supportInfo.Toolchain
	res.SolverFlags = []string{"env", "lean", "bv_decide"}
	res.LeanToolchain = supportInfo.Toolchain

	uctx, ucancel := context.WithTimeout(ctx, defaultLeanBVUnitTimeout)
	defer ucancel()

	lakeBin, err := exec.LookPath("lake")
	if err != nil {
		res.Status = "UNVERIFIED"
		res.Reasons = []string{"lake binary not found in PATH: " + err.Error()}
		return res
	}
	if err := ensureLeanPreludeBuilt(uctx, projectDir, lakeBin, supportInfo); err != nil {
		res.Status = "UNVERIFIED"
		res.Reasons = []string{err.Error()}
		return res
	}

	// Fast path: batch all VCs of the unit into a single Lean invocation.
	var batchDetail string
	if len(u.VCs) > 1 {
		src, thms, _, rerr := RenderLeanBVFile(u, u.VCs)
		if rerr != nil {
			res.Status = "UNVERIFIED"
			res.Reasons = []string{"batch VC render failed: " + rerr.Error()}
			return res
		}
		phase, cats, detail := runLeanBVFile(uctx, projectDir, src, thms)
		if phase == LeanBVVerified {
			res.Status = "PROVED"
			res.LeanAxioms = cats
			for _, vc := range u.VCs {
				_, _, singleSHA, serr := RenderLeanBVFile(u, []VC{vc})
				if serr != nil {
					res.Status = "UNVERIFIED"
					res.Reasons = []string{"single VC render failed: " + serr.Error()}
					return res
				}
				res.Results = append(res.Results, VCResult{
					ID:               vc.ID,
					Kind:             vc.Kind,
					Op:               vc.Op,
					File:             vc.File,
					Line:             vc.Line,
					Status:           "PROVED",
					LeanVCFileSHA256: singleSHA,
					LeanAxioms:       cats,
				})
			}
			return res
		}
		batchDetail = detail
		if errors.Is(uctx.Err(), context.DeadlineExceeded) || errors.Is(uctx.Err(), context.Canceled) || strings.HasPrefix(detail, "lake binary not found") {
			res.Status = "UNVERIFIED"
			res.Reasons = []string{detail}
			return res
		}
	}

	// Per-VC fallback (also used when len(u.VCs) == 1).
	allCats := make(map[string]bool)
	overall := "PROVED"
	for _, vc := range u.VCs {
		if uctx.Err() != nil {
			if overall == "PROVED" {
				overall = "UNVERIFIED"
			}
			res.Reasons = append(res.Reasons, fmt.Sprintf("lean-bv-decide unit budget exhausted: %v", uctx.Err()))
			break
		}
		vr := VCResult{
			ID:   vc.ID,
			Kind: vc.Kind,
			Op:   vc.Op,
			File: vc.File,
			Line: vc.Line,
		}
		src, thms, shaHex, rerr := RenderLeanBVFile(u, []VC{vc})
		if rerr != nil {
			vr.Status = "UNVERIFIED"
			vr.Detail = rerr.Error()
			if overall == "PROVED" {
				overall = "UNVERIFIED"
			}
			res.Results = append(res.Results, vr)
			continue
		}
		vr.LeanVCFileSHA256 = shaHex
		phase, cats, detail := runLeanBVFile(uctx, projectDir, src, thms)
		switch phase {
		case LeanBVVerified:
			vr.Status = "PROVED"
			vr.LeanAxioms = cats
			for _, c := range cats {
				allCats[c] = true
			}
		case LeanBVRefuted:
			vr.Status = "COUNTEREXAMPLE"
			vr.Detail = detail
			vr.Counterexample = extractLeanCounterexample(detail)
			overall = "COUNTEREXAMPLE"
		default:
			vr.Status = "UNVERIFIED"
			if detail == "" && batchDetail != "" {
				vr.Detail = batchDetail
			} else {
				vr.Detail = detail
			}
			if overall == "PROVED" {
				overall = "UNVERIFIED"
			}
		}
		res.Results = append(res.Results, vr)
	}
	res.Status = overall
	if overall == "UNVERIFIED" && batchDetail != "" && len(res.Reasons) == 0 {
		res.Reasons = []string{"batch fallback triggered: " + batchDetail}
	}
	if len(allCats) > 0 {
		res.LeanAxioms = make([]string, 0, len(allCats))
		for k := range allCats {
			res.LeanAxioms = append(res.LeanAxioms, k)
		}
		sort.Strings(res.LeanAxioms)
	}
	return res
}
