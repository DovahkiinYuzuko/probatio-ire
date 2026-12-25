// Command probatio-verify independently inspects an emitted Probatio Ire Go
// module directory against a strict manifest.json contract using Go's standard
// go/parser, go/ast, and go/types packages together with probatio-ire/runtime,
// probatio-ire/runtime/rt, and probatio-ire/puritycore (opt-in --purity-lock).
// It intentionally imports zero probatio-ire/internal/* packages.
//
// Exit codes:
//
//	0: PASS         (all checked structural and type invariants hold)
//	1: FAIL         (at least one contract or isolation violation was found)
//	2: INCONCLUSIVE (no FAIL, but unverified extern pure or unsupported syntax)
//	3: USAGE        (invalid CLI invocation or unreadable arguments)
package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

const (
	exitPass         = 0
	exitFail         = 1
	exitInconclusive = 2
	exitUsage        = 3
)

type finding struct {
	Severity string `json:"severity"` // "FAIL" or "INCONCLUSIVE"
	Code     string `json:"code"`
	Location string `json:"location,omitempty"`
	Message  string `json:"message"`
}

type proofSummary struct {
	Proved          []string `json:"proved"`
	RuntimeChecked  []string `json:"runtime_checked"`
	Unverified      []string `json:"unverified"`
	ProvedCount     int      `json:"proved_count"`
	RuntimeCount    int      `json:"runtime_checked_count"`
	UnverifiedCount int      `json:"unverified_count"`
}

type report struct {
	Verdict      string        `json:"verdict"`
	ModuleDir    string        `json:"module_dir"`
	Manifest     string        `json:"manifest"`
	ModulePath   string        `json:"module_path,omitempty"`
	Findings     []finding     `json:"findings"`
	ProofSummary *proofSummary `json:"proof_summary,omitempty"`
}

var expectedPkgDirs = map[string]bool{
	".":                             true,
	"rt":                            true,
	"internal/sealed/internal/mint": true,
	"internal/sealed":               true,
	"internal/sealed/caps":          true,
}

var pkgCheckOrder = []string{
	"rt",
	"internal/sealed/internal/mint",
	"internal/sealed",
	"internal/sealed/caps",
	".",
}

var forbiddenFileExts = map[string]bool{
	".s": true, ".c": true, ".cc": true, ".cpp": true, ".cxx": true,
	".h": true, ".hh": true, ".hpp": true, ".syso": true,
	".so": true, ".a": true, ".dll": true, ".dylib": true,
}

var alwaysForbiddenImports = map[string]bool{
	"C":             true,
	"unsafe":        true,
	"reflect":       true,
	"syscall":       true,
	"syscall/js":    true,
	"plugin":        true,
	"os/exec":       true,
	"runtime":       true,
	"sync":          true,
	"sync/atomic":   true,
	"internal":      true,
	"net":           true,
	"net/http":      true,
	"net/rpc":       true,
	"net/smtp":      true,
	"net/textproto": true,
	"net/mail":      true,
}

func isForbiddenFFIPkg(pkg string) bool {
	if alwaysForbiddenImports[pkg] {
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

var rtForbiddenImports = map[string]bool{
	"C":        true,
	"unsafe":   true,
	"reflect":  true,
	"syscall":  true,
	"plugin":   true,
	"os/exec":  true,
	"net":      true,
	"net/http": true,
	"net/rpc":  true,
}

var sealedAllowedStdlib = map[string]bool{
	"fmt":     true,
	"math":    true,
	"regexp":  true,
	"strings": true,
}

var capsAllowedStdlib = map[string]bool{
	"bytes":   true,
	"errors":  true,
	"fmt":     true,
	"math":    true,
	"strconv": true,
	"strings": true,
}

var forbiddenRTSymbolsInMain = map[string]bool{
	"Tx":                   true,
	"NewTx":                true,
	"NewMemoryTx":          true,
	"WithExecutionContext": true,
	"WriteFileAtomic":      true,
	"ParseRuntimeFlags":    true,
	"SetProgramArgs":       true,
	"SchemaSpec":           true,
	"RuntimeFlags":         true,
}

var impureRTSymbols = map[string]bool{
	"PrintLine":     true,
	"EnvArg":        true,
	"EnvArgs":       true,
	"ExitWithError": true,
}

// knownPureStdlib enumerates curated Go standard-library functions considered
// deterministic and free of observable I/O or process effects when declared as
// `extern pure`. Any other `extern pure` reports UNVERIFIED_EFFECT (INCONCLUSIVE).
var knownPureStdlib = map[string]bool{
	"strings.Clone":                  true,
	"strings.Compare":                true,
	"strings.Contains":               true,
	"strings.ContainsAny":            true,
	"strings.Count":                  true,
	"strings.EqualFold":              true,
	"strings.HasPrefix":              true,
	"strings.HasSuffix":              true,
	"strings.Index":                  true,
	"strings.IndexAny":               true,
	"strings.Join":                   true,
	"strings.LastIndex":              true,
	"strings.LastIndexAny":           true,
	"strings.Repeat":                 true,
	"strings.Replace":                true,
	"strings.ReplaceAll":             true,
	"strings.Split":                  true,
	"strings.SplitN":                 true,
	"strings.ToLower":                true,
	"strings.ToUpper":                true,
	"strings.Trim":                   true,
	"strings.TrimLeft":               true,
	"strings.TrimPrefix":             true,
	"strings.TrimRight":              true,
	"strings.TrimSpace":              true,
	"strings.TrimSuffix":             true,
	"strconv.FormatBool":             true,
	"strconv.Itoa":                   true,
	"strconv.Quote":                  true,
	"math.Abs":                       true,
	"math.Ceil":                      true,
	"math.Floor":                     true,
	"math.IsInf":                     true,
	"math.IsNaN":                     true,
	"math.Max":                       true,
	"math.Min":                       true,
	"math.Mod":                       true,
	"math.Pow":                       true,
	"math.Round":                     true,
	"math.RoundToEven":               true,
	"math.Sqrt":                      true,
	"math.Trunc":                     true,
	"unicode/utf8.RuneCountInString": true,
	"unicode/utf8.ValidString":       true,
	"path.Base":                      true,
	"path.Clean":                     true,
	"path.Dir":                       true,
	"path.Ext":                       true,
	"path.IsAbs":                     true,
	"path.Match":                     true,
	"bytes.Contains":                 true,
	"bytes.Count":                    true,
	"bytes.Equal":                    true,
	"bytes.HasPrefix":                true,
	"bytes.HasSuffix":                true,
	"bytes.Index":                    true,
	"bytes.LastIndex":                true,
	"bytes.Repeat":                   true,
	"bytes.Replace":                  true,
	"bytes.ReplaceAll":               true,
	"bytes.ToLower":                  true,
	"bytes.ToUpper":                  true,
	"bytes.Trim":                     true,
	"bytes.TrimPrefix":               true,
	"bytes.TrimSpace":                true,
	"bytes.TrimSuffix":               true,
	"strconv.Atoi":                   true,
	"strconv.FormatInt":              true,
	"strconv.FormatUint":             true,
	"strconv.ParseBool":              true,
	"strconv.ParseFloat":             true,
	"strconv.ParseInt":               true,
	"strconv.ParseUint":              true,
	"strconv.Unquote":                true,
	"unicode/utf8.RuneCount":         true,
	"unicode/utf8.Valid":             true,
	"unicode/utf8.ValidRune":         true,
	"math/bits.OnesCount64":          true,
	"math/bits.LeadingZeros64":       true,
	"math/bits.TrailingZeros64":      true,
	"math/bits.Len64":                true,
	"math/bits.Reverse64":            true,
	"math/bits.ReverseBytes64":       true,
	"math/bits.RotateLeft64":         true,
	"math/big.NewInt":                true,
	"math/big.NewRat":                true,
}

func isForbiddenOpaquePkg(pkg string) bool {
	if isForbiddenFFIPkg(pkg) {
		return true
	}
	switch pkg {
	case "runtime", "runtime/cgo", "os", "sync", "sync/atomic", "internal":
		return true
	}
	return strings.HasPrefix(pkg, "runtime/") || strings.HasPrefix(pkg, "internal/")
}

func isAllowedImmutableOpaqueValue(pkg, typ string) bool {
	switch pkg + "." + typ {
	case "time.Time", "time.Duration",
		"net/netip.Addr", "net/netip.AddrPort", "net/netip.Prefix":
		return true
	}
	return false
}

func isCloneableOpaquePtr(goPkg, goType string) bool {
	switch goPkg + "." + goType {
	case "math/big.Int", "math/big.Rat", "math/big.Float", "regexp.Regexp":
		return true
	}
	return false
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func run(args []string, stdout, stderr io.Writer) int {
	asJSON := false
	purityLockPath := ""
	waiversPath := ""
	arithCertPath := ""
	leanKernelPath := ""
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		if a == "--json" {
			asJSON = true
			continue
		}
		if a == "--purity-lock" {
			if i+1 >= len(args) {
				fmt.Fprintln(stderr, "probatio-verify: missing path for --purity-lock")
				printUsage(stderr)
				return exitUsage
			}
			i++
			purityLockPath = args[i]
			continue
		}
		if strings.HasPrefix(a, "--purity-lock=") {
			purityLockPath = strings.TrimPrefix(a, "--purity-lock=")
			continue
		}
		if a == "--waivers" {
			if i+1 >= len(args) {
				fmt.Fprintln(stderr, "probatio-verify: missing path for --waivers")
				printUsage(stderr)
				return exitUsage
			}
			i++
			waiversPath = args[i]
			continue
		}
		if strings.HasPrefix(a, "--waivers=") {
			waiversPath = strings.TrimPrefix(a, "--waivers=")
			continue
		}
		if a == "--arith-cert" {
			if i+1 >= len(args) {
				fmt.Fprintln(stderr, "probatio-verify: missing path for --arith-cert")
				printUsage(stderr)
				return exitUsage
			}
			i++
			arithCertPath = args[i]
			continue
		}
		if strings.HasPrefix(a, "--arith-cert=") {
			arithCertPath = strings.TrimPrefix(a, "--arith-cert=")
			continue
		}
		if a == "--lean-kernel" {
			if i+1 >= len(args) {
				fmt.Fprintln(stderr, "probatio-verify: missing path for --lean-kernel")
				printUsage(stderr)
				return exitUsage
			}
			i++
			leanKernelPath = args[i]
			continue
		}
		if strings.HasPrefix(a, "--lean-kernel=") {
			leanKernelPath = strings.TrimPrefix(a, "--lean-kernel=")
			continue
		}
		if a == "-h" || a == "--help" {
			printUsage(stdout)
			return exitPass
		}
		if strings.HasPrefix(a, "-") {
			fmt.Fprintf(stderr, "probatio-verify: unknown flag %q\n", a)
			printUsage(stderr)
			return exitUsage
		}
		pos = append(pos, a)
	}
	if len(pos) != 2 {
		fmt.Fprintln(stderr, "probatio-verify: expected <module-dir> <manifest.json>")
		printUsage(stderr)
		return exitUsage
	}
	modDir, manifestPath := pos[0], pos[1]
	info, err := os.Stat(modDir)
	if err != nil || !info.IsDir() {
		fmt.Fprintf(stderr, "probatio-verify: module directory unavailable: %s\n", modDir)
		return exitUsage
	}
	if _, err := os.Stat(manifestPath); err != nil {
		fmt.Fprintf(stderr, "probatio-verify: manifest unavailable: %s\n", manifestPath)
		return exitUsage
	}

	if leanKernelPath != "" && arithCertPath == "" {
		fmt.Fprintln(stderr, "probatio-verify: --lean-kernel requires --arith-cert")
		printUsage(stderr)
		return exitUsage
	}

	rep := verifyModuleWithFullConfig(modDir, manifestPath, purityLockPath, waiversPath, arithCertPath, leanKernelPath)
	code := exitPass
	switch rep.Verdict {
	case "FAIL":
		code = exitFail
	case "INCONCLUSIVE":
		code = exitInconclusive
	}

	if asJSON {
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		_ = enc.Encode(rep)
		_, _ = stdout.Write(buf.Bytes())
	} else {
		fmt.Fprintf(stdout, "verdict: %s (%d findings)\n", rep.Verdict, len(rep.Findings))
		for _, f := range rep.Findings {
			if f.Location != "" {
				fmt.Fprintf(stdout, "[%s] %s (%s): %s\n", f.Severity, f.Code, f.Location, f.Message)
			} else {
				fmt.Fprintf(stdout, "[%s] %s: %s\n", f.Severity, f.Code, f.Message)
			}
		}
	}
	return code
}

func printUsage(w io.Writer) {
	fmt.Fprintln(w, "usage: probatio-verify [--json] [--purity-lock <file>] [--waivers <file>] [--arith-cert <file> [--lean-kernel <file>]] <module-dir> <manifest.json>")
	fmt.Fprintln(w, "exit codes: 0=PASS, 1=FAIL, 2=INCONCLUSIVE, 3=USAGE")
}

type checkedPkg struct {
	relDir        string
	importPath    string
	files         []*ast.File
	filePaths     []string
	pkg           *types.Package
	info          *types.Info
	rtCanonical   bool
	rtDiskEntries []fs.DirEntry
	rtDigests     map[string][32]byte
	rtRawByPath   map[string][]byte
}

type verifier struct {
	modDir              string
	modPath             string
	wasmTarget          bool
	manifest            *manifestDoc
	manifestPath        string
	arithCertPath       string
	leanKernelPath      string
	fset                *token.FileSet
	pkgs                map[string]*checkedPkg
	imp                 *verifyImporter
	purityLockRequested bool
	purityLock          *purityLock
	purityLockPath      string
	purityWaivers       map[string][]verifyWaiverEntry
	rechecker           *stdlibRechecker
	verifiedLockPkgs    map[string]bool
	goRoot              string
	goVersion           string
	goos                string
	goarch              string
	verifiedROParams    map[string][]bool
	lockVerifiedSyms    []string
	findings            []finding
}

func (v *verifier) addFail(code, loc, format string, args ...any) {
	v.findings = append(v.findings, finding{
		Severity: "FAIL",
		Code:     code,
		Location: loc,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (v *verifier) addInconclusive(code, loc, format string, args ...any) {
	v.findings = append(v.findings, finding{
		Severity: "INCONCLUSIVE",
		Code:     code,
		Location: loc,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (v *verifier) locOf(pos token.Pos) string {
	if !pos.IsValid() {
		return ""
	}
	p := v.fset.PositionFor(pos, false)
	rel, err := filepath.Rel(v.modDir, p.Filename)
	if err == nil && !strings.HasPrefix(rel, "..") {
		return fmt.Sprintf("%s:%d", filepath.ToSlash(rel), p.Line)
	}
	return fmt.Sprintf("%s:%d", filepath.Base(p.Filename), p.Line)
}

func (v *verifier) finalize(manifestPath string) report {
	sort.SliceStable(v.findings, func(i, j int) bool {
		if v.findings[i].Severity != v.findings[j].Severity {
			return v.findings[i].Severity == "FAIL"
		}
		if v.findings[i].Code != v.findings[j].Code {
			return v.findings[i].Code < v.findings[j].Code
		}
		if v.findings[i].Location != v.findings[j].Location {
			return v.findings[i].Location < v.findings[j].Location
		}
		return v.findings[i].Message < v.findings[j].Message
	})
	verdict := "PASS"
	for _, f := range v.findings {
		if f.Severity == "FAIL" {
			verdict = "FAIL"
			break
		}
		if f.Severity == "INCONCLUSIVE" {
			verdict = "INCONCLUSIVE"
		}
	}
	if v.findings == nil {
		v.findings = []finding{}
	}
	return report{
		Verdict:      verdict,
		ModuleDir:    v.modDir,
		Manifest:     manifestPath,
		ModulePath:   v.modPath,
		Findings:     v.findings,
		ProofSummary: v.buildProofSummary(),
	}
}

func verifyModule(modDir, manifestPath string) report {
	return verifyModuleWithOptions(modDir, manifestPath, "")
}

func verifyModuleWithOptions(modDir, manifestPath, purityLockPath string) report {
	return verifyModuleWithConfig(modDir, manifestPath, purityLockPath, "")
}

func verifyModuleWithConfig(modDir, manifestPath, purityLockPath, waiversPath string) report {
	return verifyModuleWithFullConfig(modDir, manifestPath, purityLockPath, waiversPath, "", "")
}

func verifyModuleWithFullConfig(modDir, manifestPath, purityLockPath, waiversPath, arithCertPath, leanKernelPath string) report {
	absMod, err := filepath.Abs(modDir)
	if err != nil {
		absMod = modDir
	}
	v := &verifier{
		modDir:         absMod,
		manifestPath:   manifestPath,
		arithCertPath:  arithCertPath,
		leanKernelPath: leanKernelPath,
		fset:           token.NewFileSet(),
		pkgs:           make(map[string]*checkedPkg),
	}

	doc, err := loadManifestStrict(manifestPath)
	if err != nil {
		v.addFail("MANIFEST_INVALID", manifestPath, "%v", err)
		return v.finalize(manifestPath)
	}
	v.manifest = doc
	v.verifiedROParams = make(map[string][]bool)
	if waiversPath != "" && purityLockPath == "" {
		v.addFail("WAIVERS_WITHOUT_LOCK", waiversPath, "--waivers requires --purity-lock")
	}
	if purityLockPath != "" {
		v.purityLockRequested = true
		v.loadAndVerifyPurityLock(purityLockPath, waiversPath)
	}

	modPath, err := v.parseGoMod(filepath.Join(absMod, "go.mod"))
	if err != nil {
		v.addFail("GOMOD_INVALID", "go.mod", "%v", err)
		return v.finalize(manifestPath)
	}
	v.modPath = modPath

	pkgFiles := v.scanDirectory()
	for _, reqDir := range pkgCheckOrder {
		if len(pkgFiles[reqDir]) == 0 {
			v.addFail("MISSING_PACKAGE", reqDir, "required generated package %q is missing", reqDir)
		}
	}
	for _, fp := range pkgFiles["."] {
		if filepath.Base(fp) == "wasm_bridge.go" {
			v.wasmTarget = true
			break
		}
	}

	parsed := make(map[string]*checkedPkg)
	extImportSet := make(map[string]bool)
	localImportPaths := make(map[string]bool)
	for _, relDir := range pkgCheckOrder {
		localImportPaths[v.pkgImportPath(relDir)] = true
	}

	parsePkgFromSrc := func(cp *checkedPkg, rawByPath map[string][]byte) {
		for _, fp := range cp.filePaths {
			src, hasRaw := rawByPath[fp]
			if !hasRaw {
				var rerr error
				src, rerr = os.ReadFile(fp)
				if rerr != nil {
					v.addFail("READ_ERROR", v.relPath(fp), "%v", rerr)
					continue
				}
			}
			v.scanRawDirectives(fp, src)
			af, perr := parser.ParseFile(v.fset, fp, src, parser.ParseComments)
			if perr != nil {
				v.addFail("PARSE_ERROR", v.relPath(fp), "%v", perr)
				continue
			}
			v.scanASTComments(af)
			for _, imp := range af.Imports {
				if imp.Name != nil && imp.Name.Name == "." {
					v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "dot import %s is forbidden", imp.Path.Value)
				}
				ipath, uerr := strconv.Unquote(imp.Path.Value)
				if uerr != nil {
					continue
				}
				if ipath == "C" {
					v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "cgo import \"C\" is forbidden")
					continue
				}
				if !localImportPaths[ipath] {
					extImportSet[ipath] = true
				}
			}
			cp.files = append(cp.files, af)
		}
	}

	for _, relDir := range pkgCheckOrder {
		files := pkgFiles[relDir]
		sort.Strings(files)
		cp := &checkedPkg{
			relDir:     relDir,
			importPath: v.pkgImportPath(relDir),
			filePaths:  files,
		}
		if relDir == "rt" {
			snap := getCanonicalRTSnap()
			rtDir := filepath.Join(absMod, "rt")
			diskEntries, derr := os.ReadDir(rtDir)
			if derr == nil {
				cp.rtDiskEntries = diskEntries
			}
			cp.rtDigests = make(map[string][32]byte, len(files))
			cp.rtRawByPath = make(map[string][]byte, len(files))
			allMatched := snap.loadErr == nil && snap.selfCheckOK && derr == nil && len(diskEntries) == len(snap.expected) && len(files) == len(snap.expected)
			if allMatched {
				for _, e := range diskEntries {
					if e.IsDir() {
						allMatched = false
						break
					}
					if _, ok := snap.expected[e.Name()]; !ok {
						allMatched = false
						break
					}
				}
			}
			for _, fp := range files {
				src, rerr := os.ReadFile(fp)
				if rerr != nil {
					allMatched = false
					continue
				}
				name := filepath.Base(fp)
				sum := sha256.Sum256(src)
				cp.rtDigests[name] = sum
				cp.rtRawByPath[fp] = src
				if want, ok := snap.expected[name]; !ok || sum != want {
					allMatched = false
				}
			}
			if allMatched && len(cp.rtDigests) == len(snap.expected) {
				cp.rtCanonical = true
				parsed[relDir] = cp
				continue
			}
			parsePkgFromSrc(cp, cp.rtRawByPath)
			parsed[relDir] = cp
			continue
		}
		parsePkgFromSrc(cp, nil)
		parsed[relDir] = cp
	}

	for _, ext := range doc.Externs {
		if ext.GoPkg != "" && !isForbiddenFFIPkg(ext.GoPkg) {
			extImportSet[ext.GoPkg] = true
		}
	}
	for _, ot := range doc.OpaqueTypes {
		if ot.GoPkg != "" && !isForbiddenOpaquePkg(ot.GoPkg) {
			extImportSet[ot.GoPkg] = true
		}
	}

	v.imp = newVerifyImporterForTarget(v.fset, absMod, v.wasmTarget)
	if rtCP := parsed["rt"]; rtCP != nil && rtCP.rtCanonical {
		if rtPkg, stdlibPkgs, ok := getCachedCanonicalRT(verifyEnvCacheKeyForTarget(v.wasmTarget), rtCP.importPath, absMod, v.wasmTarget); ok {
			v.imp.seedLoaded(stdlibPkgs)
			rtCP.pkg = rtPkg
		} else {
			// Fallback to full local parse & typecheck from already-read bytes.
			rtCP.rtCanonical = false
			parsePkgFromSrc(rtCP, rtCP.rtRawByPath)
		}
	}
	if len(extImportSet) > 0 {
		var seed []string
		for p := range extImportSet {
			if _, loaded := v.imp.loaded[p]; !loaded {
				seed = append(seed, p)
			}
		}
		if len(seed) > 0 {
			sort.Strings(seed)
			v.imp.preload(seed)
		}
	}

	typecheckOK := true
	for _, relDir := range pkgCheckOrder {
		cp := parsed[relDir]
		if cp.rtCanonical && cp.pkg != nil {
			v.pkgs[relDir] = cp
			v.imp.registerLocal(cp.importPath, cp.pkg)
			continue
		}
		if len(cp.files) == 0 {
			typecheckOK = false
			continue
		}
		if !v.typecheckPkg(cp) {
			typecheckOK = false
			continue
		}
		v.pkgs[relDir] = cp
		v.imp.registerLocal(cp.importPath, cp.pkg)
	}

	// Always verify declared extern signatures & purity allowlist even if main had issues.
	v.verifyExterns()

	if !typecheckOK {
		return v.finalize(manifestPath)
	}

	v.verifyRT(v.pkgs["rt"])
	v.verifyMint(v.pkgs["internal/sealed/internal/mint"])
	v.verifySealed(v.pkgs["internal/sealed"])
	v.verifyCaps(v.pkgs["internal/sealed/caps"])
	v.verifyMain(v.pkgs["."])

	return v.finalize(manifestPath)
}

func (v *verifier) pkgImportPath(relDir string) string {
	if relDir == "." {
		return v.modPath
	}
	return v.modPath + "/" + filepath.ToSlash(relDir)
}

func (v *verifier) relPath(abs string) string {
	rel, err := filepath.Rel(v.modDir, abs)
	if err != nil {
		return abs
	}
	return filepath.ToSlash(rel)
}
