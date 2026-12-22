package puritycore

import (
	"go/ast"
	"go/build"
	"go/token"
	"go/types"
)

// Status classifies the purity of an analyzed Go function.
// Ordering is strictly monotone from strongest guarantee to worst/impure.
type Status string

const (
	PureTotal       Status = "PURE_TOTAL"
	PurePartial     Status = "PURE_PARTIAL"
	PureIsolatedMut Status = "PURE_ISOLATED_MUT"
	Conditional     Status = "CONDITIONAL"
	Inconclusive    Status = "INCONCLUSIVE"
	Impure          Status = "IMPURE"
)

const (
	maxSpecDepth    = 8
	maxSpecsPerFunc = 64
)

// StatusRank orders purity statuses monotonically from strongest guarantee (0) to IMPURE (5).
func StatusRank(s Status) int {
	switch s {
	case PureTotal:
		return 0
	case PurePartial:
		return 1
	case PureIsolatedMut:
		return 2
	case Conditional:
		return 3
	case Inconclusive:
		return 4
	case Impure:
		return 5
	default:
		return 4
	}
}

func worse(a Status, ra string, b Status, rb string) (Status, string) {
	if StatusRank(b) > StatusRank(a) {
		return b, rb
	}
	if StatusRank(b) == StatusRank(a) && ra == "" && rb != "" {
		return a, rb
	}
	return a, ra
}

// Options configures stdlib/source purity scanning.
type Options struct {
	GoRoot      string
	SrcDir      string // optional override root containing importable packages (for isolated testing)
	GoVersion   string
	GOOS        string
	GOARCH      string
	WaiversPath string
}

// BlockerImpactEntry ranks a leaf purity blocker by how many exported symbols it prevents from qualifying as pure.
type BlockerImpactEntry struct {
	Blocker          string   `json:"blocker"`
	BlockedCount     int      `json:"blocked_count"`
	SoleBlockerCount int      `json:"sole_blocker_count"`
	SampleSymbols    []string `json:"sample_symbols,omitempty"`
}

// Lockfile is the deterministic, tamper-evident purity summary consumed by probatio-verify.
type Lockfile struct {
	Version          int                          `json:"version"`
	GoVersion        string                       `json:"go_version"`
	GOOS             string                       `json:"goos"`
	GOARCH           string                       `json:"goarch"`
	Packages         map[string]*PackageReport    `json:"packages"`
	DepFiles         map[string]map[string]string `json:"dep_files,omitempty"`
	BlockerImpact    []BlockerImpactEntry         `json:"blocker_impact,omitempty"`
	WaiverRejections []string                     `json:"waiver_rejections,omitempty"`
}

// PackageReport records file digests, init purity, and exported symbol statuses for one Go package.
type PackageReport struct {
	InitPure   bool                     `json:"init_pure"`
	InitReason string                   `json:"init_reason,omitempty"`
	Files      map[string]string        `json:"files"`
	Symbols    map[string]*SymbolReport `json:"symbols"`
}

// SymbolReport records the purity classification of one exported Go function.
type SymbolReport struct {
	Status         Status      `json:"status"`
	ReadOnlyParams []bool      `json:"read_only_params,omitempty"`
	Reason         string      `json:"reason,omitempty"`
	Waived         bool        `json:"waived,omitempty"`
	Cert           *PurityCert `json:"cert,omitempty"`
}

// WaiverFile defines audited fail-closed leaf overrides bound to exact toolchain version and file digests.
type WaiverFile struct {
	Version int           `json:"version"`
	Waivers []WaiverEntry `json:"waivers"`
}

// WaiverEntry overrides a single leaf symbol only when version, platform, and every file SHA-256 match.
type WaiverEntry struct {
	Symbol         string            `json:"symbol"` // e.g. "internal/bytealg.IndexByteString"
	GoVersion      string            `json:"go_version"`
	GOOS           string            `json:"goos"`
	GOARCH         string            `json:"goarch"`
	Status         Status            `json:"status"`
	ReadOnlyParams []bool            `json:"read_only_params"`
	FileSHA256     map[string]string `json:"file_sha256"`
	Justification  string            `json:"justification"`
}

type funcResult struct {
	status               Status
	reason               string
	readOnlyParams       []bool
	waived               bool
	blockers             map[string]bool
	directCallees        map[string]bool
	mutatesGlobals       bool
	escapesGlobals       bool
	paramAliasOnly       bool
	readsNonSentinelGlob bool
	deps                 []string
}

type cbKind int

const (
	cbStaticFunc cbKind = iota + 1
	cbFuncLit
	cbYield
)

type cbBinding struct {
	kind      cbKind
	key       string
	lp        *loadedPkg
	fn        *types.Func
	litRO     []bool
	litStatus Status
	litReason string
}

type sccNode struct {
	key        string
	baseKey    string
	lp         *loadedPkg
	fn         *types.Func
	fd         *ast.FuncDecl
	paramCount int
	bindings   map[int]cbBinding
}

type loadedPkg struct {
	importPath         string
	dir                string
	files              map[string]string // filename -> sha256 hex for matching non-test .go, .s, .h, .syso
	hasSyso            bool
	hasCgo             bool
	astFiles           []*ast.File
	pkg                *types.Package
	info               *types.Info
	funcDecls          map[*types.Func]*ast.FuncDecl
	inits              []*ast.FuncDecl
	directives         map[string]string // decl/symbol name -> forbidden directive
	mutatedGlobals     map[*types.Var]bool
	immutableSentinels map[*types.Var]bool
	globalsComputed    bool
	typeErrors         []string
	loadErr            string
	loadDeps           []string
	initChecked        bool
	initPure           bool
	initReason         string
	initDeps           []string
}

type scanner struct {
	opts             Options
	fset             *token.FileSet
	bctx             build.Context
	exportImp        *exportImporter
	pkgs             map[string]*loadedPkg
	loading          map[string]bool
	results          map[string]funcResult
	tarjanIndex      int
	nodeIndex        map[string]int
	nodeLow          map[string]int
	onStack          map[string]bool
	selfRecursive    map[string]bool
	stack            []sccNode
	currentKey       string
	inSCCSet         map[string]bool
	sccSummary       map[string]funcResult
	specDepth        int
	specCount        map[string]int
	specSeen         map[string]bool
	waivers          map[string][]WaiverEntry
	waiverRejections []string
	rejectedSeen     map[string]bool
	initVisiting     map[string]bool
	touched          map[string]bool
	depStack         []map[string]bool
}

// RecheckResult holds the independently re-derived purity summary for a single symbol.
type RecheckResult struct {
	Status               string
	Reason               string
	ReadOnlyParams       []bool
	Waived               bool
	DirectCallees        map[string]bool
	MutatesGlobals       bool
	EscapesGlobals       bool
	ParamAliasOnly       bool
	ReadsNonSentinelGlob bool
	Deps                 []string
}

func (fr funcResult) toRecheckResult() RecheckResult {
	return RecheckResult{
		Status:               string(fr.status),
		Reason:               fr.reason,
		ReadOnlyParams:       append([]bool(nil), fr.readOnlyParams...),
		Waived:               fr.waived,
		DirectCallees:        copyStringSet(fr.directCallees),
		MutatesGlobals:       fr.mutatesGlobals,
		EscapesGlobals:       fr.escapesGlobals,
		ParamAliasOnly:       fr.paramAliasOnly,
		ReadsNonSentinelGlob: fr.readsNonSentinelGlob,
		Deps:                 append([]string(nil), fr.deps...),
	}
}

func statusRank(s Status) int { return StatusRank(s) }
