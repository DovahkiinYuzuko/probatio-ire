package purity

import (
	"go/build"

	"probatio-ire/puritycore"
)

// Status classifies the purity of an analyzed Go function.
// Ordering is strictly monotone from strongest guarantee to worst/impure.
type Status = puritycore.Status

const (
	PureTotal       = puritycore.PureTotal
	PurePartial     = puritycore.PurePartial
	PureIsolatedMut = puritycore.PureIsolatedMut
	Conditional     = puritycore.Conditional
	Inconclusive    = puritycore.Inconclusive
	Impure          = puritycore.Impure
)

type (
	Options            = puritycore.Options
	BlockerImpactEntry = puritycore.BlockerImpactEntry
	Lockfile           = puritycore.Lockfile
	PackageReport      = puritycore.PackageReport
	SymbolReport       = puritycore.SymbolReport
	WaiverFile         = puritycore.WaiverFile
	WaiverEntry        = puritycore.WaiverEntry
)

func newBuildContext(goRoot, goos, goarch string) build.Context {
	return puritycore.NewBuildContext(goRoot, goos, goarch)
}

// ResolveEnv fills missing GoRoot, GoVersion, GOOS, and GOARCH from the active isolated Go toolchain.
func ResolveEnv(opts Options) (Options, error) {
	return puritycore.ResolveEnv(opts)
}

// HashPackageDir computes SHA-256 hex digests for matching non-test source files in dir.
func HashPackageDir(dir string) (map[string]string, bool, error) {
	return puritycore.HashPackageDir(dir)
}

// HashPackageDirContext computes SHA-256 hex digests for matching non-test source files in dir under bctx.
func HashPackageDirContext(dir string, bctx build.Context) (map[string]string, bool, error) {
	return puritycore.HashPackageDirContext(dir, bctx)
}

// Scan analyzes the given packages using puritycore and emits a deterministic purity lockfile.
func Scan(pkgPaths []string, opts Options) (*Lockfile, error) {
	return puritycore.Scan(pkgPaths, opts)
}
