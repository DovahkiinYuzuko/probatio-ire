package stdlib

import (
	"embed"
	"strings"
)

// FS bundles the built-in Probatio Ire standard library wrapper modules (std/...).
//
//go:embed *.ire math/*.ire unicode/*.ire
var FS embed.FS

// ReadModule loads the embedded .ire source for an import path such as "std/strings"
// or "std/math/big". It returns ("", false) when the module does not exist.
func ReadModule(importPath string) (string, bool) {
	if !strings.HasPrefix(importPath, "std/") {
		return "", false
	}
	rel := strings.TrimPrefix(importPath, "std/")
	if rel == "" || strings.Contains(rel, "..") || strings.HasPrefix(rel, "/") || strings.HasSuffix(rel, "/") {
		return "", false
	}
	raw, err := FS.ReadFile(rel + ".ire")
	if err != nil {
		return "", false
	}
	return string(raw), true
}

// ListModules returns canonical import paths of all bundled standard library modules.
func ListModules() []string {
	return []string{
		"std/bytes",
		"std/math",
		"std/math/big",
		"std/math/bits",
		"std/path",
		"std/strconv",
		"std/strings",
		"std/unicode/utf8",
	}
}
