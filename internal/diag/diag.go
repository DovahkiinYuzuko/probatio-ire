package diag

import (
	"encoding/json"
	"fmt"
	"io"
	"sort"
)

// Category classifies who/what should respond to a diagnostic.
type Category string

const (
	CatCodeFix               Category = "code_fix"
	CatContractChange        Category = "contract_change"
	CatInternalCompilerError Category = "internal_compiler_error"
)

// Diagnostic is a structured compiler error designed for both AI loops and humans.
type Diagnostic struct {
	File            string   `json:"file,omitempty"`
	Line            int      `json:"line,omitempty"`
	Col             int      `json:"col,omitempty"`
	Code            string   `json:"code"`
	Rule            string   `json:"rule"`
	Category        Category `json:"category"`
	Symbol          string   `json:"symbol,omitempty"`
	Message         string   `json:"message"`
	Hint            string   `json:"hint,omitempty"`
	DoNotWorkaround bool     `json:"do_not_workaround,omitempty"`
}

func (d Diagnostic) String() string {
	loc := "<probatio-ire>"
	if d.File != "" {
		if d.Col > 0 {
			loc = fmt.Sprintf("%s:%d:%d", d.File, d.Line, d.Col)
		} else if d.Line > 0 {
			loc = fmt.Sprintf("%s:%d", d.File, d.Line)
		} else {
			loc = d.File
		}
	}
	sym := ""
	if d.Symbol != "" {
		sym = " (" + d.Symbol + ")"
	}
	base := fmt.Sprintf("%s: [%s/%s %s]%s %s", loc, d.Category, d.Rule, d.Code, sym, d.Message)
	if d.Hint != "" {
		base += "\n  hint: " + d.Hint
	}
	return base
}

// Sort orders diagnostics deterministically by source location and code.
func Sort(ds []Diagnostic) {
	sort.SliceStable(ds, func(i, j int) bool {
		if ds[i].File != ds[j].File {
			return ds[i].File < ds[j].File
		}
		if ds[i].Line != ds[j].Line {
			return ds[i].Line < ds[j].Line
		}
		if ds[i].Col != ds[j].Col {
			return ds[i].Col < ds[j].Col
		}
		if ds[i].Code != ds[j].Code {
			return ds[i].Code < ds[j].Code
		}
		return ds[i].Message < ds[j].Message
	})
}

// WriteJSON emits diagnostics wrapped in a stable envelope for tooling.
func WriteJSON(w io.Writer, ds []Diagnostic) error {
	if ds == nil {
		ds = []Diagnostic{}
	}
	env := struct {
		OK          bool         `json:"ok"`
		Count       int          `json:"count"`
		Diagnostics []Diagnostic `json:"diagnostics"`
	}{
		OK:          len(ds) == 0,
		Count:       len(ds),
		Diagnostics: ds,
	}
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	return enc.Encode(env)
}
