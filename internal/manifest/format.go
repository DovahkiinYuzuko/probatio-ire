package manifest

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"probatio-ire/runtime/rt"
	"strings"
)

// FormatJSON renders m as indented UTF-8 JSON ending with a newline.
func FormatJSON(m *Manifest) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(m); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

// LoadJSON reads a previously exported manifest JSON file.
func LoadJSON(path string) (*Manifest, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	root, err := rt.ParseStrictJSON(data)
	if err != nil {
		return nil, fmt.Errorf("invalid strict manifest JSON %s: %w", path, err)
	}
	m, err := decodeManifestNode(root)
	if err != nil {
		return nil, fmt.Errorf("invalid manifest JSON %s: %w", path, err)
	}
	return m, nil
}

// FormatText formats m as a compact human-readable contract overview.
func FormatText(m *Manifest) string {
	var b strings.Builder
	if len(m.Types) > 0 {
		b.WriteString("Types:\n")
		for _, t := range m.Types {
			tests := ""
			if t.Accepts > 0 || t.Rejects > 0 {
				tests = fmt.Sprintf("  [accept:%d reject:%d]", t.Accepts, t.Rejects)
			}
			fmt.Fprintf(&b, "  type %s = %s%s\n", t.Name, t.Rule, tests)
		}
	}
	if len(m.Structs) > 0 {
		b.WriteString("Structs:\n")
		for _, s := range m.Structs {
			var fs []string
			for _, f := range s.Fields {
				fs = append(fs, f.Name+": "+f.Type)
			}
			fmt.Fprintf(&b, "  struct %s { %s }\n", s.Name, strings.Join(fs, ", "))
		}
	}
	if len(m.Schemas) > 0 {
		b.WriteString("Schemas:\n")
		for _, sc := range m.Schemas {
			fmt.Fprintf(&b, "  schema %s (%s)\n", sc.Name, sc.File)
			for _, f := range sc.Fields {
				fmt.Fprintf(&b, "    %s: %s\n", f.Name, f.Type)
			}
		}
	}
	if len(m.Tags) > 0 {
		fmt.Fprintf(&b, "Tags: %s\n", strings.Join(m.Tags, ", "))
	}
	if len(m.Invariants) > 0 {
		b.WriteString("Invariants:\n")
		for _, inv := range m.Invariants {
			fmt.Fprintf(&b, "  invariant %s (%s)\n", inv.Name, inv.Expr)
		}
	}
	if len(m.Externs) > 0 {
		b.WriteString("Externs:\n")
		for _, ex := range m.Externs {
			purity := "effectful"
			if ex.Pure {
				purity = "pure"
			}
			fmt.Fprintf(&b, "  extern [%s] %s(%s) -> %s  <= %s.%s\n",
				purity, ex.Name, strings.Join(ex.Params, ", "), ex.Return, ex.GoPkg, ex.GoSymbol)
		}
	}
	if len(m.Funcs) > 0 {
		b.WriteString("Functions & Flows:\n")
		for _, f := range m.Funcs {
			var meta []string
			if len(f.Reads) > 0 {
				meta = append(meta, "reads "+strings.Join(f.Reads, ", "))
			}
			if len(f.Writes) > 0 {
				meta = append(meta, "writes "+strings.Join(f.Writes, ", "))
			}
			if len(f.Requires) > 0 {
				meta = append(meta, "requires "+strings.Join(f.Requires, ", "))
			}
			if len(f.Consumes) > 0 {
				meta = append(meta, "consumes "+strings.Join(f.Consumes, ", "))
			}
			if len(f.Produces) > 0 {
				meta = append(meta, "produces "+strings.Join(f.Produces, ", "))
			}
			suffix := ""
			if len(meta) > 0 {
				suffix = "  [" + strings.Join(meta, "; ") + "]"
			}
			fmt.Fprintf(&b, "  %s %s(%s) -> %s%s\n",
				f.Kind, f.Name, strings.Join(f.Params, ", "), f.Return, suffix)
		}
	}
	return b.String()
}

// FormatMermaid emits a Mermaid flowchart of flows, pure functions, schemas,
// extern FFI calls, and proof tags. All labels are double-quoted for safety.
func FormatMermaid(m *Manifest) string {
	var b strings.Builder
	b.WriteString("flowchart LR\n")
	knownFuncs := make(map[string]bool, len(m.Funcs))
	knownExterns := make(map[string]bool, len(m.Externs))

	for _, sc := range m.Schemas {
		fmt.Fprintf(&b, "  schema_%s[(\"schema %s: %s\")]\n", sanitizeID(sc.Name), escMermaid(sc.Name), escMermaid(sc.File))
	}
	for _, ex := range m.Externs {
		knownExterns[ex.Name] = true
		tag := "effect"
		if ex.Pure {
			tag = "pure"
		}
		fmt.Fprintf(&b, "  ext_%s{{\"extern (%s): %s.%s\"}}\n", sanitizeID(ex.Name), tag, escMermaid(ex.GoPkg), escMermaid(ex.GoSymbol))
	}
	for _, f := range m.Funcs {
		knownFuncs[f.Name] = true
		label := fmt.Sprintf("%s %s", f.Kind, f.Name)
		if len(f.Requires) > 0 {
			label += " [req: " + strings.Join(f.Requires, ",") + "]"
		}
		if len(f.Consumes) > 0 {
			label += " [cons: " + strings.Join(f.Consumes, ",") + "]"
		}
		if len(f.Produces) > 0 {
			label += " [prod: " + strings.Join(f.Produces, ",") + "]"
		}
		if f.Kind == "flow" {
			fmt.Fprintf(&b, "  fn_%s([\"%s\"])\n", sanitizeID(f.Name), escMermaid(label))
		} else {
			fmt.Fprintf(&b, "  fn_%s[\"%s\"]\n", sanitizeID(f.Name), escMermaid(label))
		}
	}
	for _, f := range m.Funcs {
		src := "fn_" + sanitizeID(f.Name)
		for _, r := range f.Reads {
			scName := capSchema(r)
			fmt.Fprintf(&b, "  schema_%s -- \"read %s\" --> %s\n", sanitizeID(scName), escMermaid(r), src)
		}
		for _, w := range f.Writes {
			scName := capSchema(w)
			fmt.Fprintf(&b, "  %s -- \"write %s\" --> schema_%s\n", src, escMermaid(w), sanitizeID(scName))
		}
		for _, c := range f.Calls {
			if knownFuncs[c] {
				fmt.Fprintf(&b, "  %s --> fn_%s\n", src, sanitizeID(c))
			} else if knownExterns[c] {
				fmt.Fprintf(&b, "  %s --> ext_%s\n", src, sanitizeID(c))
			}
		}
	}
	return b.String()
}

func sanitizeID(s string) string {
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	return b.String()
}

func escMermaid(s string) string {
	s = strings.ReplaceAll(s, `"`, `'`)
	return s
}
