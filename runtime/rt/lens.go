package rt

import (
	"fmt"
	"path"
	"strings"
)

// VerbatimDoc provides format-agnostic bidirectional byte-span editing while
// preserving untouched content, comments, key order, and line endings (CRLF/LF).
type VerbatimDoc interface {
	Format() string
	GetPath(dotPath string) (*JsonNode, bool)
	SetPath(dotPath string, rawJSON []byte) error
	DeletePath(dotPath string) bool
	Bytes() []byte
}

// DetectFormat determines the verbatim document format from filePath using
// platform-independent slash normalization. Defaults to "json".
func DetectFormat(filePath string) string {
	norm := strings.ReplaceAll(filePath, "\\", "/")
	base := strings.ToLower(path.Base(norm))
	if base == ".env" || strings.HasPrefix(base, ".env.") || strings.HasSuffix(base, ".env") {
		return "env"
	}
	switch strings.ToLower(path.Ext(base)) {
	case ".toml":
		return "toml"
	case ".yaml", ".yml":
		return "yaml"
	default:
		return "json"
	}
}

// ParseDocument parses raw using the format inferred from filePath.
func ParseDocument(filePath string, raw []byte) (VerbatimDoc, error) {
	return ParseDocumentWithFormat(DetectFormat(filePath), raw)
}

// ParseDocumentWithFormat parses raw using an explicit format ("json", "env", "toml", "yaml").
func ParseDocumentWithFormat(format string, raw []byte) (VerbatimDoc, error) {
	switch strings.ToLower(format) {
	case "json":
		node, err := ParseStrictJSON(raw)
		if err != nil {
			return nil, err
		}
		if node.Kind != JSONObject {
			return nil, fmt.Errorf("root JSON value must be an object")
		}
		return &jsonDocAdapter{root: node}, nil
	case "env":
		return parseEnvDoc(raw)
	case "toml":
		return parseTomlDoc(raw)
	case "yaml", "yml":
		return parseYamlDoc(raw)
	default:
		return nil, fmt.Errorf("unsupported document format %q", format)
	}
}

type jsonNodeExporter interface {
	toJSONNode() (*JsonNode, error)
}

// DocToJSONNode materializes doc as a *JsonNode object tree suitable for
// compiled schema validation callbacks.
func DocToJSONNode(doc VerbatimDoc) (*JsonNode, error) {
	if doc == nil {
		return nil, fmt.Errorf("nil document")
	}
	if exp, ok := doc.(jsonNodeExporter); ok {
		return exp.toJSONNode()
	}
	return nil, fmt.Errorf("document format %q cannot be materialized as JSON tree", doc.Format())
}

type jsonDocAdapter struct {
	root *JsonNode
}

func (j *jsonDocAdapter) Format() string { return "json" }

func (j *jsonDocAdapter) GetPath(dotPath string) (*JsonNode, bool) {
	return j.root.GetPath(dotPath)
}

func (j *jsonDocAdapter) SetPath(dotPath string, rawJSON []byte) error {
	val, err := ParseStrictJSON(rawJSON)
	if err != nil {
		return err
	}
	return j.root.SetPath(dotPath, val)
}

func (j *jsonDocAdapter) DeletePath(dotPath string) bool {
	deleted, err := j.root.DeletePath(dotPath)
	return err == nil && deleted
}

func (j *jsonDocAdapter) Bytes() []byte {
	return j.root.Bytes()
}

func (j *jsonDocAdapter) toJSONNode() (*JsonNode, error) {
	return j.root, nil
}
