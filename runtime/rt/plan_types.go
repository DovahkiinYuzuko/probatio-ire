package rt

import (
	"errors"
	"fmt"
	"strings"
)

// ConstraintRule serializes a single named-type refinement rule inside a plan file.
type ConstraintRule struct {
	Kind    string   `json:"kind"`
	MinInt  *int64   `json:"min_int,omitempty"`
	MaxInt  *int64   `json:"max_int,omitempty"`
	MinFlt  *float64 `json:"min_flt,omitempty"`
	MaxFlt  *float64 `json:"max_flt,omitempty"`
	IsFloat bool     `json:"is_float,omitempty"`
	Arg     string   `json:"arg,omitempty"`
}

// Int64Ptr returns a pointer to v (helper for generated schema rule literals).
func Int64Ptr(v int64) *int64 { return &v }

// Float64Ptr returns a pointer to v (helper for generated schema rule literals).
func Float64Ptr(v float64) *float64 { return &v }

// SchemaFieldRule describes the strict validation contract for a single schema field.
type SchemaFieldRule struct {
	Path           string           `json:"path"`
	Base           string           `json:"base"` // "string", "int", "float64", "bool"
	Optional       bool             `json:"optional,omitempty"`
	IsUnion        bool             `json:"is_union,omitempty"`
	StringLiterals []string         `json:"string_literals,omitempty"`
	IntLiterals    []int64          `json:"int_literals,omitempty"`
	FloatLiterals  []float64        `json:"float_literals,omitempty"`
	BoolLiterals   []bool           `json:"bool_literals,omitempty"`
	Constraints    []ConstraintRule `json:"constraints,omitempty"`
}

// SchemaRule bundles a schema's bound file and field rules for external plan appliers.
type SchemaRule struct {
	File   string            `json:"file"`
	Fields []SchemaFieldRule `json:"fields"`
}

// PlanFileSpec pins the expected pre-apply SHA-256 hash of a schema file.
type PlanFileSpec struct {
	Schema string `json:"schema"`
	File   string `json:"file"`
	SHA256 string `json:"sha256"`
}

// InvariantRule serializes a 2-state business invariant declared in .ire
// referencing pre-apply old(Schema.key) and post-apply new(Schema.key) values.
type InvariantRule struct {
	Name    string   `json:"name"`
	Expr    string   `json:"expr"`
	Schemas []string `json:"schemas,omitempty"`
}

// InvariantError reports that a staged transaction violated a declared 2-state invariant.
type InvariantError struct {
	Name   string
	Expr   string
	Reason string
}

func (e *InvariantError) Error() string {
	if e.Reason != "" {
		return fmt.Sprintf("rollback: invariant %s (%s) violated: %s", e.Name, e.Expr, e.Reason)
	}
	return fmt.Sprintf("rollback: invariant %s (%s) violated", e.Name, e.Expr)
}

// PlanWitness carries verifiable proof-tag preconditions attached to a dry-run plan.
type PlanWitness struct {
	ID         string            `json:"id"`
	Tag        string            `json:"tag"`
	BoundKey   string            `json:"bound_key,omitempty"`
	Flow       string            `json:"flow"`
	FileSHA256 map[string]string `json:"file_sha256,omitempty"`
	Reads      map[string]string `json:"reads,omitempty"` // "Schema.key" -> raw JSON literal
	Proves     string            `json:"proves,omitempty"`
	Consumed   bool              `json:"consumed,omitempty"`
	Scope      string            `json:"scope,omitempty"`
}

// PlanRead records an external pre-apply snapshot read performed by Tx before
// any staged mutation on an overlapping key.
type PlanRead struct {
	Schema  string `json:"schema"`
	File    string `json:"file"`
	Key     string `json:"key"`
	Value   string `json:"value,omitempty"`
	Missing bool   `json:"missing,omitempty"`
}

// LeanBVSolverName is the canonical verifier identifier for Lean 4 `bv_decide`.
const LeanBVSolverName = "lean-bv-decide"

// ValidateProofAxiomCategory checks one normalized axiom category stored in
// proof.lock.json or plan.json proof_meta.
func ValidateProofAxiomCategory(cat string, allowNativeBVDecide bool) error {
	switch cat {
	case "propext", "Classical.choice", "Quot.sound":
		return nil
	case "_native.bv_decide":
		if !allowNativeBVDecide {
			return fmt.Errorf("disallowed axiom category %q", cat)
		}
		return nil
	case "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler":
		return fmt.Errorf("forbidden axiom category %q", cat)
	default:
		return fmt.Errorf("unknown or disallowed axiom category %q", cat)
	}
}

// PlanProofMeta attaches proof.lock.json verification provenance to a dry-run plan.
type PlanProofMeta struct {
	Verifier        string   `json:"verifier"`
	Logic           string   `json:"logic"`
	ProofLockSHA256 string   `json:"proof_lock_sha256"`
	LeanToolchain   string   `json:"lean_toolchain,omitempty"`
	Axioms          []string `json:"axioms,omitempty"`
	VerifiedVCs     int      `json:"verified_vcs"`
	KernelChecked   bool     `json:"kernel_checked"`
	Signed          bool     `json:"signed,omitempty"`
	KeyID           string   `json:"key_id,omitempty"`
}

// PlanDoc is the serialized root schema of a Probatio Ire dry-run plan.
type PlanDoc struct {
	DryRun         bool                  `json:"dry_run"`
	Count          int                   `json:"count"`
	ManifestSHA256 string                `json:"manifest_sha256,omitempty"`
	Args           []string              `json:"args,omitempty"`
	Files          []PlanFileSpec        `json:"files"`
	BaseFiles      []PlanFileSpec        `json:"base_files,omitempty"`
	Schemas        map[string]SchemaRule `json:"schemas"`
	Reads          []PlanRead            `json:"reads"`
	Plan           []PlanOp              `json:"plan"`
	Witnesses      []PlanWitness         `json:"witnesses,omitempty"`
	ProofMeta      *PlanProofMeta        `json:"proof_meta,omitempty"`
}

// SchemaSpec registers one schema file and its strict compiled validator.
type SchemaSpec struct {
	Name     string
	File     string
	Validate func(root *JsonNode) error
	Rule     *SchemaRule
}

// TraceEvent records a single ordered schema access event attributed to a flow.
type TraceEvent struct {
	Sequence  int    `json:"sequence"`
	Flow      string `json:"flow"`
	Operation string `json:"operation"` // "read", "write", or "delete"
	Schema    string `json:"schema"`
	File      string `json:"file,omitempty"`
	Key       string `json:"key"`
	Origin    string `json:"origin"`
	Result    string `json:"result"` // "success", "missing", or "error"
}

// PlanOp records a single staged mutation produced by `emit`.
type PlanOp struct {
	Flow        string   `json:"flow,omitempty"`
	Schema      string   `json:"schema"`
	File        string   `json:"file"`
	Op          string   `json:"op"` // "set" or "delete"
	Key         string   `json:"key"`
	Dynamic     bool     `json:"dynamic,omitempty"`
	Allow       []string `json:"allow,omitempty"`
	NewRaw      []byte   `json:"-"`
	OldJSON     string   `json:"old,omitempty"`
	NewJSON     string   `json:"new,omitempty"`
	Origin      string   `json:"origin,omitempty"`
	WitnessRefs []string `json:"witness_refs,omitempty"`
}

// ErrFieldMissing is wrapped by ReadNode when a declared key is absent from a document.
var ErrFieldMissing = errors.New("missing required field")

// BoundaryError reports a dynamic write/delete targeting a key outside allow.
type BoundaryError struct {
	File    string
	Key     string
	Allowed []string
}

func (e *BoundaryError) Error() string {
	return fmt.Sprintf("rollback on %s: key %q is outside write boundary [%s]", e.File, e.Key, strings.Join(e.Allowed, ", "))
}

// SchemaError reports that staged writes violated the schema's type constraints.
type SchemaError struct {
	File   string
	Reason string
}

func (e *SchemaError) Error() string {
	return fmt.Sprintf("rollback on %s: schema validation failed: %s", e.File, e.Reason)
}

// ConflictError reports that the on-disk file changed between snapshot read and commit.
type ConflictError struct {
	File        string
	ExpectedSHA string
	ActualSHA   string
}

func (e *ConflictError) Error() string {
	exp := e.ExpectedSHA
	if len(exp) > 12 {
		exp = exp[:12]
	}
	act := e.ActualSHA
	if len(act) > 12 {
		act = act[:12]
	}
	return fmt.Sprintf("rollback on %s: concurrent external modification detected (expected sha256 %s, got %s)", e.File, exp, act)
}
