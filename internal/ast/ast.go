package ast

// Pos marks a 1-based location inside a .ire source file.
type Pos struct {
	File string
	Line int
	Col  int
}

// Program aggregates one or more parsed .ire source files.
type Program struct {
	Files []*File
}

// File holds the top-level declarations parsed from a single .ire file.
type File struct {
	Path      string
	IsStdlib  bool
	Decls     []Decl
	Terminals []*TerminalDecl
}

// Decl is implemented by all top-level declaration nodes.
type Decl interface {
	declNode()
	GetPos() Pos
}

// Stmt is implemented by all statement nodes.
type Stmt interface {
	stmtNode()
	GetPos() Pos
}

// Expr is implemented by all expression nodes.
type Expr interface {
	exprNode()
	GetPos() Pos
}

// --- Type syntax ---

type TypeRefKind int

const (
	TypeNamed TypeRefKind = iota
	TypeUnion
	TypeRefined
	TypeGeneric // List<T>, Map<K, V>, Result<T, E>
)

type LitKind int

const (
	LitString LitKind = iota
	LitInt
	LitFloat
	LitBool
)

type Literal struct {
	Pos   Pos
	Kind  LitKind
	Str   string
	Int   int64
	Float float64
	Raw   string
	Bool  bool
}

type Constraint struct {
	Pos     Pos
	Kind    string // nonempty, len, range, pattern, contains, prefix, suffix
	MinInt  int64
	MaxInt  int64
	MinFlt  float64
	MaxFlt  float64
	IsFloat bool
	Arg     string
}

type TypeRef struct {
	Pos         Pos
	Kind        TypeRefKind
	Name        string
	Optional    bool
	Args        []*TypeRef   // for TypeGeneric
	Literals    []Literal    // for TypeUnion
	Constraints []Constraint // for TypeRefined
}

// --- Declarations ---

type TypeDecl struct {
	Pos     Pos
	Name    string
	Body    *TypeRef
	Accepts []Literal
	Rejects []Literal
}

type TagParam struct {
	Name string
	Type *TypeRef // optional parameter type annotation
}

type TagDecl struct {
	Pos         Pos
	Name        string
	Param       string     // populated when len(Params) == 1 for convenience
	Params      []TagParam // optional 0..N binding parameters, e.g. tag RolloutApproved(flag: FlagName, next: Percent)
	Proves      Expr       // optional boolean contract expression: tag Name(...) proves (<expr>)
	ScopedUnder []string   // optional parent tag names: tag Child scoped under ParentA, ParentB
}

// TerminalDecl declares an opt-in valid terminal proof-tag state (empty Tags denotes {}).
type TerminalDecl struct {
	Pos  Pos
	Tags []string
}

// InvariantDecl declares a 2-state business invariant over pre-apply old(Schema.key)
// and post-apply new(Schema.key) snapshots.
type InvariantDecl struct {
	Pos  Pos
	Name string
	Expr Expr
}

type FieldDecl struct {
	Pos  Pos
	Name string // field identifier in struct, dot-path in schema
	Type *TypeRef
}

type StructDecl struct {
	Pos    Pos
	Name   string
	Fields []FieldDecl
}

type SchemaDecl struct {
	Pos    Pos
	Name   string
	File   string
	Fields []FieldDecl
}

type ConstDecl struct {
	Pos   Pos
	Name  string
	Type  *TypeRef
	Value Expr
}

type ImportDecl struct {
	Pos  Pos
	Path string
}

type OpaqueTypeDecl struct {
	Pos       Pos
	Name      string
	GoPkg     string
	GoType    string
	IsPointer bool
}

type Param struct {
	Pos    Pos
	Name   string
	Type   *TypeRef
	GoType string // optional Go width annotation on extern params (e.g. "int64", "rune")
}

type ExternDecl struct {
	Pos          Pos
	Pure         bool
	GoPkg        string // e.g. "strings"
	GoSymbol     string // e.g. "ToUpper"
	LocalName    string // defaults to GoSymbol if no `as` alias
	Params       []Param
	Return       *TypeRef
	ReturnGoType string // optional Go width annotation on extern return (e.g. "int64")
	LiftMode     string // "", "error", or "bool"
}

type CapRef struct {
	Pos    Pos
	Schema string
	Key    string // empty means whole schema file
}

type FuncDecl struct {
	Pos      Pos
	IsFlow   bool
	Name     string
	Params   []Param
	Return   *TypeRef // nil means Unit
	Reads    []CapRef
	Writes   []CapRef
	Requires []string
	Consumes []string
	Produces []string
	Body     *BlockStmt
}

func (d *ImportDecl) declNode()     {}
func (d *OpaqueTypeDecl) declNode() {}
func (d *TypeDecl) declNode()   {}
func (d *TagDecl) declNode()       {}
func (d *TerminalDecl) declNode()  {}
func (d *InvariantDecl) declNode() {}
func (d *StructDecl) declNode() {}
func (d *SchemaDecl) declNode() {}
func (d *ConstDecl) declNode()  {}
func (d *ExternDecl) declNode() {}
func (d *FuncDecl) declNode()   {}

func (d *ImportDecl) GetPos() Pos     { return d.Pos }
func (d *OpaqueTypeDecl) GetPos() Pos { return d.Pos }
func (d *TypeDecl) GetPos() Pos   { return d.Pos }
func (d *TagDecl) GetPos() Pos       { return d.Pos }
func (d *TerminalDecl) GetPos() Pos  { return d.Pos }
func (d *InvariantDecl) GetPos() Pos { return d.Pos }
func (d *StructDecl) GetPos() Pos { return d.Pos }
func (d *SchemaDecl) GetPos() Pos { return d.Pos }
func (d *ConstDecl) GetPos() Pos  { return d.Pos }
func (d *ExternDecl) GetPos() Pos { return d.Pos }
func (d *FuncDecl) GetPos() Pos   { return d.Pos }

// --- Statements ---

type BlockStmt struct {
	Pos   Pos
	Stmts []Stmt
}

type LetStmt struct {
	Pos     Pos
	Mutable bool // true for `var`, false for `let`
	Name    string
	Type    *TypeRef // optional annotation
	Value   Expr
}

type AssignStmt struct {
	Pos   Pos
	Name  string
	Value Expr
}

type ReturnStmt struct {
	Pos   Pos
	Value Expr // may be nil for bare `return` in Unit fn/flow
}

type EmitKind int

const (
	EmitSet EmitKind = iota
	EmitSetDynamic
	EmitDeleteDynamic
)

type EmitStmt struct {
	Pos    Pos
	Kind   EmitKind
	Schema string
	Key    string // static dot path for EmitSet
	KeyExp Expr   // dynamic key expr for EmitSetDynamic / EmitDeleteDynamic
	Value  Expr   // nil for EmitDeleteDynamic
}

type IfBranch struct {
	Pos  Pos
	Cond Expr
	Body *BlockStmt
}

type IfStmt struct {
	Pos      Pos
	Branches []IfBranch
	Else     *BlockStmt // optional
}

type ForInStmt struct {
	Pos  Pos
	Var  string
	Iter Expr
	Body *BlockStmt
}

type WhileStmt struct {
	Pos  Pos
	Cond Expr
	Body *BlockStmt
}

type BranchStmt struct {
	Pos  Pos
	Kind string // "break" or "continue"
}

type ExprStmt struct {
	Pos  Pos
	Expr Expr
}

func (s *BlockStmt) stmtNode()  {}
func (s *LetStmt) stmtNode()    {}
func (s *AssignStmt) stmtNode() {}
func (s *ReturnStmt) stmtNode() {}
func (s *EmitStmt) stmtNode()   {}
func (s *IfStmt) stmtNode()     {}
func (s *ForInStmt) stmtNode()  {}
func (s *WhileStmt) stmtNode()  {}
func (s *BranchStmt) stmtNode() {}
func (s *ExprStmt) stmtNode()   {}

func (s *BlockStmt) GetPos() Pos  { return s.Pos }
func (s *LetStmt) GetPos() Pos    { return s.Pos }
func (s *AssignStmt) GetPos() Pos { return s.Pos }
func (s *ReturnStmt) GetPos() Pos { return s.Pos }
func (s *EmitStmt) GetPos() Pos   { return s.Pos }
func (s *IfStmt) GetPos() Pos     { return s.Pos }
func (s *ForInStmt) GetPos() Pos  { return s.Pos }
func (s *WhileStmt) GetPos() Pos  { return s.Pos }
func (s *BranchStmt) GetPos() Pos { return s.Pos }
func (s *ExprStmt) GetPos() Pos   { return s.Pos }

// --- Expressions ---

type LitExpr struct {
	Lit Literal
}

type InterpPart struct {
	IsExpr bool
	Text   string
	Expr   Expr
}

type InterpExpr struct {
	Pos   Pos
	Parts []InterpPart
}

type IdentExpr struct {
	Pos  Pos
	Name string
}

type UnaryExpr struct {
	Pos Pos
	Op  string // "-", "!"
	X   Expr
}

type BinaryExpr struct {
	Pos Pos
	Op  string // +, -, *, /, %, ==, !=, <, <=, >, >=, &&, ||
	X   Expr
	Y   Expr
}

type TryExpr struct {
	Pos Pos
	X   Expr // postfix ?
}

type CallExpr struct {
	Pos  Pos
	Fun  Expr
	Args []Expr
}

type FieldExpr struct {
	Pos   Pos
	X     Expr
	Field string
}

type FieldInit struct {
	Pos   Pos
	Name  string
	Value Expr
}

type StructLitExpr struct {
	Pos    Pos
	Name   string
	Fields []FieldInit
}

type WithExpr struct {
	Pos     Pos
	Base    Expr
	Updates []FieldInit
}

type ListLitExpr struct {
	Pos   Pos
	Elems []Expr
}

type MapEntry struct {
	Pos   Pos
	Key   Expr
	Value Expr
}

type MapLitExpr struct {
	Pos     Pos
	Entries []MapEntry
}

type PatternKind int

const (
	PatWildcard PatternKind = iota
	PatLiterals             // "a" | "b"
	PatSome                 // Some(x) or Some(_)
	PatNone                 // None
	PatOk                   // Ok(x) or Ok(_)
	PatErr                  // Err(e) or Err(_)
)

type Pattern struct {
	Pos      Pos
	Kind     PatternKind
	Literals []Literal
	Bind     string // empty or "_" for discard
}

type MatchArm struct {
	Pos     Pos
	Pattern Pattern
	Body    *BlockStmt // non-nil for block arm
	Expr    Expr       // non-nil for expression arm
}

type MatchExpr struct {
	Pos     Pos
	Subject Expr
	Arms    []MatchArm
}

func (e *LitExpr) exprNode()       {}
func (e *InterpExpr) exprNode()    {}
func (e *IdentExpr) exprNode()     {}
func (e *UnaryExpr) exprNode()     {}
func (e *BinaryExpr) exprNode()    {}
func (e *TryExpr) exprNode()       {}
func (e *CallExpr) exprNode()      {}
func (e *FieldExpr) exprNode()     {}
func (e *StructLitExpr) exprNode() {}
func (e *WithExpr) exprNode()      {}
func (e *ListLitExpr) exprNode()   {}
func (e *MapLitExpr) exprNode()    {}
func (e *MatchExpr) exprNode()     {}

func (e *LitExpr) GetPos() Pos       { return e.Lit.Pos }
func (e *InterpExpr) GetPos() Pos    { return e.Pos }
func (e *IdentExpr) GetPos() Pos     { return e.Pos }
func (e *UnaryExpr) GetPos() Pos     { return e.Pos }
func (e *BinaryExpr) GetPos() Pos    { return e.Pos }
func (e *TryExpr) GetPos() Pos       { return e.Pos }
func (e *CallExpr) GetPos() Pos      { return e.Pos }
func (e *FieldExpr) GetPos() Pos     { return e.Pos }
func (e *StructLitExpr) GetPos() Pos { return e.Pos }
func (e *WithExpr) GetPos() Pos      { return e.Pos }
func (e *ListLitExpr) GetPos() Pos   { return e.Pos }
func (e *MapLitExpr) GetPos() Pos    { return e.Pos }
func (e *MatchExpr) GetPos() Pos     { return e.Pos }
