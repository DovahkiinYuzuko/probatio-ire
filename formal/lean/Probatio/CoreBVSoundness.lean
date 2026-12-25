import Probatio.Prelude

namespace Probatio.CoreBV

open Probatio.Prelude

/-- Binary arithmetic operators lowered from Core IR into QF_BV. -/
inductive BinOp where
  | add
  | sub
  | mul
  | div
  | mod
  deriving DecidableEq, Repr

/-- Unary arithmetic operators lowered from Core IR into QF_BV. -/
inductive UnOp where
  | neg
  deriving DecidableEq, Repr

/-- Pure atom (variable or 64-bit signed literal). -/
inductive Atom (Var : Type) where
  | lit (v : BitVec 64)
  | var (x : Var)
  deriving Repr

/-- Exact trapping-int64 environment. -/
abbrev IntEnv (Var : Type) := Var → Int

/-- Wrap-around 64-bit bit-vector environment produced by `encode_bv.go`. -/
abbrev BVEnv (Var : Type) := Var → BitVec 64

/-- Core IR statements covered by the QF_BV pure-function lowering. -/
inductive Stmt (Var : Type) where
  | letCopy (dst : Var) (src : Atom Var)
  | letUn (dst : Var) (op : UnOp) (arg : Atom Var)
  | letBin (dst : Var) (op : BinOp) (lhs rhs : Atom Var)
  | guarded (cond : BVEnv Var → Bool) (body : List (Stmt Var))

/-- Predicate stating that exact integer values match 64-bit signed bit-vectors. -/
def EnvMatches {Var : Type} (iEnv : IntEnv Var) (bEnv : BVEnv Var) : Prop :=
  ∀ x, iEnv x = (bEnv x).toInt

def evalAtomInt {Var : Type} (iEnv : IntEnv Var) : Atom Var → Int
  | .lit v => v.toInt
  | .var x => iEnv x

def evalAtomBV {Var : Type} (bEnv : BVEnv Var) : Atom Var → BitVec 64
  | .lit v => v
  | .var x => bEnv x

theorem evalAtom_matches {Var : Type} {iEnv : IntEnv Var} {bEnv : BVEnv Var}
    (hm : EnvMatches iEnv bEnv) (a : Atom Var) :
    evalAtomInt iEnv a = (evalAtomBV bEnv a).toInt := by
  cases a with
  | lit v => rfl
  | var x => exact hm x

def updateEnv {Var α : Type} [DecidableEq Var] (env : Var → α) (dst : Var) (val : α) : Var → α :=
  fun x => if x = dst then val else env x

theorem envMatches_update {Var : Type} [DecidableEq Var]
    {iEnv : IntEnv Var} {bEnv : BVEnv Var}
    (hm : EnvMatches iEnv bEnv) (dst : Var) (iv : Int) (bv : BitVec 64)
    (hv : iv = bv.toInt) :
    EnvMatches (updateEnv iEnv dst iv) (updateEnv bEnv dst bv) := by
  intro x
  unfold updateEnv
  by_cases hx : x = dst
  · simp [hx, hv]
  · simp [hx, hm x]

def evalUnBV : UnOp → BitVec 64 → BitVec 64
  | .neg, a => -a

def unOkBV : UnOp → BitVec 64 → Bool
  | .neg, a => negOk a

def evalUnTrap : UnOp → Int → Option Int
  | .neg, a =>
    let r := -a
    if inI64Int r then some r else none

def evalBinBV : BinOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => smtSdiv a b
  | .mod, a, b => smtSrem a b

def binOkBV : BinOp → BitVec 64 → BitVec 64 → Bool
  | .add, a, b => addOk a b
  | .sub, a, b => subOk a b
  | .mul, a, b => mulOk a b
  | .div, a, b => divOk a b
  | .mod, a, b => modOk a b

def evalBinTrap : BinOp → Int → Int → Option Int
  | .add, a, b =>
    let r := a + b
    if inI64Int r then some r else none
  | .sub, a, b =>
    let r := a - b
    if inI64Int r then some r else none
  | .mul, a, b =>
    let r := a * b
    if inI64Int r then some r else none
  | .div, a, b =>
    if b = 0 then none
    else
      let r := Int.tdiv a b
      if inI64Int r then some r else none
  | .mod, a, b =>
    if b = 0 then none
    else if inI64Int (Int.tdiv a b) then some (Int.tmod a b) else none

theorem un_sound (op : UnOp) (a : BitVec 64) (hok : unOkBV op a = true) :
    evalUnTrap op a.toInt = some (evalUnBV op a).toInt := by
  cases op with
  | neg =>
    have hin : inI64Int (-a.toInt) := (negOk_iff_inI64Int a).mp hok
    have heq : (-a).toInt = -a.toInt := bvneg_toInt_of_negOk a hok
    simp [evalUnTrap, evalUnBV, hin, heq]

theorem bin_sound (op : BinOp) (a b : BitVec 64) (hok : binOkBV op a b = true) :
    evalBinTrap op a.toInt b.toInt = some (evalBinBV op a b).toInt := by
  cases op with
  | add =>
    have hin : inI64Int (a.toInt + b.toInt) := (addOk_iff_inI64Int a b).mp hok
    have heq : (a + b).toInt = a.toInt + b.toInt := bvadd_toInt_of_addOk a b hok
    simp [evalBinTrap, evalBinBV, hin, heq]
  | sub =>
    have hin : inI64Int (a.toInt - b.toInt) := (subOk_iff_inI64Int a b).mp hok
    have heq : (a - b).toInt = a.toInt - b.toInt := bvsub_toInt_of_subOk a b hok
    simp [evalBinTrap, evalBinBV, hin, heq]
  | mul =>
    have hin : inI64Int (a.toInt * b.toInt) := (mulOk_iff_inI64Int a b).mp hok
    have heq : (a * b).toInt = a.toInt * b.toInt := bvmul_toInt_of_mulOk a b hok
    simp [evalBinTrap, evalBinBV, hin, heq]
  | div =>
    have ⟨hbne, hin⟩ := (divOk_iff_safe a b).mp hok
    have heq : (smtSdiv a b).toInt = Int.tdiv a.toInt b.toInt := smtSdiv_toInt_of_divOk a b hok
    simp [evalBinTrap, evalBinBV, hbne, hin, heq]
  | mod =>
    have ⟨hbne, hin⟩ := (modOk_iff_safe a b).mp hok
    have heq : (smtSrem a b).toInt = Int.tmod a.toInt b.toInt := smtSrem_toInt_of_modOk a b hok
    simp [evalBinTrap, evalBinBV, hbne, hin, heq]

mutual
  /--
  `encode_bv.go`-style lowering: unconditionally binds the wrap-around `BitVec 64`
  result (never assuming prior `*_ok`).
  -/
  def bvExecStmt {Var : Type} [DecidableEq Var] (bEnv : BVEnv Var) : Stmt Var → BVEnv Var
    | .letCopy dst src => updateEnv bEnv dst (evalAtomBV bEnv src)
    | .letUn dst op arg => updateEnv bEnv dst (evalUnBV op (evalAtomBV bEnv arg))
    | .letBin dst op lhs rhs => updateEnv bEnv dst (evalBinBV op (evalAtomBV bEnv lhs) (evalAtomBV bEnv rhs))
    | .guarded cond body =>
      if cond bEnv then bvExecProg bEnv body else bEnv

  def bvExecProg {Var : Type} [DecidableEq Var] (bEnv : BVEnv Var) : List (Stmt Var) → BVEnv Var
    | [] => bEnv
    | s :: rest => bvExecProg (bvExecStmt bEnv s) rest
end

mutual
  /--
  All independent VCs hold under activation guard `act` when evaluated solely on the
  unassumed wrap-around `BitVec 64` environment produced by `bvExecStmt` / `bvExecProg`.
  -/
  def vcsHoldStmt {Var : Type} [DecidableEq Var] (act : Bool) (bEnv : BVEnv Var) : Stmt Var → Prop
    | .letCopy _ _ => True
    | .letUn _ op arg => act = true → unOkBV op (evalAtomBV bEnv arg) = true
    | .letBin _ op lhs rhs => act = true → binOkBV op (evalAtomBV bEnv lhs) (evalAtomBV bEnv rhs) = true
    | .guarded cond body => vcsHoldProg (act && cond bEnv) bEnv body

  def vcsHoldProg {Var : Type} [DecidableEq Var] (act : Bool) (bEnv : BVEnv Var) : List (Stmt Var) → Prop
    | [] => True
    | s :: rest => vcsHoldStmt act bEnv s ∧ vcsHoldProg act (bvExecStmt bEnv s) rest
end

mutual
  /-- Trapping int64 semantics (returns `none` on any overflow or div/mod trap). -/
  def trapExecStmt {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (iEnv : IntEnv Var) : Stmt Var → Option (IntEnv Var)
    | .letCopy dst src => some (updateEnv iEnv dst (evalAtomInt iEnv src))
    | .letUn dst op arg =>
      match evalUnTrap op (evalAtomInt iEnv arg) with
      | some v => some (updateEnv iEnv dst v)
      | none => none
    | .letBin dst op lhs rhs =>
      match evalBinTrap op (evalAtomInt iEnv lhs) (evalAtomInt iEnv rhs) with
      | some v => some (updateEnv iEnv dst v)
      | none => none
    | .guarded cond body =>
      if liftCond cond iEnv then trapExecProg liftCond iEnv body else some iEnv

  def trapExecProg {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (iEnv : IntEnv Var) : List (Stmt Var) → Option (IntEnv Var)
    | [] => some iEnv
    | s :: rest =>
      match trapExecStmt liftCond iEnv s with
      | some iEnv' => trapExecProg liftCond iEnv' rest
      | none => none
end

/-- Condition agreement: guard predicates depend only on the matching integer/bit-vector values. -/
def CondConsistent {Var : Type} (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool) : Prop :=
  ∀ (cond : BVEnv Var → Bool) (iEnv : IntEnv Var) (bEnv : BVEnv Var),
    EnvMatches iEnv bEnv → liftCond cond iEnv = cond bEnv

mutual
  /--
  Main soundness theorem for Core IR -> QF_BV lowering (matching `internal/smt/encode_bv.go`):
  Even though prior `add_ok`/`sub_ok`/`mul_ok`/`neg_ok`/`div_ok`/`mod_ok` predicates are NOT added
  as assumptions for subsequent statements (instead `bvadd`/etc. are bound unconditionally),
  if every emitted VC holds independently on the unassumed wrap-around BV execution state,
  then the trapping-int64 program never traps and terminates with matching exact integer values.
  -/
  theorem encode_stmt_sound {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (hcond : CondConsistent liftCond)
      (s : Stmt Var) (iEnv : IntEnv Var) (bEnv : BVEnv Var)
      (hm : EnvMatches iEnv bEnv) (hvcs : vcsHoldStmt true bEnv s) :
      ∃ iEnv', trapExecStmt liftCond iEnv s = some iEnv' ∧ EnvMatches iEnv' (bvExecStmt bEnv s) := by
    cases s with
    | letCopy dst src =>
      refine ⟨updateEnv iEnv dst (evalAtomInt iEnv src), rfl, ?_⟩
      exact envMatches_update hm dst _ _ (evalAtom_matches hm src)
    | letUn dst op arg =>
      have hok : unOkBV op (evalAtomBV bEnv arg) = true := hvcs rfl
      have hs := un_sound op (evalAtomBV bEnv arg) hok
      rw [← evalAtom_matches hm arg] at hs
      refine ⟨updateEnv iEnv dst (evalUnBV op (evalAtomBV bEnv arg)).toInt, ?_, ?_⟩
      · simp [trapExecStmt, hs]
      · exact envMatches_update hm dst _ _ rfl
    | letBin dst op lhs rhs =>
      have hok : binOkBV op (evalAtomBV bEnv lhs) (evalAtomBV bEnv rhs) = true := hvcs rfl
      have hs := bin_sound op (evalAtomBV bEnv lhs) (evalAtomBV bEnv rhs) hok
      rw [← evalAtom_matches hm lhs, ← evalAtom_matches hm rhs] at hs
      refine ⟨updateEnv iEnv dst (evalBinBV op (evalAtomBV bEnv lhs) (evalAtomBV bEnv rhs)).toInt, ?_, ?_⟩
      · simp [trapExecStmt, hs]
      · exact envMatches_update hm dst _ _ rfl
    | guarded cond body =>
      have hcEq : liftCond cond iEnv = cond bEnv := hcond cond iEnv bEnv hm
      by_cases hc : cond bEnv = true
      · have hvcsBody : vcsHoldProg true bEnv body := by
          simpa [vcsHoldStmt, hc] using hvcs
        have ⟨iEnv', ht, hm'⟩ := encode_prog_sound liftCond hcond body iEnv bEnv hm hvcsBody
        refine ⟨iEnv', ?_, ?_⟩
        · simp [trapExecStmt, hcEq, hc, ht]
        · simpa [bvExecStmt, hc] using hm'
      · have hcf : cond bEnv = false := by
          cases hcb : cond bEnv
          · rfl
          · exact absurd hcb hc
        refine ⟨iEnv, ?_, ?_⟩
        · simp [trapExecStmt, hcEq, hcf]
        · simpa [bvExecStmt, hcf] using hm

  theorem encode_prog_sound {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (hcond : CondConsistent liftCond)
      (prog : List (Stmt Var)) (iEnv : IntEnv Var) (bEnv : BVEnv Var)
      (hm : EnvMatches iEnv bEnv) (hvcs : vcsHoldProg true bEnv prog) :
      ∃ iEnv', trapExecProg liftCond iEnv prog = some iEnv' ∧ EnvMatches iEnv' (bvExecProg bEnv prog) := by
    cases prog with
    | nil =>
      exact ⟨iEnv, rfl, hm⟩
    | cons s rest =>
      rcases hvcs with ⟨hs, hrest⟩
      have ⟨iEnv1, hts, hm1⟩ := encode_stmt_sound liftCond hcond s iEnv bEnv hm hs
      have ⟨iEnv2, htr, hm2⟩ := encode_prog_sound liftCond hcond rest iEnv1 (bvExecStmt bEnv s) hm1 hrest
      refine ⟨iEnv2, ?_, hm2⟩
      simp [trapExecProg, hts, htr]
end

/--
Direct corollary for the `add` followed by dependent `add` pattern:
`t1 = a + b` emits `addOk a b` as VC1 without adding `addOk a b` to VC2's assumptions,
and binds `t1 := a + b` (wrap-around `bvadd`). Discharging VC1 and VC2 independently
still guarantees trap-free exact int64 execution with matching final value.
-/
theorem unbound_add_ok_chain_sound {Var : Type} [DecidableEq Var]
    (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
    (hcond : CondConsistent liftCond)
    (t1 t2 a b c : Var)
    (iEnv : IntEnv Var) (bEnv : BVEnv Var)
    (hm : EnvMatches iEnv bEnv)
    (vc1 : addOk (bEnv a) (bEnv b) = true)
    (vc2 : addOk (updateEnv bEnv t1 (bEnv a + bEnv b) t1) (updateEnv bEnv t1 (bEnv a + bEnv b) c) = true) :
    ∃ iEnv',
      trapExecProg liftCond iEnv
        [Stmt.letBin t1 .add (.var a) (.var b), Stmt.letBin t2 .add (.var t1) (.var c)] = some iEnv' ∧
      EnvMatches iEnv'
        (updateEnv (updateEnv bEnv t1 (bEnv a + bEnv b)) t2
          (updateEnv bEnv t1 (bEnv a + bEnv b) t1 + updateEnv bEnv t1 (bEnv a + bEnv b) c)) := by
  have hvcs : vcsHoldProg true bEnv
      [Stmt.letBin t1 .add (.var a) (.var b), Stmt.letBin t2 .add (.var t1) (.var c)] := by
    refine ⟨?_, ?_, trivial⟩
    · intro _; exact vc1
    · intro _; exact vc2
  simpa [bvExecProg, bvExecStmt, evalBinBV, evalAtomBV] using
    encode_prog_sound liftCond hcond
      [Stmt.letBin t1 .add (.var a) (.var b), Stmt.letBin t2 .add (.var t1) (.var c)]
      iEnv bEnv hm hvcs

end Probatio.CoreBV
