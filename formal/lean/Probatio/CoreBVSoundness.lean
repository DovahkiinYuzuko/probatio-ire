import Probatio.PreludeCore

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

/-!
## Extended Lowering Soundness (`issue-13.2`)

Models the remaining Core IR constructs lowered by `internal/smt/encode_bv.go`:
- `assign`: guarded reassignment (`ite act val prev`)
- `ite`: two-branch conditional with `else` merge
- `shortCircuit`: `&&` / `||` with `rhsPrep` guarded by `act && guard`
- `matchLit` / `matchVal`: literal pattern matching with exclusive `remCond` guards
  and wildcard default (both statement mode and `ValueMode` result merge)
- `ret`: early return latching (`retVal := ite act v retVal`, `returned := returned || act`)
  with `return_range` VC soundness over `inI64Int` and refinement ranges `[lo, hi]`.
-/

namespace Ext

/-- Short-circuit boolean operators. -/
inductive LogicOp where
  | and
  | or
  deriving DecidableEq, Repr

/-- Encodes a `Bool` as a canonical 64-bit signed bit-vector (`0#64` / `1#64`). -/
def bvOfBool (b : Bool) : BitVec 64 :=
  if b then 1#64 else 0#64

/-- Closed signed 64-bit integer range representing a refinement constraint type. -/
structure IntRange where
  lo : BitVec 64
  hi : BitVec 64

def inRangeBV (r : IntRange) (v : BitVec 64) : Bool :=
  BitVec.sle r.lo v && BitVec.sle v r.hi

def inRangeInt (r : IntRange) (n : Int) : Prop :=
  r.lo.toInt ≤ n ∧ n ≤ r.hi.toInt

theorem inRangeBV_iff_inRangeInt (r : IntRange) (v : BitVec 64) :
    inRangeBV r v = true ↔ inRangeInt r v.toInt := by
  simp only [inRangeBV, inRangeInt, Bool.and_eq_true, BitVec.sle_eq_decide, decide_eq_true_eq]

theorem return_range_implies_inI64Int (r : IntRange) (v : BitVec 64) (h : inRangeBV r v = true) :
    inRangeInt r v.toInt ∧ inI64Int v.toInt := by
  have hr := (inRangeBV_iff_inRangeInt r v).mp h
  have hb := toInt_bounds_64 v
  exact ⟨hr, hb⟩

/-- Wrap-around `BitVec 64` execution state matching `internal/smt/encode_bv.go`. -/
structure BVState (Var : Type) where
  env : BVEnv Var
  returned : Bool
  retVal : BitVec 64

/-- Exact trapping-int64 execution state with return latching. -/
structure IntState (Var : Type) where
  env : IntEnv Var
  returned : Bool
  retVal : Int

/-- State relation between trapping-int64 execution and BV execution. -/
def StateMatches {Var : Type} (iSt : IntState Var) (bSt : BVState Var) : Prop :=
  EnvMatches iSt.env bSt.env ∧ iSt.returned = bSt.returned ∧ iSt.retVal = bSt.retVal.toInt

/-- Active execution guard matching `state.activeCond(pc) = pc && !returned`. -/
def activeCond (pc returned : Bool) : Bool :=
  pc && !returned

/-- Check whether `v` equals any literal in a match arm pattern list. -/
def matchesLits (v : BitVec 64) : List (BitVec 64) → Bool
  | [] => false
  | lit :: rest => (v == lit) || matchesLits v rest

theorem matchesLits_ofInt_eq (iv : Int) (bv : BitVec 64) (h : iv = bv.toInt)
    (lits : List (BitVec 64)) :
    matchesLits (BitVec.ofInt 64 iv) lits = matchesLits bv lits := by
  have hbv : BitVec.ofInt 64 iv = bv := by
    rw [h]
    exact BitVec.ofInt_toInt
  simp [hbv]

/-- Guard for evaluating `rhsPrep` in `CoreOpShortCircuit`. -/
def shortCircuitGuard (op : LogicOp) (lv : Bool) : Bool :=
  match op with
  | .and => lv
  | .or => !lv

/-- Combined result of `&&` / `||`. -/
def shortCircuitCombine (op : LogicOp) (lv rv : Bool) : Bool :=
  match op with
  | .and => lv && rv
  | .or => lv || rv

mutual
  /-- Extended Core IR statements matching `internal/smt/encode_bv.go`. -/
  inductive ExtStmt (Var : Type) where
    | letCopy (dst : Var) (src : Atom Var)
    | letUn (dst : Var) (op : UnOp) (arg : Atom Var)
    | letBin (dst : Var) (op : BinOp) (lhs rhs : Atom Var)
    | assign (dst : Var) (src : Atom Var)
    | ite (cond : BVEnv Var → Bool) (thenBody elseBody : List (ExtStmt Var))
    | shortCircuit (dst : Var) (op : LogicOp) (lhs : BVEnv Var → Bool)
        (rhsPrep : List (ExtStmt Var)) (rhs : BVEnv Var → Bool)
    | matchLit (subj : Atom Var) (arms : ExtMatchArms Var)
    | matchVal (dst : Var) (subj : Atom Var) (arms : ExtValMatchArms Var)
    | ret (src : Atom Var)

  /-- Statement-mode match arms terminated by wildcard/default branch. -/
  inductive ExtMatchArms (Var : Type) where
    | default (body : List (ExtStmt Var))
    | cons (lits : List (BitVec 64)) (body : List (ExtStmt Var)) (rest : ExtMatchArms Var)

  /-- Value-mode match arms terminated by wildcard/default branch carrying a result atom. -/
  inductive ExtValMatchArms (Var : Type) where
    | default (body : List (ExtStmt Var)) (res : Atom Var)
    | cons (lits : List (BitVec 64)) (body : List (ExtStmt Var)) (res : Atom Var)
        (rest : ExtValMatchArms Var)
end

mutual
  /--
  Wrap-around `BitVec 64` semantics matching `internal/smt/encode_bv.go`.
  When `activeCond pc bSt.returned = false`, `ite` merges preserve `bSt` verbatim.
  -/
  def bvExecStmt {Var : Type} [DecidableEq Var] (pc : Bool) (bSt : BVState Var) :
      ExtStmt Var → BVState Var
    | .letCopy dst src =>
      if activeCond pc bSt.returned then
        { bSt with env := updateEnv bSt.env dst (evalAtomBV bSt.env src) }
      else bSt
    | .letUn dst op arg =>
      if activeCond pc bSt.returned then
        { bSt with env := updateEnv bSt.env dst (evalUnBV op (evalAtomBV bSt.env arg)) }
      else bSt
    | .letBin dst op lhs rhs =>
      if activeCond pc bSt.returned then
        { bSt with env := updateEnv bSt.env dst (evalBinBV op (evalAtomBV bSt.env lhs) (evalAtomBV bSt.env rhs)) }
      else bSt
    | .assign dst src =>
      if activeCond pc bSt.returned then
        { bSt with env := updateEnv bSt.env dst (evalAtomBV bSt.env src) }
      else bSt
    | .ite cond thenBody elseBody =>
      if activeCond pc bSt.returned then
        if cond bSt.env then
          bvExecProg pc bSt thenBody
        else
          bvExecProg pc bSt elseBody
      else bSt
    | .shortCircuit dst op lhs rhsPrep rhs =>
      if activeCond pc bSt.returned then
        let lv := lhs bSt.env
        let guard := shortCircuitGuard op lv
        if guard then
          let bSt' := bvExecProg (pc && guard) bSt rhsPrep
          let rv := rhs bSt'.env
          { bSt' with env := updateEnv bSt'.env dst (bvOfBool (shortCircuitCombine op lv rv)) }
        else
          { bSt with env := updateEnv bSt.env dst (bvOfBool lv) }
      else bSt
    | .matchLit subj arms =>
      if activeCond pc bSt.returned then
        bvExecMatchArms pc (evalAtomBV bSt.env subj) bSt arms
      else bSt
    | .matchVal dst subj arms =>
      if activeCond pc bSt.returned then
        bvExecValMatchArms dst pc (evalAtomBV bSt.env subj) bSt arms
      else bSt
    | .ret src =>
      if activeCond pc bSt.returned then
        { bSt with returned := true, retVal := evalAtomBV bSt.env src }
      else bSt

  def bvExecProg {Var : Type} [DecidableEq Var] (pc : Bool) (bSt : BVState Var) :
      List (ExtStmt Var) → BVState Var
    | [] => bSt
    | s :: rest => bvExecProg pc (bvExecStmt pc bSt s) rest

  def bvExecMatchArms {Var : Type} [DecidableEq Var] (pc : Bool) (sv : BitVec 64)
      (bSt : BVState Var) : ExtMatchArms Var → BVState Var
    | .default body => bvExecProg pc bSt body
    | .cons lits body rest =>
      if matchesLits sv lits then
        bvExecProg pc bSt body
      else
        bvExecMatchArms pc sv bSt rest

  def bvExecValMatchArms {Var : Type} [DecidableEq Var] (dst : Var) (pc : Bool) (sv : BitVec 64)
      (bSt : BVState Var) : ExtValMatchArms Var → BVState Var
    | .default body res =>
      let bSt' := bvExecProg pc bSt body
      { bSt' with env := updateEnv bSt'.env dst (evalAtomBV bSt'.env res) }
    | .cons lits body res rest =>
      if matchesLits sv lits then
        let bSt' := bvExecProg pc bSt body
        { bSt' with env := updateEnv bSt'.env dst (evalAtomBV bSt'.env res) }
      else
        bvExecValMatchArms dst pc sv bSt rest
end

mutual
  /--
  Independent VCs emitted by `encode_bv.go` under path condition `pc`, including
  `return_range` (`retPred`) checks on `ret`.
  -/
  def vcsHoldStmt {Var : Type} [DecidableEq Var] (retPred : BitVec 64 → Bool)
      (pc : Bool) (bSt : BVState Var) : ExtStmt Var → Prop
    | .letCopy _ _ => True
    | .letUn _ op arg =>
      activeCond pc bSt.returned = true → unOkBV op (evalAtomBV bSt.env arg) = true
    | .letBin _ op lhs rhs =>
      activeCond pc bSt.returned = true → binOkBV op (evalAtomBV bSt.env lhs) (evalAtomBV bSt.env rhs) = true
    | .assign _ _ => True
    | .ite cond thenBody elseBody =>
      vcsHoldProg retPred (pc && cond bSt.env) bSt thenBody ∧
      vcsHoldProg retPred (pc && !cond bSt.env) bSt elseBody
    | .shortCircuit _ op lhs rhsPrep _ =>
      vcsHoldProg retPred (pc && shortCircuitGuard op (lhs bSt.env)) bSt rhsPrep
    | .matchLit subj arms =>
      vcsHoldMatchArms retPred pc true (evalAtomBV bSt.env subj) bSt arms
    | .matchVal _ subj arms =>
      vcsHoldValMatchArms retPred pc true (evalAtomBV bSt.env subj) bSt arms
    | .ret src =>
      activeCond pc bSt.returned = true → retPred (evalAtomBV bSt.env src) = true

  def vcsHoldProg {Var : Type} [DecidableEq Var] (retPred : BitVec 64 → Bool)
      (pc : Bool) (bSt : BVState Var) : List (ExtStmt Var) → Prop
    | [] => True
    | s :: rest =>
      vcsHoldStmt retPred pc bSt s ∧ vcsHoldProg retPred pc (bvExecStmt pc bSt s) rest

  def vcsHoldMatchArms {Var : Type} [DecidableEq Var] (retPred : BitVec 64 → Bool)
      (pc rem : Bool) (sv : BitVec 64) (bSt : BVState Var) : ExtMatchArms Var → Prop
    | .default body => vcsHoldProg retPred (pc && rem) bSt body
    | .cons lits body rest =>
      let m := matchesLits sv lits
      vcsHoldProg retPred (pc && rem && m) bSt body ∧
      vcsHoldMatchArms retPred pc (rem && !m) sv bSt rest

  def vcsHoldValMatchArms {Var : Type} [DecidableEq Var] (retPred : BitVec 64 → Bool)
      (pc rem : Bool) (sv : BitVec 64) (bSt : BVState Var) : ExtValMatchArms Var → Prop
    | .default body _ => vcsHoldProg retPred (pc && rem) bSt body
    | .cons lits body _ rest =>
      let m := matchesLits sv lits
      vcsHoldProg retPred (pc && rem && m) bSt body ∧
      vcsHoldValMatchArms retPred pc (rem && !m) sv bSt rest
end

mutual
  /-- Exact trapping-int64 semantics for extended Core IR statements. -/
  def trapExecStmt {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (pc : Bool) (iSt : IntState Var) : ExtStmt Var → Option (IntState Var)
    | .letCopy dst src =>
      if activeCond pc iSt.returned then
        some { iSt with env := updateEnv iSt.env dst (evalAtomInt iSt.env src) }
      else some iSt
    | .letUn dst op arg =>
      if activeCond pc iSt.returned then
        match evalUnTrap op (evalAtomInt iSt.env arg) with
        | some v => some { iSt with env := updateEnv iSt.env dst v }
        | none => none
      else some iSt
    | .letBin dst op lhs rhs =>
      if activeCond pc iSt.returned then
        match evalBinTrap op (evalAtomInt iSt.env lhs) (evalAtomInt iSt.env rhs) with
        | some v => some { iSt with env := updateEnv iSt.env dst v }
        | none => none
      else some iSt
    | .assign dst src =>
      if activeCond pc iSt.returned then
        some { iSt with env := updateEnv iSt.env dst (evalAtomInt iSt.env src) }
      else some iSt
    | .ite cond thenBody elseBody =>
      if activeCond pc iSt.returned then
        if liftCond cond iSt.env then
          trapExecProg liftCond pc iSt thenBody
        else
          trapExecProg liftCond pc iSt elseBody
      else some iSt
    | .shortCircuit dst op lhs rhsPrep rhs =>
      if activeCond pc iSt.returned then
        let lv := liftCond lhs iSt.env
        let guard := shortCircuitGuard op lv
        if guard then
          match trapExecProg liftCond (pc && guard) iSt rhsPrep with
          | some iSt' =>
            let rv := liftCond rhs iSt'.env
            some { iSt' with env := updateEnv iSt'.env dst (bvOfBool (shortCircuitCombine op lv rv)).toInt }
          | none => none
        else
          some { iSt with env := updateEnv iSt.env dst (bvOfBool lv).toInt }
      else some iSt
    | .matchLit subj arms =>
      if activeCond pc iSt.returned then
        trapExecMatchArms liftCond pc (BitVec.ofInt 64 (evalAtomInt iSt.env subj)) iSt arms
      else some iSt
    | .matchVal dst subj arms =>
      if activeCond pc iSt.returned then
        trapExecValMatchArms liftCond dst pc (BitVec.ofInt 64 (evalAtomInt iSt.env subj)) iSt arms
      else some iSt
    | .ret src =>
      if activeCond pc iSt.returned then
        some { iSt with returned := true, retVal := evalAtomInt iSt.env src }
      else some iSt

  def trapExecProg {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (pc : Bool) (iSt : IntState Var) : List (ExtStmt Var) → Option (IntState Var)
    | [] => some iSt
    | s :: rest =>
      match trapExecStmt liftCond pc iSt s with
      | some iSt' => trapExecProg liftCond pc iSt' rest
      | none => none

  def trapExecMatchArms {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (pc : Bool) (sv : BitVec 64) (iSt : IntState Var) : ExtMatchArms Var → Option (IntState Var)
    | .default body => trapExecProg liftCond pc iSt body
    | .cons lits body rest =>
      if matchesLits sv lits then
        trapExecProg liftCond pc iSt body
      else
        trapExecMatchArms liftCond pc sv iSt rest

  def trapExecValMatchArms {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (dst : Var) (pc : Bool) (sv : BitVec 64) (iSt : IntState Var) :
      ExtValMatchArms Var → Option (IntState Var)
    | .default body res =>
      match trapExecProg liftCond pc iSt body with
      | some iSt' =>
        some { iSt' with env := updateEnv iSt'.env dst (evalAtomInt iSt'.env res) }
      | none => none
    | .cons lits body res rest =>
      if matchesLits sv lits then
        match trapExecProg liftCond pc iSt body with
        | some iSt' =>
          some { iSt' with env := updateEnv iSt'.env dst (evalAtomInt iSt'.env res) }
        | none => none
      else
        trapExecValMatchArms liftCond dst pc sv iSt rest
end

private theorem bvExecStmt_eq_self_of_inactive {Var : Type} [DecidableEq Var]
    (pc : Bool) (bSt : BVState Var) (s : ExtStmt Var) (h : activeCond pc bSt.returned = false) :
    bvExecStmt pc bSt s = bSt := by
  cases s <;> simp [bvExecStmt, h]

private theorem trapExecStmt_eq_some_self_of_inactive {Var : Type} [DecidableEq Var]
    (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
    (pc : Bool) (iSt : IntState Var) (s : ExtStmt Var) (h : activeCond pc iSt.returned = false) :
    trapExecStmt liftCond pc iSt s = some iSt := by
  cases s <;> simp [trapExecStmt, h]

theorem bvExecProg_retVal_preserved_of_returned {Var : Type} [DecidableEq Var]
    (prog : List (ExtStmt Var)) (pc : Bool) (bSt : BVState Var) (hret : bSt.returned = true) :
    bvExecProg pc bSt prog = bSt := by
  induction prog generalizing bSt with
  | nil => rfl
  | cons s rest ih =>
    have hact : activeCond pc bSt.returned = false := by simp [activeCond, hret]
    rw [bvExecProg, bvExecStmt_eq_self_of_inactive pc bSt s hact]
    exact ih bSt hret

mutual
  /--
  Main extended soundness theorem for Core IR -> QF_BV lowering matching
  `internal/smt/encode_bv.go` (`assign`, `ite`, `shortCircuit`, `matchLit`, `matchVal`,
  and `ret` with `return_range` VC `retPred`).
  -/
  theorem ext_stmt_sound {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (hcond : CondConsistent liftCond)
      (retPred : BitVec 64 → Bool)
      (pc : Bool) (s : ExtStmt Var) (iSt : IntState Var) (bSt : BVState Var)
      (hm : StateMatches iSt bSt)
      (hinv : bSt.returned = true → retPred bSt.retVal = true)
      (hvcs : vcsHoldStmt retPred pc bSt s) :
      ∃ iSt',
        trapExecStmt liftCond pc iSt s = some iSt' ∧
        StateMatches iSt' (bvExecStmt pc bSt s) ∧
        ((bvExecStmt pc bSt s).returned = true → retPred (bvExecStmt pc bSt s).retVal = true) := by
    rcases hm with ⟨hEnv, hRet, hRetVal⟩
    have hactEq : activeCond pc iSt.returned = activeCond pc bSt.returned := by
      simp [activeCond, hRet]
    by_cases hact : activeCond pc bSt.returned = true
    · have hactI : activeCond pc iSt.returned = true := hactEq.trans hact
      have hpc : pc = true := by
        cases pc <;> simp [activeCond] at hact
        rfl
      cases s with
      | letCopy dst src =>
        refine ⟨{ iSt with env := updateEnv iSt.env dst (evalAtomInt iSt.env src) }, ?_, ?_, ?_⟩
        · simp [trapExecStmt, hactI]
        · simp only [bvExecStmt, hact, ↓reduceIte]
          exact ⟨envMatches_update hEnv dst _ _ (evalAtom_matches hEnv src), hRet, hRetVal⟩
        · simpa [bvExecStmt, hact] using hinv
      | letUn dst op arg =>
        have hok : unOkBV op (evalAtomBV bSt.env arg) = true := hvcs hact
        have hs := un_sound op (evalAtomBV bSt.env arg) hok
        rw [← evalAtom_matches hEnv arg] at hs
        refine ⟨{ iSt with env := updateEnv iSt.env dst (evalUnBV op (evalAtomBV bSt.env arg)).toInt }, ?_, ?_, ?_⟩
        · simp [trapExecStmt, hactI, hs]
        · simp only [bvExecStmt, hact, ↓reduceIte]
          exact ⟨envMatches_update hEnv dst _ _ rfl, hRet, hRetVal⟩
        · simpa [bvExecStmt, hact] using hinv
      | letBin dst op lhs rhs =>
        have hok : binOkBV op (evalAtomBV bSt.env lhs) (evalAtomBV bSt.env rhs) = true := hvcs hact
        have hs := bin_sound op (evalAtomBV bSt.env lhs) (evalAtomBV bSt.env rhs) hok
        rw [← evalAtom_matches hEnv lhs, ← evalAtom_matches hEnv rhs] at hs
        refine ⟨{ iSt with env := updateEnv iSt.env dst (evalBinBV op (evalAtomBV bSt.env lhs) (evalAtomBV bSt.env rhs)).toInt }, ?_, ?_, ?_⟩
        · simp [trapExecStmt, hactI, hs]
        · simp only [bvExecStmt, hact, ↓reduceIte]
          exact ⟨envMatches_update hEnv dst _ _ rfl, hRet, hRetVal⟩
        · simpa [bvExecStmt, hact] using hinv
      | assign dst src =>
        refine ⟨{ iSt with env := updateEnv iSt.env dst (evalAtomInt iSt.env src) }, ?_, ?_, ?_⟩
        · simp [trapExecStmt, hactI]
        · simp only [bvExecStmt, hact, ↓reduceIte]
          exact ⟨envMatches_update hEnv dst _ _ (evalAtom_matches hEnv src), hRet, hRetVal⟩
        · simpa [bvExecStmt, hact] using hinv
      | ite cond thenBody elseBody =>
        rcases hvcs with ⟨hThen, hElse⟩
        have hcEq : liftCond cond iSt.env = cond bSt.env := hcond cond iSt.env bSt.env hEnv
        by_cases hc : cond bSt.env = true
        · have hThen' : vcsHoldProg retPred pc bSt thenBody := by
            simpa [hpc, hc] using hThen
          have ⟨iSt', ht, hm', hinv'⟩ :=
            ext_prog_sound liftCond hcond retPred pc thenBody iSt bSt ⟨hEnv, hRet, hRetVal⟩ hinv hThen'
          refine ⟨iSt', ?_, ?_, ?_⟩
          · simp [trapExecStmt, hactI, hcEq, hc, ht]
          · simpa [bvExecStmt, hact, hc] using hm'
          · simpa [bvExecStmt, hact, hc] using hinv'
        · have hcf : cond bSt.env = false := by
            cases hb : cond bSt.env
            · rfl
            · exact absurd hb hc
          have hElse' : vcsHoldProg retPred pc bSt elseBody := by
            simpa [hpc, hcf] using hElse
          have ⟨iSt', ht, hm', hinv'⟩ :=
            ext_prog_sound liftCond hcond retPred pc elseBody iSt bSt ⟨hEnv, hRet, hRetVal⟩ hinv hElse'
          refine ⟨iSt', ?_, ?_, ?_⟩
          · simp [trapExecStmt, hactI, hcEq, hcf, ht]
          · simpa [bvExecStmt, hact, hcf] using hm'
          · simpa [bvExecStmt, hact, hcf] using hinv'
      | shortCircuit dst op lhs rhsPrep rhs =>
        have hlEq : liftCond lhs iSt.env = lhs bSt.env := hcond lhs iSt.env bSt.env hEnv
        by_cases hg : shortCircuitGuard op (lhs bSt.env) = true
        · have hvcsPrep : vcsHoldProg retPred (pc && shortCircuitGuard op (lhs bSt.env)) bSt rhsPrep := hvcs
          have ⟨iSt1, ht1, hm1, hinv1⟩ :=
            ext_prog_sound liftCond hcond retPred (pc && shortCircuitGuard op (lhs bSt.env))
              rhsPrep iSt bSt ⟨hEnv, hRet, hRetVal⟩ hinv hvcsPrep
          rw [hg, Bool.and_true] at ht1 hm1 hinv1
          rcases hm1 with ⟨hEnv1, hRet1, hRetVal1⟩
          have hrEq : liftCond rhs iSt1.env = rhs (bvExecProg pc bSt rhsPrep).env :=
            hcond rhs iSt1.env _ hEnv1
          refine ⟨{ iSt1 with env := updateEnv iSt1.env dst (bvOfBool (shortCircuitCombine op (lhs bSt.env) (rhs (bvExecProg pc bSt rhsPrep).env))).toInt }, ?_, ?_, ?_⟩
          · simp [trapExecStmt, hactI, hlEq, hg, ht1, hrEq]
          · simp only [bvExecStmt, hact, ↓reduceIte, hg, Bool.and_true]
            exact ⟨envMatches_update hEnv1 dst _ _ rfl, hRet1, hRetVal1⟩
          · simpa [bvExecStmt, hact, hg] using hinv1
        · have hgf : shortCircuitGuard op (lhs bSt.env) = false := by
            cases hb : shortCircuitGuard op (lhs bSt.env)
            · rfl
            · exact absurd hb hg
          refine ⟨{ iSt with env := updateEnv iSt.env dst (bvOfBool (lhs bSt.env)).toInt }, ?_, ?_, ?_⟩
          · simp [trapExecStmt, hactI, hlEq, hgf]
          · simp only [bvExecStmt, hact, ↓reduceIte, hgf]
            exact ⟨envMatches_update hEnv dst _ _ rfl, hRet, hRetVal⟩
          · simpa [bvExecStmt, hact, hgf] using hinv
      | matchLit subj arms =>
        have ⟨iSt', ht, hm', hinv'⟩ :=
          ext_match_arms_sound liftCond hcond retPred pc (evalAtomBV bSt.env subj)
            arms iSt bSt ⟨hEnv, hRet, hRetVal⟩ hinv hvcs
        have hbv : BitVec.ofInt 64 (evalAtomInt iSt.env subj) = evalAtomBV bSt.env subj := by
          rw [evalAtom_matches hEnv subj]
          exact BitVec.ofInt_toInt
        refine ⟨iSt', ?_, ?_, ?_⟩
        · simp [trapExecStmt, hactI, hbv, ht]
        · simpa [bvExecStmt, hact] using hm'
        · simpa [bvExecStmt, hact] using hinv'
      | matchVal dst subj arms =>
        have ⟨iSt', ht, hm', hinv'⟩ :=
          ext_val_match_arms_sound liftCond hcond retPred dst pc (evalAtomBV bSt.env subj)
            arms iSt bSt ⟨hEnv, hRet, hRetVal⟩ hinv hvcs
        have hbv : BitVec.ofInt 64 (evalAtomInt iSt.env subj) = evalAtomBV bSt.env subj := by
          rw [evalAtom_matches hEnv subj]
          exact BitVec.ofInt_toInt
        refine ⟨iSt', ?_, ?_, ?_⟩
        · simp [trapExecStmt, hactI, hbv, ht]
        · simpa [bvExecStmt, hact] using hm'
        · simpa [bvExecStmt, hact] using hinv'
      | ret src =>
        have hpred : retPred (evalAtomBV bSt.env src) = true := hvcs hact
        refine ⟨{ iSt with returned := true, retVal := evalAtomInt iSt.env src }, ?_, ?_, ?_⟩
        · simp [trapExecStmt, hactI]
        · simp only [bvExecStmt, hact, ↓reduceIte]
          exact ⟨hEnv, rfl, evalAtom_matches hEnv src⟩
        · intro _
          simpa [bvExecStmt, hact] using hpred
    · have hactf : activeCond pc bSt.returned = false := by
        cases h : activeCond pc bSt.returned
        · rfl
        · exact absurd h hact
      have hactIf : activeCond pc iSt.returned = false := hactEq.trans hactf
      refine ⟨iSt, ?_, ?_, ?_⟩
      · exact trapExecStmt_eq_some_self_of_inactive liftCond pc iSt s hactIf
      · rw [bvExecStmt_eq_self_of_inactive pc bSt s hactf]
        exact ⟨hEnv, hRet, hRetVal⟩
      · rw [bvExecStmt_eq_self_of_inactive pc bSt s hactf]
        exact hinv

  theorem ext_prog_sound {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (hcond : CondConsistent liftCond)
      (retPred : BitVec 64 → Bool)
      (pc : Bool) (prog : List (ExtStmt Var)) (iSt : IntState Var) (bSt : BVState Var)
      (hm : StateMatches iSt bSt)
      (hinv : bSt.returned = true → retPred bSt.retVal = true)
      (hvcs : vcsHoldProg retPred pc bSt prog) :
      ∃ iSt',
        trapExecProg liftCond pc iSt prog = some iSt' ∧
        StateMatches iSt' (bvExecProg pc bSt prog) ∧
        ((bvExecProg pc bSt prog).returned = true → retPred (bvExecProg pc bSt prog).retVal = true) := by
    cases prog with
    | nil =>
      exact ⟨iSt, rfl, hm, hinv⟩
    | cons s rest =>
      rcases hvcs with ⟨hs, hrest⟩
      have ⟨iSt1, hts, hm1, hinv1⟩ := ext_stmt_sound liftCond hcond retPred pc s iSt bSt hm hinv hs
      have ⟨iSt2, htr, hm2, hinv2⟩ :=
        ext_prog_sound liftCond hcond retPred pc rest iSt1 (bvExecStmt pc bSt s) hm1 hinv1 hrest
      refine ⟨iSt2, ?_, hm2, hinv2⟩
      simp [trapExecProg, hts, htr]

  theorem ext_match_arms_sound {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (hcond : CondConsistent liftCond)
      (retPred : BitVec 64 → Bool)
      (pc : Bool) (sv : BitVec 64)
      (arms : ExtMatchArms Var)
      (iSt : IntState Var) (bSt : BVState Var)
      (hm : StateMatches iSt bSt)
      (hinv : bSt.returned = true → retPred bSt.retVal = true)
      (hvcs : vcsHoldMatchArms retPred pc true sv bSt arms) :
      ∃ iSt',
        trapExecMatchArms liftCond pc sv iSt arms = some iSt' ∧
        StateMatches iSt' (bvExecMatchArms pc sv bSt arms) ∧
        ((bvExecMatchArms pc sv bSt arms).returned = true →
          retPred (bvExecMatchArms pc sv bSt arms).retVal = true) := by
    cases arms with
    | default body =>
      have hv : vcsHoldProg retPred pc bSt body := by
        simpa [vcsHoldMatchArms] using hvcs
      simpa [trapExecMatchArms, bvExecMatchArms] using
        ext_prog_sound liftCond hcond retPred pc body iSt bSt hm hinv hv
    | cons lits body rest =>
      rcases hvcs with ⟨hbody, hrest⟩
      by_cases hmLit : matchesLits sv lits = true
      · have hv : vcsHoldProg retPred pc bSt body := by
          simpa [hmLit] using hbody
        simpa [trapExecMatchArms, bvExecMatchArms, hmLit] using
          ext_prog_sound liftCond hcond retPred pc body iSt bSt hm hinv hv
      · have hmf : matchesLits sv lits = false := by
          cases hb : matchesLits sv lits
          · rfl
          · exact absurd hb hmLit
        have hr : vcsHoldMatchArms retPred pc true sv bSt rest := by
          simpa [hmf] using hrest
        simpa [trapExecMatchArms, bvExecMatchArms, hmf] using
          ext_match_arms_sound liftCond hcond retPred pc sv rest iSt bSt hm hinv hr

  theorem ext_val_match_arms_sound {Var : Type} [DecidableEq Var]
      (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
      (hcond : CondConsistent liftCond)
      (retPred : BitVec 64 → Bool)
      (dst : Var) (pc : Bool) (sv : BitVec 64)
      (arms : ExtValMatchArms Var)
      (iSt : IntState Var) (bSt : BVState Var)
      (hm : StateMatches iSt bSt)
      (hinv : bSt.returned = true → retPred bSt.retVal = true)
      (hvcs : vcsHoldValMatchArms retPred pc true sv bSt arms) :
      ∃ iSt',
        trapExecValMatchArms liftCond dst pc sv iSt arms = some iSt' ∧
        StateMatches iSt' (bvExecValMatchArms dst pc sv bSt arms) ∧
        ((bvExecValMatchArms dst pc sv bSt arms).returned = true →
          retPred (bvExecValMatchArms dst pc sv bSt arms).retVal = true) := by
    cases arms with
    | default body res =>
      have hv : vcsHoldProg retPred pc bSt body := by
        simpa [vcsHoldValMatchArms] using hvcs
      have ⟨iSt1, ht1, hm1, hinv1⟩ :=
        ext_prog_sound liftCond hcond retPred pc body iSt bSt hm hinv hv
      rcases hm1 with ⟨hEnv1, hRet1, hRetVal1⟩
      refine ⟨{ iSt1 with env := updateEnv iSt1.env dst (evalAtomInt iSt1.env res) }, ?_, ?_, ?_⟩
      · simp [trapExecValMatchArms, ht1]
      · exact ⟨envMatches_update hEnv1 dst _ _ (evalAtom_matches hEnv1 res), hRet1, hRetVal1⟩
      · simpa [bvExecValMatchArms] using hinv1
    | cons lits body res rest =>
      rcases hvcs with ⟨hbody, hrest⟩
      by_cases hmLit : matchesLits sv lits = true
      · have hv : vcsHoldProg retPred pc bSt body := by
          simpa [hmLit] using hbody
        have ⟨iSt1, ht1, hm1, hinv1⟩ :=
          ext_prog_sound liftCond hcond retPred pc body iSt bSt hm hinv hv
        rcases hm1 with ⟨hEnv1, hRet1, hRetVal1⟩
        refine ⟨{ iSt1 with env := updateEnv iSt1.env dst (evalAtomInt iSt1.env res) }, ?_, ?_, ?_⟩
        · simp [trapExecValMatchArms, hmLit, ht1]
        · simp only [bvExecValMatchArms, hmLit, ↓reduceIte]
          exact ⟨envMatches_update hEnv1 dst _ _ (evalAtom_matches hEnv1 res), hRet1, hRetVal1⟩
        · simpa [bvExecValMatchArms, hmLit] using hinv1
      · have hmf : matchesLits sv lits = false := by
          cases hb : matchesLits sv lits
          · rfl
          · exact absurd hb hmLit
        have hr : vcsHoldValMatchArms retPred pc true sv bSt rest := by
          simpa [hmf] using hrest
        simpa [trapExecValMatchArms, bvExecValMatchArms, hmf] using
          ext_val_match_arms_sound liftCond hcond retPred dst pc sv rest iSt bSt hm hinv hr
end

/--
`return_range` corollary: when every emitted `return_range` VC checks `inRangeBV r`
and the program returns starting from `returned = false`, the exact trapping-int64
result returns a value guaranteed to satisfy both the refinement range `[r.lo, r.hi]`
and signed 64-bit bounds `inI64Int`.
-/
theorem ext_prog_return_inRange {Var : Type} [DecidableEq Var]
    (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
    (hcond : CondConsistent liftCond)
    (r : IntRange)
    (prog : List (ExtStmt Var)) (iSt : IntState Var) (bSt : BVState Var)
    (hm : StateMatches iSt bSt)
    (hnotRet : bSt.returned = false)
    (hvcs : vcsHoldProg (inRangeBV r) true bSt prog) :
    ∃ iSt',
      trapExecProg liftCond true iSt prog = some iSt' ∧
      StateMatches iSt' (bvExecProg true bSt prog) ∧
      (iSt'.returned = true → inRangeInt r iSt'.retVal ∧ inI64Int iSt'.retVal) := by
  have hinv0 : bSt.returned = true → inRangeBV r bSt.retVal = true := by
    intro h; rw [hnotRet] at h; cases h
  have ⟨iSt', ht, hm', hinv'⟩ := ext_prog_sound liftCond hcond (inRangeBV r) true prog iSt bSt hm hinv0 hvcs
  refine ⟨iSt', ht, hm', ?_⟩
  intro hretI
  have hretB : (bvExecProg true bSt prog).returned = true := hm'.2.1.symm.trans hretI
  have hbvRange : inRangeBV r (bvExecProg true bSt prog).retVal = true := hinv' hretB
  rw [hm'.2.2]
  exact return_range_implies_inI64Int r (bvExecProg true bSt prog).retVal hbvRange

/--
Early-return latching corollary: once the first `ret a` executes on an active path,
any subsequent `ret b` is vacuously inactive and cannot overwrite `a` or violate `inRangeInt`.
-/
theorem ext_prog_early_return_preserved {Var : Type} [DecidableEq Var]
    (liftCond : (BVEnv Var → Bool) → IntEnv Var → Bool)
    (hcond : CondConsistent liftCond)
    (r : IntRange)
    (a b : Atom Var) (iSt : IntState Var) (bSt : BVState Var)
    (hm : StateMatches iSt bSt)
    (hnotRet : bSt.returned = false)
    (ha : inRangeBV r (evalAtomBV bSt.env a) = true) :
    ∃ iSt',
      trapExecProg liftCond true iSt [ExtStmt.ret a, ExtStmt.ret b] = some iSt' ∧
      iSt'.returned = true ∧
      iSt'.retVal = (evalAtomBV bSt.env a).toInt ∧
      inRangeInt r iSt'.retVal ∧
      inI64Int iSt'.retVal := by
  have hvcs : vcsHoldProg (inRangeBV r) true bSt [ExtStmt.ret a, ExtStmt.ret b] := by
    refine ⟨?_, ?_, trivial⟩
    · intro _; exact ha
    · intro hact
      simp [bvExecStmt, activeCond, hnotRet] at hact
  have ⟨iSt', ht, hm', hrange⟩ :=
    ext_prog_return_inRange liftCond hcond r [ExtStmt.ret a, ExtStmt.ret b] iSt bSt hm hnotRet hvcs
  have hbvFinal : bvExecProg true bSt [ExtStmt.ret a, ExtStmt.ret b] =
      { bSt with returned := true, retVal := evalAtomBV bSt.env a } := by
    simp [bvExecProg, bvExecStmt, activeCond, hnotRet]
  have hretI : iSt'.returned = true := by
    simpa [hbvFinal] using hm'.2.1
  have hvalI : iSt'.retVal = (evalAtomBV bSt.env a).toInt := by
    simpa [hbvFinal] using hm'.2.2
  have ⟨hr, hi⟩ := hrange hretI
  exact ⟨iSt', ht, hretI, hvalI, hr, hi⟩

/--
Note on `encode_bv.go` unguarded `shortCircuit` `rhsPrep`:
When `rhsPrep` only writes fresh temporary variables disjoint from live variables
(`¬ live x`), executing `rhsPrep` unconditionally on the short-circuit path yields
the same values on all live variables as skipping `rhsPrep`.
-/
def OnlyWritesFresh {Var : Type} (live : Var → Prop) (f : BVState Var → BVState Var) : Prop :=
  ∀ bSt, (∀ x, live x → (f bSt).env x = bSt.env x) ∧
    (f bSt).returned = bSt.returned ∧
    (f bSt).retVal = bSt.retVal

theorem shortCircuit_fresh_rhsPrep_preserves_live {Var : Type} [DecidableEq Var]
    (live : Var → Prop) (dst : Var) (op : LogicOp)
    (lhs rhs : BVEnv Var → Bool) (rhsPrep : List (ExtStmt Var))
    (bSt : BVState Var)
    (hfresh : OnlyWritesFresh live (fun s => bvExecProg true s rhsPrep))
    (hguardFalse : shortCircuitGuard op (lhs bSt.env) = false)
    (hact : activeCond true bSt.returned = true) :
    let guarded := bvExecStmt true bSt (.shortCircuit dst op lhs rhsPrep rhs)
    let unguarded := { (bvExecProg true bSt rhsPrep) with env := updateEnv (bvExecProg true bSt rhsPrep).env dst (bvOfBool (lhs bSt.env)) }
    (∀ x, live x → guarded.env x = unguarded.env x) ∧
      guarded.returned = unguarded.returned ∧
      guarded.retVal = unguarded.retVal := by
  dsimp only
  have ⟨hlive, hret, hval⟩ := hfresh bSt
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [bvExecStmt, hact, ↓reduceIte, hguardFalse]
    unfold updateEnv
    by_cases hxd : x = dst
    · simp [hxd]
    · simp [hxd, hlive x hx]
  · simp [bvExecStmt, hact, hguardFalse, hret]
  · simp [bvExecStmt, hact, hguardFalse, hval]

end Ext

end Probatio.CoreBV
