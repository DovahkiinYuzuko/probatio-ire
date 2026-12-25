import Probatio.PreludeCore
import Probatio.IntervalSoundness

namespace Probatio.DBM

open Probatio.Prelude
open Probatio.Interval

/-- Difference constraint key representing `x - y ≤ bound` over mathematical `Int`. -/
structure DiffKey where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- Finite abstract environment combining variable intervals and DBM difference constraints. -/
structure Env where
  unreachable : Bool
  vals : List (Nat × Interval)
  diffs : List (DiffKey × Int)
  deriving DecidableEq, Repr

/-- Unreachable (bottom) environment. -/
def botEnv : Env := { unreachable := true, vals := [], diffs := [] }

/-- Empty (top / unconstrained) environment. -/
def topEnv : Env := { unreachable := false, vals := [], diffs := [] }

/-- Concrete environment assignment from variable id to mathematical integer. -/
abbrev State := Nat → Int

/-- Concretization `γ(e)`: a concrete state satisfies every interval and difference bound in `e`. -/
def satisfies (e : Env) (σ : State) : Prop :=
  e.unreachable = false ∧
  (∀ kv, kv ∈ e.vals → Interval.mem (σ kv.1) kv.2) ∧
  (∀ kd, kd ∈ e.diffs → σ kd.1.x - σ kd.1.y ≤ kd.2)

theorem botEnv_unsat (σ : State) : ¬ satisfies botEnv σ := by
  intro h
  simp [satisfies, botEnv] at h

theorem topEnv_sat (σ : State) : satisfies topEnv σ := by
  simp [satisfies, topEnv]

/-- Lookup the interval associated with variable `v`. -/
def lookupVal (vals : List (Nat × Interval)) (v : Nat) : Option Interval :=
  match vals with
  | [] => none
  | (k, iv) :: rest => if k = v then some iv else lookupVal rest v

theorem lookupVal_mem {vals : List (Nat × Interval)} {v : Nat} {iv : Interval}
    (h : lookupVal vals v = some iv) : (v, iv) ∈ vals := by
  induction vals with
  | nil => simp [lookupVal] at h
  | cons hd tl ih =>
    unfold lookupVal at h
    split at h
    · next heq =>
      cases h
      subst heq
      simp
    · exact List.mem_cons_of_mem hd (ih h)

/-- Lookup a difference bound `x - y ≤ c`. -/
def lookupDiff (diffs : List (DiffKey × Int)) (dk : DiffKey) : Option Int :=
  match diffs with
  | [] => none
  | (k, c) :: rest => if k = dk then some c else lookupDiff rest dk

theorem lookupDiff_mem {diffs : List (DiffKey × Int)} {dk : DiffKey} {c : Int}
    (h : lookupDiff diffs dk = some c) : (dk, c) ∈ diffs := by
  induction diffs with
  | nil => simp [lookupDiff] at h
  | cons hd tl ih =>
    unfold lookupDiff at h
    split at h
    · next heq =>
      cases h
      subst heq
      simp
    · exact List.mem_cons_of_mem hd (ih h)

/-- Remove all entries for key `v` from an association list. -/
def removeVal (vals : List (Nat × Interval)) (v : Nat) : List (Nat × Interval) :=
  vals.filter fun kv => decide (kv.1 ≠ v)

/-- Set or replace variable `v`'s interval. -/
def setValRaw (vals : List (Nat × Interval)) (v : Nat) (iv : Interval) : List (Nat × Interval) :=
  (v, iv) :: removeVal vals v

/-- Remove all difference constraints mentioning variable `v`. -/
def killDiffs (diffs : List (DiffKey × Int)) (v : Nat) : List (DiffKey × Int) :=
  diffs.filter fun kd => decide (kd.1.x ≠ v ∧ kd.1.y ≠ v)

/-- Set or replace a difference constraint entry `dk ↦ c`. -/
def setDiffRaw (diffs : List (DiffKey × Int)) (dk : DiffKey) (c : Int) : List (DiffKey × Int) :=
  (dk, c) :: diffs.filter fun kd => decide (kd.1 ≠ dk)

/-- Drop all difference constraints involving `v`. -/
def killVar (e : Env) (v : Nat) : Env :=
  if e.unreachable then e
  else { e with vals := removeVal e.vals v, diffs := killDiffs e.diffs v }

theorem killVar_sound (e : Env) (v : Nat) (σ : State) (newVal : Int)
    (hsat : satisfies e σ) :
    satisfies (killVar e v) (fun w => if w = v then newVal else σ w) := by
  unfold killVar
  rcases hsat with ⟨hreach, hvals, hdiffs⟩
  rw [hreach]
  simp only [Bool.false_eq_true, ↓reduceIte, satisfies, true_and]
  constructor
  · intro kv hkv
    rw [removeVal, List.mem_filter] at hkv
    have hne : kv.1 ≠ v := by simpa using hkv.2
    simp only [hne, ↓reduceIte]
    exact hvals kv hkv.1
  · intro kd hkd
    rw [killDiffs, List.mem_filter] at hkd
    have hne : kd.1.x ≠ v ∧ kd.1.y ≠ v := by simpa using hkd.2
    simp only [hne.1, hne.2, ↓reduceIte]
    exact hdiffs kd hkd.1

/-- Tightly assign `v := iv` (killing old difference bounds referencing `v`). -/
def assignInterval (e : Env) (v : Nat) (iv : Interval) : Env :=
  if e.unreachable then e
  else if iv = .bot then botEnv
  else { unreachable := false, vals := setValRaw e.vals v iv, diffs := killDiffs e.diffs v }

theorem assignInterval_sound (e : Env) (v : Nat) (iv : Interval) (σ : State) (newVal : Int)
    (hsat : satisfies e σ) (hmem : Interval.mem newVal iv) :
    satisfies (assignInterval e v iv) (fun w => if w = v then newVal else σ w) := by
  unfold assignInterval
  have hnb : iv ≠ .bot := by
    intro hb; subst hb; exact hmem
  rcases hsat with ⟨hreach, hvals, hdiffs⟩
  simp only [hreach, hnb, Bool.false_eq_true, ↓reduceIte, satisfies, true_and]
  constructor
  · intro kv hkv
    unfold setValRaw at hkv
    cases List.mem_cons.mp hkv with
    | inl heq =>
      subst heq
      simpa using hmem
    | inr htail =>
      rw [removeVal, List.mem_filter] at htail
      have hne : kv.1 ≠ v := by simpa using htail.2
      simp only [hne, ↓reduceIte]
      exact hvals kv htail.1
  · intro kd hkd
    rw [killDiffs, List.mem_filter] at hkd
    have hne : kd.1.x ≠ v ∧ kd.1.y ≠ v := by simpa using hkd.2
    simp only [hne.1, hne.2, ↓reduceIte]
    exact hdiffs kd hkd.1

/-- Tighten variable `v` with interval `iv` (without killing difference bounds). -/
def tightenVal (e : Env) (v : Nat) (iv : Interval) : Env :=
  if e.unreachable then e
  else
    let merged :=
      match lookupVal e.vals v with
      | some old => Interval.meet old iv
      | none => iv
    if merged = .bot then botEnv
    else { e with vals := setValRaw e.vals v merged }

theorem tightenVal_sound (e : Env) (v : Nat) (iv : Interval) (σ : State)
    (hsat : satisfies e σ) (hmem : Interval.mem (σ v) iv) :
    satisfies (tightenVal e v iv) σ := by
  unfold tightenVal
  rcases hsat with ⟨hreach, hvals, hdiffs⟩
  simp only [hreach, Bool.false_eq_true, ↓reduceIte]
  have hmerged : Interval.mem (σ v) (match lookupVal e.vals v with | some old => Interval.meet old iv | none => iv) := by
    cases hlk : lookupVal e.vals v with
    | none => exact hmem
    | some old =>
      rw [mem_meet_iff]
      exact ⟨hvals (v, old) (lookupVal_mem hlk), hmem⟩
  have hnb : (match lookupVal e.vals v with | some old => Interval.meet old iv | none => iv) ≠ .bot := by
    intro hb; rw [hb] at hmerged; exact hmerged
  simp only [hnb, ↓reduceIte, satisfies, true_and]
  refine ⟨?_, hdiffs⟩
  intro kv hkv
  unfold setValRaw at hkv
  cases List.mem_cons.mp hkv with
  | inl heq =>
    subst heq; exact hmerged
  | inr htail =>
    rw [removeVal, List.mem_filter] at htail
    exact hvals kv htail.1

/-- Shift all difference constraints referencing `v` after `v := v + offset`. -/
def shiftVar (e : Env) (v : Nat) (offset : Int) : Env :=
  if e.unreachable || offset = 0 then e
  else
    let newDiffs := e.diffs.filterMap fun (dk, c) =>
      if dk.x = v ∧ dk.y = v then none
      else if dk.x = v then some (dk, c + offset)
      else if dk.y = v then some (dk, c - offset)
      else some (dk, c)
    { e with diffs := newDiffs }

theorem shiftVar_diffs_sound (e : Env) (v : Nat) (offset : Int) (σ : State)
    (hreach : e.unreachable = false)
    (hdiffs : ∀ kd, kd ∈ e.diffs → σ kd.1.x - σ kd.1.y ≤ kd.2) :
    ∀ kd, kd ∈ (shiftVar e v offset).diffs →
      (fun w => if w = v then σ v + offset else σ w) kd.1.x -
      (fun w => if w = v then σ v + offset else σ w) kd.1.y ≤ kd.2 := by
  unfold shiftVar
  by_cases hoff : offset = 0
  · subst hoff
    simp only [hreach, Bool.false_or, decide_true, ↓reduceIte]
    intro kd hkd
    have := hdiffs kd hkd
    have hfst : (if kd.1.x = v then σ v + 0 else σ kd.1.x) = σ kd.1.x := by
      by_cases hx : kd.1.x = v
      · rw [hx]; simp
      · simp [hx]
    have hsnd : (if kd.1.y = v then σ v + 0 else σ kd.1.y) = σ kd.1.y := by
      by_cases hy : kd.1.y = v
      · rw [hy]; simp
      · simp [hy]
    simp only [hfst, hsnd]
    exact this
  · have hbo : (e.unreachable || decide (offset = 0)) = false := by
      simp [hreach, hoff]
    rw [hbo]
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro kd hkd
    rw [List.mem_filterMap] at hkd
    obtain ⟨orig, horig, hmap⟩ := hkd
    have hb := hdiffs orig horig
    split at hmap
    · cases hmap
    · next hnotboth =>
      split at hmap
      · next hx =>
        cases hmap
        have hy : orig.1.y ≠ v := fun hy => hnotboth ⟨hx, hy⟩
        simp only [hx, hy, ↓reduceIte]
        rw [hx] at hb
        omega
      · next hx =>
        split at hmap
        · next hy =>
          cases hmap
          simp only [hx, hy, ↓reduceIte]
          rw [hy] at hb
          omega
        · next hy =>
          cases hmap
          simp only [hx, hy, ↓reduceIte]
          exact hb

/-- Default maximum number of difference edges kept in closure (matches `maxDiffClosureEntries = 64`). -/
def maxDiffClosureEntries : Nat := 64

/-- Add a single difference constraint `x - y ≤ c`, returning `botEnv` on contradiction. -/
def addDiff (e : Env) (x y : Nat) (c : Int) : Env :=
  if e.unreachable then e
  else if x = y then
    if c < 0 then botEnv else e
  else
    let dk : DiffKey := ⟨x, y⟩
    match lookupDiff e.diffs dk with
    | some prev =>
      if c ≥ prev then e
      else
        match lookupDiff e.diffs ⟨y, x⟩ with
        | some rev =>
          if c + rev < 0 then botEnv
          else { e with diffs := setDiffRaw e.diffs dk c }
        | none => { e with diffs := setDiffRaw e.diffs dk c }
    | none =>
      match lookupDiff e.diffs ⟨y, x⟩ with
      | some rev =>
        if c + rev < 0 then botEnv
        else { e with diffs := setDiffRaw e.diffs dk c }
      | none => { e with diffs := setDiffRaw e.diffs dk c }

theorem addDiff_sound (e : Env) (x y : Nat) (c : Int) (σ : State)
    (hsat : satisfies e σ) (hrel : σ x - σ y ≤ c) :
    satisfies (addDiff e x y c) σ := by
  have hset : satisfies { unreachable := false, vals := e.vals, diffs := setDiffRaw e.diffs ⟨x, y⟩ c } σ := by
    rcases hsat with ⟨_, hvals, hdiffs⟩
    refine ⟨rfl, hvals, ?_⟩
    intro kd hkd
    unfold setDiffRaw at hkd
    cases List.mem_cons.mp hkd with
    | inl heq => subst heq; exact hrel
    | inr htail =>
      rw [List.mem_filter] at htail
      exact hdiffs kd htail.1
  have hno_contra : ∀ rev, lookupDiff e.diffs ⟨y, x⟩ = some rev → ¬ (c + rev < 0) := by
    intro rev hrev
    have hr : σ y - σ x ≤ rev := by
      simpa using hsat.2.2 (⟨y, x⟩, rev) (lookupDiff_mem hrev)
    omega
  unfold addDiff
  simp only [hsat.1, Bool.false_eq_true, ↓reduceIte]
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte]
    have hnn : ¬ (c < 0) := by subst hxy; omega
    simp only [hnn, ↓reduceIte]
    exact hsat
  · simp only [hxy, ↓reduceIte]
    cases hlk : lookupDiff e.diffs ⟨x, y⟩ with
    | some prev =>
      dsimp only
      split
      · exact hsat
      · cases hrv : lookupDiff e.diffs ⟨y, x⟩ with
        | some rev =>
          dsimp only
          simp only [hno_contra rev hrv, ↓reduceIte]
          exact hset
        | none => exact hset
    | none =>
      dsimp only
      cases hrv : lookupDiff e.diffs ⟨y, x⟩ with
      | some rev =>
        dsimp only
        simp only [hno_contra rev hrv, ↓reduceIte]
        exact hset
      | none => exact hset

/-- Propose a derived difference constraint only if it respects `maxEntries` when inserting new keys. -/
def addDiffCapped (maxEntries : Nat) (e : Env) (x y : Nat) (c : Int) : Env :=
  if e.unreachable then e
  else
    let dk : DiffKey := ⟨x, y⟩
    match lookupDiff e.diffs dk with
    | some _ => addDiff e x y c
    | none =>
      if x = y then
        if c < 0 then botEnv else e
      else if e.diffs.length ≥ maxEntries then e
      else addDiff e x y c

theorem addDiffCapped_sound (maxEntries : Nat) (e : Env) (x y : Nat) (c : Int) (σ : State)
    (hsat : satisfies e σ) (hrel : σ x - σ y ≤ c) :
    satisfies (addDiffCapped maxEntries e x y c) σ := by
  unfold addDiffCapped
  simp only [hsat.1, Bool.false_eq_true, ↓reduceIte]
  cases lookupDiff e.diffs ⟨x, y⟩ with
  | some _ => exact addDiff_sound e x y c σ hsat hrel
  | none =>
    dsimp only
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
      have hnn : ¬ (c < 0) := by subst hxy; omega
      simp only [hnn, ↓reduceIte]
      exact hsat
    · simp only [hxy, ↓reduceIte]
      by_cases hcap : e.diffs.length ≥ maxEntries
      · simp only [hcap, ↓reduceIte]; exact hsat
      · simp only [hcap, ↓reduceIte]; exact addDiff_sound e x y c σ hsat hrel

/-- Add a derived list of valid difference edges using `addDiffCapped`. -/
def addDerivedEdges (maxEntries : Nat) (e : Env) (edges : List (DiffKey × Int)) : Env :=
  match edges with
  | [] => e
  | (dk, c) :: rest =>
    addDerivedEdges maxEntries (addDiffCapped maxEntries e dk.x dk.y c) rest

theorem addDerivedEdges_sound (maxEntries : Nat) (e : Env) (edges : List (DiffKey × Int)) (σ : State)
    (hsat : satisfies e σ)
    (hedges : ∀ kd, kd ∈ edges → σ kd.1.x - σ kd.1.y ≤ kd.2) :
    satisfies (addDerivedEdges maxEntries e edges) σ := by
  induction edges generalizing e with
  | nil => exact hsat
  | cons hd tl ih =>
    unfold addDerivedEdges
    apply ih
    · exact addDiffCapped_sound maxEntries e hd.1.x hd.1.y hd.2 σ hsat (hedges hd (by simp))
    · intro kd hkd; exact hedges kd (List.mem_cons_of_mem hd hkd)

/-- Incremental 2-sided DBM closure matching `interval_pass.go`'s `addDiffWithClosure`,
    with explicit edge cap `maxEntries` (default 64) and `c ≥ prev` early return. -/
def addDiffWithClosure (e : Env) (x y : Nat) (c : Int) (maxEntries : Nat := maxDiffClosureEntries) : Env :=
  if e.unreachable then e
  else if x = y then
    if c < 0 then botEnv else e
  else
    match lookupDiff e.diffs ⟨x, y⟩ with
    | some prev =>
      if c ≥ prev then e
      else
        let inEdges : List (Nat × Int) :=
          e.diffs.filterMap fun (dk, kc) => if dk.y = x ∧ dk.x ≠ x then some (dk.x, kc) else none
        let outEdges : List (Nat × Int) :=
          e.diffs.filterMap fun (dk, kc) => if dk.x = y ∧ dk.y ≠ y then some (dk.y, kc) else none
        let e1 := addDiff e x y c
        if e1.unreachable then e1
        else
          let leftEdges := inEdges.map fun (k, kc) => (⟨k, y⟩, kc + c)
          let rightEdges := outEdges.map fun (l, lc) => (⟨x, l⟩, c + lc)
          let bridgeEdges := inEdges.flatMap fun (k, kc) =>
            outEdges.map fun (l, lc) => (⟨k, l⟩, kc + c + lc)
          addDerivedEdges maxEntries e1 (leftEdges ++ rightEdges ++ bridgeEdges)
    | none =>
      let inEdges : List (Nat × Int) :=
        e.diffs.filterMap fun (dk, kc) => if dk.y = x ∧ dk.x ≠ x then some (dk.x, kc) else none
      let outEdges : List (Nat × Int) :=
        e.diffs.filterMap fun (dk, kc) => if dk.x = y ∧ dk.y ≠ y then some (dk.y, kc) else none
      let e1 := addDiff e x y c
      if e1.unreachable then e1
      else
        let leftEdges := inEdges.map fun (k, kc) => (⟨k, y⟩, kc + c)
        let rightEdges := outEdges.map fun (l, lc) => (⟨x, l⟩, c + lc)
        let bridgeEdges := inEdges.flatMap fun (k, kc) =>
          outEdges.map fun (l, lc) => (⟨k, l⟩, kc + c + lc)
        addDerivedEdges maxEntries e1 (leftEdges ++ rightEdges ++ bridgeEdges)

theorem addDiffWithClosure_sound (e : Env) (x y : Nat) (c : Int) (maxEntries : Nat) (σ : State)
    (hsat : satisfies e σ) (hrel : σ x - σ y ≤ c) :
    satisfies (addDiffWithClosure e x y c maxEntries) σ := by
  have hclose : satisfies
      (let inEdges : List (Nat × Int) :=
          e.diffs.filterMap fun (dk, kc) => if dk.y = x ∧ dk.x ≠ x then some (dk.x, kc) else none
        let outEdges : List (Nat × Int) :=
          e.diffs.filterMap fun (dk, kc) => if dk.x = y ∧ dk.y ≠ y then some (dk.y, kc) else none
        let e1 := addDiff e x y c
        if e1.unreachable then e1
        else
          let leftEdges := inEdges.map fun (k, kc) => (⟨k, y⟩, kc + c)
          let rightEdges := outEdges.map fun (l, lc) => (⟨x, l⟩, c + lc)
          let bridgeEdges := inEdges.flatMap fun (k, kc) =>
            outEdges.map fun (l, lc) => (⟨k, l⟩, kc + c + lc)
          addDerivedEdges maxEntries e1 (leftEdges ++ rightEdges ++ bridgeEdges)) σ := by
    have he1 := addDiff_sound e x y c σ hsat hrel
    simp only [he1.1, Bool.false_eq_true, ↓reduceIte]
    apply addDerivedEdges_sound maxEntries _ _ σ he1
    intro kd hkd
    have hin_sound : ∀ k kc, (k, kc) ∈ e.diffs.filterMap (fun p => if p.1.y = x ∧ p.1.x ≠ x then some (p.1.x, p.2) else none) →
        σ k - σ x ≤ kc := by
      intro k kc hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨orig, horig, hmap⟩ := hmem
      split at hmap
      · next hc =>
        cases hmap
        have := hsat.2.2 orig horig
        rw [hc.1] at this
        exact this
      · cases hmap
    have hout_sound : ∀ l lc, (l, lc) ∈ e.diffs.filterMap (fun p => if p.1.x = y ∧ p.1.y ≠ y then some (p.1.y, p.2) else none) →
        σ y - σ l ≤ lc := by
      intro l lc hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨orig, horig, hmap⟩ := hmem
      split at hmap
      · next hc =>
        cases hmap
        have := hsat.2.2 orig horig
        rw [hc.1] at this
        exact this
      · cases hmap
    simp only [List.mem_append] at hkd
    rcases hkd with (hl | hr) | hb
    · rw [List.mem_map] at hl
      obtain ⟨⟨k, kc⟩, hk, heq⟩ := hl
      subst heq
      have := hin_sound k kc hk
      dsimp only
      omega
    · rw [List.mem_map] at hr
      obtain ⟨⟨l, lc⟩, hl, heq⟩ := hr
      subst heq
      have := hout_sound l lc hl
      dsimp only
      omega
    · rw [List.mem_flatMap] at hb
      obtain ⟨⟨k, kc⟩, hk, hrest⟩ := hb
      rw [List.mem_map] at hrest
      obtain ⟨⟨l, lc⟩, hl, heq⟩ := hrest
      subst heq
      have h1 := hin_sound k kc hk
      have h2 := hout_sound l lc hl
      dsimp only
      omega
  unfold addDiffWithClosure
  simp only [hsat.1, Bool.false_eq_true, ↓reduceIte]
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte]
    have hnn : ¬ (c < 0) := by subst hxy; omega
    simp only [hnn, ↓reduceIte]
    exact hsat
  · simp only [hxy, ↓reduceIte]
    cases lookupDiff e.diffs ⟨x, y⟩ with
    | none => exact hclose
    | some prev =>
      dsimp only
      split
      · exact hsat
      · exact hclose

/-- Decidable interval subset check `a ⊑ b`. -/
def intervalSubsetBool (a b : Interval) : Bool :=
  match a, b with
  | .bot, _ => true
  | _, .bot => false
  | .range aLo aHi, .range bLo bHi => decide (bLo ≤ aLo ∧ aHi ≤ bHi)

theorem intervalSubsetBool_sound (a b : Interval) (h : intervalSubsetBool a b = true) :
    Interval.subset a b := by
  intro x hx
  cases a with
  | bot => exact False.elim hx
  | range aLo aHi =>
    cases b with
    | bot => simp [intervalSubsetBool] at h
    | range bLo bHi =>
      simp only [intervalSubsetBool, decide_eq_true_eq] at h
      simp only [Interval.mem] at hx ⊢
      omega

/-- Decidable abstract inclusion check `e1 ⊑ e2` matching `ivEnv.subsetOf`. -/
def subsetEnv (e1 e2 : Env) : Bool :=
  if e1.unreachable then true
  else if e2.unreachable then false
  else
    let valsOk := e2.vals.all fun (v, ov) =>
      match lookupVal e1.vals v with
      | some ev => intervalSubsetBool ev ov
      | none => false
    let diffsOk := e2.diffs.all fun (dk, oc) =>
      match lookupDiff e1.diffs dk with
      | some ec => decide (ec ≤ oc)
      | none => false
    valsOk && diffsOk

theorem subsetEnv_sound (e1 e2 : Env) (h : subsetEnv e1 e2 = true) (σ : State)
    (hsat : satisfies e1 σ) : satisfies e2 σ := by
  unfold subsetEnv at h
  simp only [hsat.1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : e2.unreachable = true
  · rw [h2] at h; cases h
  · have h2f : e2.unreachable = false := by cases he : e2.unreachable <;> simp_all
    rw [h2f] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨h2f, ?_, ?_⟩
    · intro kv hkv
      have hok := h.1 kv hkv
      cases hlk : lookupVal e1.vals kv.1 with
      | none => rw [hlk] at hok; cases hok
      | some ev =>
        rw [hlk] at hok
        exact intervalSubsetBool_sound ev kv.2 hok (σ kv.1) (hsat.2.1 (kv.1, ev) (lookupVal_mem hlk))
    · intro kd hkd
      have hok := h.2 kd hkd
      cases hlk : lookupDiff e1.diffs kd.1 with
      | none => rw [hlk] at hok; cases hok
      | some ec =>
        rw [hlk] at hok
        simp only [decide_eq_true_eq] at hok
        have h1 : σ kd.1.x - σ kd.1.y ≤ ec := by
          simpa using hsat.2.2 (kd.1, ec) (lookupDiff_mem hlk)
        omega

/-- Abstract join matching `joinIVEnv` (sound regardless of closure truncation). -/
def joinEnv (a b : Env) : Env :=
  if a.unreachable then b
  else if b.unreachable then a
  else
    let vals := a.vals.filterMap fun (v, va) =>
      match lookupVal b.vals v with
      | some vb => some (v, Interval.join va vb)
      | none => none
    let diffs := a.diffs.filterMap fun (dk, ca) =>
      match lookupDiff b.diffs dk with
      | some cb => some (dk, max ca cb)
      | none => none
    { unreachable := false, vals := vals, diffs := diffs }

theorem joinEnv_sound_left (a b : Env) (σ : State) (hsat : satisfies a σ) :
    satisfies (joinEnv a b) σ := by
  unfold joinEnv
  simp only [hsat.1, Bool.false_eq_true, ↓reduceIte]
  by_cases hb : b.unreachable = true
  · rw [hb] at *; exact hsat
  · have hbf : b.unreachable = false := by cases he : b.unreachable <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, satisfies, true_and]
    constructor
    · intro kv hkv
      rw [List.mem_filterMap] at hkv
      obtain ⟨⟨v, va⟩, hva, hmap⟩ := hkv
      cases hlk : lookupVal b.vals v with
      | none => simp [hlk] at hmap
      | some vb =>
        simp [hlk] at hmap
        subst hmap
        exact mem_join_left (σ v) va vb (hsat.2.1 (v, va) hva)
    · intro kd hkd
      rw [List.mem_filterMap] at hkd
      obtain ⟨⟨dk, ca⟩, hca, hmap⟩ := hkd
      cases hlk : lookupDiff b.diffs dk with
      | none => simp [hlk] at hmap
      | some cb =>
        simp [hlk] at hmap
        subst hmap
        have h1 : σ dk.x - σ dk.y ≤ ca := by
          simpa using hsat.2.2 (dk, ca) hca
        dsimp only
        omega

theorem joinEnv_sound_right (a b : Env) (σ : State) (hsat : satisfies b σ) :
    satisfies (joinEnv a b) σ := by
  unfold joinEnv
  by_cases ha : a.unreachable = true
  · simp [ha, hsat]
  · have haf : a.unreachable = false := by cases he : a.unreachable <;> simp_all
    simp only [haf, hsat.1, Bool.false_eq_true, ↓reduceIte, satisfies, true_and]
    constructor
    · intro kv hkv
      rw [List.mem_filterMap] at hkv
      obtain ⟨⟨v, va⟩, _, hmap⟩ := hkv
      cases hlk : lookupVal b.vals v with
      | none => simp [hlk] at hmap
      | some vb =>
        simp [hlk] at hmap
        subst hmap
        exact mem_join_right (σ v) va vb (hsat.2.1 (v, vb) (lookupVal_mem hlk))
    · intro kd hkd
      rw [List.mem_filterMap] at hkd
      obtain ⟨⟨dk, ca⟩, _, hmap⟩ := hkd
      cases hlk : lookupDiff b.diffs dk with
      | none => simp [hlk] at hmap
      | some cb =>
        simp [hlk] at hmap
        subst hmap
        have h1 : σ dk.x - σ dk.y ≤ cb := by
          simpa using hsat.2.2 (dk, cb) (lookupDiff_mem hlk)
        dsimp only
        omega

/-- Abstract widening matching `widenIVEnv`. -/
def widenEnv (prev next : Env) (thresholds : List Int) (declBounds : List (Nat × Interval)) : Env :=
  if prev.unreachable then next
  else if next.unreachable then prev
  else
    let vals := prev.vals.filterMap fun (v, vp) =>
      match lookupVal next.vals v with
      | some vn =>
        let w := Interval.widen vp vn thresholds
        let bounded :=
          match lookupVal declBounds v with
          | some db => Interval.meet w db
          | none => w
        some (v, bounded)
      | none => none
    let diffs := prev.diffs.filterMap fun (dk, cp) =>
      match lookupDiff next.diffs dk with
      | some cn => if cn ≤ cp then some (dk, cp) else none
      | none => none
    { unreachable := false, vals := vals, diffs := diffs }

theorem widenEnv_sound_prev (prev next : Env) (ts : List Int) (declBounds : List (Nat × Interval))
    (σ : State) (hsat : satisfies prev σ)
    (hdecl : ∀ v db, lookupVal declBounds v = some db → Interval.mem (σ v) db)
    (hp64 : ∀ v iv, (v, iv) ∈ prev.vals → Interval.subset iv topInt64 ∧ Interval.isWF iv)
    (hn64 : ∀ v iv, (v, iv) ∈ next.vals → Interval.subset iv topInt64 ∧ Interval.isWF iv) :
    satisfies (widenEnv prev next ts declBounds) σ := by
  unfold widenEnv
  simp only [hsat.1, Bool.false_eq_true, ↓reduceIte]
  by_cases hn : next.unreachable = true
  · simp [hn, hsat]
  · have hnf : next.unreachable = false := by cases he : next.unreachable <;> simp_all
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, satisfies, true_and]
    constructor
    · intro kv hkv
      rw [List.mem_filterMap] at hkv
      obtain ⟨⟨v, vp⟩, hvp, hmap⟩ := hkv
      cases hlk : lookupVal next.vals v with
      | none => simp [hlk] at hmap
      | some vn =>
        simp [hlk] at hmap
        subst hmap
        have hp := hp64 v vp hvp
        have hn' := hn64 v vn (lookupVal_mem hlk)
        have hw := widen_ge_prev vp vn ts hp.1 hn'.1 hp.2 hn'.2 (σ v) (hsat.2.1 (v, vp) hvp)
        cases hdb : lookupVal declBounds v with
        | none => exact hw
        | some db =>
          rw [mem_meet_iff]
          exact ⟨hw, hdecl v db hdb⟩
    · intro kd hkd
      rw [List.mem_filterMap] at hkd
      obtain ⟨⟨dk, cp⟩, hcp, hmap⟩ := hkd
      cases hlk : lookupDiff next.diffs dk with
      | none => simp [hlk] at hmap
      | some cn =>
        simp [hlk] at hmap
        rcases hmap with ⟨_, heq⟩
        subst heq
        exact hsat.2.2 (dk, cp) hcp

theorem widenEnv_sound_next (prev next : Env) (ts : List Int) (declBounds : List (Nat × Interval))
    (σ : State) (hsat : satisfies next σ)
    (hdecl : ∀ v db, lookupVal declBounds v = some db → Interval.mem (σ v) db)
    (hp64 : ∀ v iv, (v, iv) ∈ prev.vals → Interval.subset iv topInt64 ∧ Interval.isWF iv)
    (hn64 : ∀ v iv, (v, iv) ∈ next.vals → Interval.subset iv topInt64 ∧ Interval.isWF iv) :
    satisfies (widenEnv prev next ts declBounds) σ := by
  unfold widenEnv
  by_cases hp : prev.unreachable = true
  · simp [hp, hsat]
  · have hpf : prev.unreachable = false := by cases he : prev.unreachable <;> simp_all
    simp only [hpf, hsat.1, Bool.false_eq_true, ↓reduceIte, satisfies, true_and]
    constructor
    · intro kv hkv
      rw [List.mem_filterMap] at hkv
      obtain ⟨⟨v, vp⟩, hvp, hmap⟩ := hkv
      cases hlk : lookupVal next.vals v with
      | none => simp [hlk] at hmap
      | some vn =>
        simp [hlk] at hmap
        subst hmap
        have hp' := hp64 v vp hvp
        have hn' := hn64 v vn (lookupVal_mem hlk)
        have hw := widen_ge_next vp vn ts hp'.1 hn'.1 hp'.2 hn'.2 (σ v) (hsat.2.1 (v, vn) (lookupVal_mem hlk))
        cases hdb : lookupVal declBounds v with
        | none => exact hw
        | some db =>
          rw [mem_meet_iff]
          exact ⟨hw, hdecl v db hdb⟩
    · intro kd hkd
      rw [List.mem_filterMap] at hkd
      obtain ⟨⟨dk, cp⟩, _, hmap⟩ := hkd
      cases hlk : lookupDiff next.diffs dk with
      | none => simp [hlk] at hmap
      | some cn =>
        simp [hlk] at hmap
        rcases hmap with ⟨hcn, heq⟩
        subst heq
        have hn := hsat.2.2 (dk, cn) (lookupDiff_mem hlk)
        dsimp only at hn ⊢
        omega

/-- `n`-step guarded loop execution relation. -/
inductive RunN (cond : State → Prop) (step : State → State → Prop) : Nat → State → State → Prop where
  | zero (σ : State) : RunN cond step 0 σ σ
  | succ {n : Nat} {σ0 σm σn : State} :
      RunN cond step n σ0 σm → cond σm → step σm σn → RunN cond step (n + 1) σ0 σn

/-- Inductive loop post-fixpoint soundness theorem:
    if `entry ⊑ head` and `absStep head ⊑ head` with sound `absStep`,
    then every reachable concrete state after any number of iterations satisfies `head`. -/
theorem loop_postfixpoint_sound
    (entry head : Env)
    (cond : State → Prop)
    (step : State → State → Prop)
    (absStep : Env → Env)
    (hEntry : subsetEnv entry head = true)
    (hPost : subsetEnv (absStep head) head = true)
    (hAbsSound : ∀ σ σ', satisfies head σ → cond σ → step σ σ' → satisfies (absStep head) σ')
    {n : Nat} {σ0 σn : State}
    (h0 : satisfies entry σ0)
    (hrun : RunN cond step n σ0 σn) :
    satisfies head σn := by
  induction hrun with
  | zero σ =>
    exact subsetEnv_sound entry head hEntry σ h0
  | succ _ hcond hstep ih =>
    have hnext : satisfies (absStep head) _ := hAbsSound _ _ (ih h0) hcond hstep
    exact subsetEnv_sound (absStep head) head hPost _ hnext

/-! ### 1-Pass Proof-Carrying Arithmetic Certificate Verifier -/

/-- Comparison operator for certified branch/loop guards. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def CmpOp.toStr : CmpOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def evalCmp (op : CmpOp) (x y : Int) : Prop :=
  cmpPred op.toStr x y

/-- Abstract refinement of `e` under comparison `x op y` (using `narrowTrue` and DBM constraints). -/
def refineCmpTrue (op : CmpOp) (x y : Nat) (e : Env) : Env :=
  if e.unreachable then e
  else
    let lx := (lookupVal e.vals x).getD topInt64
    let ly := (lookupVal e.vals y).getD topInt64
    let (nl, nr) := narrowTrue op.toStr lx ly
    let e1 := tightenVal (tightenVal e x nl) y nr
    match op with
    | .eq => addDiffWithClosure (addDiffWithClosure e1 x y 0) y x 0
    | .lt => addDiffWithClosure e1 x y (-1)
    | .le => addDiffWithClosure e1 x y 0
    | .gt => addDiffWithClosure e1 y x (-1)
    | .ge => addDiffWithClosure e1 y x 0
    | .ne => e1

theorem refineCmpTrue_sound (op : CmpOp) (x y : Nat) (e : Env) (σ : State)
    (hsat : satisfies e σ)
    (hx64 : inI64Int (σ x)) (hy64 : inI64Int (σ y))
    (hcmp : evalCmp op (σ x) (σ y)) :
    satisfies (refineCmpTrue op x y e) σ := by
  unfold refineCmpTrue
  simp only [hsat.1, Bool.false_eq_true, ↓reduceIte]
  have hlx : Interval.mem (σ x) ((lookupVal e.vals x).getD topInt64) := by
    cases hlk : lookupVal e.vals x with
    | none => simp [Option.getD]; rw [mem_topInt64_iff]; exact hx64
    | some iv => simp [Option.getD]; exact hsat.2.1 (x, iv) (lookupVal_mem hlk)
  have hly : Interval.mem (σ y) ((lookupVal e.vals y).getD topInt64) := by
    cases hlk : lookupVal e.vals y with
    | none => simp [Option.getD]; rw [mem_topInt64_iff]; exact hy64
    | some iv => simp [Option.getD]; exact hsat.2.1 (y, iv) (lookupVal_mem hlk)
  have hns := narrowTrue_sound op.toStr _ _ (σ x) (σ y) hlx hly hcmp
  have he1 : satisfies (tightenVal (tightenVal e x (narrowTrue op.toStr ((lookupVal e.vals x).getD topInt64) ((lookupVal e.vals y).getD topInt64)).1) y (narrowTrue op.toStr ((lookupVal e.vals x).getD topInt64) ((lookupVal e.vals y).getD topInt64)).2) σ := by
    apply tightenVal_sound _ _ _ _ _ hns.2
    exact tightenVal_sound _ _ _ _ hsat hns.1
  unfold evalCmp cmpPred at hcmp
  cases op with
  | eq =>
    have heq : σ x = σ y := by simpa [CmpOp.toStr] using hcmp
    exact addDiffWithClosure_sound _ _ _ _ _ _ (addDiffWithClosure_sound _ _ _ _ _ _ he1 (by omega)) (by omega)
  | lt =>
    have hlt : σ x < σ y := by simpa [CmpOp.toStr] using hcmp
    exact addDiffWithClosure_sound _ _ _ _ _ _ he1 (by omega)
  | le =>
    have hle : σ x ≤ σ y := by simpa [CmpOp.toStr] using hcmp
    exact addDiffWithClosure_sound _ _ _ _ _ _ he1 (by omega)
  | gt =>
    have hgt : σ x > σ y := by simpa [CmpOp.toStr] using hcmp
    exact addDiffWithClosure_sound _ _ _ _ _ _ he1 (by omega)
  | ge =>
    have hge : σ x ≥ σ y := by simpa [CmpOp.toStr] using hcmp
    exact addDiffWithClosure_sound _ _ _ _ _ _ he1 (by omega)
  | ne => exact he1

/-- Negate a comparison operator. -/
def CmpOp.negate : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt

/-- Binary arithmetic operators for certified statements. -/
inductive BinArithOp where
  | add | sub | mul | div | mod
  deriving DecidableEq, Repr

/-- Certified statement tree for 1-pass Proof-Carrying Arithmetic checking. -/
inductive CertStmt where
  | skip
  | assignConst (dst : Nat) (val : Int)
  | assignVar (dst src : Nat)
  | assignBinOp (dst : Nat) (op : BinArithOp) (lhs rhs : Nat) (claimed : OpStatus)
  | assignNeg (dst src : Nat) (claimed : OpStatus)
  | seq (s1 s2 : CertStmt)
  | iteCmp (op : CmpOp) (lhs rhs : Nat) (thenB elseB : CertStmt)
  | whileCmp (op : CmpOp) (lhs rhs : Nat) (headInv : Env) (body : CertStmt)
  deriving DecidableEq, Repr

/-- Compute the abstract result of a binary arithmetic op on two intervals. -/
def evalBinOpInterval (op : BinArithOp) (a b : Interval) : Interval × OpStatus :=
  match op with
  | .add => Interval.add a b
  | .sub => Interval.sub a b
  | .mul => Interval.mul a b
  | .div => Interval.div a b
  | .mod => Interval.mod a b

/-- Returns `true` when `actual` is at least as safe as `claimed`. -/
def statusAllows (actual claimed : OpStatus) : Bool :=
  match claimed with
  | .runtimeChecked => true
  | .proved => actual == .proved
  | .alwaysOverflow => actual == .alwaysOverflow
  | .alwaysDivZero => actual == .alwaysDivZero

/-- 1-pass inductive certificate checker for `CertStmt`.
    Loops are checked in a single pass against their certified `headInv` post-fixpoint. -/
def verifyStmt (e : Env) : CertStmt → Option Env
  | .skip => some e
  | .assignConst dst val =>
    if e.unreachable then some e
    else if decide (inI64Int val) then some (assignInterval e dst (singleton val))
    else none
  | .assignVar dst src =>
    if e.unreachable then some e
    else
      let iv := (lookupVal e.vals src).getD topInt64
      let e1 := assignInterval e dst iv
      if dst = src then some e1
      else some (addDiffWithClosure (addDiffWithClosure e1 dst src 0) src dst 0)
  | .assignBinOp dst op lhs rhs claimed =>
    if e.unreachable then some e
    else
      let a := (lookupVal e.vals lhs).getD topInt64
      let b := (lookupVal e.vals rhs).getD topInt64
      let (res, actual) := evalBinOpInterval op a b
      if statusAllows actual claimed then
        some (assignInterval e dst res)
      else
        none
  | .assignNeg dst src claimed =>
    if e.unreachable then some e
    else
      let a := (lookupVal e.vals src).getD topInt64
      let (res, actual) := Interval.neg a
      if statusAllows actual claimed then
        some (assignInterval e dst res)
      else
        none
  | .seq s1 s2 =>
    match verifyStmt e s1 with
    | some mid => verifyStmt mid s2
    | none => none
  | .iteCmp op lhs rhs thenB elseB =>
    let tEnv := refineCmpTrue op lhs rhs e
    let fEnv := refineCmpTrue op.negate lhs rhs e
    match verifyStmt tEnv thenB, verifyStmt fEnv elseB with
    | some tOut, some fOut => some (joinEnv tOut fOut)
    | _, _ => none
  | .whileCmp op lhs rhs headInv body =>
    if !subsetEnv e headInv then none
    else
      let bodyIn := refineCmpTrue op lhs rhs headInv
      match verifyStmt bodyIn body with
      | some bodyOut =>
        if subsetEnv bodyOut headInv then
          some (refineCmpTrue op.negate lhs rhs headInv)
        else
          none
      | none => none

/-- Top-level 1-pass certificate check over an entry environment and function body. -/
def verifyCert (entry : Env) (body : CertStmt) : Bool :=
  (verifyStmt entry body).isSome

/-! ### Big-step Trapping Semantics and End-to-End Soundness of `verifyStmt` / `verifyCert` -/

/-- Exact mathematical evaluation of a binary arithmetic operator. -/
def evalBinOpInt : BinArithOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => Int.tdiv x y
  | .mod, x, y => Int.tmod x y

/-- Helper: concrete state `σ` keeps all variables inside signed 64-bit bounds. -/
def allInI64 (σ : State) : Prop :=
  ∀ v : Nat, inI64Int (σ v)

theorem allInI64_update (σ : State) (dst : Nat) (val : Int)
    (hσ : allInI64 σ) (hval : inI64Int val) :
    allInI64 (fun w => if w = dst then val else σ w) := by
  intro w
  by_cases hw : w = dst
  · simp [hw, hval]
  · simp [hw, hσ w]

/-- Non-trapping big-step concrete execution relation for `CertStmt`.
    A transition `ExecStmt s σ σ'` asserts that `s` executes without violating any
    `OpStatus` claim and yields state `σ'`. -/
inductive ExecStmt : CertStmt → State → State → Prop where
  | skip (σ : State) :
      ExecStmt .skip σ σ
  | assignConst {dst : Nat} {val : Int} (σ : State)
      (hval : inI64Int val) :
      ExecStmt (.assignConst dst val) σ (fun w => if w = dst then val else σ w)
  | assignVar {dst src : Nat} (σ : State) :
      ExecStmt (.assignVar dst src) σ (fun w => if w = dst then σ src else σ w)
  | assignBinOp {dst : Nat} {op : BinArithOp} {lhs rhs : Nat} {claimed : OpStatus}
      (σ : State)
      (htrap : match op with
        | .div | .mod => σ rhs ≠ 0 ∧ ¬(σ lhs = minI64Int ∧ σ rhs = -1)
        | _ => True)
      (hres : inI64Int (evalBinOpInt op (σ lhs) (σ rhs))) :
      ExecStmt (.assignBinOp dst op lhs rhs claimed) σ
        (fun w => if w = dst then evalBinOpInt op (σ lhs) (σ rhs) else σ w)
  | assignNeg {dst src : Nat} {claimed : OpStatus} (σ : State)
      (hres : inI64Int (-(σ src))) :
      ExecStmt (.assignNeg dst src claimed) σ
        (fun w => if w = dst then -(σ src) else σ w)
  | seq {s1 s2 : CertStmt} {σ0 σ1 σ2 : State} :
      ExecStmt s1 σ0 σ1 → ExecStmt s2 σ1 σ2 → ExecStmt (.seq s1 s2) σ0 σ2
  | iteTrue {op : CmpOp} {lhs rhs : Nat} {thenB elseB : CertStmt} {σ σ' : State} :
      evalCmp op (σ lhs) (σ rhs) →
      ExecStmt thenB σ σ' →
      ExecStmt (.iteCmp op lhs rhs thenB elseB) σ σ'
  | iteFalse {op : CmpOp} {lhs rhs : Nat} {thenB elseB : CertStmt} {σ σ' : State} :
      ¬ evalCmp op (σ lhs) (σ rhs) →
      ExecStmt elseB σ σ' →
      ExecStmt (.iteCmp op lhs rhs thenB elseB) σ σ'
  | whileZero {op : CmpOp} {lhs rhs : Nat} {headInv : Env} {body : CertStmt} {σ : State} :
      ¬ evalCmp op (σ lhs) (σ rhs) →
      ExecStmt (.whileCmp op lhs rhs headInv body) σ σ
  | whileStep {op : CmpOp} {lhs rhs : Nat} {headInv : Env} {body : CertStmt} {σ0 σ1 σ2 : State} :
      evalCmp op (σ0 lhs) (σ0 rhs) →
      ExecStmt body σ0 σ1 →
      ExecStmt (.whileCmp op lhs rhs headInv body) σ1 σ2 →
      ExecStmt (.whileCmp op lhs rhs headInv body) σ0 σ2

private theorem lookup_or_top_sound (e : Env) (σ : State) (v : Nat)
    (hsat : satisfies e σ) (hv64 : inI64Int (σ v)) :
    Interval.mem (σ v) ((lookupVal e.vals v).getD topInt64) := by
  cases hlk : lookupVal e.vals v with
  | none =>
    simp only [Option.getD]
    rw [mem_topInt64_iff]
    exact hv64
  | some iv =>
    simp only [Option.getD]
    exact hsat.2.1 (v, iv) (lookupVal_mem hlk)

private theorem evalCmp_negate_iff (op : CmpOp) (x y : Int) :
    evalCmp op.negate x y ↔ ¬ evalCmp op x y := by
  cases op <;> simp [CmpOp.negate, evalCmp, cmpPred, CmpOp.toStr]

/-- End-to-end soundness of `verifyStmt`:
    if the 1-pass checker accepts `s` from `e` producing `out`, then every concrete
    non-trapping execution starting in `γ(e)` (with `int64` values) ends in `γ(out)`. -/
theorem verifyStmt_sound {s : CertStmt} {σ σ' : State}
    (hexec : ExecStmt s σ σ') :
    ∀ {e out : Env}, verifyStmt e s = some out →
      satisfies e σ → allInI64 σ →
      satisfies out σ' ∧ allInI64 σ' := by
  induction hexec with
  | skip σ =>
    intro e out hv hsat hi64
    unfold verifyStmt at hv
    cases hv
    exact ⟨hsat, hi64⟩
  | assignConst σ hval =>
    intro e out hv hsat hi64
    unfold verifyStmt at hv
    simp only [hsat.1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hv
    simp only [hval, ↓reduceIte] at hv
    cases hv
    exact ⟨assignInterval_sound e _ _ σ _ hsat ((mem_singleton_iff _ _).mpr rfl),
      allInI64_update σ _ _ hi64 hval⟩
  | assignVar σ =>
    intro e out hv hsat hi64
    rename_i dst src
    unfold verifyStmt at hv
    simp only [hsat.1, Bool.false_eq_true, ↓reduceIte] at hv
    have hmem : Interval.mem (σ src) ((lookupVal e.vals src).getD topInt64) :=
      lookup_or_top_sound e σ src hsat (hi64 src)
    have h1 := assignInterval_sound e dst ((lookupVal e.vals src).getD topInt64) σ (σ src) hsat hmem
    have hσ' : allInI64 (fun w => if w = dst then σ src else σ w) := allInI64_update σ dst (σ src) hi64 (hi64 src)
    by_cases hds : dst = src
    · simp only [hds, ↓reduceIte] at hv
      cases hv
      exact ⟨by simpa [hds] using h1, hσ'⟩
    · simp only [hds, ↓reduceIte] at hv
      cases hv
      have hrel1 : (fun w => if w = dst then σ src else σ w) dst - (fun w => if w = dst then σ src else σ w) src ≤ 0 := by
        simp
      have hrel2 : (fun w => if w = dst then σ src else σ w) src - (fun w => if w = dst then σ src else σ w) dst ≤ 0 := by
        simp
      exact ⟨addDiffWithClosure_sound _ _ _ _ _ _ (addDiffWithClosure_sound _ _ _ _ _ _ h1 hrel1) hrel2, hσ'⟩
  | assignBinOp σ htrap hres =>
    intro e out hv hsat hi64
    rename_i dst op lhs rhs claimed
    unfold verifyStmt at hv
    simp only [hsat.1, Bool.false_eq_true, ↓reduceIte] at hv
    have hl := lookup_or_top_sound e σ lhs hsat (hi64 lhs)
    have hr := lookup_or_top_sound e σ rhs hsat (hi64 rhs)
    have hmem_res : ∀ res st, evalBinOpInterval op ((lookupVal e.vals lhs).getD topInt64) ((lookupVal e.vals rhs).getD topInt64) = (res, st) →
        statusAllows st claimed = true →
        Interval.mem (evalBinOpInt op (σ lhs) (σ rhs)) res := by
      intro res st heval hallow
      cases op with
      | add =>
        have hs := add_sound ((lookupVal e.vals lhs).getD topInt64) ((lookupVal e.vals rhs).getD topInt64) (σ lhs) (σ rhs) hl hr
        simp only [evalBinOpInterval] at heval; rw [heval] at hs
        cases st with
        | proved => exact hs.2
        | runtimeChecked => exact hs hres
        | alwaysOverflow => exact False.elim (hs hres)
        | alwaysDivZero => exact False.elim hs
      | sub =>
        have hs := sub_sound ((lookupVal e.vals lhs).getD topInt64) ((lookupVal e.vals rhs).getD topInt64) (σ lhs) (σ rhs) hl hr
        simp only [evalBinOpInterval] at heval; rw [heval] at hs
        cases st with
        | proved => exact hs.2
        | runtimeChecked => exact hs hres
        | alwaysOverflow => exact False.elim (hs hres)
        | alwaysDivZero => exact False.elim hs
      | mul =>
        have hs := mul_sound ((lookupVal e.vals lhs).getD topInt64) ((lookupVal e.vals rhs).getD topInt64) (σ lhs) (σ rhs) hl hr
        simp only [evalBinOpInterval] at heval; rw [heval] at hs
        cases st with
        | proved => exact hs.2
        | runtimeChecked => exact hs hres
        | alwaysOverflow => exact False.elim (hs hres)
        | alwaysDivZero => exact False.elim hs
      | div =>
        have hs := div_sound ((lookupVal e.vals lhs).getD topInt64) ((lookupVal e.vals rhs).getD topInt64) (σ lhs) (σ rhs) hl hr
        simp only [evalBinOpInterval] at heval; rw [heval] at hs
        cases st with
        | proved => exact hs.2.2
        | runtimeChecked => exact hs htrap.1 hres
        | alwaysOverflow => exact False.elim (hs htrap.1 hres)
        | alwaysDivZero => exact False.elim (htrap.1 hs)
      | mod =>
        have hs := mod_sound ((lookupVal e.vals lhs).getD topInt64) ((lookupVal e.vals rhs).getD topInt64) (σ lhs) (σ rhs) hl hr (hi64 lhs)
        simp only [evalBinOpInterval] at heval; rw [heval] at hs
        cases st with
        | proved => exact hs.2.2.2
        | runtimeChecked => exact hs htrap.1 hres
        | alwaysOverflow => exact False.elim (htrap.2 hs)
        | alwaysDivZero => exact False.elim (htrap.1 hs)
    cases heval : evalBinOpInterval op ((lookupVal e.vals lhs).getD topInt64) ((lookupVal e.vals rhs).getD topInt64) with
    | mk res st =>
      simp only [heval] at hv
      by_cases ha : statusAllows st claimed = true
      · simp only [ha, ↓reduceIte] at hv
        cases hv
        exact ⟨assignInterval_sound e dst res σ _ hsat (hmem_res res st heval ha),
          allInI64_update σ dst _ hi64 hres⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hv
        cases hv
  | assignNeg σ hres =>
    intro e out hv hsat hi64
    rename_i dst src claimed
    unfold verifyStmt at hv
    simp only [hsat.1, Bool.false_eq_true, ↓reduceIte] at hv
    have hs := neg_sound ((lookupVal e.vals src).getD topInt64) (σ src) (lookup_or_top_sound e σ src hsat (hi64 src))
    cases heval : Interval.neg ((lookupVal e.vals src).getD topInt64) with
    | mk res st =>
      rw [heval] at hs
      simp only [heval] at hv
      by_cases ha : statusAllows st claimed = true
      · simp only [ha, ↓reduceIte] at hv
        cases hv
        have hmem : Interval.mem (-(σ src)) res := by
          cases st with
          | proved => exact hs.2
          | runtimeChecked => exact hs hres
          | alwaysOverflow => exact False.elim (hs hres)
          | alwaysDivZero => exact False.elim hs
        exact ⟨assignInterval_sound e dst res σ _ hsat hmem, allInI64_update σ dst _ hi64 hres⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hv
        cases hv
  | @seq s1 s2 _ _ _ _ _ ih1 ih2 =>
    intro e out hv hsat hi64
    unfold verifyStmt at hv
    cases hmid : verifyStmt e s1 with
    | none => simp only [hmid] at hv; cases hv
    | some mid =>
      simp only [hmid] at hv
      have ⟨h1, hi1⟩ := ih1 hmid hsat hi64
      exact ih2 hv h1 hi1
  | @iteTrue op lhs rhs thenB elseB σ _ hcmp _ ih =>
    intro e out hv hsat hi64
    unfold verifyStmt at hv
    cases ht : verifyStmt (refineCmpTrue op lhs rhs e) thenB with
    | none => simp only [ht] at hv; cases hv
    | some tOut =>
      cases hf : verifyStmt (refineCmpTrue op.negate lhs rhs e) elseB with
      | none => simp only [ht, hf] at hv; cases hv
      | some fOut =>
        simp only [ht, hf] at hv
        cases hv
        have href := refineCmpTrue_sound op lhs rhs e σ hsat (hi64 lhs) (hi64 rhs) hcmp
        have ⟨hres, hi'⟩ := ih ht href hi64
        exact ⟨joinEnv_sound_left tOut fOut _ hres, hi'⟩
  | @iteFalse op lhs rhs thenB elseB σ _ hcmp _ ih =>
    intro e out hv hsat hi64
    unfold verifyStmt at hv
    cases ht : verifyStmt (refineCmpTrue op lhs rhs e) thenB with
    | none => simp only [ht] at hv; cases hv
    | some tOut =>
      cases hf : verifyStmt (refineCmpTrue op.negate lhs rhs e) elseB with
      | none => simp only [ht, hf] at hv; cases hv
      | some fOut =>
        simp only [ht, hf] at hv
        cases hv
        have hneg : evalCmp op.negate (σ lhs) (σ rhs) := (evalCmp_negate_iff op _ _).mpr hcmp
        have href := refineCmpTrue_sound op.negate lhs rhs e σ hsat (hi64 lhs) (hi64 rhs) hneg
        have ⟨hres, hi'⟩ := ih hf href hi64
        exact ⟨joinEnv_sound_right tOut fOut _ hres, hi'⟩
  | @whileZero op lhs rhs headInv body σ hcmp =>
    intro e out hv hsat hi64
    unfold verifyStmt at hv
    by_cases hsub1 : subsetEnv e headInv = true
    · simp only [hsub1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
      cases hb : verifyStmt (refineCmpTrue op lhs rhs headInv) body with
      | none => simp only [hb] at hv; cases hv
      | some bodyOut =>
        simp only [hb] at hv
        by_cases hsub2 : subsetEnv bodyOut headInv = true
        · simp only [hsub2, ↓reduceIte] at hv
          cases hv
          have hhead := subsetEnv_sound e headInv hsub1 σ hsat
          have hneg : evalCmp op.negate (σ lhs) (σ rhs) := (evalCmp_negate_iff op _ _).mpr hcmp
          exact ⟨refineCmpTrue_sound op.negate lhs rhs headInv σ hhead (hi64 lhs) (hi64 rhs) hneg, hi64⟩
        · simp only [hsub2, Bool.false_eq_true, ↓reduceIte] at hv
          cases hv
    · simp only [hsub1, Bool.not_false, ↓reduceIte] at hv
      cases hv
  | @whileStep op lhs rhs headInv body σ0 σ1 σ2 hcmp _ _ ihBody ihRest =>
    intro e out hv hsat hi64
    unfold verifyStmt at hv
    by_cases hsub1 : subsetEnv e headInv = true
    · simp only [hsub1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
      cases hb : verifyStmt (refineCmpTrue op lhs rhs headInv) body with
      | none => simp only [hb] at hv; cases hv
      | some bodyOut =>
        simp only [hb] at hv
        by_cases hsub2 : subsetEnv bodyOut headInv = true
        · simp only [hsub2, ↓reduceIte] at hv
          cases hv
          have hhead0 := subsetEnv_sound e headInv hsub1 σ0 hsat
          have hbodyIn := refineCmpTrue_sound op lhs rhs headInv σ0 hhead0 (hi64 lhs) (hi64 rhs) hcmp
          have ⟨hbodyOut, hi1⟩ := ihBody hb hbodyIn hi64
          exact ihRest (by
            unfold verifyStmt
            simp [hsub2, hb]) hbodyOut hi1
        · simp only [hsub2, Bool.false_eq_true, ↓reduceIte] at hv
          cases hv
    · simp only [hsub1, Bool.not_false, ↓reduceIte] at hv
      cases hv

/-- Soundness of the top-level 1-pass certificate verifier `verifyCert`. -/
theorem verifyCert_sound (entry : Env) (body : CertStmt) (σ σ' : State)
    (hcert : verifyCert entry body = true)
    (hsat : satisfies entry σ)
    (hi64 : allInI64 σ)
    (hexec : ExecStmt body σ σ') :
    ∃ out, verifyStmt entry body = some out ∧ satisfies out σ' ∧ allInI64 σ' := by
  unfold verifyCert at hcert
  cases hv : verifyStmt entry body with
  | none => simp [hv] at hcert
  | some out =>
    exact ⟨out, rfl, verifyStmt_sound hexec hv hsat hi64⟩

end Probatio.DBM
