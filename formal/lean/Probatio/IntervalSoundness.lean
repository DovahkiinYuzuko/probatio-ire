import Probatio.PreludeCore

namespace Probatio.Interval

open Probatio.Prelude

/-- Classification of overflow / zero-divisor safety for a trapping signed 64-bit operation. -/
inductive OpStatus where
  | proved
  | runtimeChecked
  | alwaysOverflow
  | alwaysDivZero
  deriving DecidableEq, Repr

/-- Closed mathematical integer interval `[lo, hi]` over `Int`, or empty `bot`. -/
inductive Interval where
  | bot
  | range (lo hi : Int)
  deriving DecidableEq, Repr

/-- Construct a normalized interval; returns `bot` whenever `lo > hi`. -/
def mkRange (lo hi : Int) : Interval :=
  if lo ≤ hi then .range lo hi else .bot

/-- Unreachable / empty interval. -/
def bot : Interval := .bot

/-- Full signed 64-bit range `[-2^63, 2^63 - 1]`. -/
def topInt64 : Interval := .range minI64Int maxI64Int

/-- Singleton interval `[v, v]`. -/
def singleton (v : Int) : Interval := .range v v

/-- Membership of a mathematical integer `x` in an interval. -/
def mem (x : Int) : Interval → Prop
  | .bot => False
  | .range lo hi => lo ≤ x ∧ x ≤ hi

/-- Abstract subset inclusion `a ⊑ b`. -/
def subset (a b : Interval) : Prop :=
  ∀ x : Int, mem x a → mem x b

/-- Validity predicate (`bot` or `lo ≤ hi`). -/
def isWF : Interval → Prop
  | .bot => True
  | .range lo hi => lo ≤ hi

theorem mkRange_wf (lo hi : Int) : isWF (mkRange lo hi) := by
  unfold mkRange
  by_cases h : lo ≤ hi
  · simp [h, isWF]
  · simp [h, isWF]

theorem mem_mkRange_iff (x lo hi : Int) :
    mem x (mkRange lo hi) ↔ lo ≤ x ∧ x ≤ hi := by
  unfold mkRange
  by_cases h : lo ≤ hi
  · simp [h, mem]
  · simp only [h, ↓reduceIte, mem, false_iff]
    omega

theorem mem_topInt64_iff (x : Int) :
    mem x topInt64 ↔ inI64Int x := by
  simp [topInt64, mem, inI64Int]

theorem mem_singleton_iff (x v : Int) :
    mem x (singleton v) ↔ x = v := by
  simp only [singleton, mem]
  omega

/-- Convex hull (least upper bound over intervals). -/
def join : Interval → Interval → Interval
  | .bot, b => b
  | a, .bot => a
  | .range lo1 hi1, .range lo2 hi2 => .range (min lo1 lo2) (max hi1 hi2)

/-- Intersection (greatest lower bound over intervals). -/
def meet : Interval → Interval → Interval
  | .bot, _ => .bot
  | _, .bot => .bot
  | .range lo1 hi1, .range lo2 hi2 => mkRange (max lo1 lo2) (min hi1 hi2)

theorem mem_join_left (x : Int) (a b : Interval) (h : mem x a) :
    mem x (join a b) := by
  cases a with
  | bot => exact False.elim h
  | range lo1 hi1 =>
    cases b with
    | bot => exact h
    | range lo2 hi2 =>
      simp only [mem, join] at h ⊢
      omega

theorem mem_join_right (x : Int) (a b : Interval) (h : mem x b) :
    mem x (join a b) := by
  cases a with
  | bot => exact h
  | range lo1 hi1 =>
    cases b with
    | bot => exact False.elim h
    | range lo2 hi2 =>
      simp only [mem, join] at h ⊢
      omega

theorem mem_meet_iff (x : Int) (a b : Interval) :
    mem x (meet a b) ↔ mem x a ∧ mem x b := by
  cases a with
  | bot => simp [meet, mem]
  | range lo1 hi1 =>
    cases b with
    | bot => simp [meet, mem]
    | range lo2 hi2 =>
      dsimp only [meet]
      rw [mem_mkRange_iff]
      simp only [mem]
      omega

theorem join_wf (a b : Interval) (ha : isWF a) (hb : isWF b) : isWF (join a b) := by
  cases a <;> cases b <;> simp only [join, isWF] at ha hb ⊢ <;> omega

theorem meet_wf (a b : Interval) : isWF (meet a b) := by
  cases a with
  | bot => simp [meet, isWF]
  | range lo1 hi1 =>
    cases b with
    | bot => simp [meet, isWF]
    | range lo2 hi2 => exact mkRange_wf _ _

/-- Classify a raw mathematical interval under trapping signed 64-bit semantics. -/
def classifyInt64 (raw : Interval) : Interval × OpStatus :=
  match raw with
  | .bot => (.bot, .proved)
  | .range lo hi =>
    if hi < minI64Int ∨ lo > maxI64Int then
      (.bot, .alwaysOverflow)
    else if minI64Int ≤ lo ∧ hi ≤ maxI64Int then
      (.range lo hi, .proved)
    else
      (meet raw topInt64, .runtimeChecked)

theorem classifyInt64_sound (raw : Interval) (y : Int) (hy : mem y raw) :
    let (res, st) := classifyInt64 raw
    match st with
    | .proved => inI64Int y ∧ mem y res
    | .runtimeChecked => inI64Int y → mem y res
    | .alwaysOverflow => ¬ inI64Int y
    | .alwaysDivZero => False := by
  cases raw with
  | bot => exact False.elim hy
  | range lo hi =>
    dsimp only [classifyInt64]
    by_cases hout : hi < minI64Int ∨ lo > maxI64Int
    · simp only [hout, ↓reduceIte]
      simp only [mem] at hy
      simp only [inI64Int]
      omega
    · simp only [hout, ↓reduceIte]
      by_cases hin : minI64Int ≤ lo ∧ hi ≤ maxI64Int
      · simp only [hin]
        simp only [mem] at hy ⊢
        refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · simp only [hin, ↓reduceIte]
        intro hy64
        rw [mem_meet_iff, mem_topInt64_iff]
        exact ⟨hy, hy64⟩

/-- Helper: minimum and maximum of 4 integers. -/
def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

theorem min4_le_max4 (a b c d : Int) : min4 a b c d ≤ max4 a b c d := by
  unfold min4 max4; omega

private theorem mul_le_mul_of_nonpos_left' {a b c : Int} (hbc : b ≤ c) (ha : a ≤ 0) :
    a * c ≤ a * b := by
  have h := Int.mul_le_mul_of_nonneg_left hbc (show 0 ≤ -a by omega)
  rw [Int.neg_mul, Int.neg_mul] at h
  omega

private theorem mul_le_mul_of_nonpos_right' {a b c : Int} (hab : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c := by
  have h := Int.mul_le_mul_of_nonneg_right hab (show 0 ≤ -c by omega)
  rw [Int.mul_neg, Int.mul_neg] at h
  omega

theorem mul_between_corners (x y aLo aHi bLo bHi : Int)
    (hx : aLo ≤ x ∧ x ≤ aHi) (hy : bLo ≤ y ∧ y ≤ bHi) :
    min4 (aLo * bLo) (aLo * bHi) (aHi * bLo) (aHi * bHi) ≤ x * y ∧
    x * y ≤ max4 (aLo * bLo) (aLo * bHi) (aHi * bLo) (aHi * bHi) := by
  have step1 : min (x * bLo) (x * bHi) ≤ x * y ∧ x * y ≤ max (x * bLo) (x * bHi) := by
    by_cases hxn : 0 ≤ x
    · have h1 := Int.mul_le_mul_of_nonneg_left hy.1 hxn
      have h2 := Int.mul_le_mul_of_nonneg_left hy.2 hxn
      omega
    · have hxn' : x ≤ 0 := by omega
      have h1 := mul_le_mul_of_nonpos_left' hy.2 hxn'
      have h2 := mul_le_mul_of_nonpos_left' hy.1 hxn'
      omega
  have step2 : min (aLo * bLo) (aHi * bLo) ≤ x * bLo ∧ x * bLo ≤ max (aLo * bLo) (aHi * bLo) := by
    by_cases hbn : 0 ≤ bLo
    · have h1 := Int.mul_le_mul_of_nonneg_right hx.1 hbn
      have h2 := Int.mul_le_mul_of_nonneg_right hx.2 hbn
      omega
    · have hbn' : bLo ≤ 0 := by omega
      have h1 := mul_le_mul_of_nonpos_right' hx.2 hbn'
      have h2 := mul_le_mul_of_nonpos_right' hx.1 hbn'
      omega
  have step3 : min (aLo * bHi) (aHi * bHi) ≤ x * bHi ∧ x * bHi ≤ max (aLo * bHi) (aHi * bHi) := by
    by_cases hbn : 0 ≤ bHi
    · have h1 := Int.mul_le_mul_of_nonneg_right hx.1 hbn
      have h2 := Int.mul_le_mul_of_nonneg_right hx.2 hbn
      omega
    · have hbn' : bHi ≤ 0 := by omega
      have h1 := mul_le_mul_of_nonpos_right' hx.2 hbn'
      have h2 := mul_le_mul_of_nonpos_right' hx.1 hbn'
      omega
  unfold min4 max4
  omega

/-- Unary negation under trapping signed 64-bit arithmetic. -/
def neg (a : Interval) : Interval × OpStatus :=
  match a with
  | .bot => (.bot, .proved)
  | .range lo hi => classifyInt64 (mkRange (-hi) (-lo))

/-- Binary addition under trapping signed 64-bit arithmetic. -/
def add (a b : Interval) : Interval × OpStatus :=
  match a, b with
  | .bot, _ | _, .bot => (.bot, .proved)
  | .range aLo aHi, .range bLo bHi => classifyInt64 (mkRange (aLo + bLo) (aHi + bHi))

/-- Binary subtraction under trapping signed 64-bit arithmetic. -/
def sub (a b : Interval) : Interval × OpStatus :=
  match a, b with
  | .bot, _ | _, .bot => (.bot, .proved)
  | .range aLo aHi, .range bLo bHi => classifyInt64 (mkRange (aLo - bHi) (aHi - bLo))

/-- Binary multiplication under trapping signed 64-bit arithmetic. -/
def mul (a b : Interval) : Interval × OpStatus :=
  match a, b with
  | .bot, _ | _, .bot => (.bot, .proved)
  | .range aLo aHi, .range bLo bHi =>
    let p1 := aLo * bLo
    let p2 := aLo * bHi
    let p3 := aHi * bLo
    let p4 := aHi * bHi
    classifyInt64 (mkRange (min4 p1 p2 p3 p4) (max4 p1 p2 p3 p4))

theorem neg_sound (a : Interval) (x : Int) (hx : mem x a) :
    let (res, st) := neg a
    match st with
    | .proved => inI64Int (-x) ∧ mem (-x) res
    | .runtimeChecked => inI64Int (-x) → mem (-x) res
    | .alwaysOverflow => ¬ inI64Int (-x)
    | .alwaysDivZero => False := by
  cases a with
  | bot => exact False.elim hx
  | range lo hi =>
    apply classifyInt64_sound
    rw [mem_mkRange_iff]
    simp only [mem] at hx
    omega

theorem add_sound (a b : Interval) (x y : Int) (hx : mem x a) (hy : mem y b) :
    let (res, st) := add a b
    match st with
    | .proved => inI64Int (x + y) ∧ mem (x + y) res
    | .runtimeChecked => inI64Int (x + y) → mem (x + y) res
    | .alwaysOverflow => ¬ inI64Int (x + y)
    | .alwaysDivZero => False := by
  cases a with
  | bot => exact False.elim hx
  | range aLo aHi =>
    cases b with
    | bot => exact False.elim hy
    | range bLo bHi =>
      apply classifyInt64_sound
      rw [mem_mkRange_iff]
      simp only [mem] at hx hy
      omega

theorem sub_sound (a b : Interval) (x y : Int) (hx : mem x a) (hy : mem y b) :
    let (res, st) := sub a b
    match st with
    | .proved => inI64Int (x - y) ∧ mem (x - y) res
    | .runtimeChecked => inI64Int (x - y) → mem (x - y) res
    | .alwaysOverflow => ¬ inI64Int (x - y)
    | .alwaysDivZero => False := by
  cases a with
  | bot => exact False.elim hx
  | range aLo aHi =>
    cases b with
    | bot => exact False.elim hy
    | range bLo bHi =>
      apply classifyInt64_sound
      rw [mem_mkRange_iff]
      simp only [mem] at hx hy
      omega

theorem mul_sound (a b : Interval) (x y : Int) (hx : mem x a) (hy : mem y b) :
    let (res, st) := mul a b
    match st with
    | .proved => inI64Int (x * y) ∧ mem (x * y) res
    | .runtimeChecked => inI64Int (x * y) → mem (x * y) res
    | .alwaysOverflow => ¬ inI64Int (x * y)
    | .alwaysDivZero => False := by
  cases a with
  | bot => exact False.elim hx
  | range aLo aHi =>
    cases b with
    | bot => exact False.elim hy
    | range bLo bHi =>
      apply classifyInt64_sound
      rw [mem_mkRange_iff]
      exact mul_between_corners x y aLo aHi bLo bHi hx hy

/-! ### Truncated-toward-zero division & remainder (`Int.tdiv` / `Int.tmod`) -/

private theorem tdiv_neg_right (x y : Int) : Int.tdiv x (-y) = -Int.tdiv x y :=
  Int.tdiv_neg x y

private theorem tdiv_neg_left (x y : Int) : Int.tdiv (-x) y = -Int.tdiv x y :=
  Int.neg_tdiv x y

private theorem tdiv_mono_left_pos (x1 x2 y : Int) (hy : 0 < y) (h : x1 ≤ x2) :
    Int.tdiv x1 y ≤ Int.tdiv x2 y := by
  have hle_nn : ∀ a b : Int, 0 ≤ a → a ≤ b → Int.tdiv a y ≤ Int.tdiv b y := by
    intro a b ha hab
    have h1 : a = y * Int.tdiv a y + Int.tmod a y := (Int.mul_tdiv_add_tmod a y).symm
    have h2 : b = y * Int.tdiv b y + Int.tmod b y := (Int.mul_tdiv_add_tmod b y).symm
    have ra1 : 0 ≤ Int.tmod a y := Int.tmod_nonneg y ha
    have rb2 : Int.tmod b y < y := Int.tmod_lt_of_pos b hy
    have ra2 : Int.tmod a y < y := Int.tmod_lt_of_pos a hy
    have rb1 : 0 ≤ Int.tmod b y := Int.tmod_nonneg y (by omega)
    by_cases hle : Int.tdiv a y ≤ Int.tdiv b y
    · exact hle
    · have hq : Int.tdiv b y + 1 ≤ Int.tdiv a y := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hq (show 0 ≤ y by omega)
      rw [Int.mul_add, Int.mul_one] at hmul
      omega
  by_cases hx1 : 0 ≤ x1
  · exact hle_nn x1 x2 hx1 h
  · by_cases hx2 : 0 ≤ x2
    · have hq1 : Int.tdiv x1 y ≤ 0 := by
        have hpos : 0 ≤ Int.tdiv (-x1) y := Int.tdiv_nonneg (by omega) (by omega)
        rw [tdiv_neg_left] at hpos; omega
      have hq2 : 0 ≤ Int.tdiv x2 y := Int.tdiv_nonneg hx2 (by omega)
      omega
    · have := hle_nn (-x2) (-x1) (by omega) (by omega)
      rw [tdiv_neg_left, tdiv_neg_left] at this
      omega

private theorem tdiv_antimono_right_pos_nonneg (x y1 y2 : Int)
    (hx : 0 ≤ x) (hy1 : 0 < y1) (h : y1 ≤ y2) :
    Int.tdiv x y2 ≤ Int.tdiv x y1 := by
  have hq2 : 0 ≤ Int.tdiv x y2 := Int.tdiv_nonneg hx (by omega)
  have e1 : x = y1 * Int.tdiv x y1 + Int.tmod x y1 := (Int.mul_tdiv_add_tmod x y1).symm
  have e2 : x = y2 * Int.tdiv x y2 + Int.tmod x y2 := (Int.mul_tdiv_add_tmod x y2).symm
  have r1_lt : Int.tmod x y1 < y1 := Int.tmod_lt_of_pos x hy1
  have r2_nn : 0 ≤ Int.tmod x y2 := Int.tmod_nonneg y2 hx
  have hmul : y1 * Int.tdiv x y2 ≤ y2 * Int.tdiv x y2 :=
    Int.mul_le_mul_of_nonneg_right h hq2
  by_cases hle : Int.tdiv x y2 ≤ Int.tdiv x y1
  · exact hle
  · have hq : Int.tdiv x y1 + 1 ≤ Int.tdiv x y2 := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hq (show 0 ≤ y1 by omega)
    rw [Int.mul_add, Int.mul_one] at hm
    omega

private theorem tdiv_mono_right_pos_nonpos (x y1 y2 : Int)
    (hx : x ≤ 0) (hy1 : 0 < y1) (h : y1 ≤ y2) :
    Int.tdiv x y1 ≤ Int.tdiv x y2 := by
  have := tdiv_antimono_right_pos_nonneg (-x) y1 y2 (by omega) hy1 h
  rw [tdiv_neg_left, tdiv_neg_left] at this
  omega

private theorem tdiv_between_corners_pos (x y aLo aHi bLo bHi : Int)
    (hx : aLo ≤ x ∧ x ≤ aHi) (hy : bLo ≤ y ∧ y ≤ bHi) (hbpos : 0 < bLo) :
    min4 (Int.tdiv aLo bLo) (Int.tdiv aLo bHi) (Int.tdiv aHi bLo) (Int.tdiv aHi bHi) ≤ Int.tdiv x y ∧
    Int.tdiv x y ≤ max4 (Int.tdiv aLo bLo) (Int.tdiv aLo bHi) (Int.tdiv aHi bLo) (Int.tdiv aHi bHi) := by
  have hypos : 0 < y := by omega
  have h1 : Int.tdiv aLo y ≤ Int.tdiv x y := tdiv_mono_left_pos aLo x y hypos hx.1
  have h2 : Int.tdiv x y ≤ Int.tdiv aHi y := tdiv_mono_left_pos x aHi y hypos hx.2
  have hlo : min (Int.tdiv aLo bLo) (Int.tdiv aLo bHi) ≤ Int.tdiv aLo y := by
    by_cases hnn : 0 ≤ aLo
    · have := tdiv_antimono_right_pos_nonneg aLo y bHi hnn hypos hy.2; omega
    · have := tdiv_mono_right_pos_nonpos aLo bLo y (by omega) hbpos hy.1; omega
  have hhi : Int.tdiv aHi y ≤ max (Int.tdiv aHi bLo) (Int.tdiv aHi bHi) := by
    by_cases hnn : 0 ≤ aHi
    · have := tdiv_antimono_right_pos_nonneg aHi bLo y hnn hbpos hy.1; omega
    · have := tdiv_mono_right_pos_nonpos aHi y bHi (by omega) hypos hy.2; omega
  unfold min4 max4
  omega

private theorem tdiv_between_corners_neg (x y aLo aHi bLo bHi : Int)
    (hx : aLo ≤ x ∧ x ≤ aHi) (hy : bLo ≤ y ∧ y ≤ bHi) (hbneg : bHi < 0) :
    min4 (Int.tdiv aLo bLo) (Int.tdiv aLo bHi) (Int.tdiv aHi bLo) (Int.tdiv aHi bHi) ≤ Int.tdiv x y ∧
    Int.tdiv x y ≤ max4 (Int.tdiv aLo bLo) (Int.tdiv aLo bHi) (Int.tdiv aHi bLo) (Int.tdiv aHi bHi) := by
  have h' := tdiv_between_corners_pos x (-y) aLo aHi (-bHi) (-bLo) hx (by omega) (by omega)
  rw [tdiv_neg_right aLo bHi, tdiv_neg_right aLo bLo, tdiv_neg_right aHi bHi, tdiv_neg_right aHi bLo, tdiv_neg_right x y] at h'
  unfold min4 max4 at h' ⊢
  omega

/-- Raw mathematical interval for Go truncated-toward-zero division on nonzero `b`. -/
def divNonZeroRaw (aLo aHi bLo bHi : Int) : Interval :=
  let q1 := Int.tdiv aLo bLo
  let q2 := Int.tdiv aLo bHi
  let q3 := Int.tdiv aHi bLo
  let q4 := Int.tdiv aHi bHi
  mkRange (min4 q1 q2 q3 q4) (max4 q1 q2 q3 q4)

/-- Go truncated-toward-zero integer division under trapping signed 64-bit arithmetic. -/
def div (a b : Interval) : Interval × OpStatus :=
  match a, b with
  | .bot, _ | _, .bot => (.bot, .proved)
  | .range aLo aHi, .range bLo bHi =>
    if bLo = 0 ∧ bHi = 0 then
      (.bot, .alwaysDivZero)
    else if ¬ (bLo ≤ 0 ∧ 0 ≤ bHi) then
      classifyInt64 (divNonZeroRaw aLo aHi bLo bHi)
    else
      let negAcc :=
        if bLo ≤ -1 then divNonZeroRaw aLo aHi bLo (-1) else .bot
      let posAcc :=
        if 1 ≤ bHi then divNonZeroRaw aLo aHi 1 bHi else .bot
      (meet (join negAcc posAcc) topInt64, .runtimeChecked)

theorem div_sound (a b : Interval) (x y : Int) (hx : mem x a) (hy : mem y b) :
    let (res, st) := div a b
    match st with
    | .proved => y ≠ 0 ∧ inI64Int (Int.tdiv x y) ∧ mem (Int.tdiv x y) res
    | .runtimeChecked => y ≠ 0 → inI64Int (Int.tdiv x y) → mem (Int.tdiv x y) res
    | .alwaysOverflow => y ≠ 0 → ¬ inI64Int (Int.tdiv x y)
    | .alwaysDivZero => y = 0 := by
  cases a with
  | bot => exact False.elim hx
  | range aLo aHi =>
    cases b with
    | bot => exact False.elim hy
    | range bLo bHi =>
      simp only [mem] at hx hy
      dsimp only [div]
      by_cases hzero : bLo = 0 ∧ bHi = 0
      · simp only [hzero, and_self, ↓reduceIte]; omega
      · simp only [hzero, ↓reduceIte]
        by_cases hno0 : ¬ (bLo ≤ 0 ∧ 0 ≤ bHi)
        · simp only [hno0]
          have hmem : mem (Int.tdiv x y) (divNonZeroRaw aLo aHi bLo bHi) := by
            unfold divNonZeroRaw
            rw [mem_mkRange_iff]
            by_cases hpos : 0 < bLo
            · exact tdiv_between_corners_pos x y aLo aHi bLo bHi hx hy hpos
            · have hneg : bHi < 0 := by omega
              exact tdiv_between_corners_neg x y aLo aHi bLo bHi hx hy hneg
          have hcs := classifyInt64_sound (divNonZeroRaw aLo aHi bLo bHi) (Int.tdiv x y) hmem
          cases hc : classifyInt64 (divNonZeroRaw aLo aHi bLo bHi) with
          | mk res st =>
            rw [hc] at hcs
            cases st with
            | proved => exact ⟨by omega, hcs⟩
            | runtimeChecked => intro _ hy64; exact hcs hy64
            | alwaysOverflow => intro _; exact hcs
            | alwaysDivZero => exact False.elim hcs
        · simp only [hno0, ↓reduceIte]
          intro hyne hy64
          rw [mem_meet_iff, mem_topInt64_iff]
          refine ⟨?_, hy64⟩
          by_cases hylt : y < 0
          · apply mem_join_left
            have hbl : bLo ≤ -1 := by omega
            simp only [hbl, ↓reduceIte]
            unfold divNonZeroRaw
            rw [mem_mkRange_iff]
            exact tdiv_between_corners_neg x y aLo aHi bLo (-1) hx (by omega) (by omega)
          · apply mem_join_right
            have hbh : 1 ≤ bHi := by omega
            simp only [hbh, ↓reduceIte]
            unfold divNonZeroRaw
            rw [mem_mkRange_iff]
            exact tdiv_between_corners_pos x y aLo aHi 1 bHi hx (by omega) (by omega)

/-- Go truncated remainder under trapping signed 64-bit arithmetic. -/
def mod (a b : Interval) : Interval × OpStatus :=
  match a, b with
  | .bot, _ | _, .bot => (.bot, .proved)
  | .range aLo aHi, .range bLo bHi =>
    if bLo = 0 ∧ bHi = 0 then
      (.bot, .alwaysDivZero)
    else if aLo = minI64Int ∧ aHi = minI64Int ∧ bLo = -1 ∧ bHi = -1 then
      (.bot, .alwaysOverflow)
    else if aLo = aHi ∧ bLo = bHi then
      (singleton (Int.tmod aLo bLo), .proved)
    else
      let hasZero := decide (bLo ≤ 0 ∧ 0 ≤ bHi)
      let hasMinNegOne := decide (aLo ≤ minI64Int ∧ minI64Int ≤ aHi ∧ bLo ≤ -1 ∧ -1 ≤ bHi)
      let maxAbs := max (Int.natAbs bLo) (Int.natAbs bHi)
      let bound : Int := (maxAbs : Int) - 1
      let negBound : Int := -bound
      let raw :=
        if 0 ≤ aLo then
          mkRange 0 (min aHi bound)
        else if aHi ≤ 0 then
          mkRange (max aLo negBound) 0
        else
          mkRange (max aLo negBound) (min aHi bound)
      let clamped := meet raw topInt64
      if hasZero || hasMinNegOne then
        (clamped, .runtimeChecked)
      else
        (clamped, .proved)

private theorem tmod_abs_bounds (x y : Int) (hy : y ≠ 0) :
    -((Int.natAbs y : Int) - 1) ≤ Int.tmod x y ∧ Int.tmod x y ≤ (Int.natAbs y : Int) - 1 := by
  have hy_pos : (0 : Int) < (Int.natAbs y : Int) := by omega
  have hmod_eq_abs : ∀ u : Int, Int.tmod u y = Int.tmod u (Int.natAbs y : Int) := by
    intro u
    by_cases hy0 : 0 ≤ y
    · have : (Int.natAbs y : Int) = y := by omega
      rw [this]
    · have : (Int.natAbs y : Int) = -y := by omega
      rw [this, Int.tmod_neg]
  by_cases hx : 0 ≤ x
  · rw [hmod_eq_abs x]
    have hnn := Int.tmod_nonneg (Int.natAbs y : Int) hx
    have hlt := Int.tmod_lt_of_pos x hy_pos
    omega
  · have hneg : Int.tmod x y = -Int.tmod (-x) (Int.natAbs y : Int) := by
      have h1 := Int.neg_tmod x y
      rw [hmod_eq_abs (-x)] at h1
      omega
    rw [hneg]
    have hnn := Int.tmod_nonneg (Int.natAbs y : Int) (show 0 ≤ -x by omega)
    have hlt := Int.tmod_lt_of_pos (-x) hy_pos
    omega

private theorem tmod_le_dividend_nonneg (x y : Int) (hx : 0 ≤ x) :
    0 ≤ Int.tmod x y ∧ Int.tmod x y ≤ x := by
  have hnn : 0 ≤ Int.tmod x y := Int.tmod_nonneg y hx
  refine ⟨hnn, ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simp [Int.tmod_zero]
  · have hpos : ∀ z : Int, 0 < z → Int.tmod x z ≤ x := by
      intro z hz
      have hq : 0 ≤ Int.tdiv x z := Int.tdiv_nonneg hx (by omega)
      have hmul : 0 ≤ z * Int.tdiv x z := Int.mul_nonneg (by omega) hq
      have heq := Int.mul_tdiv_add_tmod x z
      omega
    by_cases hyp : 0 < y
    · exact hpos y hyp
    · rw [show Int.tmod x y = Int.tmod x (-y) by rw [Int.tmod_neg]]
      exact hpos (-y) (by omega)

private theorem tmod_ge_dividend_nonpos (x y : Int) (hx : x ≤ 0) :
    x ≤ Int.tmod x y ∧ Int.tmod x y ≤ 0 := by
  have h := tmod_le_dividend_nonneg (-x) y (by omega)
  rw [Int.neg_tmod] at h
  omega

theorem mod_sound (a b : Interval) (x y : Int) (hx : mem x a) (hy : mem y b) (hx64 : inI64Int x) :
    let (res, st) := mod a b
    match st with
    | .proved => y ≠ 0 ∧ ¬(x = minI64Int ∧ y = -1) ∧ inI64Int (Int.tmod x y) ∧ mem (Int.tmod x y) res
    | .runtimeChecked => y ≠ 0 → inI64Int (Int.tmod x y) → mem (Int.tmod x y) res
    | .alwaysOverflow => x = minI64Int ∧ y = -1
    | .alwaysDivZero => y = 0 := by
  have tmod_inI64 : ∀ (u v : Int), inI64Int u → inI64Int (Int.tmod u v) := by
    intro u v hu
    simp only [inI64Int, minI64Int, maxI64Int] at hu ⊢
    by_cases hun : 0 ≤ u
    · have h := tmod_le_dividend_nonneg u v hun; exact ⟨by omega, by omega⟩
    · have h := tmod_ge_dividend_nonpos u v (by omega); exact ⟨by omega, by omega⟩
  cases a with
  | bot => exact False.elim hx
  | range aLo aHi =>
    cases b with
    | bot => exact False.elim hy
    | range bLo bHi =>
      simp only [mem] at hx hy
      dsimp only [mod]
      by_cases hzero : bLo = 0 ∧ bHi = 0
      · simp only [hzero, and_self, ↓reduceIte]; omega
      · simp only [hzero, ↓reduceIte]
        by_cases hmin1 : aLo = minI64Int ∧ aHi = minI64Int ∧ bLo = -1 ∧ bHi = -1
        · simp only [hmin1, and_self, ↓reduceIte]; omega
        · simp only [hmin1, ↓reduceIte]
          by_cases hsing : aLo = aHi ∧ bLo = bHi
          · simp only [hsing, and_self, ↓reduceIte]
            have hxeq : x = aLo := by omega
            have hyeq : y = bLo := by omega
            subst hxeq; subst hyeq
            exact ⟨by omega, by omega, tmod_inI64 x y hx64, (mem_singleton_iff _ _).mpr (by rw [show x = aHi by omega, show y = bHi by omega])⟩
          · simp only [hsing, ↓reduceIte]
            have hbound_mem : y ≠ 0 →
                mem (Int.tmod x y)
                  (if 0 ≤ aLo then
                    mkRange 0 (min aHi ((max (Int.natAbs bLo) (Int.natAbs bHi) : Nat) - (1 : Int)))
                  else if aHi ≤ 0 then
                    mkRange (max aLo (-(((max (Int.natAbs bLo) (Int.natAbs bHi) : Nat) : Int) - 1))) 0
                  else
                    mkRange (max aLo (-(((max (Int.natAbs bLo) (Int.natAbs bHi) : Nat) : Int) - 1)))
                            (min aHi (((max (Int.natAbs bLo) (Int.natAbs bHi) : Nat) : Int) - 1))) := by
              intro hyn
              have habs_y : Int.natAbs y ≤ max (Int.natAbs bLo) (Int.natAbs bHi) := by omega
              have htb := tmod_abs_bounds x y hyn
              by_cases ha0 : 0 ≤ aLo
              · simp only [ha0, ↓reduceIte, mem_mkRange_iff]
                have hdn := tmod_le_dividend_nonneg x y (by omega)
                omega
              · simp only [ha0, ↓reduceIte]
                by_cases ha1 : aHi ≤ 0
                · simp only [ha1, ↓reduceIte, mem_mkRange_iff]
                  have hdn := tmod_ge_dividend_nonpos x y (by omega)
                  omega
                · simp only [ha1, ↓reduceIte, mem_mkRange_iff]
                  by_cases hxn : 0 ≤ x
                  · have hdn := tmod_le_dividend_nonneg x y hxn; omega
                  · have hdn := tmod_ge_dividend_nonpos x y (by omega); omega
            by_cases hrt : (decide (bLo ≤ 0 ∧ 0 ≤ bHi) || decide (aLo ≤ minI64Int ∧ minI64Int ≤ aHi ∧ bLo ≤ -1 ∧ -1 ≤ bHi)) = true
            · simp only [hrt, ↓reduceIte]
              intro hyn hy64
              rw [mem_meet_iff, mem_topInt64_iff]
              exact ⟨hbound_mem hyn, hy64⟩
            · simp only [hrt, Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hrt
              have hyn : y ≠ 0 := by omega
              have hnotm : ¬ (x = minI64Int ∧ y = -1) := by omega
              have hy64 : inI64Int (Int.tmod x y) := tmod_inI64 x y hx64
              refine ⟨hyn, hnotm, hy64, ?_⟩
              rw [mem_meet_iff, mem_topInt64_iff]
              exact ⟨hbound_mem hyn, hy64⟩

/-! ### Comparison narrowing (non-recursive total implementation) -/

private def narrowPairNonBot (nl nr : Interval) : Interval × Interval :=
  match nl, nr with
  | .bot, _ | _, .bot => (.bot, .bot)
  | _, _ => (nl, nr)

private def narrowNe (lLo lHi rLo rHi : Int) : Interval × Interval :=
  let l : Interval := .range lLo lHi
  let r : Interval := .range rLo rHi
  let nl :=
    if rLo = rHi then
      if lLo = rLo then mkRange (lLo + 1) lHi
      else if lHi = rHi then mkRange lLo (lHi - 1)
      else l
    else l
  let nr :=
    if lLo = lHi then
      if rLo = lLo then mkRange (rLo + 1) rHi
      else if rHi = lHi then mkRange rLo (rHi - 1)
      else r
    else r
  narrowPairNonBot nl nr

private def narrowLt (lLo lHi rLo rHi : Int) : Interval × Interval :=
  narrowPairNonBot (mkRange lLo (min lHi (rHi - 1))) (mkRange (max rLo (lLo + 1)) rHi)

private def narrowLe (lLo lHi rLo rHi : Int) : Interval × Interval :=
  narrowPairNonBot (mkRange lLo (min lHi rHi)) (mkRange (max rLo lLo) rHi)

/-- Refine operand intervals for the true branch of `l op r`. -/
def narrowTrue (op : String) (l r : Interval) : Interval × Interval :=
  match l, r with
  | .bot, _ | _, .bot => (.bot, .bot)
  | .range lLo lHi, .range rLo rHi =>
    if op == "==" then
      let m := meet l r
      (m, m)
    else if op == "!=" then
      narrowNe lLo lHi rLo rHi
    else if op == "<" then
      narrowLt lLo lHi rLo rHi
    else if op == "<=" then
      narrowLe lLo lHi rLo rHi
    else if op == ">" then
      let (nr, nl) := narrowLt rLo rHi lLo lHi
      (nl, nr)
    else if op == ">=" then
      let (nr, nl) := narrowLe rLo rHi lLo lHi
      (nl, nr)
    else
      (l, r)

def negateOp (op : String) : String :=
  if op == "==" then "!="
  else if op == "!=" then "=="
  else if op == "<" then ">="
  else if op == "<=" then ">"
  else if op == ">" then "<="
  else if op == ">=" then "<"
  else ""

def narrowCompare (op : String) (l r : Interval) : (Interval × Interval) × (Interval × Interval) :=
  let tPair := narrowTrue op l r
  let nop := negateOp op
  let fPair := if nop != "" then narrowTrue nop l r else (l, r)
  (tPair, fPair)

def cmpPred (op : String) (x y : Int) : Prop :=
  if op == "==" then x = y
  else if op == "!=" then x ≠ y
  else if op == "<" then x < y
  else if op == "<=" then x ≤ y
  else if op == ">" then x > y
  else if op == ">=" then x ≥ y
  else True

private theorem narrowPairNonBot_sound (nl nr : Interval) (x y : Int)
    (hx : mem x nl) (hy : mem y nr) :
    mem x (narrowPairNonBot nl nr).1 ∧ mem y (narrowPairNonBot nl nr).2 := by
  cases nl with
  | bot => exact False.elim hx
  | range lLo lHi =>
    cases nr with
    | bot => exact False.elim hy
    | range rLo rHi => exact ⟨hx, hy⟩

private theorem narrowNe_sound (lLo lHi rLo rHi x y : Int)
    (hx : mem x (.range lLo lHi)) (hy : mem y (.range rLo rHi)) (h : x ≠ y) :
    mem x (narrowNe lLo lHi rLo rHi).1 ∧ mem y (narrowNe lLo lHi rLo rHi).2 := by
  simp only [mem] at hx hy
  apply narrowPairNonBot_sound
  · by_cases hr : rLo = rHi
    · simp only [hr, ↓reduceIte]
      by_cases h1 : lLo = rHi
      · simp only [h1, ↓reduceIte, mem_mkRange_iff]; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : lHi = rHi
        · simp only [h2, ↓reduceIte, mem_mkRange_iff]; omega
        · simp only [h2, ↓reduceIte, mem]; exact hx
    · simp only [hr, ↓reduceIte, mem]; exact hx
  · by_cases hl : lLo = lHi
    · simp only [hl, ↓reduceIte]
      by_cases h1 : rLo = lHi
      · simp only [h1, ↓reduceIte, mem_mkRange_iff]; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : rHi = lHi
        · simp only [h2, ↓reduceIte, mem_mkRange_iff]; omega
        · simp only [h2, ↓reduceIte, mem]; exact hy
    · simp only [hl, ↓reduceIte, mem]; exact hy

private theorem narrowLt_sound (lLo lHi rLo rHi x y : Int)
    (hx : mem x (.range lLo lHi)) (hy : mem y (.range rLo rHi)) (h : x < y) :
    mem x (narrowLt lLo lHi rLo rHi).1 ∧ mem y (narrowLt lLo lHi rLo rHi).2 := by
  simp only [mem] at hx hy
  apply narrowPairNonBot_sound
  · rw [mem_mkRange_iff]; omega
  · rw [mem_mkRange_iff]; omega

private theorem narrowLe_sound (lLo lHi rLo rHi x y : Int)
    (hx : mem x (.range lLo lHi)) (hy : mem y (.range rLo rHi)) (h : x ≤ y) :
    mem x (narrowLe lLo lHi rLo rHi).1 ∧ mem y (narrowLe lLo lHi rLo rHi).2 := by
  simp only [mem] at hx hy
  apply narrowPairNonBot_sound
  · rw [mem_mkRange_iff]; omega
  · rw [mem_mkRange_iff]; omega

theorem narrowTrue_sound (op : String) (l r : Interval) (x y : Int)
    (hx : mem x l) (hy : mem y r) (h : cmpPred op x y) :
    mem x (narrowTrue op l r).1 ∧ mem y (narrowTrue op l r).2 := by
  cases l with
  | bot => exact False.elim hx
  | range lLo lHi =>
    cases r with
    | bot => exact False.elim hy
    | range rLo rHi =>
      unfold narrowTrue
      unfold cmpPred at h
      by_cases h1 : op == "=="
      · simp only [h1, ↓reduceIte] at h ⊢
        subst h
        exact ⟨(mem_meet_iff _ _ _).mpr ⟨hx, hy⟩, (mem_meet_iff _ _ _).mpr ⟨hx, hy⟩⟩
      · simp only [h1] at h ⊢
        by_cases h2 : op == "!="
        · simp only [h2] at h ⊢
          exact narrowNe_sound lLo lHi rLo rHi x y hx hy h
        · simp only [h2] at h ⊢
          by_cases h3 : op == "<"
          · simp only [h3] at h ⊢
            exact narrowLt_sound lLo lHi rLo rHi x y hx hy h
          · simp only [h3] at h ⊢
            by_cases h4 : op == "<="
            · simp only [h4] at h ⊢
              exact narrowLe_sound lLo lHi rLo rHi x y hx hy h
            · simp only [h4] at h ⊢
              by_cases h5 : op == ">"
              · simp only [h5] at h ⊢
                have hs := narrowLt_sound rLo rHi lLo lHi y x hy hx h
                exact ⟨hs.2, hs.1⟩
              · simp only [h5] at h ⊢
                by_cases h6 : op == ">="
                · simp only [h6] at h ⊢
                  have hs := narrowLe_sound rLo rHi lLo lHi y x hy hx h
                  exact ⟨hs.2, hs.1⟩
                · simp only [h6]
                  exact ⟨hx, hy⟩

theorem narrowCompare_sound_true (op : String) (l r : Interval) (x y : Int)
    (hx : mem x l) (hy : mem y r) (h : cmpPred op x y) :
    mem x (narrowCompare op l r).1.1 ∧ mem y (narrowCompare op l r).1.2 :=
  narrowTrue_sound op l r x y hx hy h

theorem narrowCompare_sound_false (op : String) (l r : Interval) (x y : Int)
    (hx : mem x l) (hy : mem y r) (h : ¬ cmpPred op x y) :
    mem x (narrowCompare op l r).2.1 ∧ mem y (narrowCompare op l r).2.2 := by
  unfold narrowCompare
  by_cases h1 : op == "=="
  · have hop : op = "==" := eq_of_beq h1; subst hop
    have hne : x ≠ y := by simpa [cmpPred] using h
    exact narrowTrue_sound "!=" l r x y hx hy (by simpa [cmpPred] using hne)
  · by_cases h2 : op == "!="
    · have hop : op = "!=" := eq_of_beq h2; subst hop
      have heq : x = y := by
        have : ¬ (x ≠ y) := by simpa [cmpPred] using h
        omega
      exact narrowTrue_sound "==" l r x y hx hy (by simpa [cmpPred] using heq)
    · by_cases h3 : op == "<"
      · have hop : op = "<" := eq_of_beq h3; subst hop
        have hge : x ≥ y := by
          have : ¬ (x < y) := by
            simpa [cmpPred] using h
          omega
        exact narrowTrue_sound ">=" l r x y hx hy (by simpa [cmpPred] using hge)
      · by_cases h4 : op == "<="
        · have hop : op = "<=" := eq_of_beq h4; subst hop
          have hgt : x > y := by
            have : ¬ (x ≤ y) := by
              simpa [cmpPred] using h
            omega
          exact narrowTrue_sound ">" l r x y hx hy (by simpa [cmpPred] using hgt)
        · by_cases h5 : op == ">"
          · have hop : op = ">" := eq_of_beq h5; subst hop
            have hle : x ≤ y := by
              have : ¬ (x > y) := by
                simpa [cmpPred] using h
              omega
            exact narrowTrue_sound "<=" l r x y hx hy (by simpa [cmpPred] using hle)
          · by_cases h6 : op == ">="
            · have hop : op = ">=" := eq_of_beq h6; subst hop
              have hlt : x < y := by
                have : ¬ (x ≥ y) := by
                  simpa [cmpPred] using h
                omega
              exact narrowTrue_sound "<" l r x y hx hy (by simpa [cmpPred] using hlt)
            · simp only [negateOp, h1, h2, h3, h4, h5, h6]
              exact ⟨hx, hy⟩

/-! ### Threshold widening (`Widen`) -/

/-- Largest threshold `≤ target` (or `minI64Int` if none exists). -/
def chooseLoThreshold (target : Int) : List Int → Int
  | [] => minI64Int
  | t :: ts =>
    if t ≤ target then
      max t (chooseLoThreshold target ts)
    else
      chooseLoThreshold target ts

/-- Smallest threshold `≥ target` (or `maxI64Int` if none exists). -/
def chooseHiThreshold (target : Int) : List Int → Int
  | [] => maxI64Int
  | t :: ts =>
    if target ≤ t then
      min t (chooseHiThreshold target ts)
    else
      chooseHiThreshold target ts

theorem chooseLoThreshold_le (target : Int) (ts : List Int) (ht : minI64Int ≤ target) :
    chooseLoThreshold target ts ≤ target := by
  induction ts with
  | nil => exact ht
  | cons t ts ih =>
    unfold chooseLoThreshold
    split <;> omega

theorem chooseLoThreshold_ge_minI64 (target : Int) (ts : List Int)
    (hts : ∀ t ∈ ts, minI64Int ≤ t) :
    minI64Int ≤ chooseLoThreshold target ts := by
  induction ts with
  | nil => simp [chooseLoThreshold]
  | cons t ts ih =>
    have hhead : minI64Int ≤ t := hts t (by simp)
    have htail : ∀ u ∈ ts, minI64Int ≤ u := fun u hu => hts u (by simp [hu])
    have ih' := ih htail
    unfold chooseLoThreshold
    split <;> omega

theorem chooseHiThreshold_ge (target : Int) (ts : List Int) (ht : target ≤ maxI64Int) :
    target ≤ chooseHiThreshold target ts := by
  induction ts with
  | nil => exact ht
  | cons t ts ih =>
    unfold chooseHiThreshold
    split <;> omega

theorem chooseHiThreshold_le_maxI64 (target : Int) (ts : List Int)
    (hts : ∀ t ∈ ts, t ≤ maxI64Int) :
    chooseHiThreshold target ts ≤ maxI64Int := by
  induction ts with
  | nil => simp [chooseHiThreshold]
  | cons t ts ih =>
    have hhead : t ≤ maxI64Int := hts t (by simp)
    have htail : ∀ u ∈ ts, u ≤ maxI64Int := fun u hu => hts u (by simp [hu])
    have ih' := ih htail
    unfold chooseHiThreshold
    split <;> omega

/-- Threshold widening matching `internal/interval.Widen` (bounded by `[minI64, maxI64]`). -/
def widen (prev next : Interval) (thresholds : List Int) : Interval :=
  match prev, next with
  | .bot, n => n
  | p, .bot => p
  | .range pLo pHi, .range nLo nHi =>
    let lo := if nLo < pLo then chooseLoThreshold nLo thresholds else pLo
    let hi := if pHi < nHi then chooseHiThreshold nHi thresholds else pHi
    meet (mkRange lo hi) topInt64

theorem widen_ge_prev (prev next : Interval) (ts : List Int)
    (hp64 : subset prev topInt64) (hn64 : subset next topInt64)
    (hpwf : isWF prev) (hnwf : isWF next) :
    subset prev (widen prev next ts) := by
  cases prev with
  | bot => intro x hx; exact False.elim hx
  | range pLo pHi =>
    cases next with
    | bot => intro x hx; exact hx
    | range nLo nHi =>
      simp only [isWF] at hpwf hnwf
      have hplo : minI64Int ≤ pLo := by
        have := hp64 pLo ⟨by omega, hpwf⟩; rw [mem_topInt64_iff] at this; exact this.1
      have hphi : pHi ≤ maxI64Int := by
        have := hp64 pHi ⟨hpwf, by omega⟩; rw [mem_topInt64_iff] at this; exact this.2
      have hnlo : minI64Int ≤ nLo := by
        have := hn64 nLo ⟨by omega, hnwf⟩; rw [mem_topInt64_iff] at this; exact this.1
      have hnhi : nHi ≤ maxI64Int := by
        have := hn64 nHi ⟨hnwf, by omega⟩; rw [mem_topInt64_iff] at this; exact this.2
      intro x hx
      simp only [mem] at hx
      dsimp only [widen]
      rw [mem_meet_iff, mem_mkRange_iff, mem_topInt64_iff]
      have hlo : (if nLo < pLo then chooseLoThreshold nLo ts else pLo) ≤ pLo := by
        split
        · have := chooseLoThreshold_le nLo ts hnlo; omega
        · omega
      have hhi : pHi ≤ (if pHi < nHi then chooseHiThreshold nHi ts else pHi) := by
        split
        · have := chooseHiThreshold_ge nHi ts hnhi; omega
        · omega
      have hx64 : inI64Int x := ⟨by omega, by omega⟩
      exact ⟨⟨by omega, by omega⟩, hx64⟩

theorem widen_ge_next (prev next : Interval) (ts : List Int)
    (hp64 : subset prev topInt64) (hn64 : subset next topInt64)
    (hpwf : isWF prev) (hnwf : isWF next) :
    subset next (widen prev next ts) := by
  cases prev with
  | bot => intro x hx; exact hx
  | range pLo pHi =>
    cases next with
    | bot => intro x hx; exact False.elim hx
    | range nLo nHi =>
      simp only [isWF] at hpwf hnwf
      have hplo : minI64Int ≤ pLo := by
        have := hp64 pLo ⟨by omega, hpwf⟩; rw [mem_topInt64_iff] at this; exact this.1
      have hphi : pHi ≤ maxI64Int := by
        have := hp64 pHi ⟨hpwf, by omega⟩; rw [mem_topInt64_iff] at this; exact this.2
      have hnlo : minI64Int ≤ nLo := by
        have := hn64 nLo ⟨by omega, hnwf⟩; rw [mem_topInt64_iff] at this; exact this.1
      have hnhi : nHi ≤ maxI64Int := by
        have := hn64 nHi ⟨hnwf, by omega⟩; rw [mem_topInt64_iff] at this; exact this.2
      intro x hx
      simp only [mem] at hx
      dsimp only [widen]
      rw [mem_meet_iff, mem_mkRange_iff, mem_topInt64_iff]
      have hlo : (if nLo < pLo then chooseLoThreshold nLo ts else pLo) ≤ nLo := by
        split
        · exact chooseLoThreshold_le nLo ts hnlo
        · omega
      have hhi : nHi ≤ (if pHi < nHi then chooseHiThreshold nHi ts else pHi) := by
        split
        · exact chooseHiThreshold_ge nHi ts hnhi
        · omega
      have hx64 : inI64Int x := ⟨by omega, by omega⟩
      exact ⟨⟨by omega, by omega⟩, hx64⟩

/-- Finite rank function over intervals bounded by `[minI64Int, maxI64Int]`. -/
def i64Slack : Interval → Nat
  | .bot => (maxI64Int - minI64Int + 2).toNat
  | .range lo hi => (lo - minI64Int).toNat + (maxI64Int - hi).toNat

/-- Every strict widening step inside `[minI64Int, maxI64Int]` strictly decreases `i64Slack`. -/
theorem widen_strict_decreases_slack (prev next : Interval) (ts : List Int)
    (hp64 : subset prev topInt64) (hn64 : subset next topInt64)
    (hpwf : isWF prev) (hnwf : isWF next)
    (hneq : widen prev next ts ≠ prev) :
    i64Slack (widen prev next ts) < i64Slack prev := by
  cases prev with
  | bot =>
    cases next with
    | bot => exact False.elim (hneq rfl)
    | range nLo nHi =>
      simp only [isWF] at hnwf
      have hnlo : minI64Int ≤ nLo := by
        have := hn64 nLo ⟨by omega, hnwf⟩; rw [mem_topInt64_iff] at this; exact this.1
      have hnhi : nHi ≤ maxI64Int := by
        have := hn64 nHi ⟨hnwf, by omega⟩; rw [mem_topInt64_iff] at this; exact this.2
      simp only [widen, i64Slack]
      omega
  | range pLo pHi =>
    cases next with
    | bot => exact False.elim (hneq rfl)
    | range nLo nHi =>
      simp only [isWF] at hpwf hnwf
      have hplo : minI64Int ≤ pLo := by
        have := hp64 pLo ⟨by omega, hpwf⟩; rw [mem_topInt64_iff] at this; exact this.1
      have hphi : pHi ≤ maxI64Int := by
        have := hp64 pHi ⟨hpwf, by omega⟩; rw [mem_topInt64_iff] at this; exact this.2
      have hnlo : minI64Int ≤ nLo := by
        have := hn64 nLo ⟨by omega, hnwf⟩; rw [mem_topInt64_iff] at this; exact this.1
      have hnhi : nHi ≤ maxI64Int := by
        have := hn64 nHi ⟨hnwf, by omega⟩; rw [mem_topInt64_iff] at this; exact this.2
      have hlo_le : (if nLo < pLo then chooseLoThreshold nLo ts else pLo) ≤ pLo := by
        split
        · have := chooseLoThreshold_le nLo ts hnlo; omega
        · omega
      have hhi_ge : pHi ≤ (if pHi < nHi then chooseHiThreshold nHi ts else pHi) := by
        split
        · have := chooseHiThreshold_ge nHi ts hnhi; omega
        · omega
      have hlo_pos : (if nLo < pLo then chooseLoThreshold nLo ts else pLo) ≤
          (if pHi < nHi then chooseHiThreshold nHi ts else pHi) := by omega
      have hmax_le : max (if nLo < pLo then chooseLoThreshold nLo ts else pLo) minI64Int ≤
          min (if pHi < nHi then chooseHiThreshold nHi ts else pHi) maxI64Int := by omega
      have heq_w : widen (.range pLo pHi) (.range nLo nHi) ts =
          .range (max (if nLo < pLo then chooseLoThreshold nLo ts else pLo) minI64Int)
                 (min (if pHi < nHi then chooseHiThreshold nHi ts else pHi) maxI64Int) := by
        dsimp only [widen, mkRange, topInt64, meet]
        simp only [hlo_pos, ↓reduceIte, hmax_le]
      rw [heq_w] at hneq ⊢
      simp only [i64Slack]
      by_cases h1 : max (if nLo < pLo then chooseLoThreshold nLo ts else pLo) minI64Int = pLo
      · by_cases h2 : min (if pHi < nHi then chooseHiThreshold nHi ts else pHi) maxI64Int = pHi
        · exact False.elim (hneq (by rw [h1, h2]))
        · omega
      · omega

/-- Concrete termination theorem for threshold widening chains over `topInt64`:
any widening sequence starting at `prev` reaches a post-fixpoint within `i64Slack prev` steps. -/
theorem widen_terminates_in_steps (steps : Nat) (prev : Interval) (f : Interval → Interval)
    (ts : List Int)
    (hp64 : subset prev topInt64) (hpwf : isWF prev)
    (hf64 : ∀ cur, subset cur topInt64 → isWF cur → subset (f cur) topInt64 ∧ isWF (f cur))
    (hslack : i64Slack prev ≤ steps) :
    ∃ (k : Nat) (inv : Interval), k ≤ steps ∧ subset inv topInt64 ∧ isWF inv ∧
      widen inv (f inv) ts = inv := by
  induction steps generalizing prev with
  | zero =>
    refine ⟨0, prev, Nat.le_refl 0, hp64, hpwf, ?_⟩
    by_cases heq : widen prev (f prev) ts = prev
    · exact heq
    · have hfn := hf64 prev hp64 hpwf
      have hlt := widen_strict_decreases_slack prev (f prev) ts hp64 hfn.1 hpwf hfn.2 heq
      omega
  | succ n ih =>
    by_cases heq : widen prev (f prev) ts = prev
    · exact ⟨0, prev, Nat.zero_le _, hp64, hpwf, heq⟩
    · have hfn := hf64 prev hp64 hpwf
      have hlt := widen_strict_decreases_slack prev (f prev) ts hp64 hfn.1 hpwf hfn.2 heq
      have hnext64 : subset (widen prev (f prev) ts) topInt64 := by
        cases prev with
        | bot => exact hfn.1
        | range pLo pHi =>
          cases hfv : f (.range pLo pHi) with
          | bot => exact hp64
          | range nLo nHi =>
            intro x hx
            dsimp only [widen] at hx
            rw [mem_meet_iff] at hx
            exact hx.2
      have hnextwf : isWF (widen prev (f prev) ts) := by
        cases prev with
        | bot => exact hfn.2
        | range pLo pHi =>
          cases hfv : f (.range pLo pHi) with
          | bot => exact hpwf
          | range nLo nHi => exact meet_wf _ _
      obtain ⟨k, inv, hk, hi64, hiwf, hfix⟩ := ih (widen prev (f prev) ts) hnext64 hnextwf (by omega)
      exact ⟨k + 1, inv, Nat.succ_le_succ hk, hi64, hiwf, hfix⟩

end Probatio.Interval
