import Std.Tactic.BVDecide

namespace Probatio.Prelude

def minI64Int : Int := -9223372036854775808
def maxI64Int : Int := 9223372036854775807

def inI64Int (n : Int) : Prop :=
  minI64Int ≤ n ∧ n ≤ maxI64Int

instance (n : Int) : Decidable (inI64Int n) := by
  unfold inI64Int
  infer_instance

def minI64_128 : BitVec 128 := 0xffffffffffffffff8000000000000000#128
def maxI64_128 : BitVec 128 := 0x00000000000000007fffffffffffffff#128

def inI64 (x : BitVec 128) : Bool :=
  BitVec.sle minI64_128 x && BitVec.sle x maxI64_128

def sext64 (x : BitVec 64) : BitVec 128 :=
  x.signExtend 128

def addOk (a b : BitVec 64) : Bool :=
  inI64 (sext64 a + sext64 b)

def subOk (a b : BitVec 64) : Bool :=
  inI64 (sext64 a - sext64 b)

def mulOk (a b : BitVec 64) : Bool :=
  inI64 (sext64 a * sext64 b)

def negOk (a : BitVec 64) : Bool :=
  a != 0x8000000000000000#64

def divOk (a b : BitVec 64) : Bool :=
  (b != 0x0000000000000000#64) &&
  !(a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64)

def modOk (a b : BitVec 64) : Bool :=
  divOk a b

/--
Total signed division matching SMT-LIB2 `bvsdiv` semantics:
when `b = 0`, returns `1` if `a <s 0`, else `-1` (`0xffffffffffffffff#64`).
Note: Lean's `BitVec.sdiv a 0` returns `0#64`, which differs from SMT-LIB2!
-/
def smtSdiv (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then
    if BitVec.slt a 0#64 then 1#64 else 0xffffffffffffffff#64
  else
    BitVec.sdiv a b

/--
Total signed remainder matching SMT-LIB2 `bvsrem` semantics:
when `b = 0`, returns `a` (which matches Lean's `BitVec.srem_zero`).
-/
def smtSrem (a b : BitVec 64) : BitVec 64 :=
  BitVec.srem a b

theorem toInt_bounds_64 (x : BitVec 64) :
    minI64Int ≤ x.toInt ∧ x.toInt ≤ maxI64Int := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  simp only [minI64Int, maxI64Int]
  omega

theorem minI64_128_toInt : minI64_128.toInt = minI64Int := by
  decide

theorem maxI64_128_toInt : maxI64_128.toInt = maxI64Int := by
  decide

theorem inI64_eq_true_iff (x : BitVec 128) :
    inI64 x = true ↔ inI64Int x.toInt := by
  simp only [inI64, inI64Int, Bool.and_eq_true, BitVec.sle_eq_decide, decide_eq_true_eq,
    minI64_128_toInt, maxI64_128_toInt]

theorem sext64_toInt (x : BitVec 64) : (sext64 x).toInt = x.toInt := by
  exact BitVec.toInt_signExtend_of_le (by omega : 64 ≤ 128)

private theorem bmod_eq_self (n : Int) (m : Nat) (heven : m % 2 = 0)
    (hlo : -((m / 2 : Nat) : Int) ≤ n) (hhi : n < ((m / 2 : Nat) : Int)) :
    n.bmod m = n := by
  rw [Int.bmod]
  dsimp only
  have hm_pos : (0 : Int) < (m : Int) := by omega
  by_cases hnn : 0 ≤ n
  · have hmod : n % (m : Int) = n := Int.emod_eq_of_lt hnn (by omega)
    rw [hmod]
    split
    · rfl
    · omega
  · have hadd : (n + (m : Int)) % (m : Int) = n + (m : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.add_emod_right] at hadd
    rw [hadd]
    split
    · omega
    · omega

private theorem bmod_64_eq_self (n : Int) (h : inI64Int n) :
    n.bmod (2 ^ 64) = n := by
  simp only [inI64Int, minI64Int, maxI64Int] at h
  apply bmod_eq_self n (2 ^ 64) (by decide) <;> omega

private theorem bmod_128_eq_self (n : Int)
    (hlo : -(2 ^ 127 : Int) ≤ n) (hhi : n < (2 ^ 127 : Int)) :
    n.bmod (2 ^ 128) = n := by
  apply bmod_eq_self n (2 ^ 128) (by decide) <;> omega

theorem add_128_toInt (a b : BitVec 64) :
    (sext64 a + sext64 b).toInt = a.toInt + b.toInt := by
  have ha := toInt_bounds_64 a
  have hb := toInt_bounds_64 b
  simp only [minI64Int, maxI64Int] at ha hb
  rw [BitVec.toInt_add, sext64_toInt, sext64_toInt]
  exact bmod_128_eq_self (a.toInt + b.toInt) (by omega) (by omega)

theorem sub_128_toInt (a b : BitVec 64) :
    (sext64 a - sext64 b).toInt = a.toInt - b.toInt := by
  have ha := toInt_bounds_64 a
  have hb := toInt_bounds_64 b
  simp only [minI64Int, maxI64Int] at ha hb
  rw [BitVec.toInt_sub, sext64_toInt, sext64_toInt]
  exact bmod_128_eq_self (a.toInt - b.toInt) (by omega) (by omega)

private theorem mul_bound_128 (x y : Int)
    (hxlo : -9223372036854775808 ≤ x) (hxhi : x ≤ 9223372036854775807)
    (hylo : -9223372036854775808 ≤ y) (hyhi : y ≤ 9223372036854775807) :
    -(2 ^ 127 : Int) ≤ x * y ∧ x * y < (2 ^ 127 : Int) := by
  have h1 : x.natAbs ≤ 9223372036854775808 := by omega
  have h2 : y.natAbs ≤ 9223372036854775808 := by omega
  have hprod : x.natAbs * y.natAbs ≤ 9223372036854775808 * 9223372036854775808 :=
    Nat.mul_le_mul h1 h2
  have hnat : (x * y).natAbs = x.natAbs * y.natAbs := Int.natAbs_mul x y
  have hstrict : 9223372036854775808 * 9223372036854775808 < 2 ^ 127 := by decide
  have hbound : (x * y).natAbs < 2 ^ 127 := by omega
  have hlo : -(2 ^ 127 : Int) ≤ x * y := by omega
  have hhi : x * y < (2 ^ 127 : Int) := by omega
  exact ⟨hlo, hhi⟩

theorem mul_128_toInt (a b : BitVec 64) :
    (sext64 a * sext64 b).toInt = a.toInt * b.toInt := by
  have ha := toInt_bounds_64 a
  have hb := toInt_bounds_64 b
  simp only [minI64Int, maxI64Int] at ha hb
  rw [BitVec.toInt_mul, sext64_toInt, sext64_toInt]
  have ⟨hlo, hhi⟩ := mul_bound_128 a.toInt b.toInt ha.1 ha.2 hb.1 hb.2
  exact bmod_128_eq_self (a.toInt * b.toInt) hlo hhi

theorem addOk_iff_inI64Int (a b : BitVec 64) :
    addOk a b = true ↔ inI64Int (a.toInt + b.toInt) := by
  rw [addOk, inI64_eq_true_iff, add_128_toInt]

theorem subOk_iff_inI64Int (a b : BitVec 64) :
    subOk a b = true ↔ inI64Int (a.toInt - b.toInt) := by
  rw [subOk, inI64_eq_true_iff, sub_128_toInt]

theorem mulOk_iff_inI64Int (a b : BitVec 64) :
    mulOk a b = true ↔ inI64Int (a.toInt * b.toInt) := by
  rw [mulOk, inI64_eq_true_iff, mul_128_toInt]

theorem bvadd_toInt_of_addOk (a b : BitVec 64) (h : addOk a b = true) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hb := (addOk_iff_inI64Int a b).mp h
  rw [BitVec.toInt_add]
  exact bmod_64_eq_self (a.toInt + b.toInt) hb

theorem bvsub_toInt_of_subOk (a b : BitVec 64) (h : subOk a b = true) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hb := (subOk_iff_inI64Int a b).mp h
  rw [BitVec.toInt_sub]
  exact bmod_64_eq_self (a.toInt - b.toInt) hb

theorem bvmul_toInt_of_mulOk (a b : BitVec 64) (h : mulOk a b = true) :
    (a * b).toInt = a.toInt * b.toInt := by
  have hb := (mulOk_iff_inI64Int a b).mp h
  rw [BitVec.toInt_mul]
  exact bmod_64_eq_self (a.toInt * b.toInt) hb

theorem negOk_iff_inI64Int (a : BitVec 64) :
    negOk a = true ↔ inI64Int (-a.toInt) := by
  have ha := toInt_bounds_64 a
  simp only [negOk, bne_iff_ne, ne_eq, inI64Int, minI64Int, maxI64Int] at *
  constructor
  · intro hne
    have hmin : a.toInt ≠ -9223372036854775808 := by
      intro heq
      apply hne
      apply BitVec.eq_of_toInt_eq
      rw [heq]
      decide
    omega
  · intro hbounds heq
    rw [heq] at hbounds
    have : (0x8000000000000000#64).toInt = -9223372036854775808 := by decide
    omega

theorem bvneg_toInt_of_negOk (a : BitVec 64) (h : negOk a = true) :
    (-a).toInt = -a.toInt := by
  have hb := (negOk_iff_inI64Int a).mp h
  rw [BitVec.toInt_neg]
  exact bmod_64_eq_self (-a.toInt) hb

private theorem natAbs_tdiv_le_half (a b : Int) (hb : 2 ≤ b.natAbs) :
    (Int.tdiv a b).natAbs ≤ a.natAbs / 2 := by
  have hdef : (Int.tdiv a b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  rw [hdef]
  exact Nat.div_le_div_left hb (by decide)

theorem divOk_iff_safe (a b : BitVec 64) :
    divOk a b = true ↔ b.toInt ≠ 0 ∧ inI64Int (Int.tdiv a.toInt b.toInt) := by
  have ha := toInt_bounds_64 a
  have hb := toInt_bounds_64 b
  simp only [divOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, inI64Int, minI64Int, maxI64Int] at *
  have hzero : (0x0000000000000000#64).toInt = 0 := by decide
  have hmin : (0x8000000000000000#64).toInt = -9223372036854775808 := by decide
  have hneg1 : (0xffffffffffffffff#64).toInt = -1 := by decide
  constructor
  · rintro ⟨hbz, hnot⟩
    have hbne : b.toInt ≠ 0 := by
      intro hz
      apply hbz
      exact BitVec.eq_of_toInt_eq (hz.trans hzero.symm)
    refine ⟨hbne, ?_⟩
    by_cases h1 : b.toInt = -1
    · have hane : a.toInt ≠ -9223372036854775808 := by
        intro ham
        rcases hnot with hna | hnb
        · exact hna (BitVec.eq_of_toInt_eq (ham.trans hmin.symm))
        · exact hnb (BitVec.eq_of_toInt_eq (h1.trans hneg1.symm))
      rw [h1, Int.tdiv_neg, Int.tdiv_one]
      omega
    · by_cases hpos1 : b.toInt = 1
      · rw [hpos1, Int.tdiv_one]
        exact ha
      · have hge2 : 2 ≤ b.toInt.natAbs := by omega
        have hhalf := natAbs_tdiv_le_half a.toInt b.toInt hge2
        have habs : a.toInt.natAbs ≤ 9223372036854775808 := by omega
        have hqabs : (Int.tdiv a.toInt b.toInt).natAbs ≤ 4611686018427387904 := by omega
        omega
  · rintro ⟨hbne, hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · intro hbz
      exact hbne (by rw [hbz, hzero])
    · by_cases ham : a = 0x8000000000000000#64
      · right
        intro hbm
        rw [ham, hbm, hmin, hneg1] at hhi
        have hbad : Int.tdiv (-9223372036854775808) (-1) = 9223372036854775808 := by decide
        omega
      · left
        exact ham

theorem bvsdiv_toInt_of_divOk (a b : BitVec 64) (h : divOk a b = true) :
    (BitVec.sdiv a b).toInt = Int.tdiv a.toInt b.toInt := by
  have ⟨_, hin⟩ := (divOk_iff_safe a b).mp h
  rw [BitVec.toInt_sdiv]
  exact bmod_64_eq_self (Int.tdiv a.toInt b.toInt) hin

theorem smtSdiv_eq_sdiv_of_divOk (a b : BitVec 64) (h : divOk a b = true) :
    smtSdiv a b = BitVec.sdiv a b := by
  have ⟨hbne, _⟩ := (divOk_iff_safe a b).mp h
  unfold smtSdiv
  have hbz : (b == 0#64) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro heq
    exact hbne (by rw [heq]; decide)
  simp [hbz]

theorem smtSdiv_toInt_of_divOk (a b : BitVec 64) (h : divOk a b = true) :
    (smtSdiv a b).toInt = Int.tdiv a.toInt b.toInt := by
  rw [smtSdiv_eq_sdiv_of_divOk a b h]
  exact bvsdiv_toInt_of_divOk a b h

theorem modOk_iff_safe (a b : BitVec 64) :
    modOk a b = true ↔ b.toInt ≠ 0 ∧ inI64Int (Int.tdiv a.toInt b.toInt) := by
  exact divOk_iff_safe a b

theorem bvsrem_toInt_of_modOk (a b : BitVec 64) (_h : modOk a b = true) :
    (BitVec.srem a b).toInt = Int.tmod a.toInt b.toInt := by
  exact BitVec.toInt_srem a b

theorem smtSrem_toInt_of_modOk (a b : BitVec 64) (h : modOk a b = true) :
    (smtSrem a b).toInt = Int.tmod a.toInt b.toInt := by
  exact bvsrem_toInt_of_modOk a b h

-- Boundary regression checks matching SMT-LIB2 bvsdiv / bvsrem semantics.
theorem smtSdiv_zero_pos : smtSdiv 5#64 0#64 = 0xffffffffffffffff#64 := by decide
theorem smtSdiv_zero_neg : smtSdiv (BitVec.ofInt 64 (-5)) 0#64 = 1#64 := by decide
theorem smtSdiv_zero_zero : smtSdiv 0#64 0#64 = 0xffffffffffffffff#64 := by decide
theorem smtSrem_zero_left (a : BitVec 64) : smtSrem a 0#64 = a := by
  simp [smtSrem, BitVec.srem_zero]

end Probatio.Prelude
