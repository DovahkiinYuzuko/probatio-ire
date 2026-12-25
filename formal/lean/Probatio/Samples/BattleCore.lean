import Probatio.Prelude

namespace Probatio.Samples.BattleCore

open Probatio.Prelude

-- Mirrors examples/battle_core/main.ire pure QF_BV functions.
private def inAttack (x : BitVec 64) : Bool :=
  BitVec.sle 1#64 x && BitVec.sle x 100000#64

private def inDefense (x : BitVec 64) : Bool :=
  BitVec.sle 0#64 x && BitVec.sle x 50000#64

private def inCritDiv (x : BitVec 64) : Bool :=
  BitVec.sle 1#64 x && BitVec.sle x 10#64

private def inHP (x : BitVec 64) : Bool :=
  BitVec.sle 0#64 x && BitVec.sle x 999999#64

theorem calcDamage_mul_ok (atk : BitVec 64) (h : inAttack atk = true) :
    mulOk atk 2#64 = true := by
  unfold inAttack mulOk inI64 sext64 minI64_128 maxI64_128 at *
  bv_decide

theorem calcDamage_div_ok (atk critDiv : BitVec 64)
    (ha : inAttack atk = true) (hc : inCritDiv critDiv = true) :
    divOk (atk * 2#64) critDiv = true := by
  unfold inAttack inCritDiv divOk at *
  bv_decide

theorem calcDamage_sub_ok (atk def_ critDiv : BitVec 64)
    (ha : inAttack atk = true) (hd : inDefense def_ = true) (hc : inCritDiv critDiv = true)
    (hgt : BitVec.slt def_ (smtSdiv (atk * 2#64) critDiv) = true) :
    subOk (smtSdiv (atk * 2#64) critDiv) def_ = true := by
  unfold inAttack inDefense inCritDiv subOk inI64 sext64 minI64_128 maxI64_128 smtSdiv at *
  bv_decide

theorem remainingHp_sub_ok (hp dmg : BitVec 64)
    (hh : inHP hp = true) (hd : inHP dmg = true)
    (hge : BitVec.slt dmg hp = true) :
    subOk hp dmg = true := by
  unfold inHP subOk inI64 sext64 minI64_128 maxI64_128 at *
  bv_decide

end Probatio.Samples.BattleCore
