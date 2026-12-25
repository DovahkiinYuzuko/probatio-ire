import Probatio.Prelude

namespace Probatio.Samples.PureLedger

open Probatio.Prelude

-- Mirrors examples/pure_ledger/main.ire pure QF_BV functions.
private def inBalance (x : BitVec 64) : Bool :=
  BitVec.sle 0#64 x && BitVec.sle x 10000000#64

private def inAmount (x : BitVec 64) : Bool :=
  BitVec.sle 1#64 x && BitVec.sle x 1000000#64

private def inParts (x : BitVec 64) : Bool :=
  BitVec.sle 1#64 x && BitVec.sle x 100#64

theorem calcRemaining_sub_ok (bal amt : BitVec 64)
    (hbal : inBalance bal = true) (hamt : inAmount amt = true) :
    subOk bal amt = true := by
  unfold inBalance inAmount subOk inI64 sext64 minI64_128 maxI64_128 at *
  bv_decide

theorem calcReceived_add_ok (bal amt : BitVec 64)
    (hbal : inBalance bal = true) (hamt : inAmount amt = true) :
    addOk bal amt = true := by
  unfold inBalance inAmount addOk inI64 sext64 minI64_128 maxI64_128 at *
  bv_decide

theorem calcPerShare_div_ok (amt parts : BitVec 64)
    (hamt : inAmount amt = true) (hparts : inParts parts = true) :
    divOk amt parts = true := by
  unfold inAmount inParts divOk at *
  bv_decide

theorem checkConservation_add_ok_l (beforeA beforeB : BitVec 64)
    (hA : inBalance beforeA = true) (hB : inBalance beforeB = true) :
    addOk beforeA beforeB = true := by
  unfold inBalance addOk inI64 sext64 minI64_128 maxI64_128 at *
  bv_decide

-- Non-trivial midpoint formula matching internal/smt/proof_lock_test.go.
theorem midpoint_add_ok (a b : BitVec 64)
    (ha : BitVec.sle 0#64 a = true)
    (hb : BitVec.sle 0#64 b = true)
    (hab : BitVec.sle a b = true) :
    addOk a (smtSdiv (b - a) 2#64) = true := by
  unfold addOk inI64 sext64 minI64_128 maxI64_128 smtSdiv at *
  bv_decide

end Probatio.Samples.PureLedger
