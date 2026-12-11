import LifeExec.Final

/-!
# The computational certificate

Runs every check of `LifeExec/Final.lean` natively (about two hours, a few GB of memory):
builds the fate table for all 2.3M canonical clusters of 3–7 cells plus every close
3+3 / 3+4 placement, then verifies it. This is the only `native_decide` in the main proof
besides the Die Hard trajectory.
-/

namespace Life

theorem allOK_true : allOK () = true := by native_decide

end Life
