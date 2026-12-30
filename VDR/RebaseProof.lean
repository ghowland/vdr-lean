-- VDR/RebaseProof.lean

import VDR.Rebase
import Mathlib.Tactic

/-!
# Additional Rebase Proofs

Double rebase, interaction with arithmetic.
-/

namespace VDRLib

/-- Double rebase preserves value. -/
theorem rebase_rebase_toRat (x : VDR) (d1 d2 : Int)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    ((x.rebase d1 hd1).rebase d2 hd2).toRat = x.toRat := by
  rw [toRat_rebase, toRat_rebase]

/-- Rebase then add equals add then rebase (via toRat). -/
theorem rebase_add_toRat (a b : VDR) (newD : Int) (hnd : newD ≠ 0) :
    ((a.rebase newD hnd).add (b.rebase newD hnd)).toRat =
    (a.add b).toRat := by
  rw [toRat_add, toRat_add, toRat_rebase, toRat_rebase]

/-- Rebase then negate equals negate then rebase (via toRat). -/
theorem rebase_neg_toRat (a : VDR) (newD : Int) (hnd : newD ≠ 0) :
    (a.rebase newD hnd).neg.toRat = a.neg.toRat := by
  rw [toRat_neg, toRat_neg, toRat_rebase]

/-- Rebase preserves the additive identity. -/
theorem rebase_zero_toRat (newD : Int) (hnd : newD ≠ 0) :
    (VDR.zero.rebase newD hnd).toRat = 0 := by
  rw [toRat_rebase, VDR.toRat_zero_val]

end VDRLib
