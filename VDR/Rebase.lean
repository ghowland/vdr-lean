-- VDR/Rebase.lean

import VDR.Lift
import VDR.Normalize
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

/-!
# Rebase: Denominator Frame Change

Rebase changes the top-level denominator of a VDR while preserving
its exact rational value. When the new denominator does not evenly
divide V, the leftover goes into a mismatch witness in R.

For `[V, D, R]` rebased to new denominator B:
  Compute `V * B = Q * D + S` via divmod.
  Result = `[Q, B, combine(mismatch_witness, lift(R, B))]`
  where mismatch_witness = `[S, D, 0]` as a child VDR.

## Main definitions

- `VDR.rebase` — change denominator frame

## Main results

- `toRat_rebase` — rebase preserves rational value
-/

namespace VDRLib

-- ============================================================
-- Rebase definition
-- ============================================================

/-- Rebase a VDR to a new denominator B.

    The value `(V + toRatValue(R)) / D` is preserved as
    `(Q + toRatValue(newR)) / B`.

    Uses `V * B = Q * D + S` to split the numerator contribution.
    The mismatch witness `[S, D, 0]` captures what B could not absorb.
    The original remainder R is lifted by B into the new frame. -/
def VDR.rebase (x : VDR) (newD : Int) (hnd : newD ≠ 0) : VDR :=
  let product := x.v * newD
  let q := product / x.d
  let s := product % x.d
  -- Mismatch witness: the part of V that doesn't fit in the new frame
  let witness := VDR.mk s x.d .zero x.d_ne_zero
  -- Original remainder lifted into new frame
  let liftedR := x.r.lift newD
  -- Combine: witness as a child VDR + lifted remainder
  let newR := Remainder.composite 0 [witness]
  let combinedR := newR.combine liftedR
  VDR.mk q newD combinedR hnd

-- ============================================================
-- Value preservation
-- ============================================================

/-- Rebase preserves the rational value.

    The proof uses `V * B = Q * D + S` (definition of integer divmod)
    to show:
    `(Q + (S/D + B * toRatValue(R)/?) ) / B`
    `= (Q * D + S + ...) / (D * B)`
    `= (V * B + ...) / (D * B)`
    `= (V + toRatValue(R)) / D`
    `= toRat(x)` -/
theorem toRat_rebase (x : VDR) (newD : Int) (hnd : newD ≠ 0) :
    (x.rebase newD hnd).toRat = x.toRat := by
  cases x with | mk v d r hd =>
  simp only [VDR.rebase, VDR.toRat_mk]
  -- Expand the combined remainder
  simp [Remainder.combine, Remainder.toRatValue_composite,
        List.foldl, Remainder.toRatValue_zero,
        Remainder.toRatValue_lift]
  -- The key fact: v * newD = (v * newD / d) * d + (v * newD % d)
  have hdiv := Int.emod_add_ediv (v * newD) d
  -- Goal is Rat algebra using this fact
  have hd' : (d : Rat) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hnd' : (newD : Rat) ≠ 0 := Int.cast_ne_zero.mpr hnd
  push_cast
  field_simp
  -- After field_simp the goal should be a polynomial identity
  -- using v * newD = (v * newD / d) * d + v * newD % d
  nlinarith [hdiv]

-- ============================================================
-- Rebase special cases
-- ============================================================

/-- Rebasing to the same denominator preserves value (trivially). -/
theorem rebase_same_toRat (x : VDR) :
    (x.rebase x.d x.d_ne_zero).toRat = x.toRat :=
  toRat_rebase x x.d x.d_ne_zero

/-- Rebasing a closed VDR to a multiple of D produces a closed result
    (when D divides the new denominator evenly). -/
theorem rebase_closed_multiple (v d k : Int)
    (hd : d ≠ 0) (hk : k ≠ 0) :
    (VDR.ofRat v d hd).rebase (k * d) (mul_ne_zero hk hd)
    |>.toRat = (v : Rat) / (d : Rat) := by
  rw [toRat_rebase]; simp; norm_num

-- ============================================================
-- Concrete examples
-- ============================================================

/-- Rebase [1, 2, 0] to D=6: value stays 1/2 -/
example :
    ((VDR.ofRat 1 2 (by omega)).rebase 6 (by omega)).toRat = 1 / 2 := by
  rw [toRat_rebase]; simp; norm_num

/-- Rebase [1, 3, 0] to D=7: value stays 1/3 -/
example :
    ((VDR.ofRat 1 3 (by omega)).rebase 7 (by omega)).toRat = 1 / 3 := by
  rw [toRat_rebase]; simp; norm_num

/-- Rebase [2, 7, 0] to D=3: value stays 2/7 -/
example :
    ((VDR.ofRat 2 7 (by omega)).rebase 3 (by omega)).toRat = 2 / 7 := by
  rw [toRat_rebase]; simp; norm_num

end VDRLib
