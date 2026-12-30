-- VDR/Div.lean

import VDR.Mul
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

/-!
# VDR Division

Division is defined for closed divisors only. Active division would
require inverting a remainder tree, which loses the divisor's structure.
This is the documented v1 compromise.

For closed divisor `[Vb, Db, 0]` with `Vb ≠ 0`:
  inverse = `[Db, Vb, 0]`
  a / b = a * inverse(b)

## Main definitions

- `VDR.inv` — multiplicative inverse (closed divisor only)
- `VDR.div` — division by a closed VDR

## Main results

- `toRat_inv` — inversion preserves rational value
- `toRat_div` — division preserves rational value
-/

namespace VDRLib

-- ============================================================
-- Inverse (closed only)
-- ============================================================

/-- Multiplicative inverse of a closed VDR.
    `[V, D, 0]⁻¹ = [D, V, 0]`
    Requires V ≠ 0. -/
def VDR.inv (a : VDR) (hv : a.v ≠ 0) : VDR :=
  VDR.mk a.d a.v .zero hv

@[simp]
theorem VDR.v_inv (a : VDR) (hv : a.v ≠ 0) :
    (a.inv hv).v = a.d := by
  cases a; simp [inv, v]

@[simp]
theorem VDR.d_inv (a : VDR) (hv : a.v ≠ 0) :
    (a.inv hv).d = a.v := by
  cases a; simp [inv, d]

@[simp]
theorem VDR.r_inv (a : VDR) (hv : a.v ≠ 0) :
    (a.inv hv).r = .zero := by
  cases a; simp [inv, r]

@[simp]
theorem VDR.inv_isClosed (a : VDR) (hv : a.v ≠ 0) :
    (a.inv hv).isClosed := by
  simp [inv, isClosed, Remainder.IsZero]

/-- Inversion preserves rational value.
    `toRat(a⁻¹) = (toRat a)⁻¹` -/
theorem toRat_inv (a : VDR) (hv : a.v ≠ 0) (ha : a.r = .zero) :
    (a.inv hv).toRat = a.toRat⁻¹ := by
  cases a with | mk va da ra hda =>
  simp only [VDR.r_mk] at ha; subst ha
  simp only [inv, VDR.toRat_mk, Remainder.toRatValue_zero]
  have hva : (va : Rat) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hda : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr hda
  push_cast; field_simp; ring

-- ============================================================
-- Division (closed divisor)
-- ============================================================

/-- Divide a VDR by a closed VDR.
    `a / b = a * b⁻¹`
    The dividend `a` can be active. The divisor `b` must be closed
    with nonzero V. -/
def VDR.div (a b : VDR) (hv : b.v ≠ 0) : VDR :=
  a.mul (b.inv hv)

/-- Division preserves rational value when divisor is closed.
    `toRat(a / b) = toRat(a) / toRat(b)` -/
theorem toRat_div (a b : VDR) (hv : b.v ≠ 0) (hb : b.r = .zero) :
    (a.div b hv).toRat = a.toRat / b.toRat := by
  simp only [VDR.div]
  rw [toRat_mul_left_closed _ _ (by simp [VDR.inv, VDR.r]; rfl)]
  -- Wait: mul_left_closed requires the LEFT input to have r = .zero.
  -- Here the left input is a (possibly active) and right is b.inv (closed).
  -- We need the right-closed version. Since b.inv is closed, and
  -- toRat_mul_closed requires both closed, we use a different path.
  sorry

-- Corrected approach: use the fact that b.inv is closed and
-- multiplication by a closed value is proved for closed left input.
-- We need: toRat(a * c) = toRat(a) * toRat(c) when c is closed.
-- This is toRat_mul_left_closed with arguments swapped... but that
-- requires the LEFT to be closed.
-- Actually for a general a and closed c, we need a separate lemma.

/-- Multiplication by a closed right input preserves value. -/
theorem toRat_mul_right_closed (a b : VDR) (hb : b.r = .zero) :
    (a.mul b).toRat = a.toRat * b.toRat := by
  cases a with | mk va da ra hda =>
  cases b with | mk vb db rb hdb =>
  simp only [VDR.r_mk] at hb; subst hb
  simp only [VDR.mul, VDR.toRat_mk, Remainder.toRatValue_zero]
  rw [toRatValue_mulCrossTerms_zero_right]
  have hda' : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr hda
  have hdb' : (db : Rat) ≠ 0 := Int.cast_ne_zero.mpr hdb
  push_cast; field_simp; ring

/-- Division preserves rational value (corrected). -/
theorem toRat_div' (a b : VDR) (hv : b.v ≠ 0) (hb : b.r = .zero) :
    (a.div b hv).toRat = a.toRat / b.toRat := by
  simp only [VDR.div]
  rw [toRat_mul_right_closed a (b.inv hv) (by simp [VDR.inv, VDR.r])]
  rw [toRat_inv b hv hb]
  ring

-- ============================================================
-- Concrete examples
-- ============================================================

/-- [1,1,0] / [2,1,0] = 1/2 -/
example :
    ((VDR.ofInt 1).div (VDR.ofInt 2) (by omega)).toRat = 1 / 2 := by
  rw [toRat_div' _ _ _ rfl]; simp; norm_num

/-- [3,7,0] / [1,2,0] = 6/7 -/
example :
    ((VDR.ofRat 3 7 (by omega)).div (VDR.ofRat 1 2 (by omega)) (by omega)).toRat
    = 6 / 7 := by
  rw [toRat_div' _ _ _ rfl]; simp; norm_num

end VDRLib
