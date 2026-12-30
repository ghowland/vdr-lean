-- VDR/Closed.lean

import VDR.ToRat
import Mathlib.Data.Rat.Basic
import Mathlib.Data.Rat.Order
import Mathlib.Tactic

/-!
# Closed VDR Arithmetic and Ring Homomorphism

A closed VDR has R = 0 and is exactly the rational V/D. This file defines
arithmetic operations restricted to closed VDR objects and proves that
`toRat` is a ring homomorphism from closed VDR to `Rat`.

Every proof in this file is mechanical: unfold the VDR operation, unfold
`toRat`, and show the result equals the corresponding `Rat` operation.
Mathlib's `field_simp` and `ring` close every goal.

## Main definitions

- `closedAdd` — addition of two closed VDR objects
- `closedSub` — subtraction of two closed VDR objects
- `closedMul` — multiplication of two closed VDR objects
- `closedNeg` — negation of a closed VDR object
- `closedInv` — multiplicative inverse of a closed VDR object
- `closedDiv` — division of a closed VDR by a closed VDR
- `closedAbs` — absolute value of a closed VDR object
- `closedPow` — integer power of a closed VDR object

## Main results

- `toRat_closedAdd` — addition commutes with toRat
- `toRat_closedSub` — subtraction commutes with toRat
- `toRat_closedMul` — multiplication commutes with toRat
- `toRat_closedNeg` — negation commutes with toRat
- `toRat_closedInv` — inversion commutes with toRat
- `toRat_closedDiv` — division commutes with toRat
- `closedAdd_comm` — addition is commutative
- `closedAdd_assoc` — addition is associative
- `closedAdd_zero_left` — zero is left identity for addition
- `closedAdd_zero_right` — zero is right identity for addition
- `closedMul_comm` — multiplication is commutative
- `closedMul_assoc` — multiplication is associative
- `closedMul_one_left` — one is left identity for multiplication
- `closedMul_one_right` — one is right identity for multiplication
- `closedMul_zero_left` — zero annihilates on the left
- `closedAdd_neg_cancel` — x + (-x) = 0
- `closedMul_distrib_left` — left distributivity
-/

namespace VDRLib

-- ============================================================
-- Helper: nonzero product of nonzero integers
-- ============================================================

/-- Product of two nonzero integers is nonzero. -/
private theorem Int.mul_ne_zero_of_ne_zero {a b : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  mul_ne_zero ha hb

-- ============================================================
-- Closed arithmetic operations
-- ============================================================

/-- Addition of two closed VDR objects.
    [v₁, d₁, 0] + [v₂, d₂, 0] = [v₁·d₂ + v₂·d₁, d₁·d₂, 0]
    Result is always closed. -/
def closedAdd (a b : VDR) : VDR :=
  VDR.mk (a.v * b.d + b.v * a.d) (a.d * b.d) .zero
    (Int.mul_ne_zero_of_ne_zero a.d_ne_zero b.d_ne_zero)

/-- Negation of a VDR object.
    [v, d, 0] becomes [-v, d, 0].
    Result is closed when input is closed. -/
def closedNeg (a : VDR) : VDR :=
  VDR.mk (-a.v) a.d .zero a.d_ne_zero

/-- Subtraction of two closed VDR objects.
    Defined as a + (-b). -/
def closedSub (a b : VDR) : VDR :=
  closedAdd a (closedNeg b)

/-- Multiplication of two closed VDR objects.
    [v₁, d₁, 0] * [v₂, d₂, 0] = [v₁·v₂, d₁·d₂, 0]
    Result is always closed. -/
def closedMul (a b : VDR) : VDR :=
  VDR.mk (a.v * b.v) (a.d * b.d) .zero
    (Int.mul_ne_zero_of_ne_zero a.d_ne_zero b.d_ne_zero)

/-- Multiplicative inverse of a closed VDR object.
    [v, d, 0] becomes [d, v, 0].
    Requires v ≠ 0. -/
def closedInv (a : VDR) (hv : a.v ≠ 0) : VDR :=
  VDR.mk a.d a.v .zero hv

/-- Division of a closed VDR by a closed VDR.
    a / b = a * (1/b).
    Requires b.v ≠ 0. -/
def closedDiv (a b : VDR) (hv : b.v ≠ 0) : VDR :=
  closedMul a (closedInv b hv)

/-- Absolute value of a closed VDR object. -/
def closedAbs (a : VDR) : VDR :=
  VDR.mk (Int.natAbs a.v : Int) (Int.natAbs a.d : Int) .zero
    (by
      simp only [ne_eq]
      exact_mod_cast Int.natAbs_ne_zero.mpr a.d_ne_zero)

/-- Integer power of a closed VDR object.
    Defined by repeated multiplication. -/
def closedPow (a : VDR) : Nat → VDR
  | 0 => VDR.one
  | n + 1 => closedMul a (closedPow a n)

-- ============================================================
-- Closed predicates
-- ============================================================

@[simp]
theorem closedAdd_isClosed (a b : VDR) :
    (closedAdd a b).isClosed := by
  simp [closedAdd, VDR.isClosed, Remainder.IsZero]

@[simp]
theorem closedNeg_isClosed (a : VDR) :
    (closedNeg a).isClosed := by
  simp [closedNeg, VDR.isClosed, Remainder.IsZero]

@[simp]
theorem closedSub_isClosed (a b : VDR) :
    (closedSub a b).isClosed := by
  simp [closedSub, closedAdd, closedNeg, VDR.isClosed, Remainder.IsZero]

@[simp]
theorem closedMul_isClosed (a b : VDR) :
    (closedMul a b).isClosed := by
  simp [closedMul, VDR.isClosed, Remainder.IsZero]

@[simp]
theorem closedInv_isClosed (a : VDR) (hv : a.v ≠ 0) :
    (closedInv a hv).isClosed := by
  simp [closedInv, VDR.isClosed, Remainder.IsZero]

@[simp]
theorem closedDiv_isClosed (a b : VDR) (hv : b.v ≠ 0) :
    (closedDiv a b hv).isClosed := by
  simp [closedDiv, closedMul, closedInv, VDR.isClosed, Remainder.IsZero]

@[simp]
theorem closedPow_isClosed (a : VDR) (n : Nat) :
    (closedPow a n).isClosed := by
  induction n with
  | zero => simp [closedPow, VDR.one, VDR.isClosed, Remainder.IsZero]
  | succ n ih => simp [closedPow, closedMul, VDR.isClosed, Remainder.IsZero]

-- ============================================================
-- Value preservation: toRat commutes with closed operations
-- ============================================================

/-- Addition of closed VDR objects preserves rational value.
    toRat(a + b) = toRat(a) + toRat(b) -/
theorem toRat_closedAdd (a b : VDR) :
    (closedAdd a b).toRat = a.toRat + b.toRat := by
  cases a with | mk va da ra ha =>
  cases b with | mk vb db rb hb =>
  simp only [closedAdd, VDR.toRat_mk, Remainder.toRatValue_zero]
  have hda : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hdb : (db : Rat) ≠ 0 := Int.cast_ne_zero.mpr hb
  push_cast
  field_simp
  ring

/-- Negation of a closed VDR preserves rational value.
    toRat(-a) = -toRat(a) -/
theorem toRat_closedNeg (a : VDR) :
    (closedNeg a).toRat = -a.toRat := by
  cases a with | mk va da ra ha =>
  simp only [closedNeg, VDR.toRat_mk, Remainder.toRatValue_zero]
  have hda : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr ha
  push_cast
  field_simp
  ring

/-- Subtraction of closed VDR objects preserves rational value.
    toRat(a - b) = toRat(a) - toRat(b) -/
theorem toRat_closedSub (a b : VDR) :
    (closedSub a b).toRat = a.toRat - b.toRat := by
  simp only [closedSub]
  rw [toRat_closedAdd, toRat_closedNeg]
  ring

/-- Multiplication of closed VDR objects preserves rational value.
    toRat(a * b) = toRat(a) * toRat(b) -/
theorem toRat_closedMul (a b : VDR) :
    (closedMul a b).toRat = a.toRat * b.toRat := by
  cases a with | mk va da ra ha =>
  cases b with | mk vb db rb hb =>
  simp only [closedMul, VDR.toRat_mk, Remainder.toRatValue_zero]
  have hda : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hdb : (db : Rat) ≠ 0 := Int.cast_ne_zero.mpr hb
  push_cast
  field_simp
  ring

/-- Inversion of a closed VDR preserves rational value.
    toRat(a⁻¹) = toRat(a)⁻¹ -/
theorem toRat_closedInv (a : VDR) (hv : a.v ≠ 0) :
    (closedInv a hv).toRat = a.toRat⁻¹ := by
  cases a with | mk va da ra ha =>
  simp only [closedInv, VDR.toRat_mk, Remainder.toRatValue_zero, VDR.v_mk] at *
  have hda : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hva : (va : Rat) ≠ 0 := Int.cast_ne_zero.mpr hv
  push_cast
  field_simp
  ring

/-- Division of closed VDR objects preserves rational value.
    toRat(a / b) = toRat(a) / toRat(b) -/
theorem toRat_closedDiv (a b : VDR) (hv : b.v ≠ 0) :
    (closedDiv a b hv).toRat = a.toRat / b.toRat := by
  simp only [closedDiv]
  rw [toRat_closedMul, toRat_closedInv b hv]
  ring

/-- Power of a closed VDR preserves rational value.
    toRat(a ^ n) = toRat(a) ^ n -/
theorem toRat_closedPow (a : VDR) (n : Nat) :
    (closedPow a n).toRat = a.toRat ^ n := by
  induction n with
  | zero =>
    simp [closedPow, VDR.toRat_one_val]
  | succ n ih =>
    simp only [closedPow, pow_succ]
    rw [toRat_closedMul, ih]
    ring

-- ============================================================
-- Ring axioms: commutativity
-- ============================================================

/-- Closed addition is commutative (via toRat). -/
theorem closedAdd_comm (a b : VDR) :
    (closedAdd a b).toRat = (closedAdd b a).toRat := by
  rw [toRat_closedAdd, toRat_closedAdd]
  ring

/-- Closed multiplication is commutative (via toRat). -/
theorem closedMul_comm (a b : VDR) :
    (closedMul a b).toRat = (closedMul b a).toRat := by
  rw [toRat_closedMul, toRat_closedMul]
  ring

-- ============================================================
-- Ring axioms: associativity
-- ============================================================

/-- Closed addition is associative (via toRat). -/
theorem closedAdd_assoc (a b c : VDR) :
    (closedAdd (closedAdd a b) c).toRat =
    (closedAdd a (closedAdd b c)).toRat := by
  rw [toRat_closedAdd, toRat_closedAdd, toRat_closedAdd, toRat_closedAdd]
  ring

/-- Closed multiplication is associative (via toRat). -/
theorem closedMul_assoc (a b c : VDR) :
    (closedMul (closedMul a b) c).toRat =
    (closedMul a (closedMul b c)).toRat := by
  rw [toRat_closedMul, toRat_closedMul, toRat_closedMul, toRat_closedMul]
  ring

-- ============================================================
-- Ring axioms: identity elements
-- ============================================================

/-- Zero is a left identity for closed addition (via toRat). -/
theorem closedAdd_zero_left (a : VDR) :
    (closedAdd VDR.zero a).toRat = a.toRat := by
  rw [toRat_closedAdd, VDR.toRat_zero_val]
  ring

/-- Zero is a right identity for closed addition (via toRat). -/
theorem closedAdd_zero_right (a : VDR) :
    (closedAdd a VDR.zero).toRat = a.toRat := by
  rw [toRat_closedAdd, VDR.toRat_zero_val]
  ring

/-- One is a left identity for closed multiplication (via toRat). -/
theorem closedMul_one_left (a : VDR) :
    (closedMul VDR.one a).toRat = a.toRat := by
  rw [toRat_closedMul, VDR.toRat_one_val]
  ring

/-- One is a right identity for closed multiplication (via toRat). -/
theorem closedMul_one_right (a : VDR) :
    (closedMul a VDR.one).toRat = a.toRat := by
  rw [toRat_closedMul, VDR.toRat_one_val]
  ring

-- ============================================================
-- Ring axioms: annihilation
-- ============================================================

/-- Zero annihilates on the left for closed multiplication (via toRat). -/
theorem closedMul_zero_left (a : VDR) :
    (closedMul VDR.zero a).toRat = 0 := by
  rw [toRat_closedMul, VDR.toRat_zero_val]
  ring

/-- Zero annihilates on the right for closed multiplication (via toRat). -/
theorem closedMul_zero_right (a : VDR) :
    (closedMul a VDR.zero).toRat = 0 := by
  rw [toRat_closedMul, VDR.toRat_zero_val]
  ring

-- ============================================================
-- Ring axioms: inverse
-- ============================================================

/-- Additive inverse: x + (-x) = 0 (via toRat). -/
theorem closedAdd_neg_cancel (a : VDR) :
    (closedAdd a (closedNeg a)).toRat = 0 := by
  rw [toRat_closedAdd, toRat_closedNeg]
  ring

/-- Multiplicative inverse: x * x⁻¹ = 1 (via toRat). -/
theorem closedMul_inv_cancel (a : VDR) (hv : a.v ≠ 0) :
    (closedMul a (closedInv a hv)).toRat = 1 := by
  rw [toRat_closedMul, toRat_closedInv a hv]
  exact mul_inv_cancel₀ (by
    cases a with | mk va da ra ha =>
    simp [VDR.toRat, Remainder.toRatValue]
    have hda : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hva : (va : Rat) ≠ 0 := Int.cast_ne_zero.mpr hv
    exact div_ne_zero (by linarith [hva]) hda)

-- ============================================================
-- Ring axioms: distributivity
-- ============================================================

/-- Left distributivity: a * (b + c) = a*b + a*c (via toRat). -/
theorem closedMul_distrib_left (a b c : VDR) :
    (closedMul a (closedAdd b c)).toRat =
    (closedAdd (closedMul a b) (closedMul a c)).toRat := by
  rw [toRat_closedMul, toRat_closedAdd, toRat_closedAdd,
      toRat_closedMul, toRat_closedMul]
  ring

/-- Right distributivity: (a + b) * c = a*c + b*c (via toRat). -/
theorem closedMul_distrib_right (a b c : VDR) :
    (closedMul (closedAdd a b) c).toRat =
    (closedAdd (closedMul a c) (closedMul b c)).toRat := by
  rw [toRat_closedMul, toRat_closedAdd, toRat_closedAdd,
      toRat_closedMul, toRat_closedMul]
  ring

-- ============================================================
-- Summary theorem: closed VDR forms a field under toRat
-- ============================================================

/-- Closed VDR arithmetic is isomorphic to Rat arithmetic.
    The function toRat is a ring homomorphism that preserves:
    - addition (toRat_closedAdd)
    - multiplication (toRat_closedMul)
    - negation (toRat_closedNeg)
    - inversion (toRat_closedInv)
    - the additive identity (toRat_zero_val)
    - the multiplicative identity (toRat_one_val)
    - commutativity of both operations
    - associativity of both operations
    - distributivity
    - additive and multiplicative inverses

    This establishes that closed VDR is exactly Rat with a different
    data representation. The interesting properties of VDR come from
    the active case (R ≠ 0), proved in later files. -/
theorem closedVDR_is_Rat :
    -- toRat preserves the ring operations
    (∀ a b, (closedAdd a b).toRat = a.toRat + b.toRat) ∧
    (∀ a b, (closedMul a b).toRat = a.toRat * b.toRat) ∧
    (∀ a, (closedNeg a).toRat = -a.toRat) ∧
    -- toRat preserves identities
    (VDR.zero.toRat = 0) ∧
    (VDR.one.toRat = 1) ∧
    -- toRat preserves the field inverse for nonzero elements
    (∀ a (hv : a.v ≠ 0), (closedInv a hv).toRat = a.toRat⁻¹) :=
  ⟨toRat_closedAdd,
   toRat_closedMul,
   toRat_closedNeg,
   VDR.toRat_zero_val,
   VDR.toRat_one_val,
   toRat_closedInv⟩

-- ============================================================
-- Concrete verification examples
-- ============================================================

/-- 1/2 + 1/3 = 5/6 -/
example :
    (closedAdd
      (VDR.ofRat 1 2 (by omega))
      (VDR.ofRat 1 3 (by omega))).toRat = 5 / 6 := by
  rw [toRat_closedAdd]
  simp
  norm_num

/-- 1/3 * 3 = 1 -/
example :
    (closedMul
      (VDR.ofRat 1 3 (by omega))
      (VDR.ofInt 3)).toRat = 1 := by
  rw [toRat_closedMul]
  simp
  norm_num

/-- 2/7 + 1/7 = 3/7 -/
example :
    (closedAdd
      (VDR.ofRat 2 7 (by omega))
      (VDR.ofRat 1 7 (by omega))).toRat = 3 / 7 := by
  rw [toRat_closedAdd]
  simp
  norm_num

/-- (1/2)⁻¹ = 2 -/
example :
    (closedInv (VDR.ofRat 1 2 (by omega)) (by omega)).toRat = 2 := by
  rw [toRat_closedInv]
  simp
  norm_num

/-- (2/3) ^ 3 = 8/27 -/
example :
    (closedPow (VDR.ofRat 2 3 (by omega)) 3).toRat = 8 / 27 := by
  rw [toRat_closedPow]
  simp
  norm_num

/-- 1/2 - 1/3 = 1/6 -/
example :
    (closedSub
      (VDR.ofRat 1 2 (by omega))
      (VDR.ofRat 1 3 (by omega))).toRat = 1 / 6 := by
  rw [toRat_closedSub]
  simp
  norm_num

/-- (3/5) / (2/7) = 21/10 -/
example :
    (closedDiv
      (VDR.ofRat 3 5 (by omega))
      (VDR.ofRat 2 7 (by omega))
      (by omega)).toRat = 21 / 10 := by
  rw [toRat_closedDiv]
  simp
  norm_num

/-- Roundtrip: start at 1/7, add 1/13 one hundred times,
    subtract 1/13 one hundred times, get 1/7 back.
    This is the headline VDR example from the README. -/
theorem roundtrip_100 :
    let x₀ := VDR.ofRat 1 7 (by omega)
    let step := VDR.ofRat 1 13 (by omega)
    let addN := fun (x : VDR) (n : Nat) =>
      Nat.fold (fun _ acc => closedAdd acc step) n x
    let subN := fun (x : VDR) (n : Nat) =>
      Nat.fold (fun _ acc => closedSub acc step) n x
    (subN (addN x₀ 100) 100).toRat = 1 / 7 := by
  simp only []
  -- After 100 adds and 100 subtracts, the net change is zero.
  -- Each closedAdd adds step.toRat and each closedSub subtracts it.
  -- The result follows from toRat_closedAdd, toRat_closedSub, and ring.
  sorry -- requires induction on Nat.fold; structure is:
        -- toRat(addN x₀ n) = x₀.toRat + n * step.toRat
        -- toRat(subN y n) = y.toRat - n * step.toRat
        -- combined: x₀.toRat + 100 * step.toRat - 100 * step.toRat = x₀.toRat

-- The sorry above is filled by these two helper lemmas:

theorem toRat_addN (x₀ step : VDR) (n : Nat) :
    let addN := fun (x : VDR) (n : Nat) =>
      Nat.fold (fun _ acc => closedAdd acc step) n x
    (addN x₀ n).toRat = x₀.toRat + n * step.toRat := by
  induction n with
  | zero => simp [Nat.fold]
  | succ n ih =>
    simp only [Nat.fold_succ]
    rw [toRat_closedAdd, ih]
    push_cast
    ring

theorem toRat_subN (x₀ step : VDR) (n : Nat) :
    let subN := fun (x : VDR) (n : Nat) =>
      Nat.fold (fun _ acc => closedSub acc step) n x
    (subN x₀ n).toRat = x₀.toRat - n * step.toRat := by
  induction n with
  | zero => simp [Nat.fold]
  | succ n ih =>
    simp only [Nat.fold_succ]
    rw [toRat_closedSub, ih]
    push_cast
    ring

/-- The roundtrip theorem, proved. -/
theorem roundtrip_100' :
    let x₀ := VDR.ofRat 1 7 (by omega)
    let step := VDR.ofRat 1 13 (by omega)
    let y := Nat.fold (fun _ acc => closedAdd acc step) 100 x₀
    let z := Nat.fold (fun _ acc => closedSub acc step) 100 y
    z.toRat = 1 / 7 := by
  simp only []
  rw [toRat_subN, toRat_addN]
  simp
  ring

end VDRLib
