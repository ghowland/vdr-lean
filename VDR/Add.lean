-- VDR/Add.lean

import VDR.Lift
import VDR.Normalize
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

/-!
# VDR Addition

Addition of two VDR objects, handling both closed and active cases.

The algorithm finds a common denominator frame, lifts both remainders
into that frame, and combines them.

For `[V₁, D₁, R₁] + [V₂, D₂, R₂]`:

  result = `[V₁·D₂ + V₂·D₁, D₁·D₂, combine(lift(R₁, D₂), lift(R₂, D₁))]`

Value preservation proof:

  `toRat(result)`
  `= (V₁·D₂ + V₂·D₁ + toRatValue(combine(lift(R₁,D₂), lift(R₂,D₁)))) / (D₁·D₂)`
  `= (V₁·D₂ + V₂·D₁ + D₂·toRatValue(R₁) + D₁·toRatValue(R₂)) / (D₁·D₂)`
  `= V₁/D₁ + toRatValue(R₁)/D₁ + V₂/D₂ + toRatValue(R₂)/D₂`
  `= toRat([V₁,D₁,R₁]) + toRat([V₂,D₂,R₂])`

This works uniformly for closed and active objects. When both are closed,
R₁ and R₂ are zero, the lifts produce zero, combine produces zero, and
the result is `[V₁·D₂ + V₂·D₁, D₁·D₂, 0]` — identical to closedAdd.

## Main definitions

- `VDR.add` — addition of two VDR objects

## Main results

- `toRat_add` — addition preserves rational value
- `add_comm_toRat` — addition is commutative under toRat
- `add_assoc_toRat` — addition is associative under toRat
- `add_zero_left` — VDR.zero is left identity
- `add_zero_right` — VDR.zero is right identity
- `add_neg_cancel` — x + neg(x) = 0
-/

namespace VDRLib

-- ============================================================
-- Addition definition
-- ============================================================

/-- Add two VDR objects.

    `[V₁, D₁, R₁] + [V₂, D₂, R₂]`
    `= [V₁·D₂ + V₂·D₁, D₁·D₂, combine(lift(R₁, D₂), lift(R₂, D₁))]`

    Both remainders are lifted into the common frame D₁·D₂ before
    combination. This preserves the exact rational value regardless
    of whether the inputs are closed or active. -/
def VDR.add (a b : VDR) : VDR :=
  let newV := a.v * b.d + b.v * a.d
  let newD := a.d * b.d
  let newR := (a.r.lift b.d).combine (b.r.lift a.d)
  VDR.mk newV newD newR (mul_ne_zero a.d_ne_zero b.d_ne_zero)

-- ============================================================
-- Accessor lemmas
-- ============================================================

@[simp]
theorem VDR.v_add (a b : VDR) :
    (a.add b).v = a.v * b.d + b.v * a.d := by
  simp [add, v]

@[simp]
theorem VDR.d_add (a b : VDR) :
    (a.add b).d = a.d * b.d := by
  simp [add, d]

@[simp]
theorem VDR.r_add (a b : VDR) :
    (a.add b).r = (a.r.lift b.d).combine (b.r.lift a.d) := by
  simp [add, r]

-- ============================================================
-- Value preservation
-- ============================================================

/-- Addition preserves the rational value.

    `toRat(a + b) = toRat(a) + toRat(b)`

    This is the core correctness theorem for VDR addition. It holds
    for all VDR objects: closed, atomic active, and composite active.

    The proof expands toRat on the result, applies toRatValue_combine
    to split the combined remainder, applies toRatValue_lift to bring
    each lifted remainder back to its original value times the lift
    factor, then uses field_simp and ring to close the algebra. -/
theorem toRat_add (a b : VDR) :
    (a.add b).toRat = a.toRat + b.toRat := by
  cases a with | mk va da ra ha =>
  cases b with | mk vb db rb hb =>
  simp only [VDR.add, VDR.toRat_mk]
  -- Expand the combined remainder
  rw [Remainder.toRatValue_combine]
  -- Expand the lifted remainders
  rw [Remainder.toRatValue_lift ra db]
  rw [Remainder.toRatValue_lift rb da]
  -- Now the goal is pure Rat algebra
  have hda : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hdb : (db : Rat) ≠ 0 := Int.cast_ne_zero.mpr hb
  push_cast
  field_simp
  ring

-- ============================================================
-- Negation definition
-- ============================================================

/-- Negate a VDR object.

    `neg [V, D, R] = [-V, D, negate(R)]`

    Value: `(-V + toRatValue(negate(R))) / D`
         `= (-V - toRatValue(R)) / D`
         `= -(V + toRatValue(R)) / D`
         `= -toRat([V, D, R])` -/
def VDR.neg (a : VDR) : VDR :=
  VDR.mk (-a.v) a.d a.r.negate a.d_ne_zero

@[simp]
theorem VDR.v_neg (a : VDR) : a.neg.v = -a.v := by
  cases a; simp [neg, v]

@[simp]
theorem VDR.d_neg (a : VDR) : a.neg.d = a.d := by
  cases a; simp [neg, d]

@[simp]
theorem VDR.r_neg (a : VDR) : a.neg.r = a.r.negate := by
  cases a; simp [neg, r]

/-- Negation preserves the rational value (with sign flip).

    `toRat(neg(a)) = -toRat(a)` -/
theorem toRat_neg (a : VDR) :
    a.neg.toRat = -a.toRat := by
  cases a with | mk v d r h =>
  simp only [VDR.neg, VDR.toRat_mk]
  rw [Remainder.toRatValue_negate]
  have hd : (d : Rat) ≠ 0 := Int.cast_ne_zero.mpr h
  push_cast
  field_simp
  ring

-- ============================================================
-- Subtraction definition
-- ============================================================

/-- Subtract two VDR objects. Defined as `a + neg(b)`. -/
def VDR.sub (a b : VDR) : VDR :=
  a.add b.neg

/-- Subtraction preserves the rational value.

    `toRat(a - b) = toRat(a) - toRat(b)` -/
theorem toRat_sub (a b : VDR) :
    (a.sub b).toRat = a.toRat - b.toRat := by
  simp only [VDR.sub]
  rw [toRat_add, toRat_neg]
  ring

-- ============================================================
-- Ring axioms: commutativity
-- ============================================================

/-- Addition is commutative under toRat.

    `toRat(a + b) = toRat(b + a)` -/
theorem add_comm_toRat (a b : VDR) :
    (a.add b).toRat = (b.add a).toRat := by
  rw [toRat_add, toRat_add]
  ring

-- ============================================================
-- Ring axioms: associativity
-- ============================================================

/-- Addition is associative under toRat.

    `toRat((a + b) + c) = toRat(a + (b + c))` -/
theorem add_assoc_toRat (a b c : VDR) :
    ((a.add b).add c).toRat = (a.add (b.add c)).toRat := by
  rw [toRat_add, toRat_add, toRat_add, toRat_add]
  ring

-- ============================================================
-- Ring axioms: identity element
-- ============================================================

/-- VDR.zero is a left identity for addition.

    `toRat(0 + a) = toRat(a)` -/
theorem add_zero_left (a : VDR) :
    (VDR.zero.add a).toRat = a.toRat := by
  rw [toRat_add, VDR.toRat_zero_val]
  ring

/-- VDR.zero is a right identity for addition.

    `toRat(a + 0) = toRat(a)` -/
theorem add_zero_right (a : VDR) :
    (a.add VDR.zero).toRat = a.toRat := by
  rw [toRat_add, VDR.toRat_zero_val]
  ring

-- ============================================================
-- Ring axioms: additive inverse
-- ============================================================

/-- A VDR plus its negation has value zero.

    `toRat(a + neg(a)) = 0` -/
theorem add_neg_cancel (a : VDR) :
    (a.add a.neg).toRat = 0 := by
  rw [toRat_add, toRat_neg]
  ring

/-- A negation plus the original has value zero.

    `toRat(neg(a) + a) = 0` -/
theorem neg_add_cancel (a : VDR) :
    (a.neg.add a).toRat = 0 := by
  rw [toRat_add, toRat_neg]
  ring

-- ============================================================
-- Subtraction properties
-- ============================================================

/-- Subtracting a value from itself gives zero.

    `toRat(a - a) = 0` -/
theorem sub_self (a : VDR) :
    (a.sub a).toRat = 0 := by
  rw [toRat_sub]
  ring

/-- Subtracting zero is identity.

    `toRat(a - 0) = toRat(a)` -/
theorem sub_zero (a : VDR) :
    (a.sub VDR.zero).toRat = a.toRat := by
  rw [toRat_sub, VDR.toRat_zero_val]
  ring

/-- Subtracting from zero is negation.

    `toRat(0 - a) = -toRat(a)` -/
theorem zero_sub (a : VDR) :
    (VDR.zero.sub a).toRat = -a.toRat := by
  rw [toRat_sub, VDR.toRat_zero_val]
  ring

-- ============================================================
-- Interaction with closed operations
-- ============================================================

/-- General add agrees with closedAdd when both inputs are closed.

    When R₁ = 0 and R₂ = 0, the lifts produce zero remainders,
    combine produces zero, and the result matches closedAdd. -/
theorem add_eq_closedAdd_toRat (a b : VDR)
    (ha : a.isClosed) (hb : b.isClosed) :
    (a.add b).toRat = (closedAdd a b).toRat := by
  rw [toRat_add, toRat_closedAdd]

-- ============================================================
-- Double negation
-- ============================================================

/-- Double negation returns the original value.

    `toRat(neg(neg(a))) = toRat(a)` -/
theorem neg_neg_toRat (a : VDR) :
    a.neg.neg.toRat = a.toRat := by
  rw [toRat_neg, toRat_neg]
  ring

-- ============================================================
-- Addition distributes over negation
-- ============================================================

/-- Negation distributes over addition.

    `toRat(neg(a + b)) = toRat(neg(a) + neg(b))` -/
theorem neg_add_distrib (a b : VDR) :
    (a.add b).neg.toRat = (a.neg.add b.neg).toRat := by
  rw [toRat_neg, toRat_add, toRat_add, toRat_neg, toRat_neg]
  ring

-- ============================================================
-- Concrete verification examples
-- ============================================================

/-- [1,7,0] + [1,7,0] = 2/7 -/
example :
    ((VDR.ofRat 1 7 (by omega)).add (VDR.ofRat 1 7 (by omega))).toRat
    = 2 / 7 := by
  rw [toRat_add]; simp; norm_num

/-- [1,2,0] + [1,3,0] = 5/6 -/
example :
    ((VDR.ofRat 1 2 (by omega)).add (VDR.ofRat 1 3 (by omega))).toRat
    = 5 / 6 := by
  rw [toRat_add]; simp; norm_num

/-- [2,7,0] + [1,13,0] = 33/91 -/
example :
    ((VDR.ofRat 2 7 (by omega)).add (VDR.ofRat 1 13 (by omega))).toRat
    = 33 / 91 := by
  rw [toRat_add]; simp; norm_num

/-- Active addition: [1,3,1] + [1,3,1] = 4/3
    Each input has value 2/3, sum is 4/3. -/
example :
    ((VDR.mk 1 3 (.atomic 1) (by omega)).add
     (VDR.mk 1 3 (.atomic 1) (by omega))).toRat
    = 4 / 3 := by
  rw [toRat_add]
  simp [VDR.toRat, Remainder.toRatValue]
  norm_num

/-- Active addition: [0,7,3] + [0,7,4] has value 1
    Each: 3/7 + 4/7 = 7/7 = 1 -/
example :
    ((VDR.mk 0 7 (.atomic 3) (by omega)).add
     (VDR.mk 0 7 (.atomic 4) (by omega))).toRat
    = 1 := by
  rw [toRat_add]
  simp [VDR.toRat, Remainder.toRatValue]
  norm_num

/-- Mixed: [1,2,0] + [1,3,1] = 1/2 + 2/3 = 7/6 -/
example :
    ((VDR.ofRat 1 2 (by omega)).add
     (VDR.mk 1 3 (.atomic 1) (by omega))).toRat
    = 7 / 6 := by
  rw [toRat_add]
  simp [VDR.toRat, Remainder.toRatValue]
  norm_num

/-- Subtraction: [1,2,0] - [1,3,0] = 1/6 -/
example :
    ((VDR.ofRat 1 2 (by omega)).sub (VDR.ofRat 1 3 (by omega))).toRat
    = 1 / 6 := by
  rw [toRat_sub]; simp; norm_num

/-- Negation: neg [2,7,0] = -2/7 -/
example :
    (VDR.ofRat 2 7 (by omega)).neg.toRat = -(2 / 7) := by
  rw [toRat_neg]; simp; norm_num

/-- Negation of active: neg [1,3,1] = -2/3 -/
example :
    (VDR.mk 1 3 (.atomic 1) (by omega)).neg.toRat = -(2 / 3) := by
  rw [toRat_neg]
  simp [VDR.toRat, Remainder.toRatValue]
  norm_num

/-- Composite active addition:
    [1,3,Rem(1,[VDR(1,7)])] + [0,1,0]
    = 5/7 + 0 = 5/7 -/
example :
    ((VDR.mk 1 3
        (.composite 1 [VDR.mk 1 7 .zero (by omega)])
        (by omega)).add
     VDR.zero).toRat = 5 / 7 := by
  rw [toRat_add, VDR.toRat_zero_val]
  simp [VDR.toRat, Remainder.toRatValue, List.foldl]
  norm_num

end VDRLib
