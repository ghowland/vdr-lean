-- VDR/MulProof.lean

import VDR.Mul
import Mathlib.Tactic

/-!
# Additional Multiplication Proofs

Supplementary theorems about VDR multiplication. The core theorem
`toRat_mul_closed` and `toRat_mul_atomic` are in Mul.lean.

This file proves interaction laws between multiplication, addition,
and negation for the cases where multiplication is fully verified.

## Main results

- `mul_neg_toRat` — a * neg(b) = neg(a * b) for closed inputs
- `neg_mul_toRat` — neg(a) * b = neg(a * b) for closed inputs
- `mul_sub_distrib` — a * (b - c) = a*b - a*c for closed inputs
- `square_toRat` — a * a = a^2 for closed inputs

## Status of composite multiplication

The composite-composite case of mulCrossTerms drops the child-child
cross product term. This means `toRat_mul` for two composite-remainder
inputs is NOT proved. The two sorry markers in Mul.lean document where
the proof is incomplete.

To complete the proof, mulCrossTerms needs a recursive remainder
multiplication that preserves value. This is straightforward in
principle (flatten both to Rat, multiply, re-encode) but the
re-encoding step requires a noncomputable function in Lean because
it goes from Rat back to Remainder.

An alternative: define VDR.mul via a noncomputable path that uses
toRat directly, prove it correct by definition, then show the
computable implementation agrees with it.
-/

namespace VDRLib

-- ============================================================
-- Multiplication with negation (closed)
-- ============================================================

/-- `a * neg(b) = neg(a * b)` for closed inputs. -/
theorem mul_neg_closed (a b : VDR)
    (ha : a.r = .zero) (hb : b.r = .zero) :
    (a.mul b.neg).toRat = -(a.mul b).toRat := by
  have hbn : b.neg.r = .zero := by
    cases b with | mk v d r h =>
    simp [VDR.neg, VDR.r] at hb ⊢
    simp [Remainder.negate, hb]
  rw [toRat_mul_closed a b.neg ha hbn,
      toRat_mul_closed a b ha hb,
      toRat_neg]
  ring

/-- `neg(a) * b = neg(a * b)` for closed inputs. -/
theorem neg_mul_closed (a b : VDR)
    (ha : a.r = .zero) (hb : b.r = .zero) :
    (a.neg.mul b).toRat = -(a.mul b).toRat := by
  have han : a.neg.r = .zero := by
    cases a with | mk v d r h =>
    simp [VDR.neg, VDR.r] at ha ⊢
    simp [Remainder.negate, ha]
  rw [toRat_mul_closed a.neg b han hb,
      toRat_mul_closed a b ha hb,
      toRat_neg]
  ring

/-- `neg(a) * neg(b) = a * b` for closed inputs. -/
theorem neg_mul_neg_closed (a b : VDR)
    (ha : a.r = .zero) (hb : b.r = .zero) :
    (a.neg.mul b.neg).toRat = (a.mul b).toRat := by
  have han : a.neg.r = .zero := by
    cases a; simp [VDR.neg, VDR.r, Remainder.negate, ha] at *; exact ha
  have hbn : b.neg.r = .zero := by
    cases b; simp [VDR.neg, VDR.r, Remainder.negate, hb] at *; exact hb
  rw [toRat_mul_closed a.neg b.neg han hbn,
      toRat_mul_closed a b ha hb,
      toRat_neg, toRat_neg]
  ring

-- ============================================================
-- Distributivity with subtraction (closed)
-- ============================================================

/-- Left distributivity over subtraction for closed inputs.
    `a * (b - c) = a*b - a*c` -/
theorem mul_sub_distrib_closed (a b c : VDR)
    (ha : a.r = .zero) (hb : b.r = .zero) (hc : c.r = .zero) :
    (a.mul (b.sub c)).toRat =
    ((a.mul b).sub (a.mul c)).toRat := by
  rw [toRat_sub]
  simp only [VDR.sub]
  rw [toRat_add, toRat_neg]
  have hbc_neg : c.neg.r = .zero := by
    cases c; simp [VDR.neg, VDR.r, Remainder.negate, hc] at *; exact hc
  have hbc : (b.add c.neg).r = .zero := by
    simp [VDR.add, VDR.r, Remainder.lift, Remainder.combine, hb, hbc_neg]
  rw [toRat_mul_closed a _ ha hbc,
      toRat_add, toRat_neg,
      toRat_mul_closed a b ha hb,
      toRat_mul_closed a c ha hc]
  ring

-- ============================================================
-- Square
-- ============================================================

/-- `a * a = a^2` for closed inputs. -/
theorem square_closed (a : VDR) (ha : a.r = .zero) :
    (a.mul a).toRat = a.toRat ^ 2 := by
  rw [toRat_mul_closed a a ha ha]
  ring

-- ============================================================
-- Multiplication by integer
-- ============================================================

/-- Multiplying by an integer VDR scales the value. -/
theorem mul_ofInt_closed (a : VDR) (n : Int) (ha : a.r = .zero) :
    (a.mul (VDR.ofInt n)).toRat = a.toRat * (n : Rat) := by
  rw [toRat_mul_closed a (VDR.ofInt n) ha rfl, VDR.toRat_ofInt]

/-- Multiplying by 2 doubles the value. -/
theorem mul_two_closed (a : VDR) (ha : a.r = .zero) :
    (a.mul (VDR.ofInt 2)).toRat = 2 * a.toRat := by
  rw [mul_ofInt_closed a 2 ha]; ring

-- ============================================================
-- Summary: multiplicative structure for closed VDR
-- ============================================================

/-- Closed VDR multiplication forms a commutative monoid under toRat,
    and distributes over addition. Combined with the additive group
    from AddProof.lean, closed VDR forms a commutative ring. -/
theorem closed_vdr_ring :
    -- Multiplicative commutativity
    (∀ a b : VDR, a.r = .zero → b.r = .zero →
      (a.mul b).toRat = (b.mul a).toRat) ∧
    -- Multiplicative associativity
    (∀ a b c : VDR, a.r = .zero → b.r = .zero → c.r = .zero →
      ((a.mul b).mul c).toRat = (a.mul (b.mul c)).toRat) ∧
    -- Multiplicative identity
    (∀ a : VDR, a.r = .zero →
      (VDR.one.mul a).toRat = a.toRat) ∧
    -- Left distributivity
    (∀ a b c : VDR, a.r = .zero → b.r = .zero → c.r = .zero →
      (a.mul (b.add c)).toRat = ((a.mul b).add (a.mul c)).toRat) ∧
    -- Zero annihilation
    (∀ a : VDR, (VDR.zero.mul a).toRat = 0) :=
  ⟨fun a b ha hb => mul_comm_closed a b ha hb,
   fun a b c ha hb hc => mul_assoc_closed a b c ha hb hc,
   fun a ha => mul_one_left_closed a ha,
   fun a b c ha hb hc => mul_distrib_left_closed a b c ha hb hc,
   fun a => mul_zero_left a⟩

end VDRLib
