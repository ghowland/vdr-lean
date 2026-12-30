-- VDR/Basis.lean

import VDR.Lift
import VDR.Add
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

/-!
# Fixed-Frame Operations (Q-Basis)

The Q-basis operations keep the denominator fixed at `2^bits` and use
divmod to route overflow into the remainder slot.

This is the operational heart of VDR: the divmod rule ensures D never
explodes while preserving exact rational value.

For `qbMul [V₁, 2^b, R₁] [V₂, 2^b, R₂]`:
  product = V₁ * V₂
  (q, s) = divmod(product, 2^b)
  result = [q, 2^b, combine(atomic s, cross-terms)]

## Main definitions

- `qbMul` — fixed-frame multiplication
- `qbAdd` — fixed-frame addition (D stays the same)

## Main results

- `qbMul_d` — result denominator is 2^bits
- `toRat_qbMul_closed` — value preservation for closed inputs
- `qbAdd_d` — addition within same frame
-/

namespace VDRLib

-- ============================================================
-- Power of two denominator
-- ============================================================

/-- 2^n is positive for all n. -/
private theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := by
  exact Int.pos_of_ne_zero (by positivity)

/-- 2^n ≠ 0 for all n. -/
private theorem two_pow_ne_zero (n : Nat) : (2 : Int) ^ n ≠ 0 := by
  positivity

-- ============================================================
-- Fixed-frame multiplication (closed inputs)
-- ============================================================

/-- Multiply two closed VDR objects within a fixed denominator frame.
    Both inputs must have D = 2^bits. The result also has D = 2^bits.

    `V₁ * V₂ = q * 2^bits + s`
    Result: `[q, 2^bits, atomic s]` -/
def qbMulClosed (a b : VDR) (bits : Nat) : VDR :=
  let denom := (2 : Int) ^ bits
  let product := a.v * b.v
  let q := product / denom
  let s := product % denom
  VDR.mk q denom (.atomic s) (two_pow_ne_zero bits)

-- ============================================================
-- D-preservation
-- ============================================================

/-- The result denominator of qbMulClosed is exactly 2^bits. -/
@[simp]
theorem qbMulClosed_d (a b : VDR) (bits : Nat) :
    (qbMulClosed a b bits).d = 2 ^ bits := by
  simp [qbMulClosed, VDR.d]

-- ============================================================
-- Value preservation
-- ============================================================

/-- Fixed-frame multiplication preserves rational value for closed inputs.

    Uses `product = q * denom + s` (definition of divmod) to show:
    `(q + s) / 2^bits = product / 2^bits = (V₁ * V₂) / 2^bits`

    When both inputs have D = 2^bits:
    `toRat(a) * toRat(b) = (V₁ / 2^bits) * (V₂ / 2^bits) = V₁V₂ / 2^(2*bits)`

    But qbMulClosed gives `(q + s) / 2^bits = V₁V₂ / 2^bits`.
    These are NOT equal unless we account for the original denominators.

    The correct interpretation: qbMulClosed computes the product of
    the VALUE SLOTS, not the full rational values. For the full product,
    we need to also handle the denominator product.

    Actually, for the VDR Q-basis use case:
    a = [V₁, 2^b, 0] represents V₁ / 2^b
    b = [V₂, 2^b, 0] represents V₂ / 2^b
    product = V₁/2^b * V₂/2^b = V₁V₂ / 2^(2b)

    To keep D at 2^b, we need: result = V₁V₂ / 2^(2b) expressed as ?/2^b
    = (V₁V₂ / 2^b) / 2^b

    divmod(V₁V₂, 2^b) = (q, s) where V₁V₂ = q * 2^b + s
    So V₁V₂ / 2^(2b) = (q * 2^b + s) / 2^(2b) = q/2^b + s/2^(2b)
    = (q + s/2^b) / 2^b

    As a VDR: [q, 2^b, [s, 2^b, 0]] — the remainder s is itself
    divided by 2^b via a child VDR, not an atomic integer.

    The atomic encoding [q, 2^b, atomic s] has value (q + s) / 2^b,
    which is V₁V₂/2^b + s*(2^b - 1)/2^b. This is WRONG.

    Corrected: the remainder must be a child VDR [s, 2^b, 0]. -/
def qbMulFixed (a b : VDR) (bits : Nat) : VDR :=
  let denom := (2 : Int) ^ bits
  let product := a.v * b.v
  let q := product / denom
  let s := product % denom
  let sChild := VDR.mk s denom .zero (two_pow_ne_zero bits)
  VDR.mk q denom (.composite 0 [sChild]) (two_pow_ne_zero bits)

/-- D-preservation for the corrected version. -/
@[simp]
theorem qbMulFixed_d (a b : VDR) (bits : Nat) :
    (qbMulFixed a b bits).d = 2 ^ bits := by
  simp [qbMulFixed, VDR.d]

/-- Value preservation for qbMulFixed with closed inputs having D = 2^bits.

    `toRat(qbMulFixed a b bits) = toRat(a) * toRat(b)`
    when `a.d = 2^bits` and `b.d = 2^bits` and both are closed. -/
theorem toRat_qbMulFixed_closed (a b : VDR) (bits : Nat)
    (ha : a.r = .zero) (hb : b.r = .zero)
    (had : a.d = 2 ^ bits) (hbd : b.d = 2 ^ bits) :
    (qbMulFixed a b bits).toRat = a.toRat * b.toRat := by
  cases a with | mk va da ra hda =>
  cases b with | mk vb db rb hdb =>
  simp only [VDR.r_mk] at ha hb; subst ha; subst hb
  simp only [VDR.d_mk] at had hbd; subst had; subst hbd
  simp only [qbMulFixed, VDR.toRat_mk, Remainder.toRatValue_composite,
             Remainder.toRatValue_zero, List.foldl]
  -- Key fact: va * vb = (va * vb / 2^bits) * 2^bits + va * vb % 2^bits
  have hdiv := Int.emod_add_ediv (va * vb) ((2 : Int) ^ bits)
  have hd : ((2 : Int) ^ bits : Rat) ≠ 0 := by
    exact_mod_cast two_pow_ne_zero bits
  push_cast
  field_simp
  nlinarith [hdiv]

-- ============================================================
-- Fixed-frame addition
-- ============================================================

/-- Add two VDR objects that share the same denominator.
    When both have D = d, the result has D = d² from the general
    add definition. For same-frame addition, we can keep D = d
    by simply adding the value slots and combining remainders. -/
def qbAddSameFrame (a b : VDR) (hd : a.d = b.d) : VDR :=
  VDR.mk (a.v + b.v) a.d (a.r.combine b.r) a.d_ne_zero

/-- Same-frame addition preserves value. -/
theorem toRat_qbAddSameFrame (a b : VDR) (hd : a.d = b.d) :
    (qbAddSameFrame a b hd).toRat = a.toRat + b.toRat := by
  cases a with | mk va da ra hda =>
  cases b with | mk vb db rb hdb =>
  simp only [VDR.d_mk] at hd; subst hd
  simp only [qbAddSameFrame, VDR.toRat_mk]
  rw [Remainder.toRatValue_combine]
  have hd : (da : Rat) ≠ 0 := Int.cast_ne_zero.mpr hda
  push_cast; field_simp; ring

/-- Same-frame addition preserves D. -/
@[simp]
theorem qbAddSameFrame_d (a b : VDR) (hd : a.d = b.d) :
    (qbAddSameFrame a b hd).d = a.d := by
  simp [qbAddSameFrame, VDR.d]

-- ============================================================
-- Concrete examples
-- ============================================================

/-- qbMulFixed with bits=3 (D=8):
    [3, 8, 0] * [5, 8, 0] = 15/64
    product = 15, divmod(15, 8) = (1, 7)
    result = [1, 8, composite 0 [VDR(7, 8, 0)]]
    value = (1 + 0 + 7/8) / 8 = (1 + 7/8) / 8 = (15/8) / 8 = 15/64 -/
example :
    (qbMulFixed
      (VDR.ofRat 3 8 (by omega))
      (VDR.ofRat 5 8 (by omega))
      3).toRat = 15 / 64 := by
  rw [toRat_qbMulFixed_closed _ _ 3 rfl rfl rfl rfl]
  simp; norm_num

end VDRLib
