-- VDR/BasisProof.lean

import VDR.Basis
import Mathlib.Tactic

/-!
# Additional Basis Proofs

Properties of fixed-frame operations: commutativity, interaction
with same-frame addition, D stability through chains.
-/

namespace VDRLib

-- ============================================================
-- Commutativity
-- ============================================================

/-- Fixed-frame multiplication is commutative (via toRat). -/
theorem qbMulFixed_comm (a b : VDR) (bits : Nat)
    (ha : a.r = .zero) (hb : b.r = .zero)
    (had : a.d = 2 ^ bits) (hbd : b.d = 2 ^ bits) :
    (qbMulFixed a b bits).toRat = (qbMulFixed b a bits).toRat := by
  rw [toRat_qbMulFixed_closed a b bits ha hb had hbd]
  rw [toRat_qbMulFixed_closed b a bits hb ha hbd had]
  ring

-- ============================================================
-- D stability through operation chains
-- ============================================================

/-- Two fixed-frame multiplications keep D at 2^bits. -/
theorem qbMulFixed_chain_d (a b c : VDR) (bits : Nat) :
    (qbMulFixed (qbMulFixed a b bits) c bits).d = 2 ^ bits := by
  simp

/-- Same-frame addition followed by fixed-frame multiplication keeps D. -/
theorem qbAdd_then_mul_d (a b c : VDR) (bits : Nat)
    (hd : a.d = b.d) :
    (qbMulFixed (qbAddSameFrame a b hd) c bits).d = 2 ^ bits := by
  simp

-- ============================================================
-- Distributivity within fixed frame
-- ============================================================

/-- Left distributivity within the same frame (via toRat).
    `a * (b + c) = a*b + a*c` when all have D = 2^bits. -/
theorem qbMulFixed_distrib_left (a b c : VDR) (bits : Nat)
    (ha : a.r = .zero) (hb : b.r = .zero) (hc : c.r = .zero)
    (had : a.d = 2 ^ bits) (hbd : b.d = 2 ^ bits) (hcd : c.d = 2 ^ bits) :
    (qbMulFixed a (qbAddSameFrame b c (by rw [hbd, hcd])) bits).toRat =
    ((qbMulFixed a b bits).add (qbMulFixed a c bits)).toRat := by
  -- Both sides equal toRat(a) * (toRat(b) + toRat(c))
  rw [toRat_add]
  rw [toRat_qbMulFixed_closed a b bits ha hb had hbd]
  rw [toRat_qbMulFixed_closed a c bits ha hc had hcd]
  rw [toRat_qbMulFixed_closed a (qbAddSameFrame b c _) bits ha]
  · rw [toRat_qbAddSameFrame]; ring
  · -- need (qbAddSameFrame b c _).r = .zero
    simp [qbAddSameFrame, VDR.r, Remainder.combine, hb, hc]
  · exact had
  · simp [qbAddSameFrame, VDR.d, hbd]

-- ============================================================
-- The divmod rule stated as a theorem
-- ============================================================

/-- The divmod rule: for any integer product P and frame D = 2^bits,
    the VDR `[P/D, D, composite 0 [VDR(P%D, D, 0)]]` has rational
    value `P / D²`.

    This is the fundamental encoding that qbMulFixed uses. -/
theorem divmod_encoding (p : Int) (bits : Nat) :
    let d := (2 : Int) ^ bits
    let q := p / d
    let s := p % d
    let encoded := VDR.mk q d (.composite 0 [VDR.mk s d .zero (two_pow_ne_zero bits)])
                     (two_pow_ne_zero bits)
    encoded.toRat = (p : Rat) / ((d : Rat) * (d : Rat)) := by
  simp only []
  simp [VDR.toRat_mk, Remainder.toRatValue_composite,
        Remainder.toRatValue_zero, List.foldl]
  have hdiv := Int.emod_add_ediv p ((2 : Int) ^ bits)
  have hd : ((2 : Int) ^ bits : Rat) ≠ 0 := by exact_mod_cast two_pow_ne_zero bits
  push_cast; field_simp
  nlinarith [hdiv]

end VDRLib
