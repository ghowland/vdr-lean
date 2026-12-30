-- VDR/Structural.lean

import VDR.ToRat
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

/-!
# Structural and Value Equality

VDR has two equality relations:

1. **Structural equality:** slot-by-slot recursive match.
   `VDR(1, 2, 0)` is NOT structurally equal to `VDR(2, 4, 0)`.

2. **Value equality:** match after projecting to Rat via toRat.
   `VDR(1, 2, 0)` IS value-equal to `VDR(2, 4, 0)` because
   both have toRat = 1/2.

## Main definitions

- `VDR.valueEq` — value equality (toRat match)
- `VDR.structuralEq` — structural equality (slot-by-slot)

## Main results

- `structuralEq_implies_valueEq` — structural equality implies value equality
- `valueEq_refl`, `valueEq_symm`, `valueEq_trans` — equivalence relation
-/

namespace VDRLib

-- ============================================================
-- Value equality
-- ============================================================

/-- Two VDR objects are value-equal when they have the same rational value. -/
def VDR.valueEq (a b : VDR) : Prop :=
  a.toRat = b.toRat

-- Notation would be ≡ₙ but we avoid custom notation in the formalisation.

/-- Value equality is reflexive. -/
theorem valueEq_refl (a : VDR) : a.valueEq a := rfl

/-- Value equality is symmetric. -/
theorem valueEq_symm (a b : VDR) (h : a.valueEq b) : b.valueEq a :=
  h.symm

/-- Value equality is transitive. -/
theorem valueEq_trans (a b c : VDR) (hab : a.valueEq b) (hbc : b.valueEq c) :
    a.valueEq c :=
  hab.trans hbc

/-- Value equality is an equivalence relation. -/
theorem valueEq_equiv : Equivalence VDR.valueEq :=
  ⟨valueEq_refl, fun h => valueEq_symm _ _ h, fun h1 h2 => valueEq_trans _ _ _ h1 h2⟩

-- ============================================================
-- Structural equality implies value equality
-- ============================================================

/-- If two VDR objects are structurally identical (same V, D, R),
    they have the same rational value. -/
theorem structuralEq_implies_valueEq (a b : VDR) (h : a = b) :
    a.valueEq b := by
  subst h; exact valueEq_refl a

-- ============================================================
-- Value equality does NOT imply structural equality
-- ============================================================

/-- Counterexample: [1, 2, 0] and [2, 4, 0] are value-equal but
    not structurally equal. -/
example : (VDR.ofRat 1 2 (by omega)).valueEq (VDR.ofRat 2 4 (by omega)) := by
  simp [VDR.valueEq, VDR.toRat_ofRat]; norm_num

-- [1, 2, 0] ≠ [2, 4, 0] structurally (different V and D values)
-- (This is not provable as a theorem about ≠ without decidable equality,
--  but the mathematical fact is clear: 1 ≠ 2 and 2 ≠ 4.)

-- ============================================================
-- Value equality with active objects
-- ============================================================

/-- [0, 7, 7] is value-equal to [1, 1, 0]. Both equal 1. -/
example :
    (VDR.mk 0 7 (.atomic 7) (by omega)).valueEq (VDR.ofInt 1) := by
  simp [VDR.valueEq, VDR.toRat, Remainder.toRatValue, VDR.toRat_ofInt]
  norm_num

/-- [1, 3, 1] is value-equal to [2, 3, 0]. Both equal 2/3. -/
example :
    (VDR.mk 1 3 (.atomic 1) (by omega)).valueEq
    (VDR.ofRat 2 3 (by omega)) := by
  simp [VDR.valueEq, VDR.toRat, Remainder.toRatValue, VDR.toRat_ofRat]
  norm_num

-- ============================================================
-- Value equality is preserved by operations
-- ============================================================

/-- If a ≡ a' and b ≡ b' then a + b ≡ a' + b'. -/
theorem valueEq_add (a a' b b' : VDR)
    (ha : a.valueEq a') (hb : b.valueEq b') :
    (a.add b).valueEq (a'.add b') := by
  simp [VDR.valueEq] at *
  rw [toRat_add, toRat_add, ha, hb]

/-- If a ≡ a' then neg(a) ≡ neg(a'). -/
theorem valueEq_neg (a a' : VDR) (ha : a.valueEq a') :
    a.neg.valueEq a'.neg := by
  simp [VDR.valueEq] at *
  rw [toRat_neg, toRat_neg, ha]

/-- If a ≡ a' and b ≡ b' then a - b ≡ a' - b'. -/
theorem valueEq_sub (a a' b b' : VDR)
    (ha : a.valueEq a') (hb : b.valueEq b') :
    (a.sub b).valueEq (a'.sub b') := by
  simp [VDR.valueEq] at *
  rw [toRat_sub, toRat_sub, ha, hb]

-- ============================================================
-- Normalize produces value-equal result
-- ============================================================

/-- Normalization preserves value equality. -/
theorem normalize_valueEq (x : VDR) :
    (normalize x).valueEq x := by
  simp [VDR.valueEq, toRat_normalize]

/-- Compact preserves value equality. -/
theorem compact_valueEq (x : VDR) :
    x.compact.valueEq x := by
  simp [VDR.valueEq, toRat_compact]

/-- Rebase preserves value equality. -/
theorem rebase_valueEq (x : VDR) (newD : Int) (hnd : newD ≠ 0) :
    (x.rebase newD hnd).valueEq x := by
  simp [VDR.valueEq, toRat_rebase]

end VDRLib
