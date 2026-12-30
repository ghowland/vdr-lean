-- VDR/AddProof.lean

import VDR.Add
import Mathlib.Tactic

/-!
# Additional Addition Proofs

Supplementary theorems about VDR addition: cancellation laws,
telescope sums, interaction with integers, and the additive
group summary.
-/

namespace VDRLib

-- ============================================================
-- Cancellation laws
-- ============================================================

/-- `toRat((a + b) - b) = toRat(a)` -/
theorem add_sub_cancel (a b : VDR) :
    ((a.add b).sub b).toRat = a.toRat := by
  rw [toRat_sub, toRat_add]; ring

/-- `toRat((a - b) + b) = toRat(a)` -/
theorem sub_add_cancel (a b : VDR) :
    ((a.sub b).add b).toRat = a.toRat := by
  rw [toRat_add, toRat_sub]; ring

/-- Right cancellation for addition. -/
theorem add_right_cancel (a b c : VDR)
    (h : (a.add c).toRat = (b.add c).toRat) :
    a.toRat = b.toRat := by
  rw [toRat_add, toRat_add] at h; linarith

/-- Left cancellation for addition. -/
theorem add_left_cancel (a b c : VDR)
    (h : (c.add a).toRat = (c.add b).toRat) :
    a.toRat = b.toRat := by
  rw [toRat_add, toRat_add] at h; linarith

-- ============================================================
-- Negation interaction
-- ============================================================

/-- `toRat(neg(a - b)) = toRat(b - a)` -/
theorem neg_sub (a b : VDR) :
    (a.sub b).neg.toRat = (b.sub a).toRat := by
  rw [toRat_neg, toRat_sub, toRat_sub]; ring

/-- `toRat(a - b) = -toRat(b - a)` -/
theorem sub_anti_comm (a b : VDR) :
    (a.sub b).toRat = -(b.sub a).toRat := by
  rw [toRat_sub, toRat_sub]; ring

/-- `toRat(neg(neg(a))) = toRat(a)` -/
theorem neg_neg_toRat (a : VDR) :
    a.neg.neg.toRat = a.toRat := by
  rw [toRat_neg, toRat_neg]; ring

/-- `toRat(neg(a + b)) = toRat(neg(a) + neg(b))` -/
theorem neg_add_distrib (a b : VDR) :
    (a.add b).neg.toRat = (a.neg.add b.neg).toRat := by
  rw [toRat_neg, toRat_add, toRat_add, toRat_neg, toRat_neg]; ring

-- ============================================================
-- Integer interaction
-- ============================================================

/-- Adding an integer VDR. -/
theorem add_ofInt_toRat (a : VDR) (n : Int) :
    (a.add (VDR.ofInt n)).toRat = a.toRat + (n : Rat) := by
  rw [toRat_add, VDR.toRat_ofInt]

/-- Subtracting an integer VDR. -/
theorem sub_ofInt_toRat (a : VDR) (n : Int) :
    (a.sub (VDR.ofInt n)).toRat = a.toRat - (n : Rat) := by
  rw [toRat_sub, VDR.toRat_ofInt]

-- ============================================================
-- Telescope sum
-- ============================================================

/-- Folding add over a list accumulates rational values. -/
theorem toRat_foldl_add (xs : List VDR) (init : VDR) :
    (xs.foldl VDR.add init).toRat =
    init.toRat + xs.foldl (fun acc x => acc + x.toRat) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (init.add hd), toRat_add]
    rw [foldl_add_comm_init tl (0 + hd.toRat)]
    ring

-- ============================================================
-- Additive group summary
-- ============================================================

/-- VDR addition forms an abelian group under toRat. -/
theorem vdr_additive_group :
    (∀ a b c : VDR, ((a.add b).add c).toRat = (a.add (b.add c)).toRat) ∧
    (∀ a : VDR, (VDR.zero.add a).toRat = a.toRat) ∧
    (∀ a : VDR, (a.add VDR.zero).toRat = a.toRat) ∧
    (∀ a : VDR, (a.neg.add a).toRat = 0) ∧
    (∀ a : VDR, (a.add a.neg).toRat = 0) ∧
    (∀ a b : VDR, (a.add b).toRat = (b.add a).toRat) :=
  ⟨add_assoc_toRat, add_zero_left, add_zero_right,
   neg_add_cancel, add_neg_cancel, add_comm_toRat⟩

end VDRLib
