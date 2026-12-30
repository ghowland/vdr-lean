-- VDR/CompactProof.lean

import VDR.Compact
import Mathlib.Tactic

/-!
# Additional Compact Proofs

Interaction of compact with other operations.
-/

namespace VDRLib

/-- Compact then normalize preserves value. -/
theorem toRat_compact_normalize (x : VDR) :
    (normalize x.compact).toRat = x.toRat := by
  rw [toRat_normalize, toRat_compact]

/-- Adding two compacted values equals adding the originals. -/
theorem compact_add_toRat (a b : VDR) :
    (a.compact.add b.compact).toRat = (a.add b).toRat := by
  rw [toRat_add, toRat_add, toRat_compact, toRat_compact]

/-- Negating a compacted value equals compacting the negation. -/
theorem compact_neg_toRat (a : VDR) :
    a.compact.neg.toRat = a.neg.toRat := by
  rw [toRat_neg, toRat_neg, toRat_compact]

end VDRLib
