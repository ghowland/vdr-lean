-- VDR/Compact.lean

import VDR.Normalize
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

/-!
# Compact: Remainder Absorption

Compact absorbs the remainder into V, reducing the VDR toward
closed form.

For atomic remainder:
  `[V, D, atomic r] → [V + r, D, 0]`

For composite remainder with no children:
  `[V, D, composite b []] → [V + b, D, 0]`

For composite remainder with children:
  Cannot absorb without flattening. Leave unchanged or absorb
  only the base.

## Main definitions

- `VDR.compact` — absorb remainder into V where possible

## Main results

- `toRat_compact` — compact preserves rational value
-/

namespace VDRLib

-- ============================================================
-- Compact definition
-- ============================================================

/-- Absorb the remainder into V where structurally possible.

    - atomic R: merge base into V, produce closed result
    - composite R with no children: merge base into V
    - composite R with children: absorb base into V, keep children
    - zero R: already closed, no change -/
def VDR.compact (x : VDR) : VDR :=
  match x.r with
  | .zero => x
  | .atomic base =>
      VDR.mk (x.v + base) x.d .zero x.d_ne_zero
  | .composite base [] =>
      VDR.mk (x.v + base) x.d .zero x.d_ne_zero
  | .composite base children =>
      -- Absorb base into V, keep children as the new remainder
      VDR.mk (x.v + base) x.d
        (.composite 0 children) x.d_ne_zero

-- ============================================================
-- Value preservation
-- ============================================================

/-- Compact preserves the rational value.
    `toRat(compact(x)) = toRat(x)` -/
theorem toRat_compact (x : VDR) :
    x.compact.toRat = x.toRat := by
  cases x with | mk v d r h =>
  simp only [VDR.compact]
  cases r with
  | zero => rfl
  | atomic base =>
    simp [VDR.toRat_mk, Remainder.toRatValue_zero, Remainder.toRatValue_atomic]
    push_cast; ring
  | composite base children =>
    cases children with
    | nil =>
      simp [VDR.toRat_mk, Remainder.toRatValue_zero,
            Remainder.toRatValue_composite, List.foldl]
      push_cast; ring
    | cons hd tl =>
      simp [VDR.toRat_mk, Remainder.toRatValue_composite]
      push_cast
      rw [foldl_add_comm_init (hd :: tl) (base : Rat)]
      rw [foldl_add_comm_init (hd :: tl) (0 : Rat)]
      ring

-- ============================================================
-- Compact produces simpler structure
-- ============================================================

/-- Compact of an atomic remainder produces a closed VDR. -/
theorem compact_atomic_isClosed (v d base : Int) (h : d ≠ 0) :
    (VDR.mk v d (.atomic base) h).compact.isClosed := by
  simp [VDR.compact, VDR.isClosed, Remainder.IsZero]

/-- Compact of a childless composite produces a closed VDR. -/
theorem compact_composite_nil_isClosed (v d base : Int) (h : d ≠ 0) :
    (VDR.mk v d (.composite base []) h).compact.isClosed := by
  simp [VDR.compact, VDR.isClosed, Remainder.IsZero]

-- ============================================================
-- Compact is idempotent for atomic input
-- ============================================================

/-- Compacting an already-closed VDR does nothing. -/
theorem compact_closed (x : VDR) (hc : x.r = .zero) :
    x.compact = x := by
  cases x with | mk v d r h =>
  simp [VDR.r_mk] at hc; subst hc
  simp [VDR.compact]

-- ============================================================
-- Concrete examples
-- ============================================================

/-- compact [0, 7, 7] = [7, 7, 0], value 1 -/
example :
    (VDR.mk 0 7 (.atomic 7) (by omega)).compact.toRat = 1 := by
  rw [toRat_compact]
  simp [VDR.toRat, Remainder.toRatValue]; norm_num

/-- compact [1, 3, 1] = [2, 3, 0], value 2/3 -/
example :
    (VDR.mk 1 3 (.atomic 1) (by omega)).compact.toRat = 2 / 3 := by
  rw [toRat_compact]
  simp [VDR.toRat, Remainder.toRatValue]; norm_num

/-- compact [1, 3, composite 4 []] = [5, 3, 0], value 5/3 -/
example :
    (VDR.mk 1 3 (.composite 4 []) (by omega)).compact.toRat = 5 / 3 := by
  rw [toRat_compact]
  simp [VDR.toRat, Remainder.toRatValue, List.foldl]; norm_num

end VDRLib
