-- VDR/ToRat.lean

import VDR.Defs
import Mathlib.Data.Rat.Basic
import Mathlib.Data.Rat.Order
import Mathlib.Tactic

/-!
# VDR Semantic Map: toRat

The function `toRat` maps every VDR object to its rational value. This is
the semantic anchor for the entire project. Every correctness theorem is
a statement that some operation commutes with `toRat`.

For a closed VDR [V, D, 0], the value is V/D.
For an active VDR [V, D, R], the value is (V + toRatRemainder R) / D.

`toRatRemainder` flattens the remainder tree into a single rational by
summing the base integer and recursively flattening each child.

## Main definitions

- `Remainder.toRatValue` — rational value of a remainder tree
- `VDR.toRat` — rational value of a VDR object

## Main results

- `toRat_zero` — VDR.zero maps to 0
- `toRat_one` — VDR.one maps to 1
- `toRat_ofInt` — VDR.ofInt n maps to n
- `toRat_ofRat` — VDR.ofRat v d h maps to v/d
- `toRat_closed` — closed VDR maps to v/d
- `toRatValue_zero` — zero remainder maps to 0
- `toRatValue_atomic` — atomic remainder maps to its base
- `toRatValue_combine` — combine is additive under toRatValue
- `toRatValue_negate` — negate negates the rational value
-/

namespace VDRLib

-- ============================================================
-- Helper: Int to Rat cast
-- ============================================================

/-- Cast an integer to a rational number. Uses Lean's built-in coercion. -/
noncomputable section

-- ============================================================
-- toRatValue: flatten a remainder tree to a rational
-- ============================================================

/-- The rational value of a remainder tree.

    - `zero` has value 0
    - `atomic base` has value `base`
    - `composite base children` has value `base + sum(child.toRat)`

    Each child VDR contributes its own rational value to the sum.
    The recursion terminates because the mutual inductive type has
    finite depth. -/
mutual
  def Remainder.toRatValue : Remainder → Rat
    | .zero => 0
    | .atomic base => (base : Rat)
    | .composite base children =>
        (base : Rat) + children.foldl (fun acc c => acc + c.toRat) 0

  /-- The rational value of a VDR object.

      `toRat [V, D, R] = (V + toRatValue R) / D`

      This is the semantic anchor. Every operation on VDR must
      preserve this value. -/
  def VDR.toRat : VDR → Rat
    | .mk v d r _ => ((v : Rat) + r.toRatValue) / (d : Rat)
end

-- ============================================================
-- Helper: foldl additive lemmas
-- ============================================================

/-- Adding a rational to a foldl sum is the same as adding it to the
    accumulator. -/
private theorem foldl_add_init (cs : List VDR) (init x : Rat) :
    List.foldl (fun acc c => acc + c.toRat) (init + x) cs =
    List.foldl (fun acc c => acc + c.toRat) init cs + x := by
  induction cs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [show init + x + hd.toRat = init + hd.toRat + x by ring]
    exact ih (init + hd.toRat)

/-- The foldl sum with zero init equals the sum of child values. -/
private theorem foldl_add_zero (cs : List VDR) :
    List.foldl (fun acc c => acc + c.toRat) 0 cs =
    cs.foldl (fun acc c => acc + c.toRat) 0 := rfl

/-- Appending two lists under foldl adds their sums. -/
private theorem foldl_append (as bs : List VDR) (init : Rat) :
    List.foldl (fun acc c => acc + c.toRat) init (as ++ bs) =
    List.foldl (fun acc c => acc + c.toRat)
      (List.foldl (fun acc c => acc + c.toRat) init as) bs := by
  exact List.foldl_append _ init as bs

/-- foldl with init equals init + foldl with 0. -/
private theorem foldl_add_comm_init (cs : List VDR) (init : Rat) :
    List.foldl (fun acc c => acc + c.toRat) init cs =
    init + List.foldl (fun acc c => acc + c.toRat) 0 cs := by
  induction cs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (init + hd.toRat)]
    rw [ih (0 + hd.toRat)]
    ring

-- ============================================================
-- toRatValue: basic computation lemmas
-- ============================================================

@[simp]
theorem Remainder.toRatValue_zero : Remainder.toRatValue .zero = 0 := rfl

@[simp]
theorem Remainder.toRatValue_atomic (base : Int) :
    Remainder.toRatValue (.atomic base) = (base : Rat) := rfl

@[simp]
theorem Remainder.toRatValue_composite (base : Int) (cs : List VDR) :
    Remainder.toRatValue (.composite base cs) =
    (base : Rat) + cs.foldl (fun acc c => acc + c.toRat) 0 := rfl

-- ============================================================
-- toRat: basic computation lemmas
-- ============================================================

@[simp]
theorem VDR.toRat_mk (v d : Int) (r : Remainder) (h : d ≠ 0) :
    (VDR.mk v d r h).toRat = ((v : Rat) + r.toRatValue) / (d : Rat) := rfl

-- ============================================================
-- Named constants
-- ============================================================

@[simp]
theorem VDR.toRat_zero_val : VDR.zero.toRat = 0 := by
  simp [VDR.zero, toRat, Remainder.toRatValue]

@[simp]
theorem VDR.toRat_one_val : VDR.one.toRat = 1 := by
  simp [VDR.one, toRat, Remainder.toRatValue]

@[simp]
theorem VDR.toRat_negOne : VDR.negOne.toRat = -1 := by
  simp [VDR.negOne, toRat, Remainder.toRatValue]

-- ============================================================
-- Constructor values
-- ============================================================

/-- An integer VDR has rational value equal to that integer. -/
@[simp]
theorem VDR.toRat_ofInt (n : Int) : (VDR.ofInt n).toRat = (n : Rat) := by
  simp [VDR.ofInt, toRat, Remainder.toRatValue]

/-- A closed rational VDR has value v/d. -/
@[simp]
theorem VDR.toRat_ofRat (v d : Int) (h : d ≠ 0) :
    (VDR.ofRat v d h).toRat = (v : Rat) / (d : Rat) := by
  simp [VDR.ofRat, toRat, Remainder.toRatValue]

/-- An atomic VDR has value (v + r) / d. -/
theorem VDR.toRat_ofAtomic (v d r : Int) (h : d ≠ 0) :
    (VDR.ofAtomic v d r h).toRat =
    ((v : Rat) + (r : Rat)) / (d : Rat) := by
  simp [VDR.ofAtomic, toRat, Remainder.toRatValue]

-- ============================================================
-- Closed VDR bridge theorem
-- ============================================================

/-- A closed VDR (remainder is .zero) has value exactly V/D.
    This is the bridge between VDR and conventional rationals:
    when no unresolved structure exists, the VDR is just a fraction. -/
theorem VDR.toRat_closed (x : VDR) (hc : x.r = .zero) :
    x.toRat = (x.v : Rat) / (x.d : Rat) := by
  cases x with
  | mk v d r h =>
    simp only [r_mk] at hc
    subst hc
    simp [toRat, Remainder.toRatValue]

/-- Variant: closed via atomic with base 0. -/
theorem VDR.toRat_closed_atomic_zero (x : VDR) (hc : x.r = .atomic 0) :
    x.toRat = (x.v : Rat) / (x.d : Rat) := by
  cases x with
  | mk v d r h =>
    simp only [r_mk] at hc
    subst hc
    simp [toRat, Remainder.toRatValue]

-- ============================================================
-- toRatValue of IsZero remainder
-- ============================================================

/-- Any remainder satisfying IsZero has rational value 0. -/
theorem Remainder.toRatValue_of_isZero (r : Remainder) (h : r.IsZero) :
    r.toRatValue = 0 := by
  cases r with
  | zero => rfl
  | atomic base =>
    simp [IsZero] at h
    simp [toRatValue, h]
  | composite _ _ =>
    simp [IsZero] at h

/-- A closed VDR (via isClosed) has value V/D. -/
theorem VDR.toRat_of_isClosed (x : VDR) (hc : x.isClosed) :
    x.toRat = (x.v : Rat) / (x.d : Rat) := by
  cases x with
  | mk v d r h =>
    simp [isClosed] at hc
    simp [toRat, Remainder.toRatValue_of_isZero r hc]

-- ============================================================
-- toRatValue of combine
-- ============================================================

/-- Combining two remainders adds their rational values.
    This is the key lemma for proving addition preserves value:
    when two remainders are combined at the same level, the
    total rational contribution is the sum of the parts. -/
theorem Remainder.toRatValue_combine (a b : Remainder) :
    (a.combine b).toRatValue = a.toRatValue + b.toRatValue := by
  cases a with
  | zero =>
    simp [combine]
  | atomic a_base =>
    cases b with
    | zero => simp [combine]
    | atomic b_base =>
      simp [combine, toRatValue]
      push_cast
      ring
    | composite b_base b_children =>
      simp [combine, toRatValue]
      push_cast
      rw [foldl_add_comm_init b_children ((a_base : Rat) + (b_base : Rat))]
      rw [foldl_add_comm_init b_children (b_base : Rat)]
      ring
  | composite a_base a_children =>
    cases b with
    | zero => simp [combine]
    | atomic b_base =>
      simp [combine, toRatValue]
      push_cast
      rw [foldl_add_comm_init a_children ((a_base : Rat) + (b_base : Rat))]
      rw [foldl_add_comm_init a_children (a_base : Rat)]
      ring
    | composite b_base b_children =>
      simp [combine, toRatValue]
      push_cast
      rw [foldl_append a_children b_children 0]
      rw [foldl_add_comm_init b_children
        (List.foldl (fun acc c => acc + c.toRat) 0 a_children)]
      rw [foldl_add_comm_init a_children ((a_base : Rat) + (b_base : Rat))]
      rw [foldl_add_comm_init a_children (a_base : Rat)]
      rw [foldl_add_comm_init b_children (b_base : Rat)]
      ring

-- ============================================================
-- toRatValue of negate
-- ============================================================

/-- Negating a remainder negates its rational value. -/
mutual
  theorem Remainder.toRatValue_negate (r : Remainder) :
      r.negate.toRatValue = -r.toRatValue := by
    cases r with
    | zero => simp [negate, toRatValue]
    | atomic base => simp [negate, toRatValue]; push_cast; ring
    | composite base children =>
      simp [negate, toRatValue]
      push_cast
      rw [foldl_map_negateVDR children]
      rw [foldl_add_comm_init children (-(base : Rat))]
      rw [foldl_add_comm_init children (base : Rat)]
      ring

  theorem VDR.toRat_negateVDR (x : VDR) :
      x.negateVDR.toRat = -x.toRat := by
    cases x with
    | mk v d r h =>
      simp [negateVDR, toRat]
      rw [Remainder.toRatValue_negate r]
      push_cast
      have hd : (d : Rat) ≠ 0 := Int.cast_ne_zero.mpr h
      field_simp
      ring
end

/-- Negating each child in a foldl sum negates the total.
    Helper for toRatValue_negate. -/
private theorem foldl_map_negateVDR (cs : List VDR) :
    List.foldl (fun acc c => acc + c.toRat)
      0 (cs.map VDR.negateVDR) =
    -(List.foldl (fun acc c => acc + c.toRat) 0 cs) := by
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_add_comm_init (tl.map VDR.negateVDR) (0 + hd.negateVDR.toRat)]
    rw [foldl_add_comm_init tl (0 + hd.toRat)]
    rw [VDR.toRat_negateVDR hd]
    rw [ih]
    ring

-- ============================================================
-- toRatValue of composite with no children
-- ============================================================

/-- A composite remainder with no children has the same value as
    an atomic remainder with the same base. -/
theorem Remainder.toRatValue_composite_nil (base : Int) :
    (Remainder.composite base []).toRatValue = (base : Rat) := by
  simp [toRatValue]

/-- A composite remainder with one child. -/
theorem Remainder.toRatValue_composite_singleton (base : Int) (c : VDR) :
    (Remainder.composite base [c]).toRatValue =
    (base : Rat) + c.toRat := by
  simp [toRatValue, List.foldl_cons, List.foldl_nil]
  ring

-- ============================================================
-- toRat respects VDR.isClosed
-- ============================================================

/-- Two closed VDR objects with the same v/d ratio have the same
    rational value. This follows from the definition of toRat
    for closed objects. -/
theorem VDR.toRat_eq_of_closed_eq_ratio
    (a b : VDR) (ha : a.isClosed) (hb : b.isClosed)
    (h : (a.v : Rat) / (a.d : Rat) = (b.v : Rat) / (b.d : Rat)) :
    a.toRat = b.toRat := by
  rw [toRat_of_isClosed a ha, toRat_of_isClosed b hb, h]

-- ============================================================
-- toRat of active objects: expansion
-- ============================================================

/-- An active VDR with atomic remainder r has value (v + r) / d. -/
theorem VDR.toRat_atomic (v d r : Int) (h : d ≠ 0) :
    (VDR.mk v d (.atomic r) h).toRat =
    ((v : Rat) + (r : Rat)) / (d : Rat) := by
  simp [toRat, Remainder.toRatValue]

/-- An active VDR with composite remainder has value
    (v + base + sum(children)) / d. -/
theorem VDR.toRat_composite (v d base : Int) (cs : List VDR)
    (h : d ≠ 0) :
    (VDR.mk v d (.composite base cs) h).toRat =
    ((v : Rat) + (base : Rat) +
      cs.foldl (fun acc c => acc + c.toRat) 0) / (d : Rat) := by
  simp [toRat, Remainder.toRatValue]
  ring

-- ============================================================
-- Denominator-sensitive completion
-- ============================================================

/-- [V, D, atomic R] has value (V + R) / D.
    R is divided by D, not added externally.
    This theorem states the denominator-sensitive completion rule. -/
theorem VDR.toRat_denom_sensitive (v d r : Int) (h : d ≠ 0) :
    (VDR.mk v d (.atomic r) h).toRat =
    (v : Rat) / (d : Rat) + (r : Rat) / (d : Rat) := by
  simp [toRat, Remainder.toRatValue]
  have hd : (d : Rat) ≠ 0 := Int.cast_ne_zero.mpr h
  field_simp
  ring

/-- Example: [3, 7, atomic 1] = 4/7, not 3/7 + 1. -/
example : (VDR.mk 3 7 (.atomic 1) (by omega)).toRat = 4 / 7 := by
  simp [VDR.toRat, Remainder.toRatValue]
  norm_num

/-- Example: [1, 3, atomic 1] = 2/3. -/
example : (VDR.mk 1 3 (.atomic 1) (by omega)).toRat = 2 / 3 := by
  simp [VDR.toRat, Remainder.toRatValue]
  norm_num

/-- Example: VDR.zero has value 0. -/
example : VDR.zero.toRat = 0 := by simp

/-- Example: VDR.one has value 1. -/
example : VDR.one.toRat = 1 := by simp

/-- Example: VDR(1, 2) has value 1/2. -/
example : (VDR.ofRat 1 2 (by omega)).toRat = 1 / 2 := by simp; norm_num

/-- Example: VDR(22, 7) has value 22/7. -/
example : (VDR.ofRat 22 7 (by omega)).toRat = 22 / 7 := by simp; norm_num

end VDRLib
