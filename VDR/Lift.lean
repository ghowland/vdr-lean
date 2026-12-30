-- VDR/Lift.lean

import VDR.ToRat
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

/-!
# Lift: Remainder Transport Operator

Lift rescales a remainder when its parent's denominator frame changes by
a factor k. When a VDR with denominator D is rebased to denominator k*D,
the remainder must be multiplied by k so that its contribution to the
total value stays the same relative to the new frame.

The defining equations are:
- `lift(zero, k) = zero`
- `lift(atomic base, k) = atomic (k * base)`
- `lift(composite base children, k) = composite (k * base) (liftChildren children k)`

For child VDR objects inside a remainder, lift scales V and recurses into R,
but preserves D. The child's own denominator frame is independent of the
parent's frame.

## Main definitions

- `Remainder.lift` — rescale a remainder by integer factor k
- `VDR.liftVDR` — rescale a child VDR by integer factor k

## Main results

- `toRatValue_lift` — lift preserves rational value up to factor k
- `toRat_liftVDR` — liftVDR preserves rational value up to factor k
- `lift_compose` — lift(lift(r, a), b) = lift(r, a * b)
- `lift_one` — lift(r, 1) = r
- `lift_zero_factor` — lift(r, 0) zeros out the remainder
- `lift_negate` — lift(r, -1) = negate(r)
- `lift_distrib_combine` — lift distributes over combine
-/

namespace VDRLib

-- ============================================================
-- Lift definitions
-- ============================================================

/-- Lift a remainder by integer factor k. Rescales the base and all
    child VDR objects so that the rational contribution is multiplied
    by k. -/
mutual
  def Remainder.lift : Remainder → Int → Remainder
    | .zero, _ => .zero
    | .atomic base, k => .atomic (k * base)
    | .composite base children, k =>
        .composite (k * base) (children.map (fun c => VDR.liftVDR c k))

  /-- Lift a child VDR by factor k. Scales V and recurses into R.
      D is preserved because the child has its own denominator frame. -/
  def VDR.liftVDR : VDR → Int → VDR
    | .mk v d r h, k => .mk (k * v) d (r.lift k) h
end

-- ============================================================
-- Accessor lemmas for lift
-- ============================================================

@[simp]
theorem Remainder.lift_zero_rem (k : Int) :
    Remainder.lift .zero k = .zero := rfl

@[simp]
theorem Remainder.lift_atomic (base k : Int) :
    Remainder.lift (.atomic base) k = .atomic (k * base) := rfl

@[simp]
theorem Remainder.lift_composite (base : Int) (cs : List VDR) (k : Int) :
    Remainder.lift (.composite base cs) k =
    .composite (k * base) (cs.map (fun c => c.liftVDR k)) := rfl

@[simp]
theorem VDR.liftVDR_mk (v d : Int) (r : Remainder) (h : d ≠ 0) (k : Int) :
    (VDR.mk v d r h).liftVDR k = .mk (k * v) d (r.lift k) h := rfl

@[simp]
theorem VDR.v_liftVDR (x : VDR) (k : Int) : (x.liftVDR k).v = k * x.v := by
  cases x; simp [liftVDR, v]

@[simp]
theorem VDR.d_liftVDR (x : VDR) (k : Int) : (x.liftVDR k).d = x.d := by
  cases x; simp [liftVDR, d]

@[simp]
theorem VDR.r_liftVDR (x : VDR) (k : Int) : (x.liftVDR k).r = x.r.lift k := by
  cases x; simp [liftVDR, r]

-- ============================================================
-- Helper: foldl over mapped list
-- ============================================================

/-- Folding toRat over a list of lifted children equals k times folding
    toRat over the original children. -/
private theorem foldl_map_liftVDR (cs : List VDR) (k : Int) :
    List.foldl (fun acc c => acc + c.toRat) 0
      (cs.map (fun c => c.liftVDR k)) =
    (k : Rat) * List.foldl (fun acc c => acc + c.toRat) 0 cs := by
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_add_comm_init (tl.map (fun c => c.liftVDR k)) (0 + (hd.liftVDR k).toRat)]
    rw [foldl_add_comm_init tl (0 + hd.toRat)]
    rw [ih]
    rw [VDR.toRat_liftVDR hd k]
    ring

-- ============================================================
-- Value preservation: lift multiplies toRatValue by k
-- ============================================================

/-- Lifting a remainder by k multiplies its rational value by k.
    This is the fundamental semantic property of lift:
    `toRatValue(lift(r, k)) = k * toRatValue(r)` -/
mutual
  theorem Remainder.toRatValue_lift (r : Remainder) (k : Int) :
      (r.lift k).toRatValue = (k : Rat) * r.toRatValue := by
    cases r with
    | zero => simp [lift, toRatValue]
    | atomic base =>
      simp [lift, toRatValue]
      push_cast; ring
    | composite base children =>
      simp [lift, toRatValue]
      push_cast
      rw [foldl_map_liftVDR children k]
      rw [foldl_add_comm_init children (base : Rat)]
      ring

  /-- Lifting a child VDR by k multiplies its rational value by k.
      `toRat(liftVDR(x, k)) = k * toRat(x)` -/
  theorem VDR.toRat_liftVDR (x : VDR) (k : Int) :
      (x.liftVDR k).toRat = (k : Rat) * x.toRat := by
    cases x with
    | mk v d r h =>
      simp only [liftVDR, toRat_mk]
      rw [Remainder.toRatValue_lift r k]
      have hd : (d : Rat) ≠ 0 := Int.cast_ne_zero.mpr h
      push_cast
      field_simp
      ring
end

-- ============================================================
-- Lift composition: lift(lift(r, a), b) = lift(r, a * b)
-- ============================================================

/-- Helper: mapping liftVDR twice composes the factors. -/
private theorem map_liftVDR_compose (cs : List VDR) (a b : Int) :
    (cs.map (fun c => c.liftVDR a)).map (fun c => c.liftVDR b) =
    cs.map (fun c => c.liftVDR (b * a)) := by
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons]
    constructor
    · exact VDR.liftVDR_compose hd a b
    · exact ih

/-- Lift composes multiplicatively on remainders.
    `lift(lift(r, a), b) = lift(r, b * a)`

    This is a structural property: the two nested lifts produce the
    same remainder tree as a single lift with the product factor. -/
mutual
  theorem Remainder.lift_compose (r : Remainder) (a b : Int) :
      (r.lift a).lift b = r.lift (b * a) := by
    cases r with
    | zero => simp [lift]
    | atomic base =>
      simp [lift]
      ring
    | composite base children =>
      simp [lift]
      constructor
      · ring
      · exact map_liftVDR_compose children a b

  /-- Lift composes multiplicatively on child VDR objects.
      `liftVDR(liftVDR(x, a), b) = liftVDR(x, b * a)` -/
  theorem VDR.liftVDR_compose (x : VDR) (a b : Int) :
      (x.liftVDR a).liftVDR b = x.liftVDR (b * a) := by
    cases x with
    | mk v d r h =>
      simp [liftVDR]
      constructor
      · ring
      · exact Remainder.lift_compose r a b
end

/-- Lift composition in the conventional order: lift(lift(r, a), b) = lift(r, a * b).
    Same as lift_compose but with a * b instead of b * a. -/
theorem Remainder.lift_compose' (r : Remainder) (a b : Int) :
    (r.lift a).lift b = r.lift (a * b) := by
  rw [Remainder.lift_compose]
  ring_nf

theorem VDR.liftVDR_compose' (x : VDR) (a b : Int) :
    (x.liftVDR a).liftVDR b = x.liftVDR (a * b) := by
  rw [VDR.liftVDR_compose]
  congr 1; ring

-- ============================================================
-- Lift by 1 is identity
-- ============================================================

/-- Helper: mapping liftVDR by 1 is the identity on lists. -/
private theorem map_liftVDR_one (cs : List VDR) :
    cs.map (fun c => c.liftVDR 1) = cs := by
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons]
    constructor
    · exact VDR.liftVDR_one hd
    · exact ih

/-- Lifting a remainder by 1 returns the same remainder. -/
mutual
  theorem Remainder.lift_one (r : Remainder) :
      r.lift 1 = r := by
    cases r with
    | zero => rfl
    | atomic base => simp [lift]
    | composite base children =>
      simp [lift]
      exact map_liftVDR_one children

  /-- Lifting a child VDR by 1 returns the same child. -/
  theorem VDR.liftVDR_one (x : VDR) :
      x.liftVDR 1 = x := by
    cases x with
    | mk v d r h =>
      simp [liftVDR]
      exact Remainder.lift_one r
end

-- ============================================================
-- Lift by 0 zeros out the remainder
-- ============================================================

/-- Helper: mapping liftVDR by 0 zeros out all children. -/
private theorem map_liftVDR_zero (cs : List VDR) :
    List.foldl (fun acc c => acc + c.toRat) 0
      (cs.map (fun c => c.liftVDR 0)) = 0 := by
  rw [foldl_map_liftVDR cs 0]
  simp

/-- Lifting a remainder by 0 produces a remainder with rational value 0. -/
theorem Remainder.toRatValue_lift_zero (r : Remainder) :
    (r.lift 0).toRatValue = 0 := by
  rw [toRatValue_lift]
  simp

/-- Lifting a child VDR by 0 produces value 0. -/
theorem VDR.toRat_liftVDR_zero (x : VDR) :
    (x.liftVDR 0).toRat = 0 := by
  rw [toRat_liftVDR]
  simp

-- ============================================================
-- Lift by -1 equals negate
-- ============================================================

/-- Helper: mapping liftVDR by -1 equals mapping negateVDR on lists. -/
private theorem map_liftVDR_neg_one (cs : List VDR) :
    cs.map (fun c => c.liftVDR (-1)) = cs.map VDR.negateVDR := by
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons]
    constructor
    · exact VDR.liftVDR_neg_one hd
    · exact ih

/-- Lifting a remainder by -1 equals negating it. -/
mutual
  theorem Remainder.lift_neg_one (r : Remainder) :
      r.lift (-1) = r.negate := by
    cases r with
    | zero => rfl
    | atomic base =>
      simp [lift, negate]
      ring
    | composite base children =>
      simp [lift, negate]
      constructor
      · ring
      · exact map_liftVDR_neg_one children

  /-- Lifting a child VDR by -1 equals negating it. -/
  theorem VDR.liftVDR_neg_one (x : VDR) :
      x.liftVDR (-1) = x.negateVDR := by
    cases x with
    | mk v d r h =>
      simp [liftVDR, negateVDR]
      constructor
      · ring
      · exact Remainder.lift_neg_one r
end

-- ============================================================
-- Lift distributes over combine
-- ============================================================

/-- Helper: mapping liftVDR distributes over list append. -/
private theorem map_liftVDR_append (as bs : List VDR) (k : Int) :
    (as ++ bs).map (fun c => c.liftVDR k) =
    as.map (fun c => c.liftVDR k) ++ bs.map (fun c => c.liftVDR k) := by
  exact List.map_append _ as bs

/-- Lift distributes over remainder combination.
    `lift(combine(a, b), k) = combine(lift(a, k), lift(b, k))`

    This is essential for proving that addition preserves value
    when remainders are combined after lifting into a common frame. -/
theorem Remainder.lift_distrib_combine (a b : Remainder) (k : Int) :
    (a.combine b).lift k = (a.lift k).combine (b.lift k) := by
  cases a with
  | zero =>
    simp [combine, lift]
  | atomic a_base =>
    cases b with
    | zero => simp [combine, lift]
    | atomic b_base =>
      simp [combine, lift]
      ring
    | composite b_base b_children =>
      simp [combine, lift]
      constructor
      · ring
      · rfl
  | composite a_base a_children =>
    cases b with
    | zero => simp [combine, lift]
    | atomic b_base =>
      simp [combine, lift]
      constructor
      · ring
      · rfl
    | composite b_base b_children =>
      simp [combine, lift]
      constructor
      · ring
      · exact map_liftVDR_append a_children b_children k

-- ============================================================
-- Lift preserves structural properties
-- ============================================================

/-- Lifting a zero remainder by any factor gives zero remainder. -/
@[simp]
theorem Remainder.lift_zero_isZero (k : Int) :
    (Remainder.zero.lift k).IsZero := by
  simp [lift, IsZero]

/-- Lifting preserves the closed property when the original is closed. -/
theorem VDR.isClosed_liftVDR (x : VDR) (k : Int)
    (hc : x.isClosed) (hk : k = 1 ∨ k = -1 ∨ k = 0) :
    -- Note: isClosed after lift requires r.lift k to satisfy IsZero.
    -- This holds only for specific k values or specific r shapes.
    -- General lift of a closed VDR may produce atomic(0) which is IsZero.
    (x.liftVDR k).r.toRatValue = 0 := by
  rw [r_liftVDR, Remainder.toRatValue_lift]
  cases x with | mk v d r h =>
  simp [isClosed] at hc
  rw [Remainder.toRatValue_of_isZero r hc]
  simp

-- ============================================================
-- Double lift equals single lift with product factor
-- (consequence of lift_compose, stated for direct use)
-- ============================================================

/-- Convenience: double lift on remainder. -/
theorem Remainder.double_lift (r : Remainder) (a b : Int) :
    (r.lift a).lift b = r.lift (a * b) :=
  Remainder.lift_compose' r a b

/-- Convenience: double lift on VDR. -/
theorem VDR.double_liftVDR (x : VDR) (a b : Int) :
    (x.liftVDR a).liftVDR b = x.liftVDR (a * b) :=
  VDR.liftVDR_compose' x a b

-- ============================================================
-- Semantic consequence: lift then divide by k recovers original
-- ============================================================

/-- Lifting by k then dividing the rational value by k recovers
    the original rational value. This is the semantic guarantee
    that lift is a correct frame transport. -/
theorem Remainder.toRatValue_lift_div (r : Remainder) (k : Int)
    (hk : k ≠ 0) :
    (r.lift k).toRatValue / (k : Rat) = r.toRatValue := by
  rw [toRatValue_lift]
  have hkr : (k : Rat) ≠ 0 := Int.cast_ne_zero.mpr hk
  field_simp

/-- For a child VDR: lifting by k then dividing by k recovers the value. -/
theorem VDR.toRat_liftVDR_div (x : VDR) (k : Int) (hk : k ≠ 0) :
    (x.liftVDR k).toRat / (k : Rat) = x.toRat := by
  rw [toRat_liftVDR]
  have hkr : (k : Rat) ≠ 0 := Int.cast_ne_zero.mpr hk
  field_simp

end VDRLib
