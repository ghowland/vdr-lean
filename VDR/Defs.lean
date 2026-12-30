-- VDR/Defs.lean

import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Defs

/-!
# VDR Core Definitions

A VDR object is an ordered triple [V, D, R] where V is an integer numerator,
D is a nonzero integer denominator, and R is a Remainder that holds exact
unresolved structure.

When R is zero the object is **closed** and represents the rational V/D.
When R is nonzero the object is **active** and represents (V + R) / D,
where R is interpreted within the D frame.

Remainder is recursive: a composite remainder holds a base integer plus
a list of child VDR objects, each with its own remainder tree. The mutual
inductive definition guarantees every object has finite depth and finite
total node count.
-/

namespace VDRLib

/-- Mutual inductive definition of VDR and Remainder.

    `VDR.mk v d r h` constructs a triple [V, D, R] with proof that D ≠ 0.
    `Remainder` has three forms:
    - `zero`: no unresolved structure (closed object)
    - `atomic base`: a single integer remainder
    - `composite base children`: integer base plus child VDR objects -/
mutual
  inductive VDR : Type where
    | mk (v : Int) (d : Int) (r : Remainder) (d_ne_zero : d ≠ 0) : VDR

  inductive Remainder : Type where
    | zero : Remainder
    | atomic (base : Int) : Remainder
    | composite (base : Int) (children : List VDR) : Remainder
end

-- ============================================================
-- Field accessors
-- ============================================================

/-- The value slot (numerator). -/
def VDR.v : VDR → Int
  | .mk v _ _ _ => v

/-- The denominator slot. Always nonzero. -/
def VDR.d : VDR → Int
  | .mk _ d _ _ => d

/-- The remainder slot. -/
def VDR.r : VDR → Remainder
  | .mk _ _ r _ => r

/-- Proof that the denominator is nonzero. -/
def VDR.d_ne_zero : (x : VDR) → x.d ≠ 0
  | .mk _ _ _ h => h

-- ============================================================
-- Remainder predicates
-- ============================================================

/-- A remainder is zero when it carries no unresolved structure. -/
def Remainder.isZero : Remainder → Bool
  | .zero => true
  | .atomic 0 => true
  | _ => false

/-- A remainder is zero (propositional version). -/
def Remainder.IsZero : Remainder → Prop
  | .zero => True
  | .atomic base => base = 0
  | .composite _ _ => False

/-- An atomic remainder with nonzero base. -/
def Remainder.isAtomic : Remainder → Bool
  | .atomic b => b ≠ 0
  | _ => false

/-- A composite remainder with children. -/
def Remainder.isComposite : Remainder → Bool
  | .composite _ _ => true
  | _ => false

/-- The base integer of a remainder. Zero for `Remainder.zero`. -/
def Remainder.base : Remainder → Int
  | .zero => 0
  | .atomic b => b
  | .composite b _ => b

/-- The children list of a remainder. Empty for zero and atomic. -/
def Remainder.children : Remainder → List VDR
  | .zero => []
  | .atomic _ => []
  | .composite _ cs => cs

-- ============================================================
-- VDR predicates
-- ============================================================

/-- A VDR is closed when its remainder is zero. A closed VDR represents
    the rational number V/D exactly. -/
def VDR.isClosed (x : VDR) : Prop :=
  x.r.IsZero

/-- A VDR is active when its remainder is not zero. An active VDR carries
    exact structure that the denominator frame could not absorb. -/
def VDR.isActive (x : VDR) : Prop :=
  ¬ x.r.IsZero

/-- Decidable closed check (boolean version). -/
def VDR.isClosedBool (x : VDR) : Bool :=
  x.r.isZero

-- ============================================================
-- Constructors
-- ============================================================

/-- Construct a closed VDR from an integer. Result is [n, 1, 0]. -/
def VDR.ofInt (n : Int) : VDR :=
  VDR.mk n 1 .zero (by omega)

/-- Construct a closed VDR from a numerator and denominator.
    Result is [v, d, 0]. -/
def VDR.ofRat (v d : Int) (h : d ≠ 0) : VDR :=
  VDR.mk v d .zero h

/-- Construct an active VDR with an atomic remainder.
    Result is [v, d, atomic r]. -/
def VDR.ofAtomic (v d : Int) (r : Int) (h : d ≠ 0) : VDR :=
  VDR.mk v d (.atomic r) h

/-- Construct an active VDR with a composite remainder.
    Result is [v, d, composite base children]. -/
def VDR.ofComposite (v d : Int) (base : Int) (children : List VDR)
    (h : d ≠ 0) : VDR :=
  VDR.mk v d (.composite base children) h

-- ============================================================
-- Named constants
-- ============================================================

/-- The additive identity: [0, 1, 0]. -/
def VDR.zero : VDR :=
  VDR.mk 0 1 .zero (by omega)

/-- The multiplicative identity: [1, 1, 0]. -/
def VDR.one : VDR :=
  VDR.mk 1 1 .zero (by omega)

/-- Negative one: [-1, 1, 0]. -/
def VDR.negOne : VDR :=
  VDR.mk (-1) 1 .zero (by omega)

-- ============================================================
-- Structural metrics
-- ============================================================

/-- Depth of the remainder tree. A closed VDR has depth 0.
    An active VDR has depth 1 + max depth of its children. -/
mutual
  def VDR.depth : VDR → Nat
    | .mk _ _ r _ => r.depth

  def Remainder.depth : Remainder → Nat
    | .zero => 0
    | .atomic _ => 0
    | .composite _ children =>
        1 + children.foldl (fun acc c => max acc c.depth) 0
end

/-- Total node count of the remainder tree. A closed VDR has size 1.
    Each remainder child adds its own size. -/
mutual
  def VDR.size : VDR → Nat
    | .mk _ _ r _ => 1 + r.size

  def Remainder.size : Remainder → Nat
    | .zero => 0
    | .atomic _ => 1
    | .composite _ children =>
        1 + children.foldl (fun acc c => acc + c.size) 0
end

-- ============================================================
-- Remainder negation
-- ============================================================

/-- Negate a remainder: negate the base and all children recursively. -/
mutual
  def Remainder.negate : Remainder → Remainder
    | .zero => .zero
    | .atomic b => .atomic (-b)
    | .composite b children =>
        .composite (-b) (children.map VDR.negateVDR)

  def VDR.negateVDR : VDR → VDR
    | .mk v d r h => .mk (-v) d r.negate h
end

-- ============================================================
-- Remainder combination (addition of two remainders)
-- ============================================================

/-- Combine two remainders by adding their bases and concatenating
    their children lists. This is the structural addition of remainders
    at the same level. -/
def Remainder.combine (a b : Remainder) : Remainder :=
  match a, b with
  | .zero, other => other
  | other, .zero => other
  | .atomic a_base, .atomic b_base =>
      .atomic (a_base + b_base)
  | .atomic a_base, .composite b_base b_children =>
      .composite (a_base + b_base) b_children
  | .composite a_base a_children, .atomic b_base =>
      .composite (a_base + b_base) a_children
  | .composite a_base a_children, .composite b_base b_children =>
      .composite (a_base + b_base) (a_children ++ b_children)

-- ============================================================
-- Basic lemmas about constructors and accessors
-- ============================================================

@[simp]
theorem VDR.v_mk (v d : Int) (r : Remainder) (h : d ≠ 0) :
    (VDR.mk v d r h).v = v := rfl

@[simp]
theorem VDR.d_mk (v d : Int) (r : Remainder) (h : d ≠ 0) :
    (VDR.mk v d r h).d = d := rfl

@[simp]
theorem VDR.r_mk (v d : Int) (r : Remainder) (h : d ≠ 0) :
    (VDR.mk v d r h).r = r := rfl

@[simp]
theorem VDR.v_ofInt (n : Int) : (VDR.ofInt n).v = n := rfl

@[simp]
theorem VDR.d_ofInt (n : Int) : (VDR.ofInt n).d = 1 := rfl

@[simp]
theorem VDR.r_ofInt (n : Int) : (VDR.ofInt n).r = .zero := rfl

@[simp]
theorem VDR.v_ofRat (v d : Int) (h : d ≠ 0) :
    (VDR.ofRat v d h).v = v := rfl

@[simp]
theorem VDR.d_ofRat (v d : Int) (h : d ≠ 0) :
    (VDR.ofRat v d h).d = d := rfl

@[simp]
theorem VDR.r_ofRat (v d : Int) (h : d ≠ 0) :
    (VDR.ofRat v d h).r = .zero := rfl

@[simp]
theorem VDR.isClosed_ofInt (n : Int) : (VDR.ofInt n).isClosed := by
  simp [isClosed, Remainder.IsZero]

@[simp]
theorem VDR.isClosed_ofRat (v d : Int) (h : d ≠ 0) :
    (VDR.ofRat v d h).isClosed := by
  simp [isClosed, Remainder.IsZero]

@[simp]
theorem VDR.isClosed_zero : VDR.zero.isClosed := by
  simp [VDR.zero, isClosed, Remainder.IsZero]

@[simp]
theorem VDR.isClosed_one : VDR.one.isClosed := by
  simp [VDR.one, isClosed, Remainder.IsZero]

-- ============================================================
-- Remainder base and children lemmas
-- ============================================================

@[simp]
theorem Remainder.base_zero : Remainder.zero.base = 0 := rfl

@[simp]
theorem Remainder.base_atomic (b : Int) : (Remainder.atomic b).base = b := rfl

@[simp]
theorem Remainder.base_composite (b : Int) (cs : List VDR) :
    (Remainder.composite b cs).base = b := rfl

@[simp]
theorem Remainder.children_zero : Remainder.zero.children = [] := rfl

@[simp]
theorem Remainder.children_atomic (b : Int) :
    (Remainder.atomic b).children = [] := rfl

@[simp]
theorem Remainder.children_composite (b : Int) (cs : List VDR) :
    (Remainder.composite b cs).children = cs := rfl

-- ============================================================
-- Depth and size lemmas
-- ============================================================

@[simp]
theorem VDR.depth_ofInt (n : Int) : (VDR.ofInt n).depth = 0 := rfl

@[simp]
theorem VDR.depth_ofRat (v d : Int) (h : d ≠ 0) :
    (VDR.ofRat v d h).depth = 0 := rfl

@[simp]
theorem Remainder.depth_zero : Remainder.zero.depth = 0 := rfl

@[simp]
theorem Remainder.depth_atomic (b : Int) : (Remainder.atomic b).depth = 0 := rfl

@[simp]
theorem VDR.size_ofInt (n : Int) : (VDR.ofInt n).size = 1 := rfl

@[simp]
theorem Remainder.size_zero : Remainder.zero.size = 0 := rfl

@[simp]
theorem Remainder.size_atomic (b : Int) : (Remainder.atomic b).size = 1 := rfl

-- ============================================================
-- Combine lemmas
-- ============================================================

@[simp]
theorem Remainder.combine_zero_left (r : Remainder) :
    Remainder.combine .zero r = r := by
  cases r <;> simp [combine]

@[simp]
theorem Remainder.combine_zero_right (r : Remainder) :
    Remainder.combine r .zero = r := by
  cases r <;> simp [combine]

theorem Remainder.combine_atomic_atomic (a b : Int) :
    Remainder.combine (.atomic a) (.atomic b) = .atomic (a + b) := rfl

-- ============================================================
-- Negation lemmas
-- ============================================================

@[simp]
theorem Remainder.negate_zero : Remainder.negate .zero = .zero := rfl

@[simp]
theorem Remainder.negate_atomic (b : Int) :
    Remainder.negate (.atomic b) = .atomic (-b) := rfl

@[simp]
theorem VDR.v_negateVDR (x : VDR) : x.negateVDR.v = -x.v := by
  cases x; simp [negateVDR, v]

@[simp]
theorem VDR.d_negateVDR (x : VDR) : x.negateVDR.d = x.d := by
  cases x; simp [negateVDR, d]

end VDRLib
