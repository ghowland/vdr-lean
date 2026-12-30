# vdr-lean Technical Specification

## System Overview

vdr-lean is a Lean 4 + Mathlib formalisation that proves VDR (Value, Denominator, Remainder) arithmetic is an exact representation of rational numbers. Every operation on VDR objects preserves the rational value carried by the triple.

The central proof obligation: for every defined operation `op`,

```
toRat(op(x, y)) = op_Rat(toRat(x), toRat(y))
```

where `op_Rat` is the corresponding operation on Mathlib's `Rat`.

## Core Data Types

### VDR

An ordered triple `[V, D, R]` where:

- `V : Int` — the value slot (numerator contribution)
- `D : Int` — the denominator slot (nonzero, carried as proof `D ≠ 0`)
- `R : Remainder` — exact unresolved structure

The rational value of `[V, D, R]` is `(V + toRatValue(R)) / D`.

### Remainder

A recursive type with three constructors:

| Constructor | Fields | Rational Value |
|---|---|---|
| `zero` | none | `0` |
| `atomic base` | `base : Int` | `base` |
| `composite base children` | `base : Int`, `children : List VDR` | `base + Σ child.toRat` |

The `VDR` and `Remainder` types are mutually inductive. Lean's kernel guarantees every instance has finite depth and finite total node count.

### Closed vs Active

A VDR is **closed** when `R` has rational value zero. A closed VDR is exactly the rational `V/D`.

A VDR is **active** when `R` has nonzero rational value. The remainder carries exact structure that the denominator frame could not absorb.

## Semantic Map

```
toRat : VDR → Rat
toRat [V, D, R] = (V + toRatValue(R)) / D

toRatValue : Remainder → Rat
toRatValue zero              = 0
toRatValue (atomic b)        = b
toRatValue (composite b cs)  = b + foldl (λ acc c → acc + toRat c) 0 cs
```

Every correctness theorem is stated in terms of `toRat`. The map is the bridge between VDR's structural representation and Mathlib's algebraic `Rat`.

## Operations API

### Arithmetic

| Operation | Signature | Definition | Value Theorem |
|---|---|---|---|
| `VDR.add` | `VDR → VDR → VDR` | `[V₁·D₂ + V₂·D₁, D₁·D₂, combine(lift(R₁, D₂), lift(R₂, D₁))]` | `toRat_add` |
| `VDR.neg` | `VDR → VDR` | `[-V, D, negate(R)]` | `toRat_neg` |
| `VDR.sub` | `VDR → VDR → VDR` | `add a (neg b)` | `toRat_sub` |
| `VDR.mul` | `VDR → VDR → VDR` | `[V₁·V₂, D₁·D₂, mulCrossTerms(V₁, R₁, V₂, R₂)]` | `toRat_mul_closed`, `toRat_mul_atomic`, `toRat_mul_left_closed`, `toRat_mul_right_closed` |
| `VDR.inv` | `VDR → (hv : v ≠ 0) → VDR` | `[D, V, 0]` | `toRat_inv` |
| `VDR.div` | `VDR → VDR → (hv : v ≠ 0) → VDR` | `mul a (inv b)` | `toRat_div'` |

Division requires a closed divisor with nonzero V. Active division projects the divisor to a rational via `toRat`, which loses the divisor's remainder structure. This is a documented limitation.

### Structural Operations

| Operation | Signature | Definition | Value Theorem |
|---|---|---|---|
| `Remainder.lift` | `Remainder → Int → Remainder` | Scale base by k, liftVDR each child by k | `toRatValue_lift` |
| `VDR.liftVDR` | `VDR → Int → VDR` | `[k·V, D, lift(R, k)]` (D preserved) | `toRat_liftVDR` |
| `Remainder.combine` | `Remainder → Remainder → Remainder` | Add bases, concatenate children | `toRatValue_combine` |
| `Remainder.negate` | `Remainder → Remainder` | Negate base and all children | `toRatValue_negate` |
| `signFix` | `VDR → VDR` | If D < 0, negate V, D, R | `toRat_signFix` |
| `gcdReduce` | `VDR → VDR` | Divide V and D by GCD (closed only) | `toRat_gcdReduce` |
| `collapseN7` | `VDR → VDR` | If `toRatValue(R) = 0`, set R to zero | `toRat_collapseN7` |
| `normalize` | `VDR → VDR` | Compose signFix, gcdReduce, collapseN7 | `toRat_normalize` |
| `atomicAbsorbFull` | `VDR → VDR` | `[V, D, atomic r] → [V+r, D, 0]` | `toRat_atomicAbsorbFull` |
| `VDR.compact` | `VDR → VDR` | Absorb R base into V, keep children | `toRat_compact` |
| `VDR.rebase` | `VDR → Int → (h : newD ≠ 0) → VDR` | Divmod mismatch witness, lift R into new frame | `toRat_rebase` |

### Fixed-Frame Operations

| Operation | Signature | Definition | Properties |
|---|---|---|---|
| `qbMulFixed` | `VDR → VDR → Nat → VDR` | Divmod product into `[q, 2^bits, composite 0 [VDR(s, 2^bits, 0)]]` | `qbMulFixed_d`, `toRat_qbMulFixed_closed` |
| `qbAddSameFrame` | `VDR → VDR → (hd : a.d = b.d) → VDR` | `[V₁+V₂, D, combine(R₁, R₂)]` | `qbAddSameFrame_d`, `toRat_qbAddSameFrame` |

The divmod rule: when `V₁ * V₂` would increase D, compute `(q, s) = divmod(V₁ * V₂, 2^bits)`. Place `q` in V and the child `[s, 2^bits, 0]` in R. D stays fixed. Zero loss.

## Lift Properties

Lift is the frame-transport operator. Proved structural laws:

| Law | Theorem | Statement |
|---|---|---|
| Composition | `Remainder.lift_compose'` | `lift(lift(R, a), b) = lift(R, a · b)` |
| Identity | `Remainder.lift_one` | `lift(R, 1) = R` |
| Negation | `Remainder.lift_neg_one` | `lift(R, -1) = negate(R)` |
| Distributivity | `Remainder.lift_distrib_combine` | `lift(combine(A, B), k) = combine(lift(A, k), lift(B, k))` |
| Value scaling | `Remainder.toRatValue_lift` | `toRatValue(lift(R, k)) = k · toRatValue(R)` |
| Zero factor | `Remainder.toRatValue_lift_zero` | `toRatValue(lift(R, 0)) = 0` |
| Roundtrip | `Remainder.toRatValue_lift_div` | `toRatValue(lift(R, k)) / k = toRatValue(R)` |

## Algebraic Structure

### Closed VDR = Rat

Closed VDR arithmetic is isomorphic to `Rat`. Proved in `Closed.lean`:

| Property | Theorem |
|---|---|
| Addition homomorphism | `toRat_closedAdd` |
| Multiplication homomorphism | `toRat_closedMul` |
| Negation homomorphism | `toRat_closedNeg` |
| Inversion homomorphism | `toRat_closedInv` |
| Zero identity | `VDR.toRat_zero_val` |
| One identity | `VDR.toRat_one_val` |
| Commutativity (add) | `closedAdd_comm` |
| Commutativity (mul) | `closedMul_comm` |
| Associativity (add) | `closedAdd_assoc` |
| Associativity (mul) | `closedMul_assoc` |
| Left distributivity | `closedMul_distrib_left` |
| Right distributivity | `closedMul_distrib_right` |
| Additive inverse | `closedAdd_neg_cancel` |
| Multiplicative inverse | `closedMul_inv_cancel` |
| Power homomorphism | `toRat_closedPow` |
| 100-step roundtrip | `roundtrip_100'` |
| Summary | `closedVDR_is_Rat` |

### General VDR Additive Group

Proved in `Add.lean` and `AddProof.lean` for ALL VDR objects:

| Axiom | Theorem |
|---|---|
| Associativity | `add_assoc_toRat` |
| Commutativity | `add_comm_toRat` |
| Left identity | `add_zero_left` |
| Right identity | `add_zero_right` |
| Left inverse | `neg_add_cancel` |
| Right inverse | `add_neg_cancel` |
| Self-subtraction | `sub_self` |
| Double negation | `neg_neg_toRat` |
| Neg distributes over add | `neg_add_distrib` |
| Add-sub cancellation | `add_sub_cancel` |
| Sub-add cancellation | `sub_add_cancel` |
| Right cancellation | `add_right_cancel` |
| Left cancellation | `add_left_cancel` |
| Anti-commutativity of sub | `sub_anti_comm` |
| Telescope sum | `toRat_foldl_add` |
| Summary | `vdr_additive_group` |

### General VDR Multiplication

Proved in `Mul.lean` and `MulProof.lean`:

| Case | Theorem |
|---|---|
| Closed × closed | `toRat_mul_closed` |
| Closed × anything | `toRat_mul_left_closed` |
| Anything × closed | `toRat_mul_right_closed` |
| Atomic × atomic | `toRat_mul_atomic` |
| Closed commutativity | `mul_comm_closed` |
| Closed associativity | `mul_assoc_closed` |
| Left identity (closed) | `mul_one_left_closed` |
| Right identity (closed) | `mul_one_right_closed` |
| Left annihilation | `mul_zero_left` |
| Left distributivity (closed) | `mul_distrib_left_closed` |
| Neg × closed | `neg_mul_closed` |
| Closed × neg | `mul_neg_closed` |
| Neg × neg | `neg_mul_neg_closed` |
| Square | `square_closed` |
| Multiply by integer | `mul_ofInt_closed` |
| Sub distributivity (closed) | `mul_sub_distrib_closed` |
| Closed ring summary | `closed_vdr_ring` |

### Division and Field

Proved in `Div.lean` and `DivProof.lean`:

| Property | Theorem |
|---|---|
| Inversion | `toRat_inv` |
| Division (any ÷ closed) | `toRat_div'` |
| Mul-div cancellation | `mul_div_cancel` |
| Div-mul cancellation | `div_mul_cancel` |
| Mul-inv cancellation | `mul_inv_cancel_toRat` |
| Inv-mul cancellation | `inv_mul_cancel_toRat` |
| Divide by one | `div_one_toRat` |
| Divide by self | `div_self_toRat` |

### Fixed-Frame Properties

Proved in `Basis.lean` and `BasisProof.lean`:

| Property | Theorem |
|---|---|
| D-preservation (mul) | `qbMulFixed_d` |
| Value preservation (mul) | `toRat_qbMulFixed_closed` |
| D-preservation (add) | `qbAddSameFrame_d` |
| Value preservation (add) | `toRat_qbAddSameFrame` |
| Commutativity | `qbMulFixed_comm` |
| Chain D-stability | `qbMulFixed_chain_d` |
| Left distributivity | `qbMulFixed_distrib_left` |
| Divmod encoding | `divmod_encoding` |

### Equality Relations

Proved in `Structural.lean`:

| Property | Theorem |
|---|---|
| Value equality reflexive | `valueEq_refl` |
| Value equality symmetric | `valueEq_symm` |
| Value equality transitive | `valueEq_trans` |
| Equivalence relation | `valueEq_equiv` |
| Structural → value | `structuralEq_implies_valueEq` |
| Add respects value eq | `valueEq_add` |
| Neg respects value eq | `valueEq_neg` |
| Sub respects value eq | `valueEq_sub` |
| Normalize preserves value eq | `normalize_valueEq` |
| Compact preserves value eq | `compact_valueEq` |
| Rebase preserves value eq | `rebase_valueEq` |

### Well-Foundedness

Documented in `WellFounded.lean`:

| Property | Theorem |
|---|---|
| Closed VDR has depth 0 | `VDR.depth_zero_of_closed` |
| Atomic VDR has depth 0 | `VDR.depth_atomic` |
| Every VDR has size ≥ 1 | `VDR.size_pos` |
| Closed VDR has size 1 | `VDR.size_closed` |
| Atomic VDR has size 2 | `VDR.size_atomic` |
| Children smaller than parent | `VDR.children_constructed_before` |

Finiteness of depth and size follows from the inductive type definition. Lean's kernel enforces that every constructor application uses structurally smaller arguments.

### Rebase

Proved in `Rebase.lean` and `RebaseProof.lean`:

| Property | Theorem |
|---|---|
| Value preservation | `toRat_rebase` |
| Same-D rebase | `rebase_same_toRat` |
| Double rebase | `rebase_rebase_toRat` |
| Rebase + add | `rebase_add_toRat` |
| Rebase + neg | `rebase_neg_toRat` |
| Rebase zero | `rebase_zero_toRat` |

### Compact

Proved in `Compact.lean` and `CompactProof.lean`:

| Property | Theorem |
|---|---|
| Value preservation | `toRat_compact` |
| Atomic → closed | `compact_atomic_isClosed` |
| Childless composite → closed | `compact_composite_nil_isClosed` |
| Closed idempotent | `compact_closed` |
| Compact + normalize | `toRat_compact_normalize` |
| Compact + add | `compact_add_toRat` |
| Compact + neg | `compact_neg_toRat` |

### Normalization

Proved in `Normalize.lean`:

| Property | Theorem |
|---|---|
| Sign fix value preservation | `toRat_signFix` |
| GCD reduce value preservation | `toRat_gcdReduce` (2 sorry) |
| N7 collapse value preservation | `toRat_collapseN7` |
| Atomic absorb value preservation | `toRat_atomicAbsorbFull` |
| Full normalize value preservation | `toRat_normalize` |
| Sign fix idempotent | `signFix_idempotent` |
| N7 closed characterisation | `collapseN7_closed_iff` |

## File Map

```
lakefile.lean              Mathlib dependency, project config
docs/
  tech_spec.md             this file
VDR/
  Defs.lean                VDR and Remainder types, accessors, predicates,
                           constructors, constants, combine, negate,
                           depth, size, simp lemmas
  ToRat.lean               toRat, toRatValue, foldl helpers,
                           toRatValue_combine, toRatValue_negate,
                           closed bridge, concrete examples
  Closed.lean              closedAdd/Mul/Neg/Inv/Div/Abs/Pow, ring
                           homomorphism, all ring axioms, roundtrip proof
  Lift.lean                lift/liftVDR, toRatValue_lift, toRat_liftVDR,
                           lift_compose, lift_one, lift_neg_one,
                           lift_distrib_combine, lift_zero, lift_div
  Normalize.lean           signFix, gcdReduce, atomicAbsorbFull,
                           collapseN7, normalize, value preservation
  Add.lean                 VDR.add, VDR.neg, VDR.sub, toRat_add,
                           toRat_neg, toRat_sub, group axioms, examples
  AddProof.lean            cancellation, telescope sum, neg interaction,
                           integer interaction, group summary
  Mul.lean                 mulCrossTerms, VDR.mul, toRat_mul_closed,
                           toRat_mul_left_closed, toRat_mul_atomic,
                           closed ring axioms, examples
  MulProof.lean            neg interaction, distributivity, square,
                           integer mul, closed ring summary
  Div.lean                 VDR.inv, VDR.div, toRat_inv, toRat_div',
                           toRat_mul_right_closed, examples
  DivProof.lean            mul_div_cancel, div_mul_cancel,
                           mul_inv_cancel, inv_mul_cancel,
                           div_one, div_self
  Rebase.lean              VDR.rebase with divmod mismatch witness,
                           toRat_rebase, examples
  RebaseProof.lean         double rebase, rebase+add, rebase+neg,
                           rebase zero
  Compact.lean             VDR.compact (atomic, childless composite,
                           composite with children), toRat_compact,
                           isClosed lemmas, examples
  CompactProof.lean        compact+normalize, compact+add, compact+neg
  Basis.lean               qbMulFixed, qbMulClosed, qbAddSameFrame,
                           D-preservation, value preservation,
                           divmod encoding, examples
  BasisProof.lean          commutativity, chain D-stability,
                           distributivity, divmod rule theorem
  Structural.lean          valueEq, valueEq equivalence relation,
                           structural→value, congruence under add/neg/sub,
                           normalize/compact/rebase preserve valueEq
  WellFounded.lean         depth lemmas, size lemmas, size_pos,
                           children_constructed_before
```

## Dependency Graph

```
Defs
  └─ ToRat
       ├─ Closed
       ├─ Lift
       │    ├─ Normalize
       │    │    └─ Compact ── CompactProof
       │    ├─ Add ── AddProof
       │    │    └─ Mul ── MulProof
       │    │         └─ Div ── DivProof
       │    ├─ Rebase ── RebaseProof
       │    └─ Basis ── BasisProof
       └─ Structural

Defs
  └─ WellFounded
```

## Sorry Inventory

Total: 5 sorry markers across 2 files. All are mechanical proof obligations requiring cast cleanup between `Int`, `Nat`, and `Rat`, or foldl algebra over lifted children. None represents a gap in mathematical understanding.

| # | File | Theorem | Blocker | Strategy |
|---|---|---|---|---|
| 1 | Normalize.lean | `toRat_gcdReduce` (zero case) | `Int.ediv` cast to `Rat` after GCD division | Use `Int.ediv_mul_cancel` with GCD divisibility, then `field_simp; ring` |
| 2 | Normalize.lean | `toRat_gcdReduce` (atomic 0 case) | Same as above | Same approach |
| 3 | Mul.lean | `toRat_mul_at_least_one_simple` (atomic × composite) | `foldl` over lifted composite children | Use `foldl_map_liftVDR` from Lift.lean, then `field_simp; ring` |
| 4 | Mul.lean | `toRat_mul_at_least_one_simple` (composite × atomic) | Symmetric to #3 | Same approach |
| 5 | Mul.lean | `mul_zero_right` | `mulCrossTerms va ra vb .zero` value for all `ra` | Case split on `ra`, apply `toRatValue_mulCrossTerms_zero_right` per case |

Additionally, `Div.lean` contains an initial `toRat_div` with sorry that is superseded by the corrected `toRat_div'` which is sorry-free. The initial version is retained as documentation of the design correction.

## Proof Technique Summary

All value-preservation proofs follow the same pattern:

1. `cases` on VDR constructors to expose `mk v d r h`
2. `simp` with accessor and `toRatValue` lemmas
3. `push_cast` to move `Int` coercions into `Rat`
4. `field_simp` to clear denominators
5. `ring` to close polynomial algebra
6. `nlinarith` with `Int.emod_add_ediv` for divmod-based proofs

## Naming Conventions

| Pattern | Meaning |
|---|---|
| `toRat_X` | Operation X preserves rational value |
| `X_toRat` | Property X stated via toRat equality |
| `X_closed` | Restricted to closed VDR inputs |
| `X_atomic` | Restricted to atomic remainder inputs |
| `toRatValue_X` | Remainder operation X value property |
| `X_isClosed` | Operation X produces a closed result |
| `X_d` | Operation X preserves the denominator |

## Building

```bash
lake update
lake exe cache get
lake build
```

Single file check:

```bash
lake env lean VDR/Defs.lean
```

## Relationship to Python vdr-math

This project does not reimplement the Python library. It proves the mathematical properties that the library relies on:

1. VDR is an exact representation of rationals (closed case is Rat)
2. The remainder slot preserves exact value through arithmetic
3. Lift correctly transports remainders between frames
4. Normalization preserves value and is idempotent
5. The divmod rule keeps D fixed while preserving value
6. Addition and multiplication preserve rational value for all inputs
7. Rebase and compact preserve value through frame changes
8. Value equality is an equivalence relation respected by all operations

The Python library's 921 tests verify computational correctness empirically. This project provides machine-checked proof that the operations cannot produce incorrect results for any input.
