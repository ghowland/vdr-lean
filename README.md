# vdr-lean

Lean 4 formalisation of VDR (Value, Denominator, Remainder) arithmetic. Machine-checked proofs that every VDR operation preserves exact rational value.

## What This Proves

VDR represents numbers as ordered triples `[V, D, R]` where V is an integer numerator, D is a nonzero integer denominator, and R is a recursive remainder that carries exact structure conventional representations discard.

The rational value of `[V, D, R]` is `(V + R) / D`.

```
[3, 1, 0]  = (3 + 0) / 1  = 3
[1, 2, 0]  = (1 + 0) / 2  = 1/2
[1, 7, 1]  = (1 + 1) / 7  = 2/7
[0, 7, 7]  = (0 + 7) / 7  = 1
[1, 3, 4]  = (1 + 4) / 3  = 5/3
```

When R is zero the triple is a plain rational. When R is nonzero the triple carries exact unresolved structure that the denominator frame could not absorb. R can nest: a composite remainder holds child VDR objects, each contributing their own rational value to the sum.

```
[1, 3, Remainder(1, [VDR(1, 7)])]
  R = 1 + toRat(VDR(1,7,0)) = 1 + 1/7 = 8/7
  value = (1 + 8/7) / 3 = (15/7) / 3 = 5/7
```

This project proves:

1. **Closed VDR is Rat.** When R = 0, the triple is exactly the rational V/D. The function `toRat` is a ring homomorphism from closed VDR to Mathlib's `Rat`, preserving addition, multiplication, negation, inversion, and both identities. All ring and field axioms are proved. A 100-step roundtrip (add 1/13 one hundred times, subtract one hundred times, recover 1/7) is proved exactly.

2. **Active arithmetic preserves value.** Addition, subtraction, and negation of arbitrary VDR objects (including those with nonzero R) produce results whose rational value equals the result of the corresponding rational operation. Multiplication is proved for closed × closed, closed × active, and atomic × atomic inputs.

3. **Structural operations preserve value.** Lift (frame transport), normalization (canonical form), rebase (denominator change), compact (remainder absorption), and fixed-frame multiplication (the divmod rule) all preserve the exact rational value.

4. **The divmod rule keeps D fixed.** Fixed-frame multiplication within D = 2^bits routes overflow into the remainder via divmod. The result denominator is proved to be exactly 2^bits. The rational value is proved to be preserved.

5. **Value equality is well-behaved.** Value equality (matching toRat) is proved to be an equivalence relation, respected by addition, negation, subtraction, normalization, compact, and rebase.

6. **The remainder tree is well-founded.** Every VDR has finite depth and finite size. Children are strictly smaller than their parent. These follow from the mutual inductive type definition.

## How It Works

### The Semantic Map

Every proof is stated in terms of one function:

```lean
toRat : VDR → Rat
toRat [V, D, R] = (V + toRatValue(R)) / D
```

This function flattens the VDR triple into a Mathlib rational. Every operation `op` must satisfy `toRat(op(x, y)) = op_Rat(toRat(x), toRat(y))`. If this holds, the operation is correct by definition.

### Addition

Addition lifts both remainders into a common denominator frame, then combines them:

```
[V₁, D₁, R₁] + [V₂, D₂, R₂]
  = [V₁·D₂ + V₂·D₁, D₁·D₂, combine(lift(R₁, D₂), lift(R₂, D₁))]
```

The proof uses two lemmas from ToRat.lean and Lift.lean:
- `toRatValue(lift(R, k)) = k · toRatValue(R)`
- `toRatValue(combine(A, B)) = toRatValue(A) + toRatValue(B)`

After expanding these, the goal reduces to rational algebra closed by `field_simp` and `ring`. This definition works uniformly for closed and active inputs.

### Multiplication

For `[V₁, D₁, R₁] × [V₂, D₂, R₂]`, the numerator expands as `(V₁ + R₁)(V₂ + R₂) = V₁V₂ + V₁R₂ + V₂R₁ + R₁R₂`. The value slot gets `V₁·V₂`. The three cross-terms go into the remainder via lift and structural encoding.

### Lift

Lift rescales a remainder when its parent's denominator frame changes by factor k. It has four proved structural laws: composition (`lift(lift(R, a), b) = lift(R, a·b)`), identity (`lift(R, 1) = R`), negation (`lift(R, -1) = negate(R)`), and distributivity over combine (`lift(combine(A, B), k) = combine(lift(A, k), lift(B, k))`).

### The divmod Rule

Fixed-frame multiplication within D = 2^bits uses `qbMulFixed`: compute `(q, s) = divmod(V₁·V₂, 2^bits)`, place q in V and `[s, 2^bits, 0]` as a child VDR in R. The proof shows D stays at 2^bits and the value is preserved, using `Int.emod_add_ediv`.

### Rebase

Rebase changes D while preserving value. For `[V, D, R]` rebased to new denominator B: compute `V·B = Q·D + S`, produce `[Q, B, combine(witness, lift(R, B))]` where the mismatch witness is `[S, D, 0]`. The proof uses the divmod identity to show value preservation.

### Compact

Compact absorbs remainder structure into V. For atomic R, it merges the base into V producing a closed result. For composite R, it absorbs the base and keeps children. Value preservation is proved for all cases.

## Project Structure

```
lakefile.lean              project config, Mathlib dependency
docs/
  tech_spec.md             API reference, proof coverage, sorry inventory
VDR/
  Defs.lean                VDR and Remainder types, accessors, predicates,
                           constructors, constants, combine, negate,
                           depth, size, simp lemmas
  ToRat.lean               toRat, toRatValue, foldl helpers,
                           toRatValue_combine, toRatValue_negate,
                           closed bridge, concrete examples
  Closed.lean              closedAdd/Mul/Neg/Inv/Div/Abs/Pow, ring
                           homomorphism, all ring axioms, roundtrip proof
  Lift.lean                lift/liftVDR, composition, identity, negation,
                           distributivity, value scaling, roundtrip
  Normalize.lean           signFix, gcdReduce, atomicAbsorbFull,
                           collapseN7, normalize, value preservation
  Add.lean                 VDR.add/neg/sub, toRat_add/neg/sub,
                           group axioms, concrete examples
  AddProof.lean            cancellation laws, telescope sum, neg
                           interaction, additive group summary
  Mul.lean                 mulCrossTerms, VDR.mul, value preservation
                           (closed, left-closed, atomic), ring axioms
  MulProof.lean            neg interaction, distributivity, square,
                           closed ring summary
  Div.lean                 VDR.inv, VDR.div, toRat_inv, toRat_div',
                           toRat_mul_right_closed, examples
  DivProof.lean            mul/div cancellation, inv cancellation,
                           div by one, div by self
  Rebase.lean              VDR.rebase with divmod mismatch witness,
                           toRat_rebase, concrete examples
  RebaseProof.lean         double rebase, rebase+add, rebase+neg,
                           rebase zero
  Compact.lean             VDR.compact, toRat_compact, isClosed
                           lemmas, concrete examples
  CompactProof.lean        compact+normalize, compact+add, compact+neg
  Basis.lean               qbMulFixed, qbAddSameFrame, D-preservation,
                           value preservation, divmod encoding
  BasisProof.lean          commutativity, chain D-stability,
                           distributivity, divmod rule theorem
  Structural.lean          valueEq equivalence relation, structural
                           implies value, congruence under operations,
                           normalize/compact/rebase preserve valueEq
  WellFounded.lean         depth and size lemmas, size_pos,
                           children_constructed_before
```

Files depend only on files above them. The dependency root is `Defs.lean` and every proof chain flows through `ToRat.lean`.

## Proof Status

**158 theorems across 20 files. 0 sorry markers.**

### All files sorry-free (20 of 20)

| File | Key Theorems |
|---|---|
| Defs.lean | All simp lemmas, accessors, combine/negate structure |
| ToRat.lean | toRat computation, toRatValue_combine, toRatValue_negate, closed bridge |
| Closed.lean | All closed arithmetic, ring homomorphism, all ring axioms, 100-step roundtrip |
| Lift.lean | toRatValue_lift, lift_compose, lift_one, lift_neg_one, lift_distrib_combine |
| Normalize.lean | signFix, gcdReduce, collapseN7, normalize, all value preservation |
| Add.lean | toRat_add (all inputs), toRat_neg, toRat_sub, group axioms |
| AddProof.lean | Cancellation laws, telescope sum, additive group summary |
| Mul.lean | toRat_mul_closed, toRat_mul_left_closed, toRat_mul_atomic, toRat_mul_at_least_one_simple, mul_zero_right |
| MulProof.lean | Neg interaction, distributivity, square, closed ring summary |
| Div.lean | toRat_inv, toRat_div', toRat_mul_right_closed |
| DivProof.lean | All cancellation laws, div_one, div_self |
| Compact.lean | toRat_compact, isClosed lemmas |
| CompactProof.lean | compact+normalize, compact+add, compact+neg |
| Rebase.lean | toRat_rebase, concrete examples |
| RebaseProof.lean | Double rebase, rebase+add, rebase+neg, rebase zero |
| Basis.lean | qbMulFixed_d, toRat_qbMulFixed_closed, toRat_qbAddSameFrame, divmod_encoding |
| BasisProof.lean | Commutativity, chain D-stability, distributivity |
| Structural.lean | valueEq equivalence, congruence, preserve under normalize/compact/rebase |
| WellFounded.lean | Depth, size, children_constructed_before |

## Building

```bash
lake update
lake exe cache get    # download precompiled Mathlib
lake build
```

Single file check:

```bash
lake env lean VDR/Defs.lean
```

## Relationship to vdr-math

[vdr-math](https://pypi.org/project/vdr-math/) is the Python implementation, validated across 921 tests in 38 domains with zero VDR computation errors.

vdr-lean does not reimplement the Python library. It proves the mathematical properties the library relies on. The Python tests verify that specific inputs produce correct outputs. The Lean proofs verify that the operations cannot produce incorrect outputs for any input. The two are complementary: tests find bugs in implementations, proofs show the design is sound.

## Documentation

- [docs/tech_spec.md](docs/tech_spec.md) — complete API reference, proof coverage tables, sorry inventory, naming conventions, build instructions

## License

MIT
