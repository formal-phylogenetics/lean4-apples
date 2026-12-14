# General mathematics

Lemmas that say nothing about phylogenetics, filed by field as Mathlib files them and named as
Mathlib would name them, so that they can be contributed to Mathlib. They import only Mathlib.

| Module | Content | Where it could go |
| --- | --- | --- |
| [`Apples.Basic.Algebra.BigOperators.SymmDiff`](Algebra/BigOperators/SymmDiff.lean) | [`Finset.sum_symmDiff`](Algebra/BigOperators/SymmDiff.lean#L21): the sum over `s ∆ t` is the sum over `s` plus the sum over `t` less twice the sum over `s ∩ t` | Mathlib, `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` |
| [`Apples.Basic.Analysis.Convex.Quadratic`](Analysis/Convex/Quadratic.lean) | [`Matrix.PosSemidef.convexOn_quadratic`](Analysis/Convex/Quadratic.lean#L21): `x ↦ c + b ⬝ᵥ x + x ⬝ᵥ A x` is convex when `A` is positive semidefinite | Mathlib, beside `Matrix.PosSemidef`, or `Mathlib/Analysis/Convex/` |

Before adding one, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a lemma
that a second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).
