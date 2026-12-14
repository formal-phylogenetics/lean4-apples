module

public import Apples.Description.Placement

/-! # The delta error

The paper's section *Evaluation Procedure*: the accuracy of a placement tree `P` of a query `q` on
a backbone `T` on the leaves `L` is measured against the true tree `T*` on `L ∪ {q}` by the delta
error of Eq. (6) (`eq:6`), `Δe(P) = |B(T*) ∖ B(P)| - |B(T*|_L) ∖ B(T)|`, where `B(·)` is the set of
bipartitions of a tree and `T*|_L` is the true tree restricted to `L`. The paper notes that
`Δe(P) ≥ 0` "because adding `q` cannot decrease the number of missing branches in `T`"
(`txt:delta-nonneg`).

The bipartitions are given by their sides away from the leaf `1` (`RootedTree.clusters`), as sets of
leaves `node i` and `q`. The true tree is given by the family `Bstar` of its bipartitions; its
restriction to `L` has as bipartitions the restrictions of those of `T*` that are not trivial
(`restrict`, removing the empty side), which is how restricting a tree acts on its bipartitions.
The inequality holds for every family `Bstar`, because `P` induces `T`
(`RootedTree.place_clusters_restrict`): each bipartition of `T*|_L` missing from `T` lifts to a
bipartition of `T*`, missing from `P`, and distinct ones lift to distinct ones.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The delta error** (`eq:6`) of the placement `P(u, x₁, x₂)` of `q` on `T`, against a true
tree on `L ∪ {q}` with the bipartitions `Bstar`. -/
def deltaError (Bstar : Finset (Finset (PNode V))) (T : RootedTree V) (u : V) (x₁ x₂ : ℝ) : ℤ :=
  ((Bstar \ (T.place u x₁ x₂).clusters).card : ℤ) -
    (((Bstar.image RootedTree.restrict).erase ∅ \ T.clusters).card : ℤ)

/-- **`Δe(P) ≥ 0`** (`txt:delta-nonneg`). -/
theorem deltaError_nonneg (Bstar : Finset (Finset (PNode V))) {T : RootedTree V} (hT : T.IsTree)
    {u : V} (hu : u ≠ T.root) (x₁ x₂ : ℝ) : 0 ≤ deltaError Bstar T u x₁ x₂ := by
  sorry

end Apples
