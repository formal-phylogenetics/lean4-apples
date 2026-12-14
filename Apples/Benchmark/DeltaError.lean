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

The paper also notes that the placement of `q` at its place in the estimated backbone, the de novo
placement, can have a nonzero delta error, the backbone not being the true tree (`txt:denovo`):
`deltaError_denovo_pos` gives an example.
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
  rw [deltaError, sub_nonneg, Nat.cast_le]
  -- each bipartition of `T*|_L` missing from `T` lifts to one of `T*` missing from `P`
  have hlift : ∀ A ∈ (Bstar.image RootedTree.restrict).erase ∅ \ T.clusters,
      ∃ B ∈ Bstar \ (T.place u x₁ x₂).clusters, RootedTree.restrict B = A := by
    intro A hA
    obtain ⟨hA, hAT⟩ := Finset.mem_sdiff.1 hA
    obtain ⟨hA0, hA⟩ := Finset.mem_erase.1 hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA
    refine ⟨B, Finset.mem_sdiff.2 ⟨hB, fun hBP => hAT ?_⟩, rfl⟩
    rw [← RootedTree.place_clusters_restrict hT hu x₁ x₂]
    exact Finset.mem_erase.2 ⟨hA0, Finset.mem_image.2 ⟨B, hBP, rfl⟩⟩
  choose! g hg hgA using hlift
  exact Finset.card_le_card_of_injOn g (fun A hA => hg A hA)
    (fun A hA A' hA' h => by rw [← hgA A hA, ← hgA A' hA', h])

/-- The backbone `((a, b), (c, d))`, rooted at the leaf `a = 0`: the node `1` joins `a` to the rest,
`3` is the parent of the cherry `(c, d)`, and `2`, `4`, `5` are the leaves `b`, `c`, `d`. -/
def quartetTree : RootedTree (Fin 6) := ⟨0, ![0, 0, 1, 1, 3, 3], fun _ => 1⟩

/-- From every node of `quartetTree`, three steps up reach the root `0`. -/
private theorem dn_iterate_three (v : Fin 6) : quartetTree.parent^[3] v = 0 := by
  fin_cases v <;> rfl

theorem quartetTree_isPhylogenetic : quartetTree.IsPhylogenetic :=
  ⟨⟨⟨rfl, fun u => ⟨3, dn_iterate_three u⟩⟩, by decide⟩, by decide⟩

/-- The ancestors of a node of `quartetTree` are the nodes reached from it in at most three steps
up. -/
private theorem dn_isAncestor_iff {w v : Fin 6} :
    quartetTree.IsAncestor w v ↔ ∃ m : Fin 4, quartetTree.parent^[m] v = w := by
  constructor
  · rintro ⟨m, rfl⟩
    by_cases hm : m < 4
    · exact ⟨⟨m, hm⟩, rfl⟩
    · refine ⟨3, ?_⟩
      have h0 : ∀ k, quartetTree.parent^[k] (0 : Fin 6) = 0 := fun k =>
        Function.iterate_fixed rfl k
      change quartetTree.parent^[3] v = quartetTree.parent^[m] v
      rw [show m = (m - 3) + 3 by omega, Function.iterate_add_apply, dn_iterate_three, h0]
  · rintro ⟨m, h⟩
    exact ⟨m, h⟩

/-- The leaves at or below a node of `quartetTree`, in decidable terms. -/
private theorem dn_mem_below {u i : Fin 6} :
    i ∈ quartetTree.below u ↔
      (i = 0 ∨ quartetTree.children i = ∅) ∧ ∃ m : Fin 4, quartetTree.parent^[m] i = u := by
  rw [RootedTree.mem_below, dn_isAncestor_iff]
  rfl

/-- The only node of `quartetTree` other than the root with the leaves `{b, c, d}` below it is the
node `1`. -/
private theorem dn_eq_one_of_below_eq {v : Fin 6} (hv : v ≠ 0)
    (h : quartetTree.below v = quartetTree.below 1) : v = 1 := by
  have key : ∀ i, (i ∈ quartetTree.below v ↔ i ∈ quartetTree.below 1) := fun i => by rw [h]
  simp only [dn_mem_below] at key
  clear h
  revert v
  decide

/-- **The de novo placement can have a nonzero delta error** (`txt:denovo`): "placing `q` to the
same location as the backbone before leaving it out can still have a nonzero delta error because
the backbone tree is not the true tree". On the backbone `((a, b), (c, d))`, let the tree estimated
with `q` have `q` on the edge above the cherry `(c, d)`, and the true tree have `q` beside `a`, on
the edge above the node `1`. Putting `q` back where the estimated tree had it gives a positive
delta error. -/
theorem deltaError_denovo_pos :
    0 < deltaError (quartetTree.place 1 1 1).clusters quartetTree 3 1 1 := by
  have hT : quartetTree.IsTree := quartetTree_isPhylogenetic.1.1
  have h1 : (1 : Fin 6) ≠ quartetTree.root := by decide
  have h3 : (3 : Fin 6) ≠ quartetTree.root := by decide
  -- the true tree's bipartitions, restricted to the backbone's leaves, are the backbone's
  rw [deltaError, RootedTree.place_clusters_restrict hT h1, Finset.sdiff_self, Finset.card_empty,
    Nat.cast_zero, sub_zero, Nat.cast_pos, Finset.card_pos]
  -- the cluster `{b, c, d}` of the true tree is not a cluster of the placement tree
  refine ⟨(quartetTree.place 1 1 1).below (.node 1), Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.2 ⟨.node 1, Finset.mem_erase.2 ⟨by decide, Finset.mem_univ _⟩, rfl⟩
  have h2 : (2 : Fin 6) ∈ quartetTree.below 1 := by rw [dn_mem_below]; decide
  -- in the true tree, `q` is not below the node `1`: `t` is the parent of `1`
  have hq1 : PNode.q ∉ (quartetTree.place 1 1 1).below (.node 1) := by
    rw [RootedTree.mem_below]
    rintro ⟨-, hanc⟩
    rw [RootedTree.isAncestor_iff (RootedTree.place_isTree hT h1)] at hanc
    rcases hanc with hanc | ⟨-, hanc⟩
    · exact absurd hanc (by simp)
    rw [RootedTree.place_parent_q, RootedTree.place_isAncestor_t hT h1] at hanc
    rcases hanc with hanc | ⟨w, hw, hanc⟩
    · exact absurd hanc (by simp)
    cases hw
    have h10 : quartetTree.IsAncestor 1 quartetTree.root := hanc
    exact h1 ((RootedTree.isAncestor_root_iff hT).1 h10)
  intro hmem
  obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.1 hmem
  have hres := congrArg RootedTree.restrict hxeq
  rw [RootedTree.restrict_place_below_node hT h1] at hres
  cases x with
  | q =>
    rw [RootedTree.restrict_place_below_q] at hres
    rw [← hres] at h2
    simp at h2
  | t =>
    rw [RootedTree.restrict_place_below_t hT h3] at hres
    rw [← hres, dn_mem_below] at h2
    exact absurd h2 (by decide)
  | node v =>
    rw [RootedTree.restrict_place_below_node hT h3] at hres
    have hv : v ≠ 0 := by
      rintro rfl
      simp only [Finset.mem_erase, RootedTree.place_root] at hx
      exact hx.1 rfl
    obtain rfl := dn_eq_one_of_below_eq hv hres
    -- in the placement tree, `q` is below the node `1`, the parent of `t`
    refine hq1 (hxeq ▸ (RootedTree.mem_below _).2 ⟨RootedTree.place_isLeaf_q, 2, rfl⟩)

end Apples
