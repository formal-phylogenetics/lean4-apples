module

public import Apples.Algorithm.Cost
public import Mathlib.Data.List.Sort

/-! # Theorem 1 needs a phylogenetic tree

The paper's tree is "a weighted connected acyclic undirected graph". With nodes of degree two, the
number of nodes is not bounded by a function of the number `n` of leaves, and neither is the work of
the algorithm of Theorem 1: on the path with two leaves and `N` nodes between them, it performs at
least `436 (N + 2) − 628` operations (`apples_time_pathTree`). Theorem 1 states its `Θ(n)` bound for
phylogenetic trees, with no node of degree two (`RootedTree.IsPhylogenetic`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

/-- The path with the nodes `0, 1, …, N + 1`, rooted at its leaf `0`, each node the parent of the
next: a tree with two leaves, `0` and `N + 1`, and `N` nodes of degree two. -/
def pathTree (N : ℕ) : RootedTree (Fin (N + 2)) where
  root := 0
  parent := fun v => ⟨v.val - 1, by omega⟩
  len := fun _ => 1

theorem pathTree_iterate (N m : ℕ) (v : Fin (N + 2)) :
    ((pathTree N).parent^[m] v).val = v.val - m := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [pathTree]
    omega

theorem pathTree_root (N : ℕ) : (pathTree N).root = 0 := rfl

theorem pathTree_mem_children (N : ℕ) {v w : Fin (N + 2)} :
    w ∈ (pathTree N).children v ↔ w.val = v.val + 1 := by
  rw [RootedTree.mem_children, pathTree_root]
  simp only [pathTree, ne_eq, Fin.ext_iff, Fin.val_zero]
  omega

theorem pathTree_isRootedAtLeaf (N : ℕ) : (pathTree N).IsRootedAtLeaf := by
  refine ⟨⟨Fin.ext (by simp [pathTree]), fun v => ⟨v.val, Fin.ext ?_⟩⟩, ?_⟩
  · rw [pathTree_iterate, pathTree_root, Nat.sub_self, Fin.val_zero]
  · rw [Finset.card_eq_one]
    refine ⟨1, Finset.ext fun w => ?_⟩
    rw [pathTree_mem_children, Finset.mem_singleton, pathTree_root, Fin.ext_iff, Fin.val_zero,
      Fin.val_one]

theorem pathTree_isLeaf (N : ℕ) {v : Fin (N + 2)} :
    (pathTree N).IsLeaf v ↔ v.val = 0 ∨ v.val = N + 1 := by
  unfold RootedTree.IsLeaf
  rw [pathTree_root, Fin.ext_iff, Fin.val_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [pathTree_mem_children]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      by_contra hne
      exact h ⟨v.val + 1, by omega⟩ rfl
  · rintro (h | h)
    · exact Or.inl h
    · right
      intro w hw
      have := w.isLt
      omega

theorem card_leaves_pathTree (N : ℕ) : (pathTree N).leaves.card = 2 := by
  have : (pathTree N).leaves = {0, Fin.last (N + 1)} := by
    ext v
    rw [RootedTree.mem_leaves, pathTree_isLeaf, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  rw [this, Finset.card_pair]
  exact fun h => by simpa using congrArg Fin.val h

/-- The nodes from the far leaf `N + 1` to the root: a post-order of the path. -/
theorem isPostorder_pathTree (N : ℕ) :
    IsPostorder (pathTree N) (List.finRange (N + 2)).reverse := by
  refine ⟨List.nodup_reverse.2 (List.nodup_finRange _), fun v => by simp, fun v hv => ?_⟩
  have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext (by rw [pathTree_root, Fin.val_zero, h]))
  have hlt : (pathTree N).parent v < v := by
    rw [Fin.lt_def]
    simp only [pathTree]
    omega
  rw [show [v, (pathTree N).parent v] = [(pathTree N).parent v, v].reverse from rfl,
    List.reverse_sublist]
  refine List.sublist_of_subperm_of_pairwise (r := (· < ·)) ?_ (by simpa using hlt)
    (List.pairwise_lt_finRange _)
  exact List.subperm_of_subset (by simpa using hlt.ne) (by simp)

/-- **Without phylogenetic trees, Theorem 1's bound fails**: on the path with two leaves and `N`
nodes of degree two, `apples` performs at least `436 (N + 2) − 628` operations, without bound as
`N` grows, while `n = 2`. -/
theorem apples_time_pathTree (N : ℕ) {ord : List (Fin (N + 2))}
    (hord : IsPostorder (pathTree N) ord) (δ : Fin (N + 2) → ℝ) (k : ℕ) :
    436 * (N + 2) ≤ (apples (pathTree N) ord δ k).time + 628 := by
  rw [apples_time (pathTree_isRootedAtLeaf N) hord, Fintype.card_fin]
  nlinarith

end Apples
