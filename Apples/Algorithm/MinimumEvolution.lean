module

public import Apples.Description.Placement
public import Mathlib.Tactic.Linarith

/-! # The minimum evolution criterion

The paper's paragraph *Minimum evolution* (`txt:me`): after computing `x₁` and `x₂` on each edge
by least squares, APPLES-ME chooses the placement of minimum total branch length, "equivalent to
using `argmin_u x₁`, since the value of `x₂` does not contribute to total branch length". The
total length of `P(u, x₁, x₂)` is that of `T` plus `x₁` (`RootedTree.place_length`), so the two
choices are the same, whatever the values `x₁(u)`, `x₂(u)` chosen on the edges.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

/-- **Minimum evolution is `argmin_u x₁`** (`txt:me`): for any values `x₁(v)`, `x₂(v)` on the
edges, a node `u` minimizes the total length of `P(v, x₁(v), x₂(v))` over the nodes `v` other than
the root exactly when it minimizes `x₁(v)`. -/
theorem isMinOn_length_iff (hT : T.IsTree) (x₁ x₂ : V → ℝ) {u : V} (hu : u ≠ T.root) :
    IsMinOn (fun v => (T.place v (x₁ v) (x₂ v)).length) {v | v ≠ T.root} u ↔
      IsMinOn x₁ {v | v ≠ T.root} u := by
  have hlen : ∀ v ∈ {v : V | v ≠ T.root},
      (T.place v (x₁ v) (x₂ v)).length = T.length + x₁ v :=
    fun v hv => RootedTree.place_length hT hv
  simp only [isMinOn_iff]
  constructor
  · intro h v hv
    have := h v hv
    rw [hlen v hv, hlen u hu] at this
    linarith
  · intro h v hv
    rw [hlen v hv, hlen u hu]
    linarith [h v hv]

end Apples
