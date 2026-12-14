module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.SymmDiff

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Apples/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `Phylogenetics` or from any other repository of the collection.

## The objects of the paper

* `RootedTree V`: the backbone `T*`, a tree on the finite set of nodes `V` rooted at its leaf `1`,
  given by the parent `p(u)` of each node and the length `l(u)` of the edge `(p(u), u)`.
  `RootedTree.children` is `c(u)`, `RootedTree.below` is `g(u)`, `RootedTree.dist` is `d_uv`.
* `S`, `R`: the sums `S(a, b, u)` and `R(a, b, u)` of the paper (`S(a, 0, u) = S'(a, u)`).
* `RootedTree.place`: the placement tree `P(u, x₁, x₂)` of Fig. 1, on the nodes `PNode V`: those
  of `T`, the node `t` that subdivides the edge `(p(u), u)`, and the query `q`.
* `Q`: the least-squares error `Q(P(u, x₁, x₂))` of Eq. (2), with the weights `δ^{-k}`.

## The program

`apples` is the algorithm of Theorem 1, written in the cost semantics `Run`: a computation
returns its result `val`, the number `time` of elementary operations it performs, and the number
`space` of memory cells it allocates. The unit-cost model charges one unit for an arithmetic
operation on real numbers, a comparison, a test, a read or a write of a table entry, and a step
of a loop, and `|a| + 1` units for a power `δ^a` (repeated multiplication and one inversion).
Reading the parent of a node, the length of an edge or a distance `δ_qi` is a read of the input,
one unit; the binomial coefficients `C(b, j)`, `b ≤ B`, are constants of the program.
The tree is given as the input of a placement method reads it: its nodes in the order of a
post-order traversal (as a Newick string lists them), each with its parent, the length of the
edge above it and whether it is a leaf (`IsPostorder`). The tables `S` and `R` have one row per
node, with an entry for each exponent `a ∈ as` and each `b ≤ B`; a row is written as a whole, at
the cost of its entries.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical symmDiff

namespace Apples

-- BEGIN SHARED DEFINITIONS

/-- A rooted tree on the nodes `V`, as the paper's `T*`: each node `u` has a parent `parent u`,
`p(u)` in the paper (the root is its own parent), and `len u`, `l(u)` in the paper, is the
length of the edge `(p(u), u)`. Its defining property is `RootedTree.IsTree`. -/
structure RootedTree (V : Type) where
  /-- The root: leaf `1` of the paper. -/
  root : V
  /-- The parent `p(u)` of each node; the root is its own parent. -/
  parent : V → V
  /-- The length `l(u)` of the edge `(p(u), u)` above each node. -/
  len : V → ℝ

namespace RootedTree

variable {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V)

/-- `w` is `u` or an ancestor of `u`: it is on the path from `u` to the root. -/
def IsAncestor (w u : V) : Prop := ∃ m : ℕ, T.parent^[m] u = w

/-- `T` is a rooted tree: the root is its own parent, and every node reaches the root. -/
def IsTree : Prop := T.parent T.root = T.root ∧ ∀ u, T.IsAncestor T.root u

/-- The children `c(u)` of a node. -/
def children (u : V) : Finset V := univ.filter fun v => v ≠ T.root ∧ T.parent v = u

/-- A leaf: the root (leaf `1`, of degree one in the unrooted tree), or a node with no child. -/
def IsLeaf (u : V) : Prop := u = T.root ∨ T.children u = ∅

/-- The leaves `L = {1, …, n}`. -/
def leaves : Finset V := univ.filter T.IsLeaf

/-- `g(u)`: the leaves at or below `u`, those that have `u` on their path to the root. -/
def below (u : V) : Finset V := T.leaves.filter fun i => T.IsAncestor u i

/-- `T*`: a tree rooted at a leaf, that is, whose root has exactly one child (`1'` in the
paper). -/
def IsRootedAtLeaf : Prop := T.IsTree ∧ (T.children T.root).card = 1

/-- A phylogenetic tree rooted at a leaf: no node has degree two, that is, every node other than
the root that has children has at least two. -/
def IsPhylogenetic : Prop :=
  T.IsRootedAtLeaf ∧ ∀ u, u ≠ T.root → T.children u ≠ ∅ → 2 ≤ (T.children u).card

/-- The edges on the path from `u` to the root, each edge `(p(w), w)` named by its lower end
`w`. -/
def pathToRoot (u : V) : Finset V := univ.filter fun w => w ≠ T.root ∧ T.IsAncestor w u

/-- `d_uv`: the length of the path between `u` and `v`. Its edges are those that lie on exactly
one of the paths from `u` and from `v` to the root. -/
def dist (u v : V) : ℝ := ∑ w ∈ T.pathToRoot u ∆ T.pathToRoot v, T.len w

/-- The sum of the lengths of the edges of the tree. -/
def length : ℝ := ∑ w ∈ univ.erase T.root, T.len w

end RootedTree

/-- The nodes of a placement tree: those of the backbone (`node v`), the node `t` that subdivides
the edge where the query is placed, and the query `q`. -/
inductive PNode (V : Type) where
  | node (v : V)
  | t
  | q
  deriving DecidableEq

instance {V : Type} [Fintype V] : Fintype (PNode V) :=
  Fintype.ofEquiv (Option (Option V))
    { toFun := fun | none => .q | some none => .t | some (some v) => .node v
      invFun := fun | .q => none | .t => some none | .node v => some (some v)
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

namespace RootedTree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The placement tree `P(u, x₁, x₂)` (Fig. 1): the query `q` is added on the edge `(p(u), u)`,
creating the edges `(t, q)`, `(p(u), t)` and `(t, u)`, of lengths `x₁`, `x₂` and `l(u) - x₂`.
It is a placement for `u ≠ root`. -/
def place (T : RootedTree V) (u : V) (x₁ x₂ : ℝ) : RootedTree (PNode V) where
  root := .node T.root
  parent := fun
    | .node v => if v = u then .t else .node (T.parent v)
    | .t => .node (T.parent u)
    | .q => .t
  len := fun
    | .node v => if v = u then T.len u - x₂ else T.len v
    | .t => x₂
    | .q => x₁

end RootedTree

section Sums

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `S(a, b, u) = Σ_{i ∈ g(u)} δ_qi^a d_ui^b`. For `b = 0` it is `S'(a, u) = Σ_{i ∈ g(u)} δ_qi^a`.
The distances `δ_qi` from the query to the leaves are the values `δ i`. -/
def S (T : RootedTree V) (δ : V → ℝ) (a : ℤ) (b : ℕ) (u : V) : ℝ :=
  ∑ i ∈ T.below u, δ i ^ a * T.dist u i ^ b

/-- `R(a, b, u) = Σ_{i ∉ g(u)} δ_qi^a d_{p(u)i}^b`, for `u` other than the root. For `b = 0` it is
`R'(a, u) = Σ_{i ∉ g(u)} δ_qi^a`. -/
def R (T : RootedTree V) (δ : V → ℝ) (a : ℤ) (b : ℕ) (u : V) : ℝ :=
  ∑ i ∈ T.leaves \ T.below u, δ i ^ a * T.dist (T.parent u) i ^ b

/-- Eq. (2): the error `Q(P) = Σ_i w_qi (δ_qi - d_qi(P))²` of the placement `P = P(u, x₁, x₂)`,
with the weights `w_qi = δ_qi^{-k}`. -/
def Q (T : RootedTree V) (δ : V → ℝ) (k : ℕ) (u : V) (x₁ x₂ : ℝ) : ℝ :=
  ∑ i ∈ T.leaves, δ i ^ (-(k : ℤ)) * (δ i - (T.place u x₁ x₂).dist .q (.node i)) ^ 2

end Sums

/-! ### The cost semantics -/

/-- A computation, run: its result `val`, the number `time` of elementary operations it
performed, and the number `space` of memory cells it allocated. -/
structure Run (α : Type) where
  /-- The result. -/
  val : α
  /-- The number of elementary operations. -/
  time : ℕ
  /-- The number of memory cells allocated. -/
  space : ℕ

/-- `pure a` returns `a` at no cost; `x >>= f` runs `x`, then `f` on its result, and adds the
costs. -/
instance : Monad Run where
  pure a := ⟨a, 0, 0⟩
  bind x f := ⟨(f x.val).val, x.time + (f x.val).time, x.space + (f x.val).space⟩

/-- `c` elementary operations. -/
def tick (c : ℕ) : Run Unit := ⟨(), c, 0⟩

/-- The allocation of `c` memory cells. -/
def alloc (c : ℕ) : Run Unit := ⟨(), 0, c⟩

/-! ### The algorithm -/

section Algorithm

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The nodes listed in an order in which every node comes after its children, each node once:
the order of a post-order traversal. -/
def IsPostorder (T : RootedTree V) (ord : List V) : Prop :=
  ord.Nodup ∧ (∀ v, v ∈ ord) ∧ ∀ v, v ≠ T.root → [v, T.parent v].Sublist ord

/-- The sum of Eqs. (3) and (4) over one node `v`: `Σ_{j ≤ b} l^j C(b, j) X(a, b - j)`, where
`l = l(v)` and `X` is the row of `v` in a table. -/
def transfer (l : ℝ) (X : ℤ → ℕ → ℝ) (a : ℤ) (b : ℕ) : ℝ :=
  ∑ j ∈ range (b + 1), l ^ j * (b.choose j : ℝ) * X a (b - j)

/-- The cost of `transfer` for one entry `(a, b)`: for each `j ≤ b`, the next power of `l`, two
products, the read of `X(a, b - j)` and an addition. -/
def transferCost (b : ℕ) : ℕ := 5 * (b + 1)

/-- The cost of writing a row whose entry `(a, b)` costs `c b`, for `a ∈ as` and `b ≤ B`. -/
def rowCost (as : List ℤ) (B : ℕ) (c : ℕ → ℕ) : ℕ :=
  as.length * ∑ b ∈ range (B + 1), c b

/-- The cost of the powers `δ^a`, `a ∈ as`. -/
def powCost (as : List ℤ) : ℕ := (as.map fun a => a.natAbs + 1).sum

/-- The post-order traversal of Lemma 2: the table `S` of the rows `S(a, b, u)`, `a ∈ as`,
`b ≤ B`. The rows of the leaves other than the root are set first (`S(a, 0, u) = δ_qu^a`,
`S(a, b, u) = 0` for `b > 0`), and then each node, its row complete, adds its term of Eq. (3) to
the row of its parent. -/
def sPass (T : RootedTree V) (δ : V → ℝ) (as : List ℤ) (B : ℕ) (ord : List V) :
    Run (V → ℤ → ℕ → ℝ) := do
  alloc (Fintype.card V * (as.length * (B + 1)))
  let S₀ ← ord.foldlM (fun S v => do
      tick (2 + rowCost as B (fun _ => 1) + powCost as)
      pure (Function.update S v fun a b =>
        if v ≠ T.root ∧ T.IsLeaf v ∧ b = 0 then δ v ^ a else 0))
    (fun _ _ _ => 0)
  ord.foldlM (fun S u => do
      tick 1
      if u = T.root then pure S
      else do
        tick (2 + rowCost as B fun b => transferCost b + 3)
        pure (Function.update S (T.parent u) fun a b =>
          S (T.parent u) a b + transfer (T.len u) (S u) a b))
    S₀

/-- The pre-order traversal of Lemma 2: the table `R` of the rows `R(a, b, u)`, from the table `S`.
It visits the nodes in the reverse of the post-order (`List.foldrM`), in which every node comes
after its parent. The child `1'` of the root has `R(a, 0, 1') = δ_q1^a` and `R(a, b, 1') = 0` for
`b > 0`. Below it, the row of `u` is computed from the row of its parent `p(u)` by Eq. (4), where
the sum over the siblings of `u` is the row of `p(u)` in `S` less the term of `u` (Eq. (3) at
`p(u)`).

Departure from the paper: the paper evaluates Eq. (4)'s sum over the siblings term by term, which
is not constant time per node on a tree of unbounded degree; the row of `p(u)` less the term of
`u` gives the same sum in constant time. -/
def rPass (T : RootedTree V) (δ : V → ℝ) (as : List ℤ) (B : ℕ) (ord : List V)
    (S : V → ℤ → ℕ → ℝ) : Run (V → ℤ → ℕ → ℝ) := do
  alloc (Fintype.card V * (as.length * (B + 1)))
  ord.foldrM (fun u R => do
      tick 3
      if u = T.root then pure R
      else if T.parent u = T.root then do
        tick (1 + rowCost as B (fun _ => 1) + powCost as)
        pure (Function.update R u fun a b => if b = 0 then δ T.root ^ a else 0)
      else do
        tick (2 + rowCost as B fun b => 2 * transferCost b + 4)
        pure (Function.update R u fun a b =>
          transfer (T.len (T.parent u)) (R (T.parent u)) a b +
            (S (T.parent u) a b - transfer (T.len u) (S u) a b)))
    (fun _ _ _ => 0)

/-- The optimum on the edge above a node, from its rows `Su` of `S` and `Ru` of `R` and the
length `l` of the edge: the solution `(x̂₁, x̂₂)` of Eq. (5) by Cramer's rule (Lemma 4), and the
value of `Q` there by Eq. (S2) (Lemma 3). -/
def solveEdge (k : ℕ) (l : ℝ) (Su Ru : ℤ → ℕ → ℝ) : ℝ × ℝ × ℝ :=
  let a : ℤ := -(k : ℤ)
  let Sp := Su a 0
  let Rp := Ru a 0
  let r₁ := Ru (a + 1) 0 + Su (a + 1) 0 - l * Sp - Ru a 1 - Su a 1
  let r₂ := Ru (a + 1) 0 - Su (a + 1) 0 + l * Sp - Ru a 1 + Su a 1
  let x₁ := ((Rp + Sp) * r₁ - (Rp - Sp) * r₂) / (4 * Rp * Sp)
  let x₂ := ((Rp + Sp) * r₂ - (Rp - Sp) * r₁) / (4 * Rp * Sp)
  let y := x₁ + x₂
  let z := x₁ + l - x₂
  (x₁, x₂,
    Ru (a + 2) 0 + Su (a + 2) 0 + Ru a 2 + Su a 2 + 2 * y * (Ru a 1 - Ru (a + 1) 0) +
      2 * z * (Su a 1 - Su (a + 1) 0) + y ^ 2 * Rp + z ^ 2 * Sp - 2 * Ru (a + 1) 1 -
      2 * Su (a + 1) 1)

/-- A bound on the cost of `solveEdge`: reading its twelve table entries, and its arithmetic
operations, about fifty. -/
def solveCost : ℕ := 80

/-- **The algorithm of Theorem 1.** The two traversals of Lemma 2 compute the rows of `S` and `R`
for `a ∈ {-k, 1 - k, 2 - k}` and `b ≤ 2`; then, for each edge, `solveEdge` gives the optimal
placement on it and its error, and the placement of least error is kept. It returns the node `u`
below the chosen edge and `(x₁, x₂)`. -/
def apples (T : RootedTree V) (ord : List V) (δ : V → ℝ) (k : ℕ) : Run (Option (V × ℝ × ℝ)) := do
  let as : List ℤ := [-(k : ℤ), 1 - k, 2 - k]
  let S ← sPass T δ as 2 ord
  let R ← rPass T δ as 2 ord S
  alloc 4
  let best ← ord.foldlM (fun (best : Option (V × ℝ × ℝ × ℝ)) u => do
      tick 1
      if u = T.root then pure best
      else do
        tick (solveCost + 3)
        let e := solveEdge k (T.len u) (S u) (R u)
        pure (match best with
          | none => some (u, e)
          | some b => if e.2.2 < b.2.2.2 then some (u, e) else some b))
    none
  pure (best.map fun b => (b.1, b.2.1, b.2.2.1))

end Algorithm

-- END SHARED DEFINITIONS

end Apples
