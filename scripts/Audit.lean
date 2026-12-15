module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Apples/`
-- (`Basic/` and the paper's library) and the paper's Solution in `palomar/`, but not the
-- Challenge, which holds a copy of the definitions of `Apples/Defs.lean`; then every module of the
-- libraries of the collection that this repository requires, `Phylogenetics` and `PhyloPlacement`
-- (lean4-phylogenetics, docs/CONVENTIONS.md, Section 3). Generate the lines, in the C locale, with
--   { find Apples -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
--   for p in Phylogenetics PhyloPlacement; do
--     (cd .lake/packages/$p && find $p -name '*.lean') |
--       sed 's/\.lean$//; s#/#.#g; s/^/import all /' | sort; done
import all Apples.Algorithm.Cost
import all Apples.Algorithm.CostModel
import all Apples.Algorithm.DegreeTwo
import all Apples.Algorithm.Hybrid
import all Apples.Algorithm.Lemma2
import all Apples.Algorithm.Lemma3
import all Apples.Algorithm.Lemma4
import all Apples.Algorithm.Lemma5
import all Apples.Algorithm.MinimumEvolution
import all Apples.Algorithm.Naive
import all Apples.Algorithm.Program
import all Apples.Algorithm.RunLemmas
import all Apples.Algorithm.Theorem1
import all Apples.Basic.Algebra.BigOperators.SymmDiff
import all Apples.Basic.Analysis.Convex.Quadratic
import all Apples.Benchmark.DeltaError
import all Apples.Benchmark.Figures
import all Apples.Defs
import all Apples.Description.Counts
import all Apples.Description.JukesCantor
import all Apples.Description.Notation
import all Apples.Description.Placement
import all Apples.Solution
import all Phylogenetics.Coalescent.Absorption
import all Phylogenetics.Coalescent.BinaryForest
import all Phylogenetics.Coalescent.Defs
import all Phylogenetics.Coalescent.Factorization
import all Phylogenetics.Coalescent.Forest
import all Phylogenetics.Coalescent.Lump
import all Phylogenetics.Coalescent.Outcome
import all Phylogenetics.Coalescent.PMF
import all Phylogenetics.Coalescent.Relabel
import all Phylogenetics.Coalescent.Tavare
import all Phylogenetics.Coalescent.Times.DeathProcess
import all Phylogenetics.Coalescent.Times.Forest
import all Phylogenetics.Coalescent.Times.Kingman
import all Phylogenetics.Coalescent.Times.Measurable
import all Phylogenetics.Coalescent.Times.Population
import all Phylogenetics.Coalescent.Times.Sources
import all Phylogenetics.Coalescent.Times.Topology
import all Phylogenetics.Coalescent.Trace
import all Phylogenetics.Computation.Caterpillar5
import all Phylogenetics.Computation.Codes
import all Phylogenetics.Computation.Engine
import all Phylogenetics.Computation.FiveTaxa
import all Phylogenetics.Computation.FourTaxa
import all Phylogenetics.Computation.ThreeTaxa
import all Phylogenetics.Computation.Toolkit
import all Phylogenetics.ForMathlib.Algebra.BigOperators.List
import all Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import all Phylogenetics.ForMathlib.Analysis.MatrixExponential
import all Phylogenetics.ForMathlib.Analysis.SpecialFunctions.GibbsInequality
import all Phylogenetics.ForMathlib.Combinatorics.SimpleGraph.DeleteEdges
import all Phylogenetics.ForMathlib.Data.Fin.Basic
import all Phylogenetics.ForMathlib.Data.Fin.VecNotation
import all Phylogenetics.ForMathlib.Data.Finset.Basic
import all Phylogenetics.ForMathlib.Data.Finset.Card
import all Phylogenetics.ForMathlib.Data.Matrix.Mul
import all Phylogenetics.ForMathlib.Data.Set.Card
import all Phylogenetics.ForMathlib.Logic.Relation
import all Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise
import all Phylogenetics.ForMathlib.MeasureTheory.HaarPreimage
import all Phylogenetics.ForMathlib.MeasureTheory.WithTop
import all Phylogenetics.ForMathlib.Probability.Distributions.Exponential
import all Phylogenetics.ForMathlib.Probability.Distributions.Gaussian
import all Phylogenetics.ForMathlib.Probability.Independence.Pi
import all Phylogenetics.ForMathlib.Probability.UniformOn
import all Phylogenetics.Graph.Basic
import all Phylogenetics.Graph.Blobs
import all Phylogenetics.Graph.BridgeCutLaminar
import all Phylogenetics.Graph.Connectivity
import all Phylogenetics.Graph.CutUniqueness
import all Phylogenetics.Graph.Defs
import all Phylogenetics.Graph.Degree
import all Phylogenetics.Graph.Tree
import all Phylogenetics.Hierarchy.Basic
import all Phylogenetics.Hierarchy.Counts
import all Phylogenetics.Hierarchy.Defs
import all Phylogenetics.Hierarchy.Quartets
import all Phylogenetics.Hierarchy.RootLocation
import all Phylogenetics.Hierarchy.SpeciesTree
import all Phylogenetics.MSC.Basic
import all Phylogenetics.MSC.Classify
import all Phylogenetics.MSC.Contract
import all Phylogenetics.MSC.Defs
import all Phylogenetics.MSC.History
import all Phylogenetics.MSC.Marginal
import all Phylogenetics.MSC.MultiSample
import all Phylogenetics.MSC.Relabel
import all Phylogenetics.MSC.Shapes
import all Phylogenetics.MSC.Small
import all Phylogenetics.MSC.Times.Basic
import all Phylogenetics.MSC.Times.Defs
import all Phylogenetics.MSC.Times.Marginal
import all Phylogenetics.MSC.Times.Topology
import all Phylogenetics.Models.Distribution
import all Phylogenetics.Models.Pruning
import all Phylogenetics.Models.SiteLaw
import all Phylogenetics.Models.Substitution
import all Phylogenetics.NMSC.Analytic
import all Phylogenetics.NMSC.Basic
import all Phylogenetics.NMSC.ChoiceMetric
import all Phylogenetics.NMSC.Defs
import all Phylogenetics.NMSC.DisplayedTreeModel
import all Phylogenetics.NMSC.Exchangeability
import all Phylogenetics.NMSC.Factor
import all Phylogenetics.NMSC.Generic
import all Phylogenetics.NMSC.Glue
import all Phylogenetics.NMSC.History
import all Phylogenetics.NMSC.Induced
import all Phylogenetics.NMSC.InducedAbove
import all Phylogenetics.NMSC.InducedParams
import all Phylogenetics.NMSC.InducedRestrict
import all Phylogenetics.NMSC.InducedSuppress
import all Phylogenetics.NMSC.Inheritance
import all Phylogenetics.NMSC.Level1.Arms
import all Phylogenetics.NMSC.Level1.Basic
import all Phylogenetics.NMSC.Level1.Consistency
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Defs
import all Phylogenetics.NMSC.Level1.Displays
import all Phylogenetics.NMSC.Level1.GeneTrees
import all Phylogenetics.NMSC.Level1.General
import all Phylogenetics.NMSC.Level1.MetricCycle.Basic
import all Phylogenetics.NMSC.Level1.MetricCycle.Instance
import all Phylogenetics.NMSC.Level1.MetricCycle.RationalLengths
import all Phylogenetics.NMSC.Level1.MetricCycle.Realization
import all Phylogenetics.NMSC.Level1.MetricCycle.Reflection
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Sampling
import all Phylogenetics.NMSC.Level1.Symmetry
import all Phylogenetics.NMSC.Marginal
import all Phylogenetics.NMSC.SpeciesTree
import all Phylogenetics.NMSC.Symmetry
import all Phylogenetics.NMSC.TreeCF
import all Phylogenetics.NMSC.Witness
import all Phylogenetics.Network.AncestralRestriction
import all Phylogenetics.Network.Basic
import all Phylogenetics.Network.CutHierarchy
import all Phylogenetics.Network.Cuts
import all Phylogenetics.Network.Defs
import all Phylogenetics.Network.DeletedArcs
import all Phylogenetics.Network.Induced
import all Phylogenetics.Network.InducedMetric
import all Phylogenetics.Network.Level1.CyclicOrder
import all Phylogenetics.Network.Level1.Defs
import all Phylogenetics.Network.Level1.Digraph.Basic
import all Phylogenetics.Network.Level1.Digraph.Complete
import all Phylogenetics.Network.Level1.Digraph.CompleteCycle
import all Phylogenetics.Network.Level1.Digraph.CompleteDesc
import all Phylogenetics.Network.Level1.Digraph.CompleteEmbed
import all Phylogenetics.Network.Level1.Digraph.Correspondence
import all Phylogenetics.Network.Level1.Digraph.CycleHybrid
import all Phylogenetics.Network.Level1.Digraph.Defs
import all Phylogenetics.Network.Level1.Digraph.Invariance
import all Phylogenetics.Network.Level1.Digraph.Invariant
import all Phylogenetics.Network.Level1.Digraph.InvariantCycle
import all Phylogenetics.Network.Level1.Digraph.InvariantSide
import all Phylogenetics.Network.Level1.Digraph.InvariantTree
import all Phylogenetics.Network.Level1.Digraph.OfNet
import all Phylogenetics.Network.Level1.Digraph.Sound
import all Phylogenetics.Network.Level1.LevelOne
import all Phylogenetics.Network.Level1.ToRootedNetwork
import all Phylogenetics.Network.OfHierarchy
import all Phylogenetics.Network.PendantCuts
import all Phylogenetics.Network.Quartets
import all Phylogenetics.Network.Semidirected
import all Phylogenetics.Network.TreeOfBlobs
import all Phylogenetics.Tree.AstralDP
import all Phylogenetics.Tree.Defs
import all Phylogenetics.Tree.Detach
import all Phylogenetics.Tree.FourPoint
import all Phylogenetics.Tree.GeneTree.AnchorNode
import all Phylogenetics.Tree.GeneTree.Annotate
import all Phylogenetics.Tree.GeneTree.Basic
import all Phylogenetics.Tree.GeneTree.Quartets
import all Phylogenetics.Tree.GeneTree.Timed
import all Phylogenetics.Tree.GeneTree.TimedInduce
import all Phylogenetics.Tree.GeneTree.TimedPaths
import all Phylogenetics.Tree.GeneTree.Vertices
import all Phylogenetics.Tree.Metric
import all Phylogenetics.Tree.NNI
import all Phylogenetics.Tree.NeighborJoining
import all Phylogenetics.Tree.RobinsonFoulds
import all Phylogenetics.Tree.Splice
import all Phylogenetics.Tree.Splits
import all Phylogenetics.Tree.SplitsEquivalence
import all Phylogenetics.Tree.Star
import all Phylogenetics.Tree.XTree

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

The libraries checked are this repository's and the libraries of the collection that it requires
(`isLibraryModule`), so that one run checks every axiom that a result depends on. The paper's
proofs cite no prior result: `externalResults` is empty. Keep one `import all` line per module of
the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) := []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("S'(0, u) = |g(u)|", ``Apples.S_zero_zero),
   ("JC69 correction, p. 567", ``Apples.printed_jc_neg),
   ("P induces T: lengths", ``Apples.RootedTree.place_dist_node),
   ("P induces T: topology", ``Apples.RootedTree.place_clusters_restrict),
   ("2n − 3 placements (binary)", ``Apples.RootedTree.card_edges_of_binary),
   ("At most 2n − 3 placements", ``Apples.RootedTree.card_edges_le),
   ("Naive algorithm: LSPP", ``Apples.naive_val),
   ("Naive algorithm: Θ(n²)", ``Apples.naive_time),
   ("Thm 1", ``Apples.theorem1),
   ("Thm 1 needs phylogenetic trees", ``Apples.apples_time_pathTree),
   ("Lemma 2, Eq. (3)", ``Apples.lemma2_eq3),
   ("Lemma 2, Eq. (3), leaves", ``Apples.lemma2_eq3_leaf),
   ("Lemma 2, Eq. (3) at the root", ``Apples.lemma2_eq3_root_counterexample),
   ("Lemma 2, Eq. (4)", ``Apples.lemma2_eq4),
   ("Lemma 2, Eq. (4), base", ``Apples.lemma2_eq4_base),
   ("Lemma 2, sibling terms", ``Apples.sum_card_siblings_star),
   ("Lemma 2, time", ``Apples.lemma2_time),
   ("Lemma 2, Θ(b²n)", ``Apples.le_sPass_time),
   ("Eq. (S1)", ``Apples.Q_eq_S1),
   ("Lemma 3, Eq. (S2)", ``Apples.lemma3),
   ("Lemma 3, Eq. (S2) as printed", ``Apples.lemma3_printed_counterexample),
   ("Error in constant time", ``Apples.evalQ_spec),
   ("Lemma 4", ``Apples.lemma4),
   ("Lemma 4, its computation read backwards", ``Apples.hasDerivAt_Q_line_of_normal),
   ("det H > 0", ``Apples.det_pos),
   ("Unique solution iff full rank", ``Apples.existsUnique_iff_det_ne_zero),
   ("No solution iff δ ≤ 0: k = 0", ``Apples.det_pos_of_k_eq_zero),
   ("No solution iff δ ≤ 0: k = 1, δ < 0", ``Apples.det_ne_zero_of_neg),
   ("Zero-distance rule, k = 0", ``Apples.zero_rule_counterexample),
   ("Solution outside the constraints", ``Apples.solveEdge_counterexample),
   ("Lemma 5", ``Apples.lemma5),
   ("Lemma 5, eigenvalues", ``Apples.det_hessian_sub),
   ("Optimal boundary points", ``Apples.mem_boundary_of_isMinOn_box),
   ("Optimal boundary points: procedure", ``Apples.isMinOn_solveEdgeBox),
   ("ME is argmin x₁", ``Apples.isMinOn_length_iff),
   ("Hybrid: O(n log log n)", ``Apples.hybrid_selection_time),
   ("Eq. (6): Δe ≥ 0", ``Apples.deltaError_nonneg),
   ("De novo Δe > 0", ``Apples.deltaError_denovo_pos),
   ("Fig. 3", ``Apples.fig3_log),
   ("Fig. 4", ``Apples.fig4_log),
   ("Fig. 4, error", ``Apples.fig4_log_error)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Apples/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``ApplesChallenge.dist_parent,
   ``ApplesChallenge.dist_add_of_isAncestor,
   ``ApplesChallenge.place_isRootedAtLeaf,
   ``ApplesChallenge.place_dist,
   ``ApplesChallenge.lemma2_eq3,
   ``ApplesChallenge.lemma2_eq3_leaf,
   ``ApplesChallenge.lemma2_eq4,
   ``ApplesChallenge.lemma2_eq4_base,
   ``ApplesChallenge.lemma3,
   ``ApplesChallenge.lemma4,
   ``ApplesChallenge.lemma5,
   ``ApplesChallenge.theorem1]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Apples` (`Basic/`, the paper's
library and the Solution) but not the Challenge, or under `Phylogenetics` or `PhyloPlacement`. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Apples).isPrefixOf m && m != `Apples.Challenge) || (`Phylogenetics).isPrefixOf m ||
    (`PhyloPlacement).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
