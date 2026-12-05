module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Misra, Marc Vuffray, Anatoly
   Zlotnik, Aleksandr M. Rudkevich, "General Revenue Adequacy Conditions for Energy Transport
   Networks", arXiv:2605.21620, https://arxiv.org/abs/2605.21620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21620.GeneralModel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Steady-State Optimal Gas Flow Revenue Adequacy

Formalization of steady-state optimal gas flow (OGF) over pipeline networks, the common-pressure
assumption, global and lifted local star-shapedness, and repaired revenue adequacy from Section 3.2
of Misra, Vuffray, Zlotnik, and Rudkevich (`arXiv:2605.21620`). Explicit two-node counterexamples
and an active-compressor witness are provided in
`Papers.arxiv_2605_21620.OptimalGasFlowWitnesses`.

## Main declarations

1. **Gas pipeline network and skew-symmetric flow**: `GasPipelineNetwork`, `pipeIn`, `pipeOut`,
   `gasEdgeFlow`, `gasEdgeFlow_skew`.
2. **OGF feasible sets and market bridge**: `gasMarketSet`, `gasSystemSet`, `gasProjectedSet`,
   `GasPipelineNetwork.toTransportMarket`, `GasPipelineNetwork.toNonlinearProgram`,
   `GasPipelineNetwork.IsLocalOptimal`, `GasPipelineNetwork.IsKKTPoint`.
3. **Common-pressure assumptions**: `SatisfiesNodalCommonPressure` and `SatisfiesCommonPressure`.
4. **Interpolation, star-shapedness, and repaired revenue adequacy**: `gasAlphaScale_sub_one_div`,
   `gasSystemSet_scale_mem`, `gasSystemSet_isGloballyStarShaped`,
   `gasSystemSet_isLiftedLocallyStarShaped`, `gasOptimal_isRevenueAdequate`,
   `gasTransportMarket_isRevenueAdequate`.

## Source correspondence

Anchored to `main.tex` (`\label{sec:ssogf}`):
- `\eqref{eq:gas_ss_feasible_set}` (`gasMarketSet`, `gasSystemSet`, `gasProjectedSet`),
- `\eqref{eq:ss_ogf}` (`GasPipelineNetwork.toTransportMarket`,
  `GasPipelineNetwork.toNonlinearProgram`),
- `\label{as:common_pressure_point}` (`SatisfiesNodalCommonPressure`, `SatisfiesCommonPressure`),
- `\label{thm:gas_ss_star}` (`gasAlphaScale_sub_one_div`, `gasSystemSet_scale_mem`,
  `gasSystemSet_isGloballyStarShaped`, `gasSystemSet_isLiftedLocallyStarShaped`,
  `gasOptimal_isRevenueAdequate`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2605_21620

/-! ### 1. Gas Pipeline Network Carrier and Pipe Geometry -/

section NetworkGeometry

/-- Steady-state natural gas pipeline network on `N` junctions. -/
structure GasPipelineNetwork (N : ℕ) where
  /-- Undirected pipeline network graph on `Fin N`. -/
  graph : SimpleGraph (Fin N)
  /-- Decidability of adjacency in `graph`. -/
  [adjDecidable : DecidableRel graph.Adj]
  /-- Orientation flag choosing the inlet endpoint of each undirected edge. -/
  isForward : graph.edgeSet → Bool
  /-- Subset of pipes equipped with an inlet compressor station. -/
  compressors : Finset graph.edgeSet
  /-- Weymouth friction resistance parameter `β_e` for each pipe. -/
  resistance : graph.edgeSet → ℝ
  /-- Lower bound on nodal squared pressure `π_i`. -/
  piNodeMin : Fin N → ℝ
  /-- Upper bound on nodal squared pressure `π_i`. -/
  piNodeMax : Fin N → ℝ
  /-- Lower bound on pipe inlet squared pressure `π_{ij}`. -/
  piInMin : graph.edgeSet → ℝ
  /-- Upper bound on pipe inlet squared pressure `π_{ij}`. -/
  piInMax : graph.edgeSet → ℝ
  /-- Lower bound on pipe outlet squared pressure `π_{ji}`. -/
  piOutMin : graph.edgeSet → ℝ
  /-- Upper bound on pipe outlet squared pressure `π_{ji}`. -/
  piOutMax : graph.edgeSet → ℝ
  /-- Upper bound on compression ratio `α_e`. -/
  alphaMax : graph.edgeSet → ℝ
  /-- Fixed nodal gas outflows `d_i`. -/
  demand : Fin N → ℝ
  /-- Minimum nodal nomination `qMin_i`. -/
  qMin : Fin N → ℝ
  /-- Maximum nodal nomination `qMax_i`. -/
  qMax : Fin N → ℝ
  /-- Linear nodal gas cost coefficient `c_i`. -/
  gasCost : Fin N → ℝ
  /-- Compressor operating cost function `c_e(α_e)`. -/
  compCost : graph.edgeSet → ℝ → ℝ

/-- Scoped decidability instance for adjacency in a `GasPipelineNetwork`. -/
scoped instance instDecidableRelGasPipelineNetworkAdj {N : ℕ} (net : GasPipelineNetwork N) :
    DecidableRel net.graph.Adj :=
  net.adjDecidable

@[ext] theorem GasPipelineNetwork.ext {N : ℕ} {net₁ net₂ : GasPipelineNetwork N}
    (hgraph : net₁.graph = net₂.graph) (hforw : HEq net₁.isForward net₂.isForward)
    (hcomp : HEq net₁.compressors net₂.compressors) (hres : HEq net₁.resistance net₂.resistance)
    (hpiNMin : net₁.piNodeMin = net₂.piNodeMin) (hpiNMax : net₁.piNodeMax = net₂.piNodeMax)
    (hpiIMin : HEq net₁.piInMin net₂.piInMin) (hpiIMax : HEq net₁.piInMax net₂.piInMax)
    (hpiOMin : HEq net₁.piOutMin net₂.piOutMin) (hpiOMax : HEq net₁.piOutMax net₂.piOutMax)
    (halpha : HEq net₁.alphaMax net₂.alphaMax) (hdem : net₁.demand = net₂.demand)
    (hqMin : net₁.qMin = net₂.qMin) (hqMax : net₁.qMax = net₂.qMax)
    (hgas : net₁.gasCost = net₂.gasCost) (hcost : HEq net₁.compCost net₂.compCost) :
    net₁ = net₂ := by
  cases net₁ with
  | mk g₁ f₁ c₁ r₁ nm₁ nM₁ im₁ iM₁ om₁ oM₁ am₁ dem₁ qm₁ qM₁ gc₁ cc₁ =>
    cases net₂ with
    | mk g₂ f₂ c₂ r₂ nm₂ nM₂ im₂ iM₂ om₂ oM₂ am₂ dem₂ qm₂ qM₂ gc₂ cc₂ =>
      simp only at hgraph hpiNMin hpiNMax hdem hqMin hqMax hgas
      subst hgraph hpiNMin hpiNMax hdem hqMin hqMax hgas
      rename_i d₁ d₂; obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
      cases hforw; cases hcomp; cases hres; cases hpiIMin; cases hpiIMax
      cases hpiOMin; cases hpiOMax; cases halpha; cases hcost; rfl

private lemma mk_lift_min_max {N : ℕ} (z : Sym2 (Fin N)) :
    s(Sym2.lift ⟨min, min_comm⟩ z, Sym2.lift ⟨max, max_comm⟩ z) = z := by
  refine Sym2.inductionOn z fun a b ↦ ?_; rcases le_total a b with hab | hab
  · simp [min_eq_left hab, max_eq_right hab]
  · simp [min_eq_right hab, max_eq_left hab, Sym2.eq_swap]

private lemma lift_min_ne_lift_max {N : ℕ} {G : SimpleGraph (Fin N)} {z : Sym2 (Fin N)}
    (hz : z ∈ G.edgeSet) : Sym2.lift ⟨min, min_comm⟩ z ≠ Sym2.lift ⟨max, max_comm⟩ z := by
  refine Sym2.inductionOn z (fun a b hab ↦ ?_) hz; simp only [Sym2.lift_mk]
  rcases lt_or_gt_of_ne (G.ne_of_adj hab) with h | h <;>
    simp [min_eq_left h.le, max_eq_right h.le, min_eq_right h.le, max_eq_left h.le, h.ne]

/-- Inlet (sending) junction `i` of oriented pipe `e`. -/
def pipeIn {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet) : Fin N :=
  if net.isForward e then Sym2.lift ⟨min, min_comm⟩ (e : Sym2 (Fin N))
  else Sym2.lift ⟨max, max_comm⟩ (e : Sym2 (Fin N))

/-- Outlet (receiving) junction `j` of oriented pipe `e`. -/
def pipeOut {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet) : Fin N :=
  if net.isForward e then Sym2.lift ⟨max, max_comm⟩ (e : Sym2 (Fin N))
  else Sym2.lift ⟨min, min_comm⟩ (e : Sym2 (Fin N))

/-- Definitional unfolding of `pipeIn`. -/
theorem pipeIn_def {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet) :
    pipeIn net e =
      if net.isForward e then Sym2.lift ⟨min, min_comm⟩ (e : Sym2 (Fin N))
      else Sym2.lift ⟨max, max_comm⟩ (e : Sym2 (Fin N)) := rfl

/-- Definitional unfolding of `pipeOut`. -/
theorem pipeOut_def {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet) :
    pipeOut net e =
      if net.isForward e then Sym2.lift ⟨max, max_comm⟩ (e : Sym2 (Fin N))
      else Sym2.lift ⟨min, min_comm⟩ (e : Sym2 (Fin N)) := rfl

theorem pipeIn_of_isForward {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet)
    (hf : net.isForward e = true) :
    pipeIn net e = Sym2.lift ⟨min, min_comm⟩ (e : Sym2 (Fin N)) := by
  simp [pipeIn_def, hf]

theorem pipeOut_of_isForward {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet)
    (hf : net.isForward e = true) :
    pipeOut net e = Sym2.lift ⟨max, max_comm⟩ (e : Sym2 (Fin N)) := by
  simp [pipeOut_def, hf]

/-- Unordered pair `{pipeIn net e, pipeOut net e}` equals the underlying graph edge `e`. -/
theorem mk_pipeIn_pipeOut {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet) :
    s(pipeIn net e, pipeOut net e) = (e : Sym2 (Fin N)) := by
  by_cases hf : net.isForward e
  · simp [pipeIn, pipeOut, hf, mk_lift_min_max]
  · simp only [pipeIn, pipeOut, hf, Bool.false_eq_true, ↓reduceIte]
    rw [Sym2.eq_swap, mk_lift_min_max]

/-- Inlet and outlet junctions of any pipe are distinct. -/
theorem pipeIn_ne_pipeOut {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet) :
    pipeIn net e ≠ pipeOut net e := by
  by_cases hf : net.isForward e <;>
    simp [pipeIn, pipeOut, hf, lift_min_ne_lift_max e.2, (lift_min_ne_lift_max e.2).symm]

/-- Inlet and outlet junctions of any pipe are adjacent in `net.graph`. -/
theorem adj_pipeIn_pipeOut {N : ℕ} (net : GasPipelineNetwork N) (e : net.graph.edgeSet) :
    net.graph.Adj (pipeIn net e) (pipeOut net e) := by
  rw [← SimpleGraph.mem_edgeSet, mk_pipeIn_pipeOut]; exact e.2

/-- Directed mass flow `φ_{ij}` from junction `i` to junction `j`, skew-symmetric
(`φ_{ji} = -φ_{ij}`) and zero on non-edges. -/
def gasEdgeFlow {N : ℕ} (net : GasPipelineNetwork N) (phi : net.graph.edgeSet → ℝ) (i j : Fin N) :
    ℝ :=
  if h : net.graph.Adj i j then
    if i = pipeIn net ⟨s(i, j), h⟩ then phi ⟨s(i, j), h⟩ else -phi ⟨s(i, j), h⟩
  else 0

@[simp] theorem gasEdgeFlow_pipeIn_pipeOut {N : ℕ} (net : GasPipelineNetwork N)
    (phi : net.graph.edgeSet → ℝ) (e : net.graph.edgeSet) :
    gasEdgeFlow net phi (pipeIn net e) (pipeOut net e) = phi e := by
  have hadj := adj_pipeIn_pipeOut net e
  simp [gasEdgeFlow, hadj, (Subtype.ext (mk_pipeIn_pipeOut net e) :
    (⟨s(pipeIn net e, pipeOut net e), hadj⟩ : net.graph.edgeSet) = e)]

@[simp] theorem gasEdgeFlow_pipeOut_pipeIn {N : ℕ} (net : GasPipelineNetwork N)
    (phi : net.graph.edgeSet → ℝ) (e : net.graph.edgeSet) :
    gasEdgeFlow net phi (pipeOut net e) (pipeIn net e) = -phi e := by
  have hadj := (adj_pipeIn_pipeOut net e).symm
  simp [gasEdgeFlow, hadj, (Subtype.ext (Sym2.eq_swap.trans (mk_pipeIn_pipeOut net e)) :
    (⟨s(pipeOut net e, pipeIn net e), hadj⟩ : net.graph.edgeSet) = e),
    (pipeIn_ne_pipeOut net e).symm]

/-- Skew-symmetry `φ_{ji} = -φ_{ij}` of directed pipe mass flows. -/
theorem gasEdgeFlow_skew {N : ℕ} (net : GasPipelineNetwork N)
    (phi : net.graph.edgeSet → ℝ) (i j : Fin N) :
    gasEdgeFlow net phi j i = -gasEdgeFlow net phi i j := by
  by_cases hadj : net.graph.Adj i j
  · let e : net.graph.edgeSet := ⟨s(i, j), hadj⟩
    rcases Sym2.eq_iff.1 (mk_pipeIn_pipeOut net e) with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [← hi, ← hj, gasEdgeFlow_pipeOut_pipeIn, gasEdgeFlow_pipeIn_pipeOut]
    · rw [← hi, ← hj, gasEdgeFlow_pipeIn_pipeOut, gasEdgeFlow_pipeOut_pipeIn, neg_neg]
  · have hadj' : ¬ net.graph.Adj j i := fun h ↦ hadj h.symm
    simp [gasEdgeFlow, hadj, hadj']

/-- Homogeneity of `gasEdgeFlow` under scalar scaling of pipe flows. -/
theorem gasEdgeFlow_smul {N : ℕ} (net : GasPipelineNetwork N)
    (s : ℝ) (phi : net.graph.edgeSet → ℝ) (i j : Fin N) :
    gasEdgeFlow net (fun e ↦ s * phi e) i j = s * gasEdgeFlow net phi i j := by
  by_cases hadj : net.graph.Adj i j
  · simp only [gasEdgeFlow, hadj, ↓reduceDIte]; split_ifs <;> ring
  · simp [gasEdgeFlow, hadj]

/-- Additivity of `gasEdgeFlow` in the pipe flow vector. -/
theorem gasEdgeFlow_add {N : ℕ} (net : GasPipelineNetwork N)
    (phi₁ phi₂ : net.graph.edgeSet → ℝ) (i j : Fin N) :
    gasEdgeFlow net (fun e ↦ phi₁ e + phi₂ e) i j =
      gasEdgeFlow net phi₁ i j + gasEdgeFlow net phi₂ i j := by
  by_cases hadj : net.graph.Adj i j
  · simp only [gasEdgeFlow, hadj, ↓reduceDIte]; split_ifs <;> ring
  · simp [gasEdgeFlow, hadj]

end NetworkGeometry

/-! ### 2. OGF Feasible Sets and Common-Pressure Assumptions -/

section FeasibleSetsAndAssumptions

/-- Allowable OGF market outcome set `M_OGF = {(q, x) | x = q - d ∧ qMin ≤ q ≤ qMax}`. -/
def gasMarketSet {N : ℕ} (net : GasPipelineNetwork N) :
    Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  marketFeasibleSet (WithLp.toLp 2 net.demand) (WithLp.toLp 2 net.qMin) (WithLp.toLp 2 net.qMax)

/-- Definitional unfolding of `gasMarketSet`. -/
theorem gasMarketSet_def {N : ℕ} (net : GasPipelineNetwork N) :
    gasMarketSet net = marketFeasibleSet (WithLp.toLp 2 net.demand)
      (WithLp.toLp 2 net.qMin) (WithLp.toLp 2 net.qMax) := rfl

@[simp, grind =] theorem mem_gasMarketSet_iff {N : ℕ} (net : GasPipelineNetwork N)
    (q x : EuclideanSpace ℝ (Fin N)) :
    (q, x) ∈ gasMarketSet net ↔
      x = q - WithLp.toLp 2 net.demand ∧ ∀ i : Fin N, net.qMin i ≤ q i ∧ q i ≤ net.qMax i := by
  simp [gasMarketSet, mem_marketFeasibleSet_iff]

/-- Steady-state OGF system feasible set `S_OGF`. -/
def gasSystemSet {N : ℕ} (net : GasPipelineNetwork N) :
    Set (EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) × (net.graph.edgeSet → ℝ) ×
      (net.graph.edgeSet → ℝ) × (net.graph.edgeSet → ℝ) × (net.graph.edgeSet → ℝ)) :=
  {p | let (x, piNode, piIn, piOut, phi, alpha) := p
    (∀ i : Fin N, ∑ j ∈ net.graph.neighborFinset i, gasEdgeFlow net phi i j = x i) ∧
    (∀ e : net.graph.edgeSet, piIn e - piOut e = net.resistance e * phi e * |phi e|) ∧
    (∀ e ∈ net.compressors,
      piNode (pipeIn net e) * alpha e = piIn e ∧ piNode (pipeOut net e) = piOut e) ∧
    (∀ e ∉ net.compressors,
      piNode (pipeIn net e) = piIn e ∧ piNode (pipeOut net e) = piOut e) ∧
    (∀ e : net.graph.edgeSet, net.piInMin e ≤ piIn e ∧ piIn e ≤ net.piInMax e ∧
      net.piOutMin e ≤ piOut e ∧ piOut e ≤ net.piOutMax e) ∧
    (∀ e : net.graph.edgeSet, 1 ≤ alpha e ∧ alpha e ≤ net.alphaMax e) ∧
    (∀ i : Fin N, net.piNodeMin i ≤ piNode i ∧ piNode i ≤ net.piNodeMax i)}

@[simp, grind =] theorem mem_gasSystemSet_iff {N : ℕ} (net : GasPipelineNetwork N)
    (x : EuclideanSpace ℝ (Fin N)) (piNode : Fin N → ℝ)
    (piIn piOut phi alpha : net.graph.edgeSet → ℝ) :
    (x, piNode, piIn, piOut, phi, alpha) ∈ gasSystemSet net ↔
      (∀ i : Fin N, ∑ j ∈ net.graph.neighborFinset i, gasEdgeFlow net phi i j = x i) ∧
      (∀ e : net.graph.edgeSet, piIn e - piOut e = net.resistance e * phi e * |phi e|) ∧
      (∀ e ∈ net.compressors,
        piNode (pipeIn net e) * alpha e = piIn e ∧ piNode (pipeOut net e) = piOut e) ∧
      (∀ e ∉ net.compressors,
        piNode (pipeIn net e) = piIn e ∧ piNode (pipeOut net e) = piOut e) ∧
      (∀ e : net.graph.edgeSet, net.piInMin e ≤ piIn e ∧ piIn e ≤ net.piInMax e ∧
        net.piOutMin e ≤ piOut e ∧ piOut e ≤ net.piOutMax e) ∧
      (∀ e : net.graph.edgeSet, 1 ≤ alpha e ∧ alpha e ≤ net.alphaMax e) ∧
      (∀ i : Fin N, net.piNodeMin i ≤ piNode i ∧ piNode i ≤ net.piNodeMax i) := Iff.rfl

/-- Projected OGF system feasible set `S_{OGF, x} = {x | ∃ y, (x, y) ∈ S_OGF}`. -/
def gasProjectedSet {N : ℕ} (net : GasPipelineNetwork N) : Set (EuclideanSpace ℝ (Fin N)) :=
  Prod.fst '' gasSystemSet net

/-- Definitional unfolding of `gasProjectedSet`. -/
theorem gasProjectedSet_def {N : ℕ} (net : GasPipelineNetwork N) :
    gasProjectedSet net = Prod.fst '' gasSystemSet net := rfl

@[simp, grind =] theorem mem_gasProjectedSet_iff {N : ℕ} (net : GasPipelineNetwork N)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ gasProjectedSet net ↔
      ∃ piNode piIn piOut phi alpha, (x, piNode, piIn, piOut, phi, alpha) ∈ gasSystemSet net := by
  simp [gasProjectedSet]

/-- Literal nodal common-pressure assumption: `net.graph` is connected and there exists
`π_c > 0` lying in `[piNodeMin i, piNodeMax i]` for every junction `i`. -/
def SatisfiesNodalCommonPressure {N : ℕ} (net : GasPipelineNetwork N) : Prop :=
  net.graph.Connected ∧
    ∃ π_c : ℝ, 0 < π_c ∧ ∀ i : Fin N, net.piNodeMin i ≤ π_c ∧ π_c ≤ net.piNodeMax i

/-- Repaired common-pressure assumption: `net.graph` is connected and there exists `π_c > 0`
lying in all nodal bounds `[piNodeMin i, piNodeMax i]` and all pipe bounds
`[piInMin e, piInMax e]` and `[piOutMin e, piOutMax e]`. -/
def SatisfiesCommonPressure {N : ℕ} (net : GasPipelineNetwork N) : Prop :=
  net.graph.Connected ∧
    ∃ π_c : ℝ, 0 < π_c ∧
      (∀ i : Fin N, net.piNodeMin i ≤ π_c ∧ π_c ≤ net.piNodeMax i) ∧
      (∀ e : net.graph.edgeSet, net.piInMin e ≤ π_c ∧ π_c ≤ net.piInMax e ∧
        net.piOutMin e ≤ π_c ∧ π_c ≤ net.piOutMax e)

/-- The repaired common-pressure assumption implies `SatisfiesNodalCommonPressure`. -/
theorem SatisfiesCommonPressure.satisfiesNodalCommonPressure {N : ℕ}
    {net : GasPipelineNetwork N} (h : SatisfiesCommonPressure net) :
    SatisfiesNodalCommonPressure net :=
  ⟨h.1, h.2.imp fun _ ⟨hpos, hnode, _⟩ ↦ ⟨hpos, hnode⟩⟩

end FeasibleSetsAndAssumptions

/-! ### 3. Transport Market Bridge and Nonlinear Program Formulation -/

section MarketBridge

/-- Index type for packed internal OGF state variables `(piNode, piIn, piOut, phi, alpha)`. -/
abbrev GasStateIdx {N : ℕ} (net : GasPipelineNetwork N) :=
  Fin N ⊕ net.graph.edgeSet ⊕ net.graph.edgeSet ⊕ net.graph.edgeSet ⊕ net.graph.edgeSet

/-- Index type for internal OGF physical equality constraints. -/
abbrev GasEqIdx {N : ℕ} (net : GasPipelineNetwork N) :=
  Fin N ⊕ net.graph.edgeSet ⊕ net.graph.edgeSet ⊕ net.graph.edgeSet ⊕
    {e : net.graph.edgeSet // e ∉ net.compressors}

/-- Index type for internal OGF physical inequality constraints (`ineqCon ≤ 0`). -/
abbrev GasIneqIdx {N : ℕ} (net : GasPipelineNetwork N) :=
  Fin N ⊕ Fin N ⊕ net.graph.edgeSet ⊕ net.graph.edgeSet ⊕ net.graph.edgeSet ⊕
    net.graph.edgeSet ⊕ {e : net.graph.edgeSet // e ∈ net.compressors} ⊕
    {e : net.graph.edgeSet // e ∈ net.compressors}

/-- Dimension of the packed internal OGF state vector. -/
noncomputable def gasStateDim {N : ℕ} (net : GasPipelineNetwork N) : ℕ :=
  Fintype.card (GasStateIdx net)

/-- Dimension of the internal OGF equality constraint vector. -/
noncomputable def gasEqDim {N : ℕ} (net : GasPipelineNetwork N) : ℕ := Fintype.card (GasEqIdx net)

/-- Dimension of the internal OGF inequality constraint vector. -/
noncomputable def gasIneqDim {N : ℕ} (net : GasPipelineNetwork N) : ℕ :=
  Fintype.card (GasIneqIdx net)

/-- Equivalence between `GasStateIdx net` and `Fin (gasStateDim net)`. -/
noncomputable def gasStateEquiv {N : ℕ} (net : GasPipelineNetwork N) :
    GasStateIdx net ≃ Fin (gasStateDim net) := Fintype.equivFin _

/-- Equivalence between `GasEqIdx net` and `Fin (gasEqDim net)`. -/
noncomputable def gasEqEquiv {N : ℕ} (net : GasPipelineNetwork N) :
    GasEqIdx net ≃ Fin (gasEqDim net) := Fintype.equivFin _

/-- Equivalence between `GasIneqIdx net` and `Fin (gasIneqDim net)`. -/
noncomputable def gasIneqEquiv {N : ℕ} (net : GasPipelineNetwork N) :
    GasIneqIdx net ≃ Fin (gasIneqDim net) := Fintype.equivFin _

/-- Coordinate projection functional on `EuclideanSpace ℝ (Fin (gasStateDim net))`. -/
noncomputable def gasStateCoordCLM {N : ℕ} (net : GasPipelineNetwork N) (idx : GasStateIdx net) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin (gasStateDim net))) :=
  EuclideanSpace.proj (𝕜 := ℝ) (gasStateEquiv net idx)

/-- Unpack nodal squared pressures `π_i` from `y`. -/
noncomputable def gasPiNode {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (i : Fin N) : ℝ :=
  gasStateCoordCLM net (Sum.inl i) y

/-- Unpack pipe inlet squared pressures `π_{ij}` from `y`. -/
noncomputable def gasPiIn {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (e : net.graph.edgeSet) : ℝ :=
  gasStateCoordCLM net (Sum.inr (Sum.inl e)) y

/-- Unpack pipe outlet squared pressures `π_{ji}` from `y`. -/
noncomputable def gasPiOut {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (e : net.graph.edgeSet) : ℝ :=
  gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inl e))) y

/-- Unpack pipe mass flows `φ_e` from `y`. -/
noncomputable def gasPhi {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (e : net.graph.edgeSet) : ℝ :=
  gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) y

/-- Unpack compression ratios `α_e` from `y`. -/
noncomputable def gasAlpha {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (e : net.graph.edgeSet) : ℝ :=
  gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) y

theorem gasPiNode_apply {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (i : Fin N) :
    gasPiNode net y i = gasStateCoordCLM net (Sum.inl i) y := rfl

theorem gasPiIn_apply {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (e : net.graph.edgeSet) :
    gasPiIn net y e = gasStateCoordCLM net (Sum.inr (Sum.inl e)) y := rfl

theorem gasPiOut_apply {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (e : net.graph.edgeSet) :
    gasPiOut net y e = gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inl e))) y := rfl

theorem gasPhi_apply {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (e : net.graph.edgeSet) :
    gasPhi net y e = gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) y := rfl

theorem gasAlpha_apply {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) (e : net.graph.edgeSet) :
    gasAlpha net y e = gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) y := rfl

/-- Pack `(piNode, piIn, piOut, phi, alpha)` into `EuclideanSpace ℝ (Fin (gasStateDim net))`. -/
noncomputable def packGasState {N : ℕ} (net : GasPipelineNetwork N)
    (piNode : Fin N → ℝ) (piIn piOut phi alpha : net.graph.edgeSet → ℝ) :
    EuclideanSpace ℝ (Fin (gasStateDim net)) :=
  WithLp.toLp 2 (Sum.elim piNode (Sum.elim piIn (Sum.elim piOut (Sum.elim phi alpha))) ∘
    (gasStateEquiv net).symm)

@[simp] theorem gasPiNode_packGasState {N : ℕ} (net : GasPipelineNetwork N) (piNode : Fin N → ℝ)
    (piIn piOut phi alpha : net.graph.edgeSet → ℝ) :
    gasPiNode net (packGasState net piNode piIn piOut phi alpha) = piNode := by
  ext i; simp [gasPiNode, gasStateCoordCLM, packGasState]

@[simp] theorem gasPiIn_packGasState {N : ℕ} (net : GasPipelineNetwork N) (piNode : Fin N → ℝ)
    (piIn piOut phi alpha : net.graph.edgeSet → ℝ) :
    gasPiIn net (packGasState net piNode piIn piOut phi alpha) = piIn := by
  ext e; simp [gasPiIn, gasStateCoordCLM, packGasState]

@[simp] theorem gasPiOut_packGasState {N : ℕ} (net : GasPipelineNetwork N) (piNode : Fin N → ℝ)
    (piIn piOut phi alpha : net.graph.edgeSet → ℝ) :
    gasPiOut net (packGasState net piNode piIn piOut phi alpha) = piOut := by
  ext e; simp [gasPiOut, gasStateCoordCLM, packGasState]

@[simp] theorem gasPhi_packGasState {N : ℕ} (net : GasPipelineNetwork N) (piNode : Fin N → ℝ)
    (piIn piOut phi alpha : net.graph.edgeSet → ℝ) :
    gasPhi net (packGasState net piNode piIn piOut phi alpha) = phi := by
  ext e; simp [gasPhi, gasStateCoordCLM, packGasState]

@[simp] theorem gasAlpha_packGasState {N : ℕ} (net : GasPipelineNetwork N) (piNode : Fin N → ℝ)
    (piIn piOut phi alpha : net.graph.edgeSet → ℝ) :
    gasAlpha net (packGasState net piNode piIn piOut phi alpha) = alpha := by
  ext e; simp [gasAlpha, gasStateCoordCLM, packGasState]

@[simp] theorem packGasState_unpack {N : ℕ} (net : GasPipelineNetwork N)
    (y : EuclideanSpace ℝ (Fin (gasStateDim net))) :
    packGasState net (gasPiNode net y) (gasPiIn net y) (gasPiOut net y)
      (gasPhi net y) (gasAlpha net y) = y := by
  ext k; obtain ⟨idx, rfl⟩ := (gasStateEquiv net).surjective k
  rcases idx with i | e | e | e | e <;>
    simp [packGasState, gasPiNode, gasPiIn, gasPiOut, gasPhi, gasAlpha, gasStateCoordCLM]

@[simp] theorem gasStateCoordCLM_inl_pack {N : ℕ} (net : GasPipelineNetwork N)
    (piNode : Fin N → ℝ) (piIn piOut phi alpha : net.graph.edgeSet → ℝ) (i : Fin N) :
    gasStateCoordCLM net (Sum.inl i) (packGasState net piNode piIn piOut phi alpha) = piNode i :=
  congr_fun (gasPiNode_packGasState net piNode piIn piOut phi alpha) i

@[simp] theorem gasStateCoordCLM_inrinl_pack {N : ℕ} (net : GasPipelineNetwork N)
    (piNode : Fin N → ℝ) (piIn piOut phi alpha : net.graph.edgeSet → ℝ) (e : net.graph.edgeSet) :
    gasStateCoordCLM net (Sum.inr (Sum.inl e)) (packGasState net piNode piIn piOut phi alpha) =
      piIn e :=
  congr_fun (gasPiIn_packGasState net piNode piIn piOut phi alpha) e

@[simp] theorem gasStateCoordCLM_inrinrinl_pack {N : ℕ} (net : GasPipelineNetwork N)
    (piNode : Fin N → ℝ) (piIn piOut phi alpha : net.graph.edgeSet → ℝ) (e : net.graph.edgeSet) :
    gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inl e)))
      (packGasState net piNode piIn piOut phi alpha) = piOut e :=
  congr_fun (gasPiOut_packGasState net piNode piIn piOut phi alpha) e

@[simp] theorem gasStateCoordCLM_inrinrinrinl_pack {N : ℕ} (net : GasPipelineNetwork N)
    (piNode : Fin N → ℝ) (piIn piOut phi alpha : net.graph.edgeSet → ℝ) (e : net.graph.edgeSet) :
    gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))
      (packGasState net piNode piIn piOut phi alpha) = phi e :=
  congr_fun (gasPhi_packGasState net piNode piIn piOut phi alpha) e

@[simp] theorem gasStateCoordCLM_inrinrinrinr_pack {N : ℕ} (net : GasPipelineNetwork N)
    (piNode : Fin N → ℝ) (piIn piOut phi alpha : net.graph.edgeSet → ℝ) (e : net.graph.edgeSet) :
    gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))
      (packGasState net piNode piIn piOut phi alpha) = alpha e :=
  congr_fun (gasAlpha_packGasState net piNode piIn piOut phi alpha) e

/-- Physical equality constraint functions `H(x, y) = 0` for steady-state OGF. -/
noncomputable def gasEqCon {N : ℕ} (net : GasPipelineNetwork N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (gasStateDim net)))
    (j : Fin (gasEqDim net)) : ℝ :=
  match (gasEqEquiv net).symm j with
  | Sum.inl i => (∑ nb ∈ net.graph.neighborFinset i, gasEdgeFlow net (gasPhi net y) i nb) - x i
  | Sum.inr (Sum.inl e) =>
      gasPiIn net y e - gasPiOut net y e - net.resistance e * gasPhi net y e * |gasPhi net y e|
  | Sum.inr (Sum.inr (Sum.inl e)) =>
      if e ∈ net.compressors then
        gasPiNode net y (pipeIn net e) * gasAlpha net y e - gasPiIn net y e
      else gasPiNode net y (pipeIn net e) - gasPiIn net y e
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => gasPiNode net y (pipeOut net e) - gasPiOut net y e
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => gasAlpha net y e.1 - 1

/-- Definitional unfolding of `gasEqCon`. -/
theorem gasEqCon_def {N : ℕ} (net : GasPipelineNetwork N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (gasStateDim net)))
    (j : Fin (gasEqDim net)) :
    gasEqCon net x y j =
      match (gasEqEquiv net).symm j with
      | Sum.inl i => (∑ nb ∈ net.graph.neighborFinset i, gasEdgeFlow net (gasPhi net y) i nb) - x i
      | Sum.inr (Sum.inl e) =>
          gasPiIn net y e - gasPiOut net y e - net.resistance e * gasPhi net y e * |gasPhi net y e|
      | Sum.inr (Sum.inr (Sum.inl e)) =>
          if e ∈ net.compressors then
            gasPiNode net y (pipeIn net e) * gasAlpha net y e - gasPiIn net y e
          else gasPiNode net y (pipeIn net e) - gasPiIn net y e
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) =>
          gasPiNode net y (pipeOut net e) - gasPiOut net y e
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => gasAlpha net y e.1 - 1 := rfl

/-- Physical inequality constraint functions `G(x, y) ≤ 0` for steady-state OGF. -/
noncomputable def gasIneqCon {N : ℕ} (net : GasPipelineNetwork N)
    (_x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (gasStateDim net)))
    (i : Fin (gasIneqDim net)) : ℝ :=
  match (gasIneqEquiv net).symm i with
  | Sum.inl k => net.piNodeMin k - gasPiNode net y k
  | Sum.inr (Sum.inl k) => gasPiNode net y k - net.piNodeMax k
  | Sum.inr (Sum.inr (Sum.inl e)) => net.piInMin e - gasPiIn net y e
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => gasPiIn net y e - net.piInMax e
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) => net.piOutMin e - gasPiOut net y e
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))) => gasPiOut net y e - net.piOutMax e
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))))) => 1 - gasAlpha net y e.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))))) =>
      gasAlpha net y e.1 - net.alphaMax e.1

/-- Definitional unfolding of `gasIneqCon`. -/
theorem gasIneqCon_def {N : ℕ} (net : GasPipelineNetwork N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (gasStateDim net)))
    (i : Fin (gasIneqDim net)) :
    gasIneqCon net x y i =
      match (gasIneqEquiv net).symm i with
      | Sum.inl k => net.piNodeMin k - gasPiNode net y k
      | Sum.inr (Sum.inl k) => gasPiNode net y k - net.piNodeMax k
      | Sum.inr (Sum.inr (Sum.inl e)) => net.piInMin e - gasPiIn net y e
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => gasPiIn net y e - net.piInMax e
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) => net.piOutMin e - gasPiOut net y e
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))) =>
          gasPiOut net y e - net.piOutMax e
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))))) =>
          1 - gasAlpha net y e.1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))))) =>
          gasAlpha net y e.1 - net.alphaMax e.1 := rfl

/-- Bridge from `GasPipelineNetwork` into `TransportMarket` (with linear nodal gas cost). -/
noncomputable def GasPipelineNetwork.toTransportMarket {N : ℕ} (net : GasPipelineNetwork N) :
    TransportMarket N (gasStateDim net) (gasEqDim net) (gasIneqDim net) where
  cost q := ∑ i : Fin N, net.gasCost i * q i
  demand := WithLp.toLp 2 net.demand; qMin := WithLp.toLp 2 net.qMin
  qMax := WithLp.toLp 2 net.qMax; eqCon := gasEqCon net; ineqCon := gasIneqCon net

@[simp]
theorem GasPipelineNetwork.toTransportMarket_cost {N : ℕ} (net : GasPipelineNetwork N)
    (q : EuclideanSpace ℝ (Fin N)) :
    net.toTransportMarket.cost q = ∑ i : Fin N, net.gasCost i * q i := rfl

@[simp]
theorem GasPipelineNetwork.toTransportMarket_demand {N : ℕ} (net : GasPipelineNetwork N) :
    net.toTransportMarket.demand = WithLp.toLp 2 net.demand := rfl

@[simp]
theorem GasPipelineNetwork.toTransportMarket_qMin {N : ℕ} (net : GasPipelineNetwork N) :
    net.toTransportMarket.qMin = WithLp.toLp 2 net.qMin := rfl

@[simp]
theorem GasPipelineNetwork.toTransportMarket_qMax {N : ℕ} (net : GasPipelineNetwork N) :
    net.toTransportMarket.qMax = WithLp.toLp 2 net.qMax := rfl

@[simp]
theorem GasPipelineNetwork.toTransportMarket_eqCon {N : ℕ} (net : GasPipelineNetwork N) :
    net.toTransportMarket.eqCon = gasEqCon net := rfl

@[simp]
theorem GasPipelineNetwork.toTransportMarket_ineqCon {N : ℕ} (net : GasPipelineNetwork N) :
    net.toTransportMarket.ineqCon = gasIneqCon net := rfl

/-- Equivalence between `systemFeasibleSet` of `net.toTransportMarket` and `gasSystemSet net`. -/
theorem GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff {N : ℕ}
    (net : GasPipelineNetwork N)
    (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (gasStateDim net))) :
    (x, y) ∈ systemFeasibleSet net.toTransportMarket.eqCon net.toTransportMarket.ineqCon ↔
      (x, gasPiNode net y, gasPiIn net y, gasPiOut net y,
        gasPhi net y, gasAlpha net y) ∈ gasSystemSet net := by
  rw [mem_systemFeasibleSet_iff, mem_gasSystemSet_iff]
  change (∀ j, gasEqCon net x y j = 0) ∧ (∀ i, gasIneqCon net x y i ≤ 0) ↔ _
  rw [show (∀ j, gasEqCon net x y j = 0) ↔ ∀ idx, gasEqCon net x y (gasEqEquiv net idx) = 0 from
      ⟨fun h idx ↦ h _, fun h j ↦ by simpa using h ((gasEqEquiv net).symm j)⟩,
    show (∀ i, gasIneqCon net x y i ≤ 0) ↔ ∀ idx, gasIneqCon net x y (gasIneqEquiv net idx) ≤ 0 from
      ⟨fun h idx ↦ h _, fun h i ↦ by simpa using h ((gasIneqEquiv net).symm i)⟩]
  simp only [gasEqCon, gasIneqCon, Equiv.symm_apply_apply, Sum.forall, sub_eq_zero, sub_nonpos]
  constructor
  · rintro ⟨⟨hbal, hwey, hin, hout, halpha1⟩,
      ⟨hpiNMin, hpiNMax, hpiIMin, hpiIMax, hpiOMin, hpiOMax, halphaMin, halphaMax⟩⟩
    refine ⟨hbal, hwey, fun e he ↦ ⟨by simpa [he, sub_eq_zero] using hin e, hout e⟩,
      fun e he ↦ ⟨by simpa [he, sub_eq_zero] using hin e, hout e⟩,
      fun e ↦ ⟨hpiIMin e, hpiIMax e, hpiOMin e, hpiOMax e⟩, fun e ↦ ?_,
      fun i ↦ ⟨hpiNMin i, hpiNMax i⟩⟩
    by_cases he : e ∈ net.compressors
    · exact ⟨halphaMin ⟨e, he⟩, halphaMax ⟨e, he⟩⟩
    · rw [halpha1 ⟨e, he⟩, hnoComp e he]; exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨hbal, hwey, hcomp, hnocomp, hpipe, halpha, hnode⟩
    refine ⟨⟨hbal, hwey, fun e ↦ ?_, fun e ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩,
      ⟨fun i ↦ (hnode i).1, fun i ↦ (hnode i).2, fun e ↦ (hpipe e).1, fun e ↦ (hpipe e).2.1,
       fun e ↦ (hpipe e).2.2.1, fun e ↦ (hpipe e).2.2.2,
       fun ⟨e, _⟩ ↦ (halpha e).1, fun ⟨e, _⟩ ↦ (halpha e).2⟩⟩
    · by_cases he : e ∈ net.compressors <;> simp [he, (hcomp e _).1, (hnocomp e _).1]
    · by_cases he : e ∈ net.compressors <;> [exact (hcomp e he).2; exact (hnocomp e he).2]
    · linarith [(halpha e).1, (halpha e).2.trans_eq (hnoComp e he)]

/-- Equality of projected feasible sets for `net.toTransportMarket` and `gasProjectedSet net`. -/
theorem GasPipelineNetwork.projectedFeasibleSet_toTransportMarket_eq {N : ℕ}
    (net : GasPipelineNetwork N)
    (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1) :
    projectedFeasibleSet net.toTransportMarket.eqCon net.toTransportMarket.ineqCon =
      gasProjectedSet net := by
  ext x; rw [mem_projectedFeasibleSet_iff, mem_gasProjectedSet_iff]; constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, _, _, _, _,
      (GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff net hnoComp x y).1 hy⟩
  · rintro ⟨piNode, piIn, piOut, phi, alpha, hmem⟩
    exact ⟨packGasState net piNode piIn piOut phi alpha,
      (GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff net hnoComp x _).2
        (by simpa using hmem)⟩

/-- Full steady-state OGF nonlinear program including both linear nodal gas costs and
compressor operating costs `compCost e (alpha e)`. -/
noncomputable def GasPipelineNetwork.toNonlinearProgram {N : ℕ} (net : GasPipelineNetwork N) :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (gasStateDim net)))
      (Fin N ⊕ Fin (gasEqDim net)) (Fin N ⊕ Fin N ⊕ Fin (gasIneqDim net)) where
  obj p := (∑ i : Fin N, net.gasCost i * p.1 i) +
    (∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net p.2.2 e))
  eqCon := net.toTransportMarket.toNonlinearProgram.eqCon
  ineqCon := net.toTransportMarket.toNonlinearProgram.ineqCon

@[simp]
theorem GasPipelineNetwork.toNonlinearProgram_obj {N : ℕ} (net : GasPipelineNetwork N)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin (gasStateDim net))) :
    net.toNonlinearProgram.obj p =
      (∑ i : Fin N, net.gasCost i * p.1 i) +
        (∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net p.2.2 e)) := rfl

@[simp]
theorem GasPipelineNetwork.toNonlinearProgram_eqCon {N : ℕ} (net : GasPipelineNetwork N) :
    net.toNonlinearProgram.eqCon = net.toTransportMarket.toNonlinearProgram.eqCon := rfl

@[simp]
theorem GasPipelineNetwork.toNonlinearProgram_ineqCon {N : ℕ} (net : GasPipelineNetwork N) :
    net.toNonlinearProgram.ineqCon = net.toTransportMarket.toNonlinearProgram.ineqCon := rfl

/-- Local optimality of `(q, x, y)` for the full steady-state OGF problem. -/
def GasPipelineNetwork.IsLocalOptimal {N : ℕ} (net : GasPipelineNetwork N)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (gasStateDim net))) : Prop :=
  net.toTransportMarket.IsPrimalFeasible q x y ∧
    IsLocalMinOn net.toNonlinearProgram.obj net.toNonlinearProgram.feasibleSet (q, x, y)

/-- Primal-dual KKT conditions for the full steady-state OGF problem. -/
def GasPipelineNetwork.IsKKTPoint {N : ℕ} (net : GasPipelineNetwork N)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (gasStateDim net)))
    (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin (gasIneqDim net) → ℝ)
    (νEq : Fin (gasEqDim net) → ℝ) : Prop :=
  net.toTransportMarket.IsPrimalFeasible q x y ∧
  (∀ k, 0 ≤ μLow k) ∧ (∀ k, 0 ≤ μHigh k) ∧ (∀ i, 0 ≤ νIneq i) ∧
  (∀ k, μLow k * (net.qMin k - q k) = 0) ∧ (∀ k, μHigh k * (q k - net.qMax k) = 0) ∧
  (∀ i, νIneq i * gasIneqCon net x y i = 0) ∧
  (fderiv ℝ net.toTransportMarket.cost q - (∑ k, μLow k • EuclideanSpace.proj (𝕜 := ℝ) k) +
    (∑ k, μHigh k • EuclideanSpace.proj (𝕜 := ℝ) k) -
    (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) = 0) ∧
  ((∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) +
    (∑ i, νIneq i • fderiv ℝ (fun x' ↦ gasIneqCon net x' y i) x) +
    (∑ j, νEq j • fderiv ℝ (fun x' ↦ gasEqCon net x' y j) x) = 0) ∧
  (fderiv ℝ (fun y' ↦ ∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net y' e)) y +
    (∑ i, νIneq i • fderiv ℝ (fun y' ↦ gasIneqCon net x y' i) y) +
    (∑ j, νEq j • fderiv ℝ (fun y' ↦ gasEqCon net x y' j) y) = 0)

private lemma hasDerivAt_mul_abs (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |t₀|) t₀ := by
  rcases lt_trichotomy t₀ 0 with ht | rfl | ht
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 t₀] (fun t ↦ -(t * t)) := by
      filter_upwards [Iio_mem_nhds ht] with t ht'; rw [abs_of_neg ht']; ring
    have hd : HasDerivAt (fun t : ℝ ↦ -(t * t)) (-(1 * t₀ + t₀ * 1)) t₀ :=
      ((hasDerivAt_id t₀).mul (hasDerivAt_id t₀)).neg
    rw [abs_of_neg ht]; convert hd.congr_of_eventuallyEq hev using 1; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.continuousWithinAt (s := ({0} : Set ℝ)ᶜ) (x := (0 : ℝ))).tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t (ht : t ≠ 0); simp [ht]
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 t₀] (fun t ↦ t * t) := by
      filter_upwards [Ioi_mem_nhds ht] with t ht'; rw [abs_of_pos ht']
    have hd : HasDerivAt (fun t : ℝ ↦ t * t) (1 * t₀ + t₀ * 1) t₀ :=
      (hasDerivAt_id t₀).mul (hasDerivAt_id t₀)
    rw [abs_of_pos ht]; convert hd.congr_of_eventuallyEq hev using 1; ring

private lemma contDiff_mul_abs : ContDiff ℝ 1 (fun t : ℝ ↦ t * |t|) := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun t ↦ (hasDerivAt_mul_abs t).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ ↦ t * |t|) = fun t ↦ 2 * |t| from
    funext fun t ↦ (hasDerivAt_mul_abs t).deriv]
  exact continuous_const.mul continuous_abs

private lemma contDiff_gasEdgeFlow {N : ℕ} (net : GasPipelineNetwork N) (i j : Fin N) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasEdgeFlow net (gasPhi net p.2) i j) := by
  by_cases hadj : net.graph.Adj i j
  · let e : net.graph.edgeSet := ⟨s(i, j), hadj⟩
    let φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (gasStateDim net)) →L[ℝ] ℝ :=
      (gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin (gasStateDim net))))
    by_cases hi : i = pipeIn net e
    · convert φ.contDiff using 1
      ext p; simp only [gasEdgeFlow, hadj, ↓reduceDIte]
      split_ifs with h <;> [rfl; exact absurd hi h]
    · convert (-φ).contDiff using 1
      ext p; simp only [gasEdgeFlow, hadj, ↓reduceDIte]
      split_ifs with h <;> [exact absurd h hi; rfl]
  · convert (contDiff_const (c := (0 : ℝ))) using 1
    ext p; simp only [gasEdgeFlow, hadj, ↓reduceDIte]

private lemma contDiff_gasEqCon {N : ℕ} (net : GasPipelineNetwork N) (j : Fin (gasEqDim net)) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasEqCon net p.1 p.2 j) := by
  let fstX := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (gasStateDim net)))
  let sndY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (gasStateDim net)))
  let xCLM : Fin N → StrongDual ℝ (EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin (gasStateDim net))) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp fstX
  let cCLM : GasStateIdx net → StrongDual ℝ (EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin (gasStateDim net))) :=
    fun idx ↦ (gasStateCoordCLM net idx).comp sndY
  have hc : ∀ idx, ContDiff ℝ 1 (cCLM idx) := fun idx ↦ (cCLM idx).contDiff.of_le le_top
  rcases hidx : (gasEqEquiv net).symm j with i | e | e | e | e
  · have heq : (fun p : EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasEqCon net p.1 p.2 j) =
        (fun p ↦ (∑ nb ∈ net.graph.neighborFinset i,
          gasEdgeFlow net (gasPhi net p.2) i nb) - xCLM i p) := by
      ext p; simp [gasEqCon, hidx, xCLM, fstX]
    rw [heq]
    exact (ContDiff.sum (s := net.graph.neighborFinset i) fun nb _ ↦
      contDiff_gasEdgeFlow net i nb).sub ((xCLM i).contDiff.of_le le_top)
  · have heq : (fun p : EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasEqCon net p.1 p.2 j) =
        (fun p ↦ (cCLM (Sum.inr (Sum.inl e)) p - cCLM (Sum.inr (Sum.inr (Sum.inl e))) p) -
          net.resistance e * (cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) p *
            |cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) p|)) := by
      ext p; simp [gasEqCon, hidx, cCLM, sndY, gasPiIn, gasPiOut, gasPhi, mul_assoc]
    rw [heq]
    exact ((hc (Sum.inr (Sum.inl e))).sub (hc (Sum.inr (Sum.inr (Sum.inl e))))).sub
      (contDiff_const.mul (contDiff_mul_abs.comp (hc (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))))))
  · by_cases he : e ∈ net.compressors
    · convert ((hc (Sum.inl (pipeIn net e))).mul
        (hc (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))))).sub (hc (Sum.inr (Sum.inl e))) using 1
      ext p; simp [gasEqCon, hidx, he, cCLM, sndY, gasPiNode, gasAlpha, gasPiIn]
    · convert (hc (Sum.inl (pipeIn net e))).sub (hc (Sum.inr (Sum.inl e))) using 1
      ext p; simp [gasEqCon, hidx, he, cCLM, sndY, gasPiNode, gasPiIn]
  · convert (hc (Sum.inl (pipeOut net e))).sub (hc (Sum.inr (Sum.inr (Sum.inl e)))) using 1
    ext p; simp [gasEqCon, hidx, cCLM, sndY, gasPiNode, gasPiOut]
  · have heq : (fun p : EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasEqCon net p.1 p.2 j) =
        (fun p ↦ cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e.1)))) p - 1) := by
      ext p; simp [gasEqCon, hidx, cCLM, sndY, gasAlpha]
    rw [heq]
    exact (hc (Sum.inr (Sum.inr (Sum.inr (Sum.inr e.1))))).sub contDiff_const

private lemma contDiff_gasIneqCon {N : ℕ} (net : GasPipelineNetwork N) (i : Fin (gasIneqDim net)) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasIneqCon net p.1 p.2 i) := by
  let sndY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (gasStateDim net)))
  let cCLM : GasStateIdx net → StrongDual ℝ (EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin (gasStateDim net))) :=
    fun idx ↦ (gasStateCoordCLM net idx).comp sndY
  have h1 : ∀ (c : ℝ) (idx : GasStateIdx net), ContDiff ℝ 1 (fun p ↦ c - cCLM idx p) :=
    fun c idx ↦ contDiff_const.sub ((cCLM idx).contDiff.of_le le_top)
  have h2 : ∀ (idx : GasStateIdx net) (c : ℝ), ContDiff ℝ 1 (fun p ↦ cCLM idx p - c) :=
    fun idx c ↦ ((cCLM idx).contDiff.of_le le_top).sub contDiff_const
  rcases hidx : (gasIneqEquiv net).symm i with k | k | e | e | e | e | e | e
  · convert h1 (net.piNodeMin k) (Sum.inl k) using 1
    ext p; simp [gasIneqCon, hidx, cCLM, sndY, gasPiNode]
  · convert h2 (Sum.inl k) (net.piNodeMax k) using 1
    ext p; simp [gasIneqCon, hidx, cCLM, sndY, gasPiNode]
  · convert h1 (net.piInMin e) (Sum.inr (Sum.inl e)) using 1
    ext p; simp [gasIneqCon, hidx, cCLM, sndY, gasPiIn]
  · convert h2 (Sum.inr (Sum.inl e)) (net.piInMax e) using 1
    ext p; simp [gasIneqCon, hidx, cCLM, sndY, gasPiIn]
  · convert h1 (net.piOutMin e) (Sum.inr (Sum.inr (Sum.inl e))) using 1
    ext p; simp [gasIneqCon, hidx, cCLM, sndY, gasPiOut]
  · convert h2 (Sum.inr (Sum.inr (Sum.inl e))) (net.piOutMax e) using 1
    ext p; simp [gasIneqCon, hidx, cCLM, sndY, gasPiOut]
  · convert h1 1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr e.1)))) using 1
    ext p; simp [gasIneqCon, hidx, cCLM, sndY, gasAlpha]
  · convert h2 (Sum.inr (Sum.inr (Sum.inr (Sum.inr e.1)))) (net.alphaMax e.1) using 1
    ext p; simp [gasIneqCon, hidx, cCLM, sndY, gasAlpha]

private lemma fderiv_prod_split {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → ℝ} {x : E} {y : F}
    (hf : DifferentiableAt ℝ f (x, y)) (dx : E) (dy : F) :
    fderiv ℝ f (x, y) (dx, dy) =
      fderiv ℝ (fun x' ↦ f (x', y)) x dx + fderiv ℝ (fun y' ↦ f (x, y')) y dy := by
  have h1 : HasFDerivAt (fun x' ↦ f (x', y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have h2 : HasFDerivAt (fun y' ↦ f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ E F)) y :=
    hf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  change fderiv ℝ f (x, y) (dx, dy) = fderiv ℝ f (x, y) ((dx, 0) + (0, dy))
  rw [Prod.mk_add_mk, add_zero, zero_add]

/-- Karush–Kuhn–Tucker first-order necessity for the full steady-state OGF nonlinear program
under MFCQ. -/
theorem GasPipelineNetwork.exists_isKKTPoint_of_isLocalOptimal_hasMFCQ {N : ℕ}
    (net : GasPipelineNetwork N)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin (gasStateDim net))}
    (hopt : net.IsLocalOptimal q x y)
    (hcomp : ∀ e : net.graph.edgeSet, ContDiffAt ℝ 1 (net.compCost e) (gasAlpha net y e))
    (hmfcq : net.toNonlinearProgram.HasMFCQ (q, x, y)) :
    ∃ (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin (gasIneqDim net) → ℝ)
      (νEq : Fin (gasEqDim net) → ℝ), net.IsKKTPoint q x y μLow μHigh lam νIneq νEq := by
  let M := net.toTransportMarket; let P := net.toNonlinearProgram
  have hxP : P.IsFeasible (q, x, y) := (M.isPrimalFeasible_iff_nonlinearProgram q x y).1 hopt.1
  let fstQ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (gasStateDim net)))
  let sndXY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (gasStateDim net)))
  let fstX := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (gasStateDim net)))
  let sndY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (gasStateDim net)))
  have hCost : DifferentiableAt ℝ M.cost q := by
    rw [show M.cost = ∑ i : Fin N, net.gasCost i • EuclideanSpace.proj (𝕜 := ℝ) i from by
      ext q'; simp [M, GasPipelineNetwork.toTransportMarket]]
    exact ContinuousLinearMap.differentiableAt _
  let compObj : EuclideanSpace ℝ (Fin (gasStateDim net)) → ℝ :=
    fun y' ↦ ∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net y' e)
  have hCompObj : DifferentiableAt ℝ compObj y := DifferentiableAt.fun_sum fun e _ ↦
    ((hcomp e).differentiableAt one_ne_zero).comp y
      (gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))).differentiableAt
  have hObjP : DifferentiableAt ℝ P.obj (q, x, y) :=
    (hCost.comp (q, x, y) fstQ.differentiableAt).add
      (hCompObj.comp (q, x, y) (sndY.comp sndXY).differentiableAt)
  have hEq : ∀ j, HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasEqCon net p.1 p.2 j)
      (fderiv ℝ (fun p ↦ gasEqCon net p.1 p.2 j) (x, y)) (x, y) :=
    fun j ↦ (contDiff_gasEqCon net j).hasStrictFDerivAt one_ne_zero
  have hIneq : ∀ i, DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasIneqCon net p.1 p.2 i) (x, y) :=
    fun i ↦ (contDiff_gasIneqCon net i).differentiable one_ne_zero (x, y)
  have hEqInl : ∀ k : Fin N, HasStrictFDerivAt (P.eqCon (Sum.inl k))
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fstX.comp sndXY)) -
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)) (q, x, y) := fun k ↦ by
    simpa [P, toNonlinearProgram, M, GasPipelineNetwork.toTransportMarket,
      M.toNonlinearProgram_eqCon, fstQ, sndXY, fstX, sub_add_eq_add_sub] using
      ((((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fstX.comp sndXY)) -
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)).hasStrictFDerivAt).add_const (net.demand k)
  have hEqP : ∀ i : Fin N ⊕ Fin (gasEqDim net),
      HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) (q, x, y)) (q, x, y) := by
    rintro (k | j)
    · rw [(hEqInl k).hasFDerivAt.fderiv]; exact hEqInl k
    · have hj : HasStrictFDerivAt (P.eqCon (Sum.inr j))
          (fderiv ℝ (fun p ↦ gasEqCon net p.1 p.2 j) (x, y) ∘SL sndXY) (q, x, y) :=
        (hEq j).comp (q, x, y) sndXY.hasStrictFDerivAt
      rw [hj.hasFDerivAt.fderiv]; exact hj
  have hIneqP : ∀ j : Fin N ⊕ Fin N ⊕ Fin (gasIneqDim net),
      DifferentiableAt ℝ (P.ineqCon j) (q, x, y) := by
    rintro (k | (k | i))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp (q, x, y)
        fstQ.differentiableAt).sub_const (M.qMin k)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp (q, x, y)
        fstQ.differentiableAt).const_sub (M.qMax k)
    · exact ((hIneq i).comp (q, x, y) sndXY.differentiableAt).neg
  obtain ⟨μP, νP, hkktP⟩ :=
    P.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hxP hopt.2 hObjP hEqP hIneqP hmfcq
  let μLow : Fin N → ℝ := fun k ↦ νP (Sum.inl k)
  let μHigh : Fin N → ℝ := fun k ↦ νP (Sum.inr (Sum.inl k))
  let lam : Fin N → ℝ := fun k ↦ -μP (Sum.inl k)
  let νIneq : Fin (gasIneqDim net) → ℝ := fun i ↦ νP (Sum.inr (Sum.inr i))
  let νEq : Fin (gasEqDim net) → ℝ := fun j ↦ -μP (Sum.inr j)
  have hLP_eval : ∀ dq dx dy,
      (fderiv ℝ P.obj (q, x, y) - (∑ i, μP i • fderiv ℝ (P.eqCon i) (q, x, y)) -
        (∑ j, νP j • fderiv ℝ (P.ineqCon j) (q, x, y))) (dq, dx, dy) =
      (fderiv ℝ M.cost q - (∑ k, μLow k • EuclideanSpace.proj (𝕜 := ℝ) k) +
        (∑ k, μHigh k • EuclideanSpace.proj (𝕜 := ℝ) k) -
        (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k)) dq +
      ((∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) +
        (∑ i, νIneq i • fderiv ℝ (fun x' ↦ gasIneqCon net x' y i) x) +
        (∑ j, νEq j • fderiv ℝ (fun x' ↦ gasEqCon net x' y j) x)) dx +
      (fderiv ℝ compObj y + (∑ i, νIneq i • fderiv ℝ (fun y' ↦ gasIneqCon net x y' i) y) +
        (∑ j, νEq j • fderiv ℝ (fun y' ↦ gasEqCon net x y' j) y)) dy := by
    intro dq dx dy
    have hObj : fderiv ℝ P.obj (q, x, y) (dq, dx, dy) =
        fderiv ℝ M.cost q dq + fderiv ℝ compObj y dy := by
      rw [show P.obj = (M.cost ∘ fstQ) + (compObj ∘ sndY.comp sndXY) from rfl,
        ((hCost.hasFDerivAt.comp (q, x, y) fstQ.hasFDerivAt).add
          (hCompObj.hasFDerivAt.comp (q, x, y) (sndY.comp sndXY).hasFDerivAt)).fderiv]; rfl
    simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [hObj, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have ha : ∑ k : Fin N, μP (Sum.inl k) *
        fderiv ℝ (P.eqCon (Sum.inl k)) (q, x, y) (dq, dx, dy) =
        ∑ k : Fin N, -lam k * (dx k - dq k) := Finset.sum_congr rfl fun k _ ↦ by
      rw [(hEqInl k).hasFDerivAt.fderiv]; simp [lam, fstX, sndXY, fstQ]
    have hb : ∑ j : Fin (gasEqDim net), μP (Sum.inr j) *
        fderiv ℝ (P.eqCon (Sum.inr j)) (q, x, y) (dq, dx, dy) =
        ∑ j : Fin (gasEqDim net), -νEq j * (fderiv ℝ (fun x' ↦ gasEqCon net x' y j) x dx +
          fderiv ℝ (fun y' ↦ gasEqCon net x y' j) y dy) := Finset.sum_congr rfl fun j _ ↦ by
      rw [show P.eqCon (Sum.inr j) = (fun p ↦ gasEqCon net p.1 p.2 j) ∘ sndXY from rfl,
        ((hEq j).hasFDerivAt.comp (q, x, y) sndXY.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
      change μP (Sum.inr j) * fderiv ℝ (fun p ↦ gasEqCon net p.1 p.2 j) (x, y) (dx, dy) = _
      rw [fderiv_prod_split (hEq j).differentiableAt dx dy]; simp [νEq]
    have hc : ∑ k : Fin N, νP (Sum.inl k) *
        fderiv ℝ (P.ineqCon (Sum.inl k)) (q, x, y) (dq, dx, dy) = ∑ k : Fin N, μLow k * dq k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [(by simpa [P, toNonlinearProgram, TransportMarket.toNonlinearProgram_ineqCon, fstQ]
          using ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (q, x, y)
            fstQ.hasFDerivAt).sub_const (M.qMin k) : HasFDerivAt (P.ineqCon (Sum.inl k))
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ) (q, x, y)).fderiv]; rfl
    have hd : ∑ k : Fin N, νP (Sum.inr (Sum.inl k)) *
        fderiv ℝ (P.ineqCon (Sum.inr (Sum.inl k))) (q, x, y) (dq, dx, dy) =
        ∑ k : Fin N, μHigh k * (-dq k) := Finset.sum_congr rfl fun k _ ↦ by
      rw [(by simpa [P, toNonlinearProgram, TransportMarket.toNonlinearProgram_ineqCon, fstQ,
            sub_eq_add_neg] using (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (q, x, y)
              fstQ.hasFDerivAt).neg).const_add (M.qMax k) :
          HasFDerivAt (P.ineqCon (Sum.inr (Sum.inl k)))
            (-((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)) (q, x, y)).fderiv]; rfl
    have he : ∑ i : Fin (gasIneqDim net), νP (Sum.inr (Sum.inr i)) *
        fderiv ℝ (P.ineqCon (Sum.inr (Sum.inr i))) (q, x, y) (dq, dx, dy) =
        ∑ i : Fin (gasIneqDim net), νIneq i *
          (-(fderiv ℝ (fun x' ↦ gasIneqCon net x' y i) x dx +
             fderiv ℝ (fun y' ↦ gasIneqCon net x y' i) y dy)) := Finset.sum_congr rfl fun i _ ↦ by
      rw [show P.ineqCon (Sum.inr (Sum.inr i)) = -((fun p ↦ gasIneqCon net p.1 p.2 i) ∘ sndXY)
        from rfl, (((hIneq i).hasFDerivAt.comp (q, x, y) sndXY.hasFDerivAt).neg).fderiv,
        neg_apply, ContinuousLinearMap.comp_apply]
      change νP (Sum.inr (Sum.inr i)) *
        -(fderiv ℝ (fun p ↦ gasIneqCon net p.1 p.2 i) (x, y) (dx, dy)) = _
      rw [fderiv_prod_split (hIneq i) dx dy]
    rw [ha, hb, hc, hd, he]
    simp only [mul_sub, mul_neg, mul_add, neg_mul, neg_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    simp_rw [show ∀ (v : EuclideanSpace ℝ (Fin N)) (k : Fin N),
      (EuclideanSpace.proj (𝕜 := ℝ) k) v = v k from fun _ _ ↦ rfl]; ring
  refine ⟨μLow, μHigh, lam, νIneq, νEq, hopt.1,
    fun k ↦ hkktP.2.1 (Sum.inl k), fun k ↦ hkktP.2.1 (Sum.inr (Sum.inl k)),
    fun i ↦ hkktP.2.1 (Sum.inr (Sum.inr i)),
    fun k ↦ by have h := hkktP.2.2.1 (Sum.inl k)
               change νP (Sum.inl k) * (q k - M.qMin k) = 0 at h
               dsimp only [M, GasPipelineNetwork.toTransportMarket] at h; linarith,
    fun k ↦ by have h := hkktP.2.2.1 (Sum.inr (Sum.inl k))
               change νP (Sum.inr (Sum.inl k)) * (M.qMax k - q k) = 0 at h
               dsimp only [M, GasPipelineNetwork.toTransportMarket] at h; linarith,
    fun i ↦ by have h := hkktP.2.2.1 (Sum.inr (Sum.inr i))
               change νP (Sum.inr (Sum.inr i)) * (-gasIneqCon net x y i) = 0 at h; linarith,
    ContinuousLinearMap.ext fun dq ↦ ?_, ContinuousLinearMap.ext fun dx ↦ ?_,
    ContinuousLinearMap.ext fun dy ↦ ?_⟩
  · have h := congr_arg (fun φ ↦ φ (dq, 0, 0)) hkktP.2.2.2; rw [hLP_eval] at h; simpa using h
  · have h := congr_arg (fun φ ↦ φ (0, dx, 0)) hkktP.2.2.2; rw [hLP_eval] at h; simpa using h
  · have h := congr_arg (fun φ ↦ φ (0, 0, dy)) hkktP.2.2.2; rw [hLP_eval] at h
    dsimp only [compObj] at h; simpa using h

end MarketBridge

/-! ### 4. Compression Ratio Interpolation, Star-Shapedness, and Revenue Adequacy -/

section RepairedTheorem3

/-- Exact compression ratio interpolation identity:
`(α_s - 1) / (α - 1) = (s^2 * π_i) / ((1 - s^2) * π_c + s^2 * π_i)` for `α ≠ 1`. -/
theorem gasAlphaScale_sub_one_div (π_c π_i α s : ℝ) (hα : α ≠ 1)
    (hden : (1 - s ^ 2) * π_c + s ^ 2 * π_i ≠ 0) :
    (((π_c + s ^ 2 * (π_i * α - π_c)) / (π_c + s ^ 2 * (π_i - π_c))) - 1) / (α - 1) =
      (s ^ 2 * π_i) / ((1 - s ^ 2) * π_c + s ^ 2 * π_i) := by
  have hden' : π_c + s ^ 2 * (π_i - π_c) ≠ 0 := by convert hden using 1; ring
  rw [div_sub_one hden', div_div, mul_comm (π_c + s ^ 2 * (π_i - π_c)) (α - 1), ← div_div]
  have hnum : π_c + s ^ 2 * (π_i * α - π_c) - (π_c + s ^ 2 * (π_i - π_c)) =
      s ^ 2 * π_i * (α - 1) := by ring
  rw [hnum, mul_div_cancel_right₀ _ (sub_ne_zero.2 hα)]; congr 1; ring

private lemma convex_comb_mem_Icc {a b c d s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : a ≤ c ∧ c ≤ b) (hd : a ≤ d ∧ d ≤ b) :
    a ≤ c + s ^ 2 * (d - c) ∧ c + s ^ 2 * (d - c) ≤ b := by
  have hs2_0 : 0 ≤ s ^ 2 := sq_nonneg s; have hs2_1 : s ^ 2 ≤ 1 := by nlinarith
  rw [show c + s ^ 2 * (d - c) = (1 - s ^ 2) * c + s ^ 2 * d by ring]
  exact ⟨by nlinarith [hc.1, hd.1], by nlinarith [hc.2, hd.2]⟩

private lemma scale_denom_pos {π_c π_i s : ℝ} (hπ : 0 < π_c) (hi : 0 < π_i)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < π_c + s ^ 2 * (π_i - π_c) := by
  rw [show π_c + s ^ 2 * (π_i - π_c) = (1 - s ^ 2) * π_c + s ^ 2 * π_i by ring]
  rcases eq_or_lt_of_le hs0 with rfl | hsPos
  · simp [hπ]
  · have hs2_1 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_pos_of_pos hsPos]

private lemma gasAlphaScale_mem_Icc {π_c π_i α αMax s : ℝ} (hπ : 0 < π_c) (hi : 0 < π_i)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hα1 : 1 ≤ α) (hαMax : α ≤ αMax) :
    let α_s := (π_c + s ^ 2 * (π_i * α - π_c)) / (π_c + s ^ 2 * (π_i - π_c))
    1 ≤ α_s ∧ α_s ≤ α ∧ α_s ≤ αMax := by
  intro α_s; have hden := scale_denom_pos hπ hi hs0 hs1
  have hdiff : α_s - 1 = (s ^ 2 * π_i * (α - 1)) / (π_c + s ^ 2 * (π_i - π_c)) := by
    dsimp only [α_s]; field_simp [hden.ne']; ring
  have hs2_1 : s ^ 2 ≤ 1 := by nlinarith
  have h1 : 1 ≤ α_s := by
    rw [← sub_nonneg, hdiff]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg s) hi.le) (by linarith)) hden.le
  have hle_den : s ^ 2 * π_i ≤ π_c + s ^ 2 * (π_i - π_c) := by nlinarith
  have h2 : α_s ≤ α := by
    have hdiv_le : (s ^ 2 * π_i * (α - 1)) / (π_c + s ^ 2 * (π_i - π_c)) ≤ α - 1 :=
      (div_le_iff₀ hden).2 (by nlinarith)
    linarith
  exact ⟨h1, h2, h2.trans hαMax⟩

/-- Scaling invariance of `gasSystemSet` along the quadratic-pressure / linear-flow curve for all
`s ∈ [0, 1]` under `SatisfiesCommonPressure` and positive nodal squared pressures. -/
theorem gasSystemSet_scale_mem {N : ℕ} (net : GasPipelineNetwork N) {π_c : ℝ} (hπPos : 0 < π_c)
    (hπNode : ∀ i : Fin N, net.piNodeMin i ≤ π_c ∧ π_c ≤ net.piNodeMax i)
    (hπPipe : ∀ e : net.graph.edgeSet, net.piInMin e ≤ π_c ∧ π_c ≤ net.piInMax e ∧
      net.piOutMin e ≤ π_c ∧ π_c ≤ net.piOutMax e)
    (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    {x : EuclideanSpace ℝ (Fin N)} {piNode : Fin N → ℝ}
    {piIn piOut phi alpha : net.graph.edgeSet → ℝ}
    (hfeas : (x, piNode, piIn, piOut, phi, alpha) ∈ gasSystemSet net)
    (hpiPos : ∀ i : Fin N, 0 < piNode i) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s • x, fun i ↦ π_c + s ^ 2 * (piNode i - π_c), fun e ↦ π_c + s ^ 2 * (piIn e - π_c),
      fun e ↦ π_c + s ^ 2 * (piOut e - π_c), fun e ↦ s * phi e,
      fun e ↦ (π_c + s ^ 2 * (piIn e - π_c)) /
        (π_c + s ^ 2 * (piNode (pipeIn net e) - π_c))) ∈ gasSystemSet net := by
  rw [mem_gasSystemSet_iff] at hfeas ⊢
  rcases hfeas with ⟨hbal, hwey, hcomp, hnocomp, hpipe, halpha, hnode⟩
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e he ↦ ⟨?_, ?_⟩, fun e he ↦ ⟨?_, ?_⟩, fun e ↦ ?_,
    fun e ↦ ?_, fun i ↦ convex_comb_mem_Icc hs0 hs1 (hπNode i) (hnode i)⟩
  · simp_rw [gasEdgeFlow_smul, ← Finset.mul_sum, hbal i]; rfl
  · rw [abs_mul, abs_of_nonneg hs0, show (π_c + s ^ 2 * (piIn e - π_c)) -
      (π_c + s ^ 2 * (piOut e - π_c)) = s ^ 2 * (piIn e - piOut e) by ring, hwey e]; ring
  · exact mul_div_cancel₀ _ (scale_denom_pos hπPos (hpiPos (pipeIn net e)) hs0 hs1).ne'
  · rw [(hcomp e he).2]
  · rw [(hnocomp e he).1]
  · rw [(hnocomp e he).2]
  · have hin := convex_comb_mem_Icc hs0 hs1 ⟨(hπPipe e).1, (hπPipe e).2.1⟩
      ⟨(hpipe e).1, (hpipe e).2.1⟩
    have hout := convex_comb_mem_Icc hs0 hs1 ⟨(hπPipe e).2.2.1, (hπPipe e).2.2.2⟩
      ⟨(hpipe e).2.2.1, (hpipe e).2.2.2⟩
    exact ⟨hin.1, hin.2, hout.1, hout.2⟩
  · by_cases he : e ∈ net.compressors
    · rw [← (hcomp e he).1]
      have hsc := gasAlphaScale_mem_Icc hπPos (hpiPos (pipeIn net e)) hs0 hs1
        (halpha e).1 (halpha e).2
      exact ⟨hsc.1, hsc.2.2⟩
    · rw [← (hnocomp e he).1, div_self (scale_denom_pos hπPos (hpiPos (pipeIn net e)) hs0 hs1).ne',
        hnoComp e he]; exact ⟨le_rfl, le_rfl⟩

/-- Star-convexity of `gasProjectedSet net` with respect to `0` under `SatisfiesCommonPressure`
and positive nodal squared-pressure lower bounds. -/
theorem gasProjectedSet_starConvex {N : ℕ} (net : GasPipelineNetwork N)
    (hcp : SatisfiesCommonPressure net) (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    (hpiMin : ∀ i : Fin N, 0 < net.piNodeMin i) :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin N)) (gasProjectedSet net) := by
  rw [starConvex_zero_iff]; rcases hcp with ⟨_, π_c, hπPos, hπNode, hπPipe⟩
  intro x hx s hs0 hs1; rw [mem_gasProjectedSet_iff] at hx ⊢
  rcases hx with ⟨piNode, piIn, piOut, phi, alpha, hfeas⟩
  have hpiPos : ∀ i : Fin N, 0 < piNode i := fun i ↦ lt_of_lt_of_le (hpiMin i)
    (((mem_gasSystemSet_iff net x piNode piIn piOut phi alpha).1 hfeas).2.2.2.2.2.2 i).1
  exact ⟨_, _, _, _, _, gasSystemSet_scale_mem net hπPos hπNode hπPipe hnoComp hfeas hpiPos hs0 hs1⟩

/-- Global star-shapedness (`IsGloballyStarShaped`) of `net.toTransportMarket`. -/
theorem gasSystemSet_isGloballyStarShaped {N : ℕ} (net : GasPipelineNetwork N)
    (hcp : SatisfiesCommonPressure net) (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    (hpiMin : ∀ i : Fin N, 0 < net.piNodeMin i) :
    IsGloballyStarShaped net.toTransportMarket.eqCon net.toTransportMarket.ineqCon := by
  rw [isGloballyStarShaped_def,
    GasPipelineNetwork.projectedFeasibleSet_toTransportMarket_eq net hnoComp]
  exact gasProjectedSet_starConvex net hcp hnoComp hpiMin

private noncomputable def gasShrinkageCurve {N : ℕ} (net : GasPipelineNetwork N)
    (π_c : ℝ) (y : EuclideanSpace ℝ (Fin (gasStateDim net))) :
    ℝ → EuclideanSpace ℝ (Fin (gasStateDim net)) :=
  fun s ↦ packGasState net (fun i ↦ π_c + s ^ 2 * (gasPiNode net y i - π_c))
    (fun e ↦ π_c + s ^ 2 * (gasPiIn net y e - π_c))
    (fun e ↦ π_c + s ^ 2 * (gasPiOut net y e - π_c)) (fun e ↦ s * gasPhi net y e)
    (fun e ↦ (π_c + s ^ 2 * (gasPiIn net y e - π_c)) /
      (π_c + s ^ 2 * (gasPiNode net y (pipeIn net e) - π_c)))

private lemma gasShrinkageCurve_at_one {N : ℕ} (net : GasPipelineNetwork N)
    (π_c : ℝ) (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin (gasStateDim net))}
    (hsys : (x, gasPiNode net y, gasPiIn net y, gasPiOut net y,
      gasPhi net y, gasAlpha net y) ∈ gasSystemSet net)
    (hpiPos : ∀ i : Fin N, 0 < gasPiNode net y i) : gasShrinkageCurve net π_c y 1 = y := by
  have hα1 : (fun e ↦ (π_c + (1 : ℝ) ^ 2 * (gasPiIn net y e - π_c)) /
      (π_c + (1 : ℝ) ^ 2 * (gasPiNode net y (pipeIn net e) - π_c))) = gasAlpha net y := by
    ext e; have hne := (hpiPos (pipeIn net e)).ne'
    by_cases he : e ∈ net.compressors
    · have hc := ((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.1 e he
      simp only [one_pow, one_mul, add_sub_cancel]; rw [← hc.1, mul_div_cancel_left₀ _ hne]
    · have hc := ((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.2.1 e he
      simp only [one_pow, one_mul, add_sub_cancel]; rw [← hc.1, div_self hne]
      linarith [(((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.2.2.2.1 e).1,
        ((((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.2.2.2.1 e).2).trans_eq (hnoComp e he)]
  rw [gasShrinkageCurve, hα1]; simp only [one_pow, one_mul, add_sub_cancel, packGasState_unpack]

private lemma gasShrinkageCurve_alpha_differentiableAt {N : ℕ} (net : GasPipelineNetwork N)
    (π_c : ℝ) (y : EuclideanSpace ℝ (Fin (gasStateDim net)))
    (hpiPos : ∀ i : Fin N, 0 < gasPiNode net y i) (e : net.graph.edgeSet) :
    DifferentiableAt ℝ (fun s ↦ gasAlpha net (gasShrinkageCurve net π_c y s) e) 1 := by
  rw [show (fun s ↦ gasAlpha net (gasShrinkageCurve net π_c y s) e) = fun s ↦
    (π_c + (s * s) * (gasPiIn net y e - π_c)) /
      (π_c + (s * s) * (gasPiNode net y (pipeIn net e) - π_c)) from by
    ext s; simp [gasShrinkageCurve, sq]]
  have hsq := (hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_id (1 : ℝ))
  exact (((hsq.mul_const (gasPiIn net y e - π_c)).const_add π_c).div
    ((hsq.mul_const (gasPiNode net y (pipeIn net e) - π_c)).const_add π_c)
    (by simpa using (hpiPos (pipeIn net e)).ne')).differentiableAt

private lemma gasShrinkageCurve_differentiableAt {N : ℕ} (net : GasPipelineNetwork N)
    (π_c : ℝ) (y : EuclideanSpace ℝ (Fin (gasStateDim net)))
    (hpiPos : ∀ i : Fin N, 0 < gasPiNode net y i) :
    DifferentiableAt ℝ (gasShrinkageCurve net π_c y) 1 := by
  refine ((EuclideanSpace.equiv (Fin (gasStateDim net)) ℝ).symm.toContinuousLinearMap
    ).differentiableAt.comp 1 (differentiableAt_pi.2 fun k ↦ ?_)
  obtain ⟨idx, rfl⟩ := (gasStateEquiv net).surjective k
  rcases idx with i | e | e | e | e
  · convert (by fun_prop : DifferentiableAt ℝ
      (fun s : ℝ ↦ π_c + s ^ 2 * (gasPiNode net y i - π_c)) 1) using 1
    ext s; simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  · convert (by fun_prop : DifferentiableAt ℝ
      (fun s : ℝ ↦ π_c + s ^ 2 * (gasPiIn net y e - π_c)) 1) using 1
    ext s; simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl]
  · convert (by fun_prop : DifferentiableAt ℝ
      (fun s : ℝ ↦ π_c + s ^ 2 * (gasPiOut net y e - π_c)) 1) using 1
    ext s; simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl]
  · convert (by fun_prop : DifferentiableAt ℝ (fun s : ℝ ↦ s * gasPhi net y e) 1) using 1
    ext s; simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl]
  · convert gasShrinkageCurve_alpha_differentiableAt net π_c y hpiPos e using 1
    ext s; simp only [gasShrinkageCurve, gasAlpha_packGasState, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inr]

private lemma gasShrinkageCurve_mem {N : ℕ} (net : GasPipelineNetwork N) {π_c : ℝ} (hπPos : 0 < π_c)
    (hπNode : ∀ i : Fin N, net.piNodeMin i ≤ π_c ∧ π_c ≤ net.piNodeMax i)
    (hπPipe : ∀ e : net.graph.edgeSet, net.piInMin e ≤ π_c ∧ π_c ≤ net.piInMax e ∧
      net.piOutMin e ≤ π_c ∧ π_c ≤ net.piOutMax e)
    (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin (gasStateDim net))}
    (hsys : (x, gasPiNode net y, gasPiIn net y, gasPiOut net y,
      gasPhi net y, gasAlpha net y) ∈ gasSystemSet net)
    (hpiPos : ∀ i : Fin N, 0 < gasPiNode net y i) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s • x, gasShrinkageCurve net π_c y s) ∈
      systemFeasibleSet net.toTransportMarket.eqCon net.toTransportMarket.ineqCon := by
  rw [GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff net hnoComp]
  simp only [gasShrinkageCurve, gasPiNode_packGasState, gasPiIn_packGasState,
    gasPiOut_packGasState, gasPhi_packGasState, gasAlpha_packGasState]
  exact gasSystemSet_scale_mem net hπPos hπNode hπPipe hnoComp hsys hpiPos hs0 hs1

/-- Lifted local star-shapedness (`IsLiftedLocallyStarShaped`) at every system-feasible point of
`net.toTransportMarket` under `SatisfiesCommonPressure` and positive nodal pressure lower
bounds. -/
theorem gasSystemSet_isLiftedLocallyStarShaped {N : ℕ} (net : GasPipelineNetwork N)
    (hcp : SatisfiesCommonPressure net) (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    (hpiMin : ∀ i : Fin N, 0 < net.piNodeMin i)
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin (gasStateDim net))}
    (hfeas : (x, y) ∈ systemFeasibleSet net.toTransportMarket.eqCon net.toTransportMarket.ineqCon) :
    IsLiftedLocallyStarShaped net.toTransportMarket.eqCon net.toTransportMarket.ineqCon x y := by
  refine ⟨hfeas, 1 / 2, ?_⟩; rcases hcp with ⟨_, π_c, hπPos, hπNode, hπPipe⟩
  have hsys :=
    (GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff net hnoComp x y).1 hfeas
  have hpiPos : ∀ i : Fin N, 0 < gasPiNode net y i := fun i ↦ lt_of_lt_of_le (hpiMin i)
    (((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.2.2.2.2 i).1
  exact ⟨gasShrinkageCurve net π_c y, by norm_num, by norm_num,
    gasShrinkageCurve_at_one net π_c hnoComp hsys hpiPos, fun s hs0 hs1 ↦
      gasShrinkageCurve_mem net hπPos hπNode hπPipe hnoComp hsys hpiPos (by linarith) hs1,
    (gasShrinkageCurve_differentiableAt net π_c y hpiPos).differentiableWithinAt⟩

/-- Revenue adequacy for `net.toTransportMarket` (linear nodal gas cost without compressor cost
terms) at any local optimum satisfying MFCQ, `SatisfiesCommonPressure`, and positive nodal
pressure lower bounds. -/
theorem gasTransportMarket_isRevenueAdequate {N : ℕ} (net : GasPipelineNetwork N)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin (gasStateDim net))}
    (hopt : net.toTransportMarket.IsLocalOptimal q x y)
    (hmfcq : net.toTransportMarket.toNonlinearProgram.HasMFCQ (q, x, y))
    (hcp : SatisfiesCommonPressure net) (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    (hpiMin : ∀ i : Fin N, 0 < net.piNodeMin i) :
    ∃ (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin (gasIneqDim net) → ℝ)
      (νEq : Fin (gasEqDim net) → ℝ),
      net.toTransportMarket.IsKKTPoint q x y μLow μHigh lam νIneq νEq ∧
      IsRevenueAdequate (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) q := by
  have hCost : DifferentiableAt ℝ net.toTransportMarket.cost q := by
    rw [show net.toTransportMarket.cost =
      ∑ i : Fin N, net.gasCost i • EuclideanSpace.proj (𝕜 := ℝ) i from by
        ext q'; simp [GasPipelineNetwork.toTransportMarket]]
    exact ContinuousLinearMap.differentiableAt _
  exact revenueAdequate_of_isLocalOptimal_hasMFCQ_isLiftedLocallyStarShaped net.toTransportMarket
    hopt hCost (fun j ↦ (contDiff_gasEqCon net j).hasStrictFDerivAt one_ne_zero)
    (fun i ↦ (contDiff_gasIneqCon net i).differentiable one_ne_zero (x, y))
    hmfcq (gasSystemSet_isLiftedLocallyStarShaped net hcp hnoComp hpiMin hopt.1.2)

private lemma deriv_nonneg_of_monotoneOn_Ici {f : ℝ → ℝ} {a : ℝ}
    (hmono : MonotoneOn f (Set.Ici 1)) (ha : 1 ≤ a) (hdiff : DifferentiableAt ℝ f a) :
    0 ≤ deriv f a := by
  refine ge_of_tendsto (((hasDerivAt_iff_tendsto_slope.1 hdiff.hasDerivAt).mono_left
    (nhdsWithin_mono a (s := Ioi a) fun _ (ht : a < _) ↦ ne_of_gt ht)).congr'
    (Eventually.of_forall (slope_def_field f a))) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi a)] with t (ht : a < t)
  exact div_nonneg (sub_nonneg.2 (hmono ha (ha.trans ht.le) ht.le)) (sub_pos.2 ht).le

private lemma curve_ineq_fderiv_nonpos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F → ℝ) {x : E} {y : F}
    {γ : ℝ → F} (hγ1 : γ 1 = y) (hγ_diff : DifferentiableAt ℝ γ 1)
    (hG : DifferentiableAt ℝ (fun p : E × F ↦ G p.1 p.2) (x, y))
    (hG1 : G x y = 0) (hle : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → G (s • x) (γ s) ≤ 0) :
    fderiv ℝ (fun p : E × F ↦ G p.1 p.2) (x, y) (-x, -deriv γ 1) ≤ 0 := by
  have hφ : HasDerivAt (fun s : ℝ ↦ (s • x, γ s)) ((1 : ℝ) • x, deriv γ 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).smul_const x).prodMk hγ_diff.hasDerivAt
  rw [one_smul] at hφ
  have hGd : HasFDerivAt (fun p : E × F ↦ G p.1 p.2)
      (fderiv ℝ (fun p : E × F ↦ G p.1 p.2) (x, y)) ((1 : ℝ) • x, γ 1) := by
    simpa [hγ1] using hG.hasFDerivAt
  have hpos : 0 ≤ fderiv ℝ (fun p : E × F ↦ G p.1 p.2) (x, y) (x, deriv γ 1) := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ G (s • x) (γ s))
        (fderiv ℝ (fun p : E × F ↦ G p.1 p.2) (x, y) (x, deriv γ 1)) 1 := by
      simpa [Function.comp_def] using hGd.comp_hasDerivAt 1 hφ
    refine ge_of_tendsto (((hasDerivAt_iff_tendsto_slope.1 hd1).mono_left
      (nhdsWithin_mono 1 (s := Iio 1) fun _ (ht : _ < 1) ↦ ne_of_lt ht)).congr'
      (Eventually.of_forall (slope_def_field (fun s ↦ G (s • x) (γ s)) 1))) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with s hs (hs1 : s < 1)
    have h1 : G ((1 : ℝ) • x) (γ 1) = 0 := by simpa [hγ1] using hG1
    exact div_nonneg_of_nonpos (by linarith [hle s hs.1.le hs1.le]) (sub_neg.2 hs1).le
  rw [show (-x, -deriv γ 1) = -((x, deriv γ 1) : E × F) from rfl, map_neg]; linarith

private lemma curve_eq_fderiv_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : E → F → ℝ) {x : E} {y : F}
    {γ : ℝ → F} (hγ1 : γ 1 = y) (hγ_diff : DifferentiableAt ℝ γ 1)
    (hH : DifferentiableAt ℝ (fun p : E × F ↦ H p.1 p.2) (x, y))
    (hzero : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → H (s • x) (γ s) = 0) :
    fderiv ℝ (fun p : E × F ↦ H p.1 p.2) (x, y) (-x, -deriv γ 1) = 0 := by
  have hxy : H x y = 0 := by simpa [hγ1] using hzero 1 zero_le_one le_rfl
  have hle := curve_ineq_fderiv_nonpos H hγ1 hγ_diff hH hxy fun s hs0 hs1 ↦ (hzero s hs0 hs1).le
  have hge := curve_ineq_fderiv_nonpos (fun a b ↦ -H a b) hγ1 hγ_diff hH.neg (by simp [hxy])
    fun s hs0 hs1 ↦ by simp [hzero s hs0 hs1]
  rw [show (fun p : E × F ↦ -H p.1 p.2) = -(fun p : E × F ↦ H p.1 p.2) from rfl,
    fderiv_neg, neg_apply] at hge; linarith

/-- **Repaired Theorem 3 (Steady-State OGF Revenue Adequacy)**: at any local optimum `(q, x, y)` of
the full steady-state OGF program satisfying MFCQ, `SatisfiesCommonPressure`, `alphaMax e = 1` on
non-compressor edges, positive nodal squared-pressure lower bounds, and smooth nondecreasing
compressor costs on `[1, ∞)`, there exist KKT multipliers whose locational prices `lam` are
revenue adequate. -/
theorem gasOptimal_isRevenueAdequate {N : ℕ} (net : GasPipelineNetwork N)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin (gasStateDim net))}
    (hopt : net.IsLocalOptimal q x y) (hmfcq : net.toNonlinearProgram.HasMFCQ (q, x, y))
    (hcp : SatisfiesCommonPressure net) (hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1)
    (hpiMin : ∀ i : Fin N, 0 < net.piNodeMin i)
    (hcompSmooth : ∀ e : net.graph.edgeSet, ContDiffAt ℝ 1 (net.compCost e) (gasAlpha net y e))
    (hcompMono : ∀ e ∈ net.compressors, MonotoneOn (net.compCost e) (Set.Ici 1)) :
    ∃ (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin (gasIneqDim net) → ℝ)
      (νEq : Fin (gasEqDim net) → ℝ), net.IsKKTPoint q x y μLow μHigh lam νIneq νEq ∧
      IsRevenueAdequate (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) q := by
  obtain ⟨μLow, μHigh, lam, νIneq, νEq, hkkt⟩ :=
    net.exists_isKKTPoint_of_isLocalOptimal_hasMFCQ hopt hcompSmooth hmfcq
  refine ⟨μLow, μHigh, lam, νIneq, νEq, hkkt, ?_⟩
  rcases hcp with ⟨_, π_c, hπPos, hπNode, hπPipe⟩
  have hsys :=
    (GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff net hnoComp x y).1 hopt.1.2
  have hpiPos : ∀ i : Fin N, 0 < gasPiNode net y i := fun i ↦ lt_of_lt_of_le (hpiMin i)
    (((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.2.2.2.2 i).1
  let γ := gasShrinkageCurve net π_c y
  have hγ1 : γ 1 = y := gasShrinkageCurve_at_one net π_c hnoComp hsys hpiPos
  have hγ_feas := fun s (hs0 : 0 ≤ s) (hs1 : s ≤ 1) ↦
    gasShrinkageCurve_mem net hπPos hπNode hπPipe hnoComp hsys hpiPos hs0 hs1
  have hα_diff := gasShrinkageCurve_alpha_differentiableAt net π_c y hpiPos
  have hγ_diff := gasShrinkageCurve_differentiableAt net π_c y hpiPos
  let v_y := deriv γ 1; let δ_y := -v_y
  have hEq : ∀ j, DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasEqCon net p.1 p.2 j) (x, y) :=
    fun j ↦ (contDiff_gasEqCon net j).differentiable one_ne_zero (x, y)
  have hIneq : ∀ i, DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin (gasStateDim net)) ↦ gasIneqCon net p.1 p.2 i) (x, y) :=
    fun i ↦ (contDiff_gasIneqCon net i).differentiable one_ne_zero (x, y)
  have hHdir : ∀ j, fderiv ℝ (fun p ↦ gasEqCon net p.1 p.2 j) (x, y) (-x, δ_y) = 0 :=
    fun j ↦ curve_eq_fderiv_zero (fun x' y' ↦ gasEqCon net x' y' j) hγ1 hγ_diff (hEq j)
      fun s hs0 hs1 ↦ (hγ_feas s hs0 hs1).1 j
  have hGdir : ∀ i, gasIneqCon net x y i = 0 →
      fderiv ℝ (fun p ↦ gasIneqCon net p.1 p.2 i) (x, y) (-x, δ_y) ≤ 0 :=
    fun i hi ↦ curve_ineq_fderiv_nonpos (fun x' y' ↦ gasIneqCon net x' y' i) hγ1 hγ_diff (hIneq i)
      hi fun s hs0 hs1 ↦ (hγ_feas s hs0 hs1).2 i
  rcases hkkt with ⟨⟨⟨hx, _⟩, _⟩, _, _, hνnn, _, _, hcompG, _, hstat_x, hstat_y⟩
  let compObj : EuclideanSpace ℝ (Fin (gasStateDim net)) → ℝ :=
    fun y' ↦ ∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net y' e)
  have hrev : netRevenue (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) q =
      -(∑ i : Fin (gasIneqDim net), νIneq i *
          fderiv ℝ (fun p ↦ gasIneqCon net p.1 p.2 i) (x, y) (-x, δ_y)) +
        fderiv ℝ compObj y v_y := by
    change netRevenue (WithLp.toLp 2 lam) net.toTransportMarket.demand q = _
    rw [netRevenue_eq_neg_inner hx]
    have hinner : ⟪WithLp.toLp 2 lam, x⟫_ℝ = ∑ k : Fin N, lam k * x k := by
      simp [PiLp.inner_apply, mul_comm]
    have hpx := congr_arg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) ↦ φ x) hstat_x
    have hpy := congr_arg
      (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin (gasStateDim net))) ↦ φ δ_y) hstat_y
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply]
      at hpx hpy
    simp_rw [show ∀ k : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) k) x = x k from fun _ ↦ rfl] at hpx
    have hsumH : ∑ j : Fin (gasEqDim net), νEq j * fderiv ℝ (fun x' ↦ gasEqCon net x' y j) x x =
        ∑ j : Fin (gasEqDim net), νEq j * fderiv ℝ (fun y' ↦ gasEqCon net x y' j) y δ_y :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hj := hHdir j; rw [fderiv_prod_split (hEq j), map_neg] at hj
        rw [show fderiv ℝ (fun x' ↦ gasEqCon net x' y j) x x =
          fderiv ℝ (fun y' ↦ gasEqCon net x y' j) y δ_y by linarith]
    have hsumG : ∑ i : Fin (gasIneqDim net), νIneq i *
        fderiv ℝ (fun p ↦ gasIneqCon net p.1 p.2 i) (x, y) (-x, δ_y) =
        ∑ i : Fin (gasIneqDim net), (-(νIneq i * fderiv ℝ (fun x' ↦ gasIneqCon net x' y i) x x) +
          νIneq i * fderiv ℝ (fun y' ↦ gasIneqCon net x y' i) y δ_y) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_prod_split (hIneq i), map_neg]; ring
    have hcomp_neg : fderiv ℝ compObj y δ_y = -fderiv ℝ compObj y v_y := map_neg _ _
    rw [hinner, hsumG, Finset.sum_add_distrib, Finset.sum_neg_distrib]; linarith
  have hineq_nonneg : 0 ≤ -(∑ i : Fin (gasIneqDim net), νIneq i *
      fderiv ℝ (fun p ↦ gasIneqCon net p.1 p.2 i) (x, y) (-x, δ_y)) := by
    rw [neg_nonneg]; refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : gasIneqCon net x y i = 0
    · exact mul_nonpos_of_nonneg_of_nonpos (hνnn i) (hGdir i hi)
    · rw [(mul_eq_zero.1 (hcompG i)).resolve_right hi, zero_mul]
  have hCompObj_diff : DifferentiableAt ℝ compObj y := DifferentiableAt.fun_sum fun e _ ↦
    ((hcompSmooth e).differentiableAt one_ne_zero).comp y
      (gasStateCoordCLM net (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))).differentiableAt
  have hcomp_deriv1 : HasDerivAt (compObj ∘ γ) (fderiv ℝ compObj y v_y) 1 :=
    (by simpa [hγ1] using hCompObj_diff.hasFDerivAt : HasFDerivAt compObj _ (γ 1)).comp_hasDerivAt 1
      hγ_diff.hasDerivAt
  have hcomp_deriv2 : HasDerivAt (compObj ∘ γ) (∑ e : net.graph.edgeSet,
      deriv (net.compCost e) (gasAlpha net y e) * deriv (fun s ↦ gasAlpha net (γ s) e) 1) 1 :=
    HasDerivAt.fun_sum fun e _ ↦
      (by simpa [hγ1] using ((hcompSmooth e).differentiableAt one_ne_zero).hasDerivAt :
        HasDerivAt (net.compCost e) _ (gasAlpha net (γ 1) e)).comp 1 (hα_diff e).hasDerivAt
  have hcomp_nonneg : 0 ≤ fderiv ℝ compObj y v_y := by
    rw [hcomp_deriv1.unique hcomp_deriv2]; refine Finset.sum_nonneg fun e _ ↦ ?_
    by_cases he : e ∈ net.compressors
    · have ha1 := (((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.2.2.2.1 e).1
      have hd1 := deriv_nonneg_of_monotoneOn_Ici (hcompMono e he) ha1
        ((hcompSmooth e).differentiableAt one_ne_zero)
      have hd2 : 0 ≤ deriv (fun s ↦ gasAlpha net (γ s) e) 1 := by
        refine ge_of_tendsto (((hasDerivAt_iff_tendsto_slope.1 (hα_diff e).hasDerivAt).mono_left
          (nhdsWithin_mono 1 (s := Iio 1) fun _ (ht : _ < 1) ↦ ne_of_lt ht)).congr'
          (Eventually.of_forall (slope_def_field (fun s ↦ gasAlpha net (γ s) e) 1))) ?_
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
          with s hs (hs1 : s < 1)
        have hc := (((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.1 e he).1
        have hsc := gasAlphaScale_mem_Icc hπPos (hpiPos (pipeIn net e)) hs.1.le hs1.le
          ha1 (((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.2.2.2.1 e).2
        have hle : gasAlpha net (γ s) e ≤ gasAlpha net (γ 1) e := by
          rw [hγ1]; simpa [γ, gasShrinkageCurve, hc] using hsc.2.1
        exact div_nonneg_of_nonpos (by linarith) (sub_neg.2 hs1).le
      exact mul_nonneg hd1 hd2
    · have hev : (fun s ↦ gasAlpha net (γ s) e) =ᶠ[𝓝 (1 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [(by fun_prop : Continuous fun s : ℝ ↦
          π_c + s ^ 2 * (gasPiNode net y (pipeIn net e) - π_c)).continuousAt.eventually
          (Ioi_mem_nhds (by simpa using hpiPos (pipeIn net e)))] with s hs
        have hin := (((mem_gasSystemSet_iff net x _ _ _ _ _).1 hsys).2.2.2.1 e he).1
        simp only [γ, gasShrinkageCurve, gasAlpha_packGasState]; rw [← hin]; exact div_self hs.ne'
      rw [hev.deriv_eq.trans (deriv_const _ _), mul_zero]
  rw [isRevenueAdequate_iff, hrev]; linarith

end RepairedTheorem3

end Papers.arxiv_2605_21620
