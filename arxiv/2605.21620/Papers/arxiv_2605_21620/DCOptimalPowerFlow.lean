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
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality

/-!
# DC Optimal Power Flow Revenue Adequacy

Formalization of the DC optimal power flow (DC OPF) network model, feasible market and physical
system sets, global and lifted local star-shapedness, Karush–Kuhn–Tucker optimality without MFCQ
via polyhedral Abadie constraint qualification, and revenue adequacy from Section 3.1 of Misra,
Vuffray, Zlotnik, and Rudkevich (`arXiv:2605.21620`).

## Main declarations

1. **Network carrier and skew-symmetric line flows**: `DCPowerGrid`, `dcEdgeLo`, `dcEdgeHi`,
   `dcEdgeLo_lt_dcEdgeHi`, `dcEdgeLo_ne_dcEdgeHi`, `sym2_dcEdgeLo_dcEdgeHi`,
   `adj_dcEdgeLo_dcEdgeHi`, `dcEdgeFlow`, `dcEdgeFlow_skew`, `dcEdgeFlow_smul`,
   `sum_neighborFinset_dcEdgeFlow`.
2. **DC OPF feasible sets and transport market bridge**: `dcMarketSet`, `dcOhmsLaw_iff_all_adj`,
   `dcSystemSet`, `smul_mem_dcSystemSet`, `dcProjectedSet`, `dcObjective`, `IsDCOptimal`,
   `DCPowerGrid.toTransportMarket`, `IsDCOptimal.toTransportMarket_isLocalOptimal`.
3. **Star-shapedness and revenue adequacy**: `dcSystemSet_isGloballyStarShaped`,
   `dcSystemSet_isLiftedLocallyStarShaped`,
   `dcTransportMarket_isRevenueAdequate_of_isLocalOptimal`, `dcOptimal_isRevenueAdequate`.
4. **Two-bus congested witness**: `twoBusGrid`, `twoBusDCOptimal_witness`.

## Source correspondence

Anchored to `main.tex` (`\label{sec:dcopf}`):
- `\eqref{eq:dcopf_feasible_set}`–`\eqref{eq:dcopf_gen_lims}` (`dcMarketSet`),
  `\eqref{eq:dcopf_nodal_conservation}`–`\eqref{eq:dcopf_branch_flow_limit}` (`dcSystemSet`,
  `dcOhmsLaw_iff_all_adj`, `dcProjectedSet`),
  `\eqref{eq:dcopf}` (`dcObjective`, `IsDCOptimal`, `DCPowerGrid.toTransportMarket`).
- `\label{thm:dcopf_star}` (`dcSystemSet_isGloballyStarShaped`,
  `dcSystemSet_isLiftedLocallyStarShaped`, `dcOptimal_isRevenueAdequate`).
- Concrete two-bus witness (`twoBusGrid`, `twoBusDCOptimal_witness`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2605_21620

/-! ### 1. DC Power Grid Carrier and Skew-Symmetric Line Flows -/

section NetworkCarrier

/-- DC optimal power flow network on `N` buses with undirected transmission graph, line
reactances, thermal branch limits, nodal generation capacities, fixed nodal demands, and linear
generation costs. -/
@[ext]
structure DCPowerGrid (N : ℕ) where
  /-- Underlying undirected transmission network graph on `N` buses. -/
  graph : SimpleGraph (Fin N)
  /-- Decidability of adjacency in the transmission network graph. -/
  [adjDecidable : DecidableRel graph.Adj]
  /-- Line reactance parameters `Z_{ij}` indexed by unordered bus pairs. -/
  reactance : Sym2 (Fin N) → ℝ
  /-- Thermal branch flow magnitude limits `\overline{p}_{ij}`. -/
  lineLimit : Sym2 (Fin N) → ℝ
  /-- Maximum active power generation bounds `\overline{p}^g_i` at each bus. -/
  genMax : Fin N → ℝ
  /-- Fixed active power demand `d_i` at each bus. -/
  demand : Fin N → ℝ
  /-- Linear generation marginal cost `c_i` at each bus. -/
  genCost : Fin N → ℝ

/-- Scoped decidability instance for adjacency in a `DCPowerGrid`. -/
scoped instance instDecidableRelDCPowerGridAdj {N : ℕ} (grid : DCPowerGrid N) :
    DecidableRel grid.graph.Adj :=
  grid.adjDecidable

/-- Canonical lower-indexed endpoint `min i j` of an undirected graph edge `e`. -/
def dcEdgeLo {N : ℕ} (G : SimpleGraph (Fin N)) (e : G.edgeSet) : Fin N :=
  Sym2.lift ⟨min, fun _ _ ↦ min_comm _ _⟩ e.1

/-- Canonical higher-indexed endpoint `max i j` of an undirected graph edge `e`. -/
def dcEdgeHi {N : ℕ} (G : SimpleGraph (Fin N)) (e : G.edgeSet) : Fin N :=
  Sym2.lift ⟨max, fun _ _ ↦ max_comm _ _⟩ e.1

/-- Definitional unfolding of `dcEdgeLo`. -/
theorem dcEdgeLo_def {N : ℕ} (G : SimpleGraph (Fin N)) (e : G.edgeSet) :
    dcEdgeLo G e = Sym2.lift ⟨min, fun _ _ ↦ min_comm _ _⟩ e.1 := rfl

/-- Definitional unfolding of `dcEdgeHi`. -/
theorem dcEdgeHi_def {N : ℕ} (G : SimpleGraph (Fin N)) (e : G.edgeSet) :
    dcEdgeHi G e = Sym2.lift ⟨max, fun _ _ ↦ max_comm _ _⟩ e.1 := rfl

/-- On any simple graph edge `e`, `dcEdgeLo G e < dcEdgeHi G e`. -/
theorem dcEdgeLo_lt_dcEdgeHi {N : ℕ} (G : SimpleGraph (Fin N)) (e : G.edgeSet) :
    dcEdgeLo G e < dcEdgeHi G e := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b => exact min_lt_max.2 (G.ne_of_adj (G.mem_edgeSet.1 hz))

/-- On any simple graph edge `e`, `dcEdgeLo G e ≠ dcEdgeHi G e`. -/
theorem dcEdgeLo_ne_dcEdgeHi {N : ℕ} (G : SimpleGraph (Fin N)) (e : G.edgeSet) :
    dcEdgeLo G e ≠ dcEdgeHi G e :=
  (dcEdgeLo_lt_dcEdgeHi G e).ne

/-- Recovering the unordered edge `e.1 : Sym2 (Fin N)` from `dcEdgeLo G e` and `dcEdgeHi G e`. -/
theorem sym2_dcEdgeLo_dcEdgeHi {N : ℕ} (G : SimpleGraph (Fin N)) (e : G.edgeSet) :
    s(dcEdgeLo G e, dcEdgeHi G e) = e.1 := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b =>
    change s(min a b, max a b) = s(a, b)
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hba, max_eq_left hba, Sym2.eq_swap]

/-- The canonical endpoints `dcEdgeLo G e` and `dcEdgeHi G e` are adjacent in `G`. -/
theorem adj_dcEdgeLo_dcEdgeHi {N : ℕ} (G : SimpleGraph (Fin N)) (e : G.edgeSet) :
    G.Adj (dcEdgeLo G e) (dcEdgeHi G e) := by
  rw [← G.mem_edgeSet, sym2_dcEdgeLo_dcEdgeHi]
  exact e.2

/-- Oriented skew-symmetric line flow `p_{ij}^l` induced by edge values `f : G.edgeSet → ℝ`,
oriented positively from `dcEdgeLo` to `dcEdgeHi` and vanishing off edges. -/
noncomputable def dcEdgeFlow {N : ℕ} (G : SimpleGraph (Fin N)) (f : G.edgeSet → ℝ)
    (i j : Fin N) : ℝ :=
  @dite ℝ (G.Adj i j) (Classical.propDecidable _)
    (fun h ↦ if i < j then f ⟨s(i, j), G.mem_edgeSet.2 h⟩ else -f ⟨s(i, j), G.mem_edgeSet.2 h⟩)
    (fun _ ↦ 0)

/-- Definitional unfolding of `dcEdgeFlow`. -/
theorem dcEdgeFlow_def {N : ℕ} (G : SimpleGraph (Fin N)) (f : G.edgeSet → ℝ) (i j : Fin N) :
    dcEdgeFlow G f i j =
      @dite ℝ (G.Adj i j) (Classical.propDecidable _)
        (fun h ↦ if i < j then f ⟨s(i, j), G.mem_edgeSet.2 h⟩
          else -f ⟨s(i, j), G.mem_edgeSet.2 h⟩)
        (fun _ ↦ 0) := rfl

@[simp]
theorem dcEdgeFlow_pos {N : ℕ} {G : SimpleGraph (Fin N)} (f : G.edgeSet → ℝ) {i j : Fin N}
    (hadj : G.Adj i j) (hlt : i < j) :
    dcEdgeFlow G f i j = f ⟨s(i, j), G.mem_edgeSet.2 hadj⟩ := by
  dsimp only [dcEdgeFlow]
  rw [dite_eq_left hadj, ite_eq_left hlt]

@[simp]
theorem dcEdgeFlow_neg {N : ℕ} {G : SimpleGraph (Fin N)} (f : G.edgeSet → ℝ) {i j : Fin N}
    (hadj : G.Adj i j) (hnlt : ¬ i < j) :
    dcEdgeFlow G f i j = -f ⟨s(i, j), G.mem_edgeSet.2 hadj⟩ := by
  dsimp only [dcEdgeFlow]
  rw [dite_eq_left hadj, ite_eq_right hnlt]

@[simp]
theorem dcEdgeFlow_of_not_adj {N : ℕ} {G : SimpleGraph (Fin N)} (f : G.edgeSet → ℝ) {i j : Fin N}
    (hnadj : ¬ G.Adj i j) :
    dcEdgeFlow G f i j = 0 := by
  dsimp only [dcEdgeFlow]
  exact dite_eq_right hnadj

/-- Zero edge flow induces zero oriented flow everywhere. -/
@[simp]
theorem dcEdgeFlow_zero {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) :
    dcEdgeFlow G 0 i j = 0 := by
  classical
  simp [dcEdgeFlow]

/-- Skew-symmetry `p_{ji}^l = -p_{ij}^l` of oriented line flows. -/
theorem dcEdgeFlow_skew {N : ℕ} (G : SimpleGraph (Fin N)) (f : G.edgeSet → ℝ) (i j : Fin N) :
    dcEdgeFlow G f j i = -dcEdgeFlow G f i j := by
  by_cases hij : G.Adj i j
  · rcases lt_or_gt_of_ne (G.ne_of_adj hij) with hlt | hgt
    · rw [dcEdgeFlow_pos f hij hlt, dcEdgeFlow_neg f hij.symm (not_lt.2 hlt.le)]
      exact congrArg (fun e ↦ -f e) (Subtype.ext Sym2.eq_swap)
    · rw [dcEdgeFlow_neg f hij (not_lt.2 hgt.le), dcEdgeFlow_pos f hij.symm hgt, neg_neg]
      exact congrArg f (Subtype.ext Sym2.eq_swap)
  · rw [dcEdgeFlow_of_not_adj f hij, dcEdgeFlow_of_not_adj f (fun h ↦ hij h.symm), neg_zero]

/-- Scalar homogeneity `dcEdgeFlow G (c • f) i j = c * dcEdgeFlow G f i j`. -/
theorem dcEdgeFlow_smul {N : ℕ} (G : SimpleGraph (Fin N)) (c : ℝ) (f : G.edgeSet → ℝ)
    (i j : Fin N) :
    dcEdgeFlow G (c • f) i j = c * dcEdgeFlow G f i j := by
  classical
  simp only [dcEdgeFlow]
  split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]

/-- Additivity of `dcEdgeFlow` in the edge flow vector. -/
theorem dcEdgeFlow_add {N : ℕ} (G : SimpleGraph (Fin N)) (f g : G.edgeSet → ℝ) (i j : Fin N) :
    dcEdgeFlow G (f + g) i j = dcEdgeFlow G f i j + dcEdgeFlow G g i j := by
  classical
  simp only [dcEdgeFlow]
  split_ifs <;> (try simp only [Pi.add_apply]) <;> ring

/-- Evaluating `dcEdgeFlow G f` along the canonical orientation `(dcEdgeLo G e, dcEdgeHi G e)`
recovers `f e`. -/
@[simp]
theorem dcEdgeFlow_dcEdgeLo_dcEdgeHi {N : ℕ} (G : SimpleGraph (Fin N)) (f : G.edgeSet → ℝ)
    (e : G.edgeSet) :
    dcEdgeFlow G f (dcEdgeLo G e) (dcEdgeHi G e) = f e := by
  rw [dcEdgeFlow_pos f (adj_dcEdgeLo_dcEdgeHi G e) (dcEdgeLo_lt_dcEdgeHi G e)]
  exact congrArg f (Subtype.ext (sym2_dcEdgeLo_dcEdgeHi G e))

/-- Global network power conservation: the sum of outgoing line flows over all buses vanishes. -/
theorem sum_neighborFinset_dcEdgeFlow {N : ℕ} (G : SimpleGraph (Fin N))
    [∀ i, Fintype (G.neighborSet i)] (f : G.edgeSet → ℝ) :
    ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, dcEdgeFlow G f i j = 0 := by
  have hrow : ∀ i : Fin N,
      ∑ j ∈ G.neighborFinset i, dcEdgeFlow G f i j = ∑ j : Fin N, dcEdgeFlow G f i j := by
    intro i
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnadj : ¬ G.Adj i j := by simpa [G.mem_neighborFinset] using hj
    exact dcEdgeFlow_of_not_adj f hnadj
  simp_rw [hrow]
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, dcEdgeFlow G f i j =
        - ∑ i : Fin N, ∑ j : Fin N, dcEdgeFlow G f i j := by
    nth_rw 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ dcEdgeFlow_skew G f j i
  linarith

end NetworkCarrier

/-! ### 2. DC OPF Feasible Sets, Objective, and Transport Market Bridge -/

section FeasibleSetsAndBridge

/-- Market feasible set `M_DCP` of generator dispatches and net nodal power injections
`(pGen, p)` satisfying `p i = pGen i - demand i` and `0 ≤ pGen i ≤ genMax i`. -/
def dcMarketSet {N : ℕ} (grid : DCPowerGrid N) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {x | ∀ i, x.2 i = x.1 i - grid.demand i ∧ 0 ≤ x.1 i ∧ x.1 i ≤ grid.genMax i}

/-- Definitional unfolding of `dcMarketSet`. -/
theorem dcMarketSet_def {N : ℕ} (grid : DCPowerGrid N) :
    dcMarketSet grid =
      {x | ∀ i, x.2 i = x.1 i - grid.demand i ∧ 0 ≤ x.1 i ∧ x.1 i ≤ grid.genMax i} := rfl

/-- Membership characterization for `dcMarketSet`. -/
@[simp, grind =]
theorem mem_dcMarketSet_iff {N : ℕ} (grid : DCPowerGrid N) (pGen p : Fin N → ℝ) :
    (pGen, p) ∈ dcMarketSet grid ↔
      ∀ i, p i = pGen i - grid.demand i ∧ 0 ≤ pGen i ∧ pGen i ≤ grid.genMax i := Iff.rfl

/-- Equivalence between canonical-edge Ohm's law and all-ordered-adjacent-pairs Ohm's law for
skew-symmetric line flows. -/
theorem dcOhmsLaw_iff_all_adj {N : ℕ} (G : SimpleGraph (Fin N))
    (reactance : Sym2 (Fin N) → ℝ) (theta : Fin N → ℝ) (pLine : G.edgeSet → ℝ) :
    (∀ e : G.edgeSet,
      theta (dcEdgeLo G e) - theta (dcEdgeHi G e) =
        reactance e.1 * dcEdgeFlow G pLine (dcEdgeLo G e) (dcEdgeHi G e)) ↔
    (∀ i j, G.Adj i j →
      theta i - theta j = reactance s(i, j) * dcEdgeFlow G pLine i j) := by
  constructor
  · intro h i j hij
    let e : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.2 hij⟩
    have he := h e
    rcases lt_or_gt_of_ne (G.ne_of_adj hij) with hlt | hgt
    · have hlo : dcEdgeLo G e = i := min_eq_left hlt.le
      have hhi : dcEdgeHi G e = j := max_eq_right hlt.le
      simpa [e, hlo, hhi] using he
    · have hlo : dcEdgeLo G e = j := min_eq_right hgt.le
      have hhi : dcEdgeHi G e = i := max_eq_left hgt.le
      rw [hlo, hhi, dcEdgeFlow_skew G pLine i j] at he
      have he' : theta j - theta i = -(reactance s(i, j) * dcEdgeFlow G pLine i j) := by
        simpa [e, mul_neg] using he
      linarith
  · intro h e
    simpa [sym2_dcEdgeLo_dcEdgeHi G e] using
      h (dcEdgeLo G e) (dcEdgeHi G e) (adj_dcEdgeLo_dcEdgeHi G e)

/-- Physical system feasible set `S_DCP` of net injections, voltage phase angles, and line flows
`(p, theta, pLine)` satisfying nodal power balance, DC Ohm's law, and thermal branch limits. -/
noncomputable def dcSystemSet {N : ℕ} (grid : DCPowerGrid N) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (grid.graph.edgeSet → ℝ)) :=
  {s |
    (∀ i, ∑ j ∈ grid.graph.neighborFinset i, dcEdgeFlow grid.graph s.2.2 i j = s.1 i) ∧
    (∀ e : grid.graph.edgeSet,
      s.2.1 (dcEdgeLo grid.graph e) - s.2.1 (dcEdgeHi grid.graph e) =
        grid.reactance e.1 *
          dcEdgeFlow grid.graph s.2.2 (dcEdgeLo grid.graph e) (dcEdgeHi grid.graph e)) ∧
    (∀ e : grid.graph.edgeSet,
      -grid.lineLimit e.1 ≤ s.2.2 e ∧ s.2.2 e ≤ grid.lineLimit e.1)}

/-- Definitional unfolding of `dcSystemSet`. -/
theorem dcSystemSet_def {N : ℕ} (grid : DCPowerGrid N) :
    dcSystemSet grid =
      {s |
        (∀ i, ∑ j ∈ grid.graph.neighborFinset i, dcEdgeFlow grid.graph s.2.2 i j = s.1 i) ∧
        (∀ e : grid.graph.edgeSet,
          s.2.1 (dcEdgeLo grid.graph e) - s.2.1 (dcEdgeHi grid.graph e) =
            grid.reactance e.1 *
              dcEdgeFlow grid.graph s.2.2 (dcEdgeLo grid.graph e) (dcEdgeHi grid.graph e)) ∧
        (∀ e : grid.graph.edgeSet,
          -grid.lineLimit e.1 ≤ s.2.2 e ∧ s.2.2 e ≤ grid.lineLimit e.1)} := rfl

/-- Membership characterization for `dcSystemSet`. -/
@[simp, grind =]
theorem mem_dcSystemSet_iff {N : ℕ} (grid : DCPowerGrid N)
    (p theta : Fin N → ℝ) (pLine : grid.graph.edgeSet → ℝ) :
    (p, theta, pLine) ∈ dcSystemSet grid ↔
      (∀ i, ∑ j ∈ grid.graph.neighborFinset i, dcEdgeFlow grid.graph pLine i j = p i) ∧
      (∀ e : grid.graph.edgeSet,
        theta (dcEdgeLo grid.graph e) - theta (dcEdgeHi grid.graph e) =
          grid.reactance e.1 *
            dcEdgeFlow grid.graph pLine (dcEdgeLo grid.graph e) (dcEdgeHi grid.graph e)) ∧
      (∀ e : grid.graph.edgeSet,
        -grid.lineLimit e.1 ≤ pLine e ∧ pLine e ≤ grid.lineLimit e.1) := Iff.rfl

/-- Ray-contraction invariance of `dcSystemSet`: scaling any feasible `(p, theta, pLine)` by
`s ∈ [0, 1]` yields a feasible point `(s • p, s • theta, s • pLine)`. -/
theorem smul_mem_dcSystemSet {N : ℕ} (grid : DCPowerGrid N)
    {p theta : Fin N → ℝ} {pLine : grid.graph.edgeSet → ℝ}
    (hmem : (p, theta, pLine) ∈ dcSystemSet grid) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s • p, s • theta, s • pLine) ∈ dcSystemSet grid := by
  rcases hmem with ⟨hbal, hohm, hlim⟩
  rw [mem_dcSystemSet_iff]
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · simp_rw [dcEdgeFlow_smul, ← Finset.mul_sum, hbal i]; rfl
  · have hlo : (s • theta) (dcEdgeLo grid.graph e) = s * theta (dcEdgeLo grid.graph e) := rfl
    have hhi : (s • theta) (dcEdgeHi grid.graph e) = s * theta (dcEdgeHi grid.graph e) := rfl
    rw [hlo, hhi, dcEdgeFlow_smul, ← mul_sub, hohm e]; ring
  · obtain ⟨hlow, hhigh⟩ := hlim e
    have hL : 0 ≤ grid.lineLimit e.1 := by linarith
    have hval : (s • pLine) e = s * pLine e := rfl
    rw [hval]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Projection `S_{DCP, x}` of `dcSystemSet` onto net nodal power injections `p : Fin N → ℝ`. -/
noncomputable def dcProjectedSet {N : ℕ} (grid : DCPowerGrid N) : Set (Fin N → ℝ) :=
  Prod.fst '' dcSystemSet grid

/-- Definitional unfolding of `dcProjectedSet`. -/
theorem dcProjectedSet_def {N : ℕ} (grid : DCPowerGrid N) :
    dcProjectedSet grid = Prod.fst '' dcSystemSet grid := rfl

/-- Membership characterization for `dcProjectedSet`. -/
@[simp, grind =]
theorem mem_dcProjectedSet_iff {N : ℕ} (grid : DCPowerGrid N) (p : Fin N → ℝ) :
    p ∈ dcProjectedSet grid ↔ ∃ theta pLine, (p, theta, pLine) ∈ dcSystemSet grid := by
  simp [dcProjectedSet]

/-- Linear generation cost objective `∑ i, grid.genCost i * pGen i` of the DC OPF problem. -/
def dcObjective {N : ℕ} (grid : DCPowerGrid N) (pGen : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, grid.genCost i * pGen i

/-- Definitional unfolding of `dcObjective`. -/
theorem dcObjective_def {N : ℕ} (grid : DCPowerGrid N) (pGen : Fin N → ℝ) :
    dcObjective grid pGen = ∑ i : Fin N, grid.genCost i * pGen i := rfl

/-- Global primal optimality predicate for a DC OPF tuple `(pGen, p, theta, pLine)`. -/
noncomputable def IsDCOptimal {N : ℕ} (grid : DCPowerGrid N)
    (pGen p theta : Fin N → ℝ) (pLine : grid.graph.edgeSet → ℝ) : Prop :=
  (pGen, p) ∈ dcMarketSet grid ∧
  (p, theta, pLine) ∈ dcSystemSet grid ∧
  ∀ pGen' p' theta' pLine',
    (pGen', p') ∈ dcMarketSet grid →
    (p', theta', pLine') ∈ dcSystemSet grid →
    dcObjective grid pGen ≤ dcObjective grid pGen'

/-- Definitional unfolding of `IsDCOptimal`. -/
theorem isDCOptimal_def {N : ℕ} (grid : DCPowerGrid N)
    (pGen p theta : Fin N → ℝ) (pLine : grid.graph.edgeSet → ℝ) :
    IsDCOptimal grid pGen p theta pLine =
      ((pGen, p) ∈ dcMarketSet grid ∧
      (p, theta, pLine) ∈ dcSystemSet grid ∧
      ∀ pGen' p' theta' pLine',
        (pGen', p') ∈ dcMarketSet grid →
        (p', theta', pLine') ∈ dcSystemSet grid →
        dcObjective grid pGen ≤ dcObjective grid pGen') := rfl

/-- Equivalence characterization of `IsDCOptimal`. -/
@[simp, grind =]
theorem isDCOptimal_iff {N : ℕ} (grid : DCPowerGrid N)
    (pGen p theta : Fin N → ℝ) (pLine : grid.graph.edgeSet → ℝ) :
    IsDCOptimal grid pGen p theta pLine ↔
      (pGen, p) ∈ dcMarketSet grid ∧
      (p, theta, pLine) ∈ dcSystemSet grid ∧
      ∀ pGen' p' theta' pLine',
        (pGen', p') ∈ dcMarketSet grid →
        (p', theta', pLine') ∈ dcSystemSet grid →
        dcObjective grid pGen ≤ dcObjective grid pGen' := Iff.rfl

/-- Number of undirected transmission lines in `grid`. -/
def DCPowerGrid.edgeCount {N : ℕ} (grid : DCPowerGrid N) : ℕ :=
  Fintype.card grid.graph.edgeSet

/-- Canonical enumeration of undirected transmission lines of `grid` by `Fin grid.edgeCount`. -/
noncomputable def DCPowerGrid.edgeEquiv {N : ℕ} (grid : DCPowerGrid N) :
    grid.graph.edgeSet ≃ Fin grid.edgeCount :=
  Fintype.equivFin grid.graph.edgeSet

/-- Packing `(theta, pLine)` into a Euclidean state vector `y : EuclideanSpace ℝ (Fin (N + E))`. -/
noncomputable def DCPowerGrid.packState {N : ℕ} (grid : DCPowerGrid N)
    (theta : Fin N → ℝ) (pLine : grid.graph.edgeSet → ℝ) :
    EuclideanSpace ℝ (Fin (N + grid.edgeCount)) :=
  WithLp.toLp 2
    (Sum.elim theta (fun k ↦ pLine (grid.edgeEquiv.symm k)) ∘ finSumFinEquiv.symm)

/-- Unpacking nodal phase angles `theta : Fin N → ℝ` from `y`. -/
def DCPowerGrid.unpackTheta {N : ℕ} (grid : DCPowerGrid N)
    (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount))) : Fin N → ℝ :=
  fun i ↦ y (finSumFinEquiv (Sum.inl i))

/-- Unpacking edge flows `pLine : grid.graph.edgeSet → ℝ` from `y`. -/
noncomputable def DCPowerGrid.unpackLineFlow {N : ℕ} (grid : DCPowerGrid N)
    (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount))) : grid.graph.edgeSet → ℝ :=
  fun e ↦ y (finSumFinEquiv (Sum.inr (grid.edgeEquiv e)))

@[simp]
theorem DCPowerGrid.unpackTheta_packState {N : ℕ} (grid : DCPowerGrid N)
    (theta : Fin N → ℝ) (pLine : grid.graph.edgeSet → ℝ) :
    grid.unpackTheta (grid.packState theta pLine) = theta := by
  ext i; simp [DCPowerGrid.unpackTheta, DCPowerGrid.packState]

@[simp]
theorem DCPowerGrid.unpackLineFlow_packState {N : ℕ} (grid : DCPowerGrid N)
    (theta : Fin N → ℝ) (pLine : grid.graph.edgeSet → ℝ) :
    grid.unpackLineFlow (grid.packState theta pLine) = pLine := by
  ext e; simp [DCPowerGrid.unpackLineFlow, DCPowerGrid.packState]

@[simp]
theorem DCPowerGrid.packState_unpack {N : ℕ} (grid : DCPowerGrid N)
    (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :
    grid.packState (grid.unpackTheta y) (grid.unpackLineFlow y) = y := by
  ext m
  dsimp only [DCPowerGrid.packState, DCPowerGrid.unpackTheta, DCPowerGrid.unpackLineFlow,
    Function.comp_apply]
  rcases hm : finSumFinEquiv.symm m with i | k
  · rw [Sum.elim_inl, (Equiv.symm_apply_eq finSumFinEquiv).1 hm]; rfl
  · rw [Sum.elim_inr, Equiv.apply_symm_apply, ← (Equiv.symm_apply_eq finSumFinEquiv).1 hm]

theorem DCPowerGrid.packState_smul {N : ℕ} (grid : DCPowerGrid N)
    (s : ℝ) (theta : Fin N → ℝ) (pLine : grid.graph.edgeSet → ℝ) :
    grid.packState (s • theta) (s • pLine) = s • grid.packState theta pLine := by
  ext m
  dsimp only [DCPowerGrid.packState]
  rcases hm : finSumFinEquiv.symm m with i | k <;>
    · rw [(Equiv.symm_apply_eq finSumFinEquiv).1 hm]; simp

/-- Canonical embedding of a `DCPowerGrid N` into `TransportMarket` with `q = pGen`, `x = p`,
`y = (theta, pLine)`, equality constraints for nodal power balance and Ohm's law, and inequality
constraints for upper and lower thermal branch flow limits. -/
noncomputable def DCPowerGrid.toTransportMarket {N : ℕ} (grid : DCPowerGrid N) :
    TransportMarket N (N + grid.edgeCount) (N + grid.edgeCount)
      (grid.edgeCount + grid.edgeCount) where
  cost q := ∑ i : Fin N, grid.genCost i * q i
  demand := WithLp.toLp 2 grid.demand
  qMin := 0
  qMax := WithLp.toLp 2 grid.genMax
  eqCon x y :=
    Sum.elim
      (fun i ↦
        (∑ j ∈ grid.graph.neighborFinset i,
          dcEdgeFlow grid.graph (grid.unpackLineFlow y) i j) - x i)
      (fun k ↦
        let e := grid.edgeEquiv.symm k;
        grid.unpackTheta y (dcEdgeLo grid.graph e) -
          grid.unpackTheta y (dcEdgeHi grid.graph e) -
          grid.reactance e.1 * grid.unpackLineFlow y e) ∘
    finSumFinEquiv.symm
  ineqCon _ y :=
    Sum.elim
      (fun k ↦
        let e := grid.edgeEquiv.symm k;
        grid.unpackLineFlow y e - grid.lineLimit e.1)
      (fun k ↦
        let e := grid.edgeEquiv.symm k;
        -grid.lineLimit e.1 - grid.unpackLineFlow y e) ∘
    finSumFinEquiv.symm

/-- Equivalence between `marketFeasibleSet` of `grid.toTransportMarket` and `dcMarketSet grid`. -/
theorem mem_marketFeasibleSet_toTransportMarket_iff {N : ℕ} (grid : DCPowerGrid N)
    (q x : EuclideanSpace ℝ (Fin N)) :
    (q, x) ∈ marketFeasibleSet grid.toTransportMarket.demand
        grid.toTransportMarket.qMin grid.toTransportMarket.qMax ↔
      ((fun i ↦ q i), (fun i ↦ x i)) ∈ dcMarketSet grid := by
  simp only [mem_marketFeasibleSet_iff, mem_dcMarketSet_iff]
  change (x = q - WithLp.toLp 2 grid.demand ∧
      ∀ k, (0 : EuclideanSpace ℝ (Fin N)) k ≤ q k ∧ q k ≤ WithLp.toLp 2 grid.genMax k) ↔
    ∀ i, x i = q i - grid.demand i ∧ 0 ≤ q i ∧ q i ≤ grid.genMax i
  have hsub : x = q - WithLp.toLp 2 grid.demand ↔ ∀ i, x i = q i - grid.demand i := by
    rw [PiLp.ext_iff]; rfl
  rw [hsub]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, (h2 i).1, (h2 i).2⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ ⟨(h i).2.1, (h i).2.2⟩⟩⟩

/-- Equivalence between `systemFeasibleSet` of `grid.toTransportMarket` and `dcSystemSet grid`. -/
theorem DCPowerGrid.mem_systemFeasibleSet_toTransportMarket_iff {N : ℕ} (grid : DCPowerGrid N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :
    (x, y) ∈ systemFeasibleSet grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon ↔
      ((fun i ↦ x i), grid.unpackTheta y, grid.unpackLineFlow y) ∈ dcSystemSet grid := by
  simp only [mem_systemFeasibleSet_iff, mem_dcSystemSet_iff]
  have heq :
      (∀ j, grid.toTransportMarket.eqCon x y j = 0) ↔
        (∀ i, ∑ j ∈ grid.graph.neighborFinset i,
          dcEdgeFlow grid.graph (grid.unpackLineFlow y) i j = x i) ∧
        (∀ e : grid.graph.edgeSet,
          grid.unpackTheta y (dcEdgeLo grid.graph e) -
            grid.unpackTheta y (dcEdgeHi grid.graph e) =
            grid.reactance e.1 *
              dcEdgeFlow grid.graph (grid.unpackLineFlow y)
                (dcEdgeLo grid.graph e) (dcEdgeHi grid.graph e)) := by
    dsimp only [DCPowerGrid.toTransportMarket, Function.comp_apply]
    rw [finSumFinEquiv.symm.forall_congr_left, Sum.forall]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    refine and_congr (forall_congr' fun i ↦ sub_eq_zero) ?_
    rw [grid.edgeEquiv.symm.forall_congr_left]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply]
    refine forall_congr' fun e ↦ ?_
    rw [dcEdgeFlow_dcEdgeLo_dcEdgeHi, sub_eq_zero]
  have hineq :
      (∀ i, grid.toTransportMarket.ineqCon x y i ≤ 0) ↔
        (∀ e : grid.graph.edgeSet,
          -grid.lineLimit e.1 ≤ grid.unpackLineFlow y e ∧
            grid.unpackLineFlow y e ≤ grid.lineLimit e.1) := by
    dsimp only [DCPowerGrid.toTransportMarket, Function.comp_apply]
    rw [finSumFinEquiv.symm.forall_congr_left, Sum.forall]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [grid.edgeEquiv.symm.forall_congr_left, grid.edgeEquiv.symm.forall_congr_left]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, ← forall_and]
    refine forall_congr' fun e ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq, hineq, and_assoc]

/-- The projected feasible set of `grid.toTransportMarket` coincides with `dcProjectedSet grid`. -/
theorem DCPowerGrid.projectedFeasibleSet_toTransportMarket_eq {N : ℕ} (grid : DCPowerGrid N) :
    projectedFeasibleSet grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon =
      {x : EuclideanSpace ℝ (Fin N) | (fun i ↦ x i) ∈ dcProjectedSet grid} := by
  ext x
  simp only [mem_projectedFeasibleSet_iff, Set.mem_ofPred_eq, mem_dcProjectedSet_iff,
    DCPowerGrid.mem_systemFeasibleSet_toTransportMarket_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨grid.unpackTheta y, grid.unpackLineFlow y, hy⟩,
    fun ⟨theta, pLine, hmem⟩ ↦ ⟨grid.packState theta pLine, by simpa using hmem⟩⟩

/-- Equivalence between primal feasibility in `grid.toTransportMarket` and membership in
`dcMarketSet grid` and `dcSystemSet grid`. -/
theorem isPrimalFeasible_toTransportMarket_iff {N : ℕ} (grid : DCPowerGrid N)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :
    grid.toTransportMarket.IsPrimalFeasible q x y ↔
      ((fun i ↦ q i), (fun i ↦ x i)) ∈ dcMarketSet grid ∧
      ((fun i ↦ x i), grid.unpackTheta y, grid.unpackLineFlow y) ∈ dcSystemSet grid := by
  rw [TransportMarket.isPrimalFeasible_iff, mem_marketFeasibleSet_toTransportMarket_iff,
    DCPowerGrid.mem_systemFeasibleSet_toTransportMarket_iff]

/-- Every globally optimal DC OPF solution `(pGen, p, theta, pLine)` induces a local optimum of
`grid.toTransportMarket`. -/
theorem IsDCOptimal.toTransportMarket_isLocalOptimal {N : ℕ} {grid : DCPowerGrid N}
    {pGen p theta : Fin N → ℝ} {pLine : grid.graph.edgeSet → ℝ}
    (hopt : IsDCOptimal grid pGen p theta pLine) :
    grid.toTransportMarket.IsLocalOptimal
      (WithLp.toLp 2 pGen) (WithLp.toLp 2 p) (grid.packState theta pLine) := by
  have hfeas : grid.toTransportMarket.IsPrimalFeasible
      (WithLp.toLp 2 pGen) (WithLp.toLp 2 p) (grid.packState theta pLine) := by
    rw [isPrimalFeasible_toTransportMarket_iff]
    refine ⟨hopt.1, ?_⟩
    simpa using hopt.2.1
  refine ⟨hfeas, IsMinOn.isLocalMinOn fun ⟨q', x', y'⟩ hp' ↦ ?_⟩
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    ← grid.toTransportMarket.isPrimalFeasible_iff_nonlinearProgram,
    isPrimalFeasible_toTransportMarket_iff] at hp'
  exact hopt.2.2 (fun i ↦ q' i) (fun i ↦ x' i) (grid.unpackTheta y')
    (grid.unpackLineFlow y') hp'.1 hp'.2

end FeasibleSetsAndBridge

/-! ### 3. Star-Shapedness and Revenue Adequacy of DC OPF -/

section DCOPFRevenueAdequacy

/-- Global star-shapedness of `dcProjectedSet` and of `grid.toTransportMarket` with respect to
the origin `0`. -/
theorem dcSystemSet_isGloballyStarShaped {N : ℕ} (grid : DCPowerGrid N) :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin N))
      {p | (fun i ↦ p i) ∈ dcProjectedSet grid} ∧
    IsGloballyStarShaped grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon := by
  have hstar :
      StarConvex ℝ (0 : EuclideanSpace ℝ (Fin N))
        {p | (fun i ↦ p i) ∈ dcProjectedSet grid} := by
    rw [starConvex_zero_iff]
    intro p hp s hs0 hs1
    rw [Set.mem_ofPred_eq, mem_dcProjectedSet_iff] at hp ⊢
    rcases hp with ⟨theta, pLine, hmem⟩
    exact ⟨s • theta, s • pLine, smul_mem_dcSystemSet grid hmem hs0 hs1⟩
  refine ⟨hstar, (isGloballyStarShaped_iff _ _).2 fun p hp s hs0 hs1 ↦ ?_⟩
  rw [DCPowerGrid.projectedFeasibleSet_toTransportMarket_eq] at hp ⊢
  exact starConvex_zero_iff.1 hstar hp hs0 hs1

/-- Every system-feasible tuple `(p, theta, pLine) ∈ dcSystemSet grid` satisfies lifted local
star-shapedness on `grid.toTransportMarket` along the linear curve
`s ↦ (s • theta, s • pLine)`. -/
theorem dcSystemSet_isLiftedLocallyStarShaped {N : ℕ} (grid : DCPowerGrid N)
    {p theta : Fin N → ℝ} {pLine : grid.graph.edgeSet → ℝ}
    (hmem : (p, theta, pLine) ∈ dcSystemSet grid) :
    IsLiftedLocallyStarShaped grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon
      (WithLp.toLp 2 p) (grid.packState theta pLine) := by
  have hfeas :
      (WithLp.toLp 2 p, grid.packState theta pLine) ∈
        systemFeasibleSet grid.toTransportMarket.eqCon grid.toTransportMarket.ineqCon := by
    rw [DCPowerGrid.mem_systemFeasibleSet_toTransportMarket_iff]
    simpa using hmem
  let γ : ℝ → EuclideanSpace ℝ (Fin (N + grid.edgeCount)) :=
    fun s ↦ grid.packState (s • theta) (s • pLine)
  refine ⟨hfeas, 1 / 2, γ, by norm_num, by norm_num, by simp [γ], fun s hs0 hs1 ↦ ?_, ?_⟩
  · rw [DCPowerGrid.mem_systemFeasibleSet_toTransportMarket_iff]
    simpa [γ] using smul_mem_dcSystemSet grid hmem (by linarith) hs1
  · have hγ_eq : γ = fun s : ℝ ↦ s • grid.packState theta pLine :=
      funext fun s ↦ grid.packState_smul s theta pLine
    rw [hγ_eq]
    exact (ContinuousLinearMap.smulRight (1 : StrongDual ℝ ℝ)
      (grid.packState theta pLine)).differentiableWithinAt

private noncomputable def prodToEuclideanEquiv (N N_y : ℕ) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin N ⊕ Fin N ⊕ Fin N_y) where
  toFun p := WithLp.toLp 2
    (Sum.elim (fun i ↦ p.1 i) (Sum.elim (fun i ↦ p.2.1 i) (fun j ↦ p.2.2 j)))
  invFun z :=
    (WithLp.toLp 2 (fun i ↦ z (Sum.inl i)),
      WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inl i))),
      WithLp.toLp 2 (fun j ↦ z (Sum.inr (Sum.inr j))))
  left_inv p := by rcases p with ⟨q, x, y⟩; ext <;> rfl
  right_inv z := by ext (i | i | j) <;> rfl
  map_add' p₁ p₂ := by
    rcases p₁ with ⟨q₁, x₁, y₁⟩; rcases p₂ with ⟨q₂, x₂, y₂⟩; ext (i | i | j) <;> rfl
  map_smul' c p := by rcases p with ⟨q, x, y⟩; ext (i | i | j) <;> rfl

private noncomputable def prodToEuclideanCLE (N N_y : ℕ) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin N ⊕ Fin N ⊕ Fin N_y) :=
  (prodToEuclideanEquiv N N_y).toContinuousLinearEquiv

private lemma continuousAffineMap_eq_inner_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (B : E →ᴬ[ℝ] ℝ) :
    ∃ a : E, ∃ b : ℝ, ∀ z : E, B z = ⟪a, z⟫_ℝ - b := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm B.contLinear, -B 0, fun z ↦ ?_⟩
  have h1 : (InnerProductSpace.toDual ℝ E)
      ((InnerProductSpace.toDual ℝ E).symm B.contLinear) z = B.contLinear z := by simp
  rw [InnerProductSpace.toDual_apply_apply] at h1
  have h2 := B.contLinear_apply_vsub z 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h2
  linarith

private lemma continuousAffineMap_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →ᴬ[ℝ] ℝ) (x : E) :
    DifferentiableAt ℝ B x := by
  have hfun : (B : E → ℝ) = fun z ↦ B.contLinear z + B 0 := by
    ext z
    have hv := B.contLinear_apply_vsub z 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at hv
    linarith
  rw [hfun]
  exact B.contLinear.differentiableAt.add_const (B 0)

private lemma continuousAffineMap_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →ᴬ[ℝ] ℝ) (x : E) :
    fderiv ℝ B x = B.contLinear := by
  have hfun : (B : E → ℝ) = fun z ↦ B.contLinear z + B 0 := by
    ext z
    have hv := B.contLinear_apply_vsub z 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at hv
    linarith
  rw [hfun]
  exact (B.contLinear.hasFDerivAt.add_const (B 0)).fderiv

private theorem nonlinearProgram_exists_kkt_of_affine {N N_y : ℕ}
    {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
      ιEq ιIneq)
    {p₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)}
    (hp₀ : P.IsFeasible p₀)
    (hmin : IsLocalMinOn P.obj P.feasibleSet p₀)
    (hObj : DifferentiableAt ℝ P.obj p₀)
    (hEqAff : ∀ i : ιEq, ∃ A :
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) →ᴬ[ℝ] ℝ,
      ∀ p, P.eqCon i p = A p)
    (hIneqAff : ∀ j : ιIneq, ∃ B :
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) →ᴬ[ℝ] ℝ,
      ∀ p, -P.ineqCon j p = B p) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint p₀ μ lam := by
  classical
  let e := prodToEuclideanCLE N N_y
  let E := EuclideanSpace ℝ (Fin N ⊕ Fin N ⊕ Fin N_y)
  choose Aeq hAeq using hEqAff
  choose Bineq hBineq using hIneqAff
  have hEqRep : ∀ i : ιEq, ∃ a : E, ∃ b : ℝ, ∀ z : E, P.eqCon i (e.symm z) = ⟪a, z⟫_ℝ - b :=
    fun i ↦ by
      obtain ⟨a, b, hab⟩ := continuousAffineMap_eq_inner_sub
        ((Aeq i).comp (e.symm : E →L[ℝ] _).toContinuousAffineMap)
      exact ⟨a, b, fun z ↦ by simpa [hAeq i] using hab z⟩
  have hIneqRep : ∀ j : ιIneq, ∃ c : E, ∃ d : ℝ,
      ∀ z : E, -P.ineqCon j (e.symm z) = ⟪c, z⟫_ℝ - d := fun j ↦ by
    obtain ⟨c, d, hcd⟩ := continuousAffineMap_eq_inner_sub
      ((Bineq j).comp (e.symm : E →L[ℝ] _).toContinuousAffineMap)
    exact ⟨c, d, fun z ↦ by simpa [hBineq j] using hcd z⟩
  choose aEq bEq haEq using hEqRep
  choose cIneq dIneq hcIneq using hIneqRep
  let cVec : ιEq ⊕ ιEq ⊕ ιIneq → E := Sum.elim aEq (Sum.elim (fun i ↦ -aEq i) cIneq)
  let dRhs : ιEq ⊕ ιEq ⊕ ιIneq → ℝ := Sum.elim bEq (Sum.elim (fun i ↦ -bEq i) dIneq)
  let S : Set E := Set.univ ∩ {z : E | ∀ k : ιEq ⊕ ιEq ⊕ ιIneq, ⟪cVec k, z⟫_ℝ ≤ dRhs k}
  have hSeq : S = e.symm ⁻¹' P.feasibleSet := by
    ext z
    simp only [S, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_preimage, Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      cVec, dRhs, inner_neg_left, neg_le_neg_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [haEq i z]; linarith [h1 i, h2 i]
      · have hj := hcIneq j z; linarith [h3 j]
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := haEq i z; rw [h1 i] at hi; linarith
      · have hi := haEq i z; rw [h1 i] at hi; linarith
      · have hj := hcIneq j z; linarith [h2 j]
  let z₀ : E := e p₀
  have hz₀_eq : e.symm z₀ = p₀ := e.symm_apply_apply p₀
  have hz₀ : z₀ ∈ S := by rw [hSeq, Set.mem_preimage, hz₀_eq]; exact hp₀
  have hminZ : IsLocalMinOn (P.obj ∘ e.symm) S z₀ := by
    rw [hSeq, IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    have hU : ∀ᶠ p in 𝓝 p₀, p ∈ P.feasibleSet → P.obj p₀ ≤ P.obj p :=
      eventually_nhdsWithin_iff.1 hmin
    rw [← hz₀_eq] at hU
    exact Filter.Eventually.mono (e.symm.continuous.continuousAt.preimage_mem_nhds hU)
      fun _ hz hzs ↦ hz hzs
  have hObjZ : DifferentiableAt ℝ (P.obj ∘ e.symm) z₀ :=
    DifferentiableAt.comp z₀ (by rw [hz₀_eq]; exact hObj) e.symm.differentiableAt
  obtain ⟨mult, hmult_nonneg, hmult_comp, hvi, _⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
      (TauCeti.isConvexPolyhedron_univ (E := E)) cVec dRhs hz₀ hminZ hObjZ.hasGradientAt
  let μ : ιEq → ℝ := fun i ↦ mult (Sum.inr (Sum.inl i)) - mult (Sum.inl i)
  let lam : ιIneq → ℝ := fun j ↦ mult (Sum.inr (Sum.inr j))
  refine ⟨μ, lam, hp₀, fun j ↦ hmult_nonneg (Sum.inr (Sum.inr j)), fun j ↦ ?_, ?_⟩
  · have hc := hmult_comp (Sum.inr (Sum.inr j))
    have hj := hcIneq j z₀
    rw [hz₀_eq] at hj
    have hval : P.ineqCon j p₀ = -(⟪cVec (Sum.inr (Sum.inr j)), z₀⟫_ℝ -
        dRhs (Sum.inr (Sum.inr j))) := by
      simp [cVec, dRhs]; linarith
    rw [hval]
    change mult (Sum.inr (Sum.inr j)) * _ = 0
    linarith
  · let w : E := ∇ (P.obj ∘ e.symm) z₀ + ∑ k : ιEq ⊕ ιEq ⊕ ιIneq, mult k • cVec k
    have hw_zero : w = 0 := by
      have hvi_w := hvi (z₀ - w) (Set.mem_univ _)
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hvi_w
      exact norm_eq_zero.1 ((sq_nonpos_iff ‖w‖).1 hvi_w)
    refine ContinuousLinearMap.ext fun dp ↦ ?_
    simp only [sub_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    let v : E := e dp
    have hv_symm : e.symm v = dp := e.symm_apply_apply dp
    have hwv : ⟪w, v⟫_ℝ = 0 := by rw [hw_zero, inner_zero_left]
    have hgrad_v : ⟪∇ (P.obj ∘ e.symm) z₀, v⟫_ℝ = fderiv ℝ P.obj p₀ dp := by
      have hcomp : HasFDerivAt (P.obj ∘ e.symm)
          ((fderiv ℝ P.obj p₀).comp (e.symm : E →L[ℝ] _)) z₀ := by
        have h1 : HasFDerivAt P.obj (fderiv ℝ P.obj p₀) (e.symm z₀) := by
          rw [hz₀_eq]; exact hObj.hasFDerivAt
        exact h1.comp z₀ e.symm.hasFDerivAt
      have huniq := congr_arg (fun φ ↦ φ v) (hObjZ.hasGradientAt.hasFDerivAt.unique hcomp)
      simpa [InnerProductSpace.toDual_apply_apply, hv_symm] using huniq
    have haEq_v : ∀ i : ιEq, ⟪aEq i, v⟫_ℝ = fderiv ℝ (P.eqCon i) p₀ dp := by
      intro i
      have hfun : P.eqCon i = (Aeq i : _ → ℝ) := funext (hAeq i)
      rw [hfun, continuousAffineMap_fderiv (Aeq i) p₀]
      have hz1 := haEq i (z₀ + v)
      have hz0 := haEq i z₀
      rw [map_add, hz₀_eq, hv_symm] at hz1
      rw [hz₀_eq] at hz0
      have hlin := (Aeq i).contLinear_apply_vsub (e.symm (z₀ + v)) (e.symm z₀)
      rw [map_add, hz₀_eq, hv_symm, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left] at hlin
      rw [← hAeq i, ← hAeq i, hz1, hz0, inner_add_right] at hlin
      linarith
    have hcIneq_v : ∀ j : ιIneq, ⟪cIneq j, v⟫_ℝ = -fderiv ℝ (P.ineqCon j) p₀ dp := by
      intro j
      have hfun : (fun p ↦ -P.ineqCon j p) = (Bineq j : _ → ℝ) := funext (hBineq j)
      have hneg : fderiv ℝ (fun p ↦ -P.ineqCon j p) p₀ = -fderiv ℝ (P.ineqCon j) p₀ := by
        have hd : DifferentiableAt ℝ (P.ineqCon j) p₀ := by
          have hP : P.ineqCon j = fun p ↦ -Bineq j p := funext fun p ↦ by linarith [hBineq j p]
          rw [hP]
          exact (continuousAffineMap_differentiableAt (Bineq j) p₀).neg
        exact hd.hasFDerivAt.neg.fderiv
      have hB : fderiv ℝ (P.ineqCon j) p₀ dp = -(Bineq j).contLinear dp := by
        have h1 := congr_arg (fun φ ↦ φ dp) hneg
        rw [hfun, continuousAffineMap_fderiv (Bineq j) p₀] at h1
        simp only [neg_apply] at h1
        linarith
      have hz1 := hcIneq j (z₀ + v)
      have hz0 := hcIneq j z₀
      rw [map_add, hz₀_eq, hv_symm] at hz1
      rw [hz₀_eq] at hz0
      have hlin := (Bineq j).contLinear_apply_vsub (e.symm (z₀ + v)) (e.symm z₀)
      rw [map_add, hz₀_eq, hv_symm, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left] at hlin
      rw [← hBineq j, ← hBineq j, hz1, hz0, inner_add_right] at hlin
      linarith
    have hsum_w : ⟪w, v⟫_ℝ =
        ⟪∇ (P.obj ∘ e.symm) z₀, v⟫_ℝ +
          (∑ i : ιEq, (mult (Sum.inl i) - mult (Sum.inr (Sum.inl i))) * ⟪aEq i, v⟫_ℝ) +
          (∑ j : ιIneq, mult (Sum.inr (Sum.inr j)) * ⟪cIneq j, v⟫_ℝ) := by
      dsimp only [w]
      rw [inner_add_left, sum_inner, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [cVec, Sum.elim_inl, Sum.elim_inr, real_inner_smul_left, inner_neg_left,
        mul_neg, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib]
      ring
    have hneg_sum :
        ∑ i : ιEq, (mult (Sum.inl i) - mult (Sum.inr (Sum.inl i))) *
          fderiv ℝ (P.eqCon i) p₀ dp =
        - ∑ i : ιEq, (mult (Sum.inr (Sum.inl i)) - mult (Sum.inl i)) *
          fderiv ℝ (P.eqCon i) p₀ dp := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hwv, hgrad_v] at hsum_w
    simp_rw [haEq_v, hcIneq_v, mul_neg, Finset.sum_neg_distrib] at hsum_w
    rw [hneg_sum] at hsum_w
    change fderiv ℝ P.obj p₀ dp -
        (∑ i : ιEq, (mult (Sum.inr (Sum.inl i)) - mult (Sum.inl i)) *
          fderiv ℝ (P.eqCon i) p₀ dp) -
        (∑ j : ιIneq, mult (Sum.inr (Sum.inr j)) * fderiv ℝ (P.ineqCon j) p₀ dp) = 0
    linarith

private noncomputable def unpackThetaCLM {N : ℕ} (grid : DCPowerGrid N) :
    EuclideanSpace ℝ (Fin (N + grid.edgeCount)) →L[ℝ] (Fin N → ℝ) where
  toFun := grid.unpackTheta
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := continuous_pi fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inl i))).continuous

private noncomputable def unpackLineFlowCLM {N : ℕ} (grid : DCPowerGrid N) :
    EuclideanSpace ℝ (Fin (N + grid.edgeCount)) →L[ℝ] (grid.graph.edgeSet → ℝ) where
  toFun := grid.unpackLineFlow
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := continuous_pi fun e ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inr (grid.edgeEquiv e)))).continuous

private noncomputable def dcEdgeFlowCLM {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) :
    (G.edgeSet → ℝ) →L[ℝ] ℝ where
  toFun f := dcEdgeFlow G f i j
  map_add' f g := dcEdgeFlow_add G f g i j
  map_smul' c f := dcEdgeFlow_smul G c f i j
  cont := by
    classical
    simp only [dcEdgeFlow]
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).neg
    · exact continuous_const

private noncomputable def toTransportMarket_costCLM {N : ℕ} (grid : DCPowerGrid N) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
  ∑ i : Fin N, grid.genCost i • EuclideanSpace.proj (𝕜 := ℝ) i

private lemma toTransportMarket_cost_eq {N : ℕ} (grid : DCPowerGrid N)
    (q : EuclideanSpace ℝ (Fin N)) :
    grid.toTransportMarket.cost q = toTransportMarket_costCLM grid q := by
  simp [DCPowerGrid.toTransportMarket, toTransportMarket_costCLM]

private noncomputable def toTransportMarket_eqConCLM {N : ℕ} (grid : DCPowerGrid N)
    (j : Fin (N + grid.edgeCount)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :=
  let fstX := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  let sndY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  let θL := (unpackThetaCLM grid).comp sndY
  let pL := (unpackLineFlowCLM grid).comp sndY
  match finSumFinEquiv.symm j with
  | Sum.inl i =>
      (∑ j' ∈ grid.graph.neighborFinset i, (dcEdgeFlowCLM grid.graph i j').comp pL) -
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp fstX
  | Sum.inr k =>
      let e := grid.edgeEquiv.symm k
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ)
          (dcEdgeLo grid.graph e)).comp θL -
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ)
          (dcEdgeHi grid.graph e)).comp θL -
        grid.reactance e.1 •
          ((ContinuousLinearMap.proj (R := ℝ) (ι := grid.graph.edgeSet) (φ := fun _ ↦ ℝ) e).comp
            pL)

private lemma toTransportMarket_eqCon_eq {N : ℕ} (grid : DCPowerGrid N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
    (j : Fin (N + grid.edgeCount)) :
    grid.toTransportMarket.eqCon x y j = toTransportMarket_eqConCLM grid j (x, y) := by
  dsimp only [DCPowerGrid.toTransportMarket, Function.comp_apply, toTransportMarket_eqConCLM]
  rcases finSumFinEquiv.symm j with i | k
  · simp [unpackLineFlowCLM, dcEdgeFlowCLM]
  · simp [unpackThetaCLM, unpackLineFlowCLM]

private noncomputable def toTransportMarket_ineqConCAM {N : ℕ} (grid : DCPowerGrid N)
    (i : Fin (grid.edgeCount + grid.edgeCount)) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N + grid.edgeCount))) →ᴬ[ℝ] ℝ :=
  let sndY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  let pL := (unpackLineFlowCLM grid).comp sndY
  match finSumFinEquiv.symm i with
  | Sum.inl k =>
      let e := grid.edgeEquiv.symm k
      ((ContinuousLinearMap.proj (R := ℝ) (ι := grid.graph.edgeSet) (φ := fun _ ↦ ℝ) e).comp
          pL).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ _ (grid.lineLimit e.1)
  | Sum.inr k =>
      let e := grid.edgeEquiv.symm k
      ContinuousAffineMap.const ℝ _ (-grid.lineLimit e.1) -
        ((ContinuousLinearMap.proj (R := ℝ) (ι := grid.graph.edgeSet) (φ := fun _ ↦ ℝ) e).comp
          pL).toContinuousAffineMap

private lemma toTransportMarket_ineqCon_eq {N : ℕ} (grid : DCPowerGrid N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
    (i : Fin (grid.edgeCount + grid.edgeCount)) :
    grid.toTransportMarket.ineqCon x y i = toTransportMarket_ineqConCAM grid i (x, y) := by
  dsimp only [DCPowerGrid.toTransportMarket, Function.comp_apply, toTransportMarket_ineqConCAM]
  rcases finSumFinEquiv.symm i with k | k
  · simp [unpackLineFlowCLM]
  · simp [unpackLineFlowCLM]

private lemma toTransportMarket_eqCon_differentiableAt {N : ℕ} (grid : DCPowerGrid N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
    (j : Fin (N + grid.edgeCount)) :
    DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N + grid.edgeCount)) ↦
        grid.toTransportMarket.eqCon p.1 p.2 j)
      (x, y) := by
  have hfun :
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N + grid.edgeCount)) ↦
        grid.toTransportMarket.eqCon p.1 p.2 j) =
        (toTransportMarket_eqConCLM grid j : _ → ℝ) :=
    funext fun p ↦ toTransportMarket_eqCon_eq grid p.1 p.2 j
  rw [hfun]
  exact (toTransportMarket_eqConCLM grid j).differentiableAt

private lemma toTransportMarket_ineqCon_differentiableAt {N : ℕ} (grid : DCPowerGrid N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
    (i : Fin (grid.edgeCount + grid.edgeCount)) :
    DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N + grid.edgeCount)) ↦
        grid.toTransportMarket.ineqCon p.1 p.2 i)
      (x, y) := by
  have hfun :
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N + grid.edgeCount)) ↦
        grid.toTransportMarket.ineqCon p.1 p.2 i) =
        (toTransportMarket_ineqConCAM grid i : _ → ℝ) :=
    funext fun p ↦ toTransportMarket_ineqCon_eq grid p.1 p.2 i
  rw [hfun]
  exact continuousAffineMap_differentiableAt (toTransportMarket_ineqConCAM grid i) (x, y)

private theorem toTransportMarket_exists_isKKTPoint {N : ℕ} (grid : DCPowerGrid N)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin (N + grid.edgeCount))}
    (hopt : grid.toTransportMarket.IsLocalOptimal q x y) :
    ∃ (μLow μHigh lam : Fin N → ℝ)
      (νIneq : Fin (grid.edgeCount + grid.edgeCount) → ℝ)
      (νEq : Fin (N + grid.edgeCount) → ℝ),
      grid.toTransportMarket.IsKKTPoint q x y μLow μHigh lam νIneq νEq := by
  let M := grid.toTransportMarket
  let P := M.toNonlinearProgram
  have hp₀ : P.IsFeasible (q, x, y) :=
    (M.isPrimalFeasible_iff_nonlinearProgram q x y).1 hopt.1
  let fstQ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  let sndXY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  let fstX := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  have hCost : DifferentiableAt ℝ M.cost q := by
    have hfun : M.cost = (toTransportMarket_costCLM grid : _ → ℝ) :=
      funext (toTransportMarket_cost_eq grid)
    rw [hfun]
    exact (toTransportMarket_costCLM grid).differentiableAt
  have hObj : DifferentiableAt ℝ P.obj (q, x, y) := by
    have hobj_eq : P.obj = M.cost ∘ fstQ := rfl
    rw [hobj_eq]
    exact hCost.comp (q, x, y) fstQ.differentiableAt
  have hEqAff : ∀ i : Fin N ⊕ Fin (N + grid.edgeCount), ∃ A :
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (N + grid.edgeCount))) →ᴬ[ℝ] ℝ,
      ∀ p, P.eqCon i p = A p := by
    rintro (k | j)
    · let L : StrongDual ℝ
          (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ×
            EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fstX.comp sndXY)) -
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)
      refine ⟨L.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (M.demand k), fun p ↦ ?_⟩
      change p.2.1 k - p.1 k + M.demand k = (p.2.1 k - p.1 k) + M.demand k
      ring
    · exact ⟨((toTransportMarket_eqConCLM grid j).comp sndXY).toContinuousAffineMap,
        fun p ↦ toTransportMarket_eqCon_eq grid p.2.1 p.2.2 j⟩
  have hIneqAff : ∀ j : Fin N ⊕ Fin N ⊕ Fin (grid.edgeCount + grid.edgeCount), ∃ B :
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin (N + grid.edgeCount))) →ᴬ[ℝ] ℝ,
      ∀ p, -P.ineqCon j p = B p := by
    rintro (k | (k | i))
    · let L : StrongDual ℝ
          (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ×
            EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :=
        -((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)
      refine ⟨L.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (M.qMin k), fun p ↦ ?_⟩
      change -(p.1 k - M.qMin k) = -p.1 k + M.qMin k
      ring
    · let L : StrongDual ℝ
          (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ×
            EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ
      refine ⟨L.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (M.qMax k), fun p ↦ ?_⟩
      change -(M.qMax k - p.1 k) = p.1 k - M.qMax k
      ring
    · refine ⟨(toTransportMarket_ineqConCAM grid i).comp sndXY.toContinuousAffineMap, fun p ↦ ?_⟩
      change -(-M.ineqCon p.2.1 p.2.2 i) = toTransportMarket_ineqConCAM grid i (p.2.1, p.2.2)
      rw [neg_neg, toTransportMarket_ineqCon_eq]
  obtain ⟨μP, νP, hkktP⟩ :=
    nonlinearProgram_exists_kkt_of_affine P hp₀ hopt.2 hObj hEqAff hIneqAff
  let μLow : Fin N → ℝ := fun k ↦ νP (Sum.inl k)
  let μHigh : Fin N → ℝ := fun k ↦ νP (Sum.inr (Sum.inl k))
  let lam : Fin N → ℝ := fun k ↦ -μP (Sum.inl k)
  let νIneq : Fin (grid.edgeCount + grid.edgeCount) → ℝ := fun i ↦ νP (Sum.inr (Sum.inr i))
  let νEq : Fin (N + grid.edgeCount) → ℝ := fun j ↦ -μP (Sum.inr j)
  have hμ_eq : Sum.elim (-lam) (-νEq) = μP := by ext (k | j) <;> simp [lam, νEq]
  have hν_eq : Sum.elim μLow (Sum.elim μHigh νIneq) = νP := by ext (k | (k | i)) <;> rfl
  refine ⟨μLow, μHigh, lam, νIneq, νEq,
    (M.isKKTPoint_iff_nonlinearProgram μLow μHigh lam νIneq νEq
      hCost (toTransportMarket_eqCon_differentiableAt grid x y)
      (toTransportMarket_ineqCon_differentiableAt grid x y)).2 ?_⟩
  rwa [hμ_eq, hν_eq]

/-- Local-optimality revenue adequacy for `grid.toTransportMarket`: without any MFCQ assumption,
any local optimum admits KKT multipliers and every KKT multiplier tuple at a local optimum is
revenue adequate. -/
theorem dcTransportMarket_isRevenueAdequate_of_isLocalOptimal {N : ℕ} (grid : DCPowerGrid N)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin (N + grid.edgeCount))}
    (hopt : grid.toTransportMarket.IsLocalOptimal q x y) :
    (∃ (μLow μHigh lam : Fin N → ℝ)
        (νIneq : Fin (grid.edgeCount + grid.edgeCount) → ℝ)
        (νEq : Fin (N + grid.edgeCount) → ℝ),
      grid.toTransportMarket.IsKKTPoint q x y μLow μHigh lam νIneq νEq) ∧
    (∀ (μLow μHigh lam : Fin N → ℝ)
        (νIneq : Fin (grid.edgeCount + grid.edgeCount) → ℝ)
        (νEq : Fin (N + grid.edgeCount) → ℝ),
      grid.toTransportMarket.IsKKTPoint q x y μLow μHigh lam νIneq νEq →
      IsRevenueAdequate (WithLp.toLp 2 lam) grid.toTransportMarket.demand q) := by
  refine ⟨toTransportMarket_exists_isKKTPoint grid hopt, fun μLow μHigh lam νIneq νEq hkkt ↦ ?_⟩
  have hsys : ((fun i ↦ x i), grid.unpackTheta y, grid.unpackLineFlow y) ∈ dcSystemSet grid :=
    ((isPrimalFeasible_toTransportMarket_iff grid q x y).1 hopt.1).2
  have hlss := dcSystemSet_isLiftedLocallyStarShaped grid hsys
  have hx_eq : WithLp.toLp 2 (fun i ↦ x i) = x := rfl
  have hy_eq : grid.packState (grid.unpackTheta y) (grid.unpackLineFlow y) = y :=
    grid.packState_unpack y
  rw [hx_eq, hy_eq] at hlss
  exact revenueAdequate_of_isKKTPoint_isLiftedLocallyStarShaped grid.toTransportMarket hkkt
    (toTransportMarket_eqCon_differentiableAt grid x y)
    (toTransportMarket_ineqCon_differentiableAt grid x y) hlss

/-- Revenue adequacy for DC optimal power flow: without any MFCQ assumption, any primal optimal
solution `(pGen, p, theta, pLine)` admits KKT multipliers on `grid.toTransportMarket`, and every
KKT multiplier tuple `(μLow, μHigh, lam, νIneq, νEq)` at an optimal solution satisfies
`IsRevenueAdequate (WithLp.toLp 2 lam) (WithLp.toLp 2 grid.demand) (WithLp.toLp 2 pGen)`. -/
theorem dcOptimal_isRevenueAdequate {N : ℕ} (grid : DCPowerGrid N)
    {pGen p theta : Fin N → ℝ} {pLine : grid.graph.edgeSet → ℝ}
    (hopt : IsDCOptimal grid pGen p theta pLine) :
    (∃ (μLow μHigh lam : Fin N → ℝ)
        (νIneq : Fin (grid.edgeCount + grid.edgeCount) → ℝ)
        (νEq : Fin (N + grid.edgeCount) → ℝ),
      grid.toTransportMarket.IsKKTPoint
        (WithLp.toLp 2 pGen) (WithLp.toLp 2 p) (grid.packState theta pLine)
        μLow μHigh lam νIneq νEq) ∧
    (∀ (μLow μHigh lam : Fin N → ℝ)
        (νIneq : Fin (grid.edgeCount + grid.edgeCount) → ℝ)
        (νEq : Fin (N + grid.edgeCount) → ℝ),
      grid.toTransportMarket.IsKKTPoint
        (WithLp.toLp 2 pGen) (WithLp.toLp 2 p) (grid.packState theta pLine)
        μLow μHigh lam νIneq νEq →
      IsRevenueAdequate (WithLp.toLp 2 lam) (WithLp.toLp 2 grid.demand)
        (WithLp.toLp 2 pGen)) :=
  dcTransportMarket_isRevenueAdequate_of_isLocalOptimal grid hopt.toTransportMarket_isLocalOptimal

end DCOPFRevenueAdequacy

/-! ### 4. Concrete Two-Bus Congested DC OPF Witness -/

section TwoBusWitness

/-- Concrete two-bus DC power grid with cheap generation at bus `0` (`c₀ = 1`), expensive
generation and load at bus `1` (`c₁ = 3`, `d₁ = 2`), and a single transmission line `{0, 1}`
of reactance `1` and thermal limit `1`. -/
def twoBusGrid : DCPowerGrid 2 where
  graph := ⊤
  reactance := fun _ ↦ 1
  lineLimit := fun _ ↦ 1
  genMax := ![3, 3]
  demand := ![0, 2]
  genCost := ![1, 3]

private lemma twoBusGrid_edgeSet_subsingleton : Subsingleton twoBusGrid.graph.edgeSet := by
  refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have h1 : a₁ ≠ b₁ :=
        (⊤ : SimpleGraph (Fin 2)).ne_of_adj ((⊤ : SimpleGraph (Fin 2)).mem_edgeSet.1 he₁)
      have h2 : a₂ ≠ b₂ :=
        (⊤ : SimpleGraph (Fin 2)).ne_of_adj ((⊤ : SimpleGraph (Fin 2)).mem_edgeSet.1 he₂)
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp_all [Sym2.eq_swap]

private lemma twoBusGrid_edgeCount_eq : twoBusGrid.edgeCount = 1 := by
  dsimp only [DCPowerGrid.edgeCount, twoBusGrid]
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  norm_num

private lemma toTransportMarket_eqCon_fderiv_fst {N : ℕ} (grid : DCPowerGrid N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
    (j : Fin (N + grid.edgeCount)) (dx : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun x' ↦ grid.toTransportMarket.eqCon x' y j) x dx =
      toTransportMarket_eqConCLM grid j (dx, 0) := by
  let inlCLM := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  have hfun : (fun x' ↦ grid.toTransportMarket.eqCon x' y j) =
      fun x' ↦ (toTransportMarket_eqConCLM grid j).comp inlCLM x' +
        toTransportMarket_eqConCLM grid j (0, y) := by
    ext x'
    rw [toTransportMarket_eqCon_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ← map_add]
    simp
  have hlin : HasFDerivAt (fun x' ↦ grid.toTransportMarket.eqCon x' y j)
      ((toTransportMarket_eqConCLM grid j).comp inlCLM) x := by
    rw [hfun]
    exact ((toTransportMarket_eqConCLM grid j).comp inlCLM).hasFDerivAt.add_const _
  rw [hlin.fderiv]; rfl

private lemma toTransportMarket_eqCon_fderiv_snd {N : ℕ} (grid : DCPowerGrid N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
    (j : Fin (N + grid.edgeCount)) (dy : EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :
    fderiv ℝ (fun y' ↦ grid.toTransportMarket.eqCon x y' j) y dy =
      toTransportMarket_eqConCLM grid j (0, dy) := by
  let inrCLM := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  have hfun : (fun y' ↦ grid.toTransportMarket.eqCon x y' j) =
      fun y' ↦ (toTransportMarket_eqConCLM grid j).comp inrCLM y' +
        toTransportMarket_eqConCLM grid j (x, 0) := by
    ext y'
    rw [toTransportMarket_eqCon_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ← map_add]
    simp
  have hlin : HasFDerivAt (fun y' ↦ grid.toTransportMarket.eqCon x y' j)
      ((toTransportMarket_eqConCLM grid j).comp inrCLM) y := by
    rw [hfun]
    exact ((toTransportMarket_eqConCLM grid j).comp inrCLM).hasFDerivAt.add_const _
  rw [hlin.fderiv]; rfl

private lemma toTransportMarket_ineqCon_fderiv_snd {N : ℕ} (grid : DCPowerGrid N)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
    (i : Fin (grid.edgeCount + grid.edgeCount))
    (dy : EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :
    fderiv ℝ (fun y' ↦ grid.toTransportMarket.ineqCon x y' i) y dy =
      (toTransportMarket_ineqConCAM grid i).contLinear (0, dy) := by
  let inrCLM := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin (N + grid.edgeCount)))
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin (N + grid.edgeCount))) :=
    (toTransportMarket_ineqConCAM grid i).contLinear.comp inrCLM
  have hfun : (fun y' ↦ grid.toTransportMarket.ineqCon x y' i) =
      fun y' ↦ L y' + grid.toTransportMarket.ineqCon x 0 i := by
    ext y'
    rw [toTransportMarket_ineqCon_eq, toTransportMarket_ineqCon_eq]
    have hv := (toTransportMarket_ineqConCAM grid i).contLinear_apply_vsub (x, y') (x, 0)
    rw [vsub_eq_sub, vsub_eq_sub, Prod.mk_sub_mk, sub_self, sub_zero] at hv
    have hLy : L y' = (toTransportMarket_ineqConCAM grid i).contLinear (0, y') := rfl
    linarith
  have hderiv : HasFDerivAt (fun y' ↦ grid.toTransportMarket.ineqCon x y' i) L y := by
    rw [hfun]; exact L.hasFDerivAt.add_const _
  rw [hderiv.fderiv]; rfl

/-- Non-degenerate two-bus DC OPF witness exhibiting primal optimality, explicit KKT multipliers
with positive line congestion dual `2`, locational marginal price separation `(1, 3)`, and
strictly positive congestion rent `netRevenue = 2 > 0`. -/
theorem twoBusDCOptimal_witness :
    ∃ (grid : DCPowerGrid 2)
      (pGen p theta : Fin 2 → ℝ) (pLine : grid.graph.edgeSet → ℝ)
      (μLow μHigh lam : Fin 2 → ℝ)
      (νIneq : Fin (grid.edgeCount + grid.edgeCount) → ℝ)
      (νEq : Fin (2 + grid.edgeCount) → ℝ),
      IsDCOptimal grid pGen p theta pLine ∧
      grid.toTransportMarket.IsKKTPoint
        (WithLp.toLp 2 pGen) (WithLp.toLp 2 p) (grid.packState theta pLine)
        μLow μHigh lam νIneq νEq ∧
      0 < netRevenue (WithLp.toLp 2 lam) (WithLp.toLp 2 grid.demand) (WithLp.toLp 2 pGen) := by
  let grid := twoBusGrid
  have hsubE : Subsingleton grid.graph.edgeSet := twoBusGrid_edgeSet_subsingleton
  have hedgeCount : grid.edgeCount = 1 := twoBusGrid_edgeCount_eq
  have hsubK : Subsingleton (Fin grid.edgeCount) := Fin.subsingleton_iff_le_one.2 (by omega)
  let e₀ : grid.graph.edgeSet := ⟨s(0, 1), by decide⟩
  let k₀ : Fin grid.edgeCount := ⟨0, by omega⟩
  have hunivK : (Finset.univ : Finset (Fin grid.edgeCount)) = {k₀} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ k₀, fun k _ ↦ hsubK.elim k k₀⟩
  let pGen : Fin 2 → ℝ := ![1, 1]
  let p : Fin 2 → ℝ := ![1, -1]
  let theta : Fin 2 → ℝ := ![1, 0]
  let pLine : grid.graph.edgeSet → ℝ := fun _ ↦ 1
  have hflow01 : ∀ f : grid.graph.edgeSet → ℝ, dcEdgeFlow grid.graph f 0 1 = f e₀ := fun f ↦ by
    rw [dcEdgeFlow_pos f (by decide) (by decide)]
  have hflow10 : ∀ f : grid.graph.edgeSet → ℝ, dcEdgeFlow grid.graph f 1 0 = -f e₀ := fun f ↦ by
    rw [dcEdgeFlow_skew, hflow01 f]
  have hn0 : grid.graph.neighborFinset 0 = {1} := by ext j; fin_cases j <;> decide
  have hn1 : grid.graph.neighborFinset 1 = {0} := by ext j; fin_cases j <;> decide
  have hmarket : (pGen, p) ∈ dcMarketSet grid := by
    intro i; fin_cases i <;> norm_num [grid, twoBusGrid, pGen, p]
  have hsys : (p, theta, pLine) ∈ dcSystemSet grid := by
    refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
    · fin_cases i
      · change ∑ j ∈ grid.graph.neighborFinset 0, dcEdgeFlow grid.graph pLine 0 j = p 0
        rw [hn0, Finset.sum_singleton, hflow01 pLine]; rfl
      · change ∑ j ∈ grid.graph.neighborFinset 1, dcEdgeFlow grid.graph pLine 1 j = p 1
        rw [hn1, Finset.sum_singleton, hflow10 pLine]; rfl
    · obtain rfl : e = e₀ := hsubE.elim e e₀
      have hlo : dcEdgeLo grid.graph e₀ = 0 := rfl
      have hhi : dcEdgeHi grid.graph e₀ = 1 := rfl
      rw [hlo, hhi, hflow01 pLine]
      norm_num [grid, twoBusGrid, theta, pLine]
    · norm_num [grid, twoBusGrid, pLine]
  have hopt : IsDCOptimal grid pGen p theta pLine := by
    refine ⟨hmarket, hsys, fun pGen' p' theta' pLine' hm' hs' ↦ ?_⟩
    have hm0 := hm' 0
    have hm1 := hm' 1
    have hb0 := hs'.1 0
    have hb1 := hs'.1 1
    have hl0 := hs'.2.2 e₀
    rw [hn0, Finset.sum_singleton, hflow01 pLine'] at hb0
    rw [hn1, Finset.sum_singleton, hflow10 pLine'] at hb1
    have hd0 : grid.demand 0 = 0 := rfl
    have hd1 : grid.demand 1 = 2 := rfl
    have hlim0 : grid.lineLimit e₀.1 = 1 := rfl
    have hobj_star : dcObjective grid pGen = 4 := by
      simp [dcObjective, Fin.sum_univ_two, grid, twoBusGrid, pGen]
      norm_num
    have hobj' : dcObjective grid pGen' = 1 * pGen' 0 + 3 * pGen' 1 := by
      simp [dcObjective, Fin.sum_univ_two, grid, twoBusGrid]
    linarith
  let μLow : Fin 2 → ℝ := ![0, 0]
  let μHigh : Fin 2 → ℝ := ![0, 0]
  let lam : Fin 2 → ℝ := ![1, 3]
  let νIneq : Fin (grid.edgeCount + grid.edgeCount) → ℝ :=
    Sum.elim (fun _ ↦ (2 : ℝ)) (fun _ ↦ (0 : ℝ)) ∘ finSumFinEquiv.symm
  let νEq : Fin (2 + grid.edgeCount) → ℝ :=
    Sum.elim ![1, 3] (fun _ ↦ (0 : ℝ)) ∘ finSumFinEquiv.symm
  let q := WithLp.toLp 2 pGen
  let x := WithLp.toLp 2 p
  let y := grid.packState theta pLine
  have hfeas : grid.toTransportMarket.IsPrimalFeasible q x y :=
    (isPrimalFeasible_toTransportMarket_iff grid q x y).2
      ⟨by simpa [q, x] using hmarket, by simpa [x, y] using hsys⟩
  have hkkt : grid.toTransportMarket.IsKKTPoint q x y μLow μHigh lam νIneq νEq := by
    refine ⟨hfeas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> norm_num [μLow]
    · intro k; fin_cases k <;> norm_num [μHigh]
    · intro i
      rcases hi : finSumFinEquiv.symm i with k | k
      · simp [νIneq, hi]
      · simp [νIneq, hi]
    · intro k; fin_cases k <;> norm_num [μLow]
    · intro k; fin_cases k <;> norm_num [μHigh]
    · intro i
      rcases hi : finSumFinEquiv.symm i with k | k
      · have he : grid.edgeEquiv.symm k = e₀ := hsubE.elim _ e₀
        have hν : νIneq i = 2 := by simp [νIneq, hi]
        have hineq : grid.toTransportMarket.ineqCon x y i =
            grid.unpackLineFlow y e₀ - grid.lineLimit e₀.1 := by
          dsimp only [DCPowerGrid.toTransportMarket, Function.comp_apply]
          rw [hi, Sum.elim_inl, he]
        rw [hν, hineq]
        simp [y, pLine, grid, twoBusGrid]
      · have hν : νIneq i = 0 := by simp [νIneq, hi]
        rw [hν, zero_mul]
    · ext dq
      have hcost : fderiv ℝ grid.toTransportMarket.cost q = toTransportMarket_costCLM grid := by
        have hfun : grid.toTransportMarket.cost = (toTransportMarket_costCLM grid : _ → ℝ) :=
          funext (toTransportMarket_cost_eq grid)
        rw [hfun]
        exact (toTransportMarket_costCLM grid).hasFDerivAt.fderiv
      rw [hcost]
      simp only [sub_apply, add_apply, zero_apply, smul_apply, smul_eq_mul,
        toTransportMarket_costCLM, Fin.sum_univ_two]
      have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) dq = dq 0 := rfl
      have h1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) dq = dq 1 := rfl
      rw [h0, h1]
      simp [grid, twoBusGrid, μLow, μHigh, lam]
    · ext dx
      have hineq0 : ∀ i, fderiv ℝ (fun x' ↦ grid.toTransportMarket.ineqCon x' y i) x = 0 :=
        fun i ↦ (hasFDerivAt_const (grid.toTransportMarket.ineqCon x y i) x).fderiv
      simp only [add_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_eq_mul, hineq0, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [toTransportMarket_eqCon_fderiv_fst grid x y]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, hunivK, Finset.sum_singleton,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        νEq, zero_mul, add_zero]
      have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) dx = dx 0 := rfl
      have h1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) dx = dx 1 := rfl
      have hunpack0 : grid.unpackLineFlow 0 = 0 := by ext e; rfl
      have heq0 :
          toTransportMarket_eqConCLM grid (finSumFinEquiv (Sum.inl 0)) (dx, 0) = -dx 0 := by
        rw [← toTransportMarket_eqCon_eq]
        change (∑ j ∈ grid.graph.neighborFinset 0,
          dcEdgeFlow grid.graph (grid.unpackLineFlow 0) 0 j) - dx 0 = -dx 0
        rw [hunpack0]; simp
      have heq1 :
          toTransportMarket_eqConCLM grid (finSumFinEquiv (Sum.inl 1)) (dx, 0) = -dx 1 := by
        rw [← toTransportMarket_eqCon_eq]
        change (∑ j ∈ grid.graph.neighborFinset 1,
          dcEdgeFlow grid.graph (grid.unpackLineFlow 0) 1 j) - dx 1 = -dx 1
        rw [hunpack0]; simp
      rw [h0, h1, heq0, heq1]
      simp [lam]
      ring
    · ext dy
      simp only [add_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      simp_rw [toTransportMarket_ineqCon_fderiv_snd grid x y,
        toTransportMarket_eqCon_fderiv_snd grid x y]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, hunivK, Finset.sum_singleton,
        ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, hunivK, Finset.sum_singleton,
        Fin.sum_univ_two]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        νIneq, νEq, zero_mul, add_zero]
      have hk0_eq : grid.edgeEquiv.symm k₀ = e₀ := hsubE.elim _ e₀
      have hineq_val :
          (toTransportMarket_ineqConCAM grid (finSumFinEquiv (Sum.inl k₀))).contLinear (0, dy) =
            grid.unpackLineFlow dy e₀ := by
        have hv := (toTransportMarket_ineqConCAM grid
          (finSumFinEquiv (Sum.inl k₀))).contLinear_apply_vsub (0, dy) (0, 0)
        rw [vsub_eq_sub, vsub_eq_sub, Prod.mk_sub_mk, sub_zero, sub_zero] at hv
        rw [hv, ← toTransportMarket_ineqCon_eq, ← toTransportMarket_ineqCon_eq]
        dsimp only [DCPowerGrid.toTransportMarket, Function.comp_apply]
        simp_rw [Equiv.symm_apply_apply, Sum.elim_inl, hk0_eq]
        have h0e : grid.unpackLineFlow 0 e₀ = 0 := rfl
        rw [h0e]
        ring
      have heq0_val :
          toTransportMarket_eqConCLM grid (finSumFinEquiv (Sum.inl 0)) (0, dy) =
            grid.unpackLineFlow dy e₀ := by
        rw [← toTransportMarket_eqCon_eq]
        change (∑ j ∈ grid.graph.neighborFinset 0,
          dcEdgeFlow grid.graph (grid.unpackLineFlow dy) 0 j) - (0 : ℝ) = _
        rw [hn0, Finset.sum_singleton, hflow01, sub_zero]
      have heq1_val :
          toTransportMarket_eqConCLM grid (finSumFinEquiv (Sum.inl 1)) (0, dy) =
            -grid.unpackLineFlow dy e₀ := by
        rw [← toTransportMarket_eqCon_eq]
        change (∑ j ∈ grid.graph.neighborFinset 1,
          dcEdgeFlow grid.graph (grid.unpackLineFlow dy) 1 j) - (0 : ℝ) = _
        rw [hn1, Finset.sum_singleton, hflow10, sub_zero]
      rw [hineq_val, heq0_val, heq1_val]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hrev : 0 < netRevenue (WithLp.toLp 2 lam) (WithLp.toLp 2 grid.demand)
      (WithLp.toLp 2 pGen) := by
    rw [netRevenue_def, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [grid, twoBusGrid, lam, pGen]
  exact ⟨grid, pGen, p, theta, pLine, μLow, μHigh, lam, νIneq, νEq, hopt, hkkt, hrev⟩

end TwoBusWitness

end Papers.arxiv_2605_21620
