module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Guastalla, Jean-François Côté,
   Roberto Aringhieri, "The Stochastic Team Orienteering Problem", arXiv:2608.29119,
   https://arxiv.org/abs/2608.29119. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29119.OptimalityCuts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_29119.EuclideanWitnesses

/-!
# Stochastic Team Orienteering Problem: Upper Bounds and Valid Inequalities

Formalization of the Continuous STOP relaxation (CSTOP), single-route projection, CSTOP profit and
customer upper bounds, valid inequalities for all three optimality-cut schemes, non-redundancy of
the route-based single-customer bound, and iterative CSTOP bound-update soundness
(Sections 4.4–4.5 of *The Stochastic Team Orienteering Problem*, `arXiv:2608.29119`), proved under
standard Lean axioms.

## Main declarations

- CSTOP & bounds: `IsCtsRelaxedFirstStage`, `singleRouteInstance`, `cstopCustomerUB`,
  `singleRouteCustomerUB`, `cstopProfitUB`, `singleRouteProfitUB`,
  `firstStageRecourse_le_cstopProfitUB`, `routeRecourse_le_singleRouteProfitUB`
- Valid inequalities: `SatisfiesSolutionProfitUB`, `SatisfiesRouteSingleCustomerUB`,
  `SatisfiesRouteProfitUB`, `SatisfiesCustomerProfitUB`, `SatisfiesCustomerCountUB`,
  `exists_routeVarBound_not_routeSingleCustomerUB`
- Iterative CSTOP & witness: `CstopBounds`, `IsValidCstopBounds`, `cstopInitBounds`,
  `cstopBoundStep`, `cstopBoundStep_sound`, `exists_cstop_validIneqs_witness`

## Source correspondence & errata

`main.tex`.
Source discrepancies: see `README.md#formalization-notes` §2 (repaired solution cuts in
`cstopBoundStep_sound`) and §8
(`1 / 2 ≤ δ_{r_w}` restriction on customer-based optimality cuts in `cstopBoundStep_sound`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Continuous STOP Relaxation (CSTOP) and Single-Route Projection -/

section CstopRelaxation
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sSup_le_of_forall_of_nonneg {S : Set ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ x ∈ S, x ≤ B) : sSup S ≤ B := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hB

/-- Continuous relaxation (CSTOP) of the two-index first-stage formulation $\mathscr{F}$,
relaxing integrality to `SatisfiesCtsDomains` while retaining depot boundary and subtour
elimination constraints. -/
def StopInstance.IsCtsRelaxedFirstStage (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧ I.SatisfiesFlowBalance sol ∧
    I.SatisfiesFlowUB sol ∧ I.SatisfiesFlowLB sol ∧ I.SatisfiesDepotFlow sol ∧
    I.SatisfiesCtsDomains sol ∧ I.SatisfiesDepotBoundary sol ∧ I.SatisfiesSubtourElim sol
lemma StopInstance.isCtsRelaxedFirstStage_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.IsCtsRelaxedFirstStage sol = (I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧
      I.SatisfiesFlowBalance sol ∧ I.SatisfiesFlowUB sol ∧ I.SatisfiesFlowLB sol ∧
      I.SatisfiesDepotFlow sol ∧ I.SatisfiesCtsDomains sol ∧ I.SatisfiesDepotBoundary sol ∧
      I.SatisfiesSubtourElim sol) := by rfl
@[simp, grind =] theorem StopInstance.isCtsRelaxedFirstStage_iff (I : StopInstance V)
    (sol : FirstStageVars V) :
    I.IsCtsRelaxedFirstStage sol ↔ I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧
      I.SatisfiesFlowBalance sol ∧ I.SatisfiesFlowUB sol ∧ I.SatisfiesFlowLB sol ∧
      I.SatisfiesDepotFlow sol ∧ I.SatisfiesCtsDomains sol ∧ I.SatisfiesDepotBoundary sol ∧
      I.SatisfiesSubtourElim sol := by rfl

/-- Extract continuous domain bounds from `IsCtsRelaxedFirstStage`. -/
theorem StopInstance.IsCtsRelaxedFirstStage.satisfiesCtsDomains {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.IsCtsRelaxedFirstStage sol) : I.SatisfiesCtsDomains sol :=
  ((I.isCtsRelaxedFirstStage_iff sol).mp h).2.2.2.2.2.2.1

/-- Every integer chance-relaxed first-stage solution satisfies the continuous CSTOP
relaxation. -/
theorem StopInstance.IsRelaxedFirstStage.isCtsRelaxedFirstStage {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.IsRelaxedFirstStage sol) : I.IsCtsRelaxedFirstStage sol :=
  have h1 := (I.isRelaxedFirstStage_iff sol).mp h
  have hl := (I.isLiteralRelaxedFirstStage_iff sol).mp h1.1
  (I.isCtsRelaxedFirstStage_iff sol).mpr ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1,
    hl.2.2.2.2.1, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.satisfiesCtsDomains, h1.2.1, h1.2.2⟩

/-- Every feasible first-stage STOP solution satisfies the continuous CSTOP relaxation. -/
theorem StopInstance.IsFeasibleFirstStage.isCtsRelaxedFirstStage {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.IsFeasibleFirstStage sol) : I.IsCtsRelaxedFirstStage sol :=
  h.isRelaxedFirstStage.isCtsRelaxedFirstStage
end CstopRelaxation

section SingleRouteProjection
variable {V : Type*}

/-- Single-route projection of a STOP instance obtained by setting `fleetSize := 1`. -/
def StopInstance.singleRouteInstance (I : StopInstance V) : StopInstance V :=
  { I with fleetSize := 1 }
lemma StopInstance.singleRouteInstance_def (I : StopInstance V) :
    I.singleRouteInstance = { I with fleetSize := 1 } := by rfl

@[simp] theorem StopInstance.singleRouteInstance_source (I : StopInstance V) :
    I.singleRouteInstance.source = I.source := by rfl
@[simp] theorem StopInstance.singleRouteInstance_sink (I : StopInstance V) :
    I.singleRouteInstance.sink = I.sink := by rfl
@[simp] theorem StopInstance.singleRouteInstance_profit (I : StopInstance V) :
    I.singleRouteInstance.profit = I.profit := by rfl
@[simp] theorem StopInstance.singleRouteInstance_μ (I : StopInstance V) :
    I.singleRouteInstance.μ = I.μ := by rfl
@[simp] theorem StopInstance.singleRouteInstance_σSq (I : StopInstance V) :
    I.singleRouteInstance.σSq = I.σSq := by rfl
@[simp] theorem StopInstance.singleRouteInstance_Tmax (I : StopInstance V) :
    I.singleRouteInstance.Tmax = I.Tmax := by rfl
@[simp] theorem StopInstance.singleRouteInstance_α (I : StopInstance V) :
    I.singleRouteInstance.α = I.α := by rfl
@[simp] theorem StopInstance.singleRouteInstance_fleetSize (I : StopInstance V) :
    I.singleRouteInstance.fleetSize = 1 := by rfl
@[simp] theorem StopInstance.singleRouteInstance_customers [Fintype V] [DecidableEq V]
    (I : StopInstance V) : I.singleRouteInstance.customers = I.customers := by
  rw [I.singleRouteInstance.customers_def, I.customers_def]; simp
@[simp] theorem StopInstance.singleRouteInstance_customerFinset [DecidableEq V]
    (I : StopInstance V) (w : List V) :
    I.singleRouteInstance.customerFinset w = I.customerFinset w := by
  rw [I.singleRouteInstance.customerFinset_def, I.customerFinset_def]; simp
@[simp] theorem StopInstance.singleRouteInstance_routeOfCustomerPath (I : StopInstance V)
    (w : List V) : I.singleRouteInstance.routeOfCustomerPath w = I.routeOfCustomerPath w := by
  rw [I.singleRouteInstance.routeOfCustomerPath_def, I.routeOfCustomerPath_def]; simp
@[simp] theorem StopInstance.singleRouteInstance_routeMean [DecidableEq V] (I : StopInstance V)
    (r : List V) : I.singleRouteInstance.routeMean r = I.routeMean r := by
  rw [I.singleRouteInstance.routeMean_def, I.routeMean_def, I.singleRouteInstance_μ]
@[simp] theorem StopInstance.singleRouteInstance_routeReliability [Fintype V] [DecidableEq V]
    (I : StopInstance V) (r : List V) : I.singleRouteInstance.routeReliability r =
      I.routeReliability r := by
  rw [I.singleRouteInstance.routeReliability_def, I.routeReliability_def,
    I.singleRouteInstance.arcTravelMeasure_def, I.arcTravelMeasure_def]; simp
@[simp] theorem StopInstance.singleRouteInstance_routeRecourse [Fintype V] [DecidableEq V]
    (I : StopInstance V) (r : List V) :
    I.singleRouteInstance.routeRecourse r = I.routeRecourse r := by
  rw [I.singleRouteInstance.routeRecourse_def, I.routeRecourse_def]; simp
theorem StopInstance.singleRouteInstance_isCustomerPath_iff (I : StopInstance V) (w : List V) :
    I.singleRouteInstance.IsCustomerPath w ↔ I.IsCustomerPath w := by
  rw [I.singleRouteInstance.isCustomerPath_iff, I.isCustomerPath_iff]; simp
theorem StopInstance.singleRouteInstance_isRoute_iff (I : StopInstance V) (r : List V) :
    I.singleRouteInstance.IsRoute r ↔ I.IsRoute r := by
  rw [I.singleRouteInstance.isRoute_def, I.isRoute_def]; simp
theorem StopInstance.singleRouteInstance_isNonEmptyRoute_iff (I : StopInstance V) (r : List V) :
    I.singleRouteInstance.IsNonEmptyRoute r ↔ I.IsNonEmptyRoute r := by
  rw [I.singleRouteInstance.isNonEmptyRoute_def, I.isNonEmptyRoute_def,
    I.singleRouteInstance_isRoute_iff]
theorem StopInstance.singleRouteInstance_meanTriangleIneq_iff (I : StopInstance V) :
    I.singleRouteInstance.MeanTriangleIneq ↔ I.MeanTriangleIneq := by
  rw [I.singleRouteInstance.meanTriangleIneq_def, I.meanTriangleIneq_def, I.singleRouteInstance_μ]
theorem StopInstance.singleRouteInstance_varTriangleIneq_iff (I : StopInstance V) :
    I.singleRouteInstance.VarTriangleIneq ↔ I.VarTriangleIneq := by
  rw [I.singleRouteInstance.varTriangleIneq_def, I.varTriangleIneq_def, I.singleRouteInstance_σSq]

/-- Any non-empty route forms a valid singleton route set in `I.singleRouteInstance`. -/
theorem StopInstance.IsNonEmptyRoute.isValidRouteSet_singleton [DecidableEq V]
    {I : StopInstance V} {r : List V} (hr : I.IsNonEmptyRoute r) :
    I.singleRouteInstance.IsValidRouteSet {r} :=
  (I.singleRouteInstance.isValidRouteSet_iff _).mpr ⟨fun r' hr' ↦
    (I.singleRouteInstance_isNonEmptyRoute_iff r').mpr ((Finset.mem_singleton.mp hr') ▸ hr),
    by simp, by simp⟩

/-- Any route `r ∈ R` of a valid route set `R` forms a valid singleton route set in
`I.singleRouteInstance`. -/
theorem StopInstance.IsValidRouteSet.isValidRouteSet_singleton_of_mem [DecidableEq V]
    {I : StopInstance V} {R : Finset (List V)} (hR : I.IsValidRouteSet R) {r : List V}
    (hr : r ∈ R) : I.singleRouteInstance.IsValidRouteSet {r} :=
  (hR.isNonEmptyRoute hr).isValidRouteSet_singleton

section FiniteProjection
variable [Fintype V] [DecidableEq V]

/-- Reconstructing variables from a non-empty route `r` with `routeMean r ≤ Tmax` yields a
chance-relaxed (hence CSTOP-feasible) solution on `I.singleRouteInstance`. -/
theorem StopInstance.IsNonEmptyRoute.singleRoute_varsOfRouteSet_isRelaxedFirstStage
    {I : StopInstance V} {r : List V} (hr : I.IsNonEmptyRoute r)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) (hmean : I.routeMean r ≤ I.Tmax) :
    let sol₁ := I.singleRouteInstance.varsOfRouteSet {r}
    I.singleRouteInstance.IsRelaxedFirstStage sol₁ ∧
      I.singleRouteInstance.IsCtsRelaxedFirstStage sol₁ ∧
      I.singleRouteInstance.activeRoutes sol₁ = {r} ∧
      ∑ k ∈ I.customers, sol₁.y k = ((I.customerFinset r).card : ℝ) ∧
      I.singleRouteInstance.firstStageRecourse sol₁ = I.routeRecourse r := by
  have hR₁ := hr.isValidRouteSet_singleton
  have hrel₁ := hR₁.isRelaxedFirstStage_varsOfRouteSet hμ_nonneg hμ_diag
    ((I.singleRouteInstance_meanTriangleIneq_iff).mpr hμ_tri)
    (fun r' hr' ↦ by simpa [Finset.mem_singleton.mp hr'] using hmean) (Or.inl (by simp))
  refine ⟨hrel₁, hrel₁.isCtsRelaxedFirstStage, hR₁.activeRoutes_varsOfRouteSet, ?_,
    by rw [hR₁.firstStageRecourse_varsOfRouteSet, I.singleRouteInstance.solutionRecourse_def,
      Finset.sum_singleton, I.singleRouteInstance_routeRecourse]⟩
  rw [Finset.sum_congr rfl fun k _ ↦ show (I.singleRouteInstance.varsOfRouteSet {r}).y k =
      if k ∈ I.customerFinset r then (1 : ℝ) else 0 by simp, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (I.customerFinset_subset_customers r)]
  simp

/-- Every active route of a chance-relaxed solution projects to `I.singleRouteInstance` with
customer count `(I.customerFinset r).card` and recourse `I.routeRecourse r`. -/
theorem StopInstance.IsRelaxedFirstStage.exists_singleRoute_isCtsRelaxedFirstStage
    {I : StopInstance V} {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) {r : List V} (hr : r ∈ I.activeRoutes sol) :
    ∃ sol₁ : FirstStageVars V, I.singleRouteInstance.IsRelaxedFirstStage sol₁ ∧
      I.singleRouteInstance.IsCtsRelaxedFirstStage sol₁ ∧
      ∑ k ∈ I.customers, sol₁.y k = ((I.customerFinset r).card : ℝ) ∧
      I.singleRouteInstance.firstStageRecourse sol₁ = I.routeRecourse r :=
  let ⟨hrel₁, hcts₁, _, hy₁, hrec₁⟩ :=
    ((I.mem_activeRoutes_iff sol).mp hr).1.singleRoute_varsOfRouteSet_isRelaxedFirstStage
      hμ_nonneg hμ_diag hμ_tri (I.routeMean_le_of_relaxedFirstStage hsol hr)
  ⟨_, hrel₁, hcts₁, hy₁, hrec₁⟩
end FiniteProjection
end SingleRouteProjection

/-! ### Section 2: CSTOP Customer and Profit Upper Bounds -/

section CstopUpperBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasible customer-count objective values of the continuous STOP relaxation. -/
def StopInstance.cstopCustomerCountSet (I : StopInstance V) : Set ℝ := {c : ℝ |
  ∃ sol : FirstStageVars V, I.IsCtsRelaxedFirstStage sol ∧ c = ∑ k ∈ I.customers, sol.y k}
@[simp, grind =] theorem StopInstance.mem_cstopCustomerCountSet_iff (I : StopInstance V) {c : ℝ} :
    c ∈ I.cstopCustomerCountSet ↔ ∃ sol : FirstStageVars V,
      I.IsCtsRelaxedFirstStage sol ∧ c = ∑ k ∈ I.customers, sol.y k := by rfl

/-- CSTOP customer upper bound $\text{C}^m_{\text{UB}}$ over the continuous relaxation. -/
noncomputable def StopInstance.cstopCustomerUB (I : StopInstance V) : ℝ :=
  sSup I.cstopCustomerCountSet
lemma StopInstance.cstopCustomerUB_def (I : StopInstance V) :
    I.cstopCustomerUB = sSup I.cstopCustomerCountSet := by rfl
/-- Single-route CSTOP customer upper bound $\text{C}^1_{\text{UB}}$. -/
noncomputable def StopInstance.singleRouteCustomerUB (I : StopInstance V) : ℝ :=
  I.singleRouteInstance.cstopCustomerUB
lemma StopInstance.singleRouteCustomerUB_def (I : StopInstance V) :
    I.singleRouteCustomerUB = I.singleRouteInstance.cstopCustomerUB := by rfl
private lemma cstopCustomerCountSet_le_card (I : StopInstance V) {c : ℝ}
    (hc : c ∈ I.cstopCustomerCountSet) : c ≤ (I.customers.card : ℝ) :=
  let ⟨sol, hcts, h⟩ := (I.mem_cstopCustomerCountSet_iff).mp hc
  h ▸ (Finset.sum_le_sum fun k hk ↦
    (((I.satisfiesCtsDomains_iff sol).mp hcts.satisfiesCtsDomains).1 k hk).2).trans (by simp)

/-- The CSTOP customer-count set is bounded above by `(I.customers.card : ℝ)`. -/
theorem StopInstance.bddAbove_cstopCustomerCountSet (I : StopInstance V) :
    BddAbove I.cstopCustomerCountSet :=
  ⟨(I.customers.card : ℝ), fun _ hc ↦ cstopCustomerCountSet_le_card I hc⟩

/-- The CSTOP customer upper bound is at most `I.customers.card`. -/
theorem StopInstance.cstopCustomerUB_le_card (I : StopInstance V) :
    I.cstopCustomerUB ≤ (I.customers.card : ℝ) :=
  I.cstopCustomerUB_def ▸ sSup_le_of_forall_of_nonneg (Nat.cast_nonneg _)
    fun _ hc ↦ cstopCustomerCountSet_le_card I hc

/-- Nonnegativity of `I.cstopCustomerUB`. -/
theorem StopInstance.cstopCustomerUB_nonneg (I : StopInstance V) : 0 ≤ I.cstopCustomerUB := by
  rw [I.cstopCustomerUB_def]; by_cases hne : I.cstopCustomerCountSet.Nonempty
  · obtain ⟨_, sol, hcts, rfl⟩ := hne
    exact (Finset.sum_nonneg fun k hk ↦ (((I.satisfiesCtsDomains_iff sol).mp
      hcts.satisfiesCtsDomains).1 k hk).1).trans (le_csSup I.bddAbove_cstopCustomerCountSet
      ((I.mem_cstopCustomerCountSet_iff).mpr ⟨sol, hcts, rfl⟩))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- For any integer route flow, `∑ k ∈ I.customers, sol.y k` equals the visited customer count. -/
theorem StopInstance.sum_y_eq_card_visited_customers {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    ∑ k ∈ I.customers, sol.y k = (((I.activeRoutes sol).biUnion I.customerFinset).card : ℝ) := by
  have hfilter : I.customers.filter (fun k ↦ sol.y k = 1) =
      (I.activeRoutes sol).biUnion I.customerFinset := by
    ext k; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hk, hy1⟩ ↦ (hsol.y_eq_one_iff hk).mp hy1, fun ⟨r, hr, hkr⟩ ↦
      ⟨I.customerFinset_subset_customers r hkr,
        (hsol.y_eq_one_iff (I.customerFinset_subset_customers r hkr)).mpr ⟨r, hr, hkr⟩⟩⟩
  rw [← hfilter, Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun k _ ↦ by rcases hsol.y_eq_zero_or_one k with h | h <;> simp [h]

/-- Every CSTOP-feasible solution visits at most `I.cstopCustomerUB` customers. -/
theorem StopInstance.sum_y_le_cstopCustomerUB_of_cts {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsCtsRelaxedFirstStage sol) :
    ∑ k ∈ I.customers, sol.y k ≤ I.cstopCustomerUB :=
  I.cstopCustomerUB_def ▸ le_csSup I.bddAbove_cstopCustomerCountSet
    ((I.mem_cstopCustomerCountSet_iff).mpr ⟨sol, hsol, rfl⟩)

/-- Every chance-relaxed first-stage solution visits at most `I.cstopCustomerUB` customers. -/
theorem StopInstance.sum_y_le_cstopCustomerUB {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) : ∑ k ∈ I.customers, sol.y k ≤ I.cstopCustomerUB :=
  I.sum_y_le_cstopCustomerUB_of_cts hsol.isCtsRelaxedFirstStage

/-- Any non-empty route with `I.routeMean r ≤ I.Tmax` visits at most `I.singleRouteCustomerUB`
customers under nonnegative, zero-depot-diagonal, triangle-inequality arc means. -/
theorem StopInstance.customerFinset_card_le_singleRouteCustomerUB_of_routeMean
    {I : StopInstance V} (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) {r : List V} (hr : I.IsNonEmptyRoute r)
    (hmean : I.routeMean r ≤ I.Tmax) :
    ((I.customerFinset r).card : ℝ) ≤ I.singleRouteCustomerUB := by
  obtain ⟨_, hcts₁, _, hy₁, _⟩ :=
    hr.singleRoute_varsOfRouteSet_isRelaxedFirstStage hμ_nonneg hμ_diag hμ_tri hmean
  rw [I.singleRouteCustomerUB_def, ← hy₁, ← I.singleRouteInstance_customers]
  exact I.singleRouteInstance.sum_y_le_cstopCustomerUB_of_cts hcts₁

/-- Every active route of a chance-relaxed first-stage solution visits at most
`I.singleRouteCustomerUB` customers. -/
theorem StopInstance.customerFinset_card_le_singleRouteCustomerUB {I : StopInstance V}
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol)
    {r : List V} (hr : r ∈ I.activeRoutes sol) :
    ((I.customerFinset r).card : ℝ) ≤ I.singleRouteCustomerUB :=
  I.customerFinset_card_le_singleRouteCustomerUB_of_routeMean hμ_nonneg hμ_diag hμ_tri
    ((I.mem_activeRoutes_iff sol).mp hr).1 (I.routeMean_le_of_relaxedFirstStage hsol hr)

/-- Under continuous domain bounds, the single-customer profit bound is at most
`I.setRecourseUB I.customers`. -/
theorem StopInstance.sum_y_mul_profit_mul_singleCustomerReliability_le_setRecourseUB
    {I : StopInstance V} {sol : FirstStageVars V} (hdom : I.SatisfiesCtsDomains sol) :
    ∑ k ∈ I.customers, sol.y k * I.profit k * I.singleCustomerReliability k ≤
      I.setRecourseUB I.customers := by
  rw [I.setRecourseUB_def]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkc := I.mem_customers_iff.mp hk
  rw [mul_assoc, mul_comm (I.profit k)]; exact mul_le_of_le_one_left
    (mul_nonneg (I.singleCustomerReliability_nonneg k) (I.profit_nonneg k hkc.1 hkc.2))
    (((I.satisfiesCtsDomains_iff sol).mp hdom).1 k hk).2

/-- Feasible objective values `θ` of the CSTOP LP relaxation with single-customer bound. -/
def StopInstance.cstopProfitSet (I : StopInstance V) : Set ℝ :=
  {p : ℝ | ∃ (sol : FirstStageVars V) (θ : ℝ),
    I.IsCtsRelaxedFirstStage sol ∧ I.SatisfiesSingleCustomerProfitBound sol θ ∧ p = θ}
@[simp, grind =] theorem StopInstance.mem_cstopProfitSet_iff (I : StopInstance V) {p : ℝ} :
    p ∈ I.cstopProfitSet ↔ ∃ (sol : FirstStageVars V) (θ : ℝ),
      I.IsCtsRelaxedFirstStage sol ∧ I.SatisfiesSingleCustomerProfitBound sol θ ∧ p = θ := by rfl

/-- CSTOP profit upper bound $\text{P}^m_{\text{UB}}$ maximizing `θ`. -/
noncomputable def StopInstance.cstopProfitUB (I : StopInstance V) : ℝ := sSup I.cstopProfitSet
lemma StopInstance.cstopProfitUB_def (I : StopInstance V) :
    I.cstopProfitUB = sSup I.cstopProfitSet := by rfl
/-- Single-route CSTOP profit upper bound $\text{P}^1_{\text{UB}}$. -/
noncomputable def StopInstance.singleRouteProfitUB (I : StopInstance V) : ℝ :=
  I.singleRouteInstance.cstopProfitUB
lemma StopInstance.singleRouteProfitUB_def (I : StopInstance V) :
    I.singleRouteProfitUB = I.singleRouteInstance.cstopProfitUB := by rfl
private lemma cstopProfitSet_le_setRecourseUB (I : StopInstance V) {p : ℝ}
    (hp : p ∈ I.cstopProfitSet) : p ≤ I.setRecourseUB I.customers :=
  let ⟨_, _, hcts, hbound, hp_eq⟩ := (I.mem_cstopProfitSet_iff).mp hp
  (hp_eq ▸ (I.satisfiesSingleCustomerProfitBound_iff _ _).mp hbound).trans
    (I.sum_y_mul_profit_mul_singleCustomerReliability_le_setRecourseUB hcts.satisfiesCtsDomains)

/-- The CSTOP profit set is bounded above by `I.setRecourseUB I.customers`. -/
theorem StopInstance.bddAbove_cstopProfitSet (I : StopInstance V) : BddAbove I.cstopProfitSet :=
  ⟨I.setRecourseUB I.customers, fun _ hp ↦ cstopProfitSet_le_setRecourseUB I hp⟩

/-- The CSTOP profit upper bound is at most `I.setRecourseUB I.customers`. -/
theorem StopInstance.cstopProfitUB_le_setRecourseUB (I : StopInstance V) :
    I.cstopProfitUB ≤ I.setRecourseUB I.customers :=
  I.cstopProfitUB_def ▸ sSup_le_of_forall_of_nonneg (I.setRecourseUB_nonneg Finset.Subset.rfl)
    fun _ hp ↦ cstopProfitSet_le_setRecourseUB I hp

/-- Nonnegativity of `I.cstopProfitUB`. -/
theorem StopInstance.cstopProfitUB_nonneg (I : StopInstance V) : 0 ≤ I.cstopProfitUB := by
  rw [I.cstopProfitUB_def]; by_cases hne : I.cstopProfitSet.Nonempty
  · obtain ⟨_, sol, _, hcts, _, _⟩ := hne
    exact le_csSup I.bddAbove_cstopProfitSet ((I.mem_cstopProfitSet_iff).mpr ⟨sol, 0, hcts,
      (I.satisfiesSingleCustomerProfitBound_iff sol 0).mpr <| Finset.sum_nonneg fun k hk ↦
        let hkc := I.mem_customers_iff.mp hk
        mul_nonneg (mul_nonneg (((I.satisfiesCtsDomains_iff sol).mp hcts.satisfiesCtsDomains).1
          k hk).1 (I.profit_nonneg k hkc.1 hkc.2)) (I.singleCustomerReliability_nonneg k), rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Under both triangle inequalities, every relaxed solution has recourse ≤ `I.cstopProfitUB`. -/
theorem StopInstance.firstStageRecourse_le_cstopProfitUB {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) : I.firstStageRecourse sol ≤ I.cstopProfitUB :=
  I.cstopProfitUB_def ▸ le_csSup I.bddAbove_cstopProfitSet ((I.mem_cstopProfitSet_iff).mpr
    ⟨sol, I.firstStageRecourse sol, hsol.isCtsRelaxedFirstStage,
      I.singleCustomerProfitBound_valid_of_relaxedFirstStage hμ hσ hsol, rfl⟩)

/-- Under both triangle inequalities and expectation admissibility, every non-empty route with
reliability at least `1 / 2` has recourse at most `I.singleRouteProfitUB`. -/
theorem StopInstance.routeRecourse_le_singleRouteProfitUB {I : StopInstance V}
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V}
    (hr : I.IsNonEmptyRoute r) (hrel : 1 / 2 ≤ I.routeReliability r) :
    I.routeRecourse r ≤ I.singleRouteProfitUB := by
  obtain ⟨hrel₁, _, _, _, hrec₁⟩ := hr.singleRoute_varsOfRouteSet_isRelaxedFirstStage hμ_nonneg
    hμ_diag hμ ((I.half_le_routeReliability_iff_routeMean_le r).mp hrel)
  exact I.singleRouteProfitUB_def ▸ hrec₁ ▸
    I.singleRouteInstance.firstStageRecourse_le_cstopProfitUB
      ((I.singleRouteInstance_meanTriangleIneq_iff).mpr hμ)
      ((I.singleRouteInstance_varTriangleIneq_iff).mpr hσ) hrel₁

/-- Every active route of a chance-relaxed solution has recourse ≤ `I.singleRouteProfitUB`. -/
theorem StopInstance.routeRecourse_le_singleRouteProfitUB_of_relaxedFirstStage
    {I : StopInstance V} (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) {r : List V} (hr : r ∈ I.activeRoutes sol) :
    I.routeRecourse r ≤ I.singleRouteProfitUB :=
  I.routeRecourse_le_singleRouteProfitUB hμ_nonneg hμ_diag hμ hσ
    ((I.mem_activeRoutes_iff sol).mp hr).1
    (I.routeReliability_ge_half_of_relaxedFirstStage hsol hr)
end CstopUpperBounds

/-! ### Section 3: Valid Inequalities -/

section ValidInequalities

/-- Solution-based profit upper-bound valid inequality $\theta \le \text{P}^m_{\text{UB}}$. -/
def StopInstance.SatisfiesSolutionProfitUB (PmUB θ : ℝ) : Prop := θ ≤ PmUB
lemma StopInstance.satisfiesSolutionProfitUB_def (PmUB θ : ℝ) :
    StopInstance.SatisfiesSolutionProfitUB PmUB θ = (θ ≤ PmUB) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesSolutionProfitUB_iff (PmUB θ : ℝ) :
    StopInstance.SatisfiesSolutionProfitUB PmUB θ ↔ θ ≤ PmUB := by rfl

section InstanceValidIneqs
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Route-based single-customer expected profit upper-bound valid inequality. -/
def StopInstance.SatisfiesRouteSingleCustomerUB (I : StopInstance V) (sol : FirstStageVars V)
    (ω : V → ℝ) : Prop := ∑ k ∈ I.customers, ω k ≤
  ∑ k ∈ I.customers, sol.y k * I.profit k * I.singleCustomerReliability k
lemma StopInstance.satisfiesRouteSingleCustomerUB_def (I : StopInstance V)
    (sol : FirstStageVars V) (ω : V → ℝ) : I.SatisfiesRouteSingleCustomerUB sol ω =
  (∑ k ∈ I.customers, ω k ≤
    ∑ k ∈ I.customers, sol.y k * I.profit k * I.singleCustomerReliability k) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesRouteSingleCustomerUB_iff (I : StopInstance V)
    (sol : FirstStageVars V) (ω : V → ℝ) : I.SatisfiesRouteSingleCustomerUB sol ω ↔
  ∑ k ∈ I.customers, ω k ≤
    ∑ k ∈ I.customers, sol.y k * I.profit k * I.singleCustomerReliability k := by rfl

/-- Route-based global profit upper-bound valid inequality
$\sum_{k \in \hat{N}} \omega_k \le \text{P}^m_{\text{UB}}$. -/
def StopInstance.SatisfiesRouteProfitUB (I : StopInstance V) (PmUB : ℝ) (ω : V → ℝ) : Prop :=
  ∑ k ∈ I.customers, ω k ≤ PmUB
lemma StopInstance.satisfiesRouteProfitUB_def (I : StopInstance V) (PmUB : ℝ) (ω : V → ℝ) :
    I.SatisfiesRouteProfitUB PmUB ω = (∑ k ∈ I.customers, ω k ≤ PmUB) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesRouteProfitUB_iff (I : StopInstance V) (PmUB : ℝ)
    (ω : V → ℝ) : I.SatisfiesRouteProfitUB PmUB ω ↔ ∑ k ∈ I.customers, ω k ≤ PmUB := by rfl

/-- Customer-based global profit upper-bound valid inequality
$\sum_{k \in \hat{N}} \lambda_k \le \text{P}^m_{\text{UB}}$. -/
def StopInstance.SatisfiesCustomerProfitUB (I : StopInstance V) (PmUB : ℝ) (lam : V → ℝ) : Prop :=
  ∑ k ∈ I.customers, lam k ≤ PmUB
lemma StopInstance.satisfiesCustomerProfitUB_def (I : StopInstance V) (PmUB : ℝ) (lam : V → ℝ) :
    I.SatisfiesCustomerProfitUB PmUB lam = (∑ k ∈ I.customers, lam k ≤ PmUB) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesCustomerProfitUB_iff (I : StopInstance V)
    (PmUB : ℝ) (lam : V → ℝ) :
    I.SatisfiesCustomerProfitUB PmUB lam ↔ ∑ k ∈ I.customers, lam k ≤ PmUB := by rfl

/-- First-stage customer-count upper-bound valid inequality
$\sum_{k \in \hat{N}} y_k \le \text{C}^m_{\text{UB}}$. -/
def StopInstance.SatisfiesCustomerCountUB (I : StopInstance V) (CmUB : ℝ)
    (sol : FirstStageVars V) : Prop := ∑ k ∈ I.customers, sol.y k ≤ CmUB
lemma StopInstance.satisfiesCustomerCountUB_def (I : StopInstance V) (CmUB : ℝ)
    (sol : FirstStageVars V) :
    I.SatisfiesCustomerCountUB CmUB sol = (∑ k ∈ I.customers, sol.y k ≤ CmUB) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesCustomerCountUB_iff (I : StopInstance V) (CmUB : ℝ)
    (sol : FirstStageVars V) :
    I.SatisfiesCustomerCountUB CmUB sol ↔ ∑ k ∈ I.customers, sol.y k ≤ CmUB := by rfl

/-- Validity of `SatisfiesRouteSingleCustomerUB` for canonical route variables when active routes
have reliability at least `1 / 2`. -/
theorem StopInstance.canonicalRouteVars_satisfiesRouteSingleCustomerUB {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol)
    (hrel : ∀ r ∈ I.activeRoutes sol, 1 / 2 ≤ I.routeReliability r) :
    I.SatisfiesRouteSingleCustomerUB sol (I.canonicalRouteVars sol) :=
  (I.satisfiesRouteSingleCustomerUB_iff _ _).mpr <| (I.sum_canonicalRouteVars_eq sol).symm ▸
    (I.satisfiesSingleCustomerProfitBound_iff _ _).mp
      (I.singleCustomerProfitBound_valid hμ hσ hsol hrel)

/-- Validity of `SatisfiesRouteSingleCustomerUB` for canonical route vars (relaxed first stage). -/
theorem StopInstance.canonicalRouteVars_satisfiesRouteSingleCustomerUB_of_relaxedFirstStage
    {I : StopInstance V} (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq)
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol) :
    I.SatisfiesRouteSingleCustomerUB sol (I.canonicalRouteVars sol) :=
  I.canonicalRouteVars_satisfiesRouteSingleCustomerUB hμ hσ hsol.isIntegerRouteFlow
    fun _ hr ↦ I.routeReliability_ge_half_of_relaxedFirstStage hsol hr

/-- Validity of `SatisfiesRouteSingleCustomerUB` for canonical route vars when `1 / 2 ≤ I.α`. -/
theorem StopInstance.canonicalRouteVars_satisfiesRouteSingleCustomerUB_of_chanceConstraints
    {I : StopInstance V} (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α)
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    (hcc : I.SatisfiesChanceConstraints sol) :
    I.SatisfiesRouteSingleCustomerUB sol (I.canonicalRouteVars sol) :=
  I.canonicalRouteVars_satisfiesRouteSingleCustomerUB hμ hσ hsol fun r hr ↦
    hα.trans ((I.isFeasibleRoute_iff).mp ((I.satisfiesChanceConstraints_iff sol).mp hcc r hr)).2

/-- Validity of `SatisfiesRouteProfitUB` when `I.firstStageRecourse sol ≤ PmUB`. -/
theorem StopInstance.canonicalRouteVars_satisfiesRouteProfitUB {I : StopInstance V} {PmUB : ℝ}
    {sol : FirstStageVars V} (hPm : I.firstStageRecourse sol ≤ PmUB) :
    I.SatisfiesRouteProfitUB PmUB (I.canonicalRouteVars sol) :=
  (I.satisfiesRouteProfitUB_iff PmUB _).mpr <| (I.sum_canonicalRouteVars_eq sol).symm ▸ hPm

/-- Validity of `SatisfiesCustomerProfitUB` when `I.firstStageRecourse sol ≤ PmUB`. -/
theorem StopInstance.canonicalCustomerVars_satisfiesCustomerProfitUB {I : StopInstance V}
    {PmUB : ℝ} {sol : FirstStageVars V} (hPm : I.firstStageRecourse sol ≤ PmUB) :
    I.SatisfiesCustomerProfitUB PmUB (I.canonicalCustomerVars sol) :=
  (I.satisfiesCustomerProfitUB_iff PmUB _).mpr <| (I.sum_canonicalCustomerVars_eq sol).symm ▸ hPm

/-- Joint validity of all five valid inequalities for any chance-relaxed first-stage solution
under the CSTOP upper bounds `I.cstopProfitUB` and `I.cstopCustomerUB`. -/
theorem StopInstance.IsRelaxedFirstStage.satisfiesAllValidIneqs_cstop {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) :
    StopInstance.SatisfiesSolutionProfitUB I.cstopProfitUB (I.firstStageRecourse sol) ∧
      I.SatisfiesRouteSingleCustomerUB sol (I.canonicalRouteVars sol) ∧
      I.SatisfiesRouteProfitUB I.cstopProfitUB (I.canonicalRouteVars sol) ∧
      I.SatisfiesCustomerProfitUB I.cstopProfitUB (I.canonicalCustomerVars sol) ∧
      I.SatisfiesCustomerCountUB I.cstopCustomerUB sol :=
  have hPm := I.firstStageRecourse_le_cstopProfitUB hμ hσ hsol
  ⟨hPm, I.canonicalRouteVars_satisfiesRouteSingleCustomerUB_of_relaxedFirstStage hμ hσ hsol,
    I.canonicalRouteVars_satisfiesRouteProfitUB hPm,
    I.canonicalCustomerVars_satisfiesCustomerProfitUB hPm, I.sum_y_le_cstopCustomerUB hsol⟩
end InstanceValidIneqs

/-! #### Non-Redundancy of `SatisfiesRouteSingleCustomerUB` Given `SatisfiesRouteVarBound` -/

section NonRedundancy
private noncomputable def nonRedundantRouteUBInstance : StopInstance (Fin 4) where
  source := 0; sink := 3; source_ne_sink := by decide
  profit k := if k = 1 then 1 else if k = 2 then 10 else 0
  profit_nonneg _ _ _ := by split_ifs <;> norm_num
  μ u v := |(u.1 : ℝ) - (v.1 : ℝ)|; σSq _ _ := 0; Tmax := 3; α := 1 / 2; fleetSize := 1

private lemma nonRedundantRouteUB_tri :
    let I := nonRedundantRouteUBInstance
    I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧
      (∀ e ∈ fullArcFinset (Fin 4), 0 ≤ I.μ e.1 e.2) ∧
      (I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0) :=
  ⟨by rw [nonRedundantRouteUBInstance.meanTriangleIneq_def]; intro i j k _ _ _
      simpa [nonRedundantRouteUBInstance] using abs_sub_le (i.1 : ℝ) (j.1 : ℝ) (k.1 : ℝ),
    by rw [nonRedundantRouteUBInstance.varTriangleIneq_def]; intro _ _ _ _ _ _
       simp [nonRedundantRouteUBInstance],
    fun _ _ ↦ abs_nonneg _, by simp [nonRedundantRouteUBInstance]⟩

private lemma nonRedundantRouteUB_route_props (k : Fin 4) (hk : k = 1 ∨ k = 2) :
    let I := nonRedundantRouteUBInstance
    I.IsNonEmptyRoute [0, k, 3] ∧ I.customerFinset [0, k, 3] = {k} ∧
      I.routeReliability [0, k, 3] = 1 ∧ I.routeRecourse [0, k, 3] = I.profit k ∧
      I.IsValidRouteSet {[0, k, 3]} ∧
      I.IsFeasibleFirstStage (I.varsOfRouteSet {[0, k, 3]}) ∧
      I.firstStageRecourse (I.varsOfRouteSet {[0, k, 3]}) = I.profit k := by
  dsimp only; let I := nonRedundantRouteUBInstance
  obtain ⟨hμ, _, hμ_nonneg, hμ_diag⟩ := nonRedundantRouteUB_tri
  have hne : I.IsNonEmptyRoute [0, k, 3] := by
    rw [I.isNonEmptyRoute_iff, I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    rcases hk with rfl | rfl <;> exact ⟨⟨by decide, by decide, rfl, rfl⟩, by decide⟩
  have hcf : I.customerFinset [0, k, 3] = {k} := by
    rcases hk with rfl | rfl <;> (ext x; fin_cases x <;> simp [I, nonRedundantRouteUBInstance])
  have hmean : I.routeMean [0, k, 3] = 3 := by
    rcases hk with rfl | rfl <;> (
      rw [I.routeMean_eq_list_sum (by decide)]
      simp [I, nonRedundantRouteUBInstance, arcList_cons_cons, arcList_singleton]; norm_num)
  have hvar : I.routeVar [0, k, 3] = 0 := by
    rcases hk with rfl | rfl <;> (
      rw [I.routeVar_eq_list_sum (by decide)]
      simp [I, nonRedundantRouteUBInstance, arcList_cons_cons, arcList_singleton])
  have hrel : I.routeReliability [0, k, 3] = 1 := by
    rw [I.routeReliability_eq_of_var_eq_zero hvar, hmean]; simp [I, nonRedundantRouteUBInstance]
  have hrec : I.routeRecourse [0, k, 3] = I.profit k := by
    rw [I.routeRecourse_def, hrel, hcf, Finset.sum_singleton, one_mul]
  have hR : I.IsValidRouteSet {[0, k, 3]} := (I.isValidRouteSet_iff _).mpr ⟨fun _ hr' ↦
    (Finset.mem_singleton.mp hr') ▸ hne, by simp, by simp [I, nonRedundantRouteUBInstance]⟩
  refine ⟨hne, hcf, hrel, hrec, hR, hR.isFeasibleFirstStage_varsOfRouteSet hμ_nonneg hμ_diag hμ
    (fun _ hr' ↦ (Finset.mem_singleton.mp hr') ▸ (I.isFeasibleRoute_iff).mpr
      ⟨(I.isNonEmptyRoute_iff.mp hne).1,
        by rw [hrel]; dsimp [I, nonRedundantRouteUBInstance]; norm_num⟩)
    le_rfl (Or.inl (by simp [I, nonRedundantRouteUBInstance])), by
    rw [hR.firstStageRecourse_varsOfRouteSet, I.solutionRecourse_def, Finset.sum_singleton, hrec]⟩

/-- Non-redundancy witness on `Fin 4`: under both triangle inequalities, `1 / 2 ≤ I.α`, and
exact CSTOP bounds, `SatisfiesRouteVarBound` (`\eqref{single_customer_bound1}`) and
`SatisfiesRouteProfitUB` do not imply `SatisfiesRouteSingleCustomerUB`. -/
theorem StopInstance.exists_routeVarBound_not_routeSingleCustomerUB :
    ∃ (I : StopInstance (Fin 4)) (sol : FirstStageVars (Fin 4)) (ω : Fin 4 → ℝ),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 ≤ I.α ∧ I.IsFeasibleFirstStage sol ∧
        I.SatisfiesRouteVarBound I.singleRouteProfitUB sol ω ∧
        I.SatisfiesRouteProfitUB I.cstopProfitUB ω ∧
        ¬ I.SatisfiesRouteSingleCustomerUB sol ω := by
  let I := nonRedundantRouteUBInstance; let r₁ : List (Fin 4) := [0, 1, 3]
  let r₂ : List (Fin 4) := [0, 2, 3]; let sol := I.varsOfRouteSet {r₁}
  let ω : Fin 4 → ℝ := fun k ↦ if k = 1 then 10 else 0
  obtain ⟨hμ, hσ, hμ_nonneg, hμ_diag⟩ := nonRedundantRouteUB_tri
  obtain ⟨_, hcf₁, hrel₁, _, hR₁, hfeas, _⟩ := nonRedundantRouteUB_route_props 1 (Or.inl rfl)
  obtain ⟨hr₂_ne, _, hrel₂, hrec₂, _, hfeas₂, hsol_rec₂⟩ :=
    nonRedundantRouteUB_route_props 2 (Or.inr rfl)
  have hcust_eq : I.customers = {1, 2} := by
    ext k; fin_cases k <;> simp [I, nonRedundantRouteUBInstance]
  have hy1 : sol.y 1 = 1 := I.varsOfRouteSet_y _ _ ▸ ite_eq_left_iff.mpr fun h ↦
    absurd ⟨r₁, Finset.mem_singleton_self r₁, by rw [hcf₁]; simp⟩ h
  have hy2 : sol.y 2 = 0 := I.varsOfRouteSet_y _ _ ▸ ite_eq_right_iff.mpr fun ⟨r, hr, hkr⟩ ↦ by
    rw [Finset.mem_singleton.mp hr, hcf₁] at hkr; simp at hkr
  have hscr1 : I.singleCustomerReliability 1 = 1 := by
    rw [I.singleCustomerReliability_def, show I.routeOfCustomerPath ([1] : List (Fin 4)) = r₁ by
      rw [I.routeOfCustomerPath_def]; decide, hrel₁]
  refine ⟨I, sol, ω, hμ, hσ, le_rfl, hfeas, ?_, ?_, ?_⟩
  · rw [I.satisfiesRouteVarBound_iff]; intro k hk
    rw [hcust_eq, Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl
    · have hx01 : sol.x (0, 1) = 1 :=
        hR₁.varsOfRouteSet_x_of_mem (Finset.mem_singleton_self r₁) (by simp [r₁])
      have h10 : (10 : ℝ) ≤ I.singleRouteProfitUB :=
        (show I.routeRecourse r₂ = 10 by simpa [I, nonRedundantRouteUBInstance] using hrec₂) ▸
          I.routeRecourse_le_singleRouteProfitUB hμ_nonneg hμ_diag hμ hσ hr₂_ne
            (by rw [hrel₂]; norm_num)
      have hsrc : I.source = 0 := rfl
      simpa [ω, hsrc, hx01] using h10
    · have hx02 : sol.x (0, 2) = 0 := I.varsOfRouteSet_x_eq_zero_of_notMem {r₁} (by decide)
        fun r hr he ↦ by rw [Finset.mem_singleton] at hr; subst hr; simp [r₁] at he
      simp [ω, I, nonRedundantRouteUBInstance, hx02]
  · rw [I.satisfiesRouteProfitUB_iff, hcust_eq, Finset.sum_pair (by decide)]
    simpa [ω] using (show I.firstStageRecourse (I.varsOfRouteSet {r₂}) = 10 by
      simpa [I, nonRedundantRouteUBInstance] using hsol_rec₂) ▸
      I.firstStageRecourse_le_cstopProfitUB hμ hσ hfeas₂.isRelaxedFirstStage
  · rw [I.satisfiesRouteSingleCustomerUB_iff, hcust_eq, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp only [ω, ↓reduceIte, show (2 : Fin 4) ≠ 1 by decide, add_zero, hy1, one_mul, hscr1,
      hy2, zero_mul]; dsimp [I, nonRedundantRouteUBInstance]; norm_num
end NonRedundancy
end ValidInequalities

/-! ### Section 4: Iterative CSTOP Bound-Update Soundness (`cstopBoundStep_sound`) -/

section IterativeCstop
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Tuple `(P1, Pm, C1, Cm)` of single-route and multi-route profit and customer upper bounds. -/
@[ext] structure CstopBounds where
  /-- Single-route profit upper bound $\text{P}^1_{\text{UB}}$. -/ p1 : ℝ
  /-- Multi-route profit upper bound $\text{P}^m_{\text{UB}}$. -/ pm : ℝ
  /-- Single-route customer-count upper bound $\text{C}^1_{\text{UB}}$. -/ c1 : ℝ
  /-- Multi-route customer-count upper bound $\text{C}^m_{\text{UB}}$. -/ cm : ℝ

/-- Validity of `CstopBounds` for `I`: upper bounds every feasible route and solution. -/
def StopInstance.IsValidCstopBounds (I : StopInstance V) (b : CstopBounds) : Prop :=
  (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeRecourse r ≤ b.p1) ∧
  (∀ sol, I.IsFeasibleFirstStage sol → I.firstStageRecourse sol ≤ b.pm) ∧
  (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → ((I.customerFinset r).card : ℝ) ≤ b.c1) ∧
  (∀ sol, I.IsFeasibleFirstStage sol → ∑ k ∈ I.customers, sol.y k ≤ b.cm)
lemma StopInstance.isValidCstopBounds_def (I : StopInstance V) (b : CstopBounds) :
    I.IsValidCstopBounds b =
  ((∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeRecourse r ≤ b.p1) ∧
  (∀ sol, I.IsFeasibleFirstStage sol → I.firstStageRecourse sol ≤ b.pm) ∧
  (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → ((I.customerFinset r).card : ℝ) ≤ b.c1) ∧
  (∀ sol, I.IsFeasibleFirstStage sol → ∑ k ∈ I.customers, sol.y k ≤ b.cm)) := by rfl
@[simp, grind =] theorem StopInstance.isValidCstopBounds_iff (I : StopInstance V)
    (b : CstopBounds) : I.IsValidCstopBounds b ↔
  (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeRecourse r ≤ b.p1) ∧
  (∀ sol, I.IsFeasibleFirstStage sol → I.firstStageRecourse sol ≤ b.pm) ∧
  (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → ((I.customerFinset r).card : ℝ) ≤ b.c1) ∧
  (∀ sol, I.IsFeasibleFirstStage sol → ∑ k ∈ I.customers, sol.y k ≤ b.cm) := by rfl

/-- Initial CSTOP bounds computed from the uncoupled continuous relaxations. -/
noncomputable def StopInstance.cstopInitBounds (I : StopInstance V) : CstopBounds :=
  ⟨I.singleRouteProfitUB, I.cstopProfitUB, I.singleRouteCustomerUB, I.cstopCustomerUB⟩
lemma StopInstance.cstopInitBounds_def (I : StopInstance V) : I.cstopInitBounds =
  ⟨I.singleRouteProfitUB, I.cstopProfitUB, I.singleRouteCustomerUB, I.cstopCustomerUB⟩ := by rfl

/-- Nonnegativity of all four components of `I.cstopInitBounds`. -/
theorem StopInstance.cstopInitBounds_nonneg (I : StopInstance V) :
    0 ≤ I.cstopInitBounds.p1 ∧ 0 ≤ I.cstopInitBounds.pm ∧
      0 ≤ I.cstopInitBounds.c1 ∧ 0 ≤ I.cstopInitBounds.cm :=
  ⟨I.singleRouteInstance.cstopProfitUB_nonneg, I.cstopProfitUB_nonneg,
    I.singleRouteInstance.cstopCustomerUB_nonneg, I.cstopCustomerUB_nonneg⟩

/-- Soundness of the initial CSTOP bounds under triangle inequalities, `1 / 2 ≤ I.α`, and
nonnegative zero-depot-diagonal expectations. -/
theorem StopInstance.cstopInitBounds_valid {I : StopInstance V}
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α) :
    I.IsValidCstopBounds I.cstopInitBounds :=
  ⟨fun _ hne hf ↦ I.routeRecourse_le_singleRouteProfitUB hμ_nonneg hμ_diag hμ hσ hne
      (hα.trans ((I.isFeasibleRoute_iff).mp hf).2),
    fun _ hsol ↦ I.firstStageRecourse_le_cstopProfitUB hμ hσ hsol.isRelaxedFirstStage,
    fun r hne hf ↦ I.customerFinset_card_le_singleRouteCustomerUB_of_routeMean hμ_nonneg hμ_diag
      hμ hne ((I.half_le_routeReliability_iff_routeMean_le r).mp
        (hα.trans ((I.isFeasibleRoute_iff).mp hf).2)),
    fun _ hsol ↦ I.sum_y_le_cstopCustomerUB hsol.isRelaxedFirstStage⟩

/-- Feasible customer-count objective values of the bounded CSTOP relaxation. -/
def StopInstance.boundedCstopCustomerSet (J : StopInstance V) (Cm : ℝ) : Set ℝ :=
  {c : ℝ | ∃ sol : FirstStageVars V, J.IsCtsRelaxedFirstStage sol ∧
    J.SatisfiesCustomerCountUB Cm sol ∧ c = ∑ k ∈ J.customers, sol.y k}
@[simp, grind =] theorem StopInstance.mem_boundedCstopCustomerSet_iff (J : StopInstance V)
    (Cm c : ℝ) : c ∈ J.boundedCstopCustomerSet Cm ↔ ∃ sol : FirstStageVars V,
      J.IsCtsRelaxedFirstStage sol ∧ J.SatisfiesCustomerCountUB Cm sol ∧
        c = ∑ k ∈ J.customers, sol.y k := by rfl
private lemma mem_boundedCstopCustomerSet_imp {J : StopInstance V} {Cm c : ℝ}
    (hc : c ∈ J.boundedCstopCustomerSet Cm) : c ≤ Cm ∧ c ∈ J.cstopCustomerCountSet :=
  let ⟨sol, hcts, hcm, h⟩ := (J.mem_boundedCstopCustomerSet_iff Cm c).mp hc
  ⟨h ▸ hcm, (J.mem_cstopCustomerCountSet_iff).mpr ⟨sol, hcts, h⟩⟩

/-- Boundedness above of `J.boundedCstopCustomerSet Cm`. -/
theorem StopInstance.bddAbove_boundedCstopCustomerSet (J : StopInstance V) (Cm : ℝ) :
    BddAbove (J.boundedCstopCustomerSet Cm) :=
  ⟨Cm, fun _ hc ↦ (mem_boundedCstopCustomerSet_imp hc).1⟩

/-- Feasible profit values `θ` of bounded CSTOP with valid inequalities and separated cuts. -/
def StopInstance.boundedCstopProfitSet (J : StopInstance V) (P1 Pm Cm : ℝ)
    (solCuts : Finset (FirstStageVars V)) (routeCuts pathCuts : Finset (List V)) : Set ℝ :=
  {p : ℝ | ∃ (sol : FirstStageVars V) (θ : ℝ) (ω lam : V → ℝ), J.IsCtsRelaxedFirstStage sol ∧
    J.SatisfiesCustomerCountUB Cm sol ∧ J.SatisfiesSingleCustomerProfitBound sol θ ∧
    StopInstance.SatisfiesSolutionProfitUB Pm θ ∧
    (∀ s ∈ solCuts, J.SatisfiesRepairedSolutionOptCut Pm s sol θ) ∧
    J.SatisfiesRouteVarBound P1 sol ω ∧ J.SatisfiesRouteSingleCustomerUB sol ω ∧
    J.SatisfiesRouteProfitUB Pm ω ∧ (∀ r ∈ routeCuts, J.SatisfiesRouteOptCut P1 r sol ω) ∧
    J.SatisfiesCustomerVarBound sol lam ∧ J.SatisfiesCustomerProfitUB Pm lam ∧
    (∀ w ∈ pathCuts, J.SatisfiesCustomerOptCut w sol lam) ∧
    θ = ∑ k ∈ J.customers, ω k ∧ θ = ∑ k ∈ J.customers, lam k ∧ p = θ}
lemma StopInstance.boundedCstopProfitSet_def (J : StopInstance V) (P1 Pm Cm : ℝ)
    (solCuts : Finset (FirstStageVars V)) (routeCuts pathCuts : Finset (List V)) :
    J.boundedCstopProfitSet P1 Pm Cm solCuts routeCuts pathCuts =
  {p : ℝ | ∃ (sol : FirstStageVars V) (θ : ℝ) (ω lam : V → ℝ), J.IsCtsRelaxedFirstStage sol ∧
    J.SatisfiesCustomerCountUB Cm sol ∧ J.SatisfiesSingleCustomerProfitBound sol θ ∧
    StopInstance.SatisfiesSolutionProfitUB Pm θ ∧
    (∀ s ∈ solCuts, J.SatisfiesRepairedSolutionOptCut Pm s sol θ) ∧
    J.SatisfiesRouteVarBound P1 sol ω ∧ J.SatisfiesRouteSingleCustomerUB sol ω ∧
    J.SatisfiesRouteProfitUB Pm ω ∧ (∀ r ∈ routeCuts, J.SatisfiesRouteOptCut P1 r sol ω) ∧
    J.SatisfiesCustomerVarBound sol lam ∧ J.SatisfiesCustomerProfitUB Pm lam ∧
    (∀ w ∈ pathCuts, J.SatisfiesCustomerOptCut w sol lam) ∧
    θ = ∑ k ∈ J.customers, ω k ∧ θ = ∑ k ∈ J.customers, lam k ∧ p = θ} := by rfl
private lemma mem_boundedCstopProfitSet_imp {J : StopInstance V} {P1 Pm Cm : ℝ}
    {solCuts : Finset (FirstStageVars V)} {routeCuts pathCuts : Finset (List V)} {p : ℝ}
    (hp : p ∈ J.boundedCstopProfitSet P1 Pm Cm solCuts routeCuts pathCuts) :
    p ≤ Pm ∧ p ∈ J.cstopProfitSet :=
  let ⟨sol, θ, _, _, hcts, _, hsb, hpm, _, _, _, _, _, _, _, _, _, _, hp_eq⟩ := hp
  ⟨hp_eq ▸ hpm, (J.mem_cstopProfitSet_iff).mpr ⟨sol, θ, hcts, hsb, hp_eq⟩⟩

/-- Boundedness above of `J.boundedCstopProfitSet P1 Pm Cm solCuts routeCuts pathCuts`. -/
theorem StopInstance.bddAbove_boundedCstopProfitSet (J : StopInstance V) (P1 Pm Cm : ℝ)
    (solCuts : Finset (FirstStageVars V)) (routeCuts pathCuts : Finset (List V)) :
    BddAbove (J.boundedCstopProfitSet P1 Pm Cm solCuts routeCuts pathCuts) :=
  ⟨Pm, fun _ hp ↦ (mem_boundedCstopProfitSet_imp hp).1⟩

/-- One iterative CSTOP bound-update step producing updated `(P1', Pm', C1', Cm')`. -/
noncomputable def StopInstance.cstopBoundStep (I : StopInstance V) (b : CstopBounds)
    (solCuts : Finset (FirstStageVars V)) (routeCuts pathCuts : Finset (List V))
    (solCuts₁ : Finset (FirstStageVars V)) (routeCuts₁ pathCuts₁ : Finset (List V)) :
    CstopBounds :=
  ⟨sSup (I.singleRouteInstance.boundedCstopProfitSet b.p1 b.p1 b.c1 solCuts₁ routeCuts₁
      pathCuts₁), sSup (I.boundedCstopProfitSet b.p1 b.pm b.cm solCuts routeCuts pathCuts),
    sSup (I.singleRouteInstance.boundedCstopCustomerSet b.c1),
    sSup (I.boundedCstopCustomerSet b.cm)⟩
lemma StopInstance.cstopBoundStep_def (I : StopInstance V) (b : CstopBounds)
    (solCuts : Finset (FirstStageVars V)) (routeCuts pathCuts : Finset (List V))
    (solCuts₁ : Finset (FirstStageVars V)) (routeCuts₁ pathCuts₁ : Finset (List V)) :
    I.cstopBoundStep b solCuts routeCuts pathCuts solCuts₁ routeCuts₁ pathCuts₁ =
  ⟨sSup (I.singleRouteInstance.boundedCstopProfitSet b.p1 b.p1 b.c1 solCuts₁ routeCuts₁
      pathCuts₁), sSup (I.boundedCstopProfitSet b.p1 b.pm b.cm solCuts routeCuts pathCuts),
    sSup (I.singleRouteInstance.boundedCstopCustomerSet b.c1),
    sSup (I.boundedCstopCustomerSet b.cm)⟩ := by rfl
private lemma relaxedFirstStage_mem_boundedCstopProfitSet {J : StopInstance V}
    (hμ : J.MeanTriangleIneq) (hσ : J.VarTriangleIneq) (P1 Pm Cm : ℝ)
    {solCuts : Finset (FirstStageVars V)} {routeCuts pathCuts : Finset (List V)}
    (hsolCuts : ∀ s ∈ solCuts, J.IsIntegerRouteFlow s ∧ J.firstStageRecourse s ≤ Pm)
    (hrouteCuts : ∀ r ∈ routeCuts, J.IsNonEmptyRoute r ∧ J.routeRecourse r ≤ P1)
    (hpathCuts : ∀ w ∈ pathCuts,
      J.IsCustomerPath w ∧ 1 / 2 ≤ J.routeReliability (J.routeOfCustomerPath w))
    {sol : FirstStageVars V} (hsol : J.IsRelaxedFirstStage sol)
    (hP1 : ∀ r ∈ J.activeRoutes sol, J.routeRecourse r ≤ P1)
    (hPm : J.firstStageRecourse sol ≤ Pm) (hCm : ∑ k ∈ J.customers, sol.y k ≤ Cm) :
    J.firstStageRecourse sol ∈ J.boundedCstopProfitSet P1 Pm Cm solCuts routeCuts pathCuts :=
  ⟨sol, J.firstStageRecourse sol, J.canonicalRouteVars sol, J.canonicalCustomerVars sol,
    hsol.isCtsRelaxedFirstStage, hCm,
    J.singleCustomerProfitBound_valid_of_relaxedFirstStage hμ hσ hsol, hPm,
    fun s hs ↦ J.repairedSolutionOptCut_valid (hsolCuts s hs).1 (hsolCuts s hs).2
      hsol.isIntegerRouteFlow hPm,
    J.canonicalRouteVars_satisfiesRouteVarBound hsol.isIntegerRouteFlow hP1,
    J.canonicalRouteVars_satisfiesRouteSingleCustomerUB_of_relaxedFirstStage hμ hσ hsol,
    J.canonicalRouteVars_satisfiesRouteProfitUB hPm,
    fun r hr ↦ J.canonicalRouteVars_satisfiesRouteOptCut hsol.isIntegerRouteFlow hP1
      (hrouteCuts r hr).1 (hrouteCuts r hr).2,
    J.canonicalCustomerVars_satisfiesCustomerVarBound_of_relaxedFirstStage hμ hσ hsol,
    J.canonicalCustomerVars_satisfiesCustomerProfitUB hPm,
    fun w hw ↦ J.canonicalCustomerVars_satisfiesCustomerOptCut_of_relaxedFirstStage
      hμ hσ hsol (hpathCuts w hw).1 (hpathCuts w hw).2,
    (J.sum_canonicalRouteVars_eq sol).symm, (J.sum_canonicalCustomerVars_eq sol).symm, rfl⟩

/-- Soundness of `I.cstopBoundStep`: valid nonnegative bounds `b` and valid cuts yield valid,
monotonically tightened bounds `b'` bounded above by `I.cstopInitBounds`. -/
theorem StopInstance.cstopBoundStep_sound {I : StopInstance V} {b : CstopBounds}
    (hb : I.IsValidCstopBounds b) (hb_nonneg : 0 ≤ b.p1 ∧ 0 ≤ b.pm ∧ 0 ≤ b.c1 ∧ 0 ≤ b.cm)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α)
    {solCuts : Finset (FirstStageVars V)} {routeCuts pathCuts : Finset (List V)}
    {solCuts₁ : Finset (FirstStageVars V)} {routeCuts₁ pathCuts₁ : Finset (List V)}
    (hsolCuts : ∀ s ∈ solCuts, I.IsIntegerRouteFlow s ∧ I.firstStageRecourse s ≤ b.pm)
    (hrouteCuts : ∀ r ∈ routeCuts, I.IsNonEmptyRoute r ∧ I.routeRecourse r ≤ b.p1)
    (hpathCuts : ∀ w ∈ pathCuts,
      I.IsCustomerPath w ∧ 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w))
    (hsolCuts₁ : ∀ s ∈ solCuts₁, I.singleRouteInstance.IsIntegerRouteFlow s ∧
      I.singleRouteInstance.firstStageRecourse s ≤ b.p1)
    (hrouteCuts₁ : ∀ r ∈ routeCuts₁, I.IsNonEmptyRoute r ∧ I.routeRecourse r ≤ b.p1)
    (hpathCuts₁ : ∀ w ∈ pathCuts₁,
      I.IsCustomerPath w ∧ 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w)) :
    let b' := I.cstopBoundStep b solCuts routeCuts pathCuts solCuts₁ routeCuts₁ pathCuts₁
    I.IsValidCstopBounds b' ∧ (b'.p1 ≤ b.p1 ∧ b'.pm ≤ b.pm ∧ b'.c1 ≤ b.c1 ∧ b'.cm ≤ b.cm) ∧
      (b'.p1 ≤ I.singleRouteProfitUB ∧ b'.pm ≤ I.cstopProfitUB ∧
        b'.c1 ≤ I.singleRouteCustomerUB ∧ b'.cm ≤ I.cstopCustomerUB) := by
  have hb' := (I.isValidCstopBounds_iff b).mp hb
  have hsr {r : List V} (hr₁ : I.IsNonEmptyRoute r) (hr₂ : I.IsFeasibleRoute r) :=
    hr₁.singleRoute_varsOfRouteSet_isRelaxedFirstStage hμ_nonneg hμ_diag hμ
      ((I.half_le_routeReliability_iff_routeMean_le r).mp
        (hα.trans ((I.isFeasibleRoute_iff).mp hr₂).2))
  have hub_p {J : StopInstance V} {P1 Pm Cm : ℝ} {sC rC pC} :
      sSup (J.boundedCstopProfitSet P1 Pm Cm sC rC pC) ≤ J.cstopProfitUB :=
    J.cstopProfitUB_def ▸ sSup_le_of_forall_of_nonneg J.cstopProfitUB_nonneg fun _ hp ↦
      le_csSup J.bddAbove_cstopProfitSet (mem_boundedCstopProfitSet_imp hp).2
  have hub_c {J : StopInstance V} {Cm : ℝ} :
      sSup (J.boundedCstopCustomerSet Cm) ≤ J.cstopCustomerUB :=
    J.cstopCustomerUB_def ▸ sSup_le_of_forall_of_nonneg J.cstopCustomerUB_nonneg fun _ hc ↦
      le_csSup J.bddAbove_cstopCustomerCountSet (mem_boundedCstopCustomerSet_imp hc).2
  dsimp only; rw [I.cstopBoundStep_def, I.isValidCstopBounds_iff]; dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
    ⟨sSup_le_of_forall_of_nonneg hb_nonneg.1 fun _ hp ↦ (mem_boundedCstopProfitSet_imp hp).1,
     sSup_le_of_forall_of_nonneg hb_nonneg.2.1 fun _ hp ↦ (mem_boundedCstopProfitSet_imp hp).1,
     sSup_le_of_forall_of_nonneg hb_nonneg.2.2.1 fun _ hc ↦
       (mem_boundedCstopCustomerSet_imp hc).1,
     sSup_le_of_forall_of_nonneg hb_nonneg.2.2.2 fun _ hc ↦
       (mem_boundedCstopCustomerSet_imp hc).1⟩,
    ⟨I.singleRouteProfitUB_def ▸ hub_p, hub_p, I.singleRouteCustomerUB_def ▸ hub_c, hub_c⟩⟩
  · intro r hr_ne hr_feas; obtain ⟨hrel₁, _, hact₁, hy₁, hrec₁⟩ := hsr hr_ne hr_feas
    exact hrec₁ ▸ le_csSup (I.singleRouteInstance.bddAbove_boundedCstopProfitSet _ _ _ _ _ _)
      (relaxedFirstStage_mem_boundedCstopProfitSet
        ((I.singleRouteInstance_meanTriangleIneq_iff).mpr hμ)
        ((I.singleRouteInstance_varTriangleIneq_iff).mpr hσ) b.p1 b.p1 b.c1 hsolCuts₁
        (fun r' hr' ↦ ⟨(I.singleRouteInstance_isNonEmptyRoute_iff r').mpr (hrouteCuts₁ r' hr').1,
          by simpa using (hrouteCuts₁ r' hr').2⟩)
        (fun w hw ↦ ⟨(I.singleRouteInstance_isCustomerPath_iff w).mpr (hpathCuts₁ w hw).1,
          by simpa using (hpathCuts₁ w hw).2⟩) hrel₁
        (fun r' hr' ↦ by
          rw [hact₁, Finset.mem_singleton] at hr'; simpa [hr'] using hb'.1 r hr_ne hr_feas)
        (hrec₁.symm ▸ hb'.1 r hr_ne hr_feas)
        ((I.singleRouteInstance_customers ▸ hy₁) ▸ hb'.2.2.1 r hr_ne hr_feas))
  · intro sol hsol; exact le_csSup (I.bddAbove_boundedCstopProfitSet _ _ _ _ _ _)
      (relaxedFirstStage_mem_boundedCstopProfitSet hμ hσ b.p1 b.pm b.cm hsolCuts hrouteCuts
        hpathCuts hsol.isRelaxedFirstStage
        (fun r hr ↦ hb'.1 r ((I.mem_activeRoutes_iff sol).mp hr).1
          ((I.satisfiesChanceConstraints_iff sol).mp hsol.satisfiesChanceConstraints r hr))
        (hb'.2.1 sol hsol) (hb'.2.2.2 sol hsol))
  · intro r hr_ne hr_feas; obtain ⟨_, hcts₁, _, hy₁, _⟩ := hsr hr_ne hr_feas
    exact le_csSup (I.singleRouteInstance.bddAbove_boundedCstopCustomerSet b.c1)
      ⟨I.singleRouteInstance.varsOfRouteSet {r}, hcts₁,
        (I.singleRouteInstance.satisfiesCustomerCountUB_iff b.c1 _).mpr
          ((I.singleRouteInstance_customers ▸ hy₁) ▸ hb'.2.2.1 r hr_ne hr_feas),
        I.singleRouteInstance_customers ▸ hy₁.symm⟩
  · intro sol hsol; exact le_csSup (I.bddAbove_boundedCstopCustomerSet b.cm)
      ⟨sol, hsol.isCtsRelaxedFirstStage, hb'.2.2.2 sol hsol, rfl⟩
end IterativeCstop

/-! ### Section 5: Non-Vacuity Witness on the Euclidean Benchmark -/

section NonVacuityWitness
/-- Non-vacuity witness on `benchmarkFin4Stop`: CSTOP customer and profit sets are nonempty and
bounded above, and a positive-recourse feasible solution satisfies all five valid inequalities. -/
theorem StopInstance.exists_cstop_validIneqs_witness :
    ∃ (I : StopInstance (Fin 4)) (sol : FirstStageVars (Fin 4)),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 ≤ I.α ∧
        I.IsFeasibleFirstStage sol ∧ I.IsCtsRelaxedFirstStage sol ∧
        I.cstopCustomerCountSet.Nonempty ∧ BddAbove I.cstopCustomerCountSet ∧
        I.cstopProfitSet.Nonempty ∧ BddAbove I.cstopProfitSet ∧ 0 < I.firstStageRecourse sol ∧
        StopInstance.SatisfiesSolutionProfitUB I.cstopProfitUB (I.firstStageRecourse sol) ∧
        I.SatisfiesRouteSingleCustomerUB sol (I.canonicalRouteVars sol) ∧
        I.SatisfiesRouteProfitUB I.cstopProfitUB (I.canonicalRouteVars sol) ∧
        I.SatisfiesCustomerProfitUB I.cstopProfitUB (I.canonicalCustomerVars sol) ∧
        I.SatisfiesCustomerCountUB I.cstopCustomerUB sol :=
  let I := benchmarkFin4Stop; let ⟨sol, hfeas, hpos⟩ := exists_isFeasibleFirstStage_pos_recourse
  have hμ := benchmarkFin4Stop_meanTriangleIneq; have hσ := benchmarkFin4Stop_varTriangleIneq
  have hcts := hfeas.isCtsRelaxedFirstStage
  have hvalid := hfeas.isRelaxedFirstStage.satisfiesAllValidIneqs_cstop hμ hσ
  ⟨I, sol, hμ, hσ, benchmarkFin4Stop_α.ge, hfeas, hcts,
    ⟨_, (I.mem_cstopCustomerCountSet_iff).mpr ⟨sol, hcts, rfl⟩⟩, I.bddAbove_cstopCustomerCountSet,
    ⟨_, (I.mem_cstopProfitSet_iff).mpr ⟨sol, _, hcts,
      I.singleCustomerProfitBound_valid_of_relaxedFirstStage hμ hσ hfeas.isRelaxedFirstStage,
      rfl⟩⟩, I.bddAbove_cstopProfitSet,
    hpos, hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2⟩
end NonVacuityWitness

end Papers.arxiv_2608_29119
