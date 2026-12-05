module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart van Rossum, Rui Chen, and Andrea Lodi,
   "Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes", arXiv:2604.23748 (v1),
   https://arxiv.org/abs/2604.23748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2604_23748.Defs

import Mathlib.Tactic.Linarith

/-!
# MILP Formulation, Branching Rules, Completion Bounds, and Postprocessing Heuristic

Formalization of Sections 3.1, 3.3, and 3.4 of Bart van Rossum, Rui Chen, and Andrea Lodi,
*Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes* (`arXiv:2604.23748v1`):

1. **Route-based MILP formulation `(1a)–(1g)`** (`IsMILPFeasible`,
   `IsTSPMILPFeasible`, `solIndicator`, `selectedRoutes`):
   exact bijection between binary route-selection variables satisfying `(1b)–(1g)` and feasible
   F-CVRP solutions `IsFeasibleSolution`, unconditional range upper bound `solutionRange ≤ η - γ`,
   attainment at `(max length, min length)` whenever Big-`M` dominates the shortest route length,
   and sharpness when `M` is strictly smaller than `γ`.
2. **Branching constraints and completion lower bounds** (`IsWithinLengthBounds`,
   `IsBranchRestrictedRoute`, `route_length_of_prefix_append`,
   `not_isWithinLengthBounds_of_prefix_completion_gt`, `dist_le_pathWeight_of_tri`):
   soundness of range branching on `(η, γ)`, last-customer branching, arc branching, additive prefix
   decomposition, completion-bound pruning, and triangle-inequality return lower bounds.
3. **Held–Karp postprocessing heuristic and lower-bound validity** (`postprocessRoute`,
   `postprocessSolution`,
   `IsFeasibleSolution.isFVRPTSPSolution_postprocessSolution`,
   `le_solutionRange_of_isFVRPTSPSolution`):
   converting every route of a feasible F-CVRP solution into a TSP-optimal counterpart via
   Held–Karp yields a feasible F-CVRP-TSP solution preserving fleet size, partitioning, and budget
   feasibility, while every F-CVRP lower bound remains valid for F-CVRP-TSP.

## Main declarations

- `Papers.arxiv_2604_23748.IsMILPFeasible`, `Papers.arxiv_2604_23748.IsTSPMILPFeasible`
- `Papers.arxiv_2604_23748.solIndicator`, `Papers.arxiv_2604_23748.selectedRoutes`
- `Papers.arxiv_2604_23748.IsMILPFeasible.isFeasibleSolution_selectedRoutes`,
  `Papers.arxiv_2604_23748.IsMILPFeasible.length_mem_Icc`,
  `Papers.arxiv_2604_23748.IsMILPFeasible.solutionRange_le`,
  `Papers.arxiv_2604_23748.IsFeasibleSolution.isMILPFeasible_solIndicator`,
  `Papers.arxiv_2604_23748.isFeasibleSolution_iff_exists_isMILPFeasible`,
  `Papers.arxiv_2604_23748.isFVRPTSPSolution_iff_exists_isTSPMILPFeasible`
- `Papers.arxiv_2604_23748.IsWithinLengthBounds`,
  `Papers.arxiv_2604_23748.IsBranchRestrictedRoute`,
  `Papers.arxiv_2604_23748.IsMILPFeasible.isWithinLengthBounds_of_bounds`,
  `Papers.arxiv_2604_23748.not_isWithinLengthBounds_of_prefix_completion_gt`,
  `Papers.arxiv_2604_23748.dist_le_pathWeight_of_tri`
- `Papers.arxiv_2604_23748.postprocessRoute`, `Papers.arxiv_2604_23748.postprocessSolution`,
  `Papers.arxiv_2604_23748.IsFeasibleSolution.isFVRPTSPSolution_postprocessSolution`,
  `Papers.arxiv_2604_23748.le_solutionRange_of_isFVRPTSPSolution`

## Source correspondence

- `main.tex` (`\label{subsec:formulation}`, `(1a)–(1g)`): `IsMILPFeasible`, `IsTSPMILPFeasible`,
  `isFeasibleSolution_iff_exists_isMILPFeasible`,
  `isFVRPTSPSolution_iff_exists_isTSPMILPFeasible`.
- `main.tex`:
  `IsWithinLengthBounds`, `IsBranchRestrictedRoute`,
  `IsMILPFeasible.isWithinLengthBounds_of_bounds`,
  `not_isWithinLengthBounds_of_prefix_completion_gt`, `dist_le_pathWeight_of_tri`.
- `main.tex`:
  `postprocessRoute`, `postprocessSolution`,
  `IsFeasibleSolution.isFVRPTSPSolution_postprocessSolution`,
  `le_solutionRange_of_isFVRPTSPSolution`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Optimization

namespace Papers.arxiv_2604_23748

section MILPFormulation
variable {V : Type*}

/-- Feasibility of `(η, γ, x)` in the route-based F-CVRP MILP `(1b)–(1g)`:
binary route variables `x_r ∈ {0, 1}`, customer partitioning `(1b)`, total length budget `(1c)`,
fleet size `(1d)`, longest-route link `(1e)`, and big-`M` shortest-route link `(1f)`. -/
def IsMILPFeasible [Fintype V] [DecidableEq V] (I : CVRPInstance V) (M η γ : ℝ)
    (x : FeasibleRoute I → ℝ) : Prop :=
  (∀ r : FeasibleRoute I, IsBinary (x r)) ∧
    (∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1) ∧
    (∑ r : FeasibleRoute I, r.1.length I * x r) ≤ I.budget ∧
    (∑ r : FeasibleRoute I, x r) = (I.vehicles : ℝ) ∧
    (∀ i ∈ I.customers,
      ∑ r : FeasibleRoute I, r.1.length I * r.1.lastCustomerInd i * x r ≤ η) ∧
    (∀ i ∈ I.customers,
      M * (1 - ∑ r : FeasibleRoute I, r.1.lastCustomerInd i * x r) +
        ∑ r : FeasibleRoute I, r.1.length I * r.1.lastCustomerInd i * x r ≥ γ)

lemma isMILPFeasible_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (M η γ : ℝ)
    (x : FeasibleRoute I → ℝ) :
    IsMILPFeasible I M η γ x =
      ((∀ r : FeasibleRoute I, IsBinary (x r)) ∧
        (∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1) ∧
        (∑ r : FeasibleRoute I, r.1.length I * x r) ≤ I.budget ∧
        (∑ r : FeasibleRoute I, x r) = (I.vehicles : ℝ) ∧
        (∀ i ∈ I.customers,
          ∑ r : FeasibleRoute I, r.1.length I * r.1.lastCustomerInd i * x r ≤ η) ∧
        (∀ i ∈ I.customers,
          M * (1 - ∑ r : FeasibleRoute I, r.1.lastCustomerInd i * x r) +
            ∑ r : FeasibleRoute I, r.1.length I * r.1.lastCustomerInd i * x r ≥ γ)) := rfl

@[simp, grind =] theorem isMILPFeasible_iff [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} :
    IsMILPFeasible I M η γ x ↔
      (∀ r : FeasibleRoute I, IsBinary (x r)) ∧
        (∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1) ∧
        (∑ r : FeasibleRoute I, r.1.length I * x r) ≤ I.budget ∧
        (∑ r : FeasibleRoute I, x r) = (I.vehicles : ℝ) ∧
        (∀ i ∈ I.customers,
          ∑ r : FeasibleRoute I, r.1.length I * r.1.lastCustomerInd i * x r ≤ η) ∧
        (∀ i ∈ I.customers,
          M * (1 - ∑ r : FeasibleRoute I, r.1.lastCustomerInd i * x r) +
            ∑ r : FeasibleRoute I, r.1.length I * r.1.lastCustomerInd i * x r ≥ γ) := Iff.rfl

theorem IsMILPFeasible.binary [Fintype V] [DecidableEq V] {I : CVRPInstance V} {M η γ : ℝ}
    {x : FeasibleRoute I → ℝ} (h : IsMILPFeasible I M η γ x) :
    ∀ r : FeasibleRoute I, IsBinary (x r) := h.1

theorem IsMILPFeasible.partition [Fintype V] [DecidableEq V] {I : CVRPInstance V} {M η γ : ℝ}
    {x : FeasibleRoute I → ℝ} (h : IsMILPFeasible I M η γ x) {i : V} (hi : i ∈ I.customers) :
    ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1 := h.2.1 i hi

theorem IsMILPFeasible.budget_le [Fintype V] [DecidableEq V] {I : CVRPInstance V} {M η γ : ℝ}
    {x : FeasibleRoute I → ℝ} (h : IsMILPFeasible I M η γ x) :
    (∑ r : FeasibleRoute I, r.1.length I * x r) ≤ I.budget := h.2.2.1

theorem IsMILPFeasible.vehicles_eq [Fintype V] [DecidableEq V] {I : CVRPInstance V} {M η γ : ℝ}
    {x : FeasibleRoute I → ℝ} (h : IsMILPFeasible I M η γ x) :
    (∑ r : FeasibleRoute I, x r) = (I.vehicles : ℝ) := h.2.2.2.1

theorem IsMILPFeasible.customerMax_le [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (h : IsMILPFeasible I M η γ x) {i : V}
    (hi : i ∈ I.customers) :
    ∑ r : FeasibleRoute I, r.1.length I * r.1.lastCustomerInd i * x r ≤ η := h.2.2.2.2.1 i hi

theorem IsMILPFeasible.customerMin_ge [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (h : IsMILPFeasible I M η γ x) {i : V}
    (hi : i ∈ I.customers) :
    γ ≤ M * (1 - ∑ r : FeasibleRoute I, r.1.lastCustomerInd i * x r) +
      ∑ r : FeasibleRoute I, r.1.length I * r.1.lastCustomerInd i * x r := h.2.2.2.2.2 i hi

/-- Route-selection indicator vector `x_r = 1_{r ∈ S}` associated with a route subset `S`. -/
def solIndicator [DecidableEq V] {I : CVRPInstance V} (S : Finset (FeasibleRoute I))
    (r : FeasibleRoute I) : ℝ :=
  if r ∈ S then 1 else 0

lemma solIndicator_def [DecidableEq V] {I : CVRPInstance V} (S : Finset (FeasibleRoute I))
    (r : FeasibleRoute I) : solIndicator S r = if r ∈ S then 1 else 0 := rfl

theorem isBinary_solIndicator [DecidableEq V] {I : CVRPInstance V}
    (S : Finset (FeasibleRoute I)) (r : FeasibleRoute I) : IsBinary (solIndicator S r) :=
  isBinary_ite (r ∈ S)

@[simp] theorem solIndicator_eq_one_iff [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} {r : FeasibleRoute I} :
    solIndicator S r = 1 ↔ r ∈ S := by
  rw [solIndicator_def]; split_ifs with h <;> simp [h]

@[simp] theorem solIndicator_eq_zero_iff [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} {r : FeasibleRoute I} :
    solIndicator S r = 0 ↔ r ∉ S := by
  rw [solIndicator_def]; split_ifs with h <;> simp [h]

/-- The set of feasible routes selected (`x_r = 1`) by a route assignment `x`. -/
noncomputable def selectedRoutes [Fintype V] {I : CVRPInstance V} (x : FeasibleRoute I → ℝ) :
    Finset (FeasibleRoute I) := by
  classical exact Finset.univ.filter (fun r ↦ x r = 1)

lemma selectedRoutes_def [Fintype V] {I : CVRPInstance V} (x : FeasibleRoute I → ℝ) :
    selectedRoutes x = @Finset.filter (FeasibleRoute I) (fun r ↦ x r = 1)
      (Classical.decPred _) Finset.univ := rfl

@[simp] theorem mem_selectedRoutes_iff [Fintype V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} {r : FeasibleRoute I} :
    r ∈ selectedRoutes x ↔ x r = 1 := by
  rw [selectedRoutes_def]
  simp

@[simp] theorem selectedRoutes_solIndicator [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    (S : Finset (FeasibleRoute I)) : selectedRoutes (solIndicator S) = S := by
  ext r; simp

theorem solIndicator_selectedRoutes [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx : ∀ r, IsBinary (x r)) :
    solIndicator (selectedRoutes x) = x := by
  ext r
  rw [solIndicator_def]
  split_ifs with hr
  · exact (mem_selectedRoutes_iff.mp hr).symm
  · exact ((hx r).eq_zero_of_ne_one fun h1 ↦ hr (mem_selectedRoutes_iff.mpr h1)).symm

theorem sum_mul_binary_eq_sum_selected [Fintype V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx : ∀ r, IsBinary (x r)) (f : FeasibleRoute I → ℝ) :
    ∑ r : FeasibleRoute I, f r * x r = ∑ r ∈ selectedRoutes x, f r := by
  rw [selectedRoutes_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with h1
  · simp [h1]
  · simp [(hx r).eq_zero_of_ne_one h1]

theorem sum_binary_eq_card_selected [Fintype V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx : ∀ r, IsBinary (x r)) :
    ∑ r : FeasibleRoute I, x r = ((selectedRoutes x).card : ℝ) := by
  simpa using sum_mul_binary_eq_sum_selected hx (fun _ ↦ (1 : ℝ))

theorem sum_mul_solIndicator [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    (S : Finset (FeasibleRoute I)) (f : FeasibleRoute I → ℝ) :
    ∑ r : FeasibleRoute I, f r * solIndicator S r = ∑ r ∈ S, f r := by
  rw [sum_mul_binary_eq_sum_selected (isBinary_solIndicator S), selectedRoutes_solIndicator]

theorem sum_solIndicator [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    (S : Finset (FeasibleRoute I)) :
    ∑ r : FeasibleRoute I, solIndicator S r = (S.card : ℝ) := by
  simpa using sum_mul_solIndicator S (fun _ ↦ (1 : ℝ))

/-- Forward soundness of the MILP `(1b)–(1g)`: every binary solution `(η, γ, x)` induces a
feasible F-CVRP route set `selectedRoutes x`. -/
theorem IsMILPFeasible.isFeasibleSolution_selectedRoutes [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {M η γ : ℝ} {x : FeasibleRoute I → ℝ}
    (hx : IsMILPFeasible I M η γ x) : IsFeasibleSolution I (selectedRoutes x) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcard : ((selectedRoutes x).card : ℝ) = (I.vehicles : ℝ) := by
      rw [← sum_binary_eq_card_selected hx.binary]
      exact hx.vehicles_eq
    exact Nat.cast_injective hcard
  · intro i hi
    have hsum : ∑ r ∈ selectedRoutes x, r.1.customerInd i = ((1 : ℕ) : ℝ) := by
      rw [← sum_mul_binary_eq_sum_selected hx.binary (fun r ↦ r.1.customerInd i), Nat.cast_one]
      exact hx.partition hi
    have hcard_eq : ∑ r ∈ selectedRoutes x, r.1.customerInd i =
        (((selectedRoutes x).filter (fun r ↦ i ∈ r.1.customers)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Route.customerInd_def]
      split_ifs <;> simp
    have hcard1 : ((selectedRoutes x).filter (fun r ↦ i ∈ r.1.customers)).card = 1 :=
      Nat.cast_injective (hcard_eq.symm.trans hsum)
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨r₀, ?_, ?_⟩
    · have hmem : r₀ ∈ (selectedRoutes x).filter (fun r ↦ i ∈ r.1.customers) := by
        rw [hr₀]; exact Finset.mem_singleton_self r₀
      simpa [Finset.mem_filter] using hmem
    · intro r hr
      have hmem : r ∈ (selectedRoutes x).filter (fun r ↦ i ∈ r.1.customers) :=
        Finset.mem_filter.mpr hr
      rw [hr₀, Finset.mem_singleton] at hmem
      exact hmem
  · rw [← sum_mul_binary_eq_sum_selected hx.binary (fun r ↦ r.1.length I)]
    exact hx.budget_le

/-- Unconditional route-length bounds `[γ, η]` for every selected route of an MILP-feasible
solution `(η, γ, x)`, independent of the value of `M`. -/
theorem IsMILPFeasible.length_mem_Icc [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (hx : IsMILPFeasible I M η γ x)
    {r : FeasibleRoute I} (hr : r ∈ selectedRoutes x) :
    r.1.length I ∈ Set.Icc γ η := by
  have hS := hx.isFeasibleSolution_selectedRoutes
  let i : V := r.1.customers.getLast r.2.customers_ne_nil
  have hi : i ∈ I.customers := r.2.lastCustomer_mem_customers
  have hlast : r.1.customers.getLast? = some i := List.getLast?_eq_some_getLast r.2.customers_ne_nil
  have hmax : ∑ r' : FeasibleRoute I, r'.1.length I * r'.1.lastCustomerInd i * x r' ≤ η :=
    hx.customerMax_le hi
  have hsum_len :
      ∑ r' : FeasibleRoute I, r'.1.length I * r'.1.lastCustomerInd i * x r' = r.1.length I := by
    rw [sum_mul_binary_eq_sum_selected hx.binary (fun r' ↦ r'.1.length I * r'.1.lastCustomerInd i)]
    exact hS.sum_length_lastCustomerInd_eq hr hlast
  have hsum_last :
      ∑ r' : FeasibleRoute I, r'.1.lastCustomerInd i * x r' = 1 := by
    rw [sum_mul_binary_eq_sum_selected hx.binary (fun r' ↦ r'.1.lastCustomerInd i)]
    exact hS.sum_lastCustomerInd_eq_one_of_mem hr hlast
  have hmin := hx.customerMin_ge hi
  rw [hsum_last, sub_self, mul_zero, zero_add, hsum_len] at hmin
  rw [hsum_len] at hmax
  exact ⟨hmin, hmax⟩

/-- Every MILP-feasible solution `(η, γ, x)` satisfies `solutionRange I (selectedRoutes x) ≤ η - γ`
whenever `I.IsAdmissible`. -/
theorem IsMILPFeasible.solutionRange_le [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    (hI : I.IsAdmissible) {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (hx : IsMILPFeasible I M η γ x) :
    solutionRange I (selectedRoutes x) (hx.isFeasibleSolution_selectedRoutes.nonempty hI) ≤
      η - γ :=
  solutionRange_le_of_bounds I (hx.isFeasibleSolution_selectedRoutes.nonempty hI)
    (fun _ hr ↦ (hx.length_mem_Icc hr).2) (fun _ hr ↦ (hx.length_mem_Icc hr).1)

/-- Backward completeness of the MILP `(1b)–(1g)`: any feasible F-CVRP solution `S` satisfying
`r.length I ∈ [γ, η]` for all `r ∈ S`, `0 ≤ η`, and `γ ≤ M` embeds via `solIndicator S` into an
MILP-feasible point `(η, γ, solIndicator S)`. -/
theorem IsFeasibleSolution.isMILPFeasible_solIndicator [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S)
    {M η γ : ℝ} (hhi : ∀ r ∈ S, r.1.length I ≤ η) (hlo : ∀ r ∈ S, γ ≤ r.1.length I)
    (hη0 : 0 ≤ η) (hM : γ ≤ M) :
    IsMILPFeasible I M η γ (solIndicator S) := by
  refine ⟨isBinary_solIndicator S, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [sum_mul_solIndicator]
    exact hS.sum_customerInd_eq_one hi
  · rw [sum_mul_solIndicator]
    exact hS.length_le_budget
  · rw [sum_solIndicator]
    exact congrArg Nat.cast hS.card_eq
  · intro i _
    rw [sum_mul_solIndicator]
    by_cases h : ∃ r ∈ S, r.1.customers.getLast? = some i
    · obtain ⟨r, hrS, hlast⟩ := h
      rw [hS.sum_length_lastCustomerInd_eq hrS hlast]
      exact hhi r hrS
    · push Not at h
      have hsum0 : ∑ r ∈ S, r.1.length I * r.1.lastCustomerInd i = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [Route.lastCustomerInd_eq_zero_iff.mpr (h r ‹_›), mul_zero]
      rw [hsum0]
      exact hη0
  · intro i _
    rw [sum_mul_solIndicator, sum_mul_solIndicator]
    by_cases h : ∃ r ∈ S, r.1.customers.getLast? = some i
    · obtain ⟨r, hrS, hlast⟩ := h
      rw [hS.sum_lastCustomerInd_eq_one_of_mem hrS hlast,
        hS.sum_length_lastCustomerInd_eq hrS hlast]
      linarith [hlo r hrS]
    · push Not at h
      have hsum0 : ∑ r ∈ S, r.1.length I * r.1.lastCustomerInd i = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [Route.lastCustomerInd_eq_zero_iff.mpr (h r ‹_›), mul_zero]
      rw [IsFeasibleSolution.sum_lastCustomerInd_eq_zero_of_not_last S h, hsum0]
      linarith

/-- Attainment of the exact range value `solutionRange I S hS` at `(max' l_r, min' l_r, solIndicator
S)` whenever every route length in `S` is nonnegative and Big-`M` dominates at least one route
length in `S`. -/
theorem IsFeasibleSolution.isMILPFeasible_solIndicator_range [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {S : Finset (FeasibleRoute I)}
    (hS : IsFeasibleSolution I S) (hnn : ∀ r ∈ S, 0 ≤ r.1.length I)
    {M : ℝ} (hM : ∃ r ∈ S, r.1.length I ≤ M) :
    let hne := hS.nonempty hI
    let η := (S.image fun r ↦ r.1.length I).max' (hne.image _)
    let γ := (S.image fun r ↦ r.1.length I).min' (hne.image _)
    IsMILPFeasible I M η γ (solIndicator S) ∧ solutionRange I S hne = η - γ := by
  have hne := hS.nonempty hI
  let f : FeasibleRoute I → ℝ := fun r ↦ r.1.length I
  let η : ℝ := (S.image f).max' (hne.image f)
  let γ : ℝ := (S.image f).min' (hne.image f)
  obtain ⟨r₀, hr₀S, hr₀M⟩ := hM
  have hγM : γ ≤ M :=
    (Finset.min'_le (S.image f) (f r₀) (Finset.mem_image_of_mem f hr₀S)).trans hr₀M
  have hhi : ∀ r ∈ S, r.1.length I ≤ η := fun r hrS ↦
    Finset.le_max' (S.image f) (f r) (Finset.mem_image_of_mem f hrS)
  have hlo : ∀ r ∈ S, γ ≤ r.1.length I := fun r hrS ↦
    Finset.min'_le (S.image f) (f r) (Finset.mem_image_of_mem f hrS)
  have hη0 : 0 ≤ η := (hnn r₀ hr₀S).trans (hhi r₀ hr₀S)
  exact ⟨hS.isMILPFeasible_solIndicator hhi hlo hη0 hγM, rfl⟩

/-- Big-`M` sharpness for `(1f)`: if some customer `i ∈ I.customers` is not the last customer on
any route in `S`, then `(1f)` holds for `solIndicator S` at `γ` only if `γ ≤ M`. -/
theorem IsFeasibleSolution.le_bigM_of_exists_not_last [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} {M η γ : ℝ}
    (hx : IsMILPFeasible I M η γ (solIndicator S)) {i : V} (hi : i ∈ I.customers)
    (hno : ∀ r ∈ S, r.1.customers.getLast? ≠ some i) :
    γ ≤ M := by
  have hmin := hx.customerMin_ge hi
  rw [sum_mul_solIndicator, sum_mul_solIndicator] at hmin
  have hsum0 : ∑ r ∈ S, r.1.length I * r.1.lastCustomerInd i = 0 :=
    Finset.sum_eq_zero fun r hrS ↦ by
      rw [Route.lastCustomerInd_eq_zero_iff.mpr (hno r hrS), mul_zero]
  rw [IsFeasibleSolution.sum_lastCustomerInd_eq_zero_of_not_last S hno, hsum0] at hmin
  linarith

/-- Equivalence between F-CVRP feasibility of `S` and existence of an MILP-feasible extension
`(η, γ, solIndicator S)` under valid Big-`M`. -/
theorem isFeasibleSolution_iff_exists_isMILPFeasible [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {M : ℝ}
    (hM : ∀ r : FeasibleRoute I, r.1.length I ≤ M)
    (S : Finset (FeasibleRoute I)) :
    IsFeasibleSolution I S ↔
      ∃ η γ : ℝ, IsMILPFeasible I M η γ (solIndicator S) := by
  constructor
  · intro hS
    have hne := hS.nonempty hI
    obtain ⟨r₀, hr₀S⟩ := hS.nonempty hI
    let f : FeasibleRoute I → ℝ := fun r ↦ r.1.length I
    let η : ℝ := max 0 ((S.image f).max' (hne.image f))
    let γ : ℝ := (S.image f).min' (hne.image f)
    have hhi : ∀ r ∈ S, r.1.length I ≤ η := fun r hrS ↦
      (Finset.le_max' (S.image f) (f r) (Finset.mem_image_of_mem f hrS)).trans (le_max_right _ _)
    have hlo : ∀ r ∈ S, γ ≤ r.1.length I := fun r hrS ↦
      Finset.min'_le (S.image f) (f r) (Finset.mem_image_of_mem f hrS)
    have hγM : γ ≤ M := (hlo r₀ hr₀S).trans (hM r₀)
    exact ⟨η, γ, hS.isMILPFeasible_solIndicator hhi hlo (le_max_left _ _) hγM⟩
  · rintro ⟨η, γ, hmilp⟩
    simpa [selectedRoutes_solIndicator] using hmilp.isFeasibleSolution_selectedRoutes

/-- Feasibility in the F-CVRP-TSP MILP: `IsMILPFeasible` together with TSP-optimality of every
selected route (`x_r = 1`). -/
def IsTSPMILPFeasible [Fintype V] [DecidableEq V] (I : CVRPInstance V) (M η γ : ℝ)
    (x : FeasibleRoute I → ℝ) : Prop :=
  IsMILPFeasible I M η γ x ∧ ∀ r : FeasibleRoute I, x r = 1 → IsTSPOptimalRoute I r.1

lemma isTSPMILPFeasible_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (M η γ : ℝ)
    (x : FeasibleRoute I → ℝ) :
    IsTSPMILPFeasible I M η γ x =
      (IsMILPFeasible I M η γ x ∧ ∀ r : FeasibleRoute I, x r = 1 → IsTSPOptimalRoute I r.1) := rfl

@[simp, grind =] theorem isTSPMILPFeasible_iff [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} :
    IsTSPMILPFeasible I M η γ x ↔
      IsMILPFeasible I M η γ x ∧ ∀ r : FeasibleRoute I, x r = 1 → IsTSPOptimalRoute I r.1 := Iff.rfl

theorem IsTSPMILPFeasible.isMILPFeasible [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (h : IsTSPMILPFeasible I M η γ x) :
    IsMILPFeasible I M η γ x := h.1

theorem IsTSPMILPFeasible.tspOptimal [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (h : IsTSPMILPFeasible I M η γ x)
    {r : FeasibleRoute I} (hr : x r = 1) : IsTSPOptimalRoute I r.1 := h.2 r hr

/-- Soundness of the F-CVRP-TSP MILP: `selectedRoutes x` is a feasible F-CVRP-TSP solution. -/
theorem IsTSPMILPFeasible.isFVRPTSPSolution_selectedRoutes [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {M η γ : ℝ} {x : FeasibleRoute I → ℝ}
    (hx : IsTSPMILPFeasible I M η γ x) :
    IsFVRPTSPSolution I (selectedRoutes x) :=
  ⟨hx.isMILPFeasible.isFeasibleSolution_selectedRoutes,
    fun _ hr ↦ hx.tspOptimal (mem_selectedRoutes_iff.mp hr)⟩

/-- Exact equivalence between F-CVRP-TSP solutions `S` and F-CVRP-TSP MILP feasibility of
`solIndicator S` under valid Big-`M`. -/
theorem isFVRPTSPSolution_iff_exists_isTSPMILPFeasible [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {M : ℝ}
    (hM : ∀ r : FeasibleRoute I, r.1.length I ≤ M)
    (S : Finset (FeasibleRoute I)) :
    IsFVRPTSPSolution I S ↔
      ∃ η γ : ℝ, IsTSPMILPFeasible I M η γ (solIndicator S) := by
  constructor
  · rintro ⟨hS, htsp⟩
    obtain ⟨η, γ, hmilp⟩ := (isFeasibleSolution_iff_exists_isMILPFeasible hI hM S).mp hS
    refine ⟨η, γ, hmilp, fun r hr ↦ ?_⟩
    exact htsp r (solIndicator_eq_one_iff.mp hr)
  · rintro ⟨η, γ, htsp⟩
    simpa [selectedRoutes_solIndicator] using htsp.isFVRPTSPSolution_selectedRoutes

end MILPFormulation

section BranchingAndCompletionBounds
variable {V : Type*}

/-- Range-branching route length window `[lLo, lHi]`. -/
def IsWithinLengthBounds (I : CVRPInstance V) (lLo lHi : ℝ) (r : Route V) : Prop :=
  lLo ≤ r.length I ∧ r.length I ≤ lHi

lemma isWithinLengthBounds_def (I : CVRPInstance V) (lLo lHi : ℝ) (r : Route V) :
    IsWithinLengthBounds I lLo lHi r = (lLo ≤ r.length I ∧ r.length I ≤ lHi) := rfl

@[simp, grind =] theorem isWithinLengthBounds_iff {I : CVRPInstance V} {lLo lHi : ℝ}
    {r : Route V} :
    IsWithinLengthBounds I lLo lHi r ↔ lLo ≤ r.length I ∧ r.length I ≤ lHi := Iff.rfl

/-- Compatibility of a route `r` with a branch-and-bound node imposing route-length bounds
`[lLo, lHi]`, allowed last customers `allowedLast`, and excluded arcs `forbiddenArcs`
(Section 3.3). -/
def IsBranchRestrictedRoute (I : CVRPInstance V) (lLo lHi : ℝ)
    (allowedLast : Finset V) (forbiddenArcs : Finset (V × V)) (r : Route V) : Prop :=
  IsWithinLengthBounds I lLo lHi r ∧
    (∃ i ∈ allowedLast, r.customers.getLast? = some i) ∧
    (∀ a ∈ forbiddenArcs, a ∉ r.arcs I)

lemma isBranchRestrictedRoute_def (I : CVRPInstance V) (lLo lHi : ℝ)
    (allowedLast : Finset V) (forbiddenArcs : Finset (V × V)) (r : Route V) :
    IsBranchRestrictedRoute I lLo lHi allowedLast forbiddenArcs r =
      (IsWithinLengthBounds I lLo lHi r ∧
        (∃ i ∈ allowedLast, r.customers.getLast? = some i) ∧
        (∀ a ∈ forbiddenArcs, a ∉ r.arcs I)) := rfl

@[simp, grind =] theorem isBranchRestrictedRoute_iff {I : CVRPInstance V}
    {lLo lHi : ℝ} {allowedLast : Finset V} {forbiddenArcs : Finset (V × V)} {r : Route V} :
    IsBranchRestrictedRoute I lLo lHi allowedLast forbiddenArcs r ↔
      IsWithinLengthBounds I lLo lHi r ∧
        (∃ i ∈ allowedLast, r.customers.getLast? = some i) ∧
        (∀ a ∈ forbiddenArcs, a ∉ r.arcs I) := Iff.rfl

/-- Range branching soundness: bounding `lγ ≤ γ` and `η ≤ uη` in the MILP forces every selected
route in `selectedRoutes x` to lie in the length interval `[lγ, uη]`. -/
theorem IsMILPFeasible.isWithinLengthBounds_of_bounds [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {M η γ lγ uη : ℝ} {x : FeasibleRoute I → ℝ}
    (hx : IsMILPFeasible I M η γ x) (hγ : lγ ≤ γ) (hη : η ≤ uη)
    {r : FeasibleRoute I} (hr : r ∈ selectedRoutes x) :
    IsWithinLengthBounds I lγ uη r.1 :=
  ⟨hγ.trans (hx.length_mem_Icc hr).1, (hx.length_mem_Icc hr).2.trans hη⟩

/-- Last-customer branching characterization: forbidding customer `i` as the last customer across
all selected routes in a binary assignment `x` is equivalent to `∑ r, b_{ir} x_r = 0`. -/
theorem sum_lastCustomerInd_mul_eq_zero_iff [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx : ∀ r, IsBinary (x r)) (i : V) :
    (∑ r : FeasibleRoute I, r.1.lastCustomerInd i * x r = 0) ↔
      ∀ r ∈ selectedRoutes x, r.1.customers.getLast? ≠ some i := by
  rw [sum_mul_binary_eq_sum_selected hx (fun r ↦ r.1.lastCustomerInd i)]
  have hnonneg : ∀ r ∈ selectedRoutes x, 0 ≤ r.1.lastCustomerInd i :=
    fun r _ ↦ Route.lastCustomerInd_nonneg r.1 i
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine forall₂_congr fun r _ ↦ ?_
  exact Route.lastCustomerInd_eq_zero_iff

/-- Arc-branching completeness inside a single node: any MILP-feasible solution satisfies either the
inclusion branch (`a` is traversed by some selected route) or the exclusion branch (`a` is excluded
from all selected routes). -/
theorem isBranchRestrictedRoute_arc_dichotomy [Fintype V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (a : V × V) :
    (∃ r ∈ selectedRoutes x, a ∈ r.1.arcs I) ∨
      ∀ r ∈ selectedRoutes x, a ∉ r.1.arcs I := by
  by_cases h : ∃ r ∈ selectedRoutes x, a ∈ r.1.arcs I
  · exact Or.inl h
  · push Not at h
    exact Or.inr h

/-- Exact additive decomposition of `r.length I` when `r.vertices I` extends a nonempty partial
prefix `P` by suffix `suf`. -/
theorem route_length_of_prefix_append {I : CVRPInstance V} {r : Route V}
    {P suf : List V} (hP : P ≠ []) (heq : r.vertices I = P ++ suf) :
    r.length I = pathWeight I.dist P + pathWeight I.dist (P.getLast hP :: suf) := by
  rw [Route.length_def, heq]
  have hQ : P.getLast hP :: suf ≠ [] := List.cons_ne_nil _ _
  have hpq : P.getLast? = (P.getLast hP :: suf).head? := by
    rw [List.getLast?_eq_some_getLast hP]; rfl
  simpa using pathWeight_append_tail I.dist hP hQ hpq

/-- Soundness of completion lower-bound pruning during pricing: if a partial route `P` has suffix
completion weight at least `b` and `pathWeight I.dist P + b > uHi`, then any completed route `r`
exceeds the branch upper bound `uHi`. -/
theorem not_isWithinLengthBounds_of_prefix_completion_gt {I : CVRPInstance V} {r : Route V}
    {P suf : List V} (hP : P ≠ []) (heq : r.vertices I = P ++ suf) {lLo uHi b : ℝ}
    (hb : b ≤ pathWeight I.dist (P.getLast hP :: suf)) (hgt : uHi < pathWeight I.dist P + b) :
    ¬ IsWithinLengthBounds I lLo uHi r := by
  intro hbd
  have hlen := route_length_of_prefix_append hP heq
  linarith [hbd.2]

/-- Triangle-inequality lower bound along any nonempty path: if `I.dist` has zero diagonal and
satisfies the triangle inequality, the direct distance from first to last vertex lower-bounds
`pathWeight I.dist P`. -/
theorem dist_le_pathWeight_of_tri {I : CVRPInstance V}
    (hdiag : ∀ x : V, I.dist x x = 0)
    (htri : ∀ x y z : V, I.dist x z ≤ I.dist x y + I.dist y z)
    (P : List V) (hP : P ≠ []) :
    I.dist (P.head hP) (P.getLast hP) ≤ pathWeight I.dist P := by
  induction P with
  | nil => exact absurd rfl hP
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton, pathWeight_singleton, hdiag a, le_rfl]
    | cons b rest' =>
      have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne
      have hlast : (a :: b :: rest').getLast (List.cons_ne_nil _ _) =
          (b :: rest').getLast hne := List.getLast_cons hne
      rw [List.head_cons, hlast, pathWeight_cons_cons]
      exact (htri a b ((b :: rest').getLast hne)).trans (add_le_add le_rfl ih')

/-- Concrete triangle-inequality completion-bound pruning: when `I.dist` has zero diagonal and
satisfies the triangle inequality and a route `r` completes a nonempty prefix `P`, any prefix whose
weight plus direct return distance `I.dist (P.getLast hP) I.depot` exceeds `uHi` cannot produce a
route of length `≤ uHi`. -/
theorem not_isWithinLengthBounds_of_prefix_tri_gt {I : CVRPInstance V}
    (hdiag : ∀ x : V, I.dist x x = 0)
    (htri : ∀ x y z : V, I.dist x z ≤ I.dist x y + I.dist y z)
    {r : Route V} {P suf : List V} (hP : P ≠ []) (heq : r.vertices I = P ++ suf)
    {lLo uHi : ℝ} (hgt : uHi < pathWeight I.dist P + I.dist (P.getLast hP) I.depot) :
    ¬ IsWithinLengthBounds I lLo uHi r := by
  have hne : P.getLast hP :: suf ≠ [] := List.cons_ne_nil _ _
  have hlast : (P.getLast hP :: suf).getLast hne = I.depot := by
    have hv := congrArg List.getLast? heq
    rw [r.vertices_getLast? I] at hv
    cases suf with
    | nil =>
      rw [List.append_nil] at hv
      have heq_dep : P.getLast hP = I.depot := Option.some.inj <| by
        rw [← List.getLast?_eq_some_getLast hP, hv]
      simp [heq_dep]
    | cons s₀ srest =>
      have hsne : s₀ :: srest ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_append_of_ne_nil _ hsne, List.getLast?_eq_some_getLast hsne] at hv
      rw [List.getLast_cons hsne]
      exact (Option.some.inj hv).symm
  have hb : I.dist (P.getLast hP) I.depot ≤ pathWeight I.dist (P.getLast hP :: suf) := by
    simpa [hlast] using dist_le_pathWeight_of_tri hdiag htri (P.getLast hP :: suf) hne
  exact not_isWithinLengthBounds_of_prefix_completion_gt hP heq hb hgt

end BranchingAndCompletionBounds

section PostprocessingHeuristic
variable {V : Type*}

/-- Canonical TSP-optimal route visiting the same customer set as feasible route `r` with length
at most `r.length I` (Section 3.4 Held–Karp postprocessing step). -/
noncomputable def postprocessRoute (I : CVRPInstance V) (r : FeasibleRoute I) :
    FeasibleRoute I :=
  Classical.choose (exists_tspOptimalRoute_same_customers r.2)

theorem postprocessRoute_customers_iff (I : CVRPInstance V) (r : FeasibleRoute I) :
    ∀ c, c ∈ (postprocessRoute I r).1.customers ↔ c ∈ r.1.customers :=
  (Classical.choose_spec (exists_tspOptimalRoute_same_customers r.2)).1

theorem postprocessRoute_isTSPOptimalRoute (I : CVRPInstance V) (r : FeasibleRoute I) :
    IsTSPOptimalRoute I (postprocessRoute I r).1 :=
  (Classical.choose_spec (exists_tspOptimalRoute_same_customers r.2)).2.1

theorem postprocessRoute_length_le (I : CVRPInstance V) (r : FeasibleRoute I) :
    (postprocessRoute I r).1.length I ≤ r.1.length I :=
  (Classical.choose_spec (exists_tspOptimalRoute_same_customers r.2)).2.2

theorem postprocessRoute_length_eq_of_isTSPOptimalRoute {I : CVRPInstance V}
    {r : FeasibleRoute I} (hopt : IsTSPOptimalRoute I r.1) :
    (postprocessRoute I r).1.length I = r.1.length I := by
  refine le_antisymm (postprocessRoute_length_le I r) ?_
  exact hopt (postprocessRoute I r).1 (postprocessRoute I r).2 (postprocessRoute_customers_iff I r)

/-- Postprocessing conversion of an entire route collection `S` into TSP-optimal routes. -/
noncomputable def postprocessSolution [DecidableEq V] (I : CVRPInstance V)
    (S : Finset (FeasibleRoute I)) : Finset (FeasibleRoute I) :=
  S.image (postprocessRoute I)

lemma postprocessSolution_def [DecidableEq V] (I : CVRPInstance V)
    (S : Finset (FeasibleRoute I)) :
    postprocessSolution I S = S.image (postprocessRoute I) := rfl

theorem IsFeasibleSolution.postprocessRoute_injOn [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S) :
    Set.InjOn (postprocessRoute I) (S : Set (FeasibleRoute I)) := by
  intro r₁ hr₁ r₂ hr₂ hEq
  obtain ⟨c, hc₁⟩ := List.exists_mem_of_ne_nil _ r₁.2.customers_ne_nil
  have hc₁' : c ∈ (postprocessRoute I r₁).1.customers :=
    (postprocessRoute_customers_iff I r₁ c).mpr hc₁
  have hc₂' : c ∈ (postprocessRoute I r₂).1.customers := by
    rw [← hEq]; exact hc₁'
  have hc₂ : c ∈ r₂.1.customers := (postprocessRoute_customers_iff I r₂ c).mp hc₂'
  exact hS.eq_of_mem_mem hr₁ hr₂ hc₁ hc₂

theorem IsFeasibleSolution.postprocessSolution_card [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S) :
    (postprocessSolution I S).card = I.vehicles := by
  rw [postprocessSolution_def, Finset.card_image_of_injOn hS.postprocessRoute_injOn, hS.card_eq]

theorem IsFeasibleSolution.solutionLength_postprocessSolution_le [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S) :
    solutionLength I (postprocessSolution I S) ≤ solutionLength I S := by
  rw [solutionLength_def, solutionLength_def, postprocessSolution_def,
    Finset.sum_image hS.postprocessRoute_injOn]
  exact Finset.sum_le_sum fun r _ ↦ postprocessRoute_length_le I r

/-- Postprocessing soundness (Section 3.4): converting each route of a feasible F-CVRP solution `S`
to a TSP-optimal counterpart produces a feasible solution to F-CVRP-TSP with total length at most
`solutionLength I S`. -/
theorem IsFeasibleSolution.isFVRPTSPSolution_postprocessSolution [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S) :
    IsFVRPTSPSolution I (postprocessSolution I S) := by
  refine ⟨⟨hS.postprocessSolution_card, ?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨r₀, ⟨hr₀S, hir₀⟩, hr₀uniq⟩ := hS.existsUnique_route hi
    refine ⟨postprocessRoute I r₀,
      ⟨Finset.mem_image_of_mem (postprocessRoute I) hr₀S,
        (postprocessRoute_customers_iff I r₀ i).mpr hir₀⟩, ?_⟩
    rintro r' ⟨hr'img, hir'⟩
    obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hr'img
    have hir : i ∈ r.1.customers := (postprocessRoute_customers_iff I r i).mp hir'
    rw [hr₀uniq r ⟨hrS, hir⟩]
  · exact hS.solutionLength_postprocessSolution_le.trans hS.length_le_budget
  · intro r' hr'
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hr'
    exact postprocessRoute_isTSPOptimalRoute I r

/-- Lower-bound transfer (Section 3.4): any valid lower bound `LB` for F-CVRP remains a valid lower
bound for F-CVRP-TSP. -/
theorem le_solutionRange_of_isFVRPTSPSolution [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {LB : ℝ}
    (hLB : ∀ (S : Finset (FeasibleRoute I)) (hS : S.Nonempty),
      IsFeasibleSolution I S → LB ≤ solutionRange I S hS)
    {S : Finset (FeasibleRoute I)} (hS : S.Nonempty) (hTSP : IsFVRPTSPSolution I S) :
    LB ≤ solutionRange I S hS :=
  hLB S hS hTSP.isFeasibleSolution

end PostprocessingHeuristic

end Papers.arxiv_2604_23748
