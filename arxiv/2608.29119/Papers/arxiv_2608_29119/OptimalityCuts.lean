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

public import Papers.arxiv_2608_29119.Superadditivity
public import Papers.arxiv_2608_29119.RouteReconstruction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Team Orienteering Problem: Optimality Cuts

Formalization of the three optimality-cut schemes for the two-index Integer L-shaped Method
(Section 4 of *The Stochastic Team Orienteering Problem*, `arXiv:2608.29119`), proved under
standard Lean axioms:

1. **Solution-based optimality cuts**: cut formula (`solutionOptCutRHS`), single-customer profit
   bound (`SatisfiesSingleCustomerProfitBound`), optimality tightness (`Lemma 4.1`), validity under
   the full-fleet assumption, a sharp counterexample on `Fin 4` when strictly fewer than `m`
   non-empty routes are active, and an unconditional repaired cut (`repairedSolutionOptCutRHS`).
2. **Route-based optimality cuts**: cut formula (`routeOptCutRHS`), first-customer variable upper
   bound (`SatisfiesRouteVarBound`), canonical realization (`canonicalRouteVars`), and optimality
   tightness (`Lemma 4.2`).
3. **Customer-based optimality cuts**: cut formula (`customerOptCutRHS`), customer variable upper
   bound (`SatisfiesCustomerVarBound`), canonical realization (`canonicalCustomerVars`), partition
   superadditivity bounds (`sum_lambda_le_sum_partition`,
   `sum_lambda_le_routeRecourse_of_partition`), and optimality tightness (`Lemma 4.4`).

## Main declarations

- `Papers.arxiv_2608_29119.StopInstance`: `solutionOptCutT1`, `solutionOptCutT2`,
  `solutionOptCutRHS`, `SatisfiesSolutionOptCut`, `SatisfiesSingleCustomerProfitBound`,
  `solutionOptCut_valid_of_full_fleet`, `theta_eq_firstStageRecourse_of_optimal`,
  `singleCustomerProfitBound_valid`, `exists_solutionOptCut_violated_of_lt_fleetSize`,
  `repairedSolutionOptCutT2`, `repairedSolutionOptCutRHS`, `repairedSolutionOptCut_valid`,
  `routeOptCutRHS`, `SatisfiesRouteOptCut`, `SatisfiesRouteVarBound`, `canonicalRouteVars`,
  `sum_canonicalRouteVars_eq`, `canonicalRouteVars_satisfiesRouteVarBound`,
  `canonicalRouteVars_satisfiesRouteOptCut`, `sum_omega_eq_firstStageRecourse_of_optimal`,
  `customerOptCutRHS`, `SatisfiesCustomerOptCut`, `SatisfiesCustomerVarBound`,
  `canonicalCustomerVars`, `sum_canonicalCustomerVars_eq`,
  `canonicalCustomerVars_satisfiesCustomerVarBound`,
  `canonicalCustomerVars_satisfiesCustomerOptCut`, `sum_lambda_le_routeRecourse_of_partition`,
  `sum_lambda_eq_firstStageRecourse_of_optimal`,
  `exists_customerOptCut_violated_of_reliability_lt_half`

## Source correspondence

`main.tex` (`\label{ssec:solution-based}`,
`\eqref{eq:optcuts1}`, `\eqref{bound_sol_based_opt_cut}`, `\eqref{eq:optcuts2}`,
`\eqref{single_customer_bound1}`, `\eqref{eq:optcuts3}`, `\eqref{single_customer_bound2}`).

## Formalization Notes

1. The solution-based optimality cut `\eqref{eq:optcuts1}` sums only over active non-empty routes
   $\mathcal{R}(x^\nu)$. When $|\mathcal{R}(x^\nu)| < m$, another feasible solution extending
   $\mathcal{R}(x^\nu)$ can violate `\eqref{eq:optcuts1}`
   (`exists_solutionOptCut_violated_of_lt_fleetSize`); adding a penalty for unused
   depot-to-customer arcs (`repairedSolutionOptCutRHS`) restores validity for all integer route
   flows (`repairedSolutionOptCut_valid`).
2. Customer-based optimality cut validity (`canonicalCustomerVars_satisfiesCustomerOptCut`) and
   Lemma 4.4 (`sum_lambda_eq_firstStageRecourse_of_max`) require `1 / 2 ≤ δ_{r_w}` on path routes
   `r_w = routeOfCustomerPath w`; when `δ_{r_w} < 1 / 2` and `t₂ ≥ 2`, `P_{N(w)} < Q(r_w)` can
   make `customerOptCutRHS < 0` (`exists_customerOptCut_violated_of_reliability_lt_half`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_29119

/-! ### Shared Counting and Algebraic Helpers -/

section Helpers
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_sub_sum_arcFinset_eq {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {p : List V}
    (hp : ∀ e ∈ arcFinset p, e ≠ (I.source, I.sink)) :
    ((arcFinset p).card : ℝ) - ∑ e ∈ arcFinset p, sol.x e =
      (((arcFinset p).filter fun e ↦ sol.x e = 0).card : ℝ) ∧
      (((arcFinset p).filter fun e ↦ sol.x e = 0).card = 0 ↔
        ∀ e ∈ arcFinset p, sol.x e = 1) := by
  have h1 : ((arcFinset p).card : ℝ) - ∑ e ∈ arcFinset p, sol.x e =
      (((arcFinset p).filter fun e ↦ sol.x e = 0).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_sub_distrib,
      Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases hsol.x_eq_zero_or_one (hp e he) with h | h <;> simp [h]
  refine ⟨h1, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h e he ↦ (hsol.x_eq_zero_or_one (hp e he)).resolve_left (h he),
    fun h _ he ↦ by rw [h _ he]; norm_num⟩

private lemma cut_inactive_bound {a b t : ℝ} (hab : a ≤ b) (ht : 1 ≤ t) :
    b ≤ a * (1 - t) + b * t := by
  have hdiff : 0 ≤ (b - a) * (t - 1) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht)
  linarith

omit [Fintype V] [DecidableEq V] in
private lemma isCustomerPath_pathInterior_of_isNonEmptyRoute {I : StopInstance V} {r : List V}
    (hr : I.IsNonEmptyRoute r) : I.IsCustomerPath (Digraph.pathInterior r) := by
  obtain ⟨hroute, hw_ne⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr
  rw [I.isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
  have hnd : (Digraph.pathInterior r).Nodup := hroute.nodup.sublist
    (List.IsInfix.sublist ⟨[I.source], [I.sink], by
      simpa [List.append_assoc] using hroute.eq_cons_pathInterior_concat.symm⟩)
  exact ⟨⟨hw_ne, hnd⟩,
    (I.isRoute_iff.mp hroute).isDirectedPath.head_notMem_pathInterior hroute.head?_eq,
    (I.isRoute_iff.mp hroute).isDirectedPath.getLast_notMem_pathInterior hroute.getLast?_eq⟩

end Helpers

/-! ### Section 1: Solution-Based Optimality Cuts -/

section SolutionBasedCuts
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multiplier $t_1$ on $\mathcal{Q}(x^\nu)$ in the solution-based optimality cut
`\eqref{eq:optcuts1}`. -/
noncomputable def StopInstance.solutionOptCutT1 (I : StopInstance V)
    (sol_nu sol : FirstStageVars V) : ℝ :=
  (∑ r ∈ I.activeRoutes sol_nu, (∑ e ∈ arcFinset r, sol.x e - ((arcFinset r).card : ℝ))) + 1

/-- Definitional expansion of `StopInstance.solutionOptCutT1`. -/
lemma StopInstance.solutionOptCutT1_def (I : StopInstance V) (sol_nu sol : FirstStageVars V) :
    I.solutionOptCutT1 sol_nu sol =
      (∑ r ∈ I.activeRoutes sol_nu,
        (∑ e ∈ arcFinset r, sol.x e - ((arcFinset r).card : ℝ))) + 1 := by rfl

/-- Penalty multiplier $t_2$ on $P^m_{\mathrm{UB}}$ in the solution-based optimality cut
`\eqref{eq:optcuts1}`. -/
noncomputable def StopInstance.solutionOptCutT2 (I : StopInstance V)
    (sol_nu sol : FirstStageVars V) : ℝ :=
  ∑ r ∈ I.activeRoutes sol_nu, (((arcFinset r).card : ℝ) - ∑ e ∈ arcFinset r, sol.x e)

/-- Definitional expansion of `StopInstance.solutionOptCutT2`. -/
lemma StopInstance.solutionOptCutT2_def (I : StopInstance V) (sol_nu sol : FirstStageVars V) :
    I.solutionOptCutT2 sol_nu sol =
      ∑ r ∈ I.activeRoutes sol_nu, (((arcFinset r).card : ℝ) - ∑ e ∈ arcFinset r, sol.x e) := by
  rfl

/-- Right-hand side of the solution-based optimality cut `\eqref{eq:optcuts1}` anchored at
`sol_nu`. -/
noncomputable def StopInstance.solutionOptCutRHS (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) : ℝ :=
  I.firstStageRecourse sol_nu * I.solutionOptCutT1 sol_nu sol +
    PmUB * I.solutionOptCutT2 sol_nu sol

/-- Definitional expansion of `StopInstance.solutionOptCutRHS`. -/
lemma StopInstance.solutionOptCutRHS_def (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) :
    I.solutionOptCutRHS PmUB sol_nu sol =
      I.firstStageRecourse sol_nu * I.solutionOptCutT1 sol_nu sol +
        PmUB * I.solutionOptCutT2 sol_nu sol := by rfl

/-- Satisfaction of the solution-based optimality cut `\eqref{eq:optcuts1}` at `(sol, θ)`. -/
def StopInstance.SatisfiesSolutionOptCut (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) (θ : ℝ) : Prop :=
  θ ≤ I.solutionOptCutRHS PmUB sol_nu sol

/-- Definitional expansion of `StopInstance.SatisfiesSolutionOptCut`. -/
lemma StopInstance.satisfiesSolutionOptCut_def (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) (θ : ℝ) :
    I.SatisfiesSolutionOptCut PmUB sol_nu sol θ = (θ ≤ I.solutionOptCutRHS PmUB sol_nu sol) := by
  rfl

/-- Characterization of `StopInstance.SatisfiesSolutionOptCut`. -/
@[simp, grind =] theorem StopInstance.satisfiesSolutionOptCut_iff (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) (θ : ℝ) :
    I.SatisfiesSolutionOptCut PmUB sol_nu sol θ ↔ θ ≤ I.solutionOptCutRHS PmUB sol_nu sol := by
  rfl

/-- Single-customer expected profit upper bound `\eqref{bound_sol_based_opt_cut}` on `θ`. -/
def StopInstance.SatisfiesSingleCustomerProfitBound (I : StopInstance V) (sol : FirstStageVars V)
    (θ : ℝ) : Prop :=
  θ ≤ ∑ k ∈ I.customers, sol.y k * I.profit k * I.singleCustomerReliability k

/-- Definitional expansion of `StopInstance.SatisfiesSingleCustomerProfitBound`. -/
lemma StopInstance.satisfiesSingleCustomerProfitBound_def (I : StopInstance V)
    (sol : FirstStageVars V) (θ : ℝ) :
    I.SatisfiesSingleCustomerProfitBound sol θ =
      (θ ≤ ∑ k ∈ I.customers, sol.y k * I.profit k * I.singleCustomerReliability k) := by rfl

/-- Characterization of `StopInstance.SatisfiesSingleCustomerProfitBound`. -/
@[simp, grind =] theorem StopInstance.satisfiesSingleCustomerProfitBound_iff (I : StopInstance V)
    (sol : FirstStageVars V) (θ : ℝ) :
    I.SatisfiesSingleCustomerProfitBound sol θ ↔
      θ ≤ ∑ k ∈ I.customers, sol.y k * I.profit k * I.singleCustomerReliability k := by rfl

/-- The two multipliers `t₁` and `t₂` in the solution-based optimality cut sum to `1`. -/
theorem StopInstance.solutionOptCutT1_add_T2 (I : StopInstance V) (sol_nu sol : FirstStageVars V) :
    I.solutionOptCutT1 sol_nu sol + I.solutionOptCutT2 sol_nu sol = 1 := by
  rw [I.solutionOptCutT1_def, I.solutionOptCutT2_def]
  have h0 : ∑ r ∈ I.activeRoutes sol_nu,
      (∑ e ∈ arcFinset r, sol.x e - ((arcFinset r).card : ℝ)) +
      ∑ r ∈ I.activeRoutes sol_nu, (((arcFinset r).card : ℝ) - ∑ e ∈ arcFinset r, sol.x e) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ ↦ by ring
  linarith

/-- Evaluating `solutionOptCutT1` at `sol = sol_nu` yields `1`. -/
@[simp] theorem StopInstance.solutionOptCutT1_self (I : StopInstance V)
    (sol_nu : FirstStageVars V) : I.solutionOptCutT1 sol_nu sol_nu = 1 := by
  rw [I.solutionOptCutT1_def]
  have h0 : ∑ r ∈ I.activeRoutes sol_nu,
      (∑ e ∈ arcFinset r, sol_nu.x e - ((arcFinset r).card : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hsum : ∑ e ∈ arcFinset r, sol_nu.x e = ((arcFinset r).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_congr rfl fun e he ↦ ((I.mem_activeRoutes_iff sol_nu).mp hr).2 e he
    linarith
  linarith

/-- Evaluating `solutionOptCutT2` at `sol = sol_nu` yields `0`. -/
@[simp] theorem StopInstance.solutionOptCutT2_self (I : StopInstance V)
    (sol_nu : FirstStageVars V) : I.solutionOptCutT2 sol_nu sol_nu = 0 := by
  linarith [I.solutionOptCutT1_add_T2 sol_nu sol_nu, I.solutionOptCutT1_self sol_nu]

/-- Evaluating `solutionOptCutRHS` at `sol = sol_nu` yields `I.firstStageRecourse sol_nu`. -/
@[simp] theorem StopInstance.solutionOptCutRHS_self (I : StopInstance V) (PmUB : ℝ)
    (sol_nu : FirstStageVars V) :
    I.solutionOptCutRHS PmUB sol_nu sol_nu = I.firstStageRecourse sol_nu := by
  rw [I.solutionOptCutRHS_def, I.solutionOptCutT1_self, I.solutionOptCutT2_self]
  ring

private lemma solutionOptCutT2_natCast_and_subset {I : StopInstance V}
    {sol_nu sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    ∃ n : ℕ, I.solutionOptCutT2 sol_nu sol = (n : ℝ) ∧
      (n = 0 → I.activeRoutes sol_nu ⊆ I.activeRoutes sol) := by
  let c : List V → ℕ := fun r ↦ ((arcFinset r).filter fun e ↦ sol.x e = 0).card
  refine ⟨∑ r ∈ I.activeRoutes sol_nu, c r, ?_, fun h0 r hr ↦ ?_⟩
  · rw [I.solutionOptCutT2_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact (card_sub_sum_arcFinset_eq hsol fun e he ↦
      (((I.mem_activeRoutes_iff sol_nu).mp hr).1.arc_props he).1).1
  · have hcr : c r = 0 := (Finset.sum_eq_zero_iff.mp h0) r hr
    have hiff := (card_sub_sum_arcFinset_eq hsol fun e he ↦
      (((I.mem_activeRoutes_iff sol_nu).mp hr).1.arc_props he).1).2
    exact (I.mem_activeRoutes_iff sol).mpr
      ⟨((I.mem_activeRoutes_iff sol_nu).mp hr).1, hiff.mp hcr⟩

/-- Under the full-fleet condition `(I.activeRoutes sol_nu).card = I.fleetSize`, the
solution-based optimality cut `\eqref{eq:optcuts1}` is valid for every integer route flow bounded
by `PmUB`. -/
theorem StopInstance.solutionOptCut_valid_of_full_fleet {I : StopInstance V} {PmUB : ℝ}
    {sol_nu sol : FirstStageVars V} (hcard : (I.activeRoutes sol_nu).card = I.fleetSize)
    (hnu_ub : I.firstStageRecourse sol_nu ≤ PmUB) (hsol : I.IsIntegerRouteFlow sol)
    (hsol_ub : I.firstStageRecourse sol ≤ PmUB) :
    I.SatisfiesSolutionOptCut PmUB sol_nu sol (I.firstStageRecourse sol) := by
  rw [I.satisfiesSolutionOptCut_iff, I.solutionOptCutRHS_def]
  have ht1 : I.solutionOptCutT1 sol_nu sol = 1 - I.solutionOptCutT2 sol_nu sol := by
    linarith [I.solutionOptCutT1_add_T2 sol_nu sol]
  obtain ⟨n, hn, hsub⟩ := solutionOptCutT2_natCast_and_subset hsol
  by_cases hn0 : n = 0
  · have hsub' : I.activeRoutes sol_nu ⊆ I.activeRoutes sol := hsub hn0
    have heq : I.activeRoutes sol_nu = I.activeRoutes sol :=
      Finset.eq_of_subset_of_card_le hsub'
        (by rw [hcard]; exact hsol.card_activeRoutes_le_fleetSize)
    have hrec_eq : I.firstStageRecourse sol = I.firstStageRecourse sol_nu := by
      rw [I.firstStageRecourse_def, I.firstStageRecourse_def, heq]
    have ht20 : I.solutionOptCutT2 sol_nu sol = 0 := by rw [hn, hn0, Nat.cast_zero]
    rw [ht1, ht20, sub_zero, mul_one, mul_zero, add_zero, hrec_eq]
  · have ht2 : 1 ≤ I.solutionOptCutT2 sol_nu sol := by
      rw [hn]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
    rw [ht1]
    exact hsol_ub.trans (cut_inactive_bound hnu_ub ht2)

/-- Equivalent form of `solutionOptCut_valid_of_full_fleet` assuming `sol_nu` is an integer route
flow using zero empty routes (`sol_nu.x (I.source, I.sink) = 0`). -/
theorem StopInstance.solutionOptCut_valid_of_empty_zero {I : StopInstance V} {PmUB : ℝ}
    {sol_nu sol : FirstStageVars V} (hnu : I.IsIntegerRouteFlow sol_nu)
    (hempty : sol_nu.x (I.source, I.sink) = 0) (hnu_ub : I.firstStageRecourse sol_nu ≤ PmUB)
    (hsol : I.IsIntegerRouteFlow sol) (hsol_ub : I.firstStageRecourse sol ≤ PmUB) :
    I.SatisfiesSolutionOptCut PmUB sol_nu sol (I.firstStageRecourse sol) := by
  have hcard : (I.activeRoutes sol_nu).card = I.fleetSize := by
    have h := hnu.card_activeRoutes_add_empty
    rw [hempty, add_zero] at h
    exact Nat.cast_injective (R := ℝ) h
  exact I.solutionOptCut_valid_of_full_fleet hcard hnu_ub hsol hsol_ub

/-- **Lemma 4.1**: At any optimal solution `(sol_star, θ_star)` satisfying
its own solution-based optimality cut and maximizing `θ`, `θ_star = I.firstStageRecourse sol_star`.
-/
theorem StopInstance.theta_eq_firstStageRecourse_of_optimal {I : StopInstance V} {PmUB : ℝ}
    {sol_star : FirstStageVars V} {θ_star : ℝ}
    (hcut : I.SatisfiesSolutionOptCut PmUB sol_star sol_star θ_star)
    (hopt : I.firstStageRecourse sol_star ≤ θ_star) :
    θ_star = I.firstStageRecourse sol_star :=
  le_antisymm (((I.satisfiesSolutionOptCut_iff PmUB sol_star sol_star θ_star).mp hcut).trans_eq
    (I.solutionOptCutRHS_self PmUB sol_star)) hopt

/-- Validity of the single-customer profit bound `\eqref{bound_sol_based_opt_cut}` for any integer
route flow whose active routes all have reliability at least `1 / 2`. -/
theorem StopInstance.singleCustomerProfitBound_valid {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol)
    (hrel : ∀ r ∈ I.activeRoutes sol, 1 / 2 ≤ I.routeReliability r) :
    I.SatisfiesSingleCustomerProfitBound sol (I.firstStageRecourse sol) := by
  rw [I.satisfiesSingleCustomerProfitBound_iff, I.firstStageRecourse_def, I.solutionRecourse_def]
  have hstep1 : ∑ r ∈ I.activeRoutes sol, I.routeRecourse r ≤
      ∑ r ∈ I.activeRoutes sol, ∑ k ∈ I.customerFinset r,
        I.singleCustomerReliability k * I.profit k := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [← I.setRecourseUB_def]
    exact I.routeRecourse_le_setRecourseUB hμ hσ
      (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1 (hrel r hr)
  have hbi : ∑ r ∈ I.activeRoutes sol, ∑ k ∈ I.customerFinset r,
      I.singleCustomerReliability k * I.profit k =
      ∑ k ∈ (I.activeRoutes sol).biUnion I.customerFinset,
        I.singleCustomerReliability k * I.profit k :=
    (Finset.sum_biUnion hsol.activeRoutes_pairwise_disjoint_customers).symm
  have hsub : (I.activeRoutes sol).biUnion I.customerFinset ⊆ I.customers :=
    Finset.biUnion_subset.mpr fun r _ ↦ I.customerFinset_subset_customers r
  have hstep2 : ∑ k ∈ (I.activeRoutes sol).biUnion I.customerFinset,
      I.singleCustomerReliability k * I.profit k =
      ∑ k ∈ I.customers, sol.y k * I.profit k * I.singleCustomerReliability k := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hy : sol.y k = 1 := (hsol.y_eq_one_iff (hsub hk)).mpr (Finset.mem_biUnion.mp hk)
      rw [hy]; ring
    · intro k hk hnot
      have hy : sol.y k = 0 := (hsol.y_eq_zero_or_one k).resolve_right fun h1 ↦
        hnot (Finset.mem_biUnion.mpr ((hsol.y_eq_one_iff hk).mp h1))
      rw [hy]; ring
  exact hstep1.trans_eq (hbi.trans hstep2)

/-- Validity of `\eqref{bound_sol_based_opt_cut}` for any chance-relaxed first-stage solution. -/
theorem StopInstance.singleCustomerProfitBound_valid_of_relaxedFirstStage {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) :
    I.SatisfiesSingleCustomerProfitBound sol (I.firstStageRecourse sol) :=
  I.singleCustomerProfitBound_valid hμ hσ hsol.isIntegerRouteFlow
    fun _ hr ↦ I.routeReliability_ge_half_of_relaxedFirstStage hsol hr

/-- Validity of `\eqref{bound_sol_based_opt_cut}` under chance constraints when `1 / 2 ≤ I.α`. -/
theorem StopInstance.singleCustomerProfitBound_valid_of_chanceConstraints {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α)
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    (hcc : I.SatisfiesChanceConstraints sol) :
    I.SatisfiesSingleCustomerProfitBound sol (I.firstStageRecourse sol) :=
  I.singleCustomerProfitBound_valid hμ hσ hsol fun r hr ↦
    hα.trans ((I.isFeasibleRoute_iff).mp ((I.satisfiesChanceConstraints_iff sol).mp hcc r hr)).2

/-! #### Counterexample When Strictly Fewer Than `m` Routes Are Active, and Unconditional Repair -/

private noncomputable def counterexampleOptCutInstance : StopInstance (Fin 4) where
  source := 0
  sink := 3
  source_ne_sink := by decide
  profit _ := 1
  profit_nonneg _ _ _ := by norm_num
  μ u v := |(u.1 : ℝ) - (v.1 : ℝ)|
  σSq _ _ := 0
  Tmax := 3
  α := 1 / 2
  fleetSize := 2

/-- Counterexample showing that `\eqref{eq:optcuts1}` can cut off a strictly better feasible
solution when `(I.activeRoutes sol_nu).card < I.fleetSize`, even under both triangle inequalities,
`1 / 2 ≤ I.α`, full first-stage feasibility of both solutions, and a globally valid `PmUB`. -/
theorem StopInstance.exists_solutionOptCut_violated_of_lt_fleetSize :
    ∃ (I : StopInstance (Fin 4)) (PmUB : ℝ) (sol_nu sol : FirstStageVars (Fin 4)),
      I.fleetSize = 2 ∧ I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 ≤ I.α ∧
        I.IsFeasibleFirstStage sol_nu ∧ I.IsFeasibleFirstStage sol ∧
        (I.activeRoutes sol_nu).card < I.fleetSize ∧
        (∀ s, I.IsFeasibleFirstStage s → I.firstStageRecourse s ≤ PmUB) ∧
        I.solutionOptCutT1 sol_nu sol = 1 ∧ I.solutionOptCutT2 sol_nu sol = 0 ∧
        I.solutionOptCutRHS PmUB sol_nu sol < I.firstStageRecourse sol := by
  let I := counterexampleOptCutInstance
  let r₁ : List (Fin 4) := [0, 1, 3]
  let r₂ : List (Fin 4) := [0, 2, 3]
  let R_nu : Finset (List (Fin 4)) := {r₁}
  let R : Finset (List (Fin 4)) := {r₁, r₂}
  have hμ_tri : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]; intro i j k _ _ _
    simpa [I, counterexampleOptCutInstance] using abs_sub_le (i.1 : ℝ) (j.1 : ℝ) (k.1 : ℝ)
  have hσ_tri : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]; intro _ _ _ _ _ _; simp [I, counterexampleOptCutInstance]
  have hμ_nonneg : ∀ e ∈ fullArcFinset (Fin 4), 0 ≤ I.μ e.1 e.2 := fun _ _ ↦ abs_nonneg _
  have hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0 := by
    simp [I, counterexampleOptCutInstance]
  have hμ_ss : I.μ I.source I.sink ≤ I.Tmax := by simp [I, counterexampleOptCutInstance]
  have hr₁_ne : I.IsNonEmptyRoute r₁ := (I.isNonEmptyRoute_iff).mpr ⟨(I.isRoute_iff).mpr
    ((isDirectedPathFromTo_stopDigraph_iff).mpr ⟨by decide, by decide, rfl, rfl⟩), by decide⟩
  have hr₂_ne : I.IsNonEmptyRoute r₂ := (I.isNonEmptyRoute_iff).mpr ⟨(I.isRoute_iff).mpr
    ((isDirectedPathFromTo_stopDigraph_iff).mpr ⟨by decide, by decide, rfl, rfl⟩), by decide⟩
  have hcf₁ : I.customerFinset r₁ = {1} := by
    ext ⟨k, hk⟩; simp only [StopInstance.mem_customerFinset_iff, Finset.mem_singleton,
      List.mem_cons, List.not_mem_nil, or_false, I, counterexampleOptCutInstance, r₁]; omega
  have hcf₂ : I.customerFinset r₂ = {2} := by
    ext ⟨k, hk⟩; simp only [StopInstance.mem_customerFinset_iff, Finset.mem_singleton,
      List.mem_cons, List.not_mem_nil, or_false, I, counterexampleOptCutInstance, r₂]; omega
  have hrel₁ : I.routeReliability r₁ = 1 := by
    have hv : I.routeVar r₁ = 0 := by
      rw [I.routeVar_eq_list_sum (by decide)]
      simp [r₁, I, counterexampleOptCutInstance, arcList_cons_cons, arcList_singleton]
    have hm : I.routeMean r₁ = 3 := by
      rw [I.routeMean_eq_list_sum (by decide)]
      simp [r₁, I, counterexampleOptCutInstance, arcList_cons_cons, arcList_singleton]; norm_num
    rw [I.routeReliability_eq_of_var_eq_zero hv, hm]; simp [I, counterexampleOptCutInstance]
  have hrel₂ : I.routeReliability r₂ = 1 := by
    have hv : I.routeVar r₂ = 0 := by
      rw [I.routeVar_eq_list_sum (by decide)]
      simp [r₂, I, counterexampleOptCutInstance, arcList_cons_cons, arcList_singleton]
    have hm : I.routeMean r₂ = 3 := by
      rw [I.routeMean_eq_list_sum (by decide)]
      simp [r₂, I, counterexampleOptCutInstance, arcList_cons_cons, arcList_singleton]; norm_num
    rw [I.routeReliability_eq_of_var_eq_zero hv, hm]; simp [I, counterexampleOptCutInstance]
  have hr₁_feas : I.IsFeasibleRoute r₁ := (I.isFeasibleRoute_iff).mpr
    ⟨(I.isNonEmptyRoute_iff.mp hr₁_ne).1,
      by rw [hrel₁]; dsimp [I, counterexampleOptCutInstance]; norm_num⟩
  have hr₂_feas : I.IsFeasibleRoute r₂ := (I.isFeasibleRoute_iff).mpr
    ⟨(I.isNonEmptyRoute_iff.mp hr₂_ne).1,
      by rw [hrel₂]; dsimp [I, counterexampleOptCutInstance]; norm_num⟩
  have hR_nu : I.IsValidRouteSet R_nu := (I.isValidRouteSet_iff _).mpr
    ⟨fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hr₁_ne,
      by simp [R_nu], by simp [R_nu, I, counterexampleOptCutInstance]⟩
  have hR : I.IsValidRouteSet R := (I.isValidRouteSet_iff _).mpr ⟨fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hr₁_ne
    · exact (Finset.mem_singleton.mp hr') ▸ hr₂_ne,
    fun a ha b hb hne ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hb', hcf₁, hcf₂]; decide
      · rw [Finset.mem_singleton.mp ha', hcf₁, hcf₂]; decide
      · exact absurd ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm) hne,
    by rw [Finset.card_pair (by decide : r₁ ≠ r₂)]; simp [I, counterexampleOptCutInstance]⟩
  let sol_nu := I.varsOfRouteSet R_nu
  let sol := I.varsOfRouteSet R
  have hfeas_nu : I.IsFeasibleFirstStage sol_nu := hR_nu.isFeasibleFirstStage_varsOfRouteSet
    hμ_nonneg hμ_diag hμ_tri (fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hr₁_feas) le_rfl
    (.inr hμ_ss)
  have hfeas_sol : I.IsFeasibleFirstStage sol := hR.isFeasibleFirstStage_varsOfRouteSet
    hμ_nonneg hμ_diag hμ_tri (fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hr₁_feas
      · exact (Finset.mem_singleton.mp hr') ▸ hr₂_feas)
    le_rfl (.inr hμ_ss)
  have hact_nu : I.activeRoutes sol_nu = R_nu := hR_nu.activeRoutes_varsOfRouteSet
  have hact_sol : I.activeRoutes sol = R := hR.activeRoutes_varsOfRouteSet
  have hrec_r₁ : I.routeRecourse r₁ = 1 := by
    rw [I.routeRecourse_def, hrel₁, hcf₁, Finset.sum_singleton]
    simp [I, counterexampleOptCutInstance]
  have hrec_r₂ : I.routeRecourse r₂ = 1 := by
    rw [I.routeRecourse_def, hrel₂, hcf₂, Finset.sum_singleton]
    simp [I, counterexampleOptCutInstance]
  have hrec_nu : I.firstStageRecourse sol_nu = 1 := by
    rw [I.firstStageRecourse_def, hact_nu, I.solutionRecourse_def, Finset.sum_singleton, hrec_r₁]
  have hrec_sol : I.firstStageRecourse sol = 2 := by
    rw [I.firstStageRecourse_def, hact_sol, I.solutionRecourse_def,
      Finset.sum_pair (by decide : r₁ ≠ r₂), hrec_r₁, hrec_r₂]; norm_num
  have hPmUB : ∀ s, I.IsFeasibleFirstStage s → I.firstStageRecourse s ≤ 2 := fun s hs ↦ by
    have hpb := I.singleCustomerProfitBound_valid_of_relaxedFirstStage hμ_tri hσ_tri
      hs.isRelaxedFirstStage
    have hce : I.customers = {1, 2} := by
      ext ⟨k, hk⟩; simp only [StopInstance.mem_customers_iff, Finset.mem_insert,
        Finset.mem_singleton, I, counterexampleOptCutInstance]; omega
    have hb : ∀ k : Fin 4, s.y k * I.profit k * I.singleCustomerReliability k ≤ 1 := fun k ↦ by
      have hy : s.y k ≤ 1 := by
        rcases hs.isIntegerRouteFlow.y_eq_zero_or_one k with h | h <;> linarith
      have hr : I.singleCustomerReliability k ≤ 1 := by
        rw [I.singleCustomerReliability_def, I.routeReliability_eq_cdf_gaussianReal]
        exact ProbabilityTheory.cdf_le_one _ _
      have hp : I.profit k = 1 := rfl
      rw [hp, mul_one]
      exact (mul_le_mul hy hr (I.singleCustomerReliability_nonneg k) zero_le_one).trans_eq
        (one_mul 1)
    rw [I.satisfiesSingleCustomerProfitBound_iff, hce, Finset.sum_pair (by decide)] at hpb
    linarith [hb 1, hb 2]
  have ht2 : I.solutionOptCutT2 sol_nu sol = 0 := by
    rw [I.solutionOptCutT2_def, hact_nu, Finset.sum_singleton]
    have hsum : ∑ e ∈ arcFinset r₁, sol.x e = ((arcFinset r₁).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_congr rfl fun e he ↦ hR.varsOfRouteSet_x_of_mem (by simp [R]) he
    linarith
  have ht1 : I.solutionOptCutT1 sol_nu sol = 1 := by
    linarith [I.solutionOptCutT1_add_T2 sol_nu sol, ht2]
  refine ⟨I, 2, sol_nu, sol, rfl, hμ_tri, hσ_tri, le_rfl, hfeas_nu, hfeas_sol, ?_, hPmUB, ht1,
    ht2, ?_⟩
  · rw [hact_nu]; simp [R_nu, I, counterexampleOptCutInstance]
  · rw [I.solutionOptCutRHS_def, ht1, ht2, hrec_nu, hrec_sol]; norm_num

/-- Repaired penalty multiplier `t₂'` augmenting `solutionOptCutT2` with newly activated
depot-to-customer arcs `(source, k)` that were inactive in `sol_nu`. -/
noncomputable def StopInstance.repairedSolutionOptCutT2 (I : StopInstance V)
    (sol_nu sol : FirstStageVars V) : ℝ :=
  I.solutionOptCutT2 sol_nu sol +
    ∑ k ∈ I.customers.filter (fun k ↦ sol_nu.x (I.source, k) = 0), sol.x (I.source, k)

/-- Definitional expansion of `StopInstance.repairedSolutionOptCutT2`. -/
lemma StopInstance.repairedSolutionOptCutT2_def (I : StopInstance V)
    (sol_nu sol : FirstStageVars V) :
    I.repairedSolutionOptCutT2 sol_nu sol = I.solutionOptCutT2 sol_nu sol +
      ∑ k ∈ I.customers.filter (fun k ↦ sol_nu.x (I.source, k) = 0), sol.x (I.source, k) := by rfl

/-- Repaired multiplier `t₁' = 1 - t₂'` for the unconditional solution-based optimality cut. -/
noncomputable def StopInstance.repairedSolutionOptCutT1 (I : StopInstance V)
    (sol_nu sol : FirstStageVars V) : ℝ :=
  I.solutionOptCutT1 sol_nu sol -
    ∑ k ∈ I.customers.filter (fun k ↦ sol_nu.x (I.source, k) = 0), sol.x (I.source, k)

/-- Definitional expansion of `StopInstance.repairedSolutionOptCutT1`. -/
lemma StopInstance.repairedSolutionOptCutT1_def (I : StopInstance V)
    (sol_nu sol : FirstStageVars V) :
    I.repairedSolutionOptCutT1 sol_nu sol = I.solutionOptCutT1 sol_nu sol -
      ∑ k ∈ I.customers.filter (fun k ↦ sol_nu.x (I.source, k) = 0), sol.x (I.source, k) := by rfl

/-- Right-hand side of the repaired solution-based optimality cut valid for all integer route
flows (with or without empty routes). -/
noncomputable def StopInstance.repairedSolutionOptCutRHS (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) : ℝ :=
  I.firstStageRecourse sol_nu * I.repairedSolutionOptCutT1 sol_nu sol +
    PmUB * I.repairedSolutionOptCutT2 sol_nu sol

/-- Definitional expansion of `StopInstance.repairedSolutionOptCutRHS`. -/
lemma StopInstance.repairedSolutionOptCutRHS_def (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) :
    I.repairedSolutionOptCutRHS PmUB sol_nu sol =
      I.firstStageRecourse sol_nu * I.repairedSolutionOptCutT1 sol_nu sol +
        PmUB * I.repairedSolutionOptCutT2 sol_nu sol := by rfl

/-- Satisfaction of the repaired solution-based optimality cut at `(sol, θ)`. -/
def StopInstance.SatisfiesRepairedSolutionOptCut (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) (θ : ℝ) : Prop :=
  θ ≤ I.repairedSolutionOptCutRHS PmUB sol_nu sol

/-- Definitional expansion of `StopInstance.SatisfiesRepairedSolutionOptCut`. -/
lemma StopInstance.satisfiesRepairedSolutionOptCut_def (I : StopInstance V) (PmUB : ℝ)
    (sol_nu sol : FirstStageVars V) (θ : ℝ) :
    I.SatisfiesRepairedSolutionOptCut PmUB sol_nu sol θ =
      (θ ≤ I.repairedSolutionOptCutRHS PmUB sol_nu sol) := by rfl

/-- Characterization of `StopInstance.SatisfiesRepairedSolutionOptCut`. -/
@[simp, grind =] theorem StopInstance.satisfiesRepairedSolutionOptCut_iff (I : StopInstance V)
    (PmUB : ℝ) (sol_nu sol : FirstStageVars V) (θ : ℝ) :
    I.SatisfiesRepairedSolutionOptCut PmUB sol_nu sol θ ↔
      θ ≤ I.repairedSolutionOptCutRHS PmUB sol_nu sol := by rfl

/-- The repaired multipliers `t₁'` and `t₂'` sum to `1`. -/
theorem StopInstance.repairedSolutionOptCutT1_add_T2 (I : StopInstance V)
    (sol_nu sol : FirstStageVars V) :
    I.repairedSolutionOptCutT1 sol_nu sol + I.repairedSolutionOptCutT2 sol_nu sol = 1 := by
  rw [I.repairedSolutionOptCutT1_def, I.repairedSolutionOptCutT2_def]
  linarith [I.solutionOptCutT1_add_T2 sol_nu sol]

/-- Evaluating `repairedSolutionOptCutT2` at `sol = sol_nu` yields `0`. -/
@[simp] theorem StopInstance.repairedSolutionOptCutT2_self (I : StopInstance V)
    (sol_nu : FirstStageVars V) : I.repairedSolutionOptCutT2 sol_nu sol_nu = 0 := by
  rw [I.repairedSolutionOptCutT2_def, I.solutionOptCutT2_self, zero_add]
  exact Finset.sum_eq_zero fun k hk ↦ (Finset.mem_filter.mp hk).2

/-- Evaluating `repairedSolutionOptCutT1` at `sol = sol_nu` yields `1`. -/
@[simp] theorem StopInstance.repairedSolutionOptCutT1_self (I : StopInstance V)
    (sol_nu : FirstStageVars V) : I.repairedSolutionOptCutT1 sol_nu sol_nu = 1 := by
  linarith [I.repairedSolutionOptCutT1_add_T2 sol_nu sol_nu, I.repairedSolutionOptCutT2_self sol_nu]

/-- Evaluating `repairedSolutionOptCutRHS` at `sol = sol_nu` yields `I.firstStageRecourse sol_nu`.
-/
@[simp] theorem StopInstance.repairedSolutionOptCutRHS_self (I : StopInstance V) (PmUB : ℝ)
    (sol_nu : FirstStageVars V) :
    I.repairedSolutionOptCutRHS PmUB sol_nu sol_nu = I.firstStageRecourse sol_nu := by
  rw [I.repairedSolutionOptCutRHS_def, I.repairedSolutionOptCutT1_self,
    I.repairedSolutionOptCutT2_self]
  ring

/-- Unconditional validity of the repaired solution-based optimality cut for all integer route
flows `sol_nu` and `sol` bounded by `PmUB` (without requiring a full fleet). -/
theorem StopInstance.repairedSolutionOptCut_valid {I : StopInstance V} {PmUB : ℝ}
    {sol_nu sol : FirstStageVars V} (hnu : I.IsIntegerRouteFlow sol_nu)
    (hnu_ub : I.firstStageRecourse sol_nu ≤ PmUB) (hsol : I.IsIntegerRouteFlow sol)
    (hsol_ub : I.firstStageRecourse sol ≤ PmUB) :
    I.SatisfiesRepairedSolutionOptCut PmUB sol_nu sol (I.firstStageRecourse sol) := by
  rw [I.satisfiesRepairedSolutionOptCut_iff, I.repairedSolutionOptCutRHS_def]
  have ht1 : I.repairedSolutionOptCutT1 sol_nu sol = 1 - I.repairedSolutionOptCutT2 sol_nu sol := by
    linarith [I.repairedSolutionOptCutT1_add_T2 sol_nu sol]
  obtain ⟨n₁, hn₁, hsub⟩ := solutionOptCutT2_natCast_and_subset (sol_nu := sol_nu) hsol
  let K0 := I.customers.filter (fun k ↦ sol_nu.x (I.source, k) = 0)
  let n₂ : ℕ := (K0.filter fun k ↦ sol.x (I.source, k) = 1).card
  have hn₂ : ∑ k ∈ K0, sol.x (I.source, k) = (n₂ : ℝ) := by
    dsimp [n₂]
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_cust := (Finset.mem_filter.mp hk).1
    rcases hsol.x_eq_zero_or_one (fun h ↦ (I.mem_customers_iff.mp hk_cust).2 (Prod.mk.inj h).2)
      with h | h <;> (rw [h]; norm_num)
  have ht2_eq : I.repairedSolutionOptCutT2 sol_nu sol = ((n₁ + n₂ : ℕ) : ℝ) := by
    rw [I.repairedSolutionOptCutT2_def, hn₁, hn₂, Nat.cast_add]
  by_cases hn0 : n₁ + n₂ = 0
  · have hn₁0 : n₁ = 0 := by omega
    have hn₂0 : n₂ = 0 := by omega
    have hsub' : I.activeRoutes sol_nu ⊆ I.activeRoutes sol := hsub hn₁0
    have hno_new : ∀ k ∈ K0, sol.x (I.source, k) ≠ 1 := by
      have hempty := Finset.card_eq_zero.mp hn₂0
      intro k hk
      exact (Finset.filter_eq_empty_iff.mp hempty) hk
    have hsup : I.activeRoutes sol ⊆ I.activeRoutes sol_nu := by
      intro r hr
      obtain ⟨hroute, hw_ne⟩ :=
        I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol).mp hr).1
      let k := (Digraph.pathInterior r).head hw_ne
      have hk : k ∈ I.customers := I.customerFinset_subset_customers r
        (by rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]; exact List.head_mem hw_ne)
      have hfc : firstCustomer? r = some k := by
        rw [firstCustomer?_def, List.head?_eq_some_head hw_ne]
      have hx_sol : sol.x (I.source, k) = 1 :=
        (hsol.x_source_customer_eq_one_iff_exists hk).mpr ⟨r, hr, hfc⟩
      have hx_nu : sol_nu.x (I.source, k) = 1 :=
        (hnu.x_eq_zero_or_one fun h ↦ (I.mem_customers_iff.mp hk).2 (Prod.mk.inj h).2).resolve_left
          fun h0 ↦ hno_new k (Finset.mem_filter.mpr ⟨hk, h0⟩) hx_sol
      obtain ⟨r', hr'_nu, hfc'⟩ := (hnu.x_source_customer_eq_one_iff_exists hk).mp hx_nu
      obtain ⟨_, _, huniq⟩ := (hsol.x_source_customer_eq_one_iff hk).mp hx_sol
      have heq : r = r' :=
        (huniq r ⟨hr, hfc⟩).trans (huniq r' ⟨hsub' hr'_nu, hfc'⟩).symm
      exact heq ▸ hr'_nu
    have hrec_eq : I.firstStageRecourse sol = I.firstStageRecourse sol_nu := by
      rw [I.firstStageRecourse_def, I.firstStageRecourse_def, Finset.Subset.antisymm hsup hsub']
    have ht20 : I.repairedSolutionOptCutT2 sol_nu sol = 0 := by rw [ht2_eq, hn0, Nat.cast_zero]
    rw [ht1, ht20, sub_zero, mul_one, mul_zero, add_zero, hrec_eq]
  · have ht2 : 1 ≤ I.repairedSolutionOptCutT2 sol_nu sol := by
      rw [ht2_eq]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
    rw [ht1]
    exact hsol_ub.trans (cut_inactive_bound hnu_ub ht2)

/-- Tightness of the repaired solution-based optimality cut at an optimal `(sol_star, θ_star)`. -/
theorem StopInstance.theta_eq_firstStageRecourse_of_repaired_optimal {I : StopInstance V}
    {PmUB : ℝ} {sol_star : FirstStageVars V} {θ_star : ℝ}
    (hcut : I.SatisfiesRepairedSolutionOptCut PmUB sol_star sol_star θ_star)
    (hopt : I.firstStageRecourse sol_star ≤ θ_star) :
    θ_star = I.firstStageRecourse sol_star :=
  le_antisymm
    (((I.satisfiesRepairedSolutionOptCut_iff PmUB sol_star sol_star θ_star).mp hcut).trans_eq
      (I.repairedSolutionOptCutRHS_self PmUB sol_star)) hopt

end SolutionBasedCuts

/-! ### Section 2: Route-Based Optimality Cuts -/

section RouteBasedCuts
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Right-hand side of the route-based optimality cut `\eqref{eq:optcuts2}` for route `r`. -/
noncomputable def StopInstance.routeOptCutRHS (I : StopInstance V) (P1UB : ℝ) (r : List V)
    (sol : FirstStageVars V) : ℝ :=
  I.routeRecourse r * ((∑ e ∈ arcFinset r, sol.x e - ((arcFinset r).card : ℝ)) + 1) +
    P1UB * (((arcFinset r).card : ℝ) - ∑ e ∈ arcFinset r, sol.x e)

/-- Definitional expansion of `StopInstance.routeOptCutRHS`. -/
lemma StopInstance.routeOptCutRHS_def (I : StopInstance V) (P1UB : ℝ) (r : List V)
    (sol : FirstStageVars V) :
    I.routeOptCutRHS P1UB r sol =
      I.routeRecourse r * ((∑ e ∈ arcFinset r, sol.x e - ((arcFinset r).card : ℝ)) + 1) +
        P1UB * (((arcFinset r).card : ℝ) - ∑ e ∈ arcFinset r, sol.x e) := by rfl

/-- Satisfaction of the route-based optimality cut `\eqref{eq:optcuts2}` for route `r` at
`(sol, ω)`. -/
def StopInstance.SatisfiesRouteOptCut (I : StopInstance V) (P1UB : ℝ) (r : List V)
    (sol : FirstStageVars V) (ω : V → ℝ) : Prop :=
  ∀ k ∈ I.customers, firstCustomer? r = some k → ω k ≤ I.routeOptCutRHS P1UB r sol

/-- Definitional expansion of `StopInstance.SatisfiesRouteOptCut`. -/
lemma StopInstance.satisfiesRouteOptCut_def (I : StopInstance V) (P1UB : ℝ) (r : List V)
    (sol : FirstStageVars V) (ω : V → ℝ) :
    I.SatisfiesRouteOptCut P1UB r sol ω =
      ∀ k ∈ I.customers, firstCustomer? r = some k → ω k ≤ I.routeOptCutRHS P1UB r sol := by rfl

/-- Characterization of `StopInstance.SatisfiesRouteOptCut`. -/
@[simp, grind =] theorem StopInstance.satisfiesRouteOptCut_iff (I : StopInstance V) (P1UB : ℝ)
    (r : List V) (sol : FirstStageVars V) (ω : V → ℝ) :
    I.SatisfiesRouteOptCut P1UB r sol ω ↔
      ∀ k ∈ I.customers, firstCustomer? r = some k → ω k ≤ I.routeOptCutRHS P1UB r sol := by rfl

/-- First-customer variable upper bound `\eqref{single_customer_bound1}` on `ω`. -/
def StopInstance.SatisfiesRouteVarBound (I : StopInstance V) (P1UB : ℝ) (sol : FirstStageVars V)
    (ω : V → ℝ) : Prop :=
  ∀ k ∈ I.customers, ω k ≤ P1UB * sol.x (I.source, k)

/-- Definitional expansion of `StopInstance.SatisfiesRouteVarBound`. -/
lemma StopInstance.satisfiesRouteVarBound_def (I : StopInstance V) (P1UB : ℝ)
    (sol : FirstStageVars V) (ω : V → ℝ) :
    I.SatisfiesRouteVarBound P1UB sol ω = ∀ k ∈ I.customers, ω k ≤ P1UB * sol.x (I.source, k) := by
  rfl

/-- Characterization of `StopInstance.SatisfiesRouteVarBound`. -/
@[simp, grind =] theorem StopInstance.satisfiesRouteVarBound_iff (I : StopInstance V) (P1UB : ℝ)
    (sol : FirstStageVars V) (ω : V → ℝ) :
    I.SatisfiesRouteVarBound P1UB sol ω ↔ ∀ k ∈ I.customers, ω k ≤ P1UB * sol.x (I.source, k) := by
  rfl

/-- Canonical route-based auxiliary variables `ω_k` assigning the recourse of the active route
starting at customer `k` (or `0` if none starts at `k`). -/
noncomputable def StopInstance.canonicalRouteVars (I : StopInstance V) (sol : FirstStageVars V)
    (k : V) : ℝ :=
  ∑ r ∈ (I.activeRoutes sol).filter (fun r ↦ firstCustomer? r = some k), I.routeRecourse r

/-- Definitional expansion of `StopInstance.canonicalRouteVars`. -/
lemma StopInstance.canonicalRouteVars_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.canonicalRouteVars sol = fun k ↦
      ∑ r ∈ (I.activeRoutes sol).filter (fun r ↦ firstCustomer? r = some k), I.routeRecourse r := by
  rfl

/-- Evaluation of `StopInstance.canonicalRouteVars` at a vertex `k`. -/
@[simp, grind =] theorem StopInstance.canonicalRouteVars_apply (I : StopInstance V)
    (sol : FirstStageVars V) (k : V) :
    I.canonicalRouteVars sol k =
      ∑ r ∈ (I.activeRoutes sol).filter (fun r ↦ firstCustomer? r = some k), I.routeRecourse r := by
  rfl

/-- When all arcs of `r` are active in `sol`, `routeOptCutRHS` reduces to `I.routeRecourse r`. -/
theorem StopInstance.routeOptCutRHS_eq_of_forall_arc {I : StopInstance V} (P1UB : ℝ) {r : List V}
    {sol : FirstStageVars V} (hx : ∀ e ∈ arcFinset r, sol.x e = 1) :
    I.routeOptCutRHS P1UB r sol = I.routeRecourse r := by
  have hsum : ∑ e ∈ arcFinset r, sol.x e = ((arcFinset r).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_congr rfl hx
  rw [I.routeOptCutRHS_def, hsum]; ring

/-- For any active route `r ∈ I.activeRoutes sol`, `routeOptCutRHS` equals `I.routeRecourse r`. -/
theorem StopInstance.routeOptCutRHS_of_mem_activeRoutes {I : StopInstance V} (P1UB : ℝ)
    {sol : FirstStageVars V} {r : List V} (hr : r ∈ I.activeRoutes sol) :
    I.routeOptCutRHS P1UB r sol = I.routeRecourse r :=
  I.routeOptCutRHS_eq_of_forall_arc P1UB ((I.mem_activeRoutes_iff sol).mp hr).2

/-- The canonical route variables sum over all customers to `I.firstStageRecourse sol`. -/
theorem StopInstance.sum_canonicalRouteVars_eq {I : StopInstance V} (sol : FirstStageVars V) :
    ∑ k ∈ I.customers, I.canonicalRouteVars sol k = I.firstStageRecourse sol := by
  let f : List V → V := fun r ↦ (firstCustomer? r).getD I.source
  have hmaps : ∀ r ∈ I.activeRoutes sol, f r ∈ I.customers := fun r hr ↦ by
    obtain ⟨hroute, hw_ne⟩ :=
      I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol).mp hr).1
    have hfc : firstCustomer? r = some ((Digraph.pathInterior r).head hw_ne) := by
      rw [firstCustomer?_def, List.head?_eq_some_head hw_ne]
    simpa [f, hfc] using I.customerFinset_subset_customers r
      (by rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]; exact List.head_mem hw_ne)
  rw [I.firstStageRecourse_def, I.solutionRecourse_def,
    ← Finset.sum_fiberwise_of_maps_to hmaps I.routeRecourse]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [I.canonicalRouteVars_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hr
  obtain ⟨_, hw_ne⟩ :=
    I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol).mp hr).1
  have hfc : firstCustomer? r = some ((Digraph.pathInterior r).head hw_ne) := by
    rw [firstCustomer?_def, List.head?_eq_some_head hw_ne]
  simp [f, hfc]

/-- Canonical route variables satisfy the variable upper bound `\eqref{single_customer_bound1}`
whenever every active route recourse is bounded by `P1UB`. -/
theorem StopInstance.canonicalRouteVars_satisfiesRouteVarBound {I : StopInstance V} {P1UB : ℝ}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    (hP1 : ∀ r ∈ I.activeRoutes sol, I.routeRecourse r ≤ P1UB) :
    I.SatisfiesRouteVarBound P1UB sol (I.canonicalRouteVars sol) := by
  rw [I.satisfiesRouteVarBound_iff]
  intro k hk
  rw [I.canonicalRouteVars_apply]
  rcases hsol.x_eq_zero_or_one (fun h ↦ (I.mem_customers_iff.mp hk).2 (Prod.mk.inj h).2) with
    hx0 | hx1
  · have hemp : (I.activeRoutes sol).filter (fun r ↦ firstCustomer? r = some k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr hfc
      have h1 := (hsol.x_source_customer_eq_one_iff_exists hk).mpr ⟨r, hr, hfc⟩
      linarith
    rw [hemp, Finset.sum_empty, hx0, mul_zero]
  · obtain ⟨r, ⟨hr, hfc⟩, huniq⟩ := (hsol.x_source_customer_eq_one_iff hk).mp hx1
    have hsing : (I.activeRoutes sol).filter (fun r' ↦ firstCustomer? r' = some k) = {r} := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq r' h, fun h ↦ h ▸ ⟨hr, hfc⟩⟩
    rw [hsing, Finset.sum_singleton, hx1, mul_one]
    exact hP1 r hr

/-- Canonical route variables satisfy every route-based optimality cut `\eqref{eq:optcuts2}` for
any non-empty route `r` bounded by `P1UB`. -/
theorem StopInstance.canonicalRouteVars_satisfiesRouteOptCut {I : StopInstance V} {P1UB : ℝ}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    (hP1_act : ∀ r' ∈ I.activeRoutes sol, I.routeRecourse r' ≤ P1UB) {r : List V}
    (hr : I.IsNonEmptyRoute r) (hr_ub : I.routeRecourse r ≤ P1UB) :
    I.SatisfiesRouteOptCut P1UB r sol (I.canonicalRouteVars sol) := by
  rw [I.satisfiesRouteOptCut_iff]
  intro k hk hfc
  obtain ⟨ht2_eq, ht2_iff⟩ := card_sub_sum_arcFinset_eq hsol fun e he ↦ (hr.arc_props he).1
  set n : ℕ := ((arcFinset r).filter fun e ↦ sol.x e = 0).card
  by_cases hn0 : n = 0
  · have hx_all : ∀ e ∈ arcFinset r, sol.x e = 1 := ht2_iff.mp hn0
    have hr_act : r ∈ I.activeRoutes sol := (I.mem_activeRoutes_iff sol).mpr ⟨hr, hx_all⟩
    have hx_sk : sol.x (I.source, k) = 1 :=
      (hsol.x_source_customer_eq_one_iff_exists hk).mpr ⟨r, hr_act, hfc⟩
    obtain ⟨_, _, huniq⟩ := (hsol.x_source_customer_eq_one_iff hk).mp hx_sk
    have hsing : (I.activeRoutes sol).filter (fun r' ↦ firstCustomer? r' = some k) = {r} := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ (huniq r' h).trans (huniq r ⟨hr_act, hfc⟩).symm, fun h ↦ h ▸ ⟨hr_act, hfc⟩⟩
    rw [I.canonicalRouteVars_apply, hsing, Finset.sum_singleton,
      I.routeOptCutRHS_eq_of_forall_arc P1UB hx_all]
  · have ht2 : 1 ≤ ((arcFinset r).card : ℝ) - ∑ e ∈ arcFinset r, sol.x e := by
      rw [ht2_eq]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
    have hP1_nonneg : 0 ≤ P1UB := (I.routeRecourse_nonneg r).trans hr_ub
    have hvar : I.canonicalRouteVars sol k ≤ P1UB := by
      have hvb := (I.satisfiesRouteVarBound_iff P1UB sol _).mp
        (I.canonicalRouteVars_satisfiesRouteVarBound hsol hP1_act) k hk
      rcases hsol.x_eq_zero_or_one (fun h ↦ (I.mem_customers_iff.mp hk).2 (Prod.mk.inj h).2) with
        hx0 | hx1
      · rw [hx0, mul_zero] at hvb; exact hvb.trans hP1_nonneg
      · rwa [hx1, mul_one] at hvb
    have hrhs : I.routeOptCutRHS P1UB r sol =
        I.routeRecourse r * (1 - (((arcFinset r).card : ℝ) - ∑ e ∈ arcFinset r, sol.x e)) +
          P1UB * (((arcFinset r).card : ℝ) - ∑ e ∈ arcFinset r, sol.x e) := by
      rw [I.routeOptCutRHS_def]; ring
    rw [hrhs]
    exact hvar.trans (cut_inactive_bound hr_ub ht2)

/-- **Lemma 4.2**: For any integer route flow `sol_star` and auxiliary variables `ω_star`
satisfying `\eqref{single_customer_bound1}`, the active route-based optimality cuts
`\eqref{eq:optcuts2}`, and achieving at least `I.firstStageRecourse sol_star`, we have
`∑ k ∈ I.customers, ω_star k = I.firstStageRecourse sol_star`. -/
theorem StopInstance.sum_omega_eq_firstStageRecourse_of_optimal {I : StopInstance V} {P1UB : ℝ}
    {sol_star : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol_star) {ω_star : V → ℝ}
    (hbound : I.SatisfiesRouteVarBound P1UB sol_star ω_star)
    (hcut : ∀ r ∈ I.activeRoutes sol_star, I.SatisfiesRouteOptCut P1UB r sol_star ω_star)
    (hopt : I.firstStageRecourse sol_star ≤ ∑ k ∈ I.customers, ω_star k) :
    ∑ k ∈ I.customers, ω_star k = I.firstStageRecourse sol_star := by
  refine le_antisymm ?_ hopt
  let K1 := I.customers.filter (fun k ↦ sol_star.x (I.source, k) = 1)
  have hsub : K1 ⊆ I.customers := Finset.filter_subset _ _
  have hsplit : ∑ k ∈ I.customers, ω_star k =
      (∑ k ∈ K1, ω_star k) + ∑ k ∈ I.customers \ K1, ω_star k := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hrest_le : ∑ k ∈ I.customers \ K1, ω_star k ≤ 0 := by
    refine Finset.sum_nonpos fun k hk ↦ ?_
    obtain ⟨hk_cust, hnot⟩ := Finset.mem_sdiff.mp hk
    have hxne1 : sol_star.x (I.source, k) ≠ 1 := fun h1 ↦
      hnot (Finset.mem_filter.mpr ⟨hk_cust, h1⟩)
    have hx0 : sol_star.x (I.source, k) = 0 :=
      (hsol.x_eq_zero_or_one fun h ↦
        (I.mem_customers_iff.mp hk_cust).2 (Prod.mk.inj h).2).resolve_right hxne1
    have hvb := (I.satisfiesRouteVarBound_iff P1UB sol_star ω_star).mp hbound k hk_cust
    rwa [hx0, mul_zero] at hvb
  have hK1_eq : ∑ k ∈ K1, ω_star k =
      ∑ r ∈ I.activeRoutes sol_star, ω_star ((firstCustomer? r).getD I.source) := by
    refine (Finset.sum_bij (fun r _ ↦ (firstCustomer? r).getD I.source) (fun r hr ↦ ?_)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun k hk ↦ ?_) fun _ _ ↦ rfl).symm
    · obtain ⟨hroute, hw_ne⟩ :=
        I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol_star).mp hr).1
      have hfc : firstCustomer? r = some ((Digraph.pathInterior r).head hw_ne) := by
        rw [firstCustomer?_def, List.head?_eq_some_head hw_ne]
      have hk_cust : (Digraph.pathInterior r).head hw_ne ∈ I.customers :=
        I.customerFinset_subset_customers r
          (by rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]; exact List.head_mem hw_ne)
      rw [hfc, Option.getD_some]
      exact Finset.mem_filter.mpr
        ⟨hk_cust, (hsol.x_source_customer_eq_one_iff_exists hk_cust).mpr ⟨r, hr, hfc⟩⟩
    · obtain ⟨hroute₁, hw₁⟩ :=
        I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol_star).mp hr₁).1
      obtain ⟨_, hw₂⟩ :=
        I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol_star).mp hr₂).1
      have hfc₁ : firstCustomer? r₁ = some ((Digraph.pathInterior r₁).head hw₁) := by
        rw [firstCustomer?_def, List.head?_eq_some_head hw₁]
      have hfc₂ : firstCustomer? r₂ = some ((Digraph.pathInterior r₂).head hw₂) := by
        rw [firstCustomer?_def, List.head?_eq_some_head hw₂]
      rw [hfc₁, hfc₂, Option.getD_some, Option.getD_some] at heq
      have hk_cust : (Digraph.pathInterior r₁).head hw₁ ∈ I.customers :=
        I.customerFinset_subset_customers r₁
          (by rw [I.customerFinset_isRoute hroute₁, mem_nodeFinset_iff]; exact List.head_mem hw₁)
      obtain ⟨_, _, huniq⟩ := (hsol.x_source_customer_eq_one_iff hk_cust).mp
        ((hsol.x_source_customer_eq_one_iff_exists hk_cust).mpr ⟨r₁, hr₁, hfc₁⟩)
      exact (huniq r₁ ⟨hr₁, hfc₁⟩).trans (huniq r₂ ⟨hr₂, heq ▸ hfc₂⟩).symm
    · obtain ⟨hk_cust, hx1⟩ := Finset.mem_filter.mp hk
      obtain ⟨r, hr, hfc⟩ := (hsol.x_source_customer_eq_one_iff_exists hk_cust).mp hx1
      exact ⟨r, hr, by rw [hfc, Option.getD_some]⟩
  have hK1_le : ∑ r ∈ I.activeRoutes sol_star, ω_star ((firstCustomer? r).getD I.source) ≤
      I.firstStageRecourse sol_star := by
    rw [I.firstStageRecourse_def, I.solutionRecourse_def]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    obtain ⟨hroute, hw_ne⟩ :=
      I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol_star).mp hr).1
    have hfc : firstCustomer? r = some ((Digraph.pathInterior r).head hw_ne) := by
      rw [firstCustomer?_def, List.head?_eq_some_head hw_ne]
    have hk_cust : (Digraph.pathInterior r).head hw_ne ∈ I.customers :=
      I.customerFinset_subset_customers r
        (by rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]; exact List.head_mem hw_ne)
    rw [hfc, Option.getD_some]
    exact ((I.satisfiesRouteOptCut_iff P1UB r sol_star ω_star).mp
      (hcut r hr) _ hk_cust hfc).trans_eq (I.routeOptCutRHS_of_mem_activeRoutes P1UB hr)
  linarith

end RouteBasedCuts

/-! ### Section 3: Customer-Based Optimality Cuts -/

section CustomerBasedCuts
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Right-hand side of the customer-based optimality cut `\eqref{eq:optcuts3}` for customer path
`w`. -/
noncomputable def StopInstance.customerOptCutRHS (I : StopInstance V) (w : List V)
    (sol : FirstStageVars V) : ℝ :=
  I.routeRecourse (I.routeOfCustomerPath w) *
      ((∑ e ∈ arcFinset w, sol.x e - ((arcFinset w).card : ℝ)) + 1) +
    I.setRecourseUB (nodeFinset w) * (((arcFinset w).card : ℝ) - ∑ e ∈ arcFinset w, sol.x e)

/-- Definitional expansion of `StopInstance.customerOptCutRHS`. -/
lemma StopInstance.customerOptCutRHS_def (I : StopInstance V) (w : List V)
    (sol : FirstStageVars V) :
    I.customerOptCutRHS w sol =
      I.routeRecourse (I.routeOfCustomerPath w) *
          ((∑ e ∈ arcFinset w, sol.x e - ((arcFinset w).card : ℝ)) + 1) +
        I.setRecourseUB (nodeFinset w) *
          (((arcFinset w).card : ℝ) - ∑ e ∈ arcFinset w, sol.x e) := by rfl

/-- Satisfaction of the customer-based optimality cut `\eqref{eq:optcuts3}` for customer path `w`
at `(sol, lam)`. -/
def StopInstance.SatisfiesCustomerOptCut (I : StopInstance V) (w : List V)
    (sol : FirstStageVars V) (lam : V → ℝ) : Prop :=
  ∑ k ∈ nodeFinset w, lam k ≤ I.customerOptCutRHS w sol

/-- Definitional expansion of `StopInstance.SatisfiesCustomerOptCut`. -/
lemma StopInstance.satisfiesCustomerOptCut_def (I : StopInstance V) (w : List V)
    (sol : FirstStageVars V) (lam : V → ℝ) :
    I.SatisfiesCustomerOptCut w sol lam =
      (∑ k ∈ nodeFinset w, lam k ≤ I.customerOptCutRHS w sol) := by rfl

/-- Characterization of `StopInstance.SatisfiesCustomerOptCut`. -/
@[simp, grind =] theorem StopInstance.satisfiesCustomerOptCut_iff (I : StopInstance V) (w : List V)
    (sol : FirstStageVars V) (lam : V → ℝ) :
    I.SatisfiesCustomerOptCut w sol lam ↔
      ∑ k ∈ nodeFinset w, lam k ≤ I.customerOptCutRHS w sol := by rfl

/-- Single-customer variable upper bound `\eqref{single_customer_bound2}` on `lam`. -/
def StopInstance.SatisfiesCustomerVarBound (I : StopInstance V) (sol : FirstStageVars V)
    (lam : V → ℝ) : Prop :=
  ∀ k ∈ I.customers, lam k ≤ sol.y k * I.profit k * I.singleCustomerReliability k

/-- Definitional expansion of `StopInstance.SatisfiesCustomerVarBound`. -/
lemma StopInstance.satisfiesCustomerVarBound_def (I : StopInstance V) (sol : FirstStageVars V)
    (lam : V → ℝ) :
    I.SatisfiesCustomerVarBound sol lam =
      ∀ k ∈ I.customers, lam k ≤ sol.y k * I.profit k * I.singleCustomerReliability k := by rfl

/-- Characterization of `StopInstance.SatisfiesCustomerVarBound`. -/
@[simp, grind =] theorem StopInstance.satisfiesCustomerVarBound_iff (I : StopInstance V)
    (sol : FirstStageVars V) (lam : V → ℝ) :
    I.SatisfiesCustomerVarBound sol lam ↔
      ∀ k ∈ I.customers, lam k ≤ sol.y k * I.profit k * I.singleCustomerReliability k := by rfl

/-- Canonical customer-based auxiliary variables `λ_k` assigning `δ_r · p_k` for the active route
`r` visiting `k` (or `0` if `k` is unvisited). -/
noncomputable def StopInstance.canonicalCustomerVars (I : StopInstance V) (sol : FirstStageVars V)
    (k : V) : ℝ :=
  ∑ r ∈ (I.activeRoutes sol).filter (fun r ↦ k ∈ I.customerFinset r),
    I.routeReliability r * I.profit k

/-- Definitional expansion of `StopInstance.canonicalCustomerVars`. -/
lemma StopInstance.canonicalCustomerVars_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.canonicalCustomerVars sol = fun k ↦
      ∑ r ∈ (I.activeRoutes sol).filter (fun r ↦ k ∈ I.customerFinset r),
        I.routeReliability r * I.profit k := by rfl

/-- Evaluation of `StopInstance.canonicalCustomerVars` at a vertex `k`. -/
@[simp, grind =] theorem StopInstance.canonicalCustomerVars_apply (I : StopInstance V)
    (sol : FirstStageVars V) (k : V) :
    I.canonicalCustomerVars sol k =
      ∑ r ∈ (I.activeRoutes sol).filter (fun r ↦ k ∈ I.customerFinset r),
        I.routeReliability r * I.profit k := by rfl

/-- When all arcs of `w` are active in `sol`, `customerOptCutRHS` reduces to
`I.routeRecourse (I.routeOfCustomerPath w)`. -/
theorem StopInstance.customerOptCutRHS_eq_of_forall_arc {I : StopInstance V} {w : List V}
    {sol : FirstStageVars V} (hx : ∀ e ∈ arcFinset w, sol.x e = 1) :
    I.customerOptCutRHS w sol = I.routeRecourse (I.routeOfCustomerPath w) := by
  have hsum : ∑ e ∈ arcFinset w, sol.x e = ((arcFinset w).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_congr rfl hx
  rw [I.customerOptCutRHS_def, hsum]; ring

/-- For any active route `r ∈ I.activeRoutes sol` and contiguous subpath `w` of its interior,
`customerOptCutRHS w sol = I.routeRecourse (I.routeOfCustomerPath w)`. -/
theorem StopInstance.customerOptCutRHS_of_infix_activeRoute {I : StopInstance V}
    {sol : FirstStageVars V} {r w : List V} (hr : r ∈ I.activeRoutes sol)
    (hinf : w <:+: Digraph.pathInterior r) :
    I.customerOptCutRHS w sol = I.routeRecourse (I.routeOfCustomerPath w) := by
  have hroute := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
  have hinf_r : w <:+: r :=
    hinf.trans ⟨[I.source], [I.sink], hroute.eq_cons_pathInterior_concat.symm⟩
  exact I.customerOptCutRHS_eq_of_forall_arc fun e he ↦
    ((I.mem_activeRoutes_iff sol).mp hr).2 e (arcFinset_infix_subset hinf_r he)

/-- For any active route `r ∈ I.activeRoutes sol`, `customerOptCutRHS (Digraph.pathInterior r) sol`
equals `I.routeRecourse r`. -/
theorem StopInstance.customerOptCutRHS_pathInterior_of_mem_activeRoutes {I : StopInstance V}
    {sol : FirstStageVars V} {r : List V} (hr : r ∈ I.activeRoutes sol) :
    I.customerOptCutRHS (Digraph.pathInterior r) sol = I.routeRecourse r := by
  have hroute := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
  rw [I.customerOptCutRHS_of_infix_activeRoute hr (List.infix_refl _),
    I.routeOfCustomerPath_pathInterior hroute]

/-- The canonical customer variables sum over all customers to `I.firstStageRecourse sol`. -/
theorem StopInstance.sum_canonicalCustomerVars_eq {I : StopInstance V} (sol : FirstStageVars V) :
    ∑ k ∈ I.customers, I.canonicalCustomerVars sol k = I.firstStageRecourse sol := by
  rw [I.firstStageRecourse_def, I.solutionRecourse_def]
  calc ∑ k ∈ I.customers, I.canonicalCustomerVars sol k
      = ∑ k ∈ I.customers, ∑ r ∈ I.activeRoutes sol,
          if k ∈ I.customerFinset r then I.routeReliability r * I.profit k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [I.canonicalCustomerVars_apply, Finset.sum_filter]
    _ = ∑ r ∈ I.activeRoutes sol, ∑ k ∈ I.customers,
          if k ∈ I.customerFinset r then I.routeReliability r * I.profit k else 0 :=
        Finset.sum_comm
    _ = ∑ r ∈ I.activeRoutes sol, I.routeRecourse r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (I.customerFinset_subset_customers r),
          ← Finset.mul_sum, I.routeRecourse_def]

/-- Under both triangle inequalities, canonical customer variables satisfy
`\eqref{single_customer_bound2}` for any integer route flow whose active routes have reliability
at least `1 / 2`. -/
theorem StopInstance.canonicalCustomerVars_satisfiesCustomerVarBound {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol)
    (hrel : ∀ r ∈ I.activeRoutes sol, 1 / 2 ≤ I.routeReliability r) :
    I.SatisfiesCustomerVarBound sol (I.canonicalCustomerVars sol) := by
  rw [I.satisfiesCustomerVarBound_iff]
  intro k hk
  rw [I.canonicalCustomerVars_apply]
  rcases hsol.y_eq_zero_or_one k with hy0 | hy1
  · have hemp : (I.activeRoutes sol).filter (fun r ↦ k ∈ I.customerFinset r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr hkr
      have h1 := (hsol.y_eq_one_iff hk).mpr ⟨r, hr, hkr⟩
      linarith
    rw [hemp, Finset.sum_empty, hy0]; ring_nf; exact le_rfl
  · obtain ⟨r, hr, hkr⟩ := (hsol.y_eq_one_iff hk).mp hy1
    have hsing : (I.activeRoutes sol).filter (fun r' ↦ k ∈ I.customerFinset r') = {r} := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hr', hkr'⟩ ↦ ?_, fun h ↦ h ▸ ⟨hr, hkr⟩⟩
      by_contra hne
      exact Finset.disjoint_left.mp
        (hsol.activeRoutes_pairwise_disjoint_customers hr' hr hne) hkr' hkr
    rw [hsing, Finset.sum_singleton, hy1, one_mul, mul_comm (I.profit k)]
    have hkc := I.mem_customers_iff.mp hk
    exact mul_le_mul_of_nonneg_right
      (I.routeReliability_le_singleCustomerReliability hμ hσ
        (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1 (hrel r hr) hkr)
      (I.profit_nonneg k hkc.1 hkc.2)

/-- Validity of `\eqref{single_customer_bound2}` for canonical customer variables of any
chance-relaxed first-stage solution. -/
theorem StopInstance.canonicalCustomerVars_satisfiesCustomerVarBound_of_relaxedFirstStage
    {I : StopInstance V} (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq)
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol) :
    I.SatisfiesCustomerVarBound sol (I.canonicalCustomerVars sol) :=
  I.canonicalCustomerVars_satisfiesCustomerVarBound hμ hσ hsol.isIntegerRouteFlow
    fun _ hr ↦ I.routeReliability_ge_half_of_relaxedFirstStage hsol hr

/-- Validity of `\eqref{single_customer_bound2}` for canonical customer variables under chance
constraints when `1 / 2 ≤ I.α`. -/
theorem StopInstance.canonicalCustomerVars_satisfiesCustomerVarBound_of_chanceConstraints
    {I : StopInstance V} (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α)
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    (hcc : I.SatisfiesChanceConstraints sol) :
    I.SatisfiesCustomerVarBound sol (I.canonicalCustomerVars sol) :=
  I.canonicalCustomerVars_satisfiesCustomerVarBound hμ hσ hsol fun r hr ↦
    hα.trans ((I.isFeasibleRoute_iff).mp ((I.satisfiesChanceConstraints_iff sol).mp hcc r hr)).2

/-- Under both triangle inequalities, canonical customer variables satisfy every customer-based
optimality cut `\eqref{eq:optcuts3}` for any customer path `w` whose direct route has reliability
at least `1 / 2`. -/
theorem StopInstance.canonicalCustomerVars_satisfiesCustomerOptCut {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol)
    (hrel : ∀ r ∈ I.activeRoutes sol, 1 / 2 ≤ I.routeReliability r) {w : List V}
    (hw : I.IsCustomerPath w) (hw_rel : 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w)) :
    I.SatisfiesCustomerOptCut w sol (I.canonicalCustomerVars sol) := by
  rw [I.satisfiesCustomerOptCut_iff]
  have hw_props := I.isCustomerPath_iff.mp hw
  have hw_cust : ∀ k ∈ nodeFinset w, k ∈ I.customers := fun k hk ↦ by
    have hm := mem_nodeFinset_iff.mp hk
    exact I.mem_customers_iff.mpr ⟨fun h ↦ hw_props.2.1 (h ▸ hm), fun h ↦ hw_props.2.2 (h ▸ hm)⟩
  have hw_ne_ss : ∀ e ∈ arcFinset w, e ≠ (I.source, I.sink) := fun e he hss ↦
    hw_props.2.1 ((Prod.mk.inj hss).1 ▸ (mem_of_mem_arcList (mem_arcFinset_iff.mp he)).1)
  obtain ⟨ht2_eq, ht2_iff⟩ := card_sub_sum_arcFinset_eq hsol hw_ne_ss
  set n : ℕ := ((arcFinset w).filter fun e ↦ sol.x e = 0).card
  have hvb := I.canonicalCustomerVars_satisfiesCustomerVarBound hμ hσ hsol hrel
  have hsum_le_ub : ∑ k ∈ nodeFinset w, I.canonicalCustomerVars sol k ≤
      I.setRecourseUB (nodeFinset w) := by
    rw [I.setRecourseUB_def]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkc := hw_cust k hk
    have h1 := (I.satisfiesCustomerVarBound_iff sol _).mp hvb k hkc
    have hkc' := I.mem_customers_iff.mp hkc
    have hy_le : sol.y k ≤ 1 := by rcases hsol.y_eq_zero_or_one k with h | h <;> linarith
    have hprod_nonneg : 0 ≤ I.profit k * I.singleCustomerReliability k :=
      mul_nonneg (I.profit_nonneg k hkc'.1 hkc'.2) (I.singleCustomerReliability_nonneg k)
    calc I.canonicalCustomerVars sol k
        ≤ sol.y k * (I.profit k * I.singleCustomerReliability k) := by linarith
      _ ≤ 1 * (I.profit k * I.singleCustomerReliability k) :=
          mul_le_mul_of_nonneg_right hy_le hprod_nonneg
      _ = I.singleCustomerReliability k * I.profit k := by ring
  by_cases hn0 : n = 0
  · have hx_all : ∀ e ∈ arcFinset w, sol.x e = 1 := ht2_iff.mp hn0
    rw [I.customerOptCutRHS_eq_of_forall_arc hx_all]
    cases hw_eq : w with
    | nil => exact absurd hw_eq hw_props.1.ne_nil
    | cons a tail =>
      cases tail with
      | nil =>
        have ha : a ∈ I.customers := hw_cust a (by simp [hw_eq])
        have hnode : nodeFinset [a] = {a} := by ext k; simp [mem_nodeFinset_iff]
        rw [hw_eq, hnode] at hsum_le_ub
        rw [hnode]
        simpa [I.setRecourseUB_def, I.routeRecourse_singleton_customer ha] using hsum_le_ub
      | cons b xs =>
        have hab_arc : (a, b) ∈ arcFinset w := by simp [hw_eq]
        have hx_ab : sol.x (a, b) = 1 := hx_all (a, b) hab_arc
        have hab_full : (a, b) ∈ fullArcFinset V :=
          arcFinset_subset_fullArcFinset hw_props.1.nodup hab_arc
        obtain ⟨r₀, hr₀, hab_r₀⟩ := (hsol.x_eq_one_iff hab_full (hw_ne_ss _ hab_arc)).mp hx_ab
        have ha_cust : a ∈ I.customers := hw_cust a (by simp [hw_eq])
        have ha_r₀ : a ∈ I.customerFinset r₀ :=
          I.mem_customerFinset_iff.mpr ⟨(mem_of_mem_arcList (mem_arcFinset_iff.mp hab_r₀)).1,
            (I.mem_customers_iff.mp ha_cust).1, (I.mem_customers_iff.mp ha_cust).2⟩
        have hy_head : sol.y (w.head hw_props.1.ne_nil) = 1 := by
          have hh : w.head hw_props.1.ne_nil = a := by simp [hw_eq]
          rw [hh]
          exact (hsol.y_eq_one_iff ha_cust).mpr ⟨r₀, hr₀, ha_r₀⟩
        obtain ⟨r, hr, hperf⟩ := hsol.exists_activeRoute_performsPath hw hx_all hy_head
        have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
        have hinf : w <:+: Digraph.pathInterior r :=
          (I.performsPath_iff_infix_pathInterior hr_route hw).mp hperf
        have hval : ∀ k ∈ nodeFinset w,
            I.canonicalCustomerVars sol k = I.routeReliability r * I.profit k := fun k hk ↦ by
          have hkr : k ∈ I.customerFinset r := by
            rw [I.customerFinset_isRoute hr_route, mem_nodeFinset_iff]
            exact hinf.subset (mem_nodeFinset_iff.mp hk)
          have hsing : (I.activeRoutes sol).filter (fun r' ↦ k ∈ I.customerFinset r') = {r} := by
            ext r'
            simp only [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hr', hkr'⟩ ↦ ?_, fun h ↦ h ▸ ⟨hr, hkr⟩⟩
            by_contra hne
            exact Finset.disjoint_left.mp
              (hsol.activeRoutes_pairwise_disjoint_customers hr' hr hne) hkr' hkr
          rw [I.canonicalCustomerVars_apply, hsing, Finset.sum_singleton]
        have hsum_eq : ∑ k ∈ nodeFinset w, I.canonicalCustomerVars sol k =
            I.routeReliability r * ∑ k ∈ nodeFinset w, I.profit k := by
          rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
        have hprof_nonneg : 0 ≤ ∑ k ∈ nodeFinset w, I.profit k :=
          Finset.sum_nonneg fun k hk ↦
            I.profit_nonneg k (I.mem_customers_iff.mp (hw_cust k hk)).1
              (I.mem_customers_iff.mp (hw_cust k hk)).2
        have hrec_w : I.routeRecourse (I.routeOfCustomerPath w) =
            I.routeReliability (I.routeOfCustomerPath w) * ∑ k ∈ nodeFinset w, I.profit k := by
          rw [I.routeRecourse_def, I.customerFinset_isRoute (I.isRoute_routeOfCustomerPath hw),
            I.pathInterior_routeOfCustomerPath]
        rw [← hw_eq, hsum_eq, hrec_w]
        exact mul_le_mul_of_nonneg_right
          (I.routeReliability_le_routeOfCustomerPath_of_infix hμ hσ hr_route (hrel r hr) hw hinf)
          hprof_nonneg
  · have ht2 : 1 ≤ ((arcFinset w).card : ℝ) - ∑ e ∈ arcFinset w, sol.x e := by
      rw [ht2_eq]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
    have hrec_le_ub : I.routeRecourse (I.routeOfCustomerPath w) ≤ I.setRecourseUB (nodeFinset w) :=
      I.routeRecourse_le_setRecourseUB_of_eq hμ hσ (I.isRoute_routeOfCustomerPath hw) hw_rel
        (by rw [I.customerFinset_isRoute (I.isRoute_routeOfCustomerPath hw),
          I.pathInterior_routeOfCustomerPath])
    have hrhs : I.customerOptCutRHS w sol =
        I.routeRecourse (I.routeOfCustomerPath w) *
            (1 - (((arcFinset w).card : ℝ) - ∑ e ∈ arcFinset w, sol.x e)) +
          I.setRecourseUB (nodeFinset w) *
            (((arcFinset w).card : ℝ) - ∑ e ∈ arcFinset w, sol.x e) := by
      rw [I.customerOptCutRHS_def]; ring
    rw [hrhs]
    exact hsum_le_ub.trans (cut_inactive_bound hrec_le_ub ht2)

/-- Validity of `\eqref{eq:optcuts3}` for canonical customer variables of a chance-relaxed
first-stage solution. -/
theorem StopInstance.canonicalCustomerVars_satisfiesCustomerOptCut_of_relaxedFirstStage
    {I : StopInstance V} (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq)
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol) {w : List V}
    (hw : I.IsCustomerPath w) (hw_rel : 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w)) :
    I.SatisfiesCustomerOptCut w sol (I.canonicalCustomerVars sol) :=
  I.canonicalCustomerVars_satisfiesCustomerOptCut hμ hσ hsol.isIntegerRouteFlow
    (fun _ hr ↦ I.routeReliability_ge_half_of_relaxedFirstStage hsol hr) hw hw_rel

/-- Validity of `\eqref{eq:optcuts3}` for canonical customer variables under chance constraints
when `1 / 2 ≤ I.α`. -/
theorem StopInstance.canonicalCustomerVars_satisfiesCustomerOptCut_of_chanceConstraints
    {I : StopInstance V} (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α)
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    (hcc : I.SatisfiesChanceConstraints sol) {w : List V} (hw : I.IsCustomerPath w)
    (hw_rel : 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w)) :
    I.SatisfiesCustomerOptCut w sol (I.canonicalCustomerVars sol) :=
  I.canonicalCustomerVars_satisfiesCustomerOptCut hμ hσ hsol
    (fun r hr ↦ hα.trans ((I.isFeasibleRoute_iff).mp
      ((I.satisfiesChanceConstraints_iff sol).mp hcc r hr)).2) hw hw_rel

/-- Any partition `P` of `I.customerFinset r` into active customer subpaths yields the upper bound
`∑ k ∈ I.customerFinset r, lam k ≤ ∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w)`. -/
theorem StopInstance.sum_lambda_le_sum_partition {I : StopInstance V} {sol : FirstStageVars V}
    {r : List V} (hr : r ∈ I.activeRoutes sol) {P : Finset (List V)}
    (hP : ∀ w ∈ P, w <:+: Digraph.pathInterior r)
    (hdisj : (P : Set (List V)).Pairwise fun w₁ w₂ ↦ Disjoint (nodeFinset w₁) (nodeFinset w₂))
    (hpart : P.biUnion nodeFinset = I.customerFinset r) {lam : V → ℝ}
    (hcut : ∀ w ∈ P, I.SatisfiesCustomerOptCut w sol lam) :
    ∑ k ∈ I.customerFinset r, lam k ≤ ∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w) := by
  rw [← hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  exact ((I.satisfiesCustomerOptCut_iff w sol lam).mp (hcut w hw)).trans_eq
    (I.customerOptCutRHS_of_infix_activeRoute hr (hP w hw))

/-- Partition superadditivity comparison in the proof of Lemma 4.4: for
any subpath partition `P` of an active route `r` with `1 / 2 ≤ I.routeReliability r`, active cuts
bound `∑ k ∈ I.customerFinset r, lam k` by `∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w)`,
which is itself at least `I.routeRecourse r` by superadditivity (`routeRecourse_le_sum_partition`);
hence the full-interior cut `Digraph.pathInterior r` gives the tightest bound `I.routeRecourse r`.
-/
theorem StopInstance.sum_lambda_le_routeRecourse_of_partition {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V} {r : List V}
    (hr : r ∈ I.activeRoutes sol) (hrel : 1 / 2 ≤ I.routeReliability r) {P : Finset (List V)}
    (hP : ∀ w ∈ P, I.IsCustomerPath w ∧ w <:+: Digraph.pathInterior r)
    (hdisj : (P : Set (List V)).Pairwise fun w₁ w₂ ↦ Disjoint (nodeFinset w₁) (nodeFinset w₂))
    (hpart : P.biUnion nodeFinset = I.customerFinset r) {lam : V → ℝ}
    (hcutP : ∀ w ∈ P, I.SatisfiesCustomerOptCut w sol lam)
    (hcutFull : I.SatisfiesCustomerOptCut (Digraph.pathInterior r) sol lam) :
    ∑ k ∈ I.customerFinset r, lam k ≤ I.routeRecourse r ∧
      I.routeRecourse r ≤ ∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w) ∧
      ∑ k ∈ I.customerFinset r, lam k ≤ ∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w) := by
  have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
  have hfull : ∑ k ∈ I.customerFinset r, lam k ≤ I.routeRecourse r := by
    rw [I.customerFinset_isRoute hr_route]
    exact ((I.satisfiesCustomerOptCut_iff _ sol lam).mp hcutFull).trans_eq
      (I.customerOptCutRHS_pathInterior_of_mem_activeRoutes hr)
  exact ⟨hfull, I.routeRecourse_le_sum_partition hμ hσ hr_route hrel hP hdisj hpart,
    I.sum_lambda_le_sum_partition hr (fun w hw ↦ (hP w hw).2) hdisj hpart hcutP⟩

/-- **Lemma 4.4**: For any integer route flow `sol_star` and auxiliary
variables `lam_star` satisfying `\eqref{single_customer_bound2}`, the active full-route
customer-based optimality cuts `\eqref{eq:optcuts3}`, and achieving at least
`I.firstStageRecourse sol_star`, we have
`∑ k ∈ I.customers, lam_star k = I.firstStageRecourse sol_star`. -/
theorem StopInstance.sum_lambda_eq_firstStageRecourse_of_optimal {I : StopInstance V}
    {sol_star : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol_star) {lam_star : V → ℝ}
    (hbound : I.SatisfiesCustomerVarBound sol_star lam_star)
    (hcut : ∀ r ∈ I.activeRoutes sol_star,
      I.SatisfiesCustomerOptCut (Digraph.pathInterior r) sol_star lam_star)
    (hopt : I.firstStageRecourse sol_star ≤ ∑ k ∈ I.customers, lam_star k) :
    ∑ k ∈ I.customers, lam_star k = I.firstStageRecourse sol_star := by
  refine le_antisymm ?_ hopt
  let K1 := (I.activeRoutes sol_star).biUnion I.customerFinset
  have hsub : K1 ⊆ I.customers :=
    Finset.biUnion_subset.mpr fun r _ ↦ I.customerFinset_subset_customers r
  have hsplit : ∑ k ∈ I.customers, lam_star k =
      (∑ k ∈ K1, lam_star k) + ∑ k ∈ I.customers \ K1, lam_star k := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hrest_le : ∑ k ∈ I.customers \ K1, lam_star k ≤ 0 := by
    refine Finset.sum_nonpos fun k hk ↦ ?_
    obtain ⟨hk_cust, hnot⟩ := Finset.mem_sdiff.mp hk
    have hy0 : sol_star.y k = 0 := (hsol.y_eq_zero_or_one k).resolve_right fun h1 ↦
      hnot (Finset.mem_biUnion.mpr ((hsol.y_eq_one_iff hk_cust).mp h1))
    have hvb := (I.satisfiesCustomerVarBound_iff sol_star lam_star).mp hbound k hk_cust
    rw [hy0] at hvb; linarith
  have hK1_le : ∑ k ∈ K1, lam_star k ≤ I.firstStageRecourse sol_star := by
    rw [Finset.sum_biUnion hsol.activeRoutes_pairwise_disjoint_customers,
      I.firstStageRecourse_def, I.solutionRecourse_def]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol_star).mp hr).1).1
    rw [I.customerFinset_isRoute hr_route]
    exact ((I.satisfiesCustomerOptCut_iff _ sol_star lam_star).mp (hcut r hr)).trans_eq
      (I.customerOptCutRHS_pathInterior_of_mem_activeRoutes hr)
  linarith

/-- Full maximization form of **Lemma 4.4**: under both triangle
inequalities and `1 / 2 ≤ I.routeReliability r` on active routes, any `lam_star` maximizing
`∑ k ∈ I.customers, lam k` subject to `\eqref{single_customer_bound2}` and all reliable
customer-based optimality cuts `\eqref{eq:optcuts3}` satisfies
`∑ k ∈ I.customers, lam_star k = I.firstStageRecourse sol_star`. -/
theorem StopInstance.sum_lambda_eq_firstStageRecourse_of_max {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol_star : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol_star)
    (hrel : ∀ r ∈ I.activeRoutes sol_star, 1 / 2 ≤ I.routeReliability r) {lam_star : V → ℝ}
    (hbound : I.SatisfiesCustomerVarBound sol_star lam_star)
    (hcut_all : ∀ w, I.IsCustomerPath w → 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w) →
      I.SatisfiesCustomerOptCut w sol_star lam_star)
    (hmax : ∀ lam', I.SatisfiesCustomerVarBound sol_star lam' →
      (∀ w, I.IsCustomerPath w → 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w) →
        I.SatisfiesCustomerOptCut w sol_star lam') →
      ∑ k ∈ I.customers, lam' k ≤ ∑ k ∈ I.customers, lam_star k) :
    ∑ k ∈ I.customers, lam_star k = I.firstStageRecourse sol_star := by
  have hcut : ∀ r ∈ I.activeRoutes sol_star,
      I.SatisfiesCustomerOptCut (Digraph.pathInterior r) sol_star lam_star := by
    intro r hr
    have hr_ne := ((I.mem_activeRoutes_iff sol_star).mp hr).1
    have hr_route := (I.isNonEmptyRoute_iff.mp hr_ne).1
    exact hcut_all (Digraph.pathInterior r) (isCustomerPath_pathInterior_of_isNonEmptyRoute hr_ne)
      (by rw [I.routeOfCustomerPath_pathInterior hr_route]; exact hrel r hr)
  have hopt : I.firstStageRecourse sol_star ≤ ∑ k ∈ I.customers, lam_star k := by
    rw [← I.sum_canonicalCustomerVars_eq sol_star]
    exact hmax (I.canonicalCustomerVars sol_star)
      (I.canonicalCustomerVars_satisfiesCustomerVarBound hμ hσ hsol hrel)
      fun w hw hw_rel ↦ I.canonicalCustomerVars_satisfiesCustomerOptCut hμ hσ hsol hrel hw hw_rel
  exact I.sum_lambda_eq_firstStageRecourse_of_optimal hsol hbound hcut hopt

private noncomputable def counterexampleUnreliablePathInstance : StopInstance (Fin 6) where
  source := 0
  sink := 5
  source_ne_sink := by decide
  profit _ := 1
  profit_nonneg _ _ _ := by norm_num
  μ u v :=
    |(![(0 : ℝ), -1 / 2, -1, 2, 1 / 2, 1] u) - (![(0 : ℝ), -1 / 2, -1, 2, 1 / 2, 1] v)|
  σSq u v := if u = v ∨ u = 0 ∨ v = 5 then 0 else 1
  Tmax := 1
  α := 1 / 2
  fleetSize := 1

/-- Counterexample on `Fin 6` showing that `\eqref{eq:optcuts3}` and Lemma 4.4 fail if paths
with `I.routeReliability (I.routeOfCustomerPath w) < 1 / 2`
are permitted: all standing assumptions hold, `sol` is globally optimal with positive recourse,
`0 < δ_{r_w} < 1 / 2`, `customerOptCutRHS < 0 = ∑ k ∈ nodeFinset w, canonicalCustomerVars sol k`,
and every `lam` satisfying `\eqref{single_customer_bound2}` and the cut sums strictly below
`I.firstStageRecourse sol`. -/
theorem StopInstance.exists_customerOptCut_violated_of_reliability_lt_half :
    ∃ (I : StopInstance (Fin 6)) (sol : FirstStageVars (Fin 6)) (w : List (Fin 6)),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 ≤ I.α ∧ I.α < 1 ∧
        I.IsFeasibleFirstStage sol ∧ 0 < I.firstStageRecourse sol ∧
        (∀ s, I.IsFeasibleFirstStage s → I.firstStageRecourse s ≤ I.firstStageRecourse sol) ∧
        I.IsCustomerPath w ∧ 0 < I.routeReliability (I.routeOfCustomerPath w) ∧
        I.routeReliability (I.routeOfCustomerPath w) < 1 / 2 ∧
        I.customerOptCutRHS w sol < ∑ k ∈ nodeFinset w, I.canonicalCustomerVars sol k ∧
        ¬ I.SatisfiesCustomerOptCut w sol (I.canonicalCustomerVars sol) ∧
        (∀ lam : Fin 6 → ℝ, I.SatisfiesCustomerVarBound sol lam →
          I.SatisfiesCustomerOptCut w sol lam →
          ∑ k ∈ I.customers, lam k < I.firstStageRecourse sol) := by
  let I := counterexampleUnreliablePathInstance
  let r_good : List (Fin 6) := [0, 4, 5]
  let w : List (Fin 6) := [1, 2, 3]
  let sol := I.varsOfRouteSet {r_good}
  have hμ_tri : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]; intro _ _ _ _ _ _; exact abs_sub_le _ _ _
  have hσ_tri : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]; intro i j k hij hjk hik
    dsimp [I, counterexampleUnreliablePathInstance]; split_ifs <;> simp_all
  have hr_ne : I.IsNonEmptyRoute r_good := (I.isNonEmptyRoute_iff).mpr ⟨(I.isRoute_iff).mpr
    ((isDirectedPathFromTo_stopDigraph_iff).mpr ⟨by decide, by decide, rfl, rfl⟩), by decide⟩
  have hrel_good : I.routeReliability r_good = 1 := by
    rw [I.routeReliability_eq_of_var_eq_zero (by
      rw [I.routeVar_eq_list_sum (by decide)]
      simp [r_good, I, counterexampleUnreliablePathInstance, arcList_cons_cons, arcList_singleton])]
    rw [(by rw [I.routeMean_eq_list_sum (by decide)]; simp [r_good, I,
      counterexampleUnreliablePathInstance, arcList_cons_cons, arcList_singleton]; norm_num :
      I.routeMean r_good = 1)]
    simp [I, counterexampleUnreliablePathInstance]
  have hr_feas : I.IsFeasibleRoute r_good := (I.isFeasibleRoute_iff).mpr
    ⟨(I.isNonEmptyRoute_iff.mp hr_ne).1,
      by rw [hrel_good]; dsimp [I, counterexampleUnreliablePathInstance]; norm_num⟩
  have hR_good : I.IsValidRouteSet ({r_good} : Finset (List (Fin 6))) :=
    (I.isValidRouteSet_iff _).mpr ⟨fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hr_ne,
      by simp, by simp [I, counterexampleUnreliablePathInstance]⟩
  have hfeas_sol : I.IsFeasibleFirstStage sol := hR_good.isFeasibleFirstStage_varsOfRouteSet
    (fun _ _ ↦ abs_nonneg _) ⟨by simp [I, counterexampleUnreliablePathInstance],
      by simp [I, counterexampleUnreliablePathInstance]⟩
    hμ_tri (fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hr_feas) le_rfl
    (.inr (by simp [I, counterexampleUnreliablePathInstance]))
  have hcf_good : I.customerFinset r_good = {4} := by
    ext ⟨k, hk⟩
    simp only [StopInstance.mem_customerFinset_iff, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false, I, counterexampleUnreliablePathInstance, r_good]; omega
  have hrec_sol : I.firstStageRecourse sol = 1 := by
    rw [I.firstStageRecourse_def, hR_good.activeRoutes_varsOfRouteSet, I.solutionRecourse_def,
      Finset.sum_singleton, I.routeRecourse_def, hrel_good, hcf_good, Finset.sum_singleton]
    simp [I, counterexampleUnreliablePathInstance]
  have hsing_k : ∀ k ∈ ({1, 2, 3} : Finset (Fin 6)), I.singleCustomerReliability k = 0 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> (
      rw [I.singleCustomerReliability_def, I.routeReliability_eq_of_var_eq_zero (by
        rw [I.routeVar_eq_list_sum (by simp [StopInstance.routeOfCustomerPath_def, I,
          counterexampleUnreliablePathInstance])]
        simp [StopInstance.routeOfCustomerPath_def, I, counterexampleUnreliablePathInstance,
          arcList_cons_cons, arcList_singleton])]
      rw [ite_eq_right_iff]; intro hm; exfalso
      rw [I.routeMean_eq_list_sum (by simp [StopInstance.routeOfCustomerPath_def, I,
        counterexampleUnreliablePathInstance])] at hm
      simp [StopInstance.routeOfCustomerPath_def, I, counterexampleUnreliablePathInstance,
        arcList_cons_cons, arcList_singleton] at hm
      norm_num at hm)
  have hsing_4 : I.singleCustomerReliability 4 = 1 := by
    rw [I.singleCustomerReliability_def, I.routeOfCustomerPath_def]; exact hrel_good
  have hcust_eq : I.customers = {1, 2, 3, 4} := by
    ext ⟨k, hk⟩
    simp only [StopInstance.mem_customers_iff, Finset.mem_insert, Finset.mem_singleton,
      I, counterexampleUnreliablePathInstance]; omega
  have hopt_sol : ∀ s, I.IsFeasibleFirstStage s →
      I.firstStageRecourse s ≤ I.firstStageRecourse sol := fun s hs ↦ by
    have hpb := I.singleCustomerProfitBound_valid_of_relaxedFirstStage hμ_tri hσ_tri
      hs.isRelaxedFirstStage
    rw [I.satisfiesSingleCustomerProfitBound_iff, hcust_eq, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hsing_k 1 (by decide), hsing_k 2 (by decide), hsing_k 3 (by decide), hsing_4] at hpb
    have hy4 : s.y 4 ≤ 1 := by
      rcases hs.isIntegerRouteFlow.y_eq_zero_or_one 4 with h0 | h1 <;> linarith
    have hp4 : I.profit 4 = 1 := rfl
    rw [hp4] at hpb; linarith [hrec_sol]
  have hw_path : I.IsCustomerPath w := (I.isCustomerPath_iff).mpr
    ⟨(isDirectedPath_stopDigraph_iff).mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  have hrw_var : I.routeVar (I.routeOfCustomerPath w) = 2 := by
    rw [I.routeVar_eq_list_sum (I.isRoute_routeOfCustomerPath hw_path).nodup]
    simp [w, StopInstance.routeOfCustomerPath_def, I, counterexampleUnreliablePathInstance,
      arcList_cons_cons, arcList_singleton]; norm_num
  have hrw_rel_pos : 0 < I.routeReliability (I.routeOfCustomerPath w) := by
    rw [I.routeReliability_eq_cdf_zero_one (by rw [hrw_var]; norm_num)]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hrw_rel_lt : I.routeReliability (I.routeOfCustomerPath w) < 1 / 2 := by
    rw [I.routeReliability_eq_cdf_zero_one (by rw [hrw_var]; norm_num),
      ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    refine TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero ?_
    rw [(by rw [I.routeMean_eq_list_sum (I.isRoute_routeOfCustomerPath hw_path).nodup]; simp [w,
      StopInstance.routeOfCustomerPath_def, I, counterexampleUnreliablePathInstance,
      arcList_cons_cons, arcList_singleton]; norm_num : I.routeMean (I.routeOfCustomerPath w) = 5),
      hrw_var]
    exact div_neg_of_neg_of_pos (by dsimp [I, counterexampleUnreliablePathInstance]; norm_num)
      (Real.sqrt_pos.mpr (by norm_num))
  have hw_nodes : nodeFinset w = {1, 2, 3} := by simp [w, nodeFinset_def]
  have hx_arc : ∀ e ∈ arcFinset w, sol.x e = 0 := fun e he ↦ by
    have he' : e = (1, 2) ∨ e = (2, 3) := by
      simpa [w, arcFinset_cons_cons, arcFinset_singleton] using he
    have hnot : ∀ r ∈ ({r_good} : Finset (List (Fin 6))), e ∉ arcFinset r := fun r hr her ↦ by
      rcases Finset.mem_singleton.mp hr with rfl
      rcases he' with rfl | rfl <;>
        simp [r_good, arcFinset_cons_cons, arcFinset_singleton] at her
    rcases he' with rfl | rfl <;>
      exact I.varsOfRouteSet_x_eq_zero_of_notMem {r_good} (by decide) hnot
  have hrec_w_pos : 0 < I.routeRecourse (I.routeOfCustomerPath w) := by
    rw [I.routeRecourse_def, I.customerFinset_isRoute (I.isRoute_routeOfCustomerPath hw_path),
      I.pathInterior_routeOfCustomerPath, hw_nodes]
    exact (by simp [I, counterexampleUnreliablePathInstance] :
      ∑ k ∈ ({1, 2, 3} : Finset (Fin 6)), I.profit k = 3) ▸ mul_pos hrw_rel_pos (by norm_num)
  have hrhs_eq : I.customerOptCutRHS w sol = -I.routeRecourse (I.routeOfCustomerPath w) := by
    have hpub : I.setRecourseUB (nodeFinset w) = 0 := by
      rw [I.setRecourseUB_def, hw_nodes]
      exact Finset.sum_eq_zero fun k hk ↦ by rw [hsing_k k hk, zero_mul]
    rw [I.customerOptCutRHS_def, hpub, zero_mul, add_zero, Finset.sum_eq_zero hx_arc,
      arcFinset_card_of_nodup (by simp [w])]
    simp [w]; ring
  have hcanon0 : ∑ k ∈ nodeFinset w, I.canonicalCustomerVars sol k = 0 := by
    rw [hw_nodes]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [I.canonicalCustomerVars_apply, hR_good.activeRoutes_varsOfRouteSet, Finset.sum_filter,
      Finset.sum_singleton, hcf_good]
    simp only [Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> simp
  refine ⟨I, sol, w, hμ_tri, hσ_tri, le_rfl,
    by dsimp [I, counterexampleUnreliablePathInstance]; norm_num, hfeas_sol, by linarith,
    hopt_sol, hw_path, hrw_rel_pos, hrw_rel_lt, ?_, ?_, fun lam hvb hcut ↦ ?_⟩
  · rw [hrhs_eq, hcanon0]; linarith
  · rw [I.satisfiesCustomerOptCut_iff, hrhs_eq, hcanon0]; linarith
  · have hcut' := (I.satisfiesCustomerOptCut_iff w sol lam).mp hcut
    rw [hw_nodes, hrhs_eq] at hcut'
    have hk4 : (4 : Fin 6) ∈ I.customers := by simp [hcust_eq]
    have hvb4 := (I.satisfiesCustomerVarBound_iff sol lam).mp hvb 4 hk4
    have hy4 : sol.y 4 = 1 := (hfeas_sol.isIntegerRouteFlow.y_eq_one_iff hk4).mpr
      ⟨r_good, hR_good.activeRoutes_varsOfRouteSet ▸ Finset.mem_singleton_self _,
        by simp [hcf_good]⟩
    have hp4 : I.profit 4 = 1 := rfl
    rw [hy4, hsing_4, hp4] at hvb4
    rw [hcust_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hcut'
    linarith [hrec_sol]

end CustomerBasedCuts

end Papers.arxiv_2608_29119
