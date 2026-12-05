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

public import Papers.arxiv_2608_29119.RouteReconstruction
public import Papers.arxiv_2608_29119.TimeBudgetLifting

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Stochastic Team Orienteering Problem: Sedrakyan Lifting

Formalization of Sedrakyan's lifting (`\label{ssec:cl}` of *The Stochastic Team Orienteering
Problem*, `arXiv:2608.29119`), proved under standard Lean axioms:

1. **Sedrakyan's inequality and arc counting**: `sedrakyan_ineq` via Cauchy–Schwarz, the arc
   variance and standard-deviation bounds `sedrakyan_arc_var_ineq` (`\eqref{sed1}`) and
   `sedrakyan_arc_std_ineq` (`\eqref{sed2}`), and the route arc-count identity
   `StopInstance.arcFinset_card_eq_customerFinset_card_add_one`.
2. **Nonlinear chance-constraint equivalence and linearization**: `stdNormalQuantile`, exact
   equivalence `StopInstance.routeMean_add_quantile_mul_sqrt_routeVar_le_iff`, the arc-sum form
   `StopInstance.nonlinearChanceConstraint_iff` (`\eqref{eq:nlcc}`), and the Sedrakyan linear
   relaxation `StopInstance.sedrakyan_linear_chance_constraint` (`\eqref{eq:lin_cc}`).
3. **Lifted STOP instance and first-stage soundness**: `StopInstance.sedrakyanLiftedMean`,
   `StopInstance.sedrakyanLift`, preservation of the mean triangle inequality
   (`sedrakyanLift_meanTriangleIneq`), lifted route-mean feasibility
   (`sedrakyanLift_routeMean_le_Tmax`), full $A$-domain first-stage reconstruction
   (`IsValidRouteSet.isRelaxedFirstStage_sedrakyanLift_varsOfRouteSet`), and flow-lifting from
   any feasible first-stage solution
   (`exists_z_sedrakyanLift_isRelaxedFirstStage_of_isFeasibleFirstStage`).
4. **Literal $\hat{A}$-domain discrepancy**: formalization of the literal customer-arc lifted
   flow-balance and bound constraints (`SatisfiesLiteralCustomerArcSedrakyanFlowBalance`,
   `SatisfiesLiteralCustomerArcSedrakyanFlowUB`, `SatisfiesLiteralCustomerArcSedrakyanFlowLB`),
   the general impossibility theorem `not_literalCustomerArcSedrakyan_feasible_of_path_two`, and a
   concrete `Fin 4` witness `exists_sedrakyanLift_feasible_A_infeasible_Ahat`.

## Main declarations

- `Papers.arxiv_2608_29119.sedrakyan_ineq`,
  `Papers.arxiv_2608_29119.sedrakyan_arc_var_ineq`,
  `Papers.arxiv_2608_29119.sedrakyan_arc_std_ineq`,
  `Papers.arxiv_2608_29119.StopInstance.arcFinset_card_eq_customerFinset_card_add_one`
- `Papers.arxiv_2608_29119.stdNormalQuantile`,
  `Papers.arxiv_2608_29119.StopInstance.routeMean_add_quantile_mul_sqrt_routeVar_le_iff`,
  `Papers.arxiv_2608_29119.StopInstance.nonlinearChanceConstraint_iff`,
  `Papers.arxiv_2608_29119.StopInstance.sedrakyan_linear_chance_constraint`
- `Papers.arxiv_2608_29119.StopInstance`: `sedrakyanLiftedMean`, `sedrakyanLift`,
  `sedrakyanLift_meanTriangleIneq`, `sedrakyanLift_routeMean_le_Tmax`,
  `routeMean_le_sedrakyanLift_routeMean`,
  `IsValidRouteSet.isRelaxedFirstStage_sedrakyanLift_varsOfRouteSet`,
  `exists_z_sedrakyanLift_isRelaxedFirstStage_of_isFeasibleFirstStage`
- `Papers.arxiv_2608_29119.StopInstance`:
  `SatisfiesLiteralCustomerArcSedrakyanFlowBalance`,
  `SatisfiesLiteralCustomerArcSedrakyanFlowUB`,
  `SatisfiesLiteralCustomerArcSedrakyanFlowLB`,
  `not_literalCustomerArcSedrakyan_feasible_of_path_two`,
  `Papers.arxiv_2608_29119.exists_sedrakyanLift_feasible_A_infeasible_Ahat`

## Source correspondence

`main.tex` (`\label{ssec:cl}`, `\eqref{eq:nlcc}`, `\eqref{sed1}`,
`\eqref{sed2}`, `\eqref{eq:lin_cc}`, lines 873–924).

## Formalization Notes

In `main.tex:919–921`, the Sedrakyan-lifted flow-balance, upper-bound, and lower-bound constraints
are written over $\hat{A}$ (customer-to-customer arcs) rather than $A$ (`fullArcFinset V`).
Summing flow balance strictly over $\hat{A}$ leaves the final customer $k_2$ on any route with at
least two customers with zero outgoing flow in $\hat{A}$, forcing $z_{k_1 k_2} \le 0$ and
contradicting the lower-bound constraint whenever $\mu^{\mathrm{lift}}_{1 k_1} +
\mu^{\mathrm{lift}}_{k_1 k_2} > 0$ (`not_literalCustomerArcSedrakyan_feasible_of_path_two`,
`exists_sedrakyanLift_feasible_A_infeasible_Ahat`). Replacing $\hat{A}$ by $A$ (`sedrakyanLift`)
restores full soundness (`isRelaxedFirstStage_sedrakyanLift_varsOfRouteSet`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Sedrakyan's Inequality and Route Arc Counting -/

section SedrakyanInequality

/-- **Sedrakyan's inequality** (Engel's form / Titu's lemma) on real finset sums, proved from
Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) applied to `a k / √(b k)` and `√(b k)`. -/
theorem sedrakyan_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ k ∈ s, 0 < b k) :
    (∑ k ∈ s, a k) ^ 2 / (∑ k ∈ s, b k) ≤ ∑ k ∈ s, a k ^ 2 / b k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ a k / √(b k)) (fun k ↦ √(b k))
  have hprod : ∑ k ∈ s, (a k / √(b k)) * √(b k) = ∑ k ∈ s, a k :=
    Finset.sum_congr rfl fun k hk ↦ div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hb k hk)).ne'
  have hf2 : ∑ k ∈ s, (a k / √(b k)) ^ 2 = ∑ k ∈ s, a k ^ 2 / b k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [div_pow, Real.sq_sqrt (hb k hk).le]
  have hg2 : ∑ k ∈ s, (√(b k)) ^ 2 = ∑ k ∈ s, b k :=
    Finset.sum_congr rfl fun k hk ↦ Real.sq_sqrt (hb k hk).le
  rw [hprod, hf2, hg2] at hcs
  have hden : 0 ≤ ∑ k ∈ s, b k := Finset.sum_nonneg fun k hk ↦ (hb k hk).le
  have hrhs : 0 ≤ ∑ k ∈ s, a k ^ 2 / b k :=
    Finset.sum_nonneg fun k hk ↦ div_nonneg (sq_nonneg _) (hb k hk).le
  exact div_le_of_le_mul₀ hden hrhs hcs

/-- Sedrakyan arc variance lower bound (`\eqref{sed1}`): for `0 ≤ x e ≤ 1` on a nonempty arc set
`s`, `(∑ e ∈ s, √(σSq e) * x e) ^ 2 / s.card ≤ ∑ e ∈ s, σSq e * x e`. -/
theorem sedrakyan_arc_var_ineq {V : Type*} (s : Finset (V × V)) (hs : s.Nonempty)
    (σSq : V × V → ℝ≥0) (x : V × V → ℝ) (hx : ∀ e ∈ s, 0 ≤ x e ∧ x e ≤ 1) :
    (∑ e ∈ s, √(σSq e : ℝ) * x e) ^ 2 / (s.card : ℝ) ≤ ∑ e ∈ s, (σSq e : ℝ) * x e := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun e ↦ √(σSq e : ℝ) * x e)
  have hsum : ∑ e ∈ s, (√(σSq e : ℝ) * x e) ^ 2 ≤ ∑ e ∈ s, (σSq e : ℝ) * x e := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _), sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hx e he).1 (hx e he).2) (NNReal.coe_nonneg _)
  refine (div_le_iff₀ hcard_pos).mpr (hcs.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hsum hcard_pos.le

/-- Sedrakyan arc standard-deviation lower bound (`\eqref{sed2}`): for `0 ≤ x e ≤ 1` on a
nonempty arc set `s`, `(∑ e ∈ s, √(σSq e) * x e) / √(s.card) ≤ √(∑ e ∈ s, σSq e * x e)`. -/
theorem sedrakyan_arc_std_ineq {V : Type*} (s : Finset (V × V)) (hs : s.Nonempty)
    (σSq : V × V → ℝ≥0) (x : V × V → ℝ) (hx : ∀ e ∈ s, 0 ≤ x e ∧ x e ≤ 1) :
    (∑ e ∈ s, √(σSq e : ℝ) * x e) / √(s.card : ℝ) ≤ √(∑ e ∈ s, (σSq e : ℝ) * x e) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact sedrakyan_arc_var_ineq s hs σSq x hx

/-- For every route `r`, the number of arcs equals the number of visited customers plus one:
`|A(r)| = |\hat{N}(r)| + 1`. -/
theorem StopInstance.arcFinset_card_eq_customerFinset_card_add_one {V : Type*} [DecidableEq V]
    (I : StopInstance V) {r : List V} (hr : I.IsRoute r) :
    (arcFinset r).card = (I.customerFinset r).card + 1 := by
  have hnd : r.Nodup := hr.nodup
  have hw_nd : (Digraph.pathInterior r).Nodup := hnd.sublist
    (List.IsInfix.sublist ⟨[I.source], [I.sink], by
      simpa [List.append_assoc] using hr.eq_cons_pathInterior_concat.symm⟩)
  have hlen : r.length = (Digraph.pathInterior r).length + 2 := by
    conv_lhs => rw [hr.eq_cons_pathInterior_concat]
    simp
  have hcust : (I.customerFinset r).card = (Digraph.pathInterior r).length := by
    rw [I.customerFinset_isRoute hr, nodeFinset_def, List.toFinset_card_of_nodup hw_nd]
  rw [arcFinset_card_of_nodup hnd, hlen, hcust]
  omega

/-- Every route contains at least one arc (`1 ≤ (arcFinset r).card`). -/
theorem StopInstance.one_le_arcFinset_card {V : Type*} [DecidableEq V] (I : StopInstance V)
    {r : List V} (hr : I.IsRoute r) : 1 ≤ (arcFinset r).card := by
  rw [I.arcFinset_card_eq_customerFinset_card_add_one hr]
  exact Nat.le_add_left 1 _

/-- Every route has a nonempty arc set `(arcFinset r).Nonempty`. -/
theorem StopInstance.arcFinset_nonempty {V : Type*} [DecidableEq V] (I : StopInstance V)
    {r : List V} (hr : I.IsRoute r) : (arcFinset r).Nonempty :=
  Finset.card_pos.mp (I.one_le_arcFinset_card hr)

end SedrakyanInequality

/-! ### Section 2: Nonlinear Chance Constraint Equivalence and Linearization -/

section ChanceConstraintLinearization

/-- Standard normal quantile $q^{\mathcal{N}}_{\alpha}$ for $\mathcal{N}(0, 1)$. -/
noncomputable def stdNormalQuantile (α : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).quantile α

/-- Definitional expansion of `stdNormalQuantile`. -/
lemma stdNormalQuantile_def (α : ℝ) :
    stdNormalQuantile α = (ProbabilityTheory.gaussianReal 0 1).quantile α := by rfl

/-- Standard normal quantiles at probability levels `1 / 2 ≤ α < 1` are nonnegative. -/
theorem nonneg_stdNormalQuantile {α : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α < 1) :
    0 ≤ stdNormalQuantile α :=
  nonneg_quantile_gaussianReal_zero_one hα hα1

/-- Equivalence between the mean-plus-quantile-std bound and route chance-constraint feasibility,
valid for all route variances `I.routeVar r : ℝ≥0` (including `0`). -/
theorem StopInstance.routeMean_add_quantile_mul_sqrt_routeVar_le_iff {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (r : List V) {hα0 : 0 < I.α} {hα1 : I.α < 1} :
    I.routeMean r + stdNormalQuantile I.α * √(I.routeVar r : ℝ) ≤ I.Tmax ↔
      I.α ≤ I.routeReliability r := by
  by_cases hv : I.routeVar r = 0
  · rw [hv, NNReal.coe_zero, Real.sqrt_zero, mul_zero, add_zero,
      I.routeReliability_eq_of_var_eq_zero hv]
    split_ifs with h
    · exact ⟨fun _ ↦ hα1.le, fun _ ↦ h⟩
    · exact ⟨fun hm ↦ absurd hm h, fun hle ↦ absurd (hα0.trans_le hle) (lt_irrefl 0)⟩
  · have hsqrt : 0 < √(I.routeVar r : ℝ) :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    rw [I.routeReliability_eq_cdf_zero_one hv, stdNormalQuantile_def]
    have hq : I.α = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((ProbabilityTheory.gaussianReal 0 1).quantile I.α) :=
      (cdf_gaussianReal_quantile 0 one_ne_zero hα0 hα1).symm
    conv_rhs => rw [hq]
    rw [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
      le_div_iff₀ hsqrt]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Nonlinear chance-constraint equivalence (`\eqref{eq:nlcc}`): on any route `r` whose arcs all
carry `sol.x e = 1`, the nonlinear standard-deviation constraint is equivalent to `I.α ≤ δ_r`. -/
theorem StopInstance.nonlinearChanceConstraint_iff {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) {r : List V} {sol : FirstStageVars V}
    (hx : ∀ e ∈ arcFinset r, sol.x e = 1) (hα0 : 0 < I.α) (hα1 : I.α < 1) :
    (∑ e ∈ arcFinset r, I.μ e.1 e.2 * sol.x e) +
        stdNormalQuantile I.α * √(∑ e ∈ arcFinset r, (I.σSq e.1 e.2 : ℝ) * sol.x e) ≤
      I.Tmax ↔ I.α ≤ I.routeReliability r := by
  have hmean : ∑ e ∈ arcFinset r, I.μ e.1 e.2 * sol.x e = I.routeMean r := by
    rw [I.routeMean_def]
    exact Finset.sum_congr rfl fun e he ↦ by rw [hx e he, mul_one]
  have hvar : ∑ e ∈ arcFinset r, (I.σSq e.1 e.2 : ℝ) * sol.x e = (I.routeVar r : ℝ) := by
    rw [I.routeVar_def, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun e he ↦ by rw [hx e he, mul_one]
  rw [hmean, hvar]
  exact I.routeMean_add_quantile_mul_sqrt_routeVar_le_iff r (hα0 := hα0) (hα1 := hα1)

/-- Sedrakyan linear relaxation (`\eqref{eq:lin_cc}`): every feasible route `r` under `1 / 2 ≤
I.α < 1` satisfies the linearized chance constraint with arc weights
`μ_{ij} + q^{\mathcal{N}}_\alpha \sigma_{ij} / \sqrt{|A(r)|}`. -/
theorem StopInstance.sedrakyan_linear_chance_constraint {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) {r : List V} {sol : FirstStageVars V}
    (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) (hr : I.IsFeasibleRoute r)
    (hx : ∀ e ∈ arcFinset r, sol.x e = 1) :
    ∑ e ∈ arcFinset r,
        (I.μ e.1 e.2 +
          stdNormalQuantile I.α * √(I.σSq e.1 e.2 : ℝ) / √((arcFinset r).card : ℝ)) *
          sol.x e ≤ I.Tmax := by
  obtain ⟨hroute, hrel⟩ := (I.isFeasibleRoute_iff).mp hr
  have hα0 : 0 < I.α := lt_of_lt_of_le (by norm_num) hα
  have hq : 0 ≤ stdNormalQuantile I.α := nonneg_stdNormalQuantile hα hα1
  have hnl := (I.nonlinearChanceConstraint_iff hx hα0 hα1).mpr hrel
  have hx_bnd : ∀ e ∈ arcFinset r, 0 ≤ sol.x e ∧ sol.x e ≤ 1 := fun e he ↦ by
    rw [hx e he]; norm_num
  have hsed := sedrakyan_arc_std_ineq (arcFinset r) (I.arcFinset_nonempty hroute)
    (fun e ↦ I.σSq e.1 e.2) sol.x hx_bnd
  have hmul : stdNormalQuantile I.α *
      ((∑ e ∈ arcFinset r, √(I.σSq e.1 e.2 : ℝ) * sol.x e) / √((arcFinset r).card : ℝ)) ≤
      stdNormalQuantile I.α * √(∑ e ∈ arcFinset r, (I.σSq e.1 e.2 : ℝ) * sol.x e) :=
    mul_le_mul_of_nonneg_left hsed hq
  have hsum_eq :
      ∑ e ∈ arcFinset r,
        (I.μ e.1 e.2 +
          stdNormalQuantile I.α * √(I.σSq e.1 e.2 : ℝ) / √((arcFinset r).card : ℝ)) *
          sol.x e =
        (∑ e ∈ arcFinset r, I.μ e.1 e.2 * sol.x e) +
          stdNormalQuantile I.α *
            ((∑ e ∈ arcFinset r, √(I.σSq e.1 e.2 : ℝ) * sol.x e) /
              √((arcFinset r).card : ℝ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, mul_assoc, ← Finset.sum_div,
      ← Finset.mul_sum, mul_div_assoc]
  rw [hsum_eq]
  linarith

end ChanceConstraintLinearization

/-! ### Section 3: Sedrakyan-Lifted Instance and First-Stage Soundness -/

section SedrakyanLiftedInstance

/-- Sedrakyan-lifted arc expectation
$\mu_{ij} + q^{\mathcal{N}}_\alpha \sigma_{ij} / \sqrt{C_{\mathrm{UB}}^1 + 1}$. -/
noncomputable def StopInstance.sedrakyanLiftedMean {V : Type*} (I : StopInstance V) (C1UB : ℝ)
    (i j : V) : ℝ :=
  I.μ i j + stdNormalQuantile I.α * √(I.σSq i j : ℝ) / √(C1UB + 1)

/-- Definitional expansion of `StopInstance.sedrakyanLiftedMean`. -/
lemma StopInstance.sedrakyanLiftedMean_def {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    I.sedrakyanLiftedMean C1UB =
      fun i j ↦ I.μ i j + stdNormalQuantile I.α * √(I.σSq i j : ℝ) / √(C1UB + 1) := by rfl

/-- Pointwise evaluation of `StopInstance.sedrakyanLiftedMean`. -/
@[simp, grind =] theorem StopInstance.sedrakyanLiftedMean_apply {V : Type*} (I : StopInstance V)
    (C1UB : ℝ) (i j : V) :
    I.sedrakyanLiftedMean C1UB i j =
      I.μ i j + stdNormalQuantile I.α * √(I.σSq i j : ℝ) / √(C1UB + 1) := by rfl

/-- The Sedrakyan-lifted STOP instance obtained by replacing `I.μ` with
`I.sedrakyanLiftedMean C1UB`. -/
noncomputable def StopInstance.sedrakyanLift {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    StopInstance V :=
  { I with μ := I.sedrakyanLiftedMean C1UB }

/-- Definitional expansion of `StopInstance.sedrakyanLift`. -/
lemma StopInstance.sedrakyanLift_def {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    I.sedrakyanLift C1UB = { I with μ := I.sedrakyanLiftedMean C1UB } := by rfl

@[simp] theorem StopInstance.sedrakyanLift_source {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    (I.sedrakyanLift C1UB).source = I.source := by rfl
@[simp] theorem StopInstance.sedrakyanLift_sink {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    (I.sedrakyanLift C1UB).sink = I.sink := by rfl
@[simp] theorem StopInstance.sedrakyanLift_profit {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    (I.sedrakyanLift C1UB).profit = I.profit := by rfl
@[simp] theorem StopInstance.sedrakyanLift_μ {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    (I.sedrakyanLift C1UB).μ = I.sedrakyanLiftedMean C1UB := by rfl
@[simp] theorem StopInstance.sedrakyanLift_σSq {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    (I.sedrakyanLift C1UB).σSq = I.σSq := by rfl
@[simp] theorem StopInstance.sedrakyanLift_Tmax {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    (I.sedrakyanLift C1UB).Tmax = I.Tmax := by rfl
@[simp] theorem StopInstance.sedrakyanLift_α {V : Type*} (I : StopInstance V) (C1UB : ℝ) :
    (I.sedrakyanLift C1UB).α = I.α := by rfl
@[simp] theorem StopInstance.sedrakyanLift_fleetSize {V : Type*} (I : StopInstance V)
    (C1UB : ℝ) : (I.sedrakyanLift C1UB).fleetSize = I.fleetSize := by rfl

@[simp] theorem StopInstance.sedrakyanLift_customers {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (C1UB : ℝ) : (I.sedrakyanLift C1UB).customers = I.customers := by
  rw [StopInstance.customers_def, StopInstance.customers_def, I.sedrakyanLift_source,
    I.sedrakyanLift_sink]

@[simp] theorem StopInstance.sedrakyanLift_customerFinset {V : Type*} [DecidableEq V]
    (I : StopInstance V) (C1UB : ℝ) (w : List V) :
    (I.sedrakyanLift C1UB).customerFinset w = I.customerFinset w := by
  rw [StopInstance.customerFinset_def, StopInstance.customerFinset_def, I.sedrakyanLift_source,
    I.sedrakyanLift_sink]

@[simp] theorem StopInstance.sedrakyanLift_customerArcFinset {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) :
    (I.sedrakyanLift C1UB).customerArcFinset = I.customerArcFinset := by
  rw [StopInstance.customerArcFinset_def, StopInstance.customerArcFinset_def,
    I.sedrakyanLift_source, I.sedrakyanLift_sink]

theorem StopInstance.sedrakyanLift_isRoute {V : Type*} (I : StopInstance V) (C1UB : ℝ)
    (r : List V) : (I.sedrakyanLift C1UB).IsRoute r ↔ I.IsRoute r := by
  rw [StopInstance.isRoute_iff, StopInstance.isRoute_iff, I.sedrakyanLift_source,
    I.sedrakyanLift_sink]

theorem StopInstance.sedrakyanLift_isNonEmptyRoute {V : Type*} (I : StopInstance V)
    (C1UB : ℝ) (r : List V) : (I.sedrakyanLift C1UB).IsNonEmptyRoute r ↔ I.IsNonEmptyRoute r := by
  simp [StopInstance.isNonEmptyRoute_iff]

theorem StopInstance.sedrakyanLift_isValidRouteSet {V : Type*} [DecidableEq V]
    (I : StopInstance V) (C1UB : ℝ) (R : Finset (List V)) :
    (I.sedrakyanLift C1UB).IsValidRouteSet R ↔ I.IsValidRouteSet R := by
  simp [StopInstance.isValidRouteSet_iff]

@[simp] theorem StopInstance.sedrakyanLift_activeRoutes {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) :
    (I.sedrakyanLift C1UB).activeRoutes sol = I.activeRoutes sol := by
  ext r
  simp [StopInstance.mem_activeRoutes_iff]

@[simp] theorem StopInstance.sedrakyanLift_varsOfRouteSet_x {V : Type*} [DecidableEq V]
    (I : StopInstance V) (C1UB : ℝ) (R : Finset (List V)) :
    ((I.sedrakyanLift C1UB).varsOfRouteSet R).x = (I.varsOfRouteSet R).x := by
  funext e
  by_cases h : e = (I.source, I.sink)
  · rw [h]
    change ((I.sedrakyanLift C1UB).varsOfRouteSet R).x
        ((I.sedrakyanLift C1UB).source, (I.sedrakyanLift C1UB).sink) = _
    rw [StopInstance.varsOfRouteSet_x_source_sink, StopInstance.varsOfRouteSet_x_source_sink,
      I.sedrakyanLift_fleetSize]
  · have h' : e ≠ ((I.sedrakyanLift C1UB).source, (I.sedrakyanLift C1UB).sink) := by simpa using h
    rw [StopInstance.varsOfRouteSet_x_of_ne _ R h', StopInstance.varsOfRouteSet_x_of_ne I R h]

@[simp] theorem StopInstance.sedrakyanLift_varsOfRouteSet_y {V : Type*} [DecidableEq V]
    (I : StopInstance V) (C1UB : ℝ) (R : Finset (List V)) :
    ((I.sedrakyanLift C1UB).varsOfRouteSet R).y = (I.varsOfRouteSet R).y := by
  funext k
  simp [StopInstance.varsOfRouteSet_y]

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma sedrakyanLift_meanTriangleIneq_aux {V : Type*} {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1)
    {C1UB : ℝ} (hden : 0 ≤ √(C1UB + 1)) : (I.sedrakyanLift C1UB).MeanTriangleIneq := by
  rw [StopInstance.meanTriangleIneq_def]
  intro i j k hij hjk hik
  simp only [StopInstance.sedrakyanLift_μ, StopInstance.sedrakyanLiftedMean_apply]
  have hμ_le := (I.meanTriangleIneq_def ▸ hμ) i j k hij hjk hik
  have hσ_le : (I.σSq i k : ℝ) ≤ (I.σSq i j : ℝ) + (I.σSq j k : ℝ) := by
    exact_mod_cast (I.varTriangleIneq_def ▸ hσ) i j k hij hjk hik
  have hsqrt_le : √(I.σSq i k : ℝ) ≤ √(I.σSq i j : ℝ) + √(I.σSq j k : ℝ) :=
    (Real.sqrt_le_sqrt hσ_le).trans
      (sqrt_add_le_sqrt_add_sqrt (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  have hq : 0 ≤ stdNormalQuantile I.α := nonneg_stdNormalQuantile hα hα1
  have hdiv :
      stdNormalQuantile I.α * √(I.σSq i k : ℝ) / √(C1UB + 1) ≤
        stdNormalQuantile I.α * √(I.σSq i j : ℝ) / √(C1UB + 1) +
          stdNormalQuantile I.α * √(I.σSq j k : ℝ) / √(C1UB + 1) := by
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hq) hden
  linarith

private lemma sedrakyanLift_meanTriangleIneq_raw {V : Type*} {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1)
    (C1UB : ℝ) : (I.sedrakyanLift C1UB).MeanTriangleIneq :=
  sedrakyanLift_meanTriangleIneq_aux hμ hσ hα hα1 (Real.sqrt_nonneg _)

/-- The Sedrakyan-lifted STOP instance preserves the mean travel-time triangle inequality when
both mean and variance triangle inequalities hold, `1 / 2 ≤ I.α < 1`, and `0 ≤ C1UB`. -/
theorem StopInstance.sedrakyanLift_meanTriangleIneq {V : Type*} {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1)
    {C1UB : ℝ} (hC : 0 ≤ C1UB) : (I.sedrakyanLift C1UB).MeanTriangleIneq :=
  sedrakyanLift_meanTriangleIneq_aux hμ hσ hα hα1 (Real.sqrt_pos.mpr (by linarith)).le

/-- Any chance-feasible route `r` with at most `C1UB` customers has Sedrakyan-lifted expected
travel time at most `I.Tmax`. -/
theorem StopInstance.sedrakyanLift_routeMean_le_Tmax {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (C1UB : ℝ) (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) {r : List V}
    (hr : I.IsFeasibleRoute r) (hcard : ((I.customerFinset r).card : ℝ) ≤ C1UB) :
    (I.sedrakyanLift C1UB).routeMean r ≤ I.Tmax := by
  let sol1 : FirstStageVars V := { x := fun _ ↦ 1, y := fun _ ↦ 0, z := fun _ ↦ 0 }
  have hlin := I.sedrakyan_linear_chance_constraint (sol := sol1) hα hα1 hr (fun _ _ ↦ rfl)
  have hroute := ((I.isFeasibleRoute_iff).mp hr).1
  have hcard_eq : ((arcFinset r).card : ℝ) = ((I.customerFinset r).card : ℝ) + 1 := by
    exact_mod_cast I.arcFinset_card_eq_customerFinset_card_add_one hroute
  have hsqrt_pos : 0 < √((arcFinset r).card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (I.one_le_arcFinset_card hroute))
  have hsqrt_le : √((arcFinset r).card : ℝ) ≤ √(C1UB + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hq : 0 ≤ stdNormalQuantile I.α := nonneg_stdNormalQuantile hα hα1
  rw [(I.sedrakyanLift C1UB).routeMean_def]
  refine le_trans (Finset.sum_le_sum fun e _ ↦ ?_) hlin
  simp only [StopInstance.sedrakyanLift_μ, StopInstance.sedrakyanLiftedMean_apply, sol1, mul_one]
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_left (mul_nonneg hq (Real.sqrt_nonneg _)) hsqrt_pos hsqrt_le)

/-- Sedrakyan lifting never decreases route expectations when `1 / 2 ≤ I.α < 1`. -/
theorem StopInstance.routeMean_le_sedrakyanLift_routeMean {V : Type*} [DecidableEq V]
    (I : StopInstance V) (C1UB : ℝ) (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) (r : List V) :
    I.routeMean r ≤ (I.sedrakyanLift C1UB).routeMean r := by
  rw [I.routeMean_def, (I.sedrakyanLift C1UB).routeMean_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hq : 0 ≤ stdNormalQuantile I.α := nonneg_stdNormalQuantile hα hα1
  have hadd : 0 ≤ stdNormalQuantile I.α * √(I.σSq e.1 e.2 : ℝ) / √(C1UB + 1) :=
    div_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  simp only [StopInstance.sedrakyanLift_μ, StopInstance.sedrakyanLiftedMean_apply]
  linarith

/-- Any solution with nonnegative `x` satisfying the Sedrakyan-lifted flow upper bound
automatically satisfies `I.SatisfiesFlowUB`. -/
theorem StopInstance.satisfiesFlowUB_of_sedrakyanLift {V : Type*} [Fintype V] [DecidableEq V]
    {I : StopInstance V} {C1UB : ℝ} {sol : FirstStageVars V}
    (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) (hx : ∀ e ∈ fullArcFinset V, 0 ≤ sol.x e)
    (hub : (I.sedrakyanLift C1UB).SatisfiesFlowUB sol) : I.SatisfiesFlowUB sol := by
  rw [StopInstance.satisfiesFlowUB_iff] at hub ⊢
  intro e he
  have hq : 0 ≤ stdNormalQuantile I.α := nonneg_stdNormalQuantile hα hα1
  have hadd : 0 ≤ stdNormalQuantile I.α * √(I.σSq e.2 I.sink : ℝ) / √(C1UB + 1) :=
    div_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h1 := hub e he
  simp only [StopInstance.sedrakyanLift_Tmax, StopInstance.sedrakyanLift_sink,
    StopInstance.sedrakyanLift_μ, StopInstance.sedrakyanLiftedMean_apply] at h1
  have h2 :
      (I.Tmax - (I.μ e.2 I.sink +
          stdNormalQuantile I.α * √(I.σSq e.2 I.sink : ℝ) / √(C1UB + 1))) * sol.x e ≤
        (I.Tmax - I.μ e.2 I.sink) * sol.x e :=
    mul_le_mul_of_nonneg_right (by linarith) (hx e he)
  exact h1.trans h2

/-- Any solution with nonnegative `x` satisfying the Sedrakyan-lifted flow lower bound
automatically satisfies `I.SatisfiesFlowLB`. -/
theorem StopInstance.satisfiesFlowLB_of_sedrakyanLift {V : Type*} [Fintype V] [DecidableEq V]
    {I : StopInstance V} {C1UB : ℝ} {sol : FirstStageVars V}
    (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) (hx : ∀ e ∈ fullArcFinset V, 0 ≤ sol.x e)
    (hlb : (I.sedrakyanLift C1UB).SatisfiesFlowLB sol) : I.SatisfiesFlowLB sol := by
  rw [StopInstance.satisfiesFlowLB_iff] at hlb ⊢
  intro e he
  have hq : 0 ≤ stdNormalQuantile I.α := nonneg_stdNormalQuantile hα hα1
  have h1 : 0 ≤ stdNormalQuantile I.α * √(I.σSq I.source e.1 : ℝ) / √(C1UB + 1) :=
    div_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ stdNormalQuantile I.α * √(I.σSq e.1 e.2 : ℝ) / √(C1UB + 1) :=
    div_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hlb_e := hlb e he
  simp only [StopInstance.sedrakyanLift_source, StopInstance.sedrakyanLift_μ,
    StopInstance.sedrakyanLiftedMean_apply] at hlb_e
  have hle :
      (I.μ I.source e.1 + I.μ e.1 e.2) * sol.x e ≤
        (I.μ I.source e.1 + stdNormalQuantile I.α * √(I.σSq I.source e.1 : ℝ) / √(C1UB + 1) +
          (I.μ e.1 e.2 + stdNormalQuantile I.α * √(I.σSq e.1 e.2 : ℝ) / √(C1UB + 1))) *
          sol.x e :=
    mul_le_mul_of_nonneg_right (by linarith) (hx e he)
  exact hle.trans hlb_e

/-- Full $A$-domain soundness of Sedrakyan lifting: from any valid route set `R` of
chance-feasible routes with at most `C1UB` customers each, the reconstructed arrival-time flow
`(I.sedrakyanLift C1UB).varsOfRouteSet R` satisfies all four lifted constraints
(`SatisfiesFlowBalance`, `SatisfiesFlowUB`, `SatisfiesFlowLB`, `SatisfiesDepotFlow`) inside
`(I.sedrakyanLift C1UB).IsRelaxedFirstStage`. -/
theorem StopInstance.IsValidRouteSet.isRelaxedFirstStage_sedrakyanLift_varsOfRouteSet
    {V : Type*} [Fintype V] [DecidableEq V] {I : StopInstance V} {C1UB : ℝ}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hσ_diag : I.σSq I.source I.source = 0 ∧ I.σSq I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) (hσ_tri : I.VarTriangleIneq)
    (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1)
    (hfeas : ∀ r ∈ R, I.IsFeasibleRoute r)
    (hcard : ∀ r ∈ R, ((I.customerFinset r).card : ℝ) ≤ C1UB)
    (hempty : R.card = I.fleetSize ∨ (I.sedrakyanLift C1UB).μ I.source I.sink ≤ I.Tmax) :
    (I.sedrakyanLift C1UB).IsRelaxedFirstStage ((I.sedrakyanLift C1UB).varsOfRouteSet R) := by
  have hq : 0 ≤ stdNormalQuantile I.α := nonneg_stdNormalQuantile hα hα1
  have hμ_lift_nonneg :
      ∀ e ∈ fullArcFinset V, 0 ≤ (I.sedrakyanLift C1UB).μ e.1 e.2 := by
    intro e he
    simp only [StopInstance.sedrakyanLift_μ, StopInstance.sedrakyanLiftedMean_apply]
    exact add_nonneg (hμ_nonneg e he)
      (div_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hμ_lift_diag :
      (I.sedrakyanLift C1UB).μ (I.sedrakyanLift C1UB).source (I.sedrakyanLift C1UB).source = 0 ∧
        (I.sedrakyanLift C1UB).μ (I.sedrakyanLift C1UB).sink (I.sedrakyanLift C1UB).sink = 0 := by
    simp [hμ_diag.1, hμ_diag.2, hσ_diag.1, hσ_diag.2]
  have hempty' :
      R.card = (I.sedrakyanLift C1UB).fleetSize ∨
        (I.sedrakyanLift C1UB).μ (I.sedrakyanLift C1UB).source (I.sedrakyanLift C1UB).sink ≤
          (I.sedrakyanLift C1UB).Tmax := by
    simpa using hempty
  exact StopInstance.IsValidRouteSet.isRelaxedFirstStage_varsOfRouteSet
    ((I.sedrakyanLift_isValidRouteSet C1UB R).mpr hR) hμ_lift_nonneg hμ_lift_diag
    (sedrakyanLift_meanTriangleIneq_raw hμ_tri hσ_tri hα hα1 C1UB)
    (fun r hr ↦ I.sedrakyanLift_routeMean_le_Tmax C1UB hα hα1 (hfeas r hr) (hcard r hr)) hempty'

/-- Flow-lifting soundness: any chance-constrained feasible first-stage solution `sol` whose
active routes visit at most `C1UB` customers admits lifted arrival-time flows `z` preserving
`(sol.x, sol.y)` and satisfying `(I.sedrakyanLift C1UB).IsRelaxedFirstStage`. -/
theorem StopInstance.exists_z_sedrakyanLift_isRelaxedFirstStage_of_isFeasibleFirstStage
    {V : Type*} [Fintype V] [DecidableEq V] {I : StopInstance V} {C1UB : ℝ}
    {sol : FirstStageVars V} (hsol : I.IsFeasibleFirstStage sol)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hσ_diag : I.σSq I.source I.source = 0 ∧ I.σSq I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) (hσ_tri : I.VarTriangleIneq)
    (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1)
    (hcard : ∀ r ∈ I.activeRoutes sol, ((I.customerFinset r).card : ℝ) ≤ C1UB)
    (hempty : (I.activeRoutes sol).card = I.fleetSize ∨
      (I.sedrakyanLift C1UB).μ I.source I.sink ≤ I.Tmax) :
    ∃ z : V × V → ℝ,
      (I.sedrakyanLift C1UB).IsRelaxedFirstStage { x := sol.x, y := sol.y, z := z } := by
  have hflow := hsol.isIntegerRouteFlow
  have hR := hflow.isValidRouteSet_activeRoutes
  have hrel := hR.isRelaxedFirstStage_sedrakyanLift_varsOfRouteSet hμ_nonneg hμ_diag hσ_diag
    hμ_tri hσ_tri hα hα1
    ((I.satisfiesChanceConstraints_iff sol).mp hsol.satisfiesChanceConstraints) hcard hempty
  have heq :
      (I.sedrakyanLift C1UB).varsOfRouteSet (I.activeRoutes sol) =
        { x := sol.x, y := sol.y,
          z := ((I.sedrakyanLift C1UB).varsOfRouteSet (I.activeRoutes sol)).z } := by
    ext e
    · rw [I.sedrakyanLift_varsOfRouteSet_x, hflow.varsOfRouteSet_x_eq]
    · rw [I.sedrakyanLift_varsOfRouteSet_y, hflow.varsOfRouteSet_y_eq]
    · rfl
  exact ⟨((I.sedrakyanLift C1UB).varsOfRouteSet (I.activeRoutes sol)).z, heq ▸ hrel⟩

end SedrakyanLiftedInstance

/-! ### Section 4: Literal $\hat{A}$-Domain Discrepancy and Counterexample -/

section LiteralCustomerArcDiscrepancy

/-- Literal Sedrakyan-lifted flow-balance constraints from `main.tex:919`, summed strictly over
customer-to-customer arcs `I.customerArcFinset` ($\hat{A}$). -/
def StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowBalance {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) : Prop :=
  ∀ k ∈ I.customers,
    ∑ e ∈ I.customerArcFinset.filter (·.1 = k), sol.z e -
      ∑ e ∈ I.customerArcFinset.filter (·.2 = k), sol.z e =
      ∑ e ∈ I.customerArcFinset.filter (·.1 = k),
        I.sedrakyanLiftedMean C1UB e.1 e.2 * sol.x e

/-- Definitional expansion of `StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowBalance`. -/
lemma StopInstance.satisfiesLiteralCustomerArcSedrakyanFlowBalance_def {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) :
    I.SatisfiesLiteralCustomerArcSedrakyanFlowBalance C1UB sol =
      (∀ k ∈ I.customers,
        ∑ e ∈ I.customerArcFinset.filter (·.1 = k), sol.z e -
          ∑ e ∈ I.customerArcFinset.filter (·.2 = k), sol.z e =
          ∑ e ∈ I.customerArcFinset.filter (·.1 = k),
            I.sedrakyanLiftedMean C1UB e.1 e.2 * sol.x e) := by rfl

/-- Characterization of `StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowBalance`. -/
@[simp, grind =]
theorem StopInstance.satisfiesLiteralCustomerArcSedrakyanFlowBalance_iff {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) :
    I.SatisfiesLiteralCustomerArcSedrakyanFlowBalance C1UB sol ↔
      ∀ k ∈ I.customers,
        ∑ e ∈ I.customerArcFinset.filter (·.1 = k), sol.z e -
          ∑ e ∈ I.customerArcFinset.filter (·.2 = k), sol.z e =
          ∑ e ∈ I.customerArcFinset.filter (·.1 = k),
            I.sedrakyanLiftedMean C1UB e.1 e.2 * sol.x e := by rfl

/-- Literal Sedrakyan-lifted flow upper-bound constraints from `main.tex:920`, quantified
strictly over `I.customerArcFinset` ($\hat{A}$). -/
def StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowUB {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) : Prop :=
  ∀ e ∈ I.customerArcFinset,
    sol.z e ≤ (I.Tmax - I.sedrakyanLiftedMean C1UB e.2 I.sink) * sol.x e

/-- Definitional expansion of `StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowUB`. -/
lemma StopInstance.satisfiesLiteralCustomerArcSedrakyanFlowUB_def {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) :
    I.SatisfiesLiteralCustomerArcSedrakyanFlowUB C1UB sol =
      (∀ e ∈ I.customerArcFinset,
        sol.z e ≤ (I.Tmax - I.sedrakyanLiftedMean C1UB e.2 I.sink) * sol.x e) := by rfl

/-- Characterization of `StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowUB`. -/
@[simp, grind =]
theorem StopInstance.satisfiesLiteralCustomerArcSedrakyanFlowUB_iff {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) :
    I.SatisfiesLiteralCustomerArcSedrakyanFlowUB C1UB sol ↔
      ∀ e ∈ I.customerArcFinset,
        sol.z e ≤ (I.Tmax - I.sedrakyanLiftedMean C1UB e.2 I.sink) * sol.x e := by rfl

/-- Literal Sedrakyan-lifted flow lower-bound constraints from `main.tex:921`, quantified
strictly over `I.customerArcFinset` ($\hat{A}$). -/
def StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowLB {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) : Prop :=
  ∀ e ∈ I.customerArcFinset,
    (I.sedrakyanLiftedMean C1UB I.source e.1 + I.sedrakyanLiftedMean C1UB e.1 e.2) * sol.x e ≤
      sol.z e

/-- Definitional expansion of `StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowLB`. -/
lemma StopInstance.satisfiesLiteralCustomerArcSedrakyanFlowLB_def {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) :
    I.SatisfiesLiteralCustomerArcSedrakyanFlowLB C1UB sol =
      (∀ e ∈ I.customerArcFinset,
        (I.sedrakyanLiftedMean C1UB I.source e.1 + I.sedrakyanLiftedMean C1UB e.1 e.2) *
          sol.x e ≤ sol.z e) := by rfl

/-- Characterization of `StopInstance.SatisfiesLiteralCustomerArcSedrakyanFlowLB`. -/
@[simp, grind =]
theorem StopInstance.satisfiesLiteralCustomerArcSedrakyanFlowLB_iff {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (C1UB : ℝ) (sol : FirstStageVars V) :
    I.SatisfiesLiteralCustomerArcSedrakyanFlowLB C1UB sol ↔
      ∀ e ∈ I.customerArcFinset,
        (I.sedrakyanLiftedMean C1UB I.source e.1 + I.sedrakyanLiftedMean C1UB e.1 e.2) *
          sol.x e ≤ sol.z e := by rfl

/-- General impossibility for the literal $\hat{A}$-domain Sedrakyan constraints: whenever an
integer route flow activates a route traversing a customer arc `(k₁, k₂) ∈ I.customerArcFinset`
followed by `(k₂, I.sink)` and `0 < (I.sedrakyanLift C1UB).μ I.source k₁ +
(I.sedrakyanLift C1UB).μ k₁ k₂`, the $\hat{A}$ flow-balance equation at `k₂` forces
`sol.z (k₁, k₂) ≤ 0`, contradicting the literal $\hat{A}$ lower bound `0 < sol.z (k₁, k₂)`. -/
theorem StopInstance.not_literalCustomerArcSedrakyan_feasible_of_path_two {V : Type*}
    [Fintype V] [DecidableEq V] {I : StopInstance V} {C1UB : ℝ} {sol : FirstStageVars V}
    (hflow : I.IsIntegerRouteFlow sol) {r : List V} (hr : r ∈ I.activeRoutes sol)
    {k₁ k₂ : V} (hk : (k₁, k₂) ∈ I.customerArcFinset) (hk₁₂ : (k₁, k₂) ∈ arcFinset r)
    (hk₂s : (k₂, I.sink) ∈ arcFinset r)
    (hpos : 0 < (I.sedrakyanLift C1UB).μ I.source k₁ + (I.sedrakyanLift C1UB).μ k₁ k₂)
    (hbal : I.SatisfiesLiteralCustomerArcSedrakyanFlowBalance C1UB sol)
    (hub : I.SatisfiesLiteralCustomerArcSedrakyanFlowUB C1UB sol)
    (hlb : I.SatisfiesLiteralCustomerArcSedrakyanFlowLB C1UB sol) : False := by
  have hk_props := (I.mem_customerArcFinset_iff).mp hk
  have hk₂ : k₂ ∈ I.customers := (I.mem_customers_iff).mpr ⟨hk_props.2.2.2.1, hk_props.2.2.2.2⟩
  have hx_act := ((I.mem_activeRoutes_iff sol).mp hr).2
  have hx₁₂ : sol.x (k₁, k₂) = 1 := hx_act (k₁, k₂) hk₁₂
  have hx₂s : sol.x (k₂, I.sink) = 1 := hx_act (k₂, I.sink) hk₂s
  obtain ⟨_, hconn, hint, _, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hflow
  have hconn₂ := ((I.satisfiesConnectivity_iff sol).mp hconn k₂ hk₂).2
  have hy₂ : sol.y k₂ ≤ 1 := by rcases hflow.y_eq_zero_or_one k₂ with h | h <;> linarith
  have hz_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ sol.z e :=
    ((I.satisfiesIntDomains_iff sol).mp hint).2.2.1
  have hcust_sub : I.customerArcFinset ⊆ fullArcFinset V := fun e he ↦
    mem_fullArcFinset_iff.mpr ((I.mem_customerArcFinset_iff).mp he).1
  have hk₂s_mem : (k₂, I.sink) ∈ (fullArcFinset V).filter (·.1 = k₂) :=
    Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hk_props.2.2.2.2, rfl⟩
  have hx_out_zero : ∀ e ∈ I.customerArcFinset.filter (·.1 = k₂), sol.x e = 0 := by
    intro e he
    obtain ⟨he_cust, he1⟩ := Finset.mem_filter.mp he
    have he_ne : e ≠ (k₂, I.sink) := fun h ↦
      ((I.mem_customerArcFinset_iff).mp he_cust).2.2.2.2 (congrArg Prod.snd h)
    have he_mem : e ∈ ((fullArcFinset V).filter (·.1 = k₂)).erase (k₂, I.sink) :=
      Finset.mem_erase.mpr ⟨he_ne, Finset.mem_filter.mpr ⟨hcust_sub he_cust, he1⟩⟩
    rw [← Finset.add_sum_erase _ _ hk₂s_mem, hx₂s] at hconn₂
    have hle := Finset.single_le_sum (f := sol.x)
      (fun a _ ↦ hflow.x_nonneg a) he_mem
    have h0 := hflow.x_nonneg e
    linarith
  have hz_out_zero : ∀ e ∈ I.customerArcFinset.filter (·.1 = k₂), sol.z e = 0 := by
    intro e he
    have he_cust := (Finset.mem_filter.mp he).1
    have hub_e := (I.satisfiesLiteralCustomerArcSedrakyanFlowUB_iff C1UB sol).mp hub e he_cust
    rw [hx_out_zero e he, mul_zero] at hub_e
    exact le_antisymm hub_e (hz_nonneg e (hcust_sub he_cust))
  have hbal₂ := (I.satisfiesLiteralCustomerArcSedrakyanFlowBalance_iff C1UB sol).mp hbal k₂ hk₂
  have hsum_out_z : ∑ e ∈ I.customerArcFinset.filter (·.1 = k₂), sol.z e = 0 :=
    Finset.sum_eq_zero hz_out_zero
  have hsum_out_x :
      ∑ e ∈ I.customerArcFinset.filter (·.1 = k₂),
        I.sedrakyanLiftedMean C1UB e.1 e.2 * sol.x e = 0 :=
    Finset.sum_eq_zero fun e he ↦ by rw [hx_out_zero e he, mul_zero]
  have hsum_in_z : ∑ e ∈ I.customerArcFinset.filter (·.2 = k₂), sol.z e = 0 := by
    linarith
  have hk₁₂_in : (k₁, k₂) ∈ I.customerArcFinset.filter (·.2 = k₂) :=
    Finset.mem_filter.mpr ⟨hk, rfl⟩
  have hz_le : sol.z (k₁, k₂) ≤ 0 := by
    rw [← hsum_in_z]
    exact Finset.single_le_sum
      (fun e he ↦ hz_nonneg e (hcust_sub (Finset.mem_filter.mp he).1)) hk₁₂_in
  have hlb_12 := (I.satisfiesLiteralCustomerArcSedrakyanFlowLB_iff C1UB sol).mp hlb (k₁, k₂) hk
  rw [hx₁₂, mul_one] at hlb_12
  simp only [StopInstance.sedrakyanLift_μ] at hpos
  linarith

/-- Any active route visiting at least two customers violates the literal $\hat{A}$-domain
Sedrakyan constraints whenever all lifted `1 → k₁ → k₂` lower bounds are positive. -/
theorem StopInstance.not_literalCustomerArcSedrakyan_feasible_of_two_le_customerFinset {V : Type*}
    [Fintype V] [DecidableEq V] {I : StopInstance V} {C1UB : ℝ} {sol : FirstStageVars V}
    (hflow : I.IsIntegerRouteFlow sol) {r : List V} (hr : r ∈ I.activeRoutes sol)
    (hcard : 2 ≤ (I.customerFinset r).card)
    (hpos : ∀ e ∈ I.customerArcFinset,
      0 < (I.sedrakyanLift C1UB).μ I.source e.1 + (I.sedrakyanLift C1UB).μ e.1 e.2)
    (hbal : I.SatisfiesLiteralCustomerArcSedrakyanFlowBalance C1UB sol)
    (hub : I.SatisfiesLiteralCustomerArcSedrakyanFlowUB C1UB sol)
    (hlb : I.SatisfiesLiteralCustomerArcSedrakyanFlowLB C1UB sol) : False := by
  have hne := ((I.mem_activeRoutes_iff sol).mp hr).1
  have hroute := (I.isNonEmptyRoute_iff.mp hne).1
  set w := Digraph.pathInterior r
  have hw_nd : w.Nodup := hroute.nodup.sublist
    (List.IsInfix.sublist ⟨[I.source], [I.sink], by
      simpa [w, List.append_assoc] using hroute.eq_cons_pathInterior_concat.symm⟩)
  have hw_len : 2 ≤ w.length := by
    rw [I.customerFinset_isRoute hroute, nodeFinset_def,
      List.toFinset_card_of_nodup hw_nd] at hcard
    exact hcard
  cases hrev : w.reverse with
  | nil =>
    have hlen0 : w.length = 0 := by simpa using congrArg List.length hrev
    omega
  | cons k₂ rest =>
    cases rest with
    | nil =>
      have hlen1 : w.length = 1 := by simpa using congrArg List.length hrev
      omega
    | cons k₁ tail =>
      have hw_eq : w = tail.reverse ++ [k₁, k₂] := by
        simpa [List.append_assoc] using congrArg List.reverse hrev
      have hinf : [k₁, k₂, I.sink] <:+: r := by
        refine ⟨[I.source] ++ tail.reverse, [], ?_⟩
        rw [hroute.eq_cons_pathInterior_concat]; simp [w, hw_eq, List.append_assoc]
      have hk₁₂ : (k₁, k₂) ∈ arcFinset r :=
        arcFinset_infix_subset hinf (by simp [arcFinset_cons_cons])
      have hk₂s : (k₂, I.sink) ∈ arcFinset r :=
        arcFinset_infix_subset hinf (by simp [arcFinset_cons_cons])
      have hk₁_cust : k₁ ∈ I.customerFinset r := by
        rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]
        change k₁ ∈ w; rw [hw_eq]; simp
      have hk₂_cust : k₂ ∈ I.customerFinset r := by
        rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]
        change k₂ ∈ w; rw [hw_eq]; simp
      have hk₁₂_ne : k₁ ≠ k₂ := by
        have hsub : [k₁, k₂] <:+: w := ⟨tail.reverse, [], by simp [hw_eq]⟩
        have hnd2 := hw_nd.sublist hsub.sublist
        exact fun h ↦ (List.nodup_cons.mp hnd2).1 (by simp [h])
      have hk₁c := I.mem_customerFinset_iff.mp hk₁_cust
      have hk₂c := I.mem_customerFinset_iff.mp hk₂_cust
      have hk_mem : (k₁, k₂) ∈ I.customerArcFinset :=
        (I.mem_customerArcFinset_iff).mpr
          ⟨hk₁₂_ne, hk₁c.2.1, hk₁c.2.2, hk₂c.2.1, hk₂c.2.2⟩
      exact I.not_literalCustomerArcSedrakyan_feasible_of_path_two hflow hr hk_mem hk₁₂ hk₂s
        (hpos (k₁, k₂) hk_mem) hbal hub hlb

private noncomputable def sedrakyanCounterInstance : StopInstance (Fin 4) where
  source := 0
  sink := 3
  source_ne_sink := by decide
  profit k := if k = 1 ∨ k = 2 then 10 else 0
  profit_nonneg _ _ _ := by split_ifs <;> norm_num
  μ u v := if u = v then 0 else 1
  σSq u v := if u = v then 0 else 1
  Tmax := 6
  α := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
  fleetSize := 1

/-- Concrete non-degenerate `Fin 4` witness demonstrating that the $A$-domain Sedrakyan-lifted
formulation `(I.sedrakyanLift C1UB).IsRelaxedFirstStage` is feasible with positive recourse while
the literal $\hat{A}$-domain equations (`main.tex:919–921`) admit no integer route flow visiting
both customers. -/
theorem exists_sedrakyanLift_feasible_A_infeasible_Ahat :
    ∃ (I : StopInstance (Fin 4)) (C1UB : ℝ) (sol : FirstStageVars (Fin 4)),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 < I.α ∧ I.α < 1 ∧ 0 < C1UB ∧
        (∀ r ∈ I.activeRoutes sol, I.IsFeasibleRoute r ∧ ((I.customerFinset r).card : ℝ) ≤ C1UB) ∧
        (I.sedrakyanLift C1UB).IsRelaxedFirstStage sol ∧
        sol.y 1 = 1 ∧ sol.y 2 = 1 ∧ 0 < I.firstStageRecourse sol ∧
        ∀ sol' : FirstStageVars (Fin 4),
          I.IsIntegerRouteFlow sol' → sol'.y 1 = 1 → sol'.y 2 = 1 →
            ¬ (I.SatisfiesLiteralCustomerArcSedrakyanFlowBalance C1UB sol' ∧
              I.SatisfiesLiteralCustomerArcSedrakyanFlowUB C1UB sol' ∧
              I.SatisfiesLiteralCustomerArcSedrakyanFlowLB C1UB sol') := by
  let I := sedrakyanCounterInstance
  let C1UB : ℝ := 3
  let r₀ : List (Fin 4) := [0, 1, 2, 3]
  let R : Finset (List (Fin 4)) := {r₀}
  let sol := (I.sedrakyanLift C1UB).varsOfRouteSet R
  have hμ_nonneg : ∀ e ∈ fullArcFinset (Fin 4), 0 ≤ I.μ e.1 e.2 := by
    intro e _; dsimp [I, sedrakyanCounterInstance]; split_ifs <;> norm_num
  have hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0 := by
    simp [I, sedrakyanCounterInstance]
  have hσ_diag : I.σSq I.source I.source = 0 ∧ I.σSq I.sink I.sink = 0 := by
    simp [I, sedrakyanCounterInstance]
  have hμ_tri : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]; intro i j k hij hjk hik
    simp [I, sedrakyanCounterInstance, hij, hjk, hik]
  have hσ_tri : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]; intro i j k hij hjk hik
    simp [I, sedrakyanCounterInstance, hij, hjk, hik]
  have hα_half : 1 / 2 < I.α := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hα0 : 0 < I.α := lt_of_lt_of_le (by norm_num) hα_half.le
  have hα1 : I.α < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  have hq : stdNormalQuantile I.α = 1 := by
    rw [stdNormalQuantile_def]
    exact MeasureTheory.Measure.quantile_eq_of_cdf_eq _
      (strictMonoOn_cdf_gaussianReal_preimage 0 one_ne_zero) rfl ⟨hα0, hα1⟩
  have hr₀_route : I.IsRoute r₀ := by
    rw [I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    exact ⟨by decide, by decide, rfl, rfl⟩
  have hr₀_ne : I.IsNonEmptyRoute r₀ := (I.isNonEmptyRoute_iff).mpr ⟨hr₀_route, by decide⟩
  have hr₀_mean : I.routeMean r₀ = 3 := by
    rw [I.routeMean_eq_list_sum hr₀_route.nodup]
    simp [r₀, I, sedrakyanCounterInstance, arcList_cons_cons, arcList_singleton]; norm_num
  have hr₀_var : I.routeVar r₀ = 3 := by
    rw [I.routeVar_eq_list_sum hr₀_route.nodup]
    simp [r₀, I, sedrakyanCounterInstance, arcList_cons_cons, arcList_singleton]; norm_num
  have hsqrt3 : √(3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hr₀_feas : I.IsFeasibleRoute r₀ := by
    refine (I.isFeasibleRoute_iff).mpr ⟨hr₀_route, ?_⟩
    rw [← I.routeMean_add_quantile_mul_sqrt_routeVar_le_iff r₀ (hα0 := hα0) (hα1 := hα1),
      hr₀_mean, hr₀_var, hq]
    dsimp [I, sedrakyanCounterInstance]; linarith [hsqrt3]
  have hr₀_cust : I.customerFinset r₀ = {1, 2} := by
    ext k; fin_cases k <;> simp [r₀, I, sedrakyanCounterInstance]
  have hR : I.IsValidRouteSet R := by
    rw [I.isValidRouteSet_iff]
    refine ⟨fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hr₀_ne, by simp [R],
      by simp [R, I, sedrakyanCounterInstance]⟩
  have hrel_sol : (I.sedrakyanLift C1UB).IsRelaxedFirstStage sol := by
    refine hR.isRelaxedFirstStage_sedrakyanLift_varsOfRouteSet hμ_nonneg hμ_diag hσ_diag
      hμ_tri hσ_tri hα_half.le hα1 (fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hr₀_feas) ?_
      (.inl (by simp [R, I, sedrakyanCounterInstance]))
    intro r hr
    rw [Finset.mem_singleton.mp hr, hr₀_cust, Finset.card_pair (by decide)]; norm_num [C1UB]
  have hact_sol : I.activeRoutes sol = R := by
    rw [← I.sedrakyanLift_activeRoutes C1UB sol]
    exact ((I.sedrakyanLift_isValidRouteSet C1UB R).mpr hR).activeRoutes_varsOfRouteSet
  have hy1 : sol.y 1 = 1 := by
    simp only [sol, I.sedrakyanLift_varsOfRouteSet_y, I.varsOfRouteSet_y]
    rw [ite_eq_left_iff.mpr fun h ↦
      absurd ⟨r₀, Finset.mem_singleton_self r₀, by simp [hr₀_cust]⟩ h]
  have hy2 : sol.y 2 = 1 := by
    simp only [sol, I.sedrakyanLift_varsOfRouteSet_y, I.varsOfRouteSet_y]
    rw [ite_eq_left_iff.mpr fun h ↦
      absurd ⟨r₀, Finset.mem_singleton_self r₀, by simp [hr₀_cust]⟩ h]
  have hrec : 0 < I.firstStageRecourse sol := by
    rw [I.firstStageRecourse_def, hact_sol, I.solutionRecourse_def, Finset.sum_singleton,
      I.routeRecourse_def, hr₀_cust, Finset.sum_pair (by decide)]
    exact mul_pos (lt_of_lt_of_le hα0 ((I.isFeasibleRoute_iff).mp hr₀_feas).2)
      (by simp [I, sedrakyanCounterInstance])
  refine ⟨I, C1UB, sol, hμ_tri, hσ_tri, hα_half, hα1, by norm_num [C1UB], ?_, hrel_sol, hy1, hy2,
    hrec, fun sol' hflow' hy1' hy2' ⟨hbal, hub, hlb⟩ ↦ ?_⟩
  · intro r hr
    rw [hact_sol, Finset.mem_singleton] at hr; subst hr
    exact ⟨hr₀_feas, by rw [hr₀_cust, Finset.card_pair (by decide)]; norm_num [C1UB]⟩
  · have hc1 : (1 : Fin 4) ∈ I.customers := by simp [I, sedrakyanCounterInstance]
    have hc2 : (2 : Fin 4) ∈ I.customers := by simp [I, sedrakyanCounterInstance]
    obtain ⟨r₁, hr₁, h1r₁⟩ := (hflow'.y_eq_one_iff hc1).mp hy1'
    obtain ⟨r₂, hr₂, h2r₂⟩ := (hflow'.y_eq_one_iff hc2).mp hy2'
    have hreq : r₂ = r₁ :=
      Finset.card_le_one.mp hflow'.card_activeRoutes_le_fleetSize r₂ hr₂ r₁ hr₁
    rw [hreq] at h2r₂
    have hsub : ({1, 2} : Finset (Fin 4)) ⊆ I.customerFinset r₁ := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      exact hk.elim (· ▸ h1r₁) (· ▸ h2r₂)
    have hcard2 : 2 ≤ (I.customerFinset r₁).card := by
      simpa [Finset.card_pair (by decide : (1 : Fin 4) ≠ 2)] using Finset.card_le_card hsub
    have hpos_arcs : ∀ e ∈ I.customerArcFinset,
        0 < (I.sedrakyanLift C1UB).μ I.source e.1 + (I.sedrakyanLift C1UB).μ e.1 e.2 := by
      intro e he
      have he_p := (I.mem_customerArcFinset_iff).mp he
      have hs_ne : (0 : Fin 4) ≠ e.1 := he_p.2.1.symm
      have he_ne : e.1 ≠ e.2 := he_p.1
      simp only [StopInstance.sedrakyanLift_μ, StopInstance.sedrakyanLiftedMean_apply, hq]
      have hpos_μ : (0 : ℝ) < I.μ I.source e.1 + I.μ e.1 e.2 := by
        dsimp [I, sedrakyanCounterInstance]; simp [hs_ne, he_ne]
      have hadd1 : 0 ≤ 1 * √(I.σSq I.source e.1 : ℝ) / √(C1UB + 1) := by positivity
      have hadd2 : 0 ≤ 1 * √(I.σSq e.1 e.2 : ℝ) / √(C1UB + 1) := by positivity
      linarith
    exact I.not_literalCustomerArcSedrakyan_feasible_of_two_le_customerFinset hflow' hr₁ hcard2
      hpos_arcs hbal hub hlb

end LiteralCustomerArcDiscrepancy

end Papers.arxiv_2608_29119
