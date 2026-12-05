module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.HistoryProcessLaw

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Optimality of Stationary Markov Policies over History-Dependent Policies

Formalization of the infinite-horizon history-dependent stochastic optimal control problem
(`\eqref{soc-inf}`--`\eqref{soc-inf-b}`) and the optimality of stationary Markov selectors
attaining the Bellman infimum (`\eqref{bell-inf}`) in Section 2 of Johannes
Milz, Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side Information and
Bayesian Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.optValue_le_histPolicyValue`: Bellman lower bound
  $V^*(x_0, \eta_0) \le J(\pi; x_0, \eta_0)$ for every measurable history-dependent policy $\pi$.
* `Papers.arxiv_2602_22047.optValue_eq_histPolicyValue_of_optimal`: attainment
  $J(\tilde{\pi}^*; x_0, \eta_0) = V^*(x_0, \eta_0)$ for any measurable stationary Markov selector
  $\pi^*$ solving `\eqref{bell-inf}`.
* `Papers.arxiv_2602_22047.optValue_eq_iInf_histPolicyValue`: equality of the Bellman fixed
  point $V^*(x_0, \eta_0)$ with the infimum over all measurable history-dependent policies
  (`\eqref{soc-inf}`).

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{soc-inf}` (line 145), `\label{soc-inf-b}` (line 152), `\label{bell-inf}` (line 218):
  `optValue_le_histPolicyValue`, `optValue_eq_histPolicyValue_of_optimal`,
  `optValue_eq_iInf_histPolicyValue`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators BoundedContinuousFunction ENNReal Matrix NNReal

namespace Papers.arxiv_2602_22047

/-! ### 1. Bellman Tower Property and History-Dependent Policy Optimality -/

section PolicyOptimalityProofs

variable {dX dU dXi : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

private def histTruncValue [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (pi : HistPolicy X U dXi H) (γ : ℝ) (V : BoundedContextFun X H)
    (T : ℕ) (x₀ : X) (η₀ : H) : ℝ :=
  let _ : MeasurableSpace H := ⊤
  ∫ ω, ((∑ t ∈ Finset.range T,
      γ ^ t *
        let xt := histClosedLoopState (Xi := Xi) F hF pi x₀ ω t
        let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
        c xt.1 ut.1 (ω t).1) +
    γ ^ T * V.1 (DiscreteSpace.mk (histClosedLoopState (Xi := Xi) F hF pi x₀ ω T, (ω T).2)))
    ∂(trueProcessLaw Xi q hw η₀)

private def finiteTruncPhi
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (γ : ℝ) (V : BoundedContextFun X H)
    (m : ℕ) (x' : X) (xi : Fin (m + 1) → EuclideanSpace ℝ (Fin dXi))
    (eta : Fin (m + 1) → H) : ℝ :=
  (∑ t : Fin m,
    γ ^ t.1 *
      let xt := finiteHistClosedLoopState (Xi := Xi) F hF pi x' xi eta t.1
        (Nat.le_succ_of_le t.2.le)
      let ut := pi t.1 xt
        (fun i : Fin (t.1 + 1) ↦
          eta ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt (Nat.lt_succ_of_lt t.2))⟩)
        (fun i : Fin t.1 ↦ xi ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_of_lt t.2)⟩)
      c xt.1 ut.1 (xi ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) +
  γ ^ m * V.1 (DiscreteSpace.mk
    (finiteHistClosedLoopState (Xi := Xi) F hF pi x' xi eta m (Nat.le_succ m),
     eta ⟨m, Nat.lt_succ_self m⟩))

private lemma abs_trunc_sum_le {γ C B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (m : ℕ)
    {a : ℕ → ℝ} (ha : ∀ t < m, |a t| ≤ C) {b : ℝ} (hb : |b| ≤ B) :
    |(∑ t ∈ Finset.range m, γ ^ t * a t) + γ ^ m * b| ≤ max C 0 / (1 - γ) + B := by
  have h_summ : Summable fun t : ℕ ↦ γ ^ t * max C 0 :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max C 0)
  have h_summ_eq : (∑' t : ℕ, γ ^ t * max C 0) = max C 0 / (1 - γ) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_mul_inv, mul_comm]
  calc
    |(∑ t ∈ Finset.range m, γ ^ t * a t) + γ ^ m * b|
      ≤ |∑ t ∈ Finset.range m, γ ^ t * a t| + |γ ^ m * b| := abs_add_le _ _
    _ ≤ (∑ t ∈ Finset.range m, |γ ^ t * a t|) + |γ ^ m * b| :=
        add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ (∑ t ∈ Finset.range m, γ ^ t * max C 0) + B := by
        refine add_le_add (Finset.sum_le_sum fun t ht ↦ ?_) ?_
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
          exact mul_le_mul_of_nonneg_left
            ((ha t (Finset.mem_range.mp ht)).trans (le_max_left C 0)) (pow_nonneg hγ₀ t)
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ m)]
          simpa only [one_mul] using
            mul_le_mul (pow_le_one₀ (n := m) hγ₀ hγ₁.le) hb (abs_nonneg _) zero_le_one
    _ ≤ max C 0 / (1 - γ) + B := by
        rw [← h_summ_eq]
        exact add_le_add_left (h_summ.sum_le_tsum (Finset.range m) fun t _ ↦
          mul_nonneg (pow_nonneg hγ₀ t) (le_max_right C 0)) _

private lemma abs_histTrunc_integrand_le
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : HistPolicy X U dXi H) (V : BoundedContextFun X H)
    (T : ℕ) (x₀ : X) {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H}
    (hω : ∀ t : ℕ, (ω t).1 ∈ Xi) :
    |(∑ t ∈ Finset.range T,
        γ ^ t *
          let xt := histClosedLoopState (Xi := Xi) F hF pi x₀ ω t
          let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
          c xt.1 ut.1 (ω t).1) +
      γ ^ T * V.1 (DiscreteSpace.mk (histClosedLoopState (Xi := Xi) F hF pi x₀ ω T, (ω T).2))| ≤
      max C 0 / (1 - γ) + ‖V.1‖ :=
  abs_trunc_sum_le hγ₀ hγ₁ T
    (fun t _ ↦ hC _ (Subtype.property _) _ (Subtype.property _) _ (hω t))
    (BoundedContinuousFunction.norm_coe_le_norm V.1 _)

private lemma measurable_finiteTruncPhi
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (γ : ℝ) (V : BoundedContextFun X H) (m : ℕ) (x' : X) (eta : Fin (m + 1) → H) :
    Measurable fun xi ↦ finiteTruncPhi (Xi := Xi) c F hF pi γ V m x' xi eta :=
  (Finset.measurable_sum _ fun t _ ↦ measurable_const.mul
    (measurable_histStageCost_finite c hc_joint F hF hF_joint hXi pi hpi x' eta
      ⟨t.1, Nat.lt_succ_of_lt t.2⟩)).add
    (measurable_const.mul ((V.2 (eta ⟨m, Nat.lt_succ_self m⟩)).comp
      (measurable_finiteHistClosedLoopState F hF hF_joint hXi pi hpi x' eta m (Nat.le_succ m))))

private lemma abs_finiteTruncPhi_le
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : HistPolicy X U dXi H) (V : BoundedContextFun X H)
    (m : ℕ) (x' : X) (xi : Fin (m + 1) → EuclideanSpace ℝ (Fin dXi)) (eta : Fin (m + 1) → H)
    (hxi : ∀ s : Fin (m + 1), xi s ∈ Xi) :
    |finiteTruncPhi (Xi := Xi) c F hF pi γ V m x' xi eta| ≤ max C 0 / (1 - γ) + ‖V.1‖ := by
  have hsum : (∑ t : Fin m,
      γ ^ t.1 *
        let xt := finiteHistClosedLoopState (Xi := Xi) F hF pi x' xi eta t.1
          (Nat.le_succ_of_le t.2.le)
        let ut := pi t.1 xt
          (fun i : Fin (t.1 + 1) ↦
            eta ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt (Nat.lt_succ_of_lt t.2))⟩)
          (fun i : Fin t.1 ↦ xi ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_of_lt t.2)⟩)
        c xt.1 ut.1 (xi ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) =
      ∑ t ∈ Finset.range m, γ ^ t *
        if ht : t < m then
          let xt := finiteHistClosedLoopState (Xi := Xi) F hF pi x' xi eta t
            (Nat.le_succ_of_le ht.le)
          let ut := pi t xt
            (fun i : Fin (t + 1) ↦
              eta ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt (Nat.lt_succ_of_lt ht))⟩)
            (fun i : Fin t ↦ xi ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_of_lt ht)⟩)
          c xt.1 ut.1 (xi ⟨t, Nat.lt_succ_of_lt ht⟩)
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [t.2, ↓reduceDIte]
  dsimp only [finiteTruncPhi]
  rw [hsum]
  refine abs_trunc_sum_le hγ₀ hγ₁ m (fun t ht ↦ ?_)
    (BoundedContinuousFunction.norm_coe_le_norm V.1 _)
  simp only [ht, ↓reduceDIte]
  exact hC _ (Subtype.property _) _ (Subtype.property _) _ (hxi ⟨t, Nat.lt_succ_of_lt ht⟩)

private lemma histTruncValue_eq_finSum [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (V : BoundedContextFun X H) (m : ℕ) (x' : X) (h' : H) :
    histTruncValue (Xi := Xi) c F hF varpi hw q pi γ V m x' h' =
      ∑ eta : Fin (m + 1) → H,
        trueCylinderWeight varpi h' m eta *
          ∫ xi, (∏ s : Fin (m + 1), q (eta s) (xi s)) *
            finiteTruncPhi (Xi := Xi) c F hF pi γ V m x' xi eta
            ∂(Measure.pi fun _ : Fin (m + 1) ↦ volume.restrict Xi) := by
  dsimp only [histTruncValue]
  have h_rew : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      (∑ t ∈ Finset.range m,
        γ ^ t *
          let xt := histClosedLoopState (Xi := Xi) F hF pi x' ω t
          let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
          c xt.1 ut.1 (ω t).1) +
      γ ^ m * V.1 (DiscreteSpace.mk
        (histClosedLoopState (Xi := Xi) F hF pi x' ω m, (ω m).2))) =
      fun ω ↦ finiteTruncPhi (Xi := Xi) c F hF pi γ V m x'
        (fun i : Fin (m + 1) ↦ (ω i.1).1) (fun i : Fin (m + 1) ↦ (ω i.1).2) := by
    ext ω; dsimp only [finiteTruncPhi]; congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [histClosedLoopState_eq_finite (Xi := Xi) F hF pi x' (m + 1) ω t.1
          (Nat.le_succ_of_le t.2.le)]
    · rw [histClosedLoopState_eq_finite (Xi := Xi) F hF pi x' (m + 1) ω m (Nat.le_succ m)]
  rw [h_rew]
  exact integral_finiteHorizon_trueProcessLaw hXi hq hw h' m
    (finiteTruncPhi (Xi := Xi) c F hF pi γ V m x')
    (measurable_finiteTruncPhi c hc_joint F hF hF_joint hXi pi hpi γ V m x')
    ⟨max C 0 / (1 - γ) + ‖V.1‖, abs_finiteTruncPhi_le c F hF hγ₀ hγ₁ hC pi V m x'⟩

private lemma histTruncValue_zero [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (pi : HistPolicy X U dXi H) (γ : ℝ) (V : BoundedContextFun X H) (x₀ : X) (η₀ : H) :
    histTruncValue (Xi := Xi) c F hF varpi hw q pi γ V 0 x₀ η₀ =
      V.1 (DiscreteSpace.mk (x₀, η₀)) := by
  let _ : MeasurableSpace H := ⊤
  dsimp only [histTruncValue]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul,
    histClosedLoopState_zero]
  change (∫ ω, (fun _ (eta : Fin 1 → H) ↦ V.1 (DiscreteSpace.mk (x₀, eta 0)))
    (fun i : Fin 1 ↦ (ω i.1).1) (fun i : Fin 1 ↦ (ω i.1).2)
    ∂(trueProcessLaw Xi q hw η₀)) = V.1 (DiscreteSpace.mk (x₀, η₀))
  rw [integral_finiteHorizon_trueProcessLaw hXi hq hw η₀ 0
    (fun _ eta ↦ V.1 (DiscreteSpace.mk (x₀, eta 0))) (fun _ ↦ measurable_const)
    ⟨‖V.1‖, fun _ _ _ ↦ BoundedContinuousFunction.norm_coe_le_norm V.1 _⟩]
  have h_only : ∀ eta : Fin 1 → H,
      trueCylinderWeight varpi η₀ 0 eta *
        ∫ xi, (∏ t : Fin 1, q (eta t) (xi t)) * V.1 (DiscreteSpace.mk (x₀, eta 0))
          ∂(Measure.pi fun _ : Fin 1 ↦ volume.restrict Xi) =
      if eta = fun _ : Fin 1 ↦ η₀ then V.1 (DiscreteSpace.mk (x₀, η₀)) else 0 := by
    intro eta
    by_cases heta : eta = fun _ : Fin 1 ↦ η₀
    · rw [heta, trueCylinderWeight_def]
      simp only [↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rw [integral_mul_const, integral_pi_trueDensity_eq_one hq, one_mul]
    · have h0 : eta 0 ≠ η₀ := fun h0 ↦ heta (funext fun i : Fin 1 ↦ by fin_cases i; exact h0)
      rw [trueCylinderWeight_def]
      simp only [heta, ↓reduceIte, h0, zero_mul]
  simp only [h_only, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma finiteHistClosedLoopState_shift
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (x₀ : X) (η₀ : H) (ξ₀ : EuclideanSpace ℝ (Fin dXi))
    {T : ℕ} (xi_rest : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) (eta' : Fin (T + 1) → H) :
    ∀ (k : ℕ) (hk : k ≤ T + 1),
      finiteHistClosedLoopState (Xi := Xi) F hF pi x₀
        (Fin.cons ξ₀ xi_rest) (Fin.cons η₀ eta') (k + 1) (Nat.succ_le_succ hk) =
      finiteHistClosedLoopState (Xi := Xi) F hF (shiftHistPolicy pi η₀ ξ₀)
        (nextState (Xi := Xi) F hF x₀
          (pi 0 x₀ (fun _ : Fin 1 ↦ η₀) (fun i : Fin 0 ↦ Fin.elim0 i)) ξ₀)
        xi_rest eta' k hk
  | 0, hk => by
    rw [finiteHistClosedLoopState_succ _ _ _ _ _ _ 0 (Nat.succ_le_succ hk),
      finiteHistClosedLoopState_zero, finiteHistClosedLoopState_zero]
    congr 1
    congr 1
    · ext i; fin_cases i; rfl
    · ext i; exact Fin.elim0 i
  | k + 1, hk => by
    rw [finiteHistClosedLoopState_succ _ _ _ _ _ _ (k + 1) (Nat.succ_le_succ hk),
      finiteHistClosedLoopState_succ _ _ _ _ _ _ k hk,
      finiteHistClosedLoopState_shift F hF pi x₀ η₀ ξ₀ xi_rest eta' k (Nat.lt_of_succ_le hk).le]
    congr 1; rw [shiftHistPolicy_def]; congr 1
    · ext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    · ext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl

private lemma finiteTruncPhi_cons
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (γ : ℝ) (V : BoundedContextFun X H)
    (T : ℕ) (x₀ : X) (η₀ : H) (ξ₀ : EuclideanSpace ℝ (Fin dXi))
    (xi_rest : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) (eta' : Fin (T + 1) → H) :
    let u₀ := pi 0 x₀ (fun _ : Fin 1 ↦ η₀) (fun i : Fin 0 ↦ Fin.elim0 i)
    finiteTruncPhi (Xi := Xi) c F hF pi γ V (T + 1) x₀
      (Fin.cons ξ₀ xi_rest) (Fin.cons η₀ eta') =
      c x₀.1 u₀.1 ξ₀ +
        γ * finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
          (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta' := by
  intro u₀; dsimp only [finiteTruncPhi]; rw [Fin.sum_univ_succ, add_assoc]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_mul, finiteHistClosedLoopState_zero]
    congr 2
    · dsimp only [u₀]; congr 1
      · ext i; fin_cases i; rfl
      · ext i; exact Fin.elim0 i
    · rfl
  rw [mul_add]; congr 1
  · rw [Finset.mul_sum]; congr 1; ext t
    simp only [Fin.val_succ]; rw [pow_succ', mul_assoc]; congr 1
    have hst := finiteHistClosedLoopState_shift F hF pi x₀ η₀ ξ₀ xi_rest eta' t.1
      (Nat.le_succ_of_le t.2.le)
    simp only [hst]
    congr 2; rw [shiftHistPolicy_def]; dsimp only [u₀]; congr 2
    · ext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    · ext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
  · rw [pow_succ', mul_assoc]; congr 1
    have hst := finiteHistClosedLoopState_shift F hF pi x₀ η₀ ξ₀ xi_rest eta' T (Nat.le_succ T)
    simp only [hst]; rfl

private lemma measurable_shift_finiteTruncPhi
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (γ : ℝ) (V : BoundedContextFun X H) (T : ℕ) (x₀ : X) (η₀ : H) (eta' : Fin (T + 1) → H) :
    let u₀ := pi 0 x₀ (fun _ : Fin 1 ↦ η₀) (fun i : Fin 0 ↦ Fin.elim0 i)
    Measurable fun p : EuclideanSpace ℝ (Fin dXi) ×
        (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
      finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ p.1) γ V T
        (nextState (Xi := Xi) F hF x₀ u₀ p.1) p.2 eta' := by
  intro u₀
  have h_nx : Measurable fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
      nextState (Xi := Xi) F hF x₀ u₀ ξ₀ :=
    measurable_nextState_comp F hF hF_joint hXi measurable_const measurable_const measurable_id
  have h_st : ∀ (k : ℕ) (hk : k ≤ T + 1),
      Measurable (fun p : EuclideanSpace ℝ (Fin dXi) ×
          (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
        finiteHistClosedLoopState (Xi := Xi) F hF (shiftHistPolicy pi η₀ p.1)
          (nextState (Xi := Xi) F hF x₀ u₀ p.1) p.2 eta' k hk) := by
    intro k
    induction k with
    | zero => intro _; exact h_nx.comp measurable_fst
    | succ k ih =>
      intro hk
      have hk' : k < T + 1 := Nat.lt_of_succ_le hk
      have ih' := ih hk'.le
      let η_h : Fin (k + 1) → H := fun i ↦ eta' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
      have hξ_h : Measurable (fun p : EuclideanSpace ℝ (Fin dXi) ×
          (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
          Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin dXi)) p.1
            (fun j : Fin k ↦ p.2 ⟨j.1, Nat.lt_trans j.2 hk'⟩)) :=
        Measurable.of_eval fun i : Fin (k + 1) ↦
          Fin.cases
            (motive := fun l ↦ Measurable fun p : EuclideanSpace ℝ (Fin dXi) ×
              (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
              Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin dXi)) p.1
                (fun j : Fin k ↦ p.2 ⟨j.1, Nat.lt_trans j.2 hk'⟩) l)
            measurable_fst
            (fun j : Fin k ↦
              (measurable_pi_apply (⟨j.1, Nat.lt_trans j.2 hk'⟩ : Fin (T + 1))).comp
                measurable_snd)
            i
      exact measurable_nextState_comp F hF hF_joint hXi ih'
        (((hpi (k + 1) (Fin.cons η₀ η_h)).comp (ih'.prodMk hξ_h)).subtype_mk)
        ((measurable_pi_apply (⟨k, hk'⟩ : Fin (T + 1))).comp measurable_snd)
  dsimp only [finiteTruncPhi]
  refine Measurable.add ?_ ?_
  · refine Finset.measurable_sum _ fun t _ ↦ measurable_const.mul ?_
    have ht_lt : t.1 < T + 1 := Nat.lt_succ_of_lt t.2
    have hx := h_st t.1 ht_lt.le
    let η_h : Fin (t.1 + 1) → H :=
      fun i ↦ eta' ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt ht_lt)⟩
    have hξ_h : Measurable (fun p : EuclideanSpace ℝ (Fin dXi) ×
        (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
        Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin dXi)) p.1
          (fun j : Fin t.1 ↦ p.2 ⟨j.1, Nat.lt_trans j.2 ht_lt⟩)) :=
      Measurable.of_eval fun i : Fin (t.1 + 1) ↦
        Fin.cases
          (motive := fun l ↦ Measurable fun p : EuclideanSpace ℝ (Fin dXi) ×
            (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
            Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin dXi)) p.1
              (fun j : Fin t.1 ↦ p.2 ⟨j.1, Nat.lt_trans j.2 ht_lt⟩) l)
          measurable_fst
          (fun j : Fin t.1 ↦
            (measurable_pi_apply (⟨j.1, Nat.lt_trans j.2 ht_lt⟩ : Fin (T + 1))).comp
              measurable_snd)
          i
    exact hc_joint.comp ((measurable_subtype_coe.comp hx).prodMk
      (((hpi (t.1 + 1) (Fin.cons η₀ η_h)).comp (hx.prodMk hξ_h)).prodMk
        ((measurable_pi_apply ⟨t.1, ht_lt⟩).comp measurable_snd)))
  · exact measurable_const.mul ((V.2 (eta' ⟨T, Nat.lt_succ_self T⟩)).comp (h_st T (Nat.le_succ T)))

private lemma sum_varpi_mul_trueCylinderWeight [Fintype H] [DecidableEq H]
    (hXi : MeasurableSet Xi) (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q) (T : ℕ) (η₀ : H) :
    (∑ eta' : Fin (T + 1) → H,
      varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta') = 1 := by
  have h_by_h' : ∀ h' : H, (∑ eta' : Fin (T + 1) → H, trueCylinderWeight varpi h' T eta') = 1 := by
    intro h'
    have h1 := integral_finiteHorizon_trueProcessLaw hXi hq hw h' T
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const) ⟨1, fun _ _ _ ↦ by simp⟩
    have _ := isProbabilityMeasure_trueProcessLaw Xi hq hw h'
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_pi_trueDensity_eq_one hq] at h1
    exact h1.symm
  calc
    (∑ eta' : Fin (T + 1) → H, varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta')
      = ∑ eta' : Fin (T + 1) → H, ∑ h' : H, varpi η₀ h' * trueCylinderWeight varpi h' T eta' := by
        refine Finset.sum_congr rfl fun eta' _ ↦ ?_
        symm
        rw [Finset.sum_eq_single (eta' 0)]
        · intro h' _ hne
          rw [trueCylinderWeight_def]
          simp only [hne.symm, ↓reduceIte, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = ∑ h' : H, varpi η₀ h' * ∑ eta' : Fin (T + 1) → H, trueCylinderWeight varpi h' T eta' := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun h' _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 1 := by simp [h_by_h', hw.2 η₀]

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hft
      simp only [Finset.sum_insert ha]
      exact (hft a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hint_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma histTruncValue_succ [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (V : BoundedContextFun X H) (T : ℕ) (x₀ : X) (η₀ : H) :
    histTruncValue (Xi := Xi) c F hF varpi hw q pi γ V (T + 1) x₀ η₀ =
      let u₀ := pi 0 x₀ (fun _ : Fin 1 ↦ η₀) (fun i : Fin 0 ↦ Fin.elim0 i)
      ∫ ξ₀ in Xi,
        (c x₀.1 u₀.1 ξ₀ +
          γ * ∑ h' : H, varpi η₀ h' *
            histTruncValue (Xi := Xi) c F hF varpi hw q (shiftHistPolicy pi η₀ ξ₀) γ V T
              (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) h') * q η₀ ξ₀ := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : SigmaFinite (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := inferInstance
  have hq_int : Integrable (q η₀) (volume.restrict Xi) := integrable_of_integral_eq_one (hq.2.2 η₀)
  let B_trunc : ℝ := max C 0 / (1 - γ) + ‖V.1‖
  rw [histTruncValue_eq_finSum c hc_joint F hF hF_joint hXi varpi hw hq hγ₀ hγ₁ hC pi hpi V
    (T + 1) x₀ η₀]
  let eH := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 2) ↦ H) 0).toEquiv.symm
  rw [← Equiv.sum_comp eH
    (fun eta : Fin (T + 2) → H ↦
      trueCylinderWeight varpi η₀ (T + 1) eta *
        ∫ xi, (∏ s : Fin (T + 2), q (eta s) (xi s)) *
          finiteTruncPhi (Xi := Xi) c F hF pi γ V (T + 1) x₀ xi eta
          ∂(Measure.pi fun _ : Fin (T + 2) ↦ volume.restrict Xi)),
    Fintype.sum_prod_type]
  let u₀ := pi 0 x₀ (fun _ : Fin 1 ↦ η₀) (fun i : Fin 0 ↦ Fin.elim0 i)
  have h_only_h0 : ∀ h₀ : H,
      (∑ eta' : Fin (T + 1) → H,
        trueCylinderWeight varpi η₀ (T + 1) (eH (h₀, eta')) *
          ∫ xi, (∏ s : Fin (T + 2), q (eH (h₀, eta') s) (xi s)) *
            finiteTruncPhi (Xi := Xi) c F hF pi γ V (T + 1) x₀ xi (eH (h₀, eta'))
            ∂(Measure.pi fun _ : Fin (T + 2) ↦ volume.restrict Xi)) =
      if h₀ = η₀ then
        ∑ eta' : Fin (T + 1) → H,
          varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
            ∫ ξ₀ in Xi, q η₀ ξ₀ *
              (c x₀.1 u₀.1 ξ₀ +
                γ * ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
                  finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
                    (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
                  ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))
      else 0 := by
    intro h₀
    have heH_cons : ∀ (a : H) (eta' : Fin (T + 1) → H), eH (a, eta') = Fin.cons a eta' := by
      intro a eta'; ext i; refine Fin.cases ?_ ?_ i <;> simp [eH]
    by_cases hh₀ : h₀ = η₀
    · rw [hh₀]; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun eta' _ ↦ ?_
      have heH_eq := heH_cons η₀ eta'
      rw [show trueCylinderWeight varpi η₀ (T + 1) (eH (η₀, eta')) =
          varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' by
        rw [heH_eq, trueCylinderWeight_def, trueCylinderWeight_def]
        simp only [Fin.cons_zero, ↓reduceIte, Fin.prod_univ_succ, Fin.castSucc_zero,
          Fin.castSucc_succ, Fin.cons_succ]]
      congr 1
      let eXi := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (T + 2) ↦ EuclideanSpace ℝ (Fin dXi)) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (T + 2) ↦ volume.restrict Xi) 0
      rw [← hmp.symm.integral_comp']
      have h_int_prod : Integrable (fun p : EuclideanSpace ℝ (Fin dXi) ×
          (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
          (∏ s : Fin (T + 2), q (eH (η₀, eta') s) (eXi.symm p s)) *
            finiteTruncPhi (Xi := Xi) c F hF pi γ V (T + 1) x₀ (eXi.symm p) (eH (η₀, eta')))
          ((volume.restrict Xi).prod (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) := by
        have h_prod_m := hq_int.mul_prod (integrable_pi_trueDensity hq eta')
        have h_split : (fun p : EuclideanSpace ℝ (Fin dXi) ×
            (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) ↦
            (∏ s : Fin (T + 2), q (eH (η₀, eta') s) (eXi.symm p s)) *
              finiteTruncPhi (Xi := Xi) c F hF pi γ V (T + 1) x₀ (eXi.symm p) (eH (η₀, eta'))) =
            fun p ↦ (q η₀ p.1 * ∏ r : Fin (T + 1), q (eta' r) (p.2 r)) *
              finiteTruncPhi (Xi := Xi) c F hF pi γ V (T + 1) x₀ (eXi.symm p) (eH (η₀, eta')) := by
          ext p; rw [Fin.prod_univ_succ]; simp [eH, eXi]
        rw [h_split]
        refine (h_prod_m.mul_const B_trunc).mono'
          (h_prod_m.aestronglyMeasurable.mul
            ((measurable_finiteTruncPhi c hc_joint F hF hF_joint hXi pi hpi γ V (T + 1) x₀
              (eH (η₀, eta'))).comp eXi.symm.measurable).aestronglyMeasurable) ?_
        have h_null : (Measure.pi fun _ : Fin (T + 2) ↦ volume.restrict Xi)
            (Set.univ.pi (fun _ : Fin (T + 2) ↦ Xi))ᶜ = 0 := by
          rw [Set.compl_def, ← ae_iff]
          filter_upwards [ae_mem_Xi_pi hXi (T + 2)] with xi hxi s _ using hxi s
        have hae_mem : ∀ᵐ p ∂((volume.restrict Xi).prod
            (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)),
            eXi.symm p ∈ Set.univ.pi (fun _ : Fin (T + 2) ↦ Xi) :=
          ae_iff.mpr (by
            rw [show {a | eXi.symm a ∉ Set.univ.pi (fun _ : Fin (T + 2) ↦ Xi)} =
              eXi.symm ⁻¹' (Set.univ.pi (fun _ : Fin (T + 2) ↦ Xi))ᶜ from rfl,
              hmp.symm.measure_preimage (MeasurableSet.univ_pi fun _ ↦ hXi).compl.nullMeasurableSet,
              h_null])
        filter_upwards [hae_mem] with p hp
        have hnn : 0 ≤ q η₀ p.1 * ∏ r : Fin (T + 1), q (eta' r) (p.2 r) :=
          mul_nonneg (hq.2.1 _ _) (Finset.prod_nonneg fun r _ ↦ hq.2.1 _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left
          (abs_finiteTruncPhi_le c F hF hγ₀ hγ₁ hC pi V (T + 1) x₀ _ _ fun s ↦ hp s trivial) hnn
      rw [integral_prod _ h_int_prod]
      refine setIntegral_congr_fun hXi fun ξ₀ _ ↦ ?_
      have h_inner_int : Integrable (fun xi_rest : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
            finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
              (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta')
          (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
        have h_prod_m := integrable_pi_trueDensity hq eta'
        refine (h_prod_m.mul_const B_trunc).mono'
          (h_prod_m.aestronglyMeasurable.mul
            (measurable_finiteTruncPhi c hc_joint F hF hF_joint hXi
              (shiftHistPolicy pi η₀ ξ₀) (isMeasurableHistPolicy_shiftHistPolicy hpi η₀ ξ₀)
              γ V T (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) eta').aestronglyMeasurable) ?_
        filter_upwards [ae_mem_Xi_pi hXi (T + 1)] with xi_rest hxi_rest
        have hnn : 0 ≤ ∏ r : Fin (T + 1), q (eta' r) (xi_rest r) :=
          Finset.prod_nonneg fun r _ ↦ hq.2.1 _ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left
          (abs_finiteTruncPhi_le c F hF hγ₀ hγ₁ hC _ V T _ _ _ hxi_rest) hnn
      have h_ig : (fun xi_rest : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          (∏ s : Fin (T + 2), q (eH (η₀, eta') s) (eXi.symm (ξ₀, xi_rest) s)) *
            finiteTruncPhi (Xi := Xi) c F hF pi γ V (T + 1) x₀
              (eXi.symm (ξ₀, xi_rest)) (eH (η₀, eta'))) =
          fun xi_rest ↦ (q η₀ ξ₀ * c x₀.1 u₀.1 ξ₀) * (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) +
            (q η₀ ξ₀ * γ) * ((∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
              finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
                (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta') := by
        ext xi_rest
        have h_prod_eq : (∏ s : Fin (T + 2), q (eH (η₀, eta') s) (eXi.symm (ξ₀, xi_rest) s)) =
            q η₀ ξ₀ * ∏ r : Fin (T + 1), q (eta' r) (xi_rest r) := by
          rw [Fin.prod_univ_succ]; simp [eH, eXi]
        have heXi_val : eXi.symm (ξ₀, xi_rest) = Fin.cons ξ₀ xi_rest := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [eXi]
        rw [h_prod_eq, heH_eq, heXi_val, finiteTruncPhi_cons c F hF pi γ V T x₀ η₀ ξ₀ xi_rest eta']
        ring
      rw [h_ig, integral_add ((integrable_pi_trueDensity hq eta').const_mul _)
        (h_inner_int.const_mul _), integral_const_mul, integral_const_mul,
        integral_pi_trueDensity_eq_one hq eta', mul_one]; ring
    · simp only [hh₀, ↓reduceIte]
      refine Finset.sum_eq_zero fun eta' _ ↦ ?_
      rw [heH_cons h₀ eta', trueCylinderWeight_def]
      simp only [Fin.cons_zero, hh₀, ↓reduceIte, zero_mul]
  simp_rw [h_only_h0]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h_swap : (∑ eta' : Fin (T + 1) → H,
      varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
        ∫ ξ₀ in Xi, q η₀ ξ₀ *
          (c x₀.1 u₀.1 ξ₀ +
            γ * ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
              finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
                (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
              ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))) =
      ∫ ξ₀ in Xi, ∑ eta' : Fin (T + 1) → H,
        varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
          (q η₀ ξ₀ *
            (c x₀.1 u₀.1 ξ₀ +
              γ * ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
                finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
                  (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
                ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum']
    intro eta' _
    have h_inner_m : Measurable (fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
        ∫ xi_rest, γ * ((∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
          finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
            (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta')
          ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) :=
      (measurable_const.mul ((Finset.measurable_prod _ fun r _ ↦
        (hq.1 (eta' r)).comp ((measurable_pi_apply r).comp measurable_snd)).mul
        (measurable_shift_finiteTruncPhi c hc_joint F hF hF_joint hXi pi hpi γ V T x₀ η₀ eta'))
      ).stronglyMeasurable.integral_prod_right'.measurable
    have h_m_eta : Measurable (fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
        varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
          (q η₀ ξ₀ *
            (c x₀.1 u₀.1 ξ₀ +
              ∫ xi_rest, γ * ((∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
                finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
                  (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta')
                ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)))) :=
      measurable_const.mul ((hq.1 η₀).mul
        ((hc_joint.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).add
          h_inner_m))
    refine ((hq_int.mul_const
      (|varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta'| *
        (max C 0 + γ * B_trunc))).mono' h_m_eta.aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem hXi] with ξ₀ hξ₀
    have h_inner_abs : |∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
        finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
          (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)| ≤ B_trunc := by
      refine abs_integral_le_integral_abs.trans
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((integrable_pi_trueDensity hq eta').mul_const B_trunc) ?_).trans
          (by rw [integral_mul_const, integral_pi_trueDensity_eq_one hq eta', one_mul]))
      filter_upwards [ae_mem_Xi_pi hXi (T + 1)] with xi_rest hxi_rest
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ hq.2.1 _ _)]
      exact mul_le_mul_of_nonneg_left
        (abs_finiteTruncPhi_le c F hF hγ₀ hγ₁ hC _ V T _ _ _ hxi_rest)
        (Finset.prod_nonneg fun r _ ↦ hq.2.1 _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul (q η₀ ξ₀), abs_of_nonneg (hq.2.1 η₀ ξ₀)]
    have h_br : |c x₀.1 u₀.1 ξ₀ +
        ∫ xi_rest, γ * ((∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
          finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
            (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta')
          ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)| ≤ max C 0 + γ * B_trunc := by
      rw [integral_const_mul]
      exact (abs_add_le _ _).trans (add_le_add
        ((hC x₀.1 x₀.2 u₀.1 u₀.2 ξ₀ hξ₀).trans (le_max_left C 0))
        (by rw [abs_mul, abs_of_nonneg hγ₀]; exact mul_le_mul_of_nonneg_left h_inner_abs hγ₀))
    calc
      |varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta'| *
          (q η₀ ξ₀ * |c x₀.1 u₀.1 ξ₀ + ∫ xi_rest, _ ∂_|)
        ≤ |varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta'| *
            (q η₀ ξ₀ * (max C 0 + γ * B_trunc)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_br (hq.2.1 η₀ ξ₀)) (abs_nonneg _)
      _ = q η₀ ξ₀ * (|varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta'| *
            (max C 0 + γ * B_trunc)) := by ring
  rw [h_swap]
  refine setIntegral_congr_fun hXi fun ξ₀ _ ↦ ?_
  have h_part1 : (∑ eta' : Fin (T + 1) → H,
      varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
        (q η₀ ξ₀ * c x₀.1 u₀.1 ξ₀)) = c x₀.1 u₀.1 ξ₀ * q η₀ ξ₀ := by
    rw [← Finset.sum_mul, sum_varpi_mul_trueCylinderWeight hXi varpi hw hq T η₀]; ring
  have h_part2 : (∑ eta' : Fin (T + 1) → H,
      varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
        (q η₀ ξ₀ * (γ * ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
          finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
            (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
          ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)))) =
      (γ * ∑ h' : H, varpi η₀ h' *
        histTruncValue (Xi := Xi) c F hF varpi hw q (shiftHistPolicy pi η₀ ξ₀) γ V T
          (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) h') * q η₀ ξ₀ := by
    simp_rw [histTruncValue_eq_finSum c hc_joint F hF hF_joint hXi varpi hw hq hγ₀ hγ₁ hC
      (shiftHistPolicy pi η₀ ξ₀) (isMeasurableHistPolicy_shiftHistPolicy hpi η₀ ξ₀) V T
      (nextState (Xi := Xi) F hF x₀ u₀ ξ₀)]
    calc
      (∑ eta' : Fin (T + 1) → H,
          varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
            (q η₀ ξ₀ * (γ * ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
              finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
                (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
              ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))))
        = ∑ eta' : Fin (T + 1) → H, ∑ h' : H,
            (γ * (varpi η₀ h' * (trueCylinderWeight varpi h' T eta' *
              ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
                finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
                  (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
                ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)))) * q η₀ ξ₀ := by
          refine Finset.sum_congr rfl fun eta' _ ↦ ?_
          symm
          rw [Finset.sum_eq_single (eta' 0)]
          · ring
          · intro h' _ hne
            rw [trueCylinderWeight_def]
            simp only [hne.symm, ↓reduceIte, mul_zero, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = (γ * ∑ h' : H, varpi η₀ h' *
            ∑ eta' : Fin (T + 1) → H, trueCylinderWeight varpi h' T eta' *
              ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
                finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
                  (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
                ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) * q η₀ ξ₀ := by
          simp_rw [← Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          simp_rw [Finset.mul_sum]
  have h_split_sum : (∑ eta' : Fin (T + 1) → H,
      varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
        (q η₀ ξ₀ * (c x₀.1 u₀.1 ξ₀ +
          γ * ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
            finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
              (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)))) =
      (∑ eta' : Fin (T + 1) → H,
        varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
          (q η₀ ξ₀ * c x₀.1 u₀.1 ξ₀)) +
      (∑ eta' : Fin (T + 1) → H,
        varpi η₀ (eta' 0) * trueCylinderWeight varpi (eta' 0) T eta' *
          (q η₀ ξ₀ * (γ * ∫ xi_rest, (∏ r : Fin (T + 1), q (eta' r) (xi_rest r)) *
            finiteTruncPhi (Xi := Xi) c F hF (shiftHistPolicy pi η₀ ξ₀) γ V T
              (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) xi_rest eta'
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun eta' _ ↦ by ring
  rw [h_split_sum, h_part1, h_part2]; ring

private lemma optValue_le_histTruncValue [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u) :
    ∀ (T : ℕ) (pol : HistPolicy X U dXi H) (_ : IsMeasurableHistPolicy pol) (x₀ : X) (η₀ : H),
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
          (DiscreteSpace.mk (x₀, η₀)) ≤
        histTruncValue (Xi := Xi) c F hF varpi hw q pol γ
          (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
          T x₀ η₀
  | 0, pol, _, x₀, η₀ =>
    (histTruncValue_zero c F hF hXi varpi hw hq pol γ _ x₀ η₀).ge
  | T + 1, pol, hpi, x₀, η₀ => by
    set VStar := optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas
    let u₀ := pol 0 x₀ (fun _ : Fin 1 ↦ η₀) (fun i : Fin 0 ↦ Fin.elim0 i)
    have h_fix : VStar.1 (DiscreteSpace.mk (x₀, η₀)) =
        ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x₀ η₀ u := by
      have hfp : (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar).1
          (DiscreteSpace.mk (x₀, η₀)) = VStar.1 (DiscreteSpace.mk (x₀, η₀)) := by
        rw [bellmanOp_optValue]
      simpa only [bellmanOp_apply] using hfp.symm
    have hbdd_below : BddBelow (Set.range fun u : U ↦
        bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x₀ η₀ u) :=
      ⟨-(C + γ * ‖VStar.1‖), by
        rintro _ ⟨u, rfl⟩
        exact (abs_le.mp (abs_bellmanActionVal_le hF hw hq hγ₀ hC VStar x₀ η₀ u)).1⟩
    rw [histTruncValue_succ c hc_joint F hF hF_joint hXi varpi hw hq hγ₀ hγ₁ hC pol hpi VStar
      T x₀ η₀]
    refine (h_fix ▸ ciInf_le hbdd_below u₀).trans ?_
    rw [bellmanActionVal_def]
    have h_rhs_int : IntegrableOn (fun ξ₀ ↦
        (c x₀.1 u₀.1 ξ₀ +
          γ * ∑ h' : H, varpi η₀ h' *
            histTruncValue (Xi := Xi) c F hF varpi hw q (shiftHistPolicy pol η₀ ξ₀) γ VStar T
              (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) h') * q η₀ ξ₀) Xi volume := by
      have h_bound_trunc : ∀ (pi' : HistPolicy X U dXi H) (x' : X) (h' : H),
          |histTruncValue (Xi := Xi) c F hF varpi hw q pi' γ VStar T x' h'| ≤
            max C 0 / (1 - γ) + ‖VStar.1‖ := by
        intro pi' x' h'
        have _ := isProbabilityMeasure_trueProcessLaw Xi hq hw h'
        dsimp only [histTruncValue]
        refine abs_integral_le_integral_abs.trans
          ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const (max C 0 / (1 - γ) + ‖VStar.1‖)) ?_).trans (by simp))
        filter_upwards [ae_mem_Xi_trueProcessLaw hXi hq hw h'] with ω hω
        exact abs_histTrunc_integrand_le c F hF hγ₀ hγ₁ hC pi' VStar T x' hω
      have h_meas_rhs : Measurable (fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
          (c x₀.1 u₀.1 ξ₀ +
            γ * ∑ h' : H, varpi η₀ h' *
              histTruncValue (Xi := Xi) c F hF varpi hw q (shiftHistPolicy pol η₀ ξ₀) γ VStar T
                (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) h') * q η₀ ξ₀) := by
        have h_term_m : ∀ h' : H, Measurable (fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
            histTruncValue (Xi := Xi) c F hF varpi hw q (shiftHistPolicy pol η₀ ξ₀) γ VStar T
              (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) h') := by
          intro h'
          simp_rw [histTruncValue_eq_finSum c hc_joint F hF hF_joint hXi varpi hw hq hγ₀ hγ₁ hC
            (shiftHistPolicy pol η₀ _) (isMeasurableHistPolicy_shiftHistPolicy hpi η₀ _) VStar T
            (nextState (Xi := Xi) F hF x₀ u₀ _)]
          refine Finset.measurable_sum _ fun eta' _ ↦ measurable_const.mul ?_
          exact ((Finset.measurable_prod _ fun r _ ↦
            (hq.1 (eta' r)).comp ((measurable_pi_apply r).comp measurable_snd)).mul
            (measurable_shift_finiteTruncPhi c hc_joint F hF hF_joint hXi pol hpi γ VStar T
              x₀ η₀ eta')).stronglyMeasurable.integral_prod_right'.measurable
        exact ((hc_meas x₀.1 u₀.1).add (measurable_const.mul
          (Finset.measurable_sum _ fun h' _ ↦ measurable_const.mul (h_term_m h')))).mul (hq.1 η₀)
      refine ((integrable_of_integral_eq_one (hq.2.2 η₀)).mul_const
        (max C 0 + γ * (max C 0 / (1 - γ) + ‖VStar.1‖))).mono'
        h_meas_rhs.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hXi] with ξ₀ hξ₀
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.2.1 η₀ ξ₀)]
      have h_sum_le : |∑ h' : H, varpi η₀ h' *
          histTruncValue (Xi := Xi) c F hF varpi hw q (shiftHistPolicy pol η₀ ξ₀) γ VStar T
            (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) h'| ≤ max C 0 / (1 - γ) + ‖VStar.1‖ := by
        calc
          |∑ h' : H, varpi η₀ h' * _|
            ≤ ∑ h' : H, varpi η₀ h' * (max C 0 / (1 - γ) + ‖VStar.1‖) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h' _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw.1 η₀ h')]
                exact mul_le_mul_of_nonneg_left (h_bound_trunc _ _ _) (hw.1 η₀ h'))
          _ = max C 0 / (1 - γ) + ‖VStar.1‖ := by rw [← Finset.sum_mul, hw.2 η₀, one_mul]
      have h_br : |c x₀.1 u₀.1 ξ₀ + γ * ∑ h' : H, varpi η₀ h' * _| ≤
          max C 0 + γ * (max C 0 / (1 - γ) + ‖VStar.1‖) :=
        (abs_add_le _ _).trans (add_le_add
          ((hC x₀.1 x₀.2 u₀.1 u₀.2 ξ₀ hξ₀).trans (le_max_left C 0))
          (by rw [abs_mul, abs_of_nonneg hγ₀]; exact mul_le_mul_of_nonneg_left h_sum_le hγ₀))
      calc
        |c x₀.1 u₀.1 ξ₀ + γ * _| * q η₀ ξ₀
          ≤ (max C 0 + γ * (max C 0 / (1 - γ) + ‖VStar.1‖)) * q η₀ ξ₀ :=
            mul_le_mul_of_nonneg_right h_br (hq.2.1 η₀ ξ₀)
        _ = q η₀ ξ₀ * (max C 0 + γ * (max C 0 / (1 - γ) + ‖VStar.1‖)) := by ring
    refine setIntegral_mono_on
      (integrableOn_stageContinuation_mul_density hF hXi hc_meas hF_meas hw hγ₀ hC
        (hq.1 η₀) (hq.2.1 η₀) (hq.2.2 η₀) VStar x₀ η₀ u₀)
      h_rhs_int hXi fun ξ₀ _ ↦ ?_
    rw [stageContinuation_def]
    refine mul_le_mul_of_nonneg_right ?_ (hq.2.1 η₀ ξ₀)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hγ₀)
    refine Finset.sum_le_sum fun h' _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.1 η₀ h')
    exact optValue_le_histTruncValue c hc_joint F hF hF_joint hXi varpi hw hq
      γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas
      T (shiftHistPolicy pol η₀ ξ₀) (isMeasurableHistPolicy_shiftHistPolicy hpi η₀ ξ₀)
      (nextState (Xi := Xi) F hF x₀ u₀ ξ₀) h'

private lemma histTruncValue_toHistPolicy_eq_optValue [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (piStar : X → H → U) (hpiStar_meas : ∀ h : H, Measurable fun x : X ↦ (piStar x h).1)
    (hpiStar : ∀ x h,
      bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
        x h (piStar x h) =
      ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) x h u) :
    ∀ (T : ℕ) (x₀ : X) (η₀ : H),
      histTruncValue (Xi := Xi) c F hF varpi hw q (toHistPolicy (dXi := dXi) piStar) γ
          (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
          T x₀ η₀ =
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
          (DiscreteSpace.mk (x₀, η₀))
  | 0, x₀, η₀ =>
    histTruncValue_zero c F hF hXi varpi hw hq (toHistPolicy (dXi := dXi) piStar) γ _ x₀ η₀
  | T + 1, x₀, η₀ => by
    set VStar := optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas
    rw [histTruncValue_succ c hc_joint F hF hF_joint hXi varpi hw hq hγ₀ hγ₁ hC
      (toHistPolicy (dXi := dXi) piStar) (isMeasurableHistPolicy_toHistPolicy hpiStar_meas)
      VStar T x₀ η₀]
    have h_inner : ∀ (ξ₀ : EuclideanSpace ℝ (Fin dXi)) (h' : H),
        histTruncValue (Xi := Xi) c F hF varpi hw q
          (shiftHistPolicy (toHistPolicy (dXi := dXi) piStar) η₀ ξ₀) γ VStar T
          (nextState (Xi := Xi) F hF x₀
            (toHistPolicy (dXi := dXi) piStar 0 x₀ (fun _ : Fin 1 ↦ η₀)
              (fun i : Fin 0 ↦ Fin.elim0 i)) ξ₀) h' =
        VStar.1 (DiscreteSpace.mk
          (nextState (Xi := Xi) F hF x₀ (piStar x₀ η₀) ξ₀, h')) := by
      intro ξ₀ h'
      rw [shiftHistPolicy_toHistPolicy, toHistPolicy_apply]
      exact histTruncValue_toHistPolicy_eq_optValue c hc_joint F hF hF_joint hXi varpi hw hq
        γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas piStar hpiStar_meas hpiStar T _ h'
    simp_rw [h_inner, toHistPolicy_apply]
    change bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x₀ η₀ (piStar x₀ η₀) =
      VStar.1 (DiscreteSpace.mk (x₀, η₀))
    rw [hpiStar x₀ η₀]
    have hfp : (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar).1
        (DiscreteSpace.mk (x₀, η₀)) = VStar.1 (DiscreteSpace.mk (x₀, η₀)) := by
      rw [bellmanOp_optValue]
    simpa only [bellmanOp_apply] using hfp

private lemma tendsto_histTruncValue_histPolicyValue [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (V : BoundedContextFun X H) (x₀ : X) (η₀ : H) :
    Tendsto
      (fun T : ℕ ↦ histTruncValue (Xi := Xi) c F hF varpi hw q pi γ V T x₀ η₀)
      atTop
      (𝓝 (histPolicyValue (Xi := Xi) c F hF varpi hw q pi γ x₀ η₀)) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ := isProbabilityMeasure_trueProcessLaw Xi hq hw η₀
  let B_dom : ℝ := max C 0 / (1 - γ) + ‖V.1‖
  have h_summ : Summable fun t : ℕ ↦ γ ^ t * max C 0 :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (max C 0)
  rw [histPolicyValue_def]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B_dom)
    (fun T ↦ (measurable_histTrunc_integrand c hc_joint F hF hF_joint hXi pi hpi γ V T x₀
      ).aestronglyMeasurable)
    (integrable_const B_dom) (fun T ↦ ?_) ?_
  · filter_upwards [ae_mem_Xi_trueProcessLaw hXi hq hw η₀] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_histTrunc_integrand_le c F hF hγ₀ hγ₁ hC pi V T x₀ hω
  · filter_upwards [ae_mem_Xi_trueProcessLaw hXi hq hw η₀] with ω hω
    rw [histDiscountedReturn_def]
    have h_summ_ω : Summable fun t : ℕ ↦
        γ ^ t *
          let xt := histClosedLoopState (Xi := Xi) F hF pi x₀ ω t
          let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
          c xt.1 ut.1 (ω t).1 := by
      refine Summable.of_norm_bounded h_summ fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
      exact mul_le_mul_of_nonneg_left
        ((hC _ (Subtype.property _) _ (Subtype.property _) _ (hω t)).trans (le_max_left C 0))
        (pow_nonneg hγ₀ t)
    have h_tail : Tendsto (fun T : ℕ ↦
        γ ^ T * V.1 (DiscreteSpace.mk (histClosedLoopState (Xi := Xi) F hF pi x₀ ω T, (ω T).2)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun T ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖V.1‖)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ T)]
      exact mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.norm_coe_le_norm V.1 _) (pow_nonneg hγ₀ T)
    simpa only [add_zero] using h_summ_ω.hasSum.tendsto_sum_nat.add h_tail

end PolicyOptimalityProofs

section MainTheorems

variable {dX dU dXi : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- **Bellman lower bound (`\eqref{soc-inf}`–`\eqref{bell-inf}`)**: for any measurable
history-dependent policy $\pi = (\pi_0, \pi_1, \ldots)$, the unique fixed point $V^*$ of the
stationary Bellman equation satisfies $V^*(x_0, \eta_0) \le J(\pi; x_0, \eta_0)$. -/
theorem optValue_le_histPolicyValue
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (x₀ : X) (η₀ : H) :
    (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
        (DiscreteSpace.mk (x₀, η₀)) ≤
      histPolicyValue (Xi := Xi) c F hF varpi hw q pi γ x₀ η₀ := by
  refine ge_of_tendsto'
    (tendsto_histTruncValue_histPolicyValue c hc_joint F hF hF_joint hXi varpi hw hq
      γ C hγ₀ hγ₁ hC pi hpi
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) x₀ η₀)
    (?_ : ∀ T : ℕ,
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
        (DiscreteSpace.mk (x₀, η₀)) ≤
      histTruncValue (Xi := Xi) c F hF varpi hw q pi γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) T x₀ η₀)
  intro T
  exact optValue_le_histTruncValue c hc_joint F hF hF_joint hXi varpi hw hq
    γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas T pi hpi x₀ η₀

/-- **Optimality of stationary Markov Bellman selectors (`\eqref{bell-inf}`)**: if
$\pi^* : \mathcal{X} \times \mathcal{H} \to \mathcal{U}$ is measurable in $x$ and attains the
Bellman infimum at $V^*$, then $J(\tilde{\pi}^*; x_0, \eta_0) = V^*(x_0, \eta_0)$. -/
theorem optValue_eq_histPolicyValue_of_optimal
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (piStar : X → H → U) (hpiStar_meas : ∀ h : H, Measurable fun x : X ↦ (piStar x h).1)
    (hpiStar : ∀ x h,
      bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
        x h (piStar x h) =
      ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) x h u)
    (x₀ : X) (η₀ : H) :
    histPolicyValue (Xi := Xi) c F hF varpi hw q (toHistPolicy (dXi := dXi) piStar) γ x₀ η₀ =
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
        (DiscreteSpace.mk (x₀, η₀)) := by
  set VStar := optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas
  have ht := tendsto_histTruncValue_histPolicyValue c hc_joint F hF hF_joint hXi varpi hw hq
    γ C hγ₀ hγ₁ hC (toHistPolicy (dXi := dXi) piStar)
    (isMeasurableHistPolicy_toHistPolicy hpiStar_meas) VStar x₀ η₀
  have hconst : (fun T : ℕ ↦
      histTruncValue (Xi := Xi) c F hF varpi hw q (toHistPolicy (dXi := dXi) piStar) γ
        VStar T x₀ η₀) =
      fun _ : ℕ ↦ VStar.1 (DiscreteSpace.mk (x₀, η₀)) :=
    funext fun T ↦ histTruncValue_toHistPolicy_eq_optValue c hc_joint F hF hF_joint hXi varpi hw hq
      γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas piStar hpiStar_meas hpiStar T x₀ η₀
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- **No loss of optimality over history-dependent policies
(`\eqref{soc-inf}`--`\eqref{bell-inf}`)**:
when a measurable stationary Markov selector $\pi^*$ attains the Bellman infimum, the unique
Bellman fixed point $V^*(x_0, \eta_0)$ equals the infimum of $J(\pi; x_0, \eta_0)$ over all
measurable history-dependent policies $\pi \in \Pi$. -/
theorem optValue_eq_iInf_histPolicyValue
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (piStar : X → H → U) (hpiStar_meas : ∀ h : H, Measurable fun x : X ↦ (piStar x h).1)
    (hpiStar : ∀ x h,
      bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
        x h (piStar x h) =
      ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) x h u)
    (x₀ : X) (η₀ : H) :
    (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
        (DiscreteSpace.mk (x₀, η₀)) =
      ⨅ pi : {pi : HistPolicy X U dXi H // IsMeasurableHistPolicy pi},
        histPolicyValue (Xi := Xi) c F hF varpi hw q pi.1 γ x₀ η₀ := by
  set VStar := optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas
  let piStar_hist : {pi : HistPolicy X U dXi H // IsMeasurableHistPolicy pi} :=
    ⟨toHistPolicy (dXi := dXi) piStar, isMeasurableHistPolicy_toHistPolicy hpiStar_meas⟩
  have _ : Nonempty {pi : HistPolicy X U dXi H // IsMeasurableHistPolicy pi} := ⟨piStar_hist⟩
  have hbdd : BddBelow (Set.range fun
      pi : {pi : HistPolicy X U dXi H // IsMeasurableHistPolicy pi} ↦
      histPolicyValue (Xi := Xi) c F hF varpi hw q pi.1 γ x₀ η₀) :=
    ⟨VStar.1 (DiscreteSpace.mk (x₀, η₀)), by
      rintro _ ⟨pi, rfl⟩
      exact optValue_le_histPolicyValue c hc_joint F hF hF_joint hXi varpi hw hq
        γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas pi.1 pi.2 x₀ η₀⟩
  exact le_antisymm
    (le_ciInf fun pi ↦ optValue_le_histPolicyValue c hc_joint F hF hF_joint hXi varpi hw hq
      γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas pi.1 pi.2 x₀ η₀)
    (ciInf_le_of_le hbdd piStar_hist
      (optValue_eq_histPolicyValue_of_optimal c hc_joint F hF hF_joint hXi varpi hw hq
        γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas piStar hpiStar_meas hpiStar x₀ η₀).le)

end MainTheorems

end Papers.arxiv_2602_22047
