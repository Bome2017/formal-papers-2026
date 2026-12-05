module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2605_14297.MixedGradient

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Vanishing of the Mixed-Gradient Cross Term for Near-Best Responses

Formalizes Section 3.3 and Appendix B.3.1 / C of Alvo, Russo, and Kanoria (`arXiv:2605.14297v1`,
`\label{sec:cross-term-vanishes}`, `\label{sec:proof-of-vanishing-cross-term}`, lines 569--606,
1173--1422): `IsEpsBestResponse`, `expectedCrossTerm`, `CrossTermRegularity`, Theorem 2
(`norm_expectedCrossTerm_le`), best-response corollary, and multi-mode witness.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_14297

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal InnerProductSpace Papers.arxiv_2605_14297

/-! ### 1. Near-Best Responses and Expected Cross Term -/
section CrossTermDefs
variable {Φ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace Ξ]
  [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- $\varepsilon$-best response wrt $\pi^{\mathcal{X}}_\star$ and $\rho$. -/
def IsEpsBestResponse (M : HybridMDP dS p X Ξ) (γ : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin dS)))
    (πX πX_star : DiscretePolicy dS X) (πB : ContPolicy dS p X) (ε : ℝ) : Prop :=
  expectedValueFn M γ ρ πX πB - expectedValueFn M γ ρ πX_star πB ≤ ε

lemma isEpsBestResponse_def (M : HybridMDP dS p X Ξ) (γ : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin dS))) (πX πX_star : DiscretePolicy dS X)
    (πB : ContPolicy dS p X) (ε : ℝ) : IsEpsBestResponse M γ ρ πX πX_star πB ε =
      (expectedValueFn M γ ρ πX πB - expectedValueFn M γ ρ πX_star πB ≤ ε) := by rfl

@[simp] lemma isEpsBestResponse_iff {M : HybridMDP dS p X Ξ} {γ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin dS))} {πX πX_star : DiscretePolicy dS X}
    {πB : ContPolicy dS p X} {ε : ℝ} : IsEpsBestResponse M γ ρ πX πX_star πB ε ↔
      expectedValueFn M γ ρ πX πB - expectedValueFn M γ ρ πX_star πB ≤ ε := by rfl

variable (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X) (γ : ℝ)
  (ρ : Measure (EuclideanSpace ℝ (Fin dS)))

/-- Expected cross term $\mathcal{C}(\phi, \kappa)$ (`thm:cross-term-vanishes-for-near-opt`). -/
def expectedCrossTerm (φ : Φ) (κ : K) : K := ∫ z, (∑' t : ℕ, (γ ^ t * actionValueFn M γ
  (P.disc φ) (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t) (trajAction M (P.cont κ) z.1 z.2 t))
  • trajLogScoreKappa M P φ κ z.1 z.2 t) ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ))

lemma expectedCrossTerm_def (φ : Φ) (κ : K) : expectedCrossTerm M P γ ρ φ κ = ∫ z, (∑' t : ℕ,
    (γ ^ t * actionValueFn M γ (P.disc φ) (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t)
      (trajAction M (P.cont κ) z.1 z.2 t)) • trajLogScoreKappa M P φ κ z.1 z.2 t)
    ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ)) := by rfl

lemma expectedCrossTerm_eq_postDiscreteQ (φ : Φ) (κ : K) : expectedCrossTerm M P γ ρ φ κ = ∫ z,
    (∑' t : ℕ, (γ ^ t * postDiscreteQ M γ (P.disc φ) (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t)
      (z.2 t).1) • trajLogScoreKappa M P φ κ z.1 z.2 t)
    ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ)) := by
  rw [expectedCrossTerm_def]; simp_rw [trajAction_apply, postDiscreteQ_apply]

/-- Advantage cross-term component $T_1$ (line 1293). -/
def crossTermT1 (πX_star : DiscretePolicy dS X) (φ : Φ) (κ : K) : K := ∫ z, (∑' t : ℕ,
  (γ ^ t * postDiscreteAdv M γ πX_star (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t) (z.2 t).1)
  • trajLogScoreKappa M P φ κ z.1 z.2 t) ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ))

lemma crossTermT1_def (πX_star : DiscretePolicy dS X) (φ : Φ) (κ : K) :
    crossTermT1 M P γ ρ πX_star φ κ = ∫ z, (∑' t : ℕ, (γ ^ t * postDiscreteAdv M γ πX_star
      (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t) (z.2 t).1) •
      trajLogScoreKappa M P φ κ z.1 z.2 t) ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ)) := by
  rfl

/-- Continuation Q-difference cross-term component $T_2$ (line 1304). -/
def crossTermT2 (πX_star : DiscretePolicy dS X) (φ : Φ) (κ : K) : K := ∫ z, (∑' t : ℕ,
  (γ ^ t * (postDiscreteQ M γ (P.disc φ) (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t) (z.2 t).1 -
  postDiscreteQ M γ πX_star (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t) (z.2 t).1)) •
  trajLogScoreKappa M P φ κ z.1 z.2 t) ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ))

lemma crossTermT2_def (πX_star : DiscretePolicy dS X) (φ : Φ) (κ : K) :
    crossTermT2 M P γ ρ πX_star φ κ = ∫ z, (∑' t : ℕ, (γ ^ t * (postDiscreteQ M γ (P.disc φ)
      (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t) (z.2 t).1 - postDiscreteQ M γ πX_star
      (P.cont κ) (trajState M (P.cont κ) z.1 z.2 t) (z.2 t).1)) •
      trajLogScoreKappa M P φ κ z.1 z.2 t) ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ)) := by
  rfl
end CrossTermDefs

/-! ### 2. Assumption 1 (`ass:regularity-cross-term`) and Regularity Helpers -/
/-- Assumption 1 (`\label{ass:regularity-cross-term}`, lines 572--582) with MDP regularity. -/
structure CrossTermRegularity {Φ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ξ] (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X) (γ : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin dS))) (B_c C L_π L_s : ℝ) where
  measurableSet_stateSet : MeasurableSet M.stateSet
  isProb_rho : IsProbabilityMeasure ρ
  rho_supported : ρ M.stateSetᶜ = 0
  hasBoundedCost : M.HasBoundedCost B_c
  gamma_nonneg : 0 ≤ γ
  gamma_lt_one : γ < 1
  cont_feasible : ∀ κ, (P.cont κ).IsFeasibleFor M
  C_nonneg : 0 ≤ C
  L_pi_nonneg : 0 ≤ L_π
  L_s_nonneg : 0 ≤ L_s
  /-- Best-response discrete policy $\pi^{\mathcal{X},*}_\kappa$ minimizing value for `κ`. -/
  bestResponse : K → DiscretePolicy dS X
  statewise_bestResponse : ∀ (κ : K) (πX : DiscretePolicy dS X), ∀ s ∈ M.stateSet,
    valueFn M γ (bestResponse κ) (P.cont κ) s ≤ valueFn M γ πX (P.cont κ) s
  uniform_near_best_response : ∀ (φ : Φ) (κ : K) (ε : ℝ), 0 ≤ ε →
    IsEpsBestResponse M γ ρ (P.disc φ) (bestResponse κ) (P.cont κ) ε →
    ∀ (ρ' : Measure (EuclideanSpace ℝ (Fin dS))), IsProbabilityMeasure ρ' → ρ' M.stateSetᶜ = 0 →
      expectedValueFn M γ ρ' (P.disc φ) (P.cont κ) -
        expectedValueFn M γ ρ' (bestResponse κ) (P.cont κ) ≤ C * ε
  prob_pos : ∀ φ, ∀ s ∈ M.stateSet, ∀ x : X, 0 < (P.disc φ).prob s x
  differentiableAt_prob : ∀ φ, ∀ s ∈ M.stateSet, ∀ x : X,
    DifferentiableAt ℝ (fun s' ↦ (P.disc φ).prob s' x) s
  norm_fderiv_log_prob_le : ∀ φ, ∀ s ∈ M.stateSet, ∀ x : X,
    ‖fderiv ℝ (fun s' ↦ Real.log ((P.disc φ).prob s' x)) s‖ ≤ L_π
  differentiableAt_trajState : ∀ (κ : K) (s₀ : EuclideanSpace ℝ (Fin dS)), s₀ ∈ M.stateSet →
    ∀ (ω : ℕ → X × Ξ) (t : ℕ), 1 ≤ t →
      DifferentiableAt ℝ (fun κ' ↦ trajState M (P.cont κ') s₀ ω t) κ
  norm_fderiv_trajState_le : ∀ (κ : K) (s₀ : EuclideanSpace ℝ (Fin dS)), s₀ ∈ M.stateSet →
    ∀ (ω : ℕ → X × Ξ) (t : ℕ), 1 ≤ t →
      ‖fderiv ℝ (fun κ' ↦ trajState M (P.cont κ') s₀ ω t) κ‖ ≤ L_s

private abbrev St (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Helpers
section HelpersTraj
variable {dS p : ℕ} {X Ξ : Type*} [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [MeasurableSpace Ξ]

private lemma mTraj (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X) (t : ℕ)
    {a : St dS → X → ℝ} (ha : ∀ x, Measurable (fun s ↦ a s x)) :
    Measurable (fun z : St dS × (ℕ → X × Ξ) ↦ a (trajState M πB z.1 z.2 t) (z.2 t).1) := by
  classical
  let _ := Fintype.ofFinite X
  have hxt : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ (z.2 t).1) :=
    measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)
  rw [show (fun z : St dS × (ℕ → X × Ξ) ↦ a (trajState M πB z.1 z.2 t) (z.2 t).1) = fun z ↦
    ∑ x : X, (if (z.2 t).1 = x then (1 : ℝ) else 0) * a (trajState M πB z.1 z.2 t) x from
    funext fun _ ↦ by simp]
  exact Finset.measurable_sum Finset.univ fun x _ ↦ (Measurable.ite (hxt (measurableSet_singleton
    x)) measurable_const measurable_const).mul ((ha x).comp (measurable_trajState M πB t))
end HelpersTraj

variable {Φ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {dS p : ℕ} {X Ξ : Type*}
  [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
  {M : HybridMDP dS p X Ξ} {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ}
  {ρ : Measure (EuclideanSpace ℝ (Fin dS))} {B_c C L_π L_s : ℝ}

private lemma tSlope [CompleteSpace K] {f : K → ℝ} {κ v : K} (hf : DifferentiableAt ℝ f κ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (f (κ + ((n : ℝ) + 1)⁻¹ • v) - f κ))
      atTop (𝓝 ⟪v, gradient f κ⟫_ℝ) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ f (κ + r • v)) ((fderiv ℝ f κ) v) 0 :=
    (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f κ) (κ + (0 : ℝ) • v)).comp_hasDerivAt
      0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add κ)
  rw [real_inner_comm, inner_gradient_left]
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [Function.comp_def, smul_eq_mul, inv_inv] using h1.tendsto_slope_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩)

private lemma smGrad {α : Type*} [CompleteSpace K] [SecondCountableTopology K] [MeasurableSpace α]
    {g : K → α → ℝ} {κ : K} (hg : ∀ κ', Measurable (g κ'))
    (hd : ∀ y, DifferentiableAt ℝ (fun κ' ↦ g κ' y) κ) :
    StronglyMeasurable (fun y ↦ gradient (fun κ' ↦ g κ' y) κ) := by
  have h : AEStronglyMeasurable (fun y ↦ gradient (fun κ' ↦ g κ' y) κ) Measure.count :=
    (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).2 fun v ↦
      (stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) y ↦ ((n : ℝ) + 1) *
        (g (κ + ((n : ℝ) + 1)⁻¹ • v) y - g κ y))
        (fun _ ↦ (measurable_const.mul ((hg _).sub (hg κ))).stronglyMeasurable)
        (tendsto_pi_nhds.2 fun y ↦ tSlope (hd y))).aestronglyMeasurable
  rw [show (fun y ↦ gradient (fun κ' ↦ g κ' y) κ) = h.mk _ from funext fun y ↦
    Measure.ae_count_iff.mp h.ae_eq_mk y]; exact h.stronglyMeasurable_mk

private lemma mPdQ (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) (x : X) :
    Measurable (fun s ↦ postDiscreteQ M γ πX πB s x) := by
  let _ := reg; simp_rw [postDiscreteQ_def]
  exact (measurable_actionValueFn reg.hasBoundedCost reg.gamma_nonneg reg.gamma_lt_one πX πB
    x).comp (measurable_id.prodMk (πB.measurable_act x))

private lemma mPdA (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) (x : X) :
    Measurable (fun s ↦ postDiscreteAdv M γ πX πB s x) := by
  simp_rw [postDiscreteAdv_def]; exact (mPdQ reg πX πB x).sub (measurable_valueFn
    reg.hasBoundedCost reg.gamma_nonneg reg.gamma_lt_one πX πB)

private lemma bdPdA (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) (s : St dS) (x : X) :
    |postDiscreteAdv M γ πX πB s x| ≤ 2 * (B_c / (1 - γ)) := by
  rw [postDiscreteAdv_apply]; linarith [abs_sub (actionValueFn M γ πX πB s (x, πB.act s x))
    (valueFn M γ πX πB s), abs_actionValueFn_le reg.hasBoundedCost reg.gamma_nonneg
    reg.gamma_lt_one πX πB s (x, πB.act s x), abs_valueFn_le reg.hasBoundedCost reg.gamma_nonneg
    reg.gamma_lt_one πX πB s]

private lemma sumGeom {E α : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : ℕ → α → E} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (B : ℝ) (hsm : ∀ t, AEStronglyMeasurable (f t) μ) (hbd : ∀ t, ∀ᵐ y ∂μ, ‖f t y‖ ≤
    γ ^ t * B) : (∀ t, Integrable (f t) μ) ∧ Summable (fun t ↦ ∫ y, ‖f t y‖ ∂μ) ∧ Integrable
    (fun y ↦ ∑' t, f t y) μ := by
  have hg := (summable_geometric_of_lt_one hγ0 hγ1).mul_right B
  have hi t : Integrable (f t) μ := Integrable.of_bound (hsm t) (γ ^ t * B) (hbd t)
  have hsum : ∀ᵐ y ∂μ, ∀ t, ‖f t y‖ ≤ γ ^ t * B := ae_all_iff.2 hbd
  refine ⟨hi, Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦
    (integral_mono_ae (hi t).norm (integrable_const _) (hbd t)).trans_eq (by simp [integral_const]))
    hg, Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (f := fun N y ↦ ∑ t ∈
    Finset.range N, f t y) (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦ hsm t) (by
    filter_upwards [hsum] with y hy; exact (Summable.of_norm_bounded hg hy).hasSum.tendsto_sum_nat))
    (B / (1 - γ)) ?_⟩
  filter_upwards [hsum] with y hy; have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hy hg
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hy hg).trans_eq (by rw [tsum_mul_right,
    tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv, mul_comm]))

private lemma daTraj (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) (κ : K)
    {s₀ : St dS} (hs₀ : s₀ ∈ M.stateSet) (ω : ℕ → X × Ξ) (t : ℕ) :
    DifferentiableAt ℝ (fun κ' ↦ trajState M (P.cont κ') s₀ ω t) κ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  exacts [by simp [trajState_zero, differentiableAt_const], reg.differentiableAt_trajState κ s₀ hs₀
    ω t ht]

private lemma daProb (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) (φ : Φ) (κ : K)
    {s₀ : St dS} (hs₀ : s₀ ∈ M.stateSet) (ω : ℕ → X × Ξ) (t : ℕ) (x : X) :
    DifferentiableAt ℝ (fun κ' ↦ (P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) x) κ :=
  ((reg.differentiableAt_prob φ _ (trajState_mem_stateSet (reg.cont_feasible κ) hs₀ ω t) x).comp κ
    (daTraj reg κ hs₀ ω t) : DifferentiableAt ℝ ((fun s' ↦ (P.disc φ).prob s' x) ∘
      fun κ' ↦ trajState M (P.cont κ') s₀ ω t) κ)

private lemma bdGradLog [CompleteSpace K] (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    (φ : Φ) (κ : K) {s₀ : St dS} (hs₀ : s₀ ∈ M.stateSet) (ω : ℕ → X × Ξ) (t : ℕ) (x : X) :
    ‖gradient (fun κ' ↦ Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) x)) κ‖ ≤
      L_π * L_s := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]; rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [show (fun κ' ↦ Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω 0) x)) = fun _ ↦
      Real.log ((P.disc φ).prob s₀ x) from funext fun _ ↦ by rw [trajState_zero]]
    simp [mul_nonneg reg.L_pi_nonneg reg.L_s_nonneg]
  · have hst := trajState_mem_stateSet (reg.cont_feasible κ) hs₀ ω t
    change ‖fderiv ℝ ((fun s' ↦ Real.log ((P.disc φ).prob s' x)) ∘ fun κ' ↦ trajState M (P.cont
      κ') s₀ ω t) κ‖ ≤ L_π * L_s
    rw [fderiv_comp κ ((reg.differentiableAt_prob φ _ hst x).log (reg.prob_pos φ _ hst x).ne')
      (reg.differentiableAt_trajState κ s₀ hs₀ ω t ht)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (reg.norm_fderiv_log_prob_le φ
      _ hst x) (reg.norm_fderiv_trajState_le κ s₀ hs₀ ω t ht) (norm_nonneg _) reg.L_pi_nonneg)

private lemma aeStateJ (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    ∀ᵐ z ∂(hybridJointMeasure M ρ πX πB), z.1 ∈ M.stateSet := by
  have := reg.isProb_rho; rw [ae_iff, show {z : St dS × (ℕ → X × Ξ) | ¬z.1 ∈ M.stateSet} =
    Prod.fst ⁻¹' M.stateSetᶜ from rfl, ← Measure.map_apply measurable_fst
    reg.measurableSet_stateSet.compl]
  change (hybridJointMeasure M ρ πX πB).fst M.stateSetᶜ = 0; rw [hybridJointMeasure_fst,
    reg.rho_supported]

private lemma aesmLogK [CompleteSpace K] [SecondCountableTopology K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) (φ : Φ) (κ : K) (t : ℕ) :
    AEStronglyMeasurable (fun z ↦ trajLogScoreKappa M P φ κ z.1 z.2 t)
      (hybridJointMeasure M ρ (P.disc φ) (P.cont κ)) := by
  refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).2 fun v ↦ ?_
  have hg (κ' : K) : Measurable (fun z : St dS × (ℕ → X × Ξ) ↦ Real.log ((P.disc φ).prob
      (trajState M (P.cont κ') z.1 z.2 t) (z.2 t).1)) := Real.measurable_log.comp
    (mTraj M (P.cont κ') t (P.disc φ).measurable_prob)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) z ↦ ((n : ℝ) + 1) * (Real.log
    ((P.disc φ).prob (trajState M (P.cont (κ + ((n : ℝ) + 1)⁻¹ • v)) z.1 z.2 t) (z.2 t).1) -
    Real.log ((P.disc φ).prob (trajState M (P.cont κ) z.1 z.2 t) (z.2 t).1))) (fun _ ↦
      (measurable_const.mul ((hg _).sub (hg κ))).aestronglyMeasurable) ?_
  filter_upwards [aeStateJ reg (P.disc φ) (P.cont κ)] with z hz₁
  have hst := trajState_mem_stateSet (reg.cont_feasible κ) hz₁ z.2 t
  simpa only [trajLogScoreKappa_apply, Function.comp_apply] using tSlope (v := v)
    ((daProb reg φ κ hz₁ z.2 t _).log (reg.prob_pos φ _ hst _).ne')

private def ctT [CompleteSpace K] (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (γ : ℝ) (a : St dS → X → ℝ) (φ : Φ) (κ : K) (t : ℕ) (z : St dS × (ℕ → X × Ξ)) : K :=
  (γ ^ t * a (trajState M (P.cont κ) z.1 z.2 t) (z.2 t).1) • trajLogScoreKappa M P φ κ z.1 z.2 t

private lemma bdCtT [CompleteSpace K] (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    (φ : Φ) (κ : K) {a : St dS → X → ℝ} {B_a : ℝ} (hB_a : 0 ≤ B_a) (ha_bd : ∀ s ∈ M.stateSet,
    ∀ x : X, |a s x| ≤ B_a) {z : St dS × (ℕ → X × Ξ)} (hz₁ : z.1 ∈ M.stateSet) (t : ℕ) :
    ‖ctT M P γ a φ κ t z‖ ≤ γ ^ t * (B_a * (L_π * L_s)) := by
  have hst := trajState_mem_stateSet (reg.cont_feasible κ) hz₁ z.2 t; dsimp only [ctT]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg reg.gamma_nonneg t),
    mul_assoc, trajLogScoreKappa_apply]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ha_bd _ hst _) (bdGradLog reg φ κ hz₁ z.2 t
    (z.2 t).1) (norm_nonneg _) hB_a) (pow_nonneg reg.gamma_nonneg t)

private lemma sumCtT [CompleteSpace K] (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    (φ : Φ) (κ : K) {a : St dS → X → ℝ} {B_a : ℝ} (hB_a : 0 ≤ B_a) (ha_bd : ∀ s ∈ M.stateSet,
    ∀ x : X, |a s x| ≤ B_a) {z : St dS × (ℕ → X × Ξ)} (hz₁ : z.1 ∈ M.stateSet) :
    Summable (fun t : ℕ ↦ ctT M P γ a φ κ t z) ∧ Summable (fun t : ℕ ↦ ‖ctT M P γ a φ κ t z‖) ∧
      ‖∑' t : ℕ, ctT M P γ a φ κ t z‖ ≤ B_a * (L_π * L_s) / (1 - γ) := by
  have hg := (summable_geometric_of_lt_one reg.gamma_nonneg reg.gamma_lt_one).mul_right
    (B_a * (L_π * L_s))
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (bdCtT reg φ κ hB_a ha_bd hz₁) hg
  refine ⟨hs.of_norm, hs, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (bdCtT reg φ κ hB_a
    ha_bd hz₁) hg).trans_eq (by rw [tsum_mul_right, tsum_geometric_of_lt_one reg.gamma_nonneg
    reg.gamma_lt_one, div_eq_mul_inv, mul_comm]))⟩

private lemma intCtT [CompleteSpace K] [SecondCountableTopology K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) (φ : Φ) (κ : K) {a : St dS → X → ℝ}
    {B_a : ℝ} (hB_a : 0 ≤ B_a) (ha_m : ∀ x : X, Measurable (fun s ↦ a s x))
    (ha_bd : ∀ s ∈ M.stateSet, ∀ x : X, |a s x| ≤ B_a) :
    let μ := hybridJointMeasure M ρ (P.disc φ) (P.cont κ)
    (∀ t : ℕ, Integrable (ctT M P γ a φ κ t) μ) ∧ (Summable fun t : ℕ ↦ ∫ z, ‖ctT M P γ a φ κ t
      z‖ ∂μ) ∧ Integrable (fun z ↦ ∑' t : ℕ, ctT M P γ a φ κ t z) μ :=
  have := reg.isProb_rho; sumGeom _ reg.gamma_nonneg reg.gamma_lt_one (B_a * (L_π * L_s))
    (fun t ↦ ((measurable_const.mul (mTraj M (P.cont κ) t ha_m)).aestronglyMeasurable).smul
      (aesmLogK reg φ κ t)) fun t ↦ by
    filter_upwards [aeStateJ reg (P.disc φ) (P.cont κ)] with z hz₁
    exact bdCtT reg φ κ hB_a ha_bd hz₁ t
end Helpers

/-! ### 3. Intermediate Lemmas and Proof of Theorem 2 (`sec:proof-of-vanishing-cross-term`) -/
private def pointPolicy {dS : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (π_star : DiscretePolicy dS X) (s₀ : St dS) (x₀ : X) : DiscretePolicy dS X where
  prob s y := if s = s₀ then (if y = x₀ then 1 else 0) else π_star.prob s y
  prob_nonneg s y := by
    split_ifs <;> [exact zero_le_one; exact le_rfl; exact π_star.prob_nonneg s y]
  prob_sum_one s := by split_ifs <;> [simp; exact π_star.prob_sum_one s]
  measurable_prob y := Measurable.ite (measurableSet_singleton s₀) measurable_const
    (π_star.measurable_prob y)

section MainProof
variable {Φ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {dS p : ℕ} {X Ξ : Type*}
  [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
  {M : HybridMDP dS p X Ξ} {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ}
  {ρ : Measure (EuclideanSpace ℝ (Fin dS))} {B_c C L_π L_s : ℝ}

/-- Step 1 (line 1196): $\tilde{A}_{\pi^*_\kappa}(s, x) \ge 0$ for $s \in \mathcal{S}, x \in X$. -/
theorem postDiscreteAdv_bestResponse_nonneg (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    (κ : K) {s : EuclideanSpace ℝ (Fin dS)} (hs : s ∈ M.stateSet) (x : X) :
    0 ≤ postDiscreteAdv M γ (reg.bestResponse κ) (P.cont κ) s x := by
  classical
  by_contra hlt; push Not at hlt
  let r0 := reg.gamma_nonneg; let r1 := reg.gamma_lt_one; let br := reg.bestResponse κ
  let πc := P.cont κ; let π' := pointPolicy br s x; let adv := postDiscreteAdv M γ br πc
  let μ' := hybridTrajMeasure M π' πc s; have hadv_m := mPdA reg br πc
  obtain ⟨hF_int, hF_sum, _⟩ := sumGeom μ' (f := fun t ω ↦ γ ^ t * adv (trajState M πc s ω t)
    (ω t).1) r0 r1 (2 * (B_c / (1 - γ))) (fun t ↦ (measurable_const.mul ((mTraj M πc t hadv_m).comp
    ((measurable_const (a := s)).prodMk measurable_id))).aestronglyMeasurable) fun t ↦
      Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg r0 t)]
        exact mul_le_mul_of_nonneg_left (bdPdA reg br πc _ _) (pow_nonneg r0 t)
  have hcond t : ∫ ω, adv (trajState M πc s ω t) (ω t).1 ∂μ' =
      ∫ ω, (∑ y : X, π'.prob (trajState M πc s ω t) y * adv (trajState M πc s ω t) y) ∂μ' := by
    let Ψ (x₀ : Fin t → X) (ξ₀ : Fin t → Ξ) (y : X) := adv (prefixState M πc s x₀ ξ₀ t le_rfl) y
    have hc := integral_hybridTrajMeasure_cond_lastAction M π' πc s t (Ψ := Ψ)
      (fun x₀ y ↦ ((hadv_m y).comp ((measurable_prefixState M πc x₀ t le_rfl).comp
        (measurable_const.prodMk measurable_id))).stronglyMeasurable)
      fun _ _ _ ↦ by rw [Real.norm_eq_abs]; exact bdPdA reg br πc _ _
    rw [show (fun ω ↦ adv (trajState M πc s ω t) (ω t).1) = fun ω ↦ Ψ (fun k : Fin t ↦ (ω k.1).1)
      (fun k : Fin t ↦ (ω k.1).2) (ω t).1 from funext fun ω ↦ by
        simp only [Ψ, prefixState_eq_trajState M πc s ω t le_rfl], hc]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [Ψ, prefixState_eq_trajState M πc s ω t le_rfl, smul_eq_mul])
  have hterm_np t : ∫ ω, γ ^ t * adv (trajState M πc s ω t) (ω t).1 ∂μ' ≤ 0 := by
    rw [integral_const_mul, hcond t]; refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg r0 t)
      (integral_nonpos fun ω ↦ ?_)
    by_cases hst : trajState M πc s ω t = s <;> simp only [π', pointPolicy, hst, ↓reduceIte]
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hlt.le
    · exact (sum_prob_mul_postDiscreteAdv_eq_zero reg.hasBoundedCost r0 r1 br πc _).le
  have hterm0 : ∫ ω, γ ^ 0 * adv (trajState M πc s ω 0) (ω 0).1 ∂μ' = adv s x := by
    rw [integral_const_mul, pow_zero, one_mul, hcond 0]; simp [π', pointPolicy, trajState_zero]
  have hpdl := (valueFn_sub_eq_expected_postDiscreteAdv reg.hasBoundedCost r0 r1 π' br πc s).trans
    (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hsum_exp : Summable (fun t : ℕ ↦ ∫ ω, γ ^ t * adv (trajState M πc s ω t) (ω t).1 ∂μ') :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ norm_integral_le_integral_norm _)
      hF_sum).of_norm
  have hsub_le : valueFn M γ π' πc s - valueFn M γ br πc s ≤ adv s x := by
    rw [hpdl, hsum_exp.tsum_eq_zero_add, hterm0]; exact add_le_of_nonpos_right (tsum_nonpos fun m ↦
      hterm_np (m + 1))
  exact hlt.not_ge (le_trans (sub_nonneg.2 (reg.statewise_bestResponse κ π' s hs)) hsub_le)

lemma IsEpsBestResponse.nonneg_of_bestResponse (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    {φ : Φ} {κ : K} {ε : ℝ}
    (hBest : IsEpsBestResponse M γ ρ (P.disc φ) (reg.bestResponse κ) (P.cont κ) ε) : 0 ≤ ε := by
  have := reg.isProb_rho; have hi := integrable_valueFn reg.hasBoundedCost reg.gamma_nonneg
    reg.gamma_lt_one
  have hsub : expectedValueFn M γ ρ (P.disc φ) (P.cont κ) - expectedValueFn M γ ρ
      (reg.bestResponse κ) (P.cont κ) = ∫ s₀, (valueFn M γ (P.disc φ) (P.cont κ) s₀ -
      valueFn M γ (reg.bestResponse κ) (P.cont κ) s₀) ∂ρ := by
    rw [expectedValueFn_def, expectedValueFn_def, ← integral_sub (hi _ _ ρ) (hi _ _ ρ)]
  refine (le_trans (integral_nonneg_of_ae ?_) hsub.ge).trans hBest
  filter_upwards [ae_iff.2 reg.rho_supported] with s₀ hs₀
  exact sub_nonneg.2 (reg.statewise_bestResponse κ (P.disc φ) s₀ hs₀)

/-- Step 2 (`\label{eq:advantage-bound}`, lines 1200--1221):
expected advantage lies in $[0, \varepsilon]$. -/
theorem expected_postDiscreteAdv_le_eps (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    {φ : Φ} {κ : K} {ε : ℝ}
    (hBest : IsEpsBestResponse M γ ρ (P.disc φ) (reg.bestResponse κ) (P.cont κ) ε) :
    0 ≤ ∫ z, (∑' t : ℕ, γ ^ t * postDiscreteAdv M γ (reg.bestResponse κ) (P.cont κ) (trajState M
        (P.cont κ) z.1 z.2 t) (z.2 t).1) ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ)) ∧
    ∫ z, (∑' t : ℕ, γ ^ t * postDiscreteAdv M γ (reg.bestResponse κ) (P.cont κ) (trajState M
        (P.cont κ) z.1 z.2 t) (z.2 t).1) ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ)) ≤ ε := by
  have := reg.isProb_rho; refine ⟨integral_nonneg_of_ae ?_, by
    rw [← expectedValueFn_sub_eq_joint_postDiscreteAdv reg.hasBoundedCost reg.gamma_nonneg
      reg.gamma_lt_one ρ (P.disc φ) (reg.bestResponse κ) (P.cont κ)]; exact hBest⟩
  filter_upwards [aeStateJ reg (P.disc φ) (P.cont κ)] with z hz₁
  exact tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg reg.gamma_nonneg t)
    (postDiscreteAdv_bestResponse_nonneg reg κ (trajState_mem_stateSet (reg.cont_feasible κ) hz₁
      z.2 t) (z.2 t).1)

/-- Step 3a (lines 1271--1282): $\sum_x \pi^{\mathcal{X}}_\phi(x \mid s_t(\kappa)) \bullet
\nabla_\kappa \log \pi^{\mathcal{X}}_\phi(x \mid s_t(\kappa)) = 0$. -/
theorem sum_prob_smul_scoreKappa_eq_zero [CompleteSpace K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) (φ : Φ) (κ : K)
    {s₀ : EuclideanSpace ℝ (Fin dS)} (hs₀ : s₀ ∈ M.stateSet) (ω : ℕ → X × Ξ) (t : ℕ) :
    ∑ x : X, (P.disc φ).prob (trajState M (P.cont κ) s₀ ω t) x • gradient (fun κ' ↦
      Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) x)) κ = 0 := by
  have hst := trajState_mem_stateSet (reg.cont_feasible κ) hs₀ ω t
  let pf (x : X) (κ' : K) := (P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) x
  have hpd x : DifferentiableAt ℝ (pf x) κ := daProb reg φ κ hs₀ ω t x
  have ht x : pf x κ • gradient (fun κ' ↦ Real.log (pf x κ')) κ = gradient (pf x) κ := by
    have hp := reg.prob_pos φ _ hst x
    have hg : HasGradientAt (fun κ' ↦ Real.log (pf x κ')) ((pf x κ)⁻¹ • gradient (pf x) κ) κ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
      exact (hpd x).hasFDerivAt.log hp.ne'
    rw [hg.gradient, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hg : HasGradientAt (fun κ' ↦ ∑ x : X, pf x κ') (∑ x : X, gradient (pf x) κ) κ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum, show (fun κ' ↦ ∑ x : X, pf x κ') = ∑ x : X, pf x
      from funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
    simp_rw [toDual_gradient]; exact HasFDerivAt.sum fun x _ ↦ (hpd x).hasFDerivAt
  rw [Finset.sum_congr rfl (fun x _ ↦ ht x), ← hg.gradient, show (fun κ' ↦ ∑ x : X, pf x κ') =
    fun _ ↦ (1 : ℝ) from funext fun _ ↦ (P.disc φ).prob_sum_one _, gradient_fun_const]

/-- Step 4 (lines 1318--1334):
$\|\nabla_\kappa \log \pi^{\mathcal{X}}_\phi(x_t \mid s_t(\kappa))\| \le L_\pi L_s$. -/
theorem norm_trajLogScoreKappa_le [CompleteSpace K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) (φ : Φ) (κ : K)
    {s₀ : EuclideanSpace ℝ (Fin dS)} (hs₀ : s₀ ∈ M.stateSet) (ω : ℕ → X × Ξ) (t : ℕ) :
    ‖trajLogScoreKappa M P φ κ s₀ ω t‖ ≤ L_π * L_s := by
  rw [trajLogScoreKappa_apply]; exact bdGradLog reg φ κ hs₀ ω t (ω t).1

private lemma baselineZero [CompleteSpace K] [SecondCountableTopology K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) (φ : Φ) (κ : K) :
    ∫ z, (∑' t : ℕ, ctT M P γ (fun s _ ↦ valueFn M γ (reg.bestResponse κ) (P.cont κ) s) φ κ t z)
      ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ)) = 0 := by
  have := reg.isProb_rho; have := M.isProb_noiseLaw
  let πd := P.disc φ; let πc := P.cont κ; let V := valueFn M γ (reg.bestResponse κ) πc
  have hV_m : Measurable V := measurable_valueFn reg.hasBoundedCost reg.gamma_nonneg
    reg.gamma_lt_one (reg.bestResponse κ) πc
  have hV_bd : 0 ≤ B_c / (1 - γ) := div_nonneg reg.hasBoundedCost.nonneg
    (sub_nonneg.2 reg.gamma_lt_one.le)
  obtain ⟨hterm_int, hsum_int, _⟩ := intCtT reg φ κ hV_bd (fun _ ↦ hV_m)
    (fun s _ _ ↦ abs_valueFn_le reg.hasBoundedCost reg.gamma_nonneg reg.gamma_lt_one _ _ s)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsum_int]
  have hz_t t : ∫ z, ctT M P γ (fun s _ ↦ V s) φ κ t z ∂(hybridJointMeasure M ρ πd πc) = 0 := by
    have ht_int := hterm_int t; rw [hybridJointMeasure_def] at ht_int ⊢
    rw [Measure.integral_compProd ht_int]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_iff.2 reg.rho_supported] with s₀ hs₀; rw [← hybridTrajMeasure_def]
    obtain ⟨xD⟩ : Nonempty X := by
      by_contra h; have h0 := πd.prob_sum_one 0; simp [not_nonempty_iff.mp h] at h0
    obtain ⟨ξD⟩ : Nonempty Ξ := Measure.nonempty_of_neZero M.noiseLaw
    let ω_ (x₀ : Fin t → X) (ξ₀ : Fin t → Ξ) (k : ℕ) :=
      if hk : k < t then (x₀ ⟨k, hk⟩, ξ₀ ⟨k, hk⟩) else (xD, ξD)
    have hpf x₀ ξ₀ κ' :
        prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl = trajState M (P.cont κ') s₀ (ω_ x₀ ξ₀) t := by
      have h1 : (fun k : Fin t ↦ (ω_ x₀ ξ₀ k.1).1) = x₀ := funext fun k ↦ by simp [ω_, k.2]
      have h2 : (fun k : Fin t ↦ (ω_ x₀ ξ₀ k.1).2) = ξ₀ := funext fun k ↦ by simp [ω_, k.2]
      simpa only [h1, h2] using prefixState_eq_trajState M (P.cont κ') s₀ (ω_ x₀ ξ₀) t le_rfl
    let Ψ (x₀ : Fin t → X) (ξ₀ : Fin t → Ξ) (xL : X) : K :=
      (γ ^ t * V (prefixState M πc s₀ x₀ ξ₀ t le_rfl)) •
        gradient (fun κ' ↦ Real.log (πd.prob (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xL)) κ
    have hΨ_sm x₀ xL : StronglyMeasurable (fun ξ₀ : Fin t → Ξ ↦ Ψ x₀ ξ₀ xL) :=
      ((measurable_const.mul (hV_m.comp ((measurable_prefixState M πc x₀ t le_rfl).comp
        (measurable_const.prodMk measurable_id)))).stronglyMeasurable).smul
        (smGrad (fun κ' ↦ Real.measurable_log.comp ((πd.measurable_prob xL).comp
          ((measurable_prefixState M (P.cont κ') x₀ t le_rfl).comp (measurable_const.prodMk
          measurable_id)))) fun ξ₀ ↦ by
          have hst := trajState_mem_stateSet (reg.cont_feasible κ) hs₀ (ω_ x₀ ξ₀) t
          simpa only [Function.comp_def, ← hpf] using (daProb reg φ κ hs₀ (ω_ x₀ ξ₀) t xL).log
            (reg.prob_pos φ _ hst xL).ne')
    have hΨ_bd x₀ ξ₀ xL : ‖Ψ x₀ ξ₀ xL‖ ≤ (γ ^ t * (B_c / (1 - γ))) * (L_π * L_s) := by
      have hg := bdGradLog reg φ κ hs₀ (ω_ x₀ ξ₀) t xL; simp_rw [← hpf] at hg; dsimp only [Ψ]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg reg.gamma_nonneg t)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_valueFn_le reg.hasBoundedCost
        reg.gamma_nonneg reg.gamma_lt_one _ _ _) (pow_nonneg reg.gamma_nonneg t)) hg (norm_nonneg _)
        (mul_nonneg (pow_nonneg reg.gamma_nonneg t) hV_bd)
    rw [show (fun ω ↦ ctT M P γ (fun s _ ↦ V s) φ κ t (s₀, ω)) = fun ω ↦ Ψ (fun k : Fin t ↦
        (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) (ω t).1 from funext fun ω ↦ by
          dsimp only [Ψ, ctT, πc, πd]; rw [trajLogScoreKappa_apply M P φ κ s₀ ω t]
          simp_rw [prefixState_eq_trajState M (P.cont _) s₀ ω t le_rfl],
      integral_hybridTrajMeasure_cond_lastAction M πd πc s₀ t hΨ_sm hΨ_bd]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
    have hsum_ω : (∑ xL : X, πd.prob (trajState M πc s₀ ω t) xL • Ψ (fun k : Fin t ↦ (ω k.1).1)
        (fun k : Fin t ↦ (ω k.1).2) xL) = (γ ^ t * V (trajState M πc s₀ ω t)) • ∑ xL : X,
        πd.prob (trajState M πc s₀ ω t) xL • gradient (fun κ' ↦ Real.log (πd.prob (trajState M
        (P.cont κ') s₀ ω t) xL)) κ := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun xL _ ↦ ?_
      dsimp only [Ψ, πc]; simp_rw [prefixState_eq_trajState M (P.cont _) s₀ ω t le_rfl]
      exact smul_comm _ _ _
    dsimp only; change _ = (0 : K)
    rw [hsum_ω, sum_prob_smul_scoreKappa_eq_zero reg φ κ hs₀ ω t, smul_zero]
  exact (tsum_congr hz_t).trans tsum_zero

/-- Step 3b (lines 1241--1316): baseline subtraction gives
$\mathcal{C}(\phi, \kappa) = T_1 + T_2$. -/
theorem expectedCrossTerm_eq_add [CompleteSpace K] [SecondCountableTopology K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) (φ : Φ) (κ : K) :
    expectedCrossTerm M P γ ρ φ κ = crossTermT1 M P γ ρ (reg.bestResponse κ) φ κ +
      crossTermT2 M P γ ρ (reg.bestResponse κ) φ κ := by
  have := reg.isProb_rho; let br := reg.bestResponse κ; let hc := reg.hasBoundedCost
  let r0 := reg.gamma_nonneg; let r1 := reg.gamma_lt_one; let πd := P.disc φ; let πc := P.cont κ
  have hB_V : 0 ≤ B_c / (1 - γ) := div_nonneg hc.nonneg (sub_nonneg.2 r1.le)
  have hB2 : 0 ≤ 2 * (B_c / (1 - γ)) := by linarith
  have hQ_m : ∀ πX x, Measurable (fun s ↦ postDiscreteQ M γ πX πc s x) :=
    fun πX x ↦ mPdQ reg πX πc x
  have hV_m := measurable_valueFn hc r0 r1 br πc; let a₁ := postDiscreteAdv M γ br πc
  let a₂ s x := postDiscreteQ M γ πd πc s x - postDiscreteQ M γ br πc s x
  let a₃ s (_ : X) := valueFn M γ br πc s
  have hadv_bd s (_ : s ∈ M.stateSet) x : |a₁ s x| ≤ 2 * (B_c / (1 - γ)) := bdPdA reg _ _ s x
  have hqd_bd s (_ : s ∈ M.stateSet) x : |a₂ s x| ≤ 2 * (B_c / (1 - γ)) := by
    simp only [a₂, postDiscreteQ_apply]; linarith [abs_sub (actionValueFn M γ πd πc s (x, πc.act s
      x)) (actionValueFn M γ br πc s (x, πc.act s x)), abs_actionValueFn_le hc r0 r1 πd πc s (x,
      πc.act s x), abs_actionValueFn_le hc r0 r1 br πc s (x, πc.act s x)]
  obtain ⟨_, _, hT1⟩ := intCtT reg φ κ hB2 (a := a₁) (fun x ↦ by
    simp_rw [a₁, postDiscreteAdv_def]; exact (hQ_m _ x).sub hV_m) hadv_bd
  obtain ⟨_, _, hT2⟩ := intCtT reg φ κ hB2 (a := a₂) (fun x ↦ (hQ_m _ x).sub (hQ_m _ x)) hqd_bd
  obtain ⟨_, _, hV⟩ := intCtT reg φ κ (a := a₃) hB_V (fun _ ↦ hV_m)
    (fun s _ _ ↦ abs_valueFn_le hc r0 r1 _ _ s)
  have hsum_ae : ∀ᵐ z ∂(hybridJointMeasure M ρ πd πc), (∑' t : ℕ, ctT M P γ (fun s x ↦
      postDiscreteQ M γ πd πc s x) φ κ t z) = ((∑' t : ℕ, ctT M P γ a₁ φ κ t z) + (∑' t : ℕ, ctT M
      P γ a₂ φ κ t z)) + (∑' t : ℕ, ctT M P γ a₃ φ κ t z) := by
    filter_upwards [aeStateJ reg πd πc] with z hz₁
    have h1 := (sumCtT reg φ κ hB2 hadv_bd hz₁).1; have h2 := (sumCtT reg φ κ hB2 hqd_bd hz₁).1
    have h3 := (sumCtT reg φ κ (a := a₃) hB_V (fun s _ _ ↦ abs_valueFn_le hc r0 r1 _ _ s) hz₁).1
    have hpt t : ctT M P γ (fun s x ↦ postDiscreteQ M γ πd πc s x) φ κ t z =
        (ctT M P γ a₁ φ κ t z + ctT M P γ a₂ φ κ t z) + ctT M P γ a₃ φ κ t z := by
      simp only [ctT, a₁, a₂, a₃, ← add_smul]; congr 1; simp only [postDiscreteAdv_def]; ring
    rw [tsum_congr hpt, (h1.add h2).tsum_add h3, h1.tsum_add h2]
  rw [expectedCrossTerm_eq_postDiscreteQ]
  change ∫ z, ∑' t : ℕ, ctT M P γ (fun s x ↦ postDiscreteQ M γ πd πc s x) φ κ t z
    ∂(hybridJointMeasure M ρ πd πc) = _
  rw [integral_congr_ae hsum_ae]; have hadd := integral_add (hT1.add hT2) hV
  have hadd12 := integral_add hT1 hT2; simp only [Pi.add_apply] at hadd hadd12
  rw [hadd, hadd12, baselineZero reg φ κ, add_zero, crossTermT1_def, crossTermT2_def]; rfl

/-- Step 5 (lines 1335--1355): $\|T_1\| \le L_\pi L_s \varepsilon$. -/
theorem norm_crossTerm_T1_le [CompleteSpace K] [SecondCountableTopology K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) {φ : Φ} {κ : K} {ε : ℝ}
    (hBest : IsEpsBestResponse M γ ρ (P.disc φ) (reg.bestResponse κ) (P.cont κ) ε) :
    ‖crossTermT1 M P γ ρ (reg.bestResponse κ) φ κ‖ ≤ L_π * L_s * ε := by
  have := reg.isProb_rho; let μ := hybridJointMeasure M ρ (P.disc φ) (P.cont κ)
  let πc := P.cont κ; let adv := postDiscreteAdv M γ (reg.bestResponse κ) πc
  let r0 := reg.gamma_nonneg; let r1 := reg.gamma_lt_one; let B2 := 2 * (B_c / (1 - γ))
  have hadv_m := mPdA reg (reg.bestResponse κ) πc; have hadv_bd := bdPdA reg (reg.bestResponse κ) πc
  have hB2 : 0 ≤ B2 := mul_nonneg zero_le_two (div_nonneg reg.hasBoundedCost.nonneg
    (sub_nonneg.2 r1.le))
  have hT1 := (intCtT reg φ κ hB2 hadv_m (fun s _ x ↦ hadv_bd s x)).2.2
  have hg := (summable_geometric_of_lt_one r0 r1).mul_right B2
  have hadv_int := (sumGeom μ (f := fun t (z : St dS × (ℕ → X × Ξ)) ↦ γ ^ t * adv (trajState M πc
    z.1 z.2 t) (z.2 t).1) r0 r1 B2 (fun t ↦ (measurable_const.mul (mTraj M πc t
    hadv_m)).aestronglyMeasurable) fun t ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg r0 t)]
      exact mul_le_mul_of_nonneg_left (hadv_bd _ _) (pow_nonneg r0 t)).2.2
  have hpt : ∀ᵐ z ∂μ, ‖∑' t : ℕ, ctT M P γ adv φ κ t z‖ ≤ (L_π * L_s) * ∑' t : ℕ, γ ^ t * adv
      (trajState M πc z.1 z.2 t) (z.2 t).1 := by
    filter_upwards [aeStateJ reg (P.disc φ) πc] with z hz₁
    have hnn t : 0 ≤ γ ^ t * adv (trajState M πc z.1 z.2 t) (z.2 t).1 := mul_nonneg (pow_nonneg r0
      t) (postDiscreteAdv_bestResponse_nonneg reg κ (trajState_mem_stateSet (reg.cont_feasible κ)
      hz₁ z.2 t) (z.2 t).1)
    have hst := (sumCtT reg φ κ hB2 (fun s _ x ↦ hadv_bd s x) hz₁).2.1
    have hsa := Summable.of_nonneg_of_le hnn (fun t ↦ mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hadv_bd _ _)) (pow_nonneg r0 t)) hg
    refine (norm_tsum_le_tsum_norm hst).trans ((hst.tsum_le_tsum (fun t ↦ by
      dsimp only [ctT]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn t),
        trajLogScoreKappa_apply M P φ κ z.1 z.2 t]
      exact mul_le_mul_of_nonneg_left (bdGradLog reg φ κ hz₁ z.2 t _) (hnn t))
      (hsa.mul_right (L_π * L_s))).trans_eq (by rw [tsum_mul_right, mul_comm]))
  rw [crossTermT1_def]
  calc ‖∫ z, ∑' t : ℕ, ctT M P γ adv φ κ t z ∂μ‖
      ≤ ∫ z, ‖∑' t : ℕ, ctT M P γ adv φ κ t z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (L_π * L_s) * ∑' t : ℕ, γ ^ t * adv (trajState M πc z.1 z.2 t) (z.2 t).1 ∂μ :=
        integral_mono_ae hT1.norm (hadv_int.const_mul (L_π * L_s)) hpt
    _ = (L_π * L_s) * ∫ z, ∑' t : ℕ, γ ^ t * adv (trajState M πc z.1 z.2 t) (z.2 t).1 ∂μ :=
        integral_const_mul _ _
    _ ≤ (L_π * L_s) * ε := mul_le_mul_of_nonneg_left (expected_postDiscreteAdv_le_eps reg hBest).2
        (mul_nonneg reg.L_pi_nonneg reg.L_s_nonneg)

/-- Step 6 (`\label{eq:q-difference-bound}`, lines 1357--1383):
$0 \le \tilde{Q}_{\pi_\theta}(s, x) - \tilde{Q}_{\pi^*_\kappa}(s, x) \le \gamma C \varepsilon$. -/
theorem postDiscreteQ_sub_bestResponse_bounds (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s)
    {φ : Φ} {κ : K} {ε : ℝ}
    (hBest : IsEpsBestResponse M γ ρ (P.disc φ) (reg.bestResponse κ) (P.cont κ) ε)
    {s : EuclideanSpace ℝ (Fin dS)} (hs : s ∈ M.stateSet) (x : X) :
    0 ≤ postDiscreteQ M γ (P.disc φ) (P.cont κ) s x -
        postDiscreteQ M γ (reg.bestResponse κ) (P.cont κ) s x ∧
    postDiscreteQ M γ (P.disc φ) (P.cont κ) s x -
        postDiscreteQ M γ (reg.bestResponse κ) (P.cont κ) s x ≤ γ * C * ε := by
  have := M.isProb_noiseLaw; let hc := reg.hasBoundedCost; let r0 := reg.gamma_nonneg
  rw [postDiscreteQ_sub_eq hc r0 reg.gamma_lt_one (P.disc φ) (reg.bestResponse κ) (P.cont κ) s x]
  let nextS (ξ : Ξ) := M.step s (x, (P.cont κ).act s x) ξ
  have hmem ξ : nextS ξ ∈ M.stateSet :=
    M.step_mem_stateSet hs x ((ContPolicy.isFeasibleFor_iff.mp (reg.cont_feasible κ)) hs x) ξ
  refine ⟨mul_nonneg r0 (integral_nonneg fun ξ ↦ sub_nonneg.2
    (reg.statewise_bestResponse κ (P.disc φ) (nextS ξ) (hmem ξ))), ?_⟩
  have hnm : Measurable nextS :=
    (M.measurable_step x).comp ((measurable_const (a := (s, (P.cont κ).act s x))).prodMk
      measurable_id)
  let ρ' := M.noiseLaw.map nextS
  have hρ' : IsProbabilityMeasure ρ' := (Measure.isProbabilityMeasure_map_iff hnm.aemeasurable).2
    inferInstance
  have hVi πX : Integrable (fun ξ ↦ valueFn M γ πX (P.cont κ) (nextS ξ)) M.noiseLaw :=
    Integrable.of_bound ((measurable_valueFn hc r0 reg.gamma_lt_one πX (P.cont κ)).comp
      hnm).aestronglyMeasurable (B_c / (1 - γ)) (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact abs_valueFn_le hc r0 reg.gamma_lt_one _ _ _)
  have hVa πX : AEStronglyMeasurable (valueFn M γ πX (P.cont κ)) ρ' :=
    (measurable_valueFn hc r0 reg.gamma_lt_one πX (P.cont κ)).aestronglyMeasurable
  rw [integral_sub (hVi _) (hVi _), ← integral_map hnm.aemeasurable (hVa _), ← integral_map
    hnm.aemeasurable (hVa _), ← expectedValueFn_def, ← expectedValueFn_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left (reg.uniform_near_best_response φ κ ε
    (hBest.nonneg_of_bestResponse reg) hBest ρ' hρ' (by
      rw [Measure.map_apply hnm reg.measurableSet_stateSet.compl, show nextS ⁻¹' M.stateSetᶜ = ∅
        from by ext ξ; simp [hmem ξ], measure_empty])) r0

/-- Step 7a (lines 1384--1410): $\|T_2\| \le L_\pi L_s \frac{C \gamma}{1 - \gamma} \varepsilon$. -/
theorem norm_crossTerm_T2_le [CompleteSpace K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) {φ : Φ} {κ : K} {ε : ℝ}
    (hBest : IsEpsBestResponse M γ ρ (P.disc φ) (reg.bestResponse κ) (P.cont κ) ε) :
    ‖crossTermT2 M P γ ρ (reg.bestResponse κ) φ κ‖ ≤ L_π * L_s * (C * γ / (1 - γ)) * ε := by
  have := reg.isProb_rho; let qdiff s x := postDiscreteQ M γ (P.disc φ) (P.cont κ) s x -
    postDiscreteQ M γ (reg.bestResponse κ) (P.cont κ) s x
  have hqd s (hs : s ∈ M.stateSet) x : |qdiff s x| ≤ γ * C * ε := by
    obtain ⟨h0, _⟩ := postDiscreteQ_sub_bestResponse_bounds reg hBest hs x; rwa [abs_of_nonneg h0]
  have hae : ∀ᵐ z ∂(hybridJointMeasure M ρ (P.disc φ) (P.cont κ)), ‖∑' t : ℕ, ctT M P γ qdiff φ κ
      t z‖ ≤ L_π * L_s * (C * γ / (1 - γ)) * ε := by
    filter_upwards [aeStateJ reg (P.disc φ) (P.cont κ)] with z hz₁
    exact (sumCtT reg φ κ (mul_nonneg (mul_nonneg reg.gamma_nonneg reg.C_nonneg)
      (hBest.nonneg_of_bestResponse reg)) hqd hz₁).2.2.trans_eq (by ring)
  rw [crossTermT2_def]; exact (norm_integral_le_of_norm_le_const hae).trans (by simp)

/-- Theorem 2 (`\label{thm:cross-term-vanishes-for-near-opt}`, lines 585--599, 1412--1421):
$\|\mathcal{C}(\phi, \kappa)\| \le \varepsilon L_\pi L_s (1 + \frac{C\gamma}{1-\gamma})$. -/
theorem norm_expectedCrossTerm_le [CompleteSpace K] [SecondCountableTopology K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) {φ : Φ} {κ : K} {ε : ℝ}
    (hBest : IsEpsBestResponse M γ ρ (P.disc φ) (reg.bestResponse κ) (P.cont κ) ε) :
    ‖expectedCrossTerm M P γ ρ φ κ‖ ≤ ε * (L_π * L_s) * (1 + C * γ / (1 - γ)) := by
  rw [expectedCrossTerm_eq_add reg φ κ]; exact ((norm_add_le _ _).trans (add_le_add
    (norm_crossTerm_T1_le reg hBest) (norm_crossTerm_T2_le reg hBest))).trans_eq (by ring)

/-- Exact best-response corollary of Theorem 2: $\varepsilon = 0 \implies \mathcal{C} = 0$. -/
theorem expectedCrossTerm_eq_zero_of_bestResponse [CompleteSpace K] [SecondCountableTopology K]
    (reg : CrossTermRegularity M P γ ρ B_c C L_π L_s) {φ : Φ} {κ : K}
    (hBest : IsEpsBestResponse M γ ρ (P.disc φ) (reg.bestResponse κ) (P.cont κ) 0) :
    expectedCrossTerm M P γ ρ φ κ = 0 := by
  have hn := norm_expectedCrossTerm_le reg hBest; rw [zero_mul, zero_mul] at hn
  exact norm_le_zero_iff.mp hn
end MainProof

/-- Single-initial-state $\rho = \delta_{s_0}$ identity for `expectedCrossTerm`. -/
lemma expectedCrossTerm_dirac {Φ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [SecondCountableTopology K] {dS p : ℕ} {X Ξ : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ] {M : HybridMDP dS p X Ξ}
    {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ} {s₀ : EuclideanSpace ℝ (Fin dS)}
    {B_c C L_π L_s : ℝ} (reg : CrossTermRegularity M P γ (Measure.dirac s₀) B_c C L_π L_s)
    (φ : Φ) (κ : K) : expectedCrossTerm M P γ (Measure.dirac s₀) φ κ = ∫ ω, (∑' t : ℕ, (γ ^ t *
    actionValueFn M γ (P.disc φ) (P.cont κ) (trajState M (P.cont κ) s₀ ω t) (trajAction M
    (P.cont κ) s₀ ω t)) • trajLogScoreKappa M P φ κ s₀ ω t) ∂(hybridTrajMeasure M (P.disc φ)
    (P.cont κ) s₀) := by
  have hQ_m x : Measurable (fun s ↦ postDiscreteQ M γ (P.disc φ) (P.cont κ) s x) :=
    mPdQ reg _ _ x
  have hQ_bd s (_ : s ∈ M.stateSet) x :
      |postDiscreteQ M γ (P.disc φ) (P.cont κ) s x| ≤ B_c / (1 - γ) := by
    rw [postDiscreteQ_apply]
    exact abs_actionValueFn_le reg.hasBoundedCost reg.gamma_nonneg reg.gamma_lt_one _ _ _ _
  obtain ⟨_, _, hint⟩ := intCtT reg φ κ (div_nonneg reg.hasBoundedCost.nonneg
    (sub_nonneg.2 reg.gamma_lt_one.le)) hQ_m hQ_bd
  rw [hybridJointMeasure_def] at hint
  rw [expectedCrossTerm_eq_postDiscreteQ, hybridJointMeasure_def]
  change ∫ z, ∑' t : ℕ, ctT M P γ (postDiscreteQ M γ (P.disc φ) (P.cont κ)) φ κ t z
      ∂((Measure.dirac s₀) ⊗ₘ hybridTrajKernel M (P.disc φ) (P.cont κ)) = _
  rw [Measure.integral_compProd hint, integral_dirac]
  simp only [← hybridTrajMeasure_def, ctT, trajAction_apply, postDiscreteQ_apply]

/-! ### 4. Genuine Multi-Mode Non-Vacuity Witness -/
private abbrev wP0 : St 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
private def wE0 : St 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
private lemma wNe0 : (1 : Fin 2) ≠ 0 := by decide
private lemma wAbs0 (v : St 1) : |v 0| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma wE0_norm : ‖wE0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [wE0]
private lemma wG0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
private lemma wG1 : (1 / 2 : ℝ) < 1 := by norm_num

/-- Multi-mode (`X = Fin 2`, `dS = 1`, `p = 1`) hybrid MDP with mode- and continuous-action
dependent costs and smooth bounded trigonometric transitions. -/
def witnessMDP : HybridMDP 1 1 (Fin 2) ℝ where
  stateSet := Set.univ
  contActionSet _ := Set.univ
  cost _ xb _ := if xb.1 = 0 then (0 : ℝ) else 1 + (1 + (xb.2 0) ^ 2)⁻¹
  step s xb ξ := ((1 / 4 : ℝ) * Real.sin (s 0 + xb.2 0 + ξ)) • wE0
  noiseLaw := Measure.dirac 0
  isProb_noiseLaw := inferInstance
  measurable_cost x := by
    by_cases hx : x = 0 <;> simp only [hx, ↓reduceIte, measurable_const]
    have hc := wP0.continuous.comp (continuous_snd.comp
      (continuous_fst : Continuous fun p : (St 1 × St 1) × ℝ ↦ p.1))
    exact (continuous_const.add ((continuous_const.add (hc.pow 2)).inv₀ fun _ ↦ by
      dsimp; positivity)).measurable
  measurable_step _ :=
    (continuous_const.mul (Real.continuous_sin.comp (((wP0.continuous.comp (continuous_fst.comp
      continuous_fst)).add (wP0.continuous.comp (continuous_snd.comp continuous_fst))).add
      continuous_snd))).smul continuous_const |>.measurable
  step_mem_stateSet _ _ _ _ _ _ := Set.mem_univ _

private abbrev wM := witnessMDP
private lemma wM_cost (s xb ξ) :
    wM.cost s xb ξ = if xb.1 = 0 then (0 : ℝ) else 1 + (1 + (xb.2 0) ^ 2)⁻¹ := by rfl
private lemma wM_step (s xb ξ) :
    wM.step s xb ξ = ((1 / 4 : ℝ) * Real.sin (s 0 + xb.2 0 + ξ)) • wE0 := by rfl
private lemma wM_bd : wM.HasBoundedCost 2 := by
  refine HybridMDP.hasBoundedCost_iff.2 ⟨by norm_num, fun s xb ξ ↦ ?_⟩
  rw [wM_cost]; by_cases h : xb.1 = 0 <;> simp only [h, ↓reduceIte, abs_zero, zero_le_two]
  have h1 : (1 + (xb.2 0) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg (xb.2 0)])
  rw [abs_of_nonneg (by positivity)]; linarith

private def wProb (φ : Fin 2 → ℝ) (s : St 1) : ℝ :=
  (1 / 2 + (1 / 4 : ℝ) * Real.sin (s 0)) * (1 + (φ 0) ^ 2)⁻¹
private lemma wProb_bd (φ s) : 1 / 4 * (1 + (φ 0) ^ 2)⁻¹ ≤ wProb φ s ∧ wProb φ s ≤ 3 / 4 * (1 +
    (φ 0) ^ 2)⁻¹ ∧ wProb φ s ≤ 3 / 4 := by
  have := Real.neg_one_le_sin (s 0); have := Real.sin_le_one (s 0)
  have hq : 0 < (1 + (φ 0) ^ 2)⁻¹ := by positivity
  have hu := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 + 1 / 4 * Real.sin (s 0) ≤ 3 / 4) hq.le
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) hq.le, hu, hu.trans (mul_le_of_le_one_right
    (by norm_num) (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (φ 0)])))⟩

/-- Non-degenerate parameterized hybrid policy on `witnessMDP` with state-dependent discrete
probabilities and $\kappa$-dependent continuous controls. -/
def witnessPolicy : ParamHybridPolicy (Fin 2 → ℝ) (EuclideanSpace ℝ (Fin 1)) 1 1 (Fin 2) where
  disc φ :=
    { prob := fun s x ↦ if x = 0 then 1 - wProb φ s else wProb φ s
      prob_nonneg := fun s x ↦ by
        obtain ⟨hlo, _, h34⟩ := wProb_bd φ s
        split_ifs <;> linarith [show 0 ≤ (1 + (φ 0) ^ 2)⁻¹ by positivity]
      prob_sum_one := fun s ↦ by rw [Fin.sum_univ_two]; simp
      measurable_prob := fun x ↦ by
        have hc : Continuous (wProb φ) := (continuous_const.add (continuous_const.mul
          (Real.continuous_sin.comp wP0.continuous))).mul continuous_const
        by_cases hx : x = 0 <;> simp only [hx, ↓reduceIte]
        exacts [(continuous_const.sub hc).measurable, hc.measurable] }
  cont κ :=
    { act := fun s x ↦ (κ 0 + (1 / 2) * s 0 + (if x = 0 then (0 : ℝ) else 1)) • wE0
      measurable_act := fun x ↦ ((continuous_const.add (continuous_const.mul
        wP0.continuous)).add continuous_const).smul continuous_const |>.measurable }

private abbrev wP := witnessPolicy
private lemma wCont_act (κ s x) : (wP.cont κ).act s x =
    (κ 0 + (1 / 2) * s 0 + (if x = 0 then (0 : ℝ) else 1)) • wE0 := by rfl
private def wBestResp : DiscretePolicy 1 (Fin 2) where
  prob _ x := if x = 0 then 1 else 0; prob_nonneg _ x := by split_ifs <;> norm_num
  prob_sum_one _ := by rw [Fin.sum_univ_two]; simp
  measurable_prob _ := measurable_const
private lemma wV_nn (πX : DiscretePolicy 1 (Fin 2)) (κ s) :
    0 ≤ valueFn wM (1 / 2) πX (wP.cont κ) s := by
  rw [valueFn_def]; exact integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg
    (by norm_num) _) (by rw [trajStepCost_apply, wM_cost]; split_ifs <;> positivity)

private lemma wStage_le (πX : DiscretePolicy 1 (Fin 2)) (κ s₀ t) {B : ℝ}
    (hB : ∀ s, 2 * πX.prob s 1 ≤ B) : stageExpectedCost wM πX (wP.cont κ) s₀ t ≤ B := by
  let c : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 2
  let πc := wP.cont κ; let μ := hybridTrajMeasure wM πX πc s₀
  have hcond := integral_hybridTrajMeasure_cond_lastAction wM πX πc s₀ t (Ψ := fun _ _ x ↦ c x)
    (B := 2) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ x ↦ by by_cases hx : x = 0 <;> simp [c, hx])
  have hint : Integrable (fun ω ↦ c (ω t).1) μ := Integrable.of_bound ((measurable_of_countable
    c).comp (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable 2
    (Eventually.of_forall fun ω ↦ by by_cases h : (ω t).1 = 0 <;> simp [c, h])
  have hsc : Integrable (fun ω ↦ trajStepCost wM πc s₀ ω t) μ := Integrable.of_bound
    ((measurable_trajStepCost wM πc t).comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_trajStepCost_le wM_bd _ _ _ _)
  have hle : stageExpectedCost wM πX πc s₀ t ≤ ∫ ω, c (ω t).1 ∂μ := by
    rw [stageExpectedCost_def]; refine integral_mono hsc hint fun ω ↦ ?_
    rw [trajStepCost_apply, wM_cost]
    by_cases h : (ω t).1 = 0 <;> simp only [c, h, ↓reduceIte, le_rfl]
    linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((πc.act (trajState wM πc s₀ ω t)
      (ω t).1) 0)] : 1 ≤ 1 + ((πc.act (trajState wM πc s₀ ω t) (ω t).1) 0) ^ 2)]
  refine hle.trans (hcond.symm ▸ (integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ by
    rw [Fin.sum_univ_two]; exact add_nonneg (mul_nonneg (πX.prob_nonneg _ _) (by simp [c]))
      (mul_nonneg (πX.prob_nonneg _ _) (by simp [c]))) (integrable_const B)
    (Eventually.of_forall fun ω ↦ by
      rw [Fin.sum_univ_two]; simp only [c, Fin.isValue, ↓reduceIte, wNe0, smul_eq_mul]
      linarith [hB (trajState wM πc s₀ ω t)])).trans (by simp))

private lemma wBest_v (κ s₀) : valueFn wM (1 / 2) wBestResp (wP.cont κ) s₀ = 0 := by
  rw [valueFn_eq_tsum_stageExpectedCost wM_bd wG0 wG1]
  have hst t : stageExpectedCost wM wBestResp (wP.cont κ) s₀ t = 0 :=
    le_antisymm (wStage_le _ κ s₀ t fun _ ↦ by simp [wBestResp]) (by
      rw [stageExpectedCost_def]; exact integral_nonneg fun _ ↦ by
        rw [trajStepCost_apply, wM_cost]; split_ifs <;> positivity)
  simp_rw [hst, mul_zero, tsum_zero]

private lemma wV_le (φ κ s) : valueFn wM (1 / 2) (wP.disc φ) (wP.cont κ) s ≤
    8 * (wP.disc φ).prob 0 1 := by
  let πd := wP.disc φ
  have hp1 s' : πd.prob s' 1 ≤ 2 * πd.prob 0 1 := by
    have hq : 0 ≤ (1 + (φ 0) ^ 2)⁻¹ := by positivity
    simp only [πd, wP, witnessPolicy, wNe0, ↓reduceIte]
    rw [show wProb φ 0 = 1 / 2 * (1 + (φ 0) ^ 2)⁻¹ by simp [wProb]]; linarith [(wProb_bd φ s').2.1]
  have hg := (summable_geometric_of_lt_one wG0 wG1).mul_right (4 * πd.prob 0 1)
  have hs : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * stageExpectedCost wM πd (wP.cont κ) s t) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one wG0 wG1).mul_right 2) fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg wG0 t)]
      exact mul_le_mul_of_nonneg_left (abs_stageExpectedCost_le wM_bd _ _ s t) (pow_nonneg wG0 t)
  rw [valueFn_eq_tsum_stageExpectedCost wM_bd wG0 wG1]
  refine (hs.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (wStage_le _ κ s t fun s' ↦ by
    linarith [hp1 s']) (pow_nonneg wG0 t)) hg).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one wG0 wG1]; ring

private lemma wLogProb_deriv (φ s x) : DifferentiableAt ℝ (fun s' ↦ (wP.disc φ).prob s' x) s ∧
    ‖fderiv ℝ (fun s' ↦ Real.log ((wP.disc φ).prob s' x)) s‖ ≤ 1 := by
  let q := (1 + (φ 0) ^ 2)⁻¹; let L := (((1 / 4 : ℝ) * Real.cos (s 0)) * q) • wP0
  have hp : HasFDerivAt (wProb φ) L s := (((hasFDerivAt_const (1 / 2 : ℝ) s).fun_add
    (((Real.hasDerivAt_sin (s 0)).comp_hasFDerivAt s wP0.hasFDerivAt).const_mul
      (1 / 4 : ℝ))).mul_const q).congr_fderiv (by ext1 v; simp [L]; ring)
  have hL : ‖L‖ ≤ 1 / 4 * q := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    have hc : |((1 / 4 : ℝ) * Real.cos (s 0)) * q| ≤ 1 / 4 * q := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity : 0 ≤ q)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one
        _)) (by positivity)
    simpa [L, Real.norm_eq_abs, abs_mul] using mul_le_mul hc (wAbs0 v) (abs_nonneg _) (by
      positivity)
  obtain ⟨hlo, _, h34⟩ := wProb_bd φ s; have hpos1 : 0 < wProb φ s := lt_of_lt_of_le (by
    positivity) hlo
  have hpos0 : 0 < 1 - wProb φ s := by linarith
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg (φ 0)])
  by_cases hx : x = 0
  · refine ⟨by simp only [wP, witnessPolicy, hx, ↓reduceIte]; exact hp.differentiableAt.const_sub 1,
        ?_⟩
    have hneg : HasFDerivAt (fun s' ↦ Real.log ((wP.disc φ).prob s' x)) ((1 - wProb φ s)⁻¹ •
        (-L)) s := by simpa only [wP, witnessPolicy, hx, ↓reduceIte] using (((hasFDerivAt_const 1
      s).fun_sub hp).congr_fderiv (by simp)).log hpos0.ne'
    rw [hneg.fderiv, norm_smul, Real.norm_eq_abs, norm_neg, abs_of_pos (inv_pos.mpr hpos0)]
    exact (mul_le_mul_of_nonneg_left hL (inv_pos.mpr hpos0).le).trans (by
      rw [inv_mul_le_iff₀ hpos0]; nlinarith)
  · refine ⟨by simp only [wP, witnessPolicy, hx, ↓reduceIte]; exact hp.differentiableAt, ?_⟩
    have hlog := hp.log hpos1.ne'; simp only [wP, witnessPolicy, hx, ↓reduceIte, hlog.fderiv,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos1)]
    rw [inv_mul_le_iff₀ hpos1]; linarith [hL, hlo]

private lemma wTrajState_deriv (κ s₀ : St 1) (ω : ℕ → Fin 2 × ℝ) : ∀ t : ℕ, DifferentiableAt ℝ
    (fun κ' ↦ trajState wM (wP.cont κ') s₀ ω t) κ ∧ ‖fderiv ℝ (fun κ' ↦ trajState wM (wP.cont κ')
    s₀ ω t) κ‖ ≤ 1
  | 0 => by simp [trajState_zero, differentiableAt_const]
  | t + 1 => by
    obtain ⟨ihd, ihn⟩ := wTrajState_deriv κ s₀ ω t
    let hc (κ' : St 1) := (trajState wM (wP.cont κ') s₀ ω t) 0
    let L_c := wP0.comp (fderiv ℝ (fun κ' ↦ trajState wM (wP.cont κ') s₀ ω t) κ)
    have hcd : HasFDerivAt hc L_c κ := wP0.hasFDerivAt.comp κ ihd.hasFDerivAt
    let cₓ : ℝ := (if (ω t).1 = 0 then 0 else 1) + (ω t).2
    let u (κ' : St 1) : ℝ := (3 / 2 : ℝ) * hc κ' + wP0 κ' + cₓ; let L_u := (3 / 2 : ℝ) • L_c + wP0
    have hu : HasFDerivAt u L_u κ := (((hcd.const_mul (3 / 2 : ℝ)).fun_add
      wP0.hasFDerivAt).fun_add (hasFDerivAt_const cₓ κ)).congr_fderiv (by simp [L_u])
    have hnext : HasFDerivAt (fun κ' ↦ trajState wM (wP.cont κ') s₀ ω (t + 1))
        ((((1 / 4 : ℝ) * Real.cos (u κ)) • L_u).smulRight wE0) κ := by
      convert (((Real.hasDerivAt_sin (u κ)).comp_hasFDerivAt κ hu).const_mul (1 / 4 : ℝ)).smul_const
        wE0 using 1
      · ext1 κ'; dsimp only [Function.comp_def]; rw [trajState_succ, wM_step, wCont_act]
        have hw : wE0 0 = 1 := by simp [wE0]
        rw [PiLp.smul_apply, smul_eq_mul, hw, mul_one]; congr 3; dsimp only [hc, u, cₓ]
        rw [show wP0 κ' = κ' 0 by rfl]; ring
      · ext1 v; simp [mul_smul]
    refine ⟨hnext.differentiableAt, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_⟩
    rw [hnext.fderiv]; have hcv : |L_c v| ≤ ‖v‖ := (wAbs0 _).trans ((ContinuousLinearMap.le_opNorm _
      v).trans ((mul_le_mul_of_nonneg_right ihn (norm_nonneg v)).trans_eq (one_mul _)))
    have huv : |L_u v| ≤ 5 / 2 * ‖v‖ := by
      have h1 := abs_add_le ((3 / 2 : ℝ) * L_c v) (v 0)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1
      rw [show L_u v = (3 / 2 : ℝ) * L_c v + v 0 by simp [L_u, show wP0 v = v 0 by rfl]]
      linarith [wAbs0 v]
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, wE0_norm, mul_one, smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    nlinarith [Real.abs_cos_le_one (u κ), abs_nonneg (L_u v), norm_nonneg v]

/-- Certified `CrossTermRegularity` instance on `witnessMDP` and `witnessPolicy` with
$\gamma = 1/2$, $B_c = 2$, $C = 8$, $L_\pi = 1$, $L_s = 1$, and $\rho = \delta_0$. -/
def witnessReg :
    CrossTermRegularity witnessMDP witnessPolicy (1 / 2) (Measure.dirac 0) 2 8 1 1 where
  measurableSet_stateSet := MeasurableSet.univ
  isProb_rho := inferInstance
  rho_supported := by simp [witnessMDP]
  hasBoundedCost := wM_bd
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  cont_feasible _ := ContPolicy.isFeasibleFor_iff.2 fun _ _ _ ↦ Set.mem_univ _
  C_nonneg := by norm_num
  L_pi_nonneg := by norm_num
  L_s_nonneg := by norm_num
  bestResponse _ := wBestResp
  statewise_bestResponse κ πX s _ := by rw [wBest_v]; exact wV_nn πX κ s
  uniform_near_best_response φ κ ε _ hBest ρ' _ _ := by
    let πd := wP.disc φ; let πc := wP.cont κ
    have h0 : πd.prob 0 1 ≤ ε := by
      have hQ0 : 0 ≤ postDiscreteQ wM (1 / 2) πd πc 0 0 := by
        rw [postDiscreteQ_apply, actionValueFn_def]; refine integral_nonneg fun _ ↦ add_nonneg
          (by rw [wM_cost]; split_ifs <;> positivity) (mul_nonneg (by norm_num) (wV_nn _ κ _))
      have hQ1 : 1 ≤ postDiscreteQ wM (1 / 2) πd πc 0 1 := by
        have hn : wM.noiseLaw = Measure.dirac 0 := by rfl
        rw [postDiscreteQ_apply, actionValueFn_def, hn, integral_dirac, wM_cost]
        simp only [wNe0, ↓reduceIte]; have h1 : 0 ≤ (1 + ((πc.act 0 1) 0) ^ 2)⁻¹ := by positivity
        linarith [wV_nn πd κ (wM.step 0 (1, πc.act 0 1) 0)]
      have hV0 : πd.prob 0 1 ≤ valueFn wM (1 / 2) πd πc 0 := by
        rw [valueFn_eq_sum_postDiscreteQ wM_bd wG0 wG1, Fin.sum_univ_two]
        linarith [mul_nonneg (πd.prob_nonneg 0 0) hQ0, mul_le_mul_of_nonneg_left hQ1 (πd.prob_nonneg
          0 1)]
      have h2 := wBest_v κ 0
      simp only [isEpsBestResponse_iff, expectedValueFn_def, integral_dirac, h2, sub_zero] at hBest
      exact hV0.trans hBest
    have hVi := integrable_valueFn wM_bd wG0 wG1 πd πc ρ'
    have hbr : expectedValueFn wM (1 / 2) ρ' wBestResp πc = 0 := by
      rw [expectedValueFn_def]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ wBest_v _ _)
    rw [hbr, sub_zero, expectedValueFn_def]
    exact (integral_mono hVi (integrable_const (8 * ε)) fun s ↦ (wV_le φ κ s).trans (by
      linarith)).trans (by simp)
  prob_pos φ s _ x := by
    obtain ⟨hlo, _, _⟩ := wProb_bd φ s; have h0 : 0 < 1 - wProb φ s := by linarith [(wProb_bd φ
      s).2.2]
    have h1 : 0 < wProb φ s := lt_of_lt_of_le (by positivity) hlo; simp only [witnessPolicy]
    split_ifs <;> assumption
  differentiableAt_prob φ s _ x := (wLogProb_deriv φ s x).1
  norm_fderiv_log_prob_le φ s _ x := (wLogProb_deriv φ s x).2
  differentiableAt_trajState κ s₀ _ ω t _ := (wTrajState_deriv κ s₀ ω t).1
  norm_fderiv_trajState_le κ s₀ _ ω t _ := (wTrajState_deriv κ s₀ ω t).2

/-- Concrete non-vacuity witness confirming `CrossTermRegularity` and `IsEpsBestResponse` hold
simultaneously on a genuine multi-mode hybrid MDP with $\gamma = 1/2 > 0$, $L_\pi = 1 > 0$,
$L_s = 1 > 0$, $C = 8$, and distinct mode-dependent continuous-action costs. -/
theorem crossTerm_nonvacuity_witness :
    ∃ (φ₀ : Fin 2 → ℝ) (κ₀ : EuclideanSpace ℝ (Fin 1)) (ε : ℝ), 0 < ε ∧ IsEpsBestResponse
      witnessMDP (1 / 2) (Measure.dirac 0) (witnessPolicy.disc φ₀) (witnessReg.bestResponse κ₀)
      (witnessPolicy.cont κ₀) ε ∧ ‖expectedCrossTerm witnessMDP witnessPolicy (1 / 2)
      (Measure.dirac 0) φ₀ κ₀‖ ≤ ε * (1 * 1) * (1 + 8 * (1 / 2) / (1 - 1 / 2)) := by
  let φ₀ : Fin 2 → ℝ := fun _ ↦ 4
  have hBest : IsEpsBestResponse witnessMDP (1 / 2) (Measure.dirac 0) (witnessPolicy.disc φ₀)
      (witnessReg.bestResponse wE0) (witnessPolicy.cont wE0) (1 / 2) := by
    rw [isEpsBestResponse_iff, expectedValueFn_def, expectedValueFn_def, integral_dirac,
      integral_dirac]; have hV := wV_le φ₀ wE0 0; have hbr : witnessReg.bestResponse wE0 = wBestResp
      := rfl; rw [hbr, wBest_v, sub_zero]
    have hp : (witnessPolicy.disc φ₀).prob 0 1 = 1 / 34 := by
      simp only [witnessPolicy, wNe0, ↓reduceIte, wProb, φ₀]; norm_num
    linarith
  exact ⟨φ₀, wE0, 1 / 2, by norm_num, hBest, norm_expectedCrossTerm_le witnessReg hBest⟩
end Papers.arxiv_2605_14297
