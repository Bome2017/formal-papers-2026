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

public import Papers.arxiv_2605_14297.StochasticPolicyGradient

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stagewise Differentiation and Markov Tower Swap for Stochastic Policies (Appendix B.4)

Provides stagewise Fréchet differentiation of expected cost (`hasFDerivAt_sfStageExpectedCost`),
uniform stagewise gradient bounds (`sfStageGrad_bounds`), and the infinite-horizon
Fubini/Markov-tower interchange (`integral_tsum_tower_sf_eq`) used in the score-function policy
gradient theorem (`\label{eq:sf-gradient}`) of Alvo, Russo, and Kanoria (`arXiv:2605.14297v1`).

## Main declarations

- `Papers.«arxiv-2605.14297».sfStageGradPhi`,
  `Papers.«arxiv-2605.14297».sfStageGradKappa`,
  `Papers.«arxiv-2605.14297».sfStageGrad_bounds`: stagewise policy gradient components and bounds.
- `Papers.«arxiv-2605.14297».hasFDerivAt_sfStageExpectedCost`: stagewise differentiability of
  $\mathbb{E}_\theta[c(s_t, a_t, \xi_t)]$.
- `Papers.«arxiv-2605.14297».integral_tsum_tower_sf_eq`: infinite-horizon summation-tower identity.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
Appendix B.4 (`\label{appendix:sf-estimator}`, `\label{eq:sf-gradient}`, lines 1424--1456).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

/-! ### 1. Trajectory Action-Value Helpers and Stagewise Score-Function Gradients -/

section MinHelpers
variable {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]

private lemma abs_tsum_sfStepCost_le {B_c γ : ℝ}
    {M : HybridMDP dS p X Ξ} (hCost : M.HasBoundedCost B_c) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) (v : ℕ) :
    Summable (fun k : ℕ ↦ γ ^ k * sfStepCost M s₀ ω (v + k)) ∧
    |∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k)| ≤ B_c / (1 - γ) := by
  have hb : ∀ k : ℕ, ‖γ ^ k * sfStepCost M s₀ ω (v + k)‖ ≤ γ ^ k * B_c := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 k), sfStepCost_apply]
    exact mul_le_mul_of_nonneg_left (hCost.abs_cost_le _ _ _) (pow_nonneg hγ0 k)
  have hg := (summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c
  have hnm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hg
  refine ⟨Summable.of_norm_bounded hg hb, ?_⟩
  exact (Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm hnm).trans
    ((hnm.tsum_le_tsum hb hg).trans_eq (by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv, mul_comm])))

private def sfPfxCost (M : HybridMDP dS p X Ξ) (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ) : ℝ :=
  M.cost (sfPrefixState M s₀ q t (Nat.le_succ t)) (q (Fin.last t)).1 (q (Fin.last t)).2

private lemma measurable_sfPfxCost [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (M : HybridMDP dS p X Ξ) (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    Measurable (sfPfxCost M s₀ (t := t)) :=
  have hst := (measurable_sfPrefixState M t (Nat.le_succ t)).comp
    ((measurable_const (a := s₀)).prodMk measurable_id)
  have hql := measurable_pi_apply
    (X := fun _ : Fin (t + 1) ↦ (X × EuclideanSpace ℝ (Fin p)) × Ξ) (Fin.last t)
  measurable_sfCase (measurable_fst.comp (measurable_fst.comp hql)) fun x ↦
    (M.measurable_cost x).comp ((hst.prodMk (measurable_snd.comp (measurable_fst.comp hql))).prodMk
      (measurable_snd.comp hql))
end MinHelpers

section StageHelpers
variable {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [MeasurableSpace Ξ] {M : HybridMDP dS p X Ξ} {P : ParamStochasticHybridPolicy Φ K dS p X}
  {γ : ℝ} {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K} {φ₀ : Φ} {κ₀ : K}
  {B_c B_phi B_kappa : ℝ}

omit [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [CompleteSpace K] [Fintype X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [MeasurableSpace Ξ] in
lemma integrable_tsum_geom_bound_spg {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → α → E}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (B : ℝ) (hsm : ∀ t : ℕ, AEStronglyMeasurable (f t) μ)
    (hbd : ∀ t : ℕ, ∀ᵐ a ∂μ, ‖f t a‖ ≤ γ ^ t * B) :
    Integrable (fun a ↦ ∑' t : ℕ, f t a) μ := by
  have hg := (summable_geometric_of_lt_one hγ0 hγ1).mul_right B
  have hsum : ∀ᵐ a ∂μ, ∀ t : ℕ, ‖f t a‖ ≤ γ ^ t * B := ae_all_iff.2 hbd
  refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N a ↦ ∑ t ∈ Finset.range N, f t a)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦ hsm t) (by
      filter_upwards [hsum] with a ha
      exact (Summable.of_norm_bounded hg ha).hasSum.tendsto_sum_nat))
    (B / (1 - γ)) ?_
  filter_upwards [hsum] with a ha
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha hg
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ha hg).trans_eq (by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv, mul_comm]))

lemma measurable_sfTraj_actionValueFn
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) (t : ℕ) :
    Measurable (fun ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀) (sfTrajState M s₀ ω t) (ω t).1) := by
  have hst : Measurable (fun ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      sfTrajState M s₀ ω t) :=
    (measurable_sfTrajState M t).comp ((measurable_const (a := s₀)).prodMk measurable_id)
  have hact : Measurable (fun ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦ (ω t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  let Kst : Kernel (EuclideanSpace ℝ (Fin dS) × (X × EuclideanSpace ℝ (Fin p))) Ξ :=
    Kernel.const _ M.noiseLaw
  have hf_m : Measurable (fun pr : (EuclideanSpace ℝ (Fin dS) ×
      (X × EuclideanSpace ℝ (Fin p))) × Ξ ↦
      M.cost pr.1.1 pr.1.2 pr.2 + γ * sfValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (M.step pr.1.1 pr.1.2 pr.2)) := by
    have hc := measurable_sfCase (measurable_fst.comp (measurable_snd.comp measurable_fst))
      fun x ↦ (M.measurable_cost x).comp (((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
    have hs := measurable_sfCase (measurable_fst.comp (measurable_snd.comp measurable_fst))
      fun x ↦ (M.measurable_step x).comp (((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
    exact hc.add (measurable_const.mul ((measurable_sfValueFn M hReg.hasBoundedCost
      hReg.gamma_nonneg hReg.gamma_lt_one (P.disc φ₀) (P.cont κ₀)).comp hs))
  have hQ_m : Measurable (fun q : EuclideanSpace ℝ (Fin dS) × (X × EuclideanSpace ℝ (Fin p)) ↦
      sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀) q.1 q.2) := by
    simp_rw [sfActionValueFn_def]
    exact (hf_m.stronglyMeasurable.integral_kernel_prod_right' (κ := Kst)).measurable
  exact hQ_m.comp (hst.prodMk hact)

lemma abs_sfActionValueFn_le_spg
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa)
    (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p)) :
    |sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀) s a| ≤ B_c / (1 - γ) := by
  rw [sfActionValueFn_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B_c + γ * (B_c / (1 - γ)))
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (hReg.hasBoundedCost.abs_cost_le _ _ _) ?_)
      rw [abs_mul, abs_of_nonneg hReg.gamma_nonneg]
      exact mul_le_mul_of_nonneg_left
        (abs_sfValueFn_le M hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one
          (P.disc φ₀) (P.cont κ₀) _) hReg.gamma_nonneg)).trans ?_
  have h1g : 1 - γ ≠ 0 := sub_ne_zero.2 hReg.gamma_lt_one.ne'
  simp only [probReal_univ, mul_one]
  exact le_of_eq (by field_simp [h1g]; ring)

private def sfPfxDens (P : ParamStochasticHybridPolicy Φ K dS p X) (M : HybridMDP dS p X Ξ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ) (z : WithLp 2 (Φ × K)) : ℝ :=
  sfPrefixDensity M (P.disc (WithLp.ofLp z).1) (P.cont (WithLp.ofLp z).2) s₀ q

/-- Stagewise discrete-parameter score-function gradient for period `t`. -/
def sfStageGradPhi (M : HybridMDP dS p X Ξ) (P : ParamStochasticHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) (φ : Φ) (κ : K) : Φ :=
  ∫ ω, (sfStepCost M s₀ ω t) • (∑ u : Fin (t + 1),
    sfLogScorePhi P φ (sfTrajState M s₀ ω u.1) (ω u.1).1)
    ∂(sfTrajMeasure M (P.disc φ) (P.cont κ) s₀)

omit [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] in
lemma sfStageGradPhi_def (M : HybridMDP dS p X Ξ) (P : ParamStochasticHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) (φ : Φ) (κ : K) :
    sfStageGradPhi M P s₀ t φ κ =
      ∫ ω, (sfStepCost M s₀ ω t) • (∑ u : Fin (t + 1),
        sfLogScorePhi P φ (sfTrajState M s₀ ω u.1) (ω u.1).1)
        ∂(sfTrajMeasure M (P.disc φ) (P.cont κ) s₀) := by rfl

/-- Stagewise continuous-parameter score-function gradient for period `t`. -/
def sfStageGradKappa (M : HybridMDP dS p X Ξ) (P : ParamStochasticHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) (φ : Φ) (κ : K) : K :=
  ∫ ω, (sfStepCost M s₀ ω t) • (∑ u : Fin (t + 1),
    sfLogScoreKappa P κ (sfTrajState M s₀ ω u.1) (ω u.1).1)
    ∂(sfTrajMeasure M (P.disc φ) (P.cont κ) s₀)

omit [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ] in
lemma sfStageGradKappa_def (M : HybridMDP dS p X Ξ) (P : ParamStochasticHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) (φ : Φ) (κ : K) :
    sfStageGradKappa M P s₀ t φ κ =
      ∫ ω, (sfStepCost M s₀ ω t) • (∑ u : Fin (t + 1),
        sfLogScoreKappa P κ (sfTrajState M s₀ ω u.1) (ω u.1).1)
        ∂(sfTrajMeasure M (P.disc φ) (P.cont κ) s₀) := by rfl

private def sfPfxSliceVec (P : ParamStochasticHybridPolicy Φ K dS p X) (M : HybridMDP dS p X Ξ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ) (z : WithLp 2 (Φ × K)) :
    WithLp 2 (Φ × K) :=
  let φ := (WithLp.ofLp z).1; let κ := (WithLp.ofLp z).2
  let wc := sfPfxDens P M s₀ q z * sfPfxCost M s₀ q
  WithLp.toLp 2
    (wc • ∑ u : Fin (t + 1),
      sfLogScorePhi P φ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1,
     wc • ∑ u : Fin (t + 1),
      sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1)

private lemma norm_sum_fin_succ_sf {E : Type*} [SeminormedAddCommGroup E] {t : ℕ}
    (f : Fin (t + 1) → E) {B : ℝ} (hf : ∀ u, ‖f u‖ ≤ B) : ‖∑ u, f u‖ ≤ ((t : ℝ) + 1) * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ ↦ hf u).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]))

/-- Uniform norm bounds on `sfStageGradPhi` and `sfStageGradKappa` over `U_Φ × U_K`. -/
lemma sfStageGrad_bounds
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa)
    {φ : Φ} (hφ : φ ∈ U_Φ) {κ : K} (hκ : κ ∈ U_K) (t : ℕ) :
    ‖sfStageGradPhi M P s₀ t φ κ‖ ≤ ((t : ℝ) + 1) * B_c * B_phi ∧
    ‖sfStageGradKappa M P s₀ t φ κ‖ ≤ ((t : ℝ) + 1) * B_c * B_kappa := by
  let μ := sfTrajMeasure M (P.disc φ) (P.cont κ) s₀
  let ν := Measure.pi (fun _ : Fin (t + 1) ↦ sfBaseStep p M)
  have hae_q : ∀ᵐ q ∂ν, ∀ u : Fin (t + 1),
      ‖sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1‖ ≤ B_kappa :=
    (hReg.ae_regular_cont t).mono fun q hq u ↦ by
      rw [sfLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv]
      exact (hq u κ hκ).2.2
  have hae_ω : ∀ᵐ ω ∂μ, ∀ u : Fin (t + 1),
      ‖sfLogScoreKappa P κ (sfTrajState M s₀ ω u.1) (ω u.1).1‖ ≤ B_kappa := by
    have hproj : Measurable (fun ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
        fun k : Fin (t + 1) ↦ ω k.1) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply k.1
    have hpush : μ.map (fun ω (k : Fin (t + 1)) ↦ ω k.1) =
        ν.withDensity (fun q ↦ ENNReal.ofReal (sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ q)) :=
      sfTrajMeasure_map_prefix M (P.disc φ) (P.cont κ) s₀ (t + 1)
    have hae_wd := (MeasureTheory.withDensity_absolutelyContinuous ν (fun q ↦
      ENNReal.ofReal (sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ q))).ae_le hae_q
    rw [← hpush] at hae_wd
    refine (ae_of_ae_map hproj.aemeasurable hae_wd).mono fun ω hω u ↦ ?_
    simpa only [sfPrefixState_eq_sfTrajState M s₀ ω u.1 (Nat.le_of_lt u.2)] using hω u
  refine ⟨(norm_integral_le_of_norm_le_const (C := ((t : ℝ) + 1) * B_c * B_phi)
      (Eventually.of_forall fun ω ↦ ?_)).trans (by simp),
    (norm_integral_le_of_norm_le_const (C := ((t : ℝ) + 1) * B_c * B_kappa)
      (hae_ω.mono fun ω hω ↦ ?_)).trans (by simp)⟩
  · rw [norm_smul, Real.norm_eq_abs, sfStepCost_apply]
    exact (mul_le_mul (hReg.hasBoundedCost.abs_cost_le _ _ _)
      (norm_sum_fin_succ_sf _ fun u ↦ by
        rw [sfLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
        exact hReg.norm_fderiv_log_prob_phi_le φ hφ _ _)
      (norm_nonneg _) hReg.hasBoundedCost.nonneg).trans_eq (by ring)
  · rw [norm_smul, Real.norm_eq_abs, sfStepCost_apply]
    exact (mul_le_mul (hReg.hasBoundedCost.abs_cost_le _ _ _) (norm_sum_fin_succ_sf _ hω)
      (norm_nonneg _) hReg.hasBoundedCost.nonneg).trans_eq (by ring)

private lemma sfPfx_pointwise_deriv_and_bound
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa)
    {t : ℕ} {q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ}
    (hq : ∀ u : Fin (t + 1), ∀ κ ∈ U_K,
      0 < (P.cont κ).density (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2 ∧
      DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2) κ ∧
      ‖fderiv ℝ (fun κ' ↦ Real.log ((P.cont κ').density
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2)) κ‖ ≤ B_kappa)
    {z : WithLp 2 (Φ × K)} (hz : (WithLp.ofLp z).1 ∈ U_Φ ∧ (WithLp.ofLp z).2 ∈ U_K) :
    HasFDerivAt (fun z' ↦ sfPfxDens P M s₀ q z' * sfPfxCost M s₀ q)
      (toDual ℝ (WithLp 2 (Φ × K)) (sfPfxSliceVec P M s₀ q z)) z ∧
    ‖toDual ℝ (WithLp 2 (Φ × K)) (sfPfxSliceVec P M s₀ q z)‖ ≤
      sfPfxDens P M s₀ q z * (((t : ℝ) + 1) * B_c * (B_phi + B_kappa)) := by
  rcases z with ⟨⟨φz, κz⟩⟩
  let z : WithLp 2 (Φ × K) := WithLp.toLp 2 (φz, κz)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let fstL : WithLp 2 (Φ × K) →L[ℝ] Φ :=
    (ContinuousLinearMap.fst ℝ Φ K).comp e.toContinuousLinearMap
  let sndL : WithLp 2 (Φ × K) →L[ℝ] K :=
    (ContinuousLinearMap.snd ℝ Φ K).comp e.toContinuousLinearMap
  let pφ : Fin (t + 1) → Φ → ℝ := fun u φ' ↦
    (P.disc φ').prob (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1
  let dκ : Fin (t + 1) → K → ℝ := fun u κ' ↦
    (P.cont κ').density (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2
  let fac : Fin (t + 1) → WithLp 2 (Φ × K) → ℝ := fun u z' ↦
    pφ u (WithLp.ofLp z').1 * dκ u (WithLp.ofLp z').2
  have hfac_fd : ∀ u, HasFDerivAt (fac u) (fac u z • (toDual ℝ (WithLp 2 (Φ × K)) (WithLp.toLp 2
      (sfLogScorePhi P φz (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1,
       sfLogScoreKappa P κz (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1)))) z := by
    intro u
    have hp_fd : HasFDerivAt (fun z' : WithLp 2 (Φ × K) ↦ pφ u (WithLp.ofLp z').1)
        ((pφ u φz • (toDual ℝ Φ (sfLogScorePhi P φz
          (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1))).comp fstL) z := by
      have hp0 := (hReg.differentiableAt_prob_phi φz hz.1
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1).hasFDerivAt
      have hlog := hp0.log (hReg.prob_pos φz hz.1 _ _).ne'
      have hsc : pφ u φz • toDual ℝ Φ (sfLogScorePhi P φz
          (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) = fderiv ℝ (pφ u) φz := by
        rw [sfLogScorePhi_apply, toDual_gradient, hlog.fderiv, smul_smul,
          mul_inv_cancel₀ (hReg.prob_pos φz hz.1 _ _).ne', one_smul, hp0.fderiv]
      rw [hsc]
      exact hp0.comp z fstL.hasFDerivAt
    have hd_fd : HasFDerivAt (fun z' : WithLp 2 (Φ × K) ↦ dκ u (WithLp.ofLp z').2)
        ((dκ u κz • (toDual ℝ K (sfLogScoreKappa P κz
          (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1))).comp sndL) z := by
      have hd0 := (hq u κz hz.2).2.1.hasFDerivAt
      have hlog := hd0.log (hq u κz hz.2).1.ne'
      have hsc : dκ u κz • toDual ℝ K (sfLogScoreKappa P κz
          (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) = fderiv ℝ (dκ u) κz := by
        rw [sfLogScoreKappa_apply, toDual_gradient, hlog.fderiv, smul_smul,
          mul_inv_cancel₀ (hq u κz hz.2).1.ne', one_smul, hd0.fderiv]
      rw [hsc]
      exact hd0.comp z sndL.hasFDerivAt
    refine (hp_fd.mul hd_fd).congr_fderiv ?_
    ext1 w
    have hfst_w : fstL w = (WithLp.ofLp w).1 := rfl
    have hsnd_w : sndL w = (WithLp.ofLp w).2 := rfl
    dsimp only [pφ, dκ, fac]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      toDual_apply_apply, WithLp.prod_inner_apply, smul_eq_mul]
    rw [hfst_w, hsnd_w]
    dsimp only [z]
    ring
  have hprod_fd : HasFDerivAt (sfPfxDens P M s₀ q)
      (sfPfxDens P M s₀ q z • ∑ u : Fin (t + 1), toDual ℝ (WithLp 2 (Φ × K)) (WithLp.toLp 2
        (sfLogScorePhi P φz (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1,
         sfLogScoreKappa P κz (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1))) z := by
    have hdens_eq : sfPfxDens P M s₀ q = fun z' ↦ ∏ u : Fin (t + 1), fac u z' :=
      funext fun z' ↦ sfPrefixDensity_def M _ _ s₀ q
    rw [hdens_eq]
    refine (HasFDerivAt.finsetProd fun u _ ↦ hfac_fd u).congr_fderiv ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_smul, mul_comm (∏ v ∈ Finset.univ.erase u, fac v z),
      Finset.mul_prod_erase Finset.univ (fun v ↦ fac v z) (Finset.mem_univ u)]
  have hcost_fd : HasFDerivAt (fun z' ↦ sfPfxDens P M s₀ q z' * sfPfxCost M s₀ q)
      (toDual ℝ (WithLp 2 (Φ × K)) (sfPfxSliceVec P M s₀ q z)) z :=
    (hprod_fd.mul_const (sfPfxCost M s₀ q)).congr_fderiv (by
      rw [smul_smul, mul_comm (sfPfxCost M s₀ q), ← map_sum, ← map_smul]
      refine congrArg (toDual ℝ (WithLp 2 (Φ × K))) (WithLp.ofLp_injective (p := 2) ?_)
      simp only [sfPfxSliceVec, z, WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_toLp]
      refine Prod.ext ?_ ?_ <;>
        simp [sfPfxDens, Prod.fst_sum, Prod.snd_sum, Finset.smul_sum])
  refine ⟨hcost_fd, ?_⟩
  rw [(toDual ℝ (WithLp 2 (Φ × K))).norm_map]
  have hlp : ∀ (a : Φ) (b : K), ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
    rw [← Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b)),
      ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_; rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2; nlinarith [norm_nonneg a, norm_nonneg b]
  have hwc_nn : 0 ≤ sfPfxDens P M s₀ q z := sfPrefixDensity_nonneg _ _ _ _ _
  have hwc_bd : |sfPfxDens P M s₀ q z * sfPfxCost M s₀ q| ≤ sfPfxDens P M s₀ q z * B_c := by
    rw [abs_mul, abs_of_nonneg hwc_nn]
    exact mul_le_mul_of_nonneg_left (hReg.hasBoundedCost.abs_cost_le _ _ _) hwc_nn
  have hb1 : ‖(sfPfxDens P M s₀ q z * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
      sfLogScorePhi P φz (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1‖ ≤
      sfPfxDens P M s₀ q z * (((t : ℝ) + 1) * B_c * B_phi) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hwc_bd (norm_sum_fin_succ_sf _ fun u ↦ by
        rw [sfLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
        exact hReg.norm_fderiv_log_prob_phi_le φz hz.1 _ _)
      (norm_nonneg _) (mul_nonneg hwc_nn hReg.hasBoundedCost.nonneg)).trans_eq (by ring)
  have hb2 : ‖(sfPfxDens P M s₀ q z * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
      sfLogScoreKappa P κz (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1‖ ≤
      sfPfxDens P M s₀ q z * (((t : ℝ) + 1) * B_c * B_kappa) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hwc_bd (norm_sum_fin_succ_sf _ fun u ↦ by
        rw [sfLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv]
        exact (hq u κz hz.2).2.2)
      (norm_nonneg _) (mul_nonneg hwc_nn hReg.hasBoundedCost.nonneg)).trans_eq (by ring)
  exact (hlp _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

private lemma sfPfxDens_le_exp_mul_of_mem_ball
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa)
    {t : ℕ} {φ : Φ} (hφ : φ ∈ U_Φ) {κ : K} (hκ : κ ∈ U_K) {r : ℝ} (hr : 0 < r)
    (hBφ : Metric.ball φ r ⊆ U_Φ) (hBκ : Metric.ball κ r ⊆ U_K)
    {q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ}
    (hq : ∀ u : Fin (t + 1), ∀ κ' ∈ U_K,
      0 < (P.cont κ').density (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2 ∧
      DifferentiableAt ℝ (fun κ'' ↦ (P.cont κ'').density
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2) κ' ∧
      ‖fderiv ℝ (fun κ'' ↦ Real.log ((P.cont κ'').density
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2)) κ'‖ ≤ B_kappa)
    {z : WithLp 2 (Φ × K)} (hz : z ∈ Metric.ball (WithLp.toLp 2 (φ, κ)) r) :
    sfPfxDens P M s₀ q z ≤
      Real.exp (((t : ℝ) + 1) * (B_phi + B_kappa) * r) *
        sfPfxDens P M s₀ q (WithLp.toLp 2 (φ, κ)) := by
  let z₀ : WithLp 2 (Φ × K) := WithLp.toLp 2 (φ, κ)
  have hdiff_z : ‖(WithLp.ofLp z).1 - φ‖ < r ∧ ‖(WithLp.ofLp z).2 - κ‖ < r := by
    have hdz : ‖z - z₀‖ < r := dist_eq_norm z z₀ ▸ Metric.mem_ball.1 hz
    have hsq : ‖(WithLp.ofLp z).1 - φ‖ ^ 2 + ‖(WithLp.ofLp z).2 - κ‖ ^ 2 = ‖z - z₀‖ ^ 2 := by
      simpa [z₀] using (WithLp.prod_norm_sq_eq_of_L2 (z - z₀)).symm
    have hl1 : ‖(WithLp.ofLp z).1 - φ‖ ≤ ‖z - z₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z - z₀))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(WithLp.ofLp z).2 - κ‖])
    have hl2 : ‖(WithLp.ofLp z).2 - κ‖ ≤ ‖z - z₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z - z₀))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(WithLp.ofLp z).1 - φ‖])
    exact ⟨hl1.trans_lt hdz, hl2.trans_lt hdz⟩
  have hmem_φ : (WithLp.ofLp z).1 ∈ Metric.ball φ r := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hdiff_z.1
  have hmem_κ : (WithLp.ofLp z).2 ∈ Metric.ball κ r := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hdiff_z.2
  have hfac_le : ∀ u : Fin (t + 1),
      (P.disc (WithLp.ofLp z).1).prob (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 *
        (P.cont (WithLp.ofLp z).2).density
          (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2 ≤
      Real.exp ((B_phi + B_kappa) * r) *
        ((P.disc φ).prob (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 *
          (P.cont κ).density
            (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2) := by
    intro u
    let s_u := sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)
    have hp_le : (P.disc (WithLp.ofLp z).1).prob s_u (q u).1.1 ≤
        Real.exp (B_phi * r) * (P.disc φ).prob s_u (q u).1.1 := by
      have hmvt := (convex_ball φ r).norm_image_sub_le_of_norm_fderiv_le
        (f := fun φ' ↦ Real.log ((P.disc φ').prob s_u (q u).1.1))
        (fun φ' hφ' ↦ (hReg.differentiableAt_prob_phi φ' (hBφ hφ') s_u (q u).1.1).log
          (hReg.prob_pos φ' (hBφ hφ') s_u (q u).1.1).ne')
        (fun φ' hφ' ↦ hReg.norm_fderiv_log_prob_phi_le φ' (hBφ hφ') s_u (q u).1.1)
        (Metric.mem_ball_self hr) hmem_φ
      rw [Real.norm_eq_abs] at hmvt
      have hlog_le : Real.log ((P.disc (WithLp.ofLp z).1).prob s_u (q u).1.1) ≤
          Real.log ((P.disc φ).prob s_u (q u).1.1) + B_phi * r := by
        linarith [(abs_le.1 hmvt).2,
          mul_le_mul_of_nonneg_left hdiff_z.1.le hReg.score_phi_nonneg]
      have hexp := Real.exp_le_exp.2 hlog_le
      rwa [Real.exp_log (hReg.prob_pos _ (hBφ hmem_φ) _ _), Real.exp_add,
        Real.exp_log (hReg.prob_pos φ hφ _ _), mul_comm _ (Real.exp (B_phi * r))] at hexp
    have hd_le : (P.cont (WithLp.ofLp z).2).density s_u (q u).1.1 (q u).1.2 ≤
        Real.exp (B_kappa * r) * (P.cont κ).density s_u (q u).1.1 (q u).1.2 := by
      have hmvt := (convex_ball κ r).norm_image_sub_le_of_norm_fderiv_le
        (f := fun κ' ↦ Real.log ((P.cont κ').density s_u (q u).1.1 (q u).1.2))
        (fun κ' hκ' ↦ (hq u κ' (hBκ hκ')).2.1.log (hq u κ' (hBκ hκ')).1.ne')
        (fun κ' hκ' ↦ (hq u κ' (hBκ hκ')).2.2) (Metric.mem_ball_self hr) hmem_κ
      rw [Real.norm_eq_abs] at hmvt
      have hlog_le : Real.log ((P.cont (WithLp.ofLp z).2).density s_u (q u).1.1 (q u).1.2) ≤
          Real.log ((P.cont κ).density s_u (q u).1.1 (q u).1.2) + B_kappa * r := by
        linarith [(abs_le.1 hmvt).2,
          mul_le_mul_of_nonneg_left hdiff_z.2.le hReg.score_kappa_nonneg]
      have hexp := Real.exp_le_exp.2 hlog_le
      rwa [Real.exp_log (hq u _ (hBκ hmem_κ)).1, Real.exp_add,
        Real.exp_log (hq u κ hκ).1, mul_comm _ (Real.exp (B_kappa * r))] at hexp
    refine (mul_le_mul hp_le hd_le ((P.cont _).density_nonneg _ _ _)
      (mul_nonneg (Real.exp_pos _).le ((P.disc φ).prob_nonneg _ _))).trans_eq ?_
    dsimp only [s_u]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf
  have hprod := Finset.prod_le_prod₀
    (fun (u : Fin (t + 1)) (_ : u ∈ Finset.univ) ↦
      mul_nonneg ((P.disc _).prob_nonneg _ _) ((P.cont _).density_nonneg _ _ _))
    (fun (u : Fin (t + 1)) (_ : u ∈ Finset.univ) ↦ hfac_le u)
  have hexp_prod : (∏ i : Fin (t + 1), Real.exp ((B_phi + B_kappa) * r) *
      ((P.disc φ).prob (sfPrefixState M s₀ q i.1 (Nat.le_of_lt i.2)) (q i).1.1 *
       (P.cont κ).density (sfPrefixState M s₀ q i.1 (Nat.le_of_lt i.2)) (q i).1.1 (q i).1.2)) =
      Real.exp (((t : ℝ) + 1) * (B_phi + B_kappa) * r) *
        sfPfxDens P M s₀ q (WithLp.toLp 2 (φ, κ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
    simp only [sfPfxDens, sfPrefixDensity_def, Nat.cast_add, Nat.cast_one]
    ring_nf
  simpa only [sfPfxDens, sfPrefixDensity_def] using hprod.trans_eq hexp_prod

/-- Stagewise Fréchet differentiability of the expected period-`t` cost wrt `(φ, κ)`. -/
lemma hasFDerivAt_sfStageExpectedCost
    [SeparableSpace Φ] [SeparableSpace K]
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa)
    (t : ℕ) {φ : Φ} (hφ : φ ∈ U_Φ) {κ : K} (hκ : κ ∈ U_K) :
    HasFDerivAt (fun z : WithLp 2 (Φ × K) ↦
        ∫ ω, sfStepCost M s₀ ω t ∂(sfTrajMeasure M (P.disc (WithLp.ofLp z).1)
          (P.cont (WithLp.ofLp z).2) s₀))
      (toDual ℝ (WithLp 2 (Φ × K)) (WithLp.toLp 2
        (sfStageGradPhi M P s₀ t φ κ, sfStageGradKappa M P s₀ t φ κ)))
      (WithLp.toLp 2 (φ, κ)) := by
  let ν : Measure (Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ) :=
    Measure.pi (fun _ : Fin (t + 1) ↦ sfBaseStep p M)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let D : WithLp 2 (Φ × K) →L[ℝ] StrongDual ℝ (WithLp 2 (Φ × K)) :=
    (toDual ℝ (WithLp 2 (Φ × K))).toContinuousLinearEquiv.toContinuousLinearMap
  let inlLp : Φ →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inl ℝ Φ K)
  let inrLp : K →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  let z₀ : WithLp 2 (Φ × K) := WithLp.toLp 2 (φ, κ)
  obtain ⟨rφ, hrφ, hBφ⟩ := Metric.isOpen_iff.1 hReg.isOpen_U_phi φ hφ
  obtain ⟨rκ, hrκ, hBκ⟩ := Metric.isOpen_iff.1 hReg.isOpen_U_kappa κ hκ
  let r := min rφ rκ
  have hr : 0 < r := lt_min hrφ hrκ
  have hBφ' : Metric.ball φ r ⊆ U_Φ := (Metric.ball_subset_ball (min_le_left _ _)).trans hBφ
  have hBκ' : Metric.ball κ r ⊆ U_K := (Metric.ball_subset_ball (min_le_right _ _)).trans hBκ
  have hball_sub : Metric.ball z₀ r ⊆ e ⁻¹' (U_Φ ×ˢ U_K) := by
    intro z hz
    have hdz : ‖z - z₀‖ < r := dist_eq_norm z z₀ ▸ Metric.mem_ball.1 hz
    have hsq : ‖(WithLp.ofLp z).1 - φ‖ ^ 2 + ‖(WithLp.ofLp z).2 - κ‖ ^ 2 = ‖z - z₀‖ ^ 2 := by
      simpa [z₀] using (WithLp.prod_norm_sq_eq_of_L2 (z - z₀)).symm
    have h1 : ‖(WithLp.ofLp z).1 - φ‖ ≤ ‖z - z₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z - z₀))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(WithLp.ofLp z).2 - κ‖])
    have h2 : ‖(WithLp.ofLp z).2 - κ‖ ≤ ‖z - z₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z - z₀))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(WithLp.ofLp z).1 - φ‖])
    exact ⟨hBφ' (by rw [Metric.mem_ball, dist_eq_norm]; exact h1.trans_lt hdz),
      hBκ' (by rw [Metric.mem_ball, dist_eq_norm]; exact h2.trans_lt hdz)⟩
  have hsum_pair : ∀ (u : Φ) (v : K), inlLp u + inrLp v = WithLp.toLp 2 (u, v) := fun u v ↦
    WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlLp, inrLp, e])
  have hΦ_sm : AEStronglyMeasurable (fun q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      (sfPfxDens P M s₀ q z₀ * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
        sfLogScorePhi P φ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) ν := by
    have hsc : ∀ u : Fin (t + 1), AEStronglyMeasurable (fun q ↦
        sfLogScorePhi P φ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) ν := fun u ↦ by
      have hst := (measurable_sfPrefixState M u.1 (Nat.le_of_lt u.2)).comp
        ((measurable_const (a := s₀)).prodMk measurable_id)
      have hx := measurable_fst.comp (measurable_fst.comp
        (measurable_pi_apply (X := fun _ : Fin (t + 1) ↦
          (X × EuclideanSpace ℝ (Fin p)) × Ξ) u))
      have hm_log : ∀ φ', Measurable (fun q : Fin (t + 1) →
          (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
          Real.log ((P.disc φ').prob
            (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1)) := fun φ' ↦
        (measurable_sfCase hx fun x ↦ (P.disc φ').measurable_prob x |>.comp hst).log
      have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := ν) hm_log
        (Eventually.of_forall fun _ ↦ (hReg.differentiableAt_prob_phi φ hφ _ _).log
          (hReg.prob_pos φ hφ _ _).ne')
      simpa only [sfLogScorePhi_apply] using hae
    have hsum := (Finset.aestronglyMeasurable_sum (μ := ν) Finset.univ fun u _ ↦ hsc u).congr
      (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)
    exact ((measurable_sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ (t + 1)).mul
      (measurable_sfPfxCost M s₀ t)).aestronglyMeasurable.smul hsum
  have hK_sm : AEStronglyMeasurable (fun q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      (sfPfxDens P M s₀ q z₀ * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
        sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) ν := by
    have hsc : ∀ u : Fin (t + 1), AEStronglyMeasurable (fun q ↦
        sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) ν := fun u ↦ by
      have hst := (measurable_sfPrefixState M u.1 (Nat.le_of_lt u.2)).comp
        ((measurable_const (a := s₀)).prodMk measurable_id)
      have ha := measurable_fst.comp
        (measurable_pi_apply (X := fun _ : Fin (t + 1) ↦
          (X × EuclideanSpace ℝ (Fin p)) × Ξ) u)
      have hm_log : ∀ κ', Measurable (fun q : Fin (t + 1) →
          (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
          Real.log ((P.cont κ').density
            (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2)) := fun κ' ↦
        (measurable_sfCase (measurable_fst.comp ha) fun x ↦
          ((P.cont κ').measurable_density x).comp (hst.prodMk (measurable_snd.comp ha))).log
      have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := ν) hm_log
        ((hReg.ae_regular_cont t).mono fun q hq ↦ (hq u κ hκ).2.1.log (hq u κ hκ).1.ne')
      simpa only [sfLogScoreKappa_apply] using hae
    have hsum := (Finset.aestronglyMeasurable_sum (μ := ν) Finset.univ fun u _ ↦ hsc u).congr
      (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)
    exact ((measurable_sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ (t + 1)).mul
      (measurable_sfPfxCost M s₀ t)).aestronglyMeasurable.smul hsum
  have hΦ_int : Integrable (fun q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      (sfPfxDens P M s₀ q z₀ * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
        sfLogScorePhi P φ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) ν := by
    obtain ⟨hd, _⟩ := integrable_sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ (t + 1)
    refine (hd.const_mul (((t : ℝ) + 1) * B_c * B_phi)).mono' hΦ_sm
      (Eventually.of_forall fun q ↦ ?_)
    have hnn := sfPrefixDensity_nonneg M (P.disc φ) (P.cont κ) s₀ q
    change ‖(sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ q * sfPfxCost M s₀ q) •
      ∑ u : Fin (t + 1), sfLogScorePhi P φ _ _‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hReg.hasBoundedCost.abs_cost_le _ _ _) hnn)
      (norm_sum_fin_succ_sf _ fun u ↦ by
        rw [sfLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
        exact hReg.norm_fderiv_log_prob_phi_le φ hφ _ _)
      (norm_nonneg _) (mul_nonneg hnn hReg.hasBoundedCost.nonneg)).trans_eq (by ring)
  have hK_int : Integrable (fun q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      (sfPfxDens P M s₀ q z₀ * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
        sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) ν := by
    obtain ⟨hd, _⟩ := integrable_sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ (t + 1)
    refine (hd.const_mul (((t : ℝ) + 1) * B_c * B_kappa)).mono' hK_sm
      ((hReg.ae_regular_cont t).mono fun q hq ↦ ?_)
    have hnn := sfPrefixDensity_nonneg M (P.disc φ) (P.cont κ) s₀ q
    change ‖(sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ q * sfPfxCost M s₀ q) •
      ∑ u : Fin (t + 1), sfLogScoreKappa P κ _ _‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hReg.hasBoundedCost.abs_cost_le _ _ _) hnn)
      (norm_sum_fin_succ_sf _ fun u ↦ by
        rw [sfLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv]
        exact (hq u κ hκ).2.2)
      (norm_nonneg _) (mul_nonneg hnn hReg.hasBoundedCost.nonneg)).trans_eq (by ring)
  have hslice_eq : ∀ q : Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ,
      sfPfxSliceVec P M s₀ q z₀ =
        inlLp ((sfPfxDens P M s₀ q z₀ * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
          sfLogScorePhi P φ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) +
        inrLp ((sfPfxDens P M s₀ q z₀ * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
          sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) :=
    fun _ ↦ (hsum_pair _ _).symm
  have hvec_int : Integrable (fun q ↦ sfPfxSliceVec P M s₀ q z₀) ν :=
    ((inlLp.integrable_comp hΦ_int).add (inrLp.integrable_comp hK_int)).congr
      (Eventually.of_forall fun q ↦ (hslice_eq q).symm)
  let C_tr : ℝ := (((t : ℝ) + 1) * B_c * (B_phi + B_kappa)) *
    Real.exp (((t : ℝ) + 1) * (B_phi + B_kappa) * r)
  let bound : (Fin (t + 1) → (X × EuclideanSpace ℝ (Fin p)) × Ξ) → ℝ :=
    fun q ↦ C_tr * sfPfxDens P M s₀ q z₀
  obtain ⟨hd, _⟩ := integrable_sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ (t + 1)
  have hfd := (hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball z₀ r)
    (F := fun z q ↦ sfPfxDens P M s₀ q z * sfPfxCost M s₀ q)
    (F' := fun z q ↦ toDual ℝ (WithLp 2 (Φ × K)) (sfPfxSliceVec P M s₀ q z))
    (bound := bound) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    (Eventually.of_forall fun z ↦ ((measurable_sfPrefixDensity M (P.disc (WithLp.ofLp z).1)
      (P.cont (WithLp.ofLp z).2) s₀ (t + 1)).mul
        (measurable_sfPfxCost M s₀ t)).aestronglyMeasurable)
    ((integrable_sfPrefixDensity_smul M (P.disc φ) (P.cont κ) s₀ (t + 1)
      (measurable_sfPfxCost M s₀ t).stronglyMeasurable
      (fun q ↦ hReg.hasBoundedCost.abs_cost_le _ _ _)).1.congr
      (Eventually.of_forall fun _ ↦ rfl))
    (D.continuous.comp_aestronglyMeasurable hvec_int.aestronglyMeasurable)
    ((hReg.ae_regular_cont t).mono fun q hq z hz ↦ by
      have hz' := hball_sub hz
      have h1 := (sfPfx_pointwise_deriv_and_bound hReg hq hz').2
      have h2 := sfPfxDens_le_exp_mul_of_mem_ball hReg hφ hκ hr hBφ' hBκ' hq hz
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg (by positivity)
        hReg.hasBoundedCost.nonneg) (add_nonneg hReg.score_phi_nonneg
          hReg.score_kappa_nonneg))).trans_eq ?_)
      dsimp only [bound, C_tr]; ring)
    (hd.const_mul C_tr)
    ((hReg.ae_regular_cont t).mono fun q hq z hz ↦
      (sfPfx_pointwise_deriv_and_bound hReg hq (hball_sub hz)).1)).congr_fderiv
    ((toDual ℝ (WithLp 2 (Φ × K))).toLinearIsometry.integral_comp_comm _)
  have hobj_eq : (fun z : WithLp 2 (Φ × K) ↦ ∫ ω, sfStepCost M s₀ ω t ∂(sfTrajMeasure M
      (P.disc (WithLp.ofLp z).1) (P.cont (WithLp.ofLp z).2) s₀)) =
      fun z ↦ ∫ q, sfPfxDens P M s₀ q z * sfPfxCost M s₀ q ∂ν := funext fun z ↦ by
    have hsm_int := (integrable_sfPrefixDensity_smul M (P.disc (WithLp.ofLp z).1)
      (P.cont (WithLp.ofLp z).2) s₀ (t + 1) (measurable_sfPfxCost M s₀ t).stronglyMeasurable
      (fun q ↦ hReg.hasBoundedCost.abs_cost_le _ _ _)).1
    rw [show (fun ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦ sfStepCost M s₀ ω t) =
        fun ω ↦ sfPfxCost M s₀ (fun k : Fin (t + 1) ↦ ω k.1) from funext fun ω ↦ by
      simp [sfPfxCost, sfStepCost_apply, sfPrefixState_eq_sfTrajState M s₀ ω t (Nat.le_succ t)],
      integral_sfTrajMeasure_prefix M _ _ s₀ (t + 1) hsm_int]
    rfl
  rw [hobj_eq]
  change HasFDerivAt _ (toDual ℝ (WithLp 2 (Φ × K)) (∫ q, sfPfxSliceVec P M s₀ q z₀ ∂ν)) z₀
    at hfd
  refine hfd.congr_fderiv ?_
  congr 1
  rw [integral_congr_ae (Eventually.of_forall hslice_eq),
    integral_add (inlLp.integrable_comp hΦ_int) (inrLp.integrable_comp hK_int),
    inlLp.integral_comp_comm hΦ_int, inrLp.integral_comp_comm hK_int, hsum_pair]
  congr 1; congr 1
  · have hΦ_int' : Integrable (fun q ↦ sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ q •
        ((sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
          sfLogScorePhi P φ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1)) ν :=
      hΦ_int.congr (Eventually.of_forall fun _ ↦ by dsimp only [sfPfxDens, z₀]; rw [mul_smul])
    rw [show (fun q ↦ (sfPfxDens P M s₀ q z₀ * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
          sfLogScorePhi P φ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) =
        fun q ↦ sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ q •
          ((sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
            sfLogScorePhi P φ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) from
      funext fun _ ↦ by dsimp only [sfPfxDens, z₀]; rw [mul_smul],
      ← integral_sfTrajMeasure_prefix M (P.disc φ) (P.cont κ) s₀ (t + 1) hΦ_int', sfStageGradPhi]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [sfPfxCost]
    rw [sfStepCost_apply, sfPrefixState_eq_sfTrajState M s₀ ω t (Nat.le_succ t), Fin.val_last]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sfPrefixState_eq_sfTrajState M s₀ ω u.1 (Nat.le_of_lt u.2)]
  · have hK_int' : Integrable (fun q ↦ sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ q •
        ((sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
          sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1)) ν :=
      hK_int.congr (Eventually.of_forall fun _ ↦ by dsimp only [sfPfxDens, z₀]; rw [mul_smul])
    rw [show (fun q ↦ (sfPfxDens P M s₀ q z₀ * sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
          sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) =
        fun q ↦ sfPrefixDensity M (P.disc φ) (P.cont κ) s₀ q •
          ((sfPfxCost M s₀ q) • ∑ u : Fin (t + 1),
            sfLogScoreKappa P κ (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1) from
      funext fun _ ↦ by dsimp only [sfPfxDens, z₀]; rw [mul_smul],
      ← integral_sfTrajMeasure_prefix M (P.disc φ) (P.cont κ) s₀ (t + 1) hK_int', sfStageGradKappa]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [sfPfxCost]
    rw [sfStepCost_apply, sfPrefixState_eq_sfTrajState M s₀ ω t (Nat.le_succ t), Fin.val_last]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sfPrefixState_eq_sfTrajState M s₀ ω u.1 (Nat.le_of_lt u.2)]

/-! ### 2. Infinite-Horizon Summation Swap and Markov Tower Application -/

/-- Infinite-horizon double-sum interchange and Markov tower swap for `sfTrajMeasure`. -/
lemma integral_tsum_tower_sf_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa)
    {sc : (ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) → ℕ → E} {B_sc : ℝ} (hB_sc : 0 ≤ B_sc)
    (hsc_sm : ∀ v : ℕ, AEStronglyMeasurable (fun ω ↦ sc ω v)
      (sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀))
    (hsc_bd : ∀ᵐ ω ∂(sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀), ∀ v : ℕ, ‖sc ω v‖ ≤ B_sc)
    (hsc_psi : ∀ v : ℕ, ∃ (ψ : (Fin v → (X × EuclideanSpace ℝ (Fin p)) × Ξ) →
      (X × EuclideanSpace ℝ (Fin p)) → E),
      StronglyMeasurable (fun pr : (Fin v → (X × EuclideanSpace ℝ (Fin p)) × Ξ) ×
        (X × EuclideanSpace ℝ (Fin p)) ↦ ψ pr.1 pr.2) ∧
      (∀ q a, ‖ψ q a‖ ≤ B_sc) ∧
      (∀ᵐ ω ∂(sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀),
        sc ω v = ψ (fun i : Fin v ↦ ω i.1) (ω v).1)) :
    (∑' t : ℕ, γ ^ t • ∫ ω, (sfStepCost M s₀ ω t) • (∑ u : Fin (t + 1), sc ω u.1)
        ∂(sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀)) =
      ∫ ω, (∑' v : ℕ, (γ ^ v * sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (sfTrajState M s₀ ω v) (ω v).1) • sc ω v)
        ∂(sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) := by
  let μ := sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let F : ℕ × ℕ → (ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) → E := fun pr ω ↦
    if _ : pr.2 ≤ pr.1 then (γ ^ pr.1 * sfStepCost M s₀ ω pr.1) • sc ω pr.2 else 0
  have hF_bd : ∀ pr : ℕ × ℕ, ∀ᵐ ω ∂μ,
      ‖F pr ω‖ ≤ if pr.2 ≤ pr.1 then γ ^ pr.1 * (B_c * B_sc) else 0 :=
    fun pr ↦ hsc_bd.mono fun ω hω ↦ by
      dsimp only [F]; split_ifs with h
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg pr.1),
          mul_assoc, sfStepCost_apply]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hReg.hasBoundedCost.abs_cost_le _ _ _)
          (hω pr.2) (norm_nonneg _) hReg.hasBoundedCost.nonneg) (pow_nonneg hReg.gamma_nonneg pr.1)
      · simp
  have hF_int : ∀ pr : ℕ × ℕ, Integrable (F pr) μ := fun pr ↦ by
    dsimp only [F]; split_ifs with h
    · refine Integrable.of_bound
        (((measurable_const.mul ((measurable_sfStepCost M pr.1).comp
          ((measurable_const (a := s₀)).prodMk measurable_id))).aestronglyMeasurable).smul
            (hsc_sm pr.2))
        (γ ^ pr.1 * (B_c * B_sc)) ((hF_bd pr).mono fun ω hω ↦ by simpa [F, h] using hω)
    · exact integrable_zero _ _ _
  have hMaj_sum : Summable (fun pr : ℕ × ℕ ↦
      if pr.2 ≤ pr.1 then γ ^ pr.1 * (B_c * B_sc) else 0) := by
    let e : (Σ t : ℕ, Fin (t + 1)) ≃ {pr : ℕ × ℕ // pr.2 ≤ pr.1} :=
      { toFun := fun ⟨t, u⟩ ↦ ⟨(t, u.1), Nat.le_of_lt_succ u.2⟩
        invFun := fun ⟨pr, hp⟩ ↦ ⟨pr.1, ⟨pr.2, Nat.lt_succ_of_le hp⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hsig : Summable (fun q : Σ t : ℕ, Fin (t + 1) ↦ γ ^ q.1 * (B_c * B_sc)) := by
      refine (summable_sigma_of_nonneg fun q ↦ mul_nonneg (pow_nonneg hReg.gamma_nonneg q.1)
        (mul_nonneg hReg.hasBoundedCost.nonneg hB_sc)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simpa [Nat.cast_add, Nat.cast_one, mul_mul_mul_comm, mul_comm, mul_left_comm, mul_assoc] using
        summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one (B_c * B_sc) 0
    have hsub : Summable (fun q : {pr : ℕ × ℕ // pr.2 ≤ pr.1} ↦ γ ^ q.1.1 * (B_c * B_sc)) :=
      e.summable_iff.1 hsig
    exact (summable_subtype_iff_indicator (s := {pr : ℕ × ℕ | pr.2 ≤ pr.1})
      (f := fun pr : ℕ × ℕ ↦ γ ^ pr.1 * (B_c * B_sc)).1 hsub).congr fun pr ↦ by
      by_cases hp : pr.2 ≤ pr.1 <;> simp [Set.indicator, hp]
  have hF_sum : Summable (fun pr : ℕ × ℕ ↦ ∫ ω, ‖F pr ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun pr ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (hF_bd pr)).trans (by simp [probReal_univ]))
      hMaj_sum
  have hlhs : (∑' t : ℕ, γ ^ t • ∫ ω, (sfStepCost M s₀ ω t) •
      (∑ u : Fin (t + 1), sc ω u.1) ∂μ) = ∫ ω, (∑' pr : ℕ × ℕ, F pr ω) ∂μ := by
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hswap : (∑' pr : ℕ × ℕ, ∫ ω, F pr ω ∂μ) =
        ∑' t : ℕ, ∑' v : ℕ, ∫ ω, F (t, v) ω ∂μ := Summable.tsum_prod'
      (Summable.of_norm_bounded hF_sum fun pr ↦ norm_integral_le_integral_norm _)
      fun t ↦ summable_of_ne_finset_zero (s := Finset.range (t + 1)) fun v hv ↦ by
        simp only [Finset.mem_range, not_lt] at hv
        have hFv : ∀ ω, F (t, v) ω = 0 := fun ω ↦ by
          dsimp only [F]
          split_ifs with hp
          · exact absurd hp (Nat.not_le_of_gt (Nat.lt_of_succ_le hv))
          · rfl
        simp [hFv]
    rw [hswap]; refine tsum_congr fun t ↦ ?_
    have hfin : (∑' v : ℕ, ∫ ω, F (t, v) ω ∂μ) =
        ∑ v ∈ Finset.range (t + 1), ∫ ω, F (t, v) ω ∂μ :=
      tsum_eq_sum fun v hv ↦ by
        simp only [Finset.mem_range, not_lt] at hv
        have hFv : ∀ ω, F (t, v) ω = 0 := fun ω ↦ by
          dsimp only [F]
          split_ifs with hp
          · exact absurd hp (Nat.not_le_of_gt (Nat.lt_of_succ_le hv))
          · rfl
        simp [hFv]
    rw [hfin, ← integral_finsetSum _ (fun _ _ ↦ hF_int _), ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range (n := t + 1) (fun i ↦ F (t, i) ω)]
    have hFt : ∀ u : Fin (t + 1),
        F (t, u.1) ω = (γ ^ t * sfStepCost M s₀ ω t) • sc ω u.1 := fun u ↦ by
      simp [F, Nat.le_of_lt_succ u.2]
    simp_rw [hFt, ← Finset.smul_sum, smul_smul]
  have hcol_bd : ∀ v : ℕ, ∀ᵐ ω ∂μ,
      ‖(γ ^ v • (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k))) • sc ω v‖ ≤
        γ ^ v * (B_c / (1 - γ) * B_sc) := fun v ↦ hsc_bd.mono fun ω hω ↦ by
    rw [norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hReg.gamma_nonneg v)]
    have hts := (abs_tsum_sfStepCost_le hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one
      s₀ ω v).2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hts (pow_nonneg hReg.gamma_nonneg v)) (hω v)
      (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg v)
        (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
      (by ring)
  have hcol_int : ∀ v : ℕ, Integrable (fun ω ↦
      (γ ^ v • (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k))) • sc ω v) μ := fun v ↦ by
    have hs_sm : AEStronglyMeasurable (fun ω ↦
        (γ ^ v • (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k))) • sc ω v) μ := by
      have hm_ts : Measurable (fun ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦
          ∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k)) :=
        measurable_of_tendsto_metrizable
          (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦
            measurable_const.mul ((measurable_sfStepCost M (v + k)).comp
              ((measurable_const (a := s₀)).prodMk measurable_id)))
          (tendsto_pi_nhds.2 fun ω ↦
            (abs_tsum_sfStepCost_le hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one
              s₀ ω v).1.hasSum.tendsto_sum_nat)
      exact ((measurable_const.mul hm_ts).aestronglyMeasurable).smul (hsc_sm v)
    exact Integrable.of_bound hs_sm (γ ^ v * (B_c / (1 - γ) * B_sc)) (hcol_bd v)
  have hq_bd : ∀ v : ℕ, ∀ᵐ ω ∂μ,
      ‖(γ ^ v * sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀) (sfTrajState M s₀ ω v) (ω v).1) •
        sc ω v‖ ≤ γ ^ v * (B_c / (1 - γ) * B_sc) := fun v ↦ hsc_bd.mono fun ω hω ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg v)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sfActionValueFn_le_spg hReg _ _)
        (pow_nonneg hReg.gamma_nonneg v)) (hω v)
      (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg v)
        (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
      (by ring)
  have hq_int : ∀ v : ℕ, Integrable (fun ω ↦
      (γ ^ v * sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀) (sfTrajState M s₀ ω v) (ω v).1) •
        sc ω v) μ := fun v ↦
    Integrable.of_bound
      (((measurable_const.mul (measurable_sfTraj_actionValueFn hReg v)).aestronglyMeasurable).smul
        (hsc_sm v))
      (γ ^ v * (B_c / (1 - γ) * B_sc)) (hq_bd v)
  have hcol_sum : Summable (fun v : ℕ ↦
      ∫ ω, ‖(γ ^ v • (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k))) • sc ω v‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun v ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (hcol_bd v)).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
        (B_c / (1 - γ) * B_sc))
  have hq_sum : Summable (fun v : ℕ ↦ ∫ ω, ‖(γ ^ v * sfActionValueFn M γ (P.disc φ₀)
      (P.cont κ₀) (sfTrajState M s₀ ω v) (ω v).1) • sc ω v‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun v ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (hq_bd v)).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
        (B_c / (1 - γ) * B_sc))
  have hcol_swap : ∀ᵐ ω ∂μ, (∑' pr : ℕ × ℕ, F pr ω) = ∑' v : ℕ,
      (γ ^ v • (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k))) • sc ω v := by
    filter_upwards [hsc_bd] with ω hω
    have hsum_ω : Summable (fun pr : ℕ × ℕ ↦ F pr ω) :=
      Summable.of_norm_bounded hMaj_sum fun pr ↦ by
        dsimp only [F]; split_ifs with h
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, sfStepCost_apply,
            abs_of_nonneg (pow_nonneg hReg.gamma_nonneg pr.1), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hReg.hasBoundedCost.abs_cost_le _ _ _)
            (hω pr.2) (norm_nonneg _) hReg.hasBoundedCost.nonneg)
            (pow_nonneg hReg.gamma_nonneg pr.1)
        · simp
    have hsw : (∑' pr : ℕ × ℕ, F pr ω) = ∑' q : ℕ × ℕ, F q.swap ω :=
      (Equiv.prodComm ℕ ℕ).symm.tsum_eq (fun pr ↦ F pr ω) |>.symm
    have hsum_sw : Summable (fun q : ℕ × ℕ ↦ F q.swap ω) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.2 hsum_ω
    have hs_col : ∀ v : ℕ, Summable (fun t : ℕ ↦ F (t, v) ω) := fun v ↦
      (summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one 0 (B_c * B_sc)).of_norm_bounded
        fun t ↦ by
          dsimp only [F]; split_ifs with h
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, sfStepCost_apply,
              abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t), mul_assoc]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul (hReg.hasBoundedCost.abs_cost_le _ _ _)
              (hω v) (norm_nonneg _) hReg.hasBoundedCost.nonneg)
              (pow_nonneg hReg.gamma_nonneg t)).trans_eq (by ring)
          · simp only [norm_zero]
            rw [mul_zero, zero_add]
            exact mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
              (mul_nonneg hReg.hasBoundedCost.nonneg hB_sc)
    rw [hsw, hsum_sw.tsum_prod' (fun v ↦ hs_col v)]
    refine tsum_congr fun v ↦ ?_
    change (∑' t : ℕ, F (t, v) ω) = _
    rw [← (hs_col v).sum_add_tsum_nat_add v]
    have hzero : ∑ t ∈ Finset.range v, F (t, v) ω = 0 := Finset.sum_eq_zero fun t ht ↦ by
      dsimp only [F]
      split_ifs with hp
      · exact absurd hp (Nat.not_le_of_gt (Finset.mem_range.1 ht))
      · rfl
    rw [hzero, zero_add]
    have hs_k : Summable (fun k : ℕ ↦ γ ^ v * (γ ^ k * sfStepCost M s₀ ω (v + k))) :=
      (abs_tsum_sfStepCost_le hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one
        s₀ ω v).1.mul_left _
    have hsmul_eq : (fun k : ℕ ↦ F (k + v, v) ω) = fun k ↦
        (γ ^ v * (γ ^ k * sfStepCost M s₀ ω (v + k))) • sc ω v := funext fun k ↦ by
      dsimp only [F]
      rw [dite_eq_left (Nat.le_add_left v k), Nat.add_comm k v, pow_add, mul_assoc]
    rw [hsmul_eq, hs_k.tsum_smul_const, tsum_mul_left, smul_eq_mul]
  rw [hlhs, integral_congr_ae hcol_swap,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hcol_int hcol_sum,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hq_int hq_sum]
  refine tsum_congr fun v ↦ ?_
  obtain ⟨ψ, hψ_sm, hψ_bd, hψ_ae⟩ := hsc_psi v
  have hl : (∫ ω, (γ ^ v • (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k))) • sc ω v ∂μ) =
      γ ^ v • ∫ ω, (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k)) •
        ψ (fun i : Fin v ↦ ω i.1) (ω v).1 ∂μ := by
    rw [← integral_smul]
    refine integral_congr_ae (hψ_ae.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω, smul_eq_mul, mul_smul]
  have hr : (∫ ω, (γ ^ v * sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (sfTrajState M s₀ ω v) (ω v).1) • sc ω v ∂μ) =
      γ ^ v • ∫ ω, sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀) (sfTrajState M s₀ ω v) (ω v).1 •
        ψ (fun i : Fin v ↦ ω i.1) (ω v).1 ∂μ := by
    rw [← integral_smul]
    refine integral_congr_ae (hψ_ae.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω, mul_smul]
  rw [hl, hr, markov_tower_sfTrajMeasure M hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one
    (P.disc φ₀) (P.cont κ₀) s₀ v hψ_sm hψ_bd]

end StageHelpers

end Papers.arxiv_2605_14297
