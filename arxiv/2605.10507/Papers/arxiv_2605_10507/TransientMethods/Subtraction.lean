module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.TransientMethods.Relaxation
public import Papers.arxiv_2605_10507.NEMD.ErrorAndSynthetic
public import Papers.arxiv_2605_10507.NEMD.ControlAndNorton

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transient Subtraction Estimator and Coupled Variance Reduction (§6.2–§7)

This module formalizes the second part of Section 6.2 (`\label{sec:transient_subtraction}`,
lines 1691–1730) of `arXiv:2605.10507` under standard Lean axioms, and records that Section 7
(`\label{sec:extensions}`, lines 1733–1750) consists solely of qualitative comparison and
perspectives without formal equations or theorems:

1. Empirical transient estimator `transientEstimator` and its Itô–Poisson asymptotic variance
   scaling $\lim_{T \to +\infty} T^{-1} \mathbb{V}(\widehat{\alpha}_{T, K, \eta}) =
   \frac{2}{K \eta^2} \int_{\mathcal{X}} R (-\mathcal{L}_0^{-1} R)\,\mathrm{d}\pi$
   (`transientEstimator_asymptotic_variance`).
2. Coupled subtraction estimator `coupledTransientEstimator`, mean-zero equilibrium control
   variate property (`coupledTransientEstimator_controlVariate_mean_zero`), unbiasedness relative
   to `transientEstimator` (`coupledTransientEstimator_unbiased_eq`), synchronous coupling
   exponential contraction (`coupledTransientSynchronous_sqNorm_le`), uniform-in-$\eta$ and
   uniform-in-$T$ variance bounds under strong drift contractivity
   (`coupledTransientEstimator_uniform_variance_le`), and general $L^2$-profile uniform-in-$\eta$
   variance bounds (`coupledTransientEstimator_variance_le_of_l2_separation`).

## Main declarations

* `Papers.«arxiv-2605.10507».transientEstimator`,
  `Papers.«arxiv-2605.10507».transientEstimator_asymptotic_variance`: uncoupled transient
  estimator and $2 / (K \eta^2) \int R (-\mathcal{L}_0^{-1} R)\,\mathrm{d}\pi$ asymptotic
  variance rate.
* `Papers.«arxiv-2605.10507».coupledTransientEstimator`,
  `Papers.«arxiv-2605.10507».coupledTransientEstimator_controlVariate_mean_zero`,
  `Papers.«arxiv-2605.10507».coupledTransientEstimator_unbiased_eq`: coupled transient
  subtraction estimator and control-variate unbiasedness.
* `Papers.«arxiv-2605.10507».coupledTransientSynchronous_sqNorm_le`,
  `Papers.«arxiv-2605.10507».coupledTransientEstimator_uniform_variance_le`,
  `Papers.«arxiv-2605.10507».coupledTransientEstimator_variance_le_of_l2_separation`:
  synchronous contraction and uniform-in-$\eta$ variance bounds.

## Source correspondence

* `noneq_review.tex` §6.2 (`\label{sec:transient_subtraction}`, L1691–1730, including
  `\label{eq:T_estimator}`, `\label{eq:asym_var_transient}`, `\label{eq:coupled_dynamics_2}`,
  `\label{eq:tc_subtraction}`, `\label{eq:ts_estimator}`): `transientEstimator`,
  `transientEstimator_asymptotic_variance`, `coupledTransientEstimator`,
  `coupledTransientEstimator_controlVariate_mean_zero`, `coupledTransientEstimator_unbiased_eq`,
  `coupledTransientSynchronous_sqNorm_le`, `coupledTransientEstimator_uniform_variance_le`,
  `coupledTransientEstimator_variance_le_of_l2_separation`.
* `noneq_review.tex` §7 (`\label{sec:extensions}`, L1733–1750): qualitative comparison and
  perspectives only (no formal statements).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology Matrix

namespace Papers.arxiv_2605_10507

section TransientSubtraction

/-- **Empirical transient estimator**:
$\widehat{\alpha}_{T, K, \eta} = \frac{1}{\eta K} \sum_{k=1}^K \int_0^T R(x_t^{\eta, k})
\,\mathrm{d}t$. -/
noncomputable def transientEstimator {X : Type*} (K : ℕ) (R : X → ℝ) (η T : ℝ)
    (x : Fin K → ℝ → X) : ℝ :=
  (η * K)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (x k t)

/-- Function-level definitional equation for `transientEstimator`. -/
lemma transientEstimator_def {X : Type*} (K : ℕ) (R : X → ℝ) (η T : ℝ) :
    transientEstimator K R η T =
      fun x ↦ (η * K)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (x k t) := by rfl

/-- Pointwise evaluation equation for `transientEstimator`. -/
@[simp, grind =] lemma transientEstimator_apply {X : Type*} (K : ℕ) (R : X → ℝ) (η T : ℝ)
    (x : Fin K → ℝ → X) :
    transientEstimator K R η T x =
      (η * K)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (x k t) := by rfl

private lemma tendsto_cesaro_integral_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T)
    (hf_lim : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, f s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf_lim (ε / 2) (half_pos hε)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let C₀ : ℝ := |∫ s in (0 : ℝ)..M, (f s - L)|
  refine ⟨max (M + 1) (2 * C₀ / ε + 1), fun T hT ↦ ?_⟩
  have hMT : M < T := by linarith [le_trans (le_max_left _ _) hT]
  have hT_pos : 0 < T := hM_nn.trans_lt hMT
  have hT_bd : 2 * C₀ / ε < T := by linarith [le_trans (le_max_right _ _) hT]
  have hsplit : ∫ s in (0 : ℝ)..T, (f s - L) =
      (∫ s in (0 : ℝ)..M, (f s - L)) + ∫ s in M..T, (f s - L) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hf_int M hM_nn).sub intervalIntegrable_const)
      (((hf_int T hT_pos.le).mono_set
        (by rw [Set.uIcc_of_le hMT.le, Set.uIcc_of_le hT_pos.le]
            exact Set.Icc_subset_Icc_left hM_nn)).sub
        intervalIntegrable_const)).symm
  have hdiff : T⁻¹ * (∫ s in (0 : ℝ)..T, f s) - L = T⁻¹ * ∫ s in (0 : ℝ)..T, (f s - L) := by
    rw [intervalIntegral.integral_sub (hf_int T hT_pos.le) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hT_pos.ne']
  have htail : |∫ s in M..T, (f s - L)| ≤ (ε / 2) * (T - M) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := M) (b := T)
      (f := fun s ↦ f s - L) (C := ε / 2) fun s hs ↦ by
        rw [Set.uIoc_of_le hMT.le] at hs
        have hdist := hM₀ s ((le_max_left M₀ 0).trans hs.1.le)
        rw [Real.dist_eq] at hdist
        rw [Real.norm_eq_abs]
        exact hdist.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hMT.le)] at hbd
    exact hbd
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  calc T⁻¹ * |∫ s in (0 : ℝ)..T, (f s - L)|
      ≤ T⁻¹ * (C₀ + (ε / 2) * (T - M)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT_pos.le)
        rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add le_rfl htail)
    _ ≤ T⁻¹ * (C₀ + (ε / 2) * T) := by
        gcongr; linarith
    _ = C₀ / T + ε / 2 := by field_simp [hT_pos.ne']
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_left ?_ (ε / 2)
        rw [div_lt_iff₀ hT_pos]
        have hmul : (ε / 2) * (2 * C₀ / ε) < (ε / 2) * T :=
          mul_lt_mul_of_pos_left hT_bd (half_pos hε)
        simpa only [show (ε / 2) * (2 * C₀ / ε) = C₀ by field_simp [hε.ne']] using hmul
    _ = ε := add_halves ε

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction_on with
  | empty => simp [tendsto_const_nhds]
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_inv_mul_variance_add_of_martingale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y B M : ℝ → Ω → ℝ} {v : ℝ}
    (hY_eq : ∀ᶠ T in atTop, Y T =ᵐ[P] fun ω ↦ B T ω + M T ω)
    (hB_mem : ∀ᶠ T in atTop, MemLp (B T) 2 P)
    (hB_lim : Tendsto (fun T ↦ T⁻¹ * ∫ ω, (B T ω) ^ 2 ∂P) atTop (𝓝 0))
    (hM_mem : ∀ᶠ T in atTop, MemLp (M T) 2 P)
    (hM_zero : ∀ᶠ T in atTop, ∫ ω, M T ω ∂P = 0)
    (hM_lim : Tendsto (fun T ↦ T⁻¹ * ∫ ω, (M T ω) ^ 2 ∂P) atTop (𝓝 v)) :
    Tendsto (fun T ↦ T⁻¹ * variance (Y T) P) atTop (𝓝 v) := by
  have hvarB : Tendsto (fun T ↦ T⁻¹ * variance (B T) P) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hB_lim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (inv_nonneg.mpr hT) (variance_nonneg _ _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ), hB_mem] with T hT hBm
      exact mul_le_mul_of_nonneg_left (variance_le_expectation_sq hBm.aestronglyMeasurable)
        (inv_nonneg.mpr hT)
  have hvarM : Tendsto (fun T ↦ T⁻¹ * variance (M T) P) atTop (𝓝 v) := by
    refine hM_lim.congr' ?_
    filter_upwards [hM_mem, hM_zero] with T hMm hMz
    rw [variance_of_integral_eq_zero hMm.aemeasurable hMz]
  have hcov : Tendsto (fun T ↦ T⁻¹ * cov[B T, M T; P]) atTop (𝓝 0) := by
    have hcov_sq : ∀ᶠ T in atTop,
        (T⁻¹ * cov[B T, M T; P]) ^ 2 ≤
          (T⁻¹ * variance (B T) P) * (T⁻¹ * variance (M T) P) := by
      filter_upwards [hB_mem, hM_mem] with T hBm hMm
      let Bc : Ω → ℝ := fun ω ↦ B T ω - ∫ ω', B T ω' ∂P
      let Mc : Ω → ℝ := fun ω ↦ M T ω - ∫ ω', M T ω' ∂P
      have hBc : MemLp Bc 2 P := hBm.sub (memLp_const _)
      have hMc : MemLp Mc 2 P := hMm.sub (memLp_const _)
      have hcov_in : cov[B T, M T; P] = ⟪hBc.toLp Bc, hMc.toLp Mc⟫_ℝ := by
        change (∫ ω, Bc ω * Mc ω ∂P) = ⟪hBc.toLp Bc, hMc.toLp Mc⟫_ℝ
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hBc.coeFn_toLp, hMc.coeFn_toLp] with ω h1 h2
        simp [RCLike.inner_apply, h1, h2, mul_comm]
      have hB_sq : ‖hBc.toLp Bc‖ ^ 2 = variance (B T) P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, variance_eq_integral hBm.aemeasurable]
        refine integral_congr_ae ?_
        filter_upwards [hBc.coeFn_toLp] with ω h1
        rw [h1, RCLike.inner_apply, conj_trivial, sq]
      have hM_sq : ‖hMc.toLp Mc‖ ^ 2 = variance (M T) P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, variance_eq_integral hMm.aemeasurable]
        refine integral_congr_ae ?_
        filter_upwards [hMc.coeFn_toLp] with ω h1
        rw [h1, RCLike.inner_apply, conj_trivial, sq]
      have hcs : cov[B T, M T; P] ^ 2 ≤ variance (B T) P * variance (M T) P := by
        rw [hcov_in, ← hB_sq, ← hM_sq, ← sq_abs ⟪hBc.toLp Bc, hMc.toLp Mc⟫_ℝ, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      calc (T⁻¹ * cov[B T, M T; P]) ^ 2 = (T⁻¹) ^ 2 * cov[B T, M T; P] ^ 2 := by ring
        _ ≤ (T⁻¹) ^ 2 * (variance (B T) P * variance (M T) P) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (T⁻¹ * variance (B T) P) * (T⁻¹ * variance (M T) P) := by ring
    have hprod_lim : Tendsto (fun T ↦ (T⁻¹ * variance (B T) P) * (T⁻¹ * variance (M T) P))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hvarB.mul hvarM
    have hsq_lim : Tendsto (fun T ↦ (T⁻¹ * cov[B T, M T; P]) ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hcov_sq hprod_lim
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  have hsum_lim : Tendsto (fun T ↦ T⁻¹ * variance (B T) P + 2 * (T⁻¹ * cov[B T, M T; P]) +
      T⁻¹ * variance (M T) P) atTop (𝓝 v) := by
    simpa only [mul_zero, zero_add] using (hvarB.add (hcov.const_mul 2)).add hvarM
  refine hsum_lim.congr' ?_
  filter_upwards [hY_eq, hB_mem, hM_mem] with T hYe hBm hMm
  rw [variance_congr hYe, variance_fun_add hBm hMm]
  ring

private lemma itoPoisson_integral_ae_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin m, IsFilteredPreBrownianReal ℱ (W j) P}
    {x : ℝ≥0 → Ω → Fin d → ℝ} {b₀ : (Fin d → ℝ) → Fin d → ℝ}
    {σ₀ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {R Φ : (Fin d → ℝ) → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hpoisson : ∀ z, -multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) Φ z = R z)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (x s ω)) (fun ω ↦ Φ (x 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) Φ (x s ω))
      (fun j s ω ↦ ((σ₀ (x s ω))ᵀ.mulVec (nemdGrad Φ (x s ω))) j)) :
    (fun ω ↦ ∫ s in (0 : ℝ)..T, R (x s.toNNReal ω)) =ᵐ[P]
      fun ω ↦ (Φ (x 0 ω) - Φ (x T.toNNReal ω)) +
        ∑ j : Fin m, (hW j).itoIntegral
          (fun s ω' ↦ ((σ₀ (x s ω'))ᵀ.mulVec (nemdGrad Φ (x s ω'))) j) T.toNNReal ω := by
  have ha_prod : Integrable (Function.uncurry fun s ω ↦
      multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) Φ (x s ω))
      ((timeMeasure T.toNNReal).prod P) :=
    (hΦ_ito.brownianIntegrable_drift.memLp_timeMeasure T.toNNReal).integrable one_le_two
  filter_upwards [hΦ_ito.ae_eq T.toNNReal, ha_prod.prod_left_ae] with ω hω _
  have hdrift : ∫ s in Set.Ioc 0 T.toNNReal,
      multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) Φ (x s ω) ∂nnvolume =
      -∫ s in (0 : ℝ)..T, R (x s.toNNReal ω) := by
    have heq : (fun s : ℝ≥0 ↦
        multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) Φ (x s ω)) =
        fun s ↦ -R (x s ω) := funext fun s ↦ by linarith [hpoisson (x s ω)]
    rw [heq, integral_Ioc_nnvolume_eq_intervalIntegral hT, intervalIntegral.integral_neg]
  rw [hdrift] at hω
  linarith

/-- **Asymptotic variance scaling of the transient estimator**:
for $K \ge 1$ mutually independent realizations solving $-\mathcal{L}_0 \Phi = R$
($\int R\,\mathrm{d}\pi = 0$),
$\lim_{T \to +\infty} \frac{1}{T} \mathbb{V}(\widehat{\alpha}_{T, K, \eta}) =
\frac{2}{K \eta^2} \int_{\mathcal{X}} R (-\mathcal{L}_0^{-1} R)\,\mathrm{d}\pi$. -/
theorem transientEstimator_asymptotic_variance {d m K : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hK : 0 < K) {η : ℝ} (hη : η ≠ 0)
    {ℱ : Fin K → Filtration ℝ≥0 mΩ} {W : Fin K → Fin m → ℝ≥0 → Ω → ℝ}
    {hW : ∀ k j, IsFilteredPreBrownianReal (ℱ k) (W k j) P}
    (hW_cont : ∀ k j, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k j s ω))
    (hW_orth : ∀ k, IsCrossOrthogonalBrownian (ℱ k) (W k) P (hW k))
    {x : Fin K → ℝ≥0 → Ω → Fin d → ℝ}
    {b₀ : (Fin d → ℝ) → Fin d → ℝ} {σ₀ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {R Φ : (Fin d → ℝ) → ℝ}
    (hR_center : ∫ z, R z ∂π = 0)
    (hΦ_c2 : ContDiff ℝ 2 Φ)
    (hpoisson : ∀ z, -multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) Φ z = R z)
    (hinv_sq : ∫ z, multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) (Φ ^ 2) z ∂π = 0)
    (hint_R : Integrable (fun z ↦ R z * Φ z) π)
    (hint_sq : Integrable (fun z ↦ nemdSqNorm ((σ₀ z)ᵀ.mulVec (nemdGrad Φ z))) π)
    (hΦ_ito : ∀ k : Fin K, IsMultiItoProcess (ℱ k) (W k) P (hW k) (fun s ω ↦ Φ (x k s ω))
      (fun ω ↦ Φ (x k 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) Φ (x k s ω))
      (fun j s ω ↦ ((σ₀ (x k s ω))ᵀ.mulVec (nemdGrad Φ (x k s ω))) j))
    (hbdry_lim : ∀ k : Fin K,
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ ω, (Φ (x k 0 ω) - Φ (x k T.toNNReal ω)) ^ 2 ∂P) atTop (𝓝 0))
    (hvar_lim : ∀ k : Fin K,
      Tendsto (fun s : ℝ ↦
        ∫ ω, nemdSqNorm ((σ₀ (x k s.toNNReal ω))ᵀ.mulVec (nemdGrad Φ (x k s.toNNReal ω))) ∂P)
        atTop (𝓝 (∫ z, nemdSqNorm ((σ₀ z)ᵀ.mulVec (nemdGrad Φ z)) ∂π)))
    (hind : ∀ T : ℝ, 0 < T → Set.Pairwise (Set.univ : Set (Fin K)) fun i j ↦
      (fun ω ↦ ∫ s in (0 : ℝ)..T, R (x i s.toNNReal ω)) ⟂ᵢ[P]
        (fun ω ↦ ∫ s in (0 : ℝ)..T, R (x j s.toNNReal ω))) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * variance
        (fun ω ↦ transientEstimator K R η T (fun k t ↦ x k t.toNNReal ω)) P)
      atTop (𝓝 ((2 / (K * η ^ 2)) * ∫ z, R z * Φ z ∂π)) := by
  have hpoisson_c : ∀ z, -multivariateDiffusionGenerator b₀ (nemdDiffusionCov σ₀) Φ z =
      R z - ∫ y, R y ∂π := fun z ↦ by rw [hR_center, sub_zero, hpoisson z]
  have hint_R_c : Integrable (fun z ↦ (R z - ∫ y, R y ∂π) * Φ z) π := by
    simpa only [hR_center, sub_zero] using hint_R
  have hvar_id : 2 * ∫ z, R z * Φ z ∂π =
      ∫ z, nemdSqNorm ((σ₀ z)ᵀ.mulVec (nemdGrad Φ z)) ∂π := by
    simpa only [hR_center, sub_zero] using
      nemdAsymptoticVar_centered_eq_integral_sqNorm hΦ_c2 hpoisson_c hinv_sq hint_R_c hint_sq
  let v : ℝ := ∫ z, nemdSqNorm ((σ₀ z)ᵀ.mulVec (nemdGrad Φ z)) ∂π
  let Z : Fin K → ℝ → Ω → ℝ := fun k T ω ↦ ∫ s in (0 : ℝ)..T, R (x k s.toNNReal ω)
  let B : Fin K → ℝ → Ω → ℝ := fun k T ω ↦ Φ (x k 0 ω) - Φ (x k T.toNNReal ω)
  let M : Fin K → ℝ → Ω → ℝ := fun k T ω ↦ ∑ j : Fin m,
    (hW k j).itoIntegral (fun s ω' ↦ ((σ₀ (x k s ω'))ᵀ.mulVec (nemdGrad Φ (x k s ω'))) j)
      T.toNNReal ω
  have hk_Z_mem (k : Fin K) (T : ℝ) (hT : 0 ≤ T) : MemLp (Z k T) 2 P := by
    have hB : MemLp (B k T) 2 P := ((hΦ_ito k).memLp_X 0).sub ((hΦ_ito k).memLp_X T.toNNReal)
    have hM : MemLp (M k T) 2 P := memLp_finsetSum Finset.univ fun j _ ↦
      (hW k j).memLp_itoIntegral (hW_cont k j) ((hΦ_ito k).brownianIntegrable_diff j) T.toNNReal
    exact (hB.add hM).ae_eq (itoPoisson_integral_ae_eq hT hpoisson (hΦ_ito k)).symm
  have hk_lim (k : Fin K) : Tendsto (fun T : ℝ ↦ T⁻¹ * variance (Z k T) P) atTop (𝓝 v) := by
    have hY_eq : ∀ᶠ T in atTop, Z k T =ᵐ[P] fun ω ↦ B k T ω + M k T ω := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact itoPoisson_integral_ae_eq hT hpoisson (hΦ_ito k)
    have hB_mem : ∀ᶠ T in atTop, MemLp (B k T) 2 P :=
      Eventually.of_forall fun T ↦ ((hΦ_ito k).memLp_X 0).sub ((hΦ_ito k).memLp_X T.toNNReal)
    have hM_mem : ∀ᶠ T in atTop, MemLp (M k T) 2 P :=
      Eventually.of_forall fun T ↦ memLp_finsetSum Finset.univ fun j _ ↦
        (hW k j).memLp_itoIntegral (hW_cont k j) ((hΦ_ito k).brownianIntegrable_diff j) T.toNNReal
    have hM_zero : ∀ᶠ T in atTop, ∫ ω, M k T ω ∂P = 0 := by
      refine Eventually.of_forall fun T ↦ ?_
      dsimp only [M]
      rw [integral_finsetSum Finset.univ fun j _ ↦
        ((hW k j).memLp_itoIntegral (hW_cont k j)
          ((hΦ_ito k).brownianIntegrable_diff j) T.toNNReal).integrable one_le_two]
      exact Finset.sum_eq_zero fun j _ ↦
        (hW k j).integral_itoIntegral_eq_zero (hW_cont k j)
          ((hΦ_ito k).brownianIntegrable_diff j) T.toNNReal
    let g_fn : ℝ → ℝ := fun s ↦
      ∫ ω, nemdSqNorm ((σ₀ (x k s.toNNReal ω))ᵀ.mulVec (nemdGrad Φ (x k s.toNNReal ω))) ∂P
    have hg_int (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable g_fn volume 0 T := by
      have hprod : Integrable (fun p : ℝ≥0 × Ω ↦
          nemdSqNorm ((σ₀ (x k p.1 p.2))ᵀ.mulVec (nemdGrad Φ (x k p.1 p.2))))
          ((timeMeasure T.toNNReal).prod P) := by
        simp_rw [nemdSqNorm_apply]
        exact integrable_finsetSum Finset.univ fun j _ ↦
          (((hΦ_ito k).brownianIntegrable_diff j).memLp_timeMeasure T.toNNReal).integrable_sq
      have htime : Integrable (fun s : ℝ≥0 ↦
          ∫ ω, nemdSqNorm ((σ₀ (x k s ω))ᵀ.mulVec (nemdGrad Φ (x k s ω))) ∂P)
          (timeMeasure T.toNNReal) := hprod.integral_prod_left
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn,
        ← map_coe_timeMeasure_eq hT]
      refine NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr ?_
      simpa only [g_fn, Function.comp_def, Real.toNNReal_coe] using htime
    have hM_lim : Tendsto (fun T ↦ T⁻¹ * ∫ ω, (M k T ω) ^ 2 ∂P) atTop (𝓝 v) := by
      have hces := tendsto_cesaro_integral_of_tendsto hg_int (hvar_lim k)
      refine hces.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      congr 1
      have hito := integral_sum_itoIntegral_sq (hW_cont k) (hW_orth k)
        (hΦ_ito k).brownianIntegrable_diff T.toNNReal
      dsimp only [M]
      rw [hito]
      simp_rw [← nemdSqNorm_apply]
      have hprod : Integrable (fun p : ℝ≥0 × Ω ↦
          nemdSqNorm ((σ₀ (x k p.1 p.2))ᵀ.mulVec (nemdGrad Φ (x k p.1 p.2))))
          ((timeMeasure T.toNNReal).prod P) := by
        simp_rw [nemdSqNorm_apply]
        exact integrable_finsetSum Finset.univ fun j _ ↦
          (((hΦ_ito k).brownianIntegrable_diff j).memLp_timeMeasure T.toNNReal).integrable_sq
      rw [integral_prod _ hprod]
      dsimp only [g_fn]
      rw [timeMeasure_eq_nnvolume_restrict, integral_Ioc_nnvolume_eq_intervalIntegral hT]
    exact tendsto_inv_mul_variance_add_of_martingale hY_eq hB_mem (hbdry_lim k)
      hM_mem hM_zero hM_lim
  have hsum_lim : Tendsto (fun T : ℝ ↦
      ((η * K)⁻¹ ^ 2) * ∑ k : Fin K, T⁻¹ * variance (Z k T) P)
      atTop (𝓝 ((2 / (K * η ^ 2)) * ∫ z, R z * Φ z ∂π)) := by
    have hfin := (tendsto_sum_finset Finset.univ fun k _ ↦ hk_lim k).const_mul ((η * K)⁻¹ ^ 2)
    have heq : (η * K)⁻¹ ^ 2 * ∑ _k : Fin K, v = (2 / (K * η ^ 2)) * ∫ z, R z * Φ z ∂π := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      dsimp only [v]
      rw [← hvar_id]
      field_simp [hKne, hη]
    rwa [heq] at hfin
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hfun : (fun ω ↦ transientEstimator K R η T (fun k t ↦ x k t.toNNReal ω)) =
      fun ω ↦ (η * K)⁻¹ * (∑ k : Fin K, Z k T) ω := by
    ext ω
    simp [transientEstimator_apply, Z]
  rw [hfun, variance_const_mul,
    IndepFun.variance_sum (fun k _ ↦ hk_Z_mem k T hT.le) fun i _ j _ hij ↦
      hind T hT (Set.mem_univ i) (Set.mem_univ j) hij]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Coupled transient subtraction estimator**:
$\widehat{\alpha}_{T, K, \eta}^{\mathrm{sub}} = \frac{1}{\eta K} \sum_{k=1}^K \int_0^T
\bigl[R(x_t^{\eta, k}) - R(y_t^{0, k})\bigr]\,\mathrm{d}t$. -/
noncomputable def coupledTransientEstimator {X : Type*} (K : ℕ) (R : X → ℝ) (η T : ℝ)
    (x y : Fin K → ℝ → X) : ℝ :=
  (η * K)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, (R (x k t) - R (y k t))

/-- Function-level definitional equation for `coupledTransientEstimator`. -/
lemma coupledTransientEstimator_def {X : Type*} (K : ℕ) (R : X → ℝ) (η T : ℝ) :
    coupledTransientEstimator K R η T =
      fun x y ↦ (η * K)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, (R (x k t) - R (y k t)) := by rfl

/-- Pointwise evaluation equation for `coupledTransientEstimator`. -/
@[simp, grind =] lemma coupledTransientEstimator_apply {X : Type*} (K : ℕ) (R : X → ℝ)
    (η T : ℝ) (x y : Fin K → ℝ → X) :
    coupledTransientEstimator K R η T x y =
      (η * K)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, (R (x k t) - R (y k t)) := by rfl

/-- **Control variate mean-zero property**: when $y_0^0 \sim \pi$ evolves under a
$\pi$-invariant Markov semigroup, $\mathbb{E}[R(y_t^0)] = 0$ for all $t \ge 0$. -/
theorem coupledTransientEstimator_controlVariate_mean_zero {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {π : Measure X} [IsProbabilityMeasure π]
    {P₀ : ℝ → Kernel X X} {y : ℝ → Ω → X} (hY : IsMarkovTwoTimeProcess P P₀ y)
    (hinit : P.map (y 0) = π) (hinv : ∀ t : ℝ, 0 ≤ t → (P₀ t).Invariant π)
    {R : X → ℝ} (hR_meas : Measurable R) (hR_bdd : ∃ M_R, ∀ z, |R z| ≤ M_R)
    (hR_zero : ∫ z, R z ∂π = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, R (y t ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hy0_meas : Measurable (y 0) := hY.measurable_at 0
  have h1_bdd : ∃ M, ∀ z : X, |(1 : ℝ)| ≤ M := ⟨1, fun _ ↦ by norm_num⟩
  have hdis := hY.two_time_integral le_rfl ht measurable_const h1_bdd hR_meas hR_bdd
  simp only [one_mul, sub_zero] at hdis
  have hmap : ∫ ω, (P₀ t).integralOp R (y 0 ω) ∂P = ∫ z, (P₀ t).integralOp R z ∂π := by
    have hm := integral_map hy0_meas.aemeasurable
      ((P₀ t).measurable_integralOp hR_meas).aestronglyMeasurable (μ := P)
    rw [hinit] at hm
    exact hm.symm
  obtain ⟨M_R, hMR⟩ := hR_bdd
  rw [hdis]
  simp_rw [← Kernel.integralOp_apply]
  rw [hmap, Kernel.integral_integralOp_eq_of_invariant (hinv t ht) hR_meas hMR, hR_zero]

/-- **Unbiasedness of `coupledTransientEstimator` relative to `transientEstimator`**:
when $\mathbb{E}[R(y_t^{0, k})] = 0$ for all $t \in (0, T]$ and $k$,
$\mathbb{E}[\widehat{\alpha}_{T, K, \eta}^{\mathrm{sub}}] =
\mathbb{E}[\widehat{\alpha}_{T, K, \eta}]$. -/
theorem coupledTransientEstimator_unbiased_eq {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} {R : X → ℝ}
    {x y : Fin K → ℝ → Ω → X} {η T : ℝ} (hT : 0 ≤ T)
    (hx_int : ∀ k : Fin K, Integrable (Function.uncurry fun s ω ↦ R (x k s ω))
      ((volume.restrict (Set.Ioc 0 T)).prod P))
    (hy_int : ∀ k : Fin K, Integrable (Function.uncurry fun s ω ↦ R (y k s ω))
      ((volume.restrict (Set.Ioc 0 T)).prod P))
    (hmean0 : ∀ k : Fin K, ∀ s ∈ Set.Ioc (0 : ℝ) T, ∫ ω, R (y k s ω) ∂P = 0) :
    ∫ ω, coupledTransientEstimator K R η T (fun k s ↦ x k s ω) (fun k s ↦ y k s ω) ∂P =
      ∫ ω, transientEstimator K R η T (fun k s ↦ x k s ω) ∂P := by
  have hsub_ae : (fun ω ↦ coupledTransientEstimator K R η T (fun k s ↦ x k s ω)
        (fun k s ↦ y k s ω)) =ᵐ[P]
      fun ω ↦ transientEstimator K R η T (fun k s ↦ x k s ω) -
        (η * K)⁻¹ * ∑ k : Fin K, (∫ s in (0 : ℝ)..T, R (y k s ω)) := by
    have hprod_ae : ∀ᵐ ω ∂P, ∀ k : Fin K,
        IntegrableOn (fun s ↦ R (x k s ω)) (Set.Ioc 0 T) ∧
          IntegrableOn (fun s ↦ R (y k s ω)) (Set.Ioc 0 T) := by
      rw [ae_all_iff]
      intro k
      exact (hx_int k).prod_left_ae.and (hy_int k).prod_left_ae
    filter_upwards [hprod_ae] with ω hω
    simp only [coupledTransientEstimator_apply, transientEstimator_apply]
    have hsum : ∑ k : Fin K, ∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω)) =
        (∑ k : Fin K, ∫ s in (0 : ℝ)..T, R (x k s ω)) -
          ∑ k : Fin K, ∫ s in (0 : ℝ)..T, R (y k s ω) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hω k).1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hω k).2)
    rw [hsum, mul_sub]
  have hx_sum_int : Integrable
      (fun ω ↦ transientEstimator K R η T (fun k s ↦ x k s ω)) P := by
    simp only [transientEstimator_apply]
    exact (integrable_finsetSum Finset.univ fun k _ ↦ by
      simp_rw [intervalIntegral.integral_of_le hT]
      exact (hx_int k).integral_prod_right).const_mul _
  have hy_sum_int : Integrable
      (fun ω ↦ (η * K)⁻¹ * ∑ k : Fin K, (∫ s in (0 : ℝ)..T, R (y k s ω))) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ by
      simp_rw [intervalIntegral.integral_of_le hT]
      exact (hy_int k).integral_prod_right).const_mul _
  have hy_zero : ∫ ω, (η * K)⁻¹ * ∑ k : Fin K, (∫ s in (0 : ℝ)..T, R (y k s ω)) ∂P = 0 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ by
      simp_rw [intervalIntegral.integral_of_le hT]
      exact (hy_int k).integral_prod_right]
    have hzero_k : ∀ k : Fin K, ∫ ω, (∫ s in (0 : ℝ)..T, R (y k s ω)) ∂P = 0 := fun k ↦ by
      simp_rw [intervalIntegral.integral_of_le hT]
      have hfub : ∫ ω, (∫ s in Set.Ioc 0 T, R (y k s ω)) ∂P =
          ∫ s in Set.Ioc 0 T, (∫ ω, R (y k s ω) ∂P) :=
        (integral_prod_symm _ (hy_int k)).symm.trans (integral_prod _ (hy_int k))
      rw [hfub]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hmean0 k s hs
    simp [hzero_k]
  rw [integral_congr_ae hsub_ae, integral_sub hx_sum_int hy_sum_int, hy_zero, sub_zero]

/-- **Synchronous coupling exponential contraction for identical reference dynamics**:
when $x_t^\eta$ and $y_t^0$ evolve under the same $C_m$-strongly contractive drift $b_0$
and constant diffusion $\sigma_0$ driven by the same Brownian motion with initial pushforward
$x_0^\eta = \Phi_\eta(y_0^0) = y_0^0 + \eta \varphi_1(y_0^0)$,
$\|x_t^\eta - y_t^0\|^2 \le \eta^2 e^{-C_m t} \|\varphi_1(y_0^0)\|^2$ simultaneously for all
$t \ge 0$ a.s. -/
theorem coupledTransientSynchronous_sqNorm_le {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin m, IsFilteredPreBrownianReal ℱ (W j) P}
    {x y : ℝ≥0 → Ω → Fin d → ℝ} {b₀ : (Fin d → ℝ) → Fin d → ℝ}
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (φ₁ : (Fin d → ℝ) → Fin d → ℝ) {C_m η : ℝ}
    (hm : 0 < C_m) (hb₀_cont : Continuous b₀)
    (hx_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ x t ω))
    (hy_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ y t ω))
    (hx_init : ∀ ω, x 0 ω = transientPushforward φ₁ η (y 0 ω))
    (hx_ito : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW
      (fun s ω ↦ x s ω i) (fun ω ↦ x 0 ω i) (fun s ω ↦ b₀ (x s ω) i) (fun j _ _ ↦ σ₀ i j))
    (hy_ito : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW
      (fun s ω ↦ y s ω i) (fun ω ↦ y 0 ω i) (fun s ω ↦ b₀ (y s ω) i) (fun j _ _ ↦ σ₀ i j))
    (hcontr : ∀ u v : Fin d → ℝ,
      dotProduct (u - v) (b₀ u - b₀ v) ≤ -C_m * nemdSqNorm (u - v)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      nemdSqNorm (x t.toNNReal ω - y t.toNNReal ω) ≤
        η ^ 2 * Real.exp (-C_m * t) * nemdSqNorm (φ₁ (y 0 ω)) := by
  have hsync := synchronousCoupling_isMultiItoProcess_diff σ₀ (C_f := 0) (η := 0) hm hb₀_cont
    hb₀_cont hx_cont hy_cont hx_ito hy_ito hcontr (fun u ↦ by simp [nemdSqNorm_apply])
  filter_upwards [hsync] with ω hω t ht
  have h0 : x 0 ω - y 0 ω = η • φ₁ (y 0 ω) := by
    rw [hx_init ω, transientPushforward_apply, add_sub_cancel_left]
  have hsq0 : nemdSqNorm (x 0 ω - y 0 ω) = η ^ 2 * nemdSqNorm (φ₁ (y 0 ω)) := by
    rw [h0]
    simp only [nemdSqNorm_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hmain := hω t ht
  simp only [zero_pow two_ne_zero, zero_mul, zero_div] at hmain
  rw [hsq0] at hmain
  linarith

/-- **Uniform-in-$\eta$ and uniform-in-$T$ pathwise and variance bounds for
`coupledTransientEstimator`**:
under synchronous exponential contraction `nemdSqNorm (x k s ω - y k s ω) ≤ η² exp(-C_m s) C₀²`
and `L_R`-Lipschitz observable `R`:
1. Pathwise a.s. bound `≤ (2 L_R C₀ / C_m) (1 - exp(-C_m T / 2)) ≤ 2 L_R C₀ / C_m`
   uniformly in $\eta \ne 0$, $T \ge 0$, and $K \ge 1$.
2. Variance bound `≤ (2 L_R C₀ / C_m)²`, and `≤ (2 L_R C₀ / C_m)² / K` when the $K$ coupled
   pairs are mutually independent. -/
theorem coupledTransientEstimator_uniform_variance_le {d K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hK : 0 < K)
    {R : (Fin d → ℝ) → ℝ} {x y : Fin K → ℝ → Ω → Fin d → ℝ}
    {η T C_m C₀ L_R : ℝ} (hη : η ≠ 0) (hT : 0 ≤ T) (hm : 0 < C_m) (hC₀ : 0 ≤ C₀)
    (hLR : 0 ≤ L_R)
    (hLip : ∀ u v : Fin d → ℝ, |R u - R v| ^ 2 ≤ L_R ^ 2 * nemdSqNorm (u - v))
    (hk_meas : ∀ k : Fin K, AEStronglyMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..T,
      (R (x k s ω) - R (y k s ω))) P)
    (hbd_ae : ∀ᵐ ω ∂P, ∀ k : Fin K,
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        nemdSqNorm (x k s ω - y k s ω) ≤ η ^ 2 * Real.exp (-C_m * s) * C₀ ^ 2) ∧
      IntervalIntegrable (fun s ↦ R (x k s ω) - R (y k s ω)) volume 0 T) :
    (∀ᵐ ω ∂P, |coupledTransientEstimator K R η T (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)| ≤
        (2 * L_R * C₀ / C_m) * (1 - Real.exp (-(C_m / 2) * T)) ∧
      |coupledTransientEstimator K R η T (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)| ≤
        2 * L_R * C₀ / C_m) ∧
    variance (fun ω ↦ coupledTransientEstimator K R η T
        (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) P ≤
      (2 * L_R * C₀ / C_m) ^ 2 ∧
    ((Set.Pairwise (Set.univ : Set (Fin K)) fun i j ↦
        (fun ω ↦ ∫ s in (0 : ℝ)..T, (R (x i s ω) - R (y i s ω))) ⟂ᵢ[P]
          (fun ω ↦ ∫ s in (0 : ℝ)..T, (R (x j s ω) - R (y j s ω)))) →
      variance (fun ω ↦ coupledTransientEstimator K R η T
          (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) P ≤
        (2 * L_R * C₀ / C_m) ^ 2 / K) := by
  let B_T : ℝ := (2 * L_R * C₀ / C_m) * (1 - Real.exp (-(C_m / 2) * T))
  let B_inf : ℝ := 2 * L_R * C₀ / C_m
  have hB_le : B_T ≤ B_inf := by
    have hexp_le : 1 - Real.exp (-(C_m / 2) * T) ≤ 1 := by linarith [Real.exp_pos (-(C_m / 2) * T)]
    exact mul_le_of_le_one_right (by positivity) hexp_le
  have hZ_pt : ∀ᵐ ω ∂P, ∀ k : Fin K,
      |∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω))| ≤ |η| * B_T := by
    filter_upwards [hbd_ae] with ω hω k
    have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) T,
        |R (x k s ω) - R (y k s ω)| ≤ L_R * C₀ * |η| * Real.exp (-(C_m / 2) * s) := by
      intro s hs
      have hsq : |R (x k s ω) - R (y k s ω)| ^ 2 ≤
          (L_R * C₀ * |η| * Real.exp (-(C_m / 2) * s)) ^ 2 := by
        have h1 := hLip (x k s ω) (y k s ω)
        have h2 := mul_le_mul_of_nonneg_left ((hω k).1 s hs) (sq_nonneg L_R)
        have hexp : Real.exp (-C_m * s) = (Real.exp (-(C_m / 2) * s)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hexp] at h2
        exact h1.trans (h2.trans_eq (by rw [← sq_abs η]; ring))
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hdom_int : IntervalIntegrable
        (fun s ↦ L_R * C₀ * |η| * Real.exp (-(C_m / 2) * s)) volume 0 T :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s ↦ R (x k s ω) - R (y k s ω)) hT
    have hmono := intervalIntegral.integral_mono_on hT (hω k).2.norm hdom_int fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using hpt_s s hs
    have hint_exp : ∫ s in (0 : ℝ)..T, L_R * C₀ * |η| * Real.exp (-(C_m / 2) * s) =
        |η| * B_T := by
      rw [intervalIntegral.integral_const_mul]
      have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun r ↦ -(2 / C_m) * Real.exp (-(C_m / 2) * r))
            (Real.exp (-(C_m / 2) * s)) s := fun s _ ↦ by
        have h1 := ((hasDerivAt_id' s).const_mul (-(C_m / 2))).exp.const_mul (-(2 / C_m))
        convert h1 using 1; field_simp [hm.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
      simp only [mul_zero, Real.exp_zero, mul_one]
      dsimp only [B_T]
      field_simp [hm.ne']; ring
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (hmono.trans_eq hint_exp)
  have hpt : ∀ᵐ ω ∂P,
      |coupledTransientEstimator K R η T (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)| ≤ B_T ∧
      |coupledTransientEstimator K R η T (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)| ≤ B_inf := by
    filter_upwards [hZ_pt] with ω hω
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hKabs : |(K : ℝ)| = (K : ℝ) := abs_of_nonneg (Nat.cast_nonneg K)
    have hsum_bd : |coupledTransientEstimator K R η T
        (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)| ≤ B_T := by
      rw [coupledTransientEstimator_apply, abs_mul, abs_inv, abs_mul, hKabs]
      calc (|η| * (K : ℝ))⁻¹ * |∑ k : Fin K, ∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω))|
          ≤ (|η| * (K : ℝ))⁻¹ * ∑ k : Fin K, |∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (|η| * (K : ℝ))⁻¹ * ∑ _k : Fin K, (|η| * B_T) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hω k) (by positivity)
        _ = B_T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [abs_ne_zero.mpr hη, hKne]
    exact ⟨hsum_bd, hsum_bd.trans hB_le⟩
  have hmeas_est : AEStronglyMeasurable (fun ω ↦ coupledTransientEstimator K R η T
      (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) P := by
    simp only [coupledTransientEstimator_apply]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ hk_meas k).const_mul _
  have hmem_est : MemLp (fun ω ↦ coupledTransientEstimator K R η T
      (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) 2 P :=
    MemLp.of_bound hmeas_est B_inf
      (hpt.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω.2)
  have hvar1 : variance (fun ω ↦ coupledTransientEstimator K R η T
      (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) P ≤ B_inf ^ 2 := by
    have h1 := variance_le_expectation_sq hmeas_est
    have h2 : ∫ ω, (coupledTransientEstimator K R η T
        (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) ^ 2 ∂P ≤ B_inf ^ 2 :=
      calc ∫ ω, (coupledTransientEstimator K R η T
            (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) ^ 2 ∂P
          ≤ ∫ _ω, B_inf ^ 2 ∂P := integral_mono_ae hmem_est.integrable_sq (integrable_const _)
            (hpt.mono fun ω hω ↦ by
              dsimp only
              rw [← sq_abs (coupledTransientEstimator K R η T _ _)]
              exact pow_le_pow_left₀ (abs_nonneg _) hω.2 2)
        _ = B_inf ^ 2 := by simp [integral_const, probReal_univ]
    exact h1.trans h2
  refine ⟨hpt, hvar1, fun hind ↦ ?_⟩
  let Z : Fin K → Ω → ℝ := fun k ω ↦ ∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω))
  have hZ_mem (k : Fin K) : MemLp (Z k) 2 P :=
    MemLp.of_bound (hk_meas k) (|η| * B_T)
      (hZ_pt.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω k)
  have hZ_var (k : Fin K) : variance (Z k) P ≤ (|η| * B_inf) ^ 2 := by
    have h1 := variance_le_expectation_sq (hk_meas k)
    have h2 : ∫ ω, (Z k ω) ^ 2 ∂P ≤ (|η| * B_inf) ^ 2 :=
      calc ∫ ω, (Z k ω) ^ 2 ∂P ≤ ∫ _ω, (|η| * B_inf) ^ 2 ∂P :=
            integral_mono_ae (hZ_mem k).integrable_sq (integrable_const _)
              (hZ_pt.mono fun ω hω ↦ by
                dsimp only
                rw [← sq_abs (Z k ω)]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((hω k).trans (mul_le_mul_of_nonneg_left hB_le (abs_nonneg η))) 2)
        _ = (|η| * B_inf) ^ 2 := by simp [integral_const, probReal_univ]
    exact h1.trans h2
  have heq_fun : (fun ω ↦ coupledTransientEstimator K R η T
      (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) =
      fun ω ↦ (η * K)⁻¹ * (∑ k : Fin K, Z k) ω := by
    ext ω
    simp [coupledTransientEstimator_apply, Z]
  rw [heq_fun, variance_const_mul,
    IndepFun.variance_sum (fun k _ ↦ hZ_mem k) fun i _ j _ hij ↦
      hind (Set.mem_univ i) (Set.mem_univ j) hij]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  calc (η * K)⁻¹ ^ 2 * ∑ k : Fin K, variance (Z k) P
      ≤ (η * K)⁻¹ ^ 2 * ∑ _k : Fin K, (|η| * B_inf) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hZ_var k) (sq_nonneg _)
    _ = B_inf ^ 2 / K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, sq_abs]
        field_simp [hη, hKne]

private lemma sq_intervalIntegral_le {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf1 : IntervalIntegrable f volume 0 T)
    (hf2 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume 0 T) :
    (∫ s in (0 : ℝ)..T, f s) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, (f s) ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  let I : ℝ := ∫ s in (0 : ℝ)..T, f s
  let c : ℝ := I / T
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, (f s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦ sq_nonneg _
  have hexp : (fun s ↦ (f s - c) ^ 2) = fun s ↦ ((f s) ^ 2 - 2 * c * f s) + c ^ 2 := by
    ext s; ring
  rw [hexp, intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * c)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at hnn
  have hmul := mul_nonneg hT_pos.le hnn
  have halg : T * (((∫ s in (0 : ℝ)..T, (f s) ^ 2) - 2 * c * I) + T * c ^ 2) =
      T * (∫ s in (0 : ℝ)..T, (f s) ^ 2) - I ^ 2 := by
    dsimp only [c]
    field_simp [hT_pos.ne']
    ring
  dsimp only [I] at halg ⊢
  linarith

/-- **General $L^2$-profile uniform-in-$\eta$ variance bound for `coupledTransientEstimator`**:
whenever $\mathbb{E}[\|x_s^{\eta, k} - y_s^{0, k}\|^2] \le (C |\eta|)^2 g(s)$
for a locally integrable separation profile $g(s)$ (covering both exponential contraction
and finite-horizon exponential separation $e^{2\lambda s}$), the variance of
$\widehat{\alpha}_{T, K, \eta}^{\mathrm{sub}}$ is uniformly bounded in $\eta \ne 0$. -/
theorem coupledTransientEstimator_variance_le_of_l2_separation {d K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hK : 0 < K)
    {R : (Fin d → ℝ) → ℝ} {x y : Fin K → ℝ → Ω → Fin d → ℝ}
    {η T C L_R : ℝ} (hη : η ≠ 0) (hT : 0 ≤ T)
    (g : ℝ → ℝ) (hg_int : IntervalIntegrable g volume 0 T)
    (hLip : ∀ u v : Fin d → ℝ, |R u - R v| ^ 2 ≤ L_R ^ 2 * nemdSqNorm (u - v))
    (hprod_int : ∀ k : Fin K, Integrable (Function.uncurry fun s ω ↦
      R (x k s ω) - R (y k s ω)) ((volume.restrict (Set.Ioc 0 T)).prod P))
    (hprod_sq : ∀ k : Fin K, Integrable (Function.uncurry fun s ω ↦
      (R (x k s ω) - R (y k s ω)) ^ 2) ((volume.restrict (Set.Ioc 0 T)).prod P))
    (hL2_int : ∀ k : Fin K, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun ω ↦ nemdSqNorm (x k s ω - y k s ω)) P)
    (hL2_sep : ∀ k : Fin K, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫ ω, nemdSqNorm (x k s ω - y k s ω) ∂P ≤ (C * |η|) ^ 2 * g s)
    (hind : Set.Pairwise (Set.univ : Set (Fin K)) fun i j ↦
      (fun ω ↦ ∫ s in (0 : ℝ)..T, (R (x i s ω) - R (y i s ω))) ⟂ᵢ[P]
        (fun ω ↦ ∫ s in (0 : ℝ)..T, (R (x j s ω) - R (y j s ω)))) :
    variance (fun ω ↦ coupledTransientEstimator K R η T
        (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) P ≤
      (T / K) * L_R ^ 2 * C ^ 2 * ∫ s in (0 : ℝ)..T, g s := by
  let Z : Fin K → Ω → ℝ := fun k ω ↦ ∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω))
  have hcs_ae (k : Fin K) : ∀ᵐ ω ∂P,
      (Z k ω) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω)) ^ 2 := by
    filter_upwards [(hprod_int k).prod_left_ae, (hprod_sq k).prod_left_ae] with ω h1 h2
    exact sq_intervalIntegral_le hT
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr h1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr h2)
  have hrhs_int (k : Fin K) : Integrable
      (fun ω ↦ T * ∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω)) ^ 2) P := by
    simp_rw [intervalIntegral.integral_of_le hT]
    exact (hprod_sq k).integral_prod_right.const_mul T
  have hZ_mem (k : Fin K) : MemLp (Z k) 2 P := by
    have hZ_meas : AEStronglyMeasurable (Z k) P := by
      simp_rw [Z, intervalIntegral.integral_of_le hT]
      exact (hprod_int k).integral_prod_right.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hZ_meas]
    exact (hrhs_int k).mono (hZ_meas.pow 2) ((hcs_ae k).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hT (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))]
      exact hω)
  have hZ_var (k : Fin K) :
      variance (Z k) P ≤ T * L_R ^ 2 * (C * |η|) ^ 2 * ∫ s in (0 : ℝ)..T, g s := by
    have h1 := variance_le_expectation_sq (hZ_mem k).aestronglyMeasurable
    have h2 : ∫ ω, (Z k ω) ^ 2 ∂P ≤
        T * ∫ ω, (∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω)) ^ 2) ∂P := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hZ_mem k).integrable_sq (hrhs_int k) (hcs_ae k)
    have hfub : ∫ ω, (∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω)) ^ 2) ∂P =
        ∫ s in (0 : ℝ)..T, ∫ ω, (R (x k s ω) - R (y k s ω)) ^ 2 ∂P := by
      simp_rw [intervalIntegral.integral_of_le hT]
      exact (integral_prod_symm _ (hprod_sq k)).symm.trans (integral_prod _ (hprod_sq k))
    have hs_int : IntervalIntegrable (fun s ↦ ∫ ω, (R (x k s ω) - R (y k s ω)) ^ 2 ∂P)
        volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact (hprod_sq k).integral_prod_left
    have h3 : ∫ s in (0 : ℝ)..T, ∫ ω, (R (x k s ω) - R (y k s ω)) ^ 2 ∂P ≤
        ∫ s in (0 : ℝ)..T, L_R ^ 2 * ((C * |η|) ^ 2 * g s) := by
      refine intervalIntegral.integral_mono_on hT hs_int ((hg_int.const_mul _).const_mul _)
        fun s hs ↦ ?_
      have h_omega : ∫ ω, (R (x k s ω) - R (y k s ω)) ^ 2 ∂P ≤
          L_R ^ 2 * ∫ ω, nemdSqNorm (x k s ω - y k s ω) ∂P := by
        by_cases hint : Integrable (fun ω ↦ (R (x k s ω) - R (y k s ω)) ^ 2) P
        · rw [← integral_const_mul]
          exact integral_mono hint ((hL2_int k s hs).const_mul _) fun ω ↦ by
            simpa only [← sq_abs (R (x k s ω) - R (y k s ω))] using hLip (x k s ω) (y k s ω)
        · rw [integral_undef hint]
          exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ nemdSqNorm_nonneg _)
      exact h_omega.trans (mul_le_mul_of_nonneg_left (hL2_sep k s hs) (sq_nonneg L_R))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
    calc variance (Z k) P ≤ ∫ ω, (Z k ω) ^ 2 ∂P := h1
      _ ≤ T * ∫ ω, (∫ s in (0 : ℝ)..T, (R (x k s ω) - R (y k s ω)) ^ 2) ∂P := h2
      _ = T * ∫ s in (0 : ℝ)..T, ∫ ω, (R (x k s ω) - R (y k s ω)) ^ 2 ∂P := by rw [hfub]
      _ ≤ T * (L_R ^ 2 * ((C * |η|) ^ 2 * ∫ s in (0 : ℝ)..T, g s)) :=
          mul_le_mul_of_nonneg_left h3 hT
      _ = T * L_R ^ 2 * (C * |η|) ^ 2 * ∫ s in (0 : ℝ)..T, g s := by ring
  have heq_fun : (fun ω ↦ coupledTransientEstimator K R η T
      (fun k s ↦ x k s ω) (fun k s ↦ y k s ω)) =
      fun ω ↦ (η * K)⁻¹ * (∑ k : Fin K, Z k) ω := by
    ext ω
    simp [coupledTransientEstimator_apply, Z]
  rw [heq_fun, variance_const_mul,
    IndepFun.variance_sum (fun k _ ↦ hZ_mem k) fun i _ j _ hij ↦
      hind (Set.mem_univ i) (Set.mem_univ j) hij]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  calc (η * K)⁻¹ ^ 2 * ∑ k : Fin K, variance (Z k) P
      ≤ (η * K)⁻¹ ^ 2 * ∑ _k : Fin K, (T * L_R ^ 2 * (C * |η|) ^ 2 * ∫ s in (0 : ℝ)..T, g s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hZ_var k) (sq_nonneg _)
    _ = (T / K) * L_R ^ 2 * C ^ 2 * ∫ s in (0 : ℝ)..T, g s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, sq_abs]
        field_simp [hη, hKne]

end TransientSubtraction

end Papers.arxiv_2605_10507
