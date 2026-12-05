module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.EKernelMoments
public import Papers.arxiv_2606_13234.FokkerPlanckOps
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.RegularityClasses
public import Papers.arxiv_2606_13234.SplittingSchemes
public import Papers.arxiv_2606_13234.SwitchingIntegrators

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Mollification, Null-Set Preservation, `C_c^∞` FTC, and Weighted Bounds for Splitting Kernels

Smooth compactly-supported mollification dominated by `lyapunovW`, Lebesgue null-set preservation
and dominated convergence for `eKernelPhase` / `eKernel`, uniform `C²` regularity, commutation
with `opE`, and one-step fundamental theorem of calculus for `eKernel` on `C_c^∞`, together with
uniform one-step `lyapunovW` bounds for `sKernel`, `eKernel`, and `bKernel` in A. Sharma,
*Switching Hamiltonian Monte Carlo for sampling from mixture distributions* (`arXiv:2606.13234v1`).

## Main declarations

* `Papers.arxiv_2606_13234.exists_smooth_compactSupport_approx`: smooth compactly-supported
  mollification of `lyapunovW`-dominated measurable observables with uniform `lyapunovW` domination
  and a.e. convergence.
* `Papers.arxiv_2606_13234.ae_eKernelPhase_null`, `ae_tendsto_markovStepOp_eKernel`: Lebesgue
  null-set preservation and dominated convergence for `eKernelPhase` and `eKernel`.
* `Papers.arxiv_2606_13234.contDiff_markovStepOp_eKernel_bounded`,
  `abs_eKernelPhase_sub_opE_le_of_bounded`, `markovStepOp_eKernel_opE_comm`,
  `markovStepOp_eKernel_sub_eq_integral`: uniform `C²` derivative bounds, generator commutation,
  and one-step integral identity for `eKernel` on `C_c^∞`.
* `Papers.arxiv_2606_13234.abs_markovStepOp_sKernel_le`, `abs_markovStepOp_eKernel_le`,
  `abs_markovStepOp_bKernel_le`: uniform one-step `lyapunovW` growth bounds for `sKernel`,
  `eKernel`, and `bKernel`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 5 (lines 1328–1369): smooth compactly-supported mollification with `1 + V` domination
  and a.e. convergence, plus semigroup regularity and weighted stability of the `S`, `E`, `B`
  substep kernels.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace ContDiff
  Convolution

namespace Papers.arxiv_2606_13234

variable {d m : ℕ}

/-! ### 1. Smooth Compactly-Supported Mollification with `lyapunovW` Domination -/

section Mollification

private lemma locallyIntegrable_of_le_lyapunovW {a b c M : ℝ}
    {h : PhaseSpace d → ℝ} (hm : Measurable h) (hbd : ∀ p, |h p| ≤ M * lyapunovW a b c p) :
    LocallyIntegrable h volume := by
  have hcont : LocallyIntegrable (fun p : PhaseSpace d ↦ M * lyapunovW a b c p) volume :=
    (continuous_const.mul (continuous_lyapunovW a b c)).locallyIntegrable
  intro x
  obtain ⟨s, hs, hint⟩ := hcont x
  exact ⟨s, hs, hint.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hbd p)⟩

/-- Smooth compactly-supported mollification with uniform `lyapunovW` domination and a.e.
convergence for any measurable observable dominated by `M * lyapunovW a b c`. -/
theorem exists_smooth_compactSupport_approx {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) {M : ℝ} (hM : 0 ≤ M) {g : RegimeState d m → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ z, |g z| ≤ M * lyapunovW a b c z.1) :
    ∃ C_mol : ℝ, 0 ≤ C_mol ∧ ∃ f : ℕ → RegimeState d m → ℝ,
      (∀ n i, ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ f n (p, i)) ∧
        HasCompactSupport (fun p ↦ f n (p, i))) ∧
      (∀ n z, |f n z| ≤ C_mol * M * lyapunovW a b c z.1) ∧
      (∀ i : Fin m, ∀ᵐ p : PhaseSpace d ∂volume,
        Tendsto (fun n ↦ f n (p, i)) atTop (𝓝 (g (p, i)))) := by
  obtain ⟨C_mol, hC_pos, hball⟩ := lyapunovQuad_ball_growth (d := d) ha hb hdisc
  let χ : ℕ → ContDiffBump (0 : PhaseSpace d) := fun n ↦
    { rIn := (n : ℝ) + 1, rOut := (n : ℝ) + 2, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  let η : ℕ → ContDiffBump (0 : PhaseSpace d) := fun n ↦
    { rIn := 1 / (2 * ((n : ℝ) + 1)), rOut := 1 / ((n : ℝ) + 1), rIn_pos := by positivity,
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]; linarith }
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let f : ℕ → RegimeState d m → ℝ := fun n z ↦
    ((η n).normed volume ⋆[L, volume] (fun q ↦ χ n q * g (q, z.2))) z.1
  have hg_slice (i : Fin m) : Measurable (fun q : PhaseSpace d ↦ g (q, i)) :=
    hg_meas.comp (measurable_id.prodMk measurable_const)
  have hg_loc (i : Fin m) : LocallyIntegrable (fun q : PhaseSpace d ↦ g (q, i)) volume :=
    locallyIntegrable_of_le_lyapunovW (hg_slice i) (fun q ↦ hg_bd (q, i))
  have : (volume : Measure (PhaseSpace d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure (PhaseSpace d)).IsNegInvariant := ⟨by
    change (volume : Measure (PhaseSpace d)).map Neg.neg = volume
    have h1 : (Neg.neg : PhaseSpace d → PhaseSpace d) = fun p ↦ (-1 : ℝ) • p :=
      funext fun p ↦ (neg_one_smul ℝ p).symm
    rw [h1, Measure.map_addHaar_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]; simp⟩
  have hχg_loc (n : ℕ) (i : Fin m) :
      LocallyIntegrable (fun q : PhaseSpace d ↦ χ n q * g (q, i)) volume := by
    refine locallyIntegrable_of_le_lyapunovW (a := a) (b := b) (c := c) (M := M)
      ((χ n).continuous.measurable.mul (hg_slice i)) fun q ↦ ?_
    rw [abs_mul, abs_of_nonneg (χ n).nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (χ n).le_one).trans (hg_bd (q, i))
  refine ⟨C_mol, hC_pos.le, f, fun n i ↦ ⟨?_, ?_⟩, fun n ⟨p, i⟩ ↦ ?_, fun i ↦ ?_⟩
  · exact (η n).hasCompactSupport_normed.contDiff_convolution_left (L := L)
      (η n).contDiff_normed (hχg_loc n i)
  · have hsupp_χg : HasCompactSupport (fun q : PhaseSpace d ↦ χ n q * g (q, i)) :=
      HasCompactSupport.of_support_subset_isCompact (χ n).hasCompactSupport.isCompact
        fun q hq ↦ subset_tsupport _ (left_ne_zero_of_mul hq)
    exact (η n).hasCompactSupport_normed.convolution L hsupp_χg
  · dsimp only [f]; rw [convolution_def]
    have hdom : Integrable (fun t : PhaseSpace d ↦
        (η n).normed volume t * (C_mol * M * lyapunovW a b c p)) volume :=
      (η n).integrable_normed.mul_const _
    have hpt : ∀ t : PhaseSpace d,
        ‖L ((η n).normed volume t) (χ n (p - t) * g (p - t, i))‖ ≤
          (η n).normed volume t * (C_mol * M * lyapunovW a b c p) := fun t ↦ by
      change |(η n).normed volume t * (χ n (p - t) * g (p - t, i))| ≤ _
      by_cases ht : ‖t‖ < (η n).rOut
      · have ht1 : ‖p - (p - t)‖ ≤ 1 := by
          rw [sub_sub_cancel]
          exact ht.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
        have hW : lyapunovW a b c (p - t) ≤ C_mol * lyapunovW a b c p := by
          simpa only [lyapunovW_apply] using hball p (p - t) ht1
        rw [abs_mul, abs_mul, abs_of_nonneg ((η n).nonneg_normed t), abs_of_nonneg (χ n).nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ((η n).nonneg_normed t)
        calc χ n (p - t) * |g (p - t, i)|
            ≤ 1 * |g (p - t, i)| := mul_le_mul_of_nonneg_right (χ n).le_one (abs_nonneg _)
          _ ≤ M * lyapunovW a b c (p - t) := by rw [one_mul]; exact hg_bd (p - t, i)
          _ ≤ M * (C_mol * lyapunovW a b c p) := mul_le_mul_of_nonneg_left hW hM
          _ = C_mol * M * lyapunovW a b c p := by ring
      · have hzero : (η n).normed volume t = 0 := by
          rw [ContDiffBump.normed_def,
            (η n).zero_of_le_dist (by simpa [dist_zero_right] using not_lt.mp ht), zero_div]
        simp [hzero]
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom (ae_of_all _ hpt))
    rw [Real.norm_eq_abs] at hle
    exact hle.trans_eq (by rw [integral_mul_const, (η n).integral_normed, one_mul])
  · have hφ_tend : Tendsto (fun n : ℕ ↦ (η n).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hφ_le : ∀ᶠ n : ℕ in atTop, (η n).rOut ≤ 2 * (η n).rIn :=
      Eventually.of_forall fun n ↦ by
        dsimp only [η]; have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp; exact le_rfl
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := η) (l := atTop) (K := 2) hφ_tend hφ_le (hg_loc i)] with p hp
    refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖p‖)] with n hn
    dsimp only [f]; rw [convolution_def, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : ‖t‖ < (η n).rOut
    · have ht1 : ‖t‖ ≤ 1 := ht.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
      have hmem : p - t ∈ Metric.closedBall (0 : PhaseSpace d) (χ n).rIn := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hceil : ‖p‖ ≤ (n : ℝ) := (Nat.le_ceil ‖p‖).trans (Nat.cast_le.mpr hn)
        calc ‖p - t‖ ≤ ‖p‖ + ‖t‖ := norm_sub_le p t
          _ ≤ (n : ℝ) + 1 := by linarith
      simp [L, (χ n).one_of_mem_closedBall hmem]
    · have hzero : (η n).normed volume t = 0 := by
        rw [ContDiffBump.normed_def,
          (η n).zero_of_le_dist (by simpa [dist_zero_right] using not_lt.mp ht), zero_div]
      simp [L, hzero]

end Mollification

/-! ### 2. Null-Set Preservation and Dominated Convergence for `eKernelPhase` / `eKernel` -/

section NullSetPreservation

private lemma stdGaussian_absolutelyContinuous_volume :
    stdGaussian (EuclideanSpace ℝ (Fin d)) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private lemma map_affine_stdGaussian_absolutelyContinuous {r : ℝ} (hr : r ≠ 0)
    (c : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun w ↦ c + r • w) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ c + r • w) :=
    (measurable_const_add c).comp (measurable_const_smul r)
  have hmap_vol :
      (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun w ↦ c + r • w) ≪ volume := by
    have heq : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun w ↦ c + r • w) =
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun w ↦ r • w)).map
          (fun y ↦ c + y) :=
      (Measure.map_map (measurable_const_add c) (measurable_const_smul r)).symm
    rw [heq, Measure.map_addHaar_smul volume hr,
      Measure.map_smul, (measurePreserving_add_left volume c).map_eq]
    · exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    · exact (measurable_const_add c).aemeasurable
  exact (stdGaussian_absolutelyContinuous_volume.map hmeas).trans hmap_vol

private lemma lintegral_eCholeskyCondKernel_null {φ : ℝ} (hsin : 0 < Real.sin φ) (s : ℝ)
    (n : ℕ) (τ : Fin n → ℝ) {N : Set (PhaseSpace d)} (hNm : MeasurableSet N)
    (hN0 : volume N = 0) :
    ∫⁻ p : PhaseSpace d, eCholeskyCondKernel (d := d) φ s τ p N ∂volume = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hton_N : ∫⁻ v : E, (∫⁻ x : E, N.indicator 1 (x, v) ∂volume) ∂volume = 0 := by
    have h1 : ∫⁻ p : PhaseSpace d, N.indicator 1 p ∂volume = 0 := by
      rw [lintegral_indicator_one hNm, hN0]
    rwa [Measure.volume_eq_prod, lintegral_prod_symm _ (measurable_one.indicator hNm).aemeasurable]
      at h1
  let F : E → ℝ≥0∞ := fun v ↦ ∫⁻ x : E, N.indicator 1 (x, v) ∂volume
  have hF_meas : Measurable F := ((measurable_one.indicator hNm).comp
    (measurable_fst.prodMk measurable_snd)).lintegral_prod_left'
  have hF_ae : F =ᵐ[volume] 0 := (lintegral_eq_zero_iff hF_meas).mp hton_N
  cases n with
  | zero =>
    have hstep (p : PhaseSpace d) :
        eCholeskyCondKernel (d := d) φ s τ p N = N.indicator 1 (p.1 + s • p.2, p.2) := by
      rw [eCholeskyCondKernel_zero, Measure.dirac_apply' _ hNm]
    simp_rw [hstep]
    have hm0 : Measurable (fun p : PhaseSpace d ↦
        N.indicator (1 : PhaseSpace d → ℝ≥0∞) (p.1 + s • p.2, p.2)) :=
      (measurable_one.indicator hNm).comp
        ((measurable_fst.add (measurable_snd.const_smul s)).prodMk measurable_snd)
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm0.aemeasurable]
    refine (lintegral_congr fun v ↦ ?_).trans hton_N
    exact (measurePreserving_add_right (volume : Measure E) (s • v)).lintegral_comp
      ((measurable_one.indicator hNm).comp (measurable_id.prodMk measurable_const))
  | succ k =>
    let r : ℝ := Real.sqrt (1 - (Real.cos φ) ^ (2 * (k + 1)))
    have hr_pos : 0 < r := by
      refine Real.sqrt_pos.mpr (sub_pos.mpr ?_)
      have hcos_lt : (Real.cos φ) ^ 2 < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq φ, sq_pos_of_pos hsin]
      rw [pow_mul]
      calc ((Real.cos φ) ^ 2) ^ (k + 1) ≤ ((Real.cos φ) ^ 2) ^ 1 :=
            pow_le_pow_of_le_one (sq_nonneg _) hcos_lt.le (Nat.succ_pos k)
        _ < 1 := by simpa using hcos_lt
    rw [Measure.volume_eq_prod, lintegral_prod_symm _
      ((eCholeskyCondKernel (d := d) φ s τ).measurable_coe hNm).aemeasurable]
    refine (lintegral_congr fun v ↦ ?_).trans lintegral_zero
    have hmeas_ch : Measurable (fun q : E × PhaseSpace d ↦
        N.indicator (1 : PhaseSpace d → ℝ≥0∞) (eCholeskyStep (d := d) φ s τ (q.1, v) q.2)) :=
      (measurable_one.indicator hNm).comp ((measurable_eCholeskyStep (d := d) φ s (k + 1)).comp
        (measurable_const.prodMk ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)))
    have hker (x : E) : eCholeskyCondKernel (d := d) φ s τ (x, v) N =
        ∫⁻ ξ : PhaseSpace d, N.indicator 1 (eCholeskyStep (d := d) φ s τ (x, v) ξ)
          ∂(eCholeskyNoiseMeasure d) := by
      have hmξ : Measurable (fun ξ : PhaseSpace d ↦ eCholeskyStep (d := d) φ s τ (x, v) ξ) :=
        (measurable_eCholeskyStep (d := d) φ s (k + 1)).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [eCholeskyCondKernel_apply, ← lintegral_indicator_one hNm,
        lintegral_map (measurable_one.indicator hNm) hmξ]
    simp_rw [hker]
    rw [lintegral_lintegral_swap hmeas_ch.aemeasurable]
    have hinner (ξ : PhaseSpace d) :
        ∫⁻ x : E, N.indicator 1 (eCholeskyStep (d := d) φ s τ (x, v) ξ) ∂volume =
          F (coeffB φ (k + 1) • v + r • ξ.1) := by
      let shift : E := coeffA φ s τ • v + Real.sin φ •
        ((sigmaXV φ s τ / Real.sqrt (sigmaVV φ (k + 1))) • ξ.1 +
          Real.sqrt (sigmaXX φ s τ - (sigmaXV φ s τ) ^ 2 / sigmaVV φ (k + 1)) • ξ.2)
      have heq (x : E) : eCholeskyStep (d := d) φ s τ (x, v) ξ =
          (x + shift, coeffB φ (k + 1) • v + r • ξ.1) := by
        apply Prod.ext <;> simp [eCholeskyStep_def, shift, r, add_assoc]
      simp_rw [heq]
      exact (measurePreserving_add_right (volume : Measure E) shift).lintegral_comp
        ((measurable_one.indicator hNm).comp (measurable_id.prodMk measurable_const))
    have hF_prod : Measurable (fun a : PhaseSpace d ↦ F (coeffB φ (k + 1) • v + r • a.1)) :=
      hF_meas.comp ((measurable_const_add _).comp ((measurable_const_smul r).comp measurable_fst))
    rw [lintegral_congr hinner, eCholeskyNoiseMeasure_def, lintegral_prod _ hF_prod.aemeasurable]
    have hξ2 (ξ₁ : E) : ∫⁻ _ξ₂ : E, F (coeffB φ (k + 1) • v + r • ξ₁) ∂(stdGaussian E) =
        F (coeffB φ (k + 1) • v + r • ξ₁) := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [lintegral_congr hξ2]
    have hmap : ∫⁻ ξ₁ : E, F (coeffB φ (k + 1) • v + r • ξ₁) ∂(stdGaussian E) =
        ∫⁻ w : E, F w ∂((stdGaussian E).map (fun ξ₁ ↦ coeffB φ (k + 1) • v + r • ξ₁)) :=
      (lintegral_map hF_meas ((measurable_const_add _).comp (measurable_const_smul r))).symm
    rw [hmap, lintegral_eq_zero_iff hF_meas]
    exact (map_affine_stdGaussian_absolutelyContinuous hr_pos.ne' (coeffB φ (k + 1) • v)).ae_eq
      hF_ae

/-- Lebesgue null-set preservation for `eKernelPhase`: for `0 < φ ≤ π / 2` and any measurable
null set `N`, `eKernelPhase lam φ s p N = 0` for `volume`-a.e. `p`. -/
theorem ae_eKernelPhase_null {lam φ s : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ Real.pi / 2)
    {N : Set (PhaseSpace d)} (hNm : MeasurableSet N) (hN0 : volume N = 0) :
    ∀ᵐ p : PhaseSpace d ∂volume, eKernelPhase (d := d) lam φ s p N = 0 := by
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (lt_of_le_of_lt hφ1 (by linarith [Real.pi_pos]))
  refine (lintegral_eq_zero_iff ((eKernelPhase (d := d) lam φ s).measurable_coe hNm)).mp ?_
  have hbind_n (p : PhaseSpace d) : eKernelPhase (d := d) lam φ s p N =
      ∫⁻ n : ℕ, eCountCondKernel (d := d) φ s n p N ∂(poissonMeasure (lam * s).toNNReal) := by
    rw [eKernelPhase_apply, Measure.bind_apply hNm Measurable.of_discrete.aemeasurable]
  simp_rw [hbind_n]
  have hm_np : Measurable (fun q : PhaseSpace d × ℕ ↦ eCountCondKernel (d := d) φ s q.2 q.1 N) :=
    measurable_from_prod_countable_left fun n ↦ (eCountCondKernel (d := d) φ s n).measurable_coe hNm
  rw [lintegral_lintegral_swap hm_np.aemeasurable]
  refine (lintegral_congr fun n ↦ ?_).trans lintegral_zero
  have hbind_τ (p : PhaseSpace d) : eCountCondKernel (d := d) φ s n p N =
      ∫⁻ τ : Fin n → ℝ, eCholeskyCondKernel (d := d) φ s τ p N ∂(orderStatMeasure n s) := by
    rw [eCountCondKernel_eq_cholesky hsin.le, Measure.bind_apply hNm]
    have hm : Measurable (fun τ : Fin n → ℝ ↦ eCholeskyCondKernel (d := d) φ s τ p) := by
      simpa only [eCholeskyCondKernel_eq_eJumpCondKernel hsin.le] using
        measurable_eJumpCondKernel_curried (d := d) φ s n p
    exact hm.aemeasurable
  simp_rw [hbind_τ]
  have hm_τp : Measurable (fun q : PhaseSpace d × (Fin n → ℝ) ↦
      eCholeskyCondKernel (d := d) φ s q.2 q.1 N) := by
    have h := (measurable_eJumpCondKernel_apply (d := d) φ s n hNm).comp measurable_swap
    simpa only [Function.comp_def, Prod.swap, eCholeskyCondKernel_eq_eJumpCondKernel hsin.le]
      using h
  rw [lintegral_lintegral_swap hm_τp.aemeasurable]
  exact (lintegral_congr fun τ ↦ lintegral_eCholeskyCondKernel_null hsin s n τ hNm hN0).trans
    lintegral_zero

/-- Dominated convergence for `markovStepOp (eKernel lam φ s)` under `lyapunovW` domination and
slicewise a.e. convergence. -/
theorem ae_tendsto_markovStepOp_eKernel {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) {lam φ s : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ Real.pi / 2)
    (hs : 0 ≤ s) {C : ℝ} {f : ℕ → RegimeState d m → ℝ} {g : RegimeState d m → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) (hf_bd : ∀ n z, |f n z| ≤ C * lyapunovW a b c z.1)
    (htend : ∀ i : Fin m, ∀ᵐ p : PhaseSpace d ∂volume,
      Tendsto (fun n ↦ f n (p, i)) atTop (𝓝 (g (p, i)))) :
    ∀ i : Fin m, ∀ᵐ p : PhaseSpace d ∂volume,
      Tendsto (fun n ↦ markovStepOp (eKernel lam φ s) (f n) (p, i)) atTop
        (𝓝 (markovStepOp (eKernel lam φ s) g (p, i))) := by
  obtain ⟨_, _, c_hi, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  have hW_quad (q : PhaseSpace d) :
      lyapunovW a b c q ≤ max 1 c_hi * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
    rw [lyapunovW_apply]
    nlinarith [(hcoer q).2, le_max_left (1 : ℝ) c_hi, le_max_right (1 : ℝ) c_hi,
      sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
  intro i
  obtain ⟨N, hSN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp (htend i))
  filter_upwards [ae_eKernelPhase_null (d := d) (lam := lam) hφ0 hφ1 hNm hN0] with p hpN
  simp_rw [markovStepOp_eKernel_eq_eKernelPhase, markovStepOp_apply]
  have hdom : Integrable (fun q : PhaseSpace d ↦ |C| * lyapunovW a b c q)
      (eKernelPhase (d := d) lam φ s p) := by
    refine integrable_eKernelPhase_of_quadratic hs p
      (measurable_const.mul (measurable_lyapunovW a b c)) (C := |C| * max 1 c_hi) fun q ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg C) (lyapunovW_pos ha hb hdisc q).le), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW_quad q) (abs_nonneg C)
  refine tendsto_integral_of_dominated_convergence (bound := fun q ↦ |C| * lyapunovW a b c q)
    (fun n ↦ ((hf_meas n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    hdom (fun n ↦ ae_of_all _ fun q ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (hf_bd n (q, i)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (lyapunovW_pos ha hb hdisc q).le)
  · rw [ae_iff]; exact measure_mono_null (fun q hq ↦ hSN hq) hpN

end NullSetPreservation

/-! ### 3. Uniform `C²` Regularity, Commutation with `opE`, and One-Step FTC for `eKernel` -/

section EKernelRegularityAndFTC

private def eJumpLin (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  let E := EuclideanSpace ℝ (Fin d)
  (ContinuousLinearMap.fst ℝ E E + coeffA φ t τ • ContinuousLinearMap.snd ℝ E E).prod
    (coeffB φ n • ContinuousLinearMap.snd ℝ E E)

private lemma eJumpLin_apply (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p : PhaseSpace d) :
    eJumpLin φ t τ p = (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2) := rfl

private lemma eJumpStep_eq_lin_add (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (p : PhaseSpace d)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    eJumpStep φ t τ p Z = eJumpLin φ t τ p +
      (Real.sin φ • ∑ j : Fin n, aCoeff φ t τ (j.1 + 1) • Z j,
       Real.sin φ • ∑ j : Fin n, (Real.cos φ) ^ (n - (j.1 + 1)) • Z j) := by
  ext <;> simp [eJumpStep_def, eJumpLin_apply]

private lemma opNorm_eJumpLin_le {φ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} {τ : Fin n → ℝ}
    (hτ_mem : ∀ j, τ j ∈ Icc 0 t) (hτ_mono : Monotone τ) :
    ‖eJumpLin (d := d) φ t τ‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p ↦ ?_
  rw [eJumpLin_apply, norm_phase_eq_max]
  have hA : |coeffA φ t τ| ≤ 1 := (abs_coeffA_le ht0 hτ_mem hτ_mono).trans ht1
  have hB : |coeffB φ n| ≤ 1 := by
    rw [coeffB_def, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
  refine max_le ?_ ?_
  · calc ‖p.1 + coeffA φ t τ • p.2‖ ≤ ‖p.1‖ + |coeffA φ t τ| * ‖p.2‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ‖p‖ + 1 * ‖p‖ := add_le_add (norm_fst_le_phase p)
            (mul_le_mul hA (norm_snd_le_phase p) (norm_nonneg _) zero_le_one)
      _ = 2 * ‖p‖ := by ring
  · rw [norm_smul, Real.norm_eq_abs]
    calc |coeffB φ n| * ‖p.2‖ ≤ 1 * ‖p‖ :=
          mul_le_mul hB (norm_snd_le_phase p) (norm_nonneg _) zero_le_one
      _ ≤ 2 * ‖p‖ := by linarith [norm_nonneg p]

private lemma measurable_eJumpLin (φ t : ℝ) (n : ℕ) :
    Measurable (fun τ : Fin n → ℝ ↦ eJumpLin (d := d) φ t τ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let P₁ : PhaseSpace d →L[ℝ] PhaseSpace d :=
    (ContinuousLinearMap.fst ℝ E E).prod (coeffB φ n • ContinuousLinearMap.snd ℝ E E)
  let P₂ : PhaseSpace d →L[ℝ] PhaseSpace d := (ContinuousLinearMap.snd ℝ E E).prod 0
  have heq : (fun τ : Fin n → ℝ ↦ eJumpLin (d := d) φ t τ) = fun τ ↦ P₁ + coeffA φ t τ • P₂ := by
    funext τ; apply ContinuousLinearMap.ext; intro p; apply Prod.ext <;>
      simp [eJumpLin_apply, P₁, P₂]
  rw [heq]; exact measurable_const.add ((measurable_coeffA φ t n).smul measurable_const)

private lemma hasFDerivAt_integral_prob_of_bound {Ω G : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : PhaseSpace d → Ω → G} {F' : PhaseSpace d → Ω → (PhaseSpace d →L[ℝ] G)}
    {B₀ B₁ : ℝ} (hFm : ∀ p, AEStronglyMeasurable (F p) μ)
    (hF'm : ∀ p, AEStronglyMeasurable (F' p) μ)
    (hb0 : ∀ᵐ u ∂μ, ∀ p, ‖F p u‖ ≤ B₀) (hb1 : ∀ᵐ u ∂μ, ∀ p, ‖F' p u‖ ≤ B₁)
    (hd : ∀ᵐ u ∂μ, ∀ p, HasFDerivAt (fun q ↦ F q u) (F' p u) p) (p₀ : PhaseSpace d) :
    HasFDerivAt (fun p ↦ ∫ u, F p u ∂μ) (∫ u, F' p₀ u ∂μ) p₀ := by
  have hint0 : Integrable (F p₀) μ :=
    (integrable_const B₀).mono' (hFm p₀) (by filter_upwards [hb0] with u hu; exact hu p₀)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p₀ zero_lt_one)
    (Eventually.of_forall hFm) hint0 (hF'm p₀)
    (by filter_upwards [hb1] with u hu; exact fun p _ ↦ hu p) (integrable_const B₁)
    (by filter_upwards [hd] with u hu; exact fun p _ ↦ hu p)

private lemma contDiff_two_integral_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : PhaseSpace d → Ω → ℝ} {B₀ B₁ B₂ : ℝ}
    (hm0 : ∀ p, AEStronglyMeasurable (F p) μ)
    (hm1 : ∀ p, AEStronglyMeasurable (fun u ↦ fderiv ℝ (fun q ↦ F q u) p) μ)
    (hm2 : ∀ p, AEStronglyMeasurable
      (fun u ↦ fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ F q' u) q) p) μ)
    (hcd : ∀ᵐ u ∂μ, ContDiff ℝ 2 (fun p ↦ F p u))
    (hb0 : ∀ᵐ u ∂μ, ∀ p, ‖F p u‖ ≤ B₀)
    (hb1 : ∀ᵐ u ∂μ, ∀ p, ‖fderiv ℝ (fun q ↦ F q u) p‖ ≤ B₁)
    (hb2 : ∀ᵐ u ∂μ, ∀ p, ‖fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ F q' u) q) p‖ ≤ B₂) :
    ContDiff ℝ 2 (fun p ↦ ∫ u, F p u ∂μ) ∧
    (∀ p, fderiv ℝ (fun q ↦ ∫ u, F q u ∂μ) p = ∫ u, fderiv ℝ (fun q ↦ F q u) p ∂μ) ∧
    (∀ p, fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ ∫ u, F q' u ∂μ) q) p =
      ∫ u, fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ F q' u) q) p ∂μ) ∧
    (∀ p, ‖∫ u, F p u ∂μ‖ ≤ B₀) ∧
    (∀ p, ‖fderiv ℝ (fun q ↦ ∫ u, F q u ∂μ) p‖ ≤ B₁) ∧
    (∀ p, ‖fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ ∫ u, F q' u ∂μ) q) p‖ ≤ B₂) := by
  have hd1 : ∀ p, HasFDerivAt (fun q ↦ ∫ u, F q u ∂μ)
      (∫ u, fderiv ℝ (fun q ↦ F q u) p ∂μ) p := fun p ↦
    hasFDerivAt_integral_prob_of_bound hm0 hm1 hb0 hb1 (by
      filter_upwards [hcd] with u hu
      exact fun q ↦ (hu.differentiable (by norm_num) q).hasFDerivAt) p
  have hf1_eq : fderiv ℝ (fun q ↦ ∫ u, F q u ∂μ) =
      fun p ↦ ∫ u, fderiv ℝ (fun q ↦ F q u) p ∂μ := funext fun p ↦ (hd1 p).fderiv
  have hd2 : ∀ p, HasFDerivAt (fun q ↦ ∫ u, fderiv ℝ (fun q' ↦ F q' u) q ∂μ)
      (∫ u, fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ F q' u) q) p ∂μ) p := fun p ↦
    hasFDerivAt_integral_prob_of_bound hm1 hm2 hb1 hb2 (by
      filter_upwards [hcd] with u hu
      exact fun q ↦ ((hu.fderiv_right (by norm_num)).differentiable one_ne_zero q).hasFDerivAt) p
  have hf2_eq : fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ ∫ u, F q' u ∂μ) q) =
      fun p ↦ ∫ u, fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ F q' u) q) p ∂μ := by
    rw [hf1_eq]; exact funext fun p ↦ (hd2 p).fderiv
  have hcont2 : Continuous (fun p ↦
      ∫ u, fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ F q' u) q) p ∂μ) :=
    continuous_of_dominated hm2 (fun p ↦ by filter_upwards [hb2] with u hu; exact hu p)
      (integrable_const B₂)
      (by filter_upwards [hcd] with u hu
          exact (hu.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero)
  have hcd2 : ContDiff ℝ 2 (fun p ↦ ∫ u, F p u ∂μ) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hd1 p).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [hf1_eq, show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hd2 p).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiff_zero, show fderiv ℝ (fun q ↦ ∫ u, fderiv ℝ (fun q' ↦ F q' u) q ∂μ) =
        fun p ↦ ∫ u, fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ F q' u) q) p ∂μ from
      funext fun p ↦ (hd2 p).fderiv]
    exact hcont2
  have hbd_int {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (H : Ω → G) {B : ℝ}
      (hH : ∀ᵐ u ∂μ, ‖H u‖ ≤ B) : ‖∫ u, H u ∂μ‖ ≤ B :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B) hH).trans_eq
      (by simp [measureReal_def]))
  refine ⟨hcd2, fun p ↦ congrFun hf1_eq p, fun p ↦ congrFun hf2_eq p,
    fun p ↦ hbd_int (F p) (by filter_upwards [hb0] with u hu; exact hu p),
    fun p ↦ by
      rw [hf1_eq]
      exact hbd_int (fun u ↦ fderiv ℝ (fun q ↦ F q u) p)
        (by filter_upwards [hb1] with u hu; exact hu p),
    fun p ↦ by
      rw [hf2_eq]
      exact hbd_int (fun u ↦ fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ F q' u) q) p)
        (by filter_upwards [hb2] with u hu; exact hu p)⟩

private def precomp1 (L : PhaseSpace d →L[ℝ] PhaseSpace d) :
    (PhaseSpace d →L[ℝ] ℝ) →L[ℝ] (PhaseSpace d →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (PhaseSpace d) (PhaseSpace d) ℝ).flip L

private lemma precomp1_apply (L : PhaseSpace d →L[ℝ] PhaseSpace d)
    (T : PhaseSpace d →L[ℝ] ℝ) : precomp1 L T = T.comp L := rfl

private lemma opNorm_precomp1_le (L : PhaseSpace d →L[ℝ] PhaseSpace d) :
    ‖precomp1 L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun T ↦
    (ContinuousLinearMap.opNorm_comp_le T L).trans_eq (mul_comm _ _)

private def precomp2 (L : PhaseSpace d →L[ℝ] PhaseSpace d)
    (T : PhaseSpace d →L[ℝ] (PhaseSpace d →L[ℝ] ℝ)) :
    PhaseSpace d →L[ℝ] (PhaseSpace d →L[ℝ] ℝ) :=
  (precomp1 L).comp (T.comp L)

private lemma opNorm_precomp2_le (L : PhaseSpace d →L[ℝ] PhaseSpace d)
    (T : PhaseSpace d →L[ℝ] (PhaseSpace d →L[ℝ] ℝ)) :
    ‖precomp2 L T‖ ≤ ‖L‖ ^ 2 * ‖T‖ := by
  have h1 := ContinuousLinearMap.opNorm_comp_le (precomp1 L) (T.comp L)
  have h2 := ContinuousLinearMap.opNorm_comp_le T L
  have h3 := opNorm_precomp1_le L
  have hmul : ‖precomp1 L‖ * ‖T.comp L‖ ≤ ‖L‖ * (‖T‖ * ‖L‖) :=
    mul_le_mul h3 h2 (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _)
  exact (h1.trans hmul).trans_eq (by ring)

private lemma continuous_precomp1_pair :
    Continuous (fun u : (PhaseSpace d →L[ℝ] PhaseSpace d) × (PhaseSpace d →L[ℝ] ℝ) ↦
      precomp1 u.1 u.2) :=
  continuous_snd.clm_comp continuous_fst

private lemma continuous_precomp2_pair :
    Continuous (fun u : (PhaseSpace d →L[ℝ] PhaseSpace d) ×
        (PhaseSpace d →L[ℝ] (PhaseSpace d →L[ℝ] ℝ)) ↦ precomp2 u.1 u.2) :=
  ((ContinuousLinearMap.compL ℝ (PhaseSpace d) (PhaseSpace d) ℝ).flip.continuous.comp
    continuous_fst).clm_comp (continuous_snd.clm_comp continuous_fst)

private lemma contDiff_two_eJump_step {φ r : ℝ} {n : ℕ} (τ : Fin n → ℝ)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) {ψ : PhaseSpace d → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (fun p ↦ ψ (eJumpStep φ r τ p Z)) ∧
    (∀ p, fderiv ℝ (fun q ↦ ψ (eJumpStep φ r τ q Z)) p =
      precomp1 (eJumpLin φ r τ) (fderiv ℝ ψ (eJumpStep φ r τ p Z))) ∧
    (∀ p, fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ ψ (eJumpStep φ r τ q' Z)) q) p =
      precomp2 (eJumpLin φ r τ) (fderiv ℝ (fderiv ℝ ψ) (eJumpStep φ r τ p Z))) := by
  let L := eJumpLin (d := d) φ r τ
  let Φ : PhaseSpace d → PhaseSpace d := fun p ↦ eJumpStep φ r τ p Z
  have hΦ_eq : Φ = fun p ↦ L p +
      (Real.sin φ • ∑ j : Fin n, aCoeff φ r τ (j.1 + 1) • Z j,
       Real.sin φ • ∑ j : Fin n, (Real.cos φ) ^ (n - (j.1 + 1)) • Z j) :=
    funext fun p ↦ eJumpStep_eq_lin_add φ r τ p Z
  have hΦ_cd : ContDiff ℝ 2 Φ := by rw [hΦ_eq]; exact L.contDiff.add contDiff_const
  have hΦ_fd (p : PhaseSpace d) : HasFDerivAt Φ L p := by
    rw [hΦ_eq]; exact L.hasFDerivAt.add_const _
  have hf1 : fderiv ℝ (ψ ∘ Φ) = fun p ↦ precomp1 L (fderiv ℝ ψ (Φ p)) :=
    funext fun p ↦ ((hψ.differentiable (by norm_num) (Φ p)).hasFDerivAt.comp p (hΦ_fd p)).fderiv
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  refine ⟨hψ.comp hΦ_cd, fun p ↦ congrFun hf1 p, fun p ↦ ?_⟩
  change fderiv ℝ (fderiv ℝ (ψ ∘ Φ)) p = _
  rw [hf1]
  exact ((precomp1 L).hasFDerivAt.comp p
    ((hψ1.differentiable one_ne_zero (Φ p)).hasFDerivAt.comp p (hΦ_fd p))).fderiv

private lemma contDiff_two_eJump_integral {φ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {n : ℕ}
    (τ : Fin n → ℝ) (hτ_mem : ∀ j, τ j ∈ Icc 0 r) (hτ_mono : Monotone τ)
    {ψ : PhaseSpace d → ℝ} (hψ : ContDiff ℝ 2 ψ) {B : ℝ} (hB : 0 ≤ B)
    (hb0 : ∀ q, ‖ψ q‖ ≤ B) (hb1 : ∀ q, ‖fderiv ℝ ψ q‖ ≤ B)
    (hb2 : ∀ q, ‖fderiv ℝ (fderiv ℝ ψ) q‖ ≤ B) :
    let F : PhaseSpace d → ℝ := fun p ↦ ∫ Z, ψ (eJumpStep φ r τ p Z) ∂eJumpNoiseMeasure d n
    ContDiff ℝ 2 F ∧
    (∀ p, fderiv ℝ F p = ∫ Z, precomp1 (eJumpLin φ r τ)
      (fderiv ℝ ψ (eJumpStep φ r τ p Z)) ∂eJumpNoiseMeasure d n) ∧
    (∀ p, fderiv ℝ (fderiv ℝ F) p = ∫ Z, precomp2 (eJumpLin φ r τ)
      (fderiv ℝ (fderiv ℝ ψ) (eJumpStep φ r τ p Z)) ∂eJumpNoiseMeasure d n) ∧
    (∀ p, ‖F p‖ ≤ B) ∧ (∀ p, ‖fderiv ℝ F p‖ ≤ 2 * B) ∧
    (∀ p, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ 4 * B) := by
  intro F
  have hL2 : ‖eJumpLin (d := d) φ r τ‖ ≤ 2 := opNorm_eJumpLin_le hr0 hr1 hτ_mem hτ_mono
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hstep_m (p : PhaseSpace d) :
      Measurable (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦ eJumpStep φ r τ p Z) :=
    (measurable_eJumpStep (d := d) φ r n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h1 := contDiff_two_integral_prob (μ := eJumpNoiseMeasure d n)
    (F := fun p Z ↦ ψ (eJumpStep φ r τ p Z)) (B₀ := B) (B₁ := 2 * B) (B₂ := 4 * B)
    (fun p ↦ (hψ.continuous.measurable.comp (hstep_m p)).aestronglyMeasurable)
    (fun p ↦ by
      rw [show (fun Z ↦ fderiv ℝ (fun q ↦ ψ (eJumpStep φ r τ q Z)) p) =
          fun Z ↦ precomp1 (eJumpLin φ r τ) (fderiv ℝ ψ (eJumpStep φ r τ p Z)) from
        funext fun Z ↦ (contDiff_two_eJump_step τ Z hψ).2.1 p]
      exact ((precomp1 (eJumpLin φ r τ)).continuous.measurable.comp
        ((hψ.continuous_fderiv (by norm_num)).measurable.comp (hstep_m p))).aestronglyMeasurable)
    (fun p ↦ by
      rw [show (fun Z ↦ fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ ψ (eJumpStep φ r τ q' Z)) q) p) =
          fun Z ↦ precomp2 (eJumpLin φ r τ) (fderiv ℝ (fderiv ℝ ψ) (eJumpStep φ r τ p Z)) from
        funext fun Z ↦ (contDiff_two_eJump_step τ Z hψ).2.2 p]
      have hm2 : Measurable (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦
          (eJumpLin (d := d) φ r τ, fderiv ℝ (fderiv ℝ ψ) (eJumpStep φ r τ p Z))) :=
        measurable_const.prodMk ((hψ1.continuous_fderiv one_ne_zero).measurable.comp (hstep_m p))
      exact (continuous_precomp2_pair.measurable.comp hm2).aestronglyMeasurable)
    (ae_of_all _ fun Z ↦ (contDiff_two_eJump_step τ Z hψ).1) (ae_of_all _ fun _ _ ↦ hb0 _)
    (ae_of_all _ fun Z p ↦ by
      rw [(contDiff_two_eJump_step τ Z hψ).2.1 p, precomp1_apply]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hb1 _) hL2 (norm_nonneg _) hB).trans_eq (by ring)))
    (ae_of_all _ fun Z p ↦ by
      rw [(contDiff_two_eJump_step τ Z hψ).2.2 p]
      refine (opNorm_precomp2_le _ _).trans ?_
      have hsq : ‖eJumpLin (d := d) φ r τ‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (eJumpLin (d := d) φ r τ)]
      exact mul_le_mul hsq (hb2 _) (ContinuousLinearMap.opNorm_nonneg _) (by norm_num))
  refine ⟨h1.1, fun p ↦ (h1.2.1 p).trans (integral_congr_ae (ae_of_all _ fun Z ↦
    (contDiff_two_eJump_step τ Z hψ).2.1 p)), fun p ↦ (h1.2.2.1 p).trans
    (integral_congr_ae (ae_of_all _ fun Z ↦ (contDiff_two_eJump_step τ Z hψ).2.2 p)),
    h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩

private lemma contDiff_two_eCountCondKernel_of_bounded {φ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (n : ℕ) {ψ : PhaseSpace d → ℝ} (hψ : ContDiff ℝ 2 ψ) {B : ℝ} (hB : 0 ≤ B)
    (hb0 : ∀ q, ‖ψ q‖ ≤ B) (hb1 : ∀ q, ‖fderiv ℝ ψ q‖ ≤ B)
    (hb2 : ∀ q, ‖fderiv ℝ (fderiv ℝ ψ) q‖ ≤ B) :
    let G : PhaseSpace d → ℝ := markovStepOp (eCountCondKernel (d := d) φ r n) ψ
    ContDiff ℝ 2 G ∧ (∀ p, ‖G p‖ ≤ B) ∧ (∀ p, ‖fderiv ℝ G p‖ ≤ 2 * B) ∧
    (∀ p, ‖fderiv ℝ (fderiv ℝ G) p‖ ≤ 4 * B) := by
  intro G
  let E := EuclideanSpace ℝ (Fin d)
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  let Fτ : PhaseSpace d → (Fin n → ℝ) → ℝ :=
    fun p τ ↦ ∫ Z, ψ (eJumpStep φ r τ p Z) ∂eJumpNoiseMeasure d n
  have hG_eq : G = fun p ↦ ∫ τ, Fτ p τ ∂orderStatMeasure n r := by
    ext p
    have hint : Integrable ψ (eCountCondKernel (d := d) φ r n p) :=
      integrable_eCountCondKernel_of_poly hr0 n p hψ.continuous.measurable (C := B) (deg := 0)
        (fun q ↦ by simpa only [pow_zero, mul_one, ← Real.norm_eq_abs] using hb0 q)
    rw [eCountCondKernel_apply] at hint
    dsimp only [G]; rw [markovStepOp_apply, eCountCondKernel_apply,
      Measure.integral_bind (measurable_eJumpCondKernel_curried φ r n p).aemeasurable hint]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only [Fτ]
    have hmZ : Measurable (fun Z : Fin n → E ↦ eJumpStep φ r τ p Z) :=
      (measurable_eJumpStep (d := d) φ r n).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [eJumpCondKernel_apply, integral_map hmZ.aemeasurable hψ.continuous.aestronglyMeasurable]
  have hstep_joint (p : PhaseSpace d) :
      Measurable (fun q : (Fin n → ℝ) × (Fin n → E) ↦ eJumpStep φ r q.1 p q.2) :=
    (measurable_eJumpStep (d := d) φ r n).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h2 := contDiff_two_integral_prob (μ := orderStatMeasure n r) (F := Fτ)
    (B₀ := B) (B₁ := 2 * B) (B₂ := 4 * B)
    (fun p ↦ (hψ.continuous.measurable.comp
      (hstep_joint p)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (fun p ↦ by
      have hpair : Measurable (fun q : (Fin n → ℝ) × (Fin n → E) ↦
          (eJumpLin (d := d) φ r q.1, fderiv ℝ ψ (eJumpStep φ r q.1 p q.2))) :=
        ((measurable_eJumpLin φ r n).comp measurable_fst).prodMk
          ((hψ.continuous_fderiv (by norm_num)).measurable.comp (hstep_joint p))
      have hsm : StronglyMeasurable (fun τ : Fin n → ℝ ↦
          ∫ Z, precomp1 (eJumpLin (d := d) φ r τ)
            (fderiv ℝ ψ (eJumpStep φ r τ p Z)) ∂eJumpNoiseMeasure d n) :=
        (continuous_precomp1_pair.measurable.comp hpair).stronglyMeasurable.integral_prod_right'
      refine hsm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) hr0] with τ hτ
      exact ((contDiff_two_eJump_integral hr0 hr1 τ hτ.1 hτ.2 hψ hB hb0 hb1 hb2).2.1 p).symm)
    (fun p ↦ by
      have hpair : Measurable (fun q : (Fin n → ℝ) × (Fin n → E) ↦
          (eJumpLin (d := d) φ r q.1,
            fderiv ℝ (fderiv ℝ ψ) (eJumpStep φ r q.1 p q.2))) :=
        ((measurable_eJumpLin φ r n).comp measurable_fst).prodMk
          ((hψ1.continuous_fderiv one_ne_zero).measurable.comp (hstep_joint p))
      have hsm0 : StronglyMeasurable (fun q : (Fin n → ℝ) × (Fin n → E) ↦
          precomp2 (eJumpLin (d := d) φ r q.1)
            (fderiv ℝ (fderiv ℝ ψ) (eJumpStep φ r q.1 p q.2))) :=
        (continuous_precomp2_pair.measurable.comp hpair).stronglyMeasurable
      refine (hsm0.integral_prod_right' (ν := eJumpNoiseMeasure d n)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) hr0] with τ hτ
      exact ((contDiff_two_eJump_integral hr0 hr1 τ hτ.1 hτ.2 hψ hB hb0 hb1 hb2).2.2.1 p).symm)
    (by filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) hr0] with τ hτ
        exact (contDiff_two_eJump_integral hr0 hr1 τ hτ.1 hτ.2 hψ hB hb0 hb1 hb2).1)
    (by filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) hr0] with τ hτ
        exact (contDiff_two_eJump_integral hr0 hr1 τ hτ.1 hτ.2 hψ hB hb0 hb1 hb2).2.2.2.1)
    (by filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) hr0] with τ hτ
        exact (contDiff_two_eJump_integral hr0 hr1 τ hτ.1 hτ.2 hψ hB hb0 hb1 hb2).2.2.2.2.1)
    (by filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) hr0] with τ hτ
        exact (contDiff_two_eJump_integral hr0 hr1 τ hτ.1 hτ.2 hψ hB hb0 hb1 hb2).2.2.2.2.2)
  rw [hG_eq]; exact ⟨h2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩

private lemma contDiff_two_eKernelPhase_of_bounded {lam φ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {ψ : PhaseSpace d → ℝ} (hψ : ContDiff ℝ 2 ψ) {B : ℝ} (hB : 0 ≤ B)
    (hb0 : ∀ q, ‖ψ q‖ ≤ B) (hb1 : ∀ q, ‖fderiv ℝ ψ q‖ ≤ B)
    (hb2 : ∀ q, ‖fderiv ℝ (fderiv ℝ ψ) q‖ ≤ B) :
    ContDiff ℝ 2 (markovStepOp (eKernelPhase (d := d) lam φ r) ψ) ∧
    (∀ p, |markovStepOp (eKernelPhase (d := d) lam φ r) ψ p| ≤ B) ∧
    (∀ p, ‖fderiv ℝ (markovStepOp (eKernelPhase (d := d) lam φ r) ψ) p‖ ≤ 2 * B) ∧
    (∀ p, ‖iteratedFDeriv ℝ 2 (markovStepOp (eKernelPhase (d := d) lam φ r) ψ) p‖ ≤ 4 * B) := by
  have hfull_eq : markovStepOp (eKernelPhase (d := d) lam φ r) ψ =
      fun p ↦ ∫ n : ℕ, markovStepOp (eCountCondKernel (d := d) φ r n) ψ p
        ∂(poissonMeasure (lam * r).toNNReal) := by
    ext p
    have hint : Integrable ψ (eKernelPhase (d := d) lam φ r p) :=
      integrable_eKernelPhase_of_poly hr0 p hψ.continuous.measurable (C := B) (deg := 0)
        (fun q ↦ by simpa only [pow_zero, mul_one, ← Real.norm_eq_abs] using hb0 q)
    rw [eKernelPhase_apply] at hint
    rw [markovStepOp_apply, eKernelPhase_apply,
      Measure.integral_bind Measurable.of_discrete.aemeasurable hint]; rfl
  have h3 := contDiff_two_integral_prob (μ := poissonMeasure (lam * r).toNNReal)
    (F := fun p n ↦ markovStepOp (eCountCondKernel (d := d) φ r n) ψ p)
    (B₀ := B) (B₁ := 2 * B) (B₂ := 4 * B)
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (ae_of_all _ fun n ↦ (contDiff_two_eCountCondKernel_of_bounded hr0 hr1 n hψ hB hb0 hb1 hb2).1)
    (ae_of_all _ fun n ↦ (contDiff_two_eCountCondKernel_of_bounded hr0 hr1 n hψ hB hb0 hb1 hb2).2.1)
    (ae_of_all _ fun n ↦
      (contDiff_two_eCountCondKernel_of_bounded hr0 hr1 n hψ hB hb0 hb1 hb2).2.2.1)
    (ae_of_all _ fun n ↦
      (contDiff_two_eCountCondKernel_of_bounded hr0 hr1 n hψ hB hb0 hb1 hb2).2.2.2)
  rw [hfull_eq]
  refine ⟨h3.1, fun p ↦ by simpa only [Real.norm_eq_abs] using h3.2.2.2.1 p, h3.2.2.2.2.1,
    fun p ↦ ?_⟩
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]; exact h3.2.2.2.2.2 p

/-- For smooth compactly-supported observables `f`, `markovStepOp (eKernel lam φ r) f` is `C²` in
phase space for every `r ∈ [0, 1]` with uniform derivative bounds up to order `2` independent of
`r ∈ [0, 1]`. -/
theorem contDiff_markovStepOp_eKernel_bounded (lam φ : ℝ) {f : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d ↦ f (p, i)))
    (hf_supp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ i : Fin m,
      ContDiff ℝ 2 (fun p : PhaseSpace d ↦ markovStepOp (eKernel lam φ r) f (p, i)) ∧
      ∀ p : PhaseSpace d,
        |markovStepOp (eKernel lam φ r) f (p, i)| ≤ B ∧
        ‖fderiv ℝ (fun q : PhaseSpace d ↦ markovStepOp (eKernel lam φ r) f (q, i)) p‖ ≤ B ∧
        ‖iteratedFDeriv ℝ 2
          (fun q : PhaseSpace d ↦ markovStepOp (eKernel lam φ r) f (q, i)) p‖ ≤ B := by
  have hreg : IsSmoothCompactXPoly 2 0 f :=
    (inMixedClass_of_contDiff_hasCompactSupport 2 hf_cd hf_supp).isSmoothCompactXPoly
  obtain ⟨_, _, hbd⟩ := (isSmoothCompactXPoly_def 2 0 f).mp hreg
  obtain ⟨C₀, hC₀, hb₀⟩ := hbd 0 (Nat.zero_le 2)
  obtain ⟨C₁, _, hb₁⟩ := hbd 1 (by decide)
  obtain ⟨C₂, _, hb₂⟩ := hbd 2 le_rfl
  let B₀ : ℝ := max C₀ (max C₁ C₂)
  have hB₀ : 0 ≤ B₀ := hC₀.trans (le_max_left _ _)
  refine ⟨4 * B₀, by positivity, fun r hr i ↦ ?_⟩
  simp_rw [markovStepOp_eKernel_eq_eKernelPhase]
  have hres := contDiff_two_eKernelPhase_of_bounded (lam := lam) (φ := φ) hr.1 hr.2
    ((hf_cd i).of_le (by simp)) hB₀
    (fun q ↦ by
      have h := hb₀ q i; simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
      exact h.trans (le_max_left _ _))
    (fun q ↦ by
      have h := hb₁ q i; simp only [norm_iteratedFDeriv_one, pow_zero, mul_one] at h
      exact h.trans ((le_max_left C₁ C₂).trans (le_max_right _ _)))
    (fun q ↦ by
      have h := hb₂ q i; rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
      simp only [pow_zero, mul_one] at h
      exact h.trans ((le_max_right C₁ C₂).trans (le_max_right _ _)))
  exact ⟨hres.1, fun p ↦ ⟨(hres.2.1 p).trans (by linarith), (hres.2.2.1 p).trans (by linarith),
    hres.2.2.2 p⟩⟩

private lemma abs_eCountCondKernel_one_sub_opR_le_of_bounded (φ : ℝ)
    {G : PhaseSpace d → ℝ} (hG : ContDiff ℝ 1 G) {B : ℝ} (hB : 0 ≤ B)
    (hb0 : ∀ q, |G q| ≤ B) (hb1 : ∀ q, ‖fderiv ℝ G q‖ ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (p : PhaseSpace d) :
    |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p -
      ∫ w : EuclideanSpace ℝ (Fin d), G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤
      B * (∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
        δ * (1 + ‖p‖) := by
  let M1 : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  let opR_p : ℝ := ∫ w : EuclideanSpace ℝ (Fin d),
    G (p.1, Real.cos φ • p.2 + Real.sin φ • w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
  have hmap0 : (eJumpNoiseMeasure d 1).map (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦ Z 0) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [eJumpNoiseMeasure_eq, Measure.pi_map_eval]; simp
  have hopR_eq : opR_p = ∫ _τ : Fin 1 → ℝ, ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
      G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0)
        ∂(eJumpNoiseMeasure d 1) ∂(orderStatMeasure 1 δ) := by
    have hev : opR_p = ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
        G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0) ∂(eJumpNoiseMeasure d 1) := by
      dsimp only [opR_p]
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable]
      exact (hG.continuous.comp (continuous_const.prodMk
        (continuous_const.add (continuous_const_smul _)))).aestronglyMeasurable
    simp [hev, measureReal_def]
  have hb0_poly : ∀ q : PhaseSpace d, |G q| ≤ B * (1 + ‖q‖) ^ 0 := fun q ↦ by
    simpa only [pow_zero, mul_one] using hb0 q
  have hint1 : Integrable G (eCountCondKernel (d := d) φ δ 1 p) :=
    integrable_eCountCondKernel_of_poly hδ0 1 p hG.continuous.measurable hb0_poly
  rw [eCountCondKernel_apply] at hint1
  have hmap_τ (τ : Fin 1 → ℝ) : ∫ x, G x ∂eJumpCondKernel (d := d) φ δ τ p =
      ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d), G (eJumpStep φ δ τ p Z) ∂(eJumpNoiseMeasure d 1) := by
    have hmZ : Measurable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦ eJumpStep φ δ τ p Z) :=
      (measurable_eJumpStep (d := d) φ δ 1).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [eJumpCondKernel_apply, integral_map hmZ.aemeasurable hG.continuous.aestronglyMeasurable]
  have hbind1 : markovStepOp (eCountCondKernel (d := d) φ δ 1) G p =
      ∫ τ : Fin 1 → ℝ, ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
        G (eJumpStep φ δ τ p Z) ∂(eJumpNoiseMeasure d 1) ∂(orderStatMeasure 1 δ) := by
    rw [markovStepOp_apply, eCountCondKernel_apply,
      Measure.integral_bind (measurable_eJumpCondKernel_curried φ δ 1 p).aemeasurable hint1]
    exact integral_congr_ae (ae_of_all _ fun τ ↦ hmap_τ τ)
  have h_int_τ : Integrable (fun τ : Fin 1 → ℝ ↦
      ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
        G (eJumpStep φ δ τ p Z) ∂(eJumpNoiseMeasure d 1)) (orderStatMeasure 1 δ) :=
    (Measure.integrable_integral_bind
      (measurable_eJumpCondKernel_curried φ δ 1 p) hint1).congr (ae_of_all _ fun τ ↦ hmap_τ τ)
  change |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p| ≤ B * M1 * δ * (1 + ‖p‖)
  rw [hbind1, hopR_eq, ← integral_sub h_int_τ (integrable_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h_ae_τ : ∀ᵐ τ ∂(orderStatMeasure 1 δ),
      ‖(∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
          G (eJumpStep φ δ τ p Z) ∂(eJumpNoiseMeasure d 1)) -
        ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
          G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0) ∂(eJumpNoiseMeasure d 1)‖ ≤
        B * M1 * δ * (1 + ‖p‖) := by
    filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := 1) hδ0] with τ hτ
    have hint_Z1 : Integrable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
        G (eJumpStep φ δ τ p Z)) (eJumpNoiseMeasure d 1) :=
      (integrable_const B).mono'
        ((hG.continuous.measurable.comp ((measurable_eJumpStep (d := d) φ δ 1).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
        (ae_of_all _ fun Z ↦ by simpa only [Real.norm_eq_abs] using hb0 _)
    have hint_Z2 : Integrable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
        G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0)) (eJumpNoiseMeasure d 1) :=
      (integrable_const B).mono'
        ((hG.continuous.measurable.comp (measurable_const.prodMk
          ((measurable_const_add _).comp
            ((measurable_const_smul (Real.sin φ)).comp
              (measurable_pi_apply 0))))).aestronglyMeasurable)
        (ae_of_all _ fun Z ↦ by simpa only [Real.norm_eq_abs] using hb0 _)
    rw [← integral_sub hint_Z1 hint_Z2]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_Z : Integrable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
        B * δ * (1 + ‖p‖) * (1 + ‖Z 0‖)) (eJumpNoiseMeasure d 1) := by
      have hstd : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖w‖)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        simpa only [pow_one] using integrable_const_add_norm_pow_stdGaussian d 1 zero_le_one
      rw [← hmap0] at hstd
      exact ((integrable_map_measure hstd.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mp hstd).const_mul _
    calc ∫ Z, ‖G (eJumpStep φ δ τ p Z) -
            G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0)‖ ∂(eJumpNoiseMeasure d 1)
        ≤ ∫ Z, B * δ * (1 + ‖p‖) * (1 + ‖Z 0‖) ∂(eJumpNoiseMeasure d 1) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_Z
            (ae_of_all _ fun Z ↦ ?_)
          let q₀ : PhaseSpace d := (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0)
          let q₁ : PhaseSpace d := eJumpStep φ δ τ p Z
          have hmvt : ‖G q₁ - G q₀‖ ≤ B * ‖q₁ - q₀‖ :=
            convex_univ.norm_image_sub_le_of_norm_fderiv_le
              (fun y _ ↦ hG.differentiable one_ne_zero y) (fun y _ ↦ hb1 y)
              (Set.mem_univ q₀) (Set.mem_univ q₁)
          have hdiff : ‖q₁ - q₀‖ ≤ δ * (1 + ‖p‖) * (1 + ‖Z 0‖) := by
            have hsnd : q₁.2 = q₀.2 := by simp [q₁, q₀, eJumpStep_def, coeffB_def]
            have hfst : ‖q₁.1 - q₀.1‖ ≤ δ * ‖p‖ + δ * ‖Z 0‖ := by
              have heq : q₁.1 - q₀.1 =
                  coeffA φ δ τ • p.2 + Real.sin φ • (aCoeff φ δ τ 1 • Z 0) := by
                simp [q₁, q₀, eJumpStep_def]; abel
              rw [heq]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (abs_coeffA_le hδ0 hτ.1 hτ.2) (norm_snd_le_phase p)
                  (norm_nonneg _) hδ0
              · rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
                calc |Real.sin φ| * (|aCoeff φ δ τ 1| * ‖Z 0‖)
                    ≤ 1 * (δ * ‖Z 0‖) := by
                      gcongr
                      · exact Real.abs_sin_le_one φ
                      · exact abs_aCoeff_le hδ0 hτ.1 hτ.2 1
                  _ = δ * ‖Z 0‖ := one_mul _
            rw [norm_phase_eq_max]; simp only [Prod.snd_sub, hsnd, sub_self, norm_zero,
              max_eq_left (norm_nonneg _)]
            refine hfst.trans ?_
            have hmul : ‖p‖ + ‖Z 0‖ ≤ (1 + ‖p‖) * (1 + ‖Z 0‖) := by
              nlinarith [norm_nonneg p, norm_nonneg (Z 0)]
            calc δ * ‖p‖ + δ * ‖Z 0‖ = δ * (‖p‖ + ‖Z 0‖) := by ring
              _ ≤ δ * ((1 + ‖p‖) * (1 + ‖Z 0‖)) := mul_le_mul_of_nonneg_left hmul hδ0
              _ = _ := by ring
          exact (hmvt.trans (mul_le_mul_of_nonneg_left hdiff hB)).trans_eq (by ring)
      _ = B * M1 * δ * (1 + ‖p‖) := by
          rw [integral_const_mul]
          have hM1_eq : ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d), (1 + ‖Z 0‖)
              ∂(eJumpNoiseMeasure d 1) = M1 := by
            dsimp only [M1]
            rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
          rw [hM1_eq]; ring
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
    h_ae_τ).trans_eq (by simp [measureReal_def])

/-- Second-order `O(δ²)` one-step expansion for `eKernelPhase lam φ δ` on any `C²` function with
uniformly bounded derivatives up to order `2` (without requiring compact position support). -/
theorem abs_eKernelPhase_sub_opE_le_of_bounded {lam : ℝ} (hlam : 0 ≤ lam) (φ : ℝ)
    {G : PhaseSpace d → ℝ} (hG : ContDiff ℝ 2 G) {B : ℝ} (hB : 0 ≤ B)
    (hb0 : ∀ q, |G q| ≤ B) (hb1 : ∀ q, ‖fderiv ℝ G q‖ ≤ B)
    (hb2 : ∀ q, ‖iteratedFDeriv ℝ 2 G q‖ ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ p : PhaseSpace d,
      |markovStepOp (eKernelPhase (d := d) lam φ δ) G p - G p -
        δ * (fderiv ℝ G p (p.2, 0) + lam * ((∫ w : EuclideanSpace ℝ (Fin d),
          G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) - G p))| ≤
        K * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hb0_poly : ∀ q : PhaseSpace d, |G q| ≤ B * (1 + ‖q‖) ^ 0 := fun q ↦ by
    simpa only [pow_zero, mul_one] using hb0 q
  have hb2' : ∀ q, ‖fderiv ℝ (fderiv ℝ G) q‖ ≤ B := fun q ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hb2 q
  let M1 : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hM1 : 0 ≤ M1 := integral_nonneg fun _ ↦ by positivity
  obtain ⟨K_t, hKt0, hKt⟩ := eCountCondKernel_tail_bound (φ := φ) lam (deg := 0) 2
    hG.continuous.measurable hB hb0_poly hlam
  let K : ℝ := lam ^ 2 * B + B + lam * B + lam * B * M1 + lam ^ 2 * B + K_t
  refine ⟨K, by positivity, fun δ hδ p ↦ ?_⟩
  let r : ℝ := lam * δ
  have hr : 0 ≤ r := mul_nonneg hlam hδ.1
  have hint : Integrable G (eKernelPhase (d := d) lam φ δ p) :=
    integrable_eKernelPhase_of_poly hδ.1 p hG.continuous.measurable hb0_poly
  have htsum := markovStepOp_eKernelPhase_eq_tsum lam φ δ p hint
  rw [Real.coe_toNNReal r hr] at htsum
  have hsumm := eCountCondKernel_poly_summable (φ := φ) hlam hδ.1 p hG.continuous.measurable
    hb0_poly
  rw [htsum, ← hsumm.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  have hn0 : markovStepOp (eCountCondKernel (d := d) φ δ 0) G p = G (p.1 + δ • p.2, p.2) := by
    rw [markovStepOp_apply, eCountCondKernel_zero_apply, integral_dirac]
  let q : PhaseSpace d := (p.1 + δ • p.2, p.2)
  have hp1_le : 1 ≤ (1 + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p]
  have hp_le : ‖p‖ ≤ (1 + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p]
  have h1p_le : 1 + ‖p‖ ≤ (1 + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p]
  have hqp_norm : ‖q - p‖ ≤ δ * ‖p‖ := by
    have hqp : q - p = (δ • p.2, 0) := by ext <;> simp [q]
    rw [hqp, norm_phase_eq_max, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hδ.1]
    exact mul_le_mul_of_nonneg_left (norm_snd_le_phase p) hδ.1
  have h_n0 : |Real.exp (-r) * G q - G p - (δ * fderiv ℝ G p (p.2, 0) - r * G p)| ≤
      (lam ^ 2 * B + B + lam * B) * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
    have hsplit : Real.exp (-r) * G q - G p - (δ * fderiv ℝ G p (p.2, 0) - r * G p) =
        (Real.exp (-r) - (1 - r)) * G q + (G q - G p - δ * fderiv ℝ G p (p.2, 0)) -
          r * (G q - G p) := by ring
    have h1 : |(Real.exp (-r) - (1 - r)) * G q| ≤ lam ^ 2 * B * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
      rw [abs_mul]
      calc |Real.exp (-r) - (1 - r)| * |G q| ≤ r ^ 2 * B :=
            mul_le_mul (abs_exp_neg_sub_one_sub_le hr) (hb0 q) (abs_nonneg _) (sq_nonneg r)
        _ = lam ^ 2 * B * δ ^ 2 * 1 := by dsimp only [r]; ring
        _ ≤ lam ^ 2 * B * δ ^ 2 * (1 + ‖p‖) ^ 2 := by gcongr
    have h2 : |G q - G p - δ * fderiv ℝ G p (p.2, 0)| ≤ B * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
      let γ : ℝ → PhaseSpace d := fun t ↦ p + t • (p.2, 0)
      have hγ_deriv : ∀ t ∈ Set.uIcc 0 δ,
          HasDerivAt (fun u ↦ G (γ u)) (fderiv ℝ G (γ t) (p.2, 0)) t := fun t _ ↦
        (hG1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (by
          convert ((hasDerivAt_id t).smul_const
            (p.2, (0 : EuclideanSpace ℝ (Fin d)))).const_add p using 1
          · rfl
          · simp)
      have hγ_cont : Continuous (fun t : ℝ ↦ fderiv ℝ G (γ t) (p.2, 0)) :=
        ((hG1.continuous_fderiv one_ne_zero).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
        (hγ_cont.intervalIntegrable 0 δ)
      have heq_int : G q - G p - δ * fderiv ℝ G p (p.2, 0) =
          ∫ t in (0 : ℝ)..δ, (fderiv ℝ G (γ t) (p.2, 0) - fderiv ℝ G p (p.2, 0)) := by
        have hγ0 : γ 0 = p := by simp [γ]
        have hγδ : γ δ = q := by ext <;> simp [γ, q]
        rw [hγ0, hγδ] at hftc
        rw [← hftc, intervalIntegral.integral_sub (hγ_cont.intervalIntegrable 0 δ)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [heq_int, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hδ.1).trans ?_
      have hint_b : ∀ t ∈ Icc 0 δ,
          ‖fderiv ℝ G (γ t) (p.2, 0) - fderiv ℝ G p (p.2, 0)‖ ≤ B * (1 + ‖p‖) ^ 2 * δ := by
        intro t ht
        have hmvt : ‖fderiv ℝ G (γ t) - fderiv ℝ G p‖ ≤ B * ‖γ t - p‖ :=
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun y _ ↦ (hG.fderiv_right (by norm_num)).differentiable one_ne_zero y)
            (fun y _ ↦ hb2' y) (Set.mem_univ p) (Set.mem_univ (γ t))
        have hp2_le : ‖(p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ ≤ 1 + ‖p‖ := by
          rw [norm_phase_eq_max, norm_zero, max_eq_left (norm_nonneg _)]
          exact (norm_snd_le_phase p).trans (by linarith)
        have hγdiff : ‖γ t - p‖ ≤ δ * (1 + ‖p‖) := by
          have : γ t - p = t • (p.2, 0) := by simp [γ]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact mul_le_mul ht.2 hp2_le (norm_nonneg _) hδ.1
        calc ‖fderiv ℝ G (γ t) (p.2, 0) - fderiv ℝ G p (p.2, 0)‖
            = ‖(fderiv ℝ G (γ t) - fderiv ℝ G p) (p.2, 0)‖ := by rw [sub_apply]
          _ ≤ ‖fderiv ℝ G (γ t) - fderiv ℝ G p‖ * ‖(p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (B * (δ * (1 + ‖p‖))) * (1 + ‖p‖) :=
              mul_le_mul (hmvt.trans (mul_le_mul_of_nonneg_left hγdiff hB)) hp2_le
                (norm_nonneg _) (mul_nonneg hB (mul_nonneg hδ.1 (by positivity)))
          _ = B * (1 + ‖p‖) ^ 2 * δ := by ring
      refine (intervalIntegral.integral_mono_on hδ.1
        (((hγ_cont.sub continuous_const).norm).intervalIntegrable 0 δ) intervalIntegrable_const
        hint_b).trans ?_
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact le_of_eq (by ring)
    have h3 : |r * (G q - G p)| ≤ lam * B * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
      have hmvt : |G q - G p| ≤ B * ‖q - p‖ := by
        simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun y _ ↦ hG1.differentiable one_ne_zero y) (fun y _ ↦ hb1 y)
          (Set.mem_univ p) (Set.mem_univ q)
      rw [abs_mul, abs_of_nonneg hr]
      calc r * |G q - G p| ≤ (lam * δ) * (B * (δ * ‖p‖)) :=
            mul_le_mul_of_nonneg_left (hmvt.trans (mul_le_mul_of_nonneg_left hqp_norm hB)) hr
        _ = lam * B * δ ^ 2 * ‖p‖ := by ring
        _ ≤ lam * B * δ ^ 2 * (1 + ‖p‖) ^ 2 := by gcongr
    rw [hsplit]
    have htri : ∀ x y z : ℝ, |x + y - z| ≤ |x| + |y| + |z| := fun x y z ↦
      (abs_sub _ _).trans (add_le_add (abs_add_le x y) le_rfl)
    exact (htri _ _ _).trans (by linarith only [h1, h2, h3])
  have h_n1 : |Real.exp (-r) * r * markovStepOp (eCountCondKernel (d := d) φ δ 1) G p -
      r * ∫ w : EuclideanSpace ℝ (Fin d), G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤
      (lam * B * M1 + lam ^ 2 * B) * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
    let opR_p : ℝ := ∫ w : EuclideanSpace ℝ (Fin d),
      G (p.1, Real.cos φ • p.2 + Real.sin φ • w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
    have hmc1 : |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p| ≤ B := by
      rw [markovStepOp_apply, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B)
        (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hb0 y)).trans_eq
        (by simp [measureReal_def]))
    have hdiff_1 : |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p| ≤
        B * M1 * δ * (1 + ‖p‖) :=
      abs_eCountCondKernel_one_sub_opR_le_of_bounded φ hG1 hB hb0 hb1 hδ.1 p
    have ht1 : |r * (markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p)| ≤
        lam * B * M1 * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hr]
      calc r * |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p|
          ≤ (lam * δ) * (B * M1 * δ * (1 + ‖p‖)) := mul_le_mul_of_nonneg_left hdiff_1 hr
        _ = lam * B * M1 * δ ^ 2 * (1 + ‖p‖) := by ring
        _ ≤ lam * B * M1 * δ ^ 2 * (1 + ‖p‖) ^ 2 := by gcongr
    have ht2 : |(Real.exp (-r) - 1) * r *
        markovStepOp (eCountCondKernel (d := d) φ δ 1) G p| ≤
        lam ^ 2 * B * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr]
      calc |Real.exp (-r) - 1| * r * |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p|
          ≤ r * r * B := by gcongr; exact abs_exp_neg_sub_one_le hr
        _ = lam ^ 2 * B * δ ^ 2 * 1 := by dsimp only [r]; ring
        _ ≤ lam ^ 2 * B * δ ^ 2 * (1 + ‖p‖) ^ 2 := by gcongr
    rw [show Real.exp (-r) * r * markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - r * opR_p =
        r * (markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p) +
        (Real.exp (-r) - 1) * r * markovStepOp (eCountCondKernel (d := d) φ δ 1) G p by ring]
    exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
  have htail : |∑' k : ℕ, Real.exp (-r) * (r ^ (k + 2) / ((k + 2).factorial : ℝ)) *
      markovStepOp (eCountCondKernel (d := d) φ δ (k + 2)) G p| ≤
      K_t * δ ^ 2 * (1 + ‖p‖) ^ 2 := by
    have h := hKt δ hδ.1 hδ.2 p; simp only [pow_zero, mul_one] at h
    exact (show _ ≤ K_t * δ ^ 2 * 1 by linarith only [h]).trans (by gcongr)
  simp only [pow_zero, pow_one, div_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, mul_one, hn0]
  rw [show Real.exp (-r) * G q + Real.exp (-r) * r *
        markovStepOp (eCountCondKernel (d := d) φ δ 1) G p +
      (∑' k : ℕ, Real.exp (-r) * (r ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + 2)) G p) - G p -
      δ * (fderiv ℝ G p (p.2, 0) + lam * (∫ w, G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) - G p)) =
      (Real.exp (-r) * G q - G p - (δ * fderiv ℝ G p (p.2, 0) - r * G p)) +
      (Real.exp (-r) * r * markovStepOp (eCountCondKernel (d := d) φ δ 1) G p -
        r * ∫ w, G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
      (∑' k : ℕ, Real.exp (-r) * (r ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + 2)) G p) by dsimp only [r]; ring]
  have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z ↦
    (abs_add_le _ _).trans (add_le_add (abs_add_le x y) le_rfl)
  exact (htri _ _ _).trans (by dsimp only [K]; linarith only [h_n0, h_n1, htail])

private lemma tendsto_eKernel_slope_of_bounded {lam : ℝ} (hlam : 0 ≤ lam) (φ : ℝ)
    {g : RegimeState d m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg_cd : ∀ i, ContDiff ℝ 2 (fun p : PhaseSpace d ↦ g (p, i)))
    (hb0 : ∀ p i, |g (p, i)| ≤ B)
    (hb1 : ∀ p i, ‖fderiv ℝ (fun q : PhaseSpace d ↦ g (q, i)) p‖ ≤ B)
    (hb2 : ∀ p i, ‖iteratedFDeriv ℝ 2 (fun q : PhaseSpace d ↦ g (q, i)) p‖ ≤ B)
    (z : RegimeState d m) :
    Tendsto (fun δ : ℝ ↦ (markovStepOp (eKernel lam φ δ) g z - g z) / δ)
      (𝓝[>] 0) (𝓝 (opE φ lam g z)) := by
  rcases z with ⟨p, i⟩
  obtain ⟨K, hK0, hK⟩ := abs_eKernelPhase_sub_opE_le_of_bounded (d := d) hlam φ
    (hg_cd i) hB (fun q ↦ hb0 q i) (fun q ↦ hb1 q i) (fun q ↦ hb2 q i)
  have hgrad : fderiv ℝ (fun q : PhaseSpace d ↦ g (q, i)) p (p.2, 0) =
      ⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ :=
    (inner_gradient_fst_slice_eq_fderiv ((hg_cd i).differentiable (by norm_num) p) p.2).symm
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := K * (1 + ‖p‖) ^ 2
  have hM0 : 0 ≤ M := mul_nonneg hK0 (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hε (by linarith : 0 < M + 1)))]
    with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
  rw [Real.dist_eq, markovStepOp_eKernel_eq_eKernelPhase, opE_apply, opR_apply, ← hgrad]
  set E_val : ℝ := fderiv ℝ (fun q ↦ g (q, i)) p (p.2, 0) + lam * ((∫ w : EuclideanSpace ℝ (Fin d),
    g ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) -
    g (p, i))
  set P_val : ℝ := markovStepOp (eKernelPhase (d := d) lam φ δ) (fun q ↦ g (q, i)) p
  have hnum : |P_val - g (p, i) - δ * E_val| ≤ K * δ ^ 2 * (1 + ‖p‖) ^ 2 :=
    hK δ ⟨hδ_pos.le, hδ1⟩ p
  have hdiv : |(P_val - g (p, i)) / δ - E_val| = |P_val - g (p, i) - δ * E_val| / δ := by
    rw [show (P_val - g (p, i)) / δ - E_val = (P_val - g (p, i) - δ * E_val) / δ by
      field_simp [hδ_pos.ne'], abs_div, abs_of_pos hδ_pos]
  rw [hdiv]
  calc |P_val - g (p, i) - δ * E_val| / δ ≤ (K * δ ^ 2 * (1 + ‖p‖) ^ 2) / δ :=
        div_le_div_of_nonneg_right hnum hδ_pos.le
    _ = M * δ := by dsimp only [M]; field_simp [hδ_pos.ne']
    _ < (M + 1) * (ε / (M + 1)) := by
        have hlt : δ < ε / (M + 1) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
        nlinarith [hδ_pos, hM0]
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Commutation of the `E`-step semigroup `markovStepOp (eKernel lam φ r)` with its generator
`opE φ lam` on smooth compactly-supported observables (`0 ≤ lam`, `r ∈ [0, 1]`). -/
theorem markovStepOp_eKernel_opE_comm {lam : ℝ} (hlam : 0 ≤ lam) (φ : ℝ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {f : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d ↦ f (p, i)))
    (hf_supp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (z : RegimeState d m) :
    markovStepOp (eKernel lam φ r) (opE φ lam f) z =
      opE φ lam (markovStepOp (eKernel lam φ r) f) z := by
  have hreg2 : IsSmoothCompactXPoly 2 0 f :=
    (inMixedClass_of_contDiff_hasCompactSupport 2 hf_cd hf_supp).isSmoothCompactXPoly
  obtain ⟨_, _, hbd⟩ := (isSmoothCompactXPoly_def 2 0 f).mp hreg2
  obtain ⟨C₀, _, hb₀⟩ := hbd 0 (Nat.zero_le 2)
  have hf_meas (i : Fin m) : Measurable (fun p : PhaseSpace d ↦ f (p, i)) :=
    (hf_cd i).continuous.measurable
  have hf_poly : ∀ (p : PhaseSpace d) (i : Fin m), |f (p, i)| ≤ C₀ * (1 + ‖p‖) ^ 0 := fun p i ↦ by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb₀ p i
  obtain ⟨B, hB, hBr⟩ := contDiff_markovStepOp_eKernel_bounded lam φ hf_cd hf_supp
  have hlim1 : Tendsto (fun δ : ℝ ↦
      (markovStepOp (eKernel lam φ (r + δ)) f z - markovStepOp (eKernel lam φ r) f z) / δ)
      (𝓝[>] 0) (𝓝 (opE φ lam (markovStepOp (eKernel lam φ r) f) z)) := by
    refine (tendsto_eKernel_slope_of_bounded hlam φ hB (fun i ↦ (hBr r hr i).1)
      (fun p i ↦ ((hBr r hr i).2 p).1) (fun p i ↦ ((hBr r hr i).2 p).2.1)
      (fun p i ↦ ((hBr r hr i).2 p).2.2) z).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [markovStepOp_eKernel_comp_of_poly (φ := φ) hlam hr.1 (le_of_lt hδ) hf_meas hf_poly z]
  have hlim2 : Tendsto (fun δ : ℝ ↦
      (markovStepOp (eKernel lam φ (r + δ)) f z - markovStepOp (eKernel lam φ r) f z) / δ)
      (𝓝[>] 0) (𝓝 (markovStepOp (eKernel lam φ r) (opE φ lam f) z)) := by
    rcases z with ⟨p, i⟩
    have hreg1 : IsSmoothCompactXPolySlice 1 0 (fun q ↦ f (q, i)) :=
      isSmoothCompactXPolySlice_mono (by decide) le_rfl (isSmoothCompactXPoly_iff_slice.mp hreg2 i)
    obtain ⟨K₁, hK₁, hK₁_bd⟩ := abs_eKernelPhase_sub_id_le lam φ hreg1 hlam
    have hrew : (fun δ : ℝ ↦
        (markovStepOp (eKernel lam φ (r + δ)) f (p, i) -
          markovStepOp (eKernel lam φ r) f (p, i)) / δ) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦ ∫ q : PhaseSpace d,
          (markovStepOp (eKernelPhase (d := d) lam φ δ) (fun u ↦ f (u, i)) q - f (q, i)) / δ
            ∂(eKernelPhase (d := d) lam φ r p) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have hcomp := markovStepOp_eKernel_comp_of_poly (φ := φ) hlam hδ.1.le hr.1 hf_meas hf_poly
        (p, i)
      rw [add_comm δ r] at hcomp
      rw [hcomp, markovStepOp_eKernel_eq_eKernelPhase, markovStepOp_eKernel_eq_eKernelPhase,
        markovStepOp_apply, markovStepOp_apply]
      simp_rw [markovStepOp_eKernel_eq_eKernelPhase]
      have hint_δ : Integrable (fun q ↦ markovStepOp (eKernelPhase (d := d) lam φ δ)
          (fun u ↦ f (u, i)) q) (eKernelPhase (d := d) lam φ r p) := by
        have hm_eq : (fun q ↦ markovStepOp (eKernelPhase (d := d) lam φ δ)
            (fun u ↦ f (u, i)) q) =
            fun q ↦ markovStepOp (eKernel lam φ δ) f (q, i) :=
          funext fun q ↦ (markovStepOp_eKernel_eq_eKernelPhase lam φ δ f q i).symm
        refine integrable_eKernelPhase_of_poly hr.1 p
          (hm_eq ▸ (hBr δ ⟨hδ.1.le, hδ.2.le⟩ i).1.continuous.measurable)
          (C := B) (deg := 0) fun q ↦ ?_
        simpa only [pow_zero, mul_one, markovStepOp_eKernel_eq_eKernelPhase] using
          ((hBr δ ⟨hδ.1.le, hδ.2.le⟩ i).2 q).1
      have hint_0 : Integrable (fun q ↦ f (q, i)) (eKernelPhase (d := d) lam φ r p) :=
        integrable_eKernelPhase_of_poly hr.1 p (hf_meas i) (fun q ↦ hf_poly q i)
      rw [← integral_sub hint_δ hint_0, ← integral_div]
    rw [markovStepOp_eKernel_eq_eKernelPhase (f := opE φ lam f), markovStepOp_apply]
    refine (tendsto_integral_filter_of_dominated_convergence
      (bound := fun q : PhaseSpace d ↦ K₁ * (1 + ‖q‖)) ?_ ?_ ?_ ?_).congr' hrew.symm
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have hm_eq : (fun q ↦ markovStepOp (eKernelPhase (d := d) lam φ δ)
          (fun u ↦ f (u, i)) q) =
          fun q ↦ markovStepOp (eKernel lam φ δ) f (q, i) :=
        funext fun q ↦ (markovStepOp_eKernel_eq_eKernelPhase lam φ δ f q i).symm
      have hm : Measurable (fun q ↦ markovStepOp (eKernelPhase (d := d) lam φ δ)
          (fun u ↦ f (u, i)) q) :=
        hm_eq ▸ (hBr δ ⟨hδ.1.le, hδ.2.le⟩ i).1.continuous.measurable
      exact ((hm.sub (hf_meas i)).div_const δ).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      refine ae_of_all _ fun q ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hδ.1]
      have h := hK₁_bd δ hδ.1.le hδ.2.le q; simp only [zero_add, pow_one] at h
      calc |markovStepOp (eKernelPhase (d := d) lam φ δ) (fun u ↦ f (u, i)) q - f (q, i)| / δ
          ≤ (K₁ * δ * (1 + ‖q‖)) / δ := div_le_div_of_nonneg_right h hδ.1.le
        _ = K₁ * (1 + ‖q‖) := by field_simp [hδ.1.ne']
    · refine integrable_eKernelPhase_of_poly hr.1 p (by fun_prop) (C := K₁) (deg := 1) fun q ↦ ?_
      rw [pow_one, abs_of_nonneg (by positivity)]
    · refine ae_of_all _ fun q ↦ ?_
      have h0eq (j : Fin m) : (fun u : PhaseSpace d ↦ markovStepOp (eKernel lam φ 0) f (u, j)) =
          fun u ↦ f (u, j) := funext fun u ↦ by
        rw [markovStepOp_apply, eKernel_zero, Kernel.id_apply, integral_dirac]
      have hslope := tendsto_eKernel_slope_of_bounded hlam φ hB
        (fun j ↦ h0eq j ▸ (hBr 0 ⟨le_rfl, zero_le_one⟩ j).1)
        (fun u j ↦ by simpa only [congrFun (h0eq j) u] using
          ((hBr 0 ⟨le_rfl, zero_le_one⟩ j).2 u).1)
        (fun u j ↦ by simpa only [h0eq j] using ((hBr 0 ⟨le_rfl, zero_le_one⟩ j).2 u).2.1)
        (fun u j ↦ by simpa only [h0eq j] using ((hBr 0 ⟨le_rfl, zero_le_one⟩ j).2 u).2.2) (q, i)
      simpa only [markovStepOp_eKernel_eq_eKernelPhase] using hslope
  exact tendsto_nhds_unique hlim2 hlim1

private lemma continuousOn_markovStepOp_eKernel_of_isSmoothCompactXPoly {lam : ℝ} (hlam : 0 ≤ lam)
    (φ : ℝ) {deg : ℕ} {g : RegimeState d m → ℝ} (hg : IsSmoothCompactXPoly 1 deg g)
    (z : RegimeState d m) :
    ContinuousOn (fun r : ℝ ↦ markovStepOp (eKernel lam φ r) g z) (Icc 0 1) := by
  rcases z with ⟨p, i⟩
  obtain ⟨hcd, _, hbd⟩ := (isSmoothCompactXPoly_def 1 deg g).mp hg
  obtain ⟨C₀, _, hb₀⟩ := hbd 0 (Nat.zero_le 1)
  have hg_meas (j : Fin m) : Measurable (fun q : PhaseSpace d ↦ g (q, j)) :=
    (hcd j).continuous.measurable
  have hg_poly : ∀ (q : PhaseSpace d) (j : Fin m), |g (q, j)| ≤ C₀ * (1 + ‖q‖) ^ deg := fun q j ↦ by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb₀ q j
  obtain ⟨K₁, hK₁, hK₁_bd⟩ := abs_eKernelPhase_sub_id_le lam φ
    (isSmoothCompactXPoly_iff_slice.mp hg i) hlam
  obtain ⟨K₂, hK₂, hK₂_bd⟩ := integral_one_add_norm_pow_eKernelPhase_le (d := d) lam φ hlam
    zero_le_one (deg + 1)
  have hstep_le : ∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1, r₁ ≤ r₂ →
      |markovStepOp (eKernel lam φ r₂) g (p, i) - markovStepOp (eKernel lam φ r₁) g (p, i)| ≤
        K₁ * K₂ * (1 + ‖p‖) ^ (deg + 1) * (r₂ - r₁) := by
    intro r₁ hr₁ r₂ hr₂ hle
    let δ : ℝ := r₂ - r₁
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hle
    have hδ1 : δ ≤ 1 := by linarith [hr₁.1, hr₂.2]
    have hcomp := markovStepOp_eKernel_comp_of_poly (φ := φ) hlam hδ0 hr₁.1 hg_meas hg_poly (p, i)
    rw [show δ + r₁ = r₂ by dsimp only [δ]; ring] at hcomp
    rw [hcomp, markovStepOp_eKernel_eq_eKernelPhase, markovStepOp_eKernel_eq_eKernelPhase,
      markovStepOp_apply, markovStepOp_apply]
    simp_rw [markovStepOp_eKernel_eq_eKernelPhase]
    have hint1 : Integrable (fun q ↦ markovStepOp (eKernelPhase (d := d) lam φ δ)
        (fun u ↦ g (u, i)) q) (eKernelPhase (d := d) lam φ r₁ p) := by
      have hm : Measurable (fun q ↦ markovStepOp (eKernelPhase (d := d) lam φ δ)
          (fun u ↦ g (u, i)) q) :=
        ((hg_meas i).stronglyMeasurable.integral_kernel
          (κ := eKernelPhase (d := d) lam φ δ)).measurable
      obtain ⟨K_d, _, hKd⟩ := integral_one_add_norm_pow_eKernelPhase_le (d := d) lam φ hlam
        zero_le_one deg
      refine integrable_eKernelPhase_of_poly hr₁.1 p hm (C := |C₀| * K_d) (deg := deg) fun q ↦ ?_
      rw [markovStepOp_apply, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : Integrable (fun u : PhaseSpace d ↦ |C₀| * (1 + ‖u‖) ^ deg)
          (eKernelPhase (d := d) lam φ δ q) :=
        integrable_eKernelPhase_of_poly hδ0 q (by fun_prop) (C := |C₀|) (deg := deg) fun u ↦ by
          rw [abs_of_nonneg (by positivity)]
      calc ∫ u, ‖g (u, i)‖ ∂eKernelPhase (d := d) lam φ δ q
          ≤ ∫ u, |C₀| * (1 + ‖u‖) ^ deg ∂eKernelPhase (d := d) lam φ δ q :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
              (ae_of_all _ fun u ↦ by
                dsimp only; rw [Real.norm_eq_abs]
                exact (hg_poly u i).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀)
                  (by positivity)))
        _ = |C₀| * ∫ u, (1 + ‖u‖) ^ deg ∂eKernelPhase (d := d) lam φ δ q := integral_const_mul _ _
        _ ≤ |C₀| * (K_d * (1 + ‖q‖) ^ deg) :=
            mul_le_mul_of_nonneg_left (hKd δ ⟨hδ0, hδ1⟩ q) (abs_nonneg C₀)
        _ = |C₀| * K_d * (1 + ‖q‖) ^ deg := by ring
    have hint0 : Integrable (fun q ↦ g (q, i)) (eKernelPhase (d := d) lam φ r₁ p) :=
      integrable_eKernelPhase_of_poly hr₁.1 p (hg_meas i) (fun q ↦ hg_poly q i)
    rw [← integral_sub hint1 hint0, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : Integrable (fun q : PhaseSpace d ↦ K₁ * δ * (1 + ‖q‖) ^ (deg + 1))
        (eKernelPhase (d := d) lam φ r₁ p) :=
      integrable_eKernelPhase_of_poly hr₁.1 p (by fun_prop) (C := K₁ * δ) (deg := deg + 1)
        fun q ↦ by rw [abs_of_nonneg (by positivity)]
    calc ∫ q, ‖markovStepOp (eKernelPhase (d := d) lam φ δ) (fun u ↦ g (u, i)) q - g (q, i)‖
            ∂eKernelPhase (d := d) lam φ r₁ p
        ≤ ∫ q, K₁ * δ * (1 + ‖q‖) ^ (deg + 1) ∂eKernelPhase (d := d) lam φ r₁ p :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
            (ae_of_all _ fun q ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hK₁_bd δ hδ0 hδ1 q)
      _ = (K₁ * δ) * ∫ q, (1 + ‖q‖) ^ (deg + 1) ∂eKernelPhase (d := d) lam φ r₁ p :=
          integral_const_mul _ _
      _ ≤ (K₁ * δ) * (K₂ * (1 + ‖p‖) ^ (deg + 1)) :=
          mul_le_mul_of_nonneg_left (hK₂_bd r₁ hr₁ p) (by positivity)
      _ = K₁ * K₂ * (1 + ‖p‖) ^ (deg + 1) * δ := by ring
  let Lc : ℝ := K₁ * K₂ * (1 + ‖p‖) ^ (deg + 1)
  have hLc : 0 ≤ Lc := by positivity
  refine Metric.continuousOn_iff.mpr fun r hr ε hε ↦ ⟨ε / (Lc + 1), div_pos hε (by linarith),
    fun r' hr' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hbound : |markovStepOp (eKernel lam φ r') g (p, i) -
      markovStepOp (eKernel lam φ r) g (p, i)| ≤ Lc * |r' - r| := by
    rcases le_total r r' with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep_le r hr r' hr' hle
    · rw [abs_sub_comm, abs_sub_comm r' r, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep_le r' hr' r hr hle
  calc _ ≤ Lc * |r' - r| := hbound
    _ < (Lc + 1) * (ε / (Lc + 1)) := by nlinarith [abs_nonneg (r' - r)]
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- One-step fundamental theorem of calculus for `eKernel` on smooth compactly-supported
observables (`0 ≤ lam`, `0 ≤ s ≤ 1`). -/
theorem markovStepOp_eKernel_sub_eq_integral {lam : ℝ} (hlam : 0 ≤ lam) (φ : ℝ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {f : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d ↦ f (p, i)))
    (hf_supp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (z : RegimeState d m) :
    markovStepOp (eKernel lam φ s) f z - f z =
      ∫ r in (0 : ℝ)..s, opE φ lam (markovStepOp (eKernel lam φ r) f) z := by
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs1
  have hreg2 : IsSmoothCompactXPoly 2 0 f :=
    (inMixedClass_of_contDiff_hasCompactSupport 2 hf_cd hf_supp).isSmoothCompactXPoly
  have hcont_f : ContinuousOn (fun r ↦ markovStepOp (eKernel lam φ r) f z) (Icc 0 s) :=
    (continuousOn_markovStepOp_eKernel_of_isSmoothCompactXPoly hlam φ
      (hreg2.mono (by decide) le_rfl) z).mono hsub
  have hcont_opE :
      ContinuousOn (fun r ↦ opE φ lam (markovStepOp (eKernel lam φ r) f) z) (Icc 0 s) :=
    ((continuousOn_markovStepOp_eKernel_of_isSmoothCompactXPoly hlam φ (hreg2.opE φ lam) z).mono
      hsub).congr fun r hr ↦ (markovStepOp_eKernel_opE_comm hlam φ (hsub hr) hf_cd hf_supp z).symm
  obtain ⟨_, _, hbd⟩ := (isSmoothCompactXPoly_def 2 0 f).mp hreg2
  obtain ⟨C₀, _, hb₀⟩ := hbd 0 (Nat.zero_le 2)
  have hf_meas (i : Fin m) : Measurable (fun p : PhaseSpace d ↦ f (p, i)) :=
    (hf_cd i).continuous.measurable
  have hf_poly : ∀ (p : PhaseSpace d) (i : Fin m), |f (p, i)| ≤ C₀ * (1 + ‖p‖) ^ 0 := fun p i ↦ by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb₀ p i
  obtain ⟨B, hB, hBr⟩ := contDiff_markovStepOp_eKernel_bounded lam φ hf_cd hf_supp
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) s,
      HasDerivWithinAt (fun t ↦ markovStepOp (eKernel lam φ t) f z)
        (opE φ lam (markovStepOp (eKernel lam φ r) f) z) (Ioi r) r := fun r hr ↦ by
    have hr1 : r ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hr)
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope := tendsto_eKernel_slope_of_bounded hlam φ hB (fun i ↦ (hBr r hr1 i).1)
      (fun p i ↦ ((hBr r hr1 i).2 p).1) (fun p i ↦ ((hBr r hr1 i).2 p).2.1)
      (fun p i ↦ ((hBr r hr1 i).2 p).2.2) z
    have hshift : Tendsto (fun t : ℝ ↦ t - r) (𝓝[>] r) (𝓝[>] 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t - r) (𝓝 r) (𝓝 (r - r)) :=
        (continuous_id.sub continuous_const).continuousAt
      rw [sub_self] at h1
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h1.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht)
    rw [show Ioi r \ {r} = Ioi r from Set.sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)]
    refine (hslope.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hadd := markovStepOp_eKernel_comp_of_poly (φ := φ) hlam hr1.1 (sub_pos.mpr ht).le
      hf_meas hf_poly z
    rw [add_sub_cancel] at hadd
    simp only [Function.comp_apply, slope_def_field, hadd]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs0 hcont_f hderiv
    (hcont_opE.intervalIntegrable_of_Icc hs0)
  have h0 : markovStepOp (eKernel lam φ 0) f z = f z := by
    rw [markovStepOp_apply, eKernel_zero, Kernel.id_apply, integral_dirac]
  rw [h0] at hftc
  exact hftc.symm

end EKernelRegularityAndFTC

/-! ### 4. Uniform One-Step `lyapunovW` Bounds for `sKernel`, `eKernel`, and `bKernel` -/

section OneStepLyapunovBounds

/-- Uniform one-step `lyapunovW` bound for the switching kernel `sKernel`. -/
theorem abs_markovStepOp_sKernel_le
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))
    {a b c : ℝ} (s M : ℝ) {g : RegimeState d m → ℝ}
    (hg : ∀ z, |g z| ≤ M * lyapunovW a b c z.1) (z : RegimeState d m) :
    |markovStepOp (sKernel Q hQm s) g z| ≤ M * lyapunovW a b c z.1 := by
  classical
  rcases z with ⟨p, i⟩
  by_cases h : (Q p.1).IsMarkovGenerator ∧ 0 ≤ s
  · let Q₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ Q p.1
    have hst := Matrix.isStochasticMatrix_exp_smul h.1 h.2
    have hkeq : sKernel Q hQm s (p, i) = sKernel Q₀ (fun _ _ ↦ measurable_const) s (p, i) := by
      simp [sKernel_apply, Q₀]
    rw [markovStepOp_apply, hkeq, ← markovStepOp_apply,
      markovStepOp_sKernel_eq_sum (Q := Q₀) (fun _ _ ↦ measurable_const) (fun _ ↦ h.1) h.2]
    calc |∑ j : Fin m, NormedSpace.exp (s • Q₀ p.1) i j * g (p, j)|
        ≤ ∑ j : Fin m, |NormedSpace.exp (s • Q₀ p.1) i j * g (p, j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, NormedSpace.exp (s • Q₀ p.1) i j * |g (p, j)| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hst.nonneg i j)]
      _ ≤ ∑ j : Fin m, NormedSpace.exp (s • Q₀ p.1) i j * (M * lyapunovW a b c p) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hg (p, j)) (hst.nonneg i j)
      _ = (∑ j : Fin m, NormedSpace.exp (s • Q₀ p.1) i j) * (M * lyapunovW a b c p) := by
          rw [Finset.sum_mul]
      _ = M * lyapunovW a b c p := by rw [hst.row_sum i, one_mul]
  · rw [markovStepOp_apply, sKernel_apply, sStepMatrixKernel_apply]
    simp only [h, ↓reduceIte, Measure.dirac_prod_dirac, integral_dirac]
    exact hg (p, i)

/-- Uniform one-step `lyapunovW` bound for the velocity-position refreshment kernel `eKernel`
over `s ∈ [0, 1]`. -/
theorem abs_markovStepOp_eKernel_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) {lam : ℝ} (hlam : 0 ≤ lam) (φ : ℝ) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ M : ℝ, 0 ≤ M →
      ∀ g : RegimeState d m → ℝ, Measurable g →
        (∀ z, |g z| ≤ M * lyapunovW a b c z.1) →
        ∀ z, |markovStepOp (eKernel lam φ s) g z| ≤ C_E * M * lyapunovW a b c z.1 := by
  obtain ⟨c_lo, hc_lo, c_hi, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  obtain ⟨K, hK0, hK⟩ := integral_one_add_norm_pow_eKernelPhase_le (d := d) lam φ hlam
    zero_le_one 2
  let β : ℝ := max 1 (2 * c_hi)
  let γ : ℝ := 2 * max 1 c_lo⁻¹
  have hβ : 0 ≤ β := zero_le_one.trans (le_max_left _ _)
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  have hW_upper (q : PhaseSpace d) : lyapunovW a b c q ≤ β * (1 + ‖q‖) ^ 2 := by
    rw [lyapunovW_apply]
    have hq_sq : 1 + ‖q‖ ^ 2 ≤ (1 + ‖q‖) ^ 2 := by nlinarith [norm_nonneg q]
    nlinarith [(hcoer q).2, sum_sq_le_two_mul_norm_phase_sq q,
      le_max_left (1 : ℝ) (2 * c_hi), le_max_right (1 : ℝ) (2 * c_hi), sq_nonneg ‖q‖]
  have hW_lower (p : PhaseSpace d) : (1 + ‖p‖) ^ 2 ≤ γ * lyapunovW a b c p := by
    rw [lyapunovW_apply]
    have hsq : ‖p‖ ^ 2 ≤ c_lo⁻¹ * lyapunovQuad a b c p := by
      have hmul := mul_le_mul_of_nonneg_left (hcoer p).1 (inv_nonneg.mpr hc_lo.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc_lo.ne', one_mul] at hmul
      exact (norm_phase_sq_le p).trans hmul
    have hVp : 0 ≤ lyapunovQuad a b c p := lyapunovQuad_nonneg ha hb hdisc p
    have hγ1 : 2 ≤ γ := by dsimp only [γ]; linarith [le_max_left (1 : ℝ) c_lo⁻¹]
    have hγ2 : 2 * c_lo⁻¹ ≤ γ := by dsimp only [γ]; linarith [le_max_right (1 : ℝ) c_lo⁻¹]
    nlinarith [sq_nonneg (1 - ‖p‖)]
  refine ⟨β * K * γ, by positivity, fun s hs M hM g _ hg_bd ⟨p, i⟩ ↦ ?_⟩
  rw [markovStepOp_eKernel_eq_eKernelPhase, markovStepOp_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdom : Integrable (fun q : PhaseSpace d ↦ (M * β) * (1 + ‖q‖) ^ 2)
      (eKernelPhase (d := d) lam φ s p) :=
    integrable_eKernelPhase_of_poly hs.1 p (by fun_prop) (C := M * β) (deg := 2) fun q ↦ by
      rw [abs_of_nonneg (by positivity)]
  calc ∫ q, ‖g (q, i)‖ ∂eKernelPhase (d := d) lam φ s p
      ≤ ∫ q, (M * β) * (1 + ‖q‖) ^ 2 ∂eKernelPhase (d := d) lam φ s p :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
          (ae_of_all _ fun q ↦ by
            dsimp only; rw [Real.norm_eq_abs]
            exact (hg_bd (q, i)).trans
              ((mul_le_mul_of_nonneg_left (hW_upper q) hM).trans_eq (by ring)))
    _ = (M * β) * ∫ q, (1 + ‖q‖) ^ 2 ∂eKernelPhase (d := d) lam φ s p := integral_const_mul _ _
    _ ≤ (M * β) * (K * (1 + ‖p‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (hK s hs p) (mul_nonneg hM hβ)
    _ ≤ (M * β) * (K * (γ * lyapunovW a b c p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW_lower p) hK0) (mul_nonneg hM hβ)
    _ = (β * K * γ) * M * lyapunovW a b c p := by ring

/-- Uniform one-step `lyapunovW` bound for the deterministic velocity-kick kernel `bKernel` over
`s ∈ [0, 1]` under `IsAssumption1`. -/
theorem abs_markovStepOp_bKernel_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b)
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {L Lq qBound : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ M : ℝ, 0 ≤ M →
      ∀ g : RegimeState d m → ℝ,
        (∀ z, |g z| ≤ M * lyapunovW a b c z.1) →
        ∀ z, |markovStepOp (bKernel U s) g z| ≤ C_B * M * lyapunovW a b c z.1 := by
  obtain ⟨c_lo, hc_lo, c_hi, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  let G₀ : ℝ := ∑ j : Fin m, ‖gradient (U j) 0‖
  have hG₀ : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hgrad_bd (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
      ‖gradient (U i) x‖ ≤ L * ‖x‖ + G₀ := by
    have hlip := h1.grad_lipschitz i x 0; rw [sub_zero] at hlip
    have h0 : ‖gradient (U i) 0‖ ≤ G₀ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (gradient (U j) 0)) (Finset.mem_univ i)
    calc ‖gradient (U i) x‖ = ‖(gradient (U i) x - gradient (U i) 0) + gradient (U i) 0‖ := by
          abel_nf
      _ ≤ ‖gradient (U i) x - gradient (U i) 0‖ + ‖gradient (U i) 0‖ := norm_add_le _ _
      _ ≤ L * ‖x‖ + G₀ := add_le_add hlip h0
  let C_B : ℝ := max (1 + 3 * c_hi * G₀ ^ 2) (c_hi * (1 + 3 * L ^ 2 + 3) / c_lo)
  refine ⟨C_B, by dsimp only [C_B]; positivity, fun s hs M hM g hg_bd ⟨p, i⟩ ↦ ?_⟩
  rw [markovStepOp_bKernel, bSwitchMap_apply]; refine (hg_bd (bStep (U i) s p, i)).trans ?_
  have hW_step : lyapunovW a b c (bStep (U i) s p) ≤ C_B * lyapunovW a b c p := by
    rw [lyapunovW_apply, lyapunovW_apply]
    have hv : ‖(bStep (U i) s p).2‖ ≤ ‖p.2‖ + L * ‖p.1‖ + G₀ := by
      rw [bStep_def]
      calc ‖p.2 - s • gradient (U i) p.1‖
          ≤ ‖p.2‖ + |s| * ‖gradient (U i) p.1‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ‖p.2‖ + 1 * (L * ‖p.1‖ + G₀) :=
            add_le_add_right (mul_le_mul (by rw [abs_of_nonneg hs.1]; exact hs.2) (hgrad_bd i p.1)
              (norm_nonneg _) zero_le_one) _
        _ = ‖p.2‖ + L * ‖p.1‖ + G₀ := by ring
    have hv_sq : ‖(bStep (U i) s p).2‖ ^ 2 ≤
        3 * ‖p.2‖ ^ 2 + 3 * L ^ 2 * ‖p.1‖ ^ 2 + 3 * G₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
      nlinarith [sq_nonneg (‖p.2‖ - L * ‖p.1‖), sq_nonneg (L * ‖p.1‖ - G₀),
        sq_nonneg (G₀ - ‖p.2‖)]
    have hsum : ‖(bStep (U i) s p).1‖ ^ 2 + ‖(bStep (U i) s p).2‖ ^ 2 ≤
        (1 + 3 * L ^ 2 + 3) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) + 3 * G₀ ^ 2 := by
      change ‖p.1‖ ^ 2 + ‖(bStep (U i) s p).2‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖p.1‖, sq_nonneg L]
    have hq_le : c_hi * (1 + 3 * L ^ 2 + 3) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤
        (c_hi * (1 + 3 * L ^ 2 + 3) / c_lo) * lyapunovQuad a b c p := by
      have hmul := mul_le_mul_of_nonneg_left (hcoer p).1
        (div_nonneg (show 0 ≤ c_hi * (1 + 3 * L ^ 2 + 3) by positivity) hc_lo.le)
      rwa [← mul_assoc, div_mul_cancel₀ _ hc_lo.ne'] at hmul
    have hVp := lyapunovQuad_nonneg ha hb hdisc p
    nlinarith [(hcoer (bStep (U i) s p)).2, le_max_left (1 + 3 * c_hi * G₀ ^ 2)
      (c_hi * (1 + 3 * L ^ 2 + 3) / c_lo), le_max_right (1 + 3 * c_hi * G₀ ^ 2)
      (c_hi * (1 + 3 * L ^ 2 + 3) / c_lo)]
  exact (mul_le_mul_of_nonneg_left hW_step hM).trans_eq (by ring)

end OneStepLyapunovBounds
end Papers.arxiv_2606_13234
