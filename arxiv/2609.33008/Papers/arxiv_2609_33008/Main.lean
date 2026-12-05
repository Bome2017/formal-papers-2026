module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoer Shen, "A statistical theory for
   blind denoising: minimax estimation of the noise level from a single sample",
   arXiv:2609.33008, https://arxiv.org/abs/2609.33008v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33008.LowDimLower
public import Papers.arxiv_2609_33008.LowDimUpper
public import Papers.arxiv_2609_33008.StrongLogConcaveMLE

import PaperLib.MeasureTheory.Integral.StrongLogConcave.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Blind Noise-Level Estimation: Main Minimax Theorems and Norm Estimator

This module completes the formalization of `arXiv:2609.33008` (Section 3 and Appendix C.1–C.2):

* **Strong log-concavity Gaussian lower bound**:
  `isStrongLogConcavePrior_multivariateGaussian_iso`, `bddAbove_slc_pointwiseMinimaxRisk`,
  `obsLaw_multivariateGaussian_iso`, `slc_gaussian_lower_bound`, and `slcMinimaxRisk_lower_bound`.
* **$P$-centered norm-estimator upper bound**:
  `centeredNormVarStat_expectation`, `centeredNormVarStat_mse`,
  `slc_centeredNormEstimator_mse_upper_bound`, and `slcMinimaxRisk_upper_bound`.
* **Headline theorems**:
  `lowDimMinimaxRisk_upper_bound`, `thm_ld_main`, and `thm_slc`.
* **Joint non-vacuity witnesses**: `exists_lowDim_joint_witness` and `exists_slc_joint_witness`
  on explicit non-degenerate priors in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `arXiv:2609.33008`, `sections/03_main_results.tex`,
  `appendix/03_strong_log_concavity.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_33008

open Filter InformationTheory MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Strong log-concavity Gaussian lower bound (`app:slc-lower`) -/

section SLCLowerBound

private lemma hasFDerivAt_quadratic_potential {d : ℕ} (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (α / 2) * ‖y‖ ^ 2)
      (α • innerSL ℝ x) x := by
  have h1 := ((hasFDerivAt_id x).norm_sq).const_mul (α / 2)
  refine h1.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, id_eq, smul_eq_mul]
  ring

/-- Centered isotropic Gaussian prior $\mathcal{N}(0, \alpha^{-1} I_d)$ belongs to
$\mathcal{P}_{\mathrm{SLC}}(\alpha)$ for every $\alpha > 0$. -/
theorem isStrongLogConcavePrior_multivariateGaussian_iso {d : ℕ} {α : ℝ} (hα : 0 < α) :
    IsStrongLogConcavePrior α
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (α / 2) * ‖x‖ ^ 2
  have hVc2 : ContDiff ℝ 2 V := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hVfderiv : fderiv ℝ V = fun x ↦ α • innerSL ℝ x :=
    funext fun x ↦ (hasFDerivAt_quadratic_potential α x).fderiv
  have hVhess : ∀ x v : EuclideanSpace ℝ (Fin d),
      α * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v := fun x v ↦ by
    have hf2 : HasFDerivAt (fderiv ℝ V) (α • (innerSL ℝ :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
      rw [hVfderiv]
      exact (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] _).hasFDerivAt.const_smul α
    rw [hf2.fderiv]
    exact (show (α • (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) v v = α * ‖v‖ ^ 2 by simp).ge
  rw [isStrongLogConcavePrior_iff]
  exact ⟨V, hVc2, hVhess,
    (MeasureTheory.logConcaveMeasure_quadratic_eq_multivariateGaussian hα).symm⟩

/-- For `0 < α` and `lamMin ≤ lamMax`, the set of fixed-`P` minimax risks over
`IsStrongLogConcavePrior α` is bounded above by `precisionWidth lamMin lamMax ^ 2`. -/
theorem bddAbove_slc_pointwiseMinimaxRisk {d : ℕ} {α lamMin lamMax : ℝ}
    (hα : 0 < α) (hle : lamMin ≤ lamMax) :
    BddAbove ((fun P : Measure (EuclideanSpace ℝ (Fin d)) ↦
      pointwiseMinimaxRisk P lamMin lamMax) '' {P | IsStrongLogConcavePrior α P}) := by
  refine ⟨precisionWidth lamMin lamMax ^ 2, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  exact pointwiseMinimaxRisk_le_precisionWidth_sq P hle

/-- Under the centered isotropic Gaussian prior $\mathcal{N}(0, \alpha^{-1} I_d)$, the noisy
observation law at precision $\lambda > 0$ is $\mathcal{N}(0, (\alpha^{-1} + \lambda^{-1}) I_d)$.
-/
theorem obsLaw_multivariateGaussian_iso {d : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    obsLaw (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) lam =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((α⁻¹ + lam⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [obsLaw_def, noiseLaw_def]
  have hconv := TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) (0 : EuclideanSpace ℝ (Fin d))
    (Matrix.PosSemidef.one.smul (inv_pos.mpr hα).le)
    (Matrix.PosSemidef.one.smul (inv_pos.mpr hlam).le)
  simpa only [zero_add, ← add_smul] using hconv

private lemma sub_log_one_add_le_half_sq' {u : ℝ} (hu : 0 ≤ u) :
    u - Real.log (1 + u) ≤ u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hd_at : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivAt f (1 / (1 + t) - 1 + t) t := fun t ht ↦ by
    have ht1 : (0 : ℝ) < 1 + t := by rw [interior_Ici] at ht; linarith [mem_Ioi.mp ht]
    exact (((((hasDerivAt_id t).const_add 1).log ht1.ne').sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by dsimp; ring)
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_
      (fun t ht ↦ (hd_at t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    · refine ((ContinuousOn.log (by fun_prop) fun t ht ↦ ?_).sub continuousOn_id).add
        (by fun_prop)
      exact (by linarith [mem_Ici.mp ht] : (0 : ℝ) < 1 + t).ne'
    · have ht1 : (0 : ℝ) < 1 + t := by rw [interior_Ici] at ht; linarith [mem_Ioi.mp ht]
      rw [(hd_at t ht).deriv,
        show 1 / (1 + t) - 1 + t = t ^ 2 / (1 + t) by field_simp [ht1.ne']; ring]
      positivity
  have h0 := hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  dsimp only [f] at h0
  rw [add_zero, Real.log_one, sub_zero, zero_pow two_ne_zero, zero_div, add_zero] at h0
  linarith

/-- Two-point lower bound on the Gaussian submodel `P_α = N(0, α⁻¹ I_d)`.
-/
theorem slc_gaussian_lower_bound :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
    ∃ c > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      c * slcMinimaxRate d α lamMin lamMax ≤
        pointwiseMinimaxRisk
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
            (α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) lamMin lamMax := by
  intro lamMin lamMax hmin hlt
  have hmax : 0 < lamMax := hmin.trans hlt
  let M_Λ : ℝ := 2 / (lamMin ^ 2 * min 1 lamMax⁻¹)
  have hM_pos : 0 < M_Λ := by dsimp [M_Λ]; positivity
  let ch : ℝ := min (1 / 4 : ℝ) (1 / (2 * M_Λ))
  have hch_pos : 0 < ch := lt_min (by norm_num) (by positivity)
  let c : ℝ := (3 / 8 : ℝ) * ch ^ 2
  refine ⟨c, by dsimp [c]; positivity, fun {d} hd {α} hα ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let Δ := precisionWidth lamMin lamMax
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; rw [precisionWidth_apply]; exact sub_pos.mpr hlt
  let h : ℝ := ch * min Δ ((1 + α⁻¹) / Real.sqrt (d : ℝ))
  have hh_pos : 0 < h := mul_pos hch_pos (lt_min hΔ_pos (by positivity))
  have hh_le_Δ : h ≤ Δ / 4 := by
    calc h ≤ (1 / 4 : ℝ) * min Δ ((1 + α⁻¹) / Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (1 / 4 : ℝ) * Δ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = Δ / 4 := by ring
  let lamMid : ℝ := (lamMin + lamMax) / 2
  let lam₀ : ℝ := lamMid - h
  let lam₁ : ℝ := lamMid + h
  have hlam₀_mem : lam₀ ∈ precisionSet lamMin lamMax := by
    rw [mem_precisionSet_iff]
    have hΔ_eq : Δ = lamMax - lamMin := precisionWidth_apply _ _
    dsimp [lam₀, lamMid]; constructor <;> linarith
  have hlam₁_mem : lam₁ ∈ precisionSet lamMin lamMax := by
    rw [mem_precisionSet_iff]
    have hΔ_eq : Δ = lamMax - lamMin := precisionWidth_apply _ _
    dsimp [lam₁, lamMid]; constructor <;> linarith
  have hlam₀_pos : 0 < lam₀ := hmin.trans_le (mem_precisionSet_iff.mp hlam₀_mem).1
  have hlam₁_pos : 0 < lam₁ := hmin.trans_le (mem_precisionSet_iff.mp hlam₁_mem).1
  let P_α := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
  let v₀ : ℝ := α⁻¹ + lam₀⁻¹
  let v₁ : ℝ := α⁻¹ + lam₁⁻¹
  have hv₀_pos : 0 < v₀ := by positivity
  have hv₁_pos : 0 < v₁ := by positivity
  have hv_le : v₁ ≤ v₀ := by
    dsimp [v₀, v₁]; exact add_le_add_right (inv_anti₀ hlam₀_pos (by dsimp [lam₀, lam₁]; linarith)) _
  let u : ℝ := v₀ / v₁ - 1
  have hu_nonneg : 0 ≤ u := sub_nonneg.mpr ((one_le_div hv₁_pos).mpr hv_le)
  have hu_le : u ≤ 1 / (2 * Real.sqrt (d : ℝ)) := by
    have hm_pos : 0 < min 1 lamMax⁻¹ := lt_min one_pos (inv_pos.mpr hmax)
    have h1α_pos : 0 < 1 + α⁻¹ := by positivity
    have hv₁_ge : min 1 lamMax⁻¹ * (1 + α⁻¹) ≤ v₁ := by
      have hm1 : min 1 lamMax⁻¹ ≤ 1 := min_le_left _ _
      have hm2 : min 1 lamMax⁻¹ ≤ lamMax⁻¹ := min_le_right _ _
      have hlam₁_inv : lamMax⁻¹ ≤ lam₁⁻¹ :=
        inv_anti₀ hlam₁_pos (mem_precisionSet_iff.mp hlam₁_mem).2
      dsimp [v₁]
      nlinarith [inv_pos.mpr hα]
    have hsub_v : v₀ - v₁ ≤ (2 * h) / lamMin ^ 2 := by
      have heq : v₀ - v₁ = (2 * h) / (lam₀ * lam₁) := by
        calc v₀ - v₁ = lam₀⁻¹ - lam₁⁻¹ := by dsimp [v₀, v₁]; ring
          _ = (lam₁ - lam₀) / (lam₀ * lam₁) := by field_simp [hlam₀_pos.ne', hlam₁_pos.ne']
          _ = (2 * h) / (lam₀ * lam₁) := by dsimp [lam₀, lam₁]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [(mem_precisionSet_iff.mp hlam₀_mem).1,
          (mem_precisionSet_iff.mp hlam₁_mem).1])
    have hu_bound : u ≤ M_Λ * (h / (1 + α⁻¹)) := by
      calc u = (v₀ - v₁) / v₁ := by dsimp [u]; field_simp [hv₁_pos.ne']
        _ ≤ ((2 * h) / lamMin ^ 2) / (min 1 lamMax⁻¹ * (1 + α⁻¹)) :=
            div_le_div₀ (by positivity) hsub_v (by positivity) hv₁_ge
        _ = M_Λ * (h / (1 + α⁻¹)) := by
            dsimp [M_Λ]; field_simp [hmin.ne', hm_pos.ne', h1α_pos.ne']
    have hh_sqrt : h ≤ (1 / (2 * M_Λ)) * ((1 + α⁻¹) / Real.sqrt (d : ℝ)) :=
      mul_le_mul (min_le_right _ _) (min_le_right _ _) (by positivity) (by positivity)
    calc u ≤ M_Λ * (h / (1 + α⁻¹)) := hu_bound
      _ ≤ M_Λ * (((1 / (2 * M_Λ)) * ((1 + α⁻¹) / Real.sqrt (d : ℝ))) / (1 + α⁻¹)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh_sqrt h1α_pos.le) hM_pos.le
      _ = 1 / (2 * Real.sqrt (d : ℝ)) := by
          field_simp [hM_pos.ne', h1α_pos.ne']
  have hkl_ne_top : InformationTheory.klDiv (obsLaw P_α lam₀) (obsLaw P_α lam₁) ≠ ∞ := by
    rw [obsLaw_multivariateGaussian_iso hα hlam₀_pos, obsLaw_multivariateGaussian_iso hα hlam₁_pos]
    exact klDiv_multivariateGaussian_iso_ne_top 0 hv₀_pos hv₁_pos
  have hkl_toReal_le :
      (InformationTheory.klDiv (obsLaw P_α lam₀) (obsLaw P_α lam₁)).toReal ≤ 1 / 16 := by
    rw [obsLaw_multivariateGaussian_iso hα hlam₀_pos, obsLaw_multivariateGaussian_iso hα hlam₁_pos,
      klDiv_multivariateGaussian_iso 0 hv₀_pos hv₁_pos]
    rw [show v₀ / v₁ = 1 + u by dsimp [u]; ring, add_sub_cancel_left]
    have hu2 : u ^ 2 ≤ 1 / (4 * (d : ℝ)) :=
      (pow_le_pow_left₀ hu_nonneg hu_le 2).trans_eq
        (by rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring)
    calc ((d : ℝ) / 2) * (u - Real.log (1 + u))
        ≤ ((d : ℝ) / 2) * (u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (sub_log_one_add_le_half_sq' hu_nonneg) (by positivity)
      _ ≤ ((d : ℝ) / 2) * ((1 / (4 * (d : ℝ))) / 2) := by gcongr
      _ = 1 / 16 := by field_simp [hd_pos.ne']; ring
  have htv_le : ProbabilityTheory.probTvDist (obsLaw P_α lam₀) (obsLaw P_α lam₁) ≤ 1 / 4 := by
    have h16 : Real.sqrt (1 / 16) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [probTvDist_le_sqrt_half_klDiv hkl_ne_top,
      (Real.sqrt_le_sqrt (by linarith : 2⁻¹ *
        (InformationTheory.klDiv (obsLaw P_α lam₀) (obsLaw P_α lam₁)).toReal ≤
          1 / 16)).trans_eq h16]
  have hh2 : h ^ 2 = ch ^ 2 * slcMinimaxRate d α lamMin lamMax := by
    rw [slcMinimaxRate_def]
    have h1 : (min Δ ((1 + α⁻¹) / Real.sqrt (d : ℝ))) ^ 2 =
        min (Δ ^ 2) ((1 + α⁻¹) ^ 2 / (d : ℝ)) := by
      rcases le_total Δ ((1 + α⁻¹) / Real.sqrt (d : ℝ)) with hle' | hle'
      · have hsq := pow_le_pow_left₀ hΔ_pos.le hle' 2
        rw [div_pow, Real.sq_sqrt hd_pos.le] at hsq
        rw [min_eq_left hle', min_eq_left hsq]
      · have hsq := pow_le_pow_left₀ (by positivity) hle' 2
        rw [div_pow, Real.sq_sqrt hd_pos.le] at hsq
        rw [min_eq_right hle', min_eq_right hsq, div_pow, Real.sq_sqrt hd_pos.le]
    dsimp [h]; rw [mul_pow, h1]
  calc c * slcMinimaxRate d α lamMin lamMax
      = ((4 * h ^ 2) / 8) * (1 - 1 / 4) := by dsimp [c]; rw [hh2]; ring
    _ ≤ ((lam₁ - lam₀) ^ 2 / 8) *
          (1 - ProbabilityTheory.probTvDist (obsLaw P_α lam₀) (obsLaw P_α lam₁)) := by
        rw [show lam₁ - lam₀ = 2 * h by dsimp [lam₀, lam₁]; ring, show (2 * h) ^ 2 = 4 * h ^ 2 by
          ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ pointwiseMinimaxRisk P_α lamMin lamMax :=
        two_point_minimax_lower_bound P_α hlam₀_mem hlam₁_mem

/-- **Strongly log-concave minimax lower bound**:
for `0 < lamMin < lamMax`, `∃ c > 0` depending only on `lamMin, lamMax` such that for all `1 ≤ d`
and `0 < α`, `c * slcMinimaxRate d α lamMin lamMax ≤ slcMinimaxRisk d α lamMin lamMax`. -/
theorem slcMinimaxRisk_lower_bound :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
    ∃ c > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      c * slcMinimaxRate d α lamMin lamMax ≤ slcMinimaxRisk d α lamMin lamMax := by
  intro lamMin lamMax hmin hlt
  obtain ⟨c, hc, hbound⟩ := slc_gaussian_lower_bound hmin hlt
  refine ⟨c, hc, fun {d} hd {α} hα ↦ ?_⟩
  rw [slcMinimaxRisk_def]
  exact (hbound hd hα).trans (le_csSup (bddAbove_slc_pointwiseMinimaxRisk hα hlt.le)
    (mem_image_of_mem _ (isStrongLogConcavePrior_multivariateGaussian_iso hα)))

end SLCLowerBound

/-! ### 2. P-centered norm estimator upper bound (`app:slc-norm`) -/

section SLCNormUpperBound

private lemma integrable_norm_sub_mean_sq_obsLaw {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - signalMean P‖ ^ 2) (obsLaw P lam) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + Real.sqrt lam⁻¹ • p.2
  rw [obsLaw_eq_map_prod P hlam, integrable_map_measure
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y - signalMean P‖ ^ 2).aestronglyMeasurable
    (by fun_prop : Continuous φ).measurable.aemeasurable]
  refine ((((hP.sub (memLp_const (signalMean P))).norm.integrable_sq.comp_fst γ).const_mul 2).add
    (((IsGaussian.memLp_two_id (μ := γ)).norm.integrable_sq.comp_snd P).const_mul
      (2 * lam⁻¹))).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  have h1 : ‖φ p - signalMean P‖ ≤ ‖p.1 - signalMean P‖ + Real.sqrt lam⁻¹ * ‖p.2‖ := by
    rw [show φ p - signalMean P = (p.1 - signalMean P) + Real.sqrt lam⁻¹ • p.2 from by
      dsimp [φ]; abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2, Real.sq_sqrt (inv_pos.mpr hlam).le,
    sq_nonneg (‖p.1 - signalMean P‖ - Real.sqrt lam⁻¹ * ‖p.2‖)]

private lemma memLp_norm_sub_mean_sq_obsLaw {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 P) {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - signalMean P‖ ^ 2) 2 (obsLaw P lam) := by
  have hobs4 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 (obsLaw P lam) := by
    let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
    let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ p.1 + Real.sqrt lam⁻¹ • p.2
    rw [obsLaw_eq_map_prod P hlam, memLp_map_measure_iff aestronglyMeasurable_id
      (by fun_prop : Continuous φ).measurable.aemeasurable]
    exact (hP.comp_fst γ).add
      (((IsGaussian.memLp_id γ 4 (by simp)).comp_snd P).const_smul (Real.sqrt lam⁻¹))
  have hsub := hobs4.sub (memLp_const (signalMean P))
  refine (memLp_two_iff_integrable_sq
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y - signalMean P‖ ^ 2).aestronglyMeasurable).mpr ?_
  have h4 := memLp_one_iff_integrable.mp (hsub.norm_rpow (by simp) (by simp))
  simpa only [Pi.sub_apply, id_eq, ENNReal.toReal_ofNat, Real.rpow_ofNat,
    show ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 from fun t ↦ by ring] using h4

/-- Unbiasedness of the $P$-centered norm variance statistic:
`∫ y, centeredNormVarStat P y ∂(obsLaw P lam) = lam⁻¹`. -/
theorem centeredNormVarStat_expectation {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P) {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, centeredNormVarStat P y ∂(obsLaw P lam) = lam⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  simp_rw [funext (centeredNormVarStat_apply P)]
  rw [integral_div, integral_sub (integrable_norm_sub_mean_sq_obsLaw P hP hlam)
    (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_norm_sub_sq_obsLaw P hP (signalMean P) hlam]
  field_simp [hd0]; ring

/-- Mean-squared error of the unprojected $P$-centered norm variance statistic:
`∫ y, (centeredNormVarStat P y - lam⁻¹) ^ 2 ∂(obsLaw P lam) =
  (Var_P(‖X - μ_P‖^2) + 4 λ⁻¹ E_P‖X - μ_P‖^2 + 2 λ⁻² d) / d^2`. -/
theorem centeredNormVarStat_mse {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 P) {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, (centeredNormVarStat P y - lam⁻¹) ^ 2 ∂(obsLaw P lam) =
      (variance (fun x ↦ ‖x - signalMean P‖ ^ 2) P +
        4 * lam⁻¹ * ∫ x, ‖x - signalMean P‖ ^ 2 ∂P +
        2 * (lam⁻¹) ^ 2 * (d : ℝ)) / (d : ℝ) ^ 2 := by
  have hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P := hP.mono_exponent (by norm_num)
  have hmem_stat : MemLp (centeredNormVarStat P) 2 (obsLaw P lam) := by
    have heq : centeredNormVarStat P = fun y ↦
        (d : ℝ)⁻¹ * (‖y - signalMean P‖ ^ 2 - ∫ x, ‖x - signalMean P‖ ^ 2 ∂P) := by
      ext y; rw [centeredNormVarStat_apply, div_eq_inv_mul]
    rw [heq]
    exact ((memLp_norm_sub_mean_sq_obsLaw P hP hlam).sub (memLp_const _)).const_mul _
  have hcent : ∫ z, centeredNormVarStat P z ∂(obsLaw P lam) = lam⁻¹ :=
    centeredNormVarStat_expectation hd P hP2 hlam
  rw [show ∫ y, (centeredNormVarStat P y - lam⁻¹) ^ 2 ∂(obsLaw P lam) =
      ∫ y, (centeredNormVarStat P y -
        ∫ z, centeredNormVarStat P z ∂(obsLaw P lam)) ^ 2 ∂(obsLaw P lam) by rw [hcent],
    ← variance_eq_integral hmem_stat.aemeasurable]
  have heq : centeredNormVarStat P = fun y ↦
      (d : ℝ)⁻¹ * (‖y - signalMean P‖ ^ 2 + (-(∫ x, ‖x - signalMean P‖ ^ 2 ∂P))) := by
    ext y; rw [centeredNormVarStat_apply]; ring
  rw [heq, variance_const_mul, variance_add_const (by fun_prop : Continuous fun y :
    EuclideanSpace ℝ (Fin d) ↦ ‖y - signalMean P‖ ^ 2).aestronglyMeasurable,
    variance_norm_sub_sq_obsLaw P hP (signalMean P) hlam]
  ring

private lemma abs_proj_sub_le {a b x t : ℝ} (hx : x ∈ Icc a b) :
    |max a (min b t) - x| ≤ |t - x| := by
  rcases le_total t a with hta | hat
  · rw [min_eq_right (hta.trans (hx.1.trans hx.2)), max_eq_left hta,
      abs_of_nonpos (sub_nonpos.mpr hx.1), abs_of_nonpos (sub_nonpos.mpr (hta.trans hx.1))]
    linarith
  · rcases le_total t b with htb | hbt
    · rw [min_eq_right htb, max_eq_right hat]
    · rw [min_eq_left hbt, max_eq_right (hx.1.trans hx.2),
        abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonneg (sub_nonneg.mpr (hx.2.trans hbt))]
      linarith

/-- **$P$-centered norm-estimator MSE upper bound**:
for every $d \ge 1$, $\alpha > 0$, $0 < \lambda_{\min} \le \lambda_{\max}$, and
$P \in \mathcal{P}_{\mathrm{SLC}}(\alpha)$,
$\sup_{\lambda \in \Lambda} \mathbb{E}_{\lambda, P}[(\widehat{\lambda}_{\mathrm{norm}, P}(Y) -
\lambda)^2] \le \min\{\Delta_\Lambda^2, \frac{\lambda_{\max}^4}{d}(\frac{4}{\alpha^2} +
\frac{4}{\alpha \lambda_{\min}} + \frac{2}{\lambda_{\min}^2})\}$. -/
theorem slc_centeredNormEstimator_mse_upper_bound {d : ℕ} (hd : 1 ≤ d)
    {α lamMin lamMax : ℝ} (hα : 0 < α) (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P) :
    estimatorSupRisk P lamMin lamMax (centeredNormEstimator P lamMin lamMax) ≤
      min (precisionWidth lamMin lamMax ^ 2)
        ((lamMax ^ 4 / (d : ℝ)) *
          (4 / α ^ 2 + 4 / (α * lamMin) + 2 / lamMin ^ 2)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hP4 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 P := memLp_id_four_of_slc hα hP
  refine le_min (estimatorSupRisk_le_precisionWidth_sq P hle
    (centeredNormEstimator_mem_precisionSet P hmin hle)) ?_
  rw [estimatorSupRisk_def]
  refine csSup_le (Nonempty.image _ ⟨lamMin, mem_precisionSet_iff.mpr ⟨le_rfl, hle⟩⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩; dsimp only
  have hlam_mem := mem_precisionSet_iff.mp hlam
  have hlam_pos : 0 < lam := hmin.trans_le hlam_mem.1
  have hmax_pos : 0 < lamMax := hmin.trans_le hle
  let a := lam⁻¹
  have ha_mem : a ∈ Icc lamMax⁻¹ lamMin⁻¹ :=
    ⟨inv_anti₀ hlam_pos hlam_mem.2, inv_anti₀ hmin hlam_mem.1⟩
  have hpointwise : ∀ y : EuclideanSpace ℝ (Fin d),
      (centeredNormEstimator P lamMin lamMax y - lam) ^ 2 ≤
        lamMax ^ 4 * (centeredNormVarStat P y - a) ^ 2 := fun y ↦ by
    let aHat := projectedNormVarEst P lamMin lamMax y
    have haHat_ge : lamMax⁻¹ ≤ aHat := by
      dsimp [aHat]; rw [projectedNormVarEst_apply]; exact le_max_left _ _
    have haHat_pos : 0 < aHat := (inv_pos.mpr hmax_pos).trans_le haHat_ge
    have ha_pos : 0 < a := inv_pos.mpr hlam_pos
    have hinv_diff : |aHat⁻¹ - a⁻¹| ≤ lamMax ^ 2 * |aHat - a| := by
      have hsub : aHat⁻¹ - a⁻¹ = (a - aHat) / (aHat * a) := by
        field_simp [haHat_pos.ne', ha_pos.ne']
      rw [hsub, abs_div, abs_sub_comm a aHat, abs_of_pos (mul_pos haHat_pos ha_pos)]
      have hdenom : lamMax⁻¹ ^ 2 ≤ aHat * a := by
        rw [sq]; exact mul_le_mul haHat_ge ha_mem.1 (inv_pos.mpr hmax_pos).le haHat_pos.le
      calc |aHat - a| / (aHat * a)
          ≤ |aHat - a| / (lamMax⁻¹ ^ 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdenom
        _ = lamMax ^ 2 * |aHat - a| := by rw [inv_pow, div_inv_eq_mul, mul_comm]
    have hproj : |aHat - a| ≤ |centeredNormVarStat P y - a| := by
      dsimp [aHat]; rw [projectedNormVarEst_apply]
      exact abs_proj_sub_le ha_mem
    have hcomb : |centeredNormEstimator P lamMin lamMax y - lam| ≤
        lamMax ^ 2 * |centeredNormVarStat P y - a| := by
      rw [centeredNormEstimator_def, show lam = a⁻¹ by simp [a]]
      exact hinv_diff.trans (mul_le_mul_of_nonneg_left hproj (sq_nonneg _))
    rw [← sq_abs]
    calc |centeredNormEstimator P lamMin lamMax y - lam| ^ 2
        ≤ (lamMax ^ 2 * |centeredNormVarStat P y - a|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcomb 2
      _ = lamMax ^ 4 * (centeredNormVarStat P y - a) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hint_est : Integrable (fun y ↦ (centeredNormEstimator P lamMin lamMax y - lam) ^ 2)
      (obsLaw P lam) := by
    have hm := (isAdmissibleEstimator_iff.mp
      (isAdmissibleEstimator_centeredNormEstimator P hmin hle)).1
    refine Integrable.of_bound ((hm.sub_const lam).pow_const 2).aestronglyMeasurable
      (precisionWidth lamMin lamMax ^ 2) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hy := mem_precisionSet_iff.mp (centeredNormEstimator_mem_precisionSet P hmin hle y)
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by
      rw [precisionWidth_apply]; linarith, by rw [precisionWidth_apply]; linarith⟩) 2
  have hint_stat : Integrable (fun y ↦ (centeredNormVarStat P y - a) ^ 2) (obsLaw P lam) := by
    have heq : (fun y ↦ centeredNormVarStat P y - a) =
        fun y ↦ (d : ℝ)⁻¹ * (‖y - signalMean P‖ ^ 2 -
          ∫ x, ‖x - signalMean P‖ ^ 2 ∂P) - a := by
      ext y; rw [centeredNormVarStat_apply, div_eq_inv_mul]
    have hmem : MemLp (fun y ↦ centeredNormVarStat P y - a) 2 (obsLaw P lam) := by
      rw [heq]
      exact (((memLp_norm_sub_mean_sq_obsLaw P hP4 hlam_pos).sub (memLp_const _)).const_mul _).sub
        (memLp_const a)
    exact hmem.integrable_sq
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hE_le := integral_norm_sub_mean_sq_le_of_slc hα hP
  have hV_le := variance_norm_sub_mean_sq_le_of_slc hα hP
  have ha_le : a ≤ lamMin⁻¹ := ha_mem.2
  calc estimatorMSE P lam (centeredNormEstimator P lamMin lamMax)
      = ∫ y, (centeredNormEstimator P lamMin lamMax y - lam) ^ 2 ∂(obsLaw P lam) :=
        estimatorMSE_def _ _ _
    _ ≤ ∫ y, lamMax ^ 4 * (centeredNormVarStat P y - a) ^ 2 ∂(obsLaw P lam) :=
        integral_mono hint_est (hint_stat.const_mul _) hpointwise
    _ = lamMax ^ 4 * ((variance (fun x ↦ ‖x - signalMean P‖ ^ 2) P +
          4 * a * ∫ x, ‖x - signalMean P‖ ^ 2 ∂P + 2 * a ^ 2 * (d : ℝ)) / (d : ℝ) ^ 2) := by
        rw [integral_const_mul, centeredNormVarStat_mse hd P hP4 hlam_pos]
    _ ≤ lamMax ^ 4 * ((4 * (d : ℝ) / α ^ 2 + 4 * lamMin⁻¹ * ((d : ℝ) / α) +
          2 * (lamMin⁻¹) ^ 2 * (d : ℝ)) / (d : ℝ) ^ 2) := by
        gcongr
    _ = (lamMax ^ 4 / (d : ℝ)) * (4 / α ^ 2 + 4 / (α * lamMin) + 2 / lamMin ^ 2) := by
        field_simp [hd_pos.ne', hα.ne', hmin.ne']

/-- **Strongly log-concave minimax upper bound**:
for `0 < lamMin ≤ lamMax`, `∃ C > 0` depending only on `lamMin, lamMax` such that for all `1 ≤ d`
and `0 < α`, `slcMinimaxRisk d α lamMin lamMax ≤ C * slcMinimaxRate d α lamMin lamMax`. -/
theorem slcMinimaxRisk_upper_bound :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin ≤ lamMax →
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      slcMinimaxRisk d α lamMin lamMax ≤ C * slcMinimaxRate d α lamMin lamMax := by
  intro lamMin lamMax hmin hle
  let K_Λ : ℝ := lamMax ^ 4 * (4 + 4 / lamMin + 2 / lamMin ^ 2)
  let C : ℝ := max 1 K_Λ
  have hC_ge1 : 1 ≤ C := le_max_left 1 K_Λ
  have hK_le_C : K_Λ ≤ C := le_max_right 1 K_Λ
  refine ⟨C, by positivity, fun {d} hd {α} hα ↦ ?_⟩
  rw [slcMinimaxRisk_def]
  refine csSup_le (Nonempty.image _ ⟨multivariateGaussian 0 (α⁻¹ • 1),
    isStrongLogConcavePrior_multivariateGaussian_iso hα⟩) ?_
  rintro _ ⟨P, hP, rfl⟩
  have h1 := (pointwiseMinimaxRisk_le_estimatorSupRisk P
    (isAdmissibleEstimator_centeredNormEstimator P hmin hle)).trans
    (slc_centeredNormEstimator_mse_upper_bound hd hα hmin hle hP)
  have hbr : 4 / α ^ 2 + 4 / (α * lamMin) + 2 / lamMin ^ 2 ≤
      (4 + 4 / lamMin + 2 / lamMin ^ 2) * (1 + α⁻¹) ^ 2 := by
    have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα
    have hpoly : (1 + α⁻¹) ^ 2 = 1 + 2 * α⁻¹ + α⁻¹ ^ 2 := by ring
    rw [hpoly]
    have h1_le : α⁻¹ ^ 2 ≤ 1 + 2 * α⁻¹ + α⁻¹ ^ 2 := by linarith
    have h2_le : α⁻¹ ≤ 1 + 2 * α⁻¹ + α⁻¹ ^ 2 := by nlinarith [sq_nonneg α⁻¹]
    have h3_le : 1 ≤ 1 + 2 * α⁻¹ + α⁻¹ ^ 2 := by nlinarith [sq_nonneg α⁻¹]
    rw [show 4 / α ^ 2 = 4 * α⁻¹ ^ 2 by ring, show 4 / (α * lamMin) = (4 / lamMin) * α⁻¹ by ring,
      show 2 / lamMin ^ 2 = (2 / lamMin ^ 2) * 1 by ring]
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hmin.le,
      div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg lamMin)]
  have h2 : (lamMax ^ 4 / (d : ℝ)) * (4 / α ^ 2 + 4 / (α * lamMin) + 2 / lamMin ^ 2) ≤
      C * ((1 + α⁻¹) ^ 2 / (d : ℝ)) := by
    calc (lamMax ^ 4 / (d : ℝ)) * (4 / α ^ 2 + 4 / (α * lamMin) + 2 / lamMin ^ 2)
        ≤ (lamMax ^ 4 / (d : ℝ)) * ((4 + 4 / lamMin + 2 / lamMin ^ 2) * (1 + α⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = K_Λ * ((1 + α⁻¹) ^ 2 / (d : ℝ)) := by dsimp [K_Λ]; ring
      _ ≤ C * ((1 + α⁻¹) ^ 2 / (d : ℝ)) := mul_le_mul_of_nonneg_right hK_le_C (by positivity)
  rw [slcMinimaxRate_def]
  exact h1.trans (min_le_min
    (le_mul_of_one_le_left (sq_nonneg _) hC_ge1) h2 |>.trans_eq
    (mul_min_of_nonneg _ _ (by positivity)).symm)

end SLCNormUpperBound

/-! ### 3. Headline theorems (`thm:ld-main`, `thm:slc`) -/

section MainTheorems

/-- Consequence of `ld_mle_mse_upper_bound` for `lowDimMinimaxRisk`. -/
theorem lowDimMinimaxRisk_upper_bound :
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax → 1 ≤ k → 0 ≤ R →
      lowDimMinimaxRisk d k R lamMin lamMax ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * (lamMax ^ 4 / lamMin ^ 2) *
            (Real.log (2 * (d : ℝ)) / (d : ℝ) +
              (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2)) := by
  obtain ⟨C, hC, hmle⟩ := ld_mle_mse_upper_bound
  refine ⟨C, hC, fun {d} hd {lamMin lamMax k R} hmin hle hk hR ↦ ?_⟩
  rw [lowDimMinimaxRisk_def]
  refine csSup_le (Nonempty.image _ ⟨Measure.dirac 0, isLowDimPrior_dirac_zero hk hR⟩) ?_
  rintro _ ⟨P, hP, rfl⟩
  have _ : IsProbabilityMeasure P := (isLowDimPrior_def lamMin lamMax k R P).mp hP |>.1
  exact (pointwiseMinimaxRisk_le_estimatorSupRisk P
    (isConstrainedMLE_iff.mp (isConstrainedMLE_mleEstimator P hmin hle)).1).trans
    (hmle hd hmin hle hP)

/-- **Theorem 1: Low intrinsic dimensionality**:
combines the minimax lower bound `c * min(Δ_Λ^2, λ_min^2 (d⁻¹ + k^2 / d^2)) ≤ R*_LD`
under `1 ≤ k ≤ C_kd d` and `C_R k ≤ R^2`, the upper bound for every constrained MLE
`est` (`IsConstrainedMLE P lamMin lamMax est`) at fixed `P ∈ P_LD(k, R)`, and the
resulting upper bound on `R*_LD`. -/
theorem thm_ld_main :
    (∃ c > 0, ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
      ∀ Ckd > 0, ∃ CR > 0, ∀ {d : ℕ} {k R : ℝ},
        1 ≤ d → 1 ≤ k → k ≤ Ckd * (d : ℝ) → 0 ≤ R → CR * k ≤ R ^ 2 →
        c * min (precisionWidth lamMin lamMax ^ 2)
          (lamMin ^ 2 * ((d : ℝ)⁻¹ + k ^ 2 / (d : ℝ) ^ 2)) ≤
          lowDimMinimaxRisk d k R lamMin lamMax) ∧
    (∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsLowDimPrior lamMin lamMax k R P →
      ∀ {est : EuclideanSpace ℝ (Fin d) → ℝ}, IsConstrainedMLE P lamMin lamMax est →
      estimatorSupRisk P lamMin lamMax est ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * (lamMax ^ 4 / lamMin ^ 2) *
            (Real.log (2 * (d : ℝ)) / (d : ℝ) +
              (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2))) ∧
    (∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax → 1 ≤ k → 0 ≤ R →
      lowDimMinimaxRisk d k R lamMin lamMax ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * (lamMax ^ 4 / lamMin ^ 2) *
            (Real.log (2 * (d : ℝ)) / (d : ℝ) +
              (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2))) :=
  ⟨lowDimMinimaxRisk_lower_bound, ld_mle_mse_upper_bound_of_isConstrainedMLE,
    lowDimMinimaxRisk_upper_bound⟩

/-- Specialization of `thm_ld_main` to the canonical constrained MLE `mleEstimator`. -/
theorem thm_ld_main_mleEstimator :
    (∃ c > 0, ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
      ∀ Ckd > 0, ∃ CR > 0, ∀ {d : ℕ} {k R : ℝ},
        1 ≤ d → 1 ≤ k → k ≤ Ckd * (d : ℝ) → 0 ≤ R → CR * k ≤ R ^ 2 →
        c * min (precisionWidth lamMin lamMax ^ 2)
          (lamMin ^ 2 * ((d : ℝ)⁻¹ + k ^ 2 / (d : ℝ) ^ 2)) ≤
          lowDimMinimaxRisk d k R lamMin lamMax) ∧
    (∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsLowDimPrior lamMin lamMax k R P →
      estimatorSupRisk P lamMin lamMax (mleEstimator P lamMin lamMax) ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * (lamMax ^ 4 / lamMin ^ 2) *
            (Real.log (2 * (d : ℝ)) / (d : ℝ) +
              (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2))) ∧
    (∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax → 1 ≤ k → 0 ≤ R →
      lowDimMinimaxRisk d k R lamMin lamMax ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * (lamMax ^ 4 / lamMin ^ 2) *
            (Real.log (2 * (d : ℝ)) / (d : ℝ) +
              (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2))) :=
  ⟨lowDimMinimaxRisk_lower_bound, ld_mle_mse_upper_bound, lowDimMinimaxRisk_upper_bound⟩

/-- Two-sided $\widetilde{\Theta}_\Lambda(\min\{\Delta_\Lambda^2, d^{-1} + k^2 d^{-2}\})$
minimax characterization: for a fixed compact precision interval
`Λ = [lamMin, lamMax]` (`0 < lamMin < lamMax`) and any `Ckd > 0`, there exist `c_Λ, C_Λ, CR > 0`
such that for all `1 ≤ d`, `1 ≤ k ≤ Ckd * d`, `0 ≤ R`, and `CR * k ≤ R ^ 2`,
`c_Λ * min (Δ_Λ^2) (d⁻¹ + k^2 / d^2) ≤ R*_LD(d, k, R; Λ) ≤
  C_Λ * (log (2d))^2 * min (Δ_Λ^2) (d⁻¹ + k^2 / d^2)`. -/
theorem lowDimMinimaxRisk_tildeTheta :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
    ∀ Ckd > 0, ∃ c_Λ > 0, ∃ C_Λ > 0, ∃ CR > 0, ∀ {d : ℕ} {k R : ℝ},
      1 ≤ d → 1 ≤ k → k ≤ Ckd * (d : ℝ) → 0 ≤ R → CR * k ≤ R ^ 2 →
      c_Λ * min (precisionWidth lamMin lamMax ^ 2) ((d : ℝ)⁻¹ + k ^ 2 / (d : ℝ) ^ 2) ≤
        lowDimMinimaxRisk d k R lamMin lamMax ∧
      lowDimMinimaxRisk d k R lamMin lamMax ≤
        C_Λ * Real.log (2 * (d : ℝ)) ^ 2 *
          min (precisionWidth lamMin lamMax ^ 2) ((d : ℝ)⁻¹ + k ^ 2 / (d : ℝ) ^ 2) := by
  intro lamMin lamMax hmin hlt Ckd hCkd
  have hmax : 0 < lamMax := hmin.trans hlt
  obtain ⟨c, hc, hlb⟩ := lowDimMinimaxRisk_lower_bound
  obtain ⟨CR, hCR, hlb'⟩ := hlb hmin hlt Ckd hCkd
  obtain ⟨C, hC, hub⟩ := lowDimMinimaxRisk_upper_bound
  let c_Λ : ℝ := c * min 1 (lamMin ^ 2)
  let C_Λ : ℝ := max 4 (16 * C * (lamMax ^ 4 / lamMin ^ 2))
  refine ⟨c_Λ, mul_pos hc (lt_min one_pos (sq_pos_of_pos hmin)), C_Λ, by positivity,
    CR, hCR, fun {d k R} hd hk hkd hR hR2 ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let Δ := precisionWidth lamMin lamMax
  let rate := (d : ℝ)⁻¹ + k ^ 2 / (d : ℝ) ^ 2
  have hrate_nn : 0 ≤ rate := by dsimp [rate]; positivity
  refine ⟨?_, ?_⟩
  · have hmin_scale : min 1 (lamMin ^ 2) * min (Δ ^ 2) rate ≤
        min (Δ ^ 2) (lamMin ^ 2 * rate) := by
      have hm_nn : 0 ≤ min 1 (lamMin ^ 2) := le_min zero_le_one (sq_nonneg _)
      rw [mul_min_of_nonneg _ _ hm_nn]
      exact min_le_min (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hrate_nn)
    calc c_Λ * min (Δ ^ 2) rate
        = c * (min 1 (lamMin ^ 2) * min (Δ ^ 2) rate) := by dsimp [c_Λ]; ring
      _ ≤ c * min (Δ ^ 2) (lamMin ^ 2 * rate) := mul_le_mul_of_nonneg_left hmin_scale hc.le
      _ ≤ lowDimMinimaxRisk d k R lamMin lamMax := hlb' hd hk hkd hR hR2
  · let L := Real.log (2 * (d : ℝ))
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 := Real.log_le_log (by norm_num) h1
      rw [Real.log_exp, one_div, Real.log_inv] at h2
      linarith
    have hL_ge : (1 / 2 : ℝ) ≤ L :=
      hlog2.trans (Real.log_le_log zero_lt_two (by linarith))
    have hL_pos : 0 < L := by linarith
    have h16L2_ge1 : 1 ≤ 16 * L ^ 2 := by nlinarith
    have hlog_part : L / (d : ℝ) ≤ 16 * L ^ 2 * (d : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hd_pos.le)
    have hkL_part : (k + L) ^ 2 / (d : ℝ) ^ 2 ≤ 16 * L ^ 2 * (k ^ 2 / (d : ℝ) ^ 2) := by
      have hkL_le : k + L ≤ 4 * L * k := by nlinarith
      have hsq : (k + L) ^ 2 ≤ 16 * L ^ 2 * k ^ 2 := by
        calc (k + L) ^ 2 ≤ (4 * L * k) ^ 2 := pow_le_pow_left₀ (by positivity) hkL_le 2
          _ = 16 * L ^ 2 * k ^ 2 := by ring
      rw [show 16 * L ^ 2 * (k ^ 2 / (d : ℝ) ^ 2) = (16 * L ^ 2 * k ^ 2) / (d : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
    have hbr_le : L / (d : ℝ) + (k + L) ^ 2 / (d : ℝ) ^ 2 ≤ 16 * L ^ 2 * rate := by
      dsimp [rate]; linarith
    have hscale_ge1 : 1 ≤ C_Λ * L ^ 2 := by
      have h4_le : (4 : ℝ) ≤ C_Λ := le_max_left _ _
      nlinarith [sq_nonneg L]
    have hC16_le : 16 * C * (lamMax ^ 4 / lamMin ^ 2) ≤ C_Λ := le_max_right _ _
    calc lowDimMinimaxRisk d k R lamMin lamMax
        ≤ min (Δ ^ 2)
            (C * (lamMax ^ 4 / lamMin ^ 2) * (L / (d : ℝ) + (k + L) ^ 2 / (d : ℝ) ^ 2)) :=
          hub hd hmin hlt.le hk hR
      _ ≤ min (C_Λ * L ^ 2 * Δ ^ 2) (C_Λ * L ^ 2 * rate) := by
          refine min_le_min (le_mul_of_one_le_left (sq_nonneg _) hscale_ge1) ?_
          calc C * (lamMax ^ 4 / lamMin ^ 2) * (L / (d : ℝ) + (k + L) ^ 2 / (d : ℝ) ^ 2)
              ≤ C * (lamMax ^ 4 / lamMin ^ 2) * (16 * L ^ 2 * rate) :=
                mul_le_mul_of_nonneg_left hbr_le (by positivity)
            _ = (16 * C * (lamMax ^ 4 / lamMin ^ 2)) * (L ^ 2 * rate) := by ring
            _ ≤ C_Λ * (L ^ 2 * rate) := mul_le_mul_of_nonneg_right hC16_le (by positivity)
            _ = C_Λ * L ^ 2 * rate := by ring
      _ = C_Λ * L ^ 2 * min (Δ ^ 2) rate :=
          (mul_min_of_nonneg _ _ (by positivity)).symm

/-- **Theorem 2: Strong log-concavity**:
for every fixed compact interval `Λ = [lamMin, lamMax]` (`0 < lamMin < lamMax`), combines the
`ρ_{α, d}(Λ)` minimax lower bound, admissibility and risk bound for the explicit `P`-centered
norm estimator, the `log(2d)` upper bound for every constrained MLE `est`
(`IsConstrainedMLE P lamMin lamMax est`), and the matching minimax upper bound. -/
theorem thm_slc :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
    (∃ c > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      c * slcMinimaxRate d α lamMin lamMax ≤ slcMinimaxRisk d α lamMin lamMax) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsStrongLogConcavePrior α P →
      IsAdmissibleEstimator lamMin lamMax (centeredNormEstimator P lamMin lamMax) ∧
      estimatorSupRisk P lamMin lamMax (centeredNormEstimator P lamMin lamMax) ≤
        min (precisionWidth lamMin lamMax ^ 2)
          ((lamMax ^ 4 / (d : ℝ)) * (4 / α ^ 2 + 4 / (α * lamMin) + 2 / lamMin ^ 2))) ∧
    (∃ C_mle > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsStrongLogConcavePrior α P →
      ∀ {est : EuclideanSpace ℝ (Fin d) → ℝ}, IsConstrainedMLE P lamMin lamMax est →
      estimatorSupRisk P lamMin lamMax est ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C_mle * ((1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)))) ∧
    (∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      slcMinimaxRisk d α lamMin lamMax ≤ C * slcMinimaxRate d α lamMin lamMax) :=
  fun hmin hlt ↦ ⟨slcMinimaxRisk_lower_bound hmin hlt,
    fun {_d} hd {_α} hα {_P} hP ↦
      ⟨isAdmissibleEstimator_centeredNormEstimator _ hmin hlt.le,
        slc_centeredNormEstimator_mse_upper_bound hd hα hmin hlt.le hP⟩,
    slc_mle_mse_upper_bound_of_isConstrainedMLE hmin hlt.le,
    slcMinimaxRisk_upper_bound hmin hlt.le⟩

/-- Specialization of `thm_slc` to the canonical constrained MLE `mleEstimator`. -/
theorem thm_slc_mleEstimator :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
    (∃ c > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      c * slcMinimaxRate d α lamMin lamMax ≤ slcMinimaxRisk d α lamMin lamMax) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsStrongLogConcavePrior α P →
      estimatorSupRisk P lamMin lamMax (centeredNormEstimator P lamMin lamMax) ≤
        min (precisionWidth lamMin lamMax ^ 2)
          ((lamMax ^ 4 / (d : ℝ)) * (4 / α ^ 2 + 4 / (α * lamMin) + 2 / lamMin ^ 2))) ∧
    (∃ C_mle > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsStrongLogConcavePrior α P →
      estimatorSupRisk P lamMin lamMax (mleEstimator P lamMin lamMax) ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C_mle * ((1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)))) ∧
    (∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      slcMinimaxRisk d α lamMin lamMax ≤ C * slcMinimaxRate d α lamMin lamMax) :=
  fun hmin hlt ↦ ⟨slcMinimaxRisk_lower_bound hmin hlt,
    fun {_d} hd {_α} hα {_P} hP ↦
      slc_centeredNormEstimator_mse_upper_bound hd hα hmin hlt.le hP,
    slc_mle_mse_upper_bound hmin hlt.le,
    slcMinimaxRisk_upper_bound hmin hlt.le⟩

end MainTheorems

/-! ### 4. Joint non-vacuity witnesses -/

section NonVacuity

/-- Joint non-vacuity witness for `IsLowDimPrior` and `thm_ld_main` on a two-point non-Dirac
distribution in `EuclideanSpace ℝ (Fin 2)` with `Λ = [1, 2]`, `k = 2`, `R = 1`. -/
theorem exists_lowDim_joint_witness :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 2)),
      IsLowDimPrior 1 2 2 1 P ∧
      IsConstrainedMLE P 1 2 (mleEstimator P 1 2) ∧
      0 < lowDimMinimaxRisk 2 2 1 1 2 ∧
      ∃ C > 0, ∀ {est : EuclideanSpace ℝ (Fin 2) → ℝ}, IsConstrainedMLE P 1 2 est →
        estimatorSupRisk P 1 2 est ≤
          min (precisionWidth 1 2 ^ 2)
            (C * ((2 : ℝ) ^ 4 / 1 ^ 2) *
              (Real.log (2 * (2 : ℝ)) / 2 + (2 + Real.log (2 * (2 : ℝ))) ^ 2 / 2 ^ 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac e₀
  have h12 : (1 : ℝ) + Real.log 2 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  obtain ⟨hP_ld, _⟩ := uncenteredNormVarStat_two_point_counterexample (d := 2) (by norm_num)
    (lamMin := 1) (lamMax := 2) (k := 2) (R := 1) (r := 1) (lam := 1) h12 le_rfl one_pos he₀
  have _ : IsProbabilityMeasure P := (isLowDimPrior_def 1 2 2 1 P).mp hP_ld |>.1
  have hlb : 0 < lowDimMinimaxRisk 2 2 1 1 2 := by
    have hge := lowDimMinimaxRisk_ge_universal (d := 2) (by norm_num) (k := 2) (R := 1)
      (lamMin := 1) (lamMax := 2) (by norm_num) zero_le_one one_pos (by norm_num)
    have hpos : (0 : ℝ) < (3 / 128 : ℝ) *
        min (precisionWidth 1 2 ^ 2) ((1 : ℝ) ^ 2 / (2 : ℝ)) := by
      rw [precisionWidth_apply]; norm_num
    exact hpos.trans_le hge
  obtain ⟨C, hC, hmle⟩ := ld_mle_mse_upper_bound_of_isConstrainedMLE
  exact ⟨P, hP_ld, isConstrainedMLE_mleEstimator P one_pos (by norm_num), hlb, C, hC,
    fun {_est} hest ↦ hmle (by norm_num) one_pos (by norm_num) hP_ld hest⟩

/-- Joint non-vacuity witness for `IsStrongLogConcavePrior` and `thm_slc` on the isotropic
Gaussian `N(0, (1/2) I_2)` (`α = 2`) in `EuclideanSpace ℝ (Fin 2)` with `Λ = [1, 2]`. -/
theorem exists_slc_joint_witness :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 2)),
      IsStrongLogConcavePrior 2 P ∧
      IsAdmissibleEstimator 1 2 (centeredNormEstimator P 1 2) ∧
      IsConstrainedMLE P 1 2 (mleEstimator P 1 2) ∧
      0 < slcMinimaxRisk 2 2 1 2 ∧
      estimatorSupRisk P 1 2 (centeredNormEstimator P 1 2) ≤
        min (precisionWidth 1 2 ^ 2)
          (((2 : ℝ) ^ 4 / 2) * (4 / 2 ^ 2 + 4 / (2 * 1) + 2 / 1 ^ 2)) ∧
      ∃ C_mle > 0, ∀ {est : EuclideanSpace ℝ (Fin 2) → ℝ}, IsConstrainedMLE P 1 2 est →
        estimatorSupRisk P 1 2 est ≤
          min (precisionWidth 1 2 ^ 2)
            (C_mle * ((1 + (2 : ℝ)⁻¹) ^ 2 * Real.log (2 * (2 : ℝ)) / 2)) := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hP_slc : IsStrongLogConcavePrior 2 P :=
    isStrongLogConcavePrior_multivariateGaussian_iso two_pos
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc two_pos hP_slc
  obtain ⟨⟨c, hc, hlb⟩, hnorm, ⟨Cmle, hCmle, hmle⟩, _⟩ :=
    thm_slc (lamMin := 1) (lamMax := 2) one_pos (by norm_num)
  have hpos : 0 < slcMinimaxRisk 2 2 1 2 := by
    have hrate : 0 < slcMinimaxRate 2 2 1 2 := by
      rw [slcMinimaxRate_apply]; norm_num
    exact (mul_pos hc hrate).trans_le (hlb (by norm_num) two_pos)
  exact ⟨P, hP_slc, isAdmissibleEstimator_centeredNormEstimator P one_pos (by norm_num),
    isConstrainedMLE_mleEstimator P one_pos (by norm_num), hpos,
    (hnorm (by norm_num) two_pos hP_slc).2, Cmle, hCmle,
    fun {_est} hest ↦ hmle (by norm_num) two_pos hP_slc hest⟩

end NonVacuity

end Papers.arxiv_2609_33008

end
