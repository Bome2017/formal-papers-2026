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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2609_33008.Likelihood

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Low-Intrinsic-Dimensionality Minimax Lower Bounds

This module formalizes the minimax lower bounds for blind Gaussian noise-precision estimation
under low-intrinsic-dimensionality priors `IsLowDimPrior` from `arXiv:2609.33008`
(Section 3.1, Appendix B.1–B.2):

* **Universal parametric lower bound**:
  `pointwiseMinimaxRisk_ge_universal` and `lowDimMinimaxRisk_ge_universal`.
* **Single-layer $\chi^2$ approximation**:
  `empiricalCloud`, `chiSqDiv_empiricalCloud_conv_eq`, and `chiSqDiv_empiricalCloud_conv_le`.
* **Intrinsic-dimensional indistinguishable pair**:
  `ld_indistinguishable_pair` and the combined minimax lower bound
  `lowDimMinimaxRisk_lower_bound`.

## Source correspondence

* `arXiv:2609.33008`, `sections/03_main_results.tex`,
  `appendix/02_low_intrinsic.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_33008

open Filter InformationTheory MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

/-! ### 1. Universal parametric lower bound (`prop:ld-universal-lb`) -/

section UniversalLowerBound

/-- The point mass at `0` belongs to `IsLowDimPrior lamMin lamMax k R` whenever `1 ≤ k` and
`0 ≤ R`. -/
theorem isLowDimPrior_dirac_zero {d : ℕ} {lamMin lamMax k R : ℝ} (hk : 1 ≤ k) (hR : 0 ≤ R) :
    IsLowDimPrior lamMin lamMax k R (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
  rw [isLowDimPrior_iff_exists_nat]
  refine ⟨inferInstance, Measure.support_subset_of_isClosed Metric.isClosed_closedBall
    ((ae_dirac_iff Metric.isClosed_closedBall.measurableSet).mpr (by simp [dist_self, hR])),
    1, ?_, by simp; linarith⟩
  have hsub : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).support ⊆ ({0} : Set _) :=
    Measure.support_subset_of_isClosed isClosed_singleton
      (by change ∀ᵐ x ∂Measure.dirac 0, x ∈ ({0} : Set _); simp)
  simpa using (Metric.coveringNumber_le_encard_self _).trans (Set.encard_le_encard hsub)

/-- The set of fixed-`P` minimax risks over `IsLowDimPrior lamMin lamMax k R` is bounded above
when `lamMin ≤ lamMax`. -/
theorem bddAbove_pointwiseMinimaxRisk {d : ℕ} {lamMin lamMax : ℝ} (hle : lamMin ≤ lamMax)
    (k R : ℝ) :
    BddAbove ((fun P : Measure (EuclideanSpace ℝ (Fin d)) ↦
      pointwiseMinimaxRisk P lamMin lamMax) '' {P | IsLowDimPrior lamMin lamMax k R P}) := by
  refine ⟨precisionWidth lamMin lamMax ^ 2, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [mem_ofPred_eq, isLowDimPrior_def] at hP
  have _ : IsProbabilityMeasure P := hP.1
  exact pointwiseMinimaxRisk_le_precisionWidth_sq P hle

private lemma sub_log_one_add_le_half_sq {u : ℝ} (hu : 0 ≤ u) :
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
  rw [add_zero, Real.log_one, sub_zero, zero_pow (by norm_num), zero_div, add_zero] at h0
  linarith

/-- **Universal parametric lower bound**: for every probability
measure `P` on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) and `0 < lamMin < lamMax`,
`(3 / 128) * min (precisionWidth lamMin lamMax ^ 2) (lamMin ^ 2 / d) ≤
  pointwiseMinimaxRisk P lamMin lamMax`. -/
theorem pointwiseMinimaxRisk_ge_universal {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hlt : lamMin < lamMax) :
    (3 / 128 : ℝ) * min (precisionWidth lamMin lamMax ^ 2) (lamMin ^ 2 / (d : ℝ)) ≤
      pointwiseMinimaxRisk P lamMin lamMax := by
  let Δ := precisionWidth lamMin lamMax
  let δ := min (Δ / 4) (lamMin / (4 * Real.sqrt (d : ℝ)))
  let lam₀ := lamMin
  let lam₁ := lam₀ + 2 * δ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; rw [precisionWidth_apply]; exact sub_pos.mpr hlt
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hlam₁_pos : 0 < lam₁ := by positivity
  have h2δ_le_Δ : 2 * δ ≤ Δ / 2 := by linarith [min_le_left (Δ / 4) (lamMin / (4 * Real.sqrt d))]
  have hmem₀ : lam₀ ∈ precisionSet lamMin lamMax := mem_precisionSet_iff.mpr ⟨le_rfl, hlt.le⟩
  have hmem₁ : lam₁ ∈ precisionSet lamMin lamMax := by
    rw [mem_precisionSet_iff]
    exact ⟨by linarith, by have : Δ = lamMax - lamMin := precisionWidth_apply _ _; linarith⟩
  have hkl_le : InformationTheory.klDiv (obsLaw P lam₀) (obsLaw P lam₁) ≤
      InformationTheory.klDiv (noiseLaw d lam₀) (noiseLaw d lam₁) := by
    have heq (l : ℝ) : obsLaw P l =
        (P.prod (noiseLaw d l)).map (fun p : EuclideanSpace ℝ (Fin d) × _ ↦ p.1 + p.2) := by
      rw [obsLaw_def, Measure.conv]
    rw [heq lam₀, heq lam₁]
    refine (InformationTheory.klDiv_map_le _ _ (by fun_prop)).trans ?_
    rw [MeasureTheory.Measure.klDiv_prod_right P, measure_univ, one_mul]
  have hkl_noise_ne_top : InformationTheory.klDiv (noiseLaw d lam₀) (noiseLaw d lam₁) ≠ ∞ := by
    rw [noiseLaw_def, noiseLaw_def]
    exact klDiv_multivariateGaussian_iso_ne_top 0 (inv_pos.mpr hmin) (inv_pos.mpr hlam₁_pos)
  have hkl_ne_top := ne_top_of_le_ne_top hkl_noise_ne_top hkl_le
  have hkl_toReal_le :
      (InformationTheory.klDiv (obsLaw P lam₀) (obsLaw P lam₁)).toReal ≤ 1 / 16 := by
    have h1 := ENNReal.toReal_mono hkl_noise_ne_top hkl_le
    rw [noiseLaw_def, noiseLaw_def,
      toReal_klDiv_multivariateGaussian_inv_eq_gaussianExcessLikelihood 0 hmin hlam₁_pos,
      gaussianExcessLikelihood_apply] at h1
    let u := 2 * δ / lam₀
    have hu_nonneg : 0 ≤ u := by positivity
    have h2δ_le_sqrt : 2 * δ ≤ lam₀ / (2 * Real.sqrt (d : ℝ)) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq
        (by dsimp [lam₀]; ring)
    have hu_le : u ≤ 1 / (2 * Real.sqrt (d : ℝ)) := (div_le_iff₀ hmin).mpr
      (h2δ_le_sqrt.trans_eq (by ring))
    have hsq_u : (d : ℝ) * u ^ 2 / 4 ≤ 1 / 16 := by
      have hu2 : u ^ 2 ≤ 1 / (4 * (d : ℝ)) := (pow_le_pow_left₀ hu_nonneg hu_le 2).trans_eq
        (by rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring)
      have := mul_le_mul_of_nonneg_left hu2 hd_pos.le
      rw [show (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 4 by field_simp [hd_pos.ne']] at this; linarith
    rw [show lam₁ / lam₀ = 1 + u by dsimp [lam₁, lam₀, u]; rw [add_div, div_self hmin.ne'],
      show 1 + u - 1 - Real.log (1 + u) = u - Real.log (1 + u) by ring] at h1
    calc (InformationTheory.klDiv (obsLaw P lam₀) (obsLaw P lam₁)).toReal
        ≤ ((d : ℝ) / 2) * (u - Real.log (1 + u)) := h1
      _ ≤ ((d : ℝ) / 2) * (u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (sub_log_one_add_le_half_sq hu_nonneg) (by positivity)
      _ = (d : ℝ) * u ^ 2 / 4 := by ring
      _ ≤ 1 / 16 := hsq_u
  have htv_le : ProbabilityTheory.probTvDist (obsLaw P lam₀) (obsLaw P lam₁) ≤ 1 / 4 := by
    have h16 : Real.sqrt (1 / 16) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [probTvDist_le_sqrt_half_klDiv hkl_ne_top,
      (Real.sqrt_le_sqrt (by linarith : 2⁻¹ *
        (InformationTheory.klDiv (obsLaw P lam₀) (obsLaw P lam₁)).toReal ≤ 1 / 16)).trans_eq h16]
  have hδ2 : δ ^ 2 = (1 / 16 : ℝ) * min (Δ ^ 2) (lamMin ^ 2 / (d : ℝ)) := by
    have h1 : (Δ / 4) ^ 2 = (1 / 16 : ℝ) * Δ ^ 2 := by ring
    have h2 : (lamMin / (4 * Real.sqrt (d : ℝ))) ^ 2 = (1 / 16 : ℝ) * (lamMin ^ 2 / d) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
    dsimp only [δ]
    rcases le_total (Δ / 4) (lamMin / (4 * Real.sqrt (d : ℝ))) with h | h
    · have := pow_le_pow_left₀ (by positivity) h 2
      rw [min_eq_left h, h1, min_eq_left (by linarith : Δ ^ 2 ≤ lamMin ^ 2 / (d : ℝ))]
    · have := pow_le_pow_left₀ (by positivity) h 2
      rw [min_eq_right h, h2, min_eq_right (by linarith : lamMin ^ 2 / (d : ℝ) ≤ Δ ^ 2)]
  calc (3 / 128 : ℝ) * min (Δ ^ 2) (lamMin ^ 2 / (d : ℝ))
      = ((4 * δ ^ 2) / 8) * (1 - 1 / 4) := by rw [hδ2]; ring
    _ ≤ ((lam₁ - lam₀) ^ 2 / 8) *
          (1 - ProbabilityTheory.probTvDist (obsLaw P lam₀) (obsLaw P lam₁)) := by
        rw [show (lam₁ - lam₀) ^ 2 = 4 * δ ^ 2 by dsimp [lam₁]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ pointwiseMinimaxRisk P lamMin lamMax := two_point_minimax_lower_bound P hmem₀ hmem₁

/-- Universal parametric lower bound for `lowDimMinimaxRisk`. -/
theorem lowDimMinimaxRisk_ge_universal {d : ℕ} (hd : 1 ≤ d) {k R lamMin lamMax : ℝ}
    (hk : 1 ≤ k) (hR : 0 ≤ R) (hmin : 0 < lamMin) (hlt : lamMin < lamMax) :
    (3 / 128 : ℝ) * min (precisionWidth lamMin lamMax ^ 2) (lamMin ^ 2 / (d : ℝ)) ≤
      lowDimMinimaxRisk d k R lamMin lamMax := by
  rw [lowDimMinimaxRisk_def]
  exact (pointwiseMinimaxRisk_ge_universal hd (Measure.dirac 0) hmin hlt).trans
    (le_csSup (bddAbove_pointwiseMinimaxRisk hlt.le k R)
      (mem_image_of_mem _ (isLowDimPrior_dirac_zero hk hR)))

end UniversalLowerBound

/-! ### 2. Single-layer $\chi^2$ approximation (`lem:ld-single-layer-chi2`) -/

section SingleLayerChi2

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Empirical probability measure supported on a finite point cloud `x : Fin J → ℝ^d`. -/
def empiricalCloud {d J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((J : ℝ≥0)⁻¹ : ℝ≥0) • ∑ j : Fin J, Measure.dirac (x j)

theorem empiricalCloud_def {d J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    empiricalCloud x = ((J : ℝ≥0)⁻¹ : ℝ≥0) • ∑ j : Fin J, Measure.dirac (x j) := by
  rfl

private lemma empiricalCloud_eq_ennreal_smul {d J : ℕ} (x : Fin J → Euc d) :
    empiricalCloud x = ((J : ℝ≥0∞)⁻¹) • ∑ j : Fin J, Measure.dirac (x j) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [empiricalCloud_def]
  · rw [empiricalCloud_def, ← Measure.coe_nnreal_smul,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega))]; rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma sfinite_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) [∀ i, SFinite (μ i)] : SFinite (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert i s hi _ => rw [Finset.sum_insert hi]; infer_instance

private lemma conv_finset_sum_left {G ι : Type*} [AddCommMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (s : Finset ι) (μ : ι → Measure G) [∀ i, SFinite (μ i)]
    (ν : Measure G) [SFinite ν] : (∑ i ∈ s, μ i).conv ν = ∑ i ∈ s, (μ i).conv ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.zero_conv]
  | insert i s hi ih =>
      have := sfinite_finset_sum s μ
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_conv, ih]

private lemma integral_finset_sum_measure_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (x : ι → α) (f : α → ℝ) :
    ∫ z, f z ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hint_s : Integrable f (∑ j ∈ s, Measure.dirac (x j)) := by
        clear ih hi; induction s using Finset.induction_on with
        | empty => simp
        | insert j t hj iht =>
            rw [Finset.sum_insert hj]; exact (integrable_dirac (by simp)).add_measure iht
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        integral_add_measure (integrable_dirac (by simp)) hint_s, integral_dirac, ih]

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext x; simp]
  exact Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb)
    continuous_const hf

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext x; simp]
  exact Finset.sum_induction _ (fun g ↦ Integrable g μ) (fun _ _ ha hb ↦ ha.add hb)
    (integrable_zero _ _ _) hf

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- For `1 ≤ J`, `empiricalCloud x` is a probability measure. -/
theorem isProbabilityMeasure_empiricalCloud {d J : ℕ} (hJ : 1 ≤ J)
    (x : Fin J → EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (empiricalCloud x) := by
  constructor
  rw [empiricalCloud_eq_ennreal_smul, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _),
    Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top J)

/-- Integrating any real function against `empiricalCloud x` averages its values at `x j`. -/
theorem integral_empiricalCloud {d J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z, f z ∂(empiricalCloud x) = (J : ℝ)⁻¹ * ∑ j : Fin J, f (x j) := by
  rw [empiricalCloud_eq_ennreal_smul, integral_smul_measure, smul_eq_mul,
    integral_finset_sum_measure_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Convolution of `empiricalCloud x` with any `s`-finite measure `ν`. -/
theorem empiricalCloud_conv {d J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν] :
    (empiricalCloud x).conv ν =
      ((J : ℝ≥0)⁻¹ : ℝ≥0) • ∑ j : Fin J, (Measure.dirac (x j)).conv ν := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [empiricalCloud_def]
  · rw [empiricalCloud_eq_ennreal_smul, Measure.conv_smul_left, conv_finset_sum_left,
      ← Measure.coe_nnreal_smul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega))]; rfl

/-- Convolution of `empiricalCloud x` with an isotropic Gaussian `N(0, a I_d)` (`0 ≤ a`) is the
uniform mixture of `N(x j, a I_d)`. -/
theorem empiricalCloud_conv_multivariateGaussian {d J : ℕ}
    (x : Fin J → EuclideanSpace ℝ (Fin d)) {a : ℝ} (ha : 0 ≤ a) :
    (empiricalCloud x).conv
        (multivariateGaussian 0 (a • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ((J : ℝ≥0)⁻¹ : ℝ≥0) • ∑ j : Fin J,
        multivariateGaussian (x j) (a • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [empiricalCloud_conv]; congr 2; ext1 j
  rw [← TauCeti.Probability.multivariateGaussian_zero_right (x j),
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian (x j) 0
      Matrix.PosSemidef.zero (Matrix.PosSemidef.one.smul ha), add_zero, zero_add]

private noncomputable def isoGauss (d : ℕ) (v : ℝ) : Measure (Euc d) :=
  multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))

private instance instIsProbIsoGauss (d : ℕ) (v : ℝ) : IsProbabilityMeasure (isoGauss d v) := by
  rw [isoGauss]; infer_instance

private noncomputable def isoDensity (d : ℕ) (v : ℝ) (z : Euc d) : ℝ :=
  (v⁻¹ / (2 * Real.pi)) ^ ((d : ℝ) / 2) * Real.exp (-(v⁻¹ / 2) * ‖z‖ ^ 2)

private lemma isoDensity_pos {d : ℕ} {v : ℝ} (hv : 0 < v) (z : Euc d) : 0 < isoDensity d v z := by
  dsimp [isoDensity]; positivity

private lemma continuous_isoDensity {d : ℕ} (v : ℝ) : Continuous (isoDensity d v) := by
  change Continuous fun z ↦
    (v⁻¹ / (2 * Real.pi)) ^ ((d : ℝ) / 2) * Real.exp (-(v⁻¹ / 2) * ‖z‖ ^ 2)
  fun_prop

private lemma isoGauss_eq_noiseLaw {d : ℕ} (v : ℝ) : isoGauss d v = noiseLaw d v⁻¹ := by
  rw [isoGauss, noiseLaw_def, inv_inv]

private lemma obsDensity_dirac_zero {d : ℕ} (v : ℝ) (y : Euc d) :
    obsDensity (Measure.dirac 0) v⁻¹ y = isoDensity d v y := by
  rw [obsDensity_apply, posteriorPartition_def, integral_dirac, zero_sub, norm_neg]; rfl

private lemma isoGauss_eq_withDensity {d : ℕ} {v : ℝ} (hv : 0 < v) :
    isoGauss d v = volume.withDensity fun y ↦ ENNReal.ofReal (isoDensity d v y) := by
  have hobs : obsLaw (Measure.dirac (0 : Euc d)) v⁻¹ = isoGauss d v := by
    rw [obsLaw_def, Measure.dirac_zero_conv, isoGauss_eq_noiseLaw]
  rw [← hobs, obsLaw_eq_withDensity (Measure.dirac 0) (inv_pos.mpr hv)]
  congr 1 with y; rw [obsDensity_dirac_zero]

private lemma integrable_isoDensity {d : ℕ} {v : ℝ} (hv : 0 < v) :
    Integrable (isoDensity d v) volume := by
  rw [show isoDensity d v = obsDensity (Measure.dirac 0) v⁻¹
    from funext fun y ↦ (obsDensity_dirac_zero v y).symm]
  exact integrable_obsDensity (Measure.dirac 0) (inv_pos.mpr hv)

private lemma integral_isoDensity_eq_one {d : ℕ} {v : ℝ} (hv : 0 < v) :
    ∫ y, isoDensity d v y ∂volume = 1 := by
  rw [show isoDensity d v = obsDensity (Measure.dirac 0) v⁻¹
    from funext fun y ↦ (obsDensity_dirac_zero v y).symm]
  exact integral_obsDensity (Measure.dirac 0) (inv_pos.mpr hv)

private lemma obsDensity_eq_integral_isoDensity {d : ℕ} (P : Measure (Euc d)) (v : ℝ)
    (y : Euc d) : obsDensity P v⁻¹ y = ∫ x, isoDensity d v (y - x) ∂P := by
  rw [obsDensity_apply, posteriorPartition_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by simp only [isoDensity, norm_sub_rev])

private lemma integral_isoDensity_conv {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (y : Euc d) :
    ∫ x, isoDensity d a (y - x) ∂(isoGauss d b) = isoDensity d (a + b) y := by
  have hconv : obsLaw (isoGauss d b) a⁻¹ = isoGauss d (a + b) := by
    rw [obsLaw_def, ← isoGauss_eq_noiseLaw a]
    change (multivariateGaussian 0 (b • 1)) ∗ (multivariateGaussian 0 (a • 1)) = _
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (Matrix.PosSemidef.one.smul hb) (Matrix.PosSemidef.one.smul ha.le), add_zero,
      ← add_smul, add_comm b a]; rfl
  have hwd : volume.withDensity (fun z ↦ ENNReal.ofReal (obsDensity (isoGauss d b) a⁻¹ z)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (isoDensity d (a + b) z)) := by
    rw [← obsLaw_eq_withDensity (isoGauss d b) (inv_pos.mpr ha), hconv,
      isoGauss_eq_withDensity (by linarith)]
  have heq := MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
    (continuous_obsDensity (isoGauss d b) (inv_pos.mpr ha).le) (continuous_isoDensity (a + b))
    (fun z ↦ obsDensity_nonneg (isoGauss d b) (inv_pos.mpr ha).le z)
    (fun z ↦ (isoDensity_pos (by linarith) z).le) hwd
  rw [← obsDensity_eq_integral_isoDensity (isoGauss d b) a y]; exact congrFun heq y

private lemma integrable_rexp_neg_mul_sq_norm_local {d : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun z : Euc d ↦ Real.exp (-α * ‖z‖ ^ 2)) volume := by
  have hc := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Euc d) (b := (α : ℂ)) (by simpa using hα) 0 0).re
  refine hc.congr (.of_forall fun z ↦ ?_)
  simp [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.exp_ofReal_re]

private lemma integrable_and_integral_isoDensity_sq_div {d : ℕ} {a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (x : Euc d) :
    Integrable (fun y ↦ isoDensity d a (y - x) ^ 2 / isoDensity d (a + b) y) volume ∧
      ∫ y, isoDensity d a (y - x) ^ 2 / isoDensity d (a + b) y ∂volume =
        ((a + b) ^ 2 / (a * (a + 2 * b))) ^ ((d : ℝ) / 2) * Real.exp (‖x‖ ^ 2 / (a + 2 * b)) := by
  let c := a + b; have hc : 0 < c := by linarith
  have hab2 : 0 < a + 2 * b := by linarith
  let α := (a + 2 * b) / (2 * a * c); have hα : 0 < α := by positivity
  let k := (2 * c) / (a + 2 * b); let v₀ : Euc d := k • x
  let pref := c / (2 * Real.pi * a ^ 2); have hpref : 0 < pref := by positivity
  have hpref_eq : ((a⁻¹ / (2 * Real.pi)) ^ ((d : ℝ) / 2)) ^ 2 /
      (c⁻¹ / (2 * Real.pi)) ^ ((d : ℝ) / 2) = pref ^ ((d : ℝ) / 2) := by
    have h1 : ((a⁻¹ / (2 * Real.pi)) ^ ((d : ℝ) / 2)) ^ 2 =
        ((a⁻¹ / (2 * Real.pi)) ^ 2) ^ ((d : ℝ) / 2) := by
      have hp : 0 ≤ a⁻¹ / (2 * Real.pi) := by positivity
      rw [← Real.rpow_natCast ((a⁻¹ / (2 * Real.pi)) ^ ((d : ℝ) / 2)) 2,
        ← Real.rpow_natCast (a⁻¹ / (2 * Real.pi)) 2,
        ← Real.rpow_mul hp, ← Real.rpow_mul hp, Nat.cast_ofNat, mul_comm ((d : ℝ) / 2) 2]
    rw [h1, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1; dsimp [pref]; field_simp [ha.ne', hc.ne', Real.pi_ne_zero]
  have hexp_eq (y : Euc d) : -(a⁻¹) * ‖y - x‖ ^ 2 + (c⁻¹ / 2) * ‖y‖ ^ 2 =
      -α * ‖y - v₀‖ ^ 2 + (a + 2 * b)⁻¹ * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real y x, norm_sub_sq_real y v₀]
    dsimp only [v₀]; rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hc_eq : c = a + b := rfl
    dsimp only [α, k]; field_simp [ha.ne', hc.ne', hab2.ne']; rw [hc_eq]; ring
  have hfun_eq (y : Euc d) : isoDensity d a (y - x) ^ 2 / isoDensity d c y =
      (pref ^ ((d : ℝ) / 2) * Real.exp (‖x‖ ^ 2 / (a + 2 * b))) *
        Real.exp (-α * ‖y - v₀‖ ^ 2) := by
    dsimp only [isoDensity]
    rw [mul_pow, mul_div_mul_comm, hpref_eq, ← Real.exp_nat_mul, ← Real.exp_sub,
      show (2 : ℕ) * (-(a⁻¹ / 2) * ‖y - x‖ ^ 2) - -(c⁻¹ / 2) * ‖y‖ ^ 2 =
        -(a⁻¹) * ‖y - x‖ ^ 2 + (c⁻¹ / 2) * ‖y‖ ^ 2 by push_cast; ring,
      hexp_eq y, Real.exp_add, mul_assoc,
      show (a + 2 * b)⁻¹ * ‖x‖ ^ 2 = ‖x‖ ^ 2 / (a + 2 * b) by ring, mul_comm (Real.exp _)]
  have hint_shift := (integrable_rexp_neg_mul_sq_norm_local (d := d) hα).comp_sub_right v₀
  constructor
  · change Integrable (fun y ↦ isoDensity d a (y - x) ^ 2 / isoDensity d c y) _
    simp_rw [hfun_eq]; exact hint_shift.const_mul _
  change ∫ y, isoDensity d a (y - x) ^ 2 / isoDensity d c y ∂volume = _
  simp_rw [hfun_eq]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : Euc d ↦ Real.exp (-α * ‖z‖ ^ 2)) v₀,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hα, finrank_euclideanSpace_fin, mul_assoc,
    mul_comm (Real.exp _), ← mul_assoc, ← Real.mul_rpow hpref.le (by positivity)]
  congr 2; dsimp only [pref, α, c]; field_simp [ha.ne', hc.ne', hab2.ne', Real.pi_ne_zero]

private noncomputable def empiricalDensity (d J : ℕ) (a : ℝ) (x : Fin J → Euc d) (y : Euc d) :
    ℝ :=
  (J : ℝ)⁻¹ * ∑ j : Fin J, isoDensity d a (y - x j)

private lemma empiricalDensity_pos {d J : ℕ} (hJ : 1 ≤ J) {a : ℝ} (ha : 0 < a)
    (x : Fin J → Euc d) (y : Euc d) : 0 < empiricalDensity d J a x y :=
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hJ))
    (Finset.sum_pos (fun j _ ↦ isoDensity_pos ha (y - x j)) Finset.univ_nonempty)

private lemma continuous_empiricalDensity {d J : ℕ} (a : ℝ) (x : Fin J → Euc d) :
    Continuous (empiricalDensity d J a x) :=
  continuous_const.mul (continuous_finset_sum' Finset.univ fun _ _ ↦
    (continuous_isoDensity a).comp (continuous_id.sub continuous_const))

private lemma continuous_empiricalDensity_uncurry {d J : ℕ} (a : ℝ) :
    Continuous (Function.uncurry (empiricalDensity d J a)) :=
  continuous_const.mul (continuous_finset_sum' Finset.univ fun j _ ↦
    (continuous_isoDensity a).comp
      (continuous_snd.sub ((continuous_apply j).comp continuous_fst)))

private lemma empiricalCloud_conv_eq_withDensity {d J : ℕ} (hJ : 1 ≤ J) {a : ℝ} (ha : 0 < a)
    (x : Fin J → Euc d) :
    (empiricalCloud x).conv (isoGauss d a) =
      volume.withDensity fun y ↦ ENNReal.ofReal (empiricalDensity d J a x y) := by
  have := isProbabilityMeasure_empiricalCloud hJ x
  rw [isoGauss_eq_noiseLaw a, ← obsLaw_def,
    obsLaw_eq_withDensity (empiricalCloud x) (inv_pos.mpr ha)]
  congr 1 with y
  rw [obsDensity_eq_integral_isoDensity (empiricalCloud x) a y, integral_empiricalCloud]; rfl

private lemma chiSqDiv_empiricalCloud_conv_eq_lintegral {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (x : Fin J → Euc d) :
    InformationTheory.chiSqDiv ((empiricalCloud x).conv (isoGauss d a)) (isoGauss d (a + b)) =
      ∫⁻ y, ENNReal.ofReal
        ((empiricalDensity d J a x y - isoDensity d (a + b) y) ^ 2 / isoDensity d (a + b) y)
        ∂volume := by
  have hab : 0 < a + b := by linarith
  let qhat : Euc d → ℝ := empiricalDensity d J a x; let g : Euc d → ℝ := isoDensity d (a + b)
  have hP_wd := empiricalCloud_conv_eq_withDensity hJ ha x
  have hG_wd : isoGauss d (a + b) = volume.withDensity fun y ↦ ENNReal.ofReal (g y) :=
    isoGauss_eq_withDensity hab
  have hG_ac_vol : isoGauss d (a + b) ≪ volume := by
    rw [hG_wd]; exact withDensity_absolutelyContinuous _ _
  have hP_ac_G : (empiricalCloud x).conv (isoGauss d a) ≪ isoGauss d (a + b) := by
    rw [hP_wd, hG_wd]
    exact (withDensity_absolutelyContinuous _ _).trans (absolutelyContinuous_withDensity_ofReal
      (continuous_isoDensity (a + b)).aemeasurable (.of_forall (isoDensity_pos hab)))
  have := isProbabilityMeasure_empiricalCloud hJ x
  have hrn_div : ((empiricalCloud x).conv (isoGauss d a)).rnDeriv (isoGauss d (a + b)) =ᵐ[
      isoGauss d (a + b)] fun y ↦ ENNReal.ofReal (qhat y / g y) := by
    have h1 := Measure.rnDeriv_eq_div (μ := (empiricalCloud x).conv (isoGauss d a))
      (ν := isoGauss d (a + b)) (ξ := volume)
      (by rw [hP_wd]; exact withDensity_absolutelyContinuous _ _) hG_ac_vol
    have hrn_P : ((empiricalCloud x).conv (isoGauss d a)).rnDeriv volume =ᵐ[volume]
        fun y ↦ ENNReal.ofReal (qhat y) :=
      hP_wd ▸ Measure.rnDeriv_withDensity volume
        (continuous_empiricalDensity a x).measurable.ennreal_ofReal
    have hrn_G : (isoGauss d (a + b)).rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (g y) :=
      hG_wd ▸ Measure.rnDeriv_withDensity volume
        (continuous_isoDensity (a + b)).measurable.ennreal_ofReal
    filter_upwards [h1, hG_ac_vol.ae_le hrn_P, hG_ac_vol.ae_le hrn_G] with y hy hPy hGy
    rw [hy, hPy, hGy, ENNReal.ofReal_div_of_pos (isoDensity_pos hab y)]
  rw [chiSqDiv_of_ac hP_ac_G]
  calc ∫⁻ y, ENNReal.ofReal ((((((empiricalCloud x).conv (isoGauss d a)).rnDeriv
          (isoGauss d (a + b)) y).toReal) - 1) ^ 2) ∂(isoGauss d (a + b))
      = ∫⁻ y, ENNReal.ofReal ((qhat y / g y - 1) ^ 2) ∂(isoGauss d (a + b)) := by
        refine lintegral_congr_ae ?_; filter_upwards [hrn_div] with y hy
        rw [hy, ENNReal.toReal_ofReal (div_nonneg (empiricalDensity_pos hJ ha x y).le
          (isoDensity_pos hab y).le)]
    _ = ∫⁻ y, ENNReal.ofReal (g y) * ENNReal.ofReal ((qhat y / g y - 1) ^ 2) ∂volume := by
        have hmeas_q : Measurable fun y ↦ ENNReal.ofReal ((qhat y / g y - 1) ^ 2) :=
          (((continuous_empiricalDensity a x).div (continuous_isoDensity (a + b))
            fun y ↦ (isoDensity_pos hab y).ne').sub continuous_const
            |>.pow 2).measurable.ennreal_ofReal
        rw [hG_wd]; exact lintegral_withDensity_eq_lintegral_mul volume
          (continuous_isoDensity (a + b)).measurable.ennreal_ofReal hmeas_q
    _ = ∫⁻ y, ENNReal.ofReal ((qhat y - g y) ^ 2 / g y) ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (isoDensity_pos hab y).le]
        congr 1; dsimp only [g]; field_simp [(isoDensity_pos hab y).ne']

private lemma integrable_empiricalDensity_sq_div {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (x : Fin J → Euc d) :
    Integrable (fun y ↦ empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y) volume := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ; have hab : 0 < a + b := by linarith
  have hdom : Integrable (fun y ↦ (J : ℝ)⁻¹ *
      ∑ j : Fin J, isoDensity d a (y - x j) ^ 2 / isoDensity d (a + b) y) volume :=
    (integrable_finset_sum' Finset.univ fun j _ ↦
      (integrable_and_integral_isoDensity_sq_div ha hb (x j)).1).const_mul _
  refine hdom.mono' (((continuous_empiricalDensity a x).pow 2).div (continuous_isoDensity (a + b))
    fun y ↦ (isoDensity_pos hab y).ne').aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (isoDensity_pos hab y).le)]
  have hcs : (∑ j : Fin J, isoDensity d a (y - x j)) ^ 2 ≤
      (J : ℝ) * ∑ j : Fin J, isoDensity d a (y - x j) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin J ↦ isoDensity d a (y - x j))
  dsimp only [empiricalDensity]; rw [mul_pow, div_eq_mul_inv, mul_assoc]; simp_rw [div_eq_mul_inv]
  calc (J : ℝ)⁻¹ ^ 2 * ((∑ j : Fin J, isoDensity d a (y - x j)) ^ 2 *
        (isoDensity d (a + b) y)⁻¹)
      ≤ (J : ℝ)⁻¹ ^ 2 * (((J : ℝ) * ∑ j : Fin J, isoDensity d a (y - x j) ^ 2) *
          (isoDensity d (a + b) y)⁻¹) := by
        gcongr; exact inv_nonneg.mpr (isoDensity_pos hab y).le
    _ = (J : ℝ)⁻¹ * ∑ j : Fin J, isoDensity d a (y - x j) ^ 2 * (isoDensity d (a + b) y)⁻¹ := by
        rw [← Finset.sum_mul]; field_simp [hJ_pos.ne']

private lemma integral_empiricalDensity_eq_one {d J : ℕ} (hJ : 1 ≤ J) {a : ℝ} (ha : 0 < a)
    (x : Fin J → Euc d) : ∫ y, empiricalDensity d J a x y ∂volume = 1 := by
  dsimp only [empiricalDensity]
  rw [integral_const_mul, integral_finset_sum' Finset.univ fun j _ ↦
    (integrable_isoDensity ha).comp_sub_right (x j)]
  simp_rw [integral_sub_right_eq_self _ (x _), integral_isoDensity_eq_one ha]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_pos.mpr hJ).ne'

private lemma chiSqDiv_empiricalCloud_conv_toReal_eq {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (x : Fin J → Euc d) :
    InformationTheory.chiSqDiv ((empiricalCloud x).conv (isoGauss d a)) (isoGauss d (a + b)) ≠ ∞ ∧
      (InformationTheory.chiSqDiv
        ((empiricalCloud x).conv (isoGauss d a)) (isoGauss d (a + b))).toReal =
        (∫ y, empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y ∂volume) - 1 := by
  have hab : 0 < a + b := by linarith
  let qhat := empiricalDensity d J a x; let g := isoDensity d (a + b)
  have hint_qhat : Integrable qhat volume :=
    (integrable_finset_sum' Finset.univ fun j _ ↦
      (integrable_isoDensity ha).comp_sub_right (x j)).const_mul _
  have hsub_eq : (fun y ↦ (qhat y - g y) ^ 2 / g y) =
      fun y ↦ (qhat y ^ 2 / g y - 2 * qhat y) + g y := by
    ext y; dsimp only [g]; field_simp [(isoDensity_pos hab y).ne']; ring
  have hint_sq : Integrable (fun y ↦ qhat y ^ 2 / g y) volume :=
    integrable_empiricalDensity_sq_div hJ ha hb x
  have hint_g : Integrable g volume := integrable_isoDensity hab
  have hint_2q : Integrable (fun y ↦ 2 * qhat y) volume := hint_qhat.const_mul 2
  have hint_12 : Integrable (fun y ↦ qhat y ^ 2 / g y - 2 * qhat y) volume := hint_sq.sub hint_2q
  have hint_sub : Integrable (fun y ↦ (qhat y - g y) ^ 2 / g y) volume := by
    rw [hsub_eq]; exact hint_12.add hint_g
  have hchi_eq := chiSqDiv_empiricalCloud_conv_eq_lintegral hJ ha hb x
  have hl := ofReal_integral_eq_lintegral_ofReal hint_sub
    (.of_forall fun y ↦ div_nonneg (sq_nonneg _) (isoDensity_pos hab y).le)
  refine ⟨by rw [hchi_eq, ← hl]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hchi_eq, ← hl, ENNReal.toReal_ofReal (integral_nonneg fun y ↦
    div_nonneg (sq_nonneg _) (isoDensity_pos hab y).le), hsub_eq,
    integral_add hint_12 hint_g, integral_sub hint_sq hint_2q, integral_const_mul,
    integral_empiricalDensity_eq_one hJ ha x, integral_isoDensity_eq_one hab]
  change (∫ y, qhat y ^ 2 / g y ∂volume) - 2 * 1 + 1 = (∫ y, qhat y ^ 2 / g y ∂volume) - 1; ring

/-- For `1 ≤ J`, `0 < a`, and `0 ≤ b`, the `χ²`-divergence between
`(empiricalCloud x).conv N(0, a I_d)` and `N(0, (a + b) I_d)` is finite for every `x`. -/
theorem chiSqDiv_empiricalCloud_conv_ne_top {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    InformationTheory.chiSqDiv
      ((empiricalCloud x).conv (multivariateGaussian 0 (a • (1 : Matrix (Fin d) (Fin d) ℝ))))
      (multivariateGaussian 0 ((a + b) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≠ ∞ :=
  (chiSqDiv_empiricalCloud_conv_toReal_eq hJ ha hb x).1

private lemma measurable_isoDensity_pair {d J : ℕ} (a b : ℝ) (hab : 0 < a + b) (j₁ j₂ : Fin J) :
    Measurable fun p : (Fin J → Euc d) × Euc d ↦
      ENNReal.ofReal (isoDensity d a (p.2 - p.1 j₁) * isoDensity d a (p.2 - p.1 j₂) /
        isoDensity d (a + b) p.2) :=
  (((((continuous_isoDensity a).comp
    (continuous_snd.sub ((continuous_apply j₁).comp continuous_fst))).mul
    ((continuous_isoDensity a).comp
      (continuous_snd.sub ((continuous_apply j₂).comp continuous_fst)))).div
    ((continuous_isoDensity (a + b)).comp continuous_snd)
    fun p ↦ (isoDensity_pos hab p.2).ne')).measurable.ennreal_ofReal

private lemma lintegral_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ a, ∑ i : ι, f i a ∂μ) = ∑ i : ι, ∫⁻ a, f i a ∂μ :=
  lintegral_finsetSum Finset.univ fun i _ ↦ hf i

private lemma lintegral_isoDensity_pair_off {d J : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {j₁ j₂ : Fin J} (hne : j₁ ≠ j₂) :
    (∫⁻ y : Euc d, ∫⁻ x : Fin J → Euc d,
        ENNReal.ofReal (isoDensity d a (y - x j₁) * isoDensity d a (y - x j₂) /
          isoDensity d (a + b) y) ∂(Measure.pi fun _ : Fin J ↦ isoGauss d b) ∂volume) = 1 := by
  have hab : 0 < a + b := by linarith
  let μπ : Measure (Fin J → Euc d) := Measure.pi fun _ : Fin J ↦ isoGauss d b
  have hinner_y (y : Euc d) :
      (∫⁻ x, ENNReal.ofReal (isoDensity d a (y - x j₁) * isoDensity d a (y - x j₂) /
          isoDensity d (a + b) y) ∂μπ) =
        ENNReal.ofReal (isoDensity d (a + b) y) := by
    have heq_f : (fun x : Fin J → Euc d ↦ ENNReal.ofReal (isoDensity d a (y - x j₁) *
        isoDensity d a (y - x j₂) / isoDensity d (a + b) y)) = fun x ↦
        ENNReal.ofReal (isoDensity d (a + b) y)⁻¹ * (ENNReal.ofReal (isoDensity d a (y - x j₁)) *
          ENNReal.ofReal (isoDensity d a (y - x j₂))) := by
      ext x; rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (isoDensity_pos hab y).le),
        ENNReal.ofReal_mul (isoDensity_pos ha _).le]
    rw [heq_f, lintegral_const_mul' (ENNReal.ofReal (isoDensity d (a + b) y)⁻¹) _
      ENNReal.ofReal_ne_top]
    have hmeas_y : Measurable fun z : Euc d ↦ ENNReal.ofReal (isoDensity d a (y - z)) :=
      ((continuous_isoDensity a).comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
    have hcomp_eq := (TauCeti.measurePreserving_eval_pair
      (fun _ : Fin J ↦ isoGauss d b) hne).lintegral_comp
      (f := fun p : Euc d × Euc d ↦
        ENNReal.ofReal (isoDensity d a (y - p.1)) * ENNReal.ofReal (isoDensity d a (y - p.2)))
      ((hmeas_y.comp measurable_fst).mul (hmeas_y.comp measurable_snd))
    have hint_conv : (∫⁻ z, ENNReal.ofReal (isoDensity d a (y - z)) ∂(isoGauss d b)) =
        ENNReal.ofReal (isoDensity d (a + b) y) := by
      have hint_z : Integrable (fun z ↦ isoDensity d a (y - z)) (isoGauss d b) := by
        refine Integrable.of_bound ((continuous_isoDensity a).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
          ((a⁻¹ / (2 * Real.pi)) ^ ((d : ℝ) / 2)) (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (isoDensity_pos ha _).le]; dsimp only [isoDensity]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr ha, sq_nonneg ‖y - z‖]))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z
        (.of_forall fun z ↦ (isoDensity_pos ha _).le), integral_isoDensity_conv ha hb.le y]
    rw [hcomp_eq, lintegral_prod_mul hmeas_y.aemeasurable hmeas_y.aemeasurable, hint_conv,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (isoDensity_pos hab y).le),
      inv_mul_cancel₀ (isoDensity_pos hab y).ne', ENNReal.ofReal_one, one_mul]
  dsimp only [μπ] at hinner_y; simp_rw [hinner_y]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_isoDensity hab)
    (.of_forall fun y ↦ (isoDensity_pos hab y).le),
    integral_isoDensity_eq_one hab, ENNReal.ofReal_one]

private lemma lintegral_isoDensity_pair_diag {d J : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (j : Fin J) :
    (∫⁻ y : Euc d, ∫⁻ x : Fin J → Euc d,
        ENNReal.ofReal (isoDensity d a (y - x j) * isoDensity d a (y - x j) /
          isoDensity d (a + b) y) ∂(Measure.pi fun _ : Fin J ↦ isoGauss d b) ∂volume) =
      ENNReal.ofReal ((1 + b / a) ^ d) := by
  have hab : 0 < a + b := by linarith
  have hab2 : 0 < a + 2 * b := by linarith
  let μπ : Measure (Fin J → Euc d) := Measure.pi fun _ : Fin J ↦ isoGauss d b
  have : IsProbabilityMeasure μπ := inferInstance
  let F_diag (y : Euc d) (x : Fin J → Euc d) :=
    ENNReal.ofReal (isoDensity d a (y - x j) * isoDensity d a (y - x j) / isoDensity d (a + b) y)
  have hswap_meas : Measurable (Function.uncurry F_diag) :=
    (((((continuous_isoDensity a).comp
      (continuous_fst.sub ((continuous_apply j).comp continuous_snd))).mul
      ((continuous_isoDensity a).comp
        (continuous_fst.sub ((continuous_apply j).comp continuous_snd)))).div
      ((continuous_isoDensity (a + b)).comp continuous_fst)
      fun p ↦ (isoDensity_pos hab p.1).ne')).measurable.ennreal_ofReal
  change (∫⁻ y, ∫⁻ x, F_diag y x ∂μπ ∂volume) = _
  rw [lintegral_lintegral_swap hswap_meas.aemeasurable]; dsimp only [F_diag]
  have hmeas_zy : Measurable fun p : Euc d × Euc d ↦
      ENNReal.ofReal (isoDensity d a (p.1 - p.2) ^ 2 / isoDensity d (a + b) p.1) :=
    ((((continuous_isoDensity a).comp (continuous_fst.sub continuous_snd)).pow 2).div
      ((continuous_isoDensity (a + b)).comp continuous_fst)
      fun p ↦ (isoDensity_pos hab p.1).ne').measurable.ennreal_ofReal
  have hcomp_eq : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (isoDensity d a (y - x j) *
        isoDensity d a (y - x j) / isoDensity d (a + b) y) ∂volume ∂μπ) =
      ∫⁻ z, ∫⁻ y, ENNReal.ofReal (isoDensity d a (y - z) ^ 2 / isoDensity d (a + b) y)
        ∂volume ∂(isoGauss d b) := by
    simp_rw [← sq]
    exact (measurePreserving_eval (fun _ : Fin J ↦ isoGauss d b) j).lintegral_comp
      (f := fun z ↦ ∫⁻ y, ENNReal.ofReal (isoDensity d a (y - z) ^ 2 /
        isoDensity d (a + b) y) ∂volume) hmeas_zy.lintegral_prod_left'
  have hinner_z (z : Euc d) :
      (∫⁻ y, ENNReal.ofReal (isoDensity d a (y - z) ^ 2 / isoDensity d (a + b) y) ∂volume) =
      ENNReal.ofReal (((a + b) ^ 2 / (a * (a + 2 * b))) ^ ((d : ℝ) / 2) *
        Real.exp (‖z‖ ^ 2 / (a + 2 * b))) := by
    have hint_z := integrable_and_integral_isoDensity_sq_div ha hb.le z
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z.1
      (.of_forall fun y ↦ div_nonneg (sq_nonneg _) (isoDensity_pos hab y).le), hint_z.2]
  rw [hcomp_eq]; simp_rw [hinner_z]
  let C : ℝ := ((a + b) ^ 2 / (a * (a + 2 * b))) ^ ((d : ℝ) / 2)
  let K : ℝ := C * (b⁻¹ / (2 * Real.pi)) ^ ((d : ℝ) / 2)
  let β : ℝ := a / (2 * b * (a + 2 * b)); have hβ : 0 < β := by positivity
  have hmeas_int : Measurable fun z : Euc d ↦
      ENNReal.ofReal (C * Real.exp (‖z‖ ^ 2 / (a + 2 * b))) :=
    (Continuous.mul continuous_const (Real.continuous_exp.comp
      ((continuous_norm.pow 2).div_const (a + 2 * b)))).measurable.ennreal_ofReal
  change (∫⁻ z, ENNReal.ofReal (C * Real.exp (‖z‖ ^ 2 / (a + 2 * b))) ∂(isoGauss d b)) = _
  rw [isoGauss_eq_withDensity hb, lintegral_withDensity_eq_lintegral_mul volume
    (continuous_isoDensity b).measurable.ennreal_ofReal hmeas_int]
  simp only [Pi.mul_apply]
  have hmul_eq : (fun z : Euc d ↦ ENNReal.ofReal (isoDensity d b z) *
      ENNReal.ofReal (C * Real.exp (‖z‖ ^ 2 / (a + 2 * b)))) =
      fun z ↦ ENNReal.ofReal (K * Real.exp (-β * ‖z‖ ^ 2)) := by
    ext z; rw [← ENNReal.ofReal_mul (isoDensity_pos hb z).le]; congr 1
    have hexp_eq : -(b⁻¹ / 2) * ‖z‖ ^ 2 + ‖z‖ ^ 2 / (a + 2 * b) = -β * ‖z‖ ^ 2 := by
      dsimp only [β]; field_simp [hb.ne', hab2.ne']; ring
    dsimp only [isoDensity, K]
    rw [mul_assoc, mul_comm (Real.exp (-(b⁻¹ / 2) * ‖z‖ ^ 2)) _, mul_assoc,
      ← Real.exp_add, add_comm (‖z‖ ^ 2 / (a + 2 * b)), hexp_eq]; ring
  rw [hmul_eq, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_rexp_neg_mul_sq_norm_local hβ).const_mul K) (.of_forall fun _ ↦ by positivity),
    integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hβ,
    finrank_euclideanSpace_fin]
  have hK_eq : K * (Real.pi / β) ^ ((d : ℝ) / 2) = (1 + b / a) ^ d := by
    dsimp only [K, C, β]
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      show ((a + b) ^ 2 / (a * (a + 2 * b))) *
        ((b⁻¹ / (2 * Real.pi)) * (Real.pi / (a / (2 * b * (a + 2 * b))))) = (1 + b / a) ^ 2
        by field_simp [ha.ne', hb.ne', hab2.ne', Real.pi_ne_zero],
      ← Real.rpow_natCast (1 + b / a) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
  rw [hK_eq]

private lemma lintegral_empiricalDensity_sq_div {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x : Fin J → Euc d,
      ∫⁻ y, ENNReal.ofReal (empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y) ∂volume
      ∂(Measure.pi fun _ : Fin J ↦ isoGauss d b) =
      ENNReal.ofReal (((1 + b / a) ^ d + ((J : ℝ) - 1)) / (J : ℝ)) := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ; have hab : 0 < a + b := by linarith
  let μπ : Measure (Fin J → Euc d) := Measure.pi fun _ : Fin J ↦ isoGauss d b
  have : IsProbabilityMeasure μπ := inferInstance
  let P2 (j₁ j₂ : Fin J) (y : Euc d) (x : Fin J → Euc d) : ℝ≥0∞ :=
    ENNReal.ofReal (isoDensity d a (y - x j₁) * isoDensity d a (y - x j₂) /
      isoDensity d (a + b) y)
  have hF_meas : Measurable fun p : (Fin J → Euc d) × Euc d ↦
      ENNReal.ofReal (empiricalDensity d J a p.1 p.2 ^ 2 / isoDensity d (a + b) p.2) :=
    (((continuous_empiricalDensity_uncurry (d := d) (J := J) a).pow 2).div
      ((continuous_isoDensity (a + b)).comp continuous_snd)
      fun p ↦ (isoDensity_pos hab p.2).ne').measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  change (∫⁻ y, ∫⁻ x, ENNReal.ofReal (empiricalDensity d J a x y ^ 2 /
    isoDensity d (a + b) y) ∂μπ ∂volume) = _
  have hterm (y : Euc d) (x : Fin J → Euc d) :
      ENNReal.ofReal (empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y) =
        ENNReal.ofReal ((J : ℝ)⁻¹ ^ 2) * ∑ j₁ : Fin J, ∑ j₂ : Fin J, P2 j₁ j₂ y x := by
    have hsum_eq : empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y = (J : ℝ)⁻¹ ^ 2 *
        ∑ j₁ : Fin J, ∑ j₂ : Fin J,
          isoDensity d a (y - x j₁) * isoDensity d a (y - x j₂) / isoDensity d (a + b) y := by
      dsimp only [empiricalDensity]
      rw [mul_pow, mul_div_assoc, sq (∑ j : Fin J, isoDensity d a (y - x j)),
        Finset.sum_mul, Finset.sum_div]; congr 2 with j₁; rw [Finset.mul_sum, Finset.sum_div]
    rw [hsum_eq, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦
      Finset.sum_nonneg fun j₂ _ ↦ div_nonneg (mul_nonneg
        (isoDensity_pos ha _).le (isoDensity_pos ha _).le) (isoDensity_pos hab y).le]
    congr 2 with j₁
    exact ENNReal.ofReal_sum_of_nonneg fun j₂ _ ↦ div_nonneg (mul_nonneg
      (isoDensity_pos ha _).le (isoDensity_pos ha _).le) (isoDensity_pos hab y).le
  simp_rw [hterm]
  have hmeas_pair := measurable_isoDensity_pair (d := d) (J := J) a b hab
  have hswap_in (y : Euc d) :
      (∫⁻ x, ENNReal.ofReal ((J : ℝ)⁻¹ ^ 2) * ∑ j₁ : Fin J, ∑ j₂ : Fin J, P2 j₁ j₂ y x ∂μπ) =
      ENNReal.ofReal ((J : ℝ)⁻¹ ^ 2) * ∑ j₁ : Fin J, ∑ j₂ : Fin J, ∫⁻ x, P2 j₁ j₂ y x ∂μπ := by
    rw [lintegral_const_mul' (ENNReal.ofReal ((J : ℝ)⁻¹ ^ 2)) _ ENNReal.ofReal_ne_top]
    have hm2 (j₁ j₂ : Fin J) : Measurable (fun x ↦ P2 j₁ j₂ y x) :=
      ((((continuous_isoDensity a).comp (continuous_const.sub (continuous_apply j₁))).mul
        ((continuous_isoDensity a).comp (continuous_const.sub (continuous_apply j₂)))).div_const
        (isoDensity d (a + b) y)).measurable.ennreal_ofReal
    congr 1; rw [lintegral_sum_univ _ fun j₁ ↦ Finset.measurable_sum Finset.univ
      fun j₂ _ ↦ hm2 j₁ j₂]; congr 1 with j₁; exact lintegral_sum_univ _ (hm2 j₁)
  simp_rw [hswap_in]
  rw [lintegral_const_mul' (ENNReal.ofReal ((J : ℝ)⁻¹ ^ 2)) _ ENNReal.ofReal_ne_top,
    lintegral_sum_univ _ fun j₁ ↦ Finset.measurable_sum Finset.univ fun j₂ _ ↦
      (hmeas_pair j₁ j₂).lintegral_prod_left']
  have hrow (j₁ : Fin J) : (∫⁻ y, ∑ j₂ : Fin J, ∫⁻ x, P2 j₁ j₂ y x ∂μπ ∂volume) =
      ENNReal.ofReal ((1 + b / a) ^ d + ((J : ℝ) - 1)) := by
    rw [lintegral_sum_univ _ fun j₂ ↦ (hmeas_pair j₁ j₂).lintegral_prod_left',
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
    have h1 := lintegral_isoDensity_pair_diag (d := d) (J := J) ha hb j₁
    have h2 : (∑ j₂ ∈ Finset.univ.erase j₁, ∫⁻ y, ∫⁻ x, P2 j₁ j₂ y x ∂μπ ∂volume) =
        ((J - 1 : ℕ) : ℝ≥0∞) := by
      rw [Finset.sum_congr rfl fun j₂ hj₂ ↦
        lintegral_isoDensity_pair_off (d := d) (J := J) ha hb (Finset.ne_of_mem_erase hj₂).symm]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j₁)]
    rw [h1, h2, ← ENNReal.ofReal_natCast (J - 1),
      ← ENNReal.ofReal_add (by positivity) (by positivity), Nat.cast_sub hJ, Nat.cast_one]
  rw [Finset.sum_congr rfl fun j₁ _ ↦ hrow j₁, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast J,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg J), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; field_simp [hJ_pos.ne']

private lemma stronglyMeasurable_integral_empiricalDensity_sq_div {d J : ℕ} {a b : ℝ}
    (hb : 0 < a + b) :
    StronglyMeasurable (fun x : Fin J → Euc d ↦
      ∫ y, empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y ∂volume) :=
  StronglyMeasurable.integral_prod_right
    (((continuous_empiricalDensity_uncurry (d := d) (J := J) a).pow 2).div
      ((continuous_isoDensity (a + b)).comp continuous_snd)
      fun p ↦ (isoDensity_pos hb p.2).ne').stronglyMeasurable

private lemma chiSqDiv_empiricalCloud_conv_integrable_and_eq {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    let μ_cloud : Measure (Fin J → Euc d) :=
      Measure.pi fun _ : Fin J ↦ multivariateGaussian 0 (b • (1 : Matrix (Fin d) (Fin d) ℝ))
    Integrable (fun x ↦ (InformationTheory.chiSqDiv
      ((empiricalCloud x).conv (multivariateGaussian 0 (a • (1 : Matrix (Fin d) (Fin d) ℝ))))
      (multivariateGaussian 0 ((a + b) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal) μ_cloud ∧
    ∫ x, (InformationTheory.chiSqDiv
      ((empiricalCloud x).conv (multivariateGaussian 0 (a • (1 : Matrix (Fin d) (Fin d) ℝ))))
      (multivariateGaussian 0 ((a + b) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal ∂μ_cloud =
      ((1 + b / a) ^ d - 1) / (J : ℝ) := by
  intro μ_cloud; have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hae : ∀ᵐ x : Fin J → Euc d ∂μ_cloud, x = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ by
        by_contra hmem; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hmem
        exact hx (funext hmem) :
        {x : Fin J → Euc d | ¬ x = 0} ⊆ ⋃ j : Fin J, {x : Fin J → Euc d | x j ≠ 0})
        (measure_iUnion_null fun j ↦ ?_)
      have hmp := measurePreserving_eval (fun _ : Fin J ↦ isoGauss d 0) j
      change (Measure.pi fun _ : Fin J ↦ isoGauss d 0)
        (Function.eval j ⁻¹' ({0}ᶜ : Set (Euc d))) = 0
      rw [hmp.measure_preimage (measurableSet_singleton (0 : Euc d)).compl.nullMeasurableSet,
        isoGauss, zero_smul, TauCeti.Probability.multivariateGaussian_zero_right,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : Euc d)).compl]; simp
    have hzero_eq : ∀ᵐ x : Fin J → Euc d ∂μ_cloud,
        (InformationTheory.chiSqDiv
          ((empiricalCloud x).conv (multivariateGaussian 0 (a • (1 : Matrix (Fin d) (Fin d) ℝ))))
          (multivariateGaussian 0 ((a + 0) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal = 0 := by
      filter_upwards [hae] with x hx; subst hx
      have hemp0 : empiricalCloud (0 : Fin J → Euc d) = Measure.dirac 0 := by
        rw [empiricalCloud_eq_ennreal_smul]
        simp only [Pi.zero_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞ J (Measure.dirac 0), smul_smul,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top J),
          one_smul]
      rw [add_zero, hemp0, Measure.dirac_zero_conv, chiSqDiv_self, ENNReal.toReal_zero]
    exact ⟨(integrable_zero _ _ _).congr (hzero_eq.mono fun _ hx ↦ hx.symm),
      by rw [integral_congr_ae hzero_eq, integral_zero]; norm_num⟩
  · have hab : 0 < a + b := by linarith
    have : IsProbabilityMeasure μ_cloud := by dsimp only [μ_cloud]; infer_instance
    let I (x : Fin J → Euc d) :=
      ∫ y, empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y ∂volume
    have hint_pos (x : Fin J → Euc d) : 0 ≤ I x :=
      integral_nonneg fun y ↦ div_nonneg (sq_nonneg _) (isoDensity_pos hab y).le
    have houter_eq (x : Fin J → Euc d) : ENNReal.ofReal (I x) =
        ∫⁻ y, ENNReal.ofReal (empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y) ∂volume :=
      ofReal_integral_eq_lintegral_ofReal (integrable_empiricalDensity_sq_div hJ ha hb_pos.le x)
        (.of_forall fun y ↦ div_nonneg (sq_nonneg _) (isoDensity_pos hab y).le)
    have hint_outer : Integrable I μ_cloud := by
      have hsm : AEStronglyMeasurable I μ_cloud :=
        (stronglyMeasurable_integral_empiricalDensity_sq_div
          (d := d) (J := J) hab).aestronglyMeasurable (μ := μ_cloud)
      refine (lintegral_ofReal_ne_top_iff_integrable hsm (.of_forall hint_pos)).mp ?_
      simp_rw [houter_eq]
      change (∫⁻ x, ∫⁻ y, ENNReal.ofReal (empiricalDensity d J a x y ^ 2 /
          isoDensity d (a + b) y) ∂volume ∂(Measure.pi fun _ : Fin J ↦ isoGauss d b)) ≠ ∞
      rw [lintegral_empiricalDensity_sq_div hJ ha hb_pos]; exact ENNReal.ofReal_ne_top
    have houter_integral : ∫ x, I x ∂μ_cloud = ((1 + b / a) ^ d + ((J : ℝ) - 1)) / (J : ℝ) := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hint_outer (.of_forall hint_pos)
      simp_rw [houter_eq] at h1
      change ENNReal.ofReal (∫ x, I x ∂μ_cloud) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal
          (empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y) ∂volume
          ∂(Measure.pi fun _ : Fin J ↦ isoGauss d b) at h1
      rw [lintegral_empiricalDensity_sq_div hJ ha hb_pos] at h1
      have hJ_sub : (0 : ℝ) ≤ (J : ℝ) - 1 := by linarith [(by exact_mod_cast hJ : (1 : ℝ) ≤ J)]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hint_pos)
        (div_nonneg (add_nonneg (by positivity) hJ_sub) hJ_pos.le)).mp h1
    have hchi_toReal (x : Fin J → Euc d) :
        (InformationTheory.chiSqDiv ((empiricalCloud x).conv (isoGauss d a))
          (isoGauss d (a + b))).toReal = I x - 1 :=
      (chiSqDiv_empiricalCloud_conv_toReal_eq hJ ha hb_pos.le x).2
    change Integrable (fun x ↦ (InformationTheory.chiSqDiv
        ((empiricalCloud x).conv (isoGauss d a)) (isoGauss d (a + b))).toReal) μ_cloud ∧
      ∫ x, (InformationTheory.chiSqDiv ((empiricalCloud x).conv (isoGauss d a))
        (isoGauss d (a + b))).toReal ∂μ_cloud = ((1 + b / a) ^ d - 1) / (J : ℝ)
    simp_rw [hchi_toReal]
    exact ⟨hint_outer.sub (integrable_const 1), by
      rw [integral_sub hint_outer (integrable_const 1), integral_const, probReal_univ, one_smul,
        houter_integral]; field_simp [hJ_pos.ne']; ring⟩

/-- Integrability of `(chiSqDiv ...).toReal` under the i.i.d. cloud law `N(0, b I_d)^{\otimes J}`.
-/
theorem integrable_chiSqDiv_empiricalCloud_conv {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    Integrable (fun x : Fin J → EuclideanSpace ℝ (Fin d) ↦
      (InformationTheory.chiSqDiv
        ((empiricalCloud x).conv (multivariateGaussian 0 (a • (1 : Matrix (Fin d) (Fin d) ℝ))))
        (multivariateGaussian 0 ((a + b) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal)
      (Measure.pi fun _ : Fin J ↦
        multivariateGaussian 0 (b • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
  (chiSqDiv_empiricalCloud_conv_integrable_and_eq hJ ha hb).1

/-- **Single-layer `χ²` approximation**: for `1 ≤ J`,
`0 < a`, and `0 ≤ b`, under i.i.d. `X_1, ..., X_J ~ N(0, b I_d)`, the expected Pearson `χ²`
divergence between `((1/J) ∑ δ_{X_j}) * N(0, a I_d)` and `N(0, (a + b) I_d)` equals
`((1 + b / a)^d - 1) / J`. -/
theorem chiSqDiv_empiricalCloud_conv_eq {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ x : Fin J → EuclideanSpace ℝ (Fin d),
      (InformationTheory.chiSqDiv
        ((empiricalCloud x).conv (multivariateGaussian 0 (a • (1 : Matrix (Fin d) (Fin d) ℝ))))
        (multivariateGaussian 0 ((a + b) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal
      ∂(Measure.pi fun _ : Fin J ↦
        multivariateGaussian 0 (b • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ((1 + b / a) ^ d - 1) / (J : ℝ) :=
  (chiSqDiv_empiricalCloud_conv_integrable_and_eq hJ ha hb).2

/-- Upper bound for `lem:ld-single-layer-chi2`: expected `χ²`-divergence is at most
`Real.exp (b * d / a) / J`. -/
theorem chiSqDiv_empiricalCloud_conv_le {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ x : Fin J → EuclideanSpace ℝ (Fin d),
      (InformationTheory.chiSqDiv
        ((empiricalCloud x).conv (multivariateGaussian 0 (a • (1 : Matrix (Fin d) (Fin d) ℝ))))
        (multivariateGaussian 0 ((a + b) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal
      ∂(Measure.pi fun _ : Fin J ↦
        multivariateGaussian 0 (b • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      Real.exp ((b * (d : ℝ)) / a) / (J : ℝ) := by
  rw [chiSqDiv_empiricalCloud_conv_eq hJ ha hb]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg J)
  have hpow : (1 + b / a) ^ d ≤ Real.exp (b / a) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b / a)]) d
  rw [← Real.exp_nat_mul, show (d : ℝ) * (b / a) = b * (d : ℝ) / a by ring] at hpow
  linarith

end SingleLayerChi2

/-! ### 3. Indistinguishable pair and low-dim lower bound (`lem:ld-indistinguishable-pair`) -/

section IndistinguishablePair

private noncomputable def finAvg {E : Type*} [MeasurableSpace E] {M : ℕ}
    (μ : Fin M → Measure E) : Measure E :=
  ((M : ℝ≥0)⁻¹ : ℝ≥0) • ∑ m : Fin M, μ m

private lemma isProbabilityMeasure_finAvg {E : Type*} [MeasurableSpace E] {M : ℕ} (hM : 1 ≤ M)
    (μ : Fin M → Measure E) [∀ m, IsProbabilityMeasure (μ m)] :
    IsProbabilityMeasure (finAvg μ) := by
  constructor
  rw [finAvg, ← Measure.coe_nnreal_smul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)),
    smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top M)

private lemma finAvg_real {E : Type*} [MeasurableSpace E] {M : ℕ} (hM : 1 ≤ M)
    (μ : Fin M → Measure E) [∀ m, IsProbabilityMeasure (μ m)] (B : Set E) :
    (finAvg μ).real B = (M : ℝ)⁻¹ * ∑ m : Fin M, (μ m).real B := by
  rw [measureReal_def, finAvg, ← Measure.coe_nnreal_smul,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)), ENNReal.coe_natCast, smul_apply,
    smul_eq_mul, finset_sum_measure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun m _ ↦ measure_ne_top (μ m) B]
  rfl

private lemma finAvg_conv {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
    {M : ℕ} (hM : 1 ≤ M) (μ : Fin M → Measure G) [∀ m, SFinite (μ m)]
    (ν : Measure G) [SFinite ν] : (finAvg μ).conv ν = finAvg (fun m ↦ (μ m).conv ν) := by
  rw [finAvg, finAvg, ← Measure.coe_nnreal_smul,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)), Measure.conv_smul_left,
    conv_finset_sum_left, ← Measure.coe_nnreal_smul,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega))]

private lemma probTvDist_finAvg_le {E : Type*} [MeasurableSpace E] {M : ℕ} (hM : 1 ≤ M)
    (Q G : Fin M → Measure E) [∀ m, IsProbabilityMeasure (Q m)]
    [∀ m, IsProbabilityMeasure (G m)] :
    ProbabilityTheory.probTvDist (finAvg Q) (finAvg G) ≤
      (M : ℝ)⁻¹ * ∑ m : Fin M, ProbabilityTheory.probTvDist (Q m) (G m) := by
  have _ := isProbabilityMeasure_finAvg hM Q
  have _ := isProbabilityMeasure_finAvg hM G
  rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB, finAvg_real hM Q B, finAvg_real hM G B, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹), ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦
        ProbabilityTheory.abs_measureReal_sub_le_probTvDist (Q m) (G m) hB)) (by positivity)
  · simp [hB, mul_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹)
      (Finset.sum_nonneg fun m _ ↦ ProbabilityTheory.probTvDist_nonneg (Q m) (G m))]

private lemma probTvDist_ideal_mixture_le {d : ℕ} (a₀ δ : ℝ) :
    ProbabilityTheory.probTvDist
      (finAvg fun m : Fin 10 ↦ isoGauss d (a₀ + (m : ℝ) * δ))
      (finAvg fun m : Fin 10 ↦ isoGauss d (a₀ + ((m : ℝ) + 1) * δ)) ≤ (1 / 10 : ℝ) := by
  have _ := isProbabilityMeasure_finAvg (by norm_num : 1 ≤ 10)
    (fun m : Fin 10 ↦ isoGauss d (a₀ + (m : ℝ) * δ))
  have _ := isProbabilityMeasure_finAvg (by norm_num : 1 ≤ 10)
    (fun m : Fin 10 ↦ isoGauss d (a₀ + ((m : ℝ) + 1) * δ))
  rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB, finAvg_real (by norm_num : 1 ≤ 10) _ B,
      finAvg_real (by norm_num : 1 ≤ 10) _ B, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((10 : ℕ) : ℝ)⁻¹), ← Finset.sum_sub_distrib]
    have htele : (∑ m : Fin 10, ((isoGauss d (a₀ + (m : ℝ) * δ)).real B -
        (isoGauss d (a₀ + ((m : ℝ) + 1) * δ)).real B)) =
        (isoGauss d a₀).real B - (isoGauss d (a₀ + 10 * δ)).real B := by
      let f : ℕ → ℝ := fun m ↦ (isoGauss d (a₀ + (m : ℝ) * δ)).real B
      have hs : (∑ m : Fin 10, (f (m : ℕ) - f ((m : ℕ) + 1))) = f 0 - f 10 := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ f m - f (m + 1)), Finset.sum_range_sub' f 10]
      simpa [f] using hs
    have h0 : 0 ≤ (isoGauss d a₀).real B ∧ (isoGauss d a₀).real B ≤ 1 :=
      ⟨measureReal_nonneg, measureReal_le_one⟩
    have h1 : 0 ≤ (isoGauss d (a₀ + 10 * δ)).real B ∧ (isoGauss d (a₀ + 10 * δ)).real B ≤ 1 :=
      ⟨measureReal_nonneg, measureReal_le_one⟩
    rw [htele]
    have habs : |(isoGauss d a₀).real B - (isoGauss d (a₀ + 10 * δ)).real B| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by norm_num)
  · simp [hB]

private lemma integral_norm_stdGaussian_le_sqrt {d : ℕ} :
    ∫ z : Euc d, ‖z‖ ∂(ProbabilityTheory.stdGaussian _) ≤ Real.sqrt (d : ℝ) := by
  let γ := ProbabilityTheory.stdGaussian (Euc d)
  have hcoord (i : Fin d) :
      (fun z : Euc d ↦ (z i) ^ 2) = fun z ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫ ^ 2 := by
    ext z; rw [real_inner_comm]; simp [EuclideanSpace.inner_single_right]
  have hint_sq : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun z : Euc d ↦ (z i) ^ 2) γ := fun i _ ↦ by
    rw [hcoord i]; exact (TauCeti.Probability.memLp_inner_stdGaussian _ 2 (by simp)).integrable_sq
  have hnorm_sq : (fun z : Euc d ↦ ‖z‖ ^ 2) = fun z ↦ ∑ i : Fin d, (z i) ^ 2 :=
    funext EuclideanSpace.real_norm_sq_eq
  have hvar := variance_nonneg (fun z : Euc d ↦ ‖z‖) γ
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq continuous_norm.aestronglyMeasurable).mpr
    (by rw [hnorm_sq]; exact integrable_finset_sum' _ hint_sq))] at hvar
  have hnorm2 : ∫ z : Euc d, ‖z‖ ^ 2 ∂γ = (d : ℝ) := by
    rw [hnorm_sq, integral_finset_sum' Finset.univ hint_sq]
    have hterm (i : Fin d) : ∫ z : Euc d, (z i) ^ 2 ∂γ = 1 := by
      rw [hcoord i, TauCeti.Probability.integral_sq_inner_stdGaussian,
        PiLp.norm_single, norm_one, one_pow]
    simp [hterm]
  have hsq : (∫ z : Euc d, ‖z‖ ∂γ) ^ 2 ≤ (d : ℝ) :=
    (by simpa only [Pi.pow_apply] using sub_nonneg.mp hvar :
      (∫ z : Euc d, ‖z‖ ∂γ) ^ 2 ≤ ∫ z : Euc d, ‖z‖ ^ 2 ∂γ).trans_eq hnorm2
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

private lemma measureReal_stdGaussian_norm_gt_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.stdGaussian (Euc d)).real {z | Real.sqrt (d : ℝ) + t < ‖z‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  let γ := ProbabilityTheory.stdGaussian (Euc d)
  have hlip : LipschitzWith 1 (norm : Euc d → ℝ) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le x y
  have hsub : {z : Euc d | Real.sqrt (d : ℝ) + t < ‖z‖} ⊆ {z | t ≤ ‖z‖ - ∫ w, ‖w‖ ∂γ} :=
    fun z hz ↦ by
      rw [mem_ofPred_eq] at hz ⊢; linarith [integral_norm_stdGaussian_le_sqrt (d := d)]
  have htail :=
    ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip ht
  simp only [NNReal.coe_one, one_pow, mul_one] at htail
  exact (measureReal_mono hsub).trans htail

private lemma map_scale_stdGaussian {d : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    (ProbabilityTheory.stdGaussian (Euc d)).map (fun z ↦ Real.sqrt b • z) = isoGauss d b := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : Euc d) Matrix.PosSemidef.one 0 (Real.sqrt b)
  rw [ProbabilityTheory.multivariateGaussian_zero_one, Real.sq_sqrt hb] at h
  dsimp only [isoGauss]; simpa only [zero_add, smul_zero] using h

private lemma measurePreserving_scaleLayer {d J : ℕ} {b : ℝ} (hb : 0 ≤ b) (m : Fin 10) :
    MeasurePreserving (fun Z : Fin 10 → Fin J → Euc d ↦ fun j ↦ Real.sqrt b • Z m j)
      (Measure.pi fun _ : Fin 10 ↦ Measure.pi fun _ : Fin J ↦ ProbabilityTheory.stdGaussian _)
      (Measure.pi fun _ : Fin J ↦ isoGauss d b) := by
  let γ := ProbabilityTheory.stdGaussian (Euc d)
  refine (⟨measurable_pi_iff.mpr fun j ↦
    (continuous_const_smul (Real.sqrt b)).measurable.comp (measurable_pi_apply j), by
    rw [Measure.pi_map_pi fun _ ↦ (continuous_const_smul (Real.sqrt b)).measurable.aemeasurable]
    congr 1; funext _; exact map_scale_stdGaussian hb⟩ :
    MeasurePreserving (fun (x : Fin J → Euc d) j ↦ Real.sqrt b • x j)
      (Measure.pi fun _ : Fin J ↦ γ) (Measure.pi fun _ : Fin J ↦ isoGauss d b)).comp
      (measurePreserving_eval (fun _ : Fin 10 ↦ Measure.pi fun _ : Fin J ↦ γ) m)

private lemma measurable_chiSqDiv_empiricalCloud_conv {d J : ℕ} (hJ : 1 ≤ J) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    Measurable fun x : Fin J → Euc d ↦
      (InformationTheory.chiSqDiv ((empiricalCloud x).conv (isoGauss d a))
        (isoGauss d (a + b))).toReal := by
  have hsm := stronglyMeasurable_integral_empiricalDensity_sq_div (d := d) (J := J)
    (by linarith : 0 < a + b)
  rw [show (fun x : Fin J → Euc d ↦ (InformationTheory.chiSqDiv
      ((empiricalCloud x).conv (isoGauss d a)) (isoGauss d (a + b))).toReal) =
      fun x ↦ (∫ y, empiricalDensity d J a x y ^ 2 / isoDensity d (a + b) y ∂volume) - 1
    from funext fun x ↦ (chiSqDiv_empiricalCloud_conv_toReal_eq hJ ha hb x).2]
  exact hsm.measurable.sub measurable_const

private lemma exists_good_cloud_points {d J : ℕ} (hJ : 1 ≤ J) {a₀ a₁ δ k : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hδ : 0 ≤ δ)
    (hJ_exp : Real.exp (k / 4) / (J : ℝ) ≤ 1 / 8000)
    (hbd₀ : ∀ m : Fin 10, ((m : ℝ) * δ) * (d : ℝ) / a₀ ≤ k / 4)
    (hbd₁ : ∀ m : Fin 10, ((m : ℝ) * δ) * (d : ℝ) / a₁ ≤ k / 4) :
    ∃ Z : Fin 10 → Fin J → Euc d,
      (∀ m : Fin 10, (InformationTheory.chiSqDiv
        ((empiricalCloud fun j ↦ Real.sqrt ((m : ℝ) * δ) • Z m j).conv (isoGauss d a₀))
        (isoGauss d (a₀ + (m : ℝ) * δ))).toReal ≤ 1 / 100) ∧
      (∀ m : Fin 10, (InformationTheory.chiSqDiv
        ((empiricalCloud fun j ↦ Real.sqrt ((m : ℝ) * δ) • Z m j).conv (isoGauss d a₁))
        (isoGauss d (a₁ + (m : ℝ) * δ))).toReal ≤ 1 / 100) ∧
      (∀ (m : Fin 10) (j : Fin J),
        ‖Z m j‖ ≤ Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log (80 * (J : ℝ)))) := by
  let γ := ProbabilityTheory.stdGaussian (Euc d)
  let μ_all : Measure (Fin 10 → Fin J → Euc d) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ γ
  have _ : IsProbabilityMeasure μ_all := inferInstance
  let xOf (Z : Fin 10 → Fin J → Euc d) (m : Fin 10) (j : Fin J) := Real.sqrt ((m : ℝ) * δ) • Z m j
  let t : ℝ := Real.sqrt (2 * Real.log (80 * (J : ℝ)))
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hlog_nonneg : 0 ≤ Real.log (80 * (J : ℝ)) :=
    Real.log_nonneg (by linarith [(by exact_mod_cast hJ : (1 : ℝ) ≤ J)])
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hexp_t : Real.exp (-t ^ 2 / 2) = 1 / (80 * (J : ℝ)) := by
    dsimp [t]; rw [Real.sq_sqrt (by positivity),
      show -(2 * Real.log (80 * (J : ℝ))) / 2 = -Real.log (80 * (J : ℝ)) by ring,
      Real.exp_neg, Real.exp_log (by positivity), one_div]
  let badA (a : ℝ) := ⋃ m : Fin 10, {Z : Fin 10 → Fin J → Euc d | (1 / 100 : ℝ) <
    (InformationTheory.chiSqDiv ((empiricalCloud (xOf Z m)).conv (isoGauss d a))
      (isoGauss d (a + (m : ℝ) * δ))).toReal}
  have hbad_bound {a : ℝ} (ha : 0 < a) (hbd : ∀ m : Fin 10, ((m : ℝ) * δ) * (d : ℝ) / a ≤ k / 4) :
      μ_all (badA a) ≤ ENNReal.ofReal (1 / 8) := by
    have hmarkov (m : Fin 10) : μ_all {Z | (1 / 100 : ℝ) < (InformationTheory.chiSqDiv
        ((empiricalCloud (xOf Z m)).conv (isoGauss d a))
        (isoGauss d (a + (m : ℝ) * δ))).toReal} ≤ ENNReal.ofReal (1 / 80) := by
      let b := (m : ℝ) * δ; have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) hδ
      let ν_m : Measure (Fin J → Euc d) := Measure.pi fun _ : Fin J ↦ isoGauss d b
      have _ : IsProbabilityMeasure ν_m := inferInstance
      let f (X : Fin J → Euc d) := (InformationTheory.chiSqDiv
        ((empiricalCloud X).conv (isoGauss d a)) (isoGauss d (a + b))).toReal
      have hpre : μ_all {Z | (1 / 100 : ℝ) < f (xOf Z m)} = ν_m {X | (1 / 100 : ℝ) < f X} :=
        (measurePreserving_scaleLayer (d := d) (J := J) hb m).measure_preimage
          (measurableSet_lt measurable_const
            (measurable_chiSqDiv_empiricalCloud_conv hJ ha hb)).nullMeasurableSet
      have hint : Integrable f ν_m := integrable_chiSqDiv_empiricalCloud_conv (d := d) hJ ha hb
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all ν_m fun _ ↦ ENNReal.toReal_nonneg) hint (1 / 100)
      have hle_int : ∫ X, f X ∂ν_m ≤ Real.exp (k / 4) / (J : ℝ) :=
        (chiSqDiv_empiricalCloud_conv_le (d := d) hJ ha hb).trans
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hbd m)) hJ_pos.le)
      have hsub : ν_m.real {X | (1 / 100 : ℝ) < f X} ≤ ν_m.real {X | (1 / 100 : ℝ) ≤ f X} :=
        measureReal_mono fun _ (hx : (1 / 100 : ℝ) < f _) ↦ hx.le
      rw [hpre, ← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (by linarith [hJ_exp])
    refine ((measure_iUnion_le _).trans (tsum_fintype _).le).trans
      ((Finset.sum_le_sum fun m _ ↦ hmarkov m).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast 10, ← ENNReal.ofReal_mul (by positivity)]; norm_num
  have hnorm (m : Fin 10) (j : Fin J) :
      μ_all {Z | Real.sqrt (d : ℝ) + t < ‖Z m j‖} ≤ ENNReal.ofReal (1 / (80 * (J : ℝ))) := by
    have hmp := (measurePreserving_eval (fun _ : Fin J ↦ γ) j).comp
      (measurePreserving_eval (fun _ : Fin 10 ↦ Measure.pi fun _ : Fin J ↦ γ) m)
    rw [show {Z : Fin 10 → Fin J → Euc d | Real.sqrt (d : ℝ) + t < ‖Z m j‖} =
        (Function.eval j ∘ Function.eval m) ⁻¹' {z : Euc d | Real.sqrt (d : ℝ) + t < ‖z‖}
      from rfl, hmp.measure_preimage
        (measurableSet_lt measurable_const continuous_norm.measurable).nullMeasurableSet,
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      ((measureReal_stdGaussian_norm_gt_le ht_nonneg).trans_eq hexp_t)
  let B₂ := ⋃ m : Fin 10, ⋃ j : Fin J,
    {Z : Fin 10 → Fin J → Euc d | Real.sqrt (d : ℝ) + t < ‖Z m j‖}
  have hB₂ : μ_all B₂ ≤ ENNReal.ofReal (1 / 8) := by
    refine ((measure_iUnion_le _).trans (tsum_fintype _).le).trans
      ((Finset.sum_le_sum fun m _ ↦ (measure_iUnion_le _).trans
        ((tsum_fintype _).le.trans (Finset.sum_le_sum fun j _ ↦ hnorm m j))).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast J, ← ENNReal.ofReal_natCast 10,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg J),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((10 : ℕ) : ℝ))]
    refine ENNReal.ofReal_le_ofReal ?_; field_simp [hJ_pos.ne']; norm_num
  have htot : μ_all (badA a₀ ∪ badA a₁ ∪ B₂) < 1 := by
    have hle := ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (hbad_bound ha₀ hbd₀) (hbad_bound ha₁ hbd₁)) hB₂)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hle
    exact hle.trans_lt
      (by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]; norm_num)
  obtain ⟨Z, hZ⟩ : (badA a₀ ∪ badA a₁ ∪ B₂)ᶜ.Nonempty := by
    rw [nonempty_compl]; intro hu; rw [hu, measure_univ] at htot; exact lt_irrefl 1 htot
  simp only [mem_compl_iff, mem_union, not_or, badA, B₂, mem_iUnion, mem_ofPred_eq,
    not_exists, not_lt] at hZ
  exact ⟨Z, hZ.1.1, hZ.1.2, hZ.2⟩

/-- **Intrinsic-dimensional indistinguishable pair**:
for `20 ≤ k ≤ Ckd * d` and `CR * k ≤ R ^ 2` (`0 ≤ R`), there exist a low-dimensional prior
`P ∈ P_LD(k, R)` and `lam₀, lam₁ ∈ precisionSet lamMin lamMax` separated by at least
`(1 / 41) * min (precisionWidth lamMin lamMax) (lamMin * k / d)` whose observation laws satisfy
`probTvDist (obsLaw P lam₀) (obsLaw P lam₁) ≤ 1 / 5`. -/
theorem ld_indistinguishable_pair :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∃ c c₀ : ℝ, 0 < c ∧ c₀ < 1 ∧
      ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
        ∀ Ckd > 0, ∃ CR > 0, ∀ {d : ℕ} {k R : ℝ},
          1 ≤ d → k₀ ≤ k → k ≤ Ckd * (d : ℝ) → 0 ≤ R → CR * k ≤ R ^ 2 →
          ∃ P : Measure (EuclideanSpace ℝ (Fin d)),
            IsLowDimPrior lamMin lamMax k R P ∧
            ∃ lam₀ ∈ precisionSet lamMin lamMax, ∃ lam₁ ∈ precisionSet lamMin lamMax,
              c * min (precisionWidth lamMin lamMax) (lamMin * k / (d : ℝ)) ≤
                |lam₁ - lam₀| ∧
              ProbabilityTheory.probTvDist (obsLaw P lam₀) (obsLaw P lam₁) ≤ c₀ := by
  refine ⟨20, by norm_num, 1 / 41, 1 / 5, by norm_num, by norm_num,
    fun {lamMin lamMax} hmin hlt Ckd _ ↦ ?_⟩
  have hmax : 0 < lamMax := hmin.trans hlt
  refine ⟨(5 + 2 * Ckd) / (2 * lamMax), by positivity, fun {d k R} hd hk hkd hR hR2 ↦ ?_⟩
  let Δ := precisionWidth lamMin lamMax; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; rw [precisionWidth_apply]; exact sub_pos.mpr hlt
  let a₀ : ℝ := lamMax⁻¹; let τ : ℝ := min (k / (d : ℝ)) (min (Δ / lamMin) 1)
  let δ : ℝ := (1 / 40 : ℝ) * a₀ * τ; let a₁ : ℝ := a₀ + δ; let lam₀ : ℝ := a₀⁻¹
  let lam₁ : ℝ := a₁⁻¹
  have ha₀ : 0 < a₀ := inv_pos.mpr hmax; have ha₁ : 0 < a₁ := by positivity
  have hτ_pos : 0 < τ := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hτ_le1 : τ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hτ_kd : τ ≤ k / (d : ℝ) := min_le_left _ _
  have hδ_pos : 0 < δ := by positivity
  have ha₁_le : a₁ ≤ lamMin⁻¹ := by
    have hτ_Δ : τ ≤ Δ / lamMin := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : a₀ + a₀ * (Δ / lamMin) = lamMin⁻¹ := by
      dsimp [a₀, Δ]; rw [precisionWidth_apply]; field_simp [hmin.ne', hmax.ne']; ring
    dsimp [a₁, δ]; nlinarith
  have hlam₀_mem : lam₀ ∈ precisionSet lamMin lamMax := by
    rw [mem_precisionSet_iff]; simp only [lam₀, a₀, inv_inv]; exact ⟨hlt.le, le_rfl⟩
  have hlam₁_mem : lam₁ ∈ precisionSet lamMin lamMax := by
    rw [mem_precisionSet_iff]
    exact ⟨by simpa only [inv_inv] using inv_anti₀ ha₁ ha₁_le,
      by simpa only [a₀, inv_inv] using inv_anti₀ ha₀ (by linarith : a₀ ≤ a₁)⟩
  have hsep : (1 / 41 : ℝ) * min Δ (lamMin * k / (d : ℝ)) ≤ |lam₁ - lam₀| := by
    have hmin_le : min Δ (lamMin * k / (d : ℝ)) ≤ lamMax * τ := by
      dsimp [τ]; rw [mul_min_of_nonneg _ _ hmax.le, mul_min_of_nonneg _ _ hmax.le]
      refine le_min ((min_le_right _ _).trans
        (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hlt.le (by positivity)))
        (le_min ((min_le_left _ _).trans (by
          calc Δ = lamMin * (Δ / lamMin) := by field_simp [hmin.ne']
            _ ≤ lamMax * (Δ / lamMin) := mul_le_mul_of_nonneg_right hlt.le (by positivity)))
        ((min_le_left _ _).trans (by dsimp [Δ]; rw [precisionWidth_apply]; linarith)))
    have hdiff : lam₀ - lam₁ = ((1 / 40 : ℝ) * lamMax * τ) / (1 + (1 / 40 : ℝ) * τ) := by
      dsimp [lam₀, lam₁, a₁, δ, a₀]; field_simp [hmax.ne', ha₁.ne']; ring
    have hinv : (40 / 41 : ℝ) ≤ (1 + (1 / 40 : ℝ) * τ)⁻¹ := by
      simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 1 + (1 / 40 : ℝ) * τ)
        (by linarith : 1 + (1 / 40 : ℝ) * τ ≤ 41 / 40)
    have hlow : (1 / 41 : ℝ) * (lamMax * τ) ≤ lam₀ - lam₁ := by
      rw [hdiff, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq' (by ring)
    exact (mul_le_mul_of_nonneg_left hmin_le (by norm_num)).trans
      (hlow.trans ((le_abs_self _).trans_eq (abs_sub_comm lam₀ lam₁)))
  let J : ℕ := Nat.floor (Real.exp (k - 1) / 10)
  have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_bound : 160000 * Real.exp (k / 4) ≤ Real.exp (k - 1) := by
    have hexp14 : (160000 : ℝ) ≤ Real.exp 14 :=
      (by norm_num : (160000 : ℝ) ≤ (2.7 : ℝ) ^ 14).trans ((pow_le_pow_left₀ (by norm_num)
        h27.le 14).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
    have hexp_le := Real.exp_le_exp.mpr (by linarith : (14 : ℝ) ≤ k - 1 - k / 4)
    rw [Real.exp_sub] at hexp_le; exact (le_div_iff₀ (Real.exp_pos _)).mp (hexp14.trans hexp_le)
  have h160 : (160000 : ℝ) ≤ Real.exp (k - 1) := by
    have := Real.one_le_exp (by positivity : 0 ≤ k / 4); linarith
  have hJ_pos : 1 ≤ J := Nat.floor_pos.mpr (by linarith)
  have hJ_pos_r : (0 : ℝ) < J := Nat.cast_pos.mpr hJ_pos
  have h10J_le : (10 : ℝ) * (J : ℝ) ≤ Real.exp (k - 1) := by
    have := Nat.floor_le (by positivity : 0 ≤ Real.exp (k - 1) / 10); dsimp [J]; linarith
  have hJ_exp : Real.exp (k / 4) / (J : ℝ) ≤ 1 / 8000 := by
    have hlt_fl := Nat.sub_one_lt_floor (Real.exp (k - 1) / 10)
    have hhalf : Real.exp (k - 1) / 20 ≤ (J : ℝ) := by dsimp [J]; linarith
    exact (div_le_iff₀ hJ_pos_r).mpr (by linarith)
  have hbd₀ (m : Fin 10) : ((m : ℝ) * δ) * (d : ℝ) / a₀ ≤ k / 4 := by
    have hm_le : (m : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    have h1 : (m : ℝ) * δ ≤ (9 / 40 : ℝ) * a₀ * (k / (d : ℝ)) := by
      dsimp [δ]; exact (by gcongr : (m : ℝ) * ((1 / 40 : ℝ) * a₀ * τ) ≤
        9 * ((1 / 40 : ℝ) * a₀ * (k / (d : ℝ)))).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd_pos.le) ha₀.le).trans
      ((by field_simp [ha₀.ne', hd_pos.ne'] :
        ((9 / 40 : ℝ) * a₀ * (k / (d : ℝ))) * (d : ℝ) / a₀ = (9 / 40 : ℝ) * k).le.trans
        (by linarith))
  have hbd₁ (m : Fin 10) : ((m : ℝ) * δ) * (d : ℝ) / a₁ ≤ k / 4 :=
    (div_le_div_of_nonneg_left (by positivity) ha₀ (by linarith : a₀ ≤ a₁)).trans (hbd₀ m)
  obtain ⟨Z, hχ₀, hχ₁, hnorm_Z⟩ :=
    exists_good_cloud_points (d := d) hJ_pos ha₀ ha₁ hδ_pos.le hJ_exp hbd₀ hbd₁
  let x : Fin 10 → Fin J → Euc d := fun m j ↦ Real.sqrt ((m : ℝ) * δ) • Z m j
  let P : Measure (Euc d) := finAvg fun m : Fin 10 ↦ empiricalCloud (x m)
  have hP_cloud (m : Fin 10) : IsProbabilityMeasure (empiricalCloud (x m)) :=
    isProbabilityMeasure_empiricalCloud hJ_pos (x m)
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_finAvg (by norm_num : 1 ≤ 10) _
  refine ⟨P, ?_, lam₀, hlam₀_mem, lam₁, hlam₁_mem, hsep, ?_⟩
  · let S : Finset (Euc d) := Finset.univ.image (fun p : Fin 10 × Fin J ↦ x p.1 p.2)
    have hS_null : P (S : Set (Euc d))ᶜ = 0 := by
      dsimp [P]; rw [finAvg, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
        finset_sum_measure_apply]
      suffices hzero : ∀ m : Fin 10, empiricalCloud (x m) (S : Set (Euc d))ᶜ = 0 by simp [hzero]
      intro m
      rw [empiricalCloud_eq_ennreal_smul, smul_apply, smul_eq_mul, finset_sum_measure_apply]
      suffices hdir : ∀ j : Fin J, Measure.dirac (x m j) (S : Set (Euc d))ᶜ = 0 by simp [hdir]
      intro j; rw [Measure.dirac_apply' _ S.finite_toSet.isClosed.measurableSet.compl]
      have hxmem : x m j ∈ (S : Set (Euc d)) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)
      simp [hxmem]
    have hsupp_sub : P.support ⊆ (S : Set (Euc d)) :=
      Measure.support_subset_of_isClosed S.finite_toSet.isClosed (mem_ae_iff.mpr hS_null)
    have h80_exp : Real.log (80 * (J : ℝ)) ≤ k + 2 := by
      have h8 : (8 : ℝ) ≤ Real.exp 3 := (by norm_num : (8 : ℝ) ≤ (2.7 : ℝ) ^ 3).trans
        ((pow_le_pow_left₀ (by norm_num) h27.le 3).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num))
      have hprod : 80 * (J : ℝ) ≤ Real.exp (k + 2) :=
        (mul_le_mul h8 h10J_le (by positivity) (by positivity)).trans_eq' (by ring)
          |>.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      exact (Real.log_le_log (by positivity) hprod).trans_eq (Real.log_exp _)
    have hball : P.support ⊆ Metric.closedBall 0 R := fun z hz ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hsupp_sub hz)
      rw [mem_closedBall_zero_iff]
      have hm_le : ((p.1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast p.1.isLt.le
      have hZ_sq : ‖Z p.1 p.2‖ ^ 2 ≤ 2 * ((d : ℝ) + 2 * (k + 2)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_Z p.1 p.2) 2
        have h2 : (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log (80 * (J : ℝ)))) ^ 2 ≤
            2 * (Real.sqrt (d : ℝ) ^ 2 + Real.sqrt (2 * Real.log (80 * (J : ℝ))) ^ 2) := by
          nlinarith [sq_nonneg (Real.sqrt (d : ℝ) - Real.sqrt (2 * Real.log (80 * (J : ℝ))))]
        have hlog0 : 0 ≤ Real.log (80 * (J : ℝ)) :=
          Real.log_nonneg (by linarith [(by exact_mod_cast hJ_pos : (1 : ℝ) ≤ J)])
        rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by positivity)] at h2; linarith
      have hnorm_sq : ‖x p.1 p.2‖ ^ 2 ≤ R ^ 2 := by
        have hmx : ‖x p.1 p.2‖ ^ 2 = ((p.1 : ℝ) * δ) * ‖Z p.1 p.2‖ ^ 2 := by
          dsimp [x]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)]
        have hpδ : (p.1 : ℝ) * δ ≤ 10 * ((1 / 40 : ℝ) * a₀ * (k / (d : ℝ))) := by
          dsimp only [δ]; gcongr
        have hZ_bd : ‖Z p.1 p.2‖ ^ 2 ≤ 2 * ((5 + 2 * Ckd) * (d : ℝ)) := by
          have : (5 + 2 * Ckd) * (d : ℝ) = 5 * (d : ℝ) + 2 * (Ckd * (d : ℝ)) := by ring
          linarith [(by exact_mod_cast hd : (1 : ℝ) ≤ d)]
        refine (mul_le_mul hpδ hZ_bd (sq_nonneg _) (by positivity)).trans_eq' hmx.symm |>.trans ?_
        exact ((by dsimp [a₀]; field_simp [hmax.ne', hd_pos.ne']; ring :
          (10 * ((1 / 40 : ℝ) * a₀ * (k / (d : ℝ)))) * (2 * ((5 + 2 * Ckd) * (d : ℝ))) =
            ((5 + 2 * Ckd) / (2 * lamMax)) * k).le.trans hR2)
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt hnorm_sq
    rw [isLowDimPrior_iff_exists_nat]
    refine ⟨hP_prob, hball, 10 * J, ?_, ?_⟩
    · refine (Metric.coveringNumber_le_encard_self _).trans
        ((Set.encard_le_encard hsupp_sub).trans
          ((Set.encard_coe_eq_coe_finsetCard S).le.trans ?_))
      exact_mod_cast Finset.card_image_le.trans
        (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin])
    · have hlog_le : Real.log (((10 * J : ℕ) : ℝ)) ≤ k - 1 := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact (Real.log_le_log (by positivity) h10J_le).trans_eq (Real.log_exp _)
      linarith
  · let Q₀_s := finAvg fun m : Fin 10 ↦ isoGauss d (a₀ + (m : ℝ) * δ)
    let Q₁_s := finAvg fun m : Fin 10 ↦ isoGauss d (a₁ + (m : ℝ) * δ)
    have _ := isProbabilityMeasure_finAvg (by norm_num : 1 ≤ 10)
      (fun m : Fin 10 ↦ isoGauss d (a₀ + (m : ℝ) * δ))
    have _ := isProbabilityMeasure_finAvg (by norm_num : 1 ≤ 10)
      (fun m : Fin 10 ↦ isoGauss d (a₁ + (m : ℝ) * δ))
    have h_tv_bound (a : ℝ) (ha : 0 < a) (hχ : ∀ m : Fin 10, (InformationTheory.chiSqDiv
        ((empiricalCloud (x m)).conv (isoGauss d a))
        (isoGauss d (a + (m : ℝ) * δ))).toReal ≤ 1 / 100) :
        ProbabilityTheory.probTvDist
          (obsLaw P a⁻¹) (finAvg fun m : Fin 10 ↦ isoGauss d (a + (m : ℝ) * δ)) ≤ 1 / 20 := by
      rw [show obsLaw P a⁻¹ =
          finAvg fun m : Fin 10 ↦ (empiricalCloud (x m)).conv (isoGauss d a) by
        rw [obsLaw_def, ← isoGauss_eq_noiseLaw a]; exact finAvg_conv (by norm_num : 1 ≤ 10) _ _]
      refine (probTvDist_finAvg_le (by norm_num : 1 ≤ 10) _ _).trans ?_
      have hterm (m : Fin 10) : ProbabilityTheory.probTvDist
          ((empiricalCloud (x m)).conv (isoGauss d a)) (isoGauss d (a + (m : ℝ) * δ)) ≤
          1 / 20 := by
        have h1 : ProbabilityTheory.probTvDist
            ((empiricalCloud (x m)).conv (isoGauss d a)) (isoGauss d (a + (m : ℝ) * δ)) ≤
            2⁻¹ * Real.sqrt (InformationTheory.chiSqDiv
              ((empiricalCloud (x m)).conv (isoGauss d a))
              (isoGauss d (a + (m : ℝ) * δ))).toReal :=
          probTvDist_le_half_sqrt_chiSqDiv (chiSqDiv_empiricalCloud_conv_ne_top
            (b := (m : ℝ) * δ) hJ_pos ha (mul_nonneg (Nat.cast_nonneg (m : ℕ)) hδ_pos.le) (x m))
        have h2 := (Real.sqrt_le_sqrt (hχ m)).trans_eq
          (by rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        linarith
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m)
        (by positivity)).trans_eq (by simp)
    have h_tv0 : ProbabilityTheory.probTvDist (obsLaw P lam₀) Q₀_s ≤ 1 / 20 :=
      h_tv_bound a₀ ha₀ hχ₀
    have h_tv1 : ProbabilityTheory.probTvDist Q₁_s (obsLaw P lam₁) ≤ 1 / 20 := by
      rw [ProbabilityTheory.probTvDist_comm]; exact h_tv_bound a₁ ha₁ hχ₁
    have h_mid : ProbabilityTheory.probTvDist Q₀_s Q₁_s ≤ 1 / 10 := by
      rw [show Q₁_s = finAvg fun m : Fin 10 ↦ isoGauss d (a₀ + ((m : ℝ) + 1) * δ) by
        dsimp [Q₁_s, finAvg]; congr 2; ext1 m; congr 1; dsimp [a₁]; ring]
      exact probTvDist_ideal_mixture_le a₀ δ
    linarith [ProbabilityTheory.probTvDist_triangle (obsLaw P lam₀) Q₀_s (obsLaw P lam₁),
      ProbabilityTheory.probTvDist_triangle Q₀_s Q₁_s (obsLaw P lam₁)]

/-- **Low-intrinsic-dimensionality minimax lower bound**: for
`1 ≤ d`, `1 ≤ k ≤ Ckd * d`, and `CR * k ≤ R ^ 2` (`0 ≤ R`), the worst-case minimax risk satisfies
`c * min (precisionWidth lamMin lamMax ^ 2) (lamMin ^ 2 * (d⁻¹ + k ^ 2 / d ^ 2)) ≤
  lowDimMinimaxRisk d k R lamMin lamMax`. -/
theorem lowDimMinimaxRisk_lower_bound :
    ∃ c > 0, ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin < lamMax →
      ∀ Ckd > 0, ∃ CR > 0, ∀ {d : ℕ} {k R : ℝ},
        1 ≤ d → 1 ≤ k → k ≤ Ckd * (d : ℝ) → 0 ≤ R → CR * k ≤ R ^ 2 →
        c * min (precisionWidth lamMin lamMax ^ 2)
          (lamMin ^ 2 * ((d : ℝ)⁻¹ + k ^ 2 / (d : ℝ) ^ 2)) ≤
          lowDimMinimaxRisk d k R lamMin lamMax := by
  obtain ⟨k₀, hk₀, cp, c₀, hcp, hc₀, hpair⟩ := ld_indistinguishable_pair
  let c₂ := min ((3 / 128 : ℝ) / (1 + k₀ ^ 2)) (cp ^ 2 * ((1 - c₀) / 8) / 2)
  refine ⟨c₂, lt_min (by positivity) (by positivity),
    fun {lamMin lamMax} hmin hlt Ckd hCkd ↦ ?_⟩
  obtain ⟨CR, hCR, hconst⟩ := hpair hmin hlt Ckd hCkd
  refine ⟨CR, hCR, fun {d k R} hd hk hkd hR hR2 ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let Δ := precisionWidth lamMin lamMax
  let U := lamMin ^ 2 / (d : ℝ); let V := lamMin ^ 2 * k ^ 2 / (d : ℝ) ^ 2
  rw [show lamMin ^ 2 * ((d : ℝ)⁻¹ + k ^ 2 / (d : ℝ) ^ 2) = U + V by dsimp [U, V]; ring]
  have huniv := lowDimMinimaxRisk_ge_universal (d := d) hd hk hR hmin hlt
  by_cases hsmall : k < k₀
  · have hV_le : V ≤ k₀ ^ 2 * U := by
      dsimp [U, V]; have hk2 := pow_le_pow_left₀ (by positivity) hsmall.le 2
      exact (div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos |>.mpr (mul_le_mul
        (mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)) (by nlinarith) hd_pos.le
        (by positivity))).trans_eq (by ring)
    have hmin_le : min (Δ ^ 2) (U + V) ≤ (1 + k₀ ^ 2) * min (Δ ^ 2) U :=
      (min_le_min le_rfl (by linarith)).trans ((min_le_min (le_mul_of_one_le_left (sq_nonneg _)
        (by nlinarith)) le_rfl).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm)
    exact (mul_le_mul (min_le_left _ _) hmin_le (le_min (sq_nonneg _) (by positivity))
      (by positivity)).trans ((by field_simp [(by positivity : 0 < 1 + k₀ ^ 2).ne'] :
        ((3 / 128 : ℝ) / (1 + k₀ ^ 2)) * ((1 + k₀ ^ 2) * min (Δ ^ 2) U) =
          (3 / 128 : ℝ) * min (Δ ^ 2) U).le.trans huniv)
  · push Not at hsmall
    obtain ⟨P, hP, lam₀, hlam₀, lam₁, hlam₁, hsep, htv⟩ := hconst hd hsmall hkd hR hR2
    have _ : IsProbabilityMeasure P := (isLowDimPrior_def _ _ _ _ _).mp hP |>.1
    have htp := (two_point_minimax_lower_bound P hlam₀ hlam₁).trans
      (le_csSup (bddAbove_pointwiseMinimaxRisk hlt.le k R) (mem_image_of_mem _ hP))
    rw [← lowDimMinimaxRisk_def] at htp
    have hsep2 : cp ^ 2 * min (Δ ^ 2) V ≤ (lam₁ - lam₀) ^ 2 := by
      have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; rw [precisionWidth_apply]; linarith
      have h1 := pow_le_pow_left₀ (mul_nonneg hcp.le (le_min hΔ_nn (by positivity))) hsep 2
      rw [mul_pow] at h1
      have hV_eq : (lamMin * k / (d : ℝ)) ^ 2 = V := by dsimp [V]; ring
      have hmin_sq : (min Δ (lamMin * k / (d : ℝ))) ^ 2 = min (Δ ^ 2) V := by
        rcases le_total Δ (lamMin * k / (d : ℝ)) with h | h
        · rw [min_eq_left h, min_eq_left (hV_eq ▸ pow_le_pow_left₀ hΔ_nn h 2)]
        · rw [min_eq_right h, min_eq_right (hV_eq ▸ pow_le_pow_left₀ (by positivity) h 2), hV_eq]
      simpa only [hmin_sq, sq_abs] using h1
    have hV_lb : cp ^ 2 * ((1 - c₀) / 8) * min (Δ ^ 2) V ≤
        lowDimMinimaxRisk d k R lamMin lamMax := by
      have h1 : cp ^ 2 * min (Δ ^ 2) V / 8 ≤ (lam₁ - lam₀) ^ 2 / 8 :=
        div_le_div_of_nonneg_right hsep2 (by norm_num)
      have h2 : 1 - c₀ ≤ 1 - ProbabilityTheory.probTvDist (obsLaw P lam₀) (obsLaw P lam₁) := by
        linarith
      exact (by ring : cp ^ 2 * ((1 - c₀) / 8) * min (Δ ^ 2) V = (cp ^ 2 * min (Δ ^ 2) V / 8) *
        (1 - c₀)).le.trans ((mul_le_mul h1 h2 (by linarith) (by positivity)).trans htp)
    have h2c₂_U : 2 * c₂ * min (Δ ^ 2) U ≤ lowDimMinimaxRisk d k R lamMin lamMax := by
      have hm := min_le_left ((3 / 128 : ℝ) / (1 + k₀ ^ 2)) (cp ^ 2 * ((1 - c₀) / 8) / 2)
      have h1 : 2 * c₂ ≤ 3 / 128 := by
        calc 2 * c₂ ≤ 2 * ((3 / 128 : ℝ) / (1 + k₀ ^ 2)) := by linarith
          _ ≤ (1 + k₀ ^ 2) * ((3 / 128 : ℝ) / (1 + k₀ ^ 2)) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ = 3 / 128 := by field_simp [(by positivity : 0 < 1 + k₀ ^ 2).ne']
      exact (mul_le_mul_of_nonneg_right h1 (le_min (sq_nonneg _) (by positivity))).trans huniv
    have h2c₂_V : 2 * c₂ * min (Δ ^ 2) V ≤ lowDimMinimaxRisk d k R lamMin lamMax := by
      have hm := min_le_right ((3 / 128 : ℝ) / (1 + k₀ ^ 2)) (cp ^ 2 * ((1 - c₀) / 8) / 2)
      exact (mul_le_mul_of_nonneg_right (by linarith)
        (le_min (sq_nonneg _) (by positivity))).trans hV_lb
    have hsplit : min (Δ ^ 2) (U + V) ≤ 2 * max (min (Δ ^ 2) U) (min (Δ ^ 2) V) := by
      have h2m (X Y : ℝ) (hXY : X ≤ Y) : min (Δ ^ 2) (X + Y) ≤ 2 * min (Δ ^ 2) Y :=
        (min_le_min le_rfl (by linarith)).trans ((min_le_min (by linarith [sq_nonneg Δ])
          le_rfl).trans_eq (mul_min_of_nonneg _ _ (by norm_num)).symm)
      rcases le_total U V with h | h
      · exact (h2m U V h).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      · rw [add_comm U V]
        exact (h2m V U h).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hsplit (le_min (by positivity) (by positivity))).trans
      ((by rw [← mul_assoc, mul_comm c₂ 2, mul_max_of_nonneg _ _ (by positivity)] :
        c₂ * (2 * max (min (Δ ^ 2) U) (min (Δ ^ 2) V)) =
          max (2 * c₂ * min (Δ ^ 2) U) (2 * c₂ * min (Δ ^ 2) V)).le.trans (max_le h2c₂_U h2c₂_V))

end IndistinguishablePair

end Papers.arxiv_2609_33008

end

