module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes and Alex Dytso,
   "Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator",
   arXiv:2605.07107v4 (https://arxiv.org/abs/2605.07107v4). Original paper copyright (c) 2026 the
   author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.Location
public import Mathlib.Analysis.Fourier.FourierTransform

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Relative-Entropy Decomposition, Fourier–Plancherel Tail Bounds, and De Bruijn Smoothing

This module formalizes the analytic, Fourier-analytic, and information-theoretic bounds underlying
the entropic central limit theorem for the maximum likelihood estimator in Sections IV-B and IV-C of
Barnes and Dytso (`arXiv:2605.07107v4`):

1. **Standard Gaussian Tail and Normalization Bounds**: elementary upper bounds on $\log(2\pi)$ and
   Gaussian tail integrals on $[T, \infty)$ and $\{|z| \ge T\}$.
2. **Bobkov–Chistyakov–Götze Relative-Entropy Decomposition**: bounding the Kullback–Leibler
   divergence to the standard Gaussian density by an exponential tail term, a weighted $L^2$ core
   integral on $[-T, T]$, a second-moment tail integral, and a differential-entropy tail integral on
   $\{|z| \ge T\}$.
3. **Plancherel Identity, Frequency Split, and Characteristic Function Bounds**: characteristic
   function $L^2$ Parseval/Plancherel identities, low/high-frequency splitting, sub-Gaussian moment
   tail bounds, and differential-entropy tail bounds.
4. **De Bruijn / Barron Standardized Fisher Information Smoothing and Derivative-Bound Decay**:
   standardized Fisher information, Gaussian-convolution entropy smoothing, and $L^2$ modulus of
   continuity / high-frequency Fourier tail decay from density derivative bounds.

## Main declarations

- `Papers.arxiv_2605_07107.setIntegral_abs_ge_gaussianPDFReal_le_exp`
- `Papers.arxiv_2605_07107.bobkov_klDiv_gaussian_le`
- `Papers.arxiv_2605_07107.densityCharFun`
- `Papers.arxiv_2605_07107.integral_sq_sub_eq_integral_norm_densityCharFun_sub_sq`
- `Papers.arxiv_2605_07107.setIntegral_Icc_sq_sub_mul_exp_le`
- `Papers.arxiv_2605_07107.integral_norm_densityCharFun_sub_sq_eq_Icc_add_two_mul_Ici`
- `Papers.arxiv_2605_07107.setIntegral_abs_ge_sq_mul_le_sqrt`
- `Papers.arxiv_2605_07107.setIntegral_mul_log_le_of_le`
- `Papers.arxiv_2605_07107.setIntegral_Ici_norm_sub_sq_le_four_mul`
- `Papers.arxiv_2605_07107.standardizedFisherInfo`
- `Papers.arxiv_2605_07107.toReal_diffEntropy_conv_gaussianReal_sub_le`
- `Papers.arxiv_2605_07107.klDiv_sub_klDiv_smoothed_le_standardizedFisherInfo`
- `Papers.arxiv_2605_07107.tendsto_klDiv_zero_of_smoothed_of_locationFisherInfo_le`
- `Papers.arxiv_2605_07107.density_le_sqrt_of_abs_deriv_le`
- `Papers.arxiv_2605_07107.integral_sq_translate_sub_le`
- `Papers.arxiv_2605_07107.setIntegral_Ici_norm_densityCharFun_sq_le_div`

## Source correspondence

- `ITW_v3_extended.tex`:
  - `\label{prop1}`, `\label{eq:bound_term2}` (lines 640–647):
    `log_two_pi_le_two`, `setIntegral_abs_ge_gaussianPDFReal_le_exp`,
    `bobkov_klDiv_gaussian_le_of_integrableOn`, `bobkov_klDiv_gaussian_le`.
  - `\label{eq:using_parsevals}`,
    `\label{Eq:Bound_on_diff}` (lines 650–715):
    `densityCharFun`, `densityCharFun_def`, `densityCharFun_apply`, `densityCharFun_eq_integral`,
    `integral_sq_sub_eq_integral_norm_densityCharFun_sub_sq`,
    `setIntegral_Icc_sq_sub_mul_exp_le`, `densityCharFun_neg`, `norm_densityCharFun_neg`,
    `norm_densityCharFun_sub_neg`, `integral_norm_densityCharFun_sub_sq_eq_Icc_add_two_mul_Ici`,
    `pow_mul_moment_le_of_subgaussian`, `setIntegral_abs_ge_sq_mul_le_sqrt`,
    `setIntegral_abs_ge_sq_mul_le_div_sq`, `setIntegral_mul_log_le_log_mul_setIntegral`,
    `setIntegral_mul_log_le_of_le`, `setIntegral_Ici_norm_sub_sq_le_four_mul`.
  - Section IV-C, Proposition 2 and lines 727–746:
    `standardizedFisherInfo`, `standardizedFisherInfo_def`, `standardizedFisherInfo_apply`,
    `standardizedFisherInfo_nonneg`, `standardizedFisherInfo_eq_integral_sq`,
    `toReal_diffEntropy_conv_gaussianReal_sub_le`, `klDiv_sub_klDiv_smoothed_le`,
    `klDiv_sub_klDiv_smoothed_le_standardizedFisherInfo`,
    `klDiv_sub_klDiv_smoothed_le_of_fisherInfo_le`,
    `tendsto_klDiv_zero_of_smoothed_of_locationFisherInfo_le`.
  - `\label{eq:deriv_bound}`,
    `\label{eq:modcont}` (lines 748–766):
    `sq_sub_le_mul_add_of_abs_deriv_le`, `density_le_sqrt_of_abs_deriv_le`,
    `density_le_max_of_abs_deriv_le`, `integral_sq_translate_sub_le`,
    `setIntegral_Ici_norm_densityCharFun_sq_le_div`.
-/

@[expose] public section

namespace Papers.arxiv_2605_07107

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology FourierTransform

section GaussianTail

/-- The logarithm of `2π` satisfies `log(2π) ≤ 2`, since `2π < 6.3 < (7/6)^12 < e^2`. -/
theorem log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  have h1 : (7 / 6 : ℝ) < Real.exp (6⁻¹) := by
    have h := Real.add_one_lt_exp (by norm_num : (6⁻¹ : ℝ) ≠ 0)
    linarith
  have h2 : (7 / 6 : ℝ) ^ 12 < (Real.exp (6⁻¹)) ^ 12 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [← Real.exp_nat_mul, show (12 : ℕ) * (6⁻¹ : ℝ) = 2 by norm_num] at h2
  have hpi : 2 * Real.pi < (7 / 6 : ℝ) ^ 12 := by linarith [Real.pi_lt_d2]
  simpa [Real.log_exp] using Real.log_le_log (by positivity) (hpi.trans h2).le

private lemma half_log_two_pi_le_one : 2⁻¹ * Real.log (2 * Real.pi) ≤ 1 := by
  linarith [log_two_pi_le_two]

private lemma integrable_gaussianPDFReal_zero_one :
    Integrable (gaussianPDFReal 0 1) volume := by
  simpa using (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp (integrable_const (1 : ℝ))

private lemma continuous_gaussianPDFReal_zero_one :
    Continuous (gaussianPDFReal 0 1) := by
  rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]
  fun_prop

private lemma gaussianPDFReal_zero_one_le_inv_sqrt (z : ℝ) :
    gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith [sq_nonneg z])

private lemma memLp_gaussianPDFReal_zero_one_two :
    MemLp (gaussianPDFReal 0 1) 2 volume := by
  rw [memLp_two_iff_integrable_sq continuous_gaussianPDFReal_zero_one.aestronglyMeasurable]
  refine (integrable_gaussianPDFReal_zero_one.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
    (continuous_gaussianPDFReal_zero_one.pow 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (gaussianPDFReal_zero_one_le_inv_sqrt z)
    (gaussianPDFReal_nonneg 0 1 z)

private lemma setIntegral_Iic_neg_eq_Ici_of_even {f : ℝ → ℝ} (T : ℝ)
    (heven : ∀ x, f (-x) = f x) :
    ∫ x in Set.Iic (-T), f x = ∫ x in Set.Ici T, f x := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ici T)
  have hpre : Neg.neg ⁻¹' Set.Ici T = Set.Iic (-T) := by
    ext x; change T ≤ -x ↔ x ≤ -T; exact le_neg
  rw [hpre] at hmp
  simpa only [MeasurableEquiv.neg_apply, heven] using hmp

private lemma set_abs_ge_eq_Iic_union_Ici (T : ℝ) :
    {x : ℝ | T ≤ |x|} = Set.Iic (-T) ∪ Set.Ici T := by
  ext x
  change T ≤ |x| ↔ x ∈ Set.Iic (-T) ∪ Set.Ici T
  rw [Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl h

private lemma setIntegral_abs_ge_eq_two_mul_Ici_of_even {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : Integrable f volume) (heven : ∀ x, f (-x) = f x) :
    ∫ x in {x : ℝ | T ≤ |x|}, f x = 2 * ∫ x in Set.Ici T, f x := by
  have hae : (Set.Iic (-T) ∪ Set.Ici T : Set ℝ) =ᵐ[volume] Set.Iio (-T) ∪ Set.Ici T :=
    Iio_ae_eq_Iic.symm.union .rfl
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ici T) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
      simp only [Set.mem_Iio, Set.mem_Ici] at hx1 hx2; linarith
  rw [set_abs_ge_eq_Iic_union_Ici T, setIntegral_congr_set hae,
    setIntegral_union hdisj measurableSet_Ici hf.integrableOn hf.integrableOn,
    setIntegral_congr_set Iio_ae_eq_Iic, setIntegral_Iic_neg_eq_Ici_of_even T heven, two_mul]

private lemma setIntegral_Ici_gaussianPDFReal_zero :
    ∫ z in Set.Ici (0 : ℝ), gaussianPDFReal 0 1 z = 2⁻¹ := by
  have huniv : ∫ z : ℝ, gaussianPDFReal 0 1 z = 1 :=
    integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hsplit : ∫ z in {z : ℝ | (0 : ℝ) ≤ |z|}, gaussianPDFReal 0 1 z =
      2 * ∫ z in Set.Ici (0 : ℝ), gaussianPDFReal 0 1 z :=
    setIntegral_abs_ge_eq_two_mul_Ici_of_even le_rfl integrable_gaussianPDFReal_zero_one
      (TauCeti.Probability.gaussianPDFReal_zero_neg 1)
  have hall : {z : ℝ | (0 : ℝ) ≤ |z|} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ abs_nonneg z
  rw [hall, Measure.restrict_univ, huniv] at hsplit
  linarith

private lemma setIntegral_Ici_gaussianPDFReal_eq_sub_intervalIntegral {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Set.Ici T, gaussianPDFReal 0 1 z =
      2⁻¹ - ∫ z in (0 : ℝ)..T, gaussianPDFReal 0 1 z := by
  have hunion : Set.Ico (0 : ℝ) T ∪ Set.Ici T = Set.Ici (0 : ℝ) := Set.Ico_union_Ici_eq_Ici hT
  have hdisj : Disjoint (Set.Ico (0 : ℝ) T) (Set.Ici T) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ hx1.2.not_ge hx2
  have hsum := setIntegral_union hdisj measurableSet_Ici
    integrable_gaussianPDFReal_zero_one.integrableOn
    integrable_gaussianPDFReal_zero_one.integrableOn
  rw [hunion, setIntegral_Ici_gaussianPDFReal_zero,
    setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hT] at hsum
  linarith

private lemma hasDerivAt_gaussianTailGap (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2) - 1 + 2 * ∫ z in (0 : ℝ)..s, gaussianPDFReal 0 1 z)
      ((2 * (Real.sqrt (2 * Real.pi))⁻¹ - t) * Real.exp (-t ^ 2 / 2)) t := by
  have hq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t :=
    ((((hasDerivAt_id t).pow 2).neg.div_const 2) :
      HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) _ t).congr_deriv (by simp; ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2) - 1)
      (-t * Real.exp (-t ^ 2 / 2)) t := by
    simpa [mul_comm] using hq.exp.sub_const 1
  have hint : HasDerivAt (fun s : ℝ ↦ ∫ z in (0 : ℝ)..s, gaussianPDFReal 0 1 z)
      (gaussianPDFReal 0 1 t) t :=
    intervalIntegral.integral_hasDerivAt_right
      integrable_gaussianPDFReal_zero_one.intervalIntegrable
      (continuous_gaussianPDFReal_zero_one.stronglyMeasurableAtFilter _ _)
      continuous_gaussianPDFReal_zero_one.continuousAt
  refine (hexp.add (hint.const_mul 2)).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]
  ring

/-- One-sided standard Gaussian tail bound: for all `T ≥ 0`,
`2 * ∫ z in Set.Ici T, gaussianPDFReal 0 1 z ≤ exp(-T² / 2)`. -/
theorem two_mul_setIntegral_Ici_gaussianPDFReal_le_exp {T : ℝ} (hT : 0 ≤ T) :
    2 * ∫ z in Set.Ici T, gaussianPDFReal 0 1 z ≤ Real.exp (-T ^ 2 / 2) := by
  let g : ℝ → ℝ :=
    fun s ↦ Real.exp (-s ^ 2 / 2) - 1 + 2 * ∫ z in (0 : ℝ)..s, gaussianPDFReal 0 1 z
  have hg_eq {s : ℝ} (hs : 0 ≤ s) :
      g s = Real.exp (-s ^ 2 / 2) - 2 * ∫ z in Set.Ici s, gaussianPDFReal 0 1 z := by
    dsimp only [g]
    rw [setIntegral_Ici_gaussianPDFReal_eq_sub_intervalIntegral hs]
    ring
  suffices h0 : 0 ≤ g T by
    rw [hg_eq hT] at h0; linarith
  set t₀ : ℝ := 2 * (Real.sqrt (2 * Real.pi))⁻¹
  have ht₀_pos : 0 < t₀ := by positivity
  by_cases hle : T ≤ t₀
  · have hmono : MonotoneOn g (Set.Icc 0 t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
        (fun s _ ↦ (hasDerivAt_gaussianTailGap s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hasDerivAt_gaussianTailGap s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hasDerivAt_gaussianTailGap s).deriv]
      exact mul_nonneg (sub_nonneg.mpr hs.2.le) (Real.exp_nonneg _)
    have hg0 : g 0 = 0 := by dsimp only [g]; simp
    simpa [hg0] using hmono ⟨le_rfl, ht₀_pos.le⟩ ⟨hT, hle⟩ hT
  · have hlt : t₀ < T := lt_of_not_ge hle
    have hanti : AntitoneOn g (Set.Ici t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
        (fun s _ ↦ (hasDerivAt_gaussianTailGap s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hasDerivAt_gaussianTailGap s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Ici] at hs
      rw [(hasDerivAt_gaussianTailGap s).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (Real.exp_nonneg _)
    have hexp_lim : Tendsto (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun s : ℝ ↦ s ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
      exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).congr
        fun s ↦ by dsimp; ring_nf
    have htail_lim :
        Tendsto (fun s : ℝ ↦ ∫ z in Set.Ici s, gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
      simp_rw [← integral_indicator measurableSet_Ici]
      have hdom := tendsto_integral_filter_of_dominated_convergence
        (F := fun s z ↦ (Set.Ici s).indicator (gaussianPDFReal 0 1) z)
        (f := fun _ ↦ (0 : ℝ))
        (bound := gaussianPDFReal 0 1)
        (Eventually.of_forall fun s ↦
          continuous_gaussianPDFReal_zero_one.aestronglyMeasurable.indicator measurableSet_Ici)
        (Eventually.of_forall fun s ↦ ae_of_all _ fun z ↦ by
          by_cases hz : z ∈ Set.Ici s
          · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
          · rw [Set.indicator_of_notMem hz, norm_zero]
            exact gaussianPDFReal_nonneg 0 1 z)
        integrable_gaussianPDFReal_zero_one
        (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop z] with s hs
          exact (Set.indicator_of_notMem (Set.notMem_Ici.mpr hs) (gaussianPDFReal 0 1)).symm))
      simpa using hdom
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      have hdiff : Tendsto
          (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2) - 2 * ∫ z in Set.Ici s, gaussianPDFReal 0 1 z)
          atTop (𝓝 0) := by
        simpa using hexp_lim.sub (htail_lim.const_mul 2)
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using (hg_eq hs).symm
    refine le_of_tendsto hg_lim ?_
    filter_upwards [eventually_ge_atTop T] with s hs
    exact hanti hlt.le (hlt.le.trans hs) hs

/-- Two-sided standard Gaussian tail bound: for all `T ≥ 0`,
`∫ z in {z : ℝ | T ≤ |z|}, gaussianPDFReal 0 1 z ≤ exp(-T² / 2)`. -/
theorem setIntegral_abs_ge_gaussianPDFReal_le_exp {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in {z : ℝ | T ≤ |z|}, gaussianPDFReal 0 1 z ≤ Real.exp (-T ^ 2 / 2) := by
  rw [setIntegral_abs_ge_eq_two_mul_Ici_of_even hT integrable_gaussianPDFReal_zero_one
    (TauCeti.Probability.gaussianPDFReal_zero_neg 1)]
  exact two_mul_setIntegral_Ici_gaussianPDFReal_le_exp hT

end GaussianTail

section BobkovDecomposition

private lemma compl_Ioo_neg_eq_abs_ge (T : ℝ) :
    (Set.Ioo (-T) T)ᶜ = {z : ℝ | T ≤ |z|} := by
  ext z
  change ¬(-T < z ∧ z < T) ↔ T ≤ |z|
  rw [← abs_lt, not_lt]

private lemma measurableSet_abs_ge (T : ℝ) :
    MeasurableSet {z : ℝ | T ≤ |z|} := by
  rw [← compl_Ioo_neg_eq_abs_ge T]
  exact measurableSet_Ioo.compl

private lemma mul_log_div_gaussianPDFReal_eq {p : ℝ → ℝ} (hp : ∀ z, 0 ≤ p z) (z : ℝ) :
    p z * Real.log (p z / gaussianPDFReal 0 1 z) =
      p z * Real.log (p z) + (2⁻¹ * Real.log (2 * Real.pi)) * p z +
        (1 / 2) * (z ^ 2 * p z) := by
  rcases (hp z).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hφ_pos : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
    rw [Real.log_div hpos.ne' hφ_pos.ne', TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]
    ring

private lemma mul_log_div_gaussianPDFReal_le_quadratic {p : ℝ → ℝ} (hp : ∀ z, 0 ≤ p z) (z : ℝ) :
    p z * Real.log (p z / gaussianPDFReal 0 1 z) ≤
      (p z - gaussianPDFReal 0 1 z) +
        Real.sqrt (2 * Real.pi) *
          ((p z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2)) := by
  set φ := gaussianPDFReal 0 1 z
  have hφ_pos : 0 < φ := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hφ_inv : φ⁻¹ = Real.sqrt (2 * Real.pi) * Real.exp (z ^ 2 / 2) := by
    dsimp only [φ]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_inv, inv_inv, ← Real.exp_neg, neg_neg]
  suffices hdiv : p z * Real.log (p z / φ) ≤ (p z - φ) + (p z - φ) ^ 2 * φ⁻¹ by
    refine hdiv.trans_eq ?_
    rw [hφ_inv]; ring
  rcases (hp z).eq_or_lt with h0 | hpos
  · rw [← h0, zero_sub, neg_sq, sq, mul_assoc, mul_inv_cancel₀ hφ_pos.ne', mul_one,
      zero_mul, neg_add_cancel]
  · have hlog : Real.log (p z / φ) ≤ (p z - φ) / φ :=
      (Real.log_le_sub_one_of_pos (div_pos hpos hφ_pos)).trans_eq
        (div_sub_one hφ_pos.ne')
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    refine hmul.trans_eq ?_
    field_simp [hφ_pos.ne']; ring

private lemma integrable_mul_log_div_gaussianPDFReal {p : ℝ → ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume)
    (hp_ent : Integrable (fun z ↦ p z * Real.log (p z)) volume)
    (hp_sq : Integrable (fun z ↦ z ^ 2 * p z) volume) :
    Integrable (fun z ↦ p z * Real.log (p z / gaussianPDFReal 0 1 z)) volume := by
  rw [funext (mul_log_div_gaussianPDFReal_eq hp_nn)]
  exact (hp_ent.add (hp_int.const_mul (2⁻¹ * Real.log (2 * Real.pi)))).add
    (hp_sq.const_mul (1 / 2))

private lemma integrableOn_Icc_sq_sub_gaussianPDFReal_mul_exp {p : ℝ → ℝ}
    (hp_lp : MemLp p 2 volume) (T : ℝ) :
    IntegrableOn
      (fun z ↦ (p z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2))
      (Set.Icc (-T) T) volume := by
  have hsub_sq : Integrable (fun z ↦ (p z - gaussianPDFReal 0 1 z) ^ 2) volume :=
    (hp_lp.sub memLp_gaussianPDFReal_zero_one_two).integrable_sq
  have hexp_cont : Continuous (fun z : ℝ ↦ Real.exp (z ^ 2 / 2)) := by fun_prop
  refine (hsub_sq.integrableOn.mul_const (Real.exp (T ^ 2 / 2))).mono'
    (hsub_sq.aestronglyMeasurable.mul hexp_cont.aestronglyMeasurable).restrict ?_
  rw [eventually_iff_exists_mem]
  refine ⟨Set.Icc (-T) T, self_mem_ae_restrict measurableSet_Icc, fun z hz ↦ ?_⟩
  have hnn : 0 ≤ (p z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2) :=
    mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have habs : |z| ≤ T := abs_le.mpr hz
  have hsq : z ^ 2 ≤ T ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) habs 2
  linarith

/-- **Bobkov–Chistyakov–Götze relative-entropy bound** (under local weighted-$L^2$ integrability on
`[-T, T]`): for any probability density `p` on `ℝ` with integrable `p log p` and `z² p`, and any
`T ≥ 0`, the relative entropy against the standard normal density `gaussianPDFReal 0 1` is bounded
by `exp(-T² / 2)`, the weighted $L^2$ distance on `[-T, T]`, and the second-moment and entropy tails
on `{|z| ≥ T}`. -/
theorem bobkov_klDiv_gaussian_le_of_integrableOn {p : ℝ → ℝ} {T : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_mass : ∫ z, p z = 1)
    (hp_ent : Integrable (fun z ↦ p z * Real.log (p z)) volume)
    (hp_sq : Integrable (fun z ↦ z ^ 2 * p z) volume)
    (hp_core : IntegrableOn
      (fun z ↦ (p z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2))
      (Set.Icc (-T) T) volume)
    (hT : 0 ≤ T) :
    ∫ z : ℝ, p z * Real.log (p z / gaussianPDFReal 0 1 z) ≤
      Real.exp (-T ^ 2 / 2) +
      Real.sqrt (2 * Real.pi) *
        (∫ z in Set.Icc (-T) T,
          (p z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2)) +
      (1 / 2) * (∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * p z) +
      ∫ z in {z : ℝ | T ≤ |z|}, p z * Real.log (p z) := by
  set φ := gaussianPDFReal 0 1
  have hφ_int : Integrable φ volume := integrable_gaussianPDFReal_zero_one
  have hφ_mass : ∫ z, φ z = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hkl_int : Integrable (fun z ↦ p z * Real.log (p z / φ z)) volume :=
    integrable_mul_log_div_gaussianPDFReal hp_nn hp_int hp_ent hp_sq
  have hsplit := (integral_add_compl (s := Set.Ioo (-T) T) measurableSet_Ioo hkl_int).symm
  rw [compl_Ioo_neg_eq_abs_ge T, setIntegral_congr_set Ioo_ae_eq_Icc] at hsplit
  have hcore_le :
      ∫ z in Set.Icc (-T) T, p z * Real.log (p z / φ z) ≤
        (∫ z in Set.Icc (-T) T, (p z - φ z)) +
          Real.sqrt (2 * Real.pi) *
            ∫ z in Set.Icc (-T) T, (p z - φ z) ^ 2 * Real.exp (z ^ 2 / 2) := by
    have hsub_on : IntegrableOn (fun z ↦ p z - φ z) (Set.Icc (-T) T) volume :=
      hp_int.integrableOn.sub hφ_int.integrableOn
    have hquad_int : IntegrableOn
        (fun z ↦ (p z - φ z) +
          Real.sqrt (2 * Real.pi) * ((p z - φ z) ^ 2 * Real.exp (z ^ 2 / 2)))
        (Set.Icc (-T) T) volume :=
      hsub_on.add (hp_core.const_mul (Real.sqrt (2 * Real.pi)))
    calc ∫ z in Set.Icc (-T) T, p z * Real.log (p z / φ z)
        ≤ ∫ z in Set.Icc (-T) T,
            ((p z - φ z) +
              Real.sqrt (2 * Real.pi) * ((p z - φ z) ^ 2 * Real.exp (z ^ 2 / 2))) :=
          setIntegral_mono hkl_int.integrableOn hquad_int
            (mul_log_div_gaussianPDFReal_le_quadratic hp_nn)
      _ = (∫ z in Set.Icc (-T) T, (p z - φ z)) +
            Real.sqrt (2 * Real.pi) *
              ∫ z in Set.Icc (-T) T, (p z - φ z) ^ 2 * Real.exp (z ^ 2 / 2) := by
          have hadd := integral_add hsub_on (hp_core.const_mul (Real.sqrt (2 * Real.pi)))
          rw [hadd, integral_const_mul]
  have hdiff_core :
      ∫ z in Set.Icc (-T) T, (p z - φ z) =
        (∫ z in {z : ℝ | T ≤ |z|}, φ z) - (∫ z in {z : ℝ | T ≤ |z|}, p z) := by
    have hdiff_all := integral_add_compl (s := Set.Ioo (-T) T) measurableSet_Ioo
      (f := fun z ↦ p z - φ z) (hp_int.sub hφ_int)
    have hsub_tail := integral_sub (μ := volume.restrict {z : ℝ | T ≤ |z|})
      hp_int.integrableOn hφ_int.integrableOn
    have hsub_univ := integral_sub hp_int hφ_int
    rw [compl_Ioo_neg_eq_abs_ge T, setIntegral_congr_set Ioo_ae_eq_Icc,
      hsub_univ, hp_mass, hφ_mass, sub_self, hsub_tail] at hdiff_all
    linarith
  have htail_eq :
      ∫ z in {z : ℝ | T ≤ |z|}, p z * Real.log (p z / φ z) =
        (∫ z in {z : ℝ | T ≤ |z|}, p z * Real.log (p z)) +
        (2⁻¹ * Real.log (2 * Real.pi)) * (∫ z in {z : ℝ | T ≤ |z|}, p z) +
        (1 / 2) * (∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * p z) := by
    set S := {z : ℝ | T ≤ |z|}
    have h1 := integral_add (μ := volume.restrict S)
      ((hp_ent.integrableOn (s := S)).add
        ((hp_int.integrableOn (s := S)).const_mul (2⁻¹ * Real.log (2 * Real.pi))))
      ((hp_sq.integrableOn (s := S)).const_mul (1 / 2))
    have h2 := integral_add (μ := volume.restrict S)
      (hp_ent.integrableOn (s := S))
      ((hp_int.integrableOn (s := S)).const_mul (2⁻¹ * Real.log (2 * Real.pi)))
    dsimp only [Pi.add_apply] at h1 h2
    rw [funext (mul_log_div_gaussianPDFReal_eq hp_nn), h1, h2,
      integral_const_mul, integral_const_mul]
  have hp_tail_nn : 0 ≤ ∫ z in {z : ℝ | T ≤ |z|}, p z :=
    setIntegral_nonneg (measurableSet_abs_ge T) (fun z _ ↦ hp_nn z)
  have hlog_mul :
      (2⁻¹ * Real.log (2 * Real.pi)) * (∫ z in {z : ℝ | T ≤ |z|}, p z) ≤
        ∫ z in {z : ℝ | T ≤ |z|}, p z :=
    mul_le_of_le_one_left hp_tail_nn half_log_two_pi_le_one
  have hφ_tail : ∫ z in {z : ℝ | T ≤ |z|}, φ z ≤ Real.exp (-T ^ 2 / 2) :=
    setIntegral_abs_ge_gaussianPDFReal_le_exp hT
  linarith

/-- **Bobkov–Chistyakov–Götze relative-entropy bound**: for any square-integrable probability
density `p` on `ℝ` with integrable `p log p` and `z² p`, and any `T ≥ 0`, the relative entropy
against the standard normal density `gaussianPDFReal 0 1` is bounded by `exp(-T² / 2)`, the weighted
$L^2$ distance on `[-T, T]`, and the second-moment and entropy tails on `{|z| ≥ T}`. -/
theorem bobkov_klDiv_gaussian_le {p : ℝ → ℝ} {T : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_mass : ∫ z, p z = 1)
    (hp_lp : MemLp p 2 volume)
    (hp_ent : Integrable (fun z ↦ p z * Real.log (p z)) volume)
    (hp_sq : Integrable (fun z ↦ z ^ 2 * p z) volume)
    (hT : 0 ≤ T) :
    ∫ z : ℝ, p z * Real.log (p z / gaussianPDFReal 0 1 z) ≤
      Real.exp (-T ^ 2 / 2) +
      Real.sqrt (2 * Real.pi) *
        (∫ z in Set.Icc (-T) T,
          (p z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2)) +
      (1 / 2) * (∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * p z) +
      ∫ z in {z : ℝ | T ≤ |z|}, p z * Real.log (p z) :=
  bobkov_klDiv_gaussian_le_of_integrableOn hp_nn hp_int hp_mass hp_ent hp_sq
    (integrableOn_Icc_sq_sub_gaussianPDFReal_mul_exp hp_lp T) hT

end BobkovDecomposition

section FourierPlancherelAndTails

/-- The Fourier-analytic characteristic function `\widehat{p}(ω) = 𝓕(z ↦ (p z : ℂ))(ω)` of a real
function `p : ℝ → ℝ`, matching the convention `\widehat{p}(ω) = ∫ p(z) e^{-2π i z ω} dz`. -/
noncomputable def densityCharFun (p : ℝ → ℝ) (ω : ℝ) : ℂ :=
  𝓕 (fun z : ℝ ↦ (p z : ℂ)) ω

/-- Definitional unfolding of `densityCharFun`. -/
theorem densityCharFun_def (p : ℝ → ℝ) :
    densityCharFun p = 𝓕 (fun z : ℝ ↦ (p z : ℂ)) := rfl

/-- Pointwise evaluation of `densityCharFun p ω`. -/
@[simp, grind =]
theorem densityCharFun_apply (p : ℝ → ℝ) (ω : ℝ) :
    densityCharFun p ω = 𝓕 (fun z : ℝ ↦ (p z : ℂ)) ω := rfl

/-- Explicit integral formula `densityCharFun p ω = ∫ z, exp(-2π z ω i) * p z`. -/
theorem densityCharFun_eq_integral (p : ℝ → ℝ) (ω : ℝ) :
    densityCharFun p ω =
      ∫ z : ℝ, Complex.exp (↑(-2 * Real.pi * z * ω) * Complex.I) * (p z : ℂ) := by
  rw [densityCharFun_apply, Real.fourier_real_eq]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply]
  congr 2; push_cast; ring

private lemma memLp_ofReal_two {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    MemLp (fun z : ℝ ↦ (f z : ℂ)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ (f z : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable
      hf2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  simpa only [Complex.norm_real] using
    (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2

private lemma integral_norm_sq_eq_toReal_eLpNorm_sq {E : Type*}
    [NormedAddCommGroup E] {g : ℝ → E} (hg : MemLp g 2 volume) :
    ∫ x : ℝ, ‖g x‖ ^ 2 = (eLpNorm g 2 volume).toReal ^ 2 := by
  rw [← Lp.norm_toLp g hg, ← Lp.integral_norm_sq_eq_norm_sq (hg.toLp g)]
  exact integral_congr_ae (hg.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])

/-- **Plancherel's identity on `L¹(ℝ) ∩ L²(ℝ)`** for a real-valued function `f : ℝ → ℝ`:
`∫ z, (f z) ^ 2 = ∫ ω, ‖𝓕 (z ↦ (f z : ℂ)) ω‖ ^ 2`. -/
theorem integral_sq_eq_integral_norm_fourier_sq {f : ℝ → ℝ}
    (hf : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∫ z : ℝ, (f z) ^ 2 = ∫ ω : ℝ, ‖𝓕 (fun z : ℝ ↦ (f z : ℂ)) ω‖ ^ 2 := by
  have hfc : Integrable (fun z : ℝ ↦ (f z : ℂ)) volume := hf.ofReal
  have hfc2 : MemLp (fun z : ℝ ↦ (f z : ℂ)) 2 volume := memLp_ofReal_two hf2
  have hfour2 : MemLp (𝓕 (fun z : ℝ ↦ (f z : ℂ))) 2 volume := hfc.memLp_fourier_two hfc2
  have hnorm_eq : ∫ z : ℝ, (f z) ^ 2 = ∫ z : ℝ, ‖(f z : ℂ)‖ ^ 2 := by
    simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, integral_norm_sq_eq_toReal_eLpNorm_sq hfc2,
    integral_norm_sq_eq_toReal_eLpNorm_sq hfour2, hfc.eLpNorm_fourier_two_eq hfc2]

/-- **Parseval / Plancherel identity** for the $L^2$ distance between a density `p ∈ L¹(ℝ) ∩ L²(ℝ)`
and the standard Gaussian density `gaussianPDFReal 0 1`:
`∫ z, (p z - gaussianPDFReal 0 1 z)² = ∫ ω, ‖densityCharFun p ω - densityCharFun φ ω‖²`. -/
theorem integral_sq_sub_eq_integral_norm_densityCharFun_sub_sq {p : ℝ → ℝ}
    (hp_int : Integrable p volume) (hp_lp : MemLp p 2 volume) :
    ∫ z : ℝ, (p z - gaussianPDFReal 0 1 z) ^ 2 =
      ∫ ω : ℝ,
        ‖densityCharFun p ω - densityCharFun (gaussianPDFReal 0 1) ω‖ ^ 2 := by
  have hsub_int : Integrable (fun z ↦ p z - gaussianPDFReal 0 1 z) volume :=
    hp_int.sub integrable_gaussianPDFReal_zero_one
  have hsub_lp : MemLp (fun z ↦ p z - gaussianPDFReal 0 1 z) 2 volume :=
    hp_lp.sub memLp_gaussianPDFReal_zero_one_two
  rw [integral_sq_eq_integral_norm_fourier_sq hsub_int hsub_lp]
  have hfour_sub :
      𝓕 (fun z : ℝ ↦ ((p z - gaussianPDFReal 0 1 z : ℝ) : ℂ)) =
        densityCharFun p - densityCharFun (gaussianPDFReal 0 1) := by
    simp_rw [Complex.ofReal_sub]
    exact (hp_int.ofReal).fourier_sub (integrable_gaussianPDFReal_zero_one.ofReal)
  simp_rw [hfour_sub, Pi.sub_apply]

/-- Weighted-$L^2$ core bound on `[-T, T]` via Plancherel's theorem: for any `T : ℝ`,
`∫ z in Set.Icc (-T) T, (p z - φ z)² exp(z² / 2)` is bounded by
`exp(T² / 2) * ∫ ω, ‖densityCharFun p ω - densityCharFun φ ω‖²`. -/
theorem setIntegral_Icc_sq_sub_mul_exp_le {p : ℝ → ℝ}
    (hp_int : Integrable p volume) (hp_lp : MemLp p 2 volume) (T : ℝ) :
    ∫ z in Set.Icc (-T) T, (p z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2) ≤
      Real.exp (T ^ 2 / 2) *
        ∫ ω : ℝ, ‖densityCharFun p ω - densityCharFun (gaussianPDFReal 0 1) ω‖ ^ 2 := by
  have hsub_sq : Integrable (fun z ↦ (p z - gaussianPDFReal 0 1 z) ^ 2) volume :=
    (hp_lp.sub memLp_gaussianPDFReal_zero_one_two).integrable_sq
  have hcore := integrableOn_Icc_sq_sub_gaussianPDFReal_mul_exp hp_lp T
  calc ∫ z in Set.Icc (-T) T, (p z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2)
      ≤ ∫ z in Set.Icc (-T) T, Real.exp (T ^ 2 / 2) * (p z - gaussianPDFReal 0 1 z) ^ 2 := by
        refine setIntegral_mono_on hcore
          (hsub_sq.integrableOn.const_mul (Real.exp (T ^ 2 / 2))) measurableSet_Icc fun z hz ↦ ?_
        rw [mul_comm (Real.exp (T ^ 2 / 2))]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        have hsq : z ^ 2 ≤ T ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) 2
        linarith
    _ = Real.exp (T ^ 2 / 2) * ∫ z in Set.Icc (-T) T, (p z - gaussianPDFReal 0 1 z) ^ 2 :=
        integral_const_mul _ _
    _ ≤ Real.exp (T ^ 2 / 2) * ∫ z : ℝ, (p z - gaussianPDFReal 0 1 z) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hsub_sq (ae_of_all _ fun _ ↦ sq_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (T ^ 2 / 2) *
          ∫ ω : ℝ, ‖densityCharFun p ω - densityCharFun (gaussianPDFReal 0 1) ω‖ ^ 2 := by
        rw [integral_sq_sub_eq_integral_norm_densityCharFun_sub_sq hp_int hp_lp]

/-- Conjugate symmetry of the characteristic function of a real-valued function `p`:
`densityCharFun p (-ω) = starRingEnd ℂ (densityCharFun p ω)`. -/
theorem densityCharFun_neg (p : ℝ → ℝ) (ω : ℝ) :
    densityCharFun p (-ω) = starRingEnd ℂ (densityCharFun p ω) := by
  rw [densityCharFun_eq_integral, densityCharFun_eq_integral, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  push_cast; ring

/-- The modulus of `densityCharFun p` is an even function of frequency `ω`. -/
theorem norm_densityCharFun_neg (p : ℝ → ℝ) (ω : ℝ) :
    ‖densityCharFun p (-ω)‖ = ‖densityCharFun p ω‖ := by
  rw [densityCharFun_neg, RCLike.norm_conj]

/-- The modulus of `densityCharFun p ω - densityCharFun q ω` is an even function of `ω`. -/
theorem norm_densityCharFun_sub_neg (p q : ℝ → ℝ) (ω : ℝ) :
    ‖densityCharFun p (-ω) - densityCharFun q (-ω)‖ =
      ‖densityCharFun p ω - densityCharFun q ω‖ := by
  rw [densityCharFun_neg, densityCharFun_neg, ← map_sub, RCLike.norm_conj]

private lemma integral_eq_Icc_add_two_mul_Ici_of_even {f : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : Integrable f volume) (heven : ∀ x, f (-x) = f x) :
    ∫ x : ℝ, f x = (∫ x in Set.Icc (-M) M, f x) + 2 * ∫ x in Set.Ici M, f x := by
  have hsplit := (integral_add_compl (s := Set.Ioo (-M) M) measurableSet_Ioo hf).symm
  rw [compl_Ioo_neg_eq_abs_ge M, setIntegral_congr_set Ioo_ae_eq_Icc,
    setIntegral_abs_ge_eq_two_mul_Ici_of_even hM hf heven] at hsplit
  exact hsplit

/-- Symmetric frequency decomposition of the Plancherel integral into the low-frequency core
`[-M, M]` and twice the high-frequency tail `[M, ∞)` for `M ≥ 0`. -/
theorem integral_norm_densityCharFun_sub_sq_eq_Icc_add_two_mul_Ici {p : ℝ → ℝ} {M : ℝ}
    (hp_int : Integrable p volume) (hp_lp : MemLp p 2 volume) (hM : 0 ≤ M) :
    ∫ ω : ℝ,
        ‖densityCharFun p ω - densityCharFun (gaussianPDFReal 0 1) ω‖ ^ 2 =
      (∫ ω in Set.Icc (-M) M,
        ‖densityCharFun p ω - densityCharFun (gaussianPDFReal 0 1) ω‖ ^ 2) +
      2 * ∫ ω in Set.Ici M,
        ‖densityCharFun p ω - densityCharFun (gaussianPDFReal 0 1) ω‖ ^ 2 := by
  have hsub_int : Integrable (fun z : ℝ ↦ ((p z - gaussianPDFReal 0 1 z : ℝ) : ℂ)) volume :=
    (hp_int.sub integrable_gaussianPDFReal_zero_one).ofReal
  have hsub_lp : MemLp (fun z : ℝ ↦ ((p z - gaussianPDFReal 0 1 z : ℝ) : ℂ)) 2 volume :=
    memLp_ofReal_two (hp_lp.sub memLp_gaussianPDFReal_zero_one_two)
  have hfour_sub :
      𝓕 (fun z : ℝ ↦ ((p z - gaussianPDFReal 0 1 z : ℝ) : ℂ)) =
        densityCharFun p - densityCharFun (gaussianPDFReal 0 1) := by
    simp_rw [Complex.ofReal_sub]
    exact (hp_int.ofReal).fourier_sub (integrable_gaussianPDFReal_zero_one.ofReal)
  have hint_sq :
      Integrable
        (fun ω ↦ ‖densityCharFun p ω - densityCharFun (gaussianPDFReal 0 1) ω‖ ^ 2) volume := by
    have hmem := hsub_int.memLp_fourier_two hsub_lp
    rw [hfour_sub] at hmem
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  exact integral_eq_Icc_add_two_mul_Ici_of_even hM hint_sq fun ω ↦ by
    rw [norm_densityCharFun_sub_neg]

/-- Sub-Gaussian Taylor moment bound on `[-M, M]`: if `∫ z, |z|^m * p z ≤ (C * √m)^m` and
`|ω| ≤ M`, then `|ω|^m * ∫ z, |z|^m * p z ≤ (M * C * √m)^m`. -/
theorem pow_mul_moment_le_of_subgaussian {p : ℝ → ℝ} {C M ω : ℝ} {m : ℕ}
    (hp_nn : ∀ z, 0 ≤ p z)
    (hmom : ∫ z : ℝ, |z| ^ m * p z ≤ (C * Real.sqrt m) ^ m)
    (hω : |ω| ≤ M) :
    |ω| ^ m * (∫ z : ℝ, |z| ^ m * p z) ≤ (M * C * Real.sqrt m) ^ m := by
  have hint_nn : 0 ≤ ∫ z : ℝ, |z| ^ m * p z :=
    integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (abs_nonneg z) m) (hp_nn z)
  calc |ω| ^ m * (∫ z : ℝ, |z| ^ m * p z)
      ≤ M ^ m * (C * Real.sqrt m) ^ m :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg ω) hω m) hmom hint_nn
          (pow_nonneg ((abs_nonneg ω).trans hω) m)
    _ = (M * C * Real.sqrt m) ^ m := by
        rw [← mul_pow, mul_assoc]

private lemma integrable_sq_mul_of_integrable_pow_four {p : ℝ → ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume)
    (hp4 : Integrable (fun z ↦ z ^ 4 * p z) volume) :
    Integrable (fun z ↦ z ^ 2 * p z) volume := by
  refine (hp_int.add hp4).mono'
    ((continuous_id.pow 2).aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg z) (hp_nn z)), Pi.add_apply]
  have h1 : z ^ 2 ≤ 1 + z ^ 4 := by nlinarith [sq_nonneg (z ^ 2 - 1)]
  nlinarith [hp_nn z]

/-- **Cauchy–Schwarz fourth-moment spatial tail bound**: for any nonnegative integrable density `p`
with integrable fourth moment `z⁴ p(z)` and any `T : ℝ`,
`∫ z in {|z| ≥ T}, z² p(z) ≤ √((∫ z in {|z| ≥ T}, p(z)) * (∫ z, z⁴ p(z)))`. -/
theorem setIntegral_abs_ge_sq_mul_le_sqrt {p : ℝ → ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume)
    (hp4 : Integrable (fun z ↦ z ^ 4 * p z) volume) (T : ℝ) :
    ∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * p z ≤
      Real.sqrt ((∫ z in {z : ℝ | T ≤ |z|}, p z) * (∫ z : ℝ, z ^ 4 * p z)) := by
  have hp2 : Integrable (fun z ↦ z ^ 2 * p z) volume :=
    integrable_sq_mul_of_integrable_pow_four hp_nn hp_int hp4
  set S : Set ℝ := {z : ℝ | T ≤ |z|}
  have hSm : MeasurableSet S := measurableSet_abs_ge T
  set A : ℝ := ∫ z in S, p z; set B : ℝ := ∫ z in S, z ^ 2 * p z; set C : ℝ := ∫ z in S, z ^ 4 * p z
  have hA_nn : 0 ≤ A := setIntegral_nonneg hSm fun z _ ↦ hp_nn z
  have hB_nn : 0 ≤ B := setIntegral_nonneg hSm fun z _ ↦ mul_nonneg (sq_nonneg z) (hp_nn z)
  have hC_le : C ≤ ∫ z : ℝ, z ^ 4 * p z :=
    setIntegral_le_integral hp4 (ae_of_all _ fun z ↦ mul_nonneg (by positivity) (hp_nn z))
  suffices hB2 : B ^ 2 ≤ A * C by
    rw [← Real.sqrt_sq hB_nn]
    exact Real.sqrt_le_sqrt (hB2.trans (mul_le_mul_of_nonneg_left hC_le hA_nn))
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hae0 : p =ᵐ[volume.restrict S] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp_nn) hp_int.integrableOn).mp hA0.symm
    have hB0 : B = 0 := by
      dsimp only [B]
      rw [integral_congr_ae (hae0.mono fun z hz ↦ show z ^ 2 * p z = 0 by simp [hz]), integral_zero]
    rw [hB0, ← hA0]; simp
  · have hquad_nn :
        0 ≤ ∫ z in S, ((A ^ 2 * (z ^ 4 * p z) - (2 * A * B) * (z ^ 2 * p z)) + B ^ 2 * p z) := by
      refine setIntegral_nonneg hSm fun z _ ↦ ?_
      have hid : (A ^ 2 * (z ^ 4 * p z) - (2 * A * B) * (z ^ 2 * p z)) + B ^ 2 * p z =
          (A * z ^ 2 - B) ^ 2 * p z := by ring
      rw [hid]; exact mul_nonneg (sq_nonneg _) (hp_nn z)
    have h1 := integral_add (μ := volume.restrict S)
      (((hp4.integrableOn (s := S)).const_mul (A ^ 2)).sub
        ((hp2.integrableOn (s := S)).const_mul (2 * A * B)))
      ((hp_int.integrableOn (s := S)).const_mul (B ^ 2))
    have h2 := integral_sub (μ := volume.restrict S)
      ((hp4.integrableOn (s := S)).const_mul (A ^ 2))
      ((hp2.integrableOn (s := S)).const_mul (2 * A * B))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul] at hquad_nn
    change 0 ≤ A ^ 2 * C - 2 * A * B * B + B ^ 2 * A at hquad_nn
    have hfac : A ^ 2 * C - 2 * A * B * B + B ^ 2 * A = A * (A * C - B ^ 2) := by ring
    rw [hfac] at hquad_nn
    linarith [nonneg_of_mul_nonneg_right hquad_nn hA_pos]

/-- Markov / fourth-moment spatial tail bound: for `T > 0`,
`∫ z in {|z| ≥ T}, z² p(z) ≤ (∫ z, z⁴ p(z)) / T²`. -/
theorem setIntegral_abs_ge_sq_mul_le_div_sq {p : ℝ → ℝ} {T : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume)
    (hp4 : Integrable (fun z ↦ z ^ 4 * p z) volume) (hT : 0 < T) :
    ∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * p z ≤ (∫ z : ℝ, z ^ 4 * p z) / T ^ 2 := by
  have hp2 : Integrable (fun z ↦ z ^ 2 * p z) volume :=
    integrable_sq_mul_of_integrable_pow_four hp_nn hp_int hp4
  rw [le_div_iff₀ (sq_pos_of_pos hT), mul_comm]
  calc T ^ 2 * ∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * p z
      = ∫ z in {z : ℝ | T ≤ |z|}, T ^ 2 * (z ^ 2 * p z) := (integral_const_mul _ _).symm
    _ ≤ ∫ z in {z : ℝ | T ≤ |z|}, z ^ 4 * p z := by
        refine setIntegral_mono_on (hp2.integrableOn.const_mul (T ^ 2)) hp4.integrableOn
          (measurableSet_abs_ge T) fun z hz ↦ ?_
        have hsq : T ^ 2 ≤ z ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hT.le hz 2
        have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg z) (hp_nn z))
        linarith [show z ^ 2 * (z ^ 2 * p z) = z ^ 4 * p z by ring]
    _ ≤ ∫ z : ℝ, z ^ 4 * p z :=
        setIntegral_le_integral hp4 (ae_of_all _ fun z ↦ mul_nonneg (by positivity) (hp_nn z))

/-- **Differential-entropy tail bound under a uniform density upper bound**: if `0 ≤ p z ≤ U` on a
measurable set `S`, then `∫ z in S, p z * log(p z) ≤ log U * ∫ z in S, p z`. -/
theorem setIntegral_mul_log_le_log_mul_setIntegral {p : ℝ → ℝ} {S : Set ℝ} {U : ℝ}
    (hp_nn : ∀ z ∈ S, 0 ≤ p z) (hp_le : ∀ z ∈ S, p z ≤ U) (hS : MeasurableSet S)
    (hp_int : IntegrableOn p S volume)
    (hp_ent : IntegrableOn (fun z ↦ p z * Real.log (p z)) S volume) :
    ∫ z in S, p z * Real.log (p z) ≤ Real.log U * ∫ z in S, p z := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on hp_ent (hp_int.const_mul (Real.log U)) hS fun z hz ↦ ?_
  rcases (hp_nn z hz).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [mul_comm (Real.log U)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hp_le z hz)) hpos.le

/-- Nonnegative-coefficient form of the differential-entropy tail bound: if `0 ≤ p z ≤ U` on `S`,
then `∫ z in S, p z * log(p z) ≤ max (log U) 0 * ∫ z in S, p z`. -/
theorem setIntegral_mul_log_le_of_le {p : ℝ → ℝ} {S : Set ℝ} {U : ℝ}
    (hp_nn : ∀ z ∈ S, 0 ≤ p z) (hp_le : ∀ z ∈ S, p z ≤ U) (hS : MeasurableSet S)
    (hp_int : IntegrableOn p S volume)
    (hp_ent : IntegrableOn (fun z ↦ p z * Real.log (p z)) S volume) :
    ∫ z in S, p z * Real.log (p z) ≤ max (Real.log U) 0 * ∫ z in S, p z :=
  (setIntegral_mul_log_le_log_mul_setIntegral hp_nn hp_le hS hp_int hp_ent).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (setIntegral_nonneg hS hp_nn))

/-- **High-frequency characteristic-function difference tail bound**: if `‖f ω‖ ≤ g ω` and
`‖h ω‖ ≤ g ω` for all `ω ≥ M`, where `g²` is integrable on `[M, ∞)`, then
`∫ ω in Set.Ici M, ‖f ω - h ω‖² ≤ 4 * ∫ ω in Set.Ici M, g ω ^ 2`. -/
theorem setIntegral_Ici_norm_sub_sq_le_four_mul {f h : ℝ → ℂ} {g : ℝ → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ici M)))
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ici M)))
    (hfg : ∀ ω ∈ Set.Ici M, ‖f ω‖ ≤ g ω) (hhg : ∀ ω ∈ Set.Ici M, ‖h ω‖ ≤ g ω)
    (hg_int : IntegrableOn (fun ω ↦ g ω ^ 2) (Set.Ici M) volume) :
    ∫ ω in Set.Ici M, ‖f ω - h ω‖ ^ 2 ≤ 4 * ∫ ω in Set.Ici M, g ω ^ 2 := by
  have hpoint : ∀ ω ∈ Set.Ici M, ‖f ω - h ω‖ ^ 2 ≤ 4 * g ω ^ 2 := fun ω hω ↦ by
    have h1 : ‖f ω - h ω‖ ≤ 2 * g ω := by linarith [norm_sub_le (f ω) (h ω), hfg ω hω, hhg ω hω]
    have h2 : ‖f ω - h ω‖ ^ 2 ≤ (2 * g ω) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hsub_int : IntegrableOn (fun ω ↦ ‖f ω - h ω‖ ^ 2) (Set.Ici M) volume := by
    refine (hg_int.const_mul 4).mono' ((hf_meas.sub hh_meas).norm.pow 2) ?_
    rw [eventually_iff_exists_mem]
    refine ⟨Set.Ici M, self_mem_ae_restrict measurableSet_Ici, fun ω hω ↦ ?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint ω hω
  rw [← integral_const_mul]
  exact setIntegral_mono_on hsub_int (hg_int.const_mul 4) measurableSet_Ici hpoint

end FourierPlancherelAndTails

section DeBruijnSmoothingAndDerivativeBounds

/-- The standardized location Fisher information
`J(P) = Var[id; P] * (locationFisherInfo P).toReal - 1` of a Borel measure `P` on `ℝ`. -/
noncomputable def standardizedFisherInfo (P : Measure ℝ) : ℝ :=
  Var[id; P] * (InformationTheory.locationFisherInfo P).toReal - 1

/-- Definitional unfolding of `standardizedFisherInfo`. -/
theorem standardizedFisherInfo_def (P : Measure ℝ) :
    standardizedFisherInfo P =
      Var[id; P] * (InformationTheory.locationFisherInfo P).toReal - 1 := rfl

/-- Pointwise evaluation of `standardizedFisherInfo P`. -/
@[simp, grind =]
theorem standardizedFisherInfo_apply (P : Measure ℝ) :
    standardizedFisherInfo P =
      Var[id; P] * (InformationTheory.locationFisherInfo P).toReal - 1 := rfl

/-- By the nonparametric location Cramér–Rao inequality, `0 ≤ standardizedFisherInfo P` whenever
`P` admits a Stein location score and finite second moment. -/
theorem standardizedFisherInfo_nonneg {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : InformationTheory.HasLocationScore P ρ) (h2 : MemLp id 2 P) :
    0 ≤ standardizedFisherInfo P := by
  rw [standardizedFisherInfo_def, mul_comm]
  linarith [hρ.one_le_locationFisherInfo_mul_variance h2]

/-- Integral representation of `standardizedFisherInfo P` as the variance-weighted $L^2(P)$
score defect `Var[id; P] * ∫ z, (ρ z - z / Var[id; P])² ∂P` for a centered measure `P`. -/
theorem standardizedFisherInfo_eq_integral_sq {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : InformationTheory.HasLocationScore P ρ) (h2 : MemLp id 2 P)
    (hmean : ∫ z, z ∂P = 0) :
    standardizedFisherInfo P =
      Var[id; P] * ∫ z, (ρ z - z / Var[id; P]) ^ 2 ∂P := by
  have hv_pos : 0 < Var[id; P] := hρ.variance_id_pos h2
  have hid := hρ.integral_sub_linear_sq_eq h2
  rw [hmean] at hid
  simp only [sub_zero] at hid
  rw [hid, standardizedFisherInfo_def, mul_sub, mul_inv_cancel₀ hv_pos.ne']

private lemma conv_gaussianReal_zero_toNNReal (P : Measure ℝ) [IsProbabilityMeasure P] :
    P ∗ gaussianReal 0 (0 : ℝ).toNNReal = P := by
  rw [Real.toNNReal_zero, Measure.conv_comm, gaussianReal_zero_var, Measure.dirac_conv,
    show (fun x : ℝ ↦ 0 + x) = id from funext zero_add, Measure.map_id]

/-- **De Bruijn differential-entropy growth bound under Gaussian smoothing**: for any probability
measure `P` on `ℝ` admitting a Stein location score `ρ ∈ L²(P)` with finite second moment and any
`τ ≥ 0`,
`(diffEntropy (P ∗ gaussianReal 0 τ.toNNReal)).toReal - (diffEntropy P).toReal ≤
  2⁻¹ * τ * (locationFisherInfo P).toReal`. -/
theorem toReal_diffEntropy_conv_gaussianReal_sub_le {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : InformationTheory.HasLocationScore P ρ) (h2 : MemLp id 2 P) {τ : ℝ} (hτ : 0 ≤ τ) :
    (InformationTheory.diffEntropy (P ∗ gaussianReal 0 τ.toNNReal)).toReal -
      (InformationTheory.diffEntropy P).toReal ≤
    2⁻¹ * τ * (InformationTheory.locationFisherInfo P).toReal := by
  let _ := hρ.isProbabilityMeasure
  set I := (InformationTheory.locationFisherInfo P).toReal
  let Φ : ℝ → ℝ := fun s ↦
    2⁻¹ * s * I - (InformationTheory.diffEntropy (P ∗ gaussianReal 0 s.toNNReal)).toReal
  have hΦ0 : Φ 0 = -(InformationTheory.diffEntropy P).toReal := by
    dsimp only [Φ]
    rw [conv_gaussianReal_zero_toNNReal P]; ring
  have hΦ_deriv {s : ℝ} (hs : 0 < s) :
      HasDerivAt Φ
        (2⁻¹ * (I -
          (InformationTheory.locationFisherInfo (P ∗ gaussianReal 0 s.toNNReal)).toReal)) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2⁻¹ * u * I) (2⁻¹ * I) s := by
      simpa [mul_assoc] using ((hasDerivAt_id s).const_mul (2⁻¹ : ℝ)).mul_const I
    exact (h1.sub (InformationTheory.hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 hs))
      |>.congr_deriv (by ring)
  have hΦ_cont0 : ContinuousWithinAt Φ (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0))
    have hlin : Tendsto (fun s : ℝ ↦ 2⁻¹ * s * I) (𝓝[>] 0) (𝓝 (2⁻¹ * 0 * I)) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
        |>.mono_left nhdsWithin_le_nhds
    have hdiff := hlin.sub (hρ.tendsto_toReal_diffEntropy_conv_gaussianReal h2)
    rw [hΦ0]
    simpa using hdiff
  have hmono : MonotoneOn Φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s hs ↦ ?_)
      (fun s hs ↦ (hΦ_deriv (by rwa [interior_Ici] at hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    · rcases (Set.mem_Ici.mp hs).eq_or_lt with rfl | hs_pos
      · exact hΦ_cont0
      · exact (hΦ_deriv hs_pos).continuousAt.continuousWithinAt
    · have hs_pos : 0 < s := by rwa [interior_Ici] at hs
      rw [(hΦ_deriv hs_pos).deriv]
      have hle :
          (InformationTheory.locationFisherInfo (P ∗ gaussianReal 0 s.toNNReal)).toReal ≤ I :=
        ENNReal.toReal_mono hρ.locationFisherInfo_ne_top
          (InformationTheory.locationFisherInfo_conv_le_left P _)
      linarith
  have h0τ : Φ 0 ≤ Φ τ := hmono (Set.mem_Ici.mpr le_rfl) hτ hτ
  rw [hΦ0] at h0τ; dsimp only [Φ] at h0τ; linarith

private lemma toReal_locationFisherInfo_conv_gaussianReal_le_add_div_sq
    {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : InformationTheory.HasLocationScore P ρ) {s : ℝ} (hs : 0 < s) :
    (InformationTheory.locationFisherInfo (P ∗ gaussianReal 0 s.toNNReal)).toReal ≤
      (1 + s)⁻¹ + ((InformationTheory.locationFisherInfo P).toReal - 1) / (1 + s) ^ 2 := by
  have hs_ne : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have hν := InformationTheory.hasLocationScore_gaussianReal 0 hs_ne
  have hdef := hρ.toReal_locationFisherInfo_conv_add_integral_sq hν
    (hρ.conv (gaussianReal 0 s.toNNReal)) (1 + s)⁻¹
  rw [InformationTheory.locationFisherInfo_gaussianReal, ENNReal.toReal_inv,
    ENNReal.coe_toReal, Real.coe_toNNReal _ hs.le] at hdef
  have h1s : 0 < 1 + s := by linarith
  have hrhs :
      ((1 + s)⁻¹) ^ 2 * (InformationTheory.locationFisherInfo P).toReal +
        (1 - (1 + s)⁻¹) ^ 2 * s⁻¹ =
      (1 + s)⁻¹ + ((InformationTheory.locationFisherInfo P).toReal - 1) / (1 + s) ^ 2 := by
    field_simp [hs.ne', h1s.ne']; ring
  have hint_nn :
      0 ≤ ∫ p, ((1 + s)⁻¹ * ρ p.1 + (1 - (1 + s)⁻¹) *
        InformationTheory.gaussianLocationScore 0 s.toNNReal p.2 -
        InformationTheory.convLocationScore hρ (gaussianReal 0 s.toNNReal) (p.1 + p.2)) ^ 2
        ∂(P.prod (gaussianReal 0 s.toNNReal)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

private lemma toReal_diffEntropy_conv_gaussianReal_sub_log_le
    {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : InformationTheory.HasLocationScore P ρ) (h2 : MemLp id 2 P) {τ : ℝ} (hτ : 0 ≤ τ) :
    (InformationTheory.diffEntropy (P ∗ gaussianReal 0 τ.toNNReal)).toReal -
      2⁻¹ * Real.log (1 + τ) - (InformationTheory.diffEntropy P).toReal ≤
    2⁻¹ * ((InformationTheory.locationFisherInfo P).toReal - 1) * (1 - (1 + τ)⁻¹) := by
  let _ := hρ.isProbabilityMeasure
  set I := (InformationTheory.locationFisherInfo P).toReal
  let Ψ : ℝ → ℝ := fun s ↦
    2⁻¹ * Real.log (1 + s) + 2⁻¹ * (I - 1) * (1 - (1 + s)⁻¹) -
      (InformationTheory.diffEntropy (P ∗ gaussianReal 0 s.toNNReal)).toReal
  have hΨ0 : Ψ 0 = -(InformationTheory.diffEntropy P).toReal := by
    dsimp only [Ψ]; rw [conv_gaussianReal_zero_toNNReal P]; simp
  have hΨ_deriv {s : ℝ} (hs : 0 < s) :
      HasDerivAt Ψ
        (2⁻¹ * ((1 + s)⁻¹ + (I - 1) / (1 + s) ^ 2 -
          (InformationTheory.locationFisherInfo (P ∗ gaussianReal 0 s.toNNReal)).toReal)) s := by
    have h1s : 0 < 1 + s := by linarith
    have hadd : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s := (hasDerivAt_id s).const_add 1
    have hlog : HasDerivAt (fun u : ℝ ↦ 2⁻¹ * Real.log (1 + u)) (2⁻¹ * (1 + s)⁻¹) s := by
      simpa [div_eq_inv_mul] using (hadd.log h1s.ne').const_mul (2⁻¹ : ℝ)
    have hinv : HasDerivAt (fun u : ℝ ↦ 1 - (1 + u)⁻¹) ((1 + s)⁻¹ ^ 2) s :=
      ((hadd.inv h1s.ne').const_sub 1).congr_deriv (by field_simp [h1s.ne'])
    have hrat : HasDerivAt (fun u : ℝ ↦ 2⁻¹ * (I - 1) * (1 - (1 + u)⁻¹))
        (2⁻¹ * ((I - 1) / (1 + s) ^ 2)) s :=
      (hinv.const_mul (2⁻¹ * (I - 1))).congr_deriv (by field_simp [h1s.ne'])
    exact ((hlog.add hrat).sub
      (InformationTheory.hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 hs)).congr_deriv
      (by ring)
  have hΨ_cont0 : ContinuousWithinAt Ψ (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 0))
    have h1 : ContinuousAt
        (fun s : ℝ ↦ 2⁻¹ * Real.log (1 + s) + 2⁻¹ * (I - 1) * (1 - (1 + s)⁻¹)) 0 := by
      have hne : (1 + (0 : ℝ)) ≠ 0 := by norm_num
      fun_prop (disch := exact hne)
    have hdiff := (h1.tendsto.mono_left nhdsWithin_le_nhds).sub
      (hρ.tendsto_toReal_diffEntropy_conv_gaussianReal h2)
    rw [hΨ0]; simpa using hdiff
  have hmono : MonotoneOn Ψ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s hs ↦ ?_)
      (fun s hs ↦ (hΨ_deriv (by rwa [interior_Ici] at hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    · rcases (Set.mem_Ici.mp hs).eq_or_lt with rfl | hs_pos
      · exact hΨ_cont0
      · exact (hΨ_deriv hs_pos).continuousAt.continuousWithinAt
    · have hs_pos : 0 < s := by rwa [interior_Ici] at hs
      rw [(hΨ_deriv hs_pos).deriv]
      linarith [toReal_locationFisherInfo_conv_gaussianReal_le_add_div_sq hρ hs_pos]
  have h0τ : Ψ 0 ≤ Ψ τ := hmono (Set.mem_Ici.mpr le_rfl) hτ hτ
  rw [hΨ0] at h0τ; dsimp only [Ψ] at h0τ; linarith

private lemma map_const_mul_conv_gaussianReal_eq (P : Measure ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (P.map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal =
      (P ∗ gaussianReal 0 (ε / (1 - ε)).toNNReal).map (fun z ↦ Real.sqrt (1 - ε) * z) := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
  set a := Real.sqrt (1 - ε)
  set τ := ε / (1 - ε)
  have hτ_pos : 0 < τ := div_pos hε.1 h1e
  have hg_map : (gaussianReal 0 τ.toNNReal).map (fun z ↦ a * z) = gaussianReal 0 ε.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [a, τ, Real.sq_sqrt h1e.le, Real.coe_toNNReal _ hτ_pos.le,
      Real.coe_toNNReal _ hε.1.le, mul_div_cancel₀ _ h1e.ne']
  rw [← hg_map, Measure.conv, Measure.conv,
    Measure.map_prod_map P (gaussianReal 0 τ.toNNReal) (by fun_prop) (by fun_prop),
    Measure.map_map measurable_add (by fun_prop), Measure.map_map (by fun_prop) measurable_add]
  congr 1; ext ⟨x, y⟩; dsimp [Prod.map]; ring

private lemma integral_sq_map_const_mul_conv_gaussianReal {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    MemLp id 2 ((P.map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal) ∧
      ∫ z, z ^ 2 ∂((P.map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal) =
        (1 - ε) * (∫ z, z ^ 2 ∂P) + ε := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
  have hmul_meas : Measurable (fun z : ℝ ↦ Real.sqrt (1 - ε) * z) := by fun_prop
  have hmap_lp : MemLp id 2 (P.map (fun z ↦ Real.sqrt (1 - ε) * z)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hmul_meas.aemeasurable]
    exact h2.const_mul (Real.sqrt (1 - ε))
  refine ⟨InformationTheory.memLp_id_two_conv_gaussianReal hmap_lp ε.toNNReal, ?_⟩
  set Q := P.map (fun z ↦ Real.sqrt (1 - ε) * z)
  have _ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hmul_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQ_sq : ∫ z, z ^ 2 ∂Q = (1 - ε) * ∫ z, z ^ 2 ∂P := by
    rw [integral_map hmul_meas.aemeasurable (f := fun z : ℝ ↦ z ^ 2)
      ((continuous_id.pow 2).aestronglyMeasurable)]
    simp_rw [mul_pow, Real.sq_sqrt h1e.le]; exact integral_const_mul (1 - ε) _
  rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun z : ℝ ↦ z ^ 2)
    ((continuous_id.pow 2).aestronglyMeasurable)]
  simp_rw [show ∀ p : ℝ × ℝ, (p.1 + p.2) ^ 2 =
    (p.1 ^ 2 * 1 + 1 * p.2 ^ 2) + 2 * (p.1 * p.2) from fun _ ↦ by ring]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * 1) (Q.prod (gaussianReal 0 ε.toNNReal)) :=
    hmap_lp.integrable_sq.mul_prod (integrable_const (1 : ℝ))
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.2 ^ 2)
      (Q.prod (gaussianReal 0 ε.toNNReal)) :=
    (integrable_const (1 : ℝ)).mul_prod
      ((memLp_id_gaussianReal' (μ := 0) (v := ε.toNNReal) 2 (by norm_num)).integrable_sq)
  have hcross : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (Q.prod (gaussianReal 0 ε.toNNReal)) :=
    (hmap_lp.integrable one_le_two).mul_prod
      ((memLp_id_gaussianReal' (μ := 0) (v := ε.toNNReal) 2 (by norm_num)).integrable one_le_two)
  have hadd1 := integral_add (h1.add h2_int) (hcross.const_mul 2)
  have hadd2 := integral_add h1 h2_int
  dsimp only [Pi.add_apply] at hadd1 hadd2
  have hg_sq : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 ε.toNNReal = ε := by
    have hv := InformationTheory.integral_sub_sq_eq_variance_add_sq
      (P := gaussianReal 0 ε.toNNReal) (memLp_id_gaussianReal 2) 0
    simpa [Real.coe_toNNReal _ hε.1.le] using hv
  rw [hadd1, hadd2, integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y ^ 2), integral_const_mul,
    integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
    integral_id_gaussianReal, hg_sq, hQ_sq]
  simp

private lemma toReal_klDiv_gaussianReal_zero_one_eq {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) (hbot : InformationTheory.diffEntropy P ≠ ⊥) :
    InformationTheory.klDiv P (gaussianReal 0 1) ≠ ∞ ∧
      (InformationTheory.klDiv P (gaussianReal 0 1)).toReal =
        -(InformationTheory.diffEntropy P).toReal +
          2⁻¹ * (∫ z, z ^ 2 ∂P) + 2⁻¹ * Real.log (2 * Real.pi) := by
  have htop : InformationTheory.diffEntropy P ≠ ⊤ :=
    InformationTheory.diffEntropy_ne_top_of_memLp_two h2
  have hbridge := InformationTheory.klDiv_gaussianReal_eq_neg_diffEntropy_add h2 0
    (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  simp only [NNReal.coe_one, mul_one, sub_zero] at hbridge
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_neg, ← EReal.coe_add] at hbridge
  have hne : InformationTheory.klDiv P (gaussianReal 0 1) ≠ ∞ := fun hinf ↦ by
    rw [hinf, EReal.coe_ennreal_top] at hbridge; exact EReal.coe_ne_top _ hbridge.symm
  refine ⟨hne, ?_⟩
  rw [← EReal.coe_ennreal_toReal hne, EReal.coe_eq_coe_iff] at hbridge; linarith

/-- **General Ornstein–Uhlenbeck relative-entropy smoothing bound**: for any probability measure `P`
on `ℝ` admitting a Stein location score `ρ ∈ L²(P)` with finite second moment and any `ε ∈ (0, 1)`,
the relative-entropy decrease under smoothing
`P̃_ε = (P.map (z ↦ √(1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal` satisfies
`(klDiv P (gaussianReal 0 1)).toReal - (klDiv P̃_ε (gaussianReal 0 1)).toReal ≤
  2⁻¹ * ε * ((locationFisherInfo P).toReal - 1) + 2⁻¹ * ε * ((∫ z, z ^ 2 ∂P) - 1)`. -/
theorem klDiv_sub_klDiv_smoothed_le {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : InformationTheory.HasLocationScore P ρ) (h2 : MemLp id 2 P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (InformationTheory.klDiv P (gaussianReal 0 1)).toReal -
      (InformationTheory.klDiv
        ((P.map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal)
        (gaussianReal 0 1)).toReal ≤
    2⁻¹ * ε * ((InformationTheory.locationFisherInfo P).toReal - 1) +
      2⁻¹ * ε * ((∫ z, z ^ 2 ∂P) - 1) := by
  let _ := hρ.isProbabilityMeasure
  have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
  set a := Real.sqrt (1 - ε); have ha_pos : 0 < a := Real.sqrt_pos.mpr h1e
  set τ := ε / (1 - ε); have hτ_pos : 0 < τ := div_pos hε.1 h1e
  let P_sm := (P.map (fun z ↦ a * z)) ∗ gaussianReal 0 ε.toNNReal
  have _ : IsProbabilityMeasure (P.map (fun z ↦ a * z)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure P_sm := inferInstance
  obtain ⟨h2_sm, hsq_sm⟩ := integral_sq_map_const_mul_conv_gaussianReal h2 hε
  have hent_sm_eq :
      InformationTheory.diffEntropy P_sm =
        ((InformationTheory.diffEntropy (P ∗ gaussianReal 0 τ.toNNReal)).toReal +
          2⁻¹ * Real.log (1 - ε) : ℝ) := by
    dsimp only [P_sm]
    rw [map_const_mul_conv_gaussianReal_eq P hε,
      InformationTheory.diffEntropy_map_const_mul ha_pos.ne',
      InformationTheory.diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy h2 hτ_pos,
      abs_of_pos ha_pos, Real.log_sqrt h1e.le, div_eq_inv_mul, ← EReal.coe_add, EReal.toReal_coe]
  have hent_sm_ne_bot : InformationTheory.diffEntropy P_sm ≠ ⊥ :=
    hent_sm_eq ▸ EReal.coe_ne_bot _
  have hent_sm_toReal :
      (InformationTheory.diffEntropy P_sm).toReal =
        (InformationTheory.diffEntropy (P ∗ gaussianReal 0 τ.toNNReal)).toReal +
          2⁻¹ * Real.log (1 - ε) := by rw [hent_sm_eq, EReal.toReal_coe]
  have hkl_P := (toReal_klDiv_gaussianReal_zero_one_eq h2 (hρ.diffEntropy_ne_bot h2)).2
  have hkl_sm := (toReal_klDiv_gaussianReal_zero_one_eq h2_sm hent_sm_ne_bot).2
  have h1τ : 1 + τ = (1 - ε)⁻¹ := by dsimp only [τ]; field_simp [h1e.ne']; ring
  have hlog_τ : 2⁻¹ * Real.log (1 + τ) = -(2⁻¹ * Real.log (1 - ε)) := by
    rw [h1τ, Real.log_inv]; ring
  have hrat_τ : 1 - (1 + τ)⁻¹ = ε := by rw [h1τ, inv_inv]; ring
  have hdebruijn := toReal_diffEntropy_conv_gaussianReal_sub_log_le hρ h2 hτ_pos.le
  rw [hlog_τ, hrat_τ] at hdebruijn; dsimp only [P_sm, a] at hkl_sm hent_sm_toReal; linarith

/-- **Barron's standardized Fisher-information relative-entropy smoothing bound**: for a centered,
unit-variance probability measure `P` admitting a Stein location score `ρ ∈ L²(P)` and any
`ε ∈ (0, 1)`,
`(klDiv P (gaussianReal 0 1)).toReal - (klDiv P̃_ε (gaussianReal 0 1)).toReal ≤
  2⁻¹ * ε * standardizedFisherInfo P`. -/
theorem klDiv_sub_klDiv_smoothed_le_standardizedFisherInfo {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : InformationTheory.HasLocationScore P ρ) (h2 : MemLp id 2 P)
    (hmean : ∫ z, z ∂P = 0) (hvar : Var[id; P] = 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (InformationTheory.klDiv P (gaussianReal 0 1)).toReal -
      (InformationTheory.klDiv
        ((P.map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal)
        (gaussianReal 0 1)).toReal ≤
    2⁻¹ * ε * standardizedFisherInfo P := by
  let _ := hρ.isProbabilityMeasure
  have hsq : ∫ z, z ^ 2 ∂P = 1 := by
    have hv := InformationTheory.integral_sub_sq_eq_variance_add_sq h2 0
    rw [hmean, hvar] at hv; simpa using hv
  have hbound := klDiv_sub_klDiv_smoothed_le hρ h2 hε
  rw [hsq] at hbound; rw [standardizedFisherInfo_def, hvar, one_mul]; linarith

/-- Relative-entropy smoothing bound under an upper bound `(locationFisherInfo P).toReal ≤ I₀` and
unit second moment `∫ z, z² ∂P = 1`: for any `ε ∈ (0, 1)`,
`(klDiv P (gaussianReal 0 1)).toReal - (klDiv P̃_ε (gaussianReal 0 1)).toReal ≤ 2⁻¹ * ε * I₀`. -/
theorem klDiv_sub_klDiv_smoothed_le_of_fisherInfo_le {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : InformationTheory.HasLocationScore P ρ) (h2 : MemLp id 2 P)
    {I₀ : ℝ} (hI : (InformationTheory.locationFisherInfo P).toReal ≤ I₀)
    (hsq : ∫ z, z ^ 2 ∂P = 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (InformationTheory.klDiv P (gaussianReal 0 1)).toReal -
      (InformationTheory.klDiv
        ((P.map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal)
        (gaussianReal 0 1)).toReal ≤
    2⁻¹ * ε * I₀ := by
  have hbound := klDiv_sub_klDiv_smoothed_le hρ h2 hε
  rw [hsq] at hbound
  have h1 : (InformationTheory.locationFisherInfo P).toReal - 1 ≤ I₀ := by linarith
  nlinarith [hε.1]

/-- **Un-smoothed relative-entropy convergence from smoothed convergence under uniform Fisher
information**: if a sequence of probability measures `P n` on `ℝ` eventually admits Stein location
scores with `(locationFisherInfo (P n)).toReal ≤ I₀`, has second moments converging to `1`, and has
Ornstein–Uhlenbeck smoothed relative entropies converging to `0` for every `ε ∈ (0, 1)`, then
`(klDiv (P n) (gaussianReal 0 1)).toReal → 0` as `n → ∞`. -/
theorem tendsto_klDiv_zero_of_smoothed_of_locationFisherInfo_le
    {P : ℕ → Measure ℝ} {I₀ : ℝ}
    (hscore : ∀ᶠ n in atTop,
      (∃ ρ : Lp ℝ 2 (P n), InformationTheory.HasLocationScore (P n) ρ) ∧
      MemLp id 2 (P n) ∧ (InformationTheory.locationFisherInfo (P n)).toReal ≤ I₀)
    (hmom : Tendsto (fun n ↦ ∫ z, z ^ 2 ∂(P n)) atTop (𝓝 1))
    (hsm : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦
        (InformationTheory.klDiv
          (((P n).map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal)
          (gaussianReal 0 1)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (InformationTheory.klDiv (P n) (gaussianReal 0 1)).toReal)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  set M := max I₀ 0 + 1; have hM_pos : 0 < M := by dsimp only [M]; positivity
  set ε := min (2⁻¹ : ℝ) (δ / (2 * M))
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hδ (by positivity))
  have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt⟩
  have hεM : 2⁻¹ * ε * I₀ ≤ δ / 4 := by
    have h1 : ε ≤ δ / (2 * M) := min_le_right _ _
    have h2 : I₀ ≤ M := (le_max_left I₀ 0).trans (by dsimp only [M]; linarith)
    have h3 : 2⁻¹ * ε * I₀ ≤ 2⁻¹ * (δ / (2 * M)) * M := by
      calc 2⁻¹ * ε * I₀ ≤ 2⁻¹ * ε * M := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 2⁻¹ * (δ / (2 * M)) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hM_pos.le
    have h4 : 2⁻¹ * (δ / (2 * M)) * M = δ / 4 := by field_simp [hM_pos.ne']; ring
    linarith
  have hmom_ev : ∀ᶠ n in atTop, 2⁻¹ * ε * ((∫ z, z ^ 2 ∂(P n)) - 1) < δ / 4 := by
    have hlim : Tendsto (fun n ↦ 2⁻¹ * ε * ((∫ z, z ^ 2 ∂(P n)) - 1)) atTop (𝓝 0) := by
      simpa using (hmom.sub_const 1).const_mul (2⁻¹ * ε)
    exact hlim.eventually (gt_mem_nhds (by positivity))
  have hsm_ev : ∀ᶠ n in atTop,
      (InformationTheory.klDiv
        (((P n).map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal)
        (gaussianReal 0 1)).toReal < δ / 4 :=
    (hsm ε hε_mem).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hscore, hmom_ev, hsm_ev] with n ⟨⟨ρ, hρ⟩, h2, hI⟩ hmn hsn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hbound := klDiv_sub_klDiv_smoothed_le hρ h2 hε_mem
  have hI_le : 2⁻¹ * ε * ((InformationTheory.locationFisherInfo (P n)).toReal - 1) ≤
      2⁻¹ * ε * I₀ := by nlinarith [hε_pos]
  linarith

/-- Pointwise squared-translation bound for a nonnegative differentiable density `p` with
`|deriv p z| ≤ R`: for `h ≥ 0`, `(p (z + h) - p z)² ≤ R * h * (p (z + h) + p z)`. -/
theorem sq_sub_le_mul_add_of_abs_deriv_le {p : ℝ → ℝ} {R h : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_diff : Differentiable ℝ p)
    (hderiv : ∀ z, |deriv p z| ≤ R) (hh : 0 ≤ h) (z : ℝ) :
    (p (z + h) - p z) ^ 2 ≤ R * h * (p (z + h) + p z) := by
  have hmvt : |p (z + h) - p z| ≤ R * h := by
    have hnorm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hp_diff x).hasDerivAt.hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hderiv x)
      (Set.mem_univ z) (Set.mem_univ (z + h))
    simpa [Real.norm_eq_abs, abs_of_nonneg hh] using hnorm
  have hsum : |p (z + h) - p z| ≤ p (z + h) + p z :=
    abs_le.mpr ⟨by linarith [hp_nn (z + h), hp_nn z], by linarith [hp_nn (z + h), hp_nn z]⟩
  calc (p (z + h) - p z) ^ 2
      = |p (z + h) - p z| * |p (z + h) - p z| := by rw [← sq, sq_abs]
    _ ≤ (R * h) * (p (z + h) + p z) :=
        mul_le_mul hmvt hsum (abs_nonneg _)
          (mul_nonneg ((abs_nonneg (deriv p 0)).trans (hderiv 0)) hh)

/-- **Uniform density supremum bound under a bounded derivative**: if `p : ℝ → ℝ` is a
differentiable probability density with `|deriv p z| ≤ R` and `R > 0`, then `p z ≤ √R` for all
`z ∈ ℝ`. -/
theorem density_le_sqrt_of_abs_deriv_le {p : ℝ → ℝ} {R : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_mass : ∫ z, p z = 1)
    (hp_diff : Differentiable ℝ p) (hR : 0 < R) (hderiv : ∀ z, |deriv p z| ≤ R) (z : ℝ) :
    p z ≤ Real.sqrt R := by
  set δ := p z / R
  have hδ_nn : 0 ≤ δ := div_nonneg (hp_nn z) hR.le
  have hmvt (y : ℝ) : p z - R * |y - z| ≤ p y := by
    have hnorm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hp_diff x).hasDerivAt.hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hderiv x)
      (Set.mem_univ y) (Set.mem_univ z)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm z y] at hnorm
    linarith [(abs_le.mp hnorm).2]
  have hint_sub : IntegrableOn (fun y ↦ p z - R * |y - z|) (Set.Icc (z - δ) (z + δ)) volume :=
    (Continuous.integrableOn_Icc (by fun_prop))
  have htri_le : ∫ y in Set.Icc (z - δ) (z + δ), (p z - R * |y - z|) ≤ 1 := by
    calc ∫ y in Set.Icc (z - δ) (z + δ), (p z - R * |y - z|)
        ≤ ∫ y in Set.Icc (z - δ) (z + δ), p y :=
          setIntegral_mono_on hint_sub hp_int.integrableOn measurableSet_Icc fun y _ ↦ hmvt y
      _ ≤ ∫ y : ℝ, p y := setIntegral_le_integral hp_int (ae_of_all _ hp_nn)
      _ = 1 := hp_mass
  have hleft : ∫ y in (z - δ)..z, (p z - R * (z - y)) = (p z) ^ 2 / (2 * R) := by
    have hderiv_l : ∀ y ∈ Set.uIcc (z - δ) z,
        HasDerivAt (fun u ↦ (p z - R * z) * u + (R / 2) * u ^ 2) (p z - R * (z - y)) y :=
      fun y _ ↦ (((hasDerivAt_id y).const_mul (p z - R * z)).add
        (((hasDerivAt_id y).pow 2).const_mul (R / 2))).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_l
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [δ]; field_simp [hR.ne']; ring
  have hright : ∫ y in z..(z + δ), (p z - R * (y - z)) = (p z) ^ 2 / (2 * R) := by
    have hderiv_r : ∀ y ∈ Set.uIcc z (z + δ),
        HasDerivAt (fun u ↦ (p z + R * z) * u - (R / 2) * u ^ 2) (p z - R * (y - z)) y :=
      fun y _ ↦ (((hasDerivAt_id y).const_mul (p z + R * z)).sub
        (((hasDerivAt_id y).pow 2).const_mul (R / 2))).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [δ]; field_simp [hR.ne']; ring
  have hsplit : ∫ y in Set.Icc (z - δ) (z + δ), (p z - R * |y - z|) = (p z) ^ 2 / R := by
    have hle1 : z - δ ≤ z := by linarith
    have hle2 : z ≤ z + δ := by linarith
    have hle12 : z - δ ≤ z + δ := by linarith
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hle12,
      ← intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) (z - δ) z)
        (Continuous.intervalIntegrable (by fun_prop) z (z + δ))]
    have hcongr1 :
        (∫ y in (z - δ)..z, (p z - R * |y - z|)) = ∫ y in (z - δ)..z, (p z - R * (z - y)) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hle1] at hy; rw [abs_of_nonpos (by linarith [hy.2]), neg_sub]
    have hcongr2 :
        (∫ y in z..(z + δ), (p z - R * |y - z|)) = ∫ y in z..(z + δ), (p z - R * (y - z)) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hle2] at hy; rw [abs_of_nonneg (by linarith [hy.1])]
    rw [hcongr1, hcongr2, hleft, hright]; ring
  rw [hsplit, div_le_one hR] at htri_le; rw [← Real.sqrt_sq (hp_nn z)]
  exact Real.sqrt_le_sqrt htri_le

/-- Linear upper bound corollary `p z ≤ max R 1` for a differentiable probability density with
`|deriv p z| ≤ R` (`R > 0`). -/
theorem density_le_max_of_abs_deriv_le {p : ℝ → ℝ} {R : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_mass : ∫ z, p z = 1)
    (hp_diff : Differentiable ℝ p) (hR : 0 < R) (hderiv : ∀ z, |deriv p z| ≤ R) (z : ℝ) :
    p z ≤ max R 1 := by
  refine (density_le_sqrt_of_abs_deriv_le hp_nn hp_int hp_mass hp_diff hR hderiv z).trans ?_
  have hsq : R ≤ (max R 1) ^ 2 := by nlinarith [le_max_left R 1, le_max_right R 1]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma memLp_two_of_abs_deriv_le {p : ℝ → ℝ} {R : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_mass : ∫ z, p z = 1)
    (hp_diff : Differentiable ℝ p) (hR : 0 < R) (hderiv : ∀ z, |deriv p z| ≤ R) :
    MemLp p 2 volume := by
  rw [memLp_two_iff_integrable_sq hp_int.aestronglyMeasurable]
  refine (hp_int.const_mul (Real.sqrt R)).mono'
    (hp_diff.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (density_le_sqrt_of_abs_deriv_le hp_nn hp_int hp_mass hp_diff hR hderiv z) (hp_nn z)

/-- **$L^2$ modulus-of-continuity bound for a bounded-derivative probability density**: if `p` is a
differentiable probability density with `|deriv p z| ≤ R` (`R > 0`), then for all `h ≥ 0`,
`∫ z, (p (z + h) - p z)² ≤ 2 * R * h`. -/
theorem integral_sq_translate_sub_le {p : ℝ → ℝ} {R h : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_mass : ∫ z, p z = 1)
    (hp_diff : Differentiable ℝ p) (hR : 0 < R) (hderiv : ∀ z, |deriv p z| ≤ R) (hh : 0 ≤ h) :
    ∫ z : ℝ, (p (z + h) - p z) ^ 2 ≤ 2 * R * h := by
  have hp_lp : MemLp p 2 volume := memLp_two_of_abs_deriv_le hp_nn hp_int hp_mass hp_diff hR hderiv
  have hmp : MeasurePreserving (fun z : ℝ ↦ z + h) volume volume :=
    MeasureTheory.measurePreserving_add_right volume h
  have hp_shift_int : Integrable (fun z ↦ p (z + h)) volume :=
    hmp.integrable_comp_of_integrable hp_int
  have hsub_sq : Integrable (fun z ↦ (p (z + h) - p z) ^ 2) volume :=
    ((hp_lp.comp_measurePreserving hmp).sub hp_lp).integrable_sq
  have hrhs_int : Integrable (fun z ↦ R * h * (p (z + h) + p z)) volume :=
    (hp_shift_int.add hp_int).const_mul (R * h)
  calc ∫ z : ℝ, (p (z + h) - p z) ^ 2
      ≤ ∫ z : ℝ, R * h * (p (z + h) + p z) :=
        integral_mono hsub_sq hrhs_int (sq_sub_le_mul_add_of_abs_deriv_le hp_nn hp_diff hderiv hh)
    _ = R * h * ((∫ z : ℝ, p (z + h)) + ∫ z : ℝ, p z) := by
        rw [integral_const_mul, integral_add hp_shift_int hp_int]
    _ = 2 * R * h := by rw [integral_add_right_eq_self p h, hp_mass]; ring

private lemma fourier_translate_sub_norm_sq {p : ℝ → ℝ}
    (hp_int : Integrable p volume) (h ω : ℝ) :
    ‖𝓕 (fun z : ℝ ↦ ((p (z + h) - p z : ℝ) : ℂ)) ω‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2 := by
  have hmp : MeasurePreserving (fun z : ℝ ↦ z + h) volume volume :=
    MeasureTheory.measurePreserving_add_right volume h
  have hp_shift_int : Integrable (fun z : ℝ ↦ (p (z + h) : ℂ)) volume :=
    (hmp.integrable_comp_of_integrable hp_int).ofReal
  have hfour_sub :
      𝓕 (fun z : ℝ ↦ ((p (z + h) - p z : ℝ) : ℂ)) ω =
        𝓕 (fun z : ℝ ↦ (p (z + h) : ℂ)) ω - densityCharFun p ω := by
    simp_rw [Complex.ofReal_sub]; exact congrFun (hp_shift_int.fourier_sub hp_int.ofReal) ω
  have hfour_shift :
      𝓕 (fun z : ℝ ↦ (p (z + h) : ℂ)) ω =
        Complex.exp (↑(2 * Real.pi * h * ω) * Complex.I) * densityCharFun p ω := by
    rw [← densityCharFun_apply (fun z ↦ p (z + h)) ω,
      densityCharFun_eq_integral, densityCharFun_eq_integral]
    have hrew :
        (fun z : ℝ ↦ Complex.exp (↑(-2 * Real.pi * z * ω) * Complex.I) * (p (z + h) : ℂ)) =
          fun z : ℝ ↦ Complex.exp (↑(2 * Real.pi * h * ω) * Complex.I) *
            (Complex.exp (↑(-2 * Real.pi * (z + h) * ω) * Complex.I) * (p (z + h) : ℂ)) := by
      ext z; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hrew, integral_const_mul,
      integral_add_right_eq_self
        (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * ω) * Complex.I) * (p u : ℂ)) h]
  rw [hfour_sub, hfour_shift, ← sub_one_mul, norm_mul, mul_pow]; congr 1
  set θ := 2 * Real.pi * h * ω
  have hcexp : Complex.exp (↑θ * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hcexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I (Real.cos θ - 1) (Real.sin θ)]
  linarith [Real.cos_sq_add_sin_sq θ]

private lemma setIntegral_Ici_one_sub_cos_mul_norm_densityCharFun_sq_le {p : ℝ → ℝ} {R : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_mass : ∫ z, p z = 1)
    (hp_diff : Differentiable ℝ p) (hR : 0 < R) (hderiv : ∀ z, |deriv p z| ≤ R)
    {h : ℝ} (hh : 0 ≤ h) (M : ℝ) :
    ∫ ω in Set.Ici M,
        (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2 ≤ R * h := by
  have hp_lp : MemLp p 2 volume := memLp_two_of_abs_deriv_le hp_nn hp_int hp_mass hp_diff hR hderiv
  have hmp : MeasurePreserving (fun z : ℝ ↦ z + h) volume volume :=
    MeasureTheory.measurePreserving_add_right volume h
  have hsub_int : Integrable (fun z ↦ p (z + h) - p z) volume :=
    (hmp.integrable_comp_of_integrable hp_int).sub hp_int
  have hsub_lp : MemLp (fun z ↦ p (z + h) - p z) 2 volume :=
    (hp_lp.comp_measurePreserving hmp).sub hp_lp
  have hfour_mem : MemLp (𝓕 (fun z : ℝ ↦ ((p (z + h) - p z : ℝ) : ℂ))) 2 volume :=
    hsub_int.ofReal.memLp_fourier_two (memLp_ofReal_two hsub_lp)
  have hint_full :
      Integrable
        (fun ω ↦ 2 * (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hfour_mem.aestronglyMeasurable).mp hfour_mem).congr
      (ae_of_all _ (fourier_translate_sub_norm_sq hp_int h))
  have hplanch :
      ∫ ω : ℝ, 2 * (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2 ≤ 2 * R * h := by
    rw [← integral_congr_ae (ae_of_all _ (fourier_translate_sub_norm_sq hp_int h)),
      ← integral_sq_eq_integral_norm_fourier_sq hsub_int hsub_lp]
    exact integral_sq_translate_sub_le hp_nn hp_int hp_mass hp_diff hR hderiv hh
  have hrest :
      ∫ ω in Set.Ici M,
          2 * (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2 ≤ 2 * R * h :=
    (setIntegral_le_integral hint_full (ae_of_all _ fun ω ↦
      mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _)))
        (sq_nonneg _))).trans hplanch
  have hrest' :
      2 * ∫ ω in Set.Ici M,
          (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2 ≤ 2 * R * h := by
    rw [← integral_const_mul]; simpa only [mul_assoc] using hrest
  linarith

private lemma setIntegral_Ioc_one_sub_cos_ge {M ω : ℝ} (hM : 0 < M) (hω : M ≤ ω) :
    (4 * M)⁻¹ ≤ ∫ h in Set.Ioc (0 : ℝ) (2 * M)⁻¹, (1 - Real.cos (2 * Real.pi * h * ω)) := by
  set L := (2 * M)⁻¹
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hω_pos : 0 < ω := hM.trans_le hω
  have h2πω : 0 < 2 * Real.pi * ω := by positivity
  rw [← intervalIntegral.integral_of_le hL_pos.le]
  have hftc : ∀ h ∈ Set.uIcc 0 L,
      HasDerivAt (fun u ↦ u - Real.sin (2 * Real.pi * u * ω) / (2 * Real.pi * ω))
        (1 - Real.cos (2 * Real.pi * h * ω)) h := fun h _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u * ω) (2 * Real.pi * ω) h := by
      simpa [mul_assoc] using ((hasDerivAt_id h).const_mul (2 * Real.pi)).mul_const ω
    exact (hasDerivAt_id h).sub ((hlin.sin.div_const (2 * Real.pi * ω)).congr_deriv
      (mul_div_cancel_right₀ _ h2πω.ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    (Continuous.intervalIntegrable (by fun_prop) 0 L)]
  simp only [mul_zero, zero_mul, Real.sin_zero, zero_div, sub_zero]
  have hsin_le : Real.sin (2 * Real.pi * L * ω) / (2 * Real.pi * ω) ≤ L / 2 := by
    rw [div_le_iff₀ h2πω]
    have h1 : Real.sin (2 * Real.pi * L * ω) ≤ 1 := Real.sin_le_one _
    have h2 : 1 ≤ L / 2 * (2 * Real.pi * ω) := by
      have hLM : L * M = 2⁻¹ := by dsimp only [L]; field_simp [hM.ne']
      have hprod : L * M * 2 ≤ L * ω * Real.pi :=
        mul_le_mul (mul_le_mul_of_nonneg_left hω hL_pos.le) Real.two_le_pi
          zero_le_two (by positivity)
      linarith
    exact h1.trans h2
  have hL_half : L / 2 = (4 * M)⁻¹ := by dsimp only [L]; ring
  linarith

/-- **$O(1 / M)$ high-frequency characteristic-function tail bound for a bounded-derivative
probability density**: if `p : ℝ → ℝ` is a differentiable probability density with
`|deriv p z| ≤ R` (`R > 0`), then for every `M > 0`,
`∫ ω in Set.Ici M, ‖densityCharFun p ω‖² ≤ R / (2 * M)`. -/
theorem setIntegral_Ici_norm_densityCharFun_sq_le_div {p : ℝ → ℝ} {R M : ℝ}
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_mass : ∫ z, p z = 1)
    (hp_diff : Differentiable ℝ p) (hR : 0 < R) (hderiv : ∀ z, |deriv p z| ≤ R) (hM : 0 < M) :
    ∫ ω in Set.Ici M, ‖densityCharFun p ω‖ ^ 2 ≤ R / (2 * M) := by
  have hp_lp : MemLp p 2 volume := memLp_two_of_abs_deriv_le hp_nn hp_int hp_mass hp_diff hR hderiv
  have hchar_mem : MemLp (densityCharFun p) 2 volume :=
    hp_int.ofReal.memLp_fourier_two (memLp_ofReal_two hp_lp)
  have hchar_sq : Integrable (fun ω ↦ ‖densityCharFun p ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hchar_mem.aestronglyMeasurable).mp hchar_mem
  set L := (2 * M)⁻¹
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let μ_h := volume.restrict (Set.Ioc 0 L); let μ_ω := volume.restrict (Set.Ici M)
  have _ : IsFiniteMeasure μ_h :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hchar_cont : Continuous (densityCharFun p) := hp_int.ofReal.continuous_fourier
  have hprod_int :
      Integrable
        (fun q : ℝ × ℝ ↦ (1 - Real.cos (2 * Real.pi * q.1 * q.2)) * ‖densityCharFun p q.2‖ ^ 2)
        (μ_h.prod μ_ω) := by
    refine ((integrable_const (2 : ℝ)).mul_prod hchar_sq.integrableOn).mono'
      (by fun_prop : Continuous (fun q : ℝ × ℝ ↦
        (1 - Real.cos (2 * Real.pi * q.1 * q.2)) * ‖densityCharFun p q.2‖ ^ 2)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have h1 : 0 ≤ 1 - Real.cos (2 * Real.pi * q.1 * q.2) := sub_nonneg.mpr (Real.cos_le_one _)
    have h2 : 1 - Real.cos (2 * Real.pi * q.1 * q.2) ≤ 2 := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * q.1 * q.2)]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hfub := integral_prod_symm
    (fun q : ℝ × ℝ ↦ (1 - Real.cos (2 * Real.pi * q.1 * q.2)) * ‖densityCharFun p q.2‖ ^ 2)
    hprod_int
  have hrhs_le :
      (∫ h, ∫ ω, (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2 ∂μ_ω ∂μ_h) ≤
        R * L ^ 2 / 2 := by
    have hRh_int : Integrable (fun h : ℝ ↦ R * h) μ_h :=
      (Continuous.intervalIntegrable (by fun_prop) 0 L).1
    have hmono :
        (∫ h, ∫ ω, (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2 ∂μ_ω ∂μ_h) ≤
          ∫ h, R * h ∂μ_h :=
      setIntegral_mono_on hprod_int.integral_prod_left hRh_int measurableSet_Ioc fun h hh ↦
        setIntegral_Ici_one_sub_cos_mul_norm_densityCharFun_sq_le
          hp_nn hp_int hp_mass hp_diff hR hderiv hh.1.le M
    have hRh_eval : ∫ h, R * h ∂μ_h = R * L ^ 2 / 2 := by
      dsimp only [μ_h]; rw [← intervalIntegral.integral_of_le hL_pos.le]
      have hftc : ∀ h ∈ Set.uIcc 0 L, HasDerivAt (fun u : ℝ ↦ R * u ^ 2 / 2) (R * h) h :=
        fun h _ ↦ ((((hasDerivAt_id h).pow 2).const_mul R).div_const 2).congr_deriv (by simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
        (Continuous.intervalIntegrable (by fun_prop) 0 L)]; ring
    exact hmono.trans_eq hRh_eval
  have hlhs_ge :
      (4 * M)⁻¹ * (∫ ω, ‖densityCharFun p ω‖ ^ 2 ∂μ_ω) ≤
        ∫ ω, ∫ h, (1 - Real.cos (2 * Real.pi * h * ω)) * ‖densityCharFun p ω‖ ^ 2 ∂μ_h ∂μ_ω := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hchar_sq.integrableOn.const_mul (4 * M)⁻¹)
      hprod_int.integral_prod_right measurableSet_Ici fun ω hω ↦ ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (setIntegral_Ioc_one_sub_cos_ge hM hω) (sq_nonneg _)
  have hcomb : (4 * M)⁻¹ * (∫ ω in Set.Ici M, ‖densityCharFun p ω‖ ^ 2) ≤ R * L ^ 2 / 2 :=
    ((hlhs_ge.trans_eq hfub.symm).trans_eq (integral_prod _ hprod_int)).trans hrhs_le
  have h4M_pos : 0 < (4 * M)⁻¹ := by positivity
  rw [← le_div_iff₀' h4M_pos] at hcomb
  refine hcomb.trans_eq ?_; dsimp only [L]; field_simp [hM.ne']; ring

end DeBruijnSmoothingAndDerivativeBounds

end Papers.arxiv_2605_07107
