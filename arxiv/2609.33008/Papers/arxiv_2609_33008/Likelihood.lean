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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_33008.Defs

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.MeasureTheory.Integral.StrongLogConcave.Covariance
import PaperLib.Probability.LogSobolev.BakryEmery
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Moments.Covariance

/-!
# Likelihood Identities, Constrained MLE, Divergences, and Moment Preliminaries

This module formalizes the foundational observation-model, likelihood, estimation, testing, and
moment results from `arXiv:2609.33008` (Sections 2 and 4, Appendix A):

* **Observation law, density, and Bayes posterior**: probability normalization of `noiseLaw`,
  `obsLaw`, and `posteriorLaw`; product-coupling representation `obsLaw P lam = (P.prod
  (stdGaussian _)).map ...`; Lebesgue density presentation `obsLaw P lam = volume.withDensity
  (ENNReal.ofReal ∘ obsDensity P lam)`; and finiteness of all posterior moments of `‖x - y‖`.
* **Tweedie–Miyasawa identity**: `bayesDenoiser P σ y - y = σ ^ 2 • ∇ log p_{σ⁻²}(y)`.
* **Score and monotonicity identities**: exact formulas for
  `∂_λ ℓ(λ | y)` and `∂_λ D_λ(y) = -(1/2) Var_{q_λ(· | y)}(‖X - y‖^2) ≤ 0`, continuity of
  `ℓ(λ | y)`, and antitonicity of `λ ↦ D_λ(y)` on `(0, ∞)`.
* **Constrained MLE measurability, optimality, and risk bounds**: existence, interval membership,
  Borel measurability, and optimality of `mleEstimator`, plus boundedness of MSE and minimax risk
  by `precisionWidth lamMin lamMax ^ 2`.
* **Divergence comparisons and two-point lower bounds**: Pinsker and
  `χ²`-TV bounds, two-point minimax lower bounds, `klDiv_multivariateGaussian_iso_ne_top`, and
  closed-form isotropic Gaussian KL.
* **Radial variance identity**: exact mean and variance for
  `‖Y - m‖^2` under `obsLaw P lam`.
* **Strong log-concavity moment bounds**: directional covariance
  bound `Var_P(⟪X, v⟫) ≤ ‖v‖^2 / α`, radial second-moment bound `E_P‖X - μ_P‖^2 ≤ d / α`, and
  radial variance bound `Var_P(‖X - μ_P‖^2) ≤ 4d / α^2` via Bakry–Émery Poincaré and
  Brascamp–Lieb inequalities.

## Source correspondence

* `arXiv:2609.33008`, `sections/02_background.tex`, `appendix/01_preliminaries.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_33008

open Filter InformationTheory MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set
  Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Nat

/-! ### 1. Observation law, density, and posterior integrability -/

section ObservationAndPosterior

/-- For every `lam : ℝ`, the noise law `noiseLaw d lam` is a probability measure. -/
instance isProbabilityMeasure_noiseLaw (d : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (noiseLaw d lam) := by
  rw [noiseLaw_def]; infer_instance

/-- For any probability measure `P` and `lam : ℝ`, `obsLaw P lam` is a probability measure. -/
instance isProbabilityMeasure_obsLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (lam : ℝ) :
    IsProbabilityMeasure (obsLaw P lam) := by
  rw [obsLaw_def]; infer_instance

/-- For `0 < lam`, `noiseLaw d lam` is the pushforward of `stdGaussian` by `√(lam⁻¹) • ·`. -/
theorem noiseLaw_eq_map_stdGaussian {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    noiseLaw d lam =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ Real.sqrt lam⁻¹ • z) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one 0 (Real.sqrt lam⁻¹)
  rw [ProbabilityTheory.multivariateGaussian_zero_one, Real.sq_sqrt (inv_pos.mpr hlam).le] at h
  simpa only [noiseLaw_def, zero_add, smul_zero] using h.symm

/-- For `0 < lam`, `obsLaw P lam` is the pushforward of `P.prod (stdGaussian _)` under
`(x, z) ↦ x + √(lam⁻¹) • z`. -/
theorem obsLaw_eq_map_prod {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 < lam) :
    obsLaw P lam =
      (P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ p.1 + Real.sqrt lam⁻¹ • p.2) := by
  rw [obsLaw_def, noiseLaw_eq_map_stdGaussian hlam, Measure.conv]
  have hm := Measure.map_prod_map P
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) measurable_id
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt lam⁻¹ • z)
  rw [Measure.map_id] at hm
  rw [hm, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- For `0 < lam`, `noiseLaw d lam` has the explicit isotropic Gaussian Lebesgue density. -/
theorem noiseLaw_eq_withDensity {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    noiseLaw d lam =
      volume.withDensity fun z : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
          Real.exp (-(lam / 2) * ‖z‖ ^ 2)) := by
  have hS : (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hlam)
  rw [noiseLaw_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
  refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  congr 1
  have hdet : (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).det = lam⁻¹ ^ d := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv : (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, one_mul])
  have hcoeff : (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
      (lam⁻¹ ^ d) ^ (-(1 : ℝ) / 2) = (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) := by
    rw [Fintype.card_fin, ← Real.rpow_natCast lam⁻¹ d, ← Real.rpow_mul (inv_pos.mpr hlam).le,
      Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, neg_div, Real.rpow_neg (by positivity),
      Real.div_rpow hlam.le (by positivity),
      show -((d : ℝ) * (-(1 : ℝ) / 2)) = (d : ℝ) / 2 by ring, mul_comm, ← div_eq_mul_inv]
  have hquad : ⟪z - 0, (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (z - 0)⟫ =
      lam * ‖z‖ ^ 2 := by
    rw [sub_zero, map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hdet, hinv, hcoeff, hquad]
  congr 2; ring

private lemma rpow_nat_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ n * Real.exp (-a * t ^ 2) ≤ 1 + (n ! : ℝ) / a ^ n := by
  have hpow_le : t ^ n ≤ 1 + t ^ (2 * n) := by
    rcases le_total t 1 with ht1 | ht1
    · exact (pow_le_one₀ ht ht1).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ ht1 (by omega)).trans (le_add_of_nonneg_left zero_le_one)
  have h2n : t ^ (2 * n) * Real.exp (-a * t ^ 2) ≤ (n ! : ℝ) / a ^ n := by
    have hn : (0 : ℝ) < n ! := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmul := mul_le_mul_of_nonneg_right
      (Real.pow_div_factorial_le_exp (a * t ^ 2) (by positivity) n) hn.le
    rw [div_mul_cancel₀ _ hn.ne', mul_pow, ← pow_mul, mul_comm (Real.exp _) _] at hmul
    refine (le_div_iff₀' (pow_pos ha n)).mpr ?_
    calc a ^ n * (t ^ (2 * n) * Real.exp (-a * t ^ 2))
        = (a ^ n * t ^ (2 * n)) * Real.exp (-a * t ^ 2) := by ring
      _ ≤ ((n ! : ℝ) * Real.exp (a * t ^ 2)) * Real.exp (-a * t ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (n ! : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  calc t ^ n * Real.exp (-a * t ^ 2)
      ≤ (1 + t ^ (2 * n)) * Real.exp (-a * t ^ 2) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = Real.exp (-a * t ^ 2) + t ^ (2 * n) * Real.exp (-a * t ^ 2) := by ring
    _ ≤ 1 + (n ! : ℝ) / a ^ n :=
        add_le_add (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) h2n

private lemma posteriorKernel_nonneg {d : ℕ} (lam : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ posteriorKernel lam y x := by rw [posteriorKernel_apply]; exact (Real.exp_pos _).le

private lemma posteriorKernel_pos {d : ℕ} (lam : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    0 < posteriorKernel lam y x := by rw [posteriorKernel_apply]; exact Real.exp_pos _

private lemma posteriorKernel_le_one {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y x : EuclideanSpace ℝ (Fin d)) : posteriorKernel lam y x ≤ 1 := by
  rw [posteriorKernel_apply, Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x - y‖]

private lemma integrable_posteriorKernel {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (posteriorKernel lam y) P := by
  refine Integrable.of_bound (by simp_rw [funext (posteriorKernel_apply lam y)]; fun_prop :
    Continuous (posteriorKernel lam y)).aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (posteriorKernel_nonneg lam y x)]
  exact posteriorKernel_le_one hlam y x

/-- Nonnegativity of `posteriorPartition P lam y` for all `P, lam, y`. -/
theorem posteriorPartition_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ posteriorPartition P lam y := by
  rw [posteriorPartition_def]; exact integral_nonneg fun x ↦ (Real.exp_pos _).le

/-- Strict positivity of `posteriorPartition P lam y` for `0 ≤ lam` and probability `P`. -/
theorem posteriorPartition_pos {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin d)) :
    0 < posteriorPartition P lam y := by
  refine lt_of_le_of_ne (posteriorPartition_nonneg P lam y) fun h0 ↦ ?_
  have hzero : ∫ x, posteriorKernel lam y x ∂P = 0 := by
    simpa only [posteriorPartition_def, posteriorKernel_apply] using h0.symm
  obtain ⟨x, hx⟩ := ((integral_eq_zero_iff_of_nonneg (posteriorKernel_nonneg lam y)
    (integrable_posteriorKernel P hlam y)).mp hzero).exists
  exact (posteriorKernel_pos lam y x).ne' hx

/-- Upper bound `posteriorPartition P lam y ≤ 1` for `0 ≤ lam` and probability measure `P`. -/
theorem posteriorPartition_le_one {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin d)) :
    posteriorPartition P lam y ≤ 1 := by
  rw [posteriorPartition_def]
  calc ∫ x, Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) ∂P
      ≤ ∫ _x, (1 : ℝ) ∂P :=
        integral_mono (by simpa only [← posteriorKernel_apply] using
          integrable_posteriorKernel P hlam y) (integrable_const 1) fun x ↦ by
          simpa only [← posteriorKernel_apply] using posteriorKernel_le_one hlam y x
    _ = 1 := by simp

/-- Continuity of `y ↦ posteriorPartition P lam y` for `0 ≤ lam` and probability `P`. -/
theorem continuous_posteriorPartition {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (posteriorPartition P lam) := by
  simp_rw [funext (posteriorPartition_def P lam)]
  refine continuous_of_dominated (F := fun y x ↦ Real.exp (-(lam / 2) * ‖x - y‖ ^ 2))
    (bound := fun _ ↦ (1 : ℝ)) (fun y ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun y ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa only [← posteriorKernel_apply] using posteriorKernel_le_one hlam y x)
    (integrable_const 1) (.of_forall fun _ ↦ by fun_prop)

/-- Nonnegativity of `obsDensity P lam y` for `0 ≤ lam`. -/
theorem obsDensity_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) {lam : ℝ}
    (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ obsDensity P lam y := by
  rw [obsDensity_apply]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (posteriorPartition_nonneg P lam y)

/-- Strict positivity of `obsDensity P lam y` for `0 < lam` and probability measure `P`. -/
theorem obsDensity_pos {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    0 < obsDensity P lam y := by
  rw [obsDensity_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (posteriorPartition_pos P hlam.le y)

/-- Continuity of `y ↦ obsDensity P lam y` for `0 ≤ lam` and probability measure `P`. -/
theorem continuous_obsDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (obsDensity P lam) := by
  simp_rw [funext (obsDensity_apply P lam)]
  exact continuous_const.mul (continuous_posteriorPartition P hlam)

/-- For `0 < lam` and probability measure `P`, `obsLaw P lam` equals `volume` with density
`obsDensity P lam`. -/
theorem obsLaw_eq_withDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    obsLaw P lam = volume.withDensity fun y ↦ ENNReal.ofReal (obsDensity P lam y) := by
  let E := EuclideanSpace ℝ (Fin d)
  set c : ℝ := (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2)
  set g : E → ℝ := fun z ↦ c * Real.exp (-(lam / 2) * ‖z‖ ^ 2)
  have hg_meas : Measurable fun z ↦ ENNReal.ofReal (g z) :=
    (by simp only [g]; fun_prop : Continuous g).measurable.ennreal_ofReal
  rw [obsLaw_def, noiseLaw_eq_withDensity hlam]
  refine Measure.ext fun s hs ↦ ?_
  rw [← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  have hinner : ∀ x : E,
      (∫⁻ z : E, s.indicator (1 : E → ℝ≥0∞) (x + z) ∂volume.withDensity
        fun z ↦ ENNReal.ofReal (g z)) =
      ∫⁻ y : E, ENNReal.ofReal (g (y - x)) * s.indicator (1 : E → ℝ≥0∞) y ∂volume := by
    intro x
    rw [lintegral_withDensity_eq_lintegral_mul _ hg_meas
      (g := fun z ↦ s.indicator (1 : E → ℝ≥0∞) (x + z))
      ((measurable_one.indicator hs).comp (measurable_const_add x))]
    have hshift :
        (fun z ↦ ENNReal.ofReal (g z) * s.indicator (1 : E → ℝ≥0∞) (x + z)) =
        fun z ↦ (fun y ↦ ENNReal.ofReal (g (y - x)) * s.indicator (1 : E → ℝ≥0∞) y) (x + z) :=
      funext fun z ↦ by dsimp only; rw [add_sub_cancel_left]
    simp only [Pi.mul_apply]
    rw [hshift, lintegral_add_left_eq_self
      (fun y ↦ ENNReal.ofReal (g (y - x)) * s.indicator (1 : E → ℝ≥0∞) y) x]
  rw [lintegral_congr hinner]
  have hmeas_prod : Measurable fun p : E × E ↦
      ENNReal.ofReal (g (p.2 - p.1)) * s.indicator (1 : E → ℝ≥0∞) p.2 :=
    (hg_meas.comp (measurable_snd.sub measurable_fst)).mul
      ((measurable_one.indicator hs).comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    have hint_g : Integrable (fun x ↦ g (y - x)) P := by
      rw [show (fun x ↦ g (y - x)) = fun x ↦ c * posteriorKernel lam y x from
        funext fun x ↦ by simp only [g, posteriorKernel_apply, norm_sub_rev]]
      exact (integrable_posteriorKernel P hlam.le y).const_mul c
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun x ↦ by
      simp only [g]; positivity)]
    congr 1
    rw [obsDensity_apply, posteriorPartition_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by simp only [g, c, norm_sub_rev])
  · simp [Set.indicator_of_notMem hy]

/-- For `0 < lam` and probability measure `P`, `obsDensity P lam` is Lebesgue integrable. -/
theorem integrable_obsDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    Integrable (obsDensity P lam) volume := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (continuous_obsDensity P hlam.le).aestronglyMeasurable
    (.of_forall (obsDensity_nonneg P hlam.le))).mp ?_
  rw [show (∫⁻ y, ENNReal.ofReal (obsDensity P lam y) ∂volume) = obsLaw P lam univ by
    rw [obsLaw_eq_withDensity P hlam, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ],
    measure_univ]
  exact ENNReal.one_ne_top

/-- For `0 < lam` and probability measure `P`, `obsDensity P lam` integrates to `1`. -/
theorem integral_obsDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, obsDensity P lam y ∂volume = 1 := by
  have huniv : ∫⁻ y, ENNReal.ofReal (obsDensity P lam y) ∂volume = 1 := by
    have hm := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ univ)
      (obsLaw_eq_withDensity P hlam)
    simpa [withDensity_apply _ MeasurableSet.univ] using hm.symm
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_obsDensity P hlam)
    (.of_forall (obsDensity_nonneg P hlam.le))
  rw [huniv] at h; exact ENNReal.ofReal_eq_one.mp h

/-- For `0 < lam` and probability measure `P`, `obsLaw P lam` is absolutely continuous with
respect to Lebesgue measure. -/
theorem obsLaw_absolutelyContinuous_volume {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    obsLaw P lam ≪ volume := by
  rw [obsLaw_eq_withDensity P hlam]; exact withDensity_absolutelyContinuous _ _

/-- The Radon–Nikodym derivative of `obsLaw P lam` with respect to `volume` equals
`ENNReal.ofReal ∘ obsDensity P lam` Lebesgue-almost everywhere. -/
theorem rnDeriv_obsLaw_volume {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    (obsLaw P lam).rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (obsDensity P lam y) := by
  rw [obsLaw_eq_withDensity P hlam]
  exact Measure.rnDeriv_withDensity volume
    (continuous_obsDensity P hlam.le).measurable.ennreal_ofReal

private lemma measurable_ofReal_posteriorDensity {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x ↦
      ENNReal.ofReal ((posteriorPartition P lam y)⁻¹ * posteriorKernel lam y x) :=
  (by simp_rw [funext (posteriorKernel_apply lam y)]; fun_prop :
    Continuous fun x ↦
      (posteriorPartition P lam y)⁻¹ * posteriorKernel lam y x).measurable.ennreal_ofReal

/-- For `0 ≤ lam`, probability measure `P`, and `y`, `posteriorLaw P lam y` is a probability
measure. -/
theorem isProbabilityMeasure_posteriorLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (posteriorLaw P lam y) := by
  constructor
  have hZ := posteriorPartition_pos P hlam y
  have hint := (integrable_posteriorKernel P hlam y).const_mul (posteriorPartition P lam y)⁻¹
  rw [posteriorLaw_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦
      mul_nonneg (inv_nonneg.mpr hZ.le) (posteriorKernel_nonneg lam y x)),
    integral_const_mul]
  simp_rw [posteriorKernel_apply]
  rw [← posteriorPartition_def, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- Integration against `posteriorLaw P lam y` expressed via `P` and `posteriorKernel`. -/
theorem integral_posteriorLaw {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, f x ∂(posteriorLaw P lam y) =
      (posteriorPartition P lam y)⁻¹ • ∫ x, posteriorKernel lam y x • f x ∂P := by
  have hZ := posteriorPartition_pos P hlam y
  rw [posteriorLaw_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_posteriorDensity P lam y) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have htoReal : ∀ x,
      (ENNReal.ofReal ((posteriorPartition P lam y)⁻¹ * posteriorKernel lam y x)).toReal • f x =
      (posteriorPartition P lam y)⁻¹ • (posteriorKernel lam y x • f x) := fun x ↦ by
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZ.le)
      (posteriorKernel_nonneg lam y x)), smul_smul]
  simp_rw [htoReal, integral_smul]

/-- For `0 < lam`, every polynomial-weighted posterior kernel `‖x - y‖ ^ n * posteriorKernel`
is `P`-integrable. -/
theorem integrable_norm_sub_pow_posteriorKernel {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x - y‖ ^ n * posteriorKernel lam y x) P := by
  have hcont : Continuous fun x ↦ ‖x - y‖ ^ n * posteriorKernel lam y x := by
    simp_rw [funext (posteriorKernel_apply lam y)]; fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (1 + (n ! : ℝ) / (lam / 2) ^ n) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) n)
    (posteriorKernel_nonneg lam y x)), posteriorKernel_apply]
  exact rpow_nat_mul_exp_neg_mul_sq_le (half_pos hlam) n (norm_nonneg _)

/-- For `0 < lam`, `‖x - y‖ ^ n` is integrable under `posteriorLaw P lam y` for all `n : ℕ`. -/
theorem integrable_norm_sub_pow_posteriorLaw {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x - y‖ ^ n) (posteriorLaw P lam y) := by
  rw [posteriorLaw_def, integrable_withDensity_iff (measurable_ofReal_posteriorDensity P lam y)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hZ := posteriorPartition_pos P hlam.le y
  have heq :
      (fun x ↦ ‖x - y‖ ^ n * (ENNReal.ofReal ((posteriorPartition P lam y)⁻¹ *
        posteriorKernel lam y x)).toReal) =
      fun x ↦ (posteriorPartition P lam y)⁻¹ * (‖x - y‖ ^ n * posteriorKernel lam y x) := by
    ext x
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZ.le)
      (posteriorKernel_nonneg lam y x))]
    ring
  rw [heq]
  exact (integrable_norm_sub_pow_posteriorKernel P hlam n y).const_mul _

end ObservationAndPosterior

/-! ### 2. Tweedie–Miyasawa identity -/

section TweedieMiyasawa

/-- Fréchet derivative of `z ↦ posteriorPartition P lam z` for `0 < lam`. -/
private lemma hasGradientAt_posteriorPartition {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (posteriorPartition P lam)
      (lam • ∫ x, posteriorKernel lam y x • (x - y) ∂P) y := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → E → ℝ := fun z x ↦ Real.exp (-(lam / 2) * ‖x - z‖ ^ 2)
  let F' : E → E → E →L[ℝ] ℝ := fun z x ↦
    InnerProductSpace.toDual ℝ E ((lam * Real.exp (-(lam / 2) * ‖x - z‖ ^ 2)) • (x - z))
  let B : ℝ := lam * (1 + (1 ! : ℝ) / (lam / 2) ^ 1)
  have hdiff : ∀ x z : E, HasFDerivAt (fun w ↦ F w x) (F' z x) z := fun x z ↦
    ((((hasFDerivAt_id z).const_sub x).norm_sq.const_mul
      (-(lam / 2))).exp.congr_of_eventuallyEq (.of_forall fun w ↦ by
        dsimp only [F]
        exact congrArg (fun u : E ↦ Real.exp (-(lam / 2) * ‖u‖ ^ 2))
          (by ext i; rfl))).congr_fderiv
      (by ext v; simp [F', InnerProductSpace.toDual_apply_apply, smul_eq_mul]; ring)
  have hbound : ∀ (x z : E), ‖F' z x‖ ≤ B := fun x z ↦ by
    dsimp [F']
    rw [LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    simpa only [pow_one, mul_comm (Real.exp _)] using
      rpow_nat_mul_exp_neg_mul_sq_le (half_pos hlam) 1 (norm_nonneg (x - z))
  have hF_meas : ∀ᶠ z in 𝓝 y, AEStronglyMeasurable (F z) P :=
    .of_forall fun z ↦ (by fun_prop : Continuous (F z)).aestronglyMeasurable
  have hF_int : Integrable (F y) P := by
    convert integrable_posteriorKernel P hlam.le y using 1
    ext x; simp [F, posteriorKernel_apply]
  have hF'_meas : AEStronglyMeasurable (F' y) P :=
    ((InnerProductSpace.toDual ℝ E).continuous.comp (((continuous_const.mul
      (Real.continuous_exp.comp (by fun_prop))).smul
        (continuous_id.sub continuous_const)))).aestronglyMeasurable
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
    hF'_meas (.of_forall fun x z _ ↦ hbound x z) (integrable_const B)
    (.of_forall fun x z _ ↦ hdiff x z)
  have hint_vec : Integrable (fun x : E ↦ (lam * posteriorKernel lam y x) • (x - y)) P := by
    refine ((integrable_norm_sub_pow_posteriorKernel P hlam 1 y).const_mul lam).mono' ?_
      (.of_forall fun x ↦ ?_)
    · exact (by simp_rw [funext (posteriorKernel_apply lam y)]; fun_prop :
        Continuous fun x : E ↦ (lam * posteriorKernel lam y x) • (x - y)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam.le (posteriorKernel_nonneg lam y x)),
        pow_one]
      exact le_of_eq (by ring)
  have hcomm : (∫ x : E, F' y x ∂P) =
      InnerProductSpace.toDual ℝ E (lam • ∫ x : E, posteriorKernel lam y x • (x - y) ∂P) := by
    have hF'eq : (fun x : E ↦ F' y x) =
        fun x ↦ (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
          ((lam * posteriorKernel lam y x) • (x - y)) := by
      ext x v; simp [F', posteriorKernel_apply]
    rw [hF'eq, ContinuousLinearMap.integral_comp_comm _ hint_vec]
    refine congrArg (InnerProductSpace.toDual ℝ E) ?_
    simp_rw [← smul_smul]
    exact integral_smul lam _
  rw [hasGradientAt_iff_hasFDerivAt, ← hcomm]
  simpa only [funext (posteriorPartition_def P lam)] using hmain

/-- **Tweedie–Miyasawa identity**: for any probability prior `P`, `0 < σ`, and `y`,
`f_σ^⋆(y) - y = σ^2 • ∇ log p_{σ⁻²}(y)`. -/
theorem bayesDenoiser_sub_eq_sq_smul_gradient_log_obsDensity {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin d)) :
    bayesDenoiser P σ y - y =
      (σ ^ 2) • gradient (fun z ↦ Real.log (obsDensity P (σ ^ (-2 : ℝ)) z)) y := by
  set lam : ℝ := σ ^ (-2 : ℝ)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hσ (-2 : ℝ)
  set c : ℝ := (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hobs_fd : HasFDerivAt (obsDensity P lam) (InnerProductSpace.toDual ℝ _
      (c • (lam • ∫ x, posteriorKernel lam y x • (x - y) ∂P))) y := by
    have h1 := (hasGradientAt_posteriorPartition P hlam y).hasFDerivAt.const_mul c
    rw [show (fun z ↦ c * posteriorPartition P lam z) = obsDensity P lam from
      funext fun z ↦ (obsDensity_apply P lam z).symm] at h1
    simpa only [map_smul] using h1
  have hlog_grad : HasGradientAt (fun z ↦ Real.log (obsDensity P lam z))
      (lam • ((posteriorPartition P lam y)⁻¹ •
        ∫ x, posteriorKernel lam y x • (x - y) ∂P)) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hobs_fd.log (obsDensity_pos P hlam y).ne' using 1
    rw [obsDensity_apply, show (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) = c from rfl, mul_inv,
      map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp [hc.ne']
  have hpost_sub :
      (posteriorPartition P lam y)⁻¹ • ∫ x, posteriorKernel lam y x • (x - y) ∂P =
        bayesDenoiser P σ y - y := by
    rw [← integral_posteriorLaw P hlam.le y (fun x ↦ x - y)]
    have _ : IsProbabilityMeasure (posteriorLaw P lam y) :=
      isProbabilityMeasure_posteriorLaw P hlam.le y
    have hint_sub : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - y)
        (posteriorLaw P lam y) :=
      (integrable_norm_sub_pow_posteriorLaw P hlam 1 y).mono'
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x - y).aestronglyMeasurable
        (.of_forall fun x ↦ by simp)
    have hint_id : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (posteriorLaw P lam y) := by
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ x) = fun x ↦ (x - y) + y from
        funext fun x ↦ by simp]
      exact hint_sub.add (integrable_const y)
    rw [integral_sub hint_id (integrable_const y), integral_const, probReal_univ, one_smul,
      bayesDenoiser_def]
  rw [hpost_sub] at hlog_grad
  rw [hlog_grad.gradient, smul_smul, show σ ^ 2 * lam = 1 by
    dsimp [lam]; rw [show σ ^ 2 = σ ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hσ,
      add_neg_cancel, Real.rpow_zero], one_smul]

end TweedieMiyasawa

/-! ### 3. Score and monotonicity identities (`lem:score-monotonicity`) -/

section ScoreAndMonotonicity

private lemma hasDerivAt_integral_pow_mul_posteriorKernel {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun u ↦ ∫ x, ‖x - y‖ ^ n * posteriorKernel u y x ∂P)
      (-(2⁻¹) * ∫ x, ‖x - y‖ ^ (n + 2) * posteriorKernel lam y x ∂P) lam := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ ‖x - y‖ ^ n * Real.exp (-(u / 2) * ‖x - y‖ ^ 2)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ -(2⁻¹) * (‖x - y‖ ^ (n + 2) * Real.exp (-(u / 2) * ‖x - y‖ ^ 2))
  have hF_deriv : ∀ (x : EuclideanSpace ℝ (Fin d)) (u : ℝ),
      HasDerivAt (fun t ↦ F t x) (F' u x) u := fun x u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t / 2) * ‖x - y‖ ^ 2) (-(2⁻¹) * ‖x - y‖ ^ 2) u := by
      convert (((hasDerivAt_id u).const_mul (-(2⁻¹))).mul_const (‖x - y‖ ^ 2)) using 1
      · ext t; dsimp; ring
      · ring
    convert h1.exp.const_mul (‖x - y‖ ^ n) using 1
    simp only [F', pow_add]; ring
  have hF_int : Integrable (F lam) P := by
    convert integrable_norm_sub_pow_posteriorKernel P hlam n y using 1
    ext x; simp [F, posteriorKernel_apply]
  have h_bound : ∀ᵐ x ∂P, ∀ u ∈ Set.Ioi (lam / 2),
      ‖F' u x‖ ≤ 2⁻¹ * (‖x - y‖ ^ (n + 2) * posteriorKernel (lam / 2) y x) := by
    refine .of_forall fun x u hu ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le),
      posteriorKernel_apply]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (pow_nonneg (norm_nonneg _) _)) (by positivity)
    have hu' : lam / 2 ≤ u := hu.le
    nlinarith [sq_nonneg ‖x - y‖]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (half_lt_self hlam))
    (.of_forall fun u ↦ (by fun_prop : Continuous (F u)).aestronglyMeasurable) hF_int
    (by fun_prop : Continuous (F' lam)).aestronglyMeasurable h_bound
    ((integrable_norm_sub_pow_posteriorKernel P (half_pos hlam) (n + 2) y).const_mul _)
    (.of_forall fun x u _ ↦ hF_deriv x u)).2
  rw [show (fun x ↦ F' lam x) = fun x ↦ -(2⁻¹) * (‖x - y‖ ^ (n + 2) * posteriorKernel lam y x)
    from funext fun x ↦ by simp only [F', posteriorKernel_apply], integral_const_mul] at hmain
  convert hmain using 1
  ext u; simp [F, posteriorKernel_apply]

/-- Differentiability of `lam ↦ posteriorPartition P lam y` on `(0, ∞)`. -/
theorem hasDerivAt_posteriorPartition {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun u ↦ posteriorPartition P u y)
      (-(2⁻¹) * posteriorPartition P lam y * posteriorQuadError P lam y) lam := by
  have h0 := hasDerivAt_integral_pow_mul_posteriorKernel P hlam 0 y
  have hZ := posteriorPartition_pos P hlam.le y
  have heq : (-(2⁻¹) * ∫ x, ‖x - y‖ ^ (0 + 2) * posteriorKernel lam y x ∂P) =
      -(2⁻¹) * posteriorPartition P lam y * posteriorQuadError P lam y := by
    rw [posteriorQuadError_def, integral_posteriorLaw P hlam.le y (fun x ↦ ‖x - y‖ ^ 2),
      show (∫ x, ‖x - y‖ ^ (0 + 2) * posteriorKernel lam y x ∂P) =
        ∫ x, posteriorKernel lam y x * ‖x - y‖ ^ 2 ∂P from
        integral_congr_ae (.of_forall fun x ↦ by ring)]
    simp only [smul_eq_mul]
    field_simp [hZ.ne']
  rw [heq] at h0
  convert h0 using 1
  ext u; simp [posteriorPartition_def, posteriorKernel_apply]

/-- Score identity:
`HasDerivAt (fun u ↦ negLogLikelihood P u y) (2⁻¹ * (-(d : ℝ) / lam + D_λ(y))) lam`. -/
theorem hasDerivAt_negLogLikelihood {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun u ↦ negLogLikelihood P u y)
      (2⁻¹ * (-(d : ℝ) / lam + posteriorQuadError P lam y)) lam := by
  have hc_pos : 0 < lam / (2 * Real.pi) := by positivity
  have hZ_pos : 0 < posteriorPartition P lam y := posteriorPartition_pos P hlam.le y
  have hpow : HasDerivAt (fun u : ℝ ↦ (u / (2 * Real.pi)) ^ ((d : ℝ) / 2))
      (((d : ℝ) / 2) * (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2 - 1) * (2 * Real.pi)⁻¹) lam := by
    have hlin : HasDerivAt (fun u : ℝ ↦ u / (2 * Real.pi)) (2 * Real.pi)⁻¹ lam := by
      simpa only [id_eq, one_div] using (hasDerivAt_id lam).div_const (2 * Real.pi)
    convert hlin.rpow_const (Or.inl hc_pos.ne') using 1; ring
  have hobs : HasDerivAt (fun u ↦ obsDensity P u y)
      ((((d : ℝ) / 2) * (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2 - 1) * (2 * Real.pi)⁻¹) *
        posteriorPartition P lam y +
        (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
          (-(2⁻¹) * posteriorPartition P lam y * posteriorQuadError P lam y)) lam := by
    convert hpow.mul (hasDerivAt_posteriorPartition P hlam y) using 1
    ext u; exact obsDensity_apply P u y
  have hneg : HasDerivAt (fun u ↦ -Real.log (obsDensity P u y))
      (-((((d : ℝ) / 2 * (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2 - 1) * (2 * Real.pi)⁻¹) *
          posteriorPartition P lam y + (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
            (-(2⁻¹) * posteriorPartition P lam y * posteriorQuadError P lam y)) /
          obsDensity P lam y)) lam := by
    convert (hobs.log (obsDensity_pos P hlam y).ne').neg using 1
  rw [show -((((d : ℝ) / 2 * (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2 - 1) * (2 * Real.pi)⁻¹) *
          posteriorPartition P lam y + (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
            (-(2⁻¹) * posteriorPartition P lam y * posteriorQuadError P lam y)) /
          obsDensity P lam y) =
        2⁻¹ * (-(d : ℝ) / lam + posteriorQuadError P lam y) by
    rw [obsDensity_apply, show (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) =
        (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2 - 1) * (lam / (2 * Real.pi)) by
      rw [← Real.rpow_add_one hc_pos.ne', sub_add_cancel]]
    have hp1 : (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2 - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hc_pos _).ne'
    field_simp [hZ_pos.ne', hp1, hlam.ne', Real.pi_ne_zero]; ring] at hneg
  simpa only [funext (fun u ↦ negLogLikelihood_apply P u y)] using hneg

/-- Score identity in `deriv` form:
`2 * deriv (fun u ↦ negLogLikelihood P u y) lam = -(d : ℝ) / lam + posteriorQuadError P lam y`. -/
theorem two_mul_deriv_negLogLikelihood {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    2 * deriv (fun u ↦ negLogLikelihood P u y) lam =
      -(d : ℝ) / lam + posteriorQuadError P lam y := by
  rw [(hasDerivAt_negLogLikelihood P hlam y).deriv]; ring

/-- Derivative of `lam ↦ posteriorQuadError P lam y`:
`HasDerivAt (fun u ↦ posteriorQuadError P u y) (-(2⁻¹) * Var_{q_λ(·|y)}(‖X - y‖^2)) lam`. -/
theorem hasDerivAt_posteriorQuadError {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun u ↦ posteriorQuadError P u y)
      (-(2⁻¹) * variance (fun x ↦ ‖x - y‖ ^ 2) (posteriorLaw P lam y)) lam := by
  let N : ℝ → ℝ := fun u ↦ ∫ x, ‖x - y‖ ^ 2 * posteriorKernel u y x ∂P
  have hN_deriv := hasDerivAt_integral_pow_mul_posteriorKernel P hlam 2 y
  have hZ_pos := posteriorPartition_pos P hlam.le y
  have hquot := hN_deriv.div (hasDerivAt_posteriorPartition P hlam y) hZ_pos.ne'
  have _ : IsProbabilityMeasure (posteriorLaw P lam y) :=
    isProbabilityMeasure_posteriorLaw P hlam.le y
  have hmem2 : MemLp (fun x ↦ ‖x - y‖ ^ 2) 2 (posteriorLaw P lam y) := by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x - y‖ ^ 2).aestronglyMeasurable).mpr ?_
    simpa only [show ∀ x : EuclideanSpace ℝ (Fin d), (‖x - y‖ ^ 2) ^ 2 = ‖x - y‖ ^ 4 from
      fun x ↦ by ring] using integrable_norm_sub_pow_posteriorLaw P hlam 4 y
  have hvar_eq : variance (fun x ↦ ‖x - y‖ ^ 2) (posteriorLaw P lam y) =
      (posteriorPartition P lam y)⁻¹ * ∫ x, ‖x - y‖ ^ 4 * posteriorKernel lam y x ∂P -
        posteriorQuadError P lam y ^ 2 := by
    rw [variance_eq_sub hmem2]
    congr 1
    · have hsq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ((fun z ↦ ‖z - y‖ ^ 2) ^ 2) x) =
          fun x ↦ ‖x - y‖ ^ 4 := funext fun x ↦ by dsimp; ring
      rw [hsq, integral_posteriorLaw P hlam.le y (fun x ↦ ‖x - y‖ ^ 4), smul_eq_mul]
      congr 1; exact integral_congr_ae (.of_forall fun x ↦ by ring)
    · rw [posteriorQuadError_def]
  have hD_eq : ∀ u : ℝ, 0 ≤ u → N u / posteriorPartition P u y = posteriorQuadError P u y :=
    fun u hu ↦ by
      rw [posteriorQuadError_def, integral_posteriorLaw P hu y (fun x ↦ ‖x - y‖ ^ 2),
        smul_eq_mul, div_eq_inv_mul]
      congr 2; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hev : (fun u ↦ N u / posteriorPartition P u y) =ᶠ[𝓝 lam]
      fun u ↦ posteriorQuadError P u y := by
    filter_upwards [Ioi_mem_nhds hlam] with u hu; exact hD_eq u hu.le
  rw [show ((-(2⁻¹) * ∫ x, ‖x - y‖ ^ (2 + 2) * posteriorKernel lam y x ∂P) *
          posteriorPartition P lam y -
        N lam * (-(2⁻¹) * posteriorPartition P lam y * posteriorQuadError P lam y)) /
          posteriorPartition P lam y ^ 2 =
        -(2⁻¹) * variance (fun x ↦ ‖x - y‖ ^ 2) (posteriorLaw P lam y) by
    have hN_lam : N lam = posteriorPartition P lam y * posteriorQuadError P lam y := by
      have := hD_eq lam hlam.le; field_simp [hZ_pos.ne'] at this ⊢; exact this
    rw [hvar_eq, hN_lam]; field_simp [hZ_pos.ne']; ring] at hquot
  exact hquot.congr_of_eventuallyEq hev.symm

/-- Monotonicity: `lam ↦ posteriorQuadError P lam y` is
antitone on `(0, ∞)`. -/
theorem antitoneOn_posteriorQuadError {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (y : EuclideanSpace ℝ (Fin d)) :
    AntitoneOn (fun lam ↦ posteriorQuadError P lam y) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun lam hlam ↦ (hasDerivAt_posteriorQuadError P hlam y).continuousAt.continuousWithinAt)
    (fun lam hlam ↦ (hasDerivAt_posteriorQuadError P
      (by rwa [interior_Ioi] at hlam) y).differentiableAt.differentiableWithinAt)
    (fun lam hlam ↦ ?_)
  rw [interior_Ioi] at hlam; rw [(hasDerivAt_posteriorQuadError P hlam y).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (variance_nonneg _ _)

/-- Continuity of `lam ↦ negLogLikelihood P lam y` on `(0, ∞)`. -/
theorem continuousOn_negLogLikelihood {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun lam ↦ negLogLikelihood P lam y) (Set.Ioi 0) :=
  fun _ hlam ↦ (hasDerivAt_negLogLikelihood P hlam y).continuousAt.continuousWithinAt

/-- Continuity of `y ↦ negLogLikelihood P lam y` for `0 < lam`. -/
theorem continuous_negLogLikelihood_right {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun y ↦ negLogLikelihood P lam y) := by
  simp_rw [funext (negLogLikelihood_apply P lam)]
  exact ((continuous_obsDensity P hlam.le).log fun y ↦ (obsDensity_pos P hlam y).ne').neg

end ScoreAndMonotonicity

/-! ### 4. Constrained MLE measurability, optimality, and risk bounds -/

section ConstrainedMLEAndRisks

private lemma mleSet_nonempty_and_closed {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (y : EuclideanSpace ℝ (Fin d)) :
    let S := {lam ∈ precisionSet lamMin lamMax |
      ∀ u ∈ precisionSet lamMin lamMax, negLogLikelihood P lam y ≤ negLogLikelihood P u y}
    S.Nonempty ∧ IsClosed S ∧ S ⊆ Icc lamMin lamMax := by
  intro S
  have hcont : ContinuousOn (fun u ↦ negLogLikelihood P u y) (precisionSet lamMin lamMax) :=
    (continuousOn_negLogLikelihood P y).mono fun u hu ↦
      hmin.trans_le (mem_precisionSet_iff.mp hu).1
  have hcomp : IsCompact (precisionSet lamMin lamMax) := by
    rw [precisionSet_def]; exact isCompact_Icc
  obtain ⟨u₀, hu₀, hmin_u₀⟩ := hcomp.exists_isMinOn ⟨lamMin, by simp [hle]⟩ hcont
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ u ∈ precisionSet lamMin lamMax, {lam ∈ precisionSet lamMin lamMax |
        negLogLikelihood P lam y ≤ negLogLikelihood P u y} := by
      ext lam; simp only [S, mem_iInter, mem_sep_iff]
      exact ⟨fun ⟨h1, h2⟩ u hu ↦ ⟨h1, h2 u hu⟩,
        fun h ↦ ⟨(h lamMin (mem_precisionSet_iff.mpr ⟨le_rfl, hle⟩)).1, fun u hu ↦ (h u hu).2⟩⟩
    rw [hS_eq]
    exact isClosed_biInter fun u _ ↦
      hcont.preimage_isClosed_of_isClosed (by rw [precisionSet_def]; exact isClosed_Icc)
        isClosed_Iic
  exact ⟨⟨u₀, hu₀, fun u hu ↦ hmin_u₀ hu⟩, hS_closed,
    fun _ h ↦ by simpa only [precisionSet_def] using h.1⟩

/-- For `0 < lamMin ≤ lamMax`, `mleEstimator P lamMin lamMax y` lies in
`precisionSet lamMin lamMax`. -/
theorem mleEstimator_mem_precisionSet {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (y : EuclideanSpace ℝ (Fin d)) :
    mleEstimator P lamMin lamMax y ∈ precisionSet lamMin lamMax := by
  obtain ⟨hne, hclosed, hsub⟩ := mleSet_nonempty_and_closed P hmin hle y
  rw [mleEstimator_def]; exact (hclosed.csInf_mem hne (bddBelow_Icc.mono hsub)).1

/-- For `0 < lamMin ≤ lamMax`, `mleEstimator P lamMin lamMax y` minimizes
`negLogLikelihood P · y` over `precisionSet lamMin lamMax`. -/
theorem mleEstimator_le {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (y : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : lam ∈ precisionSet lamMin lamMax) :
    negLogLikelihood P (mleEstimator P lamMin lamMax y) y ≤ negLogLikelihood P lam y := by
  obtain ⟨hne, hclosed, hsub⟩ := mleSet_nonempty_and_closed P hmin hle y
  rw [mleEstimator_def]; exact (hclosed.csInf_mem hne (bddBelow_Icc.mono hsub)).2 lam hlam

private lemma sInf_image_Icc_eq_ciInf_rat {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    sInf (f '' Icc a b) = ⨅ q : ℚ, f (max a (min b (q : ℝ))) := by
  let g : ℚ → ℝ := fun q ↦ max a (min b (q : ℝ))
  have hg_mem : ∀ q : ℚ, g q ∈ Icc a b := fun q ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hbdd_Icc := (isCompact_Icc.image_of_continuousOn hf).bddBelow
  have hbdd_rat : BddBelow (range (fun q : ℚ ↦ f (g q))) :=
    hbdd_Icc.mono (by rintro _ ⟨q, rfl⟩; exact mem_image_of_mem f (hg_mem q))
  refine le_antisymm (le_ciInf fun q ↦ csInf_le hbdd_Icc (mem_image_of_mem f (hg_mem q)))
    (le_csInf (Nonempty.image f ⟨a, le_rfl, hab⟩) ?_)
  rintro _ ⟨u, hu, rfl⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hf u hu) ε hε
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt u hδ
  have hg_dist : dist (g q) u < δ := by
    have hu_eq : max a (min b u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    rw [Real.dist_eq, ← hu_eq]
    dsimp [g]
    calc |max a (min b (q : ℝ)) - max a (min b u)|
        = |max (min b (q : ℝ)) a - max (min b u) a| := by simp only [max_comm a]
      _ ≤ |min b (q : ℝ) - min b u| := abs_max_sub_max_le_abs (min b (q : ℝ)) (min b u) a
      _ ≤ |(q : ℝ) - u| := by
          simpa [sub_self, abs_zero] using abs_min_sub_min_le_max b (q : ℝ) b u
      _ = dist u (q : ℝ) := by rw [Real.dist_eq, abs_sub_comm]
      _ < δ := hq
  have hd := hδ_ball (hg_mem q) hg_dist
  rw [Real.dist_eq] at hd
  exact (ciInf_le hbdd_rat q).trans_lt (by linarith [(abs_lt.mp hd).2])

private lemma measurable_sInf_negLogLikelihood_Icc {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      sInf ((fun u ↦ negLogLikelihood P u y) '' Icc a b) := by
  let g : ℚ → ℝ := fun q ↦ max a (min b (q : ℝ))
  have hg_pos : ∀ q : ℚ, 0 < g q := fun q ↦ ha.trans_le (le_max_left _ _)
  have hg_mem : ∀ q : ℚ, g q ∈ Icc a b := fun q ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hsub : Icc a b ⊆ Set.Ioi 0 := fun u hu ↦ ha.trans_le hu.1
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
      sInf ((fun u ↦ negLogLikelihood P u y) '' Icc a b)) =
      fun y ↦ ⨅ q : ℚ, negLogLikelihood P (g q) y from funext fun y ↦
        sInf_image_Icc_eq_ciInf_rat hab ((continuousOn_negLogLikelihood P y).mono hsub)]
  refine measurable_of_Iic fun t ↦ ?_
  have hpre :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ⨅ q : ℚ, negLogLikelihood P (g q) y) ⁻¹' Iic t =
      ⋂ n : ℕ, ⋃ q : ℚ, {y | negLogLikelihood P (g q) y < t + 1 / ((n : ℝ) + 1)} := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_iUnion, mem_ofPred_eq]
    have hbdd_y : BddBelow (range (fun q : ℚ ↦ negLogLikelihood P (g q) y)) :=
      (isCompact_Icc.image_of_continuousOn
        ((continuousOn_negLogLikelihood P y).mono hsub)).bddBelow.mono
        (by rintro _ ⟨q, rfl⟩; exact mem_image_of_mem _ (hg_mem q))
    refine ⟨fun hle n ↦ (ciInf_lt_iff hbdd_y).mp
        (hle.trans_lt (lt_add_of_pos_right t (by positivity))),
      fun hall ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq⟩ := hall n
    have h1 := ciInf_le hbdd_y q
    linarith
  rw [hpre]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦
    measurableSet_lt (continuous_negLogLikelihood_right P (hg_pos q)).measurable measurable_const

/-- For `0 < lamMin ≤ lamMax`, the canonical constrained MLE `mleEstimator P lamMin lamMax` is
Borel measurable. -/
theorem measurable_mleEstimator {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    Measurable (mleEstimator P lamMin lamMax) := by
  refine measurable_of_Iic fun c ↦ ?_
  by_cases hc_min : c < lamMin
  · have hemp : mleEstimator P lamMin lamMax ⁻¹' Iic c = ∅ := by
      ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hc_min.trans_le (mem_precisionSet_iff.mp
        (mleEstimator_mem_precisionSet P hmin hle y)).1
    rw [hemp]; exact MeasurableSet.empty
  · push Not at hc_min
    let c' : ℝ := min c lamMax
    have hc' : lamMin ≤ c' := le_min hc_min hle
    have hpre :
        mleEstimator P lamMin lamMax ⁻¹' Iic c =
        {y | sInf ((fun u ↦ negLogLikelihood P u y) '' Icc lamMin c') ≤
          sInf ((fun u ↦ negLogLikelihood P u y) '' Icc lamMin lamMax)} := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      have hcont_all : ContinuousOn (fun u ↦ negLogLikelihood P u y) (Icc lamMin lamMax) :=
        (continuousOn_negLogLikelihood P y).mono fun u hu ↦ hmin.trans_le hu.1
      have hcont_c' : ContinuousOn (fun u ↦ negLogLikelihood P u y) (Icc lamMin c') :=
        (continuousOn_negLogLikelihood P y).mono fun u hu ↦ hmin.trans_le hu.1
      have hbdd_all := (isCompact_Icc.image_of_continuousOn hcont_all).bddBelow
      have hbdd_c' := (isCompact_Icc.image_of_continuousOn hcont_c').bddBelow
      have hmem_mle := mem_precisionSet_iff.mp (mleEstimator_mem_precisionSet P hmin hle y)
      constructor
      · intro hle_c
        have h1 := csInf_le hbdd_c'
          (mem_image_of_mem _ (⟨hmem_mle.1, le_min hle_c hmem_mle.2⟩ : _ ∈ Icc lamMin c'))
        have h2 : negLogLikelihood P (mleEstimator P lamMin lamMax y) y ≤
            sInf ((fun u ↦ negLogLikelihood P u y) '' Icc lamMin lamMax) :=
          le_csInf (Nonempty.image _ ⟨lamMin, le_rfl, hle⟩) fun _ ⟨u, hu, hu_eq⟩ ↦ by
            rw [← hu_eq]; exact mleEstimator_le P hmin hle y (mem_precisionSet_iff.mpr hu)
        exact h1.trans h2
      · intro hinf_le
        obtain ⟨u₀, hu₀, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨lamMin, le_rfl, hc'⟩ hcont_c'
        have hu₀_eq : negLogLikelihood P u₀ y =
            sInf ((fun u ↦ negLogLikelihood P u y) '' Icc lamMin c') :=
          le_antisymm (le_csInf (Nonempty.image _ ⟨lamMin, le_rfl, hc'⟩) fun _ ⟨u, hu, hu_eq⟩ ↦ by
            rw [← hu_eq]; exact hu₀_min hu) (csInf_le hbdd_c' (mem_image_of_mem _ hu₀))
        have hu₀_opt : u₀ ∈ {lam ∈ precisionSet lamMin lamMax | ∀ u ∈ precisionSet lamMin lamMax,
            negLogLikelihood P lam y ≤ negLogLikelihood P u y} := by
          refine ⟨mem_precisionSet_iff.mpr ⟨hu₀.1, hu₀.2.trans (min_le_right c lamMax)⟩,
            fun u hu ↦ ?_⟩
          have hle_sInf := csInf_le hbdd_all (mem_image_of_mem _ (by rwa [← precisionSet_def]))
          linarith
        obtain ⟨_, _, hsub⟩ := mleSet_nonempty_and_closed P hmin hle y
        have hle_u₀ : mleEstimator P lamMin lamMax y ≤ u₀ := by
          rw [mleEstimator_def]; exact csInf_le (bddBelow_Icc.mono hsub) hu₀_opt
        exact hle_u₀.trans (hu₀.2.trans (min_le_left c lamMax))
    rw [hpre]
    exact measurableSet_le
      (measurable_sInf_negLogLikelihood_Icc P hmin hc')
      (measurable_sInf_negLogLikelihood_Icc P hmin hle)

/-- For `0 < lamMin ≤ lamMax`, `mleEstimator P lamMin lamMax` is a constrained MLE. -/
theorem isConstrainedMLE_mleEstimator {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    IsConstrainedMLE P lamMin lamMax (mleEstimator P lamMin lamMax) := by
  rw [isConstrainedMLE_iff, isAdmissibleEstimator_iff]
  exact ⟨⟨measurable_mleEstimator P hmin hle, fun y ↦
    mem_precisionSet_iff.mp (mleEstimator_mem_precisionSet P hmin hle y)⟩,
    fun y _ hlam ↦ mleEstimator_le P hmin hle y hlam⟩

/-- For any estimator taking values in `precisionSet lamMin lamMax` and any `lam` in the same
interval, `estimatorMSE P lam est ≤ precisionWidth lamMin lamMax ^ 2`. -/
theorem estimatorMSE_le_precisionWidth_sq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lamMin lamMax lam : ℝ}
    (hlam : lam ∈ precisionSet lamMin lamMax) {est : EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : ∀ y, est y ∈ precisionSet lamMin lamMax) :
    estimatorMSE P lam est ≤ precisionWidth lamMin lamMax ^ 2 := by
  rw [estimatorMSE_def, precisionWidth_apply]
  by_cases hint : Integrable (fun y ↦ (est y - lam) ^ 2) (obsLaw P lam)
  · calc ∫ y, (est y - lam) ^ 2 ∂(obsLaw P lam)
        ≤ ∫ _y, (lamMax - lamMin) ^ 2 ∂(obsLaw P lam) := by
          refine integral_mono hint (integrable_const _) fun y ↦ ?_
          have h1 := mem_precisionSet_iff.mp (hest y)
          have h2 := mem_precisionSet_iff.mp hlam
          rw [← sq_abs (est y - lam)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
      _ = (lamMax - lamMin) ^ 2 := by simp
  · rw [integral_undef hint]; exact sq_nonneg _

/-- Worst-case risk of any `precisionSet`-valued estimator is nonnegative. -/
theorem estimatorSupRisk_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (lamMin lamMax : ℝ) (est : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ estimatorSupRisk P lamMin lamMax est := by
  rw [estimatorSupRisk_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨lam, _, rfl⟩
  dsimp only; rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For any `precisionSet`-valued estimator and `lamMin ≤ lamMax`,
`estimatorSupRisk P lamMin lamMax est ≤ precisionWidth lamMin lamMax ^ 2`. -/
theorem estimatorSupRisk_le_precisionWidth_sq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lamMin lamMax : ℝ}
    (hle : lamMin ≤ lamMax) {est : EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : ∀ y, est y ∈ precisionSet lamMin lamMax) :
    estimatorSupRisk P lamMin lamMax est ≤ precisionWidth lamMin lamMax ^ 2 := by
  rw [estimatorSupRisk_def]
  refine csSup_le (Nonempty.image _ ⟨lamMin, by simp [hle]⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩; exact estimatorMSE_le_precisionWidth_sq P hlam hest

/-- For any `precisionSet`-valued estimator and `lam ∈ precisionSet lamMin lamMax`,
`estimatorMSE P lam est ≤ estimatorSupRisk P lamMin lamMax est`. -/
theorem estimatorMSE_le_estimatorSupRisk {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lamMin lamMax lam : ℝ}
    (hlam : lam ∈ precisionSet lamMin lamMax) {est : EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : ∀ y, est y ∈ precisionSet lamMin lamMax) :
    estimatorMSE P lam est ≤ estimatorSupRisk P lamMin lamMax est := by
  rw [estimatorSupRisk_def]
  refine le_csSup ⟨precisionWidth lamMin lamMax ^ 2, ?_⟩ (mem_image_of_mem _ hlam)
  rintro _ ⟨u, hu, rfl⟩; exact estimatorMSE_le_precisionWidth_sq P hu hest

/-- Fixed-`P` minimax risk is always nonnegative. -/
theorem pointwiseMinimaxRisk_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (lamMin lamMax : ℝ) : 0 ≤ pointwiseMinimaxRisk P lamMin lamMax := by
  rw [pointwiseMinimaxRisk_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨est, _, rfl⟩; exact estimatorSupRisk_nonneg P lamMin lamMax est

/-- Fixed-`P` minimax risk is bounded above by the worst-case risk of any admissible estimator. -/
theorem pointwiseMinimaxRisk_le_estimatorSupRisk {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) {lamMin lamMax : ℝ}
    {est : EuclideanSpace ℝ (Fin d) → ℝ} (hest : IsAdmissibleEstimator lamMin lamMax est) :
    pointwiseMinimaxRisk P lamMin lamMax ≤ estimatorSupRisk P lamMin lamMax est := by
  rw [pointwiseMinimaxRisk_def]
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hest)
  rintro _ ⟨e, _, rfl⟩; exact estimatorSupRisk_nonneg P lamMin lamMax e

/-- Fixed-`P` minimax risk is bounded above by `precisionWidth lamMin lamMax ^ 2`. -/
theorem pointwiseMinimaxRisk_le_precisionWidth_sq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lamMin lamMax : ℝ}
    (hle : lamMin ≤ lamMax) :
    pointwiseMinimaxRisk P lamMin lamMax ≤ precisionWidth lamMin lamMax ^ 2 := by
  have hest : IsAdmissibleEstimator lamMin lamMax
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ lamMin) := by
    rw [isAdmissibleEstimator_iff]; exact ⟨measurable_const, fun _ ↦ ⟨le_rfl, hle⟩⟩
  exact (pointwiseMinimaxRisk_le_estimatorSupRisk P hest).trans
    (estimatorSupRisk_le_precisionWidth_sq P hle fun _ ↦ by simp [hle])

end ConstrainedMLEAndRisks

/-! ### 5. Divergences and two-point lower bounds (`lem:two-point`, `app:testing-tools`) -/

section DivergencesAndTwoPoint

/-- Pinsker's inequality in `[0, 1]`-normalized total variation:
`probTvDist Q₀ Q₁ ≤ √(2⁻¹ * (klDiv Q₀ Q₁).toReal)`. -/
theorem probTvDist_le_sqrt_half_klDiv {Ω : Type*} [MeasurableSpace Ω] {Q₀ Q₁ : Measure Ω}
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] (hfin : klDiv Q₀ Q₁ ≠ ∞) :
    ProbabilityTheory.probTvDist Q₀ Q₁ ≤
      Real.sqrt (2⁻¹ * (InformationTheory.klDiv Q₀ Q₁).toReal) := by
  simpa only [div_eq_inv_mul, mul_comm] using
    InformationTheory.probTvDist_le_sqrt_half_klDiv hfin

/-- Total-variation bound from Pearson `χ²`-divergence:
`probTvDist Q₀ Q₁ ≤ 2⁻¹ * √((chiSqDiv Q₀ Q₁).toReal)`. -/
theorem probTvDist_le_half_sqrt_chiSqDiv {Ω : Type*} [MeasurableSpace Ω] {Q₀ Q₁ : Measure Ω}
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hχ : InformationTheory.chiSqDiv Q₀ Q₁ ≠ ∞) :
    ProbabilityTheory.probTvDist Q₀ Q₁ ≤
      2⁻¹ * Real.sqrt (InformationTheory.chiSqDiv Q₀ Q₁).toReal := by
  have hμν : Q₀ ≪ Q₁ := by_contra fun hnac ↦ hχ (chiSqDiv_of_not_ac hnac)
  let f : Ω → ℝ := fun x ↦ |1 - (Q₀.rnDeriv Q₁ x).toReal|
  have hχ_eq : InformationTheory.chiSqDiv Q₀ Q₁ = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q₁ := by
    rw [chiSqDiv_of_ac hμν]
    refine lintegral_congr fun x ↦ ?_
    simp only [f, sq_abs, sub_sq]; congr 1; ring
  have hf_meas : Measurable f := continuous_abs.measurable.comp
    (measurable_const.sub (Q₀.measurable_rnDeriv Q₁).ennreal_toReal)
  have hf2_int : Integrable (fun x ↦ f x ^ 2) Q₁ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf_meas.pow_const 2).aestronglyMeasurable
      (.of_forall fun _ ↦ sq_nonneg _)).mp (by rwa [← hχ_eq])
  have hf_memLp : MemLp f 2 Q₁ :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr hf2_int
  have hχ_toReal : (InformationTheory.chiSqDiv Q₀ Q₁).toReal = ∫ x, f x ^ 2 ∂Q₁ := by
    rw [hχ_eq, ← ofReal_integral_eq_lintegral_ofReal hf2_int (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hjensen : (∫ x, f x ∂Q₁) ^ 2 ≤ ∫ x, f x ^ 2 ∂Q₁ := by
    have hvar := variance_nonneg f Q₁
    rw [variance_eq_sub hf_memLp] at hvar; simp only [Pi.pow_apply] at hvar; linarith
  have htv_le : MeasureTheory.tvDist Q₀ Q₁ ≤
      Real.sqrt (InformationTheory.chiSqDiv Q₀ Q₁).toReal := by
    rw [← Real.sqrt_sq tvDist_nonneg, tvDist_eq_integral_abs_rnDeriv_of_ac hμν, hχ_toReal]
    exact Real.sqrt_le_sqrt hjensen
  rw [probTvDist_def]
  simpa only [one_div] using mul_le_mul_of_nonneg_left htv_le (by positivity : (0 : ℝ) ≤ 2⁻¹)

/-- Two-point lower bound in extended `ℝ≥0∞` form requiring only measurability of `est`. -/
theorem two_point_emse_lower_bound {Ω : Type*} [MeasurableSpace Ω] (Q₀ Q₁ : Measure Ω)
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] {θ₀ θ₁ : ℝ} {est : Ω → ℝ}
    (hest : Measurable est) :
    ENNReal.ofReal (((θ₁ - θ₀) ^ 2 / 8) * (1 - ProbabilityTheory.probTvDist Q₀ Q₁)) ≤
      max (∫⁻ y, ENNReal.ofReal ((est y - θ₀) ^ 2) ∂Q₀)
        (∫⁻ y, ENNReal.ofReal ((est y - θ₁) ^ 2) ∂Q₁) := by
  let s : ℝ := |θ₁ - θ₀| / 2
  have hs_nonneg : 0 ≤ s := by positivity
  have htv := ProbabilityTheory.two_hypotheses_tv_lower_bound Q₀ Q₁
    (by rw [Real.dist_eq, abs_sub_comm]; dsimp [s]; linarith : 2 * s ≤ dist θ₀ θ₁) est
    (measurableSet_le measurable_const (hest.dist measurable_const))
  have hmarkov : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (θ : ℝ),
      ENNReal.ofReal (s ^ 2 * Q.real {y | s ≤ dist (est y) θ}) ≤
        ∫⁻ y, ENNReal.ofReal ((est y - θ) ^ 2) ∂Q := fun Q _ θ ↦ by
    have hm : MeasurableSet {y | s ≤ dist (est y) θ} :=
      measurableSet_le measurable_const (hest.dist measurable_const)
    rw [ENNReal.ofReal_mul (sq_nonneg s), ofReal_measureReal, ← setLIntegral_const]
    refine (setLIntegral_mono' hm fun y hy ↦ ENNReal.ofReal_le_ofReal ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [mem_ofPred_eq, Real.dist_eq] at hy
    rw [← sq_abs (est y - θ)]
    exact pow_le_pow_left₀ hs_nonneg hy 2
  have h_le : ((θ₁ - θ₀) ^ 2 / 8) * (1 - probTvDist Q₀ Q₁) ≤
      max (s ^ 2 * Q₀.real {y | s ≤ dist (est y) θ₀})
        (s ^ 2 * Q₁.real {y | s ≤ dist (est y) θ₁}) := by
    rw [show ((θ₁ - θ₀) ^ 2 / 8) * (1 - probTvDist Q₀ Q₁) =
        s ^ 2 * ((1 - probTvDist Q₀ Q₁) / 2) from by dsimp [s]; rw [div_pow, sq_abs]; ring,
      ← mul_max_of_nonneg _ _ (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left htv (sq_nonneg s)
  refine (ENNReal.ofReal_le_ofReal h_le).trans ?_
  rcases le_total (s ^ 2 * Q₀.real {y | s ≤ dist (est y) θ₀})
      (s ^ 2 * Q₁.real {y | s ≤ dist (est y) θ₁}) with h | h
  · rw [max_eq_right h]; exact le_max_of_le_right (hmarkov Q₁ θ₁)
  · rw [max_eq_left h]; exact le_max_of_le_left (hmarkov Q₀ θ₀)

/-- **Two-point MSE lower bound**: for probability measures `Q₀, Q₁` and
any measurable estimator `est : Ω → ℝ` with finite second moments under `Q₀` and `Q₁`,
`((θ₁ - θ₀)^2 / 8) * (1 - probTvDist Q₀ Q₁) ≤ max (∫ (est - θ₀)^2 dQ₀) (∫ (est - θ₁)^2 dQ₁)`. -/
theorem two_point_mse_lower_bound {Ω : Type*} [MeasurableSpace Ω] (Q₀ Q₁ : Measure Ω)
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] {θ₀ θ₁ : ℝ} {est : Ω → ℝ}
    (hest : Measurable est)
    (h₀ : Integrable (fun y ↦ (est y - θ₀) ^ 2) Q₀)
    (h₁ : Integrable (fun y ↦ (est y - θ₁) ^ 2) Q₁) :
    ((θ₁ - θ₀) ^ 2 / 8) * (1 - ProbabilityTheory.probTvDist Q₀ Q₁) ≤
      max (∫ y, (est y - θ₀) ^ 2 ∂Q₀) (∫ y, (est y - θ₁) ^ 2 ∂Q₁) := by
  have hemse := two_point_emse_lower_bound Q₀ Q₁ (θ₀ := θ₀) (θ₁ := θ₁) hest
  rw [← ofReal_integral_eq_lintegral_ofReal h₀ (.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal h₁ (.of_forall fun _ ↦ sq_nonneg _)] at hemse
  have hmax :
      max (ENNReal.ofReal (∫ y, (est y - θ₀) ^ 2 ∂Q₀))
        (ENNReal.ofReal (∫ y, (est y - θ₁) ^ 2 ∂Q₁)) =
      ENNReal.ofReal (max (∫ y, (est y - θ₀) ^ 2 ∂Q₀) (∫ y, (est y - θ₁) ^ 2 ∂Q₁)) := by
    rcases le_total (∫ y, (est y - θ₀) ^ 2 ∂Q₀) (∫ y, (est y - θ₁) ^ 2 ∂Q₁) with h | h
    · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
    · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]
  rw [hmax] at hemse
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_of_le_left
    (integral_nonneg fun _ ↦ sq_nonneg _))).mp hemse

/-- Two-point lower bound on the fixed-`P` minimax risk `pointwiseMinimaxRisk P lamMin lamMax`. -/
theorem two_point_minimax_lower_bound {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {lamMin lamMax lam₀ lam₁ : ℝ}
    (h₀ : lam₀ ∈ precisionSet lamMin lamMax) (h₁ : lam₁ ∈ precisionSet lamMin lamMax) :
    ((lam₁ - lam₀) ^ 2 / 8) *
        (1 - ProbabilityTheory.probTvDist (obsLaw P lam₀) (obsLaw P lam₁)) ≤
      pointwiseMinimaxRisk P lamMin lamMax := by
  have hle : lamMin ≤ lamMax :=
    (mem_precisionSet_iff.mp h₀).1.trans (mem_precisionSet_iff.mp h₀).2
  have hne : {est : EuclideanSpace ℝ (Fin d) → ℝ |
      IsAdmissibleEstimator lamMin lamMax est}.Nonempty :=
    ⟨fun _ ↦ lamMin, by
      rw [mem_ofPred_eq, isAdmissibleEstimator_iff]
      exact ⟨measurable_const, fun _ ↦ ⟨le_rfl, hle⟩⟩⟩
  rw [pointwiseMinimaxRisk_def]
  refine le_csInf (Nonempty.image _ hne) ?_
  rintro _ ⟨est, hest, rfl⟩
  obtain ⟨hm, hmem⟩ := isAdmissibleEstimator_iff.mp hest
  have hint : ∀ lam ∈ precisionSet lamMin lamMax,
      Integrable (fun y ↦ (est y - lam) ^ 2) (obsLaw P lam) := by
    intro lam hlam
    refine Integrable.of_bound ((hm.sub_const lam).pow_const 2).aestronglyMeasurable
      ((lamMax - lamMin) ^ 2) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hy := hmem y
    have hlam' := mem_precisionSet_iff.mp hlam
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have htp := two_point_mse_lower_bound (obsLaw P lam₀) (obsLaw P lam₁) hm
    (hint lam₀ h₀) (hint lam₁ h₁)
  simp_rw [← estimatorMSE_def] at htp
  exact htp.trans (max_le
    (estimatorMSE_le_estimatorSupRisk P h₀ fun y ↦ mem_precisionSet_iff.mpr (hmem y))
    (estimatorMSE_le_estimatorSupRisk P h₁ fun y ↦ mem_precisionSet_iff.mpr (hmem y)))

/-- Finiteness of KL divergence between equal-mean isotropic multivariate Gaussians. -/
theorem klDiv_multivariateGaussian_iso_ne_top {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) :
    InformationTheory.klDiv
      (multivariateGaussian m (v₀ • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian m (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ))) ≠ ∞ :=
  InformationTheory.klDiv_multivariateGaussian_ne_top
    (Matrix.PosDef.one.smul hv₀) (Matrix.PosDef.one.smul hv₁)

/-- Closed-form KL divergence between equal-mean isotropic multivariate Gaussians:
`(klDiv N(m, v₀ I_d) N(m, v₁ I_d)).toReal = (d / 2) * (v₀ / v₁ - 1 - log (v₀ / v₁))`. -/
theorem klDiv_multivariateGaussian_iso {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) :
    (InformationTheory.klDiv
      (multivariateGaussian m (v₀ • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian m (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
      ((d : ℝ) / 2) * (v₀ / v₁ - 1 - Real.log (v₀ / v₁)) := by
  have hS₀ : (v₀ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hv₀
  have hS₁ : (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hv₁
  rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_mean m hS₀ hS₁, Fintype.card_fin]
  have hdet : ∀ v : ℝ, (v • (1 : Matrix (Fin d) (Fin d) ℝ)).det = v ^ d := fun v ↦ by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv1 : (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      v₁⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv₁.ne', one_smul, one_mul]
  have htr : ((v₁ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
      (v₀ • (1 : Matrix (Fin d) (Fin d) ℝ))).trace = (v₀ / v₁) * (d : ℝ) := by
    rw [hinv1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; ring
  have hlog : Real.log ((v₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).det /
      (v₀ • (1 : Matrix (Fin d) (Fin d) ℝ)).det) = -(d : ℝ) * Real.log (v₀ / v₁) := by
    rw [hdet v₀, hdet v₁, ← div_pow, Real.log_pow, ← inv_div v₀ v₁, Real.log_inv]; ring
  rw [hlog, htr]; ring

/-- Bridge between isotropic Gaussian KL in precision parameterization and
`gaussianExcessLikelihood`. -/
theorem toReal_klDiv_multivariateGaussian_inv_eq_gaussianExcessLikelihood {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {lamStar lam : ℝ} (hStar : 0 < lamStar) (hlam : 0 < lam) :
    (InformationTheory.klDiv
      (multivariateGaussian m (lamStar⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian m (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
      gaussianExcessLikelihood d lamStar lam := by
  rw [klDiv_multivariateGaussian_iso m (inv_pos.mpr hStar) (inv_pos.mpr hlam),
    gaussianExcessLikelihood_apply, inv_div_inv]

end DivergencesAndTwoPoint

/-! ### 6. Radial variance identity (`lem:radial-variance`) -/

section RadialVariance

private lemma map_norm_sq_stdGaussian {d : ℕ} :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure d := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin d → ℝ ↦ ∑ i, y i ^ 2 from funext fun y ↦ by
        dsimp only [Function.comp_apply]; rw [EuclideanSpace.real_norm_sq_eq]]
  simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d) 1

private lemma integral_norm_sq_stdGaussian {d : ℕ} :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂ProbabilityTheory.stdGaussian _ = (d : ℝ) := by
  change ∫ z : EuclideanSpace ℝ (Fin d), id (‖z‖ ^ 2) ∂ProbabilityTheory.stdGaussian _ = (d : ℝ)
  rw [← integral_map (by fun_prop) aestronglyMeasurable_id, map_norm_sq_stdGaussian (d := d)]
  exact TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg d)

private lemma variance_norm_sq_stdGaussian {d : ℕ} :
    variance (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (ProbabilityTheory.stdGaussian _) = 2 * (d : ℝ) := by
  rw [← variance_id_map (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
    ‖z‖ ^ 2).aemeasurable, map_norm_sq_stdGaussian]
  exact TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg d)

private lemma integral_norm_sq_mul_inner_stdGaussian {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * ⟪u, z⟫ ∂ProbabilityTheory.stdGaussian _ = 0 := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  have hneg : γ.map (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] _) = γ :=
    ProbabilityTheory.stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hswap : (∫ z, ‖z‖ ^ 2 * ⟪u, z⟫ ∂γ) = -(∫ z, ‖z‖ ^ 2 * ⟪u, z⟫ ∂γ) := by
    calc ∫ z, ‖z‖ ^ 2 * ⟪u, z⟫ ∂γ
        = ∫ z, ‖z‖ ^ 2 * ⟪u, z⟫ ∂(γ.map (LinearIsometryEquiv.neg ℝ)) := by rw [hneg]
      _ = ∫ z, ‖-z‖ ^ 2 * ⟪u, -z⟫ ∂γ := by rw [integral_map (by fun_prop) (by fun_prop)]; rfl
      _ = ∫ z, -(‖z‖ ^ 2 * ⟪u, z⟫) ∂γ := integral_congr_ae (.of_forall fun z ↦ by
          dsimp only; rw [norm_neg, inner_neg_right, mul_neg])
      _ = -(∫ z, ‖z‖ ^ 2 * ⟪u, z⟫ ∂γ) := integral_neg _
  linarith

private lemma memLp_norm_sq_of_memLp_four {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {f : E → E} (hf : MemLp f 4 μ) :
    MemLp (fun x ↦ ‖f x‖ ^ 2) 2 μ := by
  have h_aesm : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ 2) μ :=
    hf.aestronglyMeasurable.norm.pow 2
  refine (memLp_two_iff_integrable_sq h_aesm).mpr ?_
  have h4 : Integrable (fun x ↦ ‖f x‖ ^ (4 : ℝ≥0∞).toReal) μ :=
    memLp_one_iff_integrable.mp (hf.norm_rpow (by simp) (by simp))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat,
    show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using h4

private lemma integral_inner_stdGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪u, z⟫ ∂ProbabilityTheory.stdGaussian _ = 0 := by
  simpa only [innerSL_apply_apply] using
    ProbabilityTheory.integral_strongDual_stdGaussian (innerSL ℝ u)

private lemma norm_add_sqrt_smul_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} (hlam : 0 < lam) (x z m : E) :
    ‖x + Real.sqrt lam⁻¹ • z - m‖ ^ 2 =
      ‖x - m‖ ^ 2 + 2 * Real.sqrt lam⁻¹ * ⟪x - m, z⟫ + lam⁻¹ * ‖z‖ ^ 2 := by
  rw [show x + Real.sqrt lam⁻¹ • z - m = (x - m) + Real.sqrt lam⁻¹ • z from by abel,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (inv_pos.mpr hlam).le]
  ring

/-- First identity of `\label{lem:radial-variance}`:
`E_{λ, P}‖Y - m‖^2 = E_P‖X - m‖^2 + λ⁻¹ d`. -/
theorem integral_norm_sub_sq_obsLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P)
    (m : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, ‖y - m‖ ^ 2 ∂(obsLaw P lam) = ∫ x, ‖x - m‖ ^ 2 ∂P + lam⁻¹ * (d : ℝ) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  rw [obsLaw_eq_map_prod P hlam, integral_map
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × _ ↦
      p.1 + Real.sqrt lam⁻¹ • p.2).aemeasurable
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y - m‖ ^ 2).aestronglyMeasurable]
  have hPm : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x - m) 2 P := hP.sub (memLp_const m)
  have hγ2 : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z) 2 γ := IsGaussian.memLp_two_id
  have hA_int : Integrable (fun p ↦ ‖p.1 - m‖ ^ 2) (P.prod γ) :=
    (hPm.comp_fst γ).norm.integrable_sq
  have hC_int : Integrable (fun p ↦ lam⁻¹ * ‖p.2‖ ^ 2) (P.prod γ) :=
    (hγ2.comp_snd P).norm.integrable_sq.const_mul lam⁻¹
  have hprod_abs : Integrable (fun p ↦ |⟪p.1 - m, p.2⟫|) (P.prod γ) :=
    ((hPm.integrable one_le_two).norm.mul_prod (hγ2.integrable one_le_two).norm).mono'
      (by fun_prop) (.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs, abs_abs] using abs_real_inner_le_norm (p.1 - m) p.2)
  have hB_int : Integrable (fun p ↦ 2 * Real.sqrt lam⁻¹ * ⟪p.1 - m, p.2⟫) (P.prod γ) :=
    (hprod_abs.const_mul (2 * |Real.sqrt lam⁻¹|)).mono' (by fun_prop) (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
  have hAB_int : Integrable (fun p ↦ ‖p.1 - m‖ ^ 2 + 2 * Real.sqrt lam⁻¹ * ⟪p.1 - m, p.2⟫)
      (P.prod γ) := hA_int.add hB_int
  change ∫ p, ‖p.1 + Real.sqrt lam⁻¹ • p.2 - m‖ ^ 2 ∂(P.prod γ) = _
  simp_rw [norm_add_sqrt_smul_sub_sq hlam _ _ m]
  rw [integral_add hAB_int hC_int, integral_add hA_int hB_int]
  have hB_val : ∫ p, 2 * Real.sqrt lam⁻¹ * ⟪p.1 - m, p.2⟫ ∂(P.prod γ) = 0 := by
    have hi : Integrable (fun p ↦ ⟪p.1 - m, p.2⟫) (P.prod γ) :=
      hprod_abs.mono' (by fun_prop) (.of_forall fun p ↦ by simp [Real.norm_eq_abs])
    rw [integral_const_mul, integral_prod _ hi]
    dsimp only [γ]; simp_rw [integral_inner_stdGaussian]; simp
  rw [integral_fun_fst (fun x ↦ ‖x - m‖ ^ 2), probReal_univ, one_smul, hB_val, add_zero,
    integral_const_mul, integral_fun_snd (fun z ↦ ‖z‖ ^ 2), probReal_univ, one_smul,
    integral_norm_sq_stdGaussian]

private lemma variance_add3_of_cov_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B C : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hC : MemLp C 2 μ) (hAB : cov[A, B; μ] = 0) (hAC : cov[A, C; μ] = 0)
    (hCB : cov[C, B; μ] = 0) :
    Var[A + B + C; μ] = Var[A; μ] + Var[B; μ] + Var[C; μ] := by
  have hABC : cov[A + B, C; μ] = 0 := by
    rw [covariance_add_left hA hB hC, hAC, covariance_comm B C, hCB, add_zero]
  rw [variance_add (hA.add hB) hC, hABC, mul_zero, add_zero, variance_add hA hB, hAB,
    mul_zero, add_zero]

/-- Second identity of `\label{lem:radial-variance}`:
`Var_{λ, P}(‖Y - m‖^2) = Var_P(‖X - m‖^2) + 4 λ⁻¹ E_P‖X - m‖^2 + 2 λ⁻² d`. -/
theorem variance_norm_sub_sq_obsLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 P)
    (m : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    variance (fun y ↦ ‖y - m‖ ^ 2) (obsLaw P lam) =
      variance (fun x ↦ ‖x - m‖ ^ 2) P +
        4 * lam⁻¹ * ∫ x, ‖x - m‖ ^ 2 ∂P + 2 * (lam⁻¹) ^ 2 * (d : ℝ) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let c : ℝ := Real.sqrt lam⁻¹
  have hc2 : c ^ 2 = lam⁻¹ := Real.sq_sqrt (inv_pos.mpr hlam).le
  have hPm4 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x - m) 4 P := hP.sub (memLp_const m)
  have hγ4 : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z) 4 γ := IsGaussian.memLp_id γ 4 (by simp)
  have hγ2 : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z) 2 γ := IsGaussian.memLp_two_id
  let A : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ‖p.1 - m‖ ^ 2
  let B : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ 2 * c * ⟪p.1 - m, p.2⟫
  let C : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ lam⁻¹ * ‖p.2‖ ^ 2
  have hA_lp : MemLp A 2 (P.prod γ) := (memLp_norm_sq_of_memLp_four hPm4).comp_fst γ
  have hC_lp : MemLp C 2 (P.prod γ) :=
    ((memLp_norm_sq_of_memLp_four hγ4).const_mul lam⁻¹).comp_snd P
  have hinner2_int : Integrable (fun p ↦ ⟪p.1 - m, p.2⟫ ^ 2) (P.prod γ) := by
    refine (((hP.mono_exponent (by norm_num)).sub
      (memLp_const m)).norm.integrable_sq.mul_prod hγ2.norm.integrable_sq).mono'
      (((continuous_fst.sub continuous_const).inner continuous_snd).pow 2).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hB_sq_eq : (fun p ↦ B p ^ 2) = fun p ↦ 4 * lam⁻¹ * ⟪p.1 - m, p.2⟫ ^ 2 :=
    funext fun p ↦ by simp only [B]; rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hc2]
  have hB_lp : MemLp B 2 (P.prod γ) :=
    (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun p :
      EuclideanSpace ℝ (Fin d) × _ ↦ 2 * c * ⟪p.1 - m, p.2⟫).aestronglyMeasurable).mpr
      (by rw [hB_sq_eq]; exact hinner2_int.const_mul _)
  have hB_mean : ∫ p, B p ∂(P.prod γ) = 0 := by
    rw [integral_prod _ (hB_lp.integrable one_le_two)]
    dsimp only [B, γ]; simp_rw [integral_const_mul, integral_inner_stdGaussian]; simp
  have hAB_cov : cov[A, B; P.prod γ] = 0 := by
    rw [covariance_eq_sub hA_lp hB_lp, hB_mean, mul_zero, sub_zero,
      integral_prod _ (hA_lp.integrable_mul hB_lp)]
    simp [show ∀ x, ∫ z, A (x, z) * B (x, z) ∂γ = 0 from fun x ↦ by
      rw [show (fun z ↦ A (x, z) * B (x, z)) = fun z ↦ (‖x - m‖ ^ 2 * (2 * c)) * ⟪x - m, z⟫
        from funext fun z ↦ by simp only [A, B]; ring,
        integral_const_mul, integral_inner_stdGaussian, mul_zero]]
  have hCB_cov : cov[C, B; P.prod γ] = 0 := by
    rw [covariance_eq_sub hC_lp hB_lp, hB_mean, mul_zero, sub_zero,
      integral_prod _ (hC_lp.integrable_mul hB_lp)]
    simp [show ∀ x, ∫ z, C (x, z) * B (x, z) ∂γ = 0 from fun x ↦ by
      rw [show (fun z ↦ C (x, z) * B (x, z)) =
          fun z ↦ (lam⁻¹ * (2 * c)) * (‖z‖ ^ 2 * ⟪x - m, z⟫) from
        funext fun z ↦ by simp only [C, B]; ring,
        integral_const_mul, integral_norm_sq_mul_inner_stdGaussian (x - m), mul_zero]]
  have hAC_cov : cov[A, C; P.prod γ] = 0 := by
    rw [covariance_eq_sub hA_lp hC_lp]
    change ∫ p, ‖p.1 - m‖ ^ 2 * (lam⁻¹ * ‖p.2‖ ^ 2) ∂(P.prod γ) -
      (∫ p, ‖p.1 - m‖ ^ 2 ∂(P.prod γ)) * ∫ p, lam⁻¹ * ‖p.2‖ ^ 2 ∂(P.prod γ) = 0
    rw [integral_prod_mul (fun x ↦ ‖x - m‖ ^ 2) (fun z ↦ lam⁻¹ * ‖z‖ ^ 2),
      integral_fun_fst (fun x ↦ ‖x - m‖ ^ 2), integral_fun_snd (fun z ↦ lam⁻¹ * ‖z‖ ^ 2),
      probReal_univ, probReal_univ, one_smul, one_smul, sub_self]
  have hA_var : Var[A; P.prod γ] = variance (fun x ↦ ‖x - m‖ ^ 2) P :=
    (measurePreserving_fst (μ := P) (ν := γ)).variance_fun_comp (f := fun x ↦ ‖x - m‖ ^ 2)
      ((continuous_id.sub continuous_const).norm.pow 2).aemeasurable
  have hC_var : Var[C; P.prod γ] = 2 * (lam⁻¹) ^ 2 * (d : ℝ) := by
    rw [(measurePreserving_snd (μ := P) (ν := γ)).variance_fun_comp
      (f := fun z ↦ lam⁻¹ * ‖z‖ ^ 2)
      (continuous_const.mul (continuous_norm.pow 2)).aemeasurable,
      variance_const_mul, variance_norm_sq_stdGaussian]
    ring
  have hB_var : Var[B; P.prod γ] = 4 * lam⁻¹ * ∫ x, ‖x - m‖ ^ 2 ∂P := by
    rw [variance_of_integral_eq_zero hB_lp.aemeasurable hB_mean, hB_sq_eq, integral_const_mul,
      integral_prod _ hinner2_int, show (fun x ↦ ∫ z, ⟪x - m, z⟫ ^ 2 ∂γ) =
        fun x ↦ ‖x - m‖ ^ 2 from funext fun x ↦
          TauCeti.Probability.integral_sq_inner_stdGaussian (x - m)]
  have hX_aem : AEMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - m‖ ^ 2)
      ((P.prod (ProbabilityTheory.stdGaussian _)).map fun p ↦
        p.1 + Real.sqrt lam⁻¹ • p.2) :=
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - m‖ ^ 2).aemeasurable
  have hY_aem : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1 + Real.sqrt lam⁻¹ • p.2) (P.prod (ProbabilityTheory.stdGaussian _)) :=
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × _ ↦
      p.1 + Real.sqrt lam⁻¹ • p.2).aemeasurable
  rw [obsLaw_eq_map_prod P hlam, variance_map hX_aem hY_aem]
  have hexpand : ((fun y ↦ ‖y - m‖ ^ 2) ∘ fun p ↦ p.1 + Real.sqrt lam⁻¹ • p.2) =
      A + B + C := funext fun p ↦ by
    dsimp only [Function.comp_apply, Pi.add_apply, A, B, C, c]
    exact norm_add_sqrt_smul_sub_sq hlam p.1 p.2 m
  rw [hexpand, variance_add3_of_cov_zero hA_lp hB_lp hC_lp hAB_cov hAC_cov hCB_cov,
    hA_var, hB_var, hC_var]

end RadialVariance

/-! ### 7. Consequences of strong log-concavity (`lem:slc-moments`) -/

section StrongLogConcavityMoments

/-- Extract a `ContDiff ℝ 2` potential `V` with `StrongConvexOn Set.univ α V` representing `P`. -/
theorem strongConvexOn_of_slc {d : ℕ} {α : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsStrongLogConcavePrior α P) :
    ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 V ∧ StrongConvexOn Set.univ α V ∧ P = MeasureTheory.logConcaveMeasure V := by
  rcases (isStrongLogConcavePrior_iff.mp hP) with ⟨V, hVc2, hVhess, rfl⟩
  exact ⟨V, hVc2, MeasureTheory.Measure.strongConvexOn_univ_of_fderiv2_ge hVc2 hVhess, rfl⟩

/-- Every `α`-strongly log-concave prior (`0 < α`) is a probability measure. -/
theorem isProbabilityMeasure_of_slc {d : ℕ} {α : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : 0 < α) (hP : IsStrongLogConcavePrior α P) : IsProbabilityMeasure P := by
  obtain ⟨V, _, hV, rfl⟩ := strongConvexOn_of_slc hP
  exact hV.isProbabilityMeasure_logConcaveMeasure hα

/-- Every `α`-strongly log-concave prior (`0 < α`) has finite `p`-moment for `p ≠ ∞`. -/
theorem memLp_id_of_slc {d : ℕ} {α : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : 0 < α) (hP : IsStrongLogConcavePrior α P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p P := by
  obtain ⟨V, _, hV, rfl⟩ := strongConvexOn_of_slc hP
  have : IsProbabilityMeasure _ := hV.isProbabilityMeasure_logConcaveMeasure hα
  exact (hV.hasFiniteMoment_logConcaveMeasure hα hp).memLp_id

/-- Every `α`-strongly log-concave prior (`0 < α`) satisfies `MemLp id 4 P`. -/
theorem memLp_id_four_of_slc {d : ℕ} {α : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : 0 < α) (hP : IsStrongLogConcavePrior α P) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 4 P :=
  memLp_id_of_slc hα hP ENNReal.ofNat_ne_top

/-- Directional covariance / Brascamp–Lieb bound:
`Var_P(⟪X, v⟫) ≤ ‖v‖^2 / α`. -/
theorem variance_inner_le_of_slc {d : ℕ} {α : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : 0 < α) (hP : IsStrongLogConcavePrior α P) (v : EuclideanSpace ℝ (Fin d)) :
    variance (fun x ↦ ⟪x, v⟫) P ≤ ‖v‖ ^ 2 / α := by
  obtain ⟨V, _, hV, rfl⟩ := strongConvexOn_of_slc hP
  exact hV.variance_inner_logConcaveMeasure_le hα v

/-- Radial second-moment bound:
`E_P‖X - μ_P‖^2 ≤ d / α`. -/
theorem integral_norm_sub_mean_sq_le_of_slc {d : ℕ} {α : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hα : 0 < α) (hP : IsStrongLogConcavePrior α P) :
    ∫ x, ‖x - signalMean P‖ ^ 2 ∂P ≤ (d : ℝ) / α := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P :=
    memLp_id_of_slc hα hP ENNReal.ofNat_ne_top
  rw [signalMean_def,
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hP2 (∫ x, x ∂P),
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  simp only [Matrix.trace, Matrix.diag_apply]
  have hcoord : ∀ i : Fin d, TauCeti.covMatrix P i i ≤ 1 / α := fun i ↦ by
    rw [TauCeti.covMatrix_apply, covariance_self (by fun_prop : Measurable fun z :
      EuclideanSpace ℝ (Fin d) ↦ z i).aemeasurable]
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have hei_norm : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) = fun z ↦ ⟪z, ei⟫ from
      funext fun z ↦ by simp [ei, EuclideanSpace.inner_single_right]]
    simpa only [hei_norm, one_pow] using variance_inner_le_of_slc hα hP ei
  calc ∑ i : Fin d, TauCeti.covMatrix P i i
      ≤ ∑ _i : Fin d, (1 / α) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) / α := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma logConcaveMeasure_eq_tilted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : E → ℝ) :
    MeasureTheory.logConcaveMeasure V = (volume : Measure E).tilted (fun x ↦ -V x) := by
  rw [MeasureTheory.logConcaveMeasure_def, Measure.tilted]
  congr 1 with x
  rw [MeasureTheory.logConcaveDensity_apply, MeasureTheory.logConcavePartition_def,
    div_eq_inv_mul]

/-- Radial variance bound:
`Var_P(‖X - μ_P‖^2) ≤ 4d / α^2`. -/
theorem variance_norm_sub_mean_sq_le_of_slc {d : ℕ} {α : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hα : 0 < α) (hP : IsStrongLogConcavePrior α P) :
    variance (fun x ↦ ‖x - signalMean P‖ ^ 2) P ≤ 4 * (d : ℝ) / α ^ 2 := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hP4 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 P := memLp_id_four_of_slc hα hP
  obtain ⟨V, _, hV, hPV⟩ := strongConvexOn_of_slc hP
  have hpoinc : P.PoincareInequality (1 / α) := by
    rw [hPV, logConcaveMeasure_eq_tilted V]
    exact MeasureTheory.Measure.poincareInequality_tilted_of_strongConvexOn hV hα
  let m := signalMean P
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - m‖ ^ 2
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hf_lp : MemLp f 2 P := memLp_norm_sq_of_memLp_four (hP4.sub (memLp_const m))
  have hf_deriv : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ f x = 2 • innerSL ℝ (x - m) := fun x ↦
    ((hasFDerivAt_id x).sub_const m).norm_sq.fderiv
  have hgrad_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ f x‖ = 2 * ‖x - m‖ := fun x ↦ by
    rw [hf_deriv x, ← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_natCast,
      Nat.cast_ofNat, innerSL_apply_norm]
  have hgrad_lp : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 P := by
    simp_rw [hgrad_norm]
    exact ((hP4.mono_exponent (by norm_num)).sub (memLp_const m)).norm.const_mul 2
  have hpineq := hpoinc.apply f hf_smooth hf_lp hgrad_lp
  rw [show (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) = fun x ↦ 4 * ‖x - m‖ ^ 2 from
    funext fun x ↦ by rw [hgrad_norm x]; ring, integral_const_mul] at hpineq
  calc variance f P
      ≤ (1 / α) * (4 * ∫ x, ‖x - m‖ ^ 2 ∂P) := hpineq
    _ ≤ (1 / α) * (4 * ((d : ℝ) / α)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (integral_norm_sub_mean_sq_le_of_slc hα hP) (by norm_num))
        (by positivity)
    _ = 4 * (d : ℝ) / α ^ 2 := by ring

end StrongLogConcavityMoments

end Papers.arxiv_2609_33008

end
