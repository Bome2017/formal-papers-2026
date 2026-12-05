module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06290.Operators
public import Papers.arxiv_2609_06290.MeasureFlow
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Spatial Kac Flow, Gaussian Bounds, Uniqueness, and Schwartz Decay

Constructs $f(t, v) = \int_{[1, R]} M_T(v)\,d\mu_t(T)$ from $\mu_t$, proves pointwise Gaussian
bounds, logarithmic growth bound, probability density status, second-moment conservation
$E(f(t)) = 1 - p + pR$, $C^\infty$ time/space regularity, $\partial_t f = Q(f, f)$, global mild
solution status and Gronwall $L^1$ uniqueness, and rapid spatial decay in `SchwartzMap ℝ ℝ`
(`arXiv:2609.06290v1`: `lem:flow`, lines 187–263, 617–618). Formalization notes: None.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2609_06290

/-! ### 1. Temperature-parameterized Gaussian kernel and `kacFlow` (`eq:flow-mixture`) -/

/-- Continuous map `T ↦ M_T(v)` on `[1, R]`. -/
def gaussianTempMap (R v : ℝ) : C(Set.Icc (1 : ℝ) R, ℝ) :=
  ⟨fun T ↦ isotropicGaussianPDF T.1 v, by
    rw [show (fun T : Set.Icc (1 : ℝ) R ↦ isotropicGaussianPDF T.1 v) =
        fun T ↦ (Real.sqrt (2 * π * T.1))⁻¹ * Real.exp (-v ^ 2 / (2 * T.1)) from
      funext fun T ↦ isotropicGaussianPDF_real_apply (lt_of_lt_of_le one_pos T.2.1) v]
    exact (Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.mul
      continuous_subtype_val)) fun T ↦ Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos two_pos
      Real.pi_pos) (lt_of_lt_of_le one_pos T.2.1))).mul (Real.continuous_exp.comp
      (continuous_const.div (continuous_const.mul continuous_subtype_val) fun T ↦
        (mul_pos two_pos (lt_of_lt_of_le one_pos T.2.1)).ne'))⟩

theorem gaussianTempMap_def (R v : ℝ) :
    (gaussianTempMap R v : Set.Icc (1 : ℝ) R → ℝ) = fun T ↦ isotropicGaussianPDF T.1 v := by
  ext T; rw [gaussianTempMap]; rfl

@[simp] theorem gaussianTempMap_apply (R v : ℝ) (T : Set.Icc (1 : ℝ) R) :
    gaussianTempMap R v T = isotropicGaussianPDF T.1 v := by rw [gaussianTempMap]; rfl

private theorem sqrt_mul_isotropicGaussianPDF {R : ℝ} (hR : 0 < R) (v : ℝ) :
    Real.sqrt R * isotropicGaussianPDF R v =
      (Real.sqrt (2 * π))⁻¹ * Real.exp (-v ^ 2 / (2 * R)) := by
  rw [isotropicGaussianPDF_real_apply hR, ← mul_assoc, Real.sqrt_mul (by positivity), mul_inv,
    mul_comm (Real.sqrt (2 * π))⁻¹, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hR),
    one_mul]

/-- Pointwise comparison $M_T(v) \le \sqrt{R}\,M_R(v)$ for $1 \le T \le R$ (line 252). -/
theorem isotropicGaussianPDF_le_sqrt_mul {R T : ℝ} (h1 : 1 ≤ T) (hTR : T ≤ R) (v : ℝ) :
    isotropicGaussianPDF T v ≤ Real.sqrt R * isotropicGaussianPDF R v := by
  have hT : 0 < T := lt_of_lt_of_le one_pos h1; have hR : 0 < R := lt_of_lt_of_le hT hTR
  rw [isotropicGaussianPDF_real_apply hT, sqrt_mul_isotropicGaussianPDF hR]
  refine mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt
    (by nlinarith [Real.pi_pos]))) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)

/-- Supremum norm bound for `gaussianTempMap R v`. -/
theorem norm_gaussianTempMap_le (R v : ℝ) :
    ‖gaussianTempMap R v‖ ≤ Real.sqrt R * isotropicGaussianPDF R v := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg R) (isotropicGaussianPDF_nonneg R v))]
  intro T; rw [Real.norm_eq_abs, gaussianTempMap_apply,
    abs_of_nonneg (isotropicGaussianPDF_nonneg T.1 v)]
  exact isotropicGaussianPDF_le_sqrt_mul T.2.1 T.2.2 v

/-- Spatial Kac flow $f(t, v) = \int_{[1, R]} M_T(v)\,d\mu_t(T)$ (`eq:flow-mixture`). -/
def kacFlow (p R : ℝ) (hR : 1 ≤ R) (t v : ℝ) : ℝ :=
  (kacMeasureFlow p R hR t).toContinuousMapDual (gaussianTempMap R v)

theorem kacFlow_def (p R : ℝ) (hR : 1 ≤ R) : kacFlow p R hR =
    fun t v ↦ (kacMeasureFlow p R hR t).toContinuousMapDual (gaussianTempMap R v) := by
  ext t v; rw [kacFlow]

theorem kacFlow_apply (p R : ℝ) (hR : 1 ≤ R) (t v : ℝ) :
    kacFlow p R hR t v = (kacMeasureFlow p R hR t).toContinuousMapDual (gaussianTempMap R v) := by
  rw [kacFlow]

/-- Positive Jordan-part measure $\mu_t$ on $[1, R]$ associated with `kacMeasureFlow`. -/
def kacFlowMeasure (p R : ℝ) (hR : 1 ≤ R) (t : ℝ) : Measure (Set.Icc (1 : ℝ) R) :=
  (kacMeasureFlow p R hR t).toSignedMeasure.toJordanDecomposition.posPart

theorem kacFlowMeasure_def (p R : ℝ) (hR : 1 ≤ R) (t : ℝ) : kacFlowMeasure p R hR t =
    (kacMeasureFlow p R hR t).toSignedMeasure.toJordanDecomposition.posPart := by
  rw [kacFlowMeasure]

instance instIsFiniteMeasureKacFlowMeasure (p R : ℝ) (hR : 1 ≤ R) (t : ℝ) :
    IsFiniteMeasure (kacFlowMeasure p R hR t) := by rw [kacFlowMeasure_def]; infer_instance

/-- Positive-measure identification of `kacMeasureFlow p R hR t` via `kacFlowMeasure`. -/
theorem kacMeasureFlow_eq_ofMeasure_kacFlowMeasure {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    kacMeasureFlow p R hR t = RadonSignedMeasure.ofMeasure (kacFlowMeasure p R hR t) := by
  simpa only [← kacFlowMeasure_def] using
    eq_ofMeasure_posPart_of_nonneg (kacMeasureFlow_prob hR hp0 hp1 ht).1

/-- Probability measure status of `kacFlowMeasure p R hR t` for $t \ge 0$. -/
theorem isProbabilityMeasure_kacFlowMeasure {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (kacFlowMeasure p R hR t) := by
  have hnorm := (kacMeasureFlow_prob hR hp0 hp1 ht).2
  rw [kacMeasureFlow_eq_ofMeasure_kacFlowMeasure hR hp0 hp1 ht,
    RadonSignedMeasure.norm_ofMeasure, measureReal_def] at hnorm
  exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top _ Set.univ), hnorm, ENNReal.ofReal_one]⟩

/-- Integral representation $f(t, v) = \int_{[1, R]} M_T(v)\,d\mu_t(T)$ (`eq:flow-mixture`). -/
theorem kacFlow_eq_integral {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) (v : ℝ) : kacFlow p R hR t v =
      ∫ T : Set.Icc (1 : ℝ) R, isotropicGaussianPDF T.1 v ∂(kacFlowMeasure p R hR t) := by
  rw [kacFlow_apply, kacMeasureFlow_eq_ofMeasure_kacFlowMeasure hR hp0 hp1 ht,
    RadonSignedMeasure.toContinuousMapDual_ofMeasure]; simp only [gaussianTempMap_apply]

/-- Initial condition $f(0) = f_R$. -/
theorem kacFlow_zero (p R : ℝ) (hR : 1 ≤ R) : kacFlow p R hR 0 = twoTempMixture p R := by
  ext v; rw [kacFlow_apply, kacMeasureFlow_zero, kacInitMeasure_toContinuousMapDual,
    twoTempMixture_apply]; simp only [gaussianTempMap_apply]

/-- Spatial evenness $f(t, -v) = f(t, v)$. -/
theorem kacFlow_even (p R : ℝ) (hR : 1 ≤ R) (t v : ℝ) :
    kacFlow p R hR t (-v) = kacFlow p R hR t v := by
  rw [kacFlow_apply, show gaussianTempMap R (-v) = gaussianTempMap R v from
    ContinuousMap.ext fun T ↦ by simp [isotropicGaussianPDF_neg], ← kacFlow_apply]

/-! ### 2. Gaussian bounds, log bound, density status, and second-moment conservation -/

/-- Upper bound $f(t, v) \le \sqrt{R}\,M_R(v)$ (`eq:flow-bounds`). -/
theorem kacFlow_upper_bound {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) (v : ℝ) : kacFlow p R hR t v ≤ Real.sqrt R * isotropicGaussianPDF R v :=
  calc kacFlow p R hR t v
      ≤ ‖evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v) (kacMeasureFlow p R hR t)‖ := by
        rw [evalTempCLM_apply, ← kacFlow_apply, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v)‖ * ‖kacMeasureFlow p R hR t‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖gaussianTempMap R v‖ * 1 := mul_le_mul (norm_evalTempCLM_le _)
        (kacMeasureFlow_prob hR hp0 hp1 ht).2.le (norm_nonneg _) (norm_nonneg _)
    _ ≤ Real.sqrt R * isotropicGaussianPDF R v := by
        rw [mul_one]; exact norm_gaussianTempMap_le R v

/-- Pointwise lower bound $p e^{-t} M_R(v) \le f(t, v)$. -/
theorem kacFlow_lower_bound {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) (v : ℝ) : p * Real.exp (-t) * isotropicGaussianPDF R v ≤ kacFlow p R hR t v := by
  have hle := le_iff_toContinuousMapDual.mp (kacMeasureFlow_lower_bound hR hp0 hp1 ht)
    (gaussianTempMap R v) fun T ↦ isotropicGaussianPDF_nonneg T.1 v
  rw [← evalTempCLM_apply, map_smul, smul_eq_mul, evalTempCLM_apply,
    kacInitMeasure_toContinuousMapDual, ← kacFlow_apply] at hle
  simp only [gaussianTempMap_apply] at hle
  have h1 : 0 ≤ (1 - p) * isotropicGaussianPDF 1 v :=
    mul_nonneg (sub_nonneg.mpr hp1) (isotropicGaussianPDF_nonneg 1 v)
  nlinarith [Real.exp_pos (-t)]

/-- Uniform lower bound $p e^{-T_0} M_R(v) \le f(t, v)$ for $0 \le t \le T_0$ (`eq:flow-bounds`). -/
theorem kacFlow_lower_bound_of_le {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t T₀ : ℝ} (ht : 0 ≤ t) (htT : t ≤ T₀) (v : ℝ) :
    p * Real.exp (-T₀) * isotropicGaussianPDF R v ≤ kacFlow p R hR t v := by
  refine le_trans ?_ (kacFlow_lower_bound hR hp0 hp1 ht v)
  have hMR := isotropicGaussianPDF_nonneg R v; gcongr

/-- Strict positivity $0 < f(t, v)$ for $0 < p \le 1$, $t \ge 0$. -/
theorem kacFlow_pos {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (v : ℝ) : 0 < kacFlow p R hR t v :=
  lt_of_lt_of_le (mul_pos (mul_pos hp0 (Real.exp_pos _))
    (isotropicGaussianPDF_pos (by linarith) v)) (kacFlow_lower_bound hR hp0.le hp1 ht v)

/-- Quadratic logarithmic growth bound $|\log f(t, v)| \le C (1 + v^2)$ for $t \in [0, T_0]$. -/
theorem kacFlow_log_abs_le {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) {T₀ : ℝ}
    (hT₀ : 0 ≤ T₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ v : ℝ,
      |Real.log (kacFlow p R hR t v)| ≤ C * (1 + v ^ 2) := by
  have hRpos : 0 < R := by linarith
  let C : ℝ := |Real.log ((Real.sqrt (2 * π))⁻¹)| + |Real.log p| + T₀ +
    |Real.log (Real.sqrt (2 * π * R))| + (2 * R)⁻¹
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun t ht v ↦ ?_⟩
  have hlo := kacFlow_lower_bound_of_le hR hp0.le hp1 ht.1 ht.2 v
  have hhi := kacFlow_upper_bound hR hp0.le hp1 ht.1 v
  have hlopos : 0 < p * Real.exp (-T₀) * isotropicGaussianPDF R v :=
    mul_pos (mul_pos hp0 (Real.exp_pos _)) (isotropicGaussianPDF_pos hRpos v)
  have hlog_lo := Real.log_le_log hlopos hlo
  have hlog_hi := Real.log_le_log (lt_of_lt_of_le hlopos hlo) hhi
  have hlo_eq : Real.log (p * Real.exp (-T₀) * isotropicGaussianPDF R v) =
      Real.log p - T₀ - Real.log (Real.sqrt (2 * π * R)) - v ^ 2 / (2 * R) := by
    rw [isotropicGaussianPDF_real_apply hRpos,
      Real.log_mul (mul_pos hp0 (Real.exp_pos _)).ne' (by positivity),
      Real.log_mul hp0.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]; ring
  have hhi_eq : Real.log (Real.sqrt R * isotropicGaussianPDF R v) =
      Real.log ((Real.sqrt (2 * π))⁻¹) - v ^ 2 / (2 * R) := by
    rw [sqrt_mul_isotropicGaussianPDF hRpos, Real.log_mul (inv_ne_zero
      (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hinv_le : (2 * R)⁻¹ ≤ C := by
    dsimp only [C]
    linarith [abs_nonneg (Real.log p), abs_nonneg (Real.log ((Real.sqrt (2 * π))⁻¹)),
      abs_nonneg (Real.log (Real.sqrt (2 * π * R)))]
  have hv2 : v ^ 2 / (2 * R) ≤ C * v ^ 2 := by
    rw [div_eq_mul_inv, mul_comm (v ^ 2)]; exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg v)
  have hCsplit : C * (1 + v ^ 2) = C + C * v ^ 2 := by ring
  have ha : -Real.log (p * Real.exp (-T₀) * isotropicGaussianPDF R v) ≤ C * (1 + v ^ 2) := by
    rw [hlo_eq, hCsplit]; dsimp only [C]; linarith [neg_le_abs (Real.log p),
      le_abs_self (Real.log (Real.sqrt (2 * π * R))),
      abs_nonneg (Real.log ((Real.sqrt (2 * π))⁻¹)), show (0 : ℝ) ≤ (2 * R)⁻¹ by positivity]
  have hb : Real.log (Real.sqrt R * isotropicGaussianPDF R v) ≤ C * (1 + v ^ 2) := by
    rw [hhi_eq, hCsplit]; dsimp only [C]; linarith [le_abs_self (Real.log ((Real.sqrt (2 * π))⁻¹)),
      abs_nonneg (Real.log p), abs_nonneg (Real.log (Real.sqrt (2 * π * R))),
      show (0 : ℝ) ≤ (2 * R)⁻¹ by positivity, show (0 : ℝ) ≤ v ^ 2 / (2 * R) by positivity,
      mul_nonneg hC0 (sq_nonneg v)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem continuous_isotropicGaussianPDF_Icc (R : ℝ) :
    Continuous (fun p : ℝ × Set.Icc (1 : ℝ) R ↦ isotropicGaussianPDF p.2.1 p.1) := by
  rw [show (fun p : ℝ × Set.Icc (1 : ℝ) R ↦ isotropicGaussianPDF p.2.1 p.1) =
      fun p ↦ (Real.sqrt (2 * π * p.2.1))⁻¹ * Real.exp (-p.1 ^ 2 / (2 * p.2.1)) from
    funext fun p ↦ isotropicGaussianPDF_real_apply (lt_of_lt_of_le one_pos p.2.2.1) p.1]
  exact (Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd))) fun p ↦ Real.sqrt_ne_zero'.mpr
    (mul_pos (mul_pos two_pos Real.pi_pos) (lt_of_lt_of_le one_pos p.2.2.1))).mul
    (Real.continuous_exp.comp ((continuous_fst.pow 2).neg.div (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)) fun p ↦
      (mul_pos two_pos (lt_of_lt_of_le one_pos p.2.2.1)).ne'))

private theorem integrable_isotropicGaussianPDF_prod {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : ℝ × Set.Icc (1 : ℝ) R ↦ isotropicGaussianPDF q.2.1 q.1)
      (volume.prod (kacFlowMeasure p R hR t)) :=
  have := isProbabilityMeasure_kacFlowMeasure hR hp0 hp1 ht
  Integrable.mono' (((integrable_isotropicGaussianPDF (E := ℝ) R).const_mul
    (Real.sqrt R)).comp_fst (kacFlowMeasure p R hR t))
    (continuous_isotropicGaussianPDF_Icc R).measurable.aestronglyMeasurable
    (ae_of_all _ fun ⟨v, T⟩ ↦ by
      dsimp only; rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg _ _)]
      exact isotropicGaussianPDF_le_sqrt_mul T.2.1 T.2.2 v)

/-- For $0 \le p \le 1$, $R \ge 1$, and $t \ge 0$, $f(t)$ is a probability density. -/
theorem kacFlow_isProbabilityDensity {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityDensity (kacFlow p R hR t) := by
  have := isProbabilityMeasure_kacFlowMeasure hR hp0 hp1 ht
  have hprod := integrable_isotropicGaussianPDF_prod hR hp0 hp1 ht
  refine ⟨fun v ↦ le_trans (mul_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)
      (isotropicGaussianPDF_nonneg _ _)) (kacFlow_lower_bound hR hp0 hp1 ht v), ?_, ?_⟩
  · rw [show kacFlow p R hR t = fun x ↦
        ∫ T : Set.Icc (1 : ℝ) R, isotropicGaussianPDF T.1 x ∂(kacFlowMeasure p R hR t) from
      funext (kacFlow_eq_integral hR hp0 hp1 ht)]
    exact hprod.integral_prod_left
  · simp_rw [kacFlow_eq_integral hR hp0 hp1 ht]; rw [integral_integral_swap hprod]
    rw [integral_congr_ae (ae_of_all _ fun T ↦
        integral_isotropicGaussianPDF (lt_of_lt_of_le one_pos T.2.1)),
      integral_const, Measure.real_def, measure_univ]; simp

private theorem integrable_norm_sq_mul_isotropicGaussianPDF_prod {p R : ℝ} (hR : 1 ≤ R)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : ℝ × Set.Icc (1 : ℝ) R ↦ ‖q.1‖ ^ 2 * isotropicGaussianPDF q.2.1 q.1)
      (volume.prod (kacFlowMeasure p R hR t)) := by
  have := isProbabilityMeasure_kacFlowMeasure hR hp0 hp1 ht
  have hcont : Continuous
      (fun q : ℝ × Set.Icc (1 : ℝ) R ↦ ‖q.1‖ ^ 2 * isotropicGaussianPDF q.2.1 q.1) :=
    ((continuous_norm.comp continuous_fst).pow 2).mul (continuous_isotropicGaussianPDF_Icc R)
  refine Integrable.mono' (((integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) R).const_mul
    (Real.sqrt R)).comp_fst (kacFlowMeasure p R hR t)) hcont.measurable.aestronglyMeasurable
    (ae_of_all _ fun ⟨v, T⟩ ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ‖v‖) (isotropicGaussianPDF_nonneg _ _))]
  calc ‖v‖ ^ 2 * isotropicGaussianPDF T.1 v ≤ ‖v‖ ^ 2 * (Real.sqrt R * isotropicGaussianPDF R v) :=
        mul_le_mul_of_nonneg_left (isotropicGaussianPDF_le_sqrt_mul T.2.1 T.2.2 v) (sq_nonneg ‖v‖)
    _ = Real.sqrt R * (‖v‖ ^ 2 * isotropicGaussianPDF R v) := by ring

/-- Finite second moment of $f(t)$ for $0 \le p \le 1$, $R \ge 1$, $t \ge 0$. -/
theorem kacFlow_hasFiniteSecondMoment {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : HasFiniteSecondMoment (kacFlow p R hR t) :=
  ⟨kacFlow_isProbabilityDensity hR hp0 hp1 ht, by simpa only [kacFlow_eq_integral hR hp0 hp1 ht,
    integral_const_mul] using
    (integrable_norm_sq_mul_isotropicGaussianPDF_prod hR hp0 hp1 ht).integral_prod_left⟩

private def tempIdMap (R : ℝ) : C(Set.Icc (1 : ℝ) R, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private theorem angularAvg_cos_sin_sq :
    angularAvg (fun θ ↦ Real.cos θ ^ 2) = 1 / 2 ∧ angularAvg (fun θ ↦ Real.sin θ ^ 2) = 1 / 2 := by
  have hsin : angularAvg (fun θ ↦ Real.sin θ ^ 2) = angularAvg (fun θ ↦ Real.cos θ ^ 2) := by
    rw [← angularAvg_add_right (fun θ ↦ by simp [Real.sin_add_two_pi]) (π / 2)]
    exact angularAvg_congr fun θ _ ↦ by simp [Real.sin_add_pi_div_two]
  have hsum : angularAvg (fun θ ↦ Real.cos θ ^ 2) + angularAvg (fun θ ↦ Real.sin θ ^ 2) = 1 := by
    rw [← angularAvg_add ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).intervalIntegrable _ _)]
    simp_rw [Real.cos_sq_add_sin_sq, angularAvg_const]
  exact ⟨by linarith, by linarith⟩

private theorem kacTempBilinear_tempIdMap {R : ℝ} {μ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)}
    (hμ0 : 0 ≤ μ) (hμ1 : ‖μ‖ = 1) : (kacTempBilinear R μ μ).toContinuousMapDual (tempIdMap R) =
      μ.toContinuousMapDual (tempIdMap R) := by
  have hker (a : Set.Icc (1 : ℝ) R) : kacTempKernel R (tempIdMap R) a =
      (a.1 / 2) • (1 : C(Set.Icc (1 : ℝ) R, ℝ)) + (1 / 2 : ℝ) • tempIdMap R := by
    ext b; simp only [kacTempKernel_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, tempIdMap, ContinuousMap.coe_mk, tempBlend_coe]
    rw [angularAvg_add ((by fun_prop : Continuous fun θ ↦ a.1 * Real.cos θ ^ 2).intervalIntegrable
      _ _) ((by fun_prop : Continuous fun θ ↦ b.1 * Real.sin θ ^ 2).intervalIntegrable _ _),
      angularAvg_const_mul, angularAvg_const_mul,
      angularAvg_cos_sin_sq.1, angularAvg_cos_sin_sq.2]; ring
  have houter : kacTempOuter R μ (tempIdMap R) = (1 / 2 : ℝ) • tempIdMap R +
      ((1 / 2 : ℝ) * μ.toContinuousMapDual (tempIdMap R)) • (1 : C(Set.Icc (1 : ℝ) R, ℝ)) := by
    ext a; rw [kacTempOuter_apply, hker a, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← norm_eq_toContinuousMapDual_one hμ0, hμ1]; simp [tempIdMap]; ring
  rw [kacTempBilinear_integral, houter, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← norm_eq_toContinuousMapDual_one hμ0, hμ1]; ring

/-- Conservation of second moment: $\int_{\mathbb{R}} v^2 f(t, v)\,dv = 1 - p + pR$
(lines 617–618). -/
theorem kacFlow_secondMoment {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : densitySecondMoment (kacFlow p R hR t) = 1 - p + p * R := by
  have := isProbabilityMeasure_kacFlowMeasure hR hp0 hp1 ht
  have hprod := integrable_norm_sq_mul_isotropicGaussianPDF_prod hR hp0 hp1 ht
  have hmom_dual : densitySecondMoment (kacFlow p R hR t) =
      (kacMeasureFlow p R hR t).toContinuousMapDual (tempIdMap R) := by
    rw [densitySecondMoment_def]; simp_rw [kacFlow_eq_integral hR hp0 hp1 ht, ← integral_const_mul]
    rw [integral_integral_swap hprod]
    simp_rw [fun T : Set.Icc (1 : ℝ) R ↦ show (∫ v : ℝ, ‖v‖ ^ 2 * isotropicGaussianPDF T.1 v) =
        T.1 by rw [← densitySecondMoment_def, densitySecondMoment_isotropicGaussianPDF
          (lt_of_lt_of_le one_pos T.2.1), Module.finrank_self, Nat.cast_one, one_mul]]
    rw [kacMeasureFlow_eq_ofMeasure_kacFlowMeasure hR hp0 hp1 ht,
      RadonSignedMeasure.toContinuousMapDual_ofMeasure]; rfl
  let φ : ℝ → ℝ := fun s ↦ (kacMeasureFlow p R hR s).toContinuousMapDual (tempIdMap R)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ 0 (Set.Ici 0) s := fun s hs ↦ by
    have hsp := kacMeasureFlow_prob hR hp0 hp1 hs
    have hval : evalTempCLM (Set.Icc (1 : ℝ) R) (tempIdMap R) (kacTempBilinear R
        (kacMeasureFlow p R hR s) (kacMeasureFlow p R hR s) - kacMeasureFlow p R hR s) = 0 := by
      rw [map_sub, evalTempCLM_apply, evalTempCLM_apply,
        kacTempBilinear_tempIdMap hsp.1 hsp.2, sub_self]
    exact (hval ▸ (evalTempCLM _ (tempIdMap R)).hasFDerivAt.comp_hasDerivWithinAt s
      (kacMeasureFlow_hasDerivWithinAt hR hp0 hp1 hs)).congr
      (fun _ _ ↦ (evalTempCLM_apply _ _).symm) (evalTempCLM_apply _ _).symm
  have hconst := (convex_Ici 0).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hderiv
    (fun _ _ ↦ by rw [norm_zero]) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  rw [hmom_dual, show (kacMeasureFlow p R hR t).toContinuousMapDual (tempIdMap R) = φ t from rfl,
    hconst]; dsimp only [φ]
  rw [kacMeasureFlow_zero, kacInitMeasure_toContinuousMapDual]
  simp only [tempIdMap, ContinuousMap.coe_mk]; ring

/-! ### 3. Time regularity, PDE `∂_t f = Q(f, f)`, mild solution, and uniqueness (`lem:flow`) -/

/-- Smoothness of $t \mapsto f(t, v)$ on $[0, \infty)$ (`lem:flow`). -/
theorem kacFlow_contDiffOn_time (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ℝ) :
    ContDiffOn ℝ ∞ (fun t ↦ kacFlow p R hR t v) (Set.Ici 0) :=
  ((evalTempCLM _ (gaussianTempMap R v)).contDiff.comp_contDiffOn
    (kacMeasureFlow_contDiffOn hR hp0 hp1)).congr fun _ _ ↦
    (kacFlow_apply _ _ _ _ _).trans (evalTempCLM_apply _ _).symm

/-- Explicit time-derivative bound $\|\partial_t^j f(t, v)\| \le j!\,2^j \sqrt{R}\,M_R(v)$. -/
theorem kacFlow_norm_iteratedDerivWithin_time_le {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    ‖iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t‖ ≤
      (j.factorial : ℝ) * (2 : ℝ) ^ j * (Real.sqrt R * isotropicGaussianPDF R v) := by
  simp_rw [kacFlow_apply]
  rw [evalTempCLM_iteratedDerivWithin (gaussianTempMap R v)
    (kacMeasureFlow_contDiffOn hR hp0 hp1) j ht, ← evalTempCLM_apply]
  refine ((evalTempCLM _ (gaussianTempMap R v)).le_opNorm _).trans ?_
  refine (mul_le_mul (norm_evalTempCLM_le _)
    (kacMeasureFlow_norm_iteratedDerivWithin_le hR hp0 hp1 j ht)
    (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw [mul_comm ‖gaussianTempMap R v‖]
  exact mul_le_mul_of_nonneg_left (norm_gaussianTempMap_le R v) (by positivity)

/-- Uniform time-derivative bound on $[0, \infty)$ (`eq:flow-bounds`). -/
theorem kacFlow_iteratedDerivWithin_time_le {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ C : ℕ → ℝ, ∀ (j : ℕ) {t : ℝ}, 0 ≤ t → ∀ v : ℝ,
      ‖iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t‖ ≤
        C j * Real.sqrt R * isotropicGaussianPDF R v :=
  ⟨fun j ↦ (j.factorial : ℝ) * (2 : ℝ) ^ j, fun j _ ht v ↦
    (kacFlow_norm_iteratedDerivWithin_time_le hR hp0 hp1 j ht v).trans_eq (by ring)⟩

/-- Time-derivative bound $|\partial_t^j f(t, v)| \le C_{j,R} M_R(v)$ for $0 \le t \le T_0$
(`eq:flow-bounds`). -/
theorem kacFlow_iteratedDerivWithin_time_le_on {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (j : ℕ) (T₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ v : ℝ,
      ‖iteratedDerivWithin j (fun s ↦ kacFlow p R hR s v) (Set.Ici 0) t‖ ≤
        C * isotropicGaussianPDF R v :=
  ⟨(j.factorial : ℝ) * (2 : ℝ) ^ j * Real.sqrt R, by positivity, fun _ ht v ↦
    (kacFlow_norm_iteratedDerivWithin_time_le hR hp0 hp1 j ht.1 v).trans_eq (by ring)⟩

private theorem isotropicGaussianPDF_rot_mul_eq (R v vStar θ : ℝ) :
    isotropicGaussianPDF R (kacVel' v vStar θ) *
      isotropicGaussianPDF R (kacVelStar' v vStar θ) =
    isotropicGaussianPDF R v * isotropicGaussianPDF R vStar := by
  by_cases hR : 0 < R
  · simp_rw [isotropicGaussianPDF_real_apply hR]
    have hsplit (x y : ℝ) : (Real.sqrt (2 * π * R))⁻¹ * Real.exp (-x ^ 2 / (2 * R)) *
        ((Real.sqrt (2 * π * R))⁻¹ * Real.exp (-y ^ 2 / (2 * R))) =
        (Real.sqrt (2 * π * R))⁻¹ * (Real.sqrt (2 * π * R))⁻¹ *
          Real.exp (-(x ^ 2 + y ^ 2) / (2 * R)) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    rw [hsplit, kacVel'_sq_add_kacVelStar'_sq, ← hsplit]
  · simp [isotropicGaussianPDF_of_nonpos (le_of_not_gt hR)]

private theorem sqrt_mul_isotropicGaussianPDF_rot {R : ℝ} (hR : 0 ≤ R) (v vStar θ : ℝ) :
    (Real.sqrt R * isotropicGaussianPDF R (kacVel' v vStar θ)) *
      (Real.sqrt R * isotropicGaussianPDF R (kacVelStar' v vStar θ)) =
      R * isotropicGaussianPDF R v * isotropicGaussianPDF R vStar := by
  calc _ = (Real.sqrt R * Real.sqrt R) * (isotropicGaussianPDF R (kacVel' v vStar θ) *
          isotropicGaussianPDF R (kacVelStar' v vStar θ)) := by ring
    _ = R * isotropicGaussianPDF R v * isotropicGaussianPDF R vStar := by
        rw [Real.mul_self_sqrt hR, isotropicGaussianPDF_rot_mul_eq, mul_assoc]

private theorem kacTempBilinear_dual_gaussian_ofMeasure {R : ℝ}
    (ρ₁ ρ₂ : Measure (Set.Icc (1 : ℝ) R)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (v : ℝ) :
    (kacTempBilinear R (RadonSignedMeasure.ofMeasure ρ₁)
        (RadonSignedMeasure.ofMeasure ρ₂)).toContinuousMapDual (gaussianTempMap R v) =
      kacGain (fun w ↦ (RadonSignedMeasure.ofMeasure ρ₁).toContinuousMapDual (gaussianTempMap R w))
        (fun w ↦ (RadonSignedMeasure.ofMeasure ρ₂).toContinuousMapDual (gaussianTempMap R w))
        v := by
  let g₁ := fun w ↦ (RadonSignedMeasure.ofMeasure ρ₁).toContinuousMapDual (gaussianTempMap R w)
  let g₂ := fun w ↦ (RadonSignedMeasure.ofMeasure ρ₂).toContinuousMapDual (gaussianTempMap R w)
  have hg₁ w : g₁ w = ∫ a : Set.Icc (1 : ℝ) R, isotropicGaussianPDF a.1 w ∂ρ₁ := by
    simp only [g₁, RadonSignedMeasure.toContinuousMapDual_ofMeasure, gaussianTempMap_apply]
  have hg₂ w : g₂ w = ∫ b : Set.Icc (1 : ℝ) R, isotropicGaussianPDF b.1 w ∂ρ₂ := by
    simp only [g₂, RadonSignedMeasure.toContinuousMapDual_ofMeasure, gaussianTempMap_apply]
  have hslice (θ : ℝ) : Integrable (Function.uncurry fun vStar
      (p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R) ↦ isotropicGaussianPDF p.1.1 (kacVel' v vStar θ) *
        isotropicGaussianPDF p.2.1 (kacVelStar' v vStar θ)) (volume.prod (ρ₁.prod ρ₂)) := by
    have hcont : Continuous (fun q : ℝ × Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R ↦
        isotropicGaussianPDF q.2.1.1 (kacVel' v q.1 θ) *
          isotropicGaussianPDF q.2.2.1 (kacVelStar' v q.1 θ)) := by
      simp_rw [kacVel'_apply, kacVelStar'_apply]
      exact ((continuous_isotropicGaussianPDF_Icc R).comp (((continuous_const.mul
        continuous_const).sub (continuous_fst.mul continuous_const)).prodMk
        (continuous_fst.comp continuous_snd))).mul ((continuous_isotropicGaussianPDF_Icc R).comp
        (((continuous_const.mul continuous_const).add (continuous_fst.mul
          continuous_const)).prodMk (continuous_snd.comp continuous_snd)))
    refine Integrable.mono' (((integrable_isotropicGaussianPDF (E := ℝ) R).const_mul
      (R * isotropicGaussianPDF R v)).comp_fst (ρ₁.prod ρ₂)) hcont.measurable.aestronglyMeasurable
      (ae_of_all _ fun ⟨vStar, ⟨a, b⟩⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg
      (mul_nonneg (isotropicGaussianPDF_nonneg _ _) (isotropicGaussianPDF_nonneg _ _))]
    exact (mul_le_mul (isotropicGaussianPDF_le_sqrt_mul a.2.1 a.2.2 _)
      (isotropicGaussianPDF_le_sqrt_mul b.2.1 b.2.2 _) (isotropicGaussianPDF_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _))).trans_eq
      (sqrt_mul_isotropicGaussianPDF_rot (le_trans zero_le_one (a.2.1.trans a.2.2)) v vStar θ)
  have hθ_int : Integrable (Function.uncurry fun θ
      (p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R) ↦
        isotropicGaussianPDF (tempBlend p.1 p.2 θ).1 v)
      ((volume.restrict (Set.uIoc 0 (2 * π))).prod (ρ₁.prod ρ₂)) := by
    have hcont : Continuous (fun q : ℝ × Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R ↦
        isotropicGaussianPDF (tempBlend q.2.1 q.2.2 q.1).1 v) :=
      (continuous_isotropicGaussianPDF_Icc R).comp (continuous_const.prodMk
        (Continuous.subtype_mk (by simp_rw [tempBlend_coe]; fun_prop) _))
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * π))) := ⟨by
      rw [Measure.restrict_apply .univ, Set.univ_inter, Real.volume_uIoc]
      exact ENNReal.ofReal_lt_top⟩
    refine Integrable.mono' (integrable_const (Real.sqrt R * isotropicGaussianPDF R v))
      hcont.measurable.aestronglyMeasurable (ae_of_all _ fun ⟨θ, ⟨a, b⟩⟩ ↦ ?_)
    dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg _ _)]
    exact isotropicGaussianPDF_le_sqrt_mul (tempBlend a b θ).2.1 (tempBlend a b θ).2.2 v
  have hrhs : kacGain g₁ g₂ v = ∫ p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R,
      kacTempKernel R (gaussianTempMap R v) p.1 p.2 ∂(ρ₁.prod ρ₂) := by
    rw [kacGain_apply, angularAvg_apply]
    have hinner (θ : ℝ) : (∫ vStar : ℝ, g₁ (kacVel' v vStar θ) * g₂ (kacVelStar' v vStar θ)) =
        ∫ p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R,
          isotropicGaussianPDF (tempBlend p.1 p.2 θ).1 v ∂(ρ₁.prod ρ₂) := by
      simp_rw [hg₁, hg₂, ← integral_prod_mul]; rw [integral_integral_swap (hslice θ)]
      refine integral_congr_ae (ae_of_all _ fun ⟨a, b⟩ ↦ ?_); dsimp only; rw [tempBlend_coe]
      exact integral_kacVel'_isotropicGaussianPDF (lt_of_lt_of_le one_pos a.2.1)
        (lt_of_lt_of_le one_pos b.2.1) v θ
    simp_rw [hinner]; rw [intervalIntegral_integral_swap hθ_int, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ⟨a, b⟩ ↦ by
      simp only [kacTempKernel_apply, angularAvg_apply, gaussianTempMap_apply])
  have hker_int : Integrable (fun p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R ↦
      kacTempKernel R (gaussianTempMap R v) p.1 p.2) (ρ₁.prod ρ₂) :=
    Integrable.mono' (integrable_const (Real.sqrt R * isotropicGaussianPDF R v))
      (continuous_eval.comp (((continuous_kacTempKernel R (gaussianTempMap R v)).comp
        continuous_fst).prodMk continuous_snd)).measurable.aestronglyMeasurable
      (ae_of_all _ fun ⟨a, b⟩ ↦ ((kacTempKernel R (gaussianTempMap R v) a).norm_coe_le_norm
        b).trans ((norm_kacTempKernel_le R (gaussianTempMap R v) a).trans
        (norm_gaussianTempMap_le R v)))
  rw [kacTempBilinear_integral, RadonSignedMeasure.toContinuousMapDual_ofMeasure]
  refine (Eq.trans ?_ hrhs.symm); rw [integral_prod _ hker_int]
  exact integral_congr_ae (ae_of_all _ fun a ↦ by
    rw [kacTempOuter_apply, RadonSignedMeasure.toContinuousMapDual_ofMeasure])

/-- Pairing `kacTempBilinear R (μ_t, μ_t)` against `T ↦ M_T(v)` recovers `P(f(t), f(t))(v)`. -/
theorem kacTempBilinear_kacMeasureFlow_gaussian {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    (kacTempBilinear R (kacMeasureFlow p R hR t)
      (kacMeasureFlow p R hR t)).toContinuousMapDual (gaussianTempMap R v) =
      kacGain (kacFlow p R hR t) (kacFlow p R hR t) v := by
  have heq := kacMeasureFlow_eq_ofMeasure_kacFlowMeasure hR hp0 hp1 ht
  simpa only [← heq, ← kacFlow_apply] using
    kacTempBilinear_dual_gaussian_ofMeasure (kacFlowMeasure p R hR t) (kacFlowMeasure p R hR t) v

/-- Spatial continuity of $v \mapsto f(t, v)$ for $t \ge 0$. -/
theorem kacFlow_continuous_space {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : Continuous (kacFlow p R hR t) := by
  have := isProbabilityMeasure_kacFlowMeasure hR hp0 hp1 ht
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
  rw [show kacFlow p R hR t = fun v ↦
      ∫ T : Set.Icc (1 : ℝ) R, isotropicGaussianPDF T.1 v ∂(kacFlowMeasure p R hR t) from
    funext (kacFlow_eq_integral hR hp0 hp1 ht)]
  refine continuous_of_dominated (bound := fun _ ↦ Real.sqrt R * (Real.sqrt (2 * π * R))⁻¹)
    (fun v ↦ ((continuous_isotropicGaussianPDF_Icc R).comp
      (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable)
    (fun v ↦ ae_of_all _ fun T ↦ ?_) (integrable_const _) (ae_of_all _ fun T ↦
      (continuous_isotropicGaussianPDF_Icc R).comp (continuous_id.prodMk continuous_const))
  rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg _ _)]
  refine (isotropicGaussianPDF_le_sqrt_mul T.2.1 T.2.2 v).trans ?_
  rw [isotropicGaussianPDF_real_apply hRpos]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg v))
      (by positivity)))) (Real.sqrt_nonneg R)

/-- Collision operator decomposition $Q(f(t), f(t)) = P(f(t), f(t)) - f(t)$ for $t \ge 0$. -/
theorem kacCollision_kacFlow_eq_kacGain_sub {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v =
      kacGain (kacFlow p R hR t) (kacFlow p R hR t) v - kacFlow p R hR t v := by
  have hprob := kacFlow_isProbabilityDensity hR hp0 hp1 ht
  have hcont := kacFlow_continuous_space hR hp0 hp1 ht
  have hbd (θ vStar : ℝ) :
      ‖kacFlow p R hR t (kacVel' v vStar θ) * kacFlow p R hR t (kacVelStar' v vStar θ)‖ ≤
        R * isotropicGaussianPDF R v * isotropicGaussianPDF R vStar := by
    rw [Real.norm_of_nonneg (mul_nonneg (hprob.nonneg _) (hprob.nonneg _))]
    exact (mul_le_mul (kacFlow_upper_bound hR hp0 hp1 ht _)
      (kacFlow_upper_bound hR hp0 hp1 ht _) (hprob.nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _))).trans_eq
      (sqrt_mul_isotropicGaussianPDF_rot (le_trans zero_le_one hR) v vStar θ)
  have hslice_int (θ : ℝ) : Integrable (fun vStar ↦
      kacFlow p R hR t (kacVel' v vStar θ) * kacFlow p R hR t (kacVelStar' v vStar θ)) volume :=
    Integrable.mono' ((integrable_isotropicGaussianPDF (E := ℝ) R).const_mul
      (R * isotropicGaussianPDF R v)) ((hcont.comp (by simp_rw [kacVel'_def]; fun_prop)).mul
      (hcont.comp (by simp_rw [kacVelStar'_def]; fun_prop))).measurable.aestronglyMeasurable
      (ae_of_all _ (hbd θ))
  have hθ_cont : Continuous (fun θ ↦ ∫ vStar : ℝ,
      kacFlow p R hR t (kacVel' v vStar θ) * kacFlow p R hR t (kacVelStar' v vStar θ)) :=
    continuous_of_dominated (fun θ ↦ (hslice_int θ).aestronglyMeasurable)
      (fun θ ↦ ae_of_all _ (hbd θ)) ((integrable_isotropicGaussianPDF (E := ℝ) R).const_mul
      (R * isotropicGaussianPDF R v)) (ae_of_all _ fun vStar ↦
      (hcont.comp (by simp_rw [kacVel'_def]; fun_prop)).mul
        (hcont.comp (by simp_rw [kacVelStar'_def]; fun_prop)))
  rw [kacCollision_eq_kacGain_sub hprob.integrable (fun θ _ ↦ hslice_int θ)
    (hθ_cont.intervalIntegrable 0 (2 * π)), hprob.integral_eq_one, mul_one]

/-- Pointwise Kac PDE $\partial_t f(t, v) = Q(f(t), f(t))(v)$ on $[0, \infty)$ (`lem:flow`). -/
theorem kacFlow_hasDerivWithinAt {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    HasDerivWithinAt (fun s ↦ kacFlow p R hR s v)
      (kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v) (Set.Ici 0) t := by
  have h0 := (evalTempCLM _ (gaussianTempMap R v)).hasFDerivAt.comp_hasDerivWithinAt t
    (kacMeasureFlow_hasDerivWithinAt hR hp0 hp1 ht)
  have hval : evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v) (kacTempBilinear R
      (kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) - kacMeasureFlow p R hR t) =
      kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v := by
    rw [map_sub, evalTempCLM_apply, evalTempCLM_apply,
      kacTempBilinear_kacMeasureFlow_gaussian hR hp0 hp1 ht v, ← kacFlow_apply,
      kacCollision_kacFlow_eq_kacGain_sub hR hp0 hp1 ht v]
  exact (hval ▸ h0).congr (fun _ _ ↦ (kacFlow_apply _ _ _ _ _).trans (evalTempCLM_apply _ _).symm)
    ((kacFlow_apply _ _ _ _ _).trans (evalTempCLM_apply _ _).symm)

/-- Pointwise Kac PDE $\partial_t f(t, v) = Q(f(t), f(t))(v)$ for $t > 0$ (`lem:flow`). -/
theorem kacFlow_hasDerivAt {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 < t) (v : ℝ) :
    HasDerivAt (fun s ↦ kacFlow p R hR s v)
      (kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v) t :=
  (kacFlow_hasDerivWithinAt hR hp0 hp1 ht.le v).hasDerivAt (Ici_mem_nhds ht)

private theorem toL1_sub {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    toL1 (f - g) = toL1 f - toL1 g := by
  rw [sub_eq_add_neg, show (-g : ℝ → ℝ) = (-1 : ℝ) • g from funext fun _ ↦ by simp,
    toL1_add hf (hg.smul (-1)), toL1_smul (-1) hg, neg_one_smul, ← sub_eq_add_neg]

private theorem norm_toL1_le_of_dual_gaussian {R : ℝ} (hR : 1 ≤ R)
    (μ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) {g : ℝ → ℝ} (hg : Integrable g volume)
    (hdual : ∀ v, g v = μ.toContinuousMapDual (gaussianTempMap R v)) :
    ‖toL1 g‖ ≤ ‖μ‖ * Real.sqrt R := by
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
  rw [norm_toL1 hg]
  calc ∫ v : ℝ, |g v|
      ≤ ∫ v : ℝ, ‖μ‖ * (Real.sqrt R * isotropicGaussianPDF R v) := by
        refine integral_mono hg.abs ((integrable_isotropicGaussianPDF (E := ℝ) R).const_mul
          (‖μ‖ * Real.sqrt R) |>.congr (ae_of_all _ fun v ↦ by ring)) fun v ↦ ?_
        rw [hdual v, ← evalTempCLM_apply, ← Real.norm_eq_abs]
        exact ((evalTempCLM _ (gaussianTempMap R v)).le_opNorm μ).trans
          ((mul_le_mul_of_nonneg_right (norm_evalTempCLM_le _) (norm_nonneg μ)).trans
            ((mul_le_mul_of_nonneg_right (norm_gaussianTempMap_le R v) (norm_nonneg μ)).trans_eq
              (by ring)))
    _ = ‖μ‖ * Real.sqrt R := by
        simp_rw [← mul_assoc]; rw [integral_const_mul, integral_isotropicGaussianPDF hRpos, mul_one]

/-- Quantitative $L^1(\mathbb{R})$ comparison with the measure flow total variation norm. -/
theorem norm_toL1_kacFlow_sub_le {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖toL1 (kacFlow p R hR t) - toL1 (kacFlow p R hR s)‖ ≤
      ‖kacMeasureFlow p R hR t - kacMeasureFlow p R hR s‖ * Real.sqrt R := by
  have hti := (kacFlow_isProbabilityDensity hR hp0 hp1 ht).integrable
  have hsi := (kacFlow_isProbabilityDensity hR hp0 hp1 hs).integrable
  rw [← toL1_sub hti hsi]
  exact norm_toL1_le_of_dual_gaussian hR _ (hti.sub hsi) fun v ↦ by
    rw [Pi.sub_apply, kacFlow_apply, kacFlow_apply, ← evalTempCLM_apply, ← evalTempCLM_apply,
      ← map_sub, evalTempCLM_apply]

/-- Continuity of $t \mapsto f(t)$ in $L^1(\mathbb{R})$ on $[0, \infty)$ (`lem:flow`). -/
theorem kacFlow_continuousOn_toL1 (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ContinuousOn (fun t ↦ toL1 (kacFlow p R hR t)) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]; intro t ht ε hε
  have hRpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hR)
  obtain ⟨δ, hδ, hμ⟩ := Metric.continuousOn_iff.mp (kacMeasureFlow_continuousOn hR hp0 hp1)
    t ht (ε / Real.sqrt R) (div_pos hε hRpos)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩; rw [dist_eq_norm]
  exact (norm_toL1_kacFlow_sub_le hR hp0 hp1 hs ht).trans_lt (by
    rw [← dist_eq_norm]
    exact (mul_lt_mul_of_pos_right (hμ s hs hdist) hRpos).trans_eq (div_mul_cancel₀ ε hRpos.ne'))

private theorem kacCollisionLp_toL1_kacFlow {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    kacCollisionLp (toL1 (kacFlow p R hR t)) (toL1 (kacFlow p R hR t)) =
      toL1 (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) := by
  have hprob := kacFlow_isProbabilityDensity hR hp0 hp1 ht
  rw [kacCollisionLp_apply, kacGainLp_toL1 hprob.integrable hprob.integrable,
    integral_congr_ae (toL1_coeFn hprob.integrable), hprob.integral_eq_one, one_smul,
    ← toL1_sub (integrable_kacGain hprob.integrable hprob.integrable) hprob.integrable]
  exact congrArg toL1 (funext fun v ↦ (kacCollision_kacFlow_eq_kacGain_sub hR hp0 hp1 ht v).symm)

private theorem integrable_kacCollision_kacFlow {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) volume :=
  have hprob := kacFlow_isProbabilityDensity hR hp0 hp1 ht
  (show Integrable (kacGain (kacFlow p R hR t) (kacFlow p R hR t) - kacFlow p R hR t) volume from
    (integrable_kacGain hprob.integrable hprob.integrable).sub hprob.integrable).congr
    (ae_of_all _ fun v ↦ (kacCollision_kacFlow_eq_kacGain_sub hR hp0 hp1 ht v).symm)

/-- Differentiability of $t \mapsto f(t)$ in $L^1(\mathbb{R})$ with derivative
$Q(f(t), f(t))$ on $[0, \infty)$. -/
theorem kacFlow_hasDerivWithinAt_toL1 {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ toL1 (kacFlow p R hR s))
      (kacCollisionLp (toL1 (kacFlow p R hR t)) (toL1 (kacFlow p R hR t))) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto]
  have hμ := hasDerivWithinAt_iff_tendsto.mp (kacMeasureFlow_hasDerivWithinAt hR hp0 hp1 ht)
  have ht_int := (kacFlow_isProbabilityDensity hR hp0 hp1 ht).integrable
  have hq_int := integrable_kacCollision_kacFlow hR hp0 hp1 ht
  have hbd : ∀ s ∈ Set.Ici (0 : ℝ),
      ‖s - t‖⁻¹ * ‖toL1 (kacFlow p R hR s) - toL1 (kacFlow p R hR t) -
          (s - t) • kacCollisionLp (toL1 (kacFlow p R hR t)) (toL1 (kacFlow p R hR t))‖ ≤
        ‖s - t‖⁻¹ * ‖kacMeasureFlow p R hR s - kacMeasureFlow p R hR t -
          (s - t) • (kacTempBilinear R (kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) -
            kacMeasureFlow p R hR t)‖ * Real.sqrt R := fun s hs ↦ by
    have hs_int := (kacFlow_isProbabilityDensity hR hp0 hp1 hs).integrable
    have hsub : toL1 (kacFlow p R hR s) - toL1 (kacFlow p R hR t) -
        (s - t) • kacCollisionLp (toL1 (kacFlow p R hR t)) (toL1 (kacFlow p R hR t)) =
        toL1 (fun v ↦ kacFlow p R hR s v - kacFlow p R hR t v -
          (s - t) * kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v) := by
      rw [kacCollisionLp_toL1_kacFlow hR hp0 hp1 ht, ← toL1_smul (s - t) hq_int,
        ← toL1_sub hs_int ht_int, ← toL1_sub (hs_int.sub ht_int) (hq_int.smul (s - t))]; rfl
    rw [hsub, mul_assoc]
    refine mul_le_mul_of_nonneg_left (norm_toL1_le_of_dual_gaussian hR _
      ((hs_int.sub ht_int).sub (hq_int.smul (s - t))) fun v ↦ ?_) (inv_nonneg.mpr (norm_nonneg _))
    rw [kacFlow_apply, kacFlow_apply, kacCollision_kacFlow_eq_kacGain_sub hR hp0 hp1 ht v,
      ← kacTempBilinear_kacMeasureFlow_gaussian hR hp0 hp1 ht v, kacFlow_apply]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hμ.mul_const (Real.sqrt R)) (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_mem_nhdsWithin.mono hbd)

/-- Global mild solution status of `kacFlow p R hR` for initial datum $f_R$ (`lem:flow`). -/
theorem kacFlow_isKacMildSolution (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsKacMildSolution (twoTempMixture p R) (kacFlow p R hR) := by
  rw [isKacMildSolution_iff]
  have hu_cont := kacFlow_continuousOn_toL1 p R hR hp0 hp1
  have hq_cont := continuous_kacCollisionLp.comp_continuousOn (hu_cont.prodMk hu_cont)
  refine ⟨fun t ht ↦ (kacFlow_isProbabilityDensity hR hp0 hp1 ht).integrable, hu_cont,
    fun t ht ↦ ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hu_cont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (kacFlow_hasDerivWithinAt_toL1 hR hp0 hp1 hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    ((hq_cont.mono (Set.uIcc_of_le ht ▸ Set.Icc_subset_Ici_self)).intervalIntegrable),
    kacFlow_zero, add_sub_cancel]

/-- The $L^1(\mathbb{R})$ norm of any probability density equals $1$. -/
theorem norm_toL1_eq_one_of_isProbabilityDensity {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    ‖toL1 f‖ = 1 := by
  rw [norm_toL1 hf.integrable]; simp_rw [abs_of_nonneg (hf.nonneg _)]; exact hf.integral_eq_one

/-- Uniqueness of unit-norm $L^1(\mathbb{R})$ mild solutions of the Kac equation via
Gronwall's inequality (`lem:flow`). -/
theorem isKacMildSolution_unique {f₀ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : IsKacMildSolution f₀ g₁) (hg₂ : IsKacMildSolution f₀ g₂)
    (hb₁ : ∀ t ≥ 0, ‖toL1 (g₁ t)‖ ≤ 1) (hb₂ : ∀ t ≥ 0, ‖toL1 (g₂ t)‖ ≤ 1) :
    ∀ t ≥ 0, toL1 (g₁ t) = toL1 (g₂ t) := by
  rw [isKacMildSolution_iff] at hg₁ hg₂
  rcases hg₁ with ⟨_, h1_cont, h1_eq⟩; rcases hg₂ with ⟨_, h2_cont, h2_eq⟩
  let u₁ : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun t ↦ toL1 (g₁ (max t 0))
  let u₂ : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun t ↦ toL1 (g₂ (max t 0))
  let q : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun t ↦
    kacCollisionLp (u₁ t) (u₁ t) - kacCollisionLp (u₂ t) (u₂ t)
  have hu₁_cont : Continuous u₁ :=
    h1_cont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hu₂_cont : Continuous u₂ :=
    h2_cont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hq_cont : Continuous q := (continuous_kacCollisionLp.comp (hu₁_cont.prodMk hu₁_cont)).sub
    (continuous_kacCollisionLp.comp (hu₂_cont.prodMk hu₂_cont))
  let w : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun t ↦ ∫ τ in (0 : ℝ)..t, q τ
  have hw_eq {t : ℝ} (ht : 0 ≤ t) : w t = toL1 (g₁ t) - toL1 (g₂ t) := by
    have hc (g : ℝ → ℝ → ℝ) :
        (∫ τ in (0 : ℝ)..t, kacCollisionLp (toL1 (g (max τ 0))) (toL1 (g (max τ 0)))) =
          ∫ τ in (0 : ℝ)..t, kacCollisionLp (toL1 (g τ)) (toL1 (g τ)) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht] at hτ; simp [max_eq_left hτ.1]
    rw [show w t = (∫ τ in (0 : ℝ)..t, kacCollisionLp (u₁ τ) (u₁ τ)) -
        ∫ τ in (0 : ℝ)..t, kacCollisionLp (u₂ τ) (u₂ τ) from intervalIntegral.integral_sub
        ((continuous_kacCollisionLp.comp (hu₁_cont.prodMk hu₁_cont)).intervalIntegrable 0 t)
        ((continuous_kacCollisionLp.comp (hu₂_cont.prodMk hu₂_cont)).intervalIntegrable 0 t),
      hc g₁, hc g₂, h1_eq t ht, h2_eq t ht]; abel
  have hw_deriv (t : ℝ) : HasDerivAt w (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 t)
      hq_cont.stronglyMeasurable.stronglyMeasurableAtFilter hq_cont.continuousAt
  intro t ht
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := w) (f' := q)
    (δ := 0) (K := 4) (ε := 0) (a := 0) (b := t)
    (continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt).continuousOn
    (fun x _ ↦ (hw_deriv x).hasDerivWithinAt) (by simp [w]) (fun x hx ↦ by
      rw [add_zero, hw_eq hx.1]
      simpa [q, u₁, u₂, max_eq_left hx.1] using
        norm_kacCollisionLp_sub_le (hb₁ x hx.1) (hb₂ x hx.1)) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff, hw_eq ht, sub_eq_zero] at hgron; exact hgron

/-- Almost-everywhere uniqueness of unit-norm $L^1(\mathbb{R})$ mild solutions. -/
theorem isKacMildSolution_unique_ae {f₀ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : IsKacMildSolution f₀ g₁) (hg₂ : IsKacMildSolution f₀ g₂)
    (hb₁ : ∀ t ≥ 0, ‖toL1 (g₁ t)‖ ≤ 1) (hb₂ : ∀ t ≥ 0, ‖toL1 (g₂ t)‖ ≤ 1) :
    ∀ t ≥ 0, g₁ t =ᵐ[volume] g₂ t := fun t ht ↦
  have heq := isKacMildSolution_unique hg₁ hg₂ hb₁ hb₂ t ht
  let ⟨h1, _⟩ := isKacMildSolution_iff.mp hg₁
  let ⟨h2, _⟩ := isKacMildSolution_iff.mp hg₂
  (toL1_coeFn (h1 t ht)).symm.trans (heq ▸ toL1_coeFn (h2 t ht))

/-- Uniqueness of probability-density mild solutions in $C([0, \infty); L^1(\mathbb{R}))$
(`lem:flow`). -/
theorem isKacMildSolution_unique_of_isProbabilityDensity {f₀ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : IsKacMildSolution f₀ g₁) (hg₂ : IsKacMildSolution f₀ g₂)
    (hp₁ : ∀ t ≥ 0, IsProbabilityDensity (g₁ t)) (hp₂ : ∀ t ≥ 0, IsProbabilityDensity (g₂ t)) :
    ∀ t ≥ 0, toL1 (g₁ t) = toL1 (g₂ t) :=
  isKacMildSolution_unique hg₁ hg₂
    (fun t ht ↦ (norm_toL1_eq_one_of_isProbabilityDensity (hp₁ t ht)).le)
    (fun t ht ↦ (norm_toL1_eq_one_of_isProbabilityDensity (hp₂ t ht)).le)

/-- Every probability-density mild solution starting from $f_R$ agrees a.e. with `kacFlow`
(`lem:flow`). -/
theorem kacFlow_eq_ae_of_isKacMildSolution {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : ℝ → ℝ → ℝ} (hg : IsKacMildSolution (twoTempMixture p R) g)
    (hprob : ∀ t ≥ 0, IsProbabilityDensity (g t)) : ∀ t ≥ 0, g t =ᵐ[volume] kacFlow p R hR t :=
  isKacMildSolution_unique_ae hg (kacFlow_isKacMildSolution p R hR hp0 hp1)
    (fun t ht ↦ (norm_toL1_eq_one_of_isProbabilityDensity (hprob t ht)).le)
    (fun _ ht ↦ (norm_toL1_eq_one_of_isProbabilityDensity
      (kacFlow_isProbabilityDensity hR hp0 hp1 ht)).le)

/-- Time-translation autonomy of $L^1(\mathbb{R})$ mild solutions of the Kac equation. -/
theorem isKacMildSolution_add {f₀ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (hg : IsKacMildSolution f₀ g)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : IsKacMildSolution (g t₀) (fun s ↦ g (t₀ + s)) := by
  rw [isKacMildSolution_iff] at hg ⊢; rcases hg with ⟨hg_int, hg_cont, hg_eq⟩
  refine ⟨fun s hs ↦ hg_int (t₀ + s) (add_nonneg ht₀ hs), hg_cont.comp
    (continuous_const.add continuous_id).continuousOn fun s hs ↦ add_nonneg ht₀ hs, fun s hs ↦ ?_⟩
  have hq_cont : ContinuousOn (fun τ ↦ kacCollisionLp (toL1 (g τ)) (toL1 (g τ))) (Set.Ici 0) :=
    continuous_kacCollisionLp.comp_continuousOn (hg_cont.prodMk hg_cont)
  rw [hg_eq (t₀ + s) (add_nonneg ht₀ hs), hg_eq t₀ ht₀, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hq_cont.mono (Set.uIcc_of_le ht₀ ▸ Set.Icc_subset_Ici_self)).intervalIntegrable)
      ((hq_cont.mono (Set.uIcc_of_le (le_add_of_nonneg_right hs) ▸
        Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₀))).intervalIntegrable),
    intervalIntegral.integral_comp_add_left (fun τ ↦ kacCollisionLp (toL1 (g τ)) (toL1 (g τ))) t₀]
  simp

/-! ### 4. Spatial smoothness, polynomial-times-$M_R$ bounds, and `SchwartzMap` decay -/

private def gaussDerivCoeff : ℕ → ℕ → ℝ → ℝ
  | 0, k, _ => if k = 0 then 1 else 0
  | n + 1, k, a =>
    (k + 1 : ℝ) * gaussDerivCoeff n (k + 1) a -
      if k = 0 then 0 else 2 * a * gaussDerivCoeff n (k - 1) a

private theorem gaussDerivCoeff_eq_zero_of_lt :
    ∀ {n k : ℕ}, n < k → ∀ a : ℝ, gaussDerivCoeff n k a = 0
  | 0, k, hk, _ => by simp [gaussDerivCoeff, Nat.ne_of_gt hk]
  | n + 1, k, hk, a => by
    have hk0 : k ≠ 0 := by omega
    rw [gaussDerivCoeff, gaussDerivCoeff_eq_zero_of_lt (by omega) a,
      gaussDerivCoeff_eq_zero_of_lt (by omega) a]; simp [hk0]

private theorem continuous_gaussDerivCoeff : ∀ n k : ℕ, Continuous (gaussDerivCoeff n k)
  | 0, k => by simp only [gaussDerivCoeff]; exact continuous_const
  | n + 1, k => by
    simp only [gaussDerivCoeff]
    refine (continuous_const.mul (continuous_gaussDerivCoeff n (k + 1))).sub ?_
    split_ifs
    · exact continuous_const
    · exact (continuous_const.mul continuous_id).mul (continuous_gaussDerivCoeff n (k - 1))

private def gaussDerivBound (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + 2 + 2 * A) * gaussDerivBound A n

private theorem gaussDerivBound_nonneg {A : ℝ} (hA : 0 ≤ A) : ∀ n : ℕ, 0 ≤ gaussDerivBound A n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (by positivity) (gaussDerivBound_nonneg hA n)

private theorem abs_gaussDerivCoeff_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ (n k : ℕ) {a : ℝ}, |a| ≤ A → |gaussDerivCoeff n k a| ≤ gaussDerivBound A n
  | 0, k, a, _ => by rw [gaussDerivCoeff, gaussDerivBound]; split_ifs <;> simp
  | n + 1, k, a, ha => by
    by_cases hk : n + 1 < k
    · rw [gaussDerivCoeff_eq_zero_of_lt hk a, abs_zero]; exact gaussDerivBound_nonneg hA (n + 1)
    · have hkn : k ≤ n + 1 := Nat.le_of_not_lt hk
      have ih1 := abs_gaussDerivCoeff_le hA n (k + 1) ha
      have ih2 := abs_gaussDerivCoeff_le hA n (k - 1) ha
      have hB := gaussDerivBound_nonneg hA n
      rw [gaussDerivCoeff, gaussDerivBound]
      have h1 : |(k + 1 : ℝ) * gaussDerivCoeff n (k + 1) a| ≤
          ((n : ℝ) + 2) * gaussDerivBound A n := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by exact_mod_cast (by omega : k + 1 ≤ n + 2)) ih1 (abs_nonneg _)
          (by positivity)
      have h2 : |(if k = 0 then (0 : ℝ) else 2 * a * gaussDerivCoeff n (k - 1) a)| ≤
          2 * A * gaussDerivBound A n := by
        split_ifs
        · rw [abs_zero]; exact mul_nonneg (by positivity) hB
        · rw [abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ha two_pos.le) ih2 (abs_nonneg _)
            (by positivity)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private def gaussDerivPoly (n : ℕ) (a v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), gaussDerivCoeff n k a * v ^ k

private theorem continuous_gaussDerivPoly (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ gaussDerivPoly n p.1 p.2) := by
  have hc := continuous_gaussDerivCoeff n; unfold gaussDerivPoly; fun_prop

private theorem abs_gaussDerivPoly_le {A : ℝ} (hA : 0 ≤ A) (n : ℕ) {a : ℝ} (ha : |a| ≤ A)
    (v : ℝ) : |gaussDerivPoly n a v| ≤ ((n : ℝ) + 1) * gaussDerivBound A n * (1 + |v|) ^ n := by
  rw [gaussDerivPoly]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |gaussDerivCoeff n k a * v ^ k| ≤ gaussDerivBound A n * (1 + |v|) ^ n := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : |v| ^ k ≤ (1 + |v|) ^ n :=
      (pow_le_pow_left₀ (abs_nonneg v) (le_add_of_nonneg_left zero_le_one) k).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg v]) hkn)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (abs_gaussDerivCoeff_le hA n k ha) hpow (pow_nonneg (abs_nonneg v) k)
      (gaussDerivBound_nonneg hA n)
  exact (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)

private theorem hasDerivAt_gaussDerivPoly_mul_exp (n : ℕ) (a v : ℝ) :
    HasDerivAt (fun w ↦ gaussDerivPoly n a w * Real.exp (-a * w ^ 2))
      (gaussDerivPoly (n + 1) a v * Real.exp (-a * v ^ 2)) v := by
  have hP : HasDerivAt (fun w ↦ gaussDerivPoly n a w)
      (∑ k ∈ Finset.range (n + 1), gaussDerivCoeff n k a * ((k : ℝ) * v ^ (k - 1))) v := by
    convert HasDerivAt.sum fun k _ ↦ (hasDerivAt_pow k v).const_mul (gaussDerivCoeff n k a)
      using 1
    ext w; simp [gaussDerivPoly]
  have hE : HasDerivAt (fun w ↦ Real.exp (-a * w ^ 2))
      (Real.exp (-a * v ^ 2) * (-2 * a * v)) v := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 v).const_mul (-a)).exp
  convert hP.mul hE using 1
  have h1 : (∑ k ∈ Finset.range (n + 1), gaussDerivCoeff n k a * ((k : ℝ) * v ^ (k - 1))) =
      ∑ k ∈ Finset.range (n + 2), (k + 1 : ℝ) * gaussDerivCoeff n (k + 1) a * v ^ k := by
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n]
    simp [gaussDerivCoeff_eq_zero_of_lt, mul_assoc, mul_comm]
  have h2 : gaussDerivPoly n a v * (-2 * a * v) =
      -∑ k ∈ Finset.range (n + 2),
        (if k = 0 then 0 else 2 * a * gaussDerivCoeff n (k - 1) a) * v ^ k := by
    rw [Finset.sum_range_succ' _ (n + 1)]
    have h0 : (if (0 : ℕ) = 0 then 0 else 2 * a * gaussDerivCoeff n (0 - 1) a) * v ^ 0 = 0 := by
      simp
    rw [h0, add_zero, gaussDerivPoly, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]; ring
  have hsub : ∀ k : ℕ, ((k + 1 : ℝ) * gaussDerivCoeff n (k + 1) a -
      if k = 0 then 0 else 2 * a * gaussDerivCoeff n (k - 1) a) * v ^ k =
      ((k + 1 : ℝ) * gaussDerivCoeff n (k + 1) a) * v ^ k -
        (if k = 0 then 0 else 2 * a * gaussDerivCoeff n (k - 1) a) * v ^ k :=
    fun k ↦ sub_mul _ _ _
  rw [gaussDerivPoly]; simp_rw [gaussDerivCoeff, hsub, Finset.sum_sub_distrib]
  rw [← h1, show n + 1 + 1 = n + 2 from rfl, sub_eq_add_neg, ← h2]; ring

private theorem iteratedDeriv_exp_neg_mul_sq (a : ℝ) : ∀ (n : ℕ) (v : ℝ),
    iteratedDeriv n (fun w ↦ Real.exp (-a * w ^ 2)) v =
      gaussDerivPoly n a v * Real.exp (-a * v ^ 2)
  | 0, v => by simp [gaussDerivPoly, gaussDerivCoeff]
  | n + 1, v => by
    have hfun : iteratedDeriv n (fun w ↦ Real.exp (-a * w ^ 2)) =
        fun w ↦ gaussDerivPoly n a w * Real.exp (-a * w ^ 2) :=
      funext (iteratedDeriv_exp_neg_mul_sq a n)
    rw [iteratedDeriv_succ, hfun]; exact (hasDerivAt_gaussDerivPoly_mul_exp n a v).deriv

private theorem iteratedDeriv_isotropicGaussianPDF {T : ℝ} (hT : 0 < T) (n : ℕ) (v : ℝ) :
    iteratedDeriv n (isotropicGaussianPDF T : ℝ → ℝ) v =
      gaussDerivPoly n (2 * T)⁻¹ v * isotropicGaussianPDF T v := by
  have hfun : (isotropicGaussianPDF T : ℝ → ℝ) =
      fun w ↦ (Real.sqrt (2 * π * T))⁻¹ * Real.exp (-(2 * T)⁻¹ * w ^ 2) := funext fun w ↦ by
    rw [isotropicGaussianPDF_real_apply hT, neg_div, div_eq_mul_inv]; ring_nf
  have hcont : ContDiffAt ℝ n (fun w ↦ Real.exp (-(2 * T)⁻¹ * w ^ 2)) v :=
    (ContDiff.exp (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt
  rw [hfun, iteratedDeriv_const_mul _ hcont, iteratedDeriv_exp_neg_mul_sq]; dsimp only; ring

private theorem iteratedFDeriv_eq_smul_mkPiRing (n : ℕ) (g : ℝ → ℝ) (v : ℝ) :
    iteratedFDeriv ℝ n g v =
      iteratedDeriv n g v • ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℝ) := by
  apply ContinuousMultilinearMap.ext; intro m
  rw [smul_apply, ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, smul_eq_mul, mul_one,
    iteratedDeriv_eq_iteratedFDeriv]
  have hm : m = fun i ↦ m i • (1 : ℝ) := funext fun i ↦ (mul_one (m i)).symm
  conv_lhs => rw [hm, ContinuousMultilinearMap.map_smul_univ]
  rw [smul_eq_mul, mul_comm]

private theorem continuous_iteratedFDeriv_isotropicGaussianPDF (R : ℝ) (n : ℕ) :
    Continuous (fun p : Set.Icc (1 : ℝ) R × ℝ ↦
      iteratedFDeriv ℝ n (isotropicGaussianPDF p.1.1 : ℝ → ℝ) p.2) := by
  have hfun : (fun p : Set.Icc (1 : ℝ) R × ℝ ↦
      iteratedFDeriv ℝ n (isotropicGaussianPDF p.1.1 : ℝ → ℝ) p.2) =
      fun p ↦ (gaussDerivPoly n (2 * p.1.1)⁻¹ p.2 * isotropicGaussianPDF p.1.1 p.2) •
        ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℝ) := funext fun p ↦ by
    rw [iteratedFDeriv_eq_smul_mkPiRing,
      iteratedDeriv_isotropicGaussianPDF (lt_of_lt_of_le one_pos p.1.2.1)]
  rw [hfun]
  exact (((continuous_gaussDerivPoly n).comp ((Continuous.inv₀ (continuous_const.mul
    (continuous_subtype_val.comp continuous_fst)) fun p ↦ (mul_pos two_pos
    (lt_of_lt_of_le one_pos p.1.2.1)).ne').prodMk continuous_snd)).mul
    ((continuous_isotropicGaussianPDF_Icc R).comp
      (continuous_snd.prodMk continuous_fst))).smul continuous_const

/-- Spatial smoothness $v \mapsto f(t, v) \in C^\infty(\mathbb{R})$ for $t \ge 0$ (`lem:flow`). -/
theorem kacFlow_contDiff_space {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : ContDiff ℝ ∞ (kacFlow p R hR t) := by
  have := isProbabilityMeasure_kacFlowMeasure hR hp0 hp1 ht
  rw [show kacFlow p R hR t = fun v ↦
      ∫ T : Set.Icc (1 : ℝ) R, isotropicGaussianPDF T.1 v ∂(kacFlowMeasure p R hR t) from
    funext (kacFlow_eq_integral hR hp0 hp1 ht), ← contDiffOn_univ]
  exact TauCeti.contDiffOn_integral_of_continuous_jets isOpen_univ
    (fun T : Set.Icc (1 : ℝ) R ↦ (contDiff_isotropicGaussianPDF T.1).contDiffOn)
    fun k ↦ (continuous_iteratedFDeriv_isotropicGaussianPDF R k).continuousOn

/-- Differentiation under the temperature integral for spatial derivatives of $f(t, \cdot)$. -/
theorem kacFlow_iteratedFDeriv_eq_integral {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (v : ℝ) :
    iteratedFDeriv ℝ n (kacFlow p R hR t) v =
      ∫ T : Set.Icc (1 : ℝ) R,
        iteratedFDeriv ℝ n (isotropicGaussianPDF T.1 : ℝ → ℝ) v ∂(kacFlowMeasure p R hR t) := by
  have := isProbabilityMeasure_kacFlowMeasure hR hp0 hp1 ht
  rw [show kacFlow p R hR t = fun w ↦
      ∫ T : Set.Icc (1 : ℝ) R, isotropicGaussianPDF T.1 w ∂(kacFlowMeasure p R hR t) from
    funext (kacFlow_eq_integral hR hp0 hp1 ht)]
  exact TauCeti.iteratedFDeriv_integral_of_continuous_jets isOpen_univ
    (fun T : Set.Icc (1 : ℝ) R ↦ (contDiff_isotropicGaussianPDF T.1).contDiffOn)
    (fun k ↦ (continuous_iteratedFDeriv_isotropicGaussianPDF R k).continuousOn) n (Set.mem_univ v)

/-- Polynomial-times-$M_R$ spatial derivative bound
$\|\partial_v^n f(t, v)\| \le C_{n,R}(1 + |v|)^n M_R(v)$ uniformly in $t \ge 0$ (`lem:flow`). -/
theorem kacFlow_norm_iteratedFDeriv_space_le {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p t : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ t → ∀ v : ℝ,
      ‖iteratedFDeriv ℝ n (kacFlow p R hR t) v‖ ≤
        C * (1 + |v|) ^ n * isotropicGaussianPDF R v := by
  let C : ℝ := ((n : ℝ) + 1) * gaussDerivBound (1 / 2 : ℝ) n * Real.sqrt R
  refine ⟨C, mul_nonneg (mul_nonneg (by positivity) (gaussDerivBound_nonneg (by positivity) n))
    (Real.sqrt_nonneg R), fun {p t} hp0 hp1 ht v ↦ ?_⟩
  have := isProbabilityMeasure_kacFlowMeasure hR hp0 hp1 ht
  rw [kacFlow_iteratedFDeriv_eq_integral hR hp0 hp1 ht n v]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ T : Set.Icc (1 : ℝ) R,
          ‖iteratedFDeriv ℝ n (isotropicGaussianPDF T.1 : ℝ → ℝ) v‖ ∂(kacFlowMeasure p R hR t)
      ≤ ∫ _ : Set.Icc (1 : ℝ) R, C * (1 + |v|) ^ n * isotropicGaussianPDF R v
          ∂(kacFlowMeasure p R hR t) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun T ↦ ?_)
        have hT : 0 < T.1 := lt_of_lt_of_le one_pos T.2.1
        have ha : |(2 * T.1)⁻¹| ≤ (1 / 2 : ℝ) := by
          rw [abs_of_pos (by positivity), one_div]; exact inv_anti₀ two_pos (by linarith [T.2.1])
        dsimp only
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_isotropicGaussianPDF hT,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg _ _)]
        exact (mul_le_mul (abs_gaussDerivPoly_le (by positivity) n ha v)
          (isotropicGaussianPDF_le_sqrt_mul T.2.1 T.2.2 v) (isotropicGaussianPDF_nonneg _ _)
          (mul_nonneg (mul_nonneg (by positivity) (gaussDerivBound_nonneg (by positivity) n))
            (pow_nonneg (by positivity) n))).trans_eq (by dsimp [C]; ring)
    _ = C * (1 + |v|) ^ n * isotropicGaussianPDF R v := by
        rw [integral_const, Measure.real_def, measure_univ]; simp

/-- Pointwise polynomial-times-$M_R$ bound on scalar spatial derivatives
$|\partial_v^n f(t, v)|$ (`lem:flow`). -/
theorem kacFlow_iteratedDeriv_space_le {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p t : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ t → ∀ v : ℝ,
      |iteratedDeriv n (kacFlow p R hR t) v| ≤
        C * (1 + |v|) ^ n * isotropicGaussianPDF R v := by
  obtain ⟨C, hC0, hbd⟩ := kacFlow_norm_iteratedFDeriv_space_le hR n
  exact ⟨C, hC0, fun {p t} hp0 hp1 ht v ↦ by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hbd hp0 hp1 ht v⟩

private theorem poly_decay_of_le_isotropicGaussianPDF {g : ℝ → ℝ} {T C₀ : ℝ} (hT : 0 < T)
    (hC₀ : 0 ≤ C₀) (k n : ℕ)
    (hbd : ∀ v : ℝ, ‖iteratedFDeriv ℝ n g v‖ ≤ C₀ * (1 + |v|) ^ n * isotropicGaussianPDF T v) :
    ∃ C : ℝ, ∀ v : ℝ, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n g v‖ ≤ C := by
  have ha : 0 < (2 * T)⁻¹ := by positivity
  refine ⟨C₀ * (Real.sqrt (2 * π * T))⁻¹ * (((k + n).factorial : ℝ) /
    ((2 * T)⁻¹ / 2) ^ (k + n) * Real.exp (2 * T)⁻¹), fun v ↦ ?_⟩
  have hv : ‖v‖ ^ k ≤ (1 + |v|) ^ k :=
    pow_le_pow_left₀ (norm_nonneg v) (by rw [Real.norm_eq_abs]; linarith) k
  calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n g v‖
      ≤ (1 + |v|) ^ k * (C₀ * (1 + |v|) ^ n * isotropicGaussianPDF T v) :=
        mul_le_mul hv (hbd v) (norm_nonneg _) (by positivity)
    _ = C₀ * (Real.sqrt (2 * π * T))⁻¹ *
          ((1 + |v|) ^ (k + n) * Real.exp (-(2 * T)⁻¹ * |v| ^ 2)) := by
        rw [isotropicGaussianPDF_real_apply hT, pow_add, sq_abs, neg_div, div_eq_mul_inv,
          show -(v ^ 2 * (2 * T)⁻¹) = -(2 * T)⁻¹ * v ^ 2 by ring]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le ha (k + n)) (by positivity)

/-- Rapid spatial polynomial decay of `kacFlow p R hR t` and all its spatial derivatives
(`lem:flow`). -/
theorem kacFlow_poly_decay {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) (k n : ℕ) :
    ∃ C : ℝ, ∀ v : ℝ, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (kacFlow p R hR t) v‖ ≤ C :=
  let ⟨_, hC₀, hbd⟩ := kacFlow_norm_iteratedFDeriv_space_le hR n
  poly_decay_of_le_isotropicGaussianPDF (lt_of_lt_of_le one_pos hR) hC₀ k n (hbd hp0 hp1 ht)

/-- `kacFlow p R hR t` packaged in the Schwartz space `SchwartzMap ℝ ℝ` (`lem:flow`). -/
def kacFlowSchwartz (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ)
    (ht : 0 ≤ t) : SchwartzMap ℝ ℝ :=
  ⟨kacFlow p R hR t, kacFlow_contDiff_space hR hp0 hp1 ht, kacFlow_poly_decay hR hp0 hp1 ht⟩

theorem kacFlowSchwartz_def (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ)
    (ht : 0 ≤ t) : kacFlowSchwartz p R hR hp0 hp1 t ht = ⟨kacFlow p R hR t,
      kacFlow_contDiff_space hR hp0 hp1 ht, kacFlow_poly_decay hR hp0 hp1 ht⟩ := by
  rw [kacFlowSchwartz]

@[simp] theorem kacFlowSchwartz_apply (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (v : ℝ) :
    kacFlowSchwartz p R hR hp0 hp1 t ht v = kacFlow p R hR t v := by
  rw [kacFlowSchwartz_def]; rfl

private theorem isotropicGaussianPDF_poly_decay (T : ℝ) (k n : ℕ) :
    ∃ C : ℝ, ∀ v : ℝ,
      ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (isotropicGaussianPDF T : ℝ → ℝ) v‖ ≤ C := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, fun v ↦ by
      have h0 : (isotropicGaussianPDF T : ℝ → ℝ) = 0 := funext (isotropicGaussianPDF_of_nonpos hT)
      simp [h0]⟩
  · have ha : 0 < (2 * T)⁻¹ := by positivity
    let C₀ : ℝ := ((n : ℝ) + 1) * gaussDerivBound (2 * T)⁻¹ n
    refine poly_decay_of_le_isotropicGaussianPDF (C₀ := C₀) hT
      (mul_nonneg (by positivity) (gaussDerivBound_nonneg ha.le n)) k n fun v ↦ ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_isotropicGaussianPDF hT,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right
      (abs_gaussDerivPoly_le ha.le n (le_of_eq (abs_of_pos ha)) v) (isotropicGaussianPDF_nonneg _ _)

private def isotropicGaussianPDFSchwartz (T : ℝ) : SchwartzMap ℝ ℝ :=
  ⟨isotropicGaussianPDF T, contDiff_isotropicGaussianPDF T, isotropicGaussianPDF_poly_decay T⟩

/-- Rapid spatial decay of the two-temperature mixture $f_R$ and all its spatial derivatives. -/
theorem twoTempMixture_poly_decay (p R : ℝ) (k n : ℕ) :
    ∃ C : ℝ, ∀ v : ℝ, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (twoTempMixture p R) v‖ ≤ C := by
  let S : SchwartzMap ℝ ℝ :=
    (1 - p) • isotropicGaussianPDFSchwartz 1 + p • isotropicGaussianPDFSchwartz R
  have hcoe : S.toFun = twoTempMixture p R := funext fun v ↦ by
    change S v = twoTempMixture p R v
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, twoTempMixture_apply]; rfl
  simpa only [hcoe] using S.decay' k n

/-- Initial two-temperature mixture $f_R$ packaged in the Schwartz space `SchwartzMap ℝ ℝ`. -/
def twoTempMixtureSchwartz (p R : ℝ) : SchwartzMap ℝ ℝ :=
  ⟨twoTempMixture p R, contDiff_twoTempMixture p R, twoTempMixture_poly_decay p R⟩

theorem twoTempMixtureSchwartz_def (p R : ℝ) : twoTempMixtureSchwartz p R =
    ⟨twoTempMixture p R, contDiff_twoTempMixture p R, twoTempMixture_poly_decay p R⟩ := by
  rw [twoTempMixtureSchwartz]

@[simp] theorem twoTempMixtureSchwartz_apply (p R v : ℝ) :
    twoTempMixtureSchwartz p R v = twoTempMixture p R v := by rw [twoTempMixtureSchwartz_def]; rfl

/-- At $t = 0$, `kacFlowSchwartz` equals `twoTempMixtureSchwartz`. -/
theorem kacFlowSchwartz_zero (p R : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    kacFlowSchwartz p R hR hp0 hp1 0 le_rfl = twoTempMixtureSchwartz p R := by
  ext v; simp [kacFlow_zero]

end Papers.arxiv_2609_06290
