module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato de Paula, Helena Mouriño, Tiago Dias
   Domingues, "Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of
   Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference",
   arXiv:2605.07829 (v1), https://arxiv.org/abs/2605.07829v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.SkewNormalMixture
public import Papers.arxiv_2605_07829.Defs
public import Papers.arxiv_2605_07829.LocalRegularity
public import Papers.arxiv_2605_07829.RocAndCutoff

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Unconstrained SMSN, Skew-Normal, and Skew-$t$ Diagnostic Models and Skew-Normal MLR

Formalizes Section 2's unconstrained Euclidean parametrisations (`\eqref{eq:parametrisation}`) for
the skew-normal (`Fin 3`) and Azzalini–Capitanio skew-$t$ (`Fin 4`) submodels, specializes Sections
3–4's ROC slope and Bamber AUC identities to scale mixtures of skew-normal (SMSN) distributions, and
proves joint smoothness, strict monotone likelihood ratio, unbounded bracketing, and strictly
positive cutoff slope for location-shifted skew-normal models with arbitrary skewness
$\alpha \in \mathbb{R}$ under standard Lean axioms.

## Main declarations

* `snParamEquiv`, `snParamPDF`, `snParamMeasure`, `stParamEquiv`, `stParamPDF`, `stParamMeasure`:
  unconstrained `SN` and `ST` parametrisations (`\eqref{eq:parametrisation}`), CDF derivatives,
  strict monotonicity, atomlessness, and Gaussian / Student-$t$ reductions.
* `rocIntegralAuc_smsnMeasure_eq_distributionalAuc`, `hasDerivAt_rocCurve_smsnMeasure`: Bamber AUC
  and ROC tangent slope specialized to SMSN diagnostic pairs, plus `SN` and `ST` corollaries.
* `contDiff_uncurry_snParamPDF`, `contDiff_uncurry_jointEstimatingFunction_snParamPDF`,
  `strictMono_likelihoodRatio_snLocationShift`, `exists_snLocationShift_bracket`,
  `deriv_jointEstimatingFunction_snLocationShift_pos`,
  `existsUnique_optimalCutoff_snLocationShift`: joint $C^\infty$/$C^1$ smoothness, non-Gaussian
  skew-normal MLR, full $(0, \infty)$ bracketing, and positive root slope.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.07829v1`):
* `\label{sec:smsn}`: `snParamEquiv`,
  `snParamPDF`, `snParamMeasure`, `stParamEquiv`, `stParamPDF`, `stParamMeasure`.
* `\label{sec:setup}`, `\label{sec:roc}`: `rocIntegralAuc_smsnMeasure_eq_distributionalAuc`,
  `hasDerivAt_rocCurve_smsnMeasure`, `rocIntegralAuc_snParamMeasure`,
  `rocIntegralAuc_stParamMeasure`.
* `\label{thm:regularity}`, `\label{rem:mlr-sm-sn}`:
  `contDiff_uncurry_jointEstimatingFunction_snParamPDF`,
  `strictMono_likelihoodRatio_snLocationShift`, `exists_snLocationShift_bracket`,
  `deriv_jointEstimatingFunction_snLocationShift_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07829

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Unconstrained Skew-Normal (`Fin 3`) and Skew-$t$ (`Fin 4`) Parametrisations -/

private lemma fpf_mem_Ioo_of_strictMono_cdf {P : Measure ℝ}
    (hmono : StrictMono (cdf P)) (c : ℝ) : fpf P c ∈ Ioo 0 1 := by
  have hc₀ : 0 < cdf P c :=
    lt_of_le_of_lt (cdf_nonneg P (c - 1)) (hmono (by linarith : c - 1 < c))
  have hc₁ : cdf P c < 1 :=
    lt_of_lt_of_le (hmono (by linarith : c < c + 1)) (cdf_le_one P (c + 1))
  rw [fpf_apply]; exact ⟨by linarith, by linarith⟩

/-- Maps unconstrained `θ = (ξ, log ω, α) ∈ ℝ³` to `(ξ, ω, α)` with `0 < ω`. -/
def snParamToConstrained (θ : EuclideanSpace ℝ (Fin 3)) : {p : ℝ × ℝ × ℝ // 0 < p.2.1} :=
  ⟨(θ 0, Real.exp (θ 1), θ 2), Real.exp_pos (θ 1)⟩
theorem snParamToConstrained_def (θ : EuclideanSpace ℝ (Fin 3)) :
    snParamToConstrained θ = ⟨(θ 0, Real.exp (θ 1), θ 2), Real.exp_pos (θ 1)⟩ := by rfl
@[simp, grind =] theorem snParamToConstrained_coe (θ : EuclideanSpace ℝ (Fin 3)) :
    (snParamToConstrained θ : ℝ × ℝ × ℝ) = (θ 0, Real.exp (θ 1), θ 2) := by rfl

/-- Bijection `θ = (ξ, log ω, α) ↔ (ξ, ω, α)` (`\eqref{eq:parametrisation}`). -/
def snParamEquiv : EuclideanSpace ℝ (Fin 3) ≃ {p : ℝ × ℝ × ℝ // 0 < p.2.1} where
  toFun := snParamToConstrained
  invFun p := toLp 2 ![p.1.1, Real.log p.1.2.1, p.1.2.2]
  left_inv θ := by ext i; fin_cases i <;> simp [snParamToConstrained]
  right_inv := by rintro ⟨⟨ξ, ω, α⟩, hω⟩; ext <;> simp [snParamToConstrained, Real.exp_log hω]
theorem snParamEquiv_def (θ : EuclideanSpace ℝ (Fin 3)) :
    snParamEquiv θ = snParamToConstrained θ := by rfl
@[simp, grind =] theorem snParamEquiv_apply (θ : EuclideanSpace ℝ (Fin 3)) :
    (snParamEquiv θ : ℝ × ℝ × ℝ) = (θ 0, Real.exp (θ 1), θ 2) := by rfl
@[simp, grind =] theorem snParamEquiv_symm_apply (p : {p : ℝ × ℝ × ℝ // 0 < p.2.1}) :
    snParamEquiv.symm p = toLp 2 ![p.1.1, Real.log p.1.2.1, p.1.2.2] := by rfl

/-- Skew-normal density $f(x; \theta)$ under `θ = (ξ, log ω, α) ∈ ℝ³`. -/
def snParamPDF (x : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  skewNormalPDFReal (θ 0) (Real.exp (θ 1)) (θ 2) x
theorem snParamPDF_def (x : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    snParamPDF x θ = skewNormalPDFReal (θ 0) (Real.exp (θ 1)) (θ 2) x := by rfl
@[simp, grind =] theorem snParamPDF_apply (x : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    snParamPDF x θ = skewNormalPDFReal (θ 0) (Real.exp (θ 1)) (θ 2) x := by rfl
theorem snParamPDF_toLp_vec3 (x ξ η α : ℝ) :
    snParamPDF x (toLp 2 ![ξ, η, α]) = skewNormalPDFReal ξ (Real.exp η) α x := by
  simp [snParamPDF_apply]

theorem snParamPDF_eq (x : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    snParamPDF x θ = 2 / Real.exp (θ 1) * gaussianPDFReal 0 1 ((x - θ 0) / Real.exp (θ 1)) *
      cdf (gaussianReal 0 1) (θ 2 * ((x - θ 0) / Real.exp (θ 1))) := by
  rw [snParamPDF_apply, skewNormalPDFReal_of_pos (Real.exp_pos (θ 1))]

theorem snParamPDF_eq_smsnPDFReal (x : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    snParamPDF x θ = smsnPDFReal (θ 0) (Real.exp (θ 1)) (θ 2) (Measure.dirac 1) x := by
  rw [smsnPDFReal_dirac_one, snParamPDF_apply]

/-- Skew-normal probability law under unconstrained `θ = (ξ, log ω, α) ∈ ℝ³`. -/
def snParamMeasure (θ : EuclideanSpace ℝ (Fin 3)) : Measure ℝ :=
  skewNormalMeasure (θ 0) (Real.exp (θ 1)) (θ 2)
theorem snParamMeasure_def (θ : EuclideanSpace ℝ (Fin 3)) :
    snParamMeasure θ = skewNormalMeasure (θ 0) (Real.exp (θ 1)) (θ 2) := by rfl
theorem snParamMeasure_eq_smsnMeasure (θ : EuclideanSpace ℝ (Fin 3)) :
    snParamMeasure θ = smsnMeasure (θ 0) (Real.exp (θ 1)) (θ 2) (Measure.dirac 1) := by
  rw [smsnMeasure_dirac_one, snParamMeasure_def]

theorem isProbabilityMeasure_snParamMeasure (θ : EuclideanSpace ℝ (Fin 3)) :
    IsProbabilityMeasure (snParamMeasure θ) :=
  isProbabilityMeasure_skewNormalMeasure (Real.exp_pos (θ 1)) (θ 0) (θ 2)
instance instIsProbabilityMeasureSnParamMeasure (θ : EuclideanSpace ℝ (Fin 3)) :
    IsProbabilityMeasure (snParamMeasure θ) := isProbabilityMeasure_snParamMeasure θ

theorem nullSingletonClass_snParamMeasure (θ : EuclideanSpace ℝ (Fin 3)) :
    NullSingletonClass (snParamMeasure θ) := by
  rw [snParamMeasure_eq_smsnMeasure]; infer_instance
instance instNullSingletonClassSnParamMeasure (θ : EuclideanSpace ℝ (Fin 3)) :
    NullSingletonClass (snParamMeasure θ) := nullSingletonClass_snParamMeasure θ

theorem snParamPDF_pos (x : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : 0 < snParamPDF x θ :=
  skewNormalPDFReal_pos (Real.exp_pos (θ 1)) (θ 0) (θ 2) x

theorem hasDerivAt_cdf_snParamMeasure (θ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    HasDerivAt (cdf (snParamMeasure θ)) (snParamPDF x θ) x :=
  hasDerivAt_cdf_skewNormalMeasure (Real.exp_pos (θ 1)) (θ 0) (θ 2) x

theorem continuous_cdf_snParamMeasure (θ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (cdf (snParamMeasure θ)) :=
  continuous_cdf_skewNormalMeasure (Real.exp_pos (θ 1)) (θ 0) (θ 2)

theorem strictMono_cdf_snParamMeasure (θ : EuclideanSpace ℝ (Fin 3)) :
    StrictMono (cdf (snParamMeasure θ)) :=
  strictMono_cdf_skewNormalMeasure (Real.exp_pos (θ 1)) (θ 0) (θ 2)

theorem fpf_snParamMeasure_mem_Ioo (θ : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    fpf (snParamMeasure θ) c ∈ Ioo 0 1 :=
  fpf_mem_Ioo_of_strictMono_cdf (strictMono_cdf_snParamMeasure θ) c

/-- Gaussian reduction of `snParamMeasure θ` when `θ 2 = 0`. -/
theorem snParamMeasure_zero_skew {θ : EuclideanSpace ℝ (Fin 3)} (hα : θ 2 = 0) :
    snParamMeasure θ = gaussianReal (θ 0) ((Real.exp (θ 1)) ^ 2).toNNReal := by
  rw [snParamMeasure_def, hα, skewNormalMeasure_zero_shape (Real.exp_pos (θ 1)) (θ 0)]

/-- Gaussian reduction of `snParamPDF` when `θ 2 = 0`. -/
theorem snParamPDF_zero_skew (x : ℝ) {θ : EuclideanSpace ℝ (Fin 3)} (hα : θ 2 = 0) :
    snParamPDF x θ = gaussianPDFReal (θ 0) ((Real.exp (θ 1)) ^ 2).toNNReal x := by
  have hω : 0 < Real.exp (θ 1) := Real.exp_pos (θ 1)
  rw [snParamPDF_eq, hα, zero_mul, cdf_gaussianReal_self 0 one_ne_zero,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one (θ 0) ((Real.exp (θ 1)) ^ 2).toNNReal x,
    Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hω.le]
  ring

/-- Maps unconstrained `θ = (ξ, log ω, α, log(ν - 2)) ∈ ℝ⁴` to `(ξ, ω, α, ν)` with `0 < ω`
and `2 < ν`. -/
def stParamToConstrained (θ : EuclideanSpace ℝ (Fin 4)) :
    {p : ℝ × ℝ × ℝ × ℝ // 0 < p.2.1 ∧ 2 < p.2.2.2} :=
  ⟨(θ 0, Real.exp (θ 1), θ 2, 2 + Real.exp (θ 3)),
    Real.exp_pos (θ 1), by linarith [Real.exp_pos (θ 3)]⟩
theorem stParamToConstrained_def (θ : EuclideanSpace ℝ (Fin 4)) :
    stParamToConstrained θ = ⟨(θ 0, Real.exp (θ 1), θ 2, 2 + Real.exp (θ 3)),
      Real.exp_pos (θ 1), by linarith [Real.exp_pos (θ 3)]⟩ := by rfl
@[simp, grind =] theorem stParamToConstrained_coe (θ : EuclideanSpace ℝ (Fin 4)) :
    (stParamToConstrained θ : ℝ × ℝ × ℝ × ℝ) =
      (θ 0, Real.exp (θ 1), θ 2, 2 + Real.exp (θ 3)) := by rfl

/-- Bijection `θ = (ξ, log ω, α, log(ν - 2)) ↔ (ξ, ω, α, ν)` (`\eqref{eq:parametrisation}`). -/
def stParamEquiv :
    EuclideanSpace ℝ (Fin 4) ≃ {p : ℝ × ℝ × ℝ × ℝ // 0 < p.2.1 ∧ 2 < p.2.2.2} where
  toFun := stParamToConstrained
  invFun p := toLp 2 ![p.1.1, Real.log p.1.2.1, p.1.2.2.1, Real.log (p.1.2.2.2 - 2)]
  left_inv θ := by ext i; fin_cases i <;> simp [stParamToConstrained]
  right_inv := by
    rintro ⟨⟨ξ, ω, α, ν⟩, hω, hν⟩
    ext <;> simp [stParamToConstrained, Real.exp_log hω, Real.exp_log (sub_pos.mpr hν)]
theorem stParamEquiv_def (θ : EuclideanSpace ℝ (Fin 4)) :
    stParamEquiv θ = stParamToConstrained θ := by rfl
@[simp, grind =] theorem stParamEquiv_apply (θ : EuclideanSpace ℝ (Fin 4)) :
    (stParamEquiv θ : ℝ × ℝ × ℝ × ℝ) = (θ 0, Real.exp (θ 1), θ 2, 2 + Real.exp (θ 3)) := by rfl
@[simp, grind =]
theorem stParamEquiv_symm_apply (p : {p : ℝ × ℝ × ℝ × ℝ // 0 < p.2.1 ∧ 2 < p.2.2.2}) :
    stParamEquiv.symm p =
      toLp 2 ![p.1.1, Real.log p.1.2.1, p.1.2.2.1, Real.log (p.1.2.2.2 - 2)] := by rfl

/-- Skew-$t$ density $f(x; \theta)$ under `θ = (ξ, log ω, α, log(ν - 2)) ∈ ℝ⁴`. -/
def stParamPDF (x : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  skewTPDFReal (θ 0) (Real.exp (θ 1)) (θ 2) (2 + Real.exp (θ 3)) x
theorem stParamPDF_def (x : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    stParamPDF x θ = skewTPDFReal (θ 0) (Real.exp (θ 1)) (θ 2) (2 + Real.exp (θ 3)) x := by rfl
@[simp, grind =] theorem stParamPDF_apply (x : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    stParamPDF x θ = skewTPDFReal (θ 0) (Real.exp (θ 1)) (θ 2) (2 + Real.exp (θ 3)) x := by rfl

theorem stParamPDF_eq_smsnPDFReal (x : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    stParamPDF x θ =
      smsnPDFReal (θ 0) (Real.exp (θ 1)) (θ 2) (skewTMixingMeasure (2 + Real.exp (θ 3))) x := by
  rw [stParamPDF_apply, skewTPDFReal_def]

/-- Skew-$t$ probability law under unconstrained `θ = (ξ, log ω, α, log(ν - 2)) ∈ ℝ⁴`. -/
def stParamMeasure (θ : EuclideanSpace ℝ (Fin 4)) : Measure ℝ :=
  skewTMeasure (θ 0) (Real.exp (θ 1)) (θ 2) (2 + Real.exp (θ 3))
theorem stParamMeasure_def (θ : EuclideanSpace ℝ (Fin 4)) :
    stParamMeasure θ = skewTMeasure (θ 0) (Real.exp (θ 1)) (θ 2) (2 + Real.exp (θ 3)) := by rfl
theorem stParamMeasure_eq_smsnMeasure (θ : EuclideanSpace ℝ (Fin 4)) :
    stParamMeasure θ =
      smsnMeasure (θ 0) (Real.exp (θ 1)) (θ 2) (skewTMixingMeasure (2 + Real.exp (θ 3))) := by
  rw [stParamMeasure_def, skewTMeasure_def]

private lemma two_add_exp_pos (x : ℝ) : 0 < 2 + Real.exp x := by positivity

theorem isProbabilityMeasure_stParamMeasure (θ : EuclideanSpace ℝ (Fin 4)) :
    IsProbabilityMeasure (stParamMeasure θ) :=
  isProbabilityMeasure_skewTMeasure (Real.exp_pos (θ 1)) (two_add_exp_pos (θ 3)) (θ 0) (θ 2)
instance instIsProbabilityMeasureStParamMeasure (θ : EuclideanSpace ℝ (Fin 4)) :
    IsProbabilityMeasure (stParamMeasure θ) := isProbabilityMeasure_stParamMeasure θ

theorem nullSingletonClass_stParamMeasure (θ : EuclideanSpace ℝ (Fin 4)) :
    NullSingletonClass (stParamMeasure θ) :=
  nullSingletonClass_skewTMeasure (θ 0) (Real.exp (θ 1)) (θ 2) (2 + Real.exp (θ 3))
instance instNullSingletonClassStParamMeasure (θ : EuclideanSpace ℝ (Fin 4)) :
    NullSingletonClass (stParamMeasure θ) := nullSingletonClass_stParamMeasure θ

theorem stParamPDF_pos (x : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) : 0 < stParamPDF x θ :=
  skewTPDFReal_pos (Real.exp_pos (θ 1)) (two_add_exp_pos (θ 3)) (θ 0) (θ 2) x

theorem continuous_stParamPDF (θ : EuclideanSpace ℝ (Fin 4)) :
    Continuous (fun x ↦ stParamPDF x θ) :=
  continuous_skewTPDFReal (Real.exp_pos (θ 1)) (two_add_exp_pos (θ 3)) (θ 0) (θ 2)

theorem hasDerivAt_cdf_stParamMeasure (θ : EuclideanSpace ℝ (Fin 4)) (x : ℝ) :
    HasDerivAt (cdf (stParamMeasure θ)) (stParamPDF x θ) x :=
  hasDerivAt_cdf_skewTMeasure (Real.exp_pos (θ 1)) (two_add_exp_pos (θ 3)) (θ 0) (θ 2) x

theorem continuous_cdf_stParamMeasure (θ : EuclideanSpace ℝ (Fin 4)) :
    Continuous (cdf (stParamMeasure θ)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cdf_stParamMeasure θ x).continuousAt

theorem strictMono_cdf_stParamMeasure (θ : EuclideanSpace ℝ (Fin 4)) :
    StrictMono (cdf (stParamMeasure θ)) :=
  strictMono_cdf_skewTMeasure (Real.exp_pos (θ 1)) (two_add_exp_pos (θ 3)) (θ 0) (θ 2)

theorem fpf_stParamMeasure_mem_Ioo (θ : EuclideanSpace ℝ (Fin 4)) (c : ℝ) :
    fpf (stParamMeasure θ) c ∈ Ioo 0 1 :=
  fpf_mem_Ioo_of_strictMono_cdf (strictMono_cdf_stParamMeasure θ) c

/-- Standard Student-$t$ reduction of `stParamMeasure θ` when `θ 0 = 0, θ 1 = 0, θ 2 = 0`. -/
theorem stParamMeasure_zero_zero_zero {θ : EuclideanSpace ℝ (Fin 4)}
    (hξ : θ 0 = 0) (hη : θ 1 = 0) (hα : θ 2 = 0) :
    stParamMeasure θ = studentTMeasure (2 + Real.exp (θ 3)) := by
  rw [stParamMeasure_def, hξ, hη, Real.exp_zero, hα,
    skewTMeasure_zero_one_zero (two_add_exp_pos (θ 3))]

/-- Symmetric location-scale Student-$t$ reduction of `stParamMeasure θ` when `θ 2 = 0`. -/
theorem stParamMeasure_zero_skew {θ : EuclideanSpace ℝ (Fin 4)} (hα : θ 2 = 0) :
    stParamMeasure θ =
      (studentTMeasure (2 + Real.exp (θ 3))).map (fun z ↦ θ 0 + Real.exp (θ 1) * z) := by
  set ω := Real.exp (θ 1); set ν := 2 + Real.exp (θ 3)
  have hω : 0 < ω := Real.exp_pos (θ 1); have hν : 0 < ν := two_add_exp_pos (θ 3)
  let _ := isProbabilityMeasure_skewTMixingMeasure hν
  let _ := isProbabilityMeasure_skewNormalMeasure zero_lt_one 0 0
  have h01 := map_prod_smsnMeasure zero_lt_one 0 0 (skewTMixingMeasure ν)
    (skewTMixingMeasure_Iic_zero hν)
  rw [stParamMeasure_def, hα, skewTMeasure_def, ← map_prod_smsnMeasure hω (θ 0) 0
    (skewTMixingMeasure ν) (skewTMixingMeasure_Iic_zero hν), ← skewTMeasure_zero_one_zero hν,
    skewTMeasure_def, ← h01]
  have hscale : skewNormalMeasure 0 ω 0 = (skewNormalMeasure 0 1 0).map (fun x ↦ ω * x) := by
    have haff := map_affine_skewNormalMeasure 0 1 0 (a := 0) (b := ω) hω.ne'
    simpa [abs_of_pos hω] using haff.symm
  have hprod : (skewNormalMeasure 0 ω 0).prod (skewTMixingMeasure ν) =
      ((skewNormalMeasure 0 1 0).prod (skewTMixingMeasure ν)).map
        (fun p : ℝ × ℝ ↦ (ω * p.1, p.2)) := by
    rw [hscale]
    have hm := Measure.map_prod_map (skewNormalMeasure 0 1 0) (skewTMixingMeasure ν)
      (by fun_prop : Measurable fun x : ℝ ↦ ω * x) measurable_id
    rwa [Measure.map_id] at hm
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map · _) (by ext ⟨w, u⟩; simp [mul_div_assoc])

/-! ### 2. Parametric SMSN ROC Curve and Bamber AUC Specialization (Sections 3 & 4) -/

theorem fpf_smsnMeasure_mem_Ioo {ω₀ : ℝ} (hω₀ : 0 < ω₀) (ξ₀ α₀ : ℝ) {H₀ : Measure ℝ}
    [IsProbabilityMeasure H₀] (hH₀ : H₀ (Iic 0) = 0) (c : ℝ) :
    fpf (smsnMeasure ξ₀ ω₀ α₀ H₀) c ∈ Ioo 0 1 := by
  let _ := isProbabilityMeasure_smsnMeasure hω₀ ξ₀ α₀ H₀ hH₀
  exact fpf_mem_Ioo_of_strictMono_cdf (strictMono_cdf_smsnMeasure hω₀ ξ₀ α₀ H₀ hH₀) c

/-- Operating-point recovery (`\eqref{eq:roc-smsn}`) for SMSN diagnostic pairs. -/
theorem rocCurve_fpf_smsnMeasure {ω₀ : ℝ} (hω₀ : 0 < ω₀) (ξ₀ α₀ ξ₁ ω₁ α₁ : ℝ)
    {H₀ : Measure ℝ} [IsProbabilityMeasure H₀] (hH₀ : H₀ (Iic 0) = 0) (H₁ : Measure ℝ) (c : ℝ) :
    rocCurve (smsnMeasure ξ₀ ω₀ α₀ H₀) (smsnMeasure ξ₁ ω₁ α₁ H₁)
        (fpf (smsnMeasure ξ₀ ω₀ α₀ H₀) c) = tpf (smsnMeasure ξ₁ ω₁ α₁ H₁) c :=
  rocCurve_fpf_eq_tpf (smsnMeasure ξ₁ ω₁ α₁ H₁)
    ((strictMono_cdf_smsnMeasure hω₀ ξ₀ α₀ H₀ hH₀).strictMonoOn _)
    (fpf_smsnMeasure_mem_Ioo hω₀ ξ₀ α₀ hH₀ c)

/-- **Bamber's Theorem for SMSN Distributions**. -/
theorem rocIntegralAuc_smsnMeasure_eq_distributionalAuc {ω₀ ω₁ : ℝ}
    (hω₀ : 0 < ω₀) (hω₁ : 0 < ω₁) (ξ₀ α₀ ξ₁ α₁ : ℝ) {H₀ H₁ : Measure ℝ}
    [IsProbabilityMeasure H₀] [IsProbabilityMeasure H₁]
    (hH₀ : H₀ (Iic 0) = 0) (hH₁ : H₁ (Iic 0) = 0) :
    rocIntegralAuc (smsnMeasure ξ₀ ω₀ α₀ H₀) (smsnMeasure ξ₁ ω₁ α₁ H₁) =
      distributionalAuc (smsnMeasure ξ₁ ω₁ α₁ H₁) (smsnMeasure ξ₀ ω₀ α₀ H₀) := by
  let _ := isProbabilityMeasure_smsnMeasure hω₀ ξ₀ α₀ H₀ hH₀
  let _ := isProbabilityMeasure_smsnMeasure hω₁ ξ₁ α₁ H₁ hH₁
  exact rocIntegralAuc_eq_distributionalAuc _ _

/-- **ROC Slope Identity for SMSN Distributions** (`\eqref{eq:roc-slope}`). -/
theorem hasDerivAt_rocCurve_smsnMeasure {ω₀ ω₁ : ℝ} (hω₀ : 0 < ω₀) (hω₁ : 0 < ω₁)
    (ξ₀ α₀ ξ₁ α₁ : ℝ) {H₀ H₁ : Measure ℝ} [IsProbabilityMeasure H₀] [IsProbabilityMeasure H₁]
    (hH₀ : H₀ (Iic 0) = 0) (hH₁ : H₁ (Iic 0) = 0)
    (hsqrt₀ : IntegrableOn (fun u ↦ √u) (Ioi 0) H₀)
    (hsqrt₁ : IntegrableOn (fun u ↦ √u) (Ioi 0) H₁) (c : ℝ) :
    HasDerivAt (rocCurve (smsnMeasure ξ₀ ω₀ α₀ H₀) (smsnMeasure ξ₁ ω₁ α₁ H₁))
      (likelihoodRatio (smsnPDFReal ξ₀ ω₀ α₀ H₀) (smsnPDFReal ξ₁ ω₁ α₁ H₁) c)
      (fpf (smsnMeasure ξ₀ ω₀ α₀ H₀) c) := by
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁ hx₂
  have hH₀_pos : H₀ (Ioi 0) ≠ 0 := by
    have hu : H₀ (Iic 0 ∪ Ioi 0) = 1 := by rw [Iic_union_Ioi, measure_univ]
    rw [measure_union hdisj measurableSet_Ioi, hH₀, zero_add] at hu; simp [hu]
  have hcont₀ : Continuous (cdf (smsnMeasure ξ₀ ω₀ α₀ H₀)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_smsnMeasure hω₀ ξ₀ α₀ hH₀ hsqrt₀ x).continuousAt
  exact hasDerivAt_rocCurve hcont₀
    ((strictMono_cdf_smsnMeasure hω₀ ξ₀ α₀ H₀ hH₀).strictMonoOn _)
    (fpf_smsnMeasure_mem_Ioo hω₀ ξ₀ α₀ hH₀ c)
    (hasDerivAt_cdf_smsnMeasure hω₀ ξ₀ α₀ hH₀ hsqrt₀ c)
    (hasDerivAt_cdf_smsnMeasure hω₁ ξ₁ α₁ hH₁ hsqrt₁ c)
    (smsnPDFReal_pos hω₀ hH₀_pos hsqrt₀ ξ₀ α₀ c)

theorem rocIntegralAuc_snParamMeasure (θ₀ θ₁ : EuclideanSpace ℝ (Fin 3)) :
    rocIntegralAuc (snParamMeasure θ₀) (snParamMeasure θ₁) =
      distributionalAuc (snParamMeasure θ₁) (snParamMeasure θ₀) :=
  rocIntegralAuc_eq_distributionalAuc (snParamMeasure θ₀) (snParamMeasure θ₁)

theorem hasDerivAt_rocCurve_snParamMeasure (θ₀ θ₁ : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    HasDerivAt (rocCurve (snParamMeasure θ₀) (snParamMeasure θ₁))
      (likelihoodRatio (fun x ↦ snParamPDF x θ₀) (fun x ↦ snParamPDF x θ₁) c)
      (fpf (snParamMeasure θ₀) c) :=
  hasDerivAt_rocCurve (continuous_cdf_snParamMeasure θ₀)
    ((strictMono_cdf_snParamMeasure θ₀).strictMonoOn _) (fpf_snParamMeasure_mem_Ioo θ₀ c)
    (hasDerivAt_cdf_snParamMeasure θ₀ c) (hasDerivAt_cdf_snParamMeasure θ₁ c)
    (snParamPDF_pos c θ₀)

theorem rocIntegralAuc_stParamMeasure (θ₀ θ₁ : EuclideanSpace ℝ (Fin 4)) :
    rocIntegralAuc (stParamMeasure θ₀) (stParamMeasure θ₁) =
      distributionalAuc (stParamMeasure θ₁) (stParamMeasure θ₀) :=
  rocIntegralAuc_eq_distributionalAuc (stParamMeasure θ₀) (stParamMeasure θ₁)

theorem hasDerivAt_rocCurve_stParamMeasure (θ₀ θ₁ : EuclideanSpace ℝ (Fin 4)) (c : ℝ) :
    HasDerivAt (rocCurve (stParamMeasure θ₀) (stParamMeasure θ₁))
      (likelihoodRatio (fun x ↦ stParamPDF x θ₀) (fun x ↦ stParamPDF x θ₁) c)
      (fpf (stParamMeasure θ₀) c) :=
  hasDerivAt_rocCurve (continuous_cdf_stParamMeasure θ₀)
    ((strictMono_cdf_stParamMeasure θ₀).strictMonoOn _) (fpf_stParamMeasure_mem_Ioo θ₀ c)
    (hasDerivAt_cdf_stParamMeasure θ₀ c) (hasDerivAt_cdf_stParamMeasure θ₁ c)
    (stParamPDF_pos c θ₀)

/-! ### 3. Joint Smoothness and Skew-Normal (`α ≠ 0`) MLR, Bracketing, and Cutoff Regularity -/

private def coordCLM {ι : Type*} [Fintype ι] (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ θ i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma contDiff_coord {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : EuclideanSpace ℝ ι ↦ θ i) := (coordCLM i).contDiff

private lemma contDiff_gaussianPDFReal_zero_one :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianPDFReal 0 1) := by
  rw [funext gaussianPDFReal_zero_one]
  exact contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg))

private lemma contDiff_cdf_gaussianReal_zero_one :
    ContDiff ℝ (⊤ : ℕ∞) (cdf (gaussianReal 0 1)) := by
  rw [contDiff_infty_iff_deriv]
  have hd := hasDerivAt_cdf_gaussianReal 0 (v := 1) one_ne_zero
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 from
    funext fun x ↦ (hd x).deriv]
  exact contDiff_gaussianPDFReal_zero_one

/-- Joint $C^\infty$ smoothness of `(x, θ) ↦ snParamPDF x θ`. -/
theorem contDiff_top_uncurry_snParamPDF :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ snParamPDF p.1 p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ snParamPDF p.1 p.2) =
      fun p ↦ 2 * Real.exp (-p.2 1) *
        gaussianPDFReal 0 1 ((p.1 - p.2 0) * Real.exp (-p.2 1)) *
        cdf (gaussianReal 0 1) (p.2 2 * ((p.1 - p.2 0) * Real.exp (-p.2 1))) := by
    ext ⟨x, θ⟩; rw [snParamPDF_eq, Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv]
  rw [heq]
  have hc0 := (contDiff_coord (0 : Fin 3)).comp (contDiff_snd (E := ℝ))
  have hc1 := Real.contDiff_exp.comp
    ((contDiff_coord (1 : Fin 3)).comp (contDiff_snd (E := ℝ))).neg
  have hc2 := (contDiff_coord (2 : Fin 3)).comp (contDiff_snd (E := ℝ))
  have hz : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (p.1 - p.2 0) * Real.exp (-p.2 1)) :=
    (contDiff_fst.sub hc0).mul hc1
  exact ((contDiff_const.mul hc1).mul (contDiff_gaussianPDFReal_zero_one.comp hz)).mul
    (contDiff_cdf_gaussianReal_zero_one.comp (hc2.mul hz))

/-- Joint $C^1$ smoothness of `(x, θ) ↦ snParamPDF x θ`. -/
theorem contDiff_uncurry_snParamPDF :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ snParamPDF p.1 p.2) :=
  contDiff_top_uncurry_snParamPDF.of_le (by simp)

theorem continuous_snParamPDF (θ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun x ↦ snParamPDF x θ) :=
  (contDiff_top_uncurry_snParamPDF.comp (contDiff_id.prodMk contDiff_const)).continuous

theorem differentiable_snParamPDF_c (θ : EuclideanSpace ℝ (Fin 3)) :
    Differentiable ℝ (fun c ↦ snParamPDF c θ) :=
  (contDiff_uncurry_snParamPDF.comp (contDiff_id.prodMk contDiff_const)).differentiable
    one_ne_zero

theorem differentiable_snParamPDF_theta (c : ℝ) : Differentiable ℝ (snParamPDF c) :=
  (contDiff_uncurry_snParamPDF.comp (contDiff_const.prodMk contDiff_id)).differentiable
    one_ne_zero

/-- Joint $C^\infty$ smoothness of the two-group skew-normal estimating function. -/
theorem contDiff_top_uncurry_jointEstimatingFunction_snParamPDF (lam₀ lam₁ π₀ π₁ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF)) := by
  have heq : Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) ↦
        lam₁ * π₁ * snParamPDF p.1 (projGroup1 p.2) -
          lam₀ * π₀ * snParamPDF p.1 (projGroup0 p.2) := by
    ext ⟨c, θ⟩; exact jointEstimatingFunction_apply lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF c θ
  rw [heq]
  have hf₁ := contDiff_top_uncurry_snParamPDF.comp
    (contDiff_fst.prodMk ((projGroup1 (ι₀ := Fin 3) (ι₁ := Fin 3)).contDiff.comp contDiff_snd))
  have hf₀ := contDiff_top_uncurry_snParamPDF.comp
    (contDiff_fst.prodMk ((projGroup0 (ι₀ := Fin 3) (ι₁ := Fin 3)).contDiff.comp contDiff_snd))
  exact (contDiff_const.mul hf₁).sub (contDiff_const.mul hf₀)

/-- Joint $C^1$ smoothness of the two-group skew-normal estimating function. -/
theorem contDiff_uncurry_jointEstimatingFunction_snParamPDF (lam₀ lam₁ π₀ π₁ : ℝ) :
    ContDiff ℝ 1
      (Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF)) :=
  (contDiff_top_uncurry_jointEstimatingFunction_snParamPDF lam₀ lam₁ π₀ π₁).of_le (by simp)

/-- $C^1$ smoothness of `logLikelihoodRatio` for skew-normal parameters `θ₀, θ₁ ∈ ℝ³`. -/
theorem contDiff_logLikelihoodRatio_snParamPDF (θ₀ θ₁ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (logLikelihoodRatio (fun c ↦ snParamPDF c θ₀) (fun c ↦ snParamPDF c θ₁)) := by
  have heq : logLikelihoodRatio (fun c ↦ snParamPDF c θ₀) (fun c ↦ snParamPDF c θ₁) =
      fun c ↦ Real.log (snParamPDF c θ₁) - Real.log (snParamPDF c θ₀) := by
    ext c; exact logLikelihoodRatio_eq_sub (snParamPDF_pos c θ₀) (snParamPDF_pos c θ₁)
  rw [heq]
  have hc₁ := contDiff_uncurry_snParamPDF.comp (contDiff_id.prodMk (contDiff_const (c := θ₁)))
  have hc₀ := contDiff_uncurry_snParamPDF.comp (contDiff_id.prodMk (contDiff_const (c := θ₀)))
  exact (hc₁.log fun c ↦ (snParamPDF_pos c θ₁).ne').sub
    (hc₀.log fun c ↦ (snParamPDF_pos c θ₀).ne')

/-- Strict MLR for any location-shifted skew-normal pair (`ξ₀ < ξ₁`, arbitrary `α : ℝ`). -/
theorem strictMono_likelihoodRatio_snLocationShift {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (η α : ℝ) :
    StrictMono (likelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α]))) := by
  have heq : likelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α])) = fun c ↦
        skewNormalPDFReal ξ₁ (Real.exp η) α c / skewNormalPDFReal ξ₀ (Real.exp η) α c := by
    ext c; simp [likelihoodRatio_apply]
  rw [heq]; exact strictMono_skewNormalPDFReal_div_of_lt hξ (Real.exp_pos η) α

/-- Lower bound `(ξ₁ - ξ₀) / (Real.exp η) ^ 2` on `deriv (logLikelihoodRatio ...)`. -/
theorem le_deriv_logLikelihoodRatio_snLocationShift {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (η α c : ℝ) :
    (ξ₁ - ξ₀) / (Real.exp η) ^ 2 ≤
      deriv (logLikelihoodRatio (fun x ↦ snParamPDF x (toLp 2 ![ξ₀, η, α]))
        (fun x ↦ snParamPDF x (toLp 2 ![ξ₁, η, α]))) c := by
  have heq : logLikelihoodRatio (fun x ↦ snParamPDF x (toLp 2 ![ξ₀, η, α]))
      (fun x ↦ snParamPDF x (toLp 2 ![ξ₁, η, α])) = fun x ↦
        Real.log (skewNormalPDFReal ξ₁ (Real.exp η) α x /
          skewNormalPDFReal ξ₀ (Real.exp η) α x) := by
    ext x; simp [logLikelihoodRatio_apply]
  rw [heq]; exact le_deriv_log_skewNormalPDFReal_div hξ (Real.exp_pos η) α c

/-- Strict positivity of `deriv (logLikelihoodRatio ...)` everywhere on `ℝ`. -/
theorem deriv_logLikelihoodRatio_snLocationShift_pos {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (η α c : ℝ) :
    0 < deriv (logLikelihoodRatio (fun x ↦ snParamPDF x (toLp 2 ![ξ₀, η, α]))
      (fun x ↦ snParamPDF x (toLp 2 ![ξ₁, η, α]))) c :=
  (div_pos (sub_pos.mpr hξ) (sq_pos_of_pos (Real.exp_pos η))).trans_le
    (le_deriv_logLikelihoodRatio_snLocationShift hξ η α c)

/-- As `c → -∞`, the skew-normal location-shift likelihood ratio tends to `0`. -/
theorem tendsto_likelihoodRatio_snLocationShift_atBot {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (η α : ℝ) :
    Tendsto (likelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α]))) atBot (𝓝 0) := by
  let g := logLikelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
    (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α]))
  have hκ : 0 < (ξ₁ - ξ₀) / (Real.exp η) ^ 2 :=
    div_pos (sub_pos.mpr hξ) (sq_pos_of_pos (Real.exp_pos η))
  have hg_diff : Differentiable ℝ g :=
    (contDiff_logLikelihoodRatio_snParamPDF _ _).differentiable one_ne_zero
  have hg_bot : Tendsto g atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_left _ (g 0) (tendsto_id.const_mul_atBot hκ))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with c hc
    dsimp only [id_eq]
    linarith [mul_sub_le_image_sub_of_le_deriv hg_diff
      (le_deriv_logLikelihoodRatio_snLocationShift hξ η α) hc]
  have hexp : likelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α])) = fun c ↦ Real.exp (g c) := by
    ext c; dsimp only [g]; rw [logLikelihoodRatio_apply, likelihoodRatio_apply,
      Real.exp_log (div_pos (snParamPDF_pos c _) (snParamPDF_pos c _))]
  rw [hexp]; exact Real.tendsto_exp_atBot.comp hg_bot

/-- As `c → +∞`, the skew-normal location-shift likelihood ratio tends to `+∞`. -/
theorem tendsto_likelihoodRatio_snLocationShift_atTop {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (η α : ℝ) :
    Tendsto (likelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α]))) atTop atTop := by
  let g := logLikelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
    (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α]))
  have hκ : 0 < (ξ₁ - ξ₀) / (Real.exp η) ^ 2 :=
    div_pos (sub_pos.mpr hξ) (sq_pos_of_pos (Real.exp_pos η))
  have hg_diff : Differentiable ℝ g :=
    (contDiff_logLikelihoodRatio_snParamPDF _ _).differentiable one_ne_zero
  have hg_top : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left _ (g 0) (tendsto_id.const_mul_atTop hκ))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    dsimp only [id_eq]
    linarith [mul_sub_le_image_sub_of_le_deriv hg_diff
      (le_deriv_logLikelihoodRatio_snLocationShift hξ η α) hc]
  have hexp : likelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α])) = fun c ↦ Real.exp (g c) := by
    ext c; dsimp only [g]; rw [logLikelihoodRatio_apply, likelihoodRatio_apply,
      Real.exp_log (div_pos (snParamPDF_pos c _) (snParamPDF_pos c _))]
  rw [hexp]; exact Real.tendsto_exp_atTop.comp hg_top

/-- Simultaneous compact bracketing of `1` and any `τ > 0` (`ξ₀ < ξ₁`, arbitrary `α : ℝ`). -/
theorem exists_snLocationShift_bracket {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (η α : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ a b : ℝ, a < b ∧
      likelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
        (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α])) a < min 1 τ ∧
      max 1 τ < likelihoodRatio (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
        (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α])) b := by
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp
    ((tendsto_likelihoodRatio_snLocationShift_atBot hξ η α).eventually
      (Iio_mem_nhds (lt_min zero_lt_one hτ)))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((tendsto_likelihoodRatio_snLocationShift_atTop hξ η α).eventually_gt_atTop (max 1 τ))
  refine ⟨min a₀ 0, max b₀ 1, lt_of_le_of_lt (min_le_right a₀ 0)
    (lt_of_lt_of_le zero_lt_one (le_max_right b₀ 1)),
    ha₀ (min a₀ 0) (min_le_left a₀ 0), hb₀ (max b₀ 1) (le_max_left b₀ 1)⟩

/-- Exact threshold derivative of `jointEstimatingFunction` at any root `cStar` of
`estimatingFunction` for skew-normal group densities `θ₀, θ₁ ∈ ℝ³`. -/
theorem deriv_jointEstimatingFunction_snParamPDF_of_eq_zero {lam₀ lam₁ π₀ π₁ cStar : ℝ}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin 3)}
    (hroot : estimatingFunction lam₀ lam₁ π₀ π₁ (fun c ↦ snParamPDF c θ₀)
      (fun c ↦ snParamPDF c θ₁) cStar = 0) :
    deriv (fun c ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF c
        (joinParams θ₀ θ₁)) cStar =
      lam₀ * π₀ * snParamPDF cStar θ₀ *
        deriv (logLikelihoodRatio (fun c ↦ snParamPDF c θ₀)
          (fun c ↦ snParamPDF c θ₁)) cStar := by
  let f₀ : ℝ → ℝ := fun c ↦ snParamPDF c θ₀
  let g : ℝ → ℝ := logLikelihoodRatio f₀ (fun c ↦ snParamPDF c θ₁)
  let h : ℝ → ℝ := fun c ↦ lam₁ * π₁ * Real.exp (g c) - lam₀ * π₀
  have hprod : (fun c ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF c
      (joinParams θ₀ θ₁)) = f₀ * h := by
    ext c; simp only [Pi.mul_apply, jointEstimatingFunction_apply, projGroup0_joinParams,
      projGroup1_joinParams]
    dsimp only [f₀, h, g]
    have hne := (snParamPDF_pos c θ₀).ne'
    rw [logLikelihoodRatio_apply, Real.exp_log (div_pos (snParamPDF_pos c θ₁)
      (snParamPDF_pos c θ₀))]
    field_simp
  have hh_zero : lam₁ * π₁ * Real.exp (g cStar) - lam₀ * π₀ = 0 := by
    have h0 : f₀ cStar * h cStar = 0 := by
      rw [← Pi.mul_apply, ← congrFun hprod cStar, jointEstimatingFunction_def,
        projGroup0_joinParams, projGroup1_joinParams, hroot]
    exact (mul_eq_zero.mp h0).resolve_left (snParamPDF_pos cStar θ₀).ne'
  have hg_d : HasDerivAt g (deriv g cStar) cStar :=
    ((contDiff_logLikelihoodRatio_snParamPDF θ₀ θ₁).differentiable one_ne_zero cStar).hasDerivAt
  have hh_d : HasDerivAt h (lam₁ * π₁ * (Real.exp (g cStar) * deriv g cStar)) cStar :=
    ((hg_d.exp).const_mul (lam₁ * π₁)).sub_const (lam₀ * π₀)
  have hf₀_d : HasDerivAt f₀ (deriv f₀ cStar) cStar :=
    (differentiable_snParamPDF_c θ₀ cStar).hasDerivAt
  rw [hprod, (hf₀_d.mul hh_d).deriv]
  change deriv f₀ cStar * (lam₁ * π₁ * Real.exp (g cStar) - lam₀ * π₀) +
    f₀ cStar * (lam₁ * π₁ * (Real.exp (g cStar) * deriv g cStar)) =
      lam₀ * π₀ * f₀ cStar * deriv g cStar
  have hexp_val : lam₁ * π₁ * Real.exp (g cStar) = lam₀ * π₀ := sub_eq_zero.mp hh_zero
  rw [hh_zero, mul_zero, zero_add]
  calc
    f₀ cStar * (lam₁ * π₁ * (Real.exp (g cStar) * deriv g cStar)) =
        f₀ cStar * (lam₁ * π₁ * Real.exp (g cStar)) * deriv g cStar := by ring
    _ = lam₀ * π₀ * f₀ cStar * deriv g cStar := by rw [hexp_val]; ring

/-- Strictly positive threshold slope of `jointEstimatingFunction` at any root `cStar` of
`estimatingFunction` for a location-shifted skew-normal pair (`ξ₀ < ξ₁`, arbitrary `α : ℝ`). -/
theorem deriv_jointEstimatingFunction_snLocationShift_pos {ξ₀ ξ₁ η α lam₀ lam₁ π₀ π₁ cStar : ℝ}
    (hξ : ξ₀ < ξ₁) (hlam₀ : 0 < lam₀) (hπ₀ : 0 < π₀)
    (hroot : estimatingFunction lam₀ lam₁ π₀ π₁
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α])) cStar = 0) :
    0 < deriv (fun c ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF c
      (joinParams (toLp 2 ![ξ₀, η, α]) (toLp 2 ![ξ₁, η, α]))) cStar := by
  rw [deriv_jointEstimatingFunction_snParamPDF_of_eq_zero hroot]
  exact mul_pos (mul_pos (mul_pos hlam₀ hπ₀) (snParamPDF_pos cStar _))
    (deriv_logLikelihoodRatio_snLocationShift_pos hξ η α cStar)

theorem deriv_jointEstimatingFunction_snLocationShift_ne_zero
    {ξ₀ ξ₁ η α lam₀ lam₁ π₀ π₁ cStar : ℝ} (hξ : ξ₀ < ξ₁) (hlam₀ : 0 < lam₀) (hπ₀ : 0 < π₀)
    (hroot : estimatingFunction lam₀ lam₁ π₀ π₁
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₀, η, α]))
      (fun c ↦ snParamPDF c (toLp 2 ![ξ₁, η, α])) cStar = 0) :
    deriv (fun c ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF c
      (joinParams (toLp 2 ![ξ₀, η, α]) (toLp 2 ![ξ₁, η, α]))) cStar ≠ 0 :=
  (deriv_jointEstimatingFunction_snLocationShift_pos hξ hlam₀ hπ₀ hroot).ne'

/-- Non-Gaussian skew-normal cutoff instantiation (`α : ℝ` arbitrary, including `α = 1 ≠ 0`):
yields `a < b` supporting a unique global optimal cutoff `cStar ∈ (a, b)` with positive
estimating-function slope. -/
theorem existsUnique_optimalCutoff_snLocationShift {ξ₀ ξ₁ lam₀ lam₁ π₀ π₁ : ℝ}
    (hξ : ξ₀ < ξ₁) (η α : ℝ) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) :
    let θ₀ := toLp 2 ![ξ₀, η, α]; let θ₁ := toLp 2 ![ξ₁, η, α]
    ∃ a b : ℝ, a < b ∧ ∃! cStar, cStar ∈ Ioo a b ∧
      optimalCutoffSet a b lam₀ lam₁ π₀ π₁
          (cdf (snParamMeasure θ₀)) (cdf (snParamMeasure θ₁)) = {cStar} ∧
        estimatingFunction lam₀ lam₁ π₀ π₁
            (fun c ↦ snParamPDF c θ₀) (fun c ↦ snParamPDF c θ₁) cStar = 0 ∧
        0 < deriv (fun c ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ snParamPDF snParamPDF c
            (joinParams θ₀ θ₁)) cStar := by
  dsimp only; let θ₀ := toLp 2 ![ξ₀, η, α]; let θ₁ := toLp 2 ![ξ₁, η, α]
  obtain ⟨a, b, hab, ha_lt, hb_gt⟩ :=
    exists_snLocationShift_bracket hξ η α (costPrevRatio_pos hlam₀ hlam₁ hπ₀ hπ₁)
  have ha_neg : estimatingFunction lam₀ lam₁ π₀ π₁
      (fun c ↦ snParamPDF c θ₀) (fun c ↦ snParamPDF c θ₁) a < 0 := by
    have hlt := lt_of_lt_of_le ha_lt (min_le_right 1 _)
    rw [likelihoodRatio_apply, costPrevRatio_apply,
      div_lt_div_iff₀ (snParamPDF_pos a θ₀) (mul_pos hlam₁ hπ₁)] at hlt
    rw [estimatingFunction_apply]; linarith
  have hb_pos : 0 < estimatingFunction lam₀ lam₁ π₀ π₁
      (fun c ↦ snParamPDF c θ₀) (fun c ↦ snParamPDF c θ₁) b := by
    have hgt := lt_of_le_of_lt (le_max_right 1 _) hb_gt
    rw [costPrevRatio_apply, likelihoodRatio_apply,
      div_lt_div_iff₀ (mul_pos hlam₁ hπ₁) (snParamPDF_pos b θ₀)] at hgt
    rw [estimatingFunction_apply]; linarith
  obtain ⟨⟨cStar, ⟨hc_mem, hc_lr⟩, hc_uniq⟩, hc_opt⟩ :=
    existsUnique_optimalCutoff_of_mlr_Icc hab hlam₀ hlam₁ hπ₀ hπ₁
      (continuous_cdf_snParamMeasure θ₀).continuousOn
      (continuous_cdf_snParamMeasure θ₁).continuousOn
      (fun c _ ↦ hasDerivAt_cdf_snParamMeasure θ₀ c)
      (fun c _ ↦ hasDerivAt_cdf_snParamMeasure θ₁ c)
      (continuous_snParamPDF θ₀).continuousOn (continuous_snParamPDF θ₁).continuousOn
      (fun c _ ↦ snParamPDF_pos c θ₀)
      ((strictMono_likelihoodRatio_snLocationShift hξ η α).strictMonoOn (Ioo a b)) ha_neg hb_pos
  have hc_zero :=
    (estimatingFunction_eq_zero_iff_likelihoodRatio hlam₁ hπ₁ (snParamPDF_pos cStar θ₀).ne').mpr
      hc_lr
  refine ⟨a, b, hab, cStar, ⟨hc_mem, (hc_opt cStar hc_mem hc_lr).1, hc_zero,
      deriv_jointEstimatingFunction_snLocationShift_pos hξ hlam₀ hπ₀ hc_zero⟩,
    fun c' ⟨hc'_mem, _, hc'_zero, _⟩ ↦ hc_uniq c' ⟨hc'_mem,
      (estimatingFunction_eq_zero_iff_likelihoodRatio hlam₁ hπ₁ (snParamPDF_pos c' θ₀).ne').mp
        hc'_zero⟩⟩

end Papers.arxiv_2605_07829
