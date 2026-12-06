module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinzhe Yuan, Zhuo Chen, Jianshu Zhang, Huan
   Xiong, Nanyang Ye, Yuqiang Li, Qinying Gu, "Unleashing LLMs in Bayesian Optimization:
   Preference-Guided Framework for Scientific Discovery", arXiv:2605.17976 (v1),
   https://arxiv.org/abs/2605.17976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import PaperLib.Probability.Distributions.CovarianceRKHS
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.CovarianceBilinDual

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Exponential Linear Lifts of Gaussian Measures and Region-Lifted Gaussian Processes

This module formalizes the preference-reweighting framework, region-lifted Gaussian process (GP)
mean-shift laws, confidence-calibrated guidance scaling, and separable Banach-space Cameron–Martin
exponential tilting theory from `arXiv:2605.17976v1`, proved under standard Lean axioms:

1. **Banach-space Gaussian exponential linear lift**: Using `ProbabilityTheory.covarianceOp`
   ($C : E^* \to E$) and `ProbabilityTheory.cgf`, proves closed-form cumulant generating function
   `cgf_dual_eq`, Radon–Nikodym density of `expLinearLift`, exact Cameron–Martin shift identity
   $\mathbb P_\lambda = \mathbb P \circ (\cdot + \lambda C\ell)^{-1}$, preservation of
   `IsGaussian` with shifted mean $m + \lambda C\ell$ and unchanged covariance, expected lift
   $\lambda\langle C\ell,\ell\rangle = \lambda\,\mathrm{Var}_{\mathbb P}[\ell]$, and increment
   achievability characterizations (with the $\Delta = 0$, $\mathrm{Var} = 0$ Dirac witness).
2. **Region-lifted GP preferences and confidence calibration**: `pairwiseSigmoidPref`,
   `prefPosterior`, `regionalFunctional`, `regionLiftPref`, `shiftedGPMean`, `crossCovMatrix`,
   `regionalLiftMeasure`, and `calibratedGuidanceStrength`, preservation of
   `IsMeanCovGaussianProcess` and path-space `gaussianProcessLaw`, finite query marginal law
   $\mathcal N(\mu_X + \lambda \Sigma_{X\mathcal G} a, \Sigma_{XX})$, expected regional lift
   $\lambda a^\top \Sigma_{\mathcal G\mathcal G} a$, and calibrated shift
   $c\sqrt{a^\top \Sigma_{\mathcal G\mathcal G} a}$.

## Main declarations

* **Banach-space Gaussian lift**: `expLinearLift`, `cgf_dual_eq`, `rnDeriv_expLinearLift`,
  `expLinearLift_eq_map_add`, `isGaussian_expLinearLift`, `integral_id_expLinearLift`,
  `integral_dual_expLinearLift`, `covarianceBilinDual_expLinearLift`, `covarianceOp_expLinearLift`,
  `expectedLift_expLinearLift`, `expectedLift_expLinearLift_eq_mul_variance`,
  `forall_exists_expectedLift_iff_var_pos`, `exists_expectedLift_iff_var_pos_of_ne_zero`,
  `expectedLift_eq_iff_of_var_pos`, `exists_expectedLift_zero_of_var_eq_zero_dirac`.
* **Region-lifted GPs & calibration**: `pairwiseSigmoidPref`, `prefPosterior`, `crossCovMatrix`,
  `regionalFunctional`, `regionLiftPref`, `shiftedGPMean`, `calibratedGuidanceStrength`,
  `regionalLiftMeasure`, `isMeanCovGaussianProcess_regionalLiftMeasure`,
  `tilted_gaussianProcessLaw`, `hasLaw_toLp_regionalLiftMeasure`, `variance_regionalFunctional`,
  `expectedRegionalLift_regionalLiftMeasure`, `expectedRegionalLift_calibratedGuidanceStrength`,
  `expectedRegionalLift_calibratedGuidanceStrength_eq_mul_sqrt_variance`.

## Source correspondence

* `iclr2026_conference.tex` (`arXiv:2605.17976v1`):
  * Section 3.1 (`iclr2026_conference.tex:168--173`): `pairwiseSigmoidPref`, `prefPosterior`,
    `prefPosterior_exp`, `prefPosterior_regionLiftPref`.
  * Section 3.2, Proposition 1 (`iclr2026_conference.tex:174--261`):
    `regionalFunctional`, `regionLiftPref`, `shiftedGPMean`, `crossCovMatrix`,
    `regionalLiftMeasure`, `calibratedGuidanceStrength`,
    `isMeanCovGaussianProcess_regionalLiftMeasure`, `tilted_gaussianProcessLaw`,
    `hasLaw_toLp_regionalLiftMeasure`, `variance_regionalFunctional`,
    `expectedRegionalLift_regionalLiftMeasure`, `expectedRegionalLift_calibratedGuidanceStrength`.
  * Appendix A, Theorem 2 (`iclr2026_conference.tex:598--648`): `cgf_dual_eq`, `expLinearLift`,
    `rnDeriv_expLinearLift`, `expLinearLift_eq_map_add`, `isGaussian_expLinearLift`,
    `integral_id_expLinearLift`, `covarianceBilinDual_expLinearLift`, `covarianceOp_expLinearLift`,
    `expectedLift_expLinearLift_eq_mul_variance`, `forall_exists_expectedLift_iff_var_pos`,
    `exists_expectedLift_iff_var_pos_of_ne_zero`, `expectedLift_eq_iff_of_var_pos`,
    `exists_expectedLift_zero_of_var_eq_zero_dirac`.
-/

public section

namespace Papers.arxiv_2605_17976

open Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: Banach-space Gaussian covariance operator and exponential linear lift -/

section BanachGaussianLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Exponentially lifted measure $\mathbb P_\lambda = \mathbb P.\mathrm{tilted}(\lambda \ell)$. -/
noncomputable def expLinearLift (P : Measure E) (ℓ : StrongDual ℝ E) (lam : ℝ) : Measure E :=
  P.tilted (fun f ↦ lam * ℓ f)
/-- Unfolding equation for `expLinearLift`. -/
theorem expLinearLift_def (P : Measure E) (ℓ : StrongDual ℝ E) (lam : ℝ) :
    expLinearLift P ℓ lam = P.tilted (fun f ↦ lam * ℓ f) := by rfl
/-- At zero guidance strength `lam = 0`, `expLinearLift` equals `P`. -/
@[simp, grind =]
theorem expLinearLift_zero (P : Measure E) [IsProbabilityMeasure P] (ℓ : StrongDual ℝ E) :
    expLinearLift P ℓ 0 = P := by simp [expLinearLift_def]
/-- Along the zero functional `ℓ = 0`, `expLinearLift` leaves any probability measure unchanged. -/
@[simp, grind =]
theorem expLinearLift_zero_dual (P : Measure E) [IsProbabilityMeasure P] (lam : ℝ) :
    expLinearLift P 0 lam = P := by simp [expLinearLift_def]

section Borel

variable [BorelSpace E] (P : Measure E) [IsGaussian P]

/-- Closed-form quadratic cumulant generating function `cgf ℓ P lam` for a Gaussian measure `P`. -/
theorem cgf_dual_eq (ℓ : StrongDual ℝ E) (lam : ℝ) :
    cgf ℓ P lam = lam * (∫ f, ℓ f ∂P) + lam ^ 2 * Var[ℓ; P] / 2 := by
  rw [cgf, IsGaussian.mgf_dual ℓ lam, Real.log_exp]; ring

/-- For a Gaussian measure `P`, `expLinearLift P ℓ lam` is a probability measure. -/
instance instIsProbabilityMeasureExpLinearLift (ℓ : StrongDual ℝ E) (lam : ℝ) :
    IsProbabilityMeasure (expLinearLift P ℓ lam) :=
  isProbabilityMeasure_tilted <| by
    have hmem : lam ∈ integrableExpSet ℓ P :=
      (IsGaussian.integrableExpSet_dual (μ := P) ℓ).symm ▸ Set.mem_univ lam
    exact hmem

/-- Radon–Nikodym density identity $\frac{d\mathbb P_\lambda}{d\mathbb P}(f) =
\exp(\lambda \ell(f) - \psi(\lambda))$ almost everywhere with respect to `P`. -/
theorem rnDeriv_expLinearLift (ℓ : StrongDual ℝ E) (lam : ℝ) :
    (expLinearLift P ℓ lam).rnDeriv P =ᵐ[P]
      fun f ↦ ENNReal.ofReal (Real.exp (lam * ℓ f - cgf ℓ P lam)) := by
  have hZ : 0 < ∫ x, Real.exp (lam * ℓ x) ∂P := by
    change 0 < mgf ℓ P lam
    rw [IsGaussian.mgf_dual ℓ lam]
    exact Real.exp_pos _
  filter_upwards [rnDeriv_tilted_left_self (μ := P) (f := fun f ↦ lam * ℓ f) (by fun_prop)]
    with f hf
  rw [expLinearLift_def, hf, cgf, mgf, Real.exp_sub, Real.exp_log hZ]

section SeparableBanach

variable [CompleteSpace E] [SecondCountableTopology E]

/-- **Cameron–Martin exponential linear lift law**: tilting a Gaussian measure `P` by
`exp (lam * ℓ f)` equals pushing `P` forward along translation by `lam • covarianceOp P ℓ`. -/
theorem expLinearLift_eq_map_add (ℓ : StrongDual ℝ E) (lam : ℝ) :
    expLinearLift P ℓ lam = P.map (fun f ↦ f + lam • covarianceOp P ℓ) := by
  rcases eq_or_lt_of_le (variance_nonneg ℓ P) with hvar0 | hvar_pos
  · have hmap_dirac : P.map ℓ = Measure.dirac (P[ℓ]) := by
      rw [IsGaussian.map_eq_gaussianReal ℓ, ← hvar0, Real.toNNReal_zero, gaussianReal_zero_var]
    have hae : (fun f ↦ ℓ f) =ᵐ[P] fun _ ↦ P[ℓ] := by
      rw [Filter.EventuallyEq, ae_iff]
      have hnull : (P.map ℓ) ({P[ℓ]}ᶜ) = 0 := by rw [hmap_dirac]; simp
      rwa [Measure.map_apply (by fun_prop) (measurableSet_singleton _).compl] at hnull
    have htilt : expLinearLift P ℓ lam = P := by
      rw [expLinearLift_def, tilted_congr (hae.mono fun _ hf ↦ congrArg (lam * ·) hf),
        tilted_const]
    have hcov0 : covarianceOp P ℓ = 0 := by
      apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ); intro ϕ
      rw [apply_covarianceOp, covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
        covariance]
      exact integral_eq_zero_of_ae (hae.mono fun _ hf ↦ by simp [hf])
    rw [htilt, hcov0, smul_zero]; simp
  · refine Measure.ext_of_charFunDual (funext fun ϕ ↦ ?_)
    have hlaw_ℓ : HasLaw ℓ (gaussianReal (P[ℓ]) (Var[ℓ; P]).toNNReal) P :=
      ⟨by fun_prop, IsGaussian.map_eq_gaussianReal ℓ⟩
    let α : ℝ := cov[ℓ, ϕ; P] / Var[ℓ; P]
    let ψ : StrongDual ℝ E := ϕ - α • ℓ
    have h_mem_ℓ : MemLp ℓ 2 P := IsGaussian.memLp_dual P ℓ 2 (by simp)
    have h_mem_ϕ : MemLp ϕ 2 P := IsGaussian.memLp_dual P ϕ 2 (by simp)
    have h_mem_ψ : MemLp ψ 2 P := IsGaussian.memLp_dual P ψ 2 (by simp)
    have hcov_ℓψ : cov[ℓ, ψ; P] = 0 := by
      have hψ_eq : (⇑ψ : E → ℝ) = ⇑ϕ - fun f ↦ α * ℓ f := rfl
      rw [hψ_eq, covariance_sub_right h_mem_ℓ h_mem_ϕ (h_mem_ℓ.const_mul α),
        covariance_const_mul_right, covariance_self h_mem_ℓ.aemeasurable,
        div_mul_cancel₀ _ hvar_pos.ne', sub_self]
    have h_pair_gauss : HasGaussianLaw (fun f ↦ (ℓ f, ψ f)) P := by
      let T : E →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod ℓ ψ
      have : IsGaussian (P.map T) := isGaussian_map T
      exact IsGaussian.hasGaussianLaw (X := T) (by fun_prop)
    let z : ℂ := (lam : ℂ) + (α : ℂ) * Complex.I
    have h_indep_exp :
        IndepFun (fun f ↦ Complex.exp (z * ℓ f)) (fun f ↦ Complex.exp (ψ f * Complex.I)) P :=
      (h_pair_gauss.indepFun_of_covariance_eq_zero hcov_ℓψ).comp
        (φ := fun x : ℝ ↦ Complex.exp (z * x))
        (ψ := fun y : ℝ ↦ Complex.exp (y * Complex.I)) (by fun_prop) (by fun_prop)
    have h_lhs : charFunDual (expLinearLift P ℓ lam) ϕ =
        (Complex.exp (-(lam * P[ℓ] + lam ^ 2 * Var[ℓ; P] / 2 : ℝ))) *
          (complexMGF ℓ P z * charFunDual P ψ) := by
      have hmgf : ∫ f, Real.exp (lam * ℓ f) ∂P =
          Real.exp (lam * P[ℓ] + lam ^ 2 * Var[ℓ; P] / 2) := by
        change mgf ℓ P lam = _
        rw [IsGaussian.mgf_dual ℓ lam]
        congr 1; ring
      rw [expLinearLift_def, charFunDual_apply, integral_tilted, hmgf]
      have hfun : (fun f ↦ (Real.exp (lam * ℓ f) /
            Real.exp (lam * P[ℓ] + lam ^ 2 * Var[ℓ; P] / 2)) •
            Complex.exp (ϕ f * Complex.I)) =
          fun f ↦ Complex.exp (-(lam * P[ℓ] + lam ^ 2 * Var[ℓ; P] / 2 : ℝ)) *
            (Complex.exp (z * ℓ f) * Complex.exp (ψ f * Complex.I)) := by
        ext f
        rw [Complex.real_smul, ← Real.exp_sub, Complex.ofReal_exp, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add]
        congr 1; change _ = _ + (z * _ + ↑(ϕ f - α * ℓ f) * Complex.I)
        dsimp only [z]; push_cast; ring
      rw [hfun, integral_const_mul,
        h_indep_exp.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)]; rfl
    have h_mean_ψ : P[ψ] = P[ϕ] - α * P[ℓ] := by
      change ∫ f, (ϕ f - α * ℓ f) ∂P = P[ϕ] - α * P[ℓ]
      rw [integral_sub (IsGaussian.integrable_dual P ϕ)
        ((IsGaussian.integrable_dual P ℓ).const_mul α), integral_const_mul]
    have h_var_ϕ : Var[ϕ; P] = Var[ψ; P] + α ^ 2 * Var[ℓ; P] := by
      have hϕ_eq : (⇑ϕ : E → ℝ) = ⇑ψ + fun f ↦ α * ℓ f := by ext f; simp [ψ]
      have hcov_ψ : cov[ψ, fun f ↦ α * ℓ f; P] = 0 := by
        rw [covariance_const_mul_right, covariance_comm, hcov_ℓψ, mul_zero]
      rw [hϕ_eq, variance_add h_mem_ψ (h_mem_ℓ.const_mul α), hcov_ψ,
        variance_const_mul α ℓ P]; ring
    rw [h_lhs, complexMGF_gaussianReal hlaw_ℓ z, IsGaussian.charFunDual_eq ψ,
      Real.coe_toNNReal _ (variance_nonneg _ _), charFunDual_map_add_const,
      IsGaussian.charFunDual_eq ϕ, map_smul, smul_eq_mul, apply_covarianceOp,
      covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      integral_complex_ofReal, integral_complex_ofReal,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hαv : (α : ℂ) * (Var[ℓ; P] : ℂ) = (cov[ℓ, ϕ; P] : ℂ) := by
      exact_mod_cast div_mul_cancel₀ (cov[ℓ, ϕ; P]) hvar_pos.ne'
    rw [h_mean_ψ, h_var_ϕ]; dsimp only [z]; push_cast
    linear_combination (lam : ℂ) * Complex.I * hαv +
      ((Var[ℓ; P] : ℂ) * (α : ℂ) ^ 2 / 2) * Complex.I_sq

/-- Exponentially lifting a Gaussian measure preserves `IsGaussian`. -/
instance instIsGaussianExpLinearLift (ℓ : StrongDual ℝ E) (lam : ℝ) :
    IsGaussian (expLinearLift P ℓ lam) := by rw [expLinearLift_eq_map_add]; infer_instance
/-- Named theorem form of `instIsGaussianExpLinearLift`. -/
theorem isGaussian_expLinearLift (ℓ : StrongDual ℝ E) (lam : ℝ) :
    IsGaussian (expLinearLift P ℓ lam) := inferInstance
/-- Shifted Bochner mean identity $m_\lambda = m + \lambda C\ell$ under `expLinearLift`. -/
@[simp, grind =]
theorem integral_id_expLinearLift (ℓ : StrongDual ℝ E) (lam : ℝ) :
    ∫ f, f ∂(expLinearLift P ℓ lam) = (∫ f, f ∂P) + lam • covarianceOp P ℓ := by
  rw [expLinearLift_eq_map_add, integral_map (by fun_prop) (by fun_prop),
    integral_add IsGaussian.integrable_fun_id (integrable_const _), integral_const,
    probReal_univ, one_smul]
/-- Shifted expectation of any continuous linear functional `ϕ` under `expLinearLift`. -/
theorem integral_dual_expLinearLift (ℓ ϕ : StrongDual ℝ E) (lam : ℝ) :
    ∫ f, ϕ f ∂(expLinearLift P ℓ lam) = (∫ f, ϕ f ∂P) + lam * ϕ (covarianceOp P ℓ) := by
  rw [IsGaussian.integral_dual, integral_id_expLinearLift, map_add, map_smul, smul_eq_mul,
    ← IsGaussian.integral_dual]
/-- Covariance-form invariance under `expLinearLift`: `covarianceBilinDual` is unchanged. -/
@[simp, grind =]
theorem covarianceBilinDual_expLinearLift (ℓ : StrongDual ℝ E) (lam : ℝ) :
    covarianceBilinDual (expLinearLift P ℓ lam) = covarianceBilinDual P := by
  ext L₁ L₂
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    expLinearLift_eq_map_add, covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  have hcomp (L : StrongDual ℝ E) : L ∘ (fun f : E ↦ f + lam • covarianceOp P ℓ) =
      fun f ↦ L f + L (lam • covarianceOp P ℓ) := by ext f; simp
  rw [hcomp L₁, hcomp L₂, covariance_add_const_left (IsGaussian.integrable_dual P L₁),
    covariance_add_const_right (IsGaussian.integrable_dual P L₂)]
/-- Covariance operator invariance under `expLinearLift`: `covarianceOp` is unchanged. -/
@[simp, grind =]
theorem covarianceOp_expLinearLift (ℓ : StrongDual ℝ E) (lam : ℝ) :
    covarianceOp (expLinearLift P ℓ lam) = covarianceOp P := by
  ext ℓ'
  refine sub_eq_zero.mp (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ϕ ↦ ?_)
  rw [map_sub, apply_covarianceOp, apply_covarianceOp, covarianceBilinDual_expLinearLift, sub_self]
/-- Expected lift of `ℓ` in covariance-operator pairing form $\lambda \ell(C\ell)$. -/
theorem expectedLift_expLinearLift (ℓ : StrongDual ℝ E) (lam : ℝ) :
    ∫ f, ℓ f ∂(expLinearLift P ℓ lam) - ∫ f, ℓ f ∂P = lam * ℓ (covarianceOp P ℓ) := by
  rw [integral_dual_expLinearLift, add_sub_cancel_left]
/-- Expected lift of `ℓ` in scalar variance form $\lambda\,\mathrm{Var}_{\mathbb P}[\ell(f)]$. -/
theorem expectedLift_expLinearLift_eq_mul_variance (ℓ : StrongDual ℝ E) (lam : ℝ) :
    ∫ f, ℓ f ∂(expLinearLift P ℓ lam) - ∫ f, ℓ f ∂P = lam * Var[ℓ; P] := by
  rw [expectedLift_expLinearLift, apply_covarianceOp,
    covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id]
/-- Universal increment achievability: every `Δ : ℝ` is achievable iff `0 < Var[ℓ; P]`. -/
theorem forall_exists_expectedLift_iff_var_pos (ℓ : StrongDual ℝ E) :
    (∀ Δ : ℝ, ∃ lam : ℝ, ∫ f, ℓ f ∂(expLinearLift P ℓ lam) - ∫ f, ℓ f ∂P = Δ) ↔
      0 < Var[ℓ; P] := by
  simp_rw [expectedLift_expLinearLift_eq_mul_variance]
  refine ⟨fun h ↦ ?_, fun h Δ ↦ ⟨Δ / Var[ℓ; P], div_mul_cancel₀ Δ h.ne'⟩⟩
  obtain ⟨lam, hlam⟩ := h 1
  exact lt_of_le_of_ne (variance_nonneg ℓ P) (fun h0 ↦ by simp [← h0] at hlam)
/-- Nonzero increment achievability: for `Δ ≠ 0`, `Δ` is achievable iff `0 < Var[ℓ; P]`. -/
theorem exists_expectedLift_iff_var_pos_of_ne_zero (ℓ : StrongDual ℝ E) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    (∃ lam : ℝ, ∫ f, ℓ f ∂(expLinearLift P ℓ lam) - ∫ f, ℓ f ∂P = Δ) ↔ 0 < Var[ℓ; P] := by
  simp_rw [expectedLift_expLinearLift_eq_mul_variance]
  refine ⟨fun ⟨lam, hlam⟩ ↦ ?_, fun h ↦ ⟨Δ / Var[ℓ; P], div_mul_cancel₀ Δ h.ne'⟩⟩
  exact lt_of_le_of_ne (variance_nonneg ℓ P) (fun h0 ↦ hΔ (by simpa [← h0] using hlam.symm))
/-- Unique guidance-strength formula when `0 < Var[ℓ; P]`: lift equals `Δ` iff `lam = Δ / Var`. -/
theorem expectedLift_eq_iff_of_var_pos (ℓ : StrongDual ℝ E) (hvar : 0 < Var[ℓ; P]) (lam Δ : ℝ) :
    ∫ f, ℓ f ∂(expLinearLift P ℓ lam) - ∫ f, ℓ f ∂P = Δ ↔ lam = Δ / Var[ℓ; P] := by
  rw [expectedLift_expLinearLift_eq_mul_variance, eq_div_iff hvar.ne']
end SeparableBanach
end Borel
end BanachGaussianLift

/-- Degenerate zero-increment witness on `Measure.dirac (0 : ℝ)`: `Var[id; dirac 0] = 0`, yet the
zero increment `Δ = 0` is achieved by every `lam : ℝ`. -/
theorem exists_expectedLift_zero_of_var_eq_zero_dirac :
    IsGaussian (Measure.dirac (0 : ℝ)) ∧
      Var[⇑(ContinuousLinearMap.id ℝ ℝ); Measure.dirac (0 : ℝ)] = 0 ∧
      ∀ lam : ℝ, ∫ f, (ContinuousLinearMap.id ℝ ℝ) f
          ∂(expLinearLift (Measure.dirac (0 : ℝ)) (ContinuousLinearMap.id ℝ ℝ) lam) -
        ∫ f, (ContinuousLinearMap.id ℝ ℝ) f ∂(Measure.dirac (0 : ℝ)) = 0 := by
  have hvar : Var[⇑(ContinuousLinearMap.id ℝ ℝ); Measure.dirac (0 : ℝ)] = 0 :=
    variance_dirac (X := ⇑(ContinuousLinearMap.id ℝ ℝ)) 0
  refine ⟨inferInstance, hvar, fun lam ↦ ?_⟩
  rw [expectedLift_expLinearLift_eq_mul_variance (Measure.dirac (0 : ℝ))
    (ContinuousLinearMap.id ℝ ℝ) lam, hvar, mul_zero]

/-! ### Part 2: Region-lifted preference functionals on Gaussian processes & calibration -/

section RegionLiftedGP

variable {X Ω G : Type*}

/-- Pairwise sigmoid preference functional $\rho(f) = \sigma(f(x_1) - f(x_2))$. -/
noncomputable def pairwiseSigmoidPref (x₁ x₂ : X) (f : X → ℝ) : ℝ := Real.sigmoid (f x₁ - f x₂)
/-- Unfolding equation for `pairwiseSigmoidPref`. -/
theorem pairwiseSigmoidPref_def (x₁ x₂ : X) :
    pairwiseSigmoidPref x₁ x₂ = fun f ↦ Real.sigmoid (f x₁ - f x₂) := by rfl
/-- Pointwise evaluation of `pairwiseSigmoidPref`. -/
@[simp, grind =]
theorem pairwiseSigmoidPref_apply (x₁ x₂ : X) (f : X → ℝ) :
    pairwiseSigmoidPref x₁ x₂ f = Real.sigmoid (f x₁ - f x₂) := by rfl
/-- Complementary antisymmetry of `pairwiseSigmoidPref` under swapping `x₁` and `x₂`. -/
theorem pairwiseSigmoidPref_swap_add (x₁ x₂ : X) (f : X → ℝ) :
    pairwiseSigmoidPref x₁ x₂ f + pairwiseSigmoidPref x₂ x₁ f = 1 := by
  rw [pairwiseSigmoidPref_apply, pairwiseSigmoidPref_apply, ← neg_sub (f x₁) (f x₂),
    Real.sigmoid_neg, add_sub_cancel]

/-- Normalized preference-reweighted Bayesian posterior measure proportional to `ρ` under `P`. -/
noncomputable def prefPosterior [MeasurableSpace Ω] (P : Measure Ω) (ρ : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω / ∫ ω', ρ ω' ∂P))
/-- Unfolding equation for `prefPosterior`. -/
theorem prefPosterior_def [MeasurableSpace Ω] (P : Measure Ω) (ρ : Ω → ℝ) :
    prefPosterior P ρ = P.withDensity (fun ω ↦ ENNReal.ofReal (ρ ω / ∫ ω', ρ ω' ∂P)) := by rfl
/-- Exponential preference bridge: reweighting `P` by `ω ↦ exp (g ω)` equals `P.tilted g`. -/
@[simp]
theorem prefPosterior_exp [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → ℝ) :
    prefPosterior P (fun ω ↦ Real.exp (g ω)) = P.tilted g := by rfl

/-- Cross-covariance matrix $\Sigma_{X\mathcal G}$ with entries `k (xQuery j) (xGrid g)`. -/
def crossCovMatrix {J : Type*} (k : X → X → ℝ) (xQuery : J → X) (xGrid : G → X) : Matrix J G ℝ :=
  Matrix.of fun j g ↦ k (xQuery j) (xGrid g)
/-- Unfolding equation for `crossCovMatrix`. -/
theorem crossCovMatrix_def {J : Type*} (k : X → X → ℝ) (xQuery : J → X) (xGrid : G → X) :
    crossCovMatrix k xQuery xGrid = Matrix.of fun j g ↦ k (xQuery j) (xGrid g) := by rfl
/-- Entrywise evaluation of `crossCovMatrix`. -/
@[simp, grind =]
theorem crossCovMatrix_apply {J : Type*} (k : X → X → ℝ) (xQuery : J → X) (xGrid : G → X)
    (j : J) (g : G) : crossCovMatrix k xQuery xGrid j g = k (xQuery j) (xGrid g) := by rfl
/-- When `xQuery = xGrid`, `crossCovMatrix` coincides with `RKHS.gramMatrix k xGrid`. -/
theorem crossCovMatrix_self (k : X → X → ℝ) (xGrid : G → X) :
    crossCovMatrix k xGrid xGrid = RKHS.gramMatrix k xGrid := by
  rw [crossCovMatrix_def, RKHS.gramMatrix_def]

section FiniteGrid

variable [Fintype G]

/-- Linear regional functional $a^\top F_{\mathcal G} = \sum_{g \in G} a_g f(x_g)$. -/
def regionalFunctional (xGrid : G → X) (a : G → ℝ) (f : X → ℝ) : ℝ := ∑ g : G, a g * f (xGrid g)
/-- Unfolding equation for `regionalFunctional`. -/
theorem regionalFunctional_def (xGrid : G → X) (a : G → ℝ) :
    regionalFunctional xGrid a = fun f ↦ ∑ g : G, a g * f (xGrid g) := by rfl
/-- Pointwise evaluation of `regionalFunctional`. -/
@[simp, grind =]
theorem regionalFunctional_apply (xGrid : G → X) (a : G → ℝ) (f : X → ℝ) :
    regionalFunctional xGrid a f = ∑ g : G, a g * f (xGrid g) := by rfl
/-- Dot-product form $a^\top F_{\mathcal G}$ of `regionalFunctional`. -/
theorem regionalFunctional_eq_dotProduct (xGrid : G → X) (a : G → ℝ) (f : X → ℝ) :
    regionalFunctional xGrid a f = a ⬝ᵥ fun g ↦ f (xGrid g) := by rfl

/-- Region-lifted exponential preference functional $\exp(\lambda\, a^\top F_{\mathcal G})$. -/
noncomputable def regionLiftPref (xGrid : G → X) (a : G → ℝ) (lam : ℝ) (f : X → ℝ) : ℝ :=
  Real.exp (lam * regionalFunctional xGrid a f)
/-- Unfolding equation for `regionLiftPref`. -/
theorem regionLiftPref_def (xGrid : G → X) (a : G → ℝ) (lam : ℝ) :
    regionLiftPref xGrid a lam = fun f ↦ Real.exp (lam * regionalFunctional xGrid a f) := by rfl
/-- Pointwise evaluation of `regionLiftPref`. -/
@[simp, grind =]
theorem regionLiftPref_apply (xGrid : G → X) (a : G → ℝ) (lam : ℝ) (f : X → ℝ) :
    regionLiftPref xGrid a lam f = Real.exp (lam * regionalFunctional xGrid a f) := by rfl

/-- Shifted GP mean function $\mu_\lambda(x) = \mu(x) + \lambda \sum_{g \in G} a_g k(x, x_g)$. -/
def shiftedGPMean (μ : X → ℝ) (k : X → X → ℝ) (xGrid : G → X) (a : G → ℝ) (lam : ℝ) (x : X) : ℝ :=
  μ x + lam * ∑ g : G, a g * k x (xGrid g)
/-- Unfolding equation for `shiftedGPMean`. -/
theorem shiftedGPMean_def (μ : X → ℝ) (k : X → X → ℝ) (xGrid : G → X) (a : G → ℝ) (lam : ℝ) :
    shiftedGPMean μ k xGrid a lam = fun x ↦ μ x + lam * ∑ g : G, a g * k x (xGrid g) := by rfl
/-- Pointwise evaluation of `shiftedGPMean`. -/
@[simp, grind =]
theorem shiftedGPMean_apply (μ : X → ℝ) (k : X → X → ℝ) (xGrid : G → X) (a : G → ℝ) (lam : ℝ)
    (x : X) : shiftedGPMean μ k xGrid a lam x = μ x + lam * ∑ g : G, a g * k x (xGrid g) := by rfl

/-- Confidence-calibrated guidance strength $c / \sqrt{a^\top \Sigma_{\mathcal G\mathcal G} a}$. -/
noncomputable def calibratedGuidanceStrength (k : X → X → ℝ) (xGrid : G → X) (a : G → ℝ)
    (c : ℝ) : ℝ :=
  c / Real.sqrt (a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a))
/-- Unfolding equation for `calibratedGuidanceStrength`. -/
theorem calibratedGuidanceStrength_def (k : X → X → ℝ) (xGrid : G → X) (a : G → ℝ) :
    calibratedGuidanceStrength k xGrid a =
      fun c ↦ c / Real.sqrt (a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a)) := by rfl
/-- Pointwise evaluation of `calibratedGuidanceStrength`. -/
@[simp, grind =]
theorem calibratedGuidanceStrength_apply (k : X → X → ℝ) (xGrid : G → X) (a : G → ℝ) (c : ℝ) :
    calibratedGuidanceStrength k xGrid a c =
      c / Real.sqrt (a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a)) := by rfl

private noncomputable def gridDual {J : Finset X} (xGrid : G → X)
    (hgrid : ∀ g, xGrid g ∈ J) (a : G → ℝ) : StrongDual ℝ (J → ℝ) :=
  ∑ g : G, a g • ContinuousLinearMap.proj (R := ℝ) ⟨xGrid g, hgrid g⟩

private lemma gridDual_apply {J : Finset X} (xGrid : G → X)
    (hgrid : ∀ g, xGrid g ∈ J) (a : G → ℝ) (u : J → ℝ) :
    gridDual xGrid hgrid a u = ∑ g : G, a g * u ⟨xGrid g, hgrid g⟩ := by
  simp [gridDual]

section Process

variable [MeasurableSpace Ω]

/-- Exponentially tilted measure on `Ω` induced by `regionLiftPref xGrid a lam`. -/
noncomputable def regionalLiftMeasure (F : X → Ω → ℝ) (P : Measure Ω) (xGrid : G → X) (a : G → ℝ)
    (lam : ℝ) : Measure Ω :=
  P.tilted (fun ω ↦ lam * ∑ g : G, a g * F (xGrid g) ω)
/-- Unfolding equation for `regionalLiftMeasure`. -/
theorem regionalLiftMeasure_def (F : X → Ω → ℝ) (P : Measure Ω) (xGrid : G → X) (a : G → ℝ)
    (lam : ℝ) :
    regionalLiftMeasure F P xGrid a lam =
      P.tilted (fun ω ↦ lam * ∑ g : G, a g * F (xGrid g) ω) := by rfl
/-- Bayesian posterior reweighting `prefPosterior` of `P` by `regionLiftPref` equals
`regionalLiftMeasure`. -/
theorem prefPosterior_regionLiftPref (F : X → Ω → ℝ) (P : Measure Ω) (xGrid : G → X) (a : G → ℝ)
    (lam : ℝ) :
    prefPosterior P (fun ω ↦ regionLiftPref xGrid a lam (fun x ↦ F x ω)) =
      regionalLiftMeasure F P xGrid a lam := by rfl
/-- At zero guidance strength `lam = 0`, `regionalLiftMeasure` equals `P`. -/
@[simp, grind =]
theorem regionalLiftMeasure_zero (F : X → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (xGrid : G → X) (a : G → ℝ) : regionalLiftMeasure F P xGrid a 0 = P := by
  simp [regionalLiftMeasure_def]

private lemma map_tilted_comp {α : Type*} [MeasurableSpace α] {P : Measure Ω} {R : Ω → α}
    (hR : AEMeasurable R P) {g : α → ℝ} (hg : Measurable g) :
    (P.tilted (g ∘ R)).map R = (P.map R).tilted g := by
  have hR_tilt : AEMeasurable R (P.tilted (g ∘ R)) :=
    hR.mono_ac (tilted_absolutelyContinuous P (g ∘ R))
  have hZ : ∫ u, Real.exp (g u) ∂(P.map R) = ∫ ω, Real.exp (g (R ω)) ∂P :=
    integral_map hR (Real.continuous_exp.measurable.comp hg).aestronglyMeasurable
  ext s hs
  have hind : Measurable (s.indicator (1 : α → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map' hind.aemeasurable hR_tilt, lintegral_tilted, lintegral_tilted, hZ]
  have hprod : Measurable fun u : α ↦
      ENNReal.ofReal (Real.exp (g u) / ∫ ω, Real.exp (g (R ω)) ∂P) *
        s.indicator (1 : α → ℝ≥0∞) u :=
    (((Real.continuous_exp.measurable.comp hg).div_const _).ennreal_ofReal).mul hind
  exact (lintegral_map' hprod.aemeasurable hR).symm

private lemma map_restrict_regionalLiftMeasure {F : X → Ω → ℝ} {P : Measure Ω}
    (hF : IsGaussianProcess F P) (xGrid : G → X) (a : G → ℝ) (lam : ℝ) (J : Finset X)
    (hgrid : ∀ g, xGrid g ∈ J) :
    AEMeasurable (fun ω ↦ J.restrict (F · ω)) P ∧
      AEMeasurable (fun ω ↦ J.restrict (F · ω)) (regionalLiftMeasure F P xGrid a lam) ∧
      IsGaussian (P.map fun ω ↦ J.restrict (F · ω)) ∧
      (regionalLiftMeasure F P xGrid a lam).map (fun ω ↦ J.restrict (F · ω)) =
        expLinearLift (P.map fun ω ↦ J.restrict (F · ω)) (gridDual xGrid hgrid a) lam := by
  let R_J : Ω → (J → ℝ) := fun ω ↦ J.restrict (F · ω)
  have hR_gauss : HasGaussianLaw R_J P := hF.hasGaussianLaw J
  have hQ_eq : regionalLiftMeasure F P xGrid a lam =
      P.tilted ((fun u : J → ℝ ↦ lam * gridDual xGrid hgrid a u) ∘ R_J) := by
    rw [regionalLiftMeasure_def]; congr 1; ext ω; simp [R_J, gridDual_apply, Finset.restrict_def]
  refine ⟨hR_gauss.aemeasurable,
    hR_gauss.aemeasurable.mono_ac (tilted_absolutelyContinuous P _), hR_gauss.isGaussian_map, ?_⟩
  rw [hQ_eq, map_tilted_comp hR_gauss.aemeasurable (by fun_prop), expLinearLift_def]

/-- **Exponential regional lift equals GP mean shift**: under `regionalLiftMeasure F P xGrid a lam`,
`F` remains a Gaussian process with unchanged covariance kernel `k` and shifted mean
`shiftedGPMean μ k xGrid a lam`. -/
theorem isMeanCovGaussianProcess_regionalLiftMeasure {F : X → Ω → ℝ} {μ : X → ℝ} {k : X → X → ℝ}
    {P : Measure Ω} (hGP : IsMeanCovGaussianProcess F μ k P) (xGrid : G → X) (a : G → ℝ)
    (lam : ℝ) :
    IsMeanCovGaussianProcess F (shiftedGPMean μ k xGrid a lam) k
      (regionalLiftMeasure F P xGrid a lam) := by
  classical
  have _ : IsProbabilityMeasure P := hGP.isGaussianProcess.isProbabilityMeasure
  let Q := regionalLiftMeasure F P xGrid a lam
  have hmem_grid (I₀ : Finset X) (g : G) : xGrid g ∈ I₀ ∪ Finset.univ.image xGrid :=
    Finset.mem_union_right I₀ (Finset.mem_image_of_mem xGrid (Finset.mem_univ g))
  refine ⟨⟨fun I₀ ↦ ?_⟩, fun x ↦ ?_, fun x y ↦ ?_⟩
  · set J : Finset X := I₀ ∪ Finset.univ.image xGrid
    obtain ⟨_, hR_Q, hG_PJ, hmap_Q⟩ :=
      map_restrict_regionalLiftMeasure hGP.isGaussianProcess xGrid a lam J (hmem_grid I₀)
    have : IsGaussian (P.map fun ω ↦ J.restrict (F · ω)) := hG_PJ
    have : IsGaussian (Q.map fun ω ↦ J.restrict (F · ω)) := by rw [hmap_Q]; infer_instance
    let resCLM : (J → ℝ) →L[ℝ] (I₀ → ℝ) :=
      ContinuousLinearMap.pi fun i : I₀ ↦
        ContinuousLinearMap.proj (R := ℝ) ⟨i.1, Finset.mem_union_left _ i.2⟩
    change HasGaussianLaw (resCLM ∘ fun ω ↦ J.restrict (F · ω)) Q
    exact (IsGaussian.hasGaussianLaw hR_Q).map_of_measurable resCLM (by fun_prop)
  · set J : Finset X := {x} ∪ Finset.univ.image xGrid
    obtain ⟨hR_P, hR_Q, hG_PJ, hmap_Q⟩ :=
      map_restrict_regionalLiftMeasure hGP.isGaussianProcess xGrid a lam J (hmem_grid {x})
    have : IsGaussian (P.map fun ω ↦ J.restrict (F · ω)) := hG_PJ
    let ev_x : StrongDual ℝ (J → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) ⟨x, Finset.mem_union_left _ (Finset.mem_singleton_self x)⟩
    have hℓR : gridDual xGrid (hmem_grid {x}) a ∘ (fun ω ↦ J.restrict (F · ω)) =
        fun ω ↦ ∑ g : G, a g * F (xGrid g) ω := by
      ext ω; change gridDual xGrid (hmem_grid {x}) a (J.restrict (F · ω)) = _
      rw [gridDual_apply]; rfl
    calc ∫ ω, F x ω ∂Q
        = ∫ u, ev_x u ∂(Q.map fun ω ↦ J.restrict (F · ω)) :=
            (integral_map hR_Q (by fun_prop : AEStronglyMeasurable ev_x _)).symm
      _ = (∫ u, ev_x u ∂(P.map fun ω ↦ J.restrict (F · ω))) +
            lam * cov[gridDual xGrid (hmem_grid {x}) a, ev_x;
              P.map fun ω ↦ J.restrict (F · ω)] := by
            rw [hmap_Q, integral_dual_expLinearLift, apply_covarianceOp,
              covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
      _ = (∫ ω, F x ω ∂P) + lam * cov[F x, fun ω ↦ ∑ g : G, a g * F (xGrid g) ω; P] := by
            rw [integral_map hR_P (by fun_prop), covariance_comm,
              covariance_map (X := ev_x) (Y := gridDual xGrid (hmem_grid {x}) a)
                (by fun_prop) (by fun_prop) hR_P, hℓR]; rfl
      _ = shiftedGPMean μ k xGrid a lam x := by
            rw [hGP.integral_eq x, shiftedGPMean_apply,
              covariance_fun_sum_right
                (fun g ↦ (hGP.isGaussianProcess.hasGaussianLaw_eval (xGrid g)).memLp_two.const_mul
                  (a g))
                (hGP.isGaussianProcess.hasGaussianLaw_eval x).memLp_two]
            congr 2; refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [covariance_const_mul_right, hGP.covariance_eq x (xGrid g)]
  · set J : Finset X := {x, y} ∪ Finset.univ.image xGrid
    obtain ⟨hR_P, hR_Q, hG_PJ, hmap_Q⟩ :=
      map_restrict_regionalLiftMeasure hGP.isGaussianProcess xGrid a lam J (hmem_grid {x, y})
    have : IsGaussian (P.map fun ω ↦ J.restrict (F · ω)) := hG_PJ
    have : IsGaussian (Q.map fun ω ↦ J.restrict (F · ω)) := by rw [hmap_Q]; infer_instance
    have _ : IsProbabilityMeasure Q := Q.isProbabilityMeasure_of_map hR_Q
    let ev_x : StrongDual ℝ (J → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) ⟨x, Finset.mem_union_left _ (by simp)⟩
    let ev_y : StrongDual ℝ (J → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) ⟨y, Finset.mem_union_left _ (by simp)⟩
    calc cov[F x, F y; Q]
        = cov[ev_x, ev_y; Q.map fun ω ↦ J.restrict (F · ω)] :=
            (covariance_map (X := ev_x) (Y := ev_y) (by fun_prop) (by fun_prop) hR_Q).symm
      _ = cov[ev_x, ev_y; P.map fun ω ↦ J.restrict (F · ω)] := by
            rw [hmap_Q, ← covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
              covarianceBilinDual_expLinearLift,
              covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
      _ = k x y := by
            rw [covariance_map (X := ev_x) (Y := ev_y) (by fun_prop) (by fun_prop) hR_P]
            exact hGP.covariance_eq x y

private lemma aemeasurable_finset_sum_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [aemeasurable_const]
  | cons i s hi ih =>
    have heq : (fun ω ↦ ∑ j ∈ Finset.cons i s hi, f j ω) =
        fun ω ↦ f i ω + ∑ j ∈ s, f j ω := funext fun ω ↦ Finset.sum_cons hi
    rw [heq]; exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

section MeanCovGP

variable {F : X → Ω → ℝ} {μ : X → ℝ} {k : X → X → ℝ} {P : Measure Ω}

/-- **Finite query marginal law under regional lifting**: `(F (xQuery j))_{j : J}` under
`regionalLiftMeasure F P xGrid a lam` has law
$\mathcal N(\mu_X + \lambda \Sigma_{X\mathcal G} a, \Sigma_{XX})$. -/
theorem hasLaw_toLp_regionalLiftMeasure {J : Type*} [Fintype J] [DecidableEq J]
    (hGP : IsMeanCovGaussianProcess F μ k P) (xQuery : J → X) (xGrid : G → X) (a : G → ℝ)
    (lam : ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun j ↦ F (xQuery j) ω)
      (multivariateGaussian
        (WithLp.toLp 2 fun j ↦ μ (xQuery j) + (lam • (crossCovMatrix k xQuery xGrid *ᵥ a)) j)
        (RKHS.gramMatrix k xQuery))
      (regionalLiftMeasure F P xGrid a lam) := by
  have hlaw := (isMeanCovGaussianProcess_regionalLiftMeasure hGP xGrid a lam).hasLaw_toLp xQuery
  have hmean : (WithLp.toLp 2 fun j ↦ shiftedGPMean μ k xGrid a lam (xQuery j)) =
      WithLp.toLp 2 fun j ↦ μ (xQuery j) + (lam • (crossCovMatrix k xQuery xGrid *ᵥ a)) j := by
    ext j; simp only [shiftedGPMean_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      crossCovMatrix_apply]
    congr 2; exact Finset.sum_congr rfl fun g _ ↦ mul_comm (a g) _
  rwa [hmean, ← RKHS.gramMatrix_def] at hlaw

/-- Posterior variance of the regional linear functional $a^\top F_{\mathcal G}$ equals
$a^\top \Sigma_{\mathcal G\mathcal G} a$. -/
theorem variance_regionalFunctional (hGP : IsMeanCovGaussianProcess F μ k P) (xGrid : G → X)
    (a : G → ℝ) :
    Var[fun ω ↦ ∑ g : G, a g * F (xGrid g) ω; P] = a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a) := by
  have _ : IsProbabilityMeasure P := hGP.isGaussianProcess.isProbabilityMeasure
  have hmem (g : G) : MemLp (fun ω ↦ a g * F (xGrid g) ω) 2 P :=
    (hGP.isGaussianProcess.hasGaussianLaw_eval (xGrid g)).memLp_two.const_mul (a g)
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ g : G, a g * F (xGrid g) ω) P :=
    aemeasurable_finset_sum_real Finset.univ fun g _ ↦ (hmem g).aemeasurable
  rw [← covariance_self hsum_meas, covariance_fun_sum_fun_sum hmem hmem]
  simp only [dotProduct, Matrix.mulVec, RKHS.gramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g' _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, hGP.covariance_eq]; ring

/-- **Expected regional lift formula**: lifting `F` by `lam` shifts the expectation of
$a^\top F_{\mathcal G}$ by $\lambda\, a^\top \Sigma_{\mathcal G\mathcal G} a$. -/
theorem expectedRegionalLift_regionalLiftMeasure (hGP : IsMeanCovGaussianProcess F μ k P)
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) :
    ∫ ω, (∑ g : G, a g * F (xGrid g) ω) ∂(regionalLiftMeasure F P xGrid a lam) -
        ∫ ω, (∑ g : G, a g * F (xGrid g) ω) ∂P =
      lam * (a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a)) := by
  have hGP_lift := isMeanCovGaussianProcess_regionalLiftMeasure hGP xGrid a lam
  have hint_P (g : G) : Integrable (fun ω ↦ a g * F (xGrid g) ω) P :=
    (hGP.isGaussianProcess.hasGaussianLaw_eval (xGrid g)).integrable.const_mul (a g)
  have hint_Q (g : G) :
      Integrable (fun ω ↦ a g * F (xGrid g) ω) (regionalLiftMeasure F P xGrid a lam) :=
    (hGP_lift.isGaussianProcess.hasGaussianLaw_eval (xGrid g)).integrable.const_mul (a g)
  rw [integral_finsetSum Finset.univ (fun g _ ↦ hint_Q g),
    integral_finsetSum Finset.univ (fun g _ ↦ hint_P g), ← Finset.sum_sub_distrib]
  simp only [integral_const_mul, hGP_lift.integral_eq, hGP.integral_eq, shiftedGPMean_apply,
    mul_add, add_sub_cancel_left, dotProduct, Matrix.mulVec, RKHS.gramMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Variance form of `expectedRegionalLift_regionalLiftMeasure`. -/
theorem expectedRegionalLift_eq_mul_variance (hGP : IsMeanCovGaussianProcess F μ k P)
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) :
    ∫ ω, (∑ g : G, a g * F (xGrid g) ω) ∂(regionalLiftMeasure F P xGrid a lam) -
        ∫ ω, (∑ g : G, a g * F (xGrid g) ω) ∂P =
      lam * Var[fun ω ↦ ∑ g : G, a g * F (xGrid g) ω; P] := by
  rw [expectedRegionalLift_regionalLiftMeasure hGP, variance_regionalFunctional hGP]

/-- **Confidence-calibrated shift (quadratic-form scale)**: when
$0 < a^\top \Sigma_{\mathcal G\mathcal G} a$, `calibratedGuidanceStrength k xGrid a c` produces an
expected regional lift of $c\sqrt{a^\top \Sigma_{\mathcal G\mathcal G} a}$. -/
theorem expectedRegionalLift_calibratedGuidanceStrength (hGP : IsMeanCovGaussianProcess F μ k P)
    (xGrid : G → X) (a : G → ℝ) (c : ℝ) (hpos : 0 < a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a)) :
    ∫ ω, (∑ g : G, a g * F (xGrid g) ω)
          ∂(regionalLiftMeasure F P xGrid a (calibratedGuidanceStrength k xGrid a c)) -
        ∫ ω, (∑ g : G, a g * F (xGrid g) ω) ∂P =
      c * Real.sqrt (a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a)) := by
  rw [expectedRegionalLift_regionalLiftMeasure hGP, calibratedGuidanceStrength_apply,
    div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hpos).ne', mul_assoc,
    Real.mul_self_sqrt hpos.le]

/-- **Confidence-calibrated shift (standard-deviation scale)**: when
$0 < a^\top \Sigma_{\mathcal G\mathcal G} a$, `calibratedGuidanceStrength k xGrid a c` shifts the
expected regional functional by $c \sqrt{\mathrm{Var}_{\mathbb P}[a^\top F_{\mathcal G}]}$. -/
theorem expectedRegionalLift_calibratedGuidanceStrength_eq_mul_sqrt_variance
    (hGP : IsMeanCovGaussianProcess F μ k P) (xGrid : G → X) (a : G → ℝ) (c : ℝ)
    (hpos : 0 < a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a)) :
    ∫ ω, (∑ g : G, a g * F (xGrid g) ω)
          ∂(regionalLiftMeasure F P xGrid a (calibratedGuidanceStrength k xGrid a c)) -
        ∫ ω, (∑ g : G, a g * F (xGrid g) ω) ∂P =
      c * Real.sqrt (Var[fun ω ↦ ∑ g : G, a g * F (xGrid g) ω; P]) := by
  rw [expectedRegionalLift_calibratedGuidanceStrength hGP xGrid a c hpos,
    variance_regionalFunctional hGP]

end MeanCovGP
end Process

/-- Canonical path-space `gaussianProcessLaw` tilting identity: exponentially tilting
`gaussianProcessLaw μ k hk` by `lam * regionalFunctional xGrid a f` yields
`gaussianProcessLaw (shiftedGPMean μ k xGrid a lam) k hk`. -/
theorem tilted_gaussianProcessLaw (μ : X → ℝ) {k : X → X → ℝ} (hk : IsCovarianceKernel k)
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) :
    (gaussianProcessLaw μ k hk).tilted (fun f ↦ lam * regionalFunctional xGrid a f) =
      gaussianProcessLaw (shiftedGPMean μ k xGrid a lam) k hk := by
  have hQ := isMeanCovGaussianProcess_regionalLiftMeasure
    (isMeanCovGaussianProcess_gaussianProcessLaw μ hk) xGrid a lam
  obtain ⟨hk', hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun x ↦ measurable_pi_apply x) hQ.isGaussianProcess hQ.integral_eq hQ.covariance_eq
  rw [show (fun (f : X → ℝ) x ↦ f x) = id from rfl, Measure.map_id] at hmap
  exact hmap.trans (congrArg _ (Subsingleton.elim hk' hk))
end FiniteGrid
end RegionLiftedGP
end Papers.arxiv_2605_17976
