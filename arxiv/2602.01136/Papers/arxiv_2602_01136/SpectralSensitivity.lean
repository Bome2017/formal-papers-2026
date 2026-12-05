module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "A Unified Matrix-Spectral
   Framework for Stability and Interpretability in Deep Learning", arXiv:2602.01136 (v1),
   https://arxiv.org/abs/2602.01136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.SpectralEntropy
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2602_01136.FeedforwardJacobian
public import Papers.arxiv_2602_01136.StabilityProfile

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Spectral Sensitivity, NTK Dynamics, and SERR

This module formalizes the spectral sensitivity bounds, Neural Tangent Kernel (NTK) label
perturbation identities, and Spectral Entropy of the Random Regime (`SERR`) for feedforward neural
networks, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_01136.IsIsotropicSecondMoment`, `isotropicAxisMeasure`
* `Papers.arxiv_2602_01136.integral_mulVec_sq_norm_eq`, `integral_mulVec_sq_norm_le_entropy`,
  `integral_mlpEuclidean_sub_sq_le_entropy`
* `Papers.arxiv_2602_01136.ntk_gradient_flow_exists`, `ntk_spectral_sensitivity`
* `Papers.arxiv_2602_01136.psd_nuclearSpectralWeights_majorizedBy_of_eigenvalues₀`,
  `worst_case_ntk_amplification_eq`, `convexOn_one_sub_exp_neg_sq`,
  `ntk_trace_amplification_le_of_majorizedBy`
* `Papers.arxiv_2602_01136.measurable_nuclearSpectralEntropy`, `serr`, `serrProduct`
* `Papers.arxiv_2602_01136.fderiv_tanhWitness_lipschitz`,
  `Papers.arxiv_2602_01136.l2_opNorm_inputJacobian_tanhWitness_le`

## Source correspondence

Corresponds to Section 5 (`\label{sec:main}`, `\eqref{eq:serr}`) and Appendix Section A.2–A.4
of `preprint.tex` (`arXiv:2602.01136v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace BigOperators

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### 1. Isotropic perturbations and Jacobian spectral entropy -/

/-- Isotropic second-moment condition on a perturbation measure `ρ` on `EuclideanSpace ℝ (Fin d)`
with expected squared norm `ε ^ 2` (for `d > 0`). -/
def IsIsotropicSecondMoment {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : Prop :=
  ∀ i j : Fin d, Integrable (fun δ ↦ δ i * δ j) ρ ∧
    ∫ δ, δ i * δ j ∂ρ = if i = j then ε ^ 2 / (d : ℝ) else 0

/-- Definitional characterization of `IsIsotropicSecondMoment`. -/
theorem isIsotropicSecondMoment_def {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsIsotropicSecondMoment ρ ε ↔ ∀ i j : Fin d, Integrable (fun δ ↦ δ i * δ j) ρ ∧
      ∫ δ, δ i * δ j ∂ρ = if i = j then ε ^ 2 / (d : ℝ) else 0 := Iff.rfl

/-- `simp`/`grind` equivalence for `IsIsotropicSecondMoment`. -/
@[simp, grind =]
theorem isIsotropicSecondMoment_iff {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsIsotropicSecondMoment ρ ε ↔ ∀ i j : Fin d, Integrable (fun δ ↦ δ i * δ j) ρ ∧
      ∫ δ, δ i * δ j ∂ρ = if i = j then ε ^ 2 / (d : ℝ) else 0 := Iff.rfl

/-- Integrability of coordinate products under `IsIsotropicSecondMoment`. -/
theorem IsIsotropicSecondMoment.integrable_mul {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε) (i j : Fin d) :
    Integrable (fun δ ↦ δ i * δ j) ρ := (hρ i j).1

/-- Exact expectation of coordinate products under `IsIsotropicSecondMoment`. -/
theorem IsIsotropicSecondMoment.integral_mul {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε) (i j : Fin d) :
    ∫ δ, δ i * δ j ∂ρ = if i = j then ε ^ 2 / (d : ℝ) else 0 := (hρ i j).2

private lemma norm_sq_eq_sum_mul {d : ℕ} (δ : EuclideanSpace ℝ (Fin d)) :
    ‖δ‖ ^ 2 = ∑ i : Fin d, δ i * δ i := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial]

/-- Under `IsIsotropicSecondMoment`, `‖δ‖ ^ 2` is integrable. -/
theorem IsIsotropicSecondMoment.integrable_norm_sq {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε) :
    Integrable (fun δ ↦ ‖δ‖ ^ 2) ρ := by
  simp_rw [norm_sq_eq_sum_mul]
  exact integrable_finsetSum Finset.univ fun i _ ↦ hρ.integrable_mul i i

/-- For `0 < d`, an isotropic second-moment measure satisfies `∫ δ, ‖δ‖ ^ 2 ∂ρ = ε ^ 2`. -/
theorem IsIsotropicSecondMoment.integral_norm_sq {d : ℕ} (hd : 0 < d)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε) :
    ∫ δ, ‖δ‖ ^ 2 ∂ρ = ε ^ 2 := by
  simp_rw [norm_sq_eq_sum_mul]; rw [integral_finsetSum Finset.univ fun i _ ↦ hρ.integrable_mul i i]
  simp only [hρ.integral_mul, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; field_simp

/-- Concrete symmetric signed-axis probability measure on `EuclideanSpace ℝ (Fin d)` supported on
`{± ε • e_i}` for `0 < d` (and `Measure.dirac 0` when `d = 0`). -/
noncomputable def isotropicAxisMeasure (d : ℕ) (ε : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  if 0 < d then (((2 * d : ℕ) : ℝ≥0∞)⁻¹) • ∑ i : Fin d,
    (Measure.dirac (ε • EuclideanSpace.single i (1 : ℝ)) +
      Measure.dirac (-(ε • EuclideanSpace.single i (1 : ℝ))))
  else Measure.dirac 0

/-- Definitional equation for `isotropicAxisMeasure`. -/
theorem isotropicAxisMeasure_def (d : ℕ) (ε : ℝ) :
    isotropicAxisMeasure d ε = if 0 < d then (((2 * d : ℕ) : ℝ≥0∞)⁻¹) • ∑ i : Fin d,
      (Measure.dirac (ε • EuclideanSpace.single i (1 : ℝ)) +
        Measure.dirac (-(ε • EuclideanSpace.single i (1 : ℝ))))
    else Measure.dirac 0 := rfl

/-- `isotropicAxisMeasure d ε` is a probability measure for every `d` and `ε`. -/
theorem isProbabilityMeasure_isotropicAxisMeasure (d : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (isotropicAxisMeasure d ε) := by
  rw [isProbabilityMeasure_iff, isotropicAxisMeasure_def]; split_ifs with hd
  · have hsum : (∑ i : Fin d, (Measure.dirac (ε • EuclideanSpace.single i (1 : ℝ)) +
        Measure.dirac (-(ε • EuclideanSpace.single i (1 : ℝ))))) Set.univ =
        ((2 * d : ℕ) : ℝ≥0∞) := by
      rw [← Measure.sum_coe_finset, Measure.sum_apply _ MeasurableSet.univ]
      simp [tsum_fintype, two_mul]
    rw [smul_apply, hsum, smul_eq_mul, ENNReal.inv_mul_cancel
      (by exact_mod_cast (by omega : 2 * d ≠ 0)) (ENNReal.natCast_ne_top _)]
  · simp

private lemma integrable_dirac_pm_axis {d : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable f (∑ i : Fin d, (Measure.dirac (ε • EuclideanSpace.single i (1 : ℝ)) +
      Measure.dirac (-(ε • EuclideanSpace.single i (1 : ℝ))))) :=
  integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

private lemma integral_isotropicAxisMeasure {d : ℕ} (hd : 0 < d) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ δ, f δ ∂(isotropicAxisMeasure d ε) = ((2 * d : ℕ) : ℝ)⁻¹ * ∑ i : Fin d,
      (f (ε • EuclideanSpace.single i (1 : ℝ)) + f (-(ε • EuclideanSpace.single i (1 : ℝ)))) := by
  simp only [isotropicAxisMeasure_def, hd, ↓reduceIte]
  rw [integral_smul_measure, integral_finsetSum_measure fun i _ ↦
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

/-- `isotropicAxisMeasure d ε` satisfies `IsIsotropicSecondMoment (isotropicAxisMeasure d ε) ε`. -/
theorem isIsotropicSecondMoment_isotropicAxisMeasure (d : ℕ) (ε : ℝ) :
    IsIsotropicSecondMoment (isotropicAxisMeasure d ε) ε := by
  intro i j; by_cases hd : 0 < d
  · constructor
    · simp only [isotropicAxisMeasure_def, hd, ↓reduceIte]
      exact (integrable_dirac_pm_axis ε _).smul_measure
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : 2 * d ≠ 0)))
    · rw [integral_isotropicAxisMeasure hd ε]
      have hterm (k : Fin d) :
          (ε • EuclideanSpace.single k (1 : ℝ)) i * (ε • EuclideanSpace.single k (1 : ℝ)) j +
            (-(ε • EuclideanSpace.single k (1 : ℝ))) i *
              (-(ε • EuclideanSpace.single k (1 : ℝ))) j =
            if k = i then (if i = j then 2 * ε ^ 2 else 0) else 0 := by
        simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, PiLp.single_apply]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki hkj; simp; ring
        · subst hki; simp [hkj, Ne.symm hkj]
        · subst hkj; simp [hki, Ne.symm hki]
        · simp [hki, Ne.symm hki]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; push_cast; field_simp
      · simp [hij]
  · have hzero : d = 0 := Nat.eq_zero_of_not_pos hd; subst hzero; exact Fin.elim0 i

/-- `‖δ‖ ^ 4` is integrable under `isotropicAxisMeasure d ε`. -/
theorem integrable_norm_pow_four_isotropicAxisMeasure (d : ℕ) (ε : ℝ) :
    Integrable (fun δ ↦ ‖δ‖ ^ 4) (isotropicAxisMeasure d ε) := by
  by_cases hd : 0 < d
  · simp only [isotropicAxisMeasure_def, hd, ↓reduceIte]
    exact (integrable_dirac_pm_axis ε _).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : 2 * d ≠ 0)))
  · simp only [isotropicAxisMeasure_def, hd, ↓reduceIte]; exact integrable_dirac (by simp)

/-- For `0 < d`, `isotropicAxisMeasure d ε` has fourth moment `∫ δ, ‖δ‖ ^ 4 ∂ρ = ε ^ 4`. -/
theorem integral_norm_pow_four_isotropicAxisMeasure {d : ℕ} (hd : 0 < d) (ε : ℝ) :
    ∫ δ, ‖δ‖ ^ 4 ∂(isotropicAxisMeasure d ε) = ε ^ 4 := by
  rw [integral_isotropicAxisMeasure hd ε]
  have hnorm (i : Fin d) : ‖ε • EuclideanSpace.single i (1 : ℝ)‖ ^ 4 = ε ^ 4 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  simp_rw [show ∀ i : Fin d, ‖-(ε • EuclideanSpace.single i (1 : ℝ))‖ ^ 4 = ε ^ 4 from fun i ↦ by
    rw [norm_neg, hnorm], hnorm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; push_cast; field_simp; ring

private lemma norm_toEuclideanLin_sq_eq_sum {C d : ℕ} (M : Matrix (Fin C) (Fin d) ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) : ‖M.toEuclideanLin δ‖ ^ 2 =
      ∑ c : Fin C, ∑ i : Fin d, ∑ j : Fin d, (M c i * M c j) * (δ i * δ j) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [RCLike.inner_apply, conj_trivial]
  change (M.toEuclideanLin δ c) * (M.toEuclideanLin δ c) = _
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Under `IsIsotropicSecondMoment ρ ε`, `δ ↦ ‖M.toEuclideanLin δ‖ ^ 2` is `ρ`-integrable. -/
theorem integrable_mulVec_sq_norm {C d : ℕ} (M : Matrix (Fin C) (Fin d) ℝ)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε) :
    Integrable (fun δ ↦ ‖M.toEuclideanLin δ‖ ^ 2) ρ := by
  simp_rw [norm_toEuclideanLin_sq_eq_sum]
  exact integrable_finsetSum Finset.univ fun c _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hρ.integrable_mul i j).const_mul _

/-- Exact expected squared norm under an isotropic second-moment perturbation:
`∫ δ, ‖M.toEuclideanLin δ‖ ^ 2 ∂ρ = (ε ^ 2 / d) * ‖M‖_F ^ 2`. -/
theorem integral_mulVec_sq_norm_eq {C d : ℕ} (M : Matrix (Fin C) (Fin d) ℝ)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε) :
    ∫ δ, ‖M.toEuclideanLin δ‖ ^ 2 ∂ρ =
      (ε ^ 2 / (d : ℝ)) * (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) := by
  simp_rw [norm_toEuclideanLin_sq_eq_sum]
  rw [integral_finsetSum Finset.univ fun c _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hρ.integrable_mul i j).const_mul _]
  have hsum : (∑ c : Fin C, ∫ δ, ∑ i : Fin d, ∑ j : Fin d, (M c i * M c j) * (δ i * δ j) ∂ρ) =
      ∑ c : Fin C, ∑ i : Fin d, (M c i * M c i) * (ε ^ 2 / (d : ℝ)) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hρ.integrable_mul i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hρ.integrable_mul i j).const_mul _]
    simp only [integral_const_mul, hρ.integral_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfro : (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) =
      ∑ c : Fin C, ∑ i : Fin d, M c i ^ 2 := by
    rw [← Matrix.sum_sq_singularValuesFin_eq_frobenius_norm_sq,
      Matrix.sum_sq_singularValuesFin_eq_sum_norm_sq]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]
  rw [hsum, hfro, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

open scoped Matrix.Norms.L2Operator in
/-- Spectral entropy bound on expected linear sensitivity:
`∫ δ, ‖M.toEuclideanLin δ‖ ^ 2 ∂ρ ≤ (ε ^ 2 / d) * ‖M‖ ^ 2 * Real.exp M.nuclearSpectralEntropy`. -/
theorem integral_mulVec_sq_norm_le_entropy {C d : ℕ} (M : Matrix (Fin C) (Fin d) ℝ)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε) :
    ∫ δ, ‖M.toEuclideanLin δ‖ ^ 2 ∂ρ ≤
      (ε ^ 2 / (d : ℝ)) * ‖M‖ ^ 2 * Real.exp M.nuclearSpectralEntropy := by
  rw [integral_mulVec_sq_norm_eq M hρ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Matrix.frobenius_norm_sq_le_l2_opNorm_sq_mul_exp_nuclearSpectralEntropy M) (by positivity)

open scoped Matrix.Norms.L2Operator in
/-- Pointwise linear spectral entropy sensitivity bound for `inputJacobian A θ x`. -/
theorem integral_inputJacobian_sq_norm_le_entropy {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0)))
    {ρ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε) :
    ∫ δ, ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 ∂ρ ≤
      (ε ^ 2 / (A.width 0 : ℝ)) * ‖inputJacobian A θ x‖ ^ 2 *
        Real.exp (inputJacobian A θ x).nuclearSpectralEntropy :=
  integral_mulVec_sq_norm_le_entropy (inputJacobian A θ x) hρ

/-- Integral-remainder quadratic Taylor estimate for any `C^{1,1}` map `f : E → F` whose Fréchet
derivative is `L_J`-Lipschitz. -/
theorem norm_sub_fderiv_le_half_mul_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    (hf : Differentiable ℝ f) {L_J : ℝ}
    (hLip : ∀ y z, ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ L_J * ‖y - z‖) (x δ : E) :
    ‖f (x + δ) - f x - fderiv ℝ f x δ‖ ≤ (L_J / 2) * ‖δ‖ ^ 2 := by
  by_cases hδ : δ = 0; · simp [hδ]
  have hL0 : 0 ≤ L_J := by
    have h1 := hLip (x + δ) x; rw [add_sub_cancel_left] at h1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (norm_pos_iff.mpr hδ)
  let g : ℝ → F := fun t ↦ f (x + t • δ) - t • fderiv ℝ f x δ
  let g' : ℝ → F := fun t ↦ (fderiv ℝ f (x + t • δ) - fderiv ℝ f x) δ
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • δ) δ t := by
      simpa using ((hasDerivAt_id t).smul_const δ).const_add x
    have hfline := (hf (x + t • δ)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ f x δ) (fderiv ℝ f x δ) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x δ)
    exact (hfline.sub hlin).congr_deriv rfl
  have hf'_cont : Continuous (fderiv ℝ f) :=
    Metric.continuous_iff.mpr fun y ε hε ↦ ⟨ε / (L_J + 1), by positivity, fun z hz ↦ by
      rw [dist_eq_norm] at hz ⊢
      calc ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ L_J * ‖z - y‖ := hLip z y
        _ ≤ L_J * (ε / (L_J + 1)) := mul_le_mul_of_nonneg_left hz.le hL0
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith⟩
  have hg'_cont : Continuous g' := ((ContinuousLinearMap.apply ℝ F δ).continuous.comp
    ((hf'_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t)
    (hg'_cont.intervalIntegrable (μ := volume) 0 1)
  rw [show f (x + δ) - f x - fderiv ℝ f x δ = g 1 - g 0 by
    simp only [g, one_smul, zero_smul, add_zero, sub_zero]; abel, ← hFTC]
  refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one).trans ?_
  have hmaj : ∫ t in (0 : ℝ)..1, ‖g' t‖ ≤ ∫ t in (0 : ℝ)..1, (L_J * ‖δ‖ ^ 2) * t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hg'_cont.norm.intervalIntegrable (μ := volume) 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 1) fun t ht ↦ ?_
    calc ‖g' t‖ ≤ ‖fderiv ℝ f (x + t • δ) - fderiv ℝ f x‖ * ‖δ‖ := ContinuousLinearMap.le_opNorm _ δ
      _ ≤ (L_J * ‖(x + t • δ) - x‖) * ‖δ‖ :=
          mul_le_mul_of_nonneg_right (hLip (x + t • δ) x) (norm_nonneg δ)
      _ = (L_J * (t * ‖δ‖)) * ‖δ‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ = (L_J * ‖δ‖ ^ 2) * t := by ring
  refine hmaj.trans_eq ?_; rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma norm_add_sq_le_two_mul_add_two_mul {F : Type*} [NormedAddCommGroup F] (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

open scoped Matrix.Norms.L2Operator in
/-- Pointwise nonlinear spectral sensitivity bound for `C^{1,1}` networks:
`∫ δ, ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x‖ ^ 2 ∂ρ` is bounded by
`2 * (ε ^ 2 / d) * ‖J_f(x)‖ ^ 2 * exp(H_nuc(J_f(x))) + (L_J ^ 2 / 2) * ∫ δ, ‖δ‖ ^ 4 ∂ρ`. -/
theorem integral_mlpEuclidean_sub_sq_le_entropy {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0)))
    {ρ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε)
    (hδ4 : Integrable (fun δ ↦ ‖δ‖ ^ 4) ρ) (hf : Differentiable ℝ (mlpEuclidean A θ)) {L_J : ℝ}
    (hLip : ∀ y z,
      ‖fderiv ℝ (mlpEuclidean A θ) y - fderiv ℝ (mlpEuclidean A θ) z‖ ≤ L_J * ‖y - z‖) :
    ∫ δ, ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x‖ ^ 2 ∂ρ ≤
      2 * (ε ^ 2 / (A.width 0 : ℝ)) * ‖inputJacobian A θ x‖ ^ 2 *
          Real.exp (inputJacobian A θ x).nuclearSpectralEntropy +
        (L_J ^ 2 / 2) * ∫ δ, ‖δ‖ ^ 4 ∂ρ := by
  have hpt : ∀ δ : EuclideanSpace ℝ (Fin (A.width 0)),
      ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x‖ ^ 2 ≤
        2 * ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 + (L_J ^ 2 / 2) * ‖δ‖ ^ 4 := fun δ ↦ by
    have hrem := norm_sub_fderiv_le_half_mul_sq hf hLip x δ
    rw [show mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x =
        (inputJacobian A θ x).toEuclideanLin δ +
          (mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x - fderiv ℝ (mlpEuclidean A θ) x δ) by
      rw [LinearMap.congr_fun (toEuclideanLin_inputJacobian A θ x) δ]
      simp only [ContinuousLinearMap.coe_coe]; abel]
    have htwo := norm_add_sq_le_two_mul_add_two_mul ((inputJacobian A θ x).toEuclideanLin δ)
      (mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x - fderiv ℝ (mlpEuclidean A θ) x δ)
    have hremsq : ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x -
        fderiv ℝ (mlpEuclidean A θ) x δ‖ ^ 2 ≤ ((L_J / 2) * ‖δ‖ ^ 2) ^ 2 := by
      by_cases hδ : δ = 0; · simp [hδ]
      have h1 := hLip (x + δ) x; rw [add_sub_cancel_left] at h1
      have hL0 : 0 ≤ L_J := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1)
        (norm_pos_iff.mpr hδ)
      exact pow_le_pow_left₀ (norm_nonneg _) hrem 2
    calc _ ≤ 2 * ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 + 2 * ((L_J / 2) * ‖δ‖ ^ 2) ^ 2 :=
          htwo.trans (by gcongr)
      _ = 2 * ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 + (L_J ^ 2 / 2) * ‖δ‖ ^ 4 := by ring
  have hrhs_int : Integrable (fun δ : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      2 * ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 + (L_J ^ 2 / 2) * ‖δ‖ ^ 4) ρ :=
    ((integrable_mulVec_sq_norm (inputJacobian A θ x) hρ).const_mul 2).add (hδ4.const_mul _)
  have hlhs_int : Integrable (fun δ : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x‖ ^ 2) ρ :=
    hrhs_int.mono' ((((hf.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).norm.pow 2).stronglyMeasurable).aestronglyMeasurable
      (ae_of_all ρ fun δ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt δ)
  have hint_le := integral_mono hlhs_int hrhs_int hpt
  rw [integral_add ((integrable_mulVec_sq_norm (inputJacobian A θ x) hρ).const_mul 2)
    (hδ4.const_mul _), integral_const_mul, integral_const_mul] at hint_le
  linarith [integral_inputJacobian_sq_norm_le_entropy A θ x hρ]

/-! ### 2. Measurability of nuclear spectral entropy and integrated sensitivity -/

/-- Continuity of `Matrix.singularValuesFin : Matrix m n ℝ → Fin (min |m| |n|) → ℝ`, proved via
Gram matrices `Aᵀ * A` and `Matrix.continuous_eigenvalues₀`. -/
theorem continuous_singularValuesFin {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (fun A : Matrix m n ℝ ↦ A.singularValuesFin) := by
  classical
  refine continuous_pi fun k ↦ ?_
  let k' : Fin (Fintype.card n) := ⟨k.val, k.isLt.trans_le (min_le_right _ _)⟩
  let g : Matrix m n ℝ → {B : Matrix n n ℝ // B.IsHermitian} := fun A ↦
    ⟨Aᵀ * A, by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A⟩
  have hsqrt : Continuous (fun A : Matrix m n ℝ ↦ Real.sqrt ((g A).2.eigenvalues₀ k')) :=
    Real.continuous_sqrt.comp ((continuous_apply k').comp
      ((Matrix.continuous_eigenvalues₀ (n := n) (𝕜 := ℝ)).comp
        ((continuous_id.matrix_transpose.matrix_mul continuous_id).subtype_mk _)))
  have heq : (fun A : Matrix m n ℝ ↦ A.singularValuesFin k) =
      fun A ↦ Real.sqrt ((g A).2.eigenvalues₀ k') := by
    ext A
    have hsymm : (Aᵀ * A).toEuclideanLin =
        LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      simpa only [Matrix.toEuclideanLin] using Matrix.toLpLin_mul_same (p := 2) Aᵀ A
    have hsq : A.singularValuesFin k ^ 2 = (g A).2.eigenvalues₀ k' := by
      rw [Matrix.singularValuesFin_apply A k,
        A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace k']
      exact (congrFun (LinearMap.IsSymmetric.eigenvalues_congr hsymm
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (g A).2)
        A.toEuclideanLin.isSymmetric_adjoint_comp_self finrank_euclideanSpace) k').symm
    rw [← hsq, Real.sqrt_sq (A.singularValuesFin_nonneg k)]
  rwa [heq]

/-- Borel measurability of `Matrix.nuclearSpectralWeights : Matrix m n ℝ → ...`. -/
theorem measurable_nuclearSpectralWeights {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (fun A : Matrix m n ℝ ↦ A.nuclearSpectralWeights) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp_rw [Matrix.nuclearSpectralWeights_apply]
  exact (((continuous_apply i).comp continuous_singularValuesFin).measurable).div
    (Finset.measurable_sum Finset.univ fun j _ ↦
      ((continuous_apply j).comp continuous_singularValuesFin).measurable)

/-- Borel measurability of `Matrix.nuclearSpectralEntropy : Matrix m n ℝ → ℝ`. -/
theorem measurable_nuclearSpectralEntropy {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (Matrix.nuclearSpectralEntropy : Matrix m n ℝ → ℝ) := by
  rw [show (Matrix.nuclearSpectralEntropy : Matrix m n ℝ → ℝ) =
      fun A ↦ ∑ i, Real.negMulLog (A.nuclearSpectralWeights i) from
    funext fun A ↦ Matrix.nuclearSpectralEntropy_def A]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Real.continuous_negMulLog.measurable.comp
    ((measurable_pi_apply i).comp measurable_nuclearSpectralWeights)

private lemma measurable_inputJacobian_eval {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) :
    Measurable (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ inputJacobian A θ x) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rw [show (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ inputJacobian A θ x i j) =
      fun x ↦ fderiv ℝ (mlpEuclidean A θ) x (EuclideanSpace.single j 1) i from
    funext fun x ↦ inputJacobian_apply A θ x i j]
  exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp
    (measurable_fderiv_apply_const ℝ (mlpEuclidean A θ) (EuclideanSpace.single j 1))

private lemma exp_nuclearSpectralEntropy_le_max {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    Real.exp M.nuclearSpectralEntropy ≤
      max 1 ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) := by
  by_cases hmin : min (Fintype.card m) (Fintype.card n) = 0
  · have hM0 : M = 0 := by
      ext a b; rcases Nat.min_eq_zero_iff.mp hmin with hm | hn
      exacts [(Fintype.card_eq_zero_iff.mp hm).elim a, (Fintype.card_eq_zero_iff.mp hn).elim b]
    rw [hM0, Matrix.nuclearSpectralEntropy_zero, Real.exp_zero]; exact le_max_left _ _
  · have hle := Real.exp_le_exp.mpr (Matrix.nuclearSpectralEntropy_le_log_min_card M)
    rw [Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmin))] at hle
    exact hle.trans (le_max_right _ _)

private lemma integrable_exp_nuclearSpectralEntropy_inputJacobian {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ Real.exp (inputJacobian A θ x).nuclearSpectralEntropy) μ :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp
      (measurable_nuclearSpectralEntropy.comp
        (measurable_inputJacobian_eval A θ))).aestronglyMeasurable
    (max 1 ((min (Fintype.card (Fin (A.width (Fin.last L))))
      (Fintype.card (Fin (A.width 0))) : ℕ) : ℝ))
    (ae_of_all μ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_nuclearSpectralEntropy_le_max _)

open scoped Matrix.Norms.L2Operator in
private lemma inputJacobian_sq_mul_le_of_bound {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) {c B_J : ℝ} (hc : 0 ≤ c)
    (hx : ‖inputJacobian A θ x‖ ≤ B_J) : c * ‖inputJacobian A θ x‖ ^ 2 ≤ c * B_J ^ 2 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hc

open scoped Matrix.Norms.L2Operator in
/-- Integrated linear spectral entropy sensitivity bound over `x ~ μ` for a finite measure `μ`
when `‖inputJacobian A θ x‖ ≤ B_J` on `μ.support`. -/
theorem integral_integral_inputJacobian_sq_norm_le_entropy_of_bound {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} [IsFiniteMeasure μ]
    {ρ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ε : ℝ} (hρ : IsIsotropicSecondMoment ρ ε)
    {B_J : ℝ} (hBJ : ∀ x ∈ μ.support, ‖inputJacobian A θ x‖ ≤ B_J) :
    ∫ x, (∫ δ, ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 ∂ρ) ∂μ ≤
      (ε ^ 2 / (A.width 0 : ℝ)) * B_J ^ 2 *
        ∫ x, Real.exp (inputJacobian A θ x).nuclearSpectralEntropy ∂μ := by
  have hint_exp := integrable_exp_nuclearSpectralEntropy_inputJacobian A θ μ
  have hlhs_meas : Measurable (fun x ↦ ∫ δ, ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 ∂ρ) := by
    rw [show (fun x ↦ ∫ δ, ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 ∂ρ) =
        fun x ↦ (ε ^ 2 / (A.width 0 : ℝ)) * ∑ c, ∑ i, (inputJacobian A θ x c i) ^ 2 from
      funext fun x ↦ by
        rw [integral_mulVec_sq_norm_eq (inputJacobian A θ x) hρ]; congr 1
        rw [← Matrix.sum_sq_singularValuesFin_eq_frobenius_norm_sq,
          Matrix.sum_sq_singularValuesFin_eq_sum_norm_sq]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun c _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_inputJacobian_eval A θ).eval_matrix).pow_const 2)
  let Mexp := max 1 ((min (Fintype.card (Fin (A.width (Fin.last L))))
    (Fintype.card (Fin (A.width 0))) : ℕ) : ℝ)
  have hint_lhs : Integrable (fun x ↦ ∫ δ, ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 ∂ρ) μ := by
    refine Integrable.of_bound hlhs_meas.aestronglyMeasurable
      ((ε ^ 2 / (A.width 0 : ℝ)) * B_J ^ 2 * Mexp) ?_
    filter_upwards [μ.support_mem_ae] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integral_inputJacobian_sq_norm_le_entropy A θ x hρ).trans (mul_le_mul
      (inputJacobian_sq_mul_le_of_bound A θ x (by positivity) (hBJ x hx))
      (exp_nuclearSpectralEntropy_le_max _) (Real.exp_pos _).le (by positivity))
  have hint_le : ∫ x, (∫ δ, ‖(inputJacobian A θ x).toEuclideanLin δ‖ ^ 2 ∂ρ) ∂μ ≤
      ∫ x, (ε ^ 2 / (A.width 0 : ℝ)) * B_J ^ 2 *
        Real.exp (inputJacobian A θ x).nuclearSpectralEntropy ∂μ := by
    refine integral_mono_ae hint_lhs (hint_exp.const_mul _) ?_
    filter_upwards [μ.support_mem_ae] with x hx
    exact (integral_inputJacobian_sq_norm_le_entropy A θ x hρ).trans (mul_le_mul_of_nonneg_right
      (inputJacobian_sq_mul_le_of_bound A θ x (by positivity) (hBJ x hx)) (Real.exp_pos _).le)
  simpa [integral_const_mul] using hint_le

open scoped Matrix.Norms.L2Operator in
/-- Integrated nonlinear `C^{1,1}` spectral sensitivity expectation bound over `x ~ μ` for a
finite measure `μ` when `‖inputJacobian A θ x‖ ≤ B_J` on `μ.support`. -/
theorem integral_integral_mlpEuclidean_sub_sq_le_entropy {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} [IsFiniteMeasure μ]
    {ρ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} [SFinite ρ] {ε : ℝ}
    (hρ : IsIsotropicSecondMoment ρ ε) (hδ4 : Integrable (fun δ ↦ ‖δ‖ ^ 4) ρ)
    (hf : Differentiable ℝ (mlpEuclidean A θ)) {L_J : ℝ}
    (hLip : ∀ y z,
      ‖fderiv ℝ (mlpEuclidean A θ) y - fderiv ℝ (mlpEuclidean A θ) z‖ ≤ L_J * ‖y - z‖)
    {B_J : ℝ} (hBJ : ∀ x ∈ μ.support, ‖inputJacobian A θ x‖ ≤ B_J) :
    ∫ x, (∫ δ, ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x‖ ^ 2 ∂ρ) ∂μ ≤
      2 * (ε ^ 2 / (A.width 0 : ℝ)) * B_J ^ 2 *
          ∫ x, Real.exp (inputJacobian A θ x).nuclearSpectralEntropy ∂μ +
        (L_J ^ 2 / 2) * μ.real Set.univ * ∫ δ, ‖δ‖ ^ 4 ∂ρ := by
  have hint_exp := integrable_exp_nuclearSpectralEntropy_inputJacobian A θ μ
  have hlhs_sm : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      ∫ δ, ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x‖ ^ 2 ∂ρ) :=
    (((hf.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hf.continuous.comp continuous_fst)).norm.pow 2).stronglyMeasurable.integral_prod_right'
  let Mexp := max 1 ((min (Fintype.card (Fin (A.width (Fin.last L))))
    (Fintype.card (Fin (A.width 0))) : ℕ) : ℝ)
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      ∫ δ, ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x‖ ^ 2 ∂ρ) μ := by
    refine Integrable.of_bound hlhs_sm.aestronglyMeasurable
      (2 * (ε ^ 2 / (A.width 0 : ℝ)) * B_J ^ 2 * Mexp + (L_J ^ 2 / 2) * ∫ δ, ‖δ‖ ^ 4 ∂ρ) ?_
    filter_upwards [μ.support_mem_ae] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integral_mlpEuclidean_sub_sq_le_entropy A θ x hρ hδ4 hf hLip).trans
      (add_le_add (mul_le_mul (inputJacobian_sq_mul_le_of_bound A θ x (by positivity) (hBJ x hx))
        (exp_nuclearSpectralEntropy_le_max (inputJacobian A θ x))
        (Real.exp_pos (inputJacobian A θ x).nuclearSpectralEntropy).le (by positivity)) le_rfl)
  have hint_rhs : Integrable (fun x ↦ 2 * (ε ^ 2 / (A.width 0 : ℝ)) * B_J ^ 2 *
      Real.exp (inputJacobian A θ x).nuclearSpectralEntropy + (L_J ^ 2 / 2) * ∫ δ, ‖δ‖ ^ 4 ∂ρ) μ :=
    (hint_exp.const_mul _).add (integrable_const _)
  have hint_le : ∫ x, (∫ δ, ‖mlpEuclidean A θ (x + δ) - mlpEuclidean A θ x‖ ^ 2 ∂ρ) ∂μ ≤
      ∫ x, (2 * (ε ^ 2 / (A.width 0 : ℝ)) * B_J ^ 2 *
          Real.exp (inputJacobian A θ x).nuclearSpectralEntropy +
        (L_J ^ 2 / 2) * ∫ δ, ‖δ‖ ^ 4 ∂ρ) ∂μ := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [μ.support_mem_ae] with x hx
    exact (integral_mlpEuclidean_sub_sq_le_entropy A θ x hρ hδ4 hf hLip).trans (add_le_add
      (mul_le_mul_of_nonneg_right (inputJacobian_sq_mul_le_of_bound A θ x (by positivity)
        (hBJ x hx)) (Real.exp_pos (inputJacobian A θ x).nuclearSpectralEntropy).le) le_rfl)
  rw [integral_add (hint_exp.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at hint_le; exact hint_le.trans_eq (by ring)

/-! ### 3. NTK gradient flow sensitivity and amplification bounds -/

/-- Existence of an NTK gradient-flow trajectory `f'(t) = -K_\theta (f(t) - y)` with `f(0) = f₀`. -/
theorem ntk_gradient_flow_exists {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) (y f₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin N),
      f 0 = f₀ ∧ ∀ t : ℝ, HasDerivAt f (-((ntkGram A θ xs).toEuclideanLin (f t - y))) t :=
  ⟨fun t ↦ y + WithLp.toLp 2 (NormedSpace.exp (-(t • ntkGram A θ xs)) *ᵥ (f₀ - y).ofLp),
    by simp, fun t ↦ (ntkGram_isSymm A θ xs).hasDerivAt_add_exp_neg_smul_mulVec y f₀ t⟩

/-- **NTK spectral sensitivity**: for two solutions `f, fTilde` with `f 0 = fTilde 0` and target
vectors `y` and `y + δy`, the squared trajectory difference expands in the NTK eigenbasis. -/
theorem ntk_spectral_sensitivity {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0)))
    {y δy : EuclideanSpace ℝ (Fin N)} {f fTilde : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf₀ : f 0 = fTilde 0)
    (hf : ∀ t : ℝ, HasDerivAt f (-((ntkGram A θ xs).toEuclideanLin (f t - y))) t)
    (hfTilde : ∀ t : ℝ,
      HasDerivAt fTilde (-((ntkGram A θ xs).toEuclideanLin (fTilde t - (y + δy)))) t)
    (t : ℝ) :
    ‖f t - fTilde t‖ ^ 2 =
      ∑ k : Fin N, (1 - Real.exp (-t * (ntkGram_isHermitian A θ xs).eigenvalues k)) ^ 2 *
        ⟪(ntkGram_isHermitian A θ xs).eigenvectorBasis k, δy⟫_ℝ ^ 2 := by
  let K := ntkGram A θ xs; have hK : K.IsSymm := ntkGram_isSymm A θ xs
  have hft := hK.eq_add_exp_neg_smul_mulVec_of_hasDerivAt hf t
  have hfTt := hK.eq_add_exp_neg_smul_mulVec_of_hasDerivAt hfTilde t
  have hdiff : f t - fTilde t = -(δy - WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ δy.ofLp)) := by
    rw [hft, hfTt, hf₀]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, WithLp.ofLp_sub,
      WithLp.ofLp_add, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]; ring
  rw [hdiff, norm_neg]; exact hK.norm_sq_sub_exp_neg_smul_mulVec t δy

private lemma majorizedBy_comp_finCongr {a b : ℕ} (h : a = b) {u v : Fin b → ℝ}
    (hm : TauCeti.MajorizedBy u v) :
    TauCeti.MajorizedBy (u ∘ finCongr h) (v ∘ finCongr h) := by subst h; simpa using hm

private lemma posSemidef_trace_eq_sum_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) : K.trace = ∑ i, hK.isHermitian.eigenvalues₀ i := by
  rw [show K.trace = RCLike.re K.trace from rfl, ← hK.sum_singularValuesFin_eq_re_trace,
    hK.singularValuesFin_eq_eigenvalues₀]
  exact Fintype.sum_equiv (finCongr (min_self (Fintype.card n))) _ _ fun _ ↦ rfl

/-- For positive-semidefinite matrices, eigenvalue majorization `eigenvalues₀ K₁ ≺ eigenvalues₀ K₂`
implies majorization of their normalized nuclear spectral weights. -/
theorem psd_nuclearSpectralWeights_majorizedBy_of_eigenvalues₀ {n : Type*} [Fintype n]
    [DecidableEq n] {K₁ K₂ : Matrix n n ℝ} (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef)
    (hmaj : TauCeti.MajorizedBy hK₁.isHermitian.eigenvalues₀ hK₂.isHermitian.eigenvalues₀) :
    TauCeti.MajorizedBy K₁.nuclearSpectralWeights K₂.nuclearSpectralWeights := by
  let e := finCongr (min_self (Fintype.card n))
  have htr : K₁.trace = K₂.trace := by
    rw [posSemidef_trace_eq_sum_eigenvalues₀ hK₁, posSemidef_trace_eq_sum_eigenvalues₀ hK₂]
    exact hmaj.sum_eq
  have hw₁ : K₁.nuclearSpectralWeights = (K₂.trace)⁻¹ • (hK₁.isHermitian.eigenvalues₀ ∘ e) := by
    ext i; rw [Pi.smul_apply, smul_eq_mul, hK₁.nuclearSpectralWeights_apply_eq_eigenvalues₀ i,
      RCLike.re_to_real, htr, div_eq_inv_mul]; rfl
  have hw₂ : K₂.nuclearSpectralWeights = (K₂.trace)⁻¹ • (hK₂.isHermitian.eigenvalues₀ ∘ e) := by
    ext i; rw [Pi.smul_apply, smul_eq_mul, hK₂.nuclearSpectralWeights_apply_eq_eigenvalues₀ i,
      RCLike.re_to_real, div_eq_inv_mul]; rfl
  rw [hw₁, hw₂]
  exact (majorizedBy_comp_finCongr (min_self (Fintype.card n)) hmaj).smul (K₂.trace)⁻¹

open scoped Matrix.Norms.L2Operator in
/-- For positive-semidefinite matrices, eigenvalue weak submajorization implies `‖K₁‖ ≤ ‖K₂‖`. -/
theorem psd_l2_opNorm_le_of_weaklySubmajorizedBy {n : Type*} [Fintype n] [DecidableEq n]
    {K₁ K₂ : Matrix n n ℝ} (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef)
    (hmaj : TauCeti.WeaklySubmajorizedBy hK₁.isHermitian.eigenvalues₀
      hK₂.isHermitian.eigenvalues₀) : ‖K₁‖ ≤ ‖K₂‖ := by
  by_cases hn : Nonempty n
  · have h1 := (TauCeti.weaklySubmajorizedBy_def.mp hmaj) 1
    simp only [TauCeti.decSort_eq_self_of_antitone hK₁.isHermitian.eigenvalues₀_antitone,
      TauCeti.decSort_eq_self_of_antitone hK₂.isHermitian.eigenvalues₀_antitone,
      TauCeti.prefixSum_succ Fintype.card_pos, TauCeti.prefixSum_zero, zero_add] at h1
    rwa [hK₁.l2_opNorm_eq_eigenvalues₀_zero, hK₂.l2_opNorm_eq_eigenvalues₀_zero]
  · have : IsEmpty n := not_nonempty_iff.mp hn; rw [Subsingleton.elim K₁ 0, Subsingleton.elim K₂ 0]

open scoped Matrix.Norms.L2Operator in
/-- For positive-semidefinite matrices, eigenvalue majorization `eigenvalues₀ K₁ ≺ eigenvalues₀ K₂`
implies `K₂.nuclearSpectralEntropy ≤ K₁.nuclearSpectralEntropy` and `‖K₁‖ ≤ ‖K₂‖`. -/
theorem psd_nuclearSpectralEntropy_ge_of_majorizedBy {n : Type*} [Fintype n] [DecidableEq n]
    {K₁ K₂ : Matrix n n ℝ} (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef)
    (hmaj : TauCeti.MajorizedBy hK₁.isHermitian.eigenvalues₀ hK₂.isHermitian.eigenvalues₀) :
    K₂.nuclearSpectralEntropy ≤ K₁.nuclearSpectralEntropy ∧ ‖K₁‖ ≤ ‖K₂‖ :=
  ⟨Matrix.nuclearSpectralEntropy_ge_of_majorizedBy
      (psd_nuclearSpectralWeights_majorizedBy_of_eigenvalues₀ hK₁ hK₂ hmaj),
    psd_l2_opNorm_le_of_weaklySubmajorizedBy hK₁ hK₂ hmaj.weaklySubmajorizedBy⟩

open scoped Matrix.Norms.L2Operator in
/-- For any positive-semidefinite matrix `K` on a nonempty space and `0 ≤ t`, the unit-sphere
amplification `‖v - exp(-(t • K)) v‖ ^ 2` attains its maximum `(1 - Real.exp (-t * ‖K‖)) ^ 2`
along a top eigenvector of `K`. -/
theorem worst_case_ntk_amplification_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest ((fun v : EuclideanSpace ℝ ι ↦
      ‖v - WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ v.ofLp)‖ ^ 2) '' Metric.sphere 0 1)
      ((1 - Real.exp (-t * ‖K‖)) ^ 2) := by
  let hH := hK.isHermitian
  let i₀ : ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨0, Fintype.card_pos⟩
  let v₀ : EuclideanSpace ℝ ι := hH.eigenvectorBasis i₀
  have hval : ‖v₀ - WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ v₀.ofLp)‖ ^ 2 =
      (1 - Real.exp (-t * ‖K‖)) ^ 2 := by
    rw [hH.isSymm.norm_sq_sub_exp_neg_smul_mulVec t v₀]
    simp_rw [show ∀ k : ι, ⟪hH.eigenvectorBasis k, v₀⟫_ℝ = if k = i₀ then 1 else 0 from fun k ↦ by
      by_cases hk : k = i₀
      · subst hk; simp [v₀, hH.eigenvectorBasis.norm_eq_one]
      · simp [v₀, hH.eigenvectorBasis.orthonormal.2 hk, hk]]
    simp only [ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show hH.eigenvalues i₀ = hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ from
      hH.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩, ← hK.l2_opNorm_eq_eigenvalues₀_zero]
  refine ⟨⟨v₀, by rw [mem_sphere_zero_iff_norm]; exact hH.eigenvectorBasis.norm_eq_one i₀,
    hval⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩; dsimp only; rw [mem_sphere_zero_iff_norm] at hv
  rw [hH.isSymm.norm_sq_sub_exp_neg_smul_mulVec t v]
  have hterm (k : ι) :
      (1 - Real.exp (-t * hH.eigenvalues k)) ^ 2 * ⟪hH.eigenvectorBasis k, v⟫_ℝ ^ 2 ≤
        (1 - Real.exp (-t * ‖K‖)) ^ 2 * ⟪hH.eigenvectorBasis k, v⟫_ℝ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hk_le : hH.eigenvalues k ≤ ‖K‖ := by
      rw [hK.l2_opNorm_eq_eigenvalues₀_zero, Matrix.IsHermitian.eigenvalues]
      exact hH.eigenvalues₀_antitone (Fin.zero_le _)
    have hexp_le1 : Real.exp (-t * hH.eigenvalues k) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hK.eigenvalues_nonneg k))
    exact pow_le_pow_left₀ (sub_nonneg.mpr hexp_le1)
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1) 2
  calc _ ≤ ∑ k : ι, (1 - Real.exp (-t * ‖K‖)) ^ 2 * ⟪hH.eigenvectorBasis k, v⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (1 - Real.exp (-t * ‖K‖)) ^ 2 * ∑ k : ι, ‖⟪hH.eigenvectorBasis k, v⟫_ℝ‖ ^ 2 := by
        simp_rw [← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
    _ = (1 - Real.exp (-t * ‖K‖)) ^ 2 := by
        rw [hH.eigenvectorBasis.sum_sq_norm_inner_right v, hv, one_pow, mul_one]

open scoped Matrix.Norms.L2Operator in
/-- Uniform spectral baseline inequality for worst-case amplification: for PSD
`K : Matrix (Fin N) (Fin N) ℝ` with `0 < N` and `0 ≤ t`,
`(1 - Real.exp (-t * (K.trace / N))) ^ 2 ≤ (1 - Real.exp (-t * ‖K‖)) ^ 2`. -/
theorem worst_case_ntk_amplification_uniform_baseline_le {N : ℕ} (hN : 0 < N)
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (1 - Real.exp (-t * (K.trace / (N : ℝ)))) ^ 2 ≤ (1 - Real.exp (-t * ‖K‖)) ^ 2 := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have htr_nn : 0 ≤ K.trace := by
    rw [posSemidef_trace_eq_sum_eigenvalues₀ hK]
    exact Finset.sum_nonneg fun i _ ↦ hK.eigenvalues₀_nonneg i
  have htr_le : K.trace ≤ (N : ℝ) * ‖K‖ := by simpa [Real.norm_eq_abs, abs_of_nonneg htr_nn,
    Fintype.card_fin] using Matrix.norm_trace_le_card_mul_l2_opNorm K
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv_le : K.trace / (N : ℝ) ≤ ‖K‖ := (div_le_iff₀ hNpos).mpr (htr_le.trans_eq (mul_comm _ _))
  have hexp_le1 : Real.exp (-t * (K.trace / (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (div_nonneg htr_nn hNpos.le))
  exact pow_le_pow_left₀ (sub_nonneg.mpr hexp_le1)
    (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1) 2

open scoped Matrix.Norms.L2Operator in
/-- **Entropy–worst-case amplification trade-off**: for PSD matrices under eigenvalue majorization
`eigenvalues₀ K₁ ≺ eigenvalues₀ K₂` (`0 ≤ t`), `K₂` has lower nuclear spectral entropy and larger
worst-case NTK amplification. -/
theorem worst_case_ntk_amplification_le_of_majorizedBy {n : Type*} [Fintype n] [DecidableEq n]
    {K₁ K₂ : Matrix n n ℝ} (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef)
    (hmaj : TauCeti.MajorizedBy hK₁.isHermitian.eigenvalues₀ hK₂.isHermitian.eigenvalues₀)
    {t : ℝ} (ht : 0 ≤ t) :
    K₂.nuclearSpectralEntropy ≤ K₁.nuclearSpectralEntropy ∧
      (1 - Real.exp (-t * ‖K₁‖)) ^ 2 ≤ (1 - Real.exp (-t * ‖K₂‖)) ^ 2 := by
  obtain ⟨hH, hnorm⟩ := psd_nuclearSpectralEntropy_ge_of_majorizedBy hK₁ hK₂ hmaj
  have hexp_le1 : Real.exp (-t * ‖K₁‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (norm_nonneg _))
  exact ⟨hH, pow_le_pow_left₀ (sub_nonneg.mpr hexp_le1)
    (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1) 2⟩

/-- For `0 < t`, `u ↦ (1 - Real.exp (-t * u)) ^ 2` is convex on `[0, Real.log 2 / t]`. -/
theorem convexOn_one_sub_exp_neg_sq {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ (Set.Icc 0 (Real.log 2 / t)) (fun u ↦ (1 - Real.exp (-t * u)) ^ 2) := by
  let f : ℝ → ℝ := fun u ↦ (1 - Real.exp (-t * u)) ^ 2
  let f' : ℝ → ℝ := fun u ↦ 2 * t * Real.exp (-t * u) * (1 - Real.exp (-t * u))
  let f'' : ℝ → ℝ := fun u ↦ 2 * t ^ 2 * Real.exp (-t * u) * (2 * Real.exp (-t * u) - 1)
  have hf_cont : ContinuousOn f (Set.Icc 0 (Real.log 2 / t)) :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2
      |>.continuousOn
  have hf' : ∀ u ∈ interior (Set.Icc (0 : ℝ) (Real.log 2 / t)),
      HasDerivWithinAt f (f' u) (interior (Set.Icc 0 (Real.log 2 / t))) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -t * s) (-t) u := by
      simpa using (hasDerivAt_id u).const_mul (-t)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-t * s)) (t * Real.exp (-t * u)) u := by
      simpa [mul_comm, neg_mul] using (hasDerivAt_const u (1 : ℝ)).fun_sub h1.exp
    exact ((h2.pow 2).congr_deriv (by dsimp only [f']; ring)).hasDerivWithinAt
  have hf'' : ∀ u ∈ interior (Set.Icc (0 : ℝ) (Real.log 2 / t)),
      HasDerivWithinAt f' (f'' u) (interior (Set.Icc 0 (Real.log 2 / t))) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -t * s) (-t) u := by
      simpa using (hasDerivAt_id u).const_mul (-t)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * t * Real.exp (-t * s))
        (-2 * t ^ 2 * Real.exp (-t * u)) u := (h1.exp.const_mul (2 * t)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-t * s)) (t * Real.exp (-t * u)) u := by
      simpa [mul_comm, neg_mul] using (hasDerivAt_const u (1 : ℝ)).fun_sub h1.exp
    exact ((h2.mul h3).congr_deriv (by dsimp only [f'']; ring)).hasDerivWithinAt
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (Real.log 2 / t)) hf_cont hf' hf'' ?_
  intro u hu; rw [interior_Icc] at hu; have htu : t * u < Real.log 2 := (lt_div_iff₀' ht).mp hu.2
  have hexp : (1 / 2 : ℝ) < Real.exp (-t * u) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact mul_nonneg (by positivity) (by linarith)

/-- **Trace amplification under eigenvalue majorization in the convex regime**: when `0 < t`,
`K₁, K₂` are PSD with `eigenvalues₀ K₁ ≺ eigenvalues₀ K₂`, and all eigenvalues of `K₂` lie in
`[0, Real.log 2 / t]`, `K₂` has lower nuclear spectral entropy and larger trace amplification. -/
theorem ntk_trace_amplification_le_of_majorizedBy {n : Type*} [Fintype n] [DecidableEq n]
    {K₁ K₂ : Matrix n n ℝ} (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef)
    (hmaj : TauCeti.MajorizedBy hK₁.isHermitian.eigenvalues₀ hK₂.isHermitian.eigenvalues₀)
    {t : ℝ} (ht : 0 < t) (hle : ∀ k, hK₂.isHermitian.eigenvalues₀ k ≤ Real.log 2 / t) :
    K₂.nuclearSpectralEntropy ≤ K₁.nuclearSpectralEntropy ∧
      ∑ k : n, (1 - Real.exp (-t * hK₁.isHermitian.eigenvalues k)) ^ 2 ≤
        ∑ k : n, (1 - Real.exp (-t * hK₂.isHermitian.eigenvalues k)) ^ 2 := by
  refine ⟨(psd_nuclearSpectralEntropy_ge_of_majorizedBy hK₁ hK₂ hmaj).1, ?_⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hsum (K : Matrix n n ℝ) (hK : K.IsHermitian) :
      ∑ k : n, (1 - Real.exp (-t * hK.eigenvalues k)) ^ 2 =
        ∑ k : Fin (Fintype.card n), (1 - Real.exp (-t * hK.eigenvalues₀ k)) ^ 2 :=
    (Fintype.sum_equiv e _ _ fun k ↦ by
      dsimp only [e]; rw [hK.eigenvalues_apply_equivOfCardEq]).symm
  rw [hsum K₁ hK₁.isHermitian, hsum K₂ hK₂.isHermitian]
  exact hmaj.sum_comp_le_of_convexOn (convexOn_one_sub_exp_neg_sq ht) fun k ↦
    ⟨hK₂.eigenvalues₀_nonneg k, hle k⟩

/-- Weakly submajorized + equal-trace variant of `ntk_trace_amplification_le_of_majorizedBy`. -/
theorem ntk_trace_amplification_le_of_weaklySubmajorizedBy {n : Type*} [Fintype n] [DecidableEq n]
    {K₁ K₂ : Matrix n n ℝ} (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef)
    (htr : K₁.trace = K₂.trace)
    (hsub : TauCeti.WeaklySubmajorizedBy hK₁.isHermitian.eigenvalues₀
      hK₂.isHermitian.eigenvalues₀)
    {t : ℝ} (ht : 0 < t) (hle : ∀ k, hK₂.isHermitian.eigenvalues₀ k ≤ Real.log 2 / t) :
    K₂.nuclearSpectralEntropy ≤ K₁.nuclearSpectralEntropy ∧
      ∑ k : n, (1 - Real.exp (-t * hK₁.isHermitian.eigenvalues k)) ^ 2 ≤
        ∑ k : n, (1 - Real.exp (-t * hK₂.isHermitian.eigenvalues k)) ^ 2 := by
  have hsum : ∑ i, hK₁.isHermitian.eigenvalues₀ i = ∑ i, hK₂.isHermitian.eigenvalues₀ i := by
    rw [← posSemidef_trace_eq_sum_eigenvalues₀ hK₁, ← posSemidef_trace_eq_sum_eigenvalues₀ hK₂, htr]
  exact ntk_trace_amplification_le_of_majorizedBy hK₁ hK₂
    (TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨hsub, hsum⟩) ht hle

/-! ### 4. Spectral Entropy of the Random Regime (SERR) -/

/-- Spectral Entropy of the Random Regime (`SERR`) defined via `inputJacobian`:
`\mathbb{E}_{\eta \sim \mathbb{P}}[H_{\mathrm{nuc}}(J_f(x))]`. -/
noncomputable def serr {L : ℕ} (A : MLPSpec ℝ L) (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) : ℝ :=
  ∫ η, (inputJacobian A (toParameters A η) x).nuclearSpectralEntropy ∂ℙ

/-- Definitional equation for `serr`. -/
theorem serr_def {L : ℕ} (A : MLPSpec ℝ L) (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    serr A ℙ x = ∫ η, (inputJacobian A (toParameters A η) x).nuclearSpectralEntropy ∂ℙ := rfl

/-- Spectral Entropy of the Random Regime (`SERR`) defined via `productJacobian`. -/
noncomputable def serrProduct {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) : ℝ :=
  ∫ η, (productJacobian A (toParameters A η) x).nuclearSpectralEntropy ∂ℙ

/-- Definitional equation for `serrProduct`. -/
theorem serrProduct_def {L : ℕ} (A : MLPSpec ℝ L) (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    serrProduct A ℙ x =
      ∫ η, (productJacobian A (toParameters A η) x).nuclearSpectralEntropy ∂ℙ := rfl

/-- `serr A ℙ x` is always nonnegative. -/
theorem serr_nonneg {L : ℕ} (A : MLPSpec ℝ L) (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) : 0 ≤ serr A ℙ x :=
  integral_nonneg fun _ ↦ Matrix.nuclearSpectralEntropy_nonneg _

/-- `serrProduct A ℙ x` is always nonnegative. -/
theorem serrProduct_nonneg {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) : 0 ≤ serrProduct A ℙ x :=
  integral_nonneg fun _ ↦ Matrix.nuclearSpectralEntropy_nonneg _

private lemma continuous_layerActivation_of_continuous {L : ℕ} (A : MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j)) (i : Fin L) :
    Continuous (A.layerActivation i) := by
  by_cases hlt : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hlt]; exact hact ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact continuous_id

private lemma continuous_evalPrefixEuclidean_param_prod {L : ℕ} (A : MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j)) (k : Fin (L + 1)) :
    Continuous (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
      evalPrefixEuclidean A (toParameters A p.1) k p.2) := by
  induction k using Fin.induction with
  | zero =>
    rw [show (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
        evalPrefixEuclidean A (toParameters A p.1) 0 p.2) = Prod.snd from
      funext fun p ↦ evalPrefixEuclidean_zero A (toParameters A p.1) p.2]; exact continuous_snd
  | succ i ih =>
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (A.width i.succ) ↦ ℝ)
    let projP (idx) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : A.ParameterIndex ↦ ℝ) idx
    let projH (j) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.castSucc) ↦ ℝ) j
    have hpre (o : Fin (A.width i.succ)) :
        Continuous (fun p : EuclideanSpace ℝ A.ParameterIndex ×
            EuclideanSpace ℝ (Fin (A.width 0)) ↦
          preActivation A (toParameters A p.1) p.2 i o) := by
      rw [show (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
          preActivation A (toParameters A p.1) p.2 i o) = fun p ↦
            (∑ j : Fin (A.width i.castSucc), projP ⟨i, .inl (o, j)⟩ p.1 *
              projH j (evalPrefixEuclidean A (toParameters A p.1) i.castSucc p.2)) +
            projP ⟨i, .inr o⟩ p.1 from
        funext fun p ↦ by simp [preActivation_apply, Matrix.mulVec, dotProduct, projP, projH]]
      exact (continuous_finsetSum _ fun j _ ↦
        ((projP ⟨i, .inl (o, j)⟩).continuous.comp continuous_fst).mul
          ((projH j).continuous.comp ih)).add ((projP ⟨i, .inr o⟩).continuous.comp continuous_fst)
    have hcomp := e.symm.continuous.comp
      (continuous_pi fun o ↦ (continuous_layerActivation_of_continuous A hact i).comp (hpre o))
    rwa [show (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
        evalPrefixEuclidean A (toParameters A p.1) i.succ p.2) = fun p ↦
          e.symm (fun o ↦ A.layerActivation i (preActivation A (toParameters A p.1) p.2 i o)) from
      funext fun p ↦ evalPrefixEuclidean_succ A (toParameters A p.1) p.2 i]

private lemma measurable_inputJacobian_param {L : ℕ} (A : MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    Measurable (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      inputJacobian A (toParameters A η) x) := by
  let F : EuclideanSpace ℝ A.ParameterIndex → EuclideanSpace ℝ (Fin (A.width 0)) →
      EuclideanSpace ℝ (Fin (A.width (Fin.last L))) := fun η z ↦ mlpEuclidean A (toParameters A η) z
  have hF_cont : Continuous F.uncurry := by
    rw [show F.uncurry = fun p : EuclideanSpace ℝ A.ParameterIndex ×
        EuclideanSpace ℝ (Fin (A.width 0)) ↦
        evalPrefixEuclidean A (toParameters A p.1) (Fin.last L) p.2 from
      funext fun p ↦ mlpEuclidean_def A (toParameters A p.1) p.2]
    exact continuous_evalPrefixEuclidean_param_prod A hact (Fin.last L)
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rw [show (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      inputJacobian A (toParameters A η) x i j) =
      fun η ↦ fderiv ℝ (F η) x (EuclideanSpace.single j 1) i from
    funext fun η ↦ inputJacobian_apply A (toParameters A η) x i j]
  exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp
    ((measurable_fderiv_apply_const_with_param ℝ hF_cont (EuclideanSpace.single j 1)).comp
      (measurable_id.prodMk measurable_const))

private lemma measurable_productJacobian_param {L : ℕ} (A : MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    Measurable (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      productJacobian A (toParameters A η) x) := by
  have hpref_cont (k : Fin (L + 1)) : Continuous (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      evalPrefixEuclidean A (toParameters A η) k x) :=
    (continuous_evalPrefixEuclidean_param_prod A hact k).comp
      (continuous_id.prodMk continuous_const)
  have hpre_cont (i : Fin L) (o : Fin (A.width i.succ)) :
      Continuous (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
        preActivation A (toParameters A η) x i o) := by
    rw [show (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
        preActivation A (toParameters A η) x i o) = fun η ↦
          (∑ j : Fin (A.width i.castSucc),
            η ⟨i, .inl (o, j)⟩ * evalPrefixEuclidean A (toParameters A η) i.castSucc x j) +
          η ⟨i, .inr o⟩ from
      funext fun η ↦ by simp [preActivation_apply, Matrix.mulVec, dotProduct]]
    exact (continuous_finsetSum _ fun j _ ↦
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (⟨i, .inl (o, j)⟩ : A.ParameterIndex)).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp (hpref_cont i.castSucc))).add
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (⟨i, .inr o⟩ : A.ParameterIndex))
  have hdiag_meas (i : Fin L) : Measurable (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      layerDerivDiag A (toParameters A η) x i) := Matrix.measurable_iff.mpr fun a b ↦ by
    simp_rw [layerDerivDiag_apply]; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      exact (measurable_deriv (A.layerActivation i)).comp (hpre_cont i a).measurable
    · simp only [hab, ↓reduceIte, measurable_const]
  have hW_cont (i : Fin L) :
      Continuous (fun η : EuclideanSpace ℝ A.ParameterIndex ↦ (toParameters A η i).1) :=
    continuous_pi fun o ↦ continuous_pi fun j ↦ by
      simp_rw [toParameters_apply_fst]
      exact PiLp.continuous_apply 2 (fun _ ↦ ℝ) (⟨i, .inl (o, j)⟩ : A.ParameterIndex)
  have hprod_meas : ∀ k : Fin (L + 1), Measurable (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      prefixProductJacobian A (toParameters A η) x k) := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp_rw [prefixProductJacobian_zero]; exact measurable_const
    | succ i ih =>
      simp_rw [prefixProductJacobian_succ]
      have hmul1 : Measurable (fun η ↦
          layerDerivDiag A (toParameters A η) x i * (toParameters A η i).1) :=
        Matrix.measurable_iff.mpr fun a b ↦ by
          simp_rw [Matrix.mul_apply]
          exact Finset.measurable_sum Finset.univ fun c _ ↦
            ((hdiag_meas i).eval_matrix).mul ((hW_cont i).measurable.eval_matrix)
      exact Matrix.measurable_iff.mpr fun a b ↦ by
        simp_rw [Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun c _ ↦ (hmul1.eval_matrix).mul (ih.eval_matrix)
  simpa [productJacobian_def] using hprod_meas (Fin.last L)

private lemma integral_nuclearSpectralEntropy_le_log_min_card {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {m n : Type*} [Fintype m] [Fintype n]
    {J : Ω → Matrix m n ℝ} (hJ : Measurable J) :
    ∫ ω, (J ω).nuclearSpectralEntropy ∂ℙ ≤
      Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) := by
  by_cases hmin : min (Fintype.card m) (Fintype.card n) = 0
  · have hzero : ∀ ω, (J ω).nuclearSpectralEntropy = 0 := fun ω ↦ by
      have hM : J ω = 0 := by
        ext a b; rcases Nat.min_eq_zero_iff.mp hmin with hm | hn
        · exact (Fintype.card_eq_zero_iff.mp hm).elim a
        · exact (Fintype.card_eq_zero_iff.mp hn).elim b
      rw [hM, Matrix.nuclearSpectralEntropy_zero]
    simp [hzero, hmin]
  · let C := Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)
    have hint : Integrable (fun ω ↦ (J ω).nuclearSpectralEntropy) ℙ :=
      Integrable.of_bound (measurable_nuclearSpectralEntropy.comp hJ).aestronglyMeasurable C
        (ae_of_all ℙ fun ω ↦ by
          rw [Real.norm_of_nonneg (Matrix.nuclearSpectralEntropy_nonneg _)]
          exact Matrix.nuclearSpectralEntropy_le_log_min_card _)
    simpa [C] using integral_mono hint (integrable_const C) fun ω ↦
      Matrix.nuclearSpectralEntropy_le_log_min_card _

/-- Upper bound `serr A ℙ x ≤ Real.log (min C d)` for a probability measure `ℙ` and continuous
activations. -/
theorem serr_le_log_min_card {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex)) [IsProbabilityMeasure ℙ]
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    serr A ℙ x ≤
      Real.log ((min (Fintype.card (Fin (A.width (Fin.last L))))
        (Fintype.card (Fin (A.width 0))) : ℕ) : ℝ) :=
  integral_nuclearSpectralEntropy_le_log_min_card (measurable_inputJacobian_param A hact x)

/-- Upper bound `serrProduct A ℙ x ≤ Real.log (min C d)` for a probability measure `ℙ` and
continuous activations. -/
theorem serrProduct_le_log_min_card {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex)) [IsProbabilityMeasure ℙ]
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    serrProduct A ℙ x ≤
      Real.log ((min (Fintype.card (Fin (A.width (Fin.last L))))
        (Fintype.card (Fin (A.width 0))) : ℕ) : ℝ) :=
  integral_nuclearSpectralEntropy_le_log_min_card (measurable_productJacobian_param A hact x)

/-- When every hidden activation is everywhere differentiable, `serrProduct A ℙ x = serr A ℙ x`. -/
theorem serrProduct_eq_serr {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex))
    (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (hact : ∀ j : Fin (L - 1), Differentiable ℝ (A.activation j)) :
    serrProduct A ℙ x = serr A ℙ x := by
  rw [serrProduct_def, serr_def]; congr 1; ext η
  rw [inputJacobian_eq_productJacobian_of_differentiableAt A (toParameters A η) x
    fun i hi o ↦ hact ⟨i.val, Nat.lt_pred_iff.mpr hi⟩ _]

/-! ### 5. Concrete tanh Jacobian regularity bounds -/

private lemma abs_sech_sq_sub_le (a b : ℝ) :
    |1 / Real.cosh b ^ 2 - 1 / Real.cosh a ^ 2| ≤ 2 * |b - a| := by
  let g : ℝ → ℝ := fun t ↦ 1 / Real.cosh t ^ 2
  have hg : ∀ t : ℝ, HasDerivAt g (-2 * Real.tanh t * (1 / Real.cosh t ^ 2)) t := fun t ↦ by
    rw [show g = fun s ↦ 1 - Real.tanh s ^ 2 from funext fun s ↦ by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow,
        one_sub_div (sq_pos_of_pos (Real.cosh_pos s)).ne', Real.cosh_sq_sub_sinh_sq]]
    exact (((hasDerivAt_const t (1 : ℝ)).fun_sub ((Real.hasDerivAt_tanh t).pow 2))).congr_deriv
      (by ring)
  have hb : ∀ t : ℝ, ‖-2 * Real.tanh t * (1 / Real.cosh t ^ 2)‖ ≤ 2 := fun t ↦ by
    have ht1 : |Real.tanh t| ≤ 1 :=
      abs_le.mpr ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩
    have hc0 : 0 ≤ 1 / Real.cosh t ^ 2 := by positivity
    have hc1 : 1 / Real.cosh t ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos (Real.cosh_pos t))).mpr (one_le_pow₀ (Real.one_le_cosh t))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hc0]; nlinarith
  simpa only [g, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hg t).hasDerivWithinAt) (fun t _ ↦ hb t) convex_univ (mem_univ a) (mem_univ b)

private lemma norm_tanhWitness_out_eq_abs
    (u : EuclideanSpace ℝ (Fin (tanhWitnessSpec.width (Fin.last 2)))) : ‖u‖ = |u 0| := by
  rw [← Real.sqrt_sq (norm_nonneg u), ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  change √(∑ i : Fin 1, ⟪u.ofLp i, u.ofLp i⟫_ℝ) = |u 0|
  rw [Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial, ← sq, Real.sqrt_sq_eq_abs]

private lemma tanhWitness_lin_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    ((inputJacobian tanhWitnessSpec tanhWitnessParams x).toEuclideanLin v) 0 =
      2 / Real.cosh (x 0 + 2 * x 1 + 1) ^ 2 * (v 0 + 2 * v 1) +
        3 / Real.cosh (-x 0 + x 1 - 1) ^ 2 * (v 0 - v 1) := by
  have hx := inputJacobian_tanhWitness_apply x
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  change ∑ j : Fin 2, inputJacobian tanhWitnessSpec tanhWitnessParams x 0 j * v j = _
  rw [Fin.sum_univ_two, hx.1, hx.2]; ring

private lemma abs_add_two_mul_le (u : EuclideanSpace ℝ (Fin 2)) : |u 0 + 2 * u 1| ≤ 3 * ‖u‖ := by
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
  have h1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
  calc |u 0 + 2 * u 1| ≤ |u 0| + 2 * |u 1| := by
        simpa [abs_mul, abs_two] using abs_add_le (u 0) (2 * u 1)
    _ ≤ 3 * ‖u‖ := by linarith

private lemma abs_sub_two_coord_le (u : EuclideanSpace ℝ (Fin 2)) : |u 0 - u 1| ≤ 2 * ‖u‖ := by
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
  have h1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
  calc |u 0 - u 1| ≤ |u 0| + |u 1| := abs_sub _ _
    _ ≤ 2 * ‖u‖ := by linarith

/-- Explicit global `60`-Lipschitz bound for
`fderiv ℝ (mlpEuclidean tanhWitnessSpec tanhWitnessParams)`. -/
theorem fderiv_tanhWitness_lipschitz (y z : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (mlpEuclidean tanhWitnessSpec tanhWitnessParams) y -
        fderiv ℝ (mlpEuclidean tanhWitnessSpec tanhWitnessParams) z‖ ≤ 60 * ‖y - z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hJ : ∀ x, fderiv ℝ (mlpEuclidean tanhWitnessSpec tanhWitnessParams) x v =
      (inputJacobian tanhWitnessSpec tanhWitnessParams x).toEuclideanLin v := fun x ↦
    (LinearMap.congr_fun (toEuclideanLin_inputJacobian tanhWitnessSpec tanhWitnessParams x) v).symm
  rw [sub_apply, hJ y, hJ z, norm_tanhWitness_out_eq_abs]
  change |((inputJacobian tanhWitnessSpec tanhWitnessParams y).toEuclideanLin v) 0 -
    ((inputJacobian tanhWitnessSpec tanhWitnessParams z).toEuclideanLin v) 0| ≤ _
  rw [tanhWitness_lin_apply y v, tanhWitness_lin_apply z v]
  let zy0 := y 0 + 2 * y 1 + 1; let zy1 := -y 0 + y 1 - 1
  let zz0 := z 0 + 2 * z 1 + 1; let zz1 := -z 0 + z 1 - 1
  rw [show (2 / Real.cosh zy0 ^ 2 * (v 0 + 2 * v 1) + 3 / Real.cosh zy1 ^ 2 * (v 0 - v 1)) -
      (2 / Real.cosh zz0 ^ 2 * (v 0 + 2 * v 1) + 3 / Real.cosh zz1 ^ 2 * (v 0 - v 1)) =
      2 * (1 / Real.cosh zy0 ^ 2 - 1 / Real.cosh zz0 ^ 2) * (v 0 + 2 * v 1) +
        3 * (1 / Real.cosh zy1 ^ 2 - 1 / Real.cosh zz1 ^ 2) * (v 0 - v 1) by ring]
  have hs0 : |1 / Real.cosh zy0 ^ 2 - 1 / Real.cosh zz0 ^ 2| ≤ 6 * ‖y - z‖ :=
    (abs_sech_sq_sub_le zz0 zy0).trans (by
      have := abs_add_two_mul_le (y - z)
      rw [show zy0 - zz0 = (y - z) 0 + 2 * (y - z) 1 by
        simp only [zy0, zz0, PiLp.sub_apply]; ring]; linarith)
  have hs1 : |1 / Real.cosh zy1 ^ 2 - 1 / Real.cosh zz1 ^ 2| ≤ 4 * ‖y - z‖ :=
    (abs_sech_sq_sub_le zz1 zy1).trans (by
      have := abs_sub_two_coord_le (y - z)
      rw [show zy1 - zz1 = -((y - z) 0 - (y - z) 1) by
        simp only [zy1, zz1, PiLp.sub_apply]; ring, abs_neg]; linarith)
  have hva := abs_add_two_mul_le v; have hvb := abs_sub_two_coord_le v
  calc _ ≤ |2 * (1 / Real.cosh zy0 ^ 2 - 1 / Real.cosh zz0 ^ 2) * (v 0 + 2 * v 1)| +
          |3 * (1 / Real.cosh zy1 ^ 2 - 1 / Real.cosh zz1 ^ 2) * (v 0 - v 1)| := abs_add_le _ _
    _ = 2 * |1 / Real.cosh zy0 ^ 2 - 1 / Real.cosh zz0 ^ 2| * |v 0 + 2 * v 1| +
          3 * |1 / Real.cosh zy1 ^ 2 - 1 / Real.cosh zz1 ^ 2| * |v 0 - v 1| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 2 * (6 * ‖y - z‖) * (3 * ‖v‖) + 3 * (4 * ‖y - z‖) * (2 * ‖v‖) := by gcongr
    _ = 60 * ‖y - z‖ * ‖v‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Uniform `ℓ²` operator-norm bound `‖inputJacobian tanhWitnessSpec tanhWitnessParams x‖ ≤ 12`. -/
theorem l2_opNorm_inputJacobian_tanhWitness_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖inputJacobian tanhWitnessSpec tanhWitnessParams x‖ ≤ 12 := by
  rw [l2_opNorm_inputJacobian]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hJ : fderiv ℝ (mlpEuclidean tanhWitnessSpec tanhWitnessParams) x v =
      (inputJacobian tanhWitnessSpec tanhWitnessParams x).toEuclideanLin v :=
    (LinearMap.congr_fun (toEuclideanLin_inputJacobian tanhWitnessSpec tanhWitnessParams x) v).symm
  rw [hJ, norm_tanhWitness_out_eq_abs, tanhWitness_lin_apply x v]
  let z0 := x 0 + 2 * x 1 + 1; let z1 := -x 0 + x 1 - 1
  have hc0 : 0 ≤ 2 / Real.cosh z0 ^ 2 := by positivity
  have hc1 : 0 ≤ 3 / Real.cosh z1 ^ 2 := by positivity
  have hc0_le : 2 / Real.cosh z0 ^ 2 ≤ 2 := (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos z0))).mpr
    (by have := one_le_pow₀ (Real.one_le_cosh z0) (n := 2); linarith)
  have hc1_le : 3 / Real.cosh z1 ^ 2 ≤ 3 := (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos z1))).mpr
    (by have := one_le_pow₀ (Real.one_le_cosh z1) (n := 2); linarith)
  have hva := abs_add_two_mul_le v; have hvb := abs_sub_two_coord_le v
  calc _ ≤ |2 / Real.cosh z0 ^ 2 * (v 0 + 2 * v 1)| +
          |3 / Real.cosh z1 ^ 2 * (v 0 - v 1)| := abs_add_le _ _
    _ = (2 / Real.cosh z0 ^ 2) * |v 0 + 2 * v 1| + (3 / Real.cosh z1 ^ 2) * |v 0 - v 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hc1]
    _ ≤ 2 * (3 * ‖v‖) + 3 * (2 * ‖v‖) := by gcongr
    _ = 12 * ‖v‖ := by ring

end Papers.arxiv_2602_01136
