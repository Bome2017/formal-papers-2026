/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670v2, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2607_08670.GibbsEstimators

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Regularity, Covariance Identity, and Cocoercivity of the Barycentric Operator

Formalization of Section 6.1 (`\label{monotonicity-sec}`, `Proposition \ref{nonexpansive}`) and
Tweedie's formula (`\eqref{Identitymdelta}`) from Gonzalo Contador, Pedro Pérez-Aros, and Emilio
Vilches, *Sharp bounds for stochastic proximal and projection estimators via radial dominance*
(`arXiv:2607.08670v2`, `Rate.tex`, lines 1312–1374).

## Main declarations

- `Papers.arxiv_2607_08670.proxPartitionZ`, `proxPartitionZ_def`, `proxPartitionZ_apply`,
  `proxPartitionZ_pos`.
- `Papers.arxiv_2607_08670.proxNumeratorN`, `proxNumeratorN_def`, `proxNumeratorN_apply`,
  `proxEstimator_eq_inv_proxPartitionZ_smul_proxNumeratorN`.
- `Papers.arxiv_2607_08670.proxPotentialPhi`, `proxPotentialPhi_def`, `proxPotentialPhi_apply`.
- `Papers.arxiv_2607_08670.gibbsWeight_proxEnergy_tilt`.
- `Papers.arxiv_2607_08670.contDiff_proxPartitionZ`, `contDiff_proxNumeratorN`,
  `contDiff_proxEstimator`.
- `Papers.arxiv_2607_08670.hasGradientAt_log_proxPartitionZ`,
  `proxEstimator_eq_add_smul_gradient_log_proxPartitionZ`, `hasGradientAt_proxPotentialPhi`.
- `Papers.arxiv_2607_08670.fderiv_proxEstimator_apply`,
  `inner_fderiv_proxEstimator_apply`, `isSymmetric_fderiv_proxEstimator`,
  `inner_fderiv_proxEstimator_nonneg_and_le`,
  `fderivMatrix_proxEstimator_eq_inv_smul_covMatrix`,
  `fderivMatrix_proxEstimator_nonneg_and_le`.
- `Papers.arxiv_2607_08670.convexOn_proxPotentialPhi`, `norm_fderiv_proxEstimator_le`,
  `lipschitzWith_proxEstimator`, `isCocoercive_proxEstimator`, `isMonotoneOperator_proxEstimator`,
  `isFirmlyNonexpansive_proxEstimator`.
- `Papers.arxiv_2607_08670.proxEstimator_zero_eq_id`,
  `erratum_nonexpansive_upper_bound_counterexample`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670v2`, lines 1312–1374):

- `\eqref{def_Zdelta}`: `Papers.arxiv_2607_08670.proxPartitionZ`, `proxPartitionZ_pos`,
  `contDiff_proxPartitionZ`.
- `\eqref{Identitymdelta}`: `Papers.arxiv_2607_08670.hasGradientAt_log_proxPartitionZ`,
  `proxEstimator_eq_add_smul_gradient_log_proxPartitionZ`.
- `\label{nonexpansive}` (i): `Papers.arxiv_2607_08670.contDiff_proxEstimator`,
  `fderiv_proxEstimator_apply`, `fderivMatrix_proxEstimator_eq_inv_smul_covMatrix`,
  `fderivMatrix_proxEstimator_nonneg_and_le`.
- `\label{nonexpansive}` (ii): `Papers.arxiv_2607_08670.convexOn_proxPotentialPhi`,
  `isCocoercive_proxEstimator`, `isMonotoneOperator_proxEstimator`,
  `lipschitzWith_proxEstimator`, `isFirmlyNonexpansive_proxEstimator`.

## Formalization notes

- In `Rate.tex` line 1321 (`Proposition \ref{nonexpansive}`(i)), the displayed Jacobian upper
  bound prints `Dm_δ(x; f) = (δλ)⁻¹ Cov_{σ_δ}(Y) ⪯ (δλ) / (1 - λρ) I`, omitting the factor
  `(δλ)⁻¹` from `Cov_{σ_δ}(Y) ⪯ (δλ) / (1 - λρ) I` (whereas the proof at line 1348 correctly
  concludes `0 ⪯ Dm_δ(x; f) ⪯ (1 - λρ)⁻¹ I`). We prove the corrected bound `(1 - λρ)⁻¹ I` and
  formalize the explicit `n = 1` counterexample (`f = 0`, `ρ = 0`, `λ = 1`, `δ = 1 / 2`) in
  `erratum_nonexpansive_upper_bound_counterexample`.
- Well-definedness of `m_δ(x; f)` requires `(interior {y | f y ≠ ⊤}).Nonempty` (stated in
  Section 2, line 339, and carried explicitly into the hypotheses below).
-/

public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Partition function, numerator, potential Φ, and exponential tilt identity -/

section DefinitionsAndTilts

/-- The normalizing partition integral `Z_δ(x) = ∫ y, exp(-(f(y) + ‖x - y‖² / (2λ)) / δ) dy`
associated with the proximal energy at center `x`. -/
@[expose] noncomputable def proxPartitionZ {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (f : E → EReal) (δ lam : ℝ) (x : E) : ℝ :=
  gibbsPartition (proxEnergy f lam x) δ

/-- Definitional unfolding of `proxPartitionZ`. -/
theorem proxPartitionZ_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (f : E → EReal) (δ lam : ℝ) :
    proxPartitionZ f δ lam = fun x ↦ gibbsPartition (proxEnergy f lam x) δ :=
  rfl

/-- Pointwise evaluation of `proxPartitionZ`. -/
@[simp, grind =]
theorem proxPartitionZ_apply {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (f : E → EReal) (δ lam : ℝ) (x : E) :
    proxPartitionZ f δ lam x = gibbsPartition (proxEnergy f lam x) δ :=
  rfl

/-- Positivity of `proxPartitionZ` under properness, lower semicontinuity, `ρ`-weak convexity,
nonempty domain interior, and `0 < δ`, `0 < lam`, `ρ * lam < 1`. -/
theorem proxPartitionZ_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    0 < proxPartitionZ f δ lam x :=
  gibbsPartition_proxEnergy_pos_of_nonempty_interior hprop hlsc hwc hint hδ hlam hrho x

/-- The unnormalized first-moment vector integral
`N_δ(x) = ∫ y, gibbsWeight (proxEnergy f lam x) δ y • y ∂volume`. -/
@[expose] noncomputable def proxNumeratorN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (f : E → EReal) (δ lam : ℝ) (x : E) : E :=
  ∫ y, gibbsWeight (proxEnergy f lam x) δ y • y ∂volume

/-- Definitional unfolding of `proxNumeratorN`. -/
theorem proxNumeratorN_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (f : E → EReal) (δ lam : ℝ) :
    proxNumeratorN f δ lam = fun x ↦ ∫ y, gibbsWeight (proxEnergy f lam x) δ y • y ∂volume :=
  rfl

/-- Pointwise evaluation of `proxNumeratorN`. -/
@[simp, grind =]
theorem proxNumeratorN_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (f : E → EReal) (δ lam : ℝ) (x : E) :
    proxNumeratorN f δ lam x = ∫ y, gibbsWeight (proxEnergy f lam x) δ y • y ∂volume :=
  rfl

/-- The stochastic proximal estimator expressed as `(Z_δ(x))⁻¹ • N_δ(x)` for `0 < δ`, `0 < lam`.
-/
theorem proxEstimator_eq_inv_proxPartitionZ_smul_proxNumeratorN {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → EReal) {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    proxEstimator f δ lam x = (proxPartitionZ f δ lam x)⁻¹ • proxNumeratorN f δ lam x := by
  rw [proxEstimator_def, integral_gibbsWeight_isotropicGaussian_eq f hδ hlam x,
    integral_gibbsWeight_smul_isotropicGaussian_eq f hδ hlam x, proxPartitionZ_apply,
    proxNumeratorN_apply]
  set c : ℝ := (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc_pos.ne', one_mul]

/-- The potential `Φ(x) = (1 / 2) * ‖x‖² + (δ * lam) * log Z_δ(x)` whose gradient is `m_δ(x)`. -/
@[expose] noncomputable def proxPotentialPhi {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (f : E → EReal) (δ lam : ℝ) (x : E) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2 + (δ * lam) * Real.log (proxPartitionZ f δ lam x)

/-- Definitional unfolding of `proxPotentialPhi`. -/
theorem proxPotentialPhi_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (f : E → EReal) (δ lam : ℝ) :
    proxPotentialPhi f δ lam =
      fun x ↦ (1 / 2) * ‖x‖ ^ 2 + (δ * lam) * Real.log (proxPartitionZ f δ lam x) :=
  rfl

/-- Pointwise evaluation of `proxPotentialPhi`. -/
@[simp, grind =]
theorem proxPotentialPhi_apply {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (f : E → EReal) (δ lam : ℝ) (x : E) :
    proxPotentialPhi f δ lam x =
      (1 / 2) * ‖x‖ ^ 2 + (δ * lam) * Real.log (proxPartitionZ f δ lam x) :=
  rfl

/-- Exact exponential tilt identity relating the Gibbs weight of `proxEnergy f lam x` to that at
a fixed anchor `x₀`:
`gibbsWeight (proxEnergy f lam x) δ y = exp(-‖x - x₀‖² / (2δλ)) * exp⟪(δλ)⁻¹ • (y - x₀), x - x₀⟫
* gibbsWeight (proxEnergy f lam x₀) δ y`. -/
theorem gibbsWeight_proxEnergy_tilt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x x₀ y : E) :
    gibbsWeight (proxEnergy f lam x) δ y =
      Real.exp (-‖x - x₀‖ ^ 2 / (2 * (δ * lam))) *
        Real.exp ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫ *
        gibbsWeight (proxEnergy f lam x₀) δ y := by
  rcases eq_or_ne (f y) ⊤ with htop | htop
  · have hx : proxEnergy f lam x y = ⊤ := by rw [proxEnergy_apply, htop, EReal.top_add_coe]
    have hx₀ : proxEnergy f lam x₀ y = ⊤ := by rw [proxEnergy_apply, htop, EReal.top_add_coe]
    rw [gibbsWeight_eq_zero_of_eq_top hδ hx, gibbsWeight_eq_zero_of_eq_top hδ hx₀, mul_zero]
  · rcases eq_or_ne (f y) ⊥ with hbot | hbot
    · have hx : gibbsWeight (proxEnergy f lam x) δ y = 0 := by
        rw [gibbsWeight_apply, MeasureTheory.erealNegExp_apply, proxEnergy_apply, hbot,
          EReal.bot_add, EReal.coe_mul_bot_of_pos (inv_pos.mpr hδ), EReal.neg_bot, EReal.exp_top,
          ENNReal.toReal_top]
      have hx₀ : gibbsWeight (proxEnergy f lam x₀) δ y = 0 := by
        rw [gibbsWeight_apply, MeasureTheory.erealNegExp_apply, proxEnergy_apply, hbot,
          EReal.bot_add, EReal.coe_mul_bot_of_pos (inv_pos.mpr hδ), EReal.neg_bot, EReal.exp_top,
          ENNReal.toReal_top]
      rw [hx, hx₀, mul_zero]
    · have htop_x : proxEnergy f lam x y ≠ ⊤ := by
        rw [proxEnergy_apply]; exact EReal.add_ne_top htop (EReal.coe_ne_top _)
      have htop_x₀ : proxEnergy f lam x₀ y ≠ ⊤ := by
        rw [proxEnergy_apply]; exact EReal.add_ne_top htop (EReal.coe_ne_top _)
      have hbot_x : proxEnergy f lam x y ≠ ⊥ := proxEnergy_ne_bot hbot lam x
      have hbot_x₀ : proxEnergy f lam x₀ y ≠ ⊥ := proxEnergy_ne_bot hbot lam x₀
      rw [gibbsWeight_eq_exp_neg_div htop_x hbot_x δ,
        gibbsWeight_eq_exp_neg_div htop_x₀ hbot_x₀ δ, ← Real.exp_add, ← Real.exp_add]
      have hfy : f y = ((f y).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
      rw [proxEnergy_apply, proxEnergy_apply]
      conv_lhs => rw [hfy, ← EReal.coe_add, EReal.toReal_coe]
      conv_rhs => rw [hfy, ← EReal.coe_add, EReal.toReal_coe]
      congr 1
      have hnorm : ‖x - y‖ ^ 2 =
          ‖x - x₀‖ ^ 2 - 2 * ⟪y - x₀, x - x₀⟫ + ‖x₀ - y‖ ^ 2 := by
        have hsub : x - y = (x - x₀) - (y - x₀) := by abel
        have hrev : x₀ - y = -(y - x₀) := by abel
        rw [hsub, norm_sub_sq_real, hrev, norm_neg, real_inner_comm]
      rw [hnorm, real_inner_smul_left]
      field_simp [hδ.ne', hlam.ne']
      ring

end DefinitionsAndTilts

/-! ### Gaussian polynomial integrability and exponential-tilt Taylor series -/

section GaussianTaylorHelpers

private lemma add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (add_nonneg ha hb) h1 n
  rw [mul_pow] at h2
  have hmax : (max a b) ^ n ≤ a ^ n + b ^ n := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha n]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb n]
  exact h2.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma lowerSemicontinuous_coe_mul_pos {E : Type*} [TopologicalSpace E]
    {g : E → EReal} {c : ℝ} (hc : 0 < c) (hlsc : LowerSemicontinuous g) :
    LowerSemicontinuous (fun z ↦ (c : EReal) * g z) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have heq : (fun z : E ↦ (c : EReal) * g z) ⁻¹' Iic ⊥ = g ⁻¹' Iic ⊥ := by
      ext z
      simp only [mem_preimage, mem_Iic, le_bot_iff]
      induction g z with
      | bot => simp [EReal.coe_mul_bot_of_pos hc]
      | coe s => simp [← EReal.coe_mul]
      | top => simp [EReal.coe_mul_top_of_pos hc]
    rw [heq]
    exact hlsc.isClosed_preimage ⊥
  | coe r =>
    have heq : (fun z : E ↦ (c : EReal) * g z) ⁻¹' Iic (r : EReal) =
        g ⁻¹' Iic ((r / c : ℝ) : EReal) := by
      ext z
      simp only [mem_preimage, mem_Iic]
      induction g z with
      | bot => simp [EReal.coe_mul_bot_of_pos hc]
      | coe s =>
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ (le_div_iff₀' hc).mpr h, fun h ↦ (le_div_iff₀' hc).mp h⟩
      | top => simp [EReal.coe_mul_top_of_pos hc]
    rw [heq]
    exact hlsc.isClosed_preimage (r / c : ℝ)
  | top => simp

private lemma integrable_norm_pow_mul_exp_neg_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun y : E ↦ ‖y‖ ^ k * Real.exp (-a * ‖y‖ ^ 2)) volume := by
  let V : E → EReal := fun y ↦ ((a * ‖y‖ ^ 2 : ℝ) : EReal)
  have hV_sc : VariationalAnalysis.IsStronglyConvexWith (2 * a) V := by
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff,
      strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    convert convexOn_const (0 : ℝ) convex_univ using 2 with y; ring
  have hV_lsc : LowerSemicontinuous V :=
    (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  have hV_bot : ∀ y : E, V y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have huniv : {y : E | V y ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
  have hint_dom : (interior {y : E | V y ≠ ⊤}).Nonempty := by
    rw [huniv, interior_univ]; exact ⟨0, Set.mem_univ 0⟩
  have hZ : 0 < MeasureTheory.logConcaveERealPartition V :=
    MeasureTheory.logConcaveERealPartition_pos_of_nonempty_interior (by positivity) hV_sc hV_lsc
      hV_bot hint_dom
  have hV_exp : ∀ y : E, MeasureTheory.erealNegExp V y = Real.exp (-a * ‖y‖ ^ 2) := fun y ↦ by
    rw [MeasureTheory.erealNegExp_coe]; simp [neg_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (MeasureTheory.integrable_erealNegExp (by positivity) hV_sc hV_lsc hV_bot
      ⟨0, EReal.coe_ne_top _⟩).congr (.of_forall fun y ↦ ?_)
    dsimp only; rw [hV_exp, pow_zero, one_mul]
  · have hk_ne_top : (k : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.natCast_ne_top k
    have hk_ne_zero : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hfm := MeasureTheory.hasFiniteMoment_logConcaveERealMeasure (by positivity) hV_sc hV_lsc
      hV_bot hZ hk_ne_top
    have : IsProbabilityMeasure (MeasureTheory.logConcaveERealMeasure V) :=
      MeasureTheory.isProbabilityMeasure_logConcaveERealMeasure (by positivity) hV_sc hV_lsc
        hV_bot hZ
    have hmem_pow : MemLp (fun y : E ↦ ‖y‖ ^ (k : ℝ)) 1
        (MeasureTheory.logConcaveERealMeasure V) := by
      rw [← ENNReal.div_self hk_ne_zero hk_ne_top]
      refine ((MeasureTheory.memLp_norm_rpow_iff continuous_norm.aestronglyMeasurable
        hk_ne_zero hk_ne_top).mpr hfm.memLp_id.norm).ae_eq (.of_forall fun y ↦ ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y), ENNReal.toReal_natCast]
    have hint_pow : Integrable (fun y : E ↦ ‖y‖ ^ k) (MeasureTheory.logConcaveERealMeasure V) :=
      (memLp_one_iff_integrable.mp hmem_pow).congr
        (.of_forall fun y ↦ by dsimp only; rw [Real.rpow_natCast])
    have hdens_meas : Measurable (fun y : E ↦
        ENNReal.ofReal (MeasureTheory.logConcaveERealDensity V y)) := by
      rw [MeasureTheory.logConcaveERealDensity_def]
      have hmeas_exp : Measurable (fun y : E ↦ MeasureTheory.erealNegExp V y) := by
        simp_rw [hV_exp]; fun_prop
      exact (measurable_const.mul hmeas_exp).ennreal_ofReal
    rw [MeasureTheory.logConcaveERealMeasure_def, MeasureTheory.integrable_withDensity_iff
      hdens_meas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_pow
    simp_rw [ENNReal.toReal_ofReal (MeasureTheory.logConcaveERealDensity_nonneg V _),
      MeasureTheory.logConcaveERealDensity_apply, hV_exp] at hint_pow
    refine (hint_pow.const_mul (MeasureTheory.logConcaveERealPartition V)).congr
      (.of_forall fun y ↦ ?_)
    calc MeasureTheory.logConcaveERealPartition V *
          (‖y‖ ^ k * ((MeasureTheory.logConcaveERealPartition V)⁻¹ * Real.exp (-a * ‖y‖ ^ 2)))
        = (MeasureTheory.logConcaveERealPartition V *
            (MeasureTheory.logConcaveERealPartition V)⁻¹) *
            (‖y‖ ^ k * Real.exp (-a * ‖y‖ ^ 2)) := by ring
      _ = ‖y‖ ^ k * Real.exp (-a * ‖y‖ ^ 2) := by rw [mul_inv_cancel₀ hZ.ne', one_mul]

private lemma proxEnergy_scaled_props {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    0 < δ⁻¹ * (lam⁻¹ - ρ) ∧
    VariationalAnalysis.IsProperPotential (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z) ∧
    LowerSemicontinuous (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z) ∧
    VariationalAnalysis.IsStronglyConvexWith (δ⁻¹ * (lam⁻¹ - ρ))
      (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z) ∧
    0 < MeasureTheory.logConcaveERealPartition
      (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z) := by
  let V : E → EReal := fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z
  have hκ_base : 0 < lam⁻¹ - ρ := by
    have h1 : ρ * lam < lam⁻¹ * lam := by rw [inv_mul_cancel₀ hlam.ne']; exact hrho
    exact sub_pos.mpr (lt_of_mul_lt_mul_right h1 hlam.le)
  have hκ : 0 < δ⁻¹ * (lam⁻¹ - ρ) := mul_pos (inv_pos.mpr hδ) hκ_base
  have hV_sc : VariationalAnalysis.IsStronglyConvexWith (δ⁻¹ * (lam⁻¹ - ρ)) V := by
    have hsc := hwc.isStronglyConvexWith_proxEnergy hlam x
    rw [VariationalAnalysis.isStronglyConvexWith_iff] at hsc ⊢
    let H : E → EReal := fun z ↦ proxEnergy f lam x z - (((lam⁻¹ - ρ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
    have heq : {p : E × ℝ | V p.1 - (((δ⁻¹ * (lam⁻¹ - ρ)) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
        {p : E × ℝ | ((δ⁻¹ : ℝ) : EReal) * H p.1 ≤ p.2} := by
      ext ⟨z, r⟩
      simp only [Set.mem_ofPred_eq, V, H]
      induction proxEnergy f lam x z with
      | bot =>
        rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hδ), EReal.bot_sub, EReal.bot_sub,
          EReal.coe_mul_bot_of_pos (inv_pos.mpr hδ)]
      | top =>
        rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hδ), EReal.top_sub_coe, EReal.top_sub_coe,
          EReal.coe_mul_top_of_pos (inv_pos.mpr hδ)]
      | coe s =>
        rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
          show δ⁻¹ * s - δ⁻¹ * (lam⁻¹ - ρ) / 2 * ‖z‖ ^ 2 =
            δ⁻¹ * (s - (lam⁻¹ - ρ) / 2 * ‖z‖ ^ 2) by ring]
    rw [heq]
    exact (TauCeti.convex_epigraph_coe_mul_iff (inv_pos.mpr hδ) H).mpr hsc
  have hV_lsc : LowerSemicontinuous V :=
    lowerSemicontinuous_coe_mul_pos (inv_pos.mpr hδ) (lowerSemicontinuous_proxEnergy hlsc lam x)
  have hV_prop : VariationalAnalysis.IsProperPotential V := by
    refine ⟨fun z ↦ ?_, ?_⟩
    · dsimp only [V]
      rcases eq_or_ne (proxEnergy f lam x z) ⊤ with ht | ht
      · rw [ht, EReal.coe_mul_top_of_pos (inv_pos.mpr hδ)]; simp
      · lift proxEnergy f lam x z to ℝ using ⟨ht, proxEnergy_ne_bot (hprop.ne_bot z) lam x⟩ with r
        rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    · obtain ⟨y₀, hy₀⟩ := hprop.2
      refine ⟨y₀, ?_⟩
      simp only [V, proxEnergy_apply]
      lift f y₀ to ℝ using ⟨hy₀, hprop.ne_bot y₀⟩ with r
      rw [← EReal.coe_add, ← EReal.coe_mul]; exact EReal.coe_ne_top _
  exact ⟨hκ, hV_prop, hV_lsc, hV_sc,
    gibbsPartition_proxEnergy_pos_of_nonempty_interior hprop hlsc hwc hint hδ hlam hrho x⟩

private lemma integrable_tilt_envelope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x₀ : E) (i : ℕ) :
    ∃ (bound : E → ℝ), Integrable bound volume ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ y : E,
        gibbsWeight (proxEnergy f lam x₀) δ y * Real.exp ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫ *
          ‖(δ * lam)⁻¹ • (y - x₀)‖ ^ i * (1 + ‖y‖) ≤ bound y := by
  obtain ⟨hκ, hV₀_prop, hV₀_lsc, hV₀_sc, _⟩ :=
    proxEnergy_scaled_props hprop hlsc hwc hint hδ hlam hrho x₀
  set κ : ℝ := δ⁻¹ * (lam⁻¹ - ρ)
  let V₀ : E → EReal := fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x₀ z
  obtain ⟨C, _, hC⟩ :=
    MeasureTheory.exists_gaussian_envelope_erealNegExp hκ hV₀_sc hV₀_lsc hV₀_prop.ne_bot hV₀_prop.2
  set b : ℝ := (δ * lam)⁻¹
  have hb_pos : 0 < b := inv_pos.mpr (mul_pos hδ hlam)
  set M₀ : ℝ := C * Real.exp (b * ‖x₀‖ + 2 * b ^ 2 / κ) * (b * (1 + ‖x₀‖)) ^ i * 2 ^ (i + 1)
  refine ⟨fun y ↦ M₀ * ((1 + ‖y‖ ^ (i + 1)) * Real.exp (-(κ / 8) * ‖y‖ ^ 2)), ?_, ?_⟩
  · have h0 := integrable_norm_pow_mul_exp_neg_sq (E := E) (by positivity : 0 < κ / 8) 0
    have h1 := integrable_norm_pow_mul_exp_neg_sq (E := E) (by positivity : 0 < κ / 8) (i + 1)
    simp only [pow_zero, one_mul] at h0
    exact ((h0.add h1).congr (.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)).const_mul M₀
  · intro x hx y
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hw₀ : gibbsWeight (proxEnergy f lam x₀) δ y ≤ C * Real.exp (-(κ / 4) * ‖y‖ ^ 2) := by
      simpa [gibbsWeight_apply, V₀] using hC y
    have hinner : ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫ ≤ b * ‖y‖ + b * ‖x₀‖ := by
      calc ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫ = b * ⟪y - x₀, x - x₀⟫ := real_inner_smul_left _ _ _
        _ ≤ b * (‖y - x₀‖ * ‖x - x₀‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hb_pos.le
        _ ≤ b * ((‖y‖ + ‖x₀‖) * 1) := by gcongr; exact norm_sub_le y x₀
        _ = b * ‖y‖ + b * ‖x₀‖ := by ring
    have hcomp : b * ‖y‖ ≤ (κ / 8) * ‖y‖ ^ 2 + 2 * b ^ 2 / κ := by
      have hsq : 0 ≤ (κ / 8) * (‖y‖ - 4 * b / κ) ^ 2 := by positivity
      have hid : (κ / 8) * (‖y‖ - 4 * b / κ) ^ 2 =
          (κ / 8) * ‖y‖ ^ 2 - b * ‖y‖ + 2 * b ^ 2 / κ := by field_simp [hκ.ne']; ring
      linarith
    have hexp_prod : gibbsWeight (proxEnergy f lam x₀) δ y *
        Real.exp ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫ ≤
        (C * Real.exp (b * ‖x₀‖ + 2 * b ^ 2 / κ)) * Real.exp (-(κ / 8) * ‖y‖ ^ 2) := by
      calc gibbsWeight (proxEnergy f lam x₀) δ y * Real.exp ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫
          ≤ (C * Real.exp (-(κ / 4) * ‖y‖ ^ 2)) * Real.exp (b * ‖y‖ + b * ‖x₀‖) := by gcongr
        _ = C * Real.exp (-(κ / 4) * ‖y‖ ^ 2 + (b * ‖y‖ + b * ‖x₀‖)) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ C * Real.exp ((b * ‖x₀‖ + 2 * b ^ 2 / κ) + -(κ / 8) * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = (C * Real.exp (b * ‖x₀‖ + 2 * b ^ 2 / κ)) * Real.exp (-(κ / 8) * ‖y‖ ^ 2) := by
            rw [Real.exp_add, mul_assoc]
    have hnorm_u : ‖(δ * lam)⁻¹ • (y - x₀)‖ ≤ b * (1 + ‖x₀‖) * (1 + ‖y‖) := by
      rw [norm_smul, Real.norm_of_nonneg hb_pos.le]
      have hsub : ‖y - x₀‖ ≤ (1 + ‖x₀‖) * (1 + ‖y‖) := by
        have := norm_sub_le y x₀; nlinarith [norm_nonneg y, norm_nonneg x₀]
      calc b * ‖y - x₀‖ ≤ b * ((1 + ‖x₀‖) * (1 + ‖y‖)) := mul_le_mul_of_nonneg_left hsub hb_pos.le
        _ = b * (1 + ‖x₀‖) * (1 + ‖y‖) := by ring
    have hpow_u : ‖(δ * lam)⁻¹ • (y - x₀)‖ ^ i * (1 + ‖y‖) ≤
        (b * (1 + ‖x₀‖)) ^ i * 2 ^ (i + 1) * (1 + ‖y‖ ^ (i + 1)) := by
      have h3 : (1 + ‖y‖) ^ (i + 1) ≤ 2 ^ (i + 1) * (1 + ‖y‖ ^ (i + 1)) := by
        simpa using add_pow_le_two_pow zero_le_one (norm_nonneg y) (i + 1)
      calc ‖(δ * lam)⁻¹ • (y - x₀)‖ ^ i * (1 + ‖y‖)
          ≤ (b * (1 + ‖x₀‖) * (1 + ‖y‖)) ^ i * (1 + ‖y‖) := by gcongr
        _ = (b * (1 + ‖x₀‖)) ^ i * (1 + ‖y‖) ^ (i + 1) := by rw [mul_pow, pow_succ]; ring
        _ ≤ (b * (1 + ‖x₀‖)) ^ i * (2 ^ (i + 1) * (1 + ‖y‖ ^ (i + 1))) := by gcongr
        _ = (b * (1 + ‖x₀‖)) ^ i * 2 ^ (i + 1) * (1 + ‖y‖ ^ (i + 1)) := by ring
    calc gibbsWeight (proxEnergy f lam x₀) δ y * Real.exp ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫ *
          ‖(δ * lam)⁻¹ • (y - x₀)‖ ^ i * (1 + ‖y‖)
        ≤ (C * Real.exp (b * ‖x₀‖ + 2 * b ^ 2 / κ)) * Real.exp (-(κ / 8) * ‖y‖ ^ 2) *
            (‖(δ * lam)⁻¹ • (y - x₀)‖ ^ i * (1 + ‖y‖)) := by
          rw [mul_assoc _ (‖_‖ ^ i)]; exact mul_le_mul_of_nonneg_right hexp_prod (by positivity)
      _ ≤ (C * Real.exp (b * ‖x₀‖ + 2 * b ^ 2 / κ)) * Real.exp (-(κ / 8) * ‖y‖ ^ 2) *
            ((b * (1 + ‖x₀‖)) ^ i * 2 ^ (i + 1) * (1 + ‖y‖ ^ (i + 1))) := by gcongr
      _ = M₀ * ((1 + ‖y‖ ^ (i + 1)) * Real.exp (-(κ / 8) * ‖y‖ ^ 2)) := by dsimp only [M₀]; ring

private noncomputable def expInnerSeries {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (u x₀ : E) (v : G) (x : E) :
    FormalMultilinearSeries ℝ E G :=
  fun i ↦ Real.exp ⟪u, x - x₀⟫ •
    ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ i ℝ).compContinuousLinearMap
      (fun _ ↦ innerSL ℝ u)).smulRight v

private lemma hasFTaylorSeriesUpTo_expInnerSeries {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (u x₀ : E) (v : G) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun x ↦ Real.exp ⟪u, x - x₀⟫ • v)
      (expInnerSeries u x₀ v) := by
  constructor
  · intro x
    rw [ContinuousMultilinearMap.curry0_apply]
    simp [expInnerSeries, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  · intro m _ x
    set C : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) G :=
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ m ℝ).compContinuousLinearMap
        (fun _ ↦ innerSL ℝ u)).smulRight v
    have hlin : HasFDerivAt (fun y : E ↦ ⟪u, y - x₀⟫) (innerSL ℝ u) x := by
      have h1 : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const x₀
      simpa [Function.comp_def] using (innerSL ℝ u).hasFDerivAt.comp x h1
    have hexp : HasFDerivAt (fun y : E ↦ Real.exp ⟪u, y - x₀⟫)
        (Real.exp ⟪u, x - x₀⟫ • innerSL ℝ u) x :=
      hlin.exp
    have hsmul := hexp.smul_const C
    refine hsmul.congr_fderiv ?_
    ext w p
    simp only [expInnerSeries, ContinuousLinearMap.smulRight_apply,
      ContinuousMultilinearMap.curryLeft_apply, smul_apply,
      ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, innerSL_apply_apply, C, List.prod_ofFn]
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  · intro m _
    set C : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) G :=
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ m ℝ).compContinuousLinearMap
        (fun _ ↦ innerSL ℝ u)).smulRight v
    change Continuous fun x : E ↦ Real.exp ⟪u, x - x₀⟫ • C
    fun_prop

private lemma norm_expInnerSeries_le {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (u x₀ : E) (v : G) (x : E) (i : ℕ) :
    ‖expInnerSeries u x₀ v x i‖ ≤ Real.exp ⟪u, x - x₀⟫ * ‖u‖ ^ i * ‖v‖ := by
  rw [expInnerSeries, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    ContinuousMultilinearMap.norm_smulRight]
  have hle : ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℝ i ℝ).compContinuousLinearMap
      (fun _ ↦ innerSL ℝ u)‖ ≤ ‖u‖ ^ i := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, innerSL_apply_apply,
      List.prod_ofFn, Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ j : Fin i, |⟪u, m j⟫|
        ≤ ∏ j : Fin i, (‖u‖ * ‖m j‖) := by
          gcongr with j _
          exact abs_real_inner_le_norm u (m j)
      _ = ‖u‖ ^ i * ∏ j : Fin i, ‖m j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  calc Real.exp ⟪u, x - x₀⟫ *
        (‖(ContinuousMultilinearMap.mkPiAlgebraFin ℝ i ℝ).compContinuousLinearMap
          (fun _ ↦ innerSL ℝ u)‖ * ‖v‖)
      ≤ Real.exp ⟪u, x - x₀⟫ * (‖u‖ ^ i * ‖v‖) := by gcongr
    _ = Real.exp ⟪u, x - x₀⟫ * ‖u‖ ^ i * ‖v‖ := by ring

private lemma measurable_expInnerSeries {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {w : E → ℝ} (hw : Measurable w)
    {g : E → G} (hg : Continuous g) {u : E → E} (hu : Continuous u) (x x₀ : E) (i : ℕ) :
    AEStronglyMeasurable (fun y : E ↦ w y • expInnerSeries (u y) x₀ (g y) x i) volume := by
  have h1 : Measurable (fun y : E ↦ w y * Real.exp ⟪u y, x - x₀⟫) :=
    hw.mul (Real.continuous_exp.comp (hu.inner continuous_const)).measurable
  have h2 : Continuous (fun y : E ↦
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ i ℝ).compContinuousLinearMap
        (fun _ ↦ innerSL ℝ (u y))).smulRight (g y)) := by
    let F1 : E → (Fin i → (E →L[ℝ] ℝ)) := fun y _ ↦ innerSL ℝ (u y)
    have hF1 : Continuous F1 := continuous_pi fun _ ↦ (innerSL ℝ).continuous.comp hu
    have hM : Continuous (fun y : E ↦
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ i ℝ).compContinuousLinearMap
          (fun _ ↦ innerSL ℝ (u y))) :=
      (ContinuousMultilinearMap.compContinuousLinearMapLRight
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ i ℝ)).cont.comp hF1
    exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin i ↦ E) G).continuous₂.comp₂ hM hg
  have heq : (fun y : E ↦ w y • expInnerSeries (u y) x₀ (g y) x i) =
      fun y ↦ (w y * Real.exp ⟪u y, x - x₀⟫) •
        ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ i ℝ).compContinuousLinearMap
          (fun _ ↦ innerSL ℝ (u y))).smulRight (g y) := by
    ext y m
    simp [expInnerSeries, smul_smul]
  rw [heq]
  exact (h1.stronglyMeasurable.smul h2.stronglyMeasurable).aestronglyMeasurable

end GaussianTaylorHelpers

/-! ### Smoothness (`C^∞`) and Tweedie's formula -/

section SmoothnessAndTweedie

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_gibbsWeight_proxEnergy {δ lam : ℝ} {f : E → EReal}
    (hlsc : LowerSemicontinuous f) (hδ : 0 < δ) (x₀ : E) :
    Measurable (gibbsWeight (proxEnergy f lam x₀) δ) := by
  have hlsc_mul := lowerSemicontinuous_coe_mul_pos (inv_pos.mpr hδ)
    (lowerSemicontinuous_proxEnergy hlsc lam x₀)
  exact (EReal.exp_monotone.measurable.comp
    (continuous_neg.measurable.comp hlsc_mul.measurable)).ennreal_toReal

private lemma contDiff_integral_tilt_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) {g : E → G} (hg : Continuous g)
    (hg_le : ∀ y : E, ‖g y‖ ≤ 1 + ‖y‖) (x₀ : E) :
    ContDiffAt ℝ ∞ (fun x ↦ ∫ y, (gibbsWeight (proxEnergy f lam x₀) δ y *
      Real.exp ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫) • g y ∂volume) x₀ := by
  let w₀ : E → ℝ := gibbsWeight (proxEnergy f lam x₀) δ
  have hw₀_meas : Measurable w₀ := measurable_gibbsWeight_proxEnergy hlsc hδ x₀
  let u : E → E := fun y ↦ (δ * lam)⁻¹ • (y - x₀)
  have hu : Continuous u := continuous_const.smul (continuous_id.sub continuous_const)
  let F : E → E → G := fun x y ↦ (w₀ y * Real.exp ⟪u y, x - x₀⟫) • g y
  let p : E → E → FormalMultilinearSeries ℝ E G :=
    fun x y i ↦ w₀ y • expInnerSeries (u y) x₀ (g y) x i
  have hbound : ∀ i : ℕ, ∃ b : E → ℝ, Integrable b volume ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ y : E, ‖p x y i‖ ≤ b y := fun i ↦ by
    obtain ⟨b, hb_int, hb⟩ := integrable_tilt_envelope hprop hlsc hwc hint hδ hlam hrho x₀ i
    refine ⟨b, hb_int, fun x hx y ↦ ?_⟩
    dsimp only [p]
    rw [norm_smul, Real.norm_of_nonneg (gibbsWeight_nonneg _ _ _)]
    have h1 := norm_expInnerSeries_le (u y) x₀ (g y) x i
    have h2 : w₀ y * ‖expInnerSeries (u y) x₀ (g y) x i‖ ≤
        w₀ y * (Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ ^ i * ‖g y‖) :=
      mul_le_mul_of_nonneg_left h1 (gibbsWeight_nonneg _ _ _)
    have h3 : w₀ y * (Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ ^ i * ‖g y‖) ≤
        w₀ y * Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ ^ i * (1 + ‖y‖) := by
      have hexp_nn : 0 ≤ Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ ^ i := by positivity
      calc w₀ y * (Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ ^ i * ‖g y‖)
          ≤ w₀ y * (Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ ^ i * (1 + ‖y‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_le y) hexp_nn)
              (gibbsWeight_nonneg _ _ _)
        _ = w₀ y * Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ ^ i * (1 + ‖y‖) := by ring
    exact h2.trans (h3.trans (hb x hx y))
  choose bound hbound_int hbound_le using hbound
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume) (𝕜 := ℝ)
    (n := ((⊤ : ℕ∞) : ℕ∞ω)) (s := Metric.ball x₀ 1) (F := F) (p := p) (bound := bound)
    Metric.isOpen_ball
    (fun x _ i _ ↦ measurable_expInnerSeries hw₀_meas hg hu x x₀ i)
    (.of_forall fun y x hx i _ ↦ hbound_le i x hx y)
    (fun i _ ↦ hbound_int i)
    (.of_forall fun y ↦ by
      have h_single := (hasFTaylorSeriesUpTo_expInnerSeries (u y) x₀ (g y)).hasFTaylorSeriesUpToOn
        (Metric.ball x₀ 1)
      let L : G →L[ℝ] G := (w₀ y : ℝ) • ContinuousLinearMap.id ℝ G
      have h_smul := h_single.continuousLinearMap_comp L
      have hfun_eq : L ∘ (fun x ↦ Real.exp ⟪u y, x - x₀⟫ • g y) = fun x ↦ F x y := by
        ext x; simp [L, F, smul_smul]
      have hser_eq : (fun x k ↦ L.compContinuousMultilinearMap
          (expInnerSeries (u y) x₀ (g y) x k)) = fun x ↦ p x y := by
        ext x k m; simp [L, p]
      rwa [hfun_eq, hser_eq] at h_smul)
  have hcont : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ ∫ y, F x y ∂volume) (Metric.ball x₀ 1) :=
    htaylor.contDiffOn
  have hcontAt : ContDiffAt ℝ ∞ (fun x ↦ ∫ y, F x y ∂volume) x₀ :=
    hcont.contDiffAt (Metric.ball_mem_nhds x₀ one_pos)
  simpa only [F, w₀, u] using hcontAt

private lemma integral_gibbsWeight_smul_eq_tilt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (f : E → EReal) (g : E → G) (x₀ : E) :
    (fun x ↦ ∫ y, gibbsWeight (proxEnergy f lam x) δ y • g y ∂volume) =
      fun x ↦ Real.exp (-‖x - x₀‖ ^ 2 / (2 * (δ * lam))) •
        ∫ y, (gibbsWeight (proxEnergy f lam x₀) δ y *
          Real.exp ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫) • g y ∂volume := by
  ext x
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_smul, gibbsWeight_proxEnergy_tilt f hδ hlam x x₀ y]
  ring_nf

private lemma contDiff_proxMoment {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) {g : E → G} (hg : Continuous g)
    (hg_le : ∀ y : E, ‖g y‖ ≤ 1 + ‖y‖) :
    ContDiff ℝ ∞ (fun x ↦ ∫ y, gibbsWeight (proxEnergy f lam x) δ y • g y ∂volume) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  rw [integral_gibbsWeight_smul_eq_tilt hδ hlam f g x₀]
  have hint_cd := contDiff_integral_tilt_smul hprop hlsc hwc hint hδ hlam hrho hg hg_le x₀
  have hquad_cd : ContDiffAt ℝ ∞ (fun x : E ↦ Real.exp (-‖x - x₀‖ ^ 2 / (2 * (δ * lam)))) x₀ := by
    have h1 : ContDiff ℝ ∞ (fun x : E ↦ -‖x - x₀‖ ^ 2 / (2 * (δ * lam))) :=
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg).div_const _
    exact h1.exp.contDiffAt
  exact hquad_cd.smul hint_cd

/-- The partition function `x ↦ proxPartitionZ f δ lam x` is `C^∞` on `E`. -/
theorem contDiff_proxPartitionZ {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    ContDiff ℝ ∞ (proxPartitionZ f δ lam) := by
  have heq : proxPartitionZ f δ lam =
      fun x ↦ ∫ y, gibbsWeight (proxEnergy f lam x) δ y • (1 : ℝ) ∂volume := by
    ext x; simp [proxPartitionZ_apply, gibbsPartition_def]
  rw [heq]
  exact contDiff_proxMoment hprop hlsc hwc hint hδ hlam hrho
    (g := fun _ : E ↦ (1 : ℝ)) continuous_const (fun y ↦ by simp [norm_nonneg y])

/-- The numerator vector integral `x ↦ proxNumeratorN f δ lam x` is `C^∞` on `E`. -/
theorem contDiff_proxNumeratorN {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    ContDiff ℝ ∞ (proxNumeratorN f δ lam) :=
  contDiff_proxMoment hprop hlsc hwc hint hδ hlam hrho
    (g := fun y : E ↦ y) continuous_id (fun y ↦ by linarith)

/-- The barycentric proximal estimator `x ↦ proxEstimator f δ lam x` is `C^∞` on `E`. -/
theorem contDiff_proxEstimator {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    ContDiff ℝ ∞ (proxEstimator f δ lam) := by
  have heq : proxEstimator f δ lam =
      fun x ↦ (proxPartitionZ f δ lam x)⁻¹ • proxNumeratorN f δ lam x :=
    funext fun x ↦ proxEstimator_eq_inv_proxPartitionZ_smul_proxNumeratorN f hδ hlam x
  rw [heq]
  have hZ := contDiff_proxPartitionZ hprop hlsc hwc hint hδ hlam hrho
  have hN := contDiff_proxNumeratorN hprop hlsc hwc hint hδ hlam hrho
  have hZ_inv : ContDiff ℝ ∞ (fun x ↦ (proxPartitionZ f δ lam x)⁻¹) :=
    hZ.inv fun x ↦ (proxPartitionZ_pos hprop hlsc hwc hint hδ hlam hrho x).ne'
  exact hZ_inv.smul hN

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma innerSL_opNorm_le (u : E) : ‖innerSL ℝ u‖ ≤ ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ by
    rw [innerSL_apply_apply]
    exact abs_real_inner_le_norm u v

private lemma hasFDerivAt_integral_tilt_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) {g : E → G} (hg : Continuous g)
    (hg_le : ∀ y : E, ‖g y‖ ≤ 1 + ‖y‖) (x₀ : E) :
    Integrable (fun y : E ↦
      (innerSL ℝ ((δ * lam)⁻¹ • (y - x₀))).smulRight (gibbsWeight (proxEnergy f lam x₀) δ y • g y))
      volume ∧
    HasFDerivAt (fun x ↦ ∫ y, (gibbsWeight (proxEnergy f lam x₀) δ y *
        Real.exp ⟪(δ * lam)⁻¹ • (y - x₀), x - x₀⟫) • g y ∂volume)
      (∫ y, (innerSL ℝ ((δ * lam)⁻¹ • (y - x₀))).smulRight
        (gibbsWeight (proxEnergy f lam x₀) δ y • g y) ∂volume) x₀ := by
  let w₀ : E → ℝ := gibbsWeight (proxEnergy f lam x₀) δ
  have hw₀_meas : Measurable w₀ := measurable_gibbsWeight_proxEnergy hlsc hδ x₀
  let u : E → E := fun y ↦ (δ * lam)⁻¹ • (y - x₀)
  have hu : Continuous u := continuous_const.smul (continuous_id.sub continuous_const)
  let F : E → E → G := fun x y ↦ (w₀ y * Real.exp ⟪u y, x - x₀⟫) • g y
  let F' : E → E → (E →L[ℝ] G) := fun x y ↦
    (Real.exp ⟪u y, x - x₀⟫ • innerSL ℝ (u y)).smulRight (w₀ y • g y)
  obtain ⟨bound0, hb0_int, hb0⟩ :=
    integrable_tilt_envelope hprop hlsc hwc hint hδ hlam hrho x₀ 0
  obtain ⟨bound1, hb1_int, hb1⟩ :=
    integrable_tilt_envelope hprop hlsc hwc hint hδ hlam hrho x₀ 1
  have hF_meas : ∀ x : E, AEStronglyMeasurable (F x) volume := fun x ↦ by
    have hsc : Measurable (fun y ↦ w₀ y * Real.exp ⟪u y, x - x₀⟫) :=
      hw₀_meas.mul (Real.continuous_exp.comp (hu.inner continuous_const)).measurable
    exact (hsc.stronglyMeasurable.smul hg.stronglyMeasurable).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    refine hb0_int.mono' (hF_meas x₀) (.of_forall fun y ↦ ?_)
    have h0 := hb0 x₀ (Metric.mem_ball_self one_pos) y
    simp only [sub_self, inner_zero_right, Real.exp_zero, mul_one, pow_zero] at h0
    dsimp only [F]
    rw [sub_self, inner_zero_right, Real.exp_zero, mul_one, norm_smul,
      Real.norm_of_nonneg (gibbsWeight_nonneg _ _ _)]
    exact (mul_le_mul_of_nonneg_left (hg_le y) (gibbsWeight_nonneg _ _ _)).trans h0
  have hF'_meas : ∀ x : E, AEStronglyMeasurable (F' x) volume := fun x ↦ by
    have hcont : Continuous (fun y : E ↦ (innerSL ℝ (u y)).smulRight (g y)) :=
      (ContinuousLinearMap.smulRightL ℝ E G).continuous₂.comp₂
        ((innerSL ℝ).continuous.comp hu) hg
    have hsc : Measurable (fun y ↦ w₀ y * Real.exp ⟪u y, x - x₀⟫) :=
      hw₀_meas.mul (Real.continuous_exp.comp (hu.inner continuous_const)).measurable
    have heq : F' x = fun y ↦ (w₀ y * Real.exp ⟪u y, x - x₀⟫) •
        ((innerSL ℝ (u y)).smulRight (g y)) := by
      ext y v
      simp only [F', ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply]
      rw [smul_smul, smul_smul]; congr 1; ring
    rw [heq]
    exact (hsc.stronglyMeasurable.smul hcont.stronglyMeasurable).aestronglyMeasurable
  have hF'_le : ∀ x ∈ Metric.ball x₀ 1, ∀ y : E, ‖F' x y‖ ≤ bound1 y := fun x hx y ↦ by
    dsimp only [F']
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul,
      Real.norm_of_nonneg (gibbsWeight_nonneg _ _ _)]
    have h1 := hb1 x hx y
    rw [pow_one] at h1
    have hw₀_nn : 0 ≤ w₀ y := gibbsWeight_nonneg _ _ _
    have hexp_nn : 0 ≤ Real.exp ⟪u y, x - x₀⟫ := (Real.exp_pos _).le
    have hstep1 : Real.exp ⟪u y, x - x₀⟫ * ‖innerSL ℝ (u y)‖ * (w₀ y * ‖g y‖) ≤
        Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ * (w₀ y * (1 + ‖y‖)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (innerSL_opNorm_le (u y)) hexp_nn)
        (mul_le_mul_of_nonneg_left (hg_le y) hw₀_nn)
        (mul_nonneg hw₀_nn (norm_nonneg (g y)))
        (mul_nonneg hexp_nn (norm_nonneg (u y)))
    calc Real.exp ⟪u y, x - x₀⟫ * ‖innerSL ℝ (u y)‖ * (w₀ y * ‖g y‖)
        ≤ Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ * (w₀ y * (1 + ‖y‖)) := hstep1
      _ = w₀ y * Real.exp ⟪u y, x - x₀⟫ * ‖u y‖ * (1 + ‖y‖) := by ring
      _ ≤ bound1 y := h1
  have hF'_int : Integrable (F' x₀) volume :=
    hb1_int.mono' (hF'_meas x₀) (.of_forall (hF'_le x₀ (Metric.mem_ball_self one_pos)))
  have hdiff : ∀ (y : E), ∀ x ∈ Metric.ball x₀ 1, HasFDerivAt (fun z ↦ F z y) (F' x y) x := by
    intro y x _
    have hlin : HasFDerivAt (fun z : E ↦ ⟪u y, z - x₀⟫) (innerSL ℝ (u y)) x := by
      simpa [Function.comp_def] using
        (innerSL ℝ (u y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
    have h1 := (hlin.exp.const_mul (w₀ y)).smul_const (g y)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, smul_eq_mul, smul_smul]
    congr 1; ring
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := F) (F' := F') (bound := bound1) (Metric.ball_mem_nhds x₀ one_pos)
    (.of_forall hF_meas) hF_int (hF'_meas x₀) (.of_forall fun y x hx ↦ hF'_le x hx y)
    hb1_int (.of_forall hdiff)
  have hF'₀ : F' x₀ = fun y ↦ (innerSL ℝ (u y)).smulRight (w₀ y • g y) := by
    ext y v; simp [F']
  rw [hF'₀] at hF'_int hres
  exact ⟨hF'_int, hres⟩

private lemma integrable_gibbsWeight_proxEnergy_mul_norm {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x₀ : E) :
    Integrable (fun y : E ↦ gibbsWeight (proxEnergy f lam x₀) δ y * (1 + ‖y‖)) volume := by
  obtain ⟨b, hb_int, hb⟩ := integrable_tilt_envelope hprop hlsc hwc hint hδ hlam hrho x₀ 0
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ gibbsWeight (proxEnergy f lam x₀) δ y * (1 + ‖y‖)) volume :=
    ((measurable_gibbsWeight_proxEnergy hlsc hδ x₀).mul (by fun_prop)).aestronglyMeasurable
  refine hb_int.mono' hmeas (.of_forall fun y ↦ ?_)
  have h0 := hb x₀ (Metric.mem_ball_self one_pos) y
  simp only [sub_self, inner_zero_right, Real.exp_zero, mul_one, pow_zero] at h0
  rw [Real.norm_of_nonneg (mul_nonneg (gibbsWeight_nonneg _ _ _) (by linarith [norm_nonneg y]))]
  exact h0

private lemma integrable_gibbsWeight_proxEnergy {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x₀ : E) :
    Integrable (gibbsWeight (proxEnergy f lam x₀) δ) volume := by
  have hw_mul := integrable_gibbsWeight_proxEnergy_mul_norm hprop hlsc hwc hint hδ hlam hrho x₀
  refine hw_mul.mono' (measurable_gibbsWeight_proxEnergy hlsc hδ x₀).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gibbsWeight_nonneg _ _ _)]
  exact le_mul_of_one_le_right (gibbsWeight_nonneg _ _ _) (by linarith [norm_nonneg y])

private lemma integrable_gibbsWeight_proxEnergy_smul_id {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x₀ : E) :
    Integrable (fun y : E ↦ gibbsWeight (proxEnergy f lam x₀) δ y • y) volume := by
  have hw_mul := integrable_gibbsWeight_proxEnergy_mul_norm hprop hlsc hwc hint hδ hlam hrho x₀
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ gibbsWeight (proxEnergy f lam x₀) δ y • y) volume :=
    ((measurable_gibbsWeight_proxEnergy hlsc hδ x₀).stronglyMeasurable.smul
      continuous_id.stronglyMeasurable).aestronglyMeasurable
  refine hw_mul.mono' hmeas (.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (gibbsWeight_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (by linarith) (gibbsWeight_nonneg _ _ _)

private lemma hasFDerivAt_proxMoment {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) {g : E → G} (hg : Continuous g)
    (hg_le : ∀ y : E, ‖g y‖ ≤ 1 + ‖y‖) (x₀ : E) :
    Integrable (fun y : E ↦
      (innerSL ℝ ((δ * lam)⁻¹ • (y - x₀))).smulRight (gibbsWeight (proxEnergy f lam x₀) δ y • g y))
      volume ∧
    HasFDerivAt (fun x ↦ ∫ y, gibbsWeight (proxEnergy f lam x) δ y • g y ∂volume)
      (∫ y, (innerSL ℝ ((δ * lam)⁻¹ • (y - x₀))).smulRight
        (gibbsWeight (proxEnergy f lam x₀) δ y • g y) ∂volume) x₀ := by
  rw [integral_gibbsWeight_smul_eq_tilt hδ hlam f g x₀]
  obtain ⟨hF'_int, hI_deriv⟩ :=
    hasFDerivAt_integral_tilt_smul (G := G) hprop hlsc hwc hint hδ hlam hrho hg hg_le x₀
  have hquad_deriv :
      HasFDerivAt (fun x : E ↦ Real.exp (-‖x - x₀‖ ^ 2 / (2 * (δ * lam)))) (0 : E →L[ℝ] ℝ) x₀ := by
    have h1 := ((TauCeti.hasFDerivAt_norm_sq_sub (F := E) x₀ x₀).const_mul (-(2 * (δ * lam))⁻¹)).exp
    have h2 : HasFDerivAt (fun x : E ↦ Real.exp (-(2 * (δ * lam))⁻¹ * ‖x - x₀‖ ^ 2))
        (0 : E →L[ℝ] ℝ) x₀ :=
      h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    exact h2.congr_of_eventuallyEq (.of_forall fun x ↦ by dsimp only; congr 1; ring)
  refine ⟨hF'_int, (hquad_deriv.smul hI_deriv).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)⟩
  simp

private lemma hasFDerivAt_proxPartitionZ {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x₀ : E) :
    HasFDerivAt (proxPartitionZ f δ lam)
      (innerSL ℝ ((δ * lam)⁻¹ • (proxNumeratorN f δ lam x₀ - proxPartitionZ f δ lam x₀ • x₀)))
      x₀ := by
  obtain ⟨hF'_int, hI_deriv⟩ :=
    hasFDerivAt_proxMoment (G := ℝ) hprop hlsc hwc hint hδ hlam hrho
      (g := fun _ : E ↦ (1 : ℝ)) continuous_const (fun y ↦ by simp [norm_nonneg y]) x₀
  have heq : proxPartitionZ f δ lam =
      fun x ↦ ∫ y, gibbsWeight (proxEnergy f lam x) δ y • (1 : ℝ) ∂volume := by
    ext x; simp [proxPartitionZ_apply, gibbsPartition_def]
  rw [heq]
  refine hI_deriv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [ContinuousLinearMap.integral_apply hF'_int v, innerSL_apply_apply]
  have hw_int := integrable_gibbsWeight_proxEnergy hprop hlsc hwc hint hδ hlam hrho x₀
  have hwy_int := integrable_gibbsWeight_proxEnergy_smul_id hprop hlsc hwc hint hδ hlam hrho x₀
  have hpt : ∀ y : E,
      ((innerSL ℝ ((δ * lam)⁻¹ • (y - x₀))).smulRight
        (gibbsWeight (proxEnergy f lam x₀) δ y • (1 : ℝ))) v =
      (δ * lam)⁻¹ * (innerSL ℝ v (gibbsWeight (proxEnergy f lam x₀) δ y • y) -
        innerSL ℝ v (gibbsWeight (proxEnergy f lam x₀) δ y • x₀)) := fun y ↦ by
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, mul_one,
      real_inner_smul_left, inner_sub_left, real_inner_comm _ v]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub ((innerSL ℝ v).integrable_comp hwy_int)
    ((innerSL ℝ v).integrable_comp (hw_int.smul_const x₀)),
    (innerSL ℝ v).integral_comp_comm hwy_int,
    (innerSL ℝ v).integral_comp_comm (hw_int.smul_const x₀),
    integral_smul_const, innerSL_apply_apply, innerSL_apply_apply,
    ← proxNumeratorN_apply, ← gibbsPartition_def, ← proxPartitionZ_apply,
    real_inner_smul_left, inner_sub_left, real_inner_comm v _, real_inner_comm v _]
  simp only [smul_eq_mul, mul_one]
  rw [← gibbsPartition_def, ← proxPartitionZ_apply]

private lemma hasFDerivAt_proxNumeratorN {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x₀ : E) :
    Integrable (fun y : E ↦
      (innerSL ℝ ((δ * lam)⁻¹ • (y - x₀))).smulRight
        (gibbsWeight (proxEnergy f lam x₀) δ y • y)) volume ∧
    HasFDerivAt (proxNumeratorN f δ lam)
      (∫ y, (innerSL ℝ ((δ * lam)⁻¹ • (y - x₀))).smulRight
        (gibbsWeight (proxEnergy f lam x₀) δ y • y) ∂volume) x₀ :=
  hasFDerivAt_proxMoment (G := E) hprop hlsc hwc hint hδ hlam hrho
    (g := fun y : E ↦ y) continuous_id (fun y ↦ by linarith) x₀

/-- Tweedie's formula: the log-partition function `x ↦ log Z_δ(x)` has gradient
`(δ * lam)⁻¹ • (m_δ(x; f) - x)`. -/
theorem hasGradientAt_log_proxPartitionZ {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    HasGradientAt (fun z ↦ Real.log (proxPartitionZ f δ lam z))
      ((δ * lam)⁻¹ • (proxEstimator f δ lam x - x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hZ_pos : 0 < proxPartitionZ f δ lam x :=
    proxPartitionZ_pos hprop hlsc hwc hint hδ hlam hrho x
  have hZ_deriv := hasFDerivAt_proxPartitionZ hprop hlsc hwc hint hδ hlam hrho x
  have hlog := hZ_deriv.log hZ_pos.ne'
  refine hlog.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  rw [proxEstimator_eq_inv_proxPartitionZ_smul_proxNumeratorN f hδ hlam x,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left]
  field_simp [hZ_pos.ne']

/-- Tweedie's formula in explicit gradient form:
`m_δ(x; f) = x + (δ * lam) • gradient (fun z ↦ Real.log (proxPartitionZ f δ lam z)) x`. -/
theorem proxEstimator_eq_add_smul_gradient_log_proxPartitionZ {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    proxEstimator f δ lam x =
      x + (δ * lam) • gradient (fun z ↦ Real.log (proxPartitionZ f δ lam z)) x := by
  have hg := hasGradientAt_log_proxPartitionZ hprop hlsc hwc hint hδ hlam hrho x
  rw [hg.gradient, smul_smul, mul_inv_cancel₀ (mul_pos hδ hlam).ne', one_smul, add_sub_cancel]

/-- The potential `Φ(x) = (1 / 2) * ‖x‖² + (δ * lam) * log Z_δ(x)` has gradient `m_δ(x; f)`. -/
theorem hasGradientAt_proxPotentialPhi {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    HasGradientAt (proxPotentialPhi f δ lam) (proxEstimator f δ lam x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hquad : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    simp only [id_eq, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hlog := (hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_log_proxPartitionZ hprop hlsc hwc hint hδ hlam hrho x)).const_mul (δ * lam)
  have hsum := hquad.add hlog
  have hphi_eq : proxPotentialPhi f δ lam =
      fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + (δ * lam) * Real.log (proxPartitionZ f δ lam z) :=
    proxPotentialPhi_def f δ lam
  rw [hphi_eq]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [real_inner_smul_left, inner_sub_left]
  have hne : δ * lam ≠ 0 := (mul_pos hδ hlam).ne'
  field_simp [hne]
  ring

end SmoothnessAndTweedie

/-! ### Jacobian covariance representation and Loewner bounds -/

section JacobianAndCovariance

private lemma gibbsMeasure_proxEnergy_props {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    IsProbabilityMeasure (gibbsMeasure (proxEnergy f lam x) δ) ∧
    MemLp (id : E → E) 2 (gibbsMeasure (proxEnergy f lam x) δ) ∧
    (∀ a : E, variance (fun y : E ↦ ⟪a, y⟫) (gibbsMeasure (proxEnergy f lam x) δ) ≤
      ‖a‖ ^ 2 / (δ⁻¹ * (lam⁻¹ - ρ))) := by
  obtain ⟨hκ, hV_prop, hV_lsc, hV_sc, hZ⟩ :=
    proxEnergy_scaled_props hprop hlsc hwc hint hδ hlam hrho x
  rw [gibbsMeasure_eq_logConcaveERealMeasure]
  exact ⟨MeasureTheory.isProbabilityMeasure_logConcaveERealMeasure hκ hV_sc hV_lsc hV_prop.ne_bot
      hZ, MeasureTheory.memLp_id_two_logConcaveERealMeasure hκ hV_sc hV_lsc hV_prop.ne_bot hZ,
    variance_inner_logConcaveERealMeasure_le_of_strongConvex hκ hV_prop hV_lsc hV_sc hZ⟩

private lemma integrable_gibbsWeight_proxEnergy_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    Integrable (fun y : E ↦ gibbsWeight (proxEnergy f lam x) δ y * ‖y‖ ^ 2) volume := by
  obtain ⟨b0, hb0_int, hb0⟩ := integrable_tilt_envelope hprop hlsc hwc hint hδ hlam hrho x 0
  obtain ⟨b1, hb1_int, hb1⟩ := integrable_tilt_envelope hprop hlsc hwc hint hδ hlam hrho x 1
  set C : ℝ := max (δ * lam) ‖x‖
  have hC_nn : 0 ≤ C := le_max_of_le_right (norm_nonneg x)
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ gibbsWeight (proxEnergy f lam x) δ y * ‖y‖ ^ 2) volume :=
    ((measurable_gibbsWeight_proxEnergy hlsc hδ x).mul (by fun_prop)).aestronglyMeasurable
  refine ((hb0_int.add hb1_int).const_mul C).mono' hmeas (.of_forall fun y ↦ ?_)
  have hw_nn : 0 ≤ gibbsWeight (proxEnergy f lam x) δ y := gibbsWeight_nonneg _ _ _
  rw [Real.norm_of_nonneg (mul_nonneg hw_nn (sq_nonneg _)), Pi.add_apply]
  have h0 := hb0 x (Metric.mem_ball_self one_pos) y
  have h1 := hb1 x (Metric.mem_ball_self one_pos) y
  simp only [sub_self, inner_zero_right, Real.exp_zero, mul_one, pow_zero, pow_one] at h0 h1
  have hy_bound : ‖y‖ ≤ C * (1 + ‖(δ * lam)⁻¹ • (y - x)‖) := by
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
    have hyx : ‖y - x‖ = (δ * lam) * ‖(δ * lam)⁻¹ • (y - x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hδ hlam).le),
        ← mul_assoc, mul_inv_cancel₀ (mul_pos hδ hlam).ne', one_mul]
    have h1' : δ * lam ≤ C := le_max_left _ _
    have h2' : ‖x‖ ≤ C := le_max_right _ _
    nlinarith [norm_nonneg ((δ * lam)⁻¹ • (y - x))]
  have hsq : ‖y‖ ^ 2 ≤ C * ((1 + ‖y‖) + ‖(δ * lam)⁻¹ • (y - x)‖ * (1 + ‖y‖)) := by
    calc ‖y‖ ^ 2 = ‖y‖ * ‖y‖ := sq ‖y‖
      _ ≤ ‖y‖ * (1 + ‖y‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg y)
      _ ≤ (C * (1 + ‖(δ * lam)⁻¹ • (y - x)‖)) * (1 + ‖y‖) := by gcongr
      _ = C * ((1 + ‖y‖) + ‖(δ * lam)⁻¹ • (y - x)‖ * (1 + ‖y‖)) := by ring
  calc gibbsWeight (proxEnergy f lam x) δ y * ‖y‖ ^ 2
      ≤ gibbsWeight (proxEnergy f lam x) δ y *
          (C * ((1 + ‖y‖) + ‖(δ * lam)⁻¹ • (y - x)‖ * (1 + ‖y‖))) := by gcongr
    _ = C * (gibbsWeight (proxEnergy f lam x) δ y * (1 + ‖y‖) +
          gibbsWeight (proxEnergy f lam x) δ y * ‖(δ * lam)⁻¹ • (y - x)‖ * (1 + ‖y‖)) := by ring
    _ ≤ C * (b0 y + b1 y) := mul_le_mul_of_nonneg_left (add_le_add h0 h1) hC_nn

private lemma integrable_gibbsWeight_proxEnergy_inner_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x v : E) :
    Integrable (fun y : E ↦ gibbsWeight (proxEnergy f lam x) δ y • (⟪v, y⟫ • y)) volume := by
  have hsq := integrable_gibbsWeight_proxEnergy_norm_sq hprop hlsc hwc hint hδ hlam hrho x
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ gibbsWeight (proxEnergy f lam x) δ y • (⟪v, y⟫ • y)) volume :=
    ((measurable_gibbsWeight_proxEnergy hlsc hδ x).stronglyMeasurable.smul
      ((continuous_const.inner continuous_id).smul continuous_id).stronglyMeasurable
    ).aestronglyMeasurable
  refine (hsq.const_mul ‖v‖).mono' hmeas (.of_forall fun y ↦ ?_)
  have hw_nn : 0 ≤ gibbsWeight (proxEnergy f lam x) δ y := gibbsWeight_nonneg _ _ _
  rw [norm_smul, Real.norm_of_nonneg hw_nn, norm_smul, Real.norm_eq_abs]
  calc gibbsWeight (proxEnergy f lam x) δ y * (|⟪v, y⟫| * ‖y‖)
      ≤ gibbsWeight (proxEnergy f lam x) δ y * (‖v‖ * ‖y‖ * ‖y‖) := by
        gcongr; exact abs_real_inner_le_norm v y
    _ = ‖v‖ * (gibbsWeight (proxEnergy f lam x) δ y * ‖y‖ ^ 2) := by ring

/-- Jacobian covariance identity: the Fréchet derivative of `m_δ(·; f)` at `x` in direction `v`
equals `(δ * lam)⁻¹` times `∫ y, ⟪v, y - m_δ(x; f)⟫ • (y - m_δ(x; f)) dσ_δ(y)`. -/
theorem fderiv_proxEstimator_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x v : E) :
    fderiv ℝ (proxEstimator f δ lam) x v =
      (δ * lam)⁻¹ • ∫ y, ⟪v, y - proxEstimator f δ lam x⟫ • (y - proxEstimator f δ lam x)
        ∂(gibbsMeasure (proxEnergy f lam x) δ) := by
  have heq_fun : proxEstimator f δ lam =
      (fun z ↦ (proxPartitionZ f δ lam z)⁻¹) • proxNumeratorN f δ lam :=
    funext fun z ↦ proxEstimator_eq_inv_proxPartitionZ_smul_proxNumeratorN f hδ hlam z
  have hZ_pos : 0 < proxPartitionZ f δ lam x :=
    proxPartitionZ_pos hprop hlsc hwc hint hδ hlam hrho x
  have hZ_deriv := hasFDerivAt_proxPartitionZ hprop hlsc hwc hint hδ hlam hrho x
  have hZ_inv : HasFDerivAt (fun z ↦ (proxPartitionZ f δ lam z)⁻¹)
      (-(proxPartitionZ f δ lam x ^ 2)⁻¹ •
        innerSL ℝ ((δ * lam)⁻¹ • (proxNumeratorN f δ lam x - proxPartitionZ f δ lam x • x))) x := by
    have hcomp := (hasFDerivAt_inv hZ_pos.ne').comp x hZ_deriv
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  obtain ⟨hDN_int, hN_deriv⟩ := hasFDerivAt_proxNumeratorN hprop hlsc hwc hint hδ hlam hrho x
  rw [show fderiv ℝ (proxEstimator f δ lam) x =
      fderiv ℝ ((fun z ↦ (proxPartitionZ f δ lam z)⁻¹) • proxNumeratorN f δ lam) x by rw [heq_fun],
    (hZ_inv.smul hN_deriv).fderiv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  set Z : ℝ := proxPartitionZ f δ lam x
  set N : E := proxNumeratorN f δ lam x
  set m : E := proxEstimator f δ lam x
  have hm_eq : m = Z⁻¹ • N :=
    proxEstimator_eq_inv_proxPartitionZ_smul_proxNumeratorN f hδ hlam x
  have hN_eq : N = Z • m := by
    rw [hm_eq, smul_smul, mul_inv_cancel₀ hZ_pos.ne', one_smul]
  have hw_int := integrable_gibbsWeight_proxEnergy hprop hlsc hwc hint hδ hlam hrho x
  have hwy_int := integrable_gibbsWeight_proxEnergy_smul_id hprop hlsc hwc hint hδ hlam hrho x
  have hwvy_int := integrable_gibbsWeight_proxEnergy_inner_smul hprop hlsc hwc hint hδ hlam hrho x v
  have hDN_v : (∫ y, (innerSL ℝ ((δ * lam)⁻¹ • (y - x))).smulRight
      (gibbsWeight (proxEnergy f lam x) δ y • y) ∂volume) v =
      (δ * lam)⁻¹ • ((∫ y, gibbsWeight (proxEnergy f lam x) δ y • (⟪v, y⟫ • y) ∂volume) -
        ⟪v, x⟫ • N) := by
    rw [ContinuousLinearMap.integral_apply hDN_int v]
    have hpt : ∀ y : E,
        ((innerSL ℝ ((δ * lam)⁻¹ • (y - x))).smulRight
          (gibbsWeight (proxEnergy f lam x) δ y • y)) v =
        (δ * lam)⁻¹ • (gibbsWeight (proxEnergy f lam x) δ y • (⟪v, y⟫ • y) -
          ⟪v, x⟫ • (gibbsWeight (proxEnergy f lam x) δ y • y)) := fun y ↦ by
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
        inner_sub_left, mul_sub, sub_smul, smul_sub, real_inner_comm y v, real_inner_comm x v]
      simp only [smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    simp_rw [hpt]
    rw [integral_smul]
    congr 1
    rw [integral_sub hwvy_int (show Integrable (fun y : E ↦
        ⟪v, x⟫ • (gibbsWeight (proxEnergy f lam x) δ y • y)) volume from hwy_int.smul ⟪v, x⟫),
      integral_smul, ← proxNumeratorN_apply]
  have hgibbs_rhs : ∫ y, ⟪v, y - m⟫ • (y - m) ∂(gibbsMeasure (proxEnergy f lam x) δ) =
      Z⁻¹ • ((∫ y, gibbsWeight (proxEnergy f lam x) δ y • (⟪v, y⟫ • y) ∂volume) -
        (Z * ⟪v, m⟫) • m) := by
    rw [gibbsMeasure_def]
    have hmeas_d : Measurable (fun y : E ↦
        ENNReal.ofReal ((gibbsPartition (proxEnergy f lam x) δ)⁻¹ *
          gibbsWeight (proxEnergy f lam x) δ y)) :=
      (measurable_const.mul (measurable_gibbsWeight_proxEnergy hlsc hδ x)).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hnn : ∀ y : E, 0 ≤ (gibbsPartition (proxEnergy f lam x) δ)⁻¹ *
        gibbsWeight (proxEnergy f lam x) δ y := fun y ↦
      mul_nonneg (inv_nonneg.mpr (gibbsPartition_nonneg _ _)) (gibbsWeight_nonneg _ _ _)
    simp_rw [ENNReal.toReal_ofReal (hnn _), ← proxPartitionZ_apply]
    have hpt2 : ∀ y : E,
        (Z⁻¹ * gibbsWeight (proxEnergy f lam x) δ y) • (⟪v, y - m⟫ • (y - m)) =
        Z⁻¹ • (gibbsWeight (proxEnergy f lam x) δ y • (⟪v, y⟫ • y) -
          (innerSL ℝ v (gibbsWeight (proxEnergy f lam x) δ y • y)) • m -
          ⟪v, m⟫ • (gibbsWeight (proxEnergy f lam x) δ y • y) +
          (gibbsWeight (proxEnergy f lam x) δ y * ⟪v, m⟫) • m) := fun y ↦ by
      rw [innerSL_apply_apply, real_inner_smul_right, inner_sub_right, smul_sub, sub_smul, sub_smul]
      simp only [smul_add, smul_sub, smul_smul, mul_assoc,
        mul_comm (gibbsWeight (proxEnergy f lam x) δ y)]
      abel
    rw [show (fun y : E ↦ (Z⁻¹ * gibbsWeight (proxEnergy f lam x) δ y) • (⟪v, y - m⟫ • (y - m))) =
        fun y ↦ Z⁻¹ • _ from funext hpt2, integral_smul]
    congr 1
    have hi1 := ((innerSL ℝ v).integrable_comp hwy_int).smul_const m
    have hi2 : Integrable
        (fun y : E ↦ ⟪v, m⟫ • (gibbsWeight (proxEnergy f lam x) δ y • y)) volume :=
      hwy_int.smul ⟪v, m⟫
    have hi3 := (hw_int.mul_const ⟪v, m⟫).smul_const m
    rw [integral_add (by exact (hwvy_int.sub hi1).sub hi2) hi3,
      integral_sub (by exact hwvy_int.sub hi1) hi2, integral_sub hwvy_int hi1,
      integral_smul_const, (innerSL ℝ v).integral_comp_comm hwy_int, innerSL_apply_apply,
      integral_smul, integral_smul_const, integral_mul_const,
      ← proxNumeratorN_apply, ← gibbsPartition_def, ← proxPartitionZ_apply]
    change (∫ y, gibbsWeight (proxEnergy f lam x) δ y • (⟪v, y⟫ • y) ∂volume) -
      ⟪v, N⟫ • m - ⟪v, m⟫ • N + (Z * ⟪v, m⟫) • m = _
    rw [hN_eq, real_inner_smul_right, smul_smul, mul_comm ⟪v, m⟫ Z]; abel
  rw [hDN_v, hgibbs_rhs, hN_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_comm m v, real_inner_comm x v]
  simp only [smul_sub, smul_smul]
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul, sub_eq_add_neg _ (_ • m), ← neg_smul]
  congr 1
  · congr 1; ring
  · congr 1
    rw [real_inner_smul_left]
    field_simp [hZ_pos.ne', (mul_pos hδ hlam).ne']; ring

/-- Bilinear covariance identity for `Dm_δ(x; f)`:
`⟪a, Dm_δ(x; f) v⟫ = (δ * lam)⁻¹ * ∫ y, ⟪a, y - m_δ(x; f)⟫ * ⟪v, y - m_δ(x; f)⟫ dσ_δ(y)`. -/
theorem inner_fderiv_proxEstimator_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x a v : E) :
    ⟪a, fderiv ℝ (proxEstimator f δ lam) x v⟫ =
      (δ * lam)⁻¹ * ∫ y, ⟪a, y - proxEstimator f δ lam x⟫ * ⟪v, y - proxEstimator f δ lam x⟫
        ∂(gibbsMeasure (proxEnergy f lam x) δ) := by
  rw [fderiv_proxEstimator_apply hprop hlsc hwc hint hδ hlam hrho x v, real_inner_smul_right]
  congr 1
  obtain ⟨_, hmem2, _⟩ := gibbsMeasure_proxEnergy_props hprop hlsc hwc hint hδ hlam hrho x
  set m : E := proxEstimator f δ lam x
  have hint_prod : Integrable (fun y : E ↦ ⟪v, y - m⟫ • (y - m))
      (gibbsMeasure (proxEnergy f lam x) δ) := by
    have h2 : Integrable (fun y : E ↦ ‖y - m‖ ^ 2) (gibbsMeasure (proxEnergy f lam x) δ) :=
      (hmem2.sub (memLp_const m)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top |>.congr
        (.of_forall fun y ↦ by simp)
    refine (h2.const_mul ‖v‖).mono'
      (((continuous_const.inner (continuous_id.sub continuous_const)).smul
        (continuous_id.sub continuous_const)).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪v, y - m⟫| * ‖y - m‖ ≤ (‖v‖ * ‖y - m‖) * ‖y - m‖ := by
          gcongr; exact abs_real_inner_le_norm v (y - m)
      _ = ‖v‖ * ‖y - m‖ ^ 2 := by ring
  change (innerSL ℝ a) (∫ y, ⟪v, y - m⟫ • (y - m) ∂gibbsMeasure (proxEnergy f lam x) δ) = _
  rw [← (innerSL ℝ a).integral_comp_comm hint_prod]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [innerSL_apply_apply, real_inner_smul_right, mul_comm]

/-- Symmetry of the Jacobian `Dm_δ(x; f)` with respect to the ambient inner product. -/
theorem isSymmetric_fderiv_proxEstimator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x a v : E) :
    ⟪fderiv ℝ (proxEstimator f δ lam) x a, v⟫ = ⟪a, fderiv ℝ (proxEstimator f δ lam) x v⟫ := by
  rw [real_inner_comm, inner_fderiv_proxEstimator_apply hprop hlsc hwc hint hδ hlam hrho x v a,
    inner_fderiv_proxEstimator_apply hprop hlsc hwc hint hδ hlam hrho x a v]
  congr 1; exact integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)

/-- Quadratic-form Loewner bounds `0 ≤ ⟪a, Dm_δ(x; f) a⟫ ≤ (1 - lam * ρ)⁻¹ * ‖a‖²`. -/
theorem inner_fderiv_proxEstimator_nonneg_and_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x a : E) :
    0 ≤ ⟪a, fderiv ℝ (proxEstimator f δ lam) x a⟫ ∧
    ⟪a, fderiv ℝ (proxEstimator f δ lam) x a⟫ ≤ (1 - lam * ρ)⁻¹ * ‖a‖ ^ 2 := by
  rw [inner_fderiv_proxEstimator_apply hprop hlsc hwc hint hδ hlam hrho x a a]
  obtain ⟨_, hmem2, hvar⟩ := gibbsMeasure_proxEnergy_props hprop hlsc hwc hint hδ hlam hrho x
  set μ : Measure E := gibbsMeasure (proxEnergy f lam x) δ
  have hm_int : ∫ y, ⟪a, y⟫ ∂μ = ⟪a, proxEstimator f δ lam x⟫ := by
    change ∫ y, innerSL ℝ a (id y) ∂μ = innerSL ℝ a (proxEstimator f δ lam x)
    rw [proxEstimator_eq_integral_gibbsMeasure hlsc hδ hlam x,
      (innerSL ℝ a).integral_comp_comm (hmem2.integrable one_le_two)]; rfl
  have hsq_eq : ∫ y, ⟪a, y - proxEstimator f δ lam x⟫ * ⟪a, y - proxEstimator f δ lam x⟫ ∂μ =
      variance (fun y : E ↦ ⟪a, y⟫) μ := by
    rw [variance_eq_integral (X := fun y : E ↦ ⟪a, y⟫)
      (continuous_const.inner continuous_id).aemeasurable, hm_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [inner_sub_right, sq]
  rw [hsq_eq]
  refine ⟨mul_nonneg (inv_nonneg.mpr (mul_pos hδ hlam).le) (variance_nonneg _ _), ?_⟩
  calc (δ * lam)⁻¹ * variance (fun y : E ↦ ⟪a, y⟫) μ
      ≤ (δ * lam)⁻¹ * (‖a‖ ^ 2 / (δ⁻¹ * (lam⁻¹ - ρ))) :=
        mul_le_mul_of_nonneg_left (hvar a) (inv_nonneg.mpr (mul_pos hδ hlam).le)
    _ = (1 - lam * ρ)⁻¹ * ‖a‖ ^ 2 := by
        have h1 : 1 - lam * ρ ≠ 0 := by linarith
        field_simp [hδ.ne', hlam.ne', h1]

/-- Matrix covariance identity `Dm_δ(x; f) = (δ * lam)⁻¹ • Cov_{σ_δ}(Y)` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem fderivMatrix_proxEstimator_eq_inv_smul_covMatrix {n : ℕ} {ρ δ lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f)
    (hint : (interior {y : EuclideanSpace ℝ (Fin n) | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (fderiv ℝ (proxEstimator f δ lam) x).toLinearMap =
      (δ * lam)⁻¹ • TauCeti.covMatrix (gibbsMeasure (proxEnergy f lam x) δ) := by
  obtain ⟨_, hmem2, _⟩ := gibbsMeasure_proxEnergy_props hprop hlsc hwc hint hδ hlam hrho x
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := gibbsMeasure (proxEnergy f lam x) δ
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
    Matrix.smul_apply, smul_eq_mul, TauCeti.covMatrix_apply]
  have hsingle : ∀ (k : Fin n) (z : EuclideanSpace ℝ (Fin n)),
      z.ofLp k = ⟪EuclideanSpace.single k (1 : ℝ), z⟫ := fun k z ↦ by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [hsingle, inner_fderiv_proxEstimator_apply hprop hlsc hwc hint hδ hlam hrho x]
  congr 1
  have hcov := ProbabilityTheory.covarianceBilin_apply_eq_cov (μ := μ) hmem2
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hcov2 := ProbabilityTheory.covarianceBilin_apply (μ := μ) hmem2
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hmean : ∫ z, (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z ∂μ =
      proxEstimator f δ lam x := (proxEstimator_eq_integral_gibbsMeasure hlsc hδ hlam x).symm
  rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) =
      fun z ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫ from funext (hsingle i),
    show (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) =
      fun z ↦ ⟪EuclideanSpace.single j (1 : ℝ), z⟫ from funext (hsingle j),
    ← hcov, hcov2, hmean]

/-- Loewner matrix bounds `0 ≤ (δ * lam)⁻¹ • Cov_{σ_δ}(Y) ≤ (1 - lam * ρ)⁻¹ • 1` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem fderivMatrix_proxEstimator_nonneg_and_le {n : ℕ} {ρ δ lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f)
    (hint : (interior {y : EuclideanSpace ℝ (Fin n) | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ((δ * lam)⁻¹ • TauCeti.covMatrix (gibbsMeasure (proxEnergy f lam x) δ)) ∧
    ((δ * lam)⁻¹ • TauCeti.covMatrix (gibbsMeasure (proxEnergy f lam x) δ)) ≤
      (1 - lam * ρ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨_, hmem2, _⟩ := gibbsMeasure_proxEnergy_props hprop hlsc hwc hint hδ hlam hrho x
  obtain ⟨hκ, hV_prop, hV_lsc, hV_sc, hZ⟩ :=
    proxEnergy_scaled_props hprop hlsc hwc hint hδ hlam hrho x
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := gibbsMeasure (proxEnergy f lam x) δ
  refine ⟨Matrix.nonneg_iff_posSemidef.mpr
    ((TauCeti.posSemidef_covMatrix μ hmem2).smul (inv_nonneg.mpr (mul_pos hδ hlam).le)), ?_⟩
  have hcov_le : TauCeti.covMatrix μ ≤
      (δ⁻¹ * (lam⁻¹ - ρ))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [show μ = MeasureTheory.logConcaveERealMeasure
      (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z) from
      gibbsMeasure_eq_logConcaveERealMeasure _ _]
    exact covMatrix_logConcaveERealMeasure_le_of_strongConvex hκ hV_prop hV_lsc hV_sc hZ
  have hdiff_psd : ((1 - lam * ρ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (δ * lam)⁻¹ • TauCeti.covMatrix μ).PosSemidef := by
    have h1 := (Matrix.le_iff.mp hcov_le).smul (inv_nonneg.mpr (mul_pos hδ hlam).le)
    have hsc_eq : (δ * lam)⁻¹ * (δ⁻¹ * (lam⁻¹ - ρ))⁻¹ = (1 - lam * ρ)⁻¹ := by
      have hne : 1 - lam * ρ ≠ 0 := by linarith
      field_simp [hδ.ne', hlam.ne', hne]
    rwa [smul_sub, smul_smul, hsc_eq] at h1
  exact Matrix.le_iff.mpr hdiff_psd

end JacobianAndCovariance

/-! ### Convexity of Φ, cocoercivity, monotonicity, and firm nonexpansiveness -/

section ConvexityAndCocoercivity

/-- Convexity of the potential `Φ(x) = (1 / 2) * ‖x‖² + (δ * lam) * log Z_δ(x)`. -/
theorem convexOn_proxPotentialPhi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    ConvexOn ℝ Set.univ (proxPotentialPhi f δ lam) := by
  rw [PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt
    convex_univ
    (fun x _ ↦ hasGradientAt_proxPotentialPhi hprop hlsc hwc hint hδ hlam hrho x)]
  intro x _ y _
  have hdiff_m : Differentiable ℝ (proxEstimator f δ lam) :=
    (contDiff_proxEstimator hprop hlsc hwc hint hδ hlam hrho).differentiable (by simp)
  let φ : ℝ → ℝ := fun t ↦ ⟪proxEstimator f δ lam (x + t • (y - x)), y - x⟫
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      ⟪fderiv ℝ (proxEstimator f δ lam) (x + t • (y - x)) (y - x), y - x⟫ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp := (innerSL ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t
      ((hdiff_m (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline)
    simpa only [φ, Function.comp_def, innerSL_apply_apply, real_inner_comm (y - x)] using hcomp
  have h01 : φ 0 ≤ φ 1 := monotone_of_deriv_nonneg
    (fun t ↦ (hφ_deriv t).differentiableAt) (fun t ↦ by
      rw [(hφ_deriv t).deriv, real_inner_comm]
      exact (inner_fderiv_proxEstimator_nonneg_and_le hprop hlsc hwc hint hδ hlam hrho
        (x + t • (y - x)) (y - x)).1) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel] at h01
  rw [inner_sub_left]; linarith

/-- Operator norm bound `‖Dm_δ(x; f)‖ ≤ (1 - lam * ρ)⁻¹` for the Jacobian of `m_δ(·; f)`. -/
theorem norm_fderiv_proxEstimator_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    ‖fderiv ℝ (proxEstimator f δ lam) x‖ ≤ (1 - lam * ρ)⁻¹ := by
  set T : E →L[ℝ] E := fderiv ℝ (proxEstimator f δ lam) x
  set M : ℝ := (1 - lam * ρ)⁻¹
  have hM_pos : 0 < M := inv_pos.mpr (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound T hM_pos.le fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  by_cases hTv : T v = 0
  · rw [hTv, norm_zero]; positivity
  set u : E := T v
  set u' : E := ‖v‖ • u
  set v' : E := ‖u‖ • v
  have hpol : 4 * ⟪u', T v'⟫ = ⟪u' + v', T (u' + v')⟫ - ⟪u' - v', T (u' - v')⟫ := by
    have hsym' : ⟪v', T u'⟫ = ⟪u', T v'⟫ := by
      rw [real_inner_comm]
      exact isSymmetric_fderiv_proxEstimator hprop hlsc hwc hint hδ hlam hrho x u' v'
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  have hup := (inner_fderiv_proxEstimator_nonneg_and_le hprop hlsc hwc hint hδ hlam hrho x
    (u' + v')).2
  have hdn := (inner_fderiv_proxEstimator_nonneg_and_le hprop hlsc hwc hint hδ hlam hrho x
    (u' - v')).1
  have hnorm_uv : ‖u' + v'‖ ^ 2 ≤ 4 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    have htri : ‖u' + v'‖ ≤ 2 * (‖u‖ * ‖v‖) := by
      calc ‖u' + v'‖ ≤ ‖u'‖ + ‖v'‖ := norm_add_le _ _
        _ = 2 * (‖u‖ * ‖v‖) := by simp [u', v', norm_smul]; ring
    calc ‖u' + v'‖ ^ 2 ≤ (2 * (‖u‖ * ‖v‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = 4 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by ring
  have hmain : 4 * (‖v‖ * ‖u‖) * ⟪u, T v⟫ ≤ 4 * (‖v‖ * ‖u‖) * (M * ‖u‖ * ‖v‖) := by
    have hlin_uv : ⟪u', T v'⟫ = (‖v‖ * ‖u‖) * ⟪u, T v⟫ := by
      simp only [u', v', map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    calc 4 * (‖v‖ * ‖u‖) * ⟪u, T v⟫ = 4 * ⟪u', T v'⟫ := by rw [hlin_uv]; ring
      _ ≤ M * ‖u' + v'‖ ^ 2 := by linarith
      _ ≤ M * (4 * (‖u‖ ^ 2 * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hnorm_uv hM_pos.le
      _ = 4 * (‖v‖ * ‖u‖) * (M * ‖u‖ * ‖v‖) := by ring
  have hpos_uv : 0 < 4 * (‖v‖ * ‖u‖) :=
    mul_pos (by norm_num) (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hTv))
  have hle1 : ⟪u, T v⟫ ≤ M * ‖u‖ * ‖v‖ := le_of_mul_le_mul_left hmain hpos_uv
  have hu_sq : ⟪u, T v⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  rw [hu_sq, sq, mul_comm M ‖u‖, mul_assoc] at hle1
  exact le_of_mul_le_mul_left hle1 (norm_pos_iff.mpr hTv)

/-- Global `(1 - lam * ρ)⁻¹`-Lipschitz continuity of `m_δ(·; f)`. -/
theorem lipschitzWith_proxEstimator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    LipschitzWith ⟨(1 - lam * ρ)⁻¹, inv_nonneg.mpr (by linarith)⟩ (proxEstimator f δ lam) :=
  lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_proxEstimator hprop hlsc hwc hint hδ hlam hrho).differentiable (by simp))
    fun x ↦ norm_fderiv_proxEstimator_le hprop hlsc hwc hint hδ hlam hrho x

/-- `(1 - lam * ρ)`-cocoercivity of `m_δ(·; f)`:
`(1 - lam * ρ) * ‖m_δ(x; f) - m_δ(y; f)‖² ≤ ⟪m_δ(x; f) - m_δ(y; f), x - y⟫`. -/
theorem isCocoercive_proxEstimator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    IsCocoercive (1 - lam * ρ) (proxEstimator f δ lam) := by
  rw [isCocoercive_iff]
  intro x y
  have hbh := PaperLib.Optimization.FirstOrder.baillon_haddad_of_hasGradientAt
    (convexOn_proxPotentialPhi hprop hlsc hwc hint hδ hlam hrho)
    (hasGradientAt_proxPotentialPhi hprop hlsc hwc hint hδ hlam hrho)
    (lipschitzWith_proxEstimator hprop hlsc hwc hint hδ hlam hrho) y x
  have hpos : 0 < 1 - lam * ρ := by linarith
  have hmul : (1 - lam * ρ) * ‖proxEstimator f δ lam x - proxEstimator f δ lam y‖ ^ 2 ≤
      (1 - lam * ρ) * ((1 - lam * ρ)⁻¹ *
        ⟪proxEstimator f δ lam x - proxEstimator f δ lam y, x - y⟫) :=
    mul_le_mul_of_nonneg_left hbh hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- Monotonicity of the barycentric approximation operator `m_δ(·; f)`. -/
theorem isMonotoneOperator_proxEstimator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) :
    IsMonotoneOperator (proxEstimator f δ lam) :=
  (isCocoercive_proxEstimator hprop hlsc hwc hint hδ hlam hrho).isMonotoneOperator (by linarith)

/-- Firm nonexpansiveness of `m_δ(·; f)` when `f` is convex (`ρ = 0`). -/
theorem isFirmlyNonexpansive_proxEstimator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hconv : IsWeakConvexEReal 0 f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) :
    IsFirmlyNonexpansive (proxEstimator f δ lam) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one]
  simpa using isCocoercive_proxEstimator (ρ := 0) hprop hlsc hconv hint hδ hlam (by simp)

end ConvexityAndCocoercivity

/-! ### Gaussian identity and Jacobian upper-bound counterexample -/

section GaussianIdentityAndErratum

/-- For `f = 0` on `EuclideanSpace ℝ (Fin n)`, `m_δ(x; 0)` equals `x`. -/
theorem proxEstimator_zero_eq_id {n : ℕ} {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxEstimator (0 : EuclideanSpace ℝ (Fin n) → EReal) δ lam x = x := by
  rw [proxEstimator_def, isotropicGaussian_euclideanSpace x (mul_pos hδ hlam).le]
  simp_rw [show ∀ y : EuclideanSpace ℝ (Fin n),
      gibbsWeight (0 : EuclideanSpace ℝ (Fin n) → EReal) δ y = 1 from fun y ↦ by
    rw [gibbsWeight_eq_exp_neg_div (by simp) (by simp) δ]; simp, one_smul]
  rw [integral_const, probReal_univ, one_smul, inv_one, one_smul,
    ProbabilityTheory.integral_id_multivariateGaussian]

/-- One-dimensional counterexample (`f = 0`, `ρ = 0`, `lam = 1`, `δ = 1 / 2`) showing
`Dm_{1/2}(0; 0) = I` satisfies `⟪e₀, Dm_{1/2}(0; 0) e₀⟫ = 1 > (δ * lam) / (1 - lam * ρ) = 1 / 2`. -/
theorem erratum_nonexpansive_upper_bound_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    ⟪e₀, fderiv ℝ (proxEstimator (0 : EuclideanSpace ℝ (Fin 1) → EReal) (1 / 2) 1) 0 e₀⟫ = 1 ∧
    ((1 / 2 : ℝ) * 1) / (1 - 1 * 0) * ‖e₀‖ ^ 2 <
      ⟪e₀, fderiv ℝ (proxEstimator (0 : EuclideanSpace ℝ (Fin 1) → EReal) (1 / 2) 1) 0 e₀⟫ := by
  intro e₀
  rw [show fderiv ℝ (proxEstimator (0 : EuclideanSpace ℝ (Fin 1) → EReal) (1 / 2) 1) 0 =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) by
      rw [show proxEstimator (0 : EuclideanSpace ℝ (Fin 1) → EReal) (1 / 2) 1 = id from
        funext fun x ↦ proxEstimator_zero_eq_id (by norm_num) zero_lt_one x]
      exact (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 1))).fderiv,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, show ‖e₀‖ ^ 2 = 1 by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [e₀]]
  norm_num

end GaussianIdentityAndErratum
end Papers.arxiv_2607_08670
