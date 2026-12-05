/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.ExtendedCovariance
public import Papers.arxiv_2607_08670.WeakConvexity
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gibbs Measures, Isotropic Gaussians, and Stochastic Proximal Estimators

Formalization of the Gibbs measure, isotropic Gaussian, stochastic proximal/projection estimator
definitions, and extended-real strongly log-concave covariance bound
(`\label{lem:covariance-strongly-log-concave}`) from Sections 1–2 of Gonzalo Contador, Pedro
Pérez-Aros, and Emilio Vilches, *Sharp bounds for stochastic proximal and projection estimators
via radial dominance* (`arXiv:2607.08670`, `Rate.tex`).

## Main declarations

- `Papers.«arxiv-2607.08670».gibbsWeight`, `gibbsPartition`, `gibbsMeasure`,
  `gibbsMeasure_eq_logConcaveERealMeasure`, `gibbsMeasure_add_coe`, `gibbsMeasure_map_add`.
- `Papers.«arxiv-2607.08670».isotropicGaussian`, `isotropicGaussian_eq_withDensity`,
  `isotropicGaussian_euclideanSpace`.
- `Papers.«arxiv-2607.08670».proxEstimator`, `projEstimator`,
  `proxEstimator_charIndicator_eq_projEstimator`,
  `gibbsPartition_proxEnergy_pos_of_nonempty_interior`,
  `integral_gibbsWeight_isotropicGaussian_eq`,
  `integral_gibbsWeight_smul_isotropicGaussian_eq`,
  `proxEstimator_eq_integral_gibbsMeasure`,
  `proxEstimator_sub_eq_integral_gibbsMeasure_reduced`.
- `Papers.«arxiv-2607.08670».hasFiniteMoment_two_logConcaveERealMeasure_of_strongConvex`,
  `variance_inner_logConcaveERealMeasure_le_of_strongConvex`,
  `covMatrix_logConcaveERealMeasure_le_of_strongConvex`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670`):

- `\label{eq:intro_mdelta}` (Section 1): `Papers.«arxiv-2607.08670».proxEstimator`,
  `Papers.«arxiv-2607.08670».projEstimator`,
  `Papers.«arxiv-2607.08670».proxEstimator_charIndicator_eq_projEstimator`.
- `\label{preliminaries}` (Section 2, lines 295–352):
  `Papers.«arxiv-2607.08670».gibbsWeight`, `Papers.«arxiv-2607.08670».gibbsPartition`,
  `Papers.«arxiv-2607.08670».gibbsMeasure`, `Papers.«arxiv-2607.08670».isotropicGaussian`,
  `Papers.«arxiv-2607.08670».gibbsPartition_proxEnergy_pos_of_nonempty_interior`,
  `Papers.«arxiv-2607.08670».proxEstimator_eq_integral_gibbsMeasure`,
  `Papers.«arxiv-2607.08670».proxEstimator_sub_eq_integral_gibbsMeasure_reduced`.
- `\label{lem:covariance-strongly-log-concave}`:
  `Papers.«arxiv-2607.08670».hasFiniteMoment_two_logConcaveERealMeasure_of_strongConvex`,
  `Papers.«arxiv-2607.08670».variance_inner_logConcaveERealMeasure_le_of_strongConvex`,
  `Papers.«arxiv-2607.08670».covMatrix_logConcaveERealMeasure_le_of_strongConvex`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Gibbs measures, isotropic Gaussians, and barycentric estimators -/

section GibbsAndGaussian

/-- Unnormalized Gibbs exponential weight `y ↦ (EReal.exp (-(δ⁻¹ * g y))).toReal` associated
with potential `g` and temperature `δ`. -/
@[expose] noncomputable def gibbsWeight {E : Type*} (g : E → EReal) (δ : ℝ) (y : E) : ℝ :=
  MeasureTheory.erealNegExp (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * g z) y

/-- Definitional unfolding of `gibbsWeight`. -/
theorem gibbsWeight_def {E : Type*} (g : E → EReal) (δ : ℝ) :
    gibbsWeight g δ =
      fun y ↦ MeasureTheory.erealNegExp (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * g z) y :=
  rfl

/-- Pointwise evaluation of `gibbsWeight`. -/
@[simp, grind =]
theorem gibbsWeight_apply {E : Type*} (g : E → EReal) (δ : ℝ) (y : E) :
    gibbsWeight g δ y = MeasureTheory.erealNegExp (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * g z) y :=
  rfl

/-- `gibbsWeight` is everywhere nonnegative. -/
theorem gibbsWeight_nonneg {E : Type*} (g : E → EReal) (δ : ℝ) (y : E) :
    0 ≤ gibbsWeight g δ y :=
  MeasureTheory.erealNegExp_nonneg _ y

/-- At finite points `g y ≠ ⊤` and `g y ≠ ⊥`, `gibbsWeight g δ y = Real.exp (-(g y).toReal / δ)`.
-/
theorem gibbsWeight_eq_exp_neg_div {E : Type*} {g : E → EReal} {y : E}
    (htop : g y ≠ ⊤) (hbot : g y ≠ ⊥) (δ : ℝ) :
    gibbsWeight g δ y = Real.exp (-(g y).toReal / δ) := by
  rw [gibbsWeight_apply, MeasureTheory.erealNegExp_apply]
  lift g y to ℝ using ⟨htop, hbot⟩ with r
  rw [← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, EReal.toReal_coe]
  congr 1
  ring

/-- Where `g y = ⊤` and `0 < δ`, `gibbsWeight g δ y = 0`. -/
theorem gibbsWeight_eq_zero_of_eq_top {E : Type*} {g : E → EReal} {δ : ℝ} (hδ : 0 < δ)
    {y : E} (hy : g y = ⊤) : gibbsWeight g δ y = 0 := by
  rw [gibbsWeight_apply]
  refine MeasureTheory.erealNegExp_eq_zero_of_eq_top ?_
  rw [hy, EReal.coe_mul_top_of_pos (inv_pos.mpr hδ)]

private lemma gibbsWeight_eq_zero_of_eq_bot {E : Type*} {g : E → EReal} {δ : ℝ} (hδ : 0 < δ)
    {y : E} (hy : g y = ⊥) : gibbsWeight g δ y = 0 := by
  rw [gibbsWeight_apply, MeasureTheory.erealNegExp_apply, hy,
    EReal.coe_mul_bot_of_pos (inv_pos.mpr hδ), EReal.neg_bot, EReal.exp_top, ENNReal.toReal_top]

/-- Shifting a potential by a real constant `(c : EReal)` rescales `gibbsWeight` by
`Real.exp (-c / δ)`. -/
theorem gibbsWeight_add_coe {E : Type*} (g : E → EReal) (c δ : ℝ) (y : E) :
    gibbsWeight (fun z ↦ g z + (c : EReal)) δ y = Real.exp (-c / δ) * gibbsWeight g δ y := by
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · have hδ_inv : δ⁻¹ < 0 := inv_lt_zero.mpr hδ
    rcases eq_or_ne (g y) ⊤ with htop | htop
    · rw [gibbsWeight_apply, MeasureTheory.erealNegExp_apply, htop, EReal.top_add_coe,
        EReal.coe_mul_top_of_neg hδ_inv, EReal.neg_bot, EReal.exp_top, ENNReal.toReal_top,
        gibbsWeight_apply, MeasureTheory.erealNegExp_apply, htop,
        EReal.coe_mul_top_of_neg hδ_inv, EReal.neg_bot, EReal.exp_top, ENNReal.toReal_top,
        mul_zero]
    · rcases eq_or_ne (g y) ⊥ with hbot | hbot
      · rw [gibbsWeight_apply, MeasureTheory.erealNegExp_apply, hbot, EReal.bot_add,
          EReal.coe_mul_bot_of_neg hδ_inv, EReal.neg_top, EReal.exp_bot, ENNReal.toReal_zero,
          gibbsWeight_apply, MeasureTheory.erealNegExp_apply, hbot,
          EReal.coe_mul_bot_of_neg hδ_inv, EReal.neg_top, EReal.exp_bot, ENNReal.toReal_zero,
          mul_zero]
      · have htop' : g y + (c : EReal) ≠ ⊤ := EReal.add_ne_top htop (EReal.coe_ne_top c)
        have hbot' : g y + (c : EReal) ≠ ⊥ := by simp [hbot]
        rw [gibbsWeight_eq_exp_neg_div (g := fun z ↦ g z + (c : EReal)) htop' hbot' δ,
          gibbsWeight_eq_exp_neg_div htop hbot δ, ← Real.exp_add]
        lift g y to ℝ using ⟨htop, hbot⟩ with r
        rw [← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
        congr 1
        ring
  · simp [gibbsWeight_apply, MeasureTheory.erealNegExp_apply]
  · rcases eq_or_ne (g y) ⊤ with htop | htop
    · have htop' : g y + (c : EReal) = ⊤ := by rw [htop, EReal.top_add_coe]
      rw [gibbsWeight_eq_zero_of_eq_top (g := fun z ↦ g z + (c : EReal)) hδ htop',
        gibbsWeight_eq_zero_of_eq_top hδ htop, mul_zero]
    · rcases eq_or_ne (g y) ⊥ with hbot | hbot
      · have hbot' : g y + (c : EReal) = ⊥ := by rw [hbot, EReal.bot_add]
        rw [gibbsWeight_eq_zero_of_eq_bot (g := fun z ↦ g z + (c : EReal)) hδ hbot',
          gibbsWeight_eq_zero_of_eq_bot hδ hbot, mul_zero]
      · have htop' : g y + (c : EReal) ≠ ⊤ := EReal.add_ne_top htop (EReal.coe_ne_top c)
        have hbot' : g y + (c : EReal) ≠ ⊥ := by simp [hbot]
        rw [gibbsWeight_eq_exp_neg_div (g := fun z ↦ g z + (c : EReal)) htop' hbot' δ,
          gibbsWeight_eq_exp_neg_div htop hbot δ, ← Real.exp_add]
        lift g y to ℝ using ⟨htop, hbot⟩ with r
        rw [← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
        congr 1
        ring

/-- For `δ > 0`, the Gibbs weight of `VariationalAnalysis.charIndicator C` is the `{0, 1}`-valued
indicator function of `C`. -/
theorem gibbsWeight_charIndicator {E : Type*} (C : Set E) {δ : ℝ} (hδ : 0 < δ) (y : E) :
    gibbsWeight (VariationalAnalysis.charIndicator C) δ y = C.indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hy : y ∈ C
  · rw [Set.indicator_of_mem hy]
    have h0 : VariationalAnalysis.charIndicator C y = 0 :=
      VariationalAnalysis.charIndicator_of_mem hy
    rw [gibbsWeight_eq_exp_neg_div (by simp [h0]) (by simp [h0]) δ, h0]
    simp
  · rw [Set.indicator_of_notMem hy]
    exact gibbsWeight_eq_zero_of_eq_top hδ (VariationalAnalysis.charIndicator_of_notMem hy)

section GibbsMeasure

variable {E : Type*} [MeasureSpace E]

/-- Normalizing Gibbs partition integral `∫ y, gibbsWeight g δ y ∂volume`. -/
@[expose] noncomputable def gibbsPartition (g : E → EReal) (δ : ℝ) : ℝ :=
  MeasureTheory.logConcaveERealPartition (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * g z)

/-- Definitional unfolding of `gibbsPartition`. -/
theorem gibbsPartition_def (g : E → EReal) (δ : ℝ) :
    gibbsPartition g δ = ∫ y : E, gibbsWeight g δ y ∂volume := by
  rw [gibbsPartition, MeasureTheory.logConcaveERealPartition_def]
  rfl

/-- `gibbsPartition` is always nonnegative. -/
theorem gibbsPartition_nonneg (g : E → EReal) (δ : ℝ) : 0 ≤ gibbsPartition g δ :=
  MeasureTheory.logConcaveERealPartition_nonneg _

/-- Shifting a potential by a real constant `(c : EReal)` rescales `gibbsPartition` by
`Real.exp (-c / δ)`. -/
theorem gibbsPartition_add_coe (g : E → EReal) (c δ : ℝ) :
    gibbsPartition (fun z ↦ g z + (c : EReal)) δ = Real.exp (-c / δ) * gibbsPartition g δ := by
  simp only [gibbsPartition_def, gibbsWeight_add_coe, integral_const_mul]

/-- Normalized Gibbs probability measure `Z⁻¹ * gibbsWeight g δ` with respect to `volume`. -/
@[expose] noncomputable def gibbsMeasure (g : E → EReal) (δ : ℝ) : Measure E :=
  MeasureTheory.logConcaveERealMeasure (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * g z)

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def (g : E → EReal) (δ : ℝ) :
    gibbsMeasure g δ =
      volume.withDensity fun y ↦ ENNReal.ofReal ((gibbsPartition g δ)⁻¹ * gibbsWeight g δ y) := by
  rw [gibbsMeasure, MeasureTheory.logConcaveERealMeasure_def]
  simp only [MeasureTheory.logConcaveERealDensity_apply]
  rfl

/-- Bridge identifying `gibbsMeasure g δ` with `MeasureTheory.logConcaveERealMeasure`. -/
theorem gibbsMeasure_eq_logConcaveERealMeasure (g : E → EReal) (δ : ℝ) :
    gibbsMeasure g δ =
      MeasureTheory.logConcaveERealMeasure (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * g z) :=
  rfl

/-- Shifting a potential by a real constant `(c : EReal)` leaves `gibbsMeasure` invariant. -/
theorem gibbsMeasure_add_coe (g : E → EReal) (c δ : ℝ) :
    gibbsMeasure (fun z ↦ g z + (c : EReal)) δ = gibbsMeasure g δ := by
  rw [gibbsMeasure_def, gibbsMeasure_def]
  congr 1 with y
  rw [gibbsPartition_add_coe, gibbsWeight_add_coe]
  congr 1
  have hexp : Real.exp (-c / δ) ≠ 0 := (Real.exp_pos _).ne'
  calc (Real.exp (-c / δ) * gibbsPartition g δ)⁻¹ * (Real.exp (-c / δ) * gibbsWeight g δ y)
      = ((Real.exp (-c / δ))⁻¹ * Real.exp (-c / δ)) *
          ((gibbsPartition g δ)⁻¹ * gibbsWeight g δ y) := by
        rw [mul_inv]; ring
    _ = (gibbsPartition g δ)⁻¹ * gibbsWeight g δ y := by
        rw [inv_mul_cancel₀ hexp, one_mul]

/-- Translation pushforward invariance for `gibbsMeasure`: pushing forward the Gibbs measure of
`z ↦ g (p + z) - (c : EReal)` along `z ↦ p + z` recovers `gibbsMeasure g δ`. -/
theorem gibbsMeasure_map_add [AddCommGroup E] [MeasurableAdd₂ E]
    [Measure.IsAddLeftInvariant (volume : Measure E)] (g : E → EReal) (p : E) (c δ : ℝ) :
    (gibbsMeasure (fun z ↦ g (p + z) - (c : EReal)) δ).map (fun z ↦ p + z) =
      gibbsMeasure g δ := by
  have heq_sub : (fun z ↦ g (p + z) - (c : EReal)) = fun z ↦ g (p + z) + ((-c : ℝ) : EReal) := by
    ext z; rw [sub_eq_add_neg, EReal.coe_neg]
  rw [heq_sub, gibbsMeasure_add_coe, gibbsMeasure_def, gibbsMeasure_def]
  have hpart : gibbsPartition (fun z ↦ g (p + z)) δ = gibbsPartition g δ := by
    rw [gibbsPartition_def, gibbsPartition_def]
    exact integral_add_left_eq_self (gibbsWeight g δ) p
  rw [← MeasurableEquiv.coe_addLeft p, MeasurableEquiv.map_withDensity]
  simp only [MeasurableEquiv.coe_addLeft, MeasurableEquiv.symm_addLeft, map_add_left_eq_self,
    hpart]
  congr 1 with y
  rw [gibbsWeight_apply, gibbsWeight_apply, MeasureTheory.erealNegExp_apply,
    MeasureTheory.erealNegExp_apply, add_neg_cancel_left]

end GibbsMeasure

section IsotropicGaussian

/-- Isotropic Gaussian distribution `N(x, v I)` on a finite-dimensional real inner product space,
constructed as the pushforward of `stdGaussian E` under `z ↦ x + Real.sqrt v • z`. -/
@[expose] noncomputable def isotropicGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (x : E) (v : ℝ) :
    Measure E :=
  (stdGaussian E).map (fun z ↦ x + Real.sqrt v • z)

/-- Definitional unfolding of `isotropicGaussian`. -/
theorem isotropicGaussian_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (x : E) (v : ℝ) :
    isotropicGaussian E x v = (stdGaussian E).map (fun z ↦ x + Real.sqrt v • z) :=
  rfl

/-- `isotropicGaussian E x v` is always a probability measure. -/
instance isProbabilityMeasure_isotropicGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (x : E) (v : ℝ) :
    IsProbabilityMeasure (isotropicGaussian E x v) := by
  rw [isotropicGaussian_def]
  infer_instance

/-- Explicit Lebesgue density representation of `isotropicGaussian E x v` for `0 < v`. -/
theorem isotropicGaussian_eq_withDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) {v : ℝ} (hv : 0 < v) :
    isotropicGaussian E x v = volume.withDensity fun y ↦
      ENNReal.ofReal ((2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / (2 * v))) := by
  set s : ℝ := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  let A : E ≃L[ℝ] E :=
    { toFun := fun z ↦ s • z
      invFun := fun z ↦ s⁻¹ • z
      map_add' := fun a b ↦ smul_add s a b
      map_smul' := fun c a ↦ (smul_comm c s a).symm
      left_inv := fun z ↦ inv_smul_smul₀ hs.ne' z
      right_inv := fun z ↦ smul_inv_smul₀ hs.ne' z
      continuous_toFun := continuous_const_smul s
      continuous_invFun := continuous_const_smul s⁻¹ }
  have hA_eq : (fun z : E ↦ x + s • z) = fun z ↦ x + A z := rfl
  rw [isotropicGaussian_def, TauCeti.Probability.stdGaussian_eq_withDensity_norm E, hA_eq,
    Measure.map_affine_withDensity (volume : Measure E) A x]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) = s ^ Module.finrank ℝ E := by
    have hlin : (A : E →ₗ[ℝ] E) = s • (LinearMap.id : E →ₗ[ℝ] E) := by
      ext z; rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hjac : |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| =
      v ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [hdet, abs_inv, abs_of_pos (pow_pos hs _)]
    calc (s ^ Module.finrank ℝ E)⁻¹
        = s ^ (-(Module.finrank ℝ E : ℝ)) := by
          rw [Real.rpow_neg hs.le, Real.rpow_natCast]
      _ = (v ^ (1 / 2 : ℝ)) ^ (-(Module.finrank ℝ E : ℝ)) := by
          dsimp only [s]; rw [Real.sqrt_eq_rpow]
      _ = v ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
          rw [← Real.rpow_mul hv.le]
          congr 1
          ring
  have hnorm : ‖A.symm (y - x)‖ ^ 2 / 2 = ‖y - x‖ ^ 2 / (2 * v) := by
    change ‖s⁻¹ • (y - x)‖ ^ 2 / 2 = ‖y - x‖ ^ 2 / (2 * v)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow,
      Real.sq_sqrt hv.le]
    ring
  rw [hjac, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hbase : (v ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) =
      (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [mul_comm (v ^ _), ← Real.mul_rpow (by positivity) hv.le]
  calc v ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖A.symm (y - x)‖ ^ 2 / 2))
      = (v ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-‖A.symm (y - x)‖ ^ 2 / 2) := by ring
    _ = (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * v)) := by
        rw [hbase]
        congr 2
        rw [neg_div, hnorm, neg_div]

/-- On `EuclideanSpace ℝ (Fin n)`, `isotropicGaussian` with variance `0 ≤ v` equals the
multivariate Gaussian `multivariateGaussian x (v • 1)`. -/
theorem isotropicGaussian_euclideanSpace {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {v : ℝ}
    (hv : 0 ≤ v) :
    isotropicGaussian (EuclideanSpace ℝ (Fin n)) x v = multivariateGaussian x (v • 1) := by
  rw [isotropicGaussian_def, ← multivariateGaussian_zero_one]
  simpa [Real.sq_sqrt hv] using
    TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one x (Real.sqrt v)

end IsotropicGaussian

section GibbsHelpers

private lemma isStronglyConvexWith_coe_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → EReal} {κ c : ℝ} (hc : 0 < c)
    (hg : VariationalAnalysis.IsStronglyConvexWith κ g) :
    VariationalAnalysis.IsStronglyConvexWith (c * κ) (fun z ↦ (c : EReal) * g z) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hg ⊢
  have heq :
      {p : E × ℝ | (c : EReal) * g p.1 - (((c * κ) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      {p : E × ℝ | (c : EReal) * (g p.1 - (((κ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal)) ≤ p.2} := by
    ext ⟨z, r⟩
    simp only [Set.mem_ofPred_eq]
    induction g z with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hc, EReal.bot_sub, EReal.bot_sub,
        EReal.coe_mul_bot_of_pos hc]
    | top =>
      rw [EReal.coe_mul_top_of_pos hc, EReal.top_sub_coe, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos hc]
    | coe s =>
      rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
        show c * s - c * κ / 2 * ‖z‖ ^ 2 = c * (s - κ / 2 * ‖z‖ ^ 2) by ring]
  rw [heq]
  exact (TauCeti.convex_epigraph_coe_mul_iff hc
    (fun z ↦ g z - (((κ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))).mpr hg

private lemma lowerSemicontinuous_coe_mul_of_pos {E : Type*} [TopologicalSpace E]
    {g : E → EReal} {c : ℝ} (hc : 0 < c)
    (hlsc : LowerSemicontinuous g) : LowerSemicontinuous (fun z ↦ (c : EReal) * g z) := by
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

private lemma measurable_gibbsWeight_of_lsc {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {g : E → EReal} {δ : ℝ} (hδ : 0 < δ)
    (hlsc : LowerSemicontinuous g) : Measurable (gibbsWeight g δ) := by
  have hlsc_mul := lowerSemicontinuous_coe_mul_of_pos (inv_pos.mpr hδ) hlsc
  have hneg : Measurable (fun z ↦ -(((δ⁻¹ : ℝ) : EReal) * g z)) :=
    continuous_neg.measurable.comp hlsc_mul.measurable
  exact ((EReal.exp_monotone.measurable).comp hneg).ennreal_toReal

private lemma exp_neg_mul_gibbsWeight_eq_proxEnergy {E : Type*} [NormedAddCommGroup E]
    (f : E → EReal) {δ lam : ℝ} (hδ : 0 < δ) (x y : E) :
    Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam))) * gibbsWeight f δ y =
      gibbsWeight (proxEnergy f lam x) δ y := by
  rcases eq_or_ne (f y) ⊤ with htop | htop
  · have htop' : proxEnergy f lam x y = ⊤ := by rw [proxEnergy_apply, htop, EReal.top_add_coe]
    rw [gibbsWeight_eq_zero_of_eq_top hδ htop, gibbsWeight_eq_zero_of_eq_top hδ htop', mul_zero]
  · rcases eq_or_ne (f y) ⊥ with hbot | hbot
    · have hbot' : proxEnergy f lam x y = ⊥ := by rw [proxEnergy_apply, hbot, EReal.bot_add]
      rw [gibbsWeight_eq_zero_of_eq_bot hδ hbot, gibbsWeight_eq_zero_of_eq_bot hδ hbot', mul_zero]
    · have htop' : proxEnergy f lam x y ≠ ⊤ := by
        rw [proxEnergy_apply]; exact EReal.add_ne_top htop (EReal.coe_ne_top _)
      have hbot' : proxEnergy f lam x y ≠ ⊥ := proxEnergy_ne_bot hbot lam x
      rw [gibbsWeight_eq_exp_neg_div htop hbot δ, gibbsWeight_eq_exp_neg_div htop' hbot' δ,
        ← Real.exp_add]
      have hfy : f y = ((f y).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
      rw [proxEnergy_apply]
      conv_rhs => rw [hfy, ← EReal.coe_add, EReal.toReal_coe]
      congr 1
      rw [norm_sub_rev y x]
      ring

end GibbsHelpers

section Estimators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Stochastic proximal estimator
`m_δ(x; f) = (∫ y, e^{-f(y)/δ} dN(x, δλ I)(y))⁻¹ • ∫ y, y e^{-f(y)/δ} dN(x, δλ I)(y)`. -/
@[expose] noncomputable def proxEstimator (f : E → EReal) (δ lam : ℝ) (x : E) : E :=
  (∫ y, gibbsWeight f δ y ∂(isotropicGaussian E x (δ * lam)))⁻¹ •
    ∫ y, gibbsWeight f δ y • y ∂(isotropicGaussian E x (δ * lam))

/-- Definitional unfolding of `proxEstimator`. -/
theorem proxEstimator_def (f : E → EReal) (δ lam : ℝ) (x : E) :
    proxEstimator f δ lam x =
      (∫ y, gibbsWeight f δ y ∂(isotropicGaussian E x (δ * lam)))⁻¹ •
        ∫ y, gibbsWeight f δ y • y ∂(isotropicGaussian E x (δ * lam)) :=
  rfl

/-- Stochastic projection estimator `p_δ(x; C) = E[Y ∣ Y ∈ C]` for `Y ~ N(x, δ I)`. -/
@[expose] noncomputable def projEstimator (C : Set E) (δ : ℝ) (x : E) : E :=
  ((isotropicGaussian E x δ) C).toReal⁻¹ • ∫ y in C, y ∂(isotropicGaussian E x δ)

/-- Definitional unfolding of `projEstimator`. -/
theorem projEstimator_def (C : Set E) (δ : ℝ) (x : E) :
    projEstimator C δ x =
      ((isotropicGaussian E x δ) C).toReal⁻¹ • ∫ y in C, y ∂(isotropicGaussian E x δ) :=
  rfl

variable [BorelSpace E]

/-- Specialization of `proxEstimator` at `f = charIndicator C` and `lam = 1` recovers
`projEstimator C δ x` for every closed set `C` and `δ > 0`. -/
theorem proxEstimator_charIndicator_eq_projEstimator {C : Set E} (hC : IsClosed C) {δ : ℝ}
    (hδ : 0 < δ) (x : E) :
    proxEstimator (VariationalAnalysis.charIndicator C) δ 1 x = projEstimator C δ x := by
  rw [proxEstimator_def, projEstimator_def, mul_one]
  have hgw : gibbsWeight (VariationalAnalysis.charIndicator C) δ = C.indicator 1 :=
    funext fun y ↦ gibbsWeight_charIndicator C hδ y
  rw [hgw]
  have h1 : ∫ y, C.indicator (1 : E → ℝ) y ∂(isotropicGaussian E x δ) =
      ((isotropicGaussian E x δ) C).toReal := by
    rw [integral_indicator_one hC.measurableSet, Measure.real_def]
  have h2 : (fun y : E ↦ C.indicator (1 : E → ℝ) y • y) = C.indicator id := by
    ext y
    by_cases hy : y ∈ C <;> simp [hy]
  rw [h1, h2, integral_indicator hC.measurableSet]
  simp only [id_eq]

/-- Positivity of the Gibbs partition integral of `proxEnergy f lam x` when `f` is proper, lower
semicontinuous, `ρ`-weakly convex, `dom f` has nonempty interior, `0 < δ`, `0 < lam`, and
`ρ * lam < 1`. -/
theorem gibbsPartition_proxEnergy_pos_of_nonempty_interior {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) :
    0 < gibbsPartition (proxEnergy f lam x) δ := by
  have hκ_base : 0 < lam⁻¹ - ρ := by
    have h1 : ρ * lam < lam⁻¹ * lam := by rw [inv_mul_cancel₀ hlam.ne']; exact hrho
    exact sub_pos.mpr (lt_of_mul_lt_mul_right h1 hlam.le)
  have hκ : 0 < δ⁻¹ * (lam⁻¹ - ρ) := mul_pos (inv_pos.mpr hδ) hκ_base
  have hV_sc : VariationalAnalysis.IsStronglyConvexWith (δ⁻¹ * (lam⁻¹ - ρ))
      (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z) :=
    isStronglyConvexWith_coe_mul (inv_pos.mpr hδ) (hwc.isStronglyConvexWith_proxEnergy hlam x)
  have hV_lsc : LowerSemicontinuous (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z) :=
    lowerSemicontinuous_coe_mul_of_pos (inv_pos.mpr hδ)
      (lowerSemicontinuous_proxEnergy hlsc lam x)
  have hV_bot : ∀ z : E, ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z ≠ ⊥ := fun z ↦ by
    rcases eq_or_ne (proxEnergy f lam x z) ⊤ with htop | htop
    · rw [htop, EReal.coe_mul_top_of_pos (inv_pos.mpr hδ)]
      simp
    · lift proxEnergy f lam x z to ℝ using ⟨htop, proxEnergy_ne_bot (hprop.ne_bot z) lam x⟩ with r
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _
  have hdom_eq : {z : E | ((δ⁻¹ : ℝ) : EReal) * proxEnergy f lam x z ≠ ⊤} =
      {y : E | f y ≠ ⊤} := by
    ext y
    simp only [Set.mem_ofPred_eq, ne_eq, proxEnergy_apply]
    rcases eq_or_ne (f y) ⊤ with htop | htop
    · simp [htop, EReal.coe_mul_top_of_pos (inv_pos.mpr hδ)]
    · have hfy : f y = ((f y).toReal : EReal) := (EReal.coe_toReal htop (hprop.ne_bot y)).symm
      rw [hfy, ← EReal.coe_add, ← EReal.coe_mul]
      simp only [EReal.coe_ne_top]
  rw [gibbsPartition]
  exact MeasureTheory.logConcaveERealPartition_pos_of_nonempty_interior hκ hV_sc hV_lsc hV_bot
    (hdom_eq ▸ hint)

/-- Gaussian-weighted expectation of `gibbsWeight f δ` against `isotropicGaussian E x (δ * lam)`
expressed in terms of `gibbsPartition (proxEnergy f lam x) δ`. -/
theorem integral_gibbsWeight_isotropicGaussian_eq (f : E → EReal) {δ lam : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (x : E) :
    ∫ y, gibbsWeight f δ y ∂(isotropicGaussian E x (δ * lam)) =
      (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        gibbsPartition (proxEnergy f lam x) δ := by
  have hv : 0 < δ * lam := mul_pos hδ hlam
  rw [isotropicGaussian_eq_withDensity x hv,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hnn : ∀ y : E, 0 ≤ (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam))) := fun _ ↦ by positivity
  simp_rw [ENNReal.toReal_ofReal (hnn _), smul_eq_mul, mul_assoc,
    integral_const_mul, exp_neg_mul_gibbsWeight_eq_proxEnergy f hδ x, ← gibbsPartition_def]

/-- Gaussian-weighted vector expectation of `y ↦ gibbsWeight f δ y • y` against
`isotropicGaussian E x (δ * lam)`. -/
theorem integral_gibbsWeight_smul_isotropicGaussian_eq (f : E → EReal) {δ lam : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (x : E) :
    ∫ y, gibbsWeight f δ y • y ∂(isotropicGaussian E x (δ * lam)) =
      (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) •
        ∫ y, gibbsWeight (proxEnergy f lam x) δ y • y ∂volume := by
  have hv : 0 < δ * lam := mul_pos hδ hlam
  rw [isotropicGaussian_eq_withDensity x hv,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hnn : ∀ y : E, 0 ≤ (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam))) := fun _ ↦ by positivity
  simp_rw [ENNReal.toReal_ofReal (hnn _)]
  have hpt : ∀ y : E,
      ((2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam)))) •
        (gibbsWeight f δ y • y) =
      (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) •
        (gibbsWeight (proxEnergy f lam x) δ y • y) := fun y ↦ by
    rw [smul_smul, mul_assoc, exp_neg_mul_gibbsWeight_eq_proxEnergy f hδ x y, mul_smul]
  simp_rw [hpt, integral_smul]

/-- Exact Gibbs-barycenter representation of the stochastic proximal estimator:
`proxEstimator f δ lam x = ∫ y, y ∂(gibbsMeasure (proxEnergy f lam x) δ)`. -/
theorem proxEstimator_eq_integral_gibbsMeasure {f : E → EReal} (hlsc : LowerSemicontinuous f)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    proxEstimator f δ lam x = ∫ y, y ∂(gibbsMeasure (proxEnergy f lam x) δ) := by
  rw [proxEstimator_def, integral_gibbsWeight_isotropicGaussian_eq f hδ hlam x,
    integral_gibbsWeight_smul_isotropicGaussian_eq f hδ hlam x]
  set c : ℝ := (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc_pos.ne', one_mul, gibbsMeasure_def]
  have hmeas : Measurable (fun y : E ↦
      ENNReal.ofReal ((gibbsPartition (proxEnergy f lam x) δ)⁻¹ *
        gibbsWeight (proxEnergy f lam x) δ y)) :=
    (measurable_const.mul
      (measurable_gibbsWeight_of_lsc hδ (lowerSemicontinuous_proxEnergy hlsc lam x))).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hnn : ∀ y : E, 0 ≤ (gibbsPartition (proxEnergy f lam x) δ)⁻¹ *
      gibbsWeight (proxEnergy f lam x) δ y := fun y ↦
    mul_nonneg (inv_nonneg.mpr (gibbsPartition_nonneg _ _)) (gibbsWeight_nonneg _ _ _)
  simp_rw [ENNReal.toReal_ofReal (hnn _)]
  change _ = ∫ y : E, ((gibbsPartition (proxEnergy f lam x) δ)⁻¹ *
    gibbsWeight (proxEnergy f lam x) δ y) • y ∂volume
  simp_rw [mul_smul, integral_smul]

/-- Recentered Gibbs-barycenter representation: for any point `p : E`, `proxEstimator f δ lam x - p`
is the mean of `gibbsMeasure (fun z ↦ proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal :
EReal)) δ`. -/
theorem proxEstimator_sub_eq_integral_gibbsMeasure_reduced {ρ δ lam : ℝ} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal ρ f) (hint : (interior {y : E | f y ≠ ⊤}).Nonempty)
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x p : E) :
    proxEstimator f δ lam x - p =
      ∫ z, z ∂(gibbsMeasure
        (fun z ↦ proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)) δ) := by
  set F : E → EReal := proxEnergy f lam x
  set c : ℝ := (F p).toReal
  set G : E → EReal := fun z ↦ F (p + z) - (c : EReal)
  have hF_sc : VariationalAnalysis.IsStronglyConvexWith (lam⁻¹ - ρ) F :=
    hwc.isStronglyConvexWith_proxEnergy hlam x
  have hG_sc : VariationalAnalysis.IsStronglyConvexWith (lam⁻¹ - ρ) G := by
    rw [VariationalAnalysis.isStronglyConvexWith_iff] at hF_sc ⊢
    set H : E → EReal := fun w ↦ F w - (((lam⁻¹ - ρ) / 2 * ‖w‖ ^ 2 : ℝ) : EReal)
    have hH_tr : Convex ℝ {q : E × ℝ | (fun z ↦ H (p + z)) q.1 ≤ (q.2 : EReal)} := by
      have heq : {q : E × ℝ | (fun z ↦ H (p + z)) q.1 ≤ (q.2 : EReal)} =
          (fun q : E × ℝ ↦ (p, (0 : ℝ)) + q) ⁻¹' {q : E × ℝ | H q.1 ≤ (q.2 : EReal)} := by
        ext ⟨z, r⟩
        simp
      rw [heq]
      exact hF_sc.translate_preimage_right (p, (0 : ℝ))
    have hrew : ∀ (z : E) (r : ℝ),
        (G z - (((lam⁻¹ - ρ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal)) ↔
          ((fun w ↦ H (p + w)) z + ((innerₗ E z ((lam⁻¹ - ρ) • p) +
            ((lam⁻¹ - ρ) / 2 * ‖p‖ ^ 2 - c) : ℝ) : EReal) ≤ (r : EReal)) := by
      intro z r
      have hnorm : ‖p + z‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, z⟫ + ‖z‖ ^ 2 := norm_add_sq_real p z
      have hquad : -c - (lam⁻¹ - ρ) / 2 * ‖z‖ ^ 2 =
          -((lam⁻¹ - ρ) / 2 * ‖p + z‖ ^ 2) +
            (innerₗ E z ((lam⁻¹ - ρ) • p) + ((lam⁻¹ - ρ) / 2 * ‖p‖ ^ 2 - c)) := by
        rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm p z, hnorm]
        ring
      have heq : G z - (((lam⁻¹ - ρ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal) =
          (fun w ↦ H (p + w)) z + ((innerₗ E z ((lam⁻¹ - ρ) • p) +
            ((lam⁻¹ - ρ) / 2 * ‖p‖ ^ 2 - c) : ℝ) : EReal) := by
        simp only [G, H, sub_eq_add_neg, add_assoc]
        rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add]
        congr 2
      rw [heq]
    convert (TauCeti.convex_epigraph_add_affine_iff (innerₗ E) ((lam⁻¹ - ρ) • p)
      ((lam⁻¹ - ρ) / 2 * ‖p‖ ^ 2 - c) (f := fun z ↦ H (p + z))).mpr hH_tr using 1
    ext ⟨z, r⟩
    exact hrew z r
  have hκ_base : 0 < lam⁻¹ - ρ := by
    have h1 : ρ * lam < lam⁻¹ * lam := by rw [inv_mul_cancel₀ hlam.ne']; exact hrho
    exact sub_pos.mpr (lt_of_mul_lt_mul_right h1 hlam.le)
  have hκ : 0 < δ⁻¹ * (lam⁻¹ - ρ) := mul_pos (inv_pos.mpr hδ) hκ_base
  have hV_sc : VariationalAnalysis.IsStronglyConvexWith (δ⁻¹ * (lam⁻¹ - ρ))
      (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * G z) :=
    isStronglyConvexWith_coe_mul (inv_pos.mpr hδ) hG_sc
  have hG_lsc : LowerSemicontinuous G := by
    have hF_tr : LowerSemicontinuous (fun z ↦ F (p + z)) :=
      (lowerSemicontinuous_proxEnergy hlsc lam x).comp (continuous_const.add continuous_id)
    simpa only [G, sub_eq_add_neg, ← EReal.coe_neg] using
      lowerSemicontinuous_add_continuous_coe hF_tr continuous_const
  have hV_lsc : LowerSemicontinuous (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * G z) :=
    lowerSemicontinuous_coe_mul_of_pos (inv_pos.mpr hδ) hG_lsc
  have hG_bot : ∀ z : E, G z ≠ ⊥ := fun z ↦ by
    have hF_bot : F (p + z) ≠ ⊥ := proxEnergy_ne_bot (hprop.ne_bot (p + z)) lam x
    rw [show G z = F (p + z) + ((-c : ℝ) : EReal) by simp [G, sub_eq_add_neg, EReal.coe_neg]]
    simp [hF_bot]
  have hV_bot : ∀ z : E, ((δ⁻¹ : ℝ) : EReal) * G z ≠ ⊥ := fun z ↦ by
    rcases eq_or_ne (G z) ⊤ with htop | htop
    · rw [htop, EReal.coe_mul_top_of_pos (inv_pos.mpr hδ)]
      simp
    · lift G z to ℝ using ⟨htop, hG_bot z⟩ with r
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _
  have hint_G : (interior {z : E | ((δ⁻¹ : ℝ) : EReal) * G z ≠ ⊤}).Nonempty := by
    have hdom_G : {z : E | ((δ⁻¹ : ℝ) : EReal) * G z ≠ ⊤} =
        (fun z ↦ p + z) ⁻¹' {y : E | f y ≠ ⊤} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, G, F, proxEnergy_apply]
      rcases eq_or_ne (f (p + z)) ⊤ with htop | htop
      · simp [htop, EReal.coe_mul_top_of_pos (inv_pos.mpr hδ)]
      · have hfy : f (p + z) = ((f (p + z)).toReal : EReal) :=
          (EReal.coe_toReal htop (hprop.ne_bot _)).symm
        rw [hfy, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul]
        simp only [EReal.coe_ne_top]
    obtain ⟨y₀, hy₀⟩ := hint
    have hopen : IsOpen ((fun z ↦ p + z) ⁻¹' interior {y : E | f y ≠ ⊤}) :=
      isOpen_interior.preimage (continuous_const.add continuous_id)
    refine ⟨y₀ - p, ?_⟩
    rw [hdom_G]
    exact (interior_maximal (Set.preimage_mono interior_subset) hopen)
      (by simp only [Set.mem_preimage, add_sub_cancel]; exact hy₀)
  have hZ : 0 < MeasureTheory.logConcaveERealPartition (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * G z) :=
    MeasureTheory.logConcaveERealPartition_pos_of_nonempty_interior hκ hV_sc hV_lsc hV_bot hint_G
  have hprob_lc : IsProbabilityMeasure
      (MeasureTheory.logConcaveERealMeasure (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * G z)) :=
    MeasureTheory.isProbabilityMeasure_logConcaveERealMeasure hκ hV_sc hV_lsc hV_bot hZ
  have hprob : IsProbabilityMeasure (gibbsMeasure G δ) := by
    rw [gibbsMeasure_eq_logConcaveERealMeasure]
    exact hprob_lc
  have hint_id : Integrable (id : E → E) (gibbsMeasure G δ) := by
    rw [gibbsMeasure_eq_logConcaveERealMeasure]
    exact (MeasureTheory.memLp_id_two_logConcaveERealMeasure hκ hV_sc hV_lsc hV_bot hZ).integrable
      one_le_two
  rw [proxEstimator_eq_integral_gibbsMeasure hlsc hδ hlam x, ← gibbsMeasure_map_add F p c δ]
  change (∫ y : E, id y ∂(gibbsMeasure G δ).map (fun z ↦ p + z)) - p = ∫ z, z ∂(gibbsMeasure G δ)
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  change (∫ z : E, (fun _ ↦ p) z + id z ∂(gibbsMeasure G δ)) - p = ∫ z, z ∂(gibbsMeasure G δ)
  rw [integral_add (integrable_const p) hint_id, integral_const, probReal_univ, one_smul,
    add_sub_cancel_left]
  rfl

end Estimators

end GibbsAndGaussian

/-! ### Covariance bound for strongly log-concave measures -/

section StronglyLogConcaveCovariance

/-- Finite second moment for the probability measure `logConcaveERealMeasure V` of a proper, lower
semicontinuous, `μ`-strongly convex potential (`0 < μ`) with positive partition integral. -/
theorem hasFiniteMoment_two_logConcaveERealMeasure_of_strongConvex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℝ} {V : E → EReal} (hμ : 0 < μ)
    (hprop : VariationalAnalysis.IsProperPotential V) (hlsc : LowerSemicontinuous V)
    (hV : VariationalAnalysis.IsStronglyConvexWith μ V)
    (hZ : 0 < MeasureTheory.logConcaveERealPartition V) :
    TauCeti.HasFiniteMoment 2 (MeasureTheory.logConcaveERealMeasure V) :=
  MeasureTheory.hasFiniteMoment_logConcaveERealMeasure hμ hV hlsc hprop.ne_bot hZ
    ENNReal.ofNat_ne_top

/-- Directional Brascamp–Lieb variance bound for the probability measure
`logConcaveERealMeasure V` of a proper, lower semicontinuous, `μ`-strongly convex potential
(`0 < μ`) with positive partition integral: `Var(⟨a, Y⟩) ≤ ‖a‖ ^ 2 / μ` for every `a : E`. -/
theorem variance_inner_logConcaveERealMeasure_le_of_strongConvex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℝ} {V : E → EReal} (hμ : 0 < μ)
    (hprop : VariationalAnalysis.IsProperPotential V) (hlsc : LowerSemicontinuous V)
    (hV : VariationalAnalysis.IsStronglyConvexWith μ V)
    (hZ : 0 < MeasureTheory.logConcaveERealPartition V) (a : E) :
    variance (fun y : E ↦ ⟪a, y⟫) (MeasureTheory.logConcaveERealMeasure V) ≤ ‖a‖ ^ 2 / μ := by
  have heq : (fun y : E ↦ ⟪a, y⟫) = fun y : E ↦ ⟪y, a⟫ :=
    funext fun y ↦ (real_inner_comm a y).symm
  rw [heq]
  exact MeasureTheory.variance_inner_logConcaveERealMeasure_le hμ hV hlsc hprop.ne_bot hZ a

/-- Loewner covariance matrix bound for the probability measure `logConcaveERealMeasure V` of a
proper, lower semicontinuous, `μ`-strongly convex potential on `EuclideanSpace ℝ (Fin n)` (`0 < μ`)
with positive partition integral: `Cov(Y) ≤ μ⁻¹ • 1`. -/
theorem covMatrix_logConcaveERealMeasure_le_of_strongConvex {n : ℕ} {μ : ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EReal} (hμ : 0 < μ)
    (hprop : VariationalAnalysis.IsProperPotential V) (hlsc : LowerSemicontinuous V)
    (hV : VariationalAnalysis.IsStronglyConvexWith μ V)
    (hZ : 0 < MeasureTheory.logConcaveERealPartition V) :
    TauCeti.covMatrix (MeasureTheory.logConcaveERealMeasure V) ≤
      μ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  MeasureTheory.covMatrix_logConcaveERealMeasure_le hμ hV hlsc hprop.ne_bot hZ

end StronglyLogConcaveCovariance

end Papers.arxiv_2607_08670
