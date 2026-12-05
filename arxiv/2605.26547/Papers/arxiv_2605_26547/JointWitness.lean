module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2605_26547.Assumptions
public import Papers.arxiv_2605_26547.Defs
public import Papers.arxiv_2605_26547.HarmonicSums

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_26547.StochasticAlgorithm
import Papers.arxiv_2605_26547.MainTheorem

/-!
# Intended-Domain Non-Vacuity Witness for Stochastic Zeroth-Order Guarantees

Concrete, non-degenerate `64`-dimensional stochastic quadratic model (`L = 1`, `μ = 1`, `σ = 1`,
`T = 1`, `δ = 1 / 2`) witnessing that all standing and local assumptions of `arXiv:2605.26547v2`
are jointly inhabited, and instantiating all four headline guarantees:

* `Papers.arxiv_2605_26547.jointWitness_nonvanishing_gradients`,
* `Papers.arxiv_2605_26547.jointWitness_main_rate`,
* `Papers.arxiv_2605_26547.jointWitness_simplified_rate`,
* `Papers.arxiv_2605_26547.jointWitness_oracle_complexity`.

## Main declarations

* `Papers.arxiv_2605_26547.jointMeanObj`, `Papers.arxiv_2605_26547.jointInitPoint`,
  `Papers.arxiv_2605_26547.jointStochObj`, `Papers.arxiv_2605_26547.jointSampleMeasure`,
  `Papers.arxiv_2605_26547.jointStochMeasure`, `Papers.arxiv_2605_26547.jointDir`,
  `Papers.arxiv_2605_26547.jointSample`: concrete `d = 64` stochastic quadratic domain model.
* `Papers.arxiv_2605_26547.jointMeanObj_hasLipschitzGradient`,
  `Papers.arxiv_2605_26547.jointMeanObj_strongConvexOn`,
  `Papers.arxiv_2605_26547.jointMeanObj_isMinOn_zero`,
  `Papers.arxiv_2605_26547.jointInitPoint_ne_zero`,
  `Papers.arxiv_2605_26547.jointStochObj_hasStochasticSmoothness`,
  `Papers.arxiv_2605_26547.jointStochObj_hasUnbiasedStochasticGrad`,
  `Papers.arxiv_2605_26547.jointStochObj_hasCondSubGaussianNoise`,
  `Papers.arxiv_2605_26547.measurable_uncurry_jointStochObj`,
  `Papers.arxiv_2605_26547.hasLaw_jointDir`, `Papers.arxiv_2605_26547.hasLaw_jointSample`,
  `Papers.arxiv_2605_26547.iIndep_jointDir_jointSample`: verification of all standing and local
  hypotheses.
* `Papers.arxiv_2605_26547.jointWitness_nonvanishing_gradients`,
  `Papers.arxiv_2605_26547.jointWitness_main_rate`,
  `Papers.arxiv_2605_26547.jointWitness_simplified_rate`,
  `Papers.arxiv_2605_26547.jointWitness_oracle_complexity`: joint instantiations of all headline
  theorems and corollaries.

## Source correspondence

* Non-vacuity and intended-domain checks for `\label{prop:nonvanishing_gradients}`, and
  `\label{cor:oracle_complexity}`
  (`zo_hp_stochastic_subgaussian_arxiv.tex`, `arXiv:2605.26547v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace

/-! ### 1. Domain Objects (`d = 64`, `L = μ = σ = 1`) -/

section DomainObjects

/-- Concrete `64`-dimensional mean objective `f x = ‖x‖ ^ 2 / 2` (`L = 1`, `μ = 1`, `xStar = 0`). -/
def jointMeanObj (x : EuclideanSpace ℝ (Fin 64)) : ℝ :=
  ‖x‖ ^ 2 / 2

/-- Defining formula for `Papers.arxiv_2605_26547.jointMeanObj`. -/
theorem jointMeanObj_def (x : EuclideanSpace ℝ (Fin 64)) :
    jointMeanObj x = ‖x‖ ^ 2 / 2 :=
  by rfl

/-- Nonzero initial point `x₀ = e₀` in `EuclideanSpace ℝ (Fin 64)` with `Δ₀ = 1 / 2`. -/
def jointInitPoint : EuclideanSpace ℝ (Fin 64) :=
  EuclideanSpace.single 0 1

/-- Defining formula for `Papers.arxiv_2605_26547.jointInitPoint`. -/
theorem jointInitPoint_def :
    jointInitPoint = EuclideanSpace.single (0 : Fin 64) (1 : ℝ) :=
  by rfl

/-- Concrete stochastic objective `F x b = ‖x‖ ^ 2 / 2 + (if b then 1 else -1) * x 0`. -/
def jointStochObj (x : EuclideanSpace ℝ (Fin 64)) (b : Bool) : ℝ :=
  ‖x‖ ^ 2 / 2 + (if b then 1 else -1) * x 0

/-- Defining formula for `Papers.arxiv_2605_26547.jointStochObj`. -/
theorem jointStochObj_def (x : EuclideanSpace ℝ (Fin 64)) (b : Bool) :
    jointStochObj x b = ‖x‖ ^ 2 / 2 + (if b then 1 else -1) * x 0 :=
  by rfl

/-- Symmetric Bernoulli oracle law `ν = (1/2) δ_true + (1/2) δ_false` on `Bool`. -/
def jointSampleMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

/-- Defining formula for `Papers.arxiv_2605_26547.jointSampleMeasure`. -/
theorem jointSampleMeasure_def :
    jointSampleMeasure =
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false :=
  by rfl

/-- `jointSampleMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_jointSampleMeasure : IsProbabilityMeasure jointSampleMeasure :=
  ⟨by simp [jointSampleMeasure_def, ENNReal.inv_two_add_inv_two]⟩

/-- Canonical product probability measure `P` on `(ℕ → EuclideanSpace ℝ (Fin 64)) × (ℕ → Bool)`
combining i.i.d. `stdGaussian` directions and i.i.d. `jointSampleMeasure` oracle draws. -/
def jointStochMeasure : Measure ((ℕ → EuclideanSpace ℝ (Fin 64)) × (ℕ → Bool)) :=
  (Measure.infinitePi (fun _ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 64)))).prod
    (Measure.infinitePi (fun _ ↦ jointSampleMeasure))

/-- Defining formula for `Papers.arxiv_2605_26547.jointStochMeasure`. -/
theorem jointStochMeasure_def :
    jointStochMeasure =
      (Measure.infinitePi (fun _ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 64)))).prod
        (Measure.infinitePi (fun _ ↦ jointSampleMeasure)) :=
  by rfl

/-- Direction process `u t ω = ω.1 t`. -/
def jointDir (t : ℕ) (ω : (ℕ → EuclideanSpace ℝ (Fin 64)) × (ℕ → Bool)) :
    EuclideanSpace ℝ (Fin 64) :=
  ω.1 t

/-- Defining formula for `Papers.arxiv_2605_26547.jointDir`. -/
theorem jointDir_def (t : ℕ) (ω : (ℕ → EuclideanSpace ℝ (Fin 64)) × (ℕ → Bool)) :
    jointDir t ω = ω.1 t :=
  by rfl

/-- Sample process `ξ t ω = ω.2 t`. -/
def jointSample (t : ℕ) (ω : (ℕ → EuclideanSpace ℝ (Fin 64)) × (ℕ → Bool)) : Bool :=
  ω.2 t

/-- Defining formula for `Papers.arxiv_2605_26547.jointSample`. -/
theorem jointSample_def (t : ℕ) (ω : (ℕ → EuclideanSpace ℝ (Fin 64)) × (ℕ → Bool)) :
    jointSample t ω = ω.2 t :=
  by rfl

end DomainObjects

/-! ### 2. Standing and Local Hypotheses -/

section Hypotheses

private lemma inner_e0_eq (y : EuclideanSpace ℝ (Fin 64)) :
    ⟪EuclideanSpace.single (0 : Fin 64) (1 : ℝ), y⟫_ℝ = y 0 := by
  rw [PiLp.inner_apply]
  simp [EuclideanSpace.single]

private lemma hasGradientAt_jointMeanObj (x : EuclideanSpace ℝ (Fin 64)) :
    HasGradientAt jointMeanObj x x :=
  (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 64))).hasFDerivAt x

private lemma jointMeanObj_gradient (x : EuclideanSpace ℝ (Fin 64)) :
    gradient jointMeanObj x = x :=
  (hasGradientAt_jointMeanObj x).gradient

private lemma hasGradientAt_jointStochObj (x : EuclideanSpace ℝ (Fin 64)) (b : Bool) :
    HasGradientAt (fun y ↦ jointStochObj y b)
      (x + (if b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 64) 1) x := by
  have hf1 : HasFDerivAt jointMeanObj (InnerProductSpace.toDual ℝ _ x) x :=
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 64))).hasFDerivAt x
  have he0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 64) ↦ y 0)
      (InnerProductSpace.toDual ℝ _ (EuclideanSpace.single (0 : Fin 64) (1 : ℝ))) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 64) ↦ y 0) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 64))
          (EuclideanSpace.single (0 : Fin 64) (1 : ℝ)) := by
      ext y
      exact (inner_e0_eq y).symm
    rw [hfun]
    exact ContinuousLinearMap.hasFDerivAt _
  have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 64) ↦ (if b then (1 : ℝ) else -1) * y 0)
      ((if b then (1 : ℝ) else -1) •
        InnerProductSpace.toDual ℝ _ (EuclideanSpace.single (0 : Fin 64) (1 : ℝ))) x :=
    he0.const_mul (if b then (1 : ℝ) else -1)
  have hsum : HasFDerivAt (fun y ↦ jointStochObj y b)
      (InnerProductSpace.toDual ℝ _ x + (if b then (1 : ℝ) else -1) •
        InnerProductSpace.toDual ℝ _ (EuclideanSpace.single (0 : Fin 64) (1 : ℝ))) x :=
    hf1.add hf2
  rw [← map_smul, ← map_add] at hsum
  exact hsum

private lemma jointStochObj_gradient (x : EuclideanSpace ℝ (Fin 64)) (b : Bool) :
    gradient (fun y ↦ jointStochObj y b) x =
      x + (if b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 64) 1 :=
  (hasGradientAt_jointStochObj x b).gradient

/-- Smoothness `HasLipschitzGradient 1 jointMeanObj`. -/
theorem jointMeanObj_hasLipschitzGradient :
    HasLipschitzGradient 1 jointMeanObj := by
  rw [hasLipschitzGradient_iff]
  refine ⟨fun x ↦ (hasGradientAt_jointMeanObj x).differentiableAt, fun x y ↦ ?_⟩
  rw [jointMeanObj_gradient, jointMeanObj_gradient, one_mul]

/-- Strong convexity `StrongConvexOn Set.univ 1 jointMeanObj`. -/
theorem jointMeanObj_strongConvexOn :
    StrongConvexOn Set.univ 1 jointMeanObj := by
  rw [strongConvexOn_univ_iff_tangent_gradient jointMeanObj_hasLipschitzGradient.differentiable]
  intro x y
  rw [jointMeanObj_gradient, jointMeanObj_def, jointMeanObj_def]
  have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm x y]
  have hinn : ⟪x, y - x⟫_ℝ = ⟪x, y⟫_ℝ - ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Global optimality of `0` for `jointMeanObj`. -/
theorem jointMeanObj_isMinOn_zero :
    IsMinOn jointMeanObj Set.univ 0 := by
  intro x _
  change jointMeanObj 0 ≤ jointMeanObj x
  rw [jointMeanObj_def, jointMeanObj_def, norm_zero]
  simpa using div_nonneg (sq_nonneg ‖x‖) (by norm_num : (0 : ℝ) ≤ 2)

/-- Nondegeneracy `jointInitPoint ≠ 0`. -/
theorem jointInitPoint_ne_zero :
    jointInitPoint ≠ 0 := by
  intro h0
  have hn : ‖jointInitPoint‖ = 1 := by simp [jointInitPoint_def]
  simp [h0] at hn

/-- Initial optimality gap `jointMeanObj jointInitPoint - jointMeanObj 0 = 1 / 2`. -/
theorem jointMeanObj_init_sub_zero :
    jointMeanObj jointInitPoint - jointMeanObj 0 = 1 / 2 := by
  have hn : ‖jointInitPoint‖ = 1 := by simp [jointInitPoint_def]
  rw [jointMeanObj_def, jointMeanObj_def, hn, norm_zero]
  norm_num

/-- Almost-sure `1`-smoothness of `jointStochObj (·; b)` under `jointSampleMeasure`. -/
theorem jointStochObj_hasStochasticSmoothness :
    HasStochasticSmoothness jointSampleMeasure 1 jointStochObj := by
  rw [hasStochasticSmoothness_iff]
  refine ae_of_all _ fun b ↦ ?_
  rw [hasLipschitzGradient_iff]
  refine ⟨fun x ↦ (hasGradientAt_jointStochObj x b).differentiableAt, fun x y ↦ ?_⟩
  rw [jointStochObj_gradient, jointStochObj_gradient, add_sub_add_right_eq_sub, one_mul]

private lemma integral_jointSampleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂jointSampleMeasure = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  have h1 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [jointSampleMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

/-- Unbiasedness of `jointStochObj` relative to `jointMeanObj` under `jointSampleMeasure`. -/
theorem jointStochObj_hasUnbiasedStochasticGrad :
    HasUnbiasedStochasticGrad jointSampleMeasure jointMeanObj jointStochObj := by
  rw [hasUnbiasedStochasticGrad_iff]
  intro x
  refine ⟨Integrable.of_finite, ?_⟩
  rw [integral_jointSampleMeasure, jointStochObj_gradient x true, jointStochObj_gradient x false,
    jointMeanObj_gradient x]
  simp only [↓reduceIte, Bool.false_eq_true]
  module

/-- Conditional sub-Gaussian noise (`σ = 1`) for `jointStochObj` under `jointSampleMeasure`. -/
theorem jointStochObj_hasCondSubGaussianNoise :
    HasCondSubGaussianNoise jointSampleMeasure 1 jointMeanObj jointStochObj := by
  rw [hasCondSubGaussianNoise_iff]
  refine ⟨one_pos, fun x lam _hlam0 _ ↦ ⟨Integrable.of_finite, ?_⟩⟩
  have hnoise (b : Bool) : ‖zoStochNoise jointMeanObj jointStochObj x b‖ = 1 := by
    rw [zoStochNoise_apply, jointMeanObj_gradient, jointStochObj_gradient,
      sub_add_cancel_left, norm_neg, norm_smul]
    have hunit : ‖EuclideanSpace.single (0 : Fin 64) (1 : ℝ)‖ = 1 := by simp
    rw [hunit, mul_one]
    cases b <;> norm_num
  rw [integral_jointSampleMeasure]
  simp only [hnoise, one_pow, mul_one, smul_eq_mul]
  linarith

/-- Joint measurability of `Function.uncurry jointStochObj`. -/
theorem measurable_uncurry_jointStochObj :
    Measurable (Function.uncurry jointStochObj) := by
  have hnorm : Measurable (fun p : EuclideanSpace ℝ (Fin 64) × Bool ↦ ‖p.1‖ ^ 2 / 2) :=
    ((continuous_norm.measurable.comp measurable_fst).pow_const 2).div_const 2
  have hsign : Measurable (fun p : EuclideanSpace ℝ (Fin 64) × Bool ↦
      if p.2 then (1 : ℝ) else -1) :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp measurable_snd
  have hcoord : Measurable (fun p : EuclideanSpace ℝ (Fin 64) × Bool ↦ p.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 64 ↦ ℝ) 0).measurable.comp measurable_fst
  exact hnorm.add (hsign.mul hcoord)

/-- Each `jointDir t` has law `stdGaussian (EuclideanSpace ℝ (Fin 64))` under
`jointStochMeasure`. -/
theorem hasLaw_jointDir (t : ℕ) :
    ProbabilityTheory.HasLaw (jointDir t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 64))) jointStochMeasure := by
  have hmeas : Measurable (jointDir t) := (measurable_pi_apply t).comp measurable_fst
  refine ⟨hmeas.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, jointStochMeasure_def]
  have hpre :
      jointDir t ⁻¹' s = ((fun x : ℕ → EuclideanSpace ℝ (Fin 64) ↦ x t) ⁻¹' s) ×ˢ univ := by
    ext ω
    simp [jointDir_def]
  rw [hpre, Measure.prod_prod, measure_univ, mul_one,
    ← Measure.map_apply (measurable_pi_apply t) hs,
    Measure.infinitePi_map_eval
      (fun _ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 64))) t]

/-- Each `jointSample t` has law `jointSampleMeasure` under `jointStochMeasure`. -/
theorem hasLaw_jointSample (t : ℕ) :
    ProbabilityTheory.HasLaw (jointSample t) jointSampleMeasure jointStochMeasure := by
  have hmeas : Measurable (jointSample t) := (measurable_pi_apply t).comp measurable_snd
  refine ⟨hmeas.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, jointStochMeasure_def]
  have hpre : jointSample t ⁻¹' s = univ ×ˢ ((fun y : ℕ → Bool ↦ y t) ⁻¹' s) := by
    ext ω
    simp [jointSample_def]
  rw [hpre, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.map_apply (measurable_pi_apply t) hs,
    Measure.infinitePi_map_eval (fun _ ↦ jointSampleMeasure) t]

/-- Joint σ-algebra independence of `(jointDir t)` and `(jointSample t)` across all `t : ℕ`
under `jointStochMeasure`. -/
theorem iIndep_jointDir_jointSample :
    ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (jointDir t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (jointSample t) inferInstance)) jointStochMeasure := by
  classical
  let P₁ : Measure (ℕ → EuclideanSpace ℝ (Fin 64)) :=
    Measure.infinitePi (fun _ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 64)))
  let P₂ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ jointSampleMeasure)
  have hindep1 : ProbabilityTheory.iIndepFun
      (fun t (x : ℕ → EuclideanSpace ℝ (Fin 64)) ↦ x t) P₁ :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 64)))
      (X := fun _ (x : EuclideanSpace ℝ (Fin 64)) ↦ x) (fun _ ↦ measurable_id)
  have hindep2 : ProbabilityTheory.iIndepFun (fun t (y : ℕ → Bool) ↦ y t) P₂ :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ jointSampleMeasure) (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  rw [ProbabilityTheory.iIndep_iff]
  intro s A hA
  have hleft : ∀ t, Sum.inl t ∈ s →
      ∃ U : Set (ℕ → EuclideanSpace ℝ (Fin 64)),
        MeasurableSet[MeasurableSpace.comap (fun x : ℕ → EuclideanSpace ℝ (Fin 64) ↦ x t)
          inferInstance] U ∧ A (Sum.inl t) = Prod.fst ⁻¹' U := by
    intro t ht
    obtain ⟨B, hB, hAB⟩ := hA (Sum.inl t) ht
    have hAB' : A (Sum.inl t) =
        Prod.fst ⁻¹' ((fun x : ℕ → EuclideanSpace ℝ (Fin 64) ↦ x t) ⁻¹' B) := by
      ext ω
      have hmem : ω ∈ A (Sum.inl t) ↔ ω ∈ jointDir t ⁻¹' B := by rw [hAB]
      simpa [jointDir_def] using hmem
    exact ⟨(fun x : ℕ → EuclideanSpace ℝ (Fin 64) ↦ x t) ⁻¹' B, ⟨B, hB, rfl⟩, hAB'⟩
  have hright : ∀ t, Sum.inr t ∈ s →
      ∃ V : Set (ℕ → Bool),
        MeasurableSet[MeasurableSpace.comap (fun y : ℕ → Bool ↦ y t) inferInstance] V ∧
          A (Sum.inr t) = Prod.snd ⁻¹' V := by
    intro t ht
    obtain ⟨B, hB, hAB⟩ := hA (Sum.inr t) ht
    have hAB' : A (Sum.inr t) = Prod.snd ⁻¹' ((fun y : ℕ → Bool ↦ y t) ⁻¹' B) := by
      ext ω
      have hmem : ω ∈ A (Sum.inr t) ↔ ω ∈ jointSample t ⁻¹' B := by rw [hAB]
      simpa [jointSample_def] using hmem
    exact ⟨(fun y : ℕ → Bool ↦ y t) ⁻¹' B, ⟨B, hB, rfl⟩, hAB'⟩
  let s₁ : Finset ℕ := (s.filter (fun i ↦ i.isLeft)).image (Sum.elim id (fun _ ↦ 0))
  let s₂ : Finset ℕ := (s.filter (fun i ↦ ¬i.isLeft)).image (Sum.elim (fun _ ↦ 0) id)
  let U : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin 64)) := fun t ↦
    if ht : Sum.inl t ∈ s then (hleft t ht).choose else univ
  let V : ℕ → Set (ℕ → Bool) := fun t ↦
    if ht : Sum.inr t ∈ s then (hright t ht).choose else univ
  have hU_meas : ∀ t ∈ s₁,
      MeasurableSet[MeasurableSpace.comap (fun x : ℕ → EuclideanSpace ℝ (Fin 64) ↦ x t)
        inferInstance] (U t) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, hti⟩
    cases i with
    | inl k =>
      dsimp only [Sum.elim_inl, id_eq] at hti
      subst hti
      have hk : Sum.inl k ∈ s := (Finset.mem_filter.mp hi).1
      simpa [U, hk] using (hleft k hk).choose_spec.1
    | inr k => simp at hi
  have hV_meas : ∀ t ∈ s₂,
      MeasurableSet[MeasurableSpace.comap (fun y : ℕ → Bool ↦ y t) inferInstance] (V t) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, hti⟩
    cases i with
    | inl k => simp at hi
    | inr k =>
      dsimp only [Sum.elim_inr, id_eq] at hti
      subst hti
      have hk : Sum.inr k ∈ s := (Finset.mem_filter.mp hi).1
      simpa [V, hk] using (hright k hk).choose_spec.1
  have hinter : (⋂ i ∈ s, A i) = (⋂ t ∈ s₁, U t) ×ˢ (⋂ t ∈ s₂, V t) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_prod]
    constructor
    · intro hω
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
        cases i with
        | inl k =>
          dsimp only [Sum.elim_inl, id_eq]
          have hk : Sum.inl k ∈ s := (Finset.mem_filter.mp hi).1
          have hmem := hω (Sum.inl k) hk
          rw [(hleft k hk).choose_spec.2] at hmem
          simpa [U, hk] using hmem
        | inr k => simp at hi
      · rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
        cases i with
        | inl k => simp at hi
        | inr k =>
          dsimp only [Sum.elim_inr, id_eq]
          have hk : Sum.inr k ∈ s := (Finset.mem_filter.mp hi).1
          have hmem := hω (Sum.inr k) hk
          rw [(hright k hk).choose_spec.2] at hmem
          simpa [V, hk] using hmem
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | inl k =>
        have hk₁ : k ∈ s₁ :=
          Finset.mem_image.mpr ⟨Sum.inl k, Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩
        have hmem := h1 k hk₁
        simp only [U, hi, ↓reduceDIte] at hmem
        rw [(hleft k hi).choose_spec.2]
        exact hmem
      | inr k =>
        have hk₂ : k ∈ s₂ :=
          Finset.mem_image.mpr ⟨Sum.inr k, Finset.mem_filter.mpr ⟨hi, by simp⟩, rfl⟩
        have hmem := h2 k hk₂
        simp only [V, hi, ↓reduceDIte] at hmem
        rw [(hright k hi).choose_spec.2]
        exact hmem
  have hP1 : P₁ (⋂ t ∈ s₁, U t) = ∏ t ∈ s₁, P₁ (U t) :=
    (ProbabilityTheory.iIndep_iff _ _).mp hindep1.iIndep s₁ hU_meas
  have hP2 : P₂ (⋂ t ∈ s₂, V t) = ∏ t ∈ s₂, P₂ (V t) :=
    (ProbabilityTheory.iIndep_iff _ _).mp hindep2.iIndep s₂ hV_meas
  have hprod1 :
      (∏ t ∈ s₁, P₁ (U t)) = ∏ i ∈ s.filter (fun i ↦ i.isLeft), jointStochMeasure (A i) := by
    refine Finset.prod_nbij' (fun t ↦ Sum.inl t) (Sum.elim id (fun _ ↦ 0)) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      cases i with
      | inl k => exact hi
      | inr k => simp at hi
    · intro i hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      cases i with
      | inl k => rfl
      | inr k => simp at hi
    · intro i hi
      cases i with
      | inl k => rfl
      | inr k => simp at hi
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      cases i with
      | inl k =>
        have hk : Sum.inl k ∈ s := (Finset.mem_filter.mp hi).1
        have hpre : A (Sum.inl k) = U k ×ˢ univ := by
          simp only [U, hk, ↓reduceDIte]
          exact (hleft k hk).choose_spec.2.trans (Set.prod_univ.symm)
        dsimp only [Sum.elim_inl, id_eq]
        rw [jointStochMeasure_def, hpre, Measure.prod_prod, measure_univ, mul_one]
      | inr k => simp at hi
  have hprod2 :
      (∏ t ∈ s₂, P₂ (V t)) = ∏ i ∈ s.filter (fun i ↦ ¬i.isLeft), jointStochMeasure (A i) := by
    refine Finset.prod_nbij' (fun t ↦ Sum.inr t) (Sum.elim (fun _ ↦ 0) id) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      cases i with
      | inl k => simp at hi
      | inr k => exact hi
    · intro i hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      cases i with
      | inl k => simp at hi
      | inr k => rfl
    · intro i hi
      cases i with
      | inl k => simp at hi
      | inr k => rfl
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      cases i with
      | inl k => simp at hi
      | inr k =>
        have hk : Sum.inr k ∈ s := (Finset.mem_filter.mp hi).1
        have hpre : A (Sum.inr k) = univ ×ˢ V k := by
          simp only [V, hk, ↓reduceDIte]
          exact (hright k hk).choose_spec.2.trans (Set.univ_prod.symm)
        dsimp only [Sum.elim_inr, id_eq]
        rw [jointStochMeasure_def, hpre, Measure.prod_prod, measure_univ, one_mul]
  calc jointStochMeasure (⋂ i ∈ s, A i)
      = (P₁.prod P₂) ((⋂ t ∈ s₁, U t) ×ˢ (⋂ t ∈ s₂, V t)) := by
        rw [hinter, jointStochMeasure_def]
    _ = P₁ (⋂ t ∈ s₁, U t) * P₂ (⋂ t ∈ s₂, V t) := Measure.prod_prod _ _
    _ = (∏ t ∈ s₁, P₁ (U t)) * (∏ t ∈ s₂, P₂ (V t)) := by rw [hP1, hP2]
    _ = (∏ i ∈ s.filter (fun i ↦ i.isLeft), jointStochMeasure (A i)) *
          (∏ i ∈ s.filter (fun i ↦ ¬i.isLeft), jointStochMeasure (A i)) := by rw [hprod1, hprod2]
    _ = ∏ i ∈ s, jointStochMeasure (A i) := Finset.prod_filter_mul_prod_filter_not _ _ _

/-- Verification of the high-dimensional condition `16 * log (6 * 1 / (1 / 2)) ≤ 64`. -/
theorem jointDim_cond :
    16 * Real.log (6 * ((1 : ℕ) : ℝ) / (1 / 2)) ≤ ((64 : ℕ) : ℝ) := by
  have hexp3 : (12 : ℝ) < Real.exp 3 := by
    have h1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have _hpow : (12 : ℝ) < (27 / 10 : ℝ) ^ 3 := by norm_num
    have hpow2 : (27 / 10 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
    have hpow3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog12 : Real.log 12 < 3 := by
    calc Real.log 12 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) hexp3
      _ = 3 := Real.log_exp 3
  norm_num
  linarith

end Hypotheses

/-! ### 3. Joint Non-Vacuity Witnesses for All Headline v2 Results -/

section HeadlineWitnesses

private lemma jointMeas_jointDir (s : ℕ) : Measurable (jointDir s) :=
  (measurable_pi_apply s).comp measurable_fst

private lemma jointMeas_jointSample (s : ℕ) : Measurable (jointSample s) :=
  (measurable_pi_apply s).comp measurable_snd

private lemma zoTimeScanConst_eq : zoTimeScanConst = 15000 := by
  rw [zoTimeScanConst_def, zoScanConst_def]
  norm_num

private lemma zoGamma_witness_le :
    zoGamma 1 (zoStochT0 64 1 1) 64 (1 / 2) 1 1 1 (1 / 2) ≤ zoStochT0 64 1 1 := by
  have hT0 : zoStochT0 64 1 1 = 2048 := by rw [zoStochT0_def]; norm_num
  rw [hT0, zoGamma_def, zoSParam_def, zoJT_def]
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog2 : Real.log (1 / (1 / 2 : ℝ)) < 1 := by
    have h2 : (1 / (1 / 2 : ℝ)) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log (1 / (1 / 2 : ℝ)) < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hJ_le : Nat.ceil (Real.log (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2048) / 2048) /
      Real.log 2) ≤ 1 := by
    refine Nat.ceil_le.mpr ?_
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast
    rw [div_le_one hlog2_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlogJ : Real.log (((1 + Nat.ceil (Real.log (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2048) /
      2048) / Real.log 2) : ℕ) : ℝ)) < 1 := by
    have hcast : ((1 + Nat.ceil (Real.log (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2048) / 2048) /
        Real.log 2) : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.add_le_add_left hJ_le 1)
    have hpos : (0 : ℝ) < ((1 + Nat.ceil (Real.log (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2048) /
        2048) / Real.log 2) : ℕ) : ℝ) := by positivity
    calc Real.log _ ≤ Real.log 2 := Real.log_le_log hpos hcast
      _ < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 1 := Real.log_exp 1
  have hlogT0 : Real.log (Real.exp 1 + 2048) ≤ 8 := by
    have hexp8 : Real.exp 1 + 2048 < Real.exp 8 := by
      have hgt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have _hpow : (2051 : ℝ) < (27 / 10 : ℝ) ^ 8 := by norm_num
      have hpow2 : (27 / 10 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) hgt.le 8
      have hpow3 : Real.exp 1 ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    calc Real.log (Real.exp 1 + 2048) ≤ Real.log (Real.exp 8) :=
          (Real.log_lt_log (by positivity) hexp8).le
      _ = 8 := Real.log_exp 8
  have hS_pos : 0 < Real.exp 1 + (Real.exp 1 + 2048 + 64 + 1 / 2 + 1 + 1⁻¹ + 1 ^ 2) := by
    positivity
  have hlogS_ge1 : 1 ≤ Real.log (Real.exp 1 +
      (Real.exp 1 + 2048 + 64 + 1 / 2 + 1 + 1⁻¹ + 1 ^ 2)) := by
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_le_log hexp_pos (by linarith)
  have hloglogS : Real.log (Real.log (Real.exp 1 +
      (Real.exp 1 + 2048 + 64 + 1 / 2 + 1 + 1⁻¹ + 1 ^ 2))) ≤ 10 := by
    have hlogS_le : Real.log (Real.exp 1 +
        (Real.exp 1 + 2048 + 64 + 1 / 2 + 1 + 1⁻¹ + 1 ^ 2)) < Real.exp 10 := by
      have h1 : Real.log (Real.exp 1 +
          (Real.exp 1 + 2048 + 64 + 1 / 2 + 1 + 1⁻¹ + 1 ^ 2)) ≤
          Real.exp 1 + (Real.exp 1 + 2048 + 64 + 1 / 2 + 1 + 1⁻¹ + 1 ^ 2) - 1 :=
        Real.log_le_sub_one_of_pos hS_pos
      have hexp10 : (2121 : ℝ) < Real.exp 10 := by
        have hgt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have _hpow : (2121 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
        have hpow2 : (27 / 10 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
          pow_le_pow_left₀ (by norm_num) hgt.le 10
        have hpow3 : Real.exp 1 ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      norm_num at h1 ⊢
      linarith
    calc Real.log (Real.log (Real.exp 1 +
            (Real.exp 1 + 2048 + 64 + 1 / 2 + 1 + 1⁻¹ + 1 ^ 2)))
        ≤ Real.log (Real.exp 10) := (Real.log_lt_log (by linarith) hlogS_le).le
      _ = 10 := Real.log_exp 10
  norm_num at hlog2 hlogJ hloglogS ⊢
  linarith

/-- Joint non-vacuity witness for `\label{prop:nonvanishing_gradients}`
(`measureReal_forall_le_gradient_zoStochIter_ne_zero_eq_one`) at `d = 64`, `T = 1`. -/
theorem jointWitness_nonvanishing_gradients :
    jointStochMeasure.real {ω | ∀ t ≤ 1,
      gradient jointMeanObj
        (zoStochIter jointStochObj 1 (zoStochT0 64 1 1)
          (zoStochAlpha 64 1 (zoStochT0 64 1 1))
          jointInitPoint jointDir jointSample t ω) ≠ 0} = 1 :=
  measureReal_forall_le_gradient_zoStochIter_ne_zero_eq_one
    (d := 64) (by norm_num)
    (L := 1) (μ := 1) (α := zoStochAlpha 64 1 (zoStochT0 64 1 1)) (T₀ := zoStochT0 64 1 1)
    one_pos one_pos
    (zoStochAlpha_pos (by norm_num) (zoStochT0_pos (by norm_num) one_pos one_pos))
    (zoStochT0_pos (by norm_num) one_pos one_pos)
    jointMeanObj_hasLipschitzGradient jointMeanObj_strongConvexOn jointMeanObj_isMinOn_zero
    jointInitPoint_ne_zero jointMeas_jointDir jointMeas_jointSample
    measurable_uncurry_jointStochObj hasLaw_jointDir iIndep_jointDir_jointSample 1

/-- Joint non-vacuity witness for Theorem 1 (`\label{thm:main_1}`,
`measureReal_zoStochIter_main_rate`) at `d = 64`, `T = 1`, `δ = 1 / 2`, `L = μ = σ = 1`. -/
theorem jointWitness_main_rate :
    let T₀ := zoStochT0 64 1 1
    let α := zoStochAlpha 64 1 T₀
    let Γ := zoGamma 1 T₀ 64 (1 / 2) 1 1 1 (1 / 2)
    ∃ C_abs M : ℝ, 1 ≤ C_abs ∧ 0 < M ∧
      1 - (1 / 2 : ℝ) ≤ jointStochMeasure.real
        {ω |
          (∀ K ≤ 1, ∀ k ≤ K,
            jointMeanObj
                (zoStochIter jointStochObj 1 T₀ α jointInitPoint jointDir jointSample k ω) -
              jointMeanObj 0 ≤
                zoCalC C_abs 15000 1 64 T₀ (1 / 2) 1 1 1 Γ * ((64 : ℕ) : ℝ) *
                  zoTheta 1 T₀ Γ / zoTk k T₀) ∧
          jointMeanObj
              (zoStochIter jointStochObj 1 T₀ α jointInitPoint jointDir jointSample 1 ω) -
            jointMeanObj 0 ≤
              zoCalC C_abs 15000 1 64 T₀ (1 / 2) 1 1 1 Γ * ((64 : ℕ) : ℝ) *
                zoTheta 1 T₀ Γ / (((1 : ℕ) : ℝ) + T₀) ∧
          jointMeanObj
              (zoStochIter jointStochObj 1 T₀ α jointInitPoint jointDir jointSample 1 ω) -
            jointMeanObj 0 ≤
              M * (zoCRho 15000 T₀ Γ * T₀ * (1 / 2) / (((1 : ℕ) : ℝ) + T₀) +
                zoCRho 15000 T₀ Γ ^ 2 *
                  (((64 : ℕ) : ℝ) * zoLambda 1 T₀ * Γ / (((1 : ℕ) : ℝ) + T₀)) *
                  (1 + Γ / T₀))} := by
  refine ⟨zoAbsConst, zoMainOrderConst 1 1 1, one_le_zoAbsConst,
    zoMainOrderConst_pos 1 1 1, ?_⟩
  have h := measureReal_zoStochIter_main_rate
    (d := 64) (T := 1) le_rfl (L := 1) (μ := 1) (α := zoStochAlpha 64 1 (zoStochT0 64 1 1))
    (T₀ := zoStochT0 64 1 1) (δ := 1 / 2) (Δ₀ := 1 / 2) (σ := 1)
    one_pos (by norm_num) (by norm_num) jointDim_cond
    jointMeanObj_hasLipschitzGradient jointMeanObj_strongConvexOn
    jointStochObj_hasStochasticSmoothness jointStochObj_hasUnbiasedStochasticGrad
    jointStochObj_hasCondSubGaussianNoise measurable_uncurry_jointStochObj
    jointMeanObj_isMinOn_zero jointInitPoint_ne_zero rfl rfl
    jointMeanObj_init_sub_zero.symm jointMeas_jointDir jointMeas_jointSample
    hasLaw_jointDir hasLaw_jointSample iIndep_jointDir_jointSample
  simpa only [zoTimeScanConst_eq] using h

/-- Joint non-vacuity witness for Corollary 2 (`\label{cor:main_1}`,
`measureReal_zoStochIter_simplified_rate`) at `d = 64`, `T = 1`, `δ = 1 / 2`, `κ = 1`. -/
theorem jointWitness_simplified_rate :
    let T₀ := zoStochT0 64 1 1
    let α := zoStochAlpha 64 1 T₀
    let Γ := zoGamma 1 T₀ 64 (1 / 2) 1 1 1 (1 / 2)
    ∃ C_sim : ℝ, 0 < C_sim ∧
      1 - (1 / 2 : ℝ) ≤ jointStochMeasure.real
        {ω | jointMeanObj
            (zoStochIter jointStochObj 1 T₀ α jointInitPoint jointDir jointSample 1 ω) -
              jointMeanObj 0 ≤
            C_sim * (T₀ * (1 / 2) / (((1 : ℕ) : ℝ) + T₀) +
              ((64 : ℕ) : ℝ) * zoLambda 1 T₀ * Γ / (((1 : ℕ) : ℝ) + T₀) * (1 + Γ / T₀))} := by
  refine ⟨zoSimplifiedConst 1 1 1 1, zoSimplifiedConst_pos 1 1 1 1, ?_⟩
  exact measureReal_zoStochIter_simplified_rate
    (d := 64) (T := 1) le_rfl (L := 1) (μ := 1) (α := zoStochAlpha 64 1 (zoStochT0 64 1 1))
    (T₀ := zoStochT0 64 1 1) (δ := 1 / 2) (Δ₀ := 1 / 2) (σ := 1) (κ := 1)
    one_pos one_pos (by norm_num) (by norm_num) jointDim_cond
    jointMeanObj_hasLipschitzGradient jointMeanObj_strongConvexOn
    jointStochObj_hasStochasticSmoothness jointStochObj_hasUnbiasedStochasticGrad
    jointStochObj_hasCondSubGaussianNoise measurable_uncurry_jointStochObj
    jointMeanObj_isMinOn_zero jointInitPoint_ne_zero rfl rfl
    jointMeanObj_init_sub_zero.symm (by simpa only [one_mul] using zoGamma_witness_le)
    jointMeas_jointDir jointMeas_jointSample hasLaw_jointDir hasLaw_jointSample
    iIndep_jointDir_jointSample

/-- Joint non-vacuity witness for Corollary 3 (`\label{cor:oracle_complexity}`,
`measureReal_zoStochIter_oracle_complexity`) at `d = 64`, `T = 1`, `δ = 1 / 2`, `κ = 1`. -/
theorem jointWitness_oracle_complexity :
    ∃ ε : ℝ, 0 < ε ∧
      1 - (1 / 2 : ℝ) ≤ jointStochMeasure.real
        {ω | jointMeanObj
            (zoStochIter jointStochObj 1 (zoStochT0 64 1 1)
              (zoStochAlpha 64 1 (zoStochT0 64 1 1))
              jointInitPoint jointDir jointSample 1 ω) -
            jointMeanObj 0 ≤ ε} := by
  let T₀ := zoStochT0 64 1 1
  let α := zoStochAlpha 64 1 T₀
  let Γ := zoGamma 1 T₀ 64 (1 / 2) 1 1 1 (1 / 2)
  let ε := zoSimplifiedConst 1 1 1 1 *
    (T₀ * (1 / 2) + ((64 : ℕ) : ℝ) * zoLambda 1 T₀ * Γ * (1 + Γ / T₀))
  have hT0_pos : 0 < T₀ := zoStochT0_pos (by norm_num) one_pos one_pos
  have hT0_gt1 : 1 < T₀ := one_lt_zoStochT0 (by norm_num) one_pos le_rfl
  have hlam_pos : 0 < zoLambda 1 T₀ := zoLambda_pos hT0_gt1
  have hΓ_ge1 : 1 ≤ Γ := one_le_zoGamma hT0_pos 64 (by norm_num) zero_le_one zero_le_one
    (by norm_num) (by norm_num)
  have hX_pos : 0 < T₀ * (1 / 2) + ((64 : ℕ) : ℝ) * zoLambda 1 T₀ * Γ * (1 + Γ / T₀) := by
    positivity
  have hC_pos : 0 < zoSimplifiedConst 1 1 1 1 := zoSimplifiedConst_pos 1 1 1 1
  have hε_pos : 0 < ε := mul_pos hC_pos hX_pos
  have hhorizon :
      zoSimplifiedConst 1 1 1 1 / ε *
          (T₀ * (1 / 2) + ((64 : ℕ) : ℝ) * zoLambda 1 T₀ * Γ * (1 + Γ / T₀)) ≤
        ((1 : ℕ) : ℝ) + T₀ := by
    have hsimp_eq : zoSimplifiedConst 1 1 1 1 / ε *
        (T₀ * (1 / 2) + ((64 : ℕ) : ℝ) * zoLambda 1 T₀ * Γ * (1 + Γ / T₀)) = 1 := by
      dsimp [ε]
      field_simp [hC_pos.ne', hX_pos.ne']
    rw [hsimp_eq]
    push_cast
    linarith
  refine ⟨ε, hε_pos, ?_⟩
  exact measureReal_zoStochIter_oracle_complexity
    (d := 64) (T := 1) le_rfl (L := 1) (μ := 1) (α := α) (T₀ := T₀) (δ := 1 / 2)
    (Δ₀ := 1 / 2) (σ := 1) (κ := 1) (ε := ε)
    one_pos one_pos hε_pos (by norm_num) (by norm_num) jointDim_cond
    jointMeanObj_hasLipschitzGradient jointMeanObj_strongConvexOn
    jointStochObj_hasStochasticSmoothness jointStochObj_hasUnbiasedStochasticGrad
    jointStochObj_hasCondSubGaussianNoise measurable_uncurry_jointStochObj
    jointMeanObj_isMinOn_zero jointInitPoint_ne_zero rfl rfl
    jointMeanObj_init_sub_zero.symm (by simpa only [one_mul] using zoGamma_witness_le)
    hhorizon jointMeas_jointDir jointMeas_jointSample hasLaw_jointDir hasLaw_jointSample
    iIndep_jointDir_jointSample

end HeadlineWitnesses

end Papers.arxiv_2605_26547

end
