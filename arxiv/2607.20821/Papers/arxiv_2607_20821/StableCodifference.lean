module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Stable.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.StrongLaw

/-!
# Symmetric $\alpha$-Stable Vectors, Codifference, and Extended Codifference

Lean 4 formalization of Section 2 and Appendix A of Mohsen Rezapour and Vahed Maroufy,
*Ball-Codifference Screening for Heavy-Tailed Predictors* (`arXiv:2607.20821v1`): multivariate
$S\alpha S_d$ vectors on $\mathbb{S}_d$, covariation, stable norm power, codifference and extended
codifference, Appendix A kernel positivity and zero-set characterization, independence
characterizations, strong consistency of empirical estimators, and concrete $S\alpha S_2$ witnesses
via `TauCeti.Probability.stableMeasure`.

## Main declarations

- `Papers.arxiv_2607_20821.IsSymmAlphaStableVector`, `isSymmAlphaStableVector_def`,
  `isSymmAlphaStableVector_iff`, `IsSymmAlphaStableVector.charFun_map_inner`,
  `IsSymmAlphaStableVector.charFun_map_coord`, `IsSymmAlphaStableVector.map_neg_eq`,
  `IsSymmAlphaStableVector.charFun_re_pos`, `IsSymmAlphaStableVector.charFun_im_eq_zero`,
  `IsSymmAlphaStableVector.integral_cos_inner_eq`.
- `Papers.arxiv_2607_20821.signedPower`, `stableCovariation`, `stableNormPow`,
  `stableNormPow_linear_eq_integral`, `codifference`, `codifference_eq_log_cos`,
  `codifference_eq_integral`, `extendedCodifference`, `extendedCodifference_eq_log_charFun`,
  `qAlpha`, `extendedCodifference_eq_integral_qAlpha`.
- `Papers.arxiv_2607_20821.qAlpha_nonneg`, `qAlpha_eq_zero_iff`,
  `indepFun_iff_extendedCodifference_eq_zero`, `codifference_eq_zero_of_indepFun`,
  `indepFun_iff_codifference_eq_zero_of_lt_one`.
- `Papers.arxiv_2607_20821.empiricalCosAvg`, `empiricalCodiff`, `empiricalExtendedCodiff`,
  `ae_tendsto_empiricalCodiff`, `ae_tendsto_empiricalExtendedCodiff`.
- `Papers.arxiv_2607_20821.discreteSymmStableMeasure`, `discreteSymmStableVector`,
  `discreteSymmStableSpectralMeasure`, `isSymmAlphaStableVector_discreteSymmStableVector`,
  `indepWitnessVector`, `depWitnessVector`, `sepWitnessVector`.

## Source correspondence

- `ball_codifference.tex`: Section 2 (`\label{sec:codiff}`,
  `\eqref{eq:stable_cf}`–`\eqref{eq:hat_tau_star}`) and
  Appendix A (`\label{app:proof_extended}`, `\eqref{eq:linear_stable_norm}`,
  `\eqref{eq:q_zero_axes}`).

## Formalization Notes

None. Appendix A's `qAlpha_eq_zero_iff` and its independence characterization hold for all
`α ∈ Set.Ioo 0 2`; `indepFun_iff_extendedCodifference_eq_zero` specializes to `α ∈ Set.Ioo 1 2`
while `indepFun_iff_extendedCodifference_eq_zero_of_mem_Ioo` records the full range.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology ENNReal NNReal

namespace Papers.arxiv_2607_20821
/-! ### Section 1: Multivariate Symmetric $\alpha$-Stable Random Vectors -/
section MultivariateStable
/-- A random vector `X : Ω → EuclideanSpace ℝ (Fin d)` is symmetric `α`-stable with spectral
measure `Γ` on `Metric.sphere 0 1` when `(Ω, P)` is a probability space, `X` is `P`-a.e.
measurable, `Γ` is finite, symmetric, and concentrated on `Metric.sphere 0 1`, and
`charFun (P.map X) θ = Complex.exp (- ∫ s, |⟪θ, s⟫| ^ α ∂Γ)` for every `θ`. -/
def IsSymmAlphaStableVector {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Γ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ AEMeasurable X P ∧ IsFiniteMeasure Γ ∧
    Γ (Metric.sphere 0 1)ᶜ = 0 ∧ Γ.map Neg.neg = Γ ∧
    ∀ θ : EuclideanSpace ℝ (Fin d),
      charFun (P.map X) θ = Complex.exp ((-∫ s, |⟪θ, s⟫| ^ α ∂Γ : ℝ) : ℂ)
theorem isSymmAlphaStableVector_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (X : Ω → EuclideanSpace ℝ (Fin d)) (Γ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsSymmAlphaStableVector P α X Γ =
      (IsProbabilityMeasure P ∧ AEMeasurable X P ∧ IsFiniteMeasure Γ ∧
        Γ (Metric.sphere 0 1)ᶜ = 0 ∧ Γ.map Neg.neg = Γ ∧ ∀ θ, charFun (P.map X) θ =
          Complex.exp ((-∫ s, |⟪θ, s⟫| ^ α ∂Γ : ℝ) : ℂ)) := rfl
@[grind =]
theorem isSymmAlphaStableVector_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (X : Ω → EuclideanSpace ℝ (Fin d)) (Γ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsSymmAlphaStableVector P α X Γ ↔
      IsProbabilityMeasure P ∧ AEMeasurable X P ∧ IsFiniteMeasure Γ ∧
        Γ (Metric.sphere 0 1)ᶜ = 0 ∧ Γ.map Neg.neg = Γ ∧ ∀ θ, charFun (P.map X) θ =
          Complex.exp ((-∫ s, |⟪θ, s⟫| ^ α ∂Γ : ℝ) : ℂ) := Iff.rfl
namespace IsSymmAlphaStableVector
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
  {X : Ω → EuclideanSpace ℝ (Fin d)} {Γ : Measure (EuclideanSpace ℝ (Fin d))}
theorem isProbabilityMeasure (h : IsSymmAlphaStableVector P α X Γ) : IsProbabilityMeasure P := h.1
theorem aemeasurable (h : IsSymmAlphaStableVector P α X Γ) : AEMeasurable X P := h.2.1
theorem isFiniteMeasure (h : IsSymmAlphaStableVector P α X Γ) : IsFiniteMeasure Γ := h.2.2.1
theorem measure_sphere_compl (h : IsSymmAlphaStableVector P α X Γ) :
    Γ (Metric.sphere 0 1)ᶜ = 0 := h.2.2.2.1
theorem map_neg (h : IsSymmAlphaStableVector P α X Γ) : Γ.map Neg.neg = Γ := h.2.2.2.2.1
theorem charFun_eq (h : IsSymmAlphaStableVector P α X Γ) (θ : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map X) θ = Complex.exp ((-∫ s, |⟪θ, s⟫| ^ α ∂Γ : ℝ) : ℂ) := h.2.2.2.2.2 θ
theorem ae_mem_sphere (h : IsSymmAlphaStableVector P α X Γ) :
    ∀ᵐ s ∂Γ, s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ae_iff.mpr h.measure_sphere_compl

/-- Restricting a spectral integral to the unit sphere leaves it unchanged. -/
theorem integral_sphere_eq (h : IsSymmAlphaStableVector P α X Γ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ∫ s in Metric.sphere 0 1, f s ∂Γ = ∫ s, f s ∂Γ := by
  rw [Measure.restrict_eq_self_of_ae_mem h.ae_mem_sphere]
/-- Integrability of `s ↦ |⟪θ, s⟫| ^ α` with respect to `Γ` for `0 ≤ α`. -/
theorem integrable_abs_inner_rpow (h : IsSymmAlphaStableVector P α X Γ) (hα : 0 ≤ α)
    (θ : EuclideanSpace ℝ (Fin d)) : Integrable (fun s ↦ |⟪θ, s⟫| ^ α) Γ := by
  have _ : IsFiniteMeasure Γ := h.isFiniteMeasure
  refine (integrable_const (‖θ‖ ^ α)).mono'
    ((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.pow_const
      α).aestronglyMeasurable ?_
  filter_upwards [h.ae_mem_sphere] with s hs
  have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.mp hs
  have hbd : |⟪θ, s⟫| ≤ ‖θ‖ := by simpa only [hs1, mul_one] using abs_real_inner_le_norm θ s
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)] using
    Real.rpow_le_rpow (abs_nonneg _) hbd hα
/-- The pushforward law `P.map X` is symmetric `α`-stable under `id` with spectral measure `Γ`. -/
theorem map (h : IsSymmAlphaStableVector P α X Γ) :
    IsSymmAlphaStableVector (P.map X) α id Γ := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine ⟨inferInstance, aemeasurable_id, h.isFiniteMeasure, h.measure_sphere_compl, h.map_neg,
    fun θ ↦ ?_⟩
  rw [Measure.map_id]; exact h.charFun_eq θ
theorem charFun_map_inner_eq (h : IsSymmAlphaStableVector P α X Γ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    charFun (P.map (fun ω ↦ ⟪θ, X ω⟫)) t = charFun (P.map X) (t • θ) := by
  have hae : AEMeasurable (fun ω ↦ ⟪θ, X ω⟫) P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable h.aemeasurable
  rw [charFun_apply_real, charFun_apply, integral_map hae (by fun_prop),
    integral_map h.aemeasurable (by fun_prop)]
  congr 1 with ω; rw [real_inner_smul_right, real_inner_comm, Complex.ofReal_mul]
/-- Characteristic function of the scalar linear functional `ω ↦ ⟪θ, X ω⟫`. -/
theorem charFun_map_inner (h : IsSymmAlphaStableVector P α X Γ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    charFun (P.map (fun ω ↦ ⟪θ, X ω⟫)) t =
      Complex.exp ((-∫ s, |t * ⟪θ, s⟫| ^ α ∂Γ : ℝ) : ℂ) := by
  rw [h.charFun_map_inner_eq θ t, h.charFun_eq (t • θ)]; simp_rw [real_inner_smul_left]
/-- Characteristic function of the `i`-th coordinate projection `ω ↦ X ω i`. -/
theorem charFun_map_coord (h : IsSymmAlphaStableVector P α X Γ) (i : Fin d) (t : ℝ) :
    charFun (P.map (fun ω ↦ X ω i)) t = Complex.exp ((-∫ s, |t * s i| ^ α ∂Γ : ℝ) : ℂ) := by
  have hcoord : (fun ω ↦ X ω i) = fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ), X ω⟫ := by
    ext ω; simp [EuclideanSpace.inner_single_left]
  rw [hcoord, h.charFun_map_inner]; simp [EuclideanSpace.inner_single_left]
/-- A symmetric `α`-stable vector has the same law as its negation. -/
theorem map_neg_eq (h : IsSymmAlphaStableVector P α X Γ) : P.map (-X) = P.map X := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  apply Measure.ext_of_charFun; funext θ
  have hmap : P.map (-X) = (P.map X).map Neg.neg :=
    (AEMeasurable.map_map_of_aemeasurable continuous_neg.measurable.aemeasurable
      h.aemeasurable).symm
  rw [hmap, charFun_apply, integral_map continuous_neg.measurable.aemeasurable (by fun_prop)]
  have hcf : (∫ x, Complex.exp (⟪-x, θ⟫ * Complex.I) ∂(P.map X)) = charFun (P.map X) (-θ) := by
    rw [charFun_apply]; congr 1 with x; rw [inner_neg_left, ← inner_neg_right]
  rw [hcf, h.charFun_eq (-θ), h.charFun_eq θ]; simp_rw [inner_neg_left, abs_neg]
theorem charFun_re_eq (h : IsSymmAlphaStableVector P α X Γ) (θ : EuclideanSpace ℝ (Fin d)) :
    (charFun (P.map X) θ).re = Real.exp (-∫ s, |⟪θ, s⟫| ^ α ∂Γ) := by
  rw [h.charFun_eq θ]; exact Complex.exp_ofReal_re _
/-- The real part of the characteristic function of a symmetric `α`-stable vector is positive. -/
theorem charFun_re_pos (h : IsSymmAlphaStableVector P α X Γ) (θ : EuclideanSpace ℝ (Fin d)) :
    0 < (charFun (P.map X) θ).re := by rw [h.charFun_re_eq θ]; exact Real.exp_pos _
/-- The imaginary part of the characteristic function of a symmetric `α`-stable vector vanishes. -/
theorem charFun_im_eq_zero (h : IsSymmAlphaStableVector P α X Γ) (θ : EuclideanSpace ℝ (Fin d)) :
    (charFun (P.map X) θ).im = 0 := by rw [h.charFun_eq θ]; exact Complex.exp_ofReal_im _
/-- Cosine expectation formula for any inner-product projection of a symmetric `α`-stable
vector. -/
theorem integral_cos_inner_eq (h : IsSymmAlphaStableVector P α X Γ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, Real.cos (⟪θ, X ω⟫) ∂P) = Real.exp (-∫ s, |⟪θ, s⟫| ^ α ∂Γ) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hint : Integrable (fun ω ↦ Complex.exp (⟪X ω, θ⟫ * Complex.I)) P :=
    Integrable.of_bound ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul continuous_const)).measurable.comp_aemeasurable
      h.aemeasurable).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hre : (charFun (P.map X) θ).re = ∫ ω, Real.cos (⟪θ, X ω⟫) ∂P := by
    rw [charFun_apply, integral_map h.aemeasurable (by fun_prop)]
    have hc := (Complex.reCLM.integral_comp_comm hint).symm; dsimp at hc; rw [hc]
    congr 1 with ω; exact (Complex.exp_ofReal_mul_I_re _).trans (by rw [real_inner_comm])
  rw [← hre, h.charFun_re_eq θ]
/-- Every cosine expectation `∫ ω, Real.cos ⟪θ, X ω⟫ ∂P` is strictly positive. -/
theorem integral_cos_inner_pos (h : IsSymmAlphaStableVector P α X Γ)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 < ∫ ω, Real.cos (⟪θ, X ω⟫) ∂P := by
  rw [h.integral_cos_inner_eq θ]; exact Real.exp_pos _
end IsSymmAlphaStableVector

private lemma inner_vec2 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪!₂[a, b], x⟫ = a * x 0 + b * x 1 := by simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
private lemma aemeasurable_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h : IsSymmAlphaStableVector P α X Γ) (i : Fin 2) : AEMeasurable (fun ω ↦ X ω i) P :=
  (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable h.aemeasurable
private lemma integrable_linear_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h : IsSymmAlphaStableVector P α X Γ) (hα : 0 ≤ α) (a b : ℝ) :
    Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |a * s 0 + b * s 1| ^ α) Γ := by
  simpa only [inner_vec2] using h.integrable_abs_inner_rpow hα !₂[a, b]
private lemma integrable_rpow_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h : IsSymmAlphaStableVector P α X Γ) (hα : 0 ≤ α) :
    Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |s 0| ^ α) Γ ∧
      Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |s 1| ^ α) Γ ∧
      Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |s 0 - s 1| ^ α) Γ ∧
      Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |s 0 + s 1| ^ α) Γ :=
  ⟨by simpa only [one_mul, zero_mul, add_zero] using integrable_linear_abs_rpow h hα 1 0,
   by simpa only [zero_mul, one_mul, zero_add] using integrable_linear_abs_rpow h hα 0 1,
   by simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using
     integrable_linear_abs_rpow h hα 1 (-1),
   by simpa only [one_mul] using integrable_linear_abs_rpow h hα 1 1⟩

end MultivariateStable

/-! ### Section 2: Signed Power, Covariation, Stable Norm Power, and Codifferences -/

section CodifferenceDefs

/-- Signed power `a^⟨p⟩ = |a|^p * sign(a)` used in stable covariation. -/
def signedPower (a p : ℝ) : ℝ := |a| ^ p * Real.sign a

theorem signedPower_def (a p : ℝ) : signedPower a p = |a| ^ p * Real.sign a := rfl
@[simp] theorem signedPower_zero_left (p : ℝ) : signedPower 0 p = 0 := by simp [signedPower]
@[simp] theorem signedPower_zero_right (a : ℝ) : signedPower a 0 = Real.sign a := by
  simp [signedPower]
@[simp] theorem signedPower_neg (a p : ℝ) : signedPower (-a) p = -signedPower a p := by
  simp [signedPower, abs_neg, Real.sign_neg]
@[simp] theorem signedPower_one_right (a : ℝ) : signedPower a 1 = a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [signedPower, abs_of_neg ha, Real.sign_of_neg ha]
  · simp
  · simp [signedPower, abs_of_pos ha, Real.sign_of_pos ha]
theorem signedPower_of_pos {a : ℝ} (ha : 0 < a) (p : ℝ) : signedPower a p = a ^ p := by
  simp [signedPower, abs_of_pos ha, Real.sign_of_pos ha]
theorem signedPower_of_neg {a : ℝ} (ha : a < 0) (p : ℝ) : signedPower a p = -((-a) ^ p) := by
  simp [signedPower, abs_of_neg ha, Real.sign_of_neg ha]
theorem signedPower_nonneg {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : 0 ≤ signedPower a p := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · rw [signedPower_of_pos ha' p]; exact Real.rpow_nonneg ha p
theorem signedPower_mul_of_pos {c : ℝ} (hc : 0 < c) (a p : ℝ) :
    signedPower (c * a) p = c ^ p * signedPower a p := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [signedPower_of_neg (mul_neg_of_pos_of_neg hc ha), signedPower_of_neg ha,
      show -(c * a) = c * -a from by ring, Real.mul_rpow hc.le (neg_pos.mpr ha).le, mul_neg]
  · simp
  · rw [signedPower_of_pos (mul_pos hc ha), signedPower_of_pos ha, Real.mul_rpow hc.le ha.le]
/-- Absolute value of `signedPower` at a nonzero base. -/
theorem abs_signedPower {a : ℝ} (ha : a ≠ 0) (p : ℝ) : |signedPower a p| = |a| ^ p := by
  rw [signedPower, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) p)]
  rcases ha.lt_or_gt with ha' | ha' <;> simp [Real.sign_of_neg, Real.sign_of_pos, ha']

/-- Covariation `[X₁, X₂]_α = ∫ s, s₀ * s₁^⟨α - 1⟩ ∂Γ` of a bivariate symmetric `α`-stable
vector with spectral measure `Γ`. -/
def stableCovariation (α : ℝ) (Γ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ s, s 0 * signedPower (s 1) (α - 1) ∂Γ

theorem stableCovariation_def (α : ℝ) (Γ : Measure (EuclideanSpace ℝ (Fin 2))) :
    stableCovariation α Γ = ∫ s, s 0 * signedPower (s 1) (α - 1) ∂Γ := rfl
/-- Spectral-sphere form of `stableCovariation` when `Γ` is concentrated on `Metric.sphere 0 1`. -/
theorem stableCovariation_eq_setIntegral (α : ℝ) {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ (Metric.sphere 0 1)ᶜ = 0) :
    stableCovariation α Γ = ∫ s in Metric.sphere 0 1, s 0 * signedPower (s 1) (α - 1) ∂Γ := by
  rw [stableCovariation, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hΓ)]
/-- Covariation vanishes when the spectral measure is concentrated on the coordinate axes. -/
theorem stableCovariation_eq_zero_of_ae_mul_eq_zero (α : ℝ)
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (haxes : ∀ᵐ s ∂Γ, s 0 * s 1 = 0) :
    stableCovariation α Γ = 0 := by
  rw [stableCovariation]; refine integral_eq_zero_of_ae ?_
  filter_upwards [haxes] with s hs
  rcases mul_eq_zero.mp hs with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Stable norm power `‖X‖_α^α = -log Re(E[exp(i X)])`. -/
def stableNormPow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  -Real.log (charFun (P.map X) 1).re
theorem stableNormPow_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    stableNormPow P X = -Real.log (charFun (P.map X) 1).re := rfl
/-- Cosine-expectation formula for `stableNormPow`. -/
theorem stableNormPow_eq_neg_log_integral_cos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    stableNormPow P X = -Real.log (∫ ω, Real.cos (X ω) ∂P) := by
  rw [stableNormPow_def]; congr 2
  have hint : Integrable (fun ω ↦ Complex.exp (X ω * Complex.I)) P :=
    Integrable.of_bound ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).measurable.comp_aemeasurable
      hX).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply_real, integral_map hX (by fun_prop)]; simp only [Complex.ofReal_one, one_mul]
  have hc := (Complex.reCLM.integral_comp_comm hint).symm; dsimp at hc; rw [hc]
  congr 1 with ω; exact Complex.exp_ofReal_mul_I_re (X ω)
private lemma charFun_map_neg_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    charFun (P.map (-X)) 1 = starRingEnd ℂ (charFun (P.map X) 1) := by
  have hmap : P.map (-X) = (P.map X).map Neg.neg :=
    (AEMeasurable.map_map_of_aemeasurable continuous_neg.measurable.aemeasurable hX).symm
  rw [hmap, charFun_apply_real, charFun_apply_real,
    integral_map continuous_neg.measurable.aemeasurable (by fun_prop), ← integral_conj]
  congr 1 with x; simp [← Complex.exp_conj]
@[simp] theorem stableNormPow_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    stableNormPow P (-X) = stableNormPow P X := by
  rw [stableNormPow_def, stableNormPow_def]
  by_cases hX : AEMeasurable X P
  · rw [charFun_map_neg_one P hX, Complex.conj_re]
  · have hnX : ¬AEMeasurable (-X) P := fun hn ↦
      hX (by convert continuous_neg.measurable.comp_aemeasurable hn; ext ω; simp)
    rcases eq_or_ne P 0 with rfl | hP
    · simp
    · simp [Measure.map_of_not_aemeasurable_of_ne_zero hX hP,
        Measure.map_of_not_aemeasurable_of_ne_zero hnX hP]
/-- Stable norm power of an arbitrary inner-product projection of a symmetric `α`-stable vector. -/
theorem stableNormPow_inner_eq_integral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {Γ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsSymmAlphaStableVector P α X Γ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    stableNormPow P (fun ω ↦ ⟪θ, X ω⟫) = ∫ s, |⟪θ, s⟫| ^ α ∂Γ := by
  rw [stableNormPow_def, h.charFun_map_inner θ 1]; simp_rw [one_mul]
  rw [Complex.exp_ofReal_re, Real.log_exp, neg_neg]
/-- Stable norm power of `a * X₀ + b * X₁` equals `∫ s, |a * s₀ + b * s₁|^α ∂Γ`. -/
theorem stableNormPow_linear_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (h : IsSymmAlphaStableVector P α X Γ)
    (a b : ℝ) :
    stableNormPow P (fun ω ↦ a * X ω 0 + b * X ω 1) = ∫ s, |a * s 0 + b * s 1| ^ α ∂Γ := by
  have hlin : (fun ω ↦ a * X ω 0 + b * X ω 1) = fun ω ↦ ⟪!₂[a, b], X ω⟫ := by
    ext ω; exact (inner_vec2 a b (X ω)).symm
  rw [hlin, stableNormPow_inner_eq_integral h !₂[a, b]]; simp_rw [inner_vec2]
private lemma stableNormPow_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h : IsSymmAlphaStableVector P α X Γ) :
    stableNormPow P (fun ω ↦ X ω 0) = (∫ s, |s 0| ^ α ∂Γ) ∧
      stableNormPow P (fun ω ↦ X ω 1) = (∫ s, |s 1| ^ α ∂Γ) ∧
      stableNormPow P (fun ω ↦ X ω 0 - X ω 1) = (∫ s, |s 0 - s 1| ^ α ∂Γ) ∧
      stableNormPow P (fun ω ↦ X ω 0 + X ω 1) = ∫ s, |s 0 + s 1| ^ α ∂Γ :=
  ⟨by simpa using stableNormPow_linear_eq_integral h 1 0,
   by simpa using stableNormPow_linear_eq_integral h 0 1,
   by simpa [sub_eq_add_neg] using stableNormPow_linear_eq_integral h 1 (-1),
   by simpa using stableNormPow_linear_eq_integral h 1 1⟩
/-- Classical codifference `τ_{X,Y} = ‖X‖_α^α + ‖Y‖_α^α - ‖X - Y‖_α^α`. -/
def codifference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  stableNormPow P X + stableNormPow P Y - stableNormPow P (X - Y)
theorem codifference_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    codifference P X Y = stableNormPow P X + stableNormPow P Y - stableNormPow P (X - Y) := rfl
/-- Classical codifference is symmetric in its two arguments. -/
theorem codifference_symm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    codifference P X Y = codifference P Y X := by
  rw [codifference_def, codifference_def, add_comm (stableNormPow P X),
    show Y - X = -(X - Y) from (neg_sub X Y).symm, stableNormPow_neg]
/-- Logarithm-of-cosine formula for classical codifference. -/
theorem codifference_eq_log_cos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hcx : 0 < ∫ ω, Real.cos (X ω) ∂P) (hcy : 0 < ∫ ω, Real.cos (Y ω) ∂P)
    (hcxy : 0 < ∫ ω, Real.cos (X ω - Y ω) ∂P) :
    codifference P X Y =
      Real.log ((∫ ω, Real.cos (X ω - Y ω) ∂P) /
        ((∫ ω, Real.cos (X ω) ∂P) * (∫ ω, Real.cos (Y ω) ∂P))) := by
  rw [codifference_def, stableNormPow_eq_neg_log_integral_cos P hX,
    stableNormPow_eq_neg_log_integral_cos P hY,
    stableNormPow_eq_neg_log_integral_cos P (hX.sub hY)]
  simp only [Pi.sub_apply]
  rw [Real.log_div hcxy.ne' (mul_pos hcx hcy).ne', Real.log_mul hcx.ne' hcy.ne']; ring
/-- Logarithm-of-cosine formula for classical codifference of a jointly symmetric `α`-stable
pair. -/
theorem codifference_eq_log_cos_of_symmAlphaStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (h : IsSymmAlphaStableVector P α X Γ) :
    codifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) =
      Real.log ((∫ ω, Real.cos (X ω 0 - X ω 1) ∂P) /
        ((∫ ω, Real.cos (X ω 0) ∂P) * (∫ ω, Real.cos (X ω 1) ∂P))) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact codifference_eq_log_cos P (aemeasurable_coord h 0) (aemeasurable_coord h 1)
    (by simpa only [inner_vec2, one_mul, zero_mul, add_zero] using
      h.integral_cos_inner_pos !₂[1, 0])
    (by simpa only [inner_vec2, zero_mul, one_mul, zero_add] using
      h.integral_cos_inner_pos !₂[0, 1])
    (by simpa only [inner_vec2, one_mul, neg_one_mul, ← sub_eq_add_neg] using
      h.integral_cos_inner_pos !₂[1, -1])
/-- Spectral-integral representation of classical codifference (`0 ≤ α`). -/
theorem codifference_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (h : IsSymmAlphaStableVector P α X Γ)
    (hα : 0 ≤ α) :
    codifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) =
      ∫ s, (|s 0| ^ α + |s 1| ^ α - |s 0 - s 1| ^ α) ∂Γ := by
  obtain ⟨hi0, hi1, his, _⟩ := integrable_rpow_quad h hα
  obtain ⟨hn0, hn1, hns, _⟩ := stableNormPow_quad h
  have hadd := integral_add hi0 hi1; have hsub := integral_sub (hi0.add hi1) his
  simp only [Pi.add_apply] at hsub
  rw [codifference_def]
  change stableNormPow P (fun ω ↦ X ω 0) + stableNormPow P (fun ω ↦ X ω 1) -
      stableNormPow P (fun ω ↦ X ω 0 - X ω 1) = _
  rw [hn0, hn1, hns]; linarith [hadd, hsub]

/-- Extended codifference
`τ*_{X,Y} = ‖X‖_α^α + ‖Y‖_α^α - (‖X - Y‖_α^α + ‖X + Y‖_α^α) / 2`. -/
def extendedCodifference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) : ℝ :=
  stableNormPow P X + stableNormPow P Y -
    (stableNormPow P (X - Y) + stableNormPow P (X + Y)) / 2
theorem extendedCodifference_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) :
    extendedCodifference P X Y =
      stableNormPow P X + stableNormPow P Y -
        (stableNormPow P (X - Y) + stableNormPow P (X + Y)) / 2 := rfl
/-- Extended codifference is symmetric in its two arguments. -/
theorem extendedCodifference_symm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) :
    extendedCodifference P X Y = extendedCodifference P Y X := by
  rw [extendedCodifference_def, extendedCodifference_def, add_comm (stableNormPow P X),
    show Y - X = -(X - Y) from (neg_sub X Y).symm, stableNormPow_neg, add_comm Y X]
/-- Characteristic-function logarithm formula for extended codifference. -/
theorem extendedCodifference_eq_log_charFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hx : 0 < (charFun (P.map X) 1).re) (hy : 0 < (charFun (P.map Y) 1).re)
    (hsub : 0 < (charFun (P.map (X - Y)) 1).re)
    (hadd : 0 < (charFun (P.map (X + Y)) 1).re) :
    extendedCodifference P X Y =
      Real.log (((charFun (P.map (X - Y)) 1).re * (charFun (P.map (X + Y)) 1).re) ^
        (1 / 2 : ℝ) / ((charFun (P.map X) 1).re * (charFun (P.map Y) 1).re)) := by
  rw [extendedCodifference_def, stableNormPow_def, stableNormPow_def, stableNormPow_def,
    stableNormPow_def]
  have hpow : 0 < ((charFun (P.map (X - Y)) 1).re *
      (charFun (P.map (X + Y)) 1).re) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (mul_pos hsub hadd) _
  rw [Real.log_div hpow.ne' (mul_pos hx hy).ne', Real.log_rpow (mul_pos hsub hadd),
    Real.log_mul hsub.ne' hadd.ne', Real.log_mul hx.ne' hy.ne']; ring
/-- Half-log-of-cosine formula for extended codifference matching the empirical estimator. -/
theorem extendedCodifference_eq_half_log_cos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hcx : 0 < ∫ ω, Real.cos (X ω) ∂P) (hcy : 0 < ∫ ω, Real.cos (Y ω) ∂P)
    (hcsub : 0 < ∫ ω, Real.cos (X ω - Y ω) ∂P)
    (hcadd : 0 < ∫ ω, Real.cos (X ω + Y ω) ∂P) :
    extendedCodifference P X Y =
      (1 / 2 : ℝ) * Real.log (((∫ ω, Real.cos (X ω - Y ω) ∂P) *
        (∫ ω, Real.cos (X ω + Y ω) ∂P)) /
        ((∫ ω, Real.cos (X ω) ∂P) ^ 2 * (∫ ω, Real.cos (Y ω) ∂P) ^ 2)) := by
  rw [extendedCodifference_def, stableNormPow_eq_neg_log_integral_cos P hX,
    stableNormPow_eq_neg_log_integral_cos P hY,
    stableNormPow_eq_neg_log_integral_cos P (hX.sub hY),
    stableNormPow_eq_neg_log_integral_cos P (hX.add hY)]
  simp only [Pi.sub_apply, Pi.add_apply]
  have hden : 0 < (∫ ω, Real.cos (X ω) ∂P) ^ 2 * (∫ ω, Real.cos (Y ω) ∂P) ^ 2 := by positivity
  rw [Real.log_div (mul_pos hcsub hcadd).ne' hden.ne', Real.log_mul hcsub.ne' hcadd.ne',
    Real.log_mul (pow_ne_zero 2 hcx.ne') (pow_ne_zero 2 hcy.ne'), Real.log_pow, Real.log_pow]
  push_cast; ring
/-- Characteristic-function formula for extended codifference of a jointly symmetric `α`-stable
pair. -/
theorem extendedCodifference_eq_log_charFun_of_symmAlphaStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (h : IsSymmAlphaStableVector P α X Γ) :
    extendedCodifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) =
      Real.log (((charFun (P.map (fun ω ↦ X ω 0 - X ω 1)) 1).re *
        (charFun (P.map (fun ω ↦ X ω 0 + X ω 1)) 1).re) ^ (1 / 2 : ℝ) /
        ((charFun (P.map (fun ω ↦ X ω 0)) 1).re *
          (charFun (P.map (fun ω ↦ X ω 1)) 1).re)) := by
  have hre : ∀ θ : EuclideanSpace ℝ (Fin 2), 0 < (charFun (P.map (fun ω ↦ ⟪θ, X ω⟫)) 1).re :=
    fun θ ↦ by rw [h.charFun_map_inner_eq θ 1, one_smul]; exact h.charFun_re_pos θ
  have hx : 0 < (charFun (P.map (fun ω ↦ X ω 0)) 1).re := by
    simpa only [inner_vec2, one_mul, zero_mul, add_zero] using hre !₂[1, 0]
  have hy : 0 < (charFun (P.map (fun ω ↦ X ω 1)) 1).re := by
    simpa only [inner_vec2, zero_mul, one_mul, zero_add] using hre !₂[0, 1]
  have hs : 0 < (charFun (P.map ((fun ω ↦ X ω 0) - fun ω ↦ X ω 1)) 1).re := by
    have h1 := hre !₂[1, -1]
    simp only [inner_vec2, one_mul, neg_one_mul, ← sub_eq_add_neg] at h1; exact h1
  have ha : 0 < (charFun (P.map ((fun ω ↦ X ω 0) + fun ω ↦ X ω 1)) 1).re := by
    have h1 := hre !₂[1, 1]
    simp only [inner_vec2, one_mul] at h1; exact h1
  exact extendedCodifference_eq_log_charFun P hx hy hs ha

/-- Spectral kernel `q_α(u, v) = |u|^α + |v|^α - (|u - v|^α + |u + v|^α) / 2`. -/
def qAlpha (α u v : ℝ) : ℝ := |u| ^ α + |v| ^ α - (|u - v| ^ α + |u + v| ^ α) / 2
theorem qAlpha_def (α u v : ℝ) :
    qAlpha α u v = |u| ^ α + |v| ^ α - (|u - v| ^ α + |u + v| ^ α) / 2 := rfl
@[simp] theorem qAlpha_zero_left {α : ℝ} (hα : 0 < α) (v : ℝ) : qAlpha α 0 v = 0 := by
  simp [qAlpha, Real.zero_rpow hα.ne']
@[simp] theorem qAlpha_zero_right {α : ℝ} (hα : 0 < α) (u : ℝ) : qAlpha α u 0 = 0 := by
  simp [qAlpha, Real.zero_rpow hα.ne']
theorem qAlpha_neg_left (α u v : ℝ) : qAlpha α (-u) v = qAlpha α u v := by
  have h1 : |-u - v| = |u + v| := by rw [← abs_neg]; congr 1; ring
  have h2 : |-u + v| = |u - v| := by rw [← abs_neg]; congr 1; ring
  simp only [qAlpha, abs_neg, h1, h2]; ring
theorem qAlpha_neg_right (α u v : ℝ) : qAlpha α u (-v) = qAlpha α u v := by
  simp only [qAlpha, abs_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
theorem qAlpha_comm (α u v : ℝ) : qAlpha α u v = qAlpha α v u := by
  simp only [qAlpha, abs_sub_comm u v, add_comm u v]; ring
private lemma integrable_qAlpha {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h : IsSymmAlphaStableVector P α X Γ) (hα : 0 ≤ α) :
    Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ qAlpha α (s 0) (s 1)) Γ := by
  obtain ⟨hi0, hi1, his, hia⟩ := integrable_rpow_quad h hα
  exact (hi0.add hi1).sub ((his.add hia).div_const 2)

/-- Spectral-integral representation of extended codifference (`0 ≤ α`). -/
theorem extendedCodifference_eq_integral_qAlpha {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (h : IsSymmAlphaStableVector P α X Γ)
    (hα : 0 ≤ α) :
    extendedCodifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) =
      ∫ s, qAlpha α (s 0) (s 1) ∂Γ := by
  obtain ⟨hi0, hi1, his, hia⟩ := integrable_rpow_quad h hα
  obtain ⟨hn0, hn1, hns, hna⟩ := stableNormPow_quad h
  have hq : (∫ s, |s 0| ^ α ∂Γ) + (∫ s, |s 1| ^ α ∂Γ) -
      ((∫ s, |s 0 - s 1| ^ α ∂Γ) + (∫ s, |s 0 + s 1| ^ α ∂Γ)) / 2 =
      ∫ s, qAlpha α (s 0) (s 1) ∂Γ := by
    rw [← integral_add hi0 hi1, ← integral_add his hia, ← integral_div]
    have hsub := integral_sub (hi0.add hi1) ((his.add hia).div_const 2)
    simpa [Pi.add_apply, qAlpha_def] using hsub.symm
  rw [extendedCodifference_def]
  change stableNormPow P (fun ω ↦ X ω 0) + stableNormPow P (fun ω ↦ X ω 1) -
      (stableNormPow P (fun ω ↦ X ω 0 - X ω 1) +
        stableNormPow P (fun ω ↦ X ω 0 + X ω 1)) / 2 = _
  rw [hn0, hn1, hns, hna, hq]

end CodifferenceDefs

/-! ### Section 3: Appendix A Kernel Lemma and Independence Characterizations -/

section IndependenceCharacterization

private lemma rpow_add_lt_add_rpow {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp1 : p < 1) : (a + b) ^ p < a ^ p + b ^ p := by
  have hab : 0 < a + b := add_pos ha hb
  have h1 : a / (a + b) < (a / (a + b)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
      (div_pos ha hab) ((div_lt_one hab).mpr (lt_add_of_pos_right a hb)) hp1
  have h2 : b / (a + b) < (b / (a + b)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
      (div_pos hb hab) ((div_lt_one hab).mpr (lt_add_of_pos_left b ha)) hp1
  have hsum : 1 < (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
    have hadd : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
    linarith
  rw [Real.div_rpow ha.le hab.le, Real.div_rpow hb.le hab.le, ← add_div,
    one_lt_div (Real.rpow_pos_of_pos hab p)] at hsum
  exact hsum
private lemma abs_rpow_eq_sq_rpow_half (α x : ℝ) : |x| ^ α = (x ^ 2) ^ (α / 2) := by
  rw [← sq_abs, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]; push_cast; ring_nf
private lemma half_add_sq_rpow_le {α u v : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    (|u - v| ^ α + |u + v| ^ α) / 2 ≤ (u ^ 2 + v ^ 2) ^ (α / 2) := by
  have hconc := (Real.concaveOn_rpow (p := α / 2) (by linarith [hα.1])
    (by linarith [hα.2])).2 (sq_nonneg (u - v)) (sq_nonneg (u + v))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (u - v) ^ 2 + (1 / 2 : ℝ) • (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hconc
  rw [abs_rpow_eq_sq_rpow_half α (u - v), abs_rpow_eq_sq_rpow_half α (u + v)]
  simp only [smul_eq_mul] at hconc; linarith
/-- Nonnegativity of the Appendix A kernel `q_α(u, v)` for all `α ∈ (0, 2)`. -/
theorem qAlpha_nonneg {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (u v : ℝ) : 0 ≤ qAlpha α u v := by
  have h1 := half_add_sq_rpow_le hα (u := u) (v := v)
  have h2 : (u ^ 2 + v ^ 2) ^ (α / 2) ≤ (u ^ 2) ^ (α / 2) + (v ^ 2) ^ (α / 2) :=
    Real.rpow_add_le_add_rpow (sq_nonneg u) (sq_nonneg v) (by linarith [hα.1]) (by linarith [hα.2])
  rw [← abs_rpow_eq_sq_rpow_half α u, ← abs_rpow_eq_sq_rpow_half α v] at h2
  rw [qAlpha_def]; linarith
/-- Zero-set characterization of `q_α`: for `α ∈ (0, 2)`, `q_α(u, v) = 0` iff `u * v = 0`. -/
theorem qAlpha_eq_zero_iff {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (u v : ℝ) :
    qAlpha α u v = 0 ↔ u * v = 0 := by
  constructor
  · intro hq; by_contra huv
    have h1 := half_add_sq_rpow_le hα (u := u) (v := v)
    have h2 : (u ^ 2 + v ^ 2) ^ (α / 2) < (u ^ 2) ^ (α / 2) + (v ^ 2) ^ (α / 2) :=
      rpow_add_lt_add_rpow (sq_pos_of_ne_zero (mul_ne_zero_iff.mp huv).1)
        (sq_pos_of_ne_zero (mul_ne_zero_iff.mp huv).2) (by linarith [hα.2])
    rw [← abs_rpow_eq_sq_rpow_half α u, ← abs_rpow_eq_sq_rpow_half α v] at h2
    rw [qAlpha_def] at hq; linarith
  · intro huv; rcases mul_eq_zero.mp huv with rfl | rfl
    · exact qAlpha_zero_left hα.1 v
    · exact qAlpha_zero_right hα.1 u
/-- Positivity of `q_α(u, v)` off the coordinate axes for `α ∈ (0, 2)`. -/
theorem qAlpha_pos_of_mul_ne_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {u v : ℝ} (huv : u * v ≠ 0) :
    0 < qAlpha α u v :=
  lt_of_le_of_ne (qAlpha_nonneg hα u v) (fun h ↦ huv ((qAlpha_eq_zero_iff hα u v).mp h.symm))
/-- Extended codifference of a jointly symmetric `α`-stable pair is nonnegative (`α ∈ (0, 2)`). -/
theorem extendedCodifference_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hα : α ∈ Set.Ioo 0 2) (h : IsSymmAlphaStableVector P α X Γ) :
    0 ≤ extendedCodifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) := by
  rw [extendedCodifference_eq_integral_qAlpha h hα.1.le]
  exact integral_nonneg fun s ↦ qAlpha_nonneg hα (s 0) (s 1)

private lemma charFun_map_toLp_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : AEMeasurable X P) (t : WithLp 2 (ℝ × ℝ)) :
    charFun (P.map (fun ω ↦ WithLp.toLp 2 (X ω 0, X ω 1))) t =
      charFun (P.map X) !₂[t.ofLp.1, t.ofLp.2] := by
  have hm01 : AEMeasurable (fun ω ↦ WithLp.toLp 2 (X ω 0, X ω 1)) P :=
    ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      (Continuous.prodMk (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))).measurable.comp_aemeasurable hX
  rw [charFun_apply, charFun_apply, integral_map hm01 (by fun_prop), integral_map hX (by fun_prop)]
  congr 1 with ω; rw [WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
private lemma indepFun_of_ae_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)} {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hα : 0 < α) (h : IsSymmAlphaStableVector P α X Γ) (haxes : ∀ᵐ s ∂Γ, s 0 * s 1 = 0) :
    IndepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [indepFun_iff_charFun_prod (aemeasurable_coord h 0) (aemeasurable_coord h 1)]
  intro t
  rw [charFun_map_toLp_pair h.aemeasurable t, h.charFun_eq, h.charFun_map_coord 0,
    h.charFun_map_coord 1, ← Complex.exp_add]
  congr 1
  have hint0 : Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |t.ofLp.1 * s 0| ^ α) Γ := by
    simpa only [mul_zero, zero_mul, add_zero] using integrable_linear_abs_rpow h hα.le t.ofLp.1 0
  have hint1 : Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ |t.ofLp.2 * s 1| ^ α) Γ := by
    simpa only [zero_mul, zero_add] using integrable_linear_abs_rpow h hα.le 0 t.ofLp.2
  have hae : ∀ᵐ s ∂Γ,
      |⟪!₂[t.ofLp.1, t.ofLp.2], s⟫| ^ α = |t.ofLp.1 * s 0| ^ α + |t.ofLp.2 * s 1| ^ α := by
    filter_upwards [haxes] with s hs; rw [inner_vec2]
    rcases mul_eq_zero.mp hs with hs0 | hs1
    · simp [hs0, Real.zero_rpow hα.ne']
    · simp [hs1, Real.zero_rpow hα.ne']
  rw [integral_congr_ae hae, integral_add hint0 hint1]; push_cast; ring
private lemma stableNormPow_add_and_sub_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)} {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h : IsSymmAlphaStableVector P α X Γ)
    (hind : IndepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) :
    stableNormPow P (fun ω ↦ X ω 0 + X ω 1) =
        stableNormPow P (fun ω ↦ X ω 0) + stableNormPow P (fun ω ↦ X ω 1) ∧
      stableNormPow P (fun ω ↦ X ω 0 - X ω 1) =
        stableNormPow P (fun ω ↦ X ω 0) + stableNormPow P (fun ω ↦ X ω 1) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hX0 := aemeasurable_coord h 0; have hX1 := aemeasurable_coord h 1
  have him_re : ∀ θ : EuclideanSpace ℝ (Fin 2),
      (charFun (P.map (fun ω ↦ ⟪θ, X ω⟫)) 1).im = 0 ∧
        0 < (charFun (P.map (fun ω ↦ ⟪θ, X ω⟫)) 1).re := fun θ ↦ by
    rw [h.charFun_map_inner_eq θ 1, one_smul]; exact ⟨h.charFun_im_eq_zero θ, h.charFun_re_pos θ⟩
  have h0 : (charFun (P.map (fun ω ↦ X ω 0)) 1).im = 0 ∧
      0 < (charFun (P.map (fun ω ↦ X ω 0)) 1).re := by
    simpa only [inner_vec2, one_mul, zero_mul, add_zero] using him_re !₂[1, 0]
  have h1 : (charFun (P.map (fun ω ↦ X ω 1)) 1).im = 0 ∧
      0 < (charFun (P.map (fun ω ↦ X ω 1)) 1).re := by
    simpa only [inner_vec2, zero_mul, one_mul, zero_add] using him_re !₂[0, 1]
  have hre_add : (charFun (P.map (fun ω ↦ X ω 0 + X ω 1)) 1).re =
      (charFun (P.map (fun ω ↦ X ω 0)) 1).re * (charFun (P.map (fun ω ↦ X ω 1)) 1).re := by
    rw [congr_fun (hind.charFun_map_fun_add_eq_mul hX0 hX1) 1, Pi.mul_apply, Complex.mul_re,
      h0.1, h1.1, mul_zero, sub_zero]
  have hre_sub : (charFun (P.map (fun ω ↦ X ω 0 - X ω 1)) 1).re =
      (charFun (P.map (fun ω ↦ X ω 0)) 1).re * (charFun (P.map (fun ω ↦ X ω 1)) 1).re := by
    have hcf := congr_fun
      ((hind.comp measurable_id measurable_neg).charFun_map_fun_add_eq_mul hX0 hX1.neg) 1
    simpa only [Pi.mul_apply, Pi.neg_apply, ← sub_eq_add_neg] using
      (congrArg Complex.re hcf).trans (by
        rw [Pi.mul_apply, Complex.mul_re, charFun_map_neg_one P hX1, Complex.conj_re,
          Complex.conj_im, h0.1, h1.1, neg_zero, mul_zero, sub_zero])
  constructor <;> simp only [stableNormPow_def, hre_add, hre_sub,
    Real.log_mul h0.2.ne' h1.2.ne'] <;> ring

/-- Extended codifference characterizes independence for all `α ∈ (0, 2)`. -/
theorem indepFun_iff_extendedCodifference_eq_zero_of_mem_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (hα : α ∈ Set.Ioo 0 2)
    (h : IsSymmAlphaStableVector P α X Γ) :
    IndepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P ↔
      extendedCodifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) = 0 := by
  constructor
  · intro hind; obtain ⟨hn_add, hn_sub⟩ := stableNormPow_add_and_sub_of_indepFun h hind
    rw [extendedCodifference_def]
    change stableNormPow P (fun ω ↦ X ω 0) + stableNormPow P (fun ω ↦ X ω 1) -
        (stableNormPow P (fun ω ↦ X ω 0 - X ω 1) +
          stableNormPow P (fun ω ↦ X ω 0 + X ω 1)) / 2 = 0
    rw [hn_sub, hn_add]; ring
  · intro heq; rw [extendedCodifference_eq_integral_qAlpha h hα.1.le] at heq
    have hnonneg : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[Γ]
        fun s ↦ qAlpha α (s 0) (s 1) := ae_of_all _ fun s ↦ qAlpha_nonneg hα (s 0) (s 1)
    have hq0 : ∀ᵐ s ∂Γ, qAlpha α (s 0) (s 1) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg (integrable_qAlpha h hα.1.le)).mp heq
    exact indepFun_of_ae_mul_eq_zero hα.1 h
      (hq0.mono fun s hs ↦ (qAlpha_eq_zero_iff hα (s 0) (s 1)).mp hs)
/-- Extended codifference characterizes independence for jointly symmetric `α`-stable random
variables with `1 < α < 2`. -/
theorem indepFun_iff_extendedCodifference_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (hα : α ∈ Set.Ioo 1 2)
    (h : IsSymmAlphaStableVector P α X Γ) :
    IndepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P ↔
      extendedCodifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) = 0 :=
  indepFun_iff_extendedCodifference_eq_zero_of_mem_Ioo ⟨by linarith [hα.1], hα.2⟩ h
/-- Independence implies vanishing of classical codifference for any symmetric `α`-stable pair. -/
theorem codifference_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h : IsSymmAlphaStableVector P α X Γ)
    (hind : IndepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) :
    codifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) = 0 := by
  obtain ⟨_, hn_sub⟩ := stableNormPow_add_and_sub_of_indepFun h hind
  rw [codifference_def]
  change stableNormPow P (fun ω ↦ X ω 0) + stableNormPow P (fun ω ↦ X ω 1) -
      stableNormPow P (fun ω ↦ X ω 0 - X ω 1) = 0
  rw [hn_sub]; ring
private lemma sub_rpow_kernel_nonneg {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (u v : ℝ) :
    0 ≤ |u| ^ α + |v| ^ α - |u - v| ^ α := by
  have h1 := Real.rpow_le_rpow (abs_nonneg _) (abs_sub u v) hα.1.le
  have h2 := Real.rpow_add_le_add_rpow (abs_nonneg u) (abs_nonneg v) hα.1.le hα.2.le; linarith
private lemma sub_rpow_kernel_eq_zero_iff {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (u v : ℝ) :
    |u| ^ α + |v| ^ α - |u - v| ^ α = 0 ↔ u * v = 0 := by
  constructor
  · intro heq; by_contra huv
    have h1 := Real.rpow_le_rpow (abs_nonneg _) (abs_sub u v) hα.1.le
    have h2 := rpow_add_lt_add_rpow (abs_pos.mpr (mul_ne_zero_iff.mp huv).1)
      (abs_pos.mpr (mul_ne_zero_iff.mp huv).2) hα.2; linarith
  · intro huv; rcases mul_eq_zero.mp huv with rfl | rfl <;> simp [Real.zero_rpow hα.1.ne']
/-- For `0 < α < 1`, classical codifference also characterizes independence of jointly symmetric
`α`-stable random variables. -/
theorem indepFun_iff_codifference_eq_zero_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (hα : α ∈ Set.Ioo 0 1)
    (h : IsSymmAlphaStableVector P α X Γ) :
    IndepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P ↔
      codifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) = 0 := by
  refine ⟨codifference_eq_zero_of_indepFun h, fun heq ↦ ?_⟩
  rw [codifference_eq_integral h hα.1.le] at heq
  obtain ⟨hi0, hi1, his, _⟩ := integrable_rpow_quad h hα.1.le
  have hnonneg : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[Γ]
      fun s ↦ |s 0| ^ α + |s 1| ^ α - |s 0 - s 1| ^ α :=
    ae_of_all _ fun s ↦ sub_rpow_kernel_nonneg hα (s 0) (s 1)
  have hk0 : ∀ᵐ s ∂Γ, |s 0| ^ α + |s 1| ^ α - |s 0 - s 1| ^ α = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg ((hi0.add hi1).sub his)).mp heq
  exact indepFun_of_ae_mul_eq_zero hα.1 h
    (hk0.mono fun s hs ↦ (sub_rpow_kernel_eq_zero_iff hα (s 0) (s 1)).mp hs)
end IndependenceCharacterization
/-! ### Section 4: Empirical Codifference Estimators and Strong Consistency -/
section EmpiricalEstimators

/-- Empirical cosine average `n⁻¹ ∑_{i < n} cos(z_i)` (returning `0` when `n = 0`). -/
def empiricalCosAvg (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.cos (z i)
theorem empiricalCosAvg_def (z : ℕ → ℝ) (n : ℕ) :
    empiricalCosAvg z n =
      if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.cos (z i) := rfl
@[simp] theorem empiricalCosAvg_zero (z : ℕ → ℝ) : empiricalCosAvg z 0 = 0 := by
  simp [empiricalCosAvg]
/-- Nonzero-sample formula for `empiricalCosAvg`. -/
theorem empiricalCosAvg_eq (z : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    empiricalCosAvg z n = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.cos (z i) := ite_eq_right hn
/-- Empirical classical codifference estimator. -/
def empiricalCodiff (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  let cxy := empiricalCosAvg (fun i ↦ x i - y i) n
  let cx := empiricalCosAvg x n; let cy := empiricalCosAvg y n
  if n = 0 ∨ cxy = 0 ∨ cx = 0 ∨ cy = 0 then 0 else Real.log |cxy / (cx * cy)|
theorem empiricalCodiff_def (x y : ℕ → ℝ) (n : ℕ) :
    empiricalCodiff x y n =
      let cxy := empiricalCosAvg (fun i ↦ x i - y i) n
      let cx := empiricalCosAvg x n; let cy := empiricalCosAvg y n
      if n = 0 ∨ cxy = 0 ∨ cx = 0 ∨ cy = 0 then 0 else Real.log |cxy / (cx * cy)| := rfl
@[simp] theorem empiricalCodiff_zero (x y : ℕ → ℝ) : empiricalCodiff x y 0 = 0 := by
  simp [empiricalCodiff]
/-- Positive-average logarithm formula for `empiricalCodiff`. -/
theorem empiricalCodiff_eq_log_of_pos {x y : ℕ → ℝ} {n : ℕ}
    (hcxy : 0 < empiricalCosAvg (fun i ↦ x i - y i) n)
    (hcx : 0 < empiricalCosAvg x n) (hcy : 0 < empiricalCosAvg y n) :
    empiricalCodiff x y n = Real.log (empiricalCosAvg (fun i ↦ x i - y i) n /
      (empiricalCosAvg x n * empiricalCosAvg y n)) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hcx
  have hpos : 0 < empiricalCosAvg (fun i ↦ x i - y i) n /
      (empiricalCosAvg x n * empiricalCosAvg y n) := div_pos hcxy (mul_pos hcx hcy)
  rw [empiricalCodiff_def, ite_eq_right (by simp [hn, hcxy.ne', hcx.ne', hcy.ne']),
    abs_of_pos hpos]
/-- Empirical extended codifference estimator. -/
def empiricalExtendedCodiff (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  let csub := empiricalCosAvg (fun i ↦ x i - y i) n
  let cadd := empiricalCosAvg (fun i ↦ x i + y i) n
  let cx := empiricalCosAvg x n; let cy := empiricalCosAvg y n
  if n = 0 ∨ csub = 0 ∨ cadd = 0 ∨ cx = 0 ∨ cy = 0 then 0
  else (1 / 2 : ℝ) * Real.log |(csub * cadd) / (cx ^ 2 * cy ^ 2)|
theorem empiricalExtendedCodiff_def (x y : ℕ → ℝ) (n : ℕ) :
    empiricalExtendedCodiff x y n =
      let csub := empiricalCosAvg (fun i ↦ x i - y i) n
      let cadd := empiricalCosAvg (fun i ↦ x i + y i) n
      let cx := empiricalCosAvg x n; let cy := empiricalCosAvg y n
      if n = 0 ∨ csub = 0 ∨ cadd = 0 ∨ cx = 0 ∨ cy = 0 then 0
      else (1 / 2 : ℝ) * Real.log |(csub * cadd) / (cx ^ 2 * cy ^ 2)| := rfl
@[simp] theorem empiricalExtendedCodiff_zero (x y : ℕ → ℝ) :
    empiricalExtendedCodiff x y 0 = 0 := by simp [empiricalExtendedCodiff]
/-- Positive-average half-logarithm formula for `empiricalExtendedCodiff`. -/
theorem empiricalExtendedCodiff_eq_log_of_pos {x y : ℕ → ℝ} {n : ℕ}
    (hcsub : 0 < empiricalCosAvg (fun i ↦ x i - y i) n)
    (hcadd : 0 < empiricalCosAvg (fun i ↦ x i + y i) n)
    (hcx : 0 < empiricalCosAvg x n) (hcy : 0 < empiricalCosAvg y n) :
    empiricalExtendedCodiff x y n =
      (1 / 2 : ℝ) * Real.log ((empiricalCosAvg (fun i ↦ x i - y i) n *
        empiricalCosAvg (fun i ↦ x i + y i) n) /
        (empiricalCosAvg x n ^ 2 * empiricalCosAvg y n ^ 2)) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hcx
  have hpos : 0 < (empiricalCosAvg (fun i ↦ x i - y i) n *
      empiricalCosAvg (fun i ↦ x i + y i) n) /
      (empiricalCosAvg x n ^ 2 * empiricalCosAvg y n ^ 2) := by positivity
  rw [empiricalExtendedCodiff_def,
    ite_eq_right (by simp [hn, hcsub.ne', hcadd.ne', hcx.ne', hcy.ne']), abs_of_pos hpos]

private lemma integrable_cos_linear (θ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure θ] (a b : ℝ) :
    Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (a * s 0 + b * s 1)) θ :=
  Integrable.of_bound (Real.continuous_cos.comp ((continuous_const.mul
    (PiLp.continuous_apply 2 _ 0)).add (continuous_const.mul
      (PiLp.continuous_apply 2 _ 1)))).aestronglyMeasurable 1
    (ae_of_all _ fun s ↦ by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
private lemma ae_tendsto_empiricalCosAvg_linear (θ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure θ] (a b : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ θ),
      Tendsto (fun n ↦ empiricalCosAvg (fun i ↦ a * ω i 0 + b * ω i 1) n) atTop
        (𝓝 (∫ s, Real.cos (a * s 0 + b * s 1) ∂θ)) := by
  refine (TauCeti.Probability.strong_law_ae_infinitePi θ (integrable_cos_linear θ a b)).mono
    fun ω hω ↦ hω.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [empiricalCosAvg_eq _ (Nat.pos_iff_ne_zero.mp hn), smul_eq_mul]
private lemma integral_cos_linear_pos (θ : Measure (EuclideanSpace ℝ (Fin 2))) {α : ℝ}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (hθ : IsSymmAlphaStableVector θ α id Γ) (a b : ℝ) :
    0 < ∫ s : EuclideanSpace ℝ (Fin 2), Real.cos (a * s 0 + b * s 1) ∂θ := by
  simpa only [inner_vec2, id_eq] using hθ.integral_cos_inner_pos !₂[a, b]
private lemma integral_cos_quad_pos (θ : Measure (EuclideanSpace ℝ (Fin 2))) {α : ℝ}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (hθ : IsSymmAlphaStableVector θ α id Γ) :
    (0 < ∫ s : EuclideanSpace ℝ (Fin 2), Real.cos (s 0) ∂θ) ∧
      (0 < ∫ s : EuclideanSpace ℝ (Fin 2), Real.cos (s 1) ∂θ) ∧
      (0 < ∫ s : EuclideanSpace ℝ (Fin 2), Real.cos (s 0 - s 1) ∂θ) ∧
      (0 < ∫ s : EuclideanSpace ℝ (Fin 2), Real.cos (s 0 + s 1) ∂θ) :=
  ⟨by simpa using integral_cos_linear_pos θ hθ 1 0,
   by simpa using integral_cos_linear_pos θ hθ 0 1,
   by simpa [sub_eq_add_neg] using integral_cos_linear_pos θ hθ 1 (-1),
   by simpa using integral_cos_linear_pos θ hθ 1 1⟩

/-- Strong consistency of the empirical classical codifference estimator for i.i.d. observations
from a bivariate symmetric `α`-stable law `θ`. -/
theorem ae_tendsto_empiricalCodiff (θ : Measure (EuclideanSpace ℝ (Fin 2))) {α : ℝ}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (hθ : IsSymmAlphaStableVector θ α id Γ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ θ),
      Tendsto (fun n ↦ empiricalCodiff (fun i ↦ ω i 0) (fun i ↦ ω i 1) n) atTop
        (𝓝 (codifference θ (fun s ↦ s 0) (fun s ↦ s 1))) := by
  have _ : IsProbabilityMeasure θ := hθ.isProbabilityMeasure
  obtain ⟨hc0, hc1, hcsub, _⟩ := integral_cos_quad_pos θ hθ
  have htarget : codifference θ (fun s ↦ s 0) (fun s ↦ s 1) =
      Real.log ((∫ s : EuclideanSpace ℝ (Fin 2), Real.cos (s 0 - s 1) ∂θ) /
        ((∫ s : EuclideanSpace ℝ (Fin 2), Real.cos (s 0) ∂θ) *
          (∫ s : EuclideanSpace ℝ (Fin 2), Real.cos (s 1) ∂θ))) := by
    simpa only [id_eq] using codifference_eq_log_cos_of_symmAlphaStable hθ
  filter_upwards [ae_tendsto_empiricalCosAvg_linear θ 1 0,
    ae_tendsto_empiricalCosAvg_linear θ 0 1,
    ae_tendsto_empiricalCosAvg_linear θ 1 (-1)] with ω hω0 hω1 hωsub
  simp only [one_mul, zero_mul, add_zero, zero_add] at hω0 hω1
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hωsub
  have hev : (fun n ↦ Real.log (empiricalCosAvg (fun i ↦ ω i 0 - ω i 1) n /
      (empiricalCosAvg (fun i ↦ ω i 0) n * empiricalCosAvg (fun i ↦ ω i 1) n))) =ᶠ[atTop]
      fun n ↦ empiricalCodiff (fun i ↦ ω i 0) (fun i ↦ ω i 1) n := by
    filter_upwards [hω0.eventually (lt_mem_nhds hc0), hω1.eventually (lt_mem_nhds hc1),
      hωsub.eventually (lt_mem_nhds hcsub)] with n h0n h1n hsn
    exact (empiricalCodiff_eq_log_of_pos hsn h0n h1n).symm
  exact htarget ▸ ((hωsub.div (hω0.mul hω1) (mul_pos hc0 hc1).ne').log
    (div_pos hcsub (mul_pos hc0 hc1)).ne').congr' hev
/-- Strong consistency of the empirical extended codifference estimator for i.i.d. observations
from a bivariate symmetric `α`-stable law `θ`. -/
theorem ae_tendsto_empiricalExtendedCodiff (θ : Measure (EuclideanSpace ℝ (Fin 2))) {α : ℝ}
    {Γ : Measure (EuclideanSpace ℝ (Fin 2))} (hθ : IsSymmAlphaStableVector θ α id Γ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ θ),
      Tendsto (fun n ↦ empiricalExtendedCodiff (fun i ↦ ω i 0) (fun i ↦ ω i 1) n) atTop
        (𝓝 (extendedCodifference θ (fun s ↦ s 0) (fun s ↦ s 1))) := by
  have _ : IsProbabilityMeasure θ := hθ.isProbabilityMeasure
  obtain ⟨hc0, hc1, hcsub, hcadd⟩ := integral_cos_quad_pos θ hθ
  have htarget := extendedCodifference_eq_half_log_cos θ
    (PiLp.continuous_apply 2 _ 0).measurable.aemeasurable
    (PiLp.continuous_apply 2 _ 1).measurable.aemeasurable hc0 hc1 hcsub hcadd
  filter_upwards [ae_tendsto_empiricalCosAvg_linear θ 1 0,
    ae_tendsto_empiricalCosAvg_linear θ 0 1, ae_tendsto_empiricalCosAvg_linear θ 1 (-1),
    ae_tendsto_empiricalCosAvg_linear θ 1 1] with ω hω0 hω1 hωsub hωadd
  simp only [one_mul, zero_mul, add_zero, zero_add] at hω0 hω1 hωadd
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hωsub
  have hev : (fun n ↦ (1 / 2 : ℝ) * Real.log ((empiricalCosAvg (fun i ↦ ω i 0 - ω i 1) n *
      empiricalCosAvg (fun i ↦ ω i 0 + ω i 1) n) /
      (empiricalCosAvg (fun i ↦ ω i 0) n ^ 2 * empiricalCosAvg (fun i ↦ ω i 1) n ^ 2)))
      =ᶠ[atTop] fun n ↦ empiricalExtendedCodiff (fun i ↦ ω i 0) (fun i ↦ ω i 1) n := by
    filter_upwards [hω0.eventually (lt_mem_nhds hc0), hω1.eventually (lt_mem_nhds hc1),
      hωsub.eventually (lt_mem_nhds hcsub), hωadd.eventually (lt_mem_nhds hcadd)] with
      n h0n h1n hsn han
    exact (empiricalExtendedCodiff_eq_log_of_pos hsn han h0n h1n).symm
  have hratio := (hωsub.mul hωadd).div ((hω0.pow 2).mul (hω1.pow 2)) (by positivity)
  exact htarget ▸ ((hratio.log (by positivity)).const_mul (1 / 2 : ℝ)).congr' hev

end EmpiricalEstimators

/-! ### Section 5: Concrete $S\alpha S_2$ Realizations and Separation Witnesses -/

section DiscreteRealizations

/-- Product of `m` independent standard symmetric `α`-stable laws on `Fin m → ℝ`. -/
def discreteSymmStableMeasure (α : ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ TauCeti.Probability.stableMeasure α 0 1 0
theorem discreteSymmStableMeasure_def (α : ℝ) (m : ℕ) :
    discreteSymmStableMeasure α m =
      Measure.pi fun _ : Fin m ↦ TauCeti.Probability.stableMeasure α 0 1 0 := rfl
/-- Discrete symmetric `α`-stable random vector in `ℝ²` built from `m` independent scalar
symmetric `α`-stable coordinates along unit directions `s k`. -/
def discreteSymmStableVector (α : ℝ) {m : ℕ} (c : Fin m → ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) (z : Fin m → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ k, (c k) ^ (1 / α) • z k • s k
theorem discreteSymmStableVector_def (α : ℝ) {m : ℕ} (c : Fin m → ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) (z : Fin m → ℝ) :
    discreteSymmStableVector α c s z = ∑ k, (c k) ^ (1 / α) • z k • s k := rfl
/-- Symmetric finite spectral measure `∑ k, (c k / 2) • (δ_{s_k} + δ_{-s_k})` associated with
`discreteSymmStableVector`. -/
def discreteSymmStableSpectralMeasure {m : ℕ} (c : Fin m → ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ k, ENNReal.ofReal (c k / 2) • (Measure.dirac (s k) + Measure.dirac (-s k))
theorem discreteSymmStableSpectralMeasure_def {m : ℕ} (c : Fin m → ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) :
    discreteSymmStableSpectralMeasure c s =
      ∑ k, ENNReal.ofReal (c k / 2) • (Measure.dirac (s k) + Measure.dirac (-s k)) := rfl
private lemma discreteSymmStableSpectralMeasure_apply {m : ℕ} (c : Fin m → ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    discreteSymmStableSpectralMeasure c s A =
      ∑ k, ENNReal.ofReal (c k / 2) * (Measure.dirac (s k) A + Measure.dirac (-s k) A) := by
  rw [discreteSymmStableSpectralMeasure_def]
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction_on with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply, smul_eq_mul, add_apply, ih]
private lemma integral_discreteSymmStableSpectralMeasure {m : ℕ} {c : Fin m → ℝ}
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂(discreteSymmStableSpectralMeasure c s) =
      ∑ k, (ENNReal.ofReal (c k / 2)).toReal * (f (s k) + f (-s k)) := by
  rw [discreteSymmStableSpectralMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
  · intro k _
    exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
      ENNReal.ofReal_ne_top
private lemma charFun_stableMeasure_zero_one_zero {α : ℝ} (hα : α ∈ Set.Ioc 0 2) (t : ℝ) :
    charFun (TauCeti.Probability.stableMeasure α 0 1 0) t =
      Complex.exp ((-|t| ^ α : ℝ) : ℂ) := by
  rw [TauCeti.Probability.charFun_stableMeasure hα (by simp) 1 0 t]
  have hψ : TauCeti.Probability.stableCharacteristicExponent α 0 (((1 : ℝ≥0) : ℝ) * t) =
      ((- |t| ^ α : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [TauCeti.Probability.stableCharacteristicExponent_re hα.1.ne']
    · rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]; simp
  rw [hψ]; simp

/-- `discreteSymmStableVector` is a genuine symmetric `α`-stable vector under
`discreteSymmStableMeasure` with spectral measure `discreteSymmStableSpectralMeasure`. -/
theorem isSymmAlphaStableVector_discreteSymmStableVector {α : ℝ} (hα : α ∈ Set.Ioc 0 2)
    {m : ℕ} {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k)
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} (hs : ∀ k, ‖s k‖ = 1) :
    IsSymmAlphaStableVector (discreteSymmStableMeasure α m) α
      (discreteSymmStableVector α c s) (discreteSymmStableSpectralMeasure c s) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 1 0) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by simp) 1 0
  have hXcont : Continuous (discreteSymmStableVector α c s) := by
    unfold discreteSymmStableVector; fun_prop
  have hΓfin : IsFiniteMeasure (discreteSymmStableSpectralMeasure c s) := by
    rw [isFiniteMeasure_iff, discreteSymmStableSpectralMeasure_apply]
    exact ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  have hΓsph : discreteSymmStableSpectralMeasure c s (Metric.sphere 0 1)ᶜ = 0 := by
    rw [discreteSymmStableSpectralMeasure_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsk : s k ∉ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      simpa [mem_sphere_zero_iff_norm] using hs k
    have hnsk : -s k ∉ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      simpa [mem_sphere_zero_iff_norm, norm_neg] using hs k
    simp [Measure.dirac_apply' _ Metric.isClosed_sphere.measurableSet.compl, hsk, hnsk]
  have hΓneg : (discreteSymmStableSpectralMeasure c s).map Neg.neg =
      discreteSymmStableSpectralMeasure c s := by
    rw [discreteSymmStableSpectralMeasure_def]
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction_on with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Measure.map_add _ _ continuous_neg.measurable, ih,
        Measure.map_smul _ continuous_neg.measurable.aemeasurable,
        Measure.map_add _ _ continuous_neg.measurable,
        Measure.map_dirac' continuous_neg.measurable (s a),
        Measure.map_dirac' continuous_neg.measurable (-s a), neg_neg,
        add_comm (Measure.dirac (-s a))]
  refine ⟨by rw [discreteSymmStableMeasure_def]; infer_instance, hXcont.measurable.aemeasurable,
    hΓfin, hΓsph, hΓneg, fun θ ↦ ?_⟩
  rw [charFun_apply, integral_map hXcont.measurable.aemeasurable (by fun_prop)]
  have hprod : (fun z : Fin m → ℝ ↦ Complex.exp (⟪discreteSymmStableVector α c s z, θ⟫ *
      Complex.I)) = fun z ↦ ∏ k, Complex.exp (((c k ^ (1 / α) * ⟪s k, θ⟫ : ℝ) : ℂ) *
      (z k : ℂ) * Complex.I) := by
    ext z; rw [discreteSymmStableVector_def, sum_inner]
    simp_rw [real_inner_smul_left, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2; push_cast; ring
  rw [hprod, discreteSymmStableMeasure_def, integral_fintype_prod_eq_prod
    (fun k (x : ℝ) ↦ Complex.exp (((c k ^ (1 / α) * ⟪s k, θ⟫ : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  have hfac : ∀ k : Fin m,
      (∫ x : ℝ, Complex.exp (((c k ^ (1 / α) * ⟪s k, θ⟫ : ℝ) : ℂ) * (x : ℂ) * Complex.I)
        ∂(TauCeti.Probability.stableMeasure α 0 1 0)) =
        Complex.exp ((-(c k * |⟪θ, s k⟫| ^ α) : ℝ) : ℂ) := fun k ↦ by
    rw [← charFun_apply_real, charFun_stableMeasure_zero_one_zero hα]; congr 2
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hc k) _),
      Real.mul_rpow (Real.rpow_nonneg (hc k) _) (abs_nonneg _), real_inner_comm]
    rcases (hc k).eq_or_lt with hk0 | hkpos
    · rw [← hk0, Real.zero_rpow (one_div_ne_zero hα.1.ne'), Real.zero_rpow hα.1.ne', zero_mul]
    · rw [← Real.rpow_mul hkpos.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  simp_rw [hfac, ← Complex.exp_sum]
  have hspec : (∫ x, |⟪θ, x⟫| ^ α ∂(discreteSymmStableSpectralMeasure c s)) =
      ∑ k, c k * |⟪θ, s k⟫| ^ α := by
    rw [integral_discreteSymmStableSpectralMeasure]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (hc k) zero_le_two), inner_neg_right, abs_neg]; ring
  rw [hspec]; push_cast; rw [Finset.sum_neg_distrib]
/-- Classical codifference of `discreteSymmStableVector` as a finite sum over spectral atoms. -/
theorem codifference_discreteSymmStableVector {α : ℝ} (hα : α ∈ Set.Ioc 0 2)
    {m : ℕ} {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k)
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} (hs : ∀ k, ‖s k‖ = 1) :
    codifference (discreteSymmStableMeasure α m)
        (fun z ↦ discreteSymmStableVector α c s z 0)
        (fun z ↦ discreteSymmStableVector α c s z 1) =
      ∑ k, c k * (|s k 0| ^ α + |s k 1| ^ α - |s k 0 - s k 1| ^ α) := by
  rw [codifference_eq_integral (isSymmAlphaStableVector_discreteSymmStableVector hα hc hs)
    hα.1.le, integral_discreteSymmStableSpectralMeasure]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (hc k) zero_le_two)]; simp only [PiLp.neg_apply, abs_neg]
  rw [show (-(s k).ofLp 0 - -(s k).ofLp 1) = -((s k).ofLp 0 - (s k).ofLp 1) from by ring, abs_neg]
  ring
/-- Extended codifference of `discreteSymmStableVector` as a finite sum over spectral atoms. -/
theorem extendedCodifference_discreteSymmStableVector {α : ℝ} (hα : α ∈ Set.Ioc 0 2)
    {m : ℕ} {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k)
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} (hs : ∀ k, ‖s k‖ = 1) :
    extendedCodifference (discreteSymmStableMeasure α m)
        (fun z ↦ discreteSymmStableVector α c s z 0)
        (fun z ↦ discreteSymmStableVector α c s z 1) =
      ∑ k, c k * qAlpha α (s k 0) (s k 1) := by
  rw [extendedCodifference_eq_integral_qAlpha
    (isSymmAlphaStableVector_discreteSymmStableVector hα hc hs) hα.1.le,
    integral_discreteSymmStableSpectralMeasure]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (hc k) zero_le_two)]
  simp only [PiLp.neg_apply]; rw [qAlpha_neg_left, qAlpha_neg_right]; ring

private lemma norm_vec2_unit_axes (i : Fin 2) :
    ‖(![!₂[(1 : ℝ), 0], !₂[0, (1 : ℝ)]] i : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  fin_cases i <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
private lemma norm_vec2_diag (a b : ℝ) (ha : a ^ 2 + b ^ 2 = 1) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, ha, Real.sqrt_one]
private lemma inv_sqrt2_sq_add_sq : (1 / √2 : ℝ) ^ 2 + (1 / √2 : ℝ) ^ 2 = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; linarith
private lemma one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

/-- Independent non-degenerate `(3/2)`-stable witness probability measure on `Fin 2 → ℝ`. -/
def indepWitnessMeasure : Measure (Fin 2 → ℝ) := discreteSymmStableMeasure (3 / 2) 2
/-- Independent non-degenerate `(3/2)`-stable witness vector `(Z₀, Z₁)`. -/
def indepWitnessVector : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
  discreteSymmStableVector (3 / 2) ![1, 1] ![!₂[1, 0], !₂[0, 1]]
/-- Spectral measure of the independent witness. -/
def indepWitnessSpectral : Measure (EuclideanSpace ℝ (Fin 2)) :=
  discreteSymmStableSpectralMeasure ![1, 1] ![!₂[1, 0], !₂[0, 1]]
/-- The independent witness is symmetric `(3/2)`-stable. -/
theorem isSymmAlphaStableVector_indepWitness :
    IsSymmAlphaStableVector indepWitnessMeasure (3 / 2) indepWitnessVector
      indepWitnessSpectral :=
  isSymmAlphaStableVector_discreteSymmStableVector ⟨by norm_num, by norm_num⟩
    (fun k ↦ by fin_cases k <;> norm_num) norm_vec2_unit_axes
/-- First coordinate of `indepWitnessVector` has stable norm power `1`. -/
theorem stableNormPow_indepWitness_coord_zero :
    stableNormPow indepWitnessMeasure (fun z ↦ indepWitnessVector z 0) = 1 := by
  have heq := stableNormPow_linear_eq_integral isSymmAlphaStableVector_indepWitness 1 0
  simp only [one_mul, zero_mul, add_zero] at heq
  rw [heq, indepWitnessSpectral, integral_discreteSymmStableSpectralMeasure, Fin.sum_univ_two]
  norm_num
/-- Second coordinate of `indepWitnessVector` has stable norm power `1`. -/
theorem stableNormPow_indepWitness_coord_one :
    stableNormPow indepWitnessMeasure (fun z ↦ indepWitnessVector z 1) = 1 := by
  have heq := stableNormPow_linear_eq_integral isSymmAlphaStableVector_indepWitness 0 1
  simp only [zero_mul, one_mul, zero_add] at heq
  rw [heq, indepWitnessSpectral, integral_discreteSymmStableSpectralMeasure, Fin.sum_univ_two]
  norm_num
/-- Extended codifference vanishes on `indepWitnessVector`. -/
theorem extendedCodifference_indepWitness :
    extendedCodifference indepWitnessMeasure (fun z ↦ indepWitnessVector z 0)
      (fun z ↦ indepWitnessVector z 1) = 0 := by
  rw [indepWitnessMeasure, indepWitnessVector,
    extendedCodifference_discreteSymmStableVector ⟨by norm_num, by norm_num⟩
      (fun k ↦ by fin_cases k <;> norm_num) norm_vec2_unit_axes, Fin.sum_univ_two]
  simp [qAlpha_zero_left, qAlpha_zero_right]
/-- The coordinates of `indepWitnessVector` are independent. -/
theorem indepFun_indepWitness :
    IndepFun (fun z ↦ indepWitnessVector z 0) (fun z ↦ indepWitnessVector z 1)
      indepWitnessMeasure :=
  (indepFun_iff_extendedCodifference_eq_zero ⟨by norm_num, by norm_num⟩
    isSymmAlphaStableVector_indepWitness).mpr extendedCodifference_indepWitness
/-- Dependent non-degenerate `(3/2)`-stable witness probability measure on `Fin 1 → ℝ`. -/
def depWitnessMeasure : Measure (Fin 1 → ℝ) := discreteSymmStableMeasure (3 / 2) 1
/-- Dependent non-degenerate `(3/2)`-stable witness vector along `(1/√2, 1/√2)`. -/
def depWitnessVector : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
  discreteSymmStableVector (3 / 2) ![1] ![!₂[1 / √2, 1 / √2]]
/-- Spectral measure of the dependent witness. -/
def depWitnessSpectral : Measure (EuclideanSpace ℝ (Fin 2)) :=
  discreteSymmStableSpectralMeasure ![1] ![!₂[1 / √2, 1 / √2]]
/-- The dependent witness is symmetric `(3/2)`-stable. -/
theorem isSymmAlphaStableVector_depWitness :
    IsSymmAlphaStableVector depWitnessMeasure (3 / 2) depWitnessVector depWitnessSpectral :=
  isSymmAlphaStableVector_discreteSymmStableVector ⟨by norm_num, by norm_num⟩
    (fun k ↦ by fin_cases k; norm_num)
    (fun k ↦ by fin_cases k; exact norm_vec2_diag _ _ inv_sqrt2_sq_add_sq)
/-- Extended codifference is strictly positive on `depWitnessVector`. -/
theorem extendedCodifference_depWitness_pos :
    0 < extendedCodifference depWitnessMeasure (fun z ↦ depWitnessVector z 0)
      (fun z ↦ depWitnessVector z 1) := by
  rw [depWitnessMeasure, depWitnessVector,
    extendedCodifference_discreteSymmStableVector ⟨by norm_num, by norm_num⟩
      (fun k ↦ by fin_cases k; norm_num)
      (fun k ↦ by fin_cases k; exact norm_vec2_diag _ _ inv_sqrt2_sq_add_sq),
    Fin.sum_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_toLp, one_mul]
  exact qAlpha_pos_of_mul_ne_zero ⟨by norm_num, by norm_num⟩ (by positivity)
/-- The coordinates of `depWitnessVector` are dependent. -/
theorem not_indepFun_depWitness :
    ¬IndepFun (fun z ↦ depWitnessVector z 0) (fun z ↦ depWitnessVector z 1) depWitnessMeasure :=
  fun hind ↦ extendedCodifference_depWitness_pos.ne'
    ((indepFun_iff_extendedCodifference_eq_zero ⟨by norm_num, by norm_num⟩
      isSymmAlphaStableVector_depWitness).mp hind)
/-- Weights `[√2 - 1, 1]` for the separating witness. -/
def sepWitnessWeights : Fin 2 → ℝ := ![√2 - 1, 1]
/-- Unit directions `[(1/√2, 1/√2), (1/√2, -1/√2)]` for the separating witness. -/
def sepWitnessDirs : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1 / √2, 1 / √2], !₂[1 / √2, -1 / √2]]
/-- Separating `(3/2)`-stable witness probability measure on `Fin 2 → ℝ`. -/
def sepWitnessMeasure : Measure (Fin 2 → ℝ) := discreteSymmStableMeasure (3 / 2) 2
/-- Separating `(3/2)`-stable witness vector with dependent coordinates and zero classical
codifference. -/
def sepWitnessVector : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
  discreteSymmStableVector (3 / 2) sepWitnessWeights sepWitnessDirs
/-- Spectral measure of the separating witness. -/
def sepWitnessSpectral : Measure (EuclideanSpace ℝ (Fin 2)) :=
  discreteSymmStableSpectralMeasure sepWitnessWeights sepWitnessDirs
private lemma sepWitnessWeights_nonneg (k : Fin 2) : 0 ≤ sepWitnessWeights k := by
  fin_cases k
  · simp [sepWitnessWeights, sub_nonneg, one_lt_sqrt_two.le]
  · simp [sepWitnessWeights]
private lemma sepWitnessDirs_norm (k : Fin 2) : ‖sepWitnessDirs k‖ = 1 := by
  fin_cases k
  · exact norm_vec2_diag _ _ inv_sqrt2_sq_add_sq
  · refine norm_vec2_diag _ _ ?_; simpa [neg_div, neg_sq] using inv_sqrt2_sq_add_sq
/-- The separating witness is symmetric `(3/2)`-stable. -/
theorem isSymmAlphaStableVector_sepWitness :
    IsSymmAlphaStableVector sepWitnessMeasure (3 / 2) sepWitnessVector sepWitnessSpectral :=
  isSymmAlphaStableVector_discreteSymmStableVector ⟨by norm_num, by norm_num⟩
    sepWitnessWeights_nonneg sepWitnessDirs_norm
/-- Classical codifference vanishes on `sepWitnessVector`. -/
theorem codifference_sepWitness_eq_zero :
    codifference sepWitnessMeasure (fun z ↦ sepWitnessVector z 0)
      (fun z ↦ sepWitnessVector z 1) = 0 := by
  rw [sepWitnessMeasure, sepWitnessVector,
    codifference_discreteSymmStableVector ⟨by norm_num, by norm_num⟩
      sepWitnessWeights_nonneg sepWitnessDirs_norm, Fin.sum_univ_two]
  simp only [sepWitnessWeights, sepWitnessDirs, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_toLp, sub_self, abs_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
    sub_zero, one_mul]
  set r : ℝ := 1 / √2; have hr : 0 < r := by positivity
  have hrn : |-1 / √2| = r := by rw [neg_div, abs_neg, abs_of_pos hr]
  have h2r : |r - -1 / √2| = 2 * r := by
    rw [neg_div, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [abs_of_pos hr, hrn, h2r, Real.mul_rpow (by norm_num) hr.le, h2pow]; ring
/-- Extended codifference is strictly positive on `sepWitnessVector`. -/
theorem extendedCodifference_sepWitness_pos :
    0 < extendedCodifference sepWitnessMeasure (fun z ↦ sepWitnessVector z 0)
      (fun z ↦ sepWitnessVector z 1) := by
  rw [sepWitnessMeasure, sepWitnessVector,
    extendedCodifference_discreteSymmStableVector ⟨by norm_num, by norm_num⟩
      sepWitnessWeights_nonneg sepWitnessDirs_norm, Fin.sum_univ_two]
  simp only [sepWitnessWeights, sepWitnessDirs, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_toLp, one_mul]
  have hq0 := qAlpha_pos_of_mul_ne_zero (α := 3 / 2) ⟨by norm_num, by norm_num⟩
    (by positivity : (1 / √2) * (1 / √2) ≠ 0)
  have hq1 := qAlpha_pos_of_mul_ne_zero (α := 3 / 2) ⟨by norm_num, by norm_num⟩
    (by positivity : (1 / √2) * (-1 / √2) ≠ 0)
  linarith [mul_pos (sub_pos.mpr one_lt_sqrt_two) hq0]
/-- The coordinates of `sepWitnessVector` are dependent despite zero classical codifference. -/
theorem not_indepFun_sepWitness :
    ¬IndepFun (fun z ↦ sepWitnessVector z 0) (fun z ↦ sepWitnessVector z 1) sepWitnessMeasure :=
  fun hind ↦ extendedCodifference_sepWitness_pos.ne'
    ((indepFun_iff_extendedCodifference_eq_zero ⟨by norm_num, by norm_num⟩
      isSymmAlphaStableVector_sepWitness).mp hind)
/-- Existence of a non-degenerate bivariate symmetric `α`-stable pair with `1 < α < 2` whose
classical codifference vanishes even though its coordinates are dependent (and detected by
extended codifference). -/
theorem exists_symmAlphaStable_codifference_zero_not_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (α : ℝ)
      (X : Ω → EuclideanSpace ℝ (Fin 2)) (Γ : Measure (EuclideanSpace ℝ (Fin 2))),
      α ∈ Set.Ioo 1 2 ∧ IsSymmAlphaStableVector P α X Γ ∧
      codifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) = 0 ∧
      0 < extendedCodifference P (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) ∧
      ¬IndepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P :=
  ⟨Fin 2 → ℝ, inferInstance, sepWitnessMeasure, 3 / 2, sepWitnessVector, sepWitnessSpectral,
    ⟨by norm_num, by norm_num⟩, isSymmAlphaStableVector_sepWitness, codifference_sepWitness_eq_zero,
    extendedCodifference_sepWitness_pos, not_indepFun_sepWitness⟩
end DiscreteRealizations
end Papers.arxiv_2607_20821
