module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2607_11460.Defs
public import Papers.arxiv_2607_11460.SupportingLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import all Papers.arxiv_2607_11460.Defs

/-!
# Regularity, Convexity, and Dual Bounds of the Smoothed WDRO Objective

Formalization of convexity, differentiability, $C^2$ regularity, dual multiplier upper bounds,
and gradient Lipschitzness for the smoothed Wasserstein distributionally robust objective
from Villuendas, Besançon, and Malick (`arXiv:2607.11460v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.integrable_norm_pow_mul_exp_stdGaussian`,
  `Papers.arxiv_2607_11460.wdroInnerExp_pos`: Gaussian exponential-moment integrability and
  positivity of the tilted normalizing integral.
* `Papers.arxiv_2607_11460.convexOn_wdroInnerSmooth`,
  `Papers.arxiv_2607_11460.convexOn_smoothedWDROObj`,
  `Papers.arxiv_2607_11460.convexOn_smoothedWDROObj_lam`: joint convexity of `φ_ε` and `F`
  (Proposition 1(a)).
* `Papers.arxiv_2607_11460.hasFDerivAt_wdroInnerSmooth`,
  `Papers.arxiv_2607_11460.hasFDerivAt_smoothedWDROObj`,
  `Papers.arxiv_2607_11460.gradient_smoothedWDROObj_x`,
  `Papers.arxiv_2607_11460.deriv_smoothedWDROObj_lam`,
  `Papers.arxiv_2607_11460.contDiffOn_smoothedWDROObj_of_finiteDimensional`,
  `Papers.arxiv_2607_11460.contDiffOn_smoothedWDROObj_of_hessianBound`: differentiability,
  closed-form gradients, and $C^2$ regularity of `F` (Proposition 1(b)).
* `Papers.arxiv_2607_11460.expectedCenterCost_le_explicit`,
  `Papers.arxiv_2607_11460.deriv_smoothedWDROObj_lam_nonneg_of_ge`,
  `Papers.arxiv_2607_11460.inf_smoothedWDROObj_Ici_eq_Icc`,
  `Papers.arxiv_2607_11460.inf_smoothedWDROObj_Ici_eq_Icc_explicit`: dual multiplier upper
  bounds (Proposition 3 and Corollary 1).
* `Papers.arxiv_2607_11460.exists_lipschitzGrad_smoothedWDROObj`: Lipschitz continuity of the
  gradient of `F` on `conv(X) × [0, λ_max]` (Lemma 1).

## Source correspondence

* `wdro.tex:453-484` (`prop: F is convex`, `prop: F is differentiable`).
* `wdro.tex:636-681` (`prop: upper bound on lambda max`, `coro: bound on lambda_max`).
* `wdro.tex:685-693` (`prop: F is L lipschitz`).

## Formalization notes

Compact-`Xi` Assumptions 1–3 (`wdro.tex:381-446`) and `unifLossNorm` (`wdro.tex:435`) alone do
not imply Proposition 1/3, Corollary 1, or Lemma 1 (`AmbientCounterexamples.lean`); ambient
`ℝ^d` regularity (`HasAmbientGaussianBounds`) and `M = 0`, `σ = 0`, `d = 0` are handled here.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_2607_11460

/-! ### 1. Gaussian exponential-moment integrability and positivity -/

section GaussianExpMoments

/-- Ambient `ℝ^d` regularity, convexity, and boundedness hypotheses on an explicit open convex
neighborhood `U`. -/
def HasAmbientGaussianBoundsOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : Set E) (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (M C μ Lc : ℝ) : Prop :=
  IsOpen U ∧ Convex ℝ U ∧ (∀ ζ, ContDiffOn ℝ 2 (fun x ↦ f x ζ) U) ∧
    (∀ ζ, ConvexOn ℝ U (fun x ↦ f x ζ)) ∧ (∀ x, Measurable (fun ζ ↦ f x ζ)) ∧
    (∀ x, Continuous (fun ζ ↦ gradient (fun y ↦ f y ζ) x)) ∧
    (∀ x, Continuous (fun ζ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x)) ∧
    0 ≤ M ∧ 0 ≤ C ∧ (∀ x ∈ U, ∀ ζ, |f x ζ| ≤ M) ∧
    (∀ x ∈ U, ∀ ζ, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C) ∧ (∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ ζ, ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x‖ ≤ B) ∧
    (∀ ξ, Measurable (fun ζ ↦ c ξ ζ)) ∧ 0 < μ ∧ 0 < Lc ∧
    (∀ ξ ζ, μ * ‖ξ - ζ‖ ^ 2 ≤ c ξ ζ) ∧ (∀ ξ ζ, c ξ ζ ≤ Lc * ‖ξ - ζ‖ ^ 2)

/-- Definitional unfolding of `HasAmbientGaussianBoundsOn`. -/
theorem hasAmbientGaussianBoundsOn_def {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : Set E) (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (M C μ Lc : ℝ) :
    HasAmbientGaussianBoundsOn U f c M C μ Lc = (IsOpen U ∧ Convex ℝ U ∧
      (∀ ζ, ContDiffOn ℝ 2 (fun x ↦ f x ζ) U) ∧ (∀ ζ, ConvexOn ℝ U (fun x ↦ f x ζ)) ∧
      (∀ x, Measurable (fun ζ ↦ f x ζ)) ∧
      (∀ x, Continuous (fun ζ ↦ gradient (fun y ↦ f y ζ) x)) ∧
      (∀ x, Continuous (fun ζ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x)) ∧
      0 ≤ M ∧ 0 ≤ C ∧ (∀ x ∈ U, ∀ ζ, |f x ζ| ≤ M) ∧
      (∀ x ∈ U, ∀ ζ, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C) ∧ (∀ K : Set E, IsCompact K → K ⊆ U →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ ζ, ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x‖ ≤ B) ∧
      (∀ ξ, Measurable (fun ζ ↦ c ξ ζ)) ∧ 0 < μ ∧ 0 < Lc ∧
      (∀ ξ ζ, μ * ‖ξ - ζ‖ ^ 2 ≤ c ξ ζ) ∧ (∀ ξ ζ, c ξ ζ ≤ Lc * ‖ξ - ζ‖ ^ 2)) := by rfl

/-- Unpack `HasAmbientGaussianBounds` into an explicit open convex neighborhood `U` satisfying
`convexHull ℝ X ⊆ U` and `HasAmbientGaussianBoundsOn U f c M C μ Lc`. -/
theorem HasAmbientGaussianBounds.exists_on {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E}
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {M C μ Lc : ℝ} (h : HasAmbientGaussianBounds X f c M C μ Lc) :
    ∃ U : Set E, convexHull ℝ X ⊆ U ∧ HasAmbientGaussianBoundsOn U f c M C μ Lc := by
  rcases h with ⟨U, hU1, hU2, hU3, hU4⟩; exact ⟨U, hU3, hU1, hU2, hU4⟩

/-- For `a < 1 / 2`, `z ↦ exp (a * ‖z‖ ^ 2)` is integrable under `stdGaussian`. -/
theorem integrable_exp_mul_norm_sq_stdGaussian (d : ℕ) {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (a * ‖z‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure d := by simp
  have hint_chi : Integrable (fun x : ℝ ↦ Real.exp (a * x))
      (TauCeti.Probability.chiSquaredMeasure d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
      exact integrable_dirac (by simp)
    · have hmem : a ∈ ProbabilityTheory.integrableExpSet id
          (TauCeti.Probability.chiSquaredMeasure d) := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hd)]
        exact ha
      simpa [ProbabilityTheory.integrableExpSet] using hmem
  change Integrable ((fun x : ℝ ↦ Real.exp (a * x)) ∘
    fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d)))
  rw [← integrable_map_measure (by fun_prop) (by fun_prop), hmap]
  exact hint_chi

/-- For every `m : ℕ` and `a < 1 / 2`, `z ↦ ‖z‖ ^ (2 * m) * exp (a * ‖z‖ ^ 2)` is integrable
under `stdGaussian`. -/
theorem integrable_norm_pow_mul_exp_stdGaussian (d m : ℕ) {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 * m) * Real.exp (a * ‖z‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let r : ℝ := (1 / 2 - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have har : a + r < 1 / 2 := by dsimp [r]; linarith
  refine ((integrable_exp_mul_norm_sq_stdGaussian d har).const_mul
    ((m.factorial : ℝ) / r ^ m)).mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  have h1 : (r * ‖z‖ ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (r * ‖z‖ ^ 2) := by
    rw [mul_comm (m.factorial : ℝ)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
      (Real.pow_div_factorial_le_exp (r * ‖z‖ ^ 2) (by positivity) m)
  have hnorm_le : ‖z‖ ^ (2 * m) ≤ ((m.factorial : ℝ) / r ^ m) * Real.exp (r * ‖z‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr m), mul_comm]
    simpa [mul_pow, pow_mul] using h1
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖z‖ ^ (2 * m) * Real.exp (a * ‖z‖ ^ 2)
      ≤ (((m.factorial : ℝ) / r ^ m) * Real.exp (r * ‖z‖ ^ 2)) * Real.exp (a * ‖z‖ ^ 2) := by
        gcongr
    _ = ((m.factorial : ℝ) / r ^ m) * Real.exp ((a + r) * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- For every `m : ℕ` and `a` with `a * σ ^ 2 < 1 / 2`,
`ζ ↦ ‖ξ - ζ‖ ^ (2 * m) * exp (a * ‖ξ - ζ‖ ^ 2)` is integrable under
`gaussianCenterMeasure ξ σ`. -/
theorem integrable_norm_pow_mul_exp_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (m : ℕ) {a : ℝ} (ha : a * σ ^ 2 < 1 / 2) :
    Integrable (fun ζ ↦ ‖ξ - ζ‖ ^ (2 * m) * Real.exp (a * ‖ξ - ζ‖ ^ 2))
      (gaussianCenterMeasure ξ σ) := by
  rw [gaussianCenterMeasure_eq_map_stdGaussian,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hcomp :
      ((fun ζ ↦ ‖ξ - ζ‖ ^ (2 * m) * Real.exp (a * ‖ξ - ζ‖ ^ 2)) ∘ fun z ↦ ξ + σ • z) =
        fun z ↦ σ ^ (2 * m) * (‖z‖ ^ (2 * m) * Real.exp ((a * σ ^ 2) * ‖z‖ ^ 2)) := by
    ext z; simp only [Function.comp_apply, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show |σ| ^ (2 * m) = σ ^ (2 * m) by rw [pow_mul, sq_abs, ← pow_mul]]; ring_nf
  rw [hcomp]; exact (integrable_norm_pow_mul_exp_stdGaussian d m ha).const_mul _

private lemma ae_eq_of_gaussianCenterMeasure_zero {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ζ ∂gaussianCenterMeasure ξ 0, ζ = ξ := by
  have hzero : gaussianCenterMeasure ξ 0 = Measure.dirac ξ := by
    rw [gaussianCenterMeasure_eq_map_stdGaussian,
      show (fun z : EuclideanSpace ℝ (Fin d) ↦ ξ + (0 : ℝ) • z) = fun _ ↦ ξ by ext; simp,
      Measure.map_const, measure_univ, one_smul]
  rw [hzero, ae_dirac_iff (MeasurableSet.singleton ξ)]

private def tiltDom {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (σ M ε : ℝ)
    (ζ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (M / ε) * Real.exp ((if σ = 0 then (0 : ℝ) else 1 / (4 * σ ^ 2)) * ‖ξ - ζ‖ ^ 2)

private lemma tiltDom_nonneg {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (σ M ε : ℝ)
    (ζ : EuclideanSpace ℝ (Fin d)) : 0 ≤ tiltDom ξ σ M ε ζ :=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private lemma dom_poly_exp_integrable {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (σ M ε : ℝ)
    (m : ℕ) :
    Integrable (fun ζ ↦ ‖ξ - ζ‖ ^ (2 * m) * tiltDom ξ σ M ε ζ)
      (gaussianCenterMeasure ξ σ) := by
  have ha : (if σ = 0 then (0 : ℝ) else 1 / (4 * σ ^ 2)) * σ ^ 2 < 1 / 2 := by
    by_cases hσ : σ = 0 <;> [simp [hσ];
      (simp only [hσ, ↓reduceIte]; have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; field_simp; norm_num)]
  rw [show (fun ζ ↦ ‖ξ - ζ‖ ^ (2 * m) * tiltDom ξ σ M ε ζ) = fun ζ ↦ Real.exp (M / ε) *
    (‖ξ - ζ‖ ^ (2 * m) * Real.exp ((if σ = 0 then (0 : ℝ) else 1 / (4 * σ ^ 2)) *
      ‖ξ - ζ‖ ^ 2)) by ext ζ; simp only [tiltDom]; ring]
  exact (integrable_norm_pow_mul_exp_gaussianCenterMeasure ξ σ m ha).const_mul _

section Hamb

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {U : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
  (hamb : HasAmbientGaussianBoundsOn U f c M C μ Lc)

include hamb

private lemma hamb_open : IsOpen U := hamb.1
private lemma hamb_conv : Convex ℝ U := hamb.2.1
private lemma hamb_cd : ∀ ζ, ContDiffOn ℝ 2 (fun x ↦ f x ζ) U := hamb.2.2.1
private lemma hamb_fconv : ∀ ζ, ConvexOn ℝ U (fun x ↦ f x ζ) := hamb.2.2.2.1
private lemma hamb_fmeas : ∀ x, Measurable (fun ζ ↦ f x ζ) := hamb.2.2.2.2.1
private lemma hamb_gcont : ∀ x, Continuous (fun ζ ↦ gradient (fun y ↦ f y ζ) x) :=
  hamb.2.2.2.2.2.1
private lemma hamb_Hcont :
    ∀ x, Continuous (fun ζ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x) :=
  hamb.2.2.2.2.2.2.1
private lemma hamb_M0 : 0 ≤ M := hamb.2.2.2.2.2.2.2.1
private lemma hamb_fbd : ∀ x ∈ U, ∀ ζ, |f x ζ| ≤ M := hamb.2.2.2.2.2.2.2.2.2.1
private lemma hamb_gbd : ∀ x ∈ U, ∀ ζ, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C :=
  hamb.2.2.2.2.2.2.2.2.2.2.1
private lemma hamb_Hbd : ∀ K : Set E, IsCompact K → K ⊆ U →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ ζ, ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x‖ ≤ B :=
  hamb.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hamb_cmeas : ∀ ξ, Measurable (fun ζ ↦ c ξ ζ) := hamb.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hamb_mu : 0 < μ := hamb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hamb_Lc : 0 < Lc := hamb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hamb_clo : ∀ ξ ζ, μ * ‖ξ - ζ‖ ^ 2 ≤ c ξ ζ :=
  hamb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma hamb_chi : ∀ ξ ζ, c ξ ζ ≤ Lc * ‖ξ - ζ‖ ^ 2 :=
  hamb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma tilt_exp_bound_ae {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ζ ∂gaussianCenterMeasure ξ σ,
      ∀ x ∈ U, ∀ lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2))),
        Real.exp (wdroLogTilt f c ε x lam ξ ζ) ≤ tiltDom ξ σ M ε ζ := by
  have hμ := hamb_mu hamb; have hLc := hamb_Lc hamb
  by_cases hσ : σ = 0
  · subst hσ; filter_upwards [ae_eq_of_gaussianCenterMeasure_zero ξ] with ζ hζ x hx lam _
    have hc0 : c ξ ξ = 0 := le_antisymm ((hamb_chi hamb ξ ξ).trans_eq (by simp))
      (le_trans (by positivity) (hamb_clo hamb ξ ξ))
    simp only [hζ, tiltDom, wdroLogTilt_apply, hc0, mul_zero, sub_zero, ↓reduceIte, sub_self,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, mul_one]
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (abs_le.mp (hamb_fbd hamb x hx ξ)).2 hε.le)
  · refine Filter.Eventually.of_forall fun ζ x hx lam hlam ↦ ?_
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    simp only [tiltDom, hσ, ↓reduceIte, Set.mem_Ioi] at hlam ⊢
    have hlam_c : -lam * c ξ ζ ≤ (ε / (4 * Lc * σ ^ 2)) * (Lc * ‖ξ - ζ‖ ^ 2) :=
      mul_le_mul (by linarith) (hamb_chi hamb ξ ζ)
        (le_trans (by positivity) (hamb_clo hamb ξ ζ)) (by positivity)
    have h1 := div_le_div_of_nonneg_right (abs_le.mp (hamb_fbd hamb x hx ζ)).2 hε.le
    have h2 : (-lam * c ξ ζ) / ε ≤ (1 / (4 * σ ^ 2)) * ‖ξ - ζ‖ ^ 2 :=
      (div_le_div_of_nonneg_right hlam_c hε.le).trans_eq (by field_simp [hLc.ne', hε.ne'])
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [wdroLogTilt_apply, sub_eq_add_neg, add_div, ← neg_mul]; linarith

private lemma measurable_wdroLogTilt (ε : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ζ ↦ wdroLogTilt f c ε x lam ξ ζ) := by
  simpa only [wdroLogTilt_apply, Pi.sub_apply, Pi.div_apply] using
    ((hamb_fmeas hamb x).sub ((hamb_cmeas hamb ξ).const_mul lam)).div_const ε

private lemma integrable_norm_pow_mul_exp_wdroLogTilt {ε σ : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) (m : ℕ) {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    Integrable (fun ζ ↦ ‖ξ - ζ‖ ^ (2 * m) * Real.exp (wdroLogTilt f c ε x lam ξ ζ))
      (gaussianCenterMeasure ξ σ) := by
  refine (dom_poly_exp_integrable ξ σ M ε m).mono'
    (((continuous_const.sub continuous_id').norm.pow (2 * m)).aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable
        (Real.continuous_exp.measurable.comp (measurable_wdroLogTilt hamb ε x lam ξ)))) ?_
  filter_upwards [tilt_exp_bound_ae hamb hε ξ] with ζ hζ
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hζ x hx lam hlam) (by positivity)

/-- Integrability of `ζ ↦ exp (wdroLogTilt f c ε x lam ξ ζ)` under `gaussianCenterMeasure ξ σ`
for `(x, lam) ∈ U ×ˢ Ioi (-δ)`. -/
theorem integrable_exp_wdroLogTilt {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d))
    {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    Integrable (fun ζ ↦ Real.exp (wdroLogTilt f c ε x lam ξ ζ)) (gaussianCenterMeasure ξ σ) := by
  simpa using integrable_norm_pow_mul_exp_wdroLogTilt hamb hε ξ 0 hx hlam

/-- Integrability of `(1 + ‖ξ - ζ‖ ^ 2 + ‖ξ - ζ‖ ^ 4) * exp (wdroLogTilt ...)` under
`gaussianCenterMeasure ξ σ` on `U ×ˢ Ioi (-δ)`. -/
theorem integrable_poly_mul_exp_wdroLogTilt {ε σ : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    Integrable (fun ζ ↦
        (1 + ‖ξ - ζ‖ ^ 2 + ‖ξ - ζ‖ ^ 4) * Real.exp (wdroLogTilt f c ε x lam ξ ζ))
      (gaussianCenterMeasure ξ σ) := by
  refine (((integrable_norm_pow_mul_exp_wdroLogTilt hamb hε ξ 0 hx hlam).add
    (integrable_norm_pow_mul_exp_wdroLogTilt hamb hε ξ 1 hx hlam)).add
    (integrable_norm_pow_mul_exp_wdroLogTilt hamb hε ξ 2 hx hlam)).congr
    (Filter.Eventually.of_forall fun ζ ↦ ?_)
  simp only [Pi.add_apply, mul_zero, pow_zero, one_mul, mul_one]
  rw [show 2 * 2 = 4 from rfl]; ring

/-- Integrability of `‖gradient (f · ζ) x‖ * exp (wdroLogTilt ...)` under
`gaussianCenterMeasure ξ σ`. -/
theorem integrable_norm_gradient_mul_exp_wdroLogTilt {ε σ : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    Integrable (fun ζ ↦
        ‖gradient (fun y ↦ f y ζ) x‖ * Real.exp (wdroLogTilt f c ε x lam ξ ζ))
      (gaussianCenterMeasure ξ σ) := by
  have he := integrable_exp_wdroLogTilt hamb hε ξ hx hlam
  refine (he.const_mul C).mono'
    ((hamb_gcont hamb x).norm.aestronglyMeasurable.mul he.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hamb_gbd hamb x hx ζ) (Real.exp_pos _).le

/-- Integrability of `c ξ ζ * exp (wdroLogTilt ...)` under `gaussianCenterMeasure ξ σ`. -/
theorem integrable_cost_mul_exp_wdroLogTilt {ε σ : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    Integrable (fun ζ ↦ c ξ ζ * Real.exp (wdroLogTilt f c ε x lam ξ ζ))
      (gaussianCenterMeasure ξ σ) := by
  have he := integrable_exp_wdroLogTilt hamb hε ξ hx hlam; have hμ := hamb_mu hamb
  refine ((integrable_norm_pow_mul_exp_wdroLogTilt hamb hε ξ 1 hx hlam).const_mul Lc).mono'
    ((hamb_cmeas hamb ξ).aestronglyMeasurable.mul he.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ ?_)
  have hc0 : 0 ≤ c ξ ζ := le_trans (by positivity) (hamb_clo hamb ξ ζ)
  rw [Real.norm_of_nonneg (mul_nonneg hc0 (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_right (hamb_chi hamb ξ ζ) (Real.exp_pos _).le).trans_eq (by ring)

/-- Strict positivity of the normalizing partition integral `∫ exp (wdroLogTilt ...)`. -/
theorem wdroInnerExp_pos {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d))
    {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    0 < ∫ ζ, Real.exp (wdroLogTilt f c ε x lam ξ ζ) ∂gaussianCenterMeasure ξ σ :=
  integral_exp_pos (integrable_exp_wdroLogTilt hamb hε ξ hx hlam)

/-- `tiltedSamplingMeasure f c ε σ x lam ξ` is a probability measure on `U ×ˢ Ioi (-δ)`. -/
theorem isProbabilityMeasure_tiltedSamplingMeasure {ε σ : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    IsProbabilityMeasure (tiltedSamplingMeasure f c ε σ x lam ξ) := by
  rw [tiltedSamplingMeasure_def]
  exact isProbabilityMeasure_tilted (integrable_exp_wdroLogTilt hamb hε ξ hx hlam)

end Hamb

end GaussianExpMoments

/-! ### 2. Joint convexity of the smoothed WDRO objective (Proposition 1(a)) -/

section JointConvexity

private lemma ici_zero_subset_Ioi_neg {Lc σ ε : ℝ} (hLc : 0 < Lc) (hε : 0 < ε) :
    Set.Ici (0 : ℝ) ⊆ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2))) := by
  intro lam hlam; rw [Set.mem_Ioi]
  by_cases hσ : σ = 0 <;> simp only [hσ, ↓reduceIte]
  · linarith [Set.mem_Ici.mp hlam]
  · have : 0 < ε / (4 * Lc * σ ^ 2) :=
      div_pos hε (mul_pos (mul_pos (by norm_num) hLc) (sq_pos_of_ne_zero hσ))
    linarith [Set.mem_Ici.mp hlam]

private lemma convexOn_fin_sum {N : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {s : Set F} (hs : Convex ℝ s) (g : Fin N → F → ℝ)
    (hg : ∀ k : Fin N, ConvexOn ℝ s (g k)) :
    ConvexOn ℝ s (fun x ↦ ∑ k : Fin N, g k x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ (hg k).2 hx hy ha hb hab

section Hamb

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {U : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
  (hamb : HasAmbientGaussianBoundsOn U f c M C μ Lc)

include hamb

/-- **Proposition 1(a) (inner surrogate convexity on `U ×ˢ Ioi (-δ)`)**:
`(x, λ) ↦ φ_ε(x, λ, ξ)` is jointly convex on `U ×ˢ Set.Ioi (-δ)`. -/
theorem convexOn_wdroInnerSmooth_Ioi {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ (U ×ˢ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2))))
      (fun p : E × ℝ ↦ wdroInnerSmooth f c ε σ p.1 p.2 ξ) := by
  let δ : ℝ := if σ = 0 then 1 else ε / (4 * Lc * σ ^ 2)
  refine ⟨(hamb_conv hamb).prod (convex_Ioi (-δ)), ?_⟩
  rintro ⟨x₁, lam₁⟩ hp₁ ⟨x₂, lam₂⟩ hp₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have : b = 1 := by linarith
    subst this; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have : a = 1 := by linarith
    subst this; simp
  have ha_lt : a < 1 := by linarith
  have hb_lt : b < 1 := by linarith
  have hp_mem := ((hamb_conv hamb).prod (convex_Ioi (-δ))) hp₁ hp₂ ha hb hab
  have hlam_mem : a * lam₁ + b * lam₂ ∈ Set.Ioi (-δ) := by simpa [smul_eq_mul] using hp_mem.2
  let μ₀ := gaussianCenterMeasure ξ σ
  let g₁ := fun ζ ↦ Real.exp (a * wdroLogTilt f c ε x₁ lam₁ ξ ζ)
  let g₂ := fun ζ ↦ Real.exp (b * wdroLogTilt f c ε x₂ lam₂ ξ ζ)
  have hm : ∀ (w : ℝ) x' lam',
      AEStronglyMeasurable (fun ζ ↦ Real.exp (w * wdroLogTilt f c ε x' lam' ξ ζ)) μ₀ :=
    fun w x' lam' ↦ (Real.continuous_exp.measurable.comp
      ((measurable_wdroLogTilt hamb ε x' lam' ξ).const_mul w)).aestronglyMeasurable
  have hpow : ∀ {w : ℝ}, 0 < w → ∀ x' lam',
      (fun ζ ↦ Real.exp (w * wdroLogTilt f c ε x' lam' ξ ζ) ^ w⁻¹) =
        fun ζ ↦ Real.exp (wdroLogTilt f c ε x' lam' ξ ζ) := fun hw _ _ ↦ by
    ext ζ; rw [← Real.exp_mul]; congr 1; field_simp
  have hmem : ∀ {w : ℝ}, 0 < w → ∀ {x'}, x' ∈ U → ∀ {lam'}, lam' ∈ Set.Ioi (-δ) →
      MemLp (fun ζ ↦ Real.exp (w * wdroLogTilt f c ε x' lam' ξ ζ)) (ENNReal.ofReal w⁻¹) μ₀ :=
    fun {w} hw {x'} hx' {lam'} hlam' ↦
      (integrable_norm_rpow_iff (hm w x' lam') (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hw))
        ENNReal.ofReal_ne_top).mp (by
          have heq : (fun ζ ↦ ‖Real.exp (w * wdroLogTilt f c ε x' lam' ξ ζ)‖ ^
              (ENNReal.ofReal w⁻¹).toReal) =
              fun ζ ↦ Real.exp (wdroLogTilt f c ε x' lam' ξ ζ) := by
            ext ζ; rw [ENNReal.toReal_ofReal (inv_pos.mpr hw).le,
              Real.norm_of_nonneg (Real.exp_pos _).le]; exact congrFun (hpow hw x' lam') ζ
          rw [heq]; exact integrable_exp_wdroLogTilt hamb hε ξ hx' hlam')
  have hprod_int : Integrable (fun ζ ↦ g₁ ζ * g₂ ζ) μ₀ := by
    refine ((integrable_exp_wdroLogTilt hamb hε ξ hp₁.1 hp₁.2).add
      (integrable_exp_wdroLogTilt hamb hε ξ hp₂.1 hp₂.2)).mono'
      ((hm _ _ _).mul (hm _ _ _)) (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hyoung := Real.geom_mean_le_arith_mean2_weighted ha hb
      (Real.exp_pos (wdroLogTilt f c ε x₁ lam₁ ξ ζ)).le
      (Real.exp_pos (wdroLogTilt f c ε x₂ lam₂ ξ ζ)).le hab
    rw [← Real.exp_mul, mul_comm _ a, ← Real.exp_mul, mul_comm _ b] at hyoung
    have h1 := mul_le_of_le_one_left (Real.exp_pos (wdroLogTilt f c ε x₁ lam₁ ξ ζ)).le ha_lt.le
    have h2 := mul_le_of_le_one_left (Real.exp_pos (wdroLogTilt f c ε x₂ lam₂ ξ ζ)).le hb_lt.le
    dsimp only [Pi.add_apply]; linarith
  have hpt : ∀ ζ, Real.exp (wdroLogTilt f c ε (a • x₁ + b • x₂) (a * lam₁ + b * lam₂) ξ ζ) ≤
      g₁ ζ * g₂ ζ := fun ζ ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hfx : f (a • x₁ + b • x₂) ζ ≤ a * f x₁ ζ + b * f x₂ ζ := by
      simpa [smul_eq_mul] using (hamb_fconv hamb ζ).2 hp₁.1 hp₂.1 ha hb hab
    have hnum : f (a • x₁ + b • x₂) ζ - (a * lam₁ + b * lam₂) * c ξ ζ ≤
        a * (f x₁ ζ - lam₁ * c ξ ζ) + b * (f x₂ ζ - lam₂ * c ξ ζ) := by linarith
    simp only [wdroLogTilt_apply]
    exact (div_le_div_of_nonneg_right hnum hε.le).trans_eq (by ring)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ ha_pos).mpr ha_lt, by simp [hab]⟩)
    (Filter.Eventually.of_forall fun ζ ↦ (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun ζ ↦ (Real.exp_pos _).le)
    (hmem ha_pos hp₁.1 hp₁.2) (hmem hb_pos hp₂.1 hp₂.2)
  have hholder' : ∫ ζ, g₁ ζ * g₂ ζ ∂μ₀ ≤
      (∫ ζ, Real.exp (wdroLogTilt f c ε x₁ lam₁ ξ ζ) ∂μ₀) ^ a *
        (∫ ζ, Real.exp (wdroLogTilt f c ε x₂ lam₂ ξ ζ) ∂μ₀) ^ b := by
    simpa only [g₁, g₂, hpow ha_pos, hpow hb_pos, one_div, inv_inv] using hholder
  have hZ_le := (integral_mono (integrable_exp_wdroLogTilt hamb hε ξ hp_mem.1 hlam_mem)
    hprod_int hpt).trans hholder'
  have hZ₁ := wdroInnerExp_pos hamb hε ξ hp₁.1 hp₁.2
  have hZ₂ := wdroInnerExp_pos hamb hε ξ hp₂.1 hp₂.2
  have hlog : Real.log
        (∫ ζ, Real.exp (wdroLogTilt f c ε (a • x₁ + b • x₂) (a * lam₁ + b * lam₂) ξ ζ) ∂μ₀) ≤
      a * Real.log (∫ ζ, Real.exp (wdroLogTilt f c ε x₁ lam₁ ξ ζ) ∂μ₀) +
        b * Real.log (∫ ζ, Real.exp (wdroLogTilt f c ε x₂ lam₂ ξ ζ) ∂μ₀) :=
    (Real.log_le_log (wdroInnerExp_pos hamb hε ξ hp_mem.1 hlam_mem) hZ_le).trans_eq (by
      rw [Real.log_mul (Real.rpow_pos_of_pos hZ₁ a).ne' (Real.rpow_pos_of_pos hZ₂ b).ne',
        Real.log_rpow hZ₁, Real.log_rpow hZ₂])
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    wdroInnerSmooth_def]
  linarith [mul_le_mul_of_nonneg_left hlog hε.le]

/-- **Proposition 1(a) (inner surrogate convexity on `U ×ˢ Ici 0`)**:
`(x, λ) ↦ φ_ε(x, λ, ξ)` is jointly convex on `U ×ˢ Set.Ici (0 : ℝ)`. -/
theorem convexOn_wdroInnerSmooth {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ (U ×ˢ Set.Ici (0 : ℝ))
      (fun p : E × ℝ ↦ wdroInnerSmooth f c ε σ p.1 p.2 ξ) :=
  (convexOn_wdroInnerSmooth_Ioi hamb hε ξ).subset
    (Set.prod_mono Subset.rfl (ici_zero_subset_Ioi_neg (hamb_Lc hamb) hε))
    ((hamb_conv hamb).prod (convex_Ici 0))

/-- **Proposition 1(a) (objective convexity on `U ×ˢ Ioi (-δ)`)**. -/
theorem convexOn_smoothedWDROObj_Ioi {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ (U ×ˢ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2))))
      (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2) := by
  let Ω : Set (E × ℝ) := U ×ˢ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))
  have hΩ : Convex ℝ Ω := (hamb_conv hamb).prod (convex_Ioi _)
  have hlin : ConvexOn ℝ Ω (fun p : E × ℝ ↦ p.2 * ϱ) :=
    ⟨hΩ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith⟩
  have havg : ConvexOn ℝ Ω (fun p : E × ℝ ↦
      (N : ℝ)⁻¹ * ∑ k : Fin N, wdroInnerSmooth f c ε σ p.1 p.2 (ξHat k)) := by
    simpa [smul_eq_mul] using (convexOn_fin_sum hΩ
      (fun k p ↦ wdroInnerSmooth f c ε σ p.1 p.2 (ξHat k))
      fun k ↦ convexOn_wdroInnerSmooth_Ioi hamb hε (ξHat k)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [show (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2) = (fun p : E × ℝ ↦ p.2 * ϱ) +
    fun p : E × ℝ ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, wdroInnerSmooth f c ε σ p.1 p.2 (ξHat k) by
    ext p; simp [smoothedWDROObj_def]]
  exact hlin.add havg

/-- **Proposition 1(a) (`prop: F is convex`)**: `(x, λ) ↦ F(x, λ)` is jointly convex on
`U ×ˢ Set.Ici (0 : ℝ)`. -/
theorem convexOn_smoothedWDROObj {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ (U ×ˢ Set.Ici (0 : ℝ))
      (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2) :=
  (convexOn_smoothedWDROObj_Ioi hamb ξHat hε).subset
    (Set.prod_mono Subset.rfl (ici_zero_subset_Ioi_neg (hamb_Lc hamb) hε))
    ((hamb_conv hamb).prod (convex_Ici 0))

/-- **Proposition 1(a)** on `WithLp 2 (E × ℝ)`: `F` is convex on
`WithLp.toLp 2 '' (U ×ˢ Set.Ici 0)`. -/
theorem convexOn_smoothedWDROObj_lp {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ (WithLp.toLp 2 '' (U ×ˢ Set.Ici (0 : ℝ)))
      (fun p : WithLp 2 (E × ℝ) ↦
        smoothedWDROObj f c ξHat ε σ ϱ (WithLp.ofLp p).1 (WithLp.ofLp p).2) := by
  let L : WithLp 2 (E × ℝ) →ₗ[ℝ] E × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toLinearMap
  exact ((convexOn_smoothedWDROObj hamb ξHat hε).comp_linearMap L).subset
    (by rintro p ⟨q, hq, rfl⟩; simpa [L] using hq)
    (((hamb_conv hamb).prod (convex_Ici 0)).linear_image
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toLinearMap)

/-- **Proposition 1(a) (slice convexity in `λ`)**: for each fixed `x ∈ U`, `λ ↦ F(x, λ)` is
convex on `Set.Ici (0 : ℝ)`. -/
theorem convexOn_smoothedWDROObj_lam {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ U) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun lam ↦ smoothedWDROObj f c ξHat ε σ ϱ x lam) := by
  refine ⟨convex_Ici 0, fun l₁ hl₁ l₂ hl₂ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_smoothedWDROObj (σ := σ) (ϱ := ϱ) hamb ξHat hε).2
    (x := (x, l₁)) ⟨hx, hl₁⟩ (y := (x, l₂)) ⟨hx, hl₂⟩ ha hb hab
  have hxab : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
  simpa [hxab, smul_eq_mul] using h

end Hamb

section Hull

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
  (hamb : HasAmbientGaussianBounds X f c M C μ Lc)

include hamb

/-- **Proposition 1(a)** on `convexHull ℝ X ×ˢ Set.Ici (0 : ℝ)` under
`HasAmbientGaussianBounds`. -/
theorem convexOn_smoothedWDROObj_hull (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ (convexHull ℝ X ×ˢ Set.Ici (0 : ℝ))
      (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2) := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  exact (convexOn_smoothedWDROObj hambU ξHat hε).subset (Set.prod_mono hXU Subset.rfl)
    ((convex_convexHull ℝ X).prod (convex_Ici 0))

/-- **Proposition 1(a)** on `WithLp 2 (E × ℝ)` over `convexHull ℝ X ×ˢ Set.Ici 0`. -/
theorem convexOn_smoothedWDROObj_lp_hull (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ (WithLp.toLp 2 '' (convexHull ℝ X ×ˢ Set.Ici (0 : ℝ)))
      (fun p : WithLp 2 (E × ℝ) ↦
        smoothedWDROObj f c ξHat ε σ ϱ (WithLp.ofLp p).1 (WithLp.ofLp p).2) := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  exact (convexOn_smoothedWDROObj_lp hambU ξHat hε).subset
    (Set.image_mono (Set.prod_mono hXU Subset.rfl))
    (((convex_convexHull ℝ X).prod (convex_Ici 0)).linear_image
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toLinearMap)

/-- Slice convexity in `λ` on `Set.Ici (0 : ℝ)` for every `x ∈ convexHull ℝ X`. -/
theorem convexOn_smoothedWDROObj_lam_hull (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ convexHull ℝ X) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun lam ↦ smoothedWDROObj f c ξHat ε σ ϱ x lam) := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  exact convexOn_smoothedWDROObj_lam hambU ξHat hε (hXU hx)

end Hull

end JointConvexity

/-! ### 3. Differentiability, closed-form gradients, and C² regularity (Proposition 1(b)) -/

section Differentiability

private def tiltLinDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (x : E) (ζ : EuclideanSpace ℝ (Fin d)) :
    (E × ℝ) →L[ℝ] ℝ :=
  ε⁻¹ • ((fderiv ℝ (fun y ↦ f y ζ) x).comp (ContinuousLinearMap.fst ℝ E ℝ) -
    c ξ ζ • ContinuousLinearMap.snd ℝ E ℝ)

private def expTiltDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (p : E × ℝ) (ζ : EuclideanSpace ℝ (Fin d)) :
    (E × ℝ) →L[ℝ] ℝ :=
  Real.exp (wdroLogTilt f c ε p.1 p.2 ξ ζ) • tiltLinDeriv f c ε ξ p.1 ζ

private def compFstCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)

private def expTiltHess {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (p : E × ℝ) (ζ : EuclideanSpace ℝ (Fin d)) :
    (E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ) :=
  Real.exp (wdroLogTilt f c ε p.1 p.2 ξ ζ) •
    (ε⁻¹ • ((compFstCLM E).comp
      ((fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) p.1).comp
        (ContinuousLinearMap.fst ℝ E ℝ)))) +
    (expTiltDeriv f c ε ξ p ζ).smulRight (tiltLinDeriv f c ε ξ p.1 ζ)

private lemma norm_compFst_hess_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E →L[ℝ] (E →L[ℝ] ℝ)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ‖H‖ ≤ B) :
    ‖(compFstCLM E).comp (H.comp (ContinuousLinearMap.fst ℝ E ℝ))‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB0 (norm_nonneg v)) fun w ↦ ?_
  simp only [compFstCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst']
  calc ‖(H v.1) w.1‖ ≤ ‖H v.1‖ * ‖w.1‖ := (H v.1).le_opNorm w.1
    _ ≤ (‖H‖ * ‖v.1‖) * ‖w.1‖ := by gcongr; exact H.le_opNorm v.1
    _ ≤ (B * ‖v‖) * ‖w‖ := by gcongr; exacts [norm_fst_le v, norm_fst_le w]

section Hamb

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {U : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
  (hamb : HasAmbientGaussianBoundsOn U f c M C μ Lc)

include hamb

private lemma norm_tiltLinDeriv_le {ε : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d))
    {x : E} (hx : x ∈ U) (ζ : EuclideanSpace ℝ (Fin d)) :
    ‖tiltLinDeriv f c ε ξ x ζ‖ ≤ ε⁻¹ * (C + Lc * ‖ξ - ζ‖ ^ 2) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hamb_gbd hamb x hx ζ)
  have hLc := hamb_Lc hamb; have hμ := hamb_mu hamb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [tiltLinDeriv, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, smul_eq_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have hfn : ‖fderiv ℝ (fun y ↦ f y ζ) x‖ ≤ C := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]; exact hamb_gbd hamb x hx ζ
  have h1 : ‖(fderiv ℝ (fun y ↦ f y ζ) x) v.1‖ ≤ C * ‖v‖ :=
    ((fderiv ℝ (fun y ↦ f y ζ) x).le_opNorm v.1).trans
      (mul_le_mul hfn (norm_fst_le v) (norm_nonneg _) hC0)
  have h2 : ‖c ξ ζ * v.2‖ ≤ (Lc * ‖ξ - ζ‖ ^ 2) * ‖v‖ := by
    rw [norm_mul, Real.norm_of_nonneg (le_trans (by positivity) (hamb_clo hamb ξ ζ))]
    exact mul_le_mul (hamb_chi hamb ξ ζ) (norm_snd_le v) (norm_nonneg _) (by positivity)
  calc ε⁻¹ * ‖(fderiv ℝ (fun y ↦ f y ζ) x) v.1 - c ξ ζ * v.2‖
      ≤ ε⁻¹ * ((C + Lc * ‖ξ - ζ‖ ^ 2) * ‖v‖) := by
        gcongr; exact (norm_sub_le _ _).trans (by linarith)
    _ = ε⁻¹ * (C + Lc * ‖ξ - ζ‖ ^ 2) * ‖v‖ := by ring

private lemma hasFDerivAt_tilt (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {x : E} (hx : x ∈ U) (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : E × ℝ ↦ wdroLogTilt f c ε q.1 q.2 ξ ζ)
      (tiltLinDeriv f c ε ξ x ζ) (x, lam) := by
  have hfd : DifferentiableAt ℝ (fun y ↦ f y ζ) x :=
    ((hamb_cd hamb ζ).differentiableOn (by simp) x hx).differentiableAt
      ((hamb_open hamb).mem_nhds hx)
  have h1 := hfd.hasFDerivAt.comp (x, lam) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : E × ℝ ↦ q.2 * c ξ ζ)
      (c ξ ζ • ContinuousLinearMap.snd ℝ E ℝ) (x, lam) :=
    (((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt (x := (x, lam))).const_smul
      (c ξ ζ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
  exact ((h1.sub h2).const_smul ε⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    simp [wdroLogTilt_apply, div_eq_inv_mul])

private lemma continuous_fderiv_comp_fst (x : E) :
    Continuous (fun ζ ↦ (fderiv ℝ (fun y ↦ f y ζ) x).comp (ContinuousLinearMap.fst ℝ E ℝ)) := by
  have heq : (fun ζ ↦ (fderiv ℝ (fun y ↦ f y ζ) x).comp (ContinuousLinearMap.fst ℝ E ℝ)) =
      fun ζ ↦ (InnerProductSpace.toDual ℝ E (gradient (fun y ↦ f y ζ) x)).comp
        (ContinuousLinearMap.fst ℝ E ℝ) := by
    funext ζ; congr 1; exact toDual_gradient.symm
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ E).continuous.comp (hamb_gcont hamb x)).clm_comp_const
    (ContinuousLinearMap.fst ℝ E ℝ)

private lemma aestronglyMeasurable_tiltLinDeriv (ε σ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (x : E) :
    AEStronglyMeasurable (fun ζ ↦ tiltLinDeriv f c ε ξ x ζ) (gaussianCenterMeasure ξ σ) := by
  unfold tiltLinDeriv
  exact ((continuous_fderiv_comp_fst hamb x).aestronglyMeasurable.sub
    ((hamb_cmeas hamb ξ).aestronglyMeasurable.smul
      (aestronglyMeasurable_const :
        AEStronglyMeasurable (fun _ ↦ ContinuousLinearMap.snd ℝ E ℝ) _))).const_smul ε⁻¹

private lemma aestronglyMeasurable_expTiltDeriv (ε σ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (x : E) (lam : ℝ) :
    AEStronglyMeasurable (fun ζ ↦ expTiltDeriv f c ε ξ (x, lam) ζ)
      (gaussianCenterMeasure ξ σ) := by
  unfold expTiltDeriv
  exact (Real.continuous_exp.measurable.comp
    (measurable_wdroLogTilt hamb ε x lam ξ)).aestronglyMeasurable.smul
    (aestronglyMeasurable_tiltLinDeriv hamb ε σ ξ x)

private lemma integrable_expTiltDeriv {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d))
    {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    Integrable (fun ζ ↦ expTiltDeriv f c ε ξ (x, lam) ζ) (gaussianCenterMeasure ξ σ) := by
  refine (((dom_poly_exp_integrable ξ σ M ε 0).const_mul (ε⁻¹ * C)).add
    ((dom_poly_exp_integrable ξ σ M ε 1).const_mul (ε⁻¹ * Lc))).mono'
    (aestronglyMeasurable_expTiltDeriv hamb ε σ ξ x lam) ?_
  filter_upwards [tilt_exp_bound_ae hamb hε ξ] with ζ hζ
  rw [expTiltDeriv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (wdroLogTilt f c ε x lam ξ ζ) * ‖tiltLinDeriv f c ε ξ x ζ‖
      ≤ tiltDom ξ σ M ε ζ * (ε⁻¹ * (C + Lc * ‖ξ - ζ‖ ^ 2)) :=
        mul_le_mul (hζ x hx lam hlam) (norm_tiltLinDeriv_le hamb hε ξ hx ζ)
          (norm_nonneg _) (tiltDom_nonneg ξ σ M ε ζ)
    _ = _ := by dsimp only [Pi.add_apply]; ring

private lemma hasFDerivAt_wdroInnerExp {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d))
    {x₀ : E} (hx₀ : x₀ ∈ U)
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    HasFDerivAt
      (fun p : E × ℝ ↦
        ∫ ζ, Real.exp (wdroLogTilt f c ε p.1 p.2 ξ ζ) ∂gaussianCenterMeasure ξ σ)
      (∫ ζ, expTiltDeriv f c ε ξ (x₀, lam₀) ζ ∂gaussianCenterMeasure ξ σ) (x₀, lam₀) := by
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ ↦
    ε⁻¹ * C * (‖ξ - ζ‖ ^ (2 * 0) * tiltDom ξ σ M ε ζ) +
      ε⁻¹ * Lc * (‖ξ - ζ‖ ^ (2 * 1) * tiltDom ξ σ M ε ζ)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := U ×ˢ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2))))
    (((hamb_open hamb).prod isOpen_Ioi).mem_nhds ⟨hx₀, hlam₀⟩)
    (Filter.Eventually.of_forall fun p ↦ (Real.continuous_exp.measurable.comp
      (measurable_wdroLogTilt hamb ε p.1 p.2 ξ)).aestronglyMeasurable)
    (integrable_exp_wdroLogTilt hamb hε ξ hx₀ hlam₀)
    (aestronglyMeasurable_expTiltDeriv hamb ε σ ξ x₀ lam₀) ?_
    (((dom_poly_exp_integrable ξ σ M ε 0).const_mul (ε⁻¹ * C)).add
      ((dom_poly_exp_integrable ξ σ M ε 1).const_mul (ε⁻¹ * Lc)))
    (Filter.Eventually.of_forall fun ζ p hp ↦ (hasFDerivAt_tilt hamb ε ξ hp.1 p.2 ζ).exp)
  filter_upwards [tilt_exp_bound_ae hamb hε ξ] with ζ hζ p hp
  rw [expTiltDeriv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (wdroLogTilt f c ε p.1 p.2 ξ ζ) * ‖tiltLinDeriv f c ε ξ p.1 ζ‖
      ≤ tiltDom ξ σ M ε ζ * (ε⁻¹ * (C + Lc * ‖ξ - ζ‖ ^ 2)) :=
        mul_le_mul (hζ p.1 hp.1 p.2 hp.2) (norm_tiltLinDeriv_le hamb hε ξ hp.1 ζ)
          (norm_nonneg _) (tiltDom_nonneg ξ σ M ε ζ)
    _ = bound ζ := by dsimp only [bound]; ring

/-- **Proposition 1(b) (inner surrogate Fréchet derivative)**: on `U ×ˢ Ioi (-δ)`,
`wdroInnerSmooth` has the exact tilted-measure Fréchet derivative. -/
theorem hasFDerivAt_wdroInnerSmooth {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d))
    {x₀ : E} (hx₀ : x₀ ∈ U)
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    HasFDerivAt (fun p : E × ℝ ↦ wdroInnerSmooth f c ε σ p.1 p.2 ξ)
      ((InnerProductSpace.toDual ℝ E
          (∫ ζ, gradient (fun y ↦ f y ζ) x₀
            ∂tiltedSamplingMeasure f c ε σ x₀ lam₀ ξ)).comp
          (ContinuousLinearMap.fst ℝ E ℝ) -
        (∫ ζ, c ξ ζ ∂tiltedSamplingMeasure f c ε σ x₀ lam₀ ξ) •
          ContinuousLinearMap.snd ℝ E ℝ)
      (x₀, lam₀) := by
  let μ₀ := gaussianCenterMeasure ξ σ
  let πm := tiltedSamplingMeasure f c ε σ x₀ lam₀ ξ
  let Zval : ℝ := ∫ ζ, Real.exp (wdroLogTilt f c ε x₀ lam₀ ξ ζ) ∂μ₀
  have hlog : HasFDerivAt (fun p : E × ℝ ↦ wdroInnerSmooth f c ε σ p.1 p.2 ξ)
      ((ε * Zval⁻¹) • ∫ ζ, expTiltDeriv f c ε ξ (x₀, lam₀) ζ ∂μ₀) (x₀, lam₀) := by
    have h1 := ((hasFDerivAt_wdroInnerExp hamb hε ξ hx₀ hlam₀).log
      (wdroInnerExp_pos hamb hε ξ hx₀ hlam₀).ne').const_smul ε
    rw [smul_smul] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [wdroInnerSmooth_def, smul_eq_mul])
  refine hlog.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_).symm
  have he_int := integrable_exp_wdroLogTilt hamb hε ξ hx₀ hlam₀
  have hder_int := integrable_expTiltDeriv hamb hε ξ hx₀ hlam₀
  have hZ0 : Zval ≠ 0 := (wdroInnerExp_pos hamb hε ξ hx₀ hlam₀).ne'
  have hg_tilt : Integrable (fun ζ ↦ gradient (fun y ↦ f y ζ) x₀) πm := by
    dsimp only [πm]; rw [tiltedSamplingMeasure_def, integrable_tilted_iff he_int]
    refine (integrable_norm_gradient_mul_exp_wdroLogTilt hamb hε ξ hx₀ hlam₀).mono'
      (he_int.aestronglyMeasurable.smul (hamb_gcont hamb x₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm])
  have hg_exp_v : Integrable (fun ζ ↦
      Real.exp (wdroLogTilt f c ε x₀ lam₀ ξ ζ) * ⟪gradient (fun y ↦ f y ζ) x₀, p.1⟫) μ₀ := by
    have h1 := (integrable_tilted_iff he_int (fun ζ ↦ gradient (fun y ↦ f y ζ) x₀)).mp
      (by simpa only [πm, tiltedSamplingMeasure_def] using hg_tilt)
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
      real_inner_comm p.1] using (InnerProductSpace.toDual ℝ E p.1).integrable_comp h1
  have hc_exp : Integrable (fun ζ ↦ Real.exp (wdroLogTilt f c ε x₀ lam₀ ξ ζ) * c ξ ζ) μ₀ :=
    (integrable_cost_mul_exp_wdroLogTilt hamb hε ξ hx₀ hlam₀).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.coe_snd', InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply hder_int p]
  have hinner_pull : ⟪∫ ζ, gradient (fun y ↦ f y ζ) x₀ ∂πm, p.1⟫ =
      Zval⁻¹ * ∫ ζ, Real.exp (wdroLogTilt f c ε x₀ lam₀ ξ ζ) *
        ⟪gradient (fun y ↦ f y ζ) x₀, p.1⟫ ∂μ₀ := by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
      ← ContinuousLinearMap.integral_comp_comm _ hg_tilt]
    dsimp only [πm]; rw [tiltedSamplingMeasure_def, MeasureTheory.integral_tilted,
      ← integral_const_mul]
    exact integral_congr_ae <| Filter.Eventually.of_forall fun ζ ↦ by
      simp only [smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm p.1]; ring
  have hcost_pull : ∫ ζ, c ξ ζ ∂πm =
      Zval⁻¹ * ∫ ζ, Real.exp (wdroLogTilt f c ε x₀ lam₀ ξ ζ) * c ξ ζ ∂μ₀ := by
    dsimp only [πm]; rw [tiltedSamplingMeasure_def, MeasureTheory.integral_tilted,
      ← integral_const_mul]
    exact integral_congr_ae <| Filter.Eventually.of_forall fun ζ ↦ by
      simp only [smul_eq_mul]; ring
  rw [show (fun ζ ↦ (expTiltDeriv f c ε ξ (x₀, lam₀) ζ) p) = fun ζ ↦
    ε⁻¹ * (Real.exp (wdroLogTilt f c ε x₀ lam₀ ξ ζ) * ⟪gradient (fun y ↦ f y ζ) x₀, p.1⟫ -
      p.2 * (Real.exp (wdroLogTilt f c ε x₀ lam₀ ξ ζ) * c ξ ζ)) by
    ext ζ; simp only [expTiltDeriv, tiltLinDeriv, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    ring,
    integral_const_mul, integral_sub hg_exp_v (hc_exp.const_mul p.2), integral_const_mul,
    hinner_pull, hcost_pull]
  have hε0 : ε ≠ 0 := hε.ne'; field_simp

/-- **Proposition 1(b) (`prop: F is differentiable`, Fréchet derivative on `U ×ˢ Ioi (-δ)`)**:
at every `(x₀, λ₀) ∈ U ×ˢ Ioi (-δ)`, `smoothedWDROObj` is Fréchet differentiable with derivative
given by `smoothedWDROGradX` and `smoothedWDROGradLam`. -/
theorem hasFDerivAt_smoothedWDROObj {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x₀ : E} (hx₀ : x₀ ∈ U)
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    HasFDerivAt (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2)
      ((InnerProductSpace.toDual ℝ E (smoothedWDROGradX f c ξHat ε σ x₀ lam₀)).comp
          (ContinuousLinearMap.fst ℝ E ℝ) +
        (smoothedWDROGradLam f c ξHat ε σ ϱ x₀ lam₀) • ContinuousLinearMap.snd ℝ E ℝ)
      (x₀, lam₀) := by
  have hlin : HasFDerivAt (fun p : E × ℝ ↦ p.2 * ϱ)
      (ϱ • ContinuousLinearMap.snd ℝ E ℝ) (x₀, lam₀) :=
    HasFDerivAt.congr_of_eventuallyEq
      (((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt (x := (x₀, lam₀))).const_smul ϱ)
      (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
  have hsum : HasFDerivAt (fun p : E × ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)),
      wdroInnerSmooth f c ε σ p.1 p.2 (ξHat k))
      (∑ k ∈ (Finset.univ : Finset (Fin N)),
        ((InnerProductSpace.toDual ℝ E
            (∫ ζ, gradient (fun y ↦ f y ζ) x₀
              ∂tiltedSamplingMeasure f c ε σ x₀ lam₀ (ξHat k))).comp
            (ContinuousLinearMap.fst ℝ E ℝ) -
          (∫ ζ, c (ξHat k) ζ ∂tiltedSamplingMeasure f c ε σ x₀ lam₀ (ξHat k)) •
            ContinuousLinearMap.snd ℝ E ℝ)) (x₀, lam₀) :=
    HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_wdroInnerSmooth hamb hε (ξHat k) hx₀ hlam₀
  have htot :
      HasFDerivAt (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2) _ (x₀, lam₀) :=
    (hlin.add (hsum.const_smul (N : ℝ)⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [smoothedWDROObj_def, smul_eq_mul])
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_).symm
  simp only [smoothedWDROGradX_def, smoothedWDROGradLam_def, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.coe_snd', sum_apply, sub_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, real_inner_smul_left, sum_inner, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- **Proposition 1(b) (`eq: gradient in z`)** on `U ×ˢ Ioi (-δ)`. -/
theorem gradient_smoothedWDROObj_x_Ioi {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x₀ : E} (hx₀ : x₀ ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    gradient (fun x ↦ smoothedWDROObj f c ξHat ε σ ϱ x lam) x₀ =
      smoothedWDROGradX f c ξHat ε σ x₀ lam := by
  have hcomp := (hasFDerivAt_smoothedWDROObj (σ := σ) (ϱ := ϱ) hamb ξHat hε hx₀ hlam).comp x₀
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x₀ lam)
  have hfd : HasFDerivAt (fun x ↦ smoothedWDROObj f c ξHat ε σ ϱ x lam)
      (InnerProductSpace.toDual ℝ E (smoothedWDROGradX f c ξHat ε σ x₀ lam)) x₀ :=
    hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  exact hfd.hasGradientAt.gradient.trans (LinearIsometryEquiv.symm_apply_apply _ _)

/-- **Proposition 1(b) (`eq: gradient in z`)** at `x₀ ∈ U` and `0 ≤ lam`. -/
theorem gradient_smoothedWDROObj_x {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x₀ : E} (hx₀ : x₀ ∈ U) {lam : ℝ} (hlam : 0 ≤ lam) :
    gradient (fun x ↦ smoothedWDROObj f c ξHat ε σ ϱ x lam) x₀ =
      smoothedWDROGradX f c ξHat ε σ x₀ lam :=
  gradient_smoothedWDROObj_x_Ioi hamb ξHat hε hx₀
    (ici_zero_subset_Ioi_neg (hamb_Lc hamb) hε hlam)

/-- **Proposition 1(b) (`eq: gradient in lambda`)** on `U ×ˢ Ioi (-δ)`. -/
theorem deriv_smoothedWDROObj_lam_Ioi {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x₀ : E} (hx₀ : x₀ ∈ U)
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) :
    deriv (fun lam ↦ smoothedWDROObj f c ξHat ε σ ϱ x₀ lam) lam₀ =
      smoothedWDROGradLam f c ξHat ε σ ϱ x₀ lam₀ := by
  have hfd : HasDerivAt (fun lam ↦ smoothedWDROObj f c ξHat ε σ ϱ x₀ lam)
      (smoothedWDROGradLam f c ξHat ε σ ϱ x₀ lam₀) lam₀ := by
    simpa [Function.comp_def] using
      ((hasFDerivAt_smoothedWDROObj (ϱ := ϱ) hamb ξHat hε hx₀ hlam₀).comp lam₀
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x₀ lam₀)).hasDerivAt
  exact hfd.deriv

/-- **Proposition 1(b) (`eq: gradient in lambda`)** at `x₀ ∈ U` and `0 ≤ lam₀`. -/
theorem deriv_smoothedWDROObj_lam {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x₀ : E} (hx₀ : x₀ ∈ U) {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    deriv (fun lam ↦ smoothedWDROObj f c ξHat ε σ ϱ x₀ lam) lam₀ =
      smoothedWDROGradLam f c ξHat ε σ ϱ x₀ lam₀ :=
  deriv_smoothedWDROObj_lam_Ioi hamb ξHat hε hx₀
    (ici_zero_subset_Ioi_neg (hamb_Lc hamb) hε hlam₀)

private lemma hasFDerivAt_expTiltDeriv (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {x : E} (hx : x ∈ U) (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : E × ℝ ↦ expTiltDeriv f c ε ξ q ζ)
      (expTiltHess f c ε ξ (x, lam) ζ) (x, lam) := by
  have hcd1 := (hamb_cd hamb ζ).fderiv_of_isOpen (hamb_open hamb) one_add_one_eq_two.le
  have hfd1 := (hcd1.differentiableOn (by simp) x hx).differentiableAt
    ((hamb_open hamb).mem_nhds hx)
  have hL1 := (compFstCLM E).hasFDerivAt.comp (x, lam)
    (hfd1.hasFDerivAt.comp (x, lam) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt)
  have hL : HasFDerivAt (fun q : E × ℝ ↦ tiltLinDeriv f c ε ξ q.1 ζ)
      (ε⁻¹ • ((compFstCLM E).comp
        ((fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x).comp
          (ContinuousLinearMap.fst ℝ E ℝ)))) (x, lam) := by
    convert (hL1.sub_const (c ξ ζ • ContinuousLinearMap.snd ℝ E ℝ)).const_smul ε⁻¹ using 1
    funext q; simp only [Pi.smul_apply, Function.comp_apply, tiltLinDeriv, compFstCLM,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_fst']
  exact (hasFDerivAt_tilt hamb ε ξ hx lam ζ).exp.smul hL

private lemma aestronglyMeasurable_expTiltHess (ε σ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (x : E) (lam : ℝ) :
    AEStronglyMeasurable (fun ζ ↦ expTiltHess f c ε ξ (x, lam) ζ)
      (gaussianCenterMeasure ξ σ) := by
  unfold expTiltHess
  let μ₀ := gaussianCenterMeasure ξ σ
  have hexp_m : AEStronglyMeasurable (fun ζ ↦ Real.exp (wdroLogTilt f c ε x lam ξ ζ)) μ₀ :=
    (Real.continuous_exp.measurable.comp
      (measurable_wdroLogTilt hamb ε x lam ξ)).aestronglyMeasurable
  have hcomp_cont : Continuous (fun H : E →L[ℝ] (E →L[ℝ] ℝ) ↦
      (compFstCLM E).comp (H.comp (ContinuousLinearMap.fst ℝ E ℝ))) :=
    ((ContinuousLinearMap.compL ℝ (E × ℝ) (E →L[ℝ] ℝ) ((E × ℝ) →L[ℝ] ℝ) (compFstCLM E)).comp
      ((ContinuousLinearMap.compL ℝ (E × ℝ) E (E →L[ℝ] ℝ)).flip
        (ContinuousLinearMap.fst ℝ E ℝ))).continuous
  have h1 := hexp_m.smul
    ((hcomp_cont.comp (hamb_Hcont hamb x)).aestronglyMeasurable.const_smul ε⁻¹)
  have h2 := Continuous.comp_aestronglyMeasurable₂
    (ContinuousLinearMap.smulRightL ℝ (E × ℝ) ((E × ℝ) →L[ℝ] ℝ)).continuous₂
    (aestronglyMeasurable_expTiltDeriv hamb ε σ ξ x lam)
    (aestronglyMeasurable_tiltLinDeriv hamb ε σ ξ x)
  exact h1.add h2

private lemma continuousOn_expTiltHess (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {V : Set E} (hVU : V ⊆ U) (δ : ℝ) (ζ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun q : E × ℝ ↦ expTiltHess f c ε ξ q ζ) (V ×ˢ Set.Ioi (-δ)) := by
  unfold expTiltHess expTiltDeriv tiltLinDeriv
  have hcd2 := hamb_cd hamb ζ
  have hfst : ContinuousOn (Prod.fst : E × ℝ → E) (V ×ˢ Set.Ioi (-δ)) :=
    continuous_fst.continuousOn
  have ht_cont : ContinuousOn (fun q : E × ℝ ↦ Real.exp (wdroLogTilt f c ε q.1 q.2 ξ ζ))
      (V ×ˢ Set.Ioi (-δ)) := by
    simp only [wdroLogTilt_apply]
    exact Real.continuous_exp.comp_continuousOn
      ((((hcd2.continuousOn.mono hVU).comp hfst (fun _ hq ↦ hq.1)).sub
        (continuous_snd.continuousOn.mul continuousOn_const)).div_const ε)
  have hL_cont : ContinuousOn
      (fun q : E × ℝ ↦ ε⁻¹ • ((fderiv ℝ (fun y ↦ f y ζ) q.1).comp
        (ContinuousLinearMap.fst ℝ E ℝ) - c ξ ζ • ContinuousLinearMap.snd ℝ E ℝ))
      (V ×ˢ Set.Ioi (-δ)) :=
    (((compFstCLM E).continuous.comp_continuousOn
      (((hcd2.continuousOn_fderiv_of_isOpen (hamb_open hamb) one_le_two).mono hVU).comp
        hfst (fun _ hq ↦ hq.1))).sub continuousOn_const).const_smul ε⁻¹
  have hH_cont : ContinuousOn
      (fun q : E × ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) q.1)
      (V ×ˢ Set.Ioi (-δ)) :=
    (((hcd2.fderiv_of_isOpen (hamb_open hamb) one_add_one_eq_two.le).continuousOn_fderiv_of_isOpen
      (hamb_open hamb) le_rfl).mono hVU).comp hfst (fun _ hq ↦ hq.1)
  have hH'_cont : ContinuousOn (fun q : E × ℝ ↦ ε⁻¹ • ((compFstCLM E).comp
      ((fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) q.1).comp
        (ContinuousLinearMap.fst ℝ E ℝ)))) (V ×ˢ Set.Ioi (-δ)) :=
    ((ContinuousLinearMap.compL ℝ (E × ℝ) (E →L[ℝ] ℝ) ((E × ℝ) →L[ℝ] ℝ)
        (compFstCLM E)).continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ (E × ℝ) E (E →L[ℝ] ℝ)).flip
        (ContinuousLinearMap.fst ℝ E ℝ)).continuous.comp_continuousOn hH_cont)).const_smul ε⁻¹
  exact (ht_cont.smul hH'_cont).add
    ((ContinuousLinearMap.smulRightL ℝ (E × ℝ) ((E × ℝ) →L[ℝ] ℝ)).continuous₂.comp_continuousOn
      ((ht_cont.smul hL_cont).prodMk hL_cont))

private lemma contDiffOn_wdroInnerSmooth_of_hessianBound {V : Set E} {B : ℝ}
    (hV_open : IsOpen V) (hVU : V ⊆ U) (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ V, ∀ ζ, ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x‖ ≤ B)
    {ε σ : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ 2 (fun p : E × ℝ ↦ wdroInnerSmooth f c ε σ p.1 p.2 ξ)
      (V ×ˢ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) := by
  let δ : ℝ := if σ = 0 then 1 else ε / (4 * Lc * σ ^ 2)
  let Ω : Set (E × ℝ) := V ×ˢ Set.Ioi (-δ)
  have hΩ_open : IsOpen Ω := hV_open.prod isOpen_Ioi
  let μ₀ := gaussianCenterMeasure ξ σ
  let Z : E × ℝ → ℝ := fun p ↦ ∫ ζ, Real.exp (wdroLogTilt f c ε p.1 p.2 ξ ζ) ∂μ₀
  let DZ : E × ℝ → (E × ℝ) →L[ℝ] ℝ := fun p ↦ ∫ ζ, expTiltDeriv f c ε ξ p ζ ∂μ₀
  let D2Z : E × ℝ → (E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ) :=
    fun p ↦ ∫ ζ, expTiltHess f c ε ξ p ζ ∂μ₀
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ ↦
    (ε⁻¹ ^ 2 * (2 * C ^ 2) + ε⁻¹ * B) * (‖ξ - ζ‖ ^ (2 * 0) * tiltDom ξ σ M ε ζ) +
      (ε⁻¹ ^ 2 * (2 * Lc ^ 2)) * (‖ξ - ζ‖ ^ (2 * 2) * tiltDom ξ σ M ε ζ)
  have hbound_int : Integrable bound μ₀ :=
    ((dom_poly_exp_integrable ξ σ M ε 0).const_mul _).add
      ((dom_poly_exp_integrable ξ σ M ε 2).const_mul _)
  have hbound_pt : ∀ᵐ ζ ∂μ₀, ∀ p ∈ Ω, ‖expTiltHess f c ε ξ p ζ‖ ≤ bound ζ := by
    filter_upwards [tilt_exp_bound_ae hamb hε ξ] with ζ hζ p hp
    have hexp_le := hζ p.1 (hVU hp.1) p.2 hp.2
    have hL_le := norm_tiltLinDeriv_le hamb hε ξ (hVU hp.1) ζ
    have hH_le := norm_compFst_hess_le _ hB0 (hB p.1 hp.1 ζ)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hamb_gbd hamb p.1 (hVU hp.1) ζ)
    have hLc := hamb_Lc hamb; have htd := tiltDom_nonneg ξ σ M ε ζ
    have hsq : (C + Lc * ‖ξ - ζ‖ ^ 2) ^ 2 ≤ 2 * C ^ 2 + 2 * Lc ^ 2 * ‖ξ - ζ‖ ^ 4 := by
      nlinarith [sq_nonneg (C - Lc * ‖ξ - ζ‖ ^ 2)]
    have hnorm1 : ‖(expTiltDeriv f c ε ξ p ζ).smulRight (tiltLinDeriv f c ε ξ p.1 ζ)‖ ≤
        tiltDom ξ σ M ε ζ * (ε⁻¹ ^ 2 * (2 * C ^ 2 + 2 * Lc ^ 2 * ‖ξ - ζ‖ ^ 4)) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, expTiltDeriv, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (wdroLogTilt f c ε p.1 p.2 ξ ζ) *
            ‖tiltLinDeriv f c ε ξ p.1 ζ‖ * ‖tiltLinDeriv f c ε ξ p.1 ζ‖
          ≤ tiltDom ξ σ M ε ζ * (ε⁻¹ * (C + Lc * ‖ξ - ζ‖ ^ 2)) *
              (ε⁻¹ * (C + Lc * ‖ξ - ζ‖ ^ 2)) :=
            mul_le_mul (mul_le_mul hexp_le hL_le (norm_nonneg _) htd) hL_le (norm_nonneg _)
              (mul_nonneg htd (by positivity))
        _ = tiltDom ξ σ M ε ζ * (ε⁻¹ ^ 2 * (C + Lc * ‖ξ - ζ‖ ^ 2) ^ 2) := by ring
        _ ≤ tiltDom ξ σ M ε ζ * (ε⁻¹ ^ 2 * (2 * C ^ 2 + 2 * Lc ^ 2 * ‖ξ - ζ‖ ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) htd
    have hnorm2 : ‖Real.exp (wdroLogTilt f c ε p.1 p.2 ξ ζ) • (ε⁻¹ • ((compFstCLM E).comp
        ((fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) p.1).comp
          (ContinuousLinearMap.fst ℝ E ℝ))))‖ ≤ tiltDom ξ σ M ε ζ * (ε⁻¹ * B) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      exact mul_le_mul hexp_le (mul_le_mul_of_nonneg_left hH_le (inv_nonneg.mpr hε.le))
        (by positivity) htd
    refine (norm_add_le _ _).trans ((add_le_add hnorm2 hnorm1).trans_eq ?_)
    dsimp only [bound]; ring
  have hDZ_deriv : ∀ p₀ ∈ Ω, HasFDerivAt DZ (D2Z p₀) p₀ := fun p₀ hp₀ ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Ω) (hΩ_open.mem_nhds hp₀)
      (Filter.Eventually.of_forall fun p ↦ aestronglyMeasurable_expTiltDeriv hamb ε σ ξ p.1 p.2)
      (integrable_expTiltDeriv hamb hε ξ (hVU hp₀.1) hp₀.2)
      (aestronglyMeasurable_expTiltHess hamb ε σ ξ p₀.1 p₀.2) hbound_pt hbound_int
      (Filter.Eventually.of_forall fun ζ p hp ↦
        hasFDerivAt_expTiltDeriv hamb ε ξ (hVU hp.1) p.2 ζ)
  have hD2Z_cont : ContinuousOn D2Z Ω := MeasureTheory.continuousOn_of_dominated
    (fun p _ ↦ aestronglyMeasurable_expTiltHess hamb ε σ ξ p.1 p.2)
    (fun p hp ↦ hbound_pt.mono fun ζ hζ ↦ hζ p hp) hbound_int
    (Filter.Eventually.of_forall fun ζ ↦ continuousOn_expTiltHess hamb ε ξ hVU δ ζ)
  have hDZ_cd : ContDiffOn ℝ 1 DZ Ω := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ_open]
    exact ⟨fun p hp ↦ (hDZ_deriv p hp).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hD2Z_cont.congr fun p hp ↦ (hDZ_deriv p hp).fderiv)⟩
  have hZ_cd : ContDiffOn ℝ 2 Z Ω := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from by simp [one_add_one_eq_two],
      contDiffOn_succ_iff_fderiv_of_isOpen hΩ_open]
    exact ⟨fun p hp ↦ (hasFDerivAt_wdroInnerExp hamb hε ξ (hVU hp.1)
      hp.2).differentiableAt.differentiableWithinAt, by simp,
      hDZ_cd.congr fun p hp ↦ (hasFDerivAt_wdroInnerExp hamb hε ξ (hVU hp.1) hp.2).fderiv⟩
  rw [show (fun p : E × ℝ ↦ wdroInnerSmooth f c ε σ p.1 p.2 ξ) =
    fun p : E × ℝ ↦ ε * Real.log (Z p) by ext p; simp [wdroInnerSmooth_def, Z, μ₀]]
  exact contDiffOn_const.mul
    (Real.contDiffOn_log.comp hZ_cd fun p hp ↦ (wdroInnerExp_pos hamb hε ξ (hVU hp.1) hp.2).ne')

/-- **Proposition 1(b)** (`C²` regularity on general Hilbert spaces under a uniform Hessian bound
on an open subset `V ⊆ U`). -/
theorem contDiffOn_smoothedWDROObj_of_hessianBound {N : ℕ} {V : Set E} {B : ℝ}
    (hV_open : IsOpen V) (hVU : V ⊆ U) (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ V, ∀ ζ, ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x‖ ≤ B)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 2 (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2)
      (V ×ˢ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) := by
  rw [show (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2) = fun p : E × ℝ ↦
    p.2 * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N, wdroInnerSmooth f c ε σ p.1 p.2 (ξHat k) by
    ext p; simp [smoothedWDROObj_def]]
  exact (contDiff_snd.mul contDiff_const).contDiffOn.add
    (contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦
      contDiffOn_wdroInnerSmooth_of_hessianBound hamb hV_open hVU hB0 hB hε (ξHat k)))

/-- **Proposition 1(b)** (`C²` regularity in finite dimensions on `U ×ˢ Ioi (-δ)`). -/
theorem contDiffOn_smoothedWDROObj_of_finiteDimensional {N : ℕ} [FiniteDimensional ℝ E]
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 2 (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2)
      (U ×ˢ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))) := by
  rw [((hamb_open hamb).prod isOpen_Ioi).contDiffOn_iff]
  intro ⟨x₀, lam₀⟩ ⟨hx₀, hlam₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hamb_open hamb) x₀ hx₀
  have hclosed_sub : Metric.closedBall x₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨B, hB0, hB⟩ := hamb_Hbd hamb _ (isCompact_closedBall x₀ (r / 2)) hclosed_sub
  exact (contDiffOn_smoothedWDROObj_of_hessianBound hamb Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hclosed_sub) hB0
    (fun x hx ζ ↦ hB x (Metric.ball_subset_closedBall hx) ζ) ξHat hε (ϱ := ϱ)).contDiffAt
    ((Metric.isOpen_ball.prod isOpen_Ioi).mem_nhds ⟨Metric.mem_ball_self (half_pos hr), hlam₀⟩)

end Hamb

section Hull

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
  (hamb : HasAmbientGaussianBounds X f c M C μ Lc)

include hamb

/-- **Proposition 1(b) (`eq: gradient in z`)** at `x₀ ∈ convexHull ℝ X` and `0 ≤ lam`. -/
theorem gradient_smoothedWDROObj_x_hull (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x₀ : E} (hx₀ : x₀ ∈ convexHull ℝ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    gradient (fun x ↦ smoothedWDROObj f c ξHat ε σ ϱ x lam) x₀ =
      smoothedWDROGradX f c ξHat ε σ x₀ lam := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  exact gradient_smoothedWDROObj_x hambU ξHat hε (hXU hx₀) hlam

/-- **Proposition 1(b) (`eq: gradient in lambda`)** at `x₀ ∈ convexHull ℝ X` and `0 ≤ lam₀`. -/
theorem deriv_smoothedWDROObj_lam_hull (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ ϱ : ℝ} (hε : 0 < ε) {x₀ : E} (hx₀ : x₀ ∈ convexHull ℝ X)
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    deriv (fun lam ↦ smoothedWDROObj f c ξHat ε σ ϱ x₀ lam) lam₀ =
      smoothedWDROGradLam f c ξHat ε σ ϱ x₀ lam₀ := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  exact deriv_smoothedWDROObj_lam hambU ξHat hε (hXU hx₀) hlam₀

/-- **Proposition 1(b)** (`C²` regularity in finite dimensions on
`convexHull ℝ X ×ˢ Set.Ici 0`). -/
theorem contDiffOn_smoothedWDROObj_of_finiteDimensional_hull [FiniteDimensional ℝ E]
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 2 (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2)
      (convexHull ℝ X ×ˢ Set.Ici (0 : ℝ)) := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  exact (contDiffOn_smoothedWDROObj_of_finiteDimensional hambU ξHat hε).mono
    (Set.prod_mono hXU (ici_zero_subset_Ioi_neg (hamb_Lc hambU) hε))

end Hull

end Differentiability

/-! ### 4. Dual multiplier upper bounds (Proposition 3 and Corollary 1) -/

section DualBounds

private lemma ciInf_Ici_eq_Icc_of_tail {g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hcont : ContinuousOn g (Set.Icc 0 b))
    (htail : ∃ a ∈ Set.Icc 0 b, ∀ l, b < l → g a ≤ g l) :
    ⨅ lam : Set.Ici (0 : ℝ), g lam.1 = ⨅ lam : Set.Icc (0 : ℝ) b, g lam.1 := by
  obtain ⟨a, ha, hle⟩ := htail
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  have : Nonempty (Set.Icc (0 : ℝ) b) := ⟨⟨0, le_rfl, hb⟩⟩
  have hbdd_icc : BddBelow (Set.range fun lam : Set.Icc (0 : ℝ) b ↦ g lam.1) := by
    rw [show Set.range (fun lam : Set.Icc (0 : ℝ) b ↦ g lam.1) = g '' Set.Icc 0 b by ext; simp]
    exact (isCompact_Icc.image_of_continuousOn hcont).bddBelow
  have hbdd_ici : BddBelow (Set.range fun lam : Set.Ici (0 : ℝ) ↦ g lam.1) := by
    obtain ⟨m, hm⟩ := hbdd_icc; refine ⟨m, ?_⟩; rintro y ⟨⟨l, hl⟩, rfl⟩
    exact if hlb : l ≤ b then hm ⟨⟨l, hl, hlb⟩, rfl⟩
      else (hm ⟨⟨a, ha⟩, rfl⟩).trans (hle l (lt_of_not_ge hlb))
  exact le_antisymm (le_ciInf fun ⟨l, hl0, _⟩ ↦ ciInf_le hbdd_ici ⟨l, hl0⟩)
    (le_ciInf fun ⟨l, hl0⟩ ↦ if hlb : l ≤ b then ciInf_le hbdd_icc ⟨l, hl0, hlb⟩
      else (ciInf_le hbdd_icc ⟨a, ha⟩).trans (hle l (lt_of_not_ge hlb)))

private lemma lambdaMaxOf_nonneg {M ϱ mc : ℝ} (hM : 0 ≤ M) (hϱ : mc < ϱ) :
    0 ≤ lambdaMaxOf M ϱ mc := by
  rw [lambdaMaxOf_def]; exact div_nonneg (mul_nonneg zero_le_two hM) (sub_pos.mpr hϱ).le

section Hamb

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {U : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
  (hamb : HasAmbientGaussianBoundsOn U f c M C μ Lc)

include hamb

private lemma integrable_cost_gaussian (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (fun ζ ↦ c ξ ζ) (gaussianCenterMeasure ξ σ) := by
  have hμ := hamb_mu hamb; have hLc := hamb_Lc hamb
  refine ((integrable_sq_norm_sub_gaussianCenterMeasure ξ σ).const_mul Lc).mono'
    (hamb_cmeas hamb ξ).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (le_trans (by positivity) (hamb_clo hamb ξ ζ))]
  exact hamb_chi hamb ξ ζ

/-- Explicit quadratic upper bound `m_c ≤ L_c σ² d` on the expected center cost
(`wdro.tex:680`). -/
theorem expectedCenterCost_le_explicit_on {N : ℕ} (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    expectedCenterCost ξHat c σ ≤ Lc * σ ^ 2 * d := by
  rw [expectedCenterCost_def]; have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; refine ciSup_le fun k ↦ ?_
  have hmono := integral_mono (integrable_cost_gaussian hamb (ξHat k) σ)
    ((integrable_sq_norm_sub_gaussianCenterMeasure (ξHat k) σ).const_mul Lc)
    (hamb_chi hamb (ξHat k))
  rw [integral_const_mul, integral_sq_norm_sub_gaussianCenterMeasure] at hmono; linarith

private lemma integral_cost_tilted_le {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    {ε σ : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ U) {lam : ℝ} (hlam : 0 < lam) (k : Fin N) :
    ∫ ζ, c (ξHat k) ζ ∂tiltedSamplingMeasure f c ε σ x lam (ξHat k) ≤
      2 * M / lam + expectedCenterCost ξHat c σ := by
  let P := gaussianCenterMeasure (ξHat k) σ
  let g := wdroLogTilt f c ε x lam (ξHat k)
  let πm := tiltedSamplingMeasure f c ε σ x lam (ξHat k)
  have hlam_ioi := ici_zero_subset_Ioi_neg (σ := σ) (hamb_Lc hamb) hε hlam.le
  have he_int := integrable_exp_wdroLogTilt hamb hε (ξHat k) hx hlam_ioi
  have hf_int_P : Integrable (fun ζ ↦ f x ζ) P := Integrable.of_bound
    (hamb_fmeas hamb x).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ζ ↦ by rw [Real.norm_eq_abs]; exact hamb_fbd hamb x hx ζ)
  have hc_int_P := integrable_cost_gaussian hamb (ξHat k) σ
  have hg_eq : g = fun ζ ↦ ε⁻¹ * f x ζ - (lam / ε) * c (ξHat k) ζ := by
    ext ζ; simp [g, wdroLogTilt_apply]; ring
  have hg_int_P : Integrable g P :=
    hg_eq ▸ (hf_int_P.const_mul ε⁻¹).sub (hc_int_P.const_mul (lam / ε))
  have hf_exp_int : Integrable (fun ζ ↦ f x ζ * Real.exp (g ζ)) P := by
    refine (he_int.const_mul M).mono'
      ((hamb_fmeas hamb x).aestronglyMeasurable.mul he_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hamb_fbd hamb x hx ζ) (Real.exp_pos _).le
  have hg_exp_int : Integrable (fun ζ ↦ g ζ * Real.exp (g ζ)) P := by
    rw [show (fun ζ ↦ g ζ * Real.exp (g ζ)) = fun ζ ↦ ε⁻¹ * (f x ζ * Real.exp (g ζ)) -
      (lam / ε) * (c (ξHat k) ζ * Real.exp (g ζ)) by ext ζ; simp [g, wdroLogTilt_apply]; ring]
    exact (hf_exp_int.const_mul ε⁻¹).sub
      ((integrable_cost_mul_exp_wdroLogTilt hamb hε (ξHat k) hx hlam_ioi).const_mul (lam / ε))
  have hpi := isProbabilityMeasure_tiltedSamplingMeasure hamb hε (ξHat k) hx hlam_ioi
  have hf_int_π : Integrable (fun ζ ↦ f x ζ) πm := by
    dsimp only [πm]; rw [tiltedSamplingMeasure_def, integrable_tilted_iff he_int]
    simpa [P, g, wdroLogTilt_apply, mul_comm] using hf_exp_int
  have hg_int_π : Integrable g πm := by
    dsimp only [πm]; rw [tiltedSamplingMeasure_def, integrable_tilted_iff he_int]
    simpa [P, g, wdroLogTilt_apply, mul_comm] using hg_exp_int
  have hgibbs : ∫ ζ, g ζ ∂P ≤ ∫ ζ, g ζ ∂πm :=
    ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      (convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
        (ae_of_all P fun _ ↦ Set.mem_univ _) hg_int_P he_int))).trans
      (log_integral_exp_le_integral_tilted he_int hg_exp_int)
  have h_abs_bd : ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν],
      Integrable (fun ζ ↦ f x ζ) ν → |∫ ζ, f x ζ ∂ν| ≤ M := fun ν _ hν ↦
    abs_integral_le_integral_abs.trans
      ((integral_mono hν.abs (integrable_const M) (fun ζ ↦ hamb_fbd hamb x hx ζ)).trans_eq
        (by simp))
  have hf_π_le : ∫ ζ, f x ζ ∂πm ≤ M := (le_abs_self _).trans (h_abs_bd πm hf_int_π)
  have hf_P_ge : -M ≤ ∫ ζ, f x ζ ∂P := neg_le.mp ((neg_le_abs _).trans (h_abs_bd P hf_int_P))
  have hc_decomp_π : ∫ ζ, c (ξHat k) ζ ∂πm =
      lam⁻¹ * ∫ ζ, f x ζ ∂πm - (ε / lam) * ∫ ζ, g ζ ∂πm := by
    rw [show (fun ζ ↦ c (ξHat k) ζ) = fun ζ ↦ lam⁻¹ * f x ζ - (ε / lam) * g ζ by
        ext ζ; dsimp [g]; rw [wdroLogTilt_apply]; field_simp; ring,
      integral_sub (hf_int_π.const_mul _) (hg_int_π.const_mul _),
      integral_const_mul, integral_const_mul]
  have hg_decomp_P : ∫ ζ, g ζ ∂P = ε⁻¹ * ∫ ζ, f x ζ ∂P - (lam / ε) * ∫ ζ, c (ξHat k) ζ ∂P := by
    rw [hg_eq, integral_sub (hf_int_P.const_mul _) (hc_int_P.const_mul _),
      integral_const_mul, integral_const_mul]
  have hmc_le : ∫ ζ, c (ξHat k) ζ ∂P ≤ expectedCenterCost ξHat c σ := by
    dsimp only [P]; rw [expectedCenterCost_def]
    exact le_ciSup (f := fun j ↦ ∫ ζ, c (ξHat j) ζ ∂gaussianCenterMeasure (ξHat j) σ)
      (Finite.bddAbove_range _) k
  calc ∫ ζ, c (ξHat k) ζ ∂πm
      = lam⁻¹ * ∫ ζ, f x ζ ∂πm - (ε / lam) * ∫ ζ, g ζ ∂πm := hc_decomp_π
    _ ≤ lam⁻¹ * M - (ε / lam) * ∫ ζ, g ζ ∂P := by gcongr
    _ = lam⁻¹ * (M - ∫ ζ, f x ζ ∂P) + ∫ ζ, c (ξHat k) ζ ∂P := by
        rw [hg_decomp_P]; field_simp; ring
    _ ≤ lam⁻¹ * (M + M) + expectedCenterCost ξHat c σ := by gcongr; linarith
    _ = 2 * M / lam + expectedCenterCost ξHat c σ := by ring

private lemma continuousWithinAt_smoothedWDROObj_lam {N : ℕ}
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε)
    {x : E} (hx : x ∈ U) {s : Set ℝ} {l : ℝ} (hl : 0 ≤ l) :
    ContinuousWithinAt (fun lam ↦ smoothedWDROObj f c ξHat ε σ ϱ x lam) s l :=
  ((hasFDerivAt_smoothedWDROObj (ϱ := ϱ) hamb ξHat hε hx
    (ici_zero_subset_Ioi_neg (hamb_Lc hamb) hε hl)).comp l
    (hasFDerivAt_prodMk_right x l)).continuousAt.continuousWithinAt

/-- **Proposition 3 (derivative nonnegativity)**: for `lam ≥ lambdaMaxOf M ϱ m_c`,
`∂_λ F(x, lam) ≥ 0` for all `x ∈ U`. Handles `M = 0` (`λ_max = 0`) explicitly. -/
theorem deriv_smoothedWDROObj_lam_nonneg_of_ge {N : ℕ} (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε)
    (hϱ : expectedCenterCost ξHat c σ < ϱ) {x : E} (hx : x ∈ U)
    {lam : ℝ} (hlam : lambdaMaxOf M ϱ (expectedCenterCost ξHat c σ) ≤ lam) :
    0 ≤ deriv (fun l ↦ smoothedWDROObj f c ξHat ε σ ϱ x l) lam := by
  let mc := expectedCenterCost ξHat c σ
  have hlam0 : 0 ≤ lam := (lambdaMaxOf_nonneg (hamb_M0 hamb) hϱ).trans hlam
  rw [deriv_smoothedWDROObj_lam hamb ξHat hε hx hlam0, smoothedWDROGradLam_def]
  have hk_bd : ∀ k : Fin N,
      ∫ ζ, c (ξHat k) ζ ∂tiltedSamplingMeasure f c ε σ x lam (ξHat k) ≤ ϱ := fun k ↦ by
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · have hM_zero : M = 0 := by
        have hM0 := hamb_M0 hamb
        have hle0 : 2 * M / (ϱ - mc) ≤ 0 := by simpa [lambdaMaxOf_def] using hlam
        linarith [(div_le_iff₀ (sub_pos.mpr hϱ)).mp hle0 |>.trans_eq (zero_mul _)]
      have htilt_zero : wdroLogTilt f c ε x 0 (ξHat k) = 0 := by
        ext ζ; simp [wdroLogTilt_apply, abs_nonpos_iff.mp (hM_zero ▸ hamb_fbd hamb x hx ζ)]
      rw [tiltedSamplingMeasure_def, htilt_zero, MeasureTheory.tilted_zero]
      have hkc : ∫ ζ, c (ξHat k) ζ ∂gaussianCenterMeasure (ξHat k) σ ≤ mc := by
        dsimp [mc]; rw [expectedCenterCost_def]
        exact le_ciSup (f := fun j ↦ ∫ ζ, c (ξHat j) ζ ∂gaussianCenterMeasure (ξHat j) σ)
          (Finite.bddAbove_range _) k
      exact hkc.trans hϱ.le
    · have hc_le := integral_cost_tilted_le hamb ξHat (σ := σ) hε hx hlam_pos k
      have hdiv : 2 * M / lam ≤ ϱ - mc := by
        rw [div_le_iff₀ hlam_pos]
        nlinarith [(div_le_iff₀ (sub_pos.mpr hϱ)).mp hlam, sub_pos.mpr hϱ]
      linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (N : ℝ)⁻¹ * ∑ k : Fin N,
      ∫ ζ, c (ξHat k) ζ ∂tiltedSamplingMeasure f c ε σ x lam (ξHat k) ≤ ϱ :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_bd k) (by positivity)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp)
  linarith

/-- **Proposition 3 (monotonicity tail)**: for `lam ≥ λ_max`, `F(x, λ_max) ≤ F(x, lam)`. -/
theorem smoothedWDROObj_lamMax_le {N : ℕ} (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε)
    (hϱ : expectedCenterCost ξHat c σ < ϱ) {x : E} (hx : x ∈ U) {lam : ℝ}
    (hlam : lambdaMaxOf M ϱ (expectedCenterCost ξHat c σ) ≤ lam) :
    smoothedWDROObj f c ξHat ε σ ϱ x (lambdaMaxOf M ϱ (expectedCenterCost ξHat c σ)) ≤
      smoothedWDROObj f c ξHat ε σ ϱ x lam := by
  let lamMax := lambdaMaxOf M ϱ (expectedCenterCost ξHat c σ)
  have hlamMax0 : 0 ≤ lamMax := lambdaMaxOf_nonneg (hamb_M0 hamb) hϱ
  have hdiff : DifferentiableOn ℝ (fun l ↦ smoothedWDROObj f c ξHat ε σ ϱ x l)
      (Set.Ici lamMax) := fun l hl ↦
    ((hasFDerivAt_smoothedWDROObj (ϱ := ϱ) hamb ξHat hε hx
      (ici_zero_subset_Ioi_neg (hamb_Lc hamb) hε (hlamMax0.trans hl))).comp l
      (hasFDerivAt_prodMk_right x l)).differentiableAt.differentiableWithinAt
  exact (monotoneOn_of_deriv_nonneg (convex_Ici lamMax) hdiff.continuousOn
    (hdiff.mono interior_subset) fun l hl ↦
      deriv_smoothedWDROObj_lam_nonneg_of_ge hamb hN ξHat hε hϱ hx (interior_subset hl))
    (Set.mem_Ici.mpr le_rfl) hlam hlam

/-- **Proposition 3 (`prop: upper bound on lambda max`)** on `U`: restricting the dual
infimum from `[0, ∞)` to `[0, λ_max]` preserves its value. -/
theorem inf_smoothedWDROObj_Ici_eq_Icc {N : ℕ} (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε)
    (hϱ : expectedCenterCost ξHat c σ < ϱ) {x : E} (hx : x ∈ U) :
    ⨅ lam : Set.Ici (0 : ℝ), smoothedWDROObj f c ξHat ε σ ϱ x lam.1 =
      ⨅ lam : Set.Icc (0 : ℝ) (lambdaMaxOf M ϱ (expectedCenterCost ξHat c σ)),
        smoothedWDROObj f c ξHat ε σ ϱ x lam.1 := by
  let lamMax := lambdaMaxOf M ϱ (expectedCenterCost ξHat c σ)
  have hlamMax0 : 0 ≤ lamMax := lambdaMaxOf_nonneg (hamb_M0 hamb) hϱ
  exact ciInf_Ici_eq_Icc_of_tail hlamMax0
    (fun _ hl ↦ continuousWithinAt_smoothedWDROObj_lam hamb ξHat hε hx hl.1)
    ⟨lamMax, ⟨hlamMax0, le_rfl⟩, fun _ hl ↦ smoothedWDROObj_lamMax_le hamb hN ξHat hε hϱ hx hl.le⟩

/-- **Corollary 1 (`coro: bound on lambda_max`)** on `U`: when `L_c σ² d < ϱ`, restricting
the dual infimum from `[0, ∞)` to `[0, 2M / (ϱ - L_c σ² d)]` preserves its value. -/
theorem inf_smoothedWDROObj_Ici_eq_Icc_explicit_on {N : ℕ} (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε)
    (hϱ : Lc * σ ^ 2 * d < ϱ) {x : E} (hx : x ∈ U) :
    ⨅ lam : Set.Ici (0 : ℝ), smoothedWDROObj f c ξHat ε σ ϱ x lam.1 =
      ⨅ lam : Set.Icc (0 : ℝ) (lambdaMaxExplicit M ϱ Lc σ d),
        smoothedWDROObj f c ξHat ε σ ϱ x lam.1 := by
  have hmc_lt : expectedCenterCost ξHat c σ < ϱ :=
    (expectedCenterCost_le_explicit_on hamb hN ξHat σ).trans_lt hϱ
  let lamMax := lambdaMaxOf M ϱ (expectedCenterCost ξHat c σ)
  have hlamMax0 : 0 ≤ lamMax := lambdaMaxOf_nonneg (hamb_M0 hamb) hmc_lt
  have hle_lam : lamMax ≤ lambdaMaxExplicit M ϱ Lc σ d := by
    have hM0 := hamb_M0 hamb; dsimp only [lamMax]; rw [lambdaMaxOf_def, lambdaMaxExplicit_def]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hϱ)
      (by linarith [expectedCenterCost_le_explicit_on hamb hN ξHat σ])
  exact ciInf_Ici_eq_Icc_of_tail (hlamMax0.trans hle_lam)
    (fun _ hl ↦ continuousWithinAt_smoothedWDROObj_lam hamb ξHat hε hx hl.1)
    ⟨lamMax, ⟨hlamMax0, hle_lam⟩, fun _ hl ↦
      smoothedWDROObj_lamMax_le hamb hN ξHat hε hmc_lt hx (hle_lam.trans hl.le)⟩

end Hamb

section Hull

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
  (hamb : HasAmbientGaussianBounds X f c M C μ Lc)

include hamb

/-- **Corollary 1 helper**: `expectedCenterCost ξHat c σ ≤ L_c σ² d` under
`HasAmbientGaussianBounds`. -/
theorem expectedCenterCost_le_explicit (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    expectedCenterCost ξHat c σ ≤ Lc * σ ^ 2 * d := by
  obtain ⟨_, _, hambU⟩ := hamb.exists_on; exact expectedCenterCost_le_explicit_on hambU hN ξHat σ

/-- **Proposition 3 (`prop: upper bound on lambda max`)** for `x ∈ convexHull ℝ X`. -/
theorem inf_smoothedWDROObj_Ici_eq_Icc_hull (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε)
    (hϱ : expectedCenterCost ξHat c σ < ϱ) {x : E} (hx : x ∈ convexHull ℝ X) :
    ⨅ lam : Set.Ici (0 : ℝ), smoothedWDROObj f c ξHat ε σ ϱ x lam.1 =
      ⨅ lam : Set.Icc (0 : ℝ) (lambdaMaxOf M ϱ (expectedCenterCost ξHat c σ)),
        smoothedWDROObj f c ξHat ε σ ϱ x lam.1 := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  exact inf_smoothedWDROObj_Ici_eq_Icc hambU hN ξHat hε hϱ (hXU hx)

/-- **Corollary 1 (`coro: bound on lambda_max`)** for `x ∈ convexHull ℝ X`. -/
theorem inf_smoothedWDROObj_Ici_eq_Icc_explicit (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ : ℝ} (hε : 0 < ε)
    (hϱ : Lc * σ ^ 2 * d < ϱ) {x : E} (hx : x ∈ convexHull ℝ X) :
    ⨅ lam : Set.Ici (0 : ℝ), smoothedWDROObj f c ξHat ε σ ϱ x lam.1 =
      ⨅ lam : Set.Icc (0 : ℝ) (lambdaMaxExplicit M ϱ Lc σ d),
        smoothedWDROObj f c ξHat ε σ ϱ x lam.1 := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  exact inf_smoothedWDROObj_Ici_eq_Icc_explicit_on hambU hN ξHat hε hϱ (hXU hx)

end Hull

end DualBounds

/-! ### 5. Lipschitz gradient on `conv(X) × [0, λ_max]` (Lemma 1) -/

section LipschitzGradient

private lemma lipschitzOnWith_fderiv_of_contDiffOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {G : H → ℝ} {K Ω : Set H} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 2 G Ω)
    (hKΩ : K ⊆ Ω) (hKc : IsCompact K) (hKconv : Convex ℝ K) (hKne : K.Nonempty) :
    ∃ LF : ℝ, 0 < LF ∧ LipschitzOnWith LF.toNNReal (fderiv ℝ G) K := by
  have hg1 := hG.fderiv_of_isOpen hΩ one_add_one_eq_two.le
  obtain ⟨p₀, _, hmax⟩ := hKc.exists_isMaxOn hKne
    (((hg1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hKΩ).norm)
  let LF : ℝ := max 1 ‖fderiv ℝ (fderiv ℝ G) p₀‖
  have hLF : 0 < LF := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨LF, hLF, hKconv.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun p hp ↦ (hg1.differentiableOn (by simp) p (hKΩ hp)).differentiableAt
      (hΩ.mem_nhds (hKΩ hp))) fun p hp ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hLF.le]
  exact (hmax hp).trans (le_max_right _ _)

/-- **Lemma 1 (`prop: F is L lipschitz`, `Prod` form)**: on `conv(X) × [0, λ_max]`, the Fréchet
derivative of `F` is `L_F`-Lipschitz for some `L_F > 0`. -/
theorem exists_lipschitzGrad_smoothedWDROObj_prod {d N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {X : Set E} {Xi : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompactScenarioDecision X Xi)
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {M C μ Lc : ℝ} (hamb : HasAmbientGaussianBounds X f c M C μ Lc)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ lamMax : ℝ} (hε : 0 < ε)
    (hlamMax : 0 ≤ lamMax) :
    ∃ LF : ℝ, 0 < LF ∧ LipschitzOnWith LF.toNNReal
      (fderiv ℝ fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2)
      (convexHull ℝ X ×ˢ Set.Icc (0 : ℝ) lamMax) := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on; obtain ⟨x₀, hx₀⟩ := hcomp.nonempty_X
  exact lipschitzOnWith_fderiv_of_contDiffOn ((hamb_open hambU).prod isOpen_Ioi)
    (contDiffOn_smoothedWDROObj_of_finiteDimensional hambU ξHat hε)
    (Set.prod_mono hXU fun _ hl ↦ ici_zero_subset_Ioi_neg (hamb_Lc hambU) hε hl.1)
    (hcomp.isCompact_X.convexHull.prod isCompact_Icc)
    ((convex_convexHull ℝ X).prod (convex_Icc 0 lamMax))
    ⟨(x₀, 0), subset_convexHull ℝ X hx₀, le_rfl, hlamMax⟩

/-- **Lemma 1 (`prop: F is L lipschitz`)**: on `WithLp.toLp 2 '' (conv(X) × [0, λ_max])`, both
the Fréchet derivative and the Hilbert gradient of `F` are `L_F`-Lipschitz for some `L_F > 0`. -/
theorem exists_lipschitzGrad_smoothedWDROObj {d N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {X : Set E} {Xi : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompactScenarioDecision X Xi)
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {M C μ Lc : ℝ} (hamb : HasAmbientGaussianBounds X f c M C μ Lc)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ lamMax : ℝ} (hε : 0 < ε)
    (hlamMax : 0 ≤ lamMax) :
    ∃ LF : ℝ, 0 < LF ∧
      LipschitzOnWith LF.toNNReal
        (fderiv ℝ fun p : WithLp 2 (E × ℝ) ↦
          smoothedWDROObj f c ξHat ε σ ϱ (WithLp.ofLp p).1 (WithLp.ofLp p).2)
        (WithLp.toLp 2 '' (convexHull ℝ X ×ˢ Set.Icc (0 : ℝ) lamMax)) ∧
      LipschitzOnWith LF.toNNReal
        (gradient fun p : WithLp 2 (E × ℝ) ↦
          smoothedWDROObj f c ξHat ε σ ϱ (WithLp.ofLp p).1 (WithLp.ofLp p).2)
        (WithLp.toLp 2 '' (convexHull ℝ X ×ˢ Set.Icc (0 : ℝ) lamMax)) := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on; obtain ⟨x₀, hx₀⟩ := hcomp.nonempty_X
  let e : WithLp 2 (E × ℝ) ≃L[ℝ] (E × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let Ωp : Set (E × ℝ) := U ×ˢ Set.Ioi (-(if σ = 0 then (1 : ℝ) else ε / (4 * Lc * σ ^ 2)))
  let Ω : Set (WithLp 2 (E × ℝ)) := e ⁻¹' Ωp
  have hcd_lp : ContDiffOn ℝ 2 (fun p : WithLp 2 (E × ℝ) ↦
      smoothedWDROObj f c ξHat ε σ ϱ (WithLp.ofLp p).1 (WithLp.ofLp p).2) Ω := by
    have hcd := (contDiffOn_smoothedWDROObj_of_finiteDimensional hambU ξHat hε
      (σ := σ) (ϱ := ϱ)).comp (s := Ω) (t := Ωp) e.toContinuousLinearMap.contDiff.contDiffOn
      (fun _ hp ↦ hp)
    have hfn : ((fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2) ∘
        ⇑e.toContinuousLinearMap) = fun p : WithLp 2 (E × ℝ) ↦
          smoothedWDROObj f c ξHat ε σ ϱ (WithLp.ofLp p).1 (WithLp.ofLp p).2 := by ext p; rfl
    rwa [hfn] at hcd
  obtain ⟨LF, hLF, hLip_fd⟩ := lipschitzOnWith_fderiv_of_contDiffOn
    (((hamb_open hambU).prod isOpen_Ioi).preimage e.continuous) hcd_lp
    (by
      rintro p ⟨q, hq, rfl⟩
      exact ⟨hXU hq.1, ici_zero_subset_Ioi_neg (hamb_Lc hambU) hε hq.2.1⟩)
    ((hcomp.isCompact_X.convexHull.prod isCompact_Icc).image e.symm.continuous)
    (((convex_convexHull ℝ X).prod (convex_Icc 0 lamMax)).linear_image e.symm.toLinearMap)
    ⟨WithLp.toLp 2 (x₀, 0), (x₀, 0), ⟨subset_convexHull ℝ X hx₀, le_rfl, hlamMax⟩, rfl⟩
  exact ⟨LF, hLF, hLip_fd, fun p hp q hq ↦ by
    simpa only [gradient,
      (InnerProductSpace.toDual ℝ (WithLp 2 (E × ℝ))).symm.edist_map] using hLip_fd hp hq⟩

end LipschitzGradient

end Papers.arxiv_2607_11460

end
