module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15395.LeadingFactorization
public import Papers.arxiv_2605_15395.MultivariateClasses
public import TauCeti.Probability.Distributions.Wishart.Basic

import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Nonsingular
import TauCeti.Probability.Distributions.Wishart.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# Wishart Trace Distribution, Closed-Form Density, and Support Geometry

This module formalizes the trivariate Wishart trace distribution, its closed-form Lebesgue density,
and the support-geometry comparison with multivariate phase-type distributions in Section 4 of
Oscar Peralta, *Equivalence and Separation for Multivariate Matrix-Exponential and Phase-Type
Distribution Classes* (`arXiv:2605.15395`), under standard Lean axioms:

1. **Wishart trace distribution and Laplace transform**:
   the `2 × 2` central Wishart distribution `wishart2HalfId` ($\mathcal{W}_2(2, \tfrac{1}{2} I_2)$)
   and its pushforward `wishartTraceLaw` under `wishartTraceMap`, nonnegative-orthant support
   (`isSupportedOnNonnegOrthant_wishartTraceLaw`), and the determinant-form joint Laplace transform
   `jointLaplace_wishartTraceLaw` and `jointLaplace_wishartTraceLaw_eq_one_div_eval`.
2. **Closed-form Lebesgue density on $\mathbb{R}_+^3$**:
   the open quadratic-cone support `wishartTraceSupport`, the algebraic square-root density
   `wishartTraceDensity`, and `wishartTraceLaw_eq_withDensity`.
3. **Multivariate Laplace determinacy and support-cone obstruction**:
   multivariate Laplace determinacy on `nonnegOrthant n` (`ext_of_jointLaplace_eq`), the quadratic
   cone closure `closure_wishartTraceSupport_eq` and its Euclidean disk section at `x₀ = 1`
   (`closure_wishartTraceSupport_slice_one`), and finite polyhedral-cone support concentration for
   $\mathrm{MPH}^*_n$ distributions (`IsMPHStar.measure_iUnion_polyhedralCone_eq_one`).

## Main declarations

* `Papers.«arxiv-2605.15395».wishart2HalfId`,
  `Papers.«arxiv-2605.15395».wishartTraceLaw`,
  `Papers.«arxiv-2605.15395».isSupportedOnNonnegOrthant_wishartTraceLaw`,
  `Papers.«arxiv-2605.15395».jointLaplace_wishartTraceLaw`,
  `Papers.«arxiv-2605.15395».jointLaplace_wishartTraceLaw_eq_one_div_eval`.
* `Papers.«arxiv-2605.15395».wishartTraceSupport`,
  `Papers.«arxiv-2605.15395».wishartTraceDensity`,
  `Papers.«arxiv-2605.15395».wishartTraceLaw_eq_withDensity`.
* `Papers.«arxiv-2605.15395».ext_of_jointLaplace_eq`,
  `Papers.«arxiv-2605.15395».wishartTraceCone`,
  `Papers.«arxiv-2605.15395».closure_wishartTraceSupport_eq`,
  `Papers.«arxiv-2605.15395».closure_wishartTraceSupport_slice_one`,
  `Papers.«arxiv-2605.15395».polyhedralCone`,
  `Papers.«arxiv-2605.15395».measurableSet_polyhedralCone`,
  `Papers.«arxiv-2605.15395».IsMPHStar.measure_iUnion_polyhedralCone_eq_one`.

## Source correspondence

* Section 4 (`\label{sec-separation}`), `MVME_MVPH_Final.tex`:
  * Wishart trace construction and Laplace transform (lines 543–588):
    `wishart2HalfId`, `wishartTraceLaw`, `isSupportedOnNonnegOrthant_wishartTraceLaw`,
    `jointLaplace_wishartTraceLaw`, `jointLaplace_wishartTraceLaw_eq_one_div_eval`.
  * Lemma 4.3 (`\label{lem-density}`, lines 591–652):
    `wishartTraceSupport`, `wishartTraceDensity`, `wishartTraceLaw_eq_withDensity`.
  * Remark 4.4 (`\label{rem-support-obstruction}`, lines 654–660):
    `wishartTraceCone`, `closure_wishartTraceSupport_eq`,
    `closure_wishartTraceSupport_slice_one`, `polyhedralCone`,
    `measurableSet_polyhedralCone`, `IsMPHStar.measure_iUnion_polyhedralCone_eq_one`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix Topology MeasureTheory

namespace Papers.arxiv_2605_15395

/-! ### 1. Wishart Trace Distribution and Joint Laplace Transform -/

/-- The `2 × 2` central Wishart distribution $\mathcal{W}_2(2, \tfrac{1}{2} I_2)$ on the space of
`2 × 2` real symmetric matrices. -/
def wishart2HalfId : Measure (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :=
  TauCeti.Probability.wishartGramMeasure 2 ((1 / 2 : ℝ) • 1)

/-- Definitional expansion of `wishart2HalfId`. -/
theorem wishart2HalfId_def :
    wishart2HalfId = TauCeti.Probability.wishartGramMeasure 2 ((1 / 2 : ℝ) • 1) :=
  rfl

/-- `wishart2HalfId` is a probability measure. -/
instance isProbabilityMeasure_wishart2HalfId : IsProbabilityMeasure wishart2HalfId :=
  TauCeti.Probability.isProbabilityMeasure_wishartGramMeasure 2 ((1 / 2 : ℝ) • 1)

private lemma posDef_half_one : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

private lemma posSemidef_half_one : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
  posDef_half_one.posSemidef

/-- The trivariate Wishart trace distribution $X = (\mathrm{Tr}(H_1 Z), \mathrm{Tr}(H_2 Z),
\mathrm{Tr}(H_3 Z))$ for $Z \sim \mathcal{W}_2(2, \tfrac{1}{2} I_2)$. -/
def wishartTraceLaw : Measure (Fin 3 → ℝ) :=
  wishart2HalfId.map wishartTraceMap

/-- Definitional expansion of `wishartTraceLaw`. -/
theorem wishartTraceLaw_def :
    wishartTraceLaw = wishart2HalfId.map wishartTraceMap :=
  rfl

/-- `wishartTraceLaw` is a probability measure. -/
instance isProbabilityMeasure_wishartTraceLaw : IsProbabilityMeasure wishartTraceLaw :=
  ⟨by
    rw [wishartTraceLaw_def, show wishartTraceMap = wishartTraceCoordEquiv from rfl,
      Measure.map_apply wishartTraceCoordEquiv.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `wishartTraceLaw` is a probability measure supported on `nonnegOrthant 3`. -/
theorem isSupportedOnNonnegOrthant_wishartTraceLaw :
    IsSupportedOnNonnegOrthant wishartTraceLaw := by
  refine ⟨isProbabilityMeasure_wishartTraceLaw, ?_⟩
  rw [wishartTraceLaw_def, show wishartTraceMap = wishartTraceCoordEquiv from rfl,
    Measure.map_apply wishartTraceCoordEquiv.continuous.measurable
      (measurableSet_nonnegOrthant 3).compl]
  have hae : ∀ᵐ z ∂wishart2HalfId, wishartTraceCoordEquiv z ∈ nonnegOrthant 3 := by
    filter_upwards [TauCeti.Probability.ae_posSemidef_wishartGramMeasure 2 ((1 / 2 : ℝ) • 1)]
      with z hz
    have hz' := (posSemidef_iff_wishartTraceCoordEquiv z).mp hz
    exact nonneg_of_wishartQuadDisc_nonneg hz'.1 hz'.2
  rw [ae_iff] at hae
  exact hae

/-- Determinant-form joint Laplace transform of `wishartTraceLaw` on `nonnegOrthant 3`:
`jointLaplace wishartTraceLaw s = (1 + wishartPencil s).det⁻¹`. -/
theorem jointLaplace_wishartTraceLaw (s : Fin 3 → ℝ) (hs : s ∈ nonnegOrthant 3) :
    jointLaplace wishartTraceLaw s = (1 + wishartPencil s).det⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hsne
  · simp [wishartPencil_def]
  · have hPD : (wishartPencil s).PosDef := posDef_wishartPencil hs hsne
    let Θ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨wishartPencil s,
        Matrix.isHermitian_iff_isSelfAdjoint.mp
          (Matrix.isHermitian_iff_isSymm.mpr (isSymm_wishartPencil s))⟩
    have hcont : Continuous (fun x : Fin 3 → ℝ ↦ Real.exp (-(s ⬝ᵥ x))) :=
      Real.continuous_exp.comp (continuous_const.dotProduct continuous_id).neg
    rw [jointLaplace_def, wishartTraceLaw_def,
      show wishartTraceMap = wishartTraceCoordEquiv from rfl,
      integral_map wishartTraceCoordEquiv.continuous.measurable.aemeasurable
        hcont.aestronglyMeasurable]
    have hcongr :
        (∫ z, Real.exp (-(s ⬝ᵥ wishartTraceCoordEquiv z)) ∂wishart2HalfId) =
          ∫ z, Real.exp (-((Θ : Matrix (Fin 2) (Fin 2) ℝ) *
            (z : Matrix (Fin 2) (Fin 2) ℝ)).trace) ∂wishart2HalfId := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      change Real.exp (-(s ⬝ᵥ wishartTraceMap z)) = _
      rw [dotProduct_wishartTraceMap s z]
    rw [hcongr, wishart2HalfId_def,
      TauCeti.Probability.integral_exp_neg_trace_mul_wishartGramMeasure 2 posSemidef_half_one
        hPD.posSemidef]
    have hmat :
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (2 : ℝ) • ((Θ : Matrix (Fin 2) (Fin 2) ℝ) *
            ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
          1 + wishartPencil s := by
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 : ℝ) • (wishartPencil s * ((1 / 2 : ℝ) • 1)) = 1 + wishartPencil s
      rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
      norm_num
    rw [hmat]
    norm_num
    exact Real.rpow_neg_one _

/-- Polynomial-quotient form of the joint Laplace transform of `wishartTraceLaw`:
`jointLaplace wishartTraceLaw s = 1 / MvPolynomial.eval s wishartDetPoly` for `s ∈ nonnegOrthant 3`.
-/
theorem jointLaplace_wishartTraceLaw_eq_one_div_eval (s : Fin 3 → ℝ) (hs : s ∈ nonnegOrthant 3) :
    jointLaplace wishartTraceLaw s = 1 / MvPolynomial.eval s wishartDetPoly := by
  rw [jointLaplace_wishartTraceLaw s hs, eval_wishartDetPoly, one_div]

/-! ### 2. Closed-Form Lebesgue Density on $\mathbb{R}_+^3$ (Lemma 4.3) -/

/-- The open quadratic-cone support locus
`𝒮 = {x ∈ nonnegOrthant 3 | 0 < wishartQuadDisc x}` of `wishartTraceLaw`. -/
def wishartTraceSupport : Set (Fin 3 → ℝ) :=
  {x ∈ nonnegOrthant 3 | 0 < wishartQuadDisc x}

/-- Definitional expansion of `wishartTraceSupport`. -/
theorem wishartTraceSupport_def :
    wishartTraceSupport = {x ∈ nonnegOrthant 3 | 0 < wishartQuadDisc x} :=
  rfl

@[simp, grind =]
theorem mem_wishartTraceSupport_iff {x : Fin 3 → ℝ} :
    x ∈ wishartTraceSupport ↔ x ∈ nonnegOrthant 3 ∧ 0 < wishartQuadDisc x :=
  Iff.rfl

/-- `wishartTraceSupport` is an open subset of `Fin 3 → ℝ`. -/
theorem isOpen_wishartTraceSupport : IsOpen wishartTraceSupport := by
  have heq : wishartTraceSupport = {x : Fin 3 → ℝ | 0 < x 0 ∧ 0 < wishartQuadDisc x} := by
    ext x
    simp only [mem_wishartTraceSupport_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hdisc⟩ ↦ ⟨?_, hdisc⟩, fun ⟨hx0, hdisc⟩ ↦
      ⟨nonneg_of_wishartQuadDisc_nonneg hx0.le hdisc.le, hdisc⟩⟩
    rcases eq_or_lt_of_le (hx 0) with hx0 | hx0
    · rw [wishartQuadDisc_eq_sq_sub, ← hx0] at hdisc
      nlinarith [sq_nonneg (x 1 - 2 * 0), sq_nonneg (x 2 - 2 * 0)]
    · exact hx0
  rw [heq]
  have hcont_disc : Continuous wishartQuadDisc := by
    have heq_fn : wishartQuadDisc =
        fun x : Fin 3 → ℝ ↦
          -7 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + 4 * x 0 * x 1 + 4 * x 0 * x 2 :=
      funext wishartQuadDisc_def
    rw [heq_fn]
    fun_prop
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const hcont_disc)

/-- `wishartTraceSupport` is a measurable subset of `Fin 3 → ℝ`. -/
theorem measurableSet_wishartTraceSupport : MeasurableSet wishartTraceSupport :=
  isOpen_wishartTraceSupport.measurableSet

/-- Closed-form Lebesgue density of `wishartTraceLaw` on `nonnegOrthant 3`:
`(2 * π)⁻¹ * (wishartQuadDisc x) ^ (-(1 / 2 : ℝ)) * exp (-x 0)` on `wishartTraceSupport`, and `0`
elsewhere. -/
def wishartTraceDensity (x : Fin 3 → ℝ) : ℝ :=
  by classical exact
    if x ∈ wishartTraceSupport then
      (2 * Real.pi)⁻¹ * (wishartQuadDisc x) ^ (-(1 / 2 : ℝ)) * Real.exp (-x 0)
    else 0

/-- Definitional expansion of `wishartTraceDensity`. -/
theorem wishartTraceDensity_def (x : Fin 3 → ℝ) :
    wishartTraceDensity x =
      by classical exact
        if x ∈ wishartTraceSupport then
          (2 * Real.pi)⁻¹ * (wishartQuadDisc x) ^ (-(1 / 2 : ℝ)) * Real.exp (-x 0)
        else 0 :=
  rfl

/-- Evaluation of `wishartTraceDensity` inside `wishartTraceSupport`. -/
theorem wishartTraceDensity_of_mem {x : Fin 3 → ℝ} (hx : x ∈ wishartTraceSupport) :
    wishartTraceDensity x =
      (2 * Real.pi)⁻¹ * (wishartQuadDisc x) ^ (-(1 / 2 : ℝ)) * Real.exp (-x 0) := by
  classical
  exact ite_eq_left hx

/-- Vanishing of `wishartTraceDensity` outside `wishartTraceSupport`. -/
theorem wishartTraceDensity_of_notMem {x : Fin 3 → ℝ} (hx : x ∉ wishartTraceSupport) :
    wishartTraceDensity x = 0 := by
  classical
  exact ite_eq_right hx

/-- `wishartTraceDensity` is everywhere nonnegative. -/
theorem wishartTraceDensity_nonneg (x : Fin 3 → ℝ) : 0 ≤ wishartTraceDensity x := by
  by_cases hx : x ∈ wishartTraceSupport
  · rw [wishartTraceDensity_of_mem hx]
    have hpi : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
    have hpow : 0 ≤ (wishartQuadDisc x) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.2.le _
    exact mul_nonneg (mul_nonneg hpi hpow) (Real.exp_pos _).le
  · rw [wishartTraceDensity_of_notMem hx]

/-- `wishartTraceDensity` is Borel measurable. -/
theorem measurable_wishartTraceDensity : Measurable wishartTraceDensity := by
  classical
  have hfun : wishartTraceDensity =
      fun x ↦ if x ∈ wishartTraceSupport then
        (2 * Real.pi)⁻¹ * (wishartQuadDisc x) ^ (-(1 / 2 : ℝ)) * Real.exp (-x 0) else 0 := by
    ext x
    by_cases hx : x ∈ wishartTraceSupport
    · rw [wishartTraceDensity_of_mem hx, ite_eq_left hx]
    · rw [wishartTraceDensity_of_notMem hx, ite_eq_right hx]
  rw [hfun]
  refine Measurable.ite measurableSet_wishartTraceSupport ?_ measurable_const
  have hmeas_disc : Measurable wishartQuadDisc := by
    have heq_fn : wishartQuadDisc =
        fun x : Fin 3 → ℝ ↦
          -7 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + 4 * x 0 * x 1 + 4 * x 0 * x 2 :=
      funext wishartQuadDisc_def
    rw [heq_fn]
    fun_prop
  exact (measurable_const.mul (hmeas_disc.pow_const _)).mul
    (Real.measurable_exp.comp (measurable_pi_apply 0).neg)

private lemma wishart_const_two_half_one :
    (2 : ℝ) ^ ((2 : ℝ) * (2 : ℝ) / 2) *
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ^ ((2 : ℝ) / 2) *
      TauCeti.multivariateGamma 2 ((2 : ℝ) / 2) = Real.pi := by
  have hdet : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 / 4 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hgamma : TauCeti.multivariateGamma 2 1 = Real.pi := by
    rw [TauCeti.multivariateGamma_def, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_div, sub_zero, Real.Gamma_one,
      Nat.cast_one]
    norm_num
    rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul_self Real.pi_pos.le]
  rw [hdet, show (2 : ℝ) / 2 = (1 : ℝ) by norm_num, hgamma]
  norm_num

private lemma nonsingularWishartPDFReal_mul_quarter_eq (x : Fin 3 → ℝ) :
    TauCeti.Probability.nonsingularWishartPDFReal 2 ((1 / 2 : ℝ) • 1)
        (wishartTraceCoordEquiv.symm x) * (1 / 4) =
      by classical exact if x ∈ nonnegOrthant 3 then wishartTraceDensity x else 0 := by
  classical
  by_cases hx : x ∈ wishartTraceSupport
  · have hx_orth : x ∈ nonnegOrthant 3 := hx.1
    have hdisc_pos : 0 < wishartQuadDisc x := hx.2
    have hx0_pos : 0 < x 0 := by
      rcases eq_or_lt_of_le (hx_orth 0) with hx0 | hx0
      · rw [wishartQuadDisc_eq_sq_sub, ← hx0] at hdisc_pos
        nlinarith [sq_nonneg (x 1 - 2 * 0), sq_nonneg (x 2 - 2 * 0)]
      · exact hx0
    have hPD : (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
      (posDef_wishartTraceCoordEquiv_symm_iff x).mpr ⟨hx0_pos, hdisc_pos⟩
    rw [TauCeti.Probability.nonsingularWishartPDFReal_of_posDef 2 ((1 / 2 : ℝ) • 1) hPD]
    change (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ).det ^
          ((2 - (2 : ℝ) - 1) / 2) *
        Real.exp (-Matrix.trace (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
          (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ)) / 2) /
        ((2 : ℝ) ^ ((2 : ℝ) * (2 : ℝ) / 2) *
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ^ ((2 : ℝ) / 2) *
          TauCeti.multivariateGamma 2 ((2 : ℝ) / 2)) * (1 / 4) = _
    rw [wishart_const_two_half_one, ite_eq_left hx_orth, wishartTraceDensity_of_mem hx]
    have hS_inv : (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) = (2 : ℝ) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    have htr :
        -Matrix.trace (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
          (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ)) / 2 = -x 0 := by
      rw [hS_inv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        trace_wishartTraceCoordEquiv_symm]
      ring
    have hdet_eq :
        (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ).det =
          wishartQuadDisc x / 4 := by
      linarith [four_mul_det_wishartTraceCoordEquiv_symm x]
    have hdet_rpow :
        (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ).det ^
          ((2 - (2 : ℝ) - 1) / 2) =
          2 * (wishartQuadDisc x) ^ (-(1 / 2 : ℝ)) := by
      rw [hdet_eq, show (2 - (2 : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by norm_num,
        Real.div_rpow hdisc_pos.le (by norm_num)]
      have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4]
      ring
    rw [htr, hdet_rpow]
    field_simp [Real.pi_ne_zero]
    norm_num
  · have hnotPD : ¬ (wishartTraceCoordEquiv.symm x : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
      rw [posDef_wishartTraceCoordEquiv_symm_iff]
      rintro ⟨hx0_pos, hdisc_pos⟩
      exact hx ⟨nonneg_of_wishartQuadDisc_nonneg hx0_pos.le hdisc_pos.le, hdisc_pos⟩
    rw [TauCeti.Probability.nonsingularWishartPDFReal_of_not_posDef 2 ((1 / 2 : ℝ) • 1) hnotPD,
      zero_mul, wishartTraceDensity_of_notMem hx, ite_self]

/-- **Lemma 4.3 (`\label{lem-density}`)**: `wishartTraceLaw` has Lebesgue density
`wishartTraceDensity` on `nonnegOrthant 3`. -/
theorem wishartTraceLaw_eq_withDensity :
    wishartTraceLaw =
      (volume.restrict (nonnegOrthant 3)).withDensity
        (fun x ↦ ENNReal.ofReal (wishartTraceDensity x)) := by
  classical
  ext s hs
  have hw_eq :
      wishart2HalfId =
        (TauCeti.symmetricLebesgue 2).withDensity
          (TauCeti.Probability.nonsingularWishartPDF 2 ((1 / 2 : ℝ) • 1)) := by
    rw [wishart2HalfId_def,
      TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure posDef_half_one le_rfl,
      TauCeti.Probability.nonsingularWishartMeasure_of_posDef posDef_half_one (by norm_num)]
    norm_num
  have he_meas : Measurable wishartTraceCoordEquiv := wishartTraceCoordEquiv.continuous.measurable
  have hpdf_meas :
      Measurable fun x : Fin 3 → ℝ ↦
        TauCeti.Probability.nonsingularWishartPDF 2 ((1 / 2 : ℝ) • 1)
          (wishartTraceCoordEquiv.symm x) :=
    (TauCeti.Probability.measurable_nonsingularWishartPDF 2 _).comp
      wishartTraceCoordEquiv.symm.continuous.measurable
  rw [wishartTraceLaw_def, show wishartTraceMap = wishartTraceCoordEquiv from rfl,
    Measure.map_apply he_meas hs, hw_eq, withDensity_apply _ (he_meas hs),
    withDensity_apply _ hs]
  have hlhs :
      ∫⁻ z in wishartTraceCoordEquiv ⁻¹' s,
        TauCeti.Probability.nonsingularWishartPDF 2 ((1 / 2 : ℝ) • 1) z
        ∂TauCeti.symmetricLebesgue 2 =
      ∫⁻ x in s,
        TauCeti.Probability.nonsingularWishartPDF 2 ((1 / 2 : ℝ) • 1)
          (wishartTraceCoordEquiv.symm x)
        ∂((TauCeti.symmetricLebesgue 2).map wishartTraceCoordEquiv) := by
    rw [setLIntegral_map hs hpdf_meas he_meas]
    congr 1
    ext z
    exact congrArg (TauCeti.Probability.nonsingularWishartPDF 2 ((1 / 2 : ℝ) • 1))
      (wishartTraceCoordEquiv.symm_apply_apply z).symm
  rw [hlhs, map_wishartTraceCoordEquiv_symmetricLebesgue, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hpdf_meas]
  have h_eq :
      (∫⁻ x in s,
        ENNReal.ofReal (1 / 4) *
          TauCeti.Probability.nonsingularWishartPDF 2 ((1 / 2 : ℝ) • 1)
            (wishartTraceCoordEquiv.symm x)) =
      ∫⁻ x in s,
        (nonnegOrthant 3).indicator
          (fun y ↦ ENNReal.ofReal (wishartTraceDensity y)) x := by
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [TauCeti.Probability.nonsingularWishartPDF_def, ← ENNReal.ofReal_mul (by norm_num),
      mul_comm, nonsingularWishartPDFReal_mul_quarter_eq x]
    by_cases hx_orth : x ∈ nonnegOrthant 3
    · simp [hx_orth]
    · simp [hx_orth]
  rw [h_eq, setLIntegral_indicator (measurableSet_nonnegOrthant 3), Set.inter_comm,
    ← Measure.restrict_restrict hs]

/-! ### 3. Multivariate Laplace Determinacy and Support-Cone Geometry (Remark 4.4) -/

/-- **Multivariate Laplace determinacy on `nonnegOrthant n`**: two probability measures supported
on `nonnegOrthant n` with equal `jointLaplace` on `nonnegOrthant n` are equal. -/
theorem ext_of_jointLaplace_eq {n : ℕ} {μ ν : Measure (Fin n → ℝ)}
    (hμ : IsSupportedOnNonnegOrthant μ) (hν : IsSupportedOnNonnegOrthant ν)
    (h : ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n → jointLaplace μ s = jointLaplace ν s) :
    μ = ν := by
  let _ := hμ.isProbabilityMeasure
  let _ := hν.isProbabilityMeasure
  let toER : (Fin n → ℝ) → (Fin n → ℝ≥0∞) := fun x j ↦ (ENNReal.ofReal (x j) : ℝ≥0∞)
  let fromER : (Fin n → ℝ≥0∞) → (Fin n → ℝ) := fun y j ↦ (y j).toReal
  have hmeas_to : Measurable toER :=
    Measurable.of_eval fun j ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply j)
  have hmeas_from : Measurable fromER :=
    Measurable.of_eval fun j ↦ ENNReal.measurable_toReal.comp (measurable_pi_apply j)
  have hback :
      ∀ ρ : Measure (Fin n → ℝ), IsSupportedOnNonnegOrthant ρ →
        (ρ.map toER).map fromER = ρ := by
    intro ρ hρ
    rw [Measure.map_map hmeas_from hmeas_to]
    have hae : (fromER ∘ toER) =ᵐ[ρ] id := by
      filter_upwards [hρ.ae_mem_nonnegOrthant] with x hx
      ext j
      simp [fromER, toER, ENNReal.toReal_ofReal (hx j)]
    rw [Measure.map_congr hae, Measure.map_id]
  have hlint_eq :
      ∀ (ρ : Measure (Fin n → ℝ)) (hρ : IsSupportedOnNonnegOrthant ρ) (k : Fin n → ℕ),
        (∫⁻ y : Fin n → ℝ≥0∞,
          EReal.exp (∑ j : Fin n, (k j : EReal) * -(y j : EReal)) ∂(ρ.map toER)) =
          ENNReal.ofReal (jointLaplace ρ (fun j ↦ (k j : ℝ))) := by
    intro ρ hρ k
    let _ := hρ.isProbabilityMeasure
    let s : Fin n → ℝ := fun j ↦ (k j : ℝ)
    have hs_orth : s ∈ nonnegOrthant n := fun j ↦ Nat.cast_nonneg (k j)
    have hmeas_er :
        Measurable fun y : Fin n → ℝ≥0∞ ↦
          EReal.exp (∑ j : Fin n, (k j : EReal) * -(y j : EReal)) := by
      refine EReal.measurable_exp.comp ?_
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact measurable_const.mul
        (continuous_coe_ennreal_ereal.measurable.comp (measurable_pi_apply j)).neg
    rw [lintegral_map hmeas_er hmeas_to]
    have hae_integrand :
        (fun x : Fin n → ℝ ↦
          EReal.exp (∑ j : Fin n, (k j : EReal) * -(toER x j : EReal))) =ᵐ[ρ]
        (fun x : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (-(s ⬝ᵥ x)))) := by
      filter_upwards [hρ.ae_mem_nonnegOrthant] with x hx
      have hsum_eq :
          (∑ j : Fin n, (k j : EReal) * -(toER x j : EReal)) =
            ((-(s ⬝ᵥ x) : ℝ) : EReal) := by
        have hterm : ∀ j : Fin n,
            (k j : EReal) * -(toER x j : EReal) = ((-((k j : ℝ) * x j) : ℝ) : EReal) := by
          intro j
          have hcoe : ((ENNReal.ofReal (x j) : ℝ≥0∞) : EReal) = (x j : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (hx j)]
          rw [hcoe, ← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_mul, mul_neg]
        have hsum_coe :
            ∀ T : Finset (Fin n),
              ∑ j ∈ T, (k j : EReal) * -(toER x j : EReal) =
                ((-(∑ j ∈ T, (k j : ℝ) * x j) : ℝ) : EReal) := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | insert j S hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, hterm j, ih, ← EReal.coe_add]
            congr 1
            ring
        simpa [s, dotProduct] using hsum_coe Finset.univ
      rw [hsum_eq, EReal.exp_coe]
    rw [lintegral_congr_ae hae_integrand,
      ← ofReal_integral_eq_lintegral_ofReal (hρ.integrable_exp_neg_dotProduct hs_orth)
        (Eventually.of_forall fun x ↦ (Real.exp_pos _).le),
      jointLaplace_def]
  have hmap_eq : μ.map toER = ν.map toER := by
    refine TauCeti.Measure.ext_of_forall_lintegral_exp_sum_eq fun k ↦ ?_
    rw [hlint_eq μ hμ k, hlint_eq ν hν k, h _ (fun j ↦ Nat.cast_nonneg (k j))]
  rw [← hback μ hμ, ← hback ν hν, hmap_eq]

/-- The closed quadratic cone `{x : Fin 3 → ℝ | 0 ≤ x 0 ∧ (x 1 - 2 * x 0) ^ 2 +
(x 2 - 2 * x 0) ^ 2 ≤ x 0 ^ 2}` of Remark 4.4. -/
def wishartTraceCone : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ (x 1 - 2 * x 0) ^ 2 + (x 2 - 2 * x 0) ^ 2 ≤ x 0 ^ 2}

/-- Definitional expansion of `wishartTraceCone`. -/
theorem wishartTraceCone_def :
    wishartTraceCone = {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ (x 1 - 2 * x 0) ^ 2 +
      (x 2 - 2 * x 0) ^ 2 ≤ x 0 ^ 2} :=
  rfl

@[simp, grind =]
theorem mem_wishartTraceCone_iff {x : Fin 3 → ℝ} :
    x ∈ wishartTraceCone ↔ 0 ≤ x 0 ∧ (x 1 - 2 * x 0) ^ 2 + (x 2 - 2 * x 0) ^ 2 ≤ x 0 ^ 2 :=
  Iff.rfl

/-- `wishartTraceCone` is a closed subset of `Fin 3 → ℝ`. -/
theorem isClosed_wishartTraceCone : IsClosed wishartTraceCone := by
  have h1 : IsClosed {x : Fin 3 → ℝ | 0 ≤ x 0} :=
    isClosed_Ici.preimage (continuous_apply 0)
  have h2 : IsClosed {x : Fin 3 → ℝ |
      (x 1 - 2 * x 0) ^ 2 + (x 2 - 2 * x 0) ^ 2 - x 0 ^ 2 ≤ 0} := by
    refine (isClosed_Iic (a := (0 : ℝ))).preimage ?_
    fun_prop
  have heq : wishartTraceCone = {x : Fin 3 → ℝ | 0 ≤ x 0} ∩
      {x : Fin 3 → ℝ | (x 1 - 2 * x 0) ^ 2 + (x 2 - 2 * x 0) ^ 2 - x 0 ^ 2 ≤ 0} := by
    ext x
    simp only [mem_wishartTraceCone_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_nonpos]
  rw [heq]
  exact h1.inter h2

/-- **Remark 4.4 (`\label{rem-support-obstruction}`)**: the topological closure of
`wishartTraceSupport` is the quadratic cone `wishartTraceCone`. -/
theorem closure_wishartTraceSupport_eq : closure wishartTraceSupport = wishartTraceCone := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_wishartTraceCone
    have hdisc := hx.2
    rw [wishartQuadDisc_eq_sq_sub] at hdisc
    exact ⟨hx.1 0, by linarith⟩
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := ε / 3
    have ht : 0 < t := by positivity
    let y : Fin 3 → ℝ := ![x 0 + t, x 1 + 2 * t, x 2 + 2 * t]
    have hy0 : 0 < y 0 := by
      change 0 < x 0 + t
      linarith [hx.1]
    have hydisc : 0 < wishartQuadDisc y := by
      rw [wishartQuadDisc_eq_sq_sub]
      have h1 : y 1 - 2 * y 0 = x 1 - 2 * x 0 := by
        change (x 1 + 2 * t) - 2 * (x 0 + t) = x 1 - 2 * x 0
        ring
      have h2 : y 2 - 2 * y 0 = x 2 - 2 * x 0 := by
        change (x 2 + 2 * t) - 2 * (x 0 + t) = x 2 - 2 * x 0
        ring
      have hy0_eq : y 0 = x 0 + t := rfl
      rw [h1, h2, hy0_eq]
      nlinarith [hx.1, hx.2]
    refine ⟨y, ⟨nonneg_of_wishartQuadDisc_nonneg hy0.le hydisc.le, hydisc⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro j
    fin_cases j <;> simp [y, abs_of_pos hε, t] <;> linarith

/-- **Remark 4.4 (`\label{rem-support-obstruction}`)**: the section of `closure wishartTraceSupport`
at `x 0 = 1` is the Euclidean disk `(x₁ - 2)² + (x₂ - 2)² ≤ 1`. -/
theorem closure_wishartTraceSupport_slice_one :
    {p : ℝ × ℝ | (![1, p.1, p.2] : Fin 3 → ℝ) ∈ closure wishartTraceSupport} =
      {p : ℝ × ℝ | (p.1 - 2) ^ 2 + (p.2 - 2) ^ 2 ≤ 1} := by
  ext p
  simp [closure_wishartTraceSupport_eq]

/-- The finitely generated polyhedral cone `cone(v) = {∑ i, w i • v i | ∀ i, 0 ≤ w i}` in `ℝ^n`
spanned by a finite family of generators `v : ι → Fin n → ℝ`. -/
def polyhedralCone {ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ x = ∑ i, w i • v i}

/-- Definitional expansion of `polyhedralCone`. -/
theorem polyhedralCone_def {ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin n → ℝ) :
    polyhedralCone v = {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ x = ∑ i, w i • v i} :=
  rfl

@[simp, grind =]
theorem mem_polyhedralCone_iff {ι : Type*} [Fintype ι] {n : ℕ} {v : ι → Fin n → ℝ}
    {x : Fin n → ℝ} :
    x ∈ polyhedralCone v ↔ ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ x = ∑ i, w i • v i :=
  Iff.rfl

/-- The origin `0` belongs to every `polyhedralCone v`. -/
theorem zero_mem_polyhedralCone {ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin n → ℝ) :
    (0 : Fin n → ℝ) ∈ polyhedralCone v :=
  ⟨0, fun _ ↦ le_rfl, by simp⟩

/-- Every finitely generated `polyhedralCone v` in `ℝ^n` is Borel measurable (as a countable union
of compact images of hypercubes). -/
theorem measurableSet_polyhedralCone {ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin n → ℝ) :
    MeasurableSet (polyhedralCone v) := by
  let f : (ι → ℝ) → (Fin n → ℝ) := fun w ↦ ∑ i : ι, w i • v i
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  let box : ℕ → Set (ι → ℝ) := fun N ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (N : ℝ)
  have hbox_compact : ∀ N : ℕ, IsCompact (box N) := fun N ↦
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : polyhedralCone v = ⋃ N : ℕ, f '' box N := by
    ext x
    simp only [mem_polyhedralCone_iff, Set.mem_iUnion, Set.mem_image, box, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc, forall_true_left, f]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨∑ i : ι, ⌈w i⌉₊, w, fun i ↦ ⟨hw i, ?_⟩, rfl⟩
      have hle1 : w i ≤ (⌈w i⌉₊ : ℝ) := Nat.le_ceil (w i)
      have hle2 : (⌈w i⌉₊ : ℝ) ≤ ((∑ j : ι, ⌈w j⌉₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.single_le_sum (f := fun j : ι ↦ ⌈w j⌉₊)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      linarith
    · rintro ⟨N, w, hw, rfl⟩
      exact ⟨w, fun i ↦ (hw i).1, rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦ ((hbox_compact N).image hf_cont).isClosed.measurableSet

private def pathEval {m : ℕ} (k : ℕ) (f : Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : ℝ :=
  ∑ path : Fin (k + 1) → Fin m,
    f (path 0) * (∏ r : Fin k, R (path r.castSucc) (path r.succ)) * w (path (Fin.last k))

private lemma pathEval_eq_dotProduct_pow_mulVec {m : ℕ} (k : ℕ) (f : Fin m → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    pathEval k f R w = f ⬝ᵥ ((R ^ k) *ᵥ w) := by
  induction k generalizing f with
  | zero =>
    dsimp only [pathEval]
    rw [pow_zero, Matrix.one_mulVec, dotProduct,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin m)).symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  | succ k ih =>
    let ePath : Fin m × (Fin (k + 1) → Fin m) ≃ (Fin (k + 2) → Fin m) :=
      { toFun := fun p j ↦ Fin.cases (motive := fun _ ↦ Fin m) p.1 p.2 j
        invFun := fun path ↦ (path 0, fun r ↦ path r.succ)
        left_inv := fun ⟨i₀, tail⟩ ↦ Prod.ext rfl (by funext r; rfl)
        right_inv := fun path ↦ by
          funext j
          induction j using Fin.cases with
          | zero => rfl
          | succ r => rfl }
    rw [pathEval, ← Equiv.sum_comp ePath, Fintype.sum_prod_type]
    have hstep :
        (∑ i₀ : Fin m, ∑ tail : Fin (k + 1) → Fin m,
          f (ePath (i₀, tail) 0) *
            (∏ r : Fin (k + 1),
              R (ePath (i₀, tail) r.castSucc) (ePath (i₀, tail) r.succ)) *
            w (ePath (i₀, tail) (Fin.last (k + 1)))) =
        ∑ i₀ : Fin m, f i₀ * pathEval k (fun j ↦ R i₀ j) R w := by
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [pathEval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ ↦ ?_
      rw [Fin.prod_univ_succ]
      have h0 : ePath (i₀, tail) 0 = i₀ := rfl
      have h1 : ePath (i₀, tail) (0 : Fin (k + 1)).succ = tail 0 := rfl
      have hlast : ePath (i₀, tail) (Fin.last (k + 1)) = tail (Fin.last k) := by
        dsimp only [ePath, Equiv.coe_fn_mk]
        rw [← Fin.succ_last k, Fin.cases_succ]
      have hprod :
          (∏ r : Fin k, R (ePath (i₀, tail) r.succ.castSucc)
            (ePath (i₀, tail) r.succ.succ)) =
          ∏ r : Fin k, R (tail r.castSucc) (tail r.succ) := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        dsimp only [ePath, Equiv.coe_fn_mk]
        rw [Fin.castSucc_succ, Fin.cases_succ, Fin.cases_succ]
      rw [Fin.castSucc_zero, h0, h1, hlast, hprod]
      ring
    rw [hstep, pow_succ', ← Matrix.mulVec_mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [ih (fun j ↦ R i₀ j)]
    simp [dotProduct, Matrix.mulVec]

private lemma inv_one_sub_jump_mulVec {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    {q : Fin m → ℝ} (hq : ∀ i, 0 < q i) (hq_diag : ∀ i, T i i = -q i)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hunit_T : IsUnit (-T + Matrix.diagonal d))
    (hunit_R : IsUnit ((1 : Matrix (Fin m) (Fin m) ℝ) -
      Matrix.diagonal (fun i ↦ q i / (q i + d i)) *
        (1 + Matrix.diagonal (fun i ↦ (q i)⁻¹) * T)))
    (t : Fin m → ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) -
      Matrix.diagonal (fun i ↦ q i / (q i + d i)) *
        (1 + Matrix.diagonal (fun i ↦ (q i)⁻¹) * T))⁻¹ *ᵥ
      (Matrix.diagonal (fun i ↦ q i / (q i + d i)) *ᵥ (fun i ↦ (q i)⁻¹ * t i)) =
      (-T + Matrix.diagonal d)⁻¹ *ᵥ t := by
  let R : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal (fun i ↦ q i / (q i + d i)) *
      (1 + Matrix.diagonal (fun i ↦ (q i)⁻¹) * T)
  have hqd_pos : ∀ i, 0 < q i + d i := fun i ↦ by linarith [hq i, hd i]
  have hmat :
      ((1 : Matrix (Fin m) (Fin m) ℝ) - R) =
        Matrix.diagonal (fun i ↦ (q i + d i)⁻¹) * (-T + Matrix.diagonal d) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [R, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_mul,
        Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, hq_diag]
      field_simp [(hq i).ne', (hqd_pos i).ne']
      ring
    · simp only [R, Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, Matrix.diagonal_mul,
        Matrix.add_apply, Matrix.neg_apply]
      have hd0 : Matrix.diagonal d i j = 0 := Matrix.diagonal_apply_ne d hij
      rw [hd0, add_zero]
      field_simp [(hq i).ne', (hqd_pos i).ne']
      ring
  have hvec :
      Matrix.diagonal (fun i ↦ (q i + d i)⁻¹) *ᵥ t =
        Matrix.diagonal (fun i ↦ q i / (q i + d i)) *ᵥ (fun i ↦ (q i)⁻¹ * t i) := by
    ext i
    simp only [Matrix.mulVec_diagonal]
    field_simp [(hq i).ne', (hqd_pos i).ne']
  have hdet_T : IsUnit (-T + Matrix.diagonal d).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit_T
  have hdet_R : IsUnit ((1 : Matrix (Fin m) (Fin m) ℝ) - R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit_R
  have hcancel :
      ((1 : Matrix (Fin m) (Fin m) ℝ) - R) * (-T + Matrix.diagonal d)⁻¹ =
        Matrix.diagonal (fun i ↦ (q i + d i)⁻¹) := by
    rw [hmat, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_T, Matrix.mul_one]
  calc ((1 : Matrix (Fin m) (Fin m) ℝ) - R)⁻¹ *ᵥ
        (Matrix.diagonal (fun i ↦ q i / (q i + d i)) *ᵥ (fun i ↦ (q i)⁻¹ * t i))
      = ((1 : Matrix (Fin m) (Fin m) ℝ) - R)⁻¹ *ᵥ
          (Matrix.diagonal (fun i ↦ (q i + d i)⁻¹) *ᵥ t) := by rw [← hvec]
    _ = ((1 : Matrix (Fin m) (Fin m) ℝ) - R)⁻¹ *ᵥ
          ((((1 : Matrix (Fin m) (Fin m) ℝ) - R) * (-T + Matrix.diagonal d)⁻¹) *ᵥ t) := by
        rw [hcancel]
    _ = (((1 : Matrix (Fin m) (Fin m) ℝ) - R)⁻¹ *
          (((1 : Matrix (Fin m) (Fin m) ℝ) - R) * (-T + Matrix.diagonal d)⁻¹)) *ᵥ t := by
        rw [Matrix.mulVec_mulVec]
    _ = (-T + Matrix.diagonal d)⁻¹ *ᵥ t := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_R, Matrix.one_mul]

private lemma perronRoot_jumpMatrix_lt_one {m : ℕ} (hm : 1 ≤ m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : IsTransientSubgenerator T) :
    let q : Fin m → ℝ := fun i ↦ -T i i
    let P : Matrix (Fin m) (Fin m) ℝ := 1 + Matrix.diagonal (fun i ↦ (q i)⁻¹) * T
    (∀ i j, 0 ≤ P i j) ∧ Matrix.perronRoot P < 1 := by
  intro q P
  have hq_pos : ∀ i, 0 < q i := fun i ↦ neg_pos.mpr (hT.2.1 i)
  have hP_nn : ∀ i j, 0 ≤ P i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [P, q, Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_mul]
      rw [inv_neg, neg_mul, inv_mul_cancel₀ (hT.2.1 i).ne, add_neg_cancel]
    · simp only [P, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.diagonal_mul]
      exact mul_nonneg (inv_nonneg.mpr (hq_pos i).le) (hT.1.offDiag hij)
  refine ⟨hP_nn, ?_⟩
  have h_one_sub_P :
      (1 : Matrix (Fin m) (Fin m) ℝ) - P = Matrix.diagonal (fun i ↦ (q i)⁻¹) * (-T) := by
    dsimp only [P]
    rw [Matrix.mul_neg]
    abel
  have h_one_sub_P_M : ((1 : Matrix (Fin m) (Fin m) ℝ) - P).IsNonsingularMMatrix := by
    rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.isZMatrix_iff]
      intro i j hij
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, neg_nonpos]
      exact hP_nn i j
    · rw [h_one_sub_P]
      have hD_unit : IsUnit (Matrix.diagonal (fun i : Fin m ↦ (q i)⁻¹)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hq_pos i).ne'
      exact hD_unit.mul hT.isUnit_neg
    · have hinv : ((1 : Matrix (Fin m) (Fin m) ℝ) - P)⁻¹ = (-T)⁻¹ * Matrix.diagonal q := by
        refine Matrix.inv_eq_right_inv ?_
        rw [h_one_sub_P, Matrix.mul_assoc, ← Matrix.mul_assoc (-T) (-T)⁻¹ (Matrix.diagonal q),
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit_neg),
          Matrix.one_mul]
        ext i j; by_cases hij : i = j
        · subst hij; simp [inv_mul_cancel₀ (hq_pos i).ne']
        · simp [hij]
      rw [hinv]
      intro i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact mul_nonneg (hT.isNonsingularMMatrix_neg.inv_isEntrywiseNonneg.apply i j) (hq_pos j).le
  have hnonempty : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨r, _hr_nn, hr_spec, v, hv_nn, hv_ne, hPv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg hP_nn
  obtain ⟨a, N, _ha_nn, hN_nn, hN_perron, hEq⟩ :=
    Matrix.isNonsingularMMatrix_iff.mp h_one_sub_P_M
  have hNv : N *ᵥ v = (a - 1 + r) • v := by
    have h1 : ((1 : Matrix (Fin m) (Fin m) ℝ) - P) *ᵥ v = (a • 1 - N) *ᵥ v := by rw [hEq]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPv, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    ext i
    have hi := congrFun h1 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hle : ENNReal.ofReal (a - 1 + r) ≤ spectralRadius ℂ (N.map Complex.ofReal) :=
    Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hN_nn hv_nn hv_ne hNv.symm.le
  rw [Matrix.perronRoot_def, hr_spec, ENNReal.toReal_ofReal _hr_nn]
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot N] at hle
  have hle' : a - 1 + r ≤ Matrix.perronRoot N := by
    by_cases har : 0 ≤ a - 1 + r
    · exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg N)).mp hle
    · exact (le_of_not_ge har).trans (Matrix.perronRoot_nonneg N)
  linarith

private lemma summable_and_tsum_jumpResolvent {m : ℕ} (hm : 1 ≤ m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : IsTransientSubgenerator T)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    let q : Fin m → ℝ := fun i ↦ -T i i
    let P : Matrix (Fin m) (Fin m) ℝ := 1 + Matrix.diagonal (fun i ↦ (q i)⁻¹) * T
    let R : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ q i / (q i + d i)) * P
    Summable (fun k : ℕ ↦ R ^ k) ∧
      (∑' k : ℕ, R ^ k) *ᵥ
        (Matrix.diagonal (fun i ↦ q i / (q i + d i)) *ᵥ (fun i ↦ (q i)⁻¹ * (-(T *ᵥ 1)) i)) =
        (-T + Matrix.diagonal d)⁻¹ *ᵥ (-(T *ᵥ 1)) := by
  intro q P R
  obtain ⟨hP_nn, hP_perron⟩ := perronRoot_jumpMatrix_lt_one hm hT
  have hq_pos : ∀ i, 0 < q i := fun i ↦ neg_pos.mpr (hT.2.1 i)
  have hq_diag : ∀ i, T i i = -q i := fun i ↦ by simp [q]
  have hR_nn : ∀ i j, 0 ≤ R i j := fun i j ↦ by
    simp only [R, Matrix.diagonal_mul]
    exact mul_nonneg (div_nonneg (hq_pos i).le (by linarith [hq_pos i, hd i])) (hP_nn i j)
  have hR_le_P : ∀ i j, R i j ≤ P i j := fun i j ↦ by
    simp only [R, Matrix.diagonal_mul]
    have hle1 : q i / (q i + d i) ≤ 1 := (div_le_one (by linarith [hq_pos i, hd i])).mpr
      (by linarith [hd i])
    exact mul_le_of_le_one_left (hP_nn i j) hle1
  have hR_perron : Matrix.perronRoot R < 1 := by
    have hnonempty : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    obtain ⟨r, hr_nn, hr_spec, v, hv_nn, hv_ne, hRv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg hR_nn
    have hr_le_P : r • v ≤ P *ᵥ v := by
      rw [← hRv]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hR_le_P i j) (hv_nn j)
    have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hP_nn hv_nn hv_ne hr_le_P
    rw [Matrix.perronRoot_def, hr_spec, ENNReal.toReal_ofReal hr_nn]
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot P] at hle
    exact ((ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg P)).mp hle).trans_lt hP_perron
  have hhas := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hR_perron
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq]
  exact inv_one_sub_jump_mulVec hq_pos hq_diag hd
    (hT.isUnit_neg_add_diagonal_of_nonneg hd)
    (Matrix.isUnit_one_sub_of_perronRoot_lt_one hR_perron) (-(T *ᵥ 1))

private def jumpPathMeasure {m n : ℕ} (q : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (path : Fin (k + 1) → Fin m) : Measure (Fin n → ℝ) :=
  (Measure.pi (fun r : Fin (k + 1) ↦ ProbabilityTheory.expMeasure (q (path r)))).map
    (fun τ ↦ ∑ r : Fin (k + 1), τ r • K (path r))

private lemma measurable_jumpPathSum {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (path : Fin (k + 1) → Fin m) :
    Measurable (fun τ : Fin (k + 1) → ℝ ↦ ∑ r : Fin (k + 1), τ r • K (path r)) :=
  Finset.measurable_sum Finset.univ fun r _ ↦ (measurable_pi_apply r).smul_const (K (path r))

private lemma isProbabilityMeasure_jumpPathMeasure {m n : ℕ} {q : Fin m → ℝ}
    (hq : ∀ i, 0 < q i) (K : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (path : Fin (k + 1) → Fin m) :
    IsProbabilityMeasure (jumpPathMeasure q K k path) := by
  have : ∀ r : Fin (k + 1), IsProbabilityMeasure (ProbabilityTheory.expMeasure (q (path r))) :=
    fun r ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hq (path r))
  exact ⟨by
    rw [jumpPathMeasure, Measure.map_apply (measurable_jumpPathSum K k path) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma jumpPathMeasure_compl_nonnegOrthant_eq_zero {m n : ℕ} {q : Fin m → ℝ}
    (hq : ∀ i, 0 < q i) {K : Matrix (Fin m) (Fin n) ℝ} (hK : K.IsEntrywiseNonneg)
    (k : ℕ) (path : Fin (k + 1) → Fin m) :
    jumpPathMeasure q K k path (nonnegOrthant n)ᶜ = 0 := by
  rw [jumpPathMeasure,
    Measure.map_apply (measurable_jumpPathSum K k path) (measurableSet_nonnegOrthant n).compl]
  have : ∀ r : Fin (k + 1), IsProbabilityMeasure (ProbabilityTheory.expMeasure (q (path r))) :=
    fun r ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hq (path r))
  have hae_all : ∀ᵐ τ : Fin (k + 1) → ℝ ∂Measure.pi
      (fun r : Fin (k + 1) ↦ ProbabilityTheory.expMeasure (q (path r))),
      ∀ r : Fin (k + 1), 0 ≤ τ r := by
    rw [ae_all_iff]
    intro r
    have hae_r : ∀ᵐ x : ℝ ∂ProbabilityTheory.expMeasure (q (path r)), 0 ≤ x := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure (q (path r))] with x hx using hx.le
    exact (measurePreserving_eval (fun r : Fin (k + 1) ↦
      ProbabilityTheory.expMeasure (q (path r))) r).quasiMeasurePreserving.ae hae_r
  have hae_mem : ∀ᵐ τ : Fin (k + 1) → ℝ ∂Measure.pi
      (fun r : Fin (k + 1) ↦ ProbabilityTheory.expMeasure (q (path r))),
      (∑ r : Fin (k + 1), τ r • K (path r)) ∈ nonnegOrthant n := by
    filter_upwards [hae_all] with τ hτ j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hτ r) (hK.apply (path r) j)
  rw [ae_iff] at hae_mem
  exact hae_mem

private lemma jumpPathMeasure_compl_unionCone_eq_zero {m n : ℕ} {q : Fin m → ℝ}
    (hq : ∀ i, 0 < q i) (K : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (path : Fin (k + 1) → Fin m) :
    jumpPathMeasure q K k path
      (⋃ S : Finset (Fin m), polyhedralCone (fun i : S ↦ K i.1))ᶜ = 0 := by
  classical
  have hunion_meas :
      MeasurableSet (⋃ S : Finset (Fin m), polyhedralCone (fun i : S ↦ K i.1)) :=
    MeasurableSet.iUnion fun S ↦ measurableSet_polyhedralCone (fun i : S ↦ K i.1)
  rw [jumpPathMeasure, Measure.map_apply (measurable_jumpPathSum K k path) hunion_meas.compl]
  have : ∀ r : Fin (k + 1), IsProbabilityMeasure (ProbabilityTheory.expMeasure (q (path r))) :=
    fun r ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hq (path r))
  have hae_all : ∀ᵐ τ : Fin (k + 1) → ℝ ∂Measure.pi
      (fun r : Fin (k + 1) ↦ ProbabilityTheory.expMeasure (q (path r))),
      ∀ r : Fin (k + 1), 0 ≤ τ r := by
    rw [ae_all_iff]
    intro r
    have hae_r : ∀ᵐ x : ℝ ∂ProbabilityTheory.expMeasure (q (path r)), 0 ≤ x := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure (q (path r))] with x hx using hx.le
    exact (measurePreserving_eval (fun r : Fin (k + 1) ↦
      ProbabilityTheory.expMeasure (q (path r))) r).quasiMeasurePreserving.ae hae_r
  have hae_mem : ∀ᵐ τ : Fin (k + 1) → ℝ ∂Measure.pi
      (fun r : Fin (k + 1) ↦ ProbabilityTheory.expMeasure (q (path r))),
      (∑ r : Fin (k + 1), τ r • K (path r)) ∈
        ⋃ S : Finset (Fin m), polyhedralCone (fun i : S ↦ K i.1) := by
    filter_upwards [hae_all] with τ hτ
    simp only [Set.mem_iUnion, mem_polyhedralCone_iff]
    let S : Finset (Fin m) := Finset.univ.image path
    refine ⟨S, fun j ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ path r = j.1), τ r,
      fun j ↦ Finset.sum_nonneg fun r _ ↦ hτ r, ?_⟩
    rw [Finset.sum_coe_sort S
      (fun i ↦ (∑ r ∈ Finset.univ.filter (fun r ↦ path r = i), τ r) • K i)]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (k + 1))))
      (g := path) (t := S) (fun r _ ↦ Finset.mem_image_of_mem path (Finset.mem_univ r))
      (fun r ↦ τ r • K (path r))
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [ae_iff] at hae_mem
  exact hae_mem

private lemma jointLaplace_jumpPathMeasure {m n : ℕ} {q : Fin m → ℝ}
    (hq : ∀ i, 0 < q i) (K : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (path : Fin (k + 1) → Fin m) (s : Fin n → ℝ) (hs : s ∈ nonnegOrthant n)
    (hK : K.IsEntrywiseNonneg) :
    jointLaplace (jumpPathMeasure q K k path) s =
      ∏ r : Fin (k + 1), q (path r) / (q (path r) + (K *ᵥ s) (path r)) := by
  have : ∀ r : Fin (k + 1), IsProbabilityMeasure (ProbabilityTheory.expMeasure (q (path r))) :=
    fun r ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hq (path r))
  have hd : ∀ i, 0 ≤ (K *ᵥ s) i := by
    intro i
    dsimp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK.apply i j) (hs j)
  have hcont : Continuous (fun x : Fin n → ℝ ↦ Real.exp (-(s ⬝ᵥ x))) :=
    Real.continuous_exp.comp (continuous_const.dotProduct continuous_id).neg
  rw [jointLaplace_def, jumpPathMeasure,
    integral_map (measurable_jumpPathSum K k path).aemeasurable hcont.aestronglyMeasurable]
  have hprod_fn :
      (fun τ : Fin (k + 1) → ℝ ↦
        Real.exp (-(s ⬝ᵥ ∑ r : Fin (k + 1), τ r • K (path r)))) =
      fun τ : Fin (k + 1) → ℝ ↦
        ∏ r : Fin (k + 1), Real.exp (-((K *ᵥ s) (path r)) * τ r) := by
    funext τ
    have hdot : s ⬝ᵥ (∑ r : Fin (k + 1), τ r • K (path r)) =
        ∑ r : Fin (k + 1), (K *ᵥ s) (path r) * τ r := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec]
      calc ∑ j : Fin n, s j * ∑ r : Fin (k + 1), τ r * K (path r) j
          = ∑ j : Fin n, ∑ r : Fin (k + 1), s j * (τ r * K (path r) j) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
        _ = ∑ r : Fin (k + 1), ∑ j : Fin n, s j * (τ r * K (path r) j) := Finset.sum_comm
        _ = ∑ r : Fin (k + 1), (∑ j : Fin n, K (path r) j * s j) * τ r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ ↦ by ring_nf
  rw [hprod_fn, integral_fintype_prod_eq_prod
    (f := fun (r : Fin (k + 1)) (t : ℝ) ↦ Real.exp (-((K *ᵥ s) (path r)) * t))]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (hq (path r))
    (t := -(K *ᵥ s) (path r)) (by linarith [hq (path r), hd (path r)])
  rw [mgf] at hmgf
  change ∫ x : ℝ, Real.exp (-((K *ᵥ s) (path r)) * id x)
    ∂ProbabilityTheory.expMeasure (q (path r)) = _
  rw [hmgf]
  ring

private noncomputable def jumpPathWeight {m : ℕ} (α : Fin m → ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (path : Fin (k + 1) → Fin m) : ℝ :=
  let q : Fin m → ℝ := fun i ↦ -T i i
  let P : Matrix (Fin m) (Fin m) ℝ := 1 + Matrix.diagonal (fun i ↦ (q i)⁻¹) * T
  let t_step : Fin m → ℝ := fun i ↦ (q i)⁻¹ * (-(T *ᵥ 1)) i
  α (path 0) * (∏ r : Fin k, P (path r.castSucc) (path r.succ)) * t_step (path (Fin.last k))

private lemma jumpPath_weight_summable {m : ℕ} (hm : 1 ≤ m)
    (α : Fin m → ℝ) {T : Matrix (Fin m) (Fin m) ℝ} (hT : IsTransientSubgenerator T)
    (hα_nn : ∀ i, 0 ≤ α i) :
    (∀ k path, 0 ≤ jumpPathWeight α T k path) ∧
      Summable (fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦ jumpPathWeight α T p.1 p.2) ∧
        (∑' p : Σ k : ℕ, (Fin (k + 1) → Fin m), jumpPathWeight α T p.1 p.2) = α ⬝ᵥ 1 := by
  let q : Fin m → ℝ := fun i ↦ -T i i
  let P : Matrix (Fin m) (Fin m) ℝ := 1 + Matrix.diagonal (fun i ↦ (q i)⁻¹) * T
  let t_step : Fin m → ℝ := fun i ↦ (q i)⁻¹ * (-(T *ᵥ 1)) i
  have hq_pos : ∀ i, 0 < q i := fun i ↦ neg_pos.mpr (hT.2.1 i)
  have hP_nn : ∀ i j, 0 ≤ P i j := (perronRoot_jumpMatrix_lt_one hm hT).1
  have ht_step_nn : ∀ i, 0 ≤ t_step i := fun i ↦
    mul_nonneg (inv_nonneg.mpr (hq_pos i).le) (neg_nonneg.mpr (hT.2.2.1 i))
  have hpathWeight_nn : ∀ k path, 0 ≤ jumpPathWeight α T k path := fun k path ↦
    mul_nonneg
      (mul_nonneg (hα_nn (path 0))
        (Finset.prod_nonneg fun r _ ↦ hP_nn (path r.castSucc) (path r.succ)))
      (ht_step_nn (path (Fin.last k)))
  refine ⟨hpathWeight_nn, ?_⟩
  obtain ⟨hsum0, hval0⟩ := summable_and_tsum_jumpResolvent hm hT (d := 0) (fun _ ↦ le_rfl)
  have hR0 : Matrix.diagonal (fun i ↦ (-T i i) / (-T i i + (0 : Fin m → ℝ) i)) * P = P := by
    ext i j
    simp only [Matrix.diagonal_mul, Pi.zero_apply, add_zero]
    rw [div_self (neg_ne_zero.mpr (hT.2.1 i).ne), one_mul]
  have hv0 :
      Matrix.diagonal (fun i ↦ (-T i i) / (-T i i + (0 : Fin m → ℝ) i)) *ᵥ
          (fun i ↦ (-T i i)⁻¹ * (-(T *ᵥ 1)) i) =
        t_step := by
    ext i
    simp only [t_step, q, Matrix.mulVec_diagonal, Pi.zero_apply, add_zero]
    rw [div_self (neg_ne_zero.mpr (hT.2.1 i).ne), one_mul]
  have hsum0' : Summable (fun k : ℕ ↦ P ^ k) := by
    refine hsum0.congr fun k ↦ ?_
    exact congrArg (· ^ k) hR0
  have hval0' : (∑' k : ℕ, P ^ k) *ᵥ t_step = (-T + Matrix.diagonal (0 : Fin m → ℝ))⁻¹ *ᵥ
      (-(T *ᵥ 1)) := by
    calc (∑' k : ℕ, P ^ k) *ᵥ t_step
        = (∑' k : ℕ, (Matrix.diagonal (fun i ↦ (-T i i) / (-T i i + (0 : Fin m → ℝ) i)) * P) ^ k) *ᵥ
            (Matrix.diagonal (fun i ↦ (-T i i) / (-T i i + (0 : Fin m → ℝ) i)) *ᵥ
              (fun i ↦ (-T i i)⁻¹ * (-(T *ᵥ 1)) i)) := by rw [hR0, hv0]
      _ = (-T + Matrix.diagonal (0 : Fin m → ℝ))⁻¹ *ᵥ (-(T *ᵥ 1)) := hval0
  have hsum_dot : Summable (fun k : ℕ ↦ α ⬝ᵥ ((P ^ k) *ᵥ t_step)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine summable_sum fun i _ ↦ Summable.mul_left (α i) ?_
    refine summable_sum fun j _ ↦ Summable.mul_right (t_step j) ?_
    exact (Pi.summable.mp (Pi.summable.mp hsum0' i) j)
  have htsum_dot :
      (∑' k : ℕ, α ⬝ᵥ ((P ^ k) *ᵥ t_step)) = α ⬝ᵥ ((∑' k : ℕ, P ^ k) *ᵥ t_step) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦
      Summable.mul_left (α i) <|
      summable_sum fun j _ ↦ Summable.mul_right (t_step j)
        (Pi.summable.mp (Pi.summable.mp hsum0' i) j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin m))) fun j _ ↦
      Summable.mul_right (t_step j) (Pi.summable.mp (Pi.summable.mp hsum0' i) j)]
    have hentry : ∀ i j, (∑' k : ℕ, (P ^ k) i j) = (∑' k : ℕ, P ^ k) i j := fun i j ↦ by
      let ev : Matrix (Fin m) (Fin m) ℝ →+ ℝ :=
        { toFun := fun A ↦ A i j
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have hev : Continuous (⇑ev) := (continuous_apply j).comp (continuous_apply i)
      exact (HasSum.map (hsum0'.hasSum : HasSum (fun k : ℕ ↦ P ^ k) (∑' k : ℕ, P ^ k))
        ev hev).tsum_eq
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_right, hentry i j]
  have hsummable_sigma :
      Summable (fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦ jumpPathWeight α T p.1 p.2) := by
    rw [summable_sigma_of_nonneg
      (f := fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦ jumpPathWeight α T p.1 p.2)
      (fun p ↦ hpathWeight_nn p.1 p.2)]
    refine ⟨fun k ↦ Summable.of_finite, ?_⟩
    refine hsum_dot.congr fun k ↦ ?_
    rw [tsum_fintype]
    exact (pathEval_eq_dotProduct_pow_mulVec k α P t_step).symm
  refine ⟨hsummable_sigma, ?_⟩
  rw [hsummable_sigma.tsum_sigma]
  simp only [tsum_fintype]
  have hpe : (fun k : ℕ ↦ ∑ path : Fin (k + 1) → Fin m, jumpPathWeight α T k path) =
      fun k : ℕ ↦ α ⬝ᵥ ((P ^ k) *ᵥ t_step) := funext fun k ↦
    pathEval_eq_dotProduct_pow_mulVec k α P t_step
  have hdet_negT : IsUnit (-T).det := (Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit_neg
  have hT_inv_one : (-T)⁻¹ *ᵥ (-(T *ᵥ 1)) = (1 : Fin m → ℝ) := by
    rw [← Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_negT,
      Matrix.one_mulVec]
  rw [hpe, htsum_dot, hval0', show (-T + Matrix.diagonal (0 : Fin m → ℝ)) = -T by
    ext i j; by_cases hij : i = j <;> simp [hij], hT_inv_one]

private noncomputable def jumpPathMixture {m n : ℕ} (α : Fin m → ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  let q : Fin m → ℝ := fun i ↦ -T i i
  ENNReal.ofReal (1 - α ⬝ᵥ 1) • Measure.dirac 0 +
    Measure.sum fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦
      ENNReal.ofReal (jumpPathWeight α T p.1 p.2) • jumpPathMeasure q K p.1 p.2

private lemma isSupportedOnNonnegOrthant_jumpPathMixture {m n : ℕ} (hm : 1 ≤ m)
    {α : Fin m → ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsTransientSubgenerator T) (hα_nn : ∀ i, 0 ≤ α i) (hα1 : α ⬝ᵥ 1 ≤ 1)
    (hK : K.IsEntrywiseNonneg) :
    IsSupportedOnNonnegOrthant (jumpPathMixture α T K) := by
  let q : Fin m → ℝ := fun i ↦ -T i i
  have hq_pos : ∀ i, 0 < q i := fun i ↦ neg_pos.mpr (hT.2.1 i)
  obtain ⟨hpathWeight_nn, hweight_sum, hweight_tsum⟩ := jumpPath_weight_summable hm α hT hα_nn
  have hprob : IsProbabilityMeasure (jumpPathMixture α T K) := by
    refine ⟨?_⟩
    dsimp only [jumpPathMixture]
    rw [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one,
      Measure.sum_apply _ MeasurableSet.univ]
    have hprob_terms :
        (fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦
          (ENNReal.ofReal (jumpPathWeight α T p.1 p.2) •
            jumpPathMeasure q K p.1 p.2) Set.univ) =
        fun p ↦ ENNReal.ofReal (jumpPathWeight α T p.1 p.2) := funext fun p ↦ by
      have := isProbabilityMeasure_jumpPathMeasure hq_pos K p.1 p.2
      simp [smul_apply, smul_eq_mul]
    have hα_dot_nn : 0 ≤ α ⬝ᵥ 1 := Finset.sum_nonneg fun i _ ↦ by simpa using hα_nn i
    have htsum_er :
        (∑' p : Σ k : ℕ, (Fin (k + 1) → Fin m), ENNReal.ofReal (jumpPathWeight α T p.1 p.2)) =
          ENNReal.ofReal
            (∑' p : Σ k : ℕ, (Fin (k + 1) → Fin m), jumpPathWeight α T p.1 p.2) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (f := fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦ jumpPathWeight α T p.1 p.2)
        (fun p ↦ hpathWeight_nn p.1 p.2) hweight_sum).symm
    change ENNReal.ofReal (1 - α ⬝ᵥ 1) +
        ∑' p : Σ k : ℕ, (Fin (k + 1) → Fin m),
          (ENNReal.ofReal (jumpPathWeight α T p.1 p.2) •
            jumpPathMeasure q K p.1 p.2) Set.univ = 1
    rw [hprob_terms, htsum_er, hweight_tsum, ← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα_dot_nn]
    norm_num
  refine ⟨hprob, ?_⟩
  dsimp only [jumpPathMixture]
  rw [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_nonnegOrthant n).compl,
    Set.indicator_of_notMem (by simp), smul_eq_mul, mul_zero, zero_add,
    Measure.sum_apply_eq_zero]
  intro p
  rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero]
  right
  exact jumpPathMeasure_compl_nonnegOrthant_eq_zero hq_pos hK p.1 p.2

private lemma jointLaplace_jumpPathMixture {m n : ℕ} (hm : 1 ≤ m)
    {α : Fin m → ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsTransientSubgenerator T) (hα_nn : ∀ i, 0 ≤ α i) (hα1 : α ⬝ᵥ 1 ≤ 1)
    (hK : K.IsEntrywiseNonneg) {s : Fin n → ℝ} (hs : s ∈ nonnegOrthant n) :
    jointLaplace (jumpPathMixture α T K) s =
      (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1))) := by
  let q : Fin m → ℝ := fun i ↦ -T i i
  let P : Matrix (Fin m) (Fin m) ℝ := 1 + Matrix.diagonal (fun i ↦ (q i)⁻¹) * T
  let t_step : Fin m → ℝ := fun i ↦ (q i)⁻¹ * (-(T *ᵥ 1)) i
  have hq_pos : ∀ i, 0 < q i := fun i ↦ neg_pos.mpr (hT.2.1 i)
  obtain ⟨hpathWeight_nn, hweight_sum, _⟩ := jumpPath_weight_summable hm α hT hα_nn
  have hsupp_path := isSupportedOnNonnegOrthant_jumpPathMixture hm hT hα_nn hα1 hK
  let _ := hsupp_path.isProbabilityMeasure
  let d : Fin m → ℝ := K *ᵥ s
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    dsimp only [d, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK.apply i j) (hs j)
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ q i / (q i + d i)) * P
  have hint_full := hsupp_path.integrable_exp_neg_dotProduct hs
  change ∫ x, Real.exp (-(s ⬝ᵥ x)) ∂(jumpPathMixture α T K) = _
  dsimp only [jumpPathMixture]
  have hsplit_int := integral_add_measure
    (hint_full.left_of_add_measure) (hint_full.right_of_add_measure)
  rw [hsplit_int, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1),
    integral_dirac (fun x : Fin n → ℝ ↦ Real.exp (-(s ⬝ᵥ x))) 0,
    MeasureTheory.integral_sum_measure (hint_full.right_of_add_measure)]
  simp only [dotProduct_zero, neg_zero, Real.exp_zero, smul_eq_mul, mul_one]
  congr 1
  have hterm_eq :
      (fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦
        ∫ x, Real.exp (-(s ⬝ᵥ x))
          ∂(ENNReal.ofReal (jumpPathWeight α T p.1 p.2) • jumpPathMeasure q K p.1 p.2)) =
      fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦
        jumpPathWeight α T p.1 p.2 * ∏ r : Fin (p.1 + 1), q (p.2 r) / (q (p.2 r) + d (p.2 r)) := by
    funext p
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hpathWeight_nn p.1 p.2), smul_eq_mul,
      ← jointLaplace_def, jointLaplace_jumpPathMeasure hq_pos K p.1 p.2 s hs hK]
  rw [hterm_eq]
  have hterm_nn :
      ∀ p : Σ k : ℕ, (Fin (k + 1) → Fin m),
        0 ≤ jumpPathWeight α T p.1 p.2 *
          ∏ r : Fin (p.1 + 1), q (p.2 r) / (q (p.2 r) + d (p.2 r)) :=
    fun p ↦ mul_nonneg (hpathWeight_nn p.1 p.2)
      (Finset.prod_nonneg fun r _ ↦ div_nonneg (hq_pos (p.2 r)).le
        (by linarith [hq_pos (p.2 r), hd (p.2 r)]))
  have hterm_le :
      ∀ p : Σ k : ℕ, (Fin (k + 1) → Fin m),
        jumpPathWeight α T p.1 p.2 * ∏ r : Fin (p.1 + 1), q (p.2 r) / (q (p.2 r) + d (p.2 r)) ≤
          jumpPathWeight α T p.1 p.2 := fun p ↦
    mul_le_of_le_one_right (hpathWeight_nn p.1 p.2)
      (Finset.prod_le_one₀ (fun r _ ↦ div_nonneg (hq_pos (p.2 r)).le
        (by linarith [hq_pos (p.2 r), hd (p.2 r)]))
        (fun r _ ↦ (div_le_one (by linarith [hq_pos (p.2 r), hd (p.2 r)])).mpr
          (by linarith [hd (p.2 r)])))
  have hsummable_s :
      Summable fun p : Σ k : ℕ, (Fin (k + 1) → Fin m) ↦
        jumpPathWeight α T p.1 p.2 * ∏ r : Fin (p.1 + 1), q (p.2 r) / (q (p.2 r) + d (p.2 r)) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hweight_sum
  rw [hsummable_s.tsum_sigma]
  simp only [tsum_fintype]
  let w_d : Fin m → ℝ := Matrix.diagonal (fun i ↦ q i / (q i + d i)) *ᵥ t_step
  have hk_eq :
      (fun k : ℕ ↦ ∑ path : Fin (k + 1) → Fin m,
        jumpPathWeight α T k path * ∏ r : Fin (k + 1), q (path r) / (q (path r) + d (path r))) =
      fun k : ℕ ↦ α ⬝ᵥ ((R ^ k) *ᵥ w_d) := by
    funext k
    rw [← pathEval_eq_dotProduct_pow_mulVec]
    dsimp only [pathEval, jumpPathWeight, R, w_d]
    refine Finset.sum_congr rfl fun path _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Matrix.diagonal_mul, Matrix.mulVec_diagonal]
    have hprod_eq :
        (∏ r : Fin k, P (path r.castSucc) (path r.succ)) *
          (∏ i : Fin k, q (path i.castSucc) / (q (path i.castSucc) + d (path i.castSucc))) =
        ∏ r : Fin k,
          q (path r.castSucc) / (q (path r.castSucc) + d (path r.castSucc)) *
            P (path r.castSucc) (path r.succ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ by ring
    calc α (path 0) * (∏ r : Fin k, P (path r.castSucc) (path r.succ)) *
          t_step (path (Fin.last k)) *
          ((∏ i : Fin k, q (path i.castSucc) / (q (path i.castSucc) + d (path i.castSucc))) *
            (q (path (Fin.last k)) / (q (path (Fin.last k)) + d (path (Fin.last k)))))
        = α (path 0) * ((∏ r : Fin k, P (path r.castSucc) (path r.succ)) *
            (∏ i : Fin k, q (path i.castSucc) / (q (path i.castSucc) + d (path i.castSucc)))) *
            (q (path (Fin.last k)) / (q (path (Fin.last k)) + d (path (Fin.last k))) *
              t_step (path (Fin.last k))) := by ring
      _ = α (path 0) * (∏ r : Fin k,
            q (path r.castSucc) / (q (path r.castSucc) + d (path r.castSucc)) *
              P (path r.castSucc) (path r.succ)) *
            (q (path (Fin.last k)) / (q (path (Fin.last k)) + d (path (Fin.last k))) *
              t_step (path (Fin.last k))) := by rw [hprod_eq]
  obtain ⟨hsumR, hvalR⟩ := summable_and_tsum_jumpResolvent hm hT hd
  have hsumR' : Summable (fun k : ℕ ↦ R ^ k) := hsumR
  have htsum_R :
      (∑' k : ℕ, α ⬝ᵥ ((R ^ k) *ᵥ w_d)) = α ⬝ᵥ ((∑' k : ℕ, R ^ k) *ᵥ w_d) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦
      Summable.mul_left (α i) <|
      summable_sum fun j _ ↦ Summable.mul_right (w_d j)
        (Pi.summable.mp (Pi.summable.mp hsumR' i) j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin m))) fun j _ ↦
      Summable.mul_right (w_d j) (Pi.summable.mp (Pi.summable.mp hsumR' i) j)]
    have hentry : ∀ i j, (∑' k : ℕ, (R ^ k) i j) = (∑' k : ℕ, R ^ k) i j := fun i j ↦ by
      let ev : Matrix (Fin m) (Fin m) ℝ →+ ℝ :=
        { toFun := fun A ↦ A i j
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have hev : Continuous (⇑ev) := (continuous_apply j).comp (continuous_apply i)
      exact (HasSum.map (hsumR'.hasSum : HasSum (fun k : ℕ ↦ R ^ k) (∑' k : ℕ, R ^ k))
        ev hev).tsum_eq
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_right, hentry i j]
  rw [hk_eq, htsum_R, hvalR]

/-- **Remark 4.4 (`\label{rem-support-obstruction}`)**: every $\mathrm{MPH}^*_n$ distribution
concentrates full probability mass `1` on a finite union of polyhedral cones generated by subsets
of rows of a reward matrix `K : Matrix (Fin m) (Fin n) ℝ`. -/
theorem IsMPHStar.measure_iUnion_polyhedralCone_eq_one {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsMPHStar μ) :
    ∃ (m : ℕ) (K : Matrix (Fin m) (Fin n) ℝ),
      μ (⋃ S : Finset (Fin m), polyhedralCone (fun i : S ↦ K i.1)) = 1 := by
  classical
  obtain ⟨hsupp, m, hm, α, T, K, hT, hα_nn, hα1, hK, hL⟩ := hμ
  have hsupp_path := isSupportedOnNonnegOrthant_jumpPathMixture hm hT hα_nn hα1 hK
  let _ := hsupp_path.isProbabilityMeasure
  have hμ_eq : μ = jumpPathMixture α T K :=
    ext_of_jointLaplace_eq hsupp hsupp_path fun s hs ↦ by
      rw [hL s hs, jointLaplace_jumpPathMixture hm hT hα_nn hα1 hK hs]
  refine ⟨m, K, ?_⟩
  rw [hμ_eq]
  let unionCone : Set (Fin n → ℝ) := ⋃ S : Finset (Fin m), polyhedralCone (fun i : S ↦ K i.1)
  have hunion_meas : MeasurableSet unionCone :=
    MeasurableSet.iUnion fun S ↦ measurableSet_polyhedralCone (fun i : S ↦ K i.1)
  have hcompl_zero : jumpPathMixture α T K unionConeᶜ = 0 := by
    have hzero_mem : (0 : Fin n → ℝ) ∈ unionCone :=
      Set.mem_iUnion.mpr ⟨∅, zero_mem_polyhedralCone _⟩
    dsimp only [jumpPathMixture]
    rw [add_apply, smul_apply, Measure.dirac_apply' _ hunion_meas.compl,
      Set.indicator_of_notMem (by simp [hzero_mem]), smul_eq_mul, mul_zero, zero_add,
      Measure.sum_apply_eq_zero]
    intro p
    rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero]
    right
    exact jumpPathMeasure_compl_unionCone_eq_zero (fun i ↦ neg_pos.mpr (hT.2.1 i)) K p.1 p.2
  have huniv : jumpPathMixture α T K unionCone + jumpPathMixture α T K unionConeᶜ = 1 := by
    rw [measure_add_measure_compl hunion_meas]
    exact hsupp_path.isProbabilityMeasure.measure_univ
  rw [hcompl_zero, add_zero] at huniv
  exact huniv

end Papers.arxiv_2605_15395
