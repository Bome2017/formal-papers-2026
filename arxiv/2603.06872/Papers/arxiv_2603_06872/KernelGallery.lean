module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.KernelOperations
public import Papers.arxiv_2603_06872.ReproducingKernel

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete Reproducing Kernel Gallery, Singular Koopman Kernel, and MKL Sparsification

Formalization under standard Lean axioms of the concrete kernel gallery from Appendix A, the
analytic 1D singular Koopman kernel from Section 4.1, and multiple kernel learning (MKL) convex
combinations and hard-thresholding sparsification from Section 4.3 of `arXiv:2603.06872v1` (all
declarations in `namespace Papers.arxiv_2603_06872`).

## Main declarations

* `constKernel`, `posSemidef_constKernel`, `linearKernel`, `posSemidef_linearKernel`,
  `continuous_polyKernel`, `laplaceKernel`, `posSemidef_laplaceKernel`, `gaussianKernel`,
  `posSemidef_gaussianKernel`, `triangularSqKernel`, `not_posSemidef_triangularSqKernel`,
  `triangularKernel1D`, `posSemidef_triangularKernel1D`, `locallyPeriodicKernel`,
  `posSemidef_locallyPeriodicKernel_real`, `not_posSemidef_locallyPeriodicKernel_finTwo`: all seven
  kernel families from Appendix A, including 1D positive-semidefinite repairs and compact-domain
  counterexamples for the squared-distance triangular and multidimensional locally periodic kernels.
* `rankOneKernel`, `posSemidef_rankOneKernel`, `continuous_rankOneKernel`,
  `kernel_mulSpace_const_one`, `singularFeature`, `singularKernel`, `posSemidef_singularKernel`,
  `continuous_singularKernel`, `singularFeature_mem_kolmogorovSpace`, `singularKernel_witness`:
  rank-one product kernels and the analytic 1D singular Koopman kernel on `Set.Ioo (-1 : ℝ) 1`.
* `mklKernel`, `posSemidef_mklKernel`, `continuous_mklKernel`, `mklContinuousKernel`,
  `mklKernel_diag_le_of_sum_eq_one`, `mklHardThreshold`, `posSemidef_mklKernel_mklHardThreshold`,
  `mklHardThreshold_uniform_eq_zero`, `exists_card_inv_le_of_sum_eq_one`,
  `exists_mklHardThreshold_pos_of_sum_eq_one`, `polyKernel_finTwo_witness`,
  `mklKernel_finTwo_witness`: MKL convex combinations, hard-thresholding sparsification,
  uniform-weight annihilation above `1 / L`, and simplex maximum guarantees.

## Source correspondence

* `main_koopman.tex` (`arXiv:2603.06872v1`):
  - `\label{sect:A}` (Appendix A, lines 1996–2003, seven kernel examples): `constKernel`,
    `posSemidef_constKernel`, `linearKernel`, `posSemidef_linearKernel`, `continuous_polyKernel`,
    `polyKernel_finTwo_witness`, `laplaceKernel`, `posSemidef_laplaceKernel`,
    `continuous_laplaceKernel`, `gaussianKernel`, `posSemidef_gaussianKernel`,
    `not_posSemidef_triangularSqKernel`, `triangularKernel1D`, `posSemidef_triangularKernel1D`,
    `locallyPeriodicKernel`, `posSemidef_locallyPeriodicKernel_real`,
    `not_posSemidef_locallyPeriodicKernel_finTwo`.
  - Section 4.1 (`\subsubsection*{Numerical Experiment: Analytic Singular Kernel}`, line 991):
    `rankOneKernel`, `posSemidef_rankOneKernel`, `continuous_rankOneKernel`,
    `kernel_mulSpace_const_one`, `singularFeature`, `singularKernel`, `posSemidef_singularKernel`,
    `continuous_singularKernel`, `singularFeature_mem_kolmogorovSpace`, `singularKernel_witness`.
  - Section 4.3 (MKL convex combination and sparsification, lines 1129 & 1258–1263): `mklKernel`,
    `posSemidef_mklKernel`, `continuous_mklKernel`, `mklContinuousKernel`,
    `mklKernel_diag_le_of_sum_eq_one`, `mklKernel_finTwo_witness`, `mklHardThreshold`,
    `posSemidef_mklKernel_mklHardThreshold`, `mklHardThreshold_uniform_eq_zero`,
    `exists_card_inv_le_of_sum_eq_one`, `exists_mklHardThreshold_pos_of_sum_eq_one`.

## Formalization Notes

* `main_koopman.tex`, Appendix A (`\label{sect:A}`, line 2002,
  `arXiv:2603.06872v1`): item (6) states the triangular kernel on compact subsets of `ℝ^n` as
  `K(x, y) = max {0, 1 - ‖x - y‖_2^2 / σ}` with `σ > 0`. With the squared norm in the numerator,
  this formula fails positive semidefiniteness for every `σ > 0`, even on `[0, √σ] ⊂ ℝ` (evaluated
  at `{0, √σ / 2, √σ}` with weights `(2, -3, 2)` giving `-1 < 0`; see
  `not_posSemidef_triangularSqKernel`). In dimension `1`, replacing the squared norm by `|x - y|`
  yields the positive-semidefinite kernel `max 0 (1 - |x - y| / σ)`
  (`posSemidef_triangularKernel1D`).
* `main_koopman.tex`, Appendix A (`\label{sect:A}`, line 2003,
  `arXiv:2603.06872v1`): item (7) states the locally periodic kernel on compact subsets of `ℝ^n` as
  `K(x, y) = σ^2 exp(-2 sin^2(π ‖x - y‖_2 / p) / ℓ^2) exp(-‖x - y‖_2^2 / (2 ℓ^2))` with
  `σ, ℓ, p > 0`. In dimension `1`, this kernel is positive semidefinite for all `σ, ℓ, p : ℝ`
  (`posSemidef_locallyPeriodicKernel_real`). In dimension `n ≥ 2`, radial composition with Euclidean
  norm need not be positive semidefinite: on `Metric.closedBall 0 1 ⊂ ℝ^2` with `σ = 1`, `ℓ = √2`,
  `p = 1`, evaluating at the origin and an inscribed equilateral triangle with weights
  `(-9, 4, 4, 4)` gives a strictly negative quadratic form
  (`not_posSemidef_locallyPeriodicKernel_finTwo`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_06872

open RKHS ComplexConjugate ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace NNReal

/-! ### 1. Concrete Reproducing Kernel Gallery -/

section ConcreteKernels

/-- Constant scalar kernel `constKernel c x y = c`. -/
def constKernel {X 𝕜 : Type*} (c : 𝕜) (_ _ : X) : 𝕜 := c

/-- Unfolding formula for `constKernel`. -/
theorem constKernel_def {X 𝕜 : Type*} (c : 𝕜) (x y : X) : constKernel c x y = c := by rfl

@[simp, grind =]
theorem constKernel_apply {X 𝕜 : Type*} (c : 𝕜) (x y : X) : constKernel c x y = c := by rfl

/-- Any nonnegative constant kernel `constKernel c` (`0 ≤ c`) is positive semidefinite. -/
theorem posSemidef_constKernel {X 𝕜 : Type*} [RCLike 𝕜] {c : 𝕜} (hc : 0 ≤ c) :
    Matrix.PosSemidef (constKernel (X := X) c) :=
  TauCeti.posSemidef_const_of_nonneg hc

/-- Joint continuity of `constKernel c` on any topological space. -/
theorem continuous_constKernel {X 𝕜 : Type*} [TopologicalSpace X] [TopologicalSpace 𝕜] (c : 𝕜) :
    Continuous (Function.uncurry (constKernel (X := X) c)) :=
  continuous_const

/-- Linear inner-product kernel `linearKernel x y = ⟪x, y⟫_ℝ` on a real inner-product space. -/
def linearKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) : ℝ :=
  ⟪x, y⟫_ℝ

/-- Unfolding formula for `linearKernel`. -/
theorem linearKernel_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : linearKernel x y = ⟪x, y⟫_ℝ := by rfl

@[simp, grind =]
theorem linearKernel_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : linearKernel x y = ⟪x, y⟫_ℝ := by rfl

/-- The linear inner-product kernel `linearKernel` is positive semidefinite on `E`. -/
theorem posSemidef_linearKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Matrix.PosSemidef (linearKernel (E := E)) :=
  TauCeti.posSemidef_of_inner_eq (Φ₀ := id) fun _ _ ↦ rfl

/-- Joint continuity of `linearKernel` on any real inner-product space. -/
theorem continuous_linearKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (Function.uncurry (linearKernel (E := E))) :=
  continuous_inner

/-- Joint continuity of `RKHS.polyKernel γ c d` on any real inner-product space. -/
theorem continuous_polyKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ c : ℝ) (d : ℕ) : Continuous (Function.uncurry (polyKernel (E := E) γ c d)) := by
  have heq : Function.uncurry (polyKernel (E := E) γ c d) =
      fun p : E × E ↦ (γ * ⟪p.1, p.2⟫_ℝ + c) ^ d := funext fun p ↦ polyKernel_apply γ c d p.1 p.2
  exact heq ▸ ((continuous_const.mul continuous_inner).add continuous_const).pow d

/-- Laplace kernel `laplaceKernel σ x y = Real.exp (-‖x - y‖ / σ ^ 2)`. -/
def laplaceKernel {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ / σ ^ 2)

/-- Unfolding formula for `laplaceKernel`. -/
theorem laplaceKernel_def {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) :
    laplaceKernel σ x y = Real.exp (-‖x - y‖ / σ ^ 2) := by rfl

@[simp, grind =]
theorem laplaceKernel_apply {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) :
    laplaceKernel σ x y = Real.exp (-‖x - y‖ / σ ^ 2) := by rfl

/-- The Laplace kernel `laplaceKernel σ` is positive semidefinite on any real inner-product space
for every `σ : ℝ`. -/
theorem posSemidef_laplaceKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) : Matrix.PosSemidef (laplaceKernel (E := E) σ) := by
  have hpsd := TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := E) (β := 1)
    (t := (σ ^ 2)⁻¹) zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) (inv_nonneg.mpr (sq_nonneg σ))
  have heq : (fun x y : E ↦ Real.exp (-((σ ^ 2)⁻¹ * ‖x - y‖ ^ (1 : ℝ)))) =
      laplaceKernel (E := E) σ := by
    ext x y; rw [Real.rpow_one, laplaceKernel_apply]; congr 1; ring
  exact heq ▸ hpsd

/-- Joint continuity of the Laplace kernel `laplaceKernel σ`. -/
theorem continuous_laplaceKernel {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) :
    Continuous (Function.uncurry (laplaceKernel (E := E) σ)) :=
  Real.continuous_exp.comp ((continuous_fst.sub continuous_snd).norm.neg.div_const (σ ^ 2))

/-- Gaussian (RBF) kernel `gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / σ ^ 2)`. -/
def gaussianKernel {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / σ ^ 2)

/-- Unfolding formula for `gaussianKernel`. -/
theorem gaussianKernel_def {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by rfl

@[simp, grind =]
theorem gaussianKernel_apply {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by rfl

/-- The Gaussian kernel `gaussianKernel σ` is positive semidefinite on any real inner-product
space for every `σ : ℝ`. -/
theorem posSemidef_gaussianKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) : Matrix.PosSemidef (gaussianKernel (E := E) σ) := by
  let A : Matrix E E ℝ := fun x y : E ↦
    Real.exp (-(‖x‖ ^ 2 / σ ^ 2)) * Real.exp (-(‖y‖ ^ 2 / σ ^ 2))
  let B : Matrix E E ℝ := fun x y : E ↦ Real.exp ((2 / σ ^ 2) * ⟪x, y⟫_ℝ)
  have hmid : B.PosSemidef :=
    (posSemidef_linearKernel.smul (by positivity : 0 ≤ 2 / σ ^ 2)).real_exp
  have hrk : A.PosSemidef := by
    simpa only [A, star_trivial] using
      TauCeti.posSemidef_rankOne (fun x : E ↦ Real.exp (-(‖x‖ ^ 2 / σ ^ 2)))
  have heq : A.hadamard B = gaussianKernel σ := by
    ext x y; rw [Matrix.hadamard_apply]; dsimp only [A, B]
    rw [gaussianKernel_apply, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [norm_sub_sq_real]; ring
  exact heq ▸ hrk.hadamard hmid

/-- Joint continuity of the Gaussian kernel `gaussianKernel σ`. -/
theorem continuous_gaussianKernel {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) :
    Continuous (Function.uncurry (gaussianKernel (E := E) σ)) :=
  Real.continuous_exp.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const (σ ^ 2))

/-- Squared-distance triangular formula `max 0 (1 - ‖x - y‖ ^ 2 / σ)`. -/
def triangularSqKernel {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) : ℝ :=
  max 0 (1 - ‖x - y‖ ^ 2 / σ)

/-- Unfolding formula for `triangularSqKernel`. -/
theorem triangularSqKernel_def {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) :
    triangularSqKernel σ x y = max 0 (1 - ‖x - y‖ ^ 2 / σ) := by rfl

@[simp, grind =]
theorem triangularSqKernel_apply {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x y : E) :
    triangularSqKernel σ x y = max 0 (1 - ‖x - y‖ ^ 2 / σ) := by rfl

/-- Refutation of `triangularSqKernel σ`: for every `σ > 0`, it fails positive semidefiniteness
on the compact interval `Set.Icc 0 (Real.sqrt σ)`. -/
theorem not_posSemidef_triangularSqKernel {σ : ℝ} (hσ : 0 < σ) :
    ¬ Matrix.PosSemidef (fun x y : Set.Icc (0 : ℝ) (Real.sqrt σ) ↦
      triangularSqKernel σ (x : ℝ) (y : ℝ)) := by
  intro hpsd
  have hs_nn : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
  let p0 : Set.Icc (0 : ℝ) (Real.sqrt σ) := ⟨0, le_rfl, hs_nn⟩
  let p1 : Set.Icc (0 : ℝ) (Real.sqrt σ) := ⟨Real.sqrt σ / 2, by linarith, by linarith⟩
  let p2 : Set.Icc (0 : ℝ) (Real.sqrt σ) := ⟨Real.sqrt σ, hs_nn, le_rfl⟩
  have hsum := (TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mp hpsd).2
    ![p0, p1, p2] ![2, -3, 2]
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  let g : ℝ → ℝ := fun d ↦ max 0 (1 - d ^ 2 / σ)
  have hker (a b : ℝ) : triangularSqKernel σ a b = g (a - b) := by
    rw [triangularSqKernel_apply, Real.norm_eq_abs, sq_abs]
  have hg_neg (d : ℝ) : g (-d) = g d := by simp [g]
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g (Real.sqrt σ / 2) = 3 / 4 := by
    dsimp only [g]; rw [div_pow, hsq]; field_simp [hσ.ne']; norm_num
  have hg2 : g (Real.sqrt σ) = 0 := by dsimp only [g]; rw [hsq, div_self hσ.ne', sub_self, max_self]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, star_trivial, p0, p1, p2, hker, sub_self, zero_sub,
    sub_zero, show Real.sqrt σ / 2 - Real.sqrt σ = -(Real.sqrt σ / 2) by ring,
    show Real.sqrt σ - Real.sqrt σ / 2 = Real.sqrt σ / 2 by ring,
    hg_neg, hg0, hg1, hg2] at hsum
  linarith

/-- One-dimensional triangular kernel `triangularKernel1D σ x y = max 0 (1 - |x - y| / σ)`. -/
def triangularKernel1D (σ x y : ℝ) : ℝ := max 0 (1 - |x - y| / σ)

/-- Unfolding formula for `triangularKernel1D`. -/
theorem triangularKernel1D_def (σ x y : ℝ) :
    triangularKernel1D σ x y = max 0 (1 - |x - y| / σ) := by rfl

@[simp, grind =]
theorem triangularKernel1D_apply (σ x y : ℝ) :
    triangularKernel1D σ x y = max 0 (1 - |x - y| / σ) := by rfl

/-- The one-dimensional triangular kernel `triangularKernel1D σ` is positive semidefinite on `ℝ`
for every `σ > 0` via an `L²(ℝ)` interval-indicator overlap inner product. -/
theorem posSemidef_triangularKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (triangularKernel1D σ) := by
  let f : ℝ → ℝ → ℝ := fun x ↦ Set.indicator (Set.Ico x (x + σ)) (fun _ ↦ (Real.sqrt σ)⁻¹)
  have hmem : ∀ x : ℝ, MemLp (f x) 2 (volume : Measure ℝ) := fun x ↦ by
    rw [memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet]
    have _ : IsFiniteMeasure (volume.restrict (Set.Ico x (x + σ))) := ⟨by simp⟩
    exact memLp_const _
  refine TauCeti.posSemidef_of_inner_eq (Φ₀ := fun x : ℝ ↦ (hmem x).toLp (f x)) fun x y ↦ ?_
  rw [L2.inner_def]
  have hint : (∫ t : ℝ, ⟪(hmem x).toLp (f x) t, (hmem y).toLp (f y) t⟫_ℝ ∂volume) =
      ∫ t : ℝ, f x t * f y t ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [(hmem x).coeFn_toLp, (hmem y).coeFn_toLp] with t htx hty
    rw [htx, hty, RCLike.inner_apply, conj_trivial, mul_comm]
  have hprod : (fun t : ℝ ↦ f x t * f y t) =
      Set.indicator (Set.Ico (max x y) (min (x + σ) (y + σ))) (fun _ ↦ σ⁻¹) := by
    ext t; rw [← Set.Ico_inter_Ico]
    simp only [f, Set.indicator_apply, Set.mem_inter_iff]
    split_ifs with htx hty hboth <;> simp_all [← mul_inv, Real.mul_self_sqrt hσ.le]
  rw [hint, hprod, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico]
  have hdiff : min (x + σ) (y + σ) - max x y = σ - |x - y| := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left (by linarith), max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    · rw [min_eq_right (by linarith), max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]; ring
  rw [hdiff, mul_comm, mul_max_of_nonneg _ _ (inv_nonneg.mpr hσ.le), mul_zero,
    triangularKernel1D, max_comm 0]
  congr 1; field_simp [hσ.ne']

/-- Locally periodic kernel
`σ ^ 2 * exp(-2 * sin(π * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) * exp(-‖x - y‖ ^ 2 / (2 * ℓ ^ 2))`. -/
def locallyPeriodicKernel {E : Type*} [SeminormedAddCommGroup E] (σ ℓ p : ℝ) (x y : E) : ℝ :=
  σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
    Real.exp (-‖x - y‖ ^ 2 / (2 * ℓ ^ 2))

/-- Unfolding formula for `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_def {E : Type*} [SeminormedAddCommGroup E] (σ ℓ p : ℝ)
    (x y : E) : locallyPeriodicKernel σ ℓ p x y =
      σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * ℓ ^ 2)) := by rfl

@[simp, grind =]
theorem locallyPeriodicKernel_apply {E : Type*} [SeminormedAddCommGroup E] (σ ℓ p : ℝ)
    (x y : E) : locallyPeriodicKernel σ ℓ p x y =
      σ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * ℓ ^ 2)) := by rfl

/-- Joint continuity of `locallyPeriodicKernel σ ℓ p`. -/
theorem continuous_locallyPeriodicKernel {E : Type*} [SeminormedAddCommGroup E] (σ ℓ p : ℝ) :
    Continuous (Function.uncurry (locallyPeriodicKernel (E := E) σ ℓ p)) := by
  have hd : Continuous fun q : E × E ↦ ‖q.1 - q.2‖ := (continuous_fst.sub continuous_snd).norm
  have hper : Continuous fun q : E × E ↦
      Real.exp (-2 * Real.sin (Real.pi * ‖q.1 - q.2‖ / p) ^ 2 / ℓ ^ 2) :=
    Real.continuous_exp.comp ((continuous_const.mul ((Real.continuous_sin.comp
      ((continuous_const.mul hd).div_const p)).pow 2)).div_const (ℓ ^ 2))
  have henv : Continuous fun q : E × E ↦ Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * ℓ ^ 2)) :=
    Real.continuous_exp.comp ((hd.pow 2).neg.div_const (2 * ℓ ^ 2))
  exact (continuous_const.mul hper).mul henv

private lemma sin_mul_abs_sq (a u : ℝ) : Real.sin (a * |u|) ^ 2 = Real.sin (a * u) ^ 2 := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu, mul_neg, Real.sin_neg, neg_sq]

/-- In dimension `1`, `locallyPeriodicKernel σ ℓ p` is positive semidefinite on `ℝ` for all
parameters `σ, ℓ, p : ℝ` via circular pullback and Hadamard product of Gaussian kernels. -/
theorem posSemidef_locallyPeriodicKernel_real (σ ℓ p : ℝ) :
    Matrix.PosSemidef (locallyPeriodicKernel (E := ℝ) σ ℓ p) := by
  let a : ℝ := Real.pi / p
  let s : ℝ := Real.sqrt 2 * ℓ
  let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[Real.cos (2 * a * x), Real.sin (2 * a * x)]
  have hs_sq : s ^ 2 = 2 * ℓ ^ 2 := by dsimp only [s]; rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hnorm_Φ (x y : ℝ) : ‖Φ x - Φ y‖ ^ 2 = 4 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Φ, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq (2 * a * x)
    have h2 := Real.cos_sq_add_sin_sq (2 * a * y)
    have h3 : Real.cos (2 * (a * (x - y))) =
        Real.cos (2 * a * x) * Real.cos (2 * a * y) +
          Real.sin (2 * a * x) * Real.sin (2 * a * y) := by
      rw [show 2 * (a * (x - y)) = 2 * a * x - 2 * a * y by ring, Real.cos_sub]
    have h4 := Real.cos_two_mul' (a * (x - y))
    have h5 := Real.cos_sq_add_sin_sq (a * (x - y))
    have habs : Real.sin (Real.pi * |x - y| / p) ^ 2 = Real.sin (a * (x - y)) ^ 2 := by
      rw [show Real.pi * |x - y| / p = a * |x - y| by dsimp only [a]; ring]
      exact sin_mul_abs_sq a (x - y)
    rw [habs]; linarith
  let G₂ : Matrix (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ := gaussianKernel s
  let G₁ : Matrix ℝ ℝ ℝ := gaussianKernel s
  have hpsd : (σ ^ 2 • (G₂.submatrix Φ Φ).hadamard G₁).PosSemidef :=
    (((posSemidef_gaussianKernel s).submatrix Φ).hadamard
      (posSemidef_gaussianKernel (E := ℝ) s)).smul (sq_nonneg σ)
  have heq : σ ^ 2 • (G₂.submatrix Φ Φ).hadamard G₁ = locallyPeriodicKernel (E := ℝ) σ ℓ p := by
    ext x y
    rw [Matrix.smul_apply, Matrix.hadamard_apply, Matrix.submatrix_apply, smul_eq_mul]
    dsimp only [G₂, G₁]
    rw [gaussianKernel_apply, gaussianKernel_apply, hnorm_Φ x y, hs_sq, locallyPeriodicKernel_apply]
    have hexp : -(4 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2) / (2 * ℓ ^ 2) =
        -2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2 := by
      rw [show -(4 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2) =
        2 * (-2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2) by ring]
      exact mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)
    rw [hexp]; ring
  exact heq ▸ hpsd

private lemma norm_finTwo_eq {u : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hsq : u 0 ^ 2 + u 1 ^ 2 = r ^ 2) : ‖u‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg u), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; rw [hsq, Real.sqrt_sq hr]

private lemma norm_finTwo_sub_eq {u w : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2 = r ^ 2) : ‖u - w‖ = r :=
  norm_finTwo_eq hr (by simpa only [WithLp.ofLp_sub, Pi.sub_apply] using hsq)

/-- Refutation of the multidimensional isotropic locally periodic kernel on the compact closed unit
disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with `σ = 1`, `ℓ = √2`, `p = 1`. -/
theorem not_posSemidef_locallyPeriodicKernel_finTwo :
    ¬ Matrix.PosSemidef (fun x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      locallyPeriodicKernel 1 (Real.sqrt 2) 1 (x : EuclideanSpace ℝ (Fin 2))
        (y : EuclideanSpace ℝ (Fin 2))) := by
  intro hpsd
  let E2 := EuclideanSpace ℝ (Fin 2)
  let v1 : E2 := !₂[1, 0]
  let v2 : E2 := !₂[-1 / 2, Real.sqrt 3 / 2]
  let v3 : E2 := !₂[-1 / 2, -Real.sqrt 3 / 2]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hv1 : ‖v1‖ = 1 := norm_finTwo_eq zero_le_one (by simp [v1])
  have hv2 : ‖v2‖ = 1 := norm_finTwo_eq zero_le_one (by simp [v2]; nlinarith [hsq3])
  have hv3 : ‖v3‖ = 1 := norm_finTwo_eq zero_le_one (by simp [v3]; nlinarith [hsq3])
  let p0 : Metric.closedBall (0 : E2) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let p1 : Metric.closedBall (0 : E2) 1 := ⟨v1, by simp [Metric.mem_closedBall, hv1]⟩
  let p2 : Metric.closedBall (0 : E2) 1 := ⟨v2, by simp [Metric.mem_closedBall, hv2]⟩
  let p3 : Metric.closedBall (0 : E2) 1 := ⟨v3, by simp [Metric.mem_closedBall, hv3]⟩
  let g : ℝ → ℝ := fun r ↦
    1 ^ 2 * Real.exp (-2 * Real.sin (Real.pi * r / 1) ^ 2 / Real.sqrt 2 ^ 2) *
      Real.exp (-r ^ 2 / (2 * Real.sqrt 2 ^ 2))
  have hker_eq (u w : E2) : locallyPeriodicKernel 1 (Real.sqrt 2) 1 u w = g ‖u - w‖ := rfl
  have hd12 : ‖v1 - v2‖ = Real.sqrt 3 :=
    norm_finTwo_sub_eq (Real.sqrt_nonneg 3) (by simp [v1, v2]; nlinarith [hsq3])
  have hd13 : ‖v1 - v3‖ = Real.sqrt 3 :=
    norm_finTwo_sub_eq (Real.sqrt_nonneg 3) (by simp [v1, v3]; nlinarith [hsq3])
  have hd23 : ‖v2 - v3‖ = Real.sqrt 3 :=
    norm_finTwo_sub_eq (Real.sqrt_nonneg 3) (by simp [v2, v3]; nlinarith [hsq3])
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : 49 / 64 ≤ g 1 := by
    have hg1_eq : g 1 = Real.exp (-1 / 8) ^ 2 := by
      dsimp only [g]; rw [hsq2, mul_one, div_one, Real.sin_pi, ← Real.exp_nat_mul]; norm_num
    rw [hg1_eq, show (49 / 64 : ℝ) = (7 / 8 : ℝ) ^ 2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]) 2
  have hgs3 : g (Real.sqrt 3) < 1024 / 3125 := by
    have hs3_lo : 5 / 3 < Real.sqrt 3 := by nlinarith [hsq3, Real.sqrt_nonneg 3]
    have hs3_hi : Real.sqrt 3 < 7 / 4 := by nlinarith [hsq3, Real.sqrt_nonneg 3]
    set φ : ℝ := 2 * Real.pi - Real.pi * Real.sqrt 3
    have hsin_lt : Real.sqrt 2 / 2 < Real.sin φ := by
      rw [← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, hs3_hi], by nlinarith [Real.pi_pos, hs3_lo]⟩
        (by nlinarith [Real.pi_pos, hs3_hi])
    have hsin_sq : 1 / 2 < Real.sin (Real.pi * Real.sqrt 3) ^ 2 := by
      have hφ_sin : Real.sin φ ^ 2 = Real.sin (Real.pi * Real.sqrt 3) ^ 2 := by
        dsimp only [φ]; rw [Real.sin_two_pi_sub, neg_sq]
      rw [← hφ_sin, show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by nlinarith [hsq2]]
      exact pow_lt_pow_left₀ hsin_lt (by positivity) (by decide)
    have hg_lt_exp : g (Real.sqrt 3) < Real.exp (-5 / 4) := by
      dsimp only [g]; rw [one_pow, one_mul, div_one, hsq2, hsq3, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr (by linarith)
    have he5 : (3125 / 1024 : ℝ) ≤ Real.exp (5 / 4) := by
      rw [show (5 / 4 : ℝ) = (5 : ℕ) * (1 / 4 : ℝ) by norm_num, Real.exp_nat_mul,
        show (3125 / 1024 : ℝ) = (5 / 4 : ℝ) ^ 5 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]) 5
    refine hg_lt_exp.trans_le ?_
    rw [show (-5 / 4 : ℝ) = -(5 / 4 : ℝ) by norm_num, Real.exp_neg,
      show (1024 / 3125 : ℝ) = (3125 / 1024 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) he5
  have hsum := (TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mp hpsd).2
    ![p0, p1, p2, p3] ![-9, 4, 4, 4]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, star_trivial,
    p0, p1, p2, p3, hker_eq, sub_self, zero_sub, sub_zero, norm_zero, norm_neg,
    norm_sub_rev v2 v1, norm_sub_rev v3 v1, norm_sub_rev v3 v2,
    hv1, hv2, hv3, hd12, hd13, hd23, hg0] at hsum
  linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `polyKernel 1 1 2`. -/
theorem polyKernel_finTwo_witness :
    let H := Matrix.PosSemidef.KolmogorovSpace
      (posSemidef_polyKernel (E := EuclideanSpace ℝ (Fin 2)) zero_le_one zero_le_one 2)
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Nontrivial H ∧ kerFun H e₀ 1 ≠ kerFun H e₁ 1 ∧
      ⟪kerFun H e₀ 1, kerFun H e₁ 1⟫_ℝ = 1 ∧ ⟪kerFun H e₁ 1, kerFun H e₁ 1⟫_ℝ = 4 ∧
      |kerFun H e₀ 1 e₁ - kerFun H e₁ 1 e₁| ≤
        ‖kerFun H e₀ 1 - kerFun H e₁ 1‖ * Real.sqrt (kernel H e₁ e₁ 1) := by
  let hpsd := posSemidef_polyKernel (E := EuclideanSpace ℝ (Fin 2)) zero_le_one zero_le_one 2
  let H := Matrix.PosSemidef.KolmogorovSpace hpsd
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hi01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have hi11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  have hk01 : ⟪kerFun H e₀ 1, kerFun H e₁ 1⟫_ℝ = 1 := by
    rw [inner_kerFun_one, thm1_forward hpsd e₀ e₁, polyKernel_apply, hi01]; norm_num
  have hk11 : ⟪kerFun H e₁ 1, kerFun H e₁ 1⟫_ℝ = 4 := by
    rw [inner_kerFun_one, thm1_forward hpsd e₁ e₁, polyKernel_apply, hi11]; norm_num
  have hne : kerFun H e₀ 1 ≠ kerFun H e₁ 1 := fun heq ↦ by
    have hval := congrArg (fun f : H ↦ ⟪f, kerFun H e₁ 1⟫_ℝ) heq; linarith
  exact ⟨⟨⟨kerFun H e₀ 1, kerFun H e₁ 1, hne⟩⟩, hne, hk01, hk11,
    abs_sub_le_norm_sub_mul_sqrt_kernel (kerFun H e₀ 1) (kerFun H e₁ 1) e₁⟩

end ConcreteKernels

/-! ### 2. Rank-One Product Kernels and the 1D Singular Koopman Kernel -/

section RankOneAndSingular

/-- Rank-one product kernel `rankOneKernel ξ x y = ξ x * starRingEnd 𝕜 (ξ y)`. -/
def rankOneKernel {X 𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] (ξ : X → 𝕜) (x y : X) : 𝕜 :=
  ξ x * starRingEnd 𝕜 (ξ y)

/-- Unfolding formula for `rankOneKernel`. -/
theorem rankOneKernel_def {X 𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] (ξ : X → 𝕜) (x y : X) :
    rankOneKernel ξ x y = ξ x * starRingEnd 𝕜 (ξ y) := by rfl

@[simp, grind =]
theorem rankOneKernel_apply {X 𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] (ξ : X → 𝕜) (x y : X) :
    rankOneKernel ξ x y = ξ x * starRingEnd 𝕜 (ξ y) := by rfl

/-- Any rank-one product kernel `rankOneKernel ξ` is positive semidefinite. -/
theorem posSemidef_rankOneKernel {X 𝕜 : Type*} [RCLike 𝕜] (ξ : X → 𝕜) :
    Matrix.PosSemidef (rankOneKernel ξ) := by
  have heq : (fun x y : X ↦ star (starRingEnd 𝕜 (ξ x)) * starRingEnd 𝕜 (ξ y)) =
      rankOneKernel ξ := by
    ext x y
    rw [RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, rankOneKernel_apply]
  exact heq ▸ TauCeti.posSemidef_rankOne fun x ↦ starRingEnd 𝕜 (ξ x)

/-- If `ξ : X → 𝕜` is continuous, then `rankOneKernel ξ` is jointly continuous on `X × X`. -/
theorem continuous_rankOneKernel {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]
    {ξ : X → 𝕜} (hξ : Continuous ξ) : Continuous (Function.uncurry (rankOneKernel ξ)) :=
  (hξ.comp continuous_fst).mul (RCLike.continuous_conj.comp (hξ.comp continuous_snd))

/-- Realizing `rankOneKernel ξ` via `MulSpace ξ H` applied to the constant-`1` scalar RKHS. -/
theorem kernel_mulSpace_const_one {X 𝕜 : Type*} [RCLike 𝕜] (ξ : X → 𝕜) (x y : X) :
    kernel (MulSpace ξ (Matrix.PosSemidef.KolmogorovSpace
      (posSemidef_constKernel (X := X) (𝕜 := 𝕜) zero_le_one))) x y 1 = rankOneKernel ξ x y := by
  let H₀ := Matrix.PosSemidef.KolmogorovSpace
    (posSemidef_constKernel (X := X) (𝕜 := 𝕜) zero_le_one)
  rw [kernel_mulSpace (H := H₀) ξ x y]
  have hk0 : kernel H₀ x y 1 = (1 : 𝕜) :=
    thm1_forward (posSemidef_constKernel (X := X) (𝕜 := 𝕜) zero_le_one) x y
  simp [hk0, rankOneKernel_apply]

/-- Singular 1D Koopman eigenfunction feature map `x ↦ x / √(1 - x ^ 2)` on
`Set.Ioo (-1 : ℝ) 1`. -/
def singularFeature (x : Set.Ioo (-1 : ℝ) 1) : ℝ := (x : ℝ) / Real.sqrt (1 - (x : ℝ) ^ 2)

/-- Unfolding formula for `singularFeature`. -/
theorem singularFeature_def (x : Set.Ioo (-1 : ℝ) 1) :
    singularFeature x = (x : ℝ) / Real.sqrt (1 - (x : ℝ) ^ 2) := by rfl

private lemma one_sub_sq_pos_of_mem_Ioo (x : Set.Ioo (-1 : ℝ) 1) : 0 < 1 - (x : ℝ) ^ 2 := by
  nlinarith [x.2.1, x.2.2]

/-- Continuity of `singularFeature` on `Set.Ioo (-1 : ℝ) 1`. -/
theorem continuous_singularFeature : Continuous singularFeature :=
  Continuous.div continuous_subtype_val ((continuous_const.sub (continuous_subtype_val.pow 2)).sqrt)
    fun x ↦ (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo x)).ne'

/-- Analytic 1D singular kernel `k(x, y) = x * y / √((1 - x ^ 2) * (1 - y ^ 2))` on
`Set.Ioo (-1 : ℝ) 1`. -/
def singularKernel (x y : Set.Ioo (-1 : ℝ) 1) : ℝ :=
  (x : ℝ) * (y : ℝ) / Real.sqrt ((1 - (x : ℝ) ^ 2) * (1 - (y : ℝ) ^ 2))

/-- Unfolding formula for `singularKernel`. -/
theorem singularKernel_def (x y : Set.Ioo (-1 : ℝ) 1) :
    singularKernel x y =
      (x : ℝ) * (y : ℝ) / Real.sqrt ((1 - (x : ℝ) ^ 2) * (1 - (y : ℝ) ^ 2)) := by rfl

/-- Factorization of `singularKernel` as the rank-one product kernel of `singularFeature`. -/
theorem singularKernel_eq_rankOneKernel : singularKernel = rankOneKernel singularFeature := by
  ext x y
  rw [singularKernel_def, rankOneKernel_apply, starRingEnd_apply, star_trivial,
    singularFeature_def, singularFeature_def,
    Real.sqrt_mul (one_sub_sq_pos_of_mem_Ioo x).le, div_mul_div_comm]

/-- The 1D singular kernel `singularKernel` is positive semidefinite on `Set.Ioo (-1 : ℝ) 1`. -/
theorem posSemidef_singularKernel : Matrix.PosSemidef singularKernel :=
  singularKernel_eq_rankOneKernel ▸ posSemidef_rankOneKernel singularFeature

/-- Joint continuity of `singularKernel` on `Set.Ioo (-1 : ℝ) 1 × Set.Ioo (-1 : ℝ) 1`. -/
theorem continuous_singularKernel : Continuous (Function.uncurry singularKernel) :=
  singularKernel_eq_rankOneKernel ▸ continuous_rankOneKernel continuous_singularFeature

/-- The singular Koopman eigenfunction `singularFeature` lies in the Kolmogorov RKHS of
`singularKernel` with unit norm `‖φ‖ = 1`. -/
theorem singularFeature_mem_kolmogorovSpace :
    ∃ φ : Matrix.PosSemidef.KolmogorovSpace posSemidef_singularKernel,
      (∀ x : Set.Ioo (-1 : ℝ) 1, φ x = singularFeature x) ∧ ‖φ‖ = 1 := by
  let H := Matrix.PosSemidef.KolmogorovSpace posSemidef_singularKernel
  let x₀ : Set.Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hx₀_ne : singularFeature x₀ ≠ 0 := by
    rw [singularFeature_def]
    exact div_ne_zero (by norm_num [x₀]) (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo x₀)).ne'
  refine ⟨(singularFeature x₀)⁻¹ • kerFun H x₀ 1, fun x ↦ ?_, ?_⟩
  · rw [coe_smul, Pi.smul_apply, smul_eq_mul, kerFun_apply,
      thm1_forward posSemidef_singularKernel x x₀, singularKernel_eq_rankOneKernel,
      rankOneKernel_apply, starRingEnd_apply, star_trivial, mul_comm (singularFeature x),
      ← mul_assoc, inv_mul_cancel₀ hx₀_ne, one_mul]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have hker_norm : ‖kerFun H x₀ 1‖ = |singularFeature x₀| := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℝ),
        inner_kerFun_one, thm1_forward posSemidef_singularKernel x₀ x₀,
        singularKernel_eq_rankOneKernel, rankOneKernel_apply, starRingEnd_apply, star_trivial,
        RCLike.re_to_real, ← sq, Real.sqrt_sq_eq_abs]
    rw [hker_norm, inv_mul_cancel₀ (abs_ne_zero.mpr hx₀_ne)]

/-- Non-vacuity witness on `Set.Ioo (-1 : ℝ) 1` for the 1D singular kernel `singularKernel`. -/
theorem singularKernel_witness :
    let H := Matrix.PosSemidef.KolmogorovSpace posSemidef_singularKernel
    Nontrivial H ∧
      kerFun H ⟨0, by norm_num, by norm_num⟩ 1 ≠ kerFun H ⟨1 / 2, by norm_num, by norm_num⟩ 1 ∧
      ∃ φ : H, ‖φ‖ = 1 ∧
        ⟪φ, kerFun H ⟨1 / 2, by norm_num, by norm_num⟩ 1⟫_ℝ =
          singularFeature ⟨1 / 2, by norm_num, by norm_num⟩ := by
  let H := Matrix.PosSemidef.KolmogorovSpace posSemidef_singularKernel
  let x₀ : Set.Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let x₁ : Set.Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hne : kerFun H x₀ 1 ≠ kerFun H x₁ 1 := fun heq ↦ by
    have hval := congrArg (fun f : H ↦ f x₁) heq
    rw [kerFun_apply, kerFun_apply, thm1_forward posSemidef_singularKernel x₁ x₀,
      thm1_forward posSemidef_singularKernel x₁ x₁] at hval
    have h0 : singularKernel x₁ x₀ = 0 := by simp [singularKernel_def, x₀]
    have h1 : singularKernel x₁ x₁ = 1 / 3 := by
      rw [singularKernel_def, Real.sqrt_mul_self (by norm_num [x₁])]; norm_num [x₁]
    linarith
  obtain ⟨φ, hφ_val, hφ_norm⟩ := singularFeature_mem_kolmogorovSpace
  refine ⟨⟨⟨kerFun H x₀ 1, kerFun H x₁ 1, hne⟩⟩, hne, φ, hφ_norm, ?_⟩
  change ⟪φ, kerFun H x₁ 1⟫_ℝ = singularFeature x₁
  rw [inner_kerFun, RCLike.inner_apply, one_mul, starRingEnd_apply, star_trivial, hφ_val x₁]

end RankOneAndSingular

/-! ### 3. Multiple Kernel Learning Convex Combinations and Sparsification Thresholding -/

section MKL

/-- Multiple kernel learning convex/conic combination `mklKernel β K x y = ∑ ℓ, β ℓ * K ℓ x y`. -/
def mklKernel {ι X : Type*} [Fintype ι] (β : ι → ℝ) (K : ι → X → X → ℝ) (x y : X) : ℝ :=
  ∑ ℓ : ι, β ℓ * K ℓ x y

/-- Unfolding formula for `mklKernel`. -/
theorem mklKernel_def {ι X : Type*} [Fintype ι] (β : ι → ℝ) (K : ι → X → X → ℝ) (x y : X) :
    mklKernel β K x y = ∑ ℓ : ι, β ℓ * K ℓ x y := by rfl

@[simp, grind =]
theorem mklKernel_apply {ι X : Type*} [Fintype ι] (β : ι → ℝ) (K : ι → X → X → ℝ) (x y : X) :
    mklKernel β K x y = ∑ ℓ : ι, β ℓ * K ℓ x y := by rfl

/-- Nonnegative linear combinations of positive-semidefinite kernels are positive semidefinite. -/
theorem posSemidef_mklKernel {ι X : Type*} [Fintype ι] {β : ι → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ)
    {K : ι → X → X → ℝ} (hK : ∀ ℓ, Matrix.PosSemidef (K ℓ)) :
    Matrix.PosSemidef (mklKernel β K) := by
  have heq : (∑ ℓ : ι, β ℓ • K ℓ) = mklKernel β K := by
    ext x y; simp [Finset.sum_apply, smul_eq_mul, mklKernel_apply]
  exact heq ▸ Matrix.posSemidef_sum Finset.univ fun ℓ _ ↦ (hK ℓ).smul (hβ ℓ)

/-- Joint continuity of `mklKernel β K` when each constituent kernel `K ℓ` is jointly continuous. -/
theorem continuous_mklKernel {ι X : Type*} [Fintype ι] [TopologicalSpace X] (β : ι → ℝ)
    {K : ι → X → X → ℝ} (hKc : ∀ ℓ, Continuous (Function.uncurry (K ℓ))) :
    Continuous (Function.uncurry (mklKernel β K)) := by
  change Continuous fun p : X × X ↦ ∑ ℓ : ι, β ℓ * Function.uncurry (K ℓ) p; fun_prop

/-- MKL combination of continuous base kernels `K : ι → C(X × X, ℝ)` bundled in `C(X × X, ℝ)`. -/
def mklContinuousKernel {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (β : ι → ℝ) (K : ι → C(X × X, ℝ)) : C(X × X, ℝ) where
  toFun p := mklKernel β (fun ℓ x y ↦ K ℓ (x, y)) p.1 p.2
  continuous_toFun :=
    continuous_mklKernel β (K := fun ℓ x y ↦ K ℓ (x, y)) fun ℓ ↦ (K ℓ).continuous

@[simp, grind =]
theorem mklContinuousKernel_apply {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (β : ι → ℝ) (K : ι → C(X × X, ℝ)) (p : X × X) :
    mklContinuousKernel β K p = ∑ ℓ : ι, β ℓ * K ℓ p := by rfl

/-- Under simplex weights `0 ≤ β ℓ` and `∑ ℓ, β ℓ = 1`, `∀ ℓ, K ℓ x x ≤ C` implies
`mklKernel β K x x ≤ C`. -/
theorem mklKernel_diag_le_of_sum_eq_one {ι X : Type*} [Fintype ι] {β : ι → ℝ}
    (hβ : ∀ ℓ, 0 ≤ β ℓ) (hsum : ∑ ℓ : ι, β ℓ = 1) {K : ι → X → X → ℝ} {C : ℝ}
    (x : X) (hdiag : ∀ ℓ, K ℓ x x ≤ C) : mklKernel β K x x ≤ C := by
  calc mklKernel β K x x = ∑ ℓ : ι, β ℓ * K ℓ x x := mklKernel_apply β K x x
    _ ≤ ∑ ℓ : ι, β ℓ * C := Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hdiag ℓ) (hβ ℓ)
    _ = (∑ ℓ : ι, β ℓ) * C := (Finset.sum_mul Finset.univ β C).symm
    _ = C := by rw [hsum, one_mul]

/-- Hard-thresholding operator `mklHardThreshold τ β ℓ = if τ ≤ β ℓ then β ℓ else 0`. -/
def mklHardThreshold {ι : Type*} (τ : ℝ) (β : ι → ℝ) (ℓ : ι) : ℝ :=
  if τ ≤ β ℓ then β ℓ else 0

/-- Unfolding formula for `mklHardThreshold`. -/
theorem mklHardThreshold_def {ι : Type*} (τ : ℝ) (β : ι → ℝ) (ℓ : ι) :
    mklHardThreshold τ β ℓ = if τ ≤ β ℓ then β ℓ else 0 := by rfl

@[simp, grind =]
theorem mklHardThreshold_apply {ι : Type*} (τ : ℝ) (β : ι → ℝ) (ℓ : ι) :
    mklHardThreshold τ β ℓ = if τ ≤ β ℓ then β ℓ else 0 := by rfl

/-- Hard thresholding preserves weight nonnegativity (`0 ≤ mklHardThreshold τ β ℓ`). -/
theorem mklHardThreshold_nonneg {ι : Type*} (τ : ℝ) {β : ι → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) (ℓ : ι) :
    0 ≤ mklHardThreshold τ β ℓ := by
  rw [mklHardThreshold_apply]
  split_ifs
  · exact hβ ℓ
  · exact le_rfl

/-- Hard thresholding of nonnegative MKL weights preserves positive semidefiniteness. -/
theorem posSemidef_mklKernel_mklHardThreshold {ι X : Type*} [Fintype ι] (τ : ℝ) {β : ι → ℝ}
    (hβ : ∀ ℓ, 0 ≤ β ℓ) {K : ι → X → X → ℝ} (hK : ∀ ℓ, Matrix.PosSemidef (K ℓ)) :
    Matrix.PosSemidef (mklKernel (mklHardThreshold τ β) K) :=
  posSemidef_mklKernel (mklHardThreshold_nonneg τ hβ) hK

/-- Uniform-weight annihilation under hard thresholding: for `0 < L` and `(L : ℝ)⁻¹ < τ` (such as
`L = 11`, `τ = 1 / 10`), `mklHardThreshold τ (fun _ : Fin L ↦ (L : ℝ)⁻¹) = 0`. -/
theorem mklHardThreshold_uniform_eq_zero {L : ℕ} (hL : 0 < L) {τ : ℝ} (hτ : (L : ℝ)⁻¹ < τ) :
    mklHardThreshold τ (fun _ : Fin L ↦ (L : ℝ)⁻¹) = 0 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  ext ℓ
  rw [mklHardThreshold_apply, Pi.zero_apply]
  split_ifs with h
  · linarith [inv_pos.mpr hL_pos]
  · rfl

/-- Simplex maximum bound: any weights `β` on nonempty `ι` with `∑ ℓ, β ℓ = 1` satisfy
`(Fintype.card ι : ℝ)⁻¹ ≤ β ℓ` for some `ℓ : ι`. -/
theorem exists_card_inv_le_of_sum_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {β : ι → ℝ}
    (hsum : ∑ ℓ : ι, β ℓ = 1) : ∃ ℓ : ι, (Fintype.card ι : ℝ)⁻¹ ≤ β ℓ := by
  by_contra! hlt
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ℓ _ ↦ hlt ℓ
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    at hsum_lt
  exact lt_irrefl 1 hsum_lt

/-- Any threshold `τ ≤ (Fintype.card ι : ℝ)⁻¹` on simplex weights `∑ ℓ, β ℓ = 1` over a nonempty
finite index set retains at least one strictly positive pruned weight. -/
theorem exists_mklHardThreshold_pos_of_sum_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ : ℝ} {β : ι → ℝ} (hsum : ∑ ℓ : ι, β ℓ = 1) (hτ : τ ≤ (Fintype.card ι : ℝ)⁻¹) :
    ∃ ℓ : ι, 0 < mklHardThreshold τ β ℓ := by
  obtain ⟨ℓ, hℓ⟩ := exists_card_inv_le_of_sum_eq_one hsum
  have hpos : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨ℓ, ?_⟩
  rw [mklHardThreshold_apply]
  split_ifs with h
  · exact hpos.trans_le hℓ
  · exact absurd (hτ.trans hℓ) h

/-- Non-vacuity witness for MKL convex-simplex combination on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mklKernel_finTwo_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let β : Fin 4 → ℝ := fun _ ↦ 1 / 4
    let K : Fin 4 → E → E → ℝ :=
      ![constKernel 1, linearKernel, polyKernel 1 1 2, gaussianKernel 1]
    ∃ hpsd : Matrix.PosSemidef (mklKernel β K),
      Continuous (Function.uncurry (mklKernel β K)) ∧
      Nontrivial (Matrix.PosSemidef.KolmogorovSpace hpsd) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let β : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let K : Fin 4 → E → E → ℝ :=
    ![constKernel 1, linearKernel, polyKernel 1 1 2, gaussianKernel 1]
  have hβ : ∀ ℓ, 0 ≤ β ℓ := fun _ ↦ by norm_num
  have hK : ∀ ℓ, Matrix.PosSemidef (K ℓ) := fun ℓ ↦ by
    fin_cases ℓ
    · exact posSemidef_constKernel zero_le_one
    · exact posSemidef_linearKernel
    · exact posSemidef_polyKernel zero_le_one zero_le_one 2
    · exact posSemidef_gaussianKernel 1
  have hKc : ∀ ℓ, Continuous (Function.uncurry (K ℓ)) := fun ℓ ↦ by
    fin_cases ℓ
    · exact continuous_constKernel 1
    · exact continuous_linearKernel
    · exact continuous_polyKernel 1 1 2
    · exact continuous_gaussianKernel 1
  let hpsd := posSemidef_mklKernel hβ hK
  let H := Matrix.PosSemidef.KolmogorovSpace hpsd
  let e₀ : E := !₂[0, 0]
  let e₁ : E := !₂[1, 0]
  have hne : kerFun H e₀ 1 ≠ kerFun H e₁ 1 := fun heq ↦ by
    have hval := congrArg (fun f : H ↦ f e₁) heq
    rw [kerFun_apply, kerFun_apply, thm1_forward hpsd e₁ e₀, thm1_forward hpsd e₁ e₁,
      mklKernel_apply, mklKernel_apply] at hval
    have hi10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
    have hi11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
    have hn10 : ‖e₁ - e₀‖ = 1 := norm_finTwo_sub_eq zero_le_one (by simp [e₀, e₁])
    simp only [Fin.sum_univ_four, β, K, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      constKernel_apply, linearKernel_apply, polyKernel_apply, gaussianKernel_apply,
      hi10, hi11, hn10, sub_self, norm_zero] at hval
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num at hval; linarith
  exact ⟨hpsd, continuous_mklKernel β hKc, ⟨⟨kerFun H e₀ 1, kerFun H e₁ 1, hne⟩⟩⟩

end MKL

end Papers.arxiv_2603_06872
