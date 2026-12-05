module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_11646.AnisotropicCharts
public import Papers.arxiv_2605_11646.TrigPoly

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Rotational Stationary Surfaces of the Dirichlet Energy and Axis Alignment

Rotational graph parametrizations `(r, θ) ↦ (r cos θ, r sin θ, u(r))` about the `z`-axis, the
exact radial CAMC ODE `u'' + u' / r = Λ / 2`, its general solution `c₁ log r + (Λ / 8) r² + c₂`
(including minimal logarithmic surfaces, horizontal planes, and the Wulff paraboloid
`z = x² + y²`), and vertical axis alignment for any non-minimal (`Λ ≠ 0`) CAMC surface of
revolution.

## Main declarations

- `rotGraphParam`, `rotGraphParam_def`, `rotGraphParam_apply_zero`, `rotGraphParam_apply_one`,
  `rotGraphParam_apply_two`.
- `dirichletAnisotropicMeanCurvature_rotGraphParam`,
  `dirichletAnisotropicMeanCurvature_rotGraphParam_eq_iff`.
- `rotGraphParam_ode_sol_iff`, `rotGraphParam_minimal_ode_sol_iff`,
  `isDirichletCAMCOn_rotGraphParam_log_quad`, `isDirichletCAMCOn_wulffParaboloid`.
- `RevolutionFoliation.isAxisParallelToZ_of_isDirichletCAMC_ne_zero`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 2 (Equation (11), rotational classification and Wulff
shape) and Section 5 (proof of Theorem 1.6 in the case `Λ ≠ 0`).
-/

public section

namespace Papers.arxiv_2605_11646

open Function InnerProductSpace Laplacian Matrix ParametricSurface Polynomial Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Rotational Graph Parametrization and Radial CAMC ODE -/

/-- **Rotational graph parametrization** `(r, θ) ↦ (r cos θ, r sin θ, u(r))` about the `z`-axis. -/
def rotGraphParam (u : ℝ → ℝ) : ℝ² → ℝ³ :=
  fun p ↦ toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), u (p 0)]

/-- Defining formula for `rotGraphParam`. -/
theorem rotGraphParam_def (u : ℝ → ℝ) :
    rotGraphParam u = fun p ↦ toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), u (p 0)] := by
  rfl

@[simp, grind =] theorem rotGraphParam_apply_zero (u : ℝ → ℝ) (p : ℝ²) :
    rotGraphParam u p 0 = p 0 * Real.cos (p 1) := by rfl

@[simp, grind =] theorem rotGraphParam_apply_one (u : ℝ → ℝ) (p : ℝ²) :
    rotGraphParam u p 1 = p 0 * Real.sin (p 1) := by rfl

@[simp, grind =] theorem rotGraphParam_apply_two (u : ℝ → ℝ) (p : ℝ²) :
    rotGraphParam u p 2 = u (p 0) := by rfl

private lemma inner_toLp_fin3 (u v : Fin 3 → ℝ) :
    inner ℝ (toLp 2 u : ℝ³) (toLp 2 v : ℝ³) = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma rotGraphParam_eq_sum (u : ℝ → ℝ) :
    rotGraphParam u = fun q ↦
      (q 0 * Real.cos (q 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (q 0 * Real.sin (q 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        u (q 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext q; ext k; fin_cases k <;> simp

private lemma contDiffAt_rotGraphParam {u : ℝ → ℝ} {r : ℝ} (hu : ContDiffAt ℝ 2 u r) (θ : ℝ) :
    ContDiffAt ℝ 2 (rotGraphParam u) (toLp 2 ![r, θ]) := by
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  rw [rotGraphParam_eq_sum]
  have hp₀ : P₀ (toLp 2 ![r, θ]) = r := by rfl
  have hu' : ContDiffAt ℝ 2 (fun q ↦ u (P₀ q)) (toLp 2 ![r, θ]) :=
    (hp₀ ▸ hu).comp _ P₀.contDiff.contDiffAt
  have hcos : ContDiffAt ℝ 2 (fun q ↦ Real.cos (P₁ q)) (toLp 2 ![r, θ]) :=
    (Real.contDiff_cos.comp P₁.contDiff).contDiffAt
  have hsin : ContDiffAt ℝ 2 (fun q ↦ Real.sin (P₁ q)) (toLp 2 ![r, θ]) :=
    (Real.contDiff_sin.comp P₁.contDiff).contDiffAt
  have hc0 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (toLp 2 ![r, θ]) := contDiffAt_const
  have hc1 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (toLp 2 ![r, θ]) := contDiffAt_const
  have hc2 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (toLp 2 ![r, θ]) := contDiffAt_const
  exact (((P₀.contDiff.contDiffAt.mul hcos).smul hc0).add
    ((P₀.contDiff.contDiffAt.mul hsin).smul hc1)).add (hu'.smul hc2)

private lemma hasFDerivAt_cos_proj1 (r θ : ℝ) :
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (fun q ↦ Real.cos (P₁ q)) ((-Real.sin θ) • P₁) (toLp 2 ![r, θ]) := by
  intro P₁
  have hp₁ : P₁ (toLp 2 ![r, θ]) = θ := by rfl
  exact ((hp₁ ▸ Real.hasDerivAt_cos θ).hasFDerivAt.comp _ P₁.hasFDerivAt).congr_fderiv
    (by ext v; simp [hp₁, mul_comm])

private lemma hasFDerivAt_sin_proj1 (r θ : ℝ) :
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (fun q ↦ Real.sin (P₁ q)) (Real.cos θ • P₁) (toLp 2 ![r, θ]) := by
  intro P₁
  have hp₁ : P₁ (toLp 2 ![r, θ]) = θ := by rfl
  exact ((hp₁ ▸ Real.hasDerivAt_sin θ).hasFDerivAt.comp _ P₁.hasFDerivAt).congr_fderiv
    (by ext v; simp [hp₁, mul_comm])

private lemma hasFDerivAt_rotGraphParam {u : ℝ → ℝ} {r : ℝ} (hu : DifferentiableAt ℝ u r)
    (θ : ℝ) :
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (rotGraphParam u)
      (P₀.smulRight (toLp 2 ![Real.cos θ, Real.sin θ, deriv u r]) +
        P₁.smulRight (toLp 2 ![-r * Real.sin θ, r * Real.cos θ, 0]))
      (toLp 2 ![r, θ]) := by
  intro P₀ P₁
  let p : ℝ² := toLp 2 ![r, θ]
  have hp₀ : P₀ p = r := by rfl
  have hp₁ : P₁ p = θ := by rfl
  rw [rotGraphParam_eq_sum]
  have hdu : HasFDerivAt (fun q ↦ u (P₀ q)) (deriv u r • P₀) p :=
    ((hp₀ ▸ hu.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀, mul_comm])
  have hcos := hasFDerivAt_cos_proj1 r θ
  have hsin := hasFDerivAt_sin_proj1 r θ
  refine ((((P₀.hasFDerivAt.fun_mul hcos).smul_const _).fun_add
    ((P₀.hasFDerivAt.fun_mul hsin).smul_const _)).fun_add (hdu.smul_const _)).congr_fderiv ?_
  ext v k; fin_cases k
  · simp [P₀, P₁]; ring
  · simp [P₀, P₁]; ring
  · simp; ring

private lemma paramTangent_rotGraphParam_zero {u : ℝ → ℝ} {r : ℝ} (hu : DifferentiableAt ℝ u r)
    (θ : ℝ) :
    paramTangent (rotGraphParam u) (toLp 2 ![r, θ]) 0 =
      toLp 2 ![Real.cos θ, Real.sin θ, deriv u r] := by
  rw [paramTangent_def, (hasFDerivAt_rotGraphParam hu θ).fderiv]; simp

private lemma paramTangent_rotGraphParam_one {u : ℝ → ℝ} {r : ℝ} (hu : DifferentiableAt ℝ u r)
    (θ : ℝ) :
    paramTangent (rotGraphParam u) (toLp 2 ![r, θ]) 1 =
      toLp 2 ![-r * Real.sin θ, r * Real.cos θ, 0] := by
  rw [paramTangent_def, (hasFDerivAt_rotGraphParam hu θ).fderiv]; simp

private lemma normalCross_rotGraphParam {u : ℝ → ℝ} {r : ℝ} (hu : DifferentiableAt ℝ u r)
    (θ : ℝ) :
    normalCross (rotGraphParam u) (toLp 2 ![r, θ]) =
      toLp 2 ![-r * deriv u r * Real.cos θ, -r * deriv u r * Real.sin θ, r] := by
  rw [normalCross_def, paramTangent_rotGraphParam_zero hu θ, paramTangent_rotGraphParam_one hu θ]
  ext k; fin_cases k
  · simp [cross_apply]; ring
  · simp [cross_apply]; ring
  · simp [cross_apply]; linear_combination r * Real.cos_sq_add_sin_sq θ

private lemma paramSecondDeriv_rotGraphParam_00 {u : ℝ → ℝ} {r : ℝ} (hu : ContDiffAt ℝ 2 u r)
    (θ : ℝ) :
    paramSecondDeriv (rotGraphParam u) (toLp 2 ![r, θ]) 0 0 =
      toLp 2 ![0, 0, deriv (deriv u) r] := by
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p : ℝ² := toLp 2 ![r, θ]
  have hp₀ : P₀ p = r := by rfl
  have hu_ev : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ u t :=
    (hu.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hev : (fun q ↦ paramTangent (rotGraphParam u) q 0) =ᶠ[𝓝 p] fun q ↦
      Real.cos (P₁ q) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin (P₁ q) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        deriv u (P₀ q) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    filter_upwards [P₀.continuous.continuousAt.eventually (hp₀ ▸ hu_ev)] with q hq
    have hqeq : q = toLp 2 ![P₀ q, P₁ q] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hqeq]
    rw [paramTangent_rotGraphParam_zero hq (P₁ q)]
    ext k; fin_cases k <;> simp
  have hu' : DifferentiableAt ℝ (deriv u) r :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdu' : HasFDerivAt (fun q ↦ deriv u (P₀ q)) (deriv (deriv u) r • P₀) p :=
    ((hp₀ ▸ hu'.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀, mul_comm])
  have hcos := hasFDerivAt_cos_proj1 r θ
  have hsin := hasFDerivAt_sin_proj1 r θ
  have hfd := (((hcos.smul_const _).fun_add (hsin.smul_const _)).fun_add
    (hdu'.smul_const _)).congr_of_eventuallyEq hev
  rw [paramSecondDeriv_def, hfd.fderiv]
  ext k; fin_cases k <;> simp [P₀]

private lemma hasFDerivAt_paramTangent_rotGraphParam_one {u : ℝ → ℝ} {r : ℝ}
    (hu : ContDiffAt ℝ 2 u r) (θ : ℝ) :
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (fun q ↦ paramTangent (rotGraphParam u) q 1)
      (P₀.smulRight (toLp 2 ![-Real.sin θ, Real.cos θ, 0]) +
        P₁.smulRight (toLp 2 ![-r * Real.cos θ, -r * Real.sin θ, 0]))
      (toLp 2 ![r, θ]) := by
  intro P₀ P₁
  let p : ℝ² := toLp 2 ![r, θ]
  have hp₀ : P₀ p = r := by rfl
  have hp₁ : P₁ p = θ := by rfl
  have hu_ev : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ u t :=
    (hu.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hev : (fun q ↦ paramTangent (rotGraphParam u) q 1) =ᶠ[𝓝 p] fun q ↦
      (-P₀ q * Real.sin (P₁ q)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (P₀ q * Real.cos (P₁ q)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    filter_upwards [P₀.continuous.continuousAt.eventually (hp₀ ▸ hu_ev)] with q hq
    have hqeq : q = toLp 2 ![P₀ q, P₁ q] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hqeq]
    rw [paramTangent_rotGraphParam_one hq (P₁ q)]
    ext k; fin_cases k <;> simp
  have hcos := hasFDerivAt_cos_proj1 r θ
  have hsin := hasFDerivAt_sin_proj1 r θ
  refine ((((P₀.hasFDerivAt.fun_neg.fun_mul hsin).smul_const _).fun_add
    ((P₀.hasFDerivAt.fun_mul hcos).smul_const _)).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v k; fin_cases k
  · simp [P₀, P₁]; ring
  · simp [P₀, P₁]; ring
  · simp

private lemma paramSecondDeriv_rotGraphParam_01 {u : ℝ → ℝ} {r : ℝ} (hu : ContDiffAt ℝ 2 u r)
    (θ : ℝ) :
    paramSecondDeriv (rotGraphParam u) (toLp 2 ![r, θ]) 0 1 =
      toLp 2 ![-Real.sin θ, Real.cos θ, 0] := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_rotGraphParam_one hu θ).fderiv]; simp

private lemma paramSecondDeriv_rotGraphParam_11 {u : ℝ → ℝ} {r : ℝ} (hu : ContDiffAt ℝ 2 u r)
    (θ : ℝ) :
    paramSecondDeriv (rotGraphParam u) (toLp 2 ![r, θ]) 1 1 =
      toLp 2 ![-r * Real.cos θ, -r * Real.sin θ, 0] := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_rotGraphParam_one hu θ).fderiv]; simp

/-- **Exact Dirichlet anisotropic mean curvature of a rotational graph.** For `r > 0` and `u` of
class `C²` at `r`, `dirichletAnisotropicMeanCurvature (rotGraphParam u) (r, θ)` equals
`2 * (u''(r) + u'(r) / r)`. -/
theorem dirichletAnisotropicMeanCurvature_rotGraphParam {u : ℝ → ℝ} {r θ : ℝ}
    (hr : 0 < r) (hu : ContDiffAt ℝ 2 u r) :
    dirichletAnisotropicMeanCurvature (rotGraphParam u) (toLp 2 ![r, θ]) =
      2 * (deriv (deriv u) r + deriv u r / r) := by
  let σ := rotGraphParam u
  let p : ℝ² := toLp 2 ![r, θ]
  have hud := hu.differentiableAt (by norm_num)
  have hX0 := paramTangent_rotGraphParam_zero hud θ
  have hX1 := paramTangent_rotGraphParam_one hud θ
  have hN := normalCross_rotGraphParam hud θ
  have hnc : normalCross σ p ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) h0; rw [hN] at h2; exact hr.ne' h2
  have hNe : inner ℝ (normalCross σ p) (EuclideanSpace.single 2 1) = r := by
    rw [hN]; simp [EuclideanSpace.inner_single_right]
  have hG00 : firstFundForm σ p 0 0 = 1 + deriv u r ^ 2 := by
    rw [firstFundForm_apply, hX0, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    linear_combination Real.cos_sq_add_sin_sq θ
  have hG01 : firstFundForm σ p 0 1 = 0 := by
    rw [firstFundForm_apply, hX0, hX1, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]; ring
  have hG11 : firstFundForm σ p 1 1 = r ^ 2 := by
    rw [firstFundForm_apply, hX1, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have hdet : (firstFundForm σ p).det = r ^ 2 * (1 + deriv u r ^ 2) := by
    rw [Matrix.det_fin_two, (firstFundForm_isSymm σ p).apply 0 1, hG00, hG01, hG11]; ring
  have hz0 : inner ℝ (paramTangent σ p 0) (EuclideanSpace.single 2 1) = deriv u r := by
    rw [hX0]; simp [EuclideanSpace.inner_single_right]
  have hz1 : inner ℝ (paramTangent σ p 1) (EuclideanSpace.single 2 1) = 0 := by
    rw [hX1]; simp [EuclideanSpace.inner_single_right]
  have hh00 : inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) = r * deriv (deriv u) r := by
    rw [paramSecondDeriv_rotGraphParam_00 hu θ, hN, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]; ring
  have hh01 : inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) = 0 := by
    rw [paramSecondDeriv_rotGraphParam_01 hu θ, hN, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]; ring
  have hh11 : inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p) = r ^ 2 * deriv u r := by
    rw [paramSecondDeriv_rotGraphParam_11 hu θ, hN, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    linear_combination r ^ 2 * deriv u r * Real.cos_sq_add_sin_sq θ
  rw [dirichletAnisotropicMeanCurvature_def,
    dirichletAnisotropicMeanCurvatureDir_eq_iff_poly (contDiffAt_rotGraphParam hu θ) hnc
      (by rw [hNe]; exact hr.ne')]
  rw [hNe, hdet, hG00, hG01, hG11, hz0, hz1, hh00, hh01, hh11]
  field_simp [hr.ne']; ring

/-- **Exact rotational CAMC equation.** For `r > 0` and `u` of class `C²` at `r`,
`dirichletAnisotropicMeanCurvature (rotGraphParam u) (r, θ) = Λ` holds if and only if
`u''(r) + u'(r) / r = Λ / 2`. -/
theorem dirichletAnisotropicMeanCurvature_rotGraphParam_eq_iff {u : ℝ → ℝ} {r θ Λ : ℝ}
    (hr : 0 < r) (hu : ContDiffAt ℝ 2 u r) :
    dirichletAnisotropicMeanCurvature (rotGraphParam u) (toLp 2 ![r, θ]) = Λ ↔
      deriv (deriv u) r + deriv u r / r = Λ / 2 := by
  rw [dirichletAnisotropicMeanCurvature_rotGraphParam hr hu]
  constructor <;> intro h <;> linarith

/-- **General solution of the rotational CAMC ODE.** On any open preconnected interval
`I ⊆ (0, ∞)`, a `C²` function `u : ℝ → ℝ` satisfies `u''(r) + u'(r) / r = Λ / 2` on `I` if and
only if there exist constants `c₁, c₂ : ℝ` such that `u(r) = c₁ log r + (Λ / 8) r² + c₂` for all
`r ∈ I`. -/
theorem rotGraphParam_ode_sol_iff {I : Set ℝ} (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hpos : I ⊆ Set.Ioi 0) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u I) (Λ : ℝ) :
    (∀ r ∈ I, deriv (deriv u) r + deriv u r / r = Λ / 2) ↔
      ∃ c₁ c₂ : ℝ, ∀ r ∈ I, u r = c₁ * Real.log r + (Λ / 8) * r ^ 2 + c₂ := by
  refine ⟨fun hode ↦ ?_, fun ⟨c₁, c₂, hsol⟩ r hr ↦ ?_⟩
  · rcases I.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
    · exact ⟨0, 0, fun _ h ↦ h.elim⟩
    · let g : ℝ → ℝ := fun r ↦ r * deriv u r - (Λ / 4) * r ^ 2
      have hg_hd : ∀ r ∈ I, HasDerivAt g 0 r := fun r hr ↦ by
        have hcr : ContDiffAt ℝ 2 u r := hu.contDiffAt (hopen.mem_nhds hr)
        have hd1 : DifferentiableAt ℝ u r := hcr.differentiableAt (by norm_num)
        have hd2 : DifferentiableAt ℝ (deriv u) r :=
          (hcr.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hr_pos : 0 < r := hpos hr
        have h1 : HasDerivAt (fun t ↦ t * deriv u t) (1 * deriv u r + r * deriv (deriv u) r) r :=
          (hasDerivAt_id r).mul hd2.hasDerivAt
        have h2 : HasDerivAt (fun t ↦ (Λ / 4) * t ^ 2) ((Λ / 4) * (2 * r)) r := by
          simpa using (hasDerivAt_pow 2 r).const_mul (Λ / 4)
        refine (h1.sub h2).congr_deriv ?_
        have hmul : r * deriv (deriv u) r + deriv u r = (Λ / 2) * r := by
          have := congrArg (r * ·) (hode r hr)
          field_simp [hr_pos.ne'] at this; linarith
        linarith
      have hg_const : ∀ r ∈ I, g r = g r₀ := fun r hr ↦
        hopen.is_const_of_deriv_eq_zero hconn
          (fun t ht ↦ (hg_hd t ht).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ (hg_hd t ht).deriv) hr hr₀
      let c₁ : ℝ := g r₀
      let h : ℝ → ℝ := fun r ↦ u r - (c₁ * Real.log r + (Λ / 8) * r ^ 2)
      have hh_hd : ∀ r ∈ I, HasDerivAt h 0 r := fun r hr ↦ by
        have hr_pos : 0 < r := hpos hr
        have hd1 : DifferentiableAt ℝ u r :=
          (hu.contDiffAt (hopen.mem_nhds hr)).differentiableAt (by norm_num)
        have hlog : HasDerivAt (fun t ↦ c₁ * Real.log t) (c₁ * r⁻¹) r :=
          (Real.hasDerivAt_log hr_pos.ne').const_mul c₁
        have hsq : HasDerivAt (fun t ↦ (Λ / 8) * t ^ 2) ((Λ / 8) * (2 * r)) r := by
          simpa using (hasDerivAt_pow 2 r).const_mul (Λ / 8)
        refine (hd1.hasDerivAt.sub (hlog.add hsq)).congr_deriv ?_
        have hgr : r * deriv u r - (Λ / 4) * r ^ 2 = c₁ := hg_const r hr
        field_simp [hr_pos.ne']; linarith
      have hh_const : ∀ r ∈ I, h r = h r₀ := fun r hr ↦
        hopen.is_const_of_deriv_eq_zero hconn
          (fun t ht ↦ (hh_hd t ht).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ (hh_hd t ht).deriv) hr hr₀
      refine ⟨c₁, h r₀, fun r hr ↦ ?_⟩
      have := hh_const r hr
      dsimp [h] at this ⊢; linarith
  · have hr_pos : 0 < r := hpos hr
    let f : ℝ → ℝ := fun t ↦ c₁ * Real.log t + (Λ / 8) * t ^ 2 + c₂
    have hf_hd : ∀ t : ℝ, t ≠ 0 → HasDerivAt f (c₁ * t⁻¹ + (Λ / 4) * t) t := fun t ht ↦ by
      have hlog : HasDerivAt (fun x ↦ c₁ * Real.log x) (c₁ * t⁻¹) t :=
        (Real.hasDerivAt_log ht).const_mul c₁
      have hsq : HasDerivAt (fun x ↦ (Λ / 8) * x ^ 2) ((Λ / 8) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (Λ / 8)
      refine ((hlog.add hsq).add (hasDerivAt_const t c₂)).congr_deriv ?_; ring
    have hev_u : u =ᶠ[𝓝 r] f := Filter.eventuallyEq_of_mem (hopen.mem_nhds hr) hsol
    have hdu : deriv u r = c₁ * r⁻¹ + (Λ / 4) * r := by
      rw [hev_u.deriv_eq, (hf_hd r hr_pos.ne').deriv]
    have hev_du : deriv u =ᶠ[𝓝 r] fun t ↦ c₁ * t⁻¹ + (Λ / 4) * t := by
      filter_upwards [hev_u.eventuallyEq_nhds, eventually_ne_nhds hr_pos.ne'] with t ht ht0
      rw [ht.deriv_eq, (hf_hd t ht0).deriv]
    have hdu2_hd : HasDerivAt (fun t ↦ c₁ * t⁻¹ + (Λ / 4) * t) (-(c₁ / r ^ 2) + Λ / 4) r := by
      have h1 : HasDerivAt (fun t ↦ c₁ * t⁻¹) (c₁ * (-(r ^ 2)⁻¹)) r :=
        (hasDerivAt_inv hr_pos.ne').const_mul c₁
      have h2 : HasDerivAt (fun t ↦ (Λ / 4) * t) (Λ / 4 * 1) r :=
        (hasDerivAt_id r).const_mul (Λ / 4)
      refine (h1.add h2).congr_deriv ?_; ring
    have hdu2 : deriv (deriv u) r = -(c₁ / r ^ 2) + Λ / 4 := by
      rw [hev_du.deriv_eq, hdu2_hd.deriv]
    rw [hdu, hdu2]; field_simp [hr_pos.ne']; ring

/-- **Rotational minimal surfaces (`Λ = 0`).** On an open preconnected interval `I ⊆ (0, ∞)`, a
`C²` rotational profile `u` has vanishing Dirichlet anisotropic mean curvature if and only if
`u(r) = c₁ log r + c₂` (a horizontal plane when `c₁ = 0`, or a logarithmic surface when
`c₁ ≠ 0`). -/
theorem rotGraphParam_minimal_ode_sol_iff {I : Set ℝ} (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hpos : I ⊆ Set.Ioi 0) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u I) :
    (∀ r ∈ I, deriv (deriv u) r + deriv u r / r = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ r ∈ I, u r = c₁ * Real.log r + c₂ := by
  simpa using rotGraphParam_ode_sol_iff hopen hconn hpos hu 0

/-- Every rotational profile `u(r) = c₁ log r + (Λ / 8) r² + c₂` defines a CAMC surface of the
Dirichlet energy with constant `Λ` on `{p : ℝ² | 0 < p 0}`. -/
theorem isDirichletCAMCOn_rotGraphParam_log_quad (c₁ c₂ Λ : ℝ) :
    IsDirichletCAMCOn (rotGraphParam fun r ↦ c₁ * Real.log r + (Λ / 8) * r ^ 2 + c₂) Λ
      {p : ℝ² | 0 < p 0} := by
  let u : ℝ → ℝ := fun r ↦ c₁ * Real.log r + (Λ / 8) * r ^ 2 + c₂
  have hu_c2 : ContDiffOn ℝ 2 u (Set.Ioi 0) :=
    ((contDiffOn_const.mul (Real.contDiffOn_log.mono fun _ h ↦ ne_of_gt h)).add
      (contDiffOn_const.mul (contDiffOn_id.pow 2))).add contDiffOn_const
  have hode := (rotGraphParam_ode_sol_iff isOpen_Ioi isPreconnected_Ioi Subset.rfl hu_c2 Λ).mpr
    ⟨c₁, c₂, fun _ _ ↦ rfl⟩
  rw [isDirichletCAMCOn_iff]
  intro p hp
  have hp_eq : p = toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hcr : ContDiffAt ℝ 2 u (p 0) := hu_c2.contDiffAt (isOpen_Ioi.mem_nhds hp)
  have hN := normalCross_rotGraphParam (hcr.differentiableAt (by norm_num)) (p 1)
  rw [← hp_eq] at hN
  have hnc : normalCross (rotGraphParam u) p ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) h0; rw [hN] at h2; exact hp.ne' h2
  have hν2 : unitNormal (rotGraphParam u) p 2 ≠ 0 := by
    have hnorm_ne : ‖normalCross (rotGraphParam u) p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
    rw [unitNormal_def]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show normalCross (rotGraphParam u) p 2 = p 0 by rw [hN]; rfl]
    exact mul_ne_zero (inv_ne_zero hnorm_ne) hp.ne'
  refine ⟨hnc, hν2, ?_⟩
  rw [hp_eq]
  exact (dirichletAnisotropicMeanCurvature_rotGraphParam_eq_iff hp hcr).mpr (hode (p 0) hp)

/-- **Wulff paraboloid.** The paraboloid graph `z = x² + y²` is globally CAMC for the Dirichlet
energy on `ℝ²` with constant `Λ = 8`. -/
theorem isDirichletCAMCOn_wulffParaboloid :
    IsDirichletCAMCOn (TauCeti.graphImmersion (fun p : ℝ² ↦ p 0 ^ 2 + p 1 ^ 2)) 8 Set.univ := by
  let u : ℝ² → ℝ := fun p ↦ p 0 ^ 2 + p 1 ^ 2
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hu_c2 : ContDiff ℝ 2 u := (P₀.contDiff.pow 2).add (P₁.contDiff.pow 2)
  have hfd1 : ∀ q : ℝ², HasFDerivAt u ((2 * q 0) • P₀ + (2 * q 1) • P₁) q := fun q ↦ by
    have h0 : HasFDerivAt (fun x : ℝ² ↦ x 0 ^ 2) ((2 * q 0) • P₀) q := by
      have heq : (fun x : ℝ² ↦ x 0 ^ 2) = fun x ↦ P₀ x * P₀ x := funext fun x ↦ sq (x 0)
      rw [heq]
      exact (P₀.hasFDerivAt.fun_mul P₀.hasFDerivAt).congr_fderiv (by ext v; simp [P₀]; ring)
    have h1 : HasFDerivAt (fun x : ℝ² ↦ x 1 ^ 2) ((2 * q 1) • P₁) q := by
      have heq : (fun x : ℝ² ↦ x 1 ^ 2) = fun x ↦ P₁ x * P₁ x := funext fun x ↦ sq (x 1)
      rw [heq]
      exact (P₁.hasFDerivAt.fun_mul P₁.hasFDerivAt).congr_fderiv (by ext v; simp [P₁]; ring)
    exact h0.add h1
  have hfd_eq : fderiv ℝ u = fun q ↦ (2 * q 0) • P₀ + (2 * q 1) • P₁ :=
    funext fun q ↦ (hfd1 q).fderiv
  have hfd2 : ∀ q : ℝ², HasFDerivAt (fderiv ℝ u)
      ((2 : ℝ) • P₀.smulRight P₀ + (2 : ℝ) • P₁.smulRight P₁) q := fun q ↦ by
    rw [hfd_eq]
    have h0 : HasFDerivAt (fun x : ℝ² ↦ (2 * x 0) • P₀) ((2 : ℝ) • P₀.smulRight P₀) q := by
      have ha : HasFDerivAt (fun x : ℝ² ↦ 2 * x 0) ((2 : ℝ) • P₀) q :=
        P₀.hasFDerivAt.const_mul 2
      exact (ha.smul_const P₀).congr_fderiv (by ext v w; simp [P₀]; ring)
    have h1 : HasFDerivAt (fun x : ℝ² ↦ (2 * x 1) • P₁) ((2 : ℝ) • P₁.smulRight P₁) q := by
      have ha : HasFDerivAt (fun x : ℝ² ↦ 2 * x 1) ((2 : ℝ) • P₁) q :=
        P₁.hasFDerivAt.const_mul 2
      exact (ha.smul_const P₁).congr_fderiv (by ext v w; simp [P₁]; ring)
    exact h0.add h1
  rw [isDirichletCAMCOn_iff]
  intro p _
  have hud : DifferentiableAt ℝ u p := hu_c2.contDiffAt.differentiableAt (by norm_num)
  have hX0 : paramTangent (TauCeti.graphImmersion u) p 0 = toLp 2 ![1, 0, 2 * p 0] := by
    rw [paramTangent_def, TauCeti.fderiv_graphImmersion hud, (hfd1 p).fderiv]
    ext k; fin_cases k <;> simp [Fin.snoc, P₀, P₁]
  have hX1 : paramTangent (TauCeti.graphImmersion u) p 1 = toLp 2 ![0, 1, 2 * p 1] := by
    rw [paramTangent_def, TauCeti.fderiv_graphImmersion hud, (hfd1 p).fderiv]
    ext k; fin_cases k <;> simp [Fin.snoc, P₀, P₁]
  have hN : normalCross (TauCeti.graphImmersion u) p = toLp 2 ![-(2 * p 0), -(2 * p 1), 1] := by
    rw [normalCross_def, hX0, hX1]; ext k; fin_cases k <;> simp [cross_apply]
  have hnc : normalCross (TauCeti.graphImmersion u) p ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) h0; rw [hN] at h2; norm_num at h2
  have hν2 : unitNormal (TauCeti.graphImmersion u) p 2 ≠ 0 := by
    have hnorm_ne : ‖normalCross (TauCeti.graphImmersion u) p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
    rw [unitNormal_def]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show normalCross (TauCeti.graphImmersion u) p 2 = 1 by rw [hN]; rfl, mul_one]
    exact inv_ne_zero hnorm_ne
  have hlap : Δ u p = 4 := by
    have hL := congrFun
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f := u)
        (EuclideanSpace.basisFun (Fin 2) ℝ)) p
    rw [hL, Fin.sum_univ_two]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, (hfd2 p).fderiv]
    simp [P₀, P₁]; norm_num
  refine ⟨hnc, hν2, ?_⟩
  rw [dirichletAnisotropicMeanCurvature_graphImmersion hu_c2.contDiffAt, hlap]
  norm_num

/-! ### 2. Section 5 Axis Alignment for Non-Minimal CAMC Surfaces of Revolution -/

private lemma dirichletAnisotropicMeanCurvatureDir_congr_of_eventuallyEq {e : ℝ³}
    {σ₁ σ₂ : ℝ² → ℝ³} {p : ℝ²} (h : σ₁ =ᶠ[𝓝 p] σ₂) :
    unitNormal σ₁ p = unitNormal σ₂ p ∧
      dirichletAnisotropicMeanCurvatureDir e σ₁ p =
        dirichletAnisotropicMeanCurvatureDir e σ₂ p := by
  have ht_ev : ∀ i : Fin 2, (fun q ↦ paramTangent σ₁ q i) =ᶠ[𝓝 p] fun q ↦ paramTangent σ₂ q i :=
    fun i ↦ h.eventuallyEq_nhds.mono fun q hq ↦ by simp [paramTangent_def, hq.fderiv_eq]
  have ht : ∀ i : Fin 2, paramTangent σ₁ p i = paramTangent σ₂ p i :=
    fun i ↦ (ht_ev i).self_of_nhds
  have hs : ∀ i j : Fin 2, paramSecondDeriv σ₁ p i j = paramSecondDeriv σ₂ p i j := fun i j ↦ by
    simp [paramSecondDeriv_def, (ht_ev j).fderiv_eq]
  have hnc : normalCross σ₁ p = normalCross σ₂ p := by simp [normalCross_def, ht]
  have hν : unitNormal σ₁ p = unitNormal σ₂ p := by simp [unitNormal_def, hnc]
  have hG : firstFundForm σ₁ p = firstFundForm σ₂ p := by
    ext i j; simp [firstFundForm_apply, ht]
  have hII : secondFundFormMat σ₁ p = secondFundFormMat σ₂ p := by
    ext i j; simp [secondFundFormMat_apply, hs, hν]
  have hH : meanCurvature σ₁ p = meanCurvature σ₂ p := by
    simp [meanCurvature_def, weingartenMatrix_def, hG, hII]
  exact ⟨hν, by simp [dirichletAnisotropicMeanCurvatureDir_def, hν, hG, hII, ht, hH]⟩

private lemma orthonormalFrame_isometry {v₁ v₂ v₃ : ℝ³} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hv₃ : ‖v₃‖ = 1) (h12 : inner ℝ v₁ v₂ = 0) (h13 : inner ℝ v₁ v₃ = 0)
    (h23 : inner ℝ v₂ v₃ = 0) (hcr12 : toLp 2 (ofLp v₁ ⨯₃ ofLp v₂) = v₃) :
    ∃ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      (∀ x : ℝ³, Q x = toLp 2 ![inner ℝ v₁ x, inner ℝ v₂ x, inner ℝ v₃ x]) ∧
      (∀ u w : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q w)) = Q (toLp 2 (ofLp u ⨯₃ ofLp w))) := by
  have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, h12]
  have h31 : inner ℝ v₃ v₁ = 0 := by rw [real_inner_comm, h13]
  have h32 : inner ℝ v₃ v₂ = 0 := by rw [real_inner_comm, h23]
  have h11 : inner ℝ v₁ v₁ = 1 := by rw [real_inner_self_eq_norm_sq, hv₁, one_pow]
  have h22 : inner ℝ v₂ v₂ = 1 := by rw [real_inner_self_eq_norm_sq, hv₂, one_pow]
  have h33 : inner ℝ v₃ v₃ = 1 := by rw [real_inner_self_eq_norm_sq, hv₃, one_pow]
  have hcr := cross_orthonormal_ofLp hv₁ hv₂ h12
  have hcr31 : toLp 2 (ofLp v₃ ⨯₃ ofLp v₁) = v₂ := by
    rw [← hcr12, ofLp_toLp, hcr.1, toLp_ofLp]
  have hcr32 : toLp 2 (ofLp v₃ ⨯₃ ofLp v₂) = -v₁ := by
    rw [← hcr12, ofLp_toLp, hcr.2]; rfl
  have hcr23 : toLp 2 (ofLp v₂ ⨯₃ ofLp v₃) = v₁ := by
    rw [← cross_anticomm, show toLp 2 (-(ofLp v₃ ⨯₃ ofLp v₂)) = -toLp 2 (ofLp v₃ ⨯₃ ofLp v₂)
      from rfl, hcr32, neg_neg]
  let f : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun y ↦ y 0 • v₁ + y 1 • v₂ + y 2 • v₃
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
  let g : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun x ↦ toLp 2 ![inner ℝ v₁ x, inner ℝ v₂ x, inner ℝ v₃ x]
      map_add' := fun x y ↦ by
        ext k; fin_cases k <;> simp [inner_add_right]
      map_smul' := fun c x ↦ by
        ext k; fin_cases k <;> simp [real_inner_smul_right] }
  have hgf : ∀ y : ℝ³, g (f y) = y := fun y ↦ by
    ext k; fin_cases k <;>
      simp [f, g, inner_add_right, real_inner_smul_right, hv₁, hv₂, hv₃, h12, h13, h23, h21, h31,
        h32]
  have hfg : ∀ x : ℝ³, f (g x) = x := fun x ↦ by
    let w := x - inner ℝ v₃ x • v₃
    have hw : inner ℝ v₃ w = 0 := by
      dsimp [w]; rw [inner_sub_right, real_inner_smul_right, h33, mul_one, sub_self]
    have hbasis := (TauCeti.cross_orthonormal hv₃ hv₁ h31).2.2.2 w |>.mp hw
    rw [hcr31] at hbasis
    have h1w : inner ℝ v₁ w = inner ℝ v₁ x := by
      dsimp [w]; rw [inner_sub_right, real_inner_smul_right, h13, mul_zero, sub_zero]
    have h2w : inner ℝ v₂ w = inner ℝ v₂ x := by
      dsimp [w]; rw [inner_sub_right, real_inner_smul_right, h23, mul_zero, sub_zero]
    have hx : x = w + inner ℝ v₃ x • v₃ := (sub_add_cancel x _).symm
    change inner ℝ v₁ x • v₁ + inner ℝ v₂ x • v₂ + inner ℝ v₃ x • v₃ = x
    conv_rhs => rw [hx, hbasis, h1w, h2w]
  have hfnorm : ∀ y : ℝ³, ‖f y‖ = ‖y‖ := fun y ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    dsimp [f]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h11, h22, h33, h12, h13, h23, h21, h31, h32]
    ring
  let Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    { toLinearEquiv :=
        { toFun := g
          map_add' := g.map_add
          map_smul' := g.map_smul
          invFun := f
          left_inv := hfg
          right_inv := hgf }
      norm_map' := fun x ↦ by change ‖g x‖ = ‖x‖; rw [← hfnorm (g x), hfg x] }
  refine ⟨Q, fun _ ↦ rfl, fun u w ↦ ?_⟩
  have hf_cross : ∀ y z : ℝ³,
      toLp 2 (ofLp (f y) ⨯₃ ofLp (f z)) = f (toLp 2 (ofLp y ⨯₃ ofLp z)) := fun y z ↦ by
    have h21c : ofLp v₂ ⨯₃ ofLp v₁ = -ofLp v₃ := by rw [← cross_anticomm, ← hcr12]
    have h13c : ofLp v₁ ⨯₃ ofLp v₃ = -ofLp v₂ := by rw [← cross_anticomm, ← hcr31]
    have h32c : ofLp v₃ ⨯₃ ofLp v₂ = -ofLp v₁ := congrArg ofLp hcr32
    have h12c : ofLp v₁ ⨯₃ ofLp v₂ = ofLp v₃ := congrArg ofLp hcr12
    have h31c : ofLp v₃ ⨯₃ ofLp v₁ = ofLp v₂ := congrArg ofLp hcr31
    have h23c : ofLp v₂ ⨯₃ ofLp v₃ = ofLp v₁ := congrArg ofLp hcr23
    ext k
    dsimp [f]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, h12c,
      h21c, h13c, h31c, h23c, h32c, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
      smul_eq_mul, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    ring
  have h1 := hf_cross (Q u) (Q w)
  have hu : f (Q u) = u := hfg u
  have hw : f (Q w) = w := hfg w
  rw [hu, hw] at h1
  have h2 := congrArg g h1
  rw [hgf] at h2
  exact h2.symm

private lemma exists_rot_angle_frame {v₁ v₂ v₃ u₁ u₂ : ℝ³} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hv₃ : ‖v₃‖ = 1) (h12 : inner ℝ v₁ v₂ = 0) (h31 : inner ℝ v₃ v₁ = 0)
    (hcr31 : toLp 2 (ofLp v₃ ⨯₃ ofLp v₁) = v₂) (hcr32 : toLp 2 (ofLp v₃ ⨯₃ ofLp v₂) = -v₁)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu12 : inner ℝ u₁ u₂ = 0)
    (haxis : toLp 2 (ofLp u₁ ⨯₃ ofLp u₂) = v₃) :
    ∃ ψ₀ : ℝ,
      u₁ = Real.cos ψ₀ • v₁ + Real.sin ψ₀ • v₂ ∧
      u₂ = (-Real.sin ψ₀) • v₁ + Real.cos ψ₀ • v₂ := by
  have hu₁_orth : inner ℝ v₃ u₁ = 0 := by
    rw [← haxis, real_inner_comm]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_self_cross]
  have hu₁_decomp := (TauCeti.cross_orthonormal hv₃ hv₁ h31).2.2.2 u₁ |>.mp hu₁_orth
  rw [hcr31] at hu₁_decomp
  let α := inner ℝ v₁ u₁
  let β := inner ℝ v₂ u₁
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have hsq : ‖α • v₁ + β • v₂‖ ^ 2 = 1 := by rw [← hu₁_decomp, hu₁, one_pow]
    rwa [norm_sq_smul_add_smul_orthonormal hv₁ hv₂ h12 α β] at hsq
  let φ := Real.arccos α
  have hcos_φ : Real.cos φ = α := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin_φ : Real.sin φ = |β| := by
    rw [Real.sin_arccos, show 1 - α ^ 2 = β ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hex : ∃ ψ₀ : ℝ, Real.cos ψ₀ = α ∧ Real.sin ψ₀ = β := by
    by_cases hβ : 0 ≤ β
    · exact ⟨φ, hcos_φ, by rwa [abs_of_nonneg hβ] at hsin_φ⟩
    · exact ⟨-φ, by rw [Real.cos_neg, hcos_φ],
        by rw [Real.sin_neg, hsin_φ, abs_of_neg (lt_of_not_ge hβ), neg_neg]⟩
  rcases hex with ⟨ψ₀, hc, hs⟩
  have hu₁_eq : u₁ = Real.cos ψ₀ • v₁ + Real.sin ψ₀ • v₂ := by rwa [hc, hs]
  have hu₂_eq : u₂ = toLp 2 (ofLp v₃ ⨯₃ ofLp u₁) := by
    rw [← haxis, ofLp_toLp, (cross_orthonormal_ofLp hu₁ hu₂ hu12).1, toLp_ofLp]
  refine ⟨ψ₀, hu₁_eq, ?_⟩
  rw [hu₂_eq, hu₁_eq]
  have h31c : ofLp v₃ ⨯₃ ofLp v₁ = ofLp v₂ := congrArg ofLp hcr31
  have h32c : ofLp v₃ ⨯₃ ofLp v₂ = -ofLp v₁ := congrArg ofLp hcr32
  ext k
  simp only [ofLp_add, ofLp_smul, map_add, map_smul, h31c, h32c, Pi.add_apply, Pi.smul_apply,
    Pi.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma rot1_quintic_contradiction {Λ r₀ q H00 e₁₁ e₃₃ : ℝ} (hΛ : Λ ≠ 0) (hr₀ : 0 < r₀)
    (he₁₁ : 0 < e₁₁)
    (hpoly : ∀ θ : ℝ, -e₁₁ * Real.cos θ + e₃₃ * q ≠ 0 →
      let c := Real.cos θ
      let sn := Real.sin θ
      let W := 1 + q ^ 2
      let νe₁ := -e₁₁ * c + e₃₃ * q
      let G00 := (q * c) ^ 2 + (q * sn) ^ 2 + 1
      let z0 := e₁₁ * (q * c) + e₃₃
      let z1₁ := -e₁₁ * sn
      let W1 := G00 * z1₁
      Λ * r₀ * νe₁ ^ 3 * (W - νe₁ ^ 2) - 2 * (-r₀ * z0 ^ 2 * H00 + W1 ^ 2) -
        2 * νe₁ ^ 2 * (-r₀ * z1₁ ^ 2 * H00 + z0 ^ 2) = 0) : False := by
  let W : ℝ := 1 + q ^ 2
  let νP : Polynomial ℂ := C (-e₁₁ : ℂ) * cosPoly + C (e₃₃ * q : ℂ) * X
  let z0P : Polynomial ℂ := C (e₁₁ * q : ℂ) * cosPoly + C (e₃₃ : ℂ) * X
  let z1P : Polynomial ℂ := C (-e₁₁ : ℂ) * sinPoly
  let W1P : Polynomial ℂ := C (W : ℂ) * z1P
  let Q : Polynomial ℂ :=
    C (Λ * r₀ : ℂ) * νP ^ 3 * (C (W : ℂ) * X ^ 2 - νP ^ 2) -
      C (2 : ℂ) * X ^ 3 * (C (-r₀ * H00 : ℂ) * z0P ^ 2 + W1P ^ 2) -
      C (2 : ℂ) * X * νP ^ 2 * (C (-r₀ * H00 : ℂ) * z1P ^ 2 + z0P ^ 2)
  have hQ_zero : Q = 0 := by
    refine eq_zero_of_eval_exp_eq_zero_of_continuous_ne_zero
      (g := fun θ ↦ -e₁₁ * Real.cos θ + e₃₃ * q)
      ((continuous_const.mul Real.continuous_cos).add continuous_const) ?_ fun θ hθ ↦ ?_
    · by_contra! hall
      have h0 := hall 0; have hpi := hall Real.pi
      simp only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg] at h0 hpi
      linarith
    · let z : ℂ := Complex.exp (θ * Complex.I)
      let a : ℂ := ((-e₁₁ * Real.cos θ + e₃₃ * q : ℝ) : ℂ)
      let b : ℂ := ((e₁₁ * (q * Real.cos θ) + e₃₃ : ℝ) : ℂ)
      let c : ℂ := ((-e₁₁ * Real.sin θ : ℝ) : ℂ)
      let d : ℂ := ((W * (-e₁₁ * Real.sin θ) : ℝ) : ℂ)
      have hνP : νP.eval z = z * a := by
        simp only [νP, eval_add, eval_mul, eval_C, eval_X, eval_exp_cosPoly, z, a]
        push_cast; ring
      have hz0P : z0P.eval z = z * b := by
        simp only [z0P, eval_add, eval_mul, eval_C, eval_X, eval_exp_cosPoly, z, b]
        push_cast; ring
      have hz1P : z1P.eval z = z * c := by
        simp only [z1P, eval_mul, eval_C, eval_exp_sinPoly, z, c]
        push_cast; ring
      have hW1P : W1P.eval z = z * d := by
        simp only [W1P, eval_mul, eval_C, hz1P, d]
        rw [Complex.ofReal_mul, ← mul_left_comm]
      have hG00 : (q * Real.cos θ) ^ 2 + (q * Real.sin θ) ^ 2 + 1 = W := by
        dsimp [W]; linear_combination q ^ 2 * Real.cos_sq_add_sin_sq θ
      have hreal := hpoly θ hθ
      dsimp only at hreal
      rw [hG00] at hreal
      have hcast :
          (Λ : ℂ) * (r₀ : ℂ) * a ^ 3 * ((W : ℂ) - a ^ 2) -
            2 * (-(r₀ : ℂ) * b ^ 2 * (H00 : ℂ) + d ^ 2) -
            2 * a ^ 2 * (-(r₀ : ℂ) * c ^ 2 * (H00 : ℂ) + b ^ 2) = 0 := by
        dsimp only [a, b, c, d]
        exact_mod_cast hreal
      have heval : Q.eval z = z ^ 5 *
          ((Λ : ℂ) * (r₀ : ℂ) * a ^ 3 * ((W : ℂ) - a ^ 2) -
            2 * (-(r₀ : ℂ) * b ^ 2 * (H00 : ℂ) + d ^ 2) -
            2 * a ^ 2 * (-(r₀ : ℂ) * c ^ 2 * (H00 : ℂ) + b ^ 2)) := by
        simp only [Q, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, hνP, hz0P, hz1P,
          hW1P]
        ring
      rw [heval, hcast, mul_zero]
  have hdeg_νP : νP.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans (by simp)))
  have hdeg_z0P : z0P.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans (by simp)))
  have hdeg_z1P : z1P.natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans (by simp)
  have hdeg_W1P : W1P.natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans hdeg_z1P
  have hdeg_t1 : (C (Λ * r₀ : ℂ) * νP ^ 3 * (C (W : ℂ) * X ^ 2)).natDegree < 10 := by
    have h1 : (C (Λ * r₀ : ℂ) * νP ^ 3).natDegree ≤ 6 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by omega))
    have h2 : (C (W : ℂ) * X ^ 2).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans (by simp)
    exact (natDegree_mul_le.trans (add_le_add h1 h2)).trans_lt (by norm_num)
  have hdeg_t2 : (C (2 : ℂ) * X ^ 3 *
      (C (-r₀ * H00 : ℂ) * z0P ^ 2 + W1P ^ 2)).natDegree < 10 := by
    have h1 : (C (2 : ℂ) * X ^ 3).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (C (-r₀ * H00 : ℂ) * z0P ^ 2 + W1P ^ 2).natDegree ≤ 4 :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))
        (natDegree_pow_le.trans (by omega)))
    exact (natDegree_mul_le.trans (add_le_add h1 h2)).trans_lt (by norm_num)
  have hdeg_t3 : (C (2 : ℂ) * X * νP ^ 2 *
      (C (-r₀ * H00 : ℂ) * z1P ^ 2 + z0P ^ 2)).natDegree < 10 := by
    have h1a : (C (2 : ℂ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    have h1b : (νP ^ 2).natDegree ≤ 4 := natDegree_pow_le.trans (by omega)
    have h1 : (C (2 : ℂ) * X * νP ^ 2).natDegree ≤ 5 :=
      natDegree_mul_le.trans (by omega)
    have h2 : (C (-r₀ * H00 : ℂ) * z1P ^ 2 + z0P ^ 2).natDegree ≤ 4 :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))
        (natDegree_pow_le.trans (by omega)))
    exact (natDegree_mul_le.trans (add_le_add h1 h2)).trans_lt (by norm_num)
  have hQ_eq : Q = C (Λ * r₀ : ℂ) * νP ^ 3 * (C (W : ℂ) * X ^ 2) -
      C (Λ * r₀ : ℂ) * νP ^ 5 -
      C (2 : ℂ) * X ^ 3 * (C (-r₀ * H00 : ℂ) * z0P ^ 2 + W1P ^ 2) -
      C (2 : ℂ) * X * νP ^ 2 * (C (-r₀ * H00 : ℂ) * z1P ^ 2 + z0P ^ 2) := by
    have hmul : C (Λ * r₀ : ℂ) * νP ^ 3 * (C (W : ℂ) * X ^ 2 - νP ^ 2) =
        C (Λ * r₀ : ℂ) * νP ^ 3 * (C (W : ℂ) * X ^ 2) - C (Λ * r₀ : ℂ) * νP ^ 5 := by
      rw [mul_sub, mul_assoc (C (Λ * r₀ : ℂ)) (νP ^ 3) (νP ^ 2), ← pow_add]
    dsimp only [Q]
    rw [hmul]
  have hcoeff10 : Q.coeff 10 = -(Λ * r₀ : ℂ) * (νP ^ 5).coeff 10 := by
    rw [hQ_eq, coeff_sub, coeff_sub, coeff_sub,
      coeff_eq_zero_of_natDegree_lt hdeg_t1, coeff_eq_zero_of_natDegree_lt hdeg_t2,
      coeff_eq_zero_of_natDegree_lt hdeg_t3, coeff_C_mul]
    ring
  have hνP_c2 : νP.coeff 2 = (-e₁₁ : ℂ) / 2 := by
    dsimp [νP]
    simp only [cosPoly_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]
    norm_num
    ring
  have hνP_deg : νP.natDegree = 2 := by
    refine le_antisymm hdeg_νP (le_natDegree_of_ne_zero ?_)
    rw [hνP_c2]
    exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr he₁₁.ne')) (by norm_num)
  have hpow10 : (νP ^ 5).coeff 10 = ((-e₁₁ : ℂ) / 2) ^ 5 := by
    have hlc : (νP ^ 5).leadingCoeff = νP.leadingCoeff ^ 5 := leadingCoeff_pow νP 5
    have hdeg5 : (νP ^ 5).natDegree = 10 := by
      rw [natDegree_pow, hνP_deg]
    rw [← hdeg5, ← leadingCoeff, hlc, leadingCoeff, hνP_deg, hνP_c2]
  have h0 : Q.coeff 10 = 0 := by rw [hQ_zero, coeff_zero]
  rw [hcoeff10, hpow10] at h0
  have hne : -(Λ * r₀ : ℂ) * ((-e₁₁ : ℂ) / 2) ^ 5 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hΛ)
      (Complex.ofReal_ne_zero.mpr hr₀.ne')))
      (pow_ne_zero 5 (div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr he₁₁.ne'))
        (by norm_num)))
  exact hne h0

/-- **Vertical axis alignment for non-minimal CAMC surfaces of revolution.** Every smooth
revolution foliation `R` with constant Dirichlet anisotropic mean curvature `Λ ≠ 0` has rotation
axis parallel to the vertical `z`-axis (`R.axisDir = ± e₂`). -/
theorem RevolutionFoliation.isAxisParallelToZ_of_isDirichletCAMC_ne_zero
    {R : RevolutionFoliation} {Λ : ℝ}
    (hcamc : R.toCyclicFoliation.IsDirichletCAMC Λ) (hΛ : Λ ≠ 0) :
    IsAxisParallelToZ R.axisDir := by
  have hpar := R.hasParallelPlanes_toCyclicFoliation
  have hdist := CyclicFoliation.hasDistinctPlanes_of_isDirichletCAMC_ne_zero hpar hcamc hΛ
  rcases R.nonempty_domain with ⟨s₀, hs₀⟩
  rcases R.toCyclicFoliation.exists_deriv_inner_center_ne_zero hpar hdist
    (by simpa using hs₀) with ⟨s₁, hs₁_cyc, hderiv_c⟩
  have hs₁ : s₁ ∈ R.domain := by simpa using hs₁_cyc
  have hdh₁ : deriv R.height s₁ ≠ 0 := by
    have hfun : (fun t ↦ inner ℝ (R.toCyclicFoliation.planeNormal s₀)
        (R.toCyclicFoliation.center t)) = fun t ↦ inner ℝ R.axisDir R.axisPoint + R.height t := by
      funext t
      rw [RevolutionFoliation.toCyclicFoliation_planeNormal,
        RevolutionFoliation.toCyclicFoliation_center, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, R.norm_axisDir, one_pow, mul_one]
    rw [hfun] at hderiv_c
    have hhd : DifferentiableAt ℝ R.height s₁ :=
      (R.smooth_height.contDiffAt (R.isOpen_domain.mem_nhds hs₁)).differentiableAt (by simp)
    have hd_eq : deriv (fun t ↦ inner ℝ R.axisDir R.axisPoint + R.height t) s₁ =
        deriv R.height s₁ := by
      have := ((hasDerivAt_const s₁ (inner ℝ R.axisDir R.axisPoint)).fun_add hhd.hasDerivAt).deriv
      simpa only [zero_add] using this
    rwa [hd_eq] at hderiv_c
  by_contra hnot
  let v₃ : ℝ³ := R.axisDir
  let e₂ : ℝ³ := EuclideanSpace.single 2 1
  have hv₃ : ‖v₃‖ = 1 := R.norm_axisDir
  have he₂ : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  let e₃₃ : ℝ := inner ℝ e₂ v₃
  have he₃₃_eq : e₃₃ = v₃ 2 := by simp [e₃₃, e₂, EuclideanSpace.inner_single_left]
  have hv₃_sq : v₃ 0 ^ 2 + v₃ 1 ^ 2 + e₃₃ ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq v₃
    rw [hv₃, one_pow, Fin.sum_univ_three, ← he₃₃_eq] at h; exact h.symm
  have hone_sub_pos : 0 < 1 - e₃₃ ^ 2 := by
    have h01 : ¬ (v₃ 0 = 0 ∧ v₃ 1 = 0) := mt (isAxisParallelToZ_iff_coords hv₃).mpr hnot
    have hpos : 0 < v₃ 0 ^ 2 + v₃ 1 ^ 2 := by
      by_contra hle; push Not at hle
      exact h01 ⟨by nlinarith [sq_nonneg (v₃ 0), sq_nonneg (v₃ 1)],
        by nlinarith [sq_nonneg (v₃ 0), sq_nonneg (v₃ 1)]⟩
    linarith
  let e₁₁ : ℝ := √(1 - e₃₃ ^ 2)
  have he₁₁_pos : 0 < e₁₁ := Real.sqrt_pos.mpr hone_sub_pos
  have he_sq : e₁₁ ^ 2 + e₃₃ ^ 2 = 1 := by
    dsimp [e₁₁]; rw [Real.sq_sqrt hone_sub_pos.le]; ring
  let v₁ : ℝ³ := e₁₁⁻¹ • (e₂ - e₃₃ • v₃)
  let v₂ : ℝ³ := toLp 2 (ofLp v₃ ⨯₃ ofLp v₁)
  have hv₃₁ : inner ℝ v₃ v₁ = 0 := by
    dsimp [v₁]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv₃, one_pow, mul_one, real_inner_comm e₂ v₃]
    change e₁₁⁻¹ * (e₃₃ - e₃₃) = 0; ring
  have hv₁ : ‖v₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq]
    dsimp [v₁]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
    rw [real_inner_self_eq_norm_sq e₂, real_inner_self_eq_norm_sq v₃, he₂, hv₃,
      real_inner_comm e₂ v₃]
    change e₁₁⁻¹ * (e₁₁⁻¹ * (1 ^ 2 - e₃₃ * e₃₃) - e₃₃ * (e₁₁⁻¹ * (e₃₃ - e₃₃ * 1 ^ 2))) = 1
    have : e₁₁ ^ 2 = 1 - e₃₃ ^ 2 := by linarith
    field_simp [he₁₁_pos.ne']; linarith
  have hcr_v := TauCeti.cross_orthonormal hv₃ hv₁ hv₃₁
  have hv₂ : ‖v₂‖ = 1 := hcr_v.1
  have hv₃₂ : inner ℝ v₃ v₂ = 0 := hcr_v.2.1
  have hv₁₂ : inner ℝ v₁ v₂ = 0 := hcr_v.2.2.1
  have hv₂₁ : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, hv₁₂]
  have hv₁₃ : inner ℝ v₁ v₃ = 0 := by rw [real_inner_comm, hv₃₁]
  have hv₂₃ : inner ℝ v₂ v₃ = 0 := by rw [real_inner_comm, hv₃₂]
  have hcr_of := cross_orthonormal_ofLp hv₃ hv₁ hv₃₁
  have hcr12 : toLp 2 (ofLp v₁ ⨯₃ ofLp v₂) = v₃ := by
    change toLp 2 (ofLp v₁ ⨯₃ (ofLp v₃ ⨯₃ ofLp v₁)) = v₃
    rw [← cross_anticomm (ofLp v₃ ⨯₃ ofLp v₁) (ofLp v₁), hcr_of.2, neg_neg, toLp_ofLp]
  have hcr32 : toLp 2 (ofLp v₃ ⨯₃ ofLp v₂) = -v₁ := by
    change toLp 2 (ofLp v₃ ⨯₃ (ofLp v₃ ⨯₃ ofLp v₁)) = -v₁
    rw [← cross_anticomm (ofLp v₃ ⨯₃ ofLp v₁) (ofLp v₃), hcr_of.1]; rfl
  rcases orthonormalFrame_isometry hv₁ hv₂ hv₃ hv₁₂ hv₁₃ hv₂₃ hcr12 with ⟨Q, hQ_apply, hQ_cross⟩
  rcases exists_rot_angle_frame hv₁ hv₂ hv₃ hv₁₂ hv₃₁ rfl hcr32 R.norm_frame1 R.norm_frame2
    R.inner_frame1_frame2 R.axisDir_def.symm with ⟨ψ₀, hfr1, hfr2⟩
  have hQe₂ : Q e₂ = toLp 2 ![e₁₁, 0, e₃₃] := by
    have he₂_eq : e₂ = e₁₁ • v₁ + e₃₃ • v₃ := by
      dsimp [v₁]; rw [smul_smul, mul_inv_cancel₀ he₁₁_pos.ne', one_smul, sub_add_cancel]
    rw [hQ_apply, he₂_eq]
    ext k; fin_cases k <;>
      simp [inner_add_right, real_inner_smul_right, hv₁, hv₃, hv₁₃, hv₂₃, hv₂₁, hv₃₁]
  -- Local C² inverse `g` of `R.height` near `s₁`
  have hh_c2 : ContDiffAt ℝ 2 R.height s₁ :=
    (R.smooth_height.contDiffAt (R.isOpen_domain.mem_nhds hs₁)).of_le (by simp)
  let L : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.equivOfInverse
      (deriv R.height s₁ • ContinuousLinearMap.id ℝ ℝ)
      ((deriv R.height s₁)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun x ↦ by simp [inv_mul_cancel_left₀ hdh₁])
      (fun x ↦ by simp [mul_inv_cancel_left₀ hdh₁])
  have hh_fderiv : HasFDerivAt R.height (L : ℝ →L[ℝ] ℝ) s₁ := by
    have hhd : HasDerivAt R.height (deriv R.height s₁) s₁ :=
      (hh_c2.differentiableAt (by norm_num)).hasDerivAt
    refine hhd.hasFDerivAt.congr_fderiv ?_
    ext; simp [L]
  have hstrict : HasStrictFDerivAt R.height (L : ℝ →L[ℝ] ℝ) s₁ :=
    hh_c2.hasStrictFDerivAt hh_fderiv (by norm_num)
  let g : ℝ → ℝ := hstrict.localInverse R.height L s₁
  let t₁ : ℝ := R.height s₁
  have hg_t1 : g t₁ = s₁ := hstrict.localInverse_apply_image
  have hg_c2 : ContDiffAt ℝ 2 g t₁ := by
    apply (hstrict.toOpenPartialHomeomorph R.height).contDiffAt_symm
      hstrict.image_mem_toOpenPartialHomeomorph_target
    · convert! hh_fderiv
    · convert! hh_c2
  have hg_ri : ∀ᶠ t in 𝓝 t₁, R.height (g t) = t := hstrict.eventually_right_inverse
  have hg_deriv : HasDerivAt g (deriv R.height s₁)⁻¹ t₁ := by
    have hst : HasStrictFDerivAt g (L.symm : ℝ →L[ℝ] ℝ) t₁ := hstrict.to_localInverse
    have hfd := hst.hasFDerivAt.hasDerivAt
    simpa [L] using hfd
  have hdg_ne : deriv g t₁ ≠ 0 := by rw [hg_deriv.deriv]; exact inv_ne_zero hdh₁
  let rTilde : ℝ → ℝ := R.radius ∘ g
  have hrTilde_c2 : ContDiffAt ℝ 2 rTilde t₁ :=
    ((R.smooth_radius.contDiffAt (R.isOpen_domain.mem_nhds (hg_t1 ▸ hs₁))).of_le (by simp)).comp
      t₁ hg_c2
  have hrTilde_pos : 0 < rTilde t₁ := by dsimp [rTilde]; rw [hg_t1]; exact R.radius_pos s₁ hs₁
  let φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![g (q 0), q 1 - ψ₀]
  have hφ_c2 : ∀ θ : ℝ, ContDiffAt ℝ 2 φ (toLp 2 ![t₁, θ]) := fun θ ↦ by
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    have heq : φ = fun q ↦ g (P₀ q) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (P₁ q - ψ₀) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [φ, P₀, P₁]
    rw [heq]
    have hp₀ : P₀ (toLp 2 ![t₁, θ]) = t₁ := by rfl
    exact (((hp₀ ▸ hg_c2).comp _ P₀.contDiff.contDiffAt).smul contDiffAt_const).add
      ((P₁.contDiff.contDiffAt.sub contDiffAt_const).smul contDiffAt_const)
  have hφ_det : ∀ θ : ℝ,
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ (toLp 2 ![t₁, θ]))).det =
        deriv g t₁ := fun θ ↦ by
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    let q : ℝ² := toLp 2 ![t₁, θ]
    have hp₀ : P₀ q = t₁ := by rfl
    have heq : φ = fun y ↦ g (P₀ y) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (P₁ y - ψ₀) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext y; ext i; fin_cases i <;> simp [φ, P₀, P₁]
    have hdg : HasFDerivAt (fun y ↦ g (P₀ y)) (deriv g t₁ • P₀) q :=
      ((hp₀ ▸ hg_deriv.differentiableAt.hasDerivAt).hasFDerivAt.comp q
        P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀, mul_comm])
    have hfd : HasFDerivAt φ
        ((deriv g t₁ • P₀).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          P₁.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) q := by
      rw [heq]
      exact (hdg.smul_const _).fun_add ((P₁.hasFDerivAt.sub_const ψ₀).smul_const _)
    rw [hfd.fderiv, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, P₀, P₁]
  -- Local agreement with `horizCircleParam 0 0 rTilde` near `(t₁, θ)`
  let σ₁ : ℝ² → ℝ³ := horizCircleParam (fun _ ↦ 0) (fun _ ↦ 0) rTilde
  let σ₂ : ℝ² → ℝ³ := Q ∘ (fun x ↦ x + (-R.axisPoint)) ∘ R.toCyclicFoliation.param ∘ φ
  have hev_σ : ∀ θ : ℝ, σ₁ =ᶠ[𝓝 (toLp 2 ![t₁, θ])] σ₂ := fun θ ↦ by
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hp₀ : P₀ (toLp 2 ![t₁, θ]) = t₁ := by rfl
    filter_upwards [P₀.continuous.continuousAt.eventually (hp₀ ▸ hg_ri)] with y hy
    change horizCircleParam (fun _ ↦ 0) (fun _ ↦ 0) rTilde y =
      Q (R.toCyclicFoliation.param (φ y) + (-R.axisPoint))
    have hpar_eq : R.toCyclicFoliation.param (φ y) + (-R.axisPoint) =
        y 0 • v₃ + rTilde (y 0) • (Real.cos (y 1) • v₁ + Real.sin (y 1) • v₂) := by
      rw [CyclicFoliation.param_apply, RevolutionFoliation.toCyclicFoliation_center,
        RevolutionFoliation.toCyclicFoliation_radius, RevolutionFoliation.toCyclicFoliation_frame1,
        RevolutionFoliation.toCyclicFoliation_frame2]
      have hφ0 : φ y 0 = g (y 0) := by rfl
      have hφ1 : φ y 1 = y 1 - ψ₀ := by rfl
      have hy' : R.height (g (y 0)) = y 0 := hy
      rw [hφ0, hφ1, hy']
      have hrot : Real.cos (y 1 - ψ₀) • R.frame1 + Real.sin (y 1 - ψ₀) • R.frame2 =
          Real.cos (y 1) • v₁ + Real.sin (y 1) • v₂ := by
        have hc : Real.cos (y 1) =
            Real.cos (y 1 - ψ₀) * Real.cos ψ₀ - Real.sin (y 1 - ψ₀) * Real.sin ψ₀ := by
          have := Real.cos_add (y 1 - ψ₀) ψ₀; rwa [sub_add_cancel] at this
        have hs : Real.sin (y 1) =
            Real.sin (y 1 - ψ₀) * Real.cos ψ₀ + Real.cos (y 1 - ψ₀) * Real.sin ψ₀ := by
          have := Real.sin_add (y 1 - ψ₀) ψ₀; rwa [sub_add_cancel] at this
        rw [hfr1, hfr2]
        ext k; rw [hc, hs]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hrot]
      change (R.axisPoint + y 0 • v₃) +
        rTilde (y 0) • (Real.cos (y 1) • v₁ + Real.sin (y 1) • v₂) + (-R.axisPoint) = _
      abel
    rw [hpar_eq, hQ_apply]
    ext k; fin_cases k <;>
      simp [inner_add_right, real_inner_smul_right, hv₁, hv₂, hv₃, hv₁₂, hv₁₃, hv₂₃, hv₂₁, hv₃₁,
        hv₃₂]
  -- Apply `rot1_quintic_contradiction` via `horizCircleParam_camc_h2_poly`
  refine rot1_quintic_contradiction (q := deriv rTilde t₁) (H00 := deriv (deriv rTilde) t₁)
    (e₃₃ := e₃₃) hΛ hrTilde_pos he₁₁_pos fun θ hθ ↦ ?_
  let q : ℝ² := toLp 2 ![t₁, θ]
  have hφq : φ q = toLp 2 ![s₁, θ - ψ₀] := by
    ext i; fin_cases i <;> simp [φ, q, hg_t1]
  have hcongr := dirichletAnisotropicMeanCurvatureDir_congr_of_eventuallyEq
    (e := toLp 2 ![e₁₁, 0, e₃₃]) (hev_σ θ)
  have hν_σ1 : inner ℝ (unitNormal σ₁ q) (toLp 2 ![e₁₁, 0, e₃₃]) ≠ 0 := by
    have hnc_ne : normalCross σ₁ q ≠ 0 :=
      normalCross_horizCircleParam_ne_zero (differentiableAt_const (0 : ℝ))
        (differentiableAt_const (0 : ℝ)) (hrTilde_c2.differentiableAt (by norm_num))
        hrTilde_pos.ne' θ
    rw [unitNormal_def, real_inner_smul_left]
    refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hnc_ne)) ?_
    dsimp only [σ₁, q]
    rw [normalCross_horizCircleParam (differentiableAt_const (0 : ℝ))
      (differentiableAt_const (0 : ℝ)) (hrTilde_c2.differentiableAt (by norm_num)) θ,
      inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, deriv_const, zero_mul, add_zero]
    have heq : -rTilde t₁ * Real.cos θ * e₁₁ + -rTilde t₁ * Real.sin θ * 0 +
        rTilde t₁ * deriv rTilde t₁ * e₃₃ =
        rTilde t₁ * (-e₁₁ * Real.cos θ + e₃₃ * deriv rTilde t₁) := by ring
    rw [heq]
    exact mul_ne_zero hrTilde_pos.ne' hθ
  have hR_c2 : ContDiffAt ℝ 2 R.toCyclicFoliation.param (φ q) := by
    rw [hφq]; exact (R.toCyclicFoliation.contDiffAt_param hs₁_cyc (θ - ψ₀)).of_le (by simp)
  have hdet_ne :
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ q)).det ≠ 0 := by
    rw [hφ_det θ]; exact hdg_ne
  have hν_R : unitNormal R.toCyclicFoliation.param (toLp 2 ![s₁, θ - ψ₀]) 2 ≠ 0 := by
    have h1 : inner ℝ (unitNormal σ₂ q) (Q e₂) ≠ 0 := by
      rw [← hcongr.1, hQe₂]; exact hν_σ1
    have h2 : inner ℝ (unitNormal (R.toCyclicFoliation.param ∘ φ) q) e₂ ≠ 0 := by
      have hstep : unitNormal σ₂ q = Q (unitNormal (R.toCyclicFoliation.param ∘ φ) q) := by
        change unitNormal (Q ∘ fun y ↦ (R.toCyclicFoliation.param ∘ φ) y + (-R.axisPoint)) q = _
        rw [unitNormal_comp_isometry Q hQ_cross, unitNormal_add_const]
      rw [hstep, Q.inner_map_map] at h1; exact h1
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · rw [unitNormal_comp_of_det_neg (hR_c2.differentiableAt (by norm_num))
        ((hφ_c2 θ).differentiableAt (by norm_num)) hneg, inner_neg_left, neg_ne_zero, hφq] at h2
      simpa [e₂, EuclideanSpace.inner_single_right] using h2
    · rw [unitNormal_comp_of_det_pos (hR_c2.differentiableAt (by norm_num))
        ((hφ_c2 θ).differentiableAt (by norm_num)) hpos, hφq] at h2
      simpa [e₂, EuclideanSpace.inner_single_right] using h2
  have hΛ_σ1 : dirichletAnisotropicMeanCurvatureDir (toLp 2 ![e₁₁, 0, e₃₃]) σ₁ q = Λ := by
    rw [hcongr.2, ← hQe₂]
    change dirichletAnisotropicMeanCurvatureDir (Q e₂)
      (Q ∘ fun y ↦ (R.toCyclicFoliation.param ∘ φ) y + (-R.axisPoint)) q = Λ
    rw [dirichletAnisotropicMeanCurvatureDir_comp_isometry Q hQ_cross,
      dirichletAnisotropicMeanCurvatureDir_add_const,
      dirichletAnisotropicMeanCurvatureDir_comp_reparam hR_c2 (hφ_c2 θ) hdet_ne,
      hφq, ← dirichletAnisotropicMeanCurvature_def]
    exact ((CyclicFoliation.isDirichletCAMC_iff _ _).mp hcamc).2 s₁ hs₁_cyc (θ - ψ₀) hν_R
  have hpoly := horizCircleParam_camc_h2_poly (a := fun _ ↦ 0) (b := fun _ ↦ 0)
    contDiffAt_const contDiffAt_const hrTilde_c2 hrTilde_pos he_sq
    (by exact hν_σ1) (by exact hΛ_σ1)
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) t₁ = 0 := deriv_const t₁ 0
  have hdd0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) t₁ = 0 := by
    rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0]
    exact deriv_const t₁ 0
  dsimp only at hpoly ⊢
  rw [hd0, hdd0] at hpoly
  simp only [zero_mul, add_zero, zero_add, neg_zero, sub_zero] at hpoly
  exact hpoly

end

end Papers.arxiv_2605_11646

end
