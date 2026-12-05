module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2605_00007.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Piecewise-Constant Guided Green Functions, Shifted Propagators, and AR(1) Covariance

This module formalizes the piecewise-constant (PWC) guided H-PID Green-function ansatz,
closed-form hyperbolic coefficient evolution, shifted-start propagators, and spatial AR(1)
covariance positivity for Mean-Field Path-Integral Diffusion (MF-PID).

## Main declarations

* `Papers.«arxiv-2605.00007».greenMinusGaussian`, `Papers.«arxiv-2605.00007».greenPlusGaussian`:
  Gaussian backward and forward guided Green functions, gradients, Laplacians, and PDE proofs.
* `Papers.«arxiv-2605.00007».thetaPlus`, `Papers.«arxiv-2605.00007».thetaXMinus`,
  `Papers.«arxiv-2605.00007».thetaYMinus`: re-centred linear coefficients and their linear ODEs.
* `Papers.«arxiv-2605.00007».pwcAPlus`, `Papers.«arxiv-2605.00007».pwcAMinusTerminal`,
  `Papers.«arxiv-2605.00007».pwcBMinusTerminal`, `Papers.«arxiv-2605.00007».pwcCMinusTerminal`,
  `Papers.«arxiv-2605.00007».pwcAMinus`, `Papers.«arxiv-2605.00007».pwcBMinus`,
  `Papers.«arxiv-2605.00007».pwcCMinus`, `Papers.«arxiv-2605.00007».pwcThetaPlus`,
  `Papers.«arxiv-2605.00007».pwcThetaXMinus`, `Papers.«arxiv-2605.00007».pwcThetaYMinus`:
  closed-form PWC solutions with endpoint identities, nonsingular positivity, and exact ODEs.
* `Papers.«arxiv-2605.00007».lambdaPlus`, `Papers.«arxiv-2605.00007».lambdaXMinus`,
  `Papers.«arxiv-2605.00007».lambdaYMinus`: scalar shift propagators, resolved shift
  identities, and the backward shift-sign counterexample.
* `Papers.«arxiv-2605.00007».ar1CovMatrix`, `Papers.«arxiv-2605.00007».ar1CovMatrix_isSymm`,
  `Papers.«arxiv-2605.00007».ar1CovMatrix_posDef`: spatial AR(1) covariance matrix, lower
  Cholesky factor, symmetry, and positive definiteness.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 817-822, 1422-1461, 1506-1586, and 1627-1652 in
  `arXiv:2605.00007` (v1).

## Formalization notes

* In `SI:eq:theta-shifted` (`mf_arXiv02_23_26.tex`, lines 1644-1646), the backward shifted
  relations write `+ λ_x^{(-)}(t) z` and `+ λ_y^{(-)}(t) z`, whereas linearity of the PWC
  formulas gives `- λ_x^{(-)}(t) z` and `- λ_y^{(-)}(t) z`. See
  `Papers.«arxiv-2605.00007».erratum4a_backward_shift_sign_counterexample` and
  `Papers/arxiv-2605.00007/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_00007

open InnerProductSpace
open scoped RealInnerProductSpace Laplacian Gradient Matrix Topology

section GaussianGreen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Guided Gaussian backward Green function (`SI:eq:G-minus`). -/
noncomputable def greenMinusGaussian (aMinus bMinus cMinus : ℝ) (rMinus sMinus : E)
    (ZMinus : ℝ) (ν x y : E) : ℝ :=
  ZMinus * Real.exp (-(aMinus / 2) * ‖x - ν‖ ^ 2 + bMinus * ⟪x - ν, y - ν⟫ -
    (cMinus / 2) * ‖y - ν‖ ^ 2 + ⟪rMinus, x - ν⟫ + ⟪sMinus, y - ν⟫)

@[simp]
theorem greenMinusGaussian_apply (aMinus bMinus cMinus : ℝ) (rMinus sMinus : E)
    (ZMinus : ℝ) (ν x y : E) :
    greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν x y =
      ZMinus * Real.exp (-(aMinus / 2) * ‖x - ν‖ ^ 2 + bMinus * ⟪x - ν, y - ν⟫ -
        (cMinus / 2) * ‖y - ν‖ ^ 2 + ⟪rMinus, x - ν⟫ + ⟪sMinus, y - ν⟫) := by rfl

/-- Guided Gaussian forward Green function (`SI:eq:G-plus`). -/
noncomputable def greenPlusGaussian (aPlus : ℝ) (sPlus : E) (ZPlus : ℝ) (ν y : E) : ℝ :=
  ZPlus * Real.exp (-(aPlus / 2) * ‖y - ν‖ ^ 2 + ⟪sPlus, y - ν⟫)

@[simp]
theorem greenPlusGaussian_apply (aPlus : ℝ) (sPlus : E) (ZPlus : ℝ) (ν y : E) :
    greenPlusGaussian aPlus sPlus ZPlus ν y =
      ZPlus * Real.exp (-(aPlus / 2) * ‖y - ν‖ ^ 2 + ⟪sPlus, y - ν⟫) := by rfl

private theorem hasGradientAt_quadExp_exponent_aux [CompleteSpace E]
    (a C : ℝ) (v ν x : E) :
    HasGradientAt (fun z ↦ -(a / 2) * ‖z - ν‖ ^ 2 + ⟪v, z - ν⟫ + C)
      ((-a) • (x - ν) + v) x := by
  have h1f := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_guidedQuadPotential (-a) ν x)
  have hfn : guidedQuadPotential (-a) ν = fun z ↦ -(a / 2) * ‖z - ν‖ ^ 2 := by
    ext z; simp [guidedQuadPotential_apply]; ring
  rw [hfn] at h1f
  have h2 : HasFDerivAt (fun z ↦ ⟪v, z - ν⟫) (toDual ℝ E v) x := by
    refine ((innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const ν)).congr_fderiv ?_
    ext w; simp [toDual_apply_apply, innerSL_apply_apply]
  have hq := (h1f.add h2).add_const C
  rw [← map_add] at hq
  exact hasGradientAt_iff_hasFDerivAt.mpr hq

private theorem hasGradientAt_quadExp_aux [CompleteSpace E] (a Z C : ℝ) (v ν x : E) :
    HasGradientAt (fun z ↦ Z * Real.exp (-(a / 2) * ‖z - ν‖ ^ 2 + ⟪v, z - ν⟫ + C))
      ((Z * Real.exp (-(a / 2) * ‖x - ν‖ ^ 2 + ⟪v, x - ν⟫ + C)) •
        ((-a) • (x - ν) + v)) x := by
  let q : E → ℝ := fun z ↦ -(a / 2) * ‖z - ν‖ ^ 2 + ⟪v, z - ν⟫ + C
  have hq := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadExp_exponent_aux a C v ν x)
  have hfd := ((Real.hasDerivAt_exp (q x)).const_mul Z).comp_hasFDerivAt x hq
  rw [← map_smul] at hfd
  exact hasGradientAt_iff_hasFDerivAt.mpr hfd

private theorem contDiff_quadExp_exponent_aux (a C : ℝ) (v ν : E) :
    ContDiff ℝ 2 (fun z : E ↦ -(a / 2) * ‖z - ν‖ ^ 2 + ⟪v, z - ν⟫ + C) :=
  ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add
    ((innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const))).add contDiff_const

private theorem laplacian_quadExp_aux [FiniteDimensional ℝ E] (a Z C : ℝ) (v ν x : E) :
    Δ (fun z ↦ Z * Real.exp (-(a / 2) * ‖z - ν‖ ^ 2 + ⟪v, z - ν⟫ + C)) x =
      (Z * Real.exp (-(a / 2) * ‖x - ν‖ ^ 2 + ⟪v, x - ν⟫ + C)) *
        (‖(-a) • (x - ν) + v‖ ^ 2 - (Module.finrank ℝ E : ℝ) * a) := by
  let q : E → ℝ := fun z ↦ -(a / 2) * ‖z - ν‖ ^ 2 + ⟪v, z - ν⟫ + C
  have hqC2 : ContDiff ℝ 2 q := contDiff_quadExp_exponent_aux a C v ν
  have hqGrad : ∀ z, ∇ q z = (-a) • (z - ν) + v := fun z ↦
    (hasGradientAt_quadExp_exponent_aux a C v ν z).gradient
  have hΔq : Δ q x = -((Module.finrank ℝ E : ℝ) * a) := by
    rw [← TauCeti.PDE.pointwiseDiv_gradient]
    have hfn : ∇ q = fun z ↦ (-a) • z + (a • ν + v) := by ext z; rw [hqGrad z]; module
    have hfd : fderiv ℝ (fun z : E ↦ (-a) • z + (a • ν + v)) x =
        (-a) • ContinuousLinearMap.id ℝ E :=
      (((hasFDerivAt_id x).const_smul (-a)).add_const (a • ν + v)).fderiv
    rw [hfn, TauCeti.PDE.pointwiseDiv_apply, hfd]
    change LinearMap.trace ℝ E ((-a) • LinearMap.id) = -((Module.finrank ℝ E : ℝ) * a)
    rw [map_smul, LinearMap.trace_id, smul_eq_mul]; ring
  have hcomp : Δ (Real.exp ∘ q) x = Real.exp (q x) * (‖∇ q x‖ ^ 2 + Δ q x) := by
    rw [(Real.contDiff_exp.contDiffAt (x := q x)).laplacian_comp hqC2.contDiffAt,
      Real.deriv_exp, Real.deriv_exp]; ring
  have hZ : Δ (fun z ↦ Z * Real.exp (q z)) x = Z * Δ (Real.exp ∘ q) x := by
    have hC2 := Real.contDiff_exp.contDiffAt.comp x hqC2.contDiffAt
    simpa using (contDiffAt_const (c := Z)).laplacian_fun_mul hC2
  rw [hZ, hcomp, hqGrad x, hΔq]; dsimp [q]; ring

private theorem greenPlusGaussian_eq_quadExp_aux (aPlus : ℝ) (sPlus : E) (ZPlus : ℝ) (ν : E) :
    greenPlusGaussian aPlus sPlus ZPlus ν =
      fun z ↦ ZPlus * Real.exp (-(aPlus / 2) * ‖z - ν‖ ^ 2 + ⟪sPlus, z - ν⟫ + 0) := by
  ext z; simp [greenPlusGaussian_apply]

theorem hasGradientAt_greenPlusGaussian [CompleteSpace E]
    (aPlus : ℝ) (sPlus : E) (ZPlus : ℝ) (ν y : E) :
    HasGradientAt (greenPlusGaussian aPlus sPlus ZPlus ν)
      (greenPlusGaussian aPlus sPlus ZPlus ν y • ((-aPlus) • (y - ν) + sPlus)) y := by
  rw [greenPlusGaussian_eq_quadExp_aux]; exact hasGradientAt_quadExp_aux aPlus ZPlus 0 sPlus ν y

theorem gradient_greenPlusGaussian [CompleteSpace E]
    (aPlus : ℝ) (sPlus : E) (ZPlus : ℝ) (ν y : E) :
    ∇ (greenPlusGaussian aPlus sPlus ZPlus ν) y =
      greenPlusGaussian aPlus sPlus ZPlus ν y • ((-aPlus) • (y - ν) + sPlus) :=
  (hasGradientAt_greenPlusGaussian aPlus sPlus ZPlus ν y).gradient

theorem laplacian_greenPlusGaussian [FiniteDimensional ℝ E]
    (aPlus : ℝ) (sPlus : E) (ZPlus : ℝ) (ν y : E) :
    Δ (greenPlusGaussian aPlus sPlus ZPlus ν) y =
      greenPlusGaussian aPlus sPlus ZPlus ν y *
        (‖(-aPlus) • (y - ν) + sPlus‖ ^ 2 - (Module.finrank ℝ E : ℝ) * aPlus) := by
  rw [greenPlusGaussian_eq_quadExp_aux]; exact laplacian_quadExp_aux aPlus ZPlus 0 sPlus ν y

private theorem greenMinusGaussian_eq_quadExp_aux (aMinus bMinus cMinus : ℝ)
    (rMinus sMinus : E) (ZMinus : ℝ) (ν y : E) :
    (fun z ↦ greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν z y) =
      fun z ↦ ZMinus * Real.exp (-(aMinus / 2) * ‖z - ν‖ ^ 2 +
        ⟪bMinus • (y - ν) + rMinus, z - ν⟫ + (-(cMinus / 2) * ‖y - ν‖ ^ 2 + ⟪sMinus, y - ν⟫)) := by
  ext z
  rw [greenMinusGaussian_apply, inner_add_left, real_inner_smul_left,
    real_inner_comm (y - ν) (z - ν)]
  ring_nf

theorem hasGradientAt_greenMinusGaussian [CompleteSpace E]
    (aMinus bMinus cMinus : ℝ) (rMinus sMinus : E) (ZMinus : ℝ) (ν x y : E) :
    HasGradientAt (fun z ↦ greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν z y)
      (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν x y •
        ((-aMinus) • (x - ν) + bMinus • (y - ν) + rMinus)) x := by
  have h := hasGradientAt_quadExp_aux aMinus ZMinus
    (-(cMinus / 2) * ‖y - ν‖ ^ 2 + ⟪sMinus, y - ν⟫) (bMinus • (y - ν) + rMinus) ν x
  have hpt := congr_fun (greenMinusGaussian_eq_quadExp_aux aMinus bMinus cMinus rMinus sMinus
    ZMinus ν y) x
  have heqv : (-aMinus) • (x - ν) + bMinus • (y - ν) + rMinus =
      (-aMinus) • (x - ν) + (bMinus • (y - ν) + rMinus) := add_assoc _ _ _
  rw [greenMinusGaussian_eq_quadExp_aux, hpt, heqv]; exact h

theorem gradient_greenMinusGaussian [CompleteSpace E]
    (aMinus bMinus cMinus : ℝ) (rMinus sMinus : E) (ZMinus : ℝ) (ν x y : E) :
    ∇ (fun z ↦ greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν z y) x =
      greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν x y •
        ((-aMinus) • (x - ν) + bMinus • (y - ν) + rMinus) :=
  (hasGradientAt_greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν x y).gradient

theorem laplacian_greenMinusGaussian [FiniteDimensional ℝ E]
    (aMinus bMinus cMinus : ℝ) (rMinus sMinus : E) (ZMinus : ℝ) (ν x y : E) :
    Δ (fun z ↦ greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν z y) x =
      greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus ν x y *
        (‖(-aMinus) • (x - ν) + bMinus • (y - ν) + rMinus‖ ^ 2 -
          (Module.finrank ℝ E : ℝ) * aMinus) := by
  have h := laplacian_quadExp_aux aMinus ZMinus
    (-(cMinus / 2) * ‖y - ν‖ ^ 2 + ⟪sMinus, y - ν⟫) (bMinus • (y - ν) + rMinus) ν x
  have hpt := congr_fun (greenMinusGaussian_eq_quadExp_aux aMinus bMinus cMinus rMinus sMinus
    ZMinus ν y) x
  have heqv : (-aMinus) • (x - ν) + bMinus • (y - ν) + rMinus =
      (-aMinus) • (x - ν) + (bMinus • (y - ν) + rMinus) := add_assoc _ _ _
  rw [greenMinusGaussian_eq_quadExp_aux, hpt, heqv]; exact h

private theorem norm_neg_smul_add_sq_aux (a : ℝ) (u v : E) :
    ‖(-a) • u + v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 - 2 * a * ⟪v, u⟫ + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_comm u v]; ring

private theorem norm_neg_smul_add_smul_add_sq_aux (a b : ℝ) (u w r : E) :
    ‖(-a) • u + b • w + r‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 - 2 * a * b * ⟪u, w⟫ + b ^ 2 * ‖w‖ ^ 2 -
        2 * a * ⟪r, u⟫ + 2 * b * ⟪r, w⟫ + ‖r‖ ^ 2 := by
  rw [add_assoc, norm_neg_smul_add_sq_aux, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm w u, real_inner_comm w r]; ring

/-- The forward Gaussian ansatz solves `IsForwardGreenSolutionAt` with zero base drift and
constant `(β, ν)` under the forward Riccati and linear ODEs (`SI:eq:riccati-abc`). -/
theorem greenPlusGaussian_isForwardGreenSolutionAt {ι : Type*} [Fintype ι]
    (ν : EuclideanSpace ℝ ι) (β : ℝ) (aPlus ZPlus : ℝ → ℝ)
    (sPlus : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (haPlus : HasDerivAt aPlus (β - aPlus t ^ 2) t)
    (hsPlus : HasDerivAt sPlus (-(aPlus t) • sPlus t) t)
    (hZPlus : HasDerivAt ZPlus
      ((-(Fintype.card ι : ℝ) / 2 * aPlus t + (1 / 2 : ℝ) * ‖sPlus t‖ ^ 2) * ZPlus t) t)
    (y : EuclideanSpace ℝ ι) :
    IsForwardGreenSolutionAt (fun _ z ↦ guidedQuadPotential β ν z) (fun _ _ ↦ 0)
      (fun s z ↦ greenPlusGaussian (aPlus s) (sPlus s) (ZPlus s) ν z) t y := by
  rw [isForwardGreenSolutionAt_iff]
  simp only [smul_zero, TauCeti.PDE.pointwiseDiv_const, neg_zero, zero_add]
  let q : ℝ → ℝ := fun s ↦ -(aPlus s / 2) * ‖y - ν‖ ^ 2 + ⟪sPlus s, y - ν⟫
  have hinner : HasDerivAt (fun s ↦ ⟪sPlus s, y - ν⟫) ⟪-(aPlus t) • sPlus t, y - ν⟫ t :=
    (hsPlus.inner ℝ (hasDerivAt_const t (y - ν))).congr_deriv (by simp)
  have hq : HasDerivAt q
      (-((β - aPlus t ^ 2) / 2) * ‖y - ν‖ ^ 2 + ⟪-(aPlus t) • sPlus t, y - ν⟫) t :=
    ((haPlus.div_const 2).neg.mul_const (‖y - ν‖ ^ 2)).add hinner
  have hG : HasDerivAt (fun s ↦ greenPlusGaussian (aPlus s) (sPlus s) (ZPlus s) ν y)
      ((-(Fintype.card ι : ℝ) / 2 * aPlus t + (1 / 2 : ℝ) * ‖sPlus t‖ ^ 2) * ZPlus t *
        Real.exp (q t) + ZPlus t * (Real.exp (q t) *
          (-((β - aPlus t ^ 2) / 2) * ‖y - ν‖ ^ 2 + ⟪-(aPlus t) • sPlus t, y - ν⟫))) t := by
    have hfun : (fun s ↦ greenPlusGaussian (aPlus s) (sPlus s) (ZPlus s) ν y) =
        fun s ↦ ZPlus s * Real.exp (q s) := by ext s; simp [greenPlusGaussian_apply, q]
    rw [hfun]; exact hZPlus.mul ((Real.hasDerivAt_exp (q t)).comp t hq)
  rw [hG.deriv, laplacian_greenPlusGaussian, greenPlusGaussian_apply, guidedQuadPotential_apply,
    finrank_euclideanSpace, norm_neg_smul_add_sq_aux, real_inner_smul_left]
  dsimp [q]; ring

/-- The backward Gaussian ansatz solves `IsLinearHJBSolutionAt` with zero base drift and
constant `(β, ν)` under the backward Riccati and linear ODEs (`SI:eq:riccati-abc`). -/
theorem greenMinusGaussian_isLinearHJBSolutionAt {ι : Type*} [Fintype ι]
    (ν : EuclideanSpace ℝ ι) (β : ℝ)
    (aMinus bMinus cMinus ZMinus : ℝ → ℝ) (rMinus sMinus : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (haMinus : HasDerivAt aMinus (aMinus t ^ 2 - β) t)
    (hbMinus : HasDerivAt bMinus (aMinus t * bMinus t) t)
    (hcMinus : HasDerivAt cMinus (bMinus t ^ 2) t)
    (hrMinus : HasDerivAt rMinus (aMinus t • rMinus t) t)
    (hsMinus : HasDerivAt sMinus (-(bMinus t) • rMinus t) t)
    (hZMinus : HasDerivAt ZMinus
      (((Fintype.card ι : ℝ) / 2 * aMinus t - (1 / 2 : ℝ) * ‖rMinus t‖ ^ 2) * ZMinus t) t)
    (x y : EuclideanSpace ℝ ι) :
    IsLinearHJBSolutionAt (fun _ z ↦ guidedQuadPotential β ν z) (fun _ _ ↦ 0)
      (fun s z ↦ greenMinusGaussian (aMinus s) (bMinus s) (cMinus s) (rMinus s) (sMinus s)
        (ZMinus s) ν z y) t x := by
  rw [isLinearHJBSolutionAt_iff]; simp only [inner_zero_left, zero_add]
  let q : ℝ → ℝ := fun s ↦ -(aMinus s / 2) * ‖x - ν‖ ^ 2 + bMinus s * ⟪x - ν, y - ν⟫ -
    (cMinus s / 2) * ‖y - ν‖ ^ 2 + ⟪rMinus s, x - ν⟫ + ⟪sMinus s, y - ν⟫
  have hir : HasDerivAt (fun s ↦ ⟪rMinus s, x - ν⟫) ⟪aMinus t • rMinus t, x - ν⟫ t :=
    (hrMinus.inner ℝ (hasDerivAt_const t (x - ν))).congr_deriv (by simp)
  have his : HasDerivAt (fun s ↦ ⟪sMinus s, y - ν⟫) ⟪-(bMinus t) • rMinus t, y - ν⟫ t :=
    (hsMinus.inner ℝ (hasDerivAt_const t (y - ν))).congr_deriv (by simp)
  have hq : HasDerivAt q
      (-((aMinus t ^ 2 - β) / 2) * ‖x - ν‖ ^ 2 + (aMinus t * bMinus t) * ⟪x - ν, y - ν⟫ -
        (bMinus t ^ 2 / 2) * ‖y - ν‖ ^ 2 + ⟪aMinus t • rMinus t, x - ν⟫ +
        ⟪-(bMinus t) • rMinus t, y - ν⟫) t :=
    ((((((haMinus.div_const 2).neg.mul_const (‖x - ν‖ ^ 2)).add
      (hbMinus.mul_const ⟪x - ν, y - ν⟫)).sub
      ((hcMinus.div_const 2).mul_const (‖y - ν‖ ^ 2))).add hir).add his)
  have hG : HasDerivAt
      (fun s ↦ greenMinusGaussian (aMinus s) (bMinus s) (cMinus s) (rMinus s) (sMinus s)
        (ZMinus s) ν x y)
      (((Fintype.card ι : ℝ) / 2 * aMinus t - (1 / 2 : ℝ) * ‖rMinus t‖ ^ 2) * ZMinus t *
        Real.exp (q t) + ZMinus t * (Real.exp (q t) *
          (-((aMinus t ^ 2 - β) / 2) * ‖x - ν‖ ^ 2 + (aMinus t * bMinus t) * ⟪x - ν, y - ν⟫ -
            (bMinus t ^ 2 / 2) * ‖y - ν‖ ^ 2 + ⟪aMinus t • rMinus t, x - ν⟫ +
            ⟪-(bMinus t) • rMinus t, y - ν⟫))) t := by
    have hfun : (fun s ↦ greenMinusGaussian (aMinus s) (bMinus s) (cMinus s) (rMinus s)
        (sMinus s) (ZMinus s) ν x y) = fun s ↦ ZMinus s * Real.exp (q s) := by
      ext s; simp [greenMinusGaussian_apply, q]
    rw [hfun]; exact hZMinus.mul ((Real.hasDerivAt_exp (q t)).comp t hq)
  rw [hG.deriv, laplacian_greenMinusGaussian, greenMinusGaussian_apply, guidedQuadPotential_apply,
    finrank_euclideanSpace, norm_neg_smul_add_smul_add_sq_aux, real_inner_smul_left,
    real_inner_smul_left]
  dsimp [q]; ring

section ThetaCoefficients

variable {V : Type*}

/-- Re-centred forward linear coefficient $\theta_t^{(+)} = s_t^{(+)} + a_t^{(+)} \nu$
(`SI:eq:theta-def`). -/
def thetaPlus [AddCommGroup V] [Module ℝ V] (sPlus : V) (aPlus : ℝ) (ν : V) : V :=
  sPlus + aPlus • ν

@[simp]
theorem thetaPlus_apply [AddCommGroup V] [Module ℝ V] (sPlus : V) (aPlus : ℝ) (ν : V) :
    thetaPlus sPlus aPlus ν = sPlus + aPlus • ν := by rfl

/-- Re-centred backward $x$-linear coefficient (`SI:eq:theta-def`). -/
def thetaXMinus [AddCommGroup V] [Module ℝ V] (rMinus : V) (aMinus bMinus : ℝ) (ν : V) : V :=
  rMinus + (aMinus - bMinus) • ν

@[simp]
theorem thetaXMinus_apply [AddCommGroup V] [Module ℝ V]
    (rMinus : V) (aMinus bMinus : ℝ) (ν : V) :
    thetaXMinus rMinus aMinus bMinus ν = rMinus + (aMinus - bMinus) • ν := by rfl

/-- Re-centred backward $y$-linear coefficient (`SI:eq:theta-def`). -/
def thetaYMinus [AddCommGroup V] [Module ℝ V] (sMinus : V) (cMinus bMinus : ℝ) (ν : V) : V :=
  sMinus + (cMinus - bMinus) • ν

@[simp]
theorem thetaYMinus_apply [AddCommGroup V] [Module ℝ V]
    (sMinus : V) (cMinus bMinus : ℝ) (ν : V) :
    thetaYMinus sMinus cMinus bMinus ν = sMinus + (cMinus - bMinus) • ν := by rfl

theorem hasDerivAt_thetaPlus [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : ℝ) (ν : V) (aPlus : ℝ → ℝ) (sPlus : ℝ → V) (t : ℝ)
    (ha : HasDerivAt aPlus (β - aPlus t ^ 2) t)
    (hs : HasDerivAt sPlus (-(aPlus t) • sPlus t) t) :
    HasDerivAt (fun τ ↦ thetaPlus (sPlus τ) (aPlus τ) ν)
      (-(aPlus t) • thetaPlus (sPlus t) (aPlus t) ν + β • ν) t := by
  refine (hs.add (ha.smul_const ν)).congr_deriv ?_
  rw [thetaPlus_apply, sq]; module

theorem hasDerivAt_thetaXMinus [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : ℝ) (ν : V) (aMinus bMinus : ℝ → ℝ) (rMinus : ℝ → V) (t : ℝ)
    (ha : HasDerivAt aMinus (aMinus t ^ 2 - β) t)
    (hb : HasDerivAt bMinus (aMinus t * bMinus t) t)
    (hr : HasDerivAt rMinus (aMinus t • rMinus t) t) :
    HasDerivAt (fun τ ↦ thetaXMinus (rMinus τ) (aMinus τ) (bMinus τ) ν)
      (aMinus t • thetaXMinus (rMinus t) (aMinus t) (bMinus t) ν - β • ν) t := by
  refine (hr.add ((ha.sub hb).smul_const ν)).congr_deriv ?_
  rw [thetaXMinus_apply, sq]; module

theorem hasDerivAt_thetaYMinus [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : V) (aMinus bMinus cMinus : ℝ → ℝ) (rMinus sMinus : ℝ → V) (t : ℝ)
    (hb : HasDerivAt bMinus (aMinus t * bMinus t) t)
    (hc : HasDerivAt cMinus (bMinus t ^ 2) t)
    (hs : HasDerivAt sMinus (-(bMinus t) • rMinus t) t) :
    HasDerivAt (fun τ ↦ thetaYMinus (sMinus τ) (cMinus τ) (bMinus τ) ν)
      (-(bMinus t) • thetaXMinus (rMinus t) (aMinus t) (bMinus t) ν) t := by
  refine (hs.add ((hc.sub hb).smul_const ν)).congr_deriv ?_
  rw [thetaXMinus_apply, sq]; module

end ThetaCoefficients

end GaussianGreen

section PWCClosedForms

private theorem hasDerivAt_const_sub_mul_aux (ω t₁ t : ℝ) :
    HasDerivAt (fun s ↦ ω * (t₁ - s)) (-ω) t :=
  ((((hasDerivAt_id t).const_sub t₁).const_mul ω).congr_deriv (by ring))

private theorem hasDerivAt_linear_shift_aux (ω t₀ φ t : ℝ) :
    HasDerivAt (fun s ↦ ω * (s - t₀) + φ) ω t :=
  ((((hasDerivAt_id t).sub_const t₀).const_mul ω).add_const φ).congr_deriv (by ring)

/-- PWC forward quadratic Riccati coefficient (`SI:eq:a-plus-pwc`). -/
noncomputable def pwcAPlus (β t₀ φ t : ℝ) : ℝ :=
  let ω := Real.sqrt β
  ω * Real.cosh (ω * (t - t₀) + φ) / Real.sinh (ω * (t - t₀) + φ)

@[simp]
theorem pwcAPlus_apply (β t₀ φ t : ℝ) :
    pwcAPlus β t₀ φ t =
      Real.sqrt β * Real.cosh (Real.sqrt β * (t - t₀) + φ) /
        Real.sinh (Real.sqrt β * (t - t₀) + φ) := by rfl

theorem pwcAPlus_at_left (β t₀ φ : ℝ) :
    pwcAPlus β t₀ φ t₀ = Real.sqrt β * Real.cosh φ / Real.sinh φ := by simp [pwcAPlus_apply]

theorem pwcAPlus_hasDerivAt {β t₀ φ t : ℝ} (hβ : 0 < β)
    (harg : Real.sqrt β * (t - t₀) + φ ≠ 0) :
    HasDerivAt (pwcAPlus β t₀ φ) (β - pwcAPlus β t₀ φ t ^ 2) t := by
  let u : ℝ → ℝ := fun s ↦ Real.sqrt β * (s - t₀) + φ
  have hu : HasDerivAt u (Real.sqrt β) t := hasDerivAt_linear_shift_aux _ t₀ φ t
  have hsinh : Real.sinh (u t) ≠ 0 := Real.sinh_ne_zero.mpr harg
  have hq := ((((Real.hasDerivAt_cosh (u t)).comp t hu).const_mul (Real.sqrt β)).div
    ((Real.hasDerivAt_sinh (u t)).comp t hu) hsinh).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hq.congr_deriv ?_
  have hpwc : pwcAPlus β t₀ φ t = Real.sqrt β * Real.cosh (u t) / Real.sinh (u t) := by
    rw [pwcAPlus_apply]
  have hch := Real.cosh_sq' (u t)
  have hω2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  simp only [Function.comp_apply]
  rw [hpwc]
  field_simp
  rw [hch, hω2]; ring

/-- Terminal-interval backward quadratic coefficient $a^{(-)}(t)$ (`SI:eq:abc-terminal`). -/
noncomputable def pwcAMinusTerminal (β t : ℝ) : ℝ :=
  let ω := Real.sqrt β
  ω * Real.cosh (ω * (1 - t)) / Real.sinh (ω * (1 - t))

@[simp]
theorem pwcAMinusTerminal_apply (β t : ℝ) :
    pwcAMinusTerminal β t =
      Real.sqrt β * Real.cosh (Real.sqrt β * (1 - t)) / Real.sinh (Real.sqrt β * (1 - t)) := by
  rfl

/-- Terminal-interval backward cross coefficient $b^{(-)}(t)$ (`SI:eq:abc-terminal`). -/
noncomputable def pwcBMinusTerminal (β t : ℝ) : ℝ :=
  let ω := Real.sqrt β
  ω / Real.sinh (ω * (1 - t))

@[simp]
theorem pwcBMinusTerminal_apply (β t : ℝ) :
    pwcBMinusTerminal β t = Real.sqrt β / Real.sinh (Real.sqrt β * (1 - t)) := by rfl

/-- Terminal-interval backward $y$-quadratic coefficient $c^{(-)}(t)$ (`SI:eq:abc-terminal`). -/
noncomputable def pwcCMinusTerminal (β t : ℝ) : ℝ :=
  pwcAMinusTerminal β t

@[simp]
theorem pwcCMinusTerminal_apply (β t : ℝ) :
    pwcCMinusTerminal β t =
      Real.sqrt β * Real.cosh (Real.sqrt β * (1 - t)) / Real.sinh (Real.sqrt β * (1 - t)) := by
  rfl

theorem pwcCMinusTerminal_eq_pwcAMinusTerminal (β t : ℝ) :
    pwcCMinusTerminal β t = pwcAMinusTerminal β t := by rfl

theorem pwcAMinusTerminal_sq_sub_beta {β t : ℝ} (hβ : 0 < β) (ht : t < 1) :
    pwcAMinusTerminal β t ^ 2 - β = pwcBMinusTerminal β t ^ 2 := by
  have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsinh : Real.sinh (Real.sqrt β * (1 - t)) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos hω (sub_pos.mpr ht)).ne'
  rw [pwcAMinusTerminal_apply, pwcBMinusTerminal_apply]
  field_simp
  rw [Real.cosh_sq', Real.sq_sqrt hβ.le]; ring

theorem pwcAMinusTerminal_hasDerivAt {β t : ℝ} (hβ : 0 < β) (ht : t < 1) :
    HasDerivAt (pwcAMinusTerminal β) (pwcAMinusTerminal β t ^ 2 - β) t := by
  have hu := hasDerivAt_const_sub_mul_aux (Real.sqrt β) 1 t
  have hsinh : Real.sinh (Real.sqrt β * (1 - t)) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hβ) (sub_pos.mpr ht)).ne'
  have hq := ((((Real.hasDerivAt_cosh _).comp t hu).const_mul (Real.sqrt β)).div
    ((Real.hasDerivAt_sinh _).comp t hu) hsinh).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hq.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [pwcAMinusTerminal_apply]
  field_simp
  rw [Real.cosh_sq', Real.sq_sqrt hβ.le]; ring

theorem pwcBMinusTerminal_hasDerivAt {β t : ℝ} (hβ : 0 < β) (ht : t < 1) :
    HasDerivAt (pwcBMinusTerminal β) (pwcAMinusTerminal β t * pwcBMinusTerminal β t) t := by
  have hu := hasDerivAt_const_sub_mul_aux (Real.sqrt β) 1 t
  have hsinh : Real.sinh (Real.sqrt β * (1 - t)) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hβ) (sub_pos.mpr ht)).ne'
  have hq := ((hasDerivAt_const t (Real.sqrt β)).div
    ((Real.hasDerivAt_sinh _).comp t hu) hsinh).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hq.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [pwcAMinusTerminal_apply, pwcBMinusTerminal_apply]
  field_simp; ring

theorem pwcCMinusTerminal_hasDerivAt {β t : ℝ} (hβ : 0 < β) (ht : t < 1) :
    HasDerivAt (pwcCMinusTerminal β) (pwcBMinusTerminal β t ^ 2) t := by
  rw [← pwcAMinusTerminal_sq_sub_beta hβ ht]
  exact pwcAMinusTerminal_hasDerivAt hβ ht

/-- Earlier-interval PWC backward coefficient $a^{(-)}(t)$ (`SI:eq:a-minus-pwc`). -/
noncomputable def pwcAMinus (β t₁ a₁ t : ℝ) : ℝ :=
  let ω := Real.sqrt β
  ω * (a₁ + ω * Real.tanh (ω * (t₁ - t))) / (ω + a₁ * Real.tanh (ω * (t₁ - t)))

@[simp]
theorem pwcAMinus_apply (β t₁ a₁ t : ℝ) :
    pwcAMinus β t₁ a₁ t =
      Real.sqrt β * (a₁ + Real.sqrt β * Real.tanh (Real.sqrt β * (t₁ - t))) /
        (Real.sqrt β + a₁ * Real.tanh (Real.sqrt β * (t₁ - t))) := by rfl

theorem pwcAMinus_at_right {β : ℝ} (hβ : 0 < β) (t₁ a₁ : ℝ) :
    pwcAMinus β t₁ a₁ t₁ = a₁ := by
  have hω : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  simp [pwcAMinus_apply, hω]

/-- Earlier-interval PWC backward coefficient $b^{(-)}(t)$ (`SI:eq:b-minus-pwc`). -/
noncomputable def pwcBMinus (β t₁ a₁ b₁ t : ℝ) : ℝ :=
  b₁ * Real.sqrt ((β - pwcAMinus β t₁ a₁ t ^ 2) / (β - a₁ ^ 2))

@[simp]
theorem pwcBMinus_apply (β t₁ a₁ b₁ t : ℝ) :
    pwcBMinus β t₁ a₁ b₁ t =
      b₁ * Real.sqrt ((β - pwcAMinus β t₁ a₁ t ^ 2) / (β - a₁ ^ 2)) := by rfl

theorem pwcBMinus_at_right {β t₁ a₁ b₁ : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β) :
    pwcBMinus β t₁ a₁ b₁ t₁ = b₁ := by
  have hsub : β - a₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [pwcBMinus_apply, pwcAMinus_at_right hβ, div_self hsub, Real.sqrt_one, mul_one]

/-- Earlier-interval PWC backward coefficient $c^{(-)}(t)$ (`SI:eq:c-minus-pwc`). -/
noncomputable def pwcCMinus (β t₁ a₁ b₁ c₁ t : ℝ) : ℝ :=
  c₁ + b₁ ^ 2 / (β - a₁ ^ 2) * (a₁ - pwcAMinus β t₁ a₁ t)

@[simp]
theorem pwcCMinus_apply (β t₁ a₁ b₁ c₁ t : ℝ) :
    pwcCMinus β t₁ a₁ b₁ c₁ t =
      c₁ + b₁ ^ 2 / (β - a₁ ^ 2) * (a₁ - pwcAMinus β t₁ a₁ t) := by rfl

theorem pwcCMinus_at_right {β : ℝ} (hβ : 0 < β) (t₁ a₁ b₁ c₁ : ℝ) :
    pwcCMinus β t₁ a₁ b₁ c₁ t₁ = c₁ := by
  rw [pwcCMinus_apply, pwcAMinus_at_right hβ, sub_self, mul_zero, add_zero]

theorem pwcDenom_pos {β t₁ a₁ t : ℝ} (hβ : 0 < β) (ha : 0 ≤ a₁) (ht : t ≤ t₁) :
    0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t)) := by
  have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have h1 : 0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) :=
    mul_pos hω (Real.cosh_pos _)
  have h2 : 0 ≤ a₁ * Real.sinh (Real.sqrt β * (t₁ - t)) :=
    mul_nonneg ha (Real.sinh_nonneg_iff.mpr (mul_nonneg hω.le (sub_nonneg.mpr ht)))
  linarith

private theorem pwcTanhDenom_ne_zero_aux {β t₁ a₁ t : ℝ}
    (hD : Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t)) ≠ 0) :
    Real.sqrt β + a₁ * Real.tanh (Real.sqrt β * (t₁ - t)) ≠ 0 := by
  intro h0
  apply hD
  have hc : Real.cosh (Real.sqrt β * (t₁ - t)) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh] at h0
  calc Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
        a₁ * Real.sinh (Real.sqrt β * (t₁ - t))
      = (Real.sqrt β + a₁ * (Real.sinh (Real.sqrt β * (t₁ - t)) /
          Real.cosh (Real.sqrt β * (t₁ - t)))) * Real.cosh (Real.sqrt β * (t₁ - t)) := by
        field_simp
    _ = 0 := by rw [h0, zero_mul]

theorem pwcAMinus_eq_cosh_sinh {β t₁ a₁ t : ℝ}
    (hD : Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t)) ≠ 0) :
    pwcAMinus β t₁ a₁ t =
      Real.sqrt β * (a₁ * Real.cosh (Real.sqrt β * (t₁ - t)) +
        Real.sqrt β * Real.sinh (Real.sqrt β * (t₁ - t))) /
        (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
          a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) := by
  have hc : Real.cosh (Real.sqrt β * (t₁ - t)) ≠ 0 := (Real.cosh_pos _).ne'
  have htd := pwcTanhDenom_ne_zero_aux hD
  simp only [pwcAMinus_apply, Real.tanh_eq_sinh_div_cosh] at htd ⊢
  field_simp

/-- Nonsingular Riccati discriminant identity:
$\beta - a^{(-)}(t)^2 = \frac{\omega^2 (\beta - a_1^2)}
{(\omega \cosh(\omega \tau) + a_1 \sinh(\omega \tau))^2}$. -/
theorem beta_sub_pwcAMinus_sq {β t₁ a₁ t : ℝ} (hβ : 0 < β)
    (hD : Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t)) ≠ 0) :
    β - pwcAMinus β t₁ a₁ t ^ 2 =
      Real.sqrt β ^ 2 * (β - a₁ ^ 2) /
        (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
          a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) ^ 2 := by
  have hD2 : (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hω2 := Real.sq_sqrt hβ.le
  have h3 : Real.sqrt β ^ 3 = β * Real.sqrt β := by rw [pow_succ, hω2, mul_comm]
  have h4 : Real.sqrt β ^ 4 = β ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hω2]
  have hcs := Real.cosh_sq_sub_sinh_sq (Real.sqrt β * (t₁ - t))
  rw [pwcAMinus_eq_cosh_sinh hD, div_pow, eq_div_iff hD2, sub_mul, div_mul_cancel₀ _ hD2]
  ring_nf at hcs ⊢; simp only [h4, h3, hω2]
  linear_combination β * (β - a₁ ^ 2) * hcs

theorem pwcBMinus_eq_cosh_sinh {β t₁ a₁ b₁ t : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β)
    (hD : 0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) :
    pwcBMinus β t₁ a₁ b₁ t =
      Real.sqrt β * b₁ /
        (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
          a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) := by
  have hsub : β - a₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [pwcBMinus_apply, beta_sub_pwcAMinus_sq hβ hD.ne']
  have hrat : Real.sqrt β ^ 2 * (β - a₁ ^ 2) /
      (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
        a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) ^ 2 / (β - a₁ ^ 2) =
      (Real.sqrt β / (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
        a₁ * Real.sinh (Real.sqrt β * (t₁ - t)))) ^ 2 := by field_simp
  rw [hrat, Real.sqrt_sq (div_pos (Real.sqrt_pos.mpr hβ) hD).le]
  ring

theorem pwcBMinus_pos {β t₁ a₁ b₁ t : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β) (hb : 0 < b₁)
    (hD : 0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) :
    0 < pwcBMinus β t₁ a₁ b₁ t := by
  rw [pwcBMinus_eq_cosh_sinh hβ hne hD]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hβ) hb) hD

theorem pwcAMinus_hasDerivAt {β t₁ a₁ t : ℝ} (hβ : 0 < β)
    (hD : Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t)) ≠ 0) :
    HasDerivAt (pwcAMinus β t₁ a₁) (pwcAMinus β t₁ a₁ t ^ 2 - β) t := by
  have hu := hasDerivAt_const_sub_mul_aux (Real.sqrt β) t₁ t
  have hth : HasDerivAt (fun s ↦ Real.tanh (Real.sqrt β * (t₁ - s)))
      ((1 / Real.cosh (Real.sqrt β * (t₁ - t)) ^ 2) * (-Real.sqrt β)) t :=
    (Real.hasDerivAt_tanh _).comp t hu
  have htd := pwcTanhDenom_ne_zero_aux hD
  have hq := ((((hth.const_mul (Real.sqrt β)).const_add a₁).const_mul (Real.sqrt β)).div
    ((hth.const_mul a₁).const_add (Real.sqrt β)) htd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hq.congr_deriv ?_
  have htan := (Real.one_sub_tanh_sq (Real.sqrt β * (t₁ - t))).symm
  rw [pwcAMinus_apply, htan]
  have hsq : (Real.sqrt β + a₁ * Real.tanh (Real.sqrt β * (t₁ - t))) ^ 2 ≠ 0 := pow_ne_zero 2 htd
  rw [div_pow, div_eq_iff hsq]
  conv_rhs => rw [sub_mul, div_mul_cancel₀ _ hsq]
  have hω2 := Real.sq_sqrt hβ.le
  have h3 : Real.sqrt β ^ 3 = β * Real.sqrt β := by rw [pow_succ, hω2, mul_comm]
  have h4 : Real.sqrt β ^ 4 = β ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hω2]
  ring_nf; simp only [h4, h3, hω2]; ring

theorem pwcBMinus_hasDerivAt {β t₁ a₁ b₁ t : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β)
    (hD : 0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) :
    HasDerivAt (pwcBMinus β t₁ a₁ b₁) (pwcAMinus β t₁ a₁ t * pwcBMinus β t₁ a₁ b₁ t) t := by
  let D : ℝ → ℝ := fun s ↦
    Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - s)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - s))
  have hDcont : Continuous D := by
    have hu : Continuous fun s : ℝ ↦ Real.sqrt β * (t₁ - s) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    exact (continuous_const.mul (Real.continuous_cosh.comp hu)).add
      (continuous_const.mul (Real.continuous_sinh.comp hu))
  have heq : pwcBMinus β t₁ a₁ b₁ =ᶠ[nhds t] fun s ↦ Real.sqrt β * b₁ / D s :=
    (hDcont.continuousAt.eventually (lt_mem_nhds hD)).mono fun s hs ↦
      pwcBMinus_eq_cosh_sinh hβ hne hs
  have hu := hasDerivAt_const_sub_mul_aux (Real.sqrt β) t₁ t
  have hDderiv : HasDerivAt D
      (Real.sqrt β * (Real.sinh (Real.sqrt β * (t₁ - t)) * (-Real.sqrt β)) +
        a₁ * (Real.cosh (Real.sqrt β * (t₁ - t)) * (-Real.sqrt β))) t :=
    (((Real.hasDerivAt_cosh _).comp t hu).const_mul _).add
      (((Real.hasDerivAt_sinh _).comp t hu).const_mul a₁)
  refine ((hasDerivAt_const t (Real.sqrt β * b₁)).div hDderiv hD.ne').congr_of_eventuallyEq
    heq |>.congr_deriv ?_
  rw [pwcBMinus_eq_cosh_sinh hβ hne hD, pwcAMinus_eq_cosh_sinh hD.ne']
  dsimp [D]; field_simp; ring

theorem pwcCMinus_hasDerivAt {β t₁ a₁ b₁ c₁ t : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β)
    (hD : Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t)) ≠ 0) :
    HasDerivAt (pwcCMinus β t₁ a₁ b₁ c₁) (pwcBMinus β t₁ a₁ b₁ t ^ 2) t := by
  have ha := pwcAMinus_hasDerivAt hβ hD
  have hsub : β - a₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hderiv : HasDerivAt (pwcCMinus β t₁ a₁ b₁ c₁)
      (b₁ ^ 2 / (β - a₁ ^ 2) * (0 - (pwcAMinus β t₁ a₁ t ^ 2 - β))) t :=
    (((hasDerivAt_const t a₁).sub ha).const_mul (b₁ ^ 2 / (β - a₁ ^ 2))).const_add c₁
  have hnonneg : 0 ≤ (β - pwcAMinus β t₁ a₁ t ^ 2) / (β - a₁ ^ 2) := by
    rw [beta_sub_pwcAMinus_sq hβ hD]
    have heq : Real.sqrt β ^ 2 * (β - a₁ ^ 2) /
        (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
          a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) ^ 2 / (β - a₁ ^ 2) =
        (Real.sqrt β / (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
          a₁ * Real.sinh (Real.sqrt β * (t₁ - t)))) ^ 2 := by field_simp
    rw [heq]; positivity
  refine hderiv.congr_deriv ?_
  rw [pwcBMinus_apply, mul_pow, Real.sq_sqrt hnonneg]; ring

section PWCVectorCoefficients

variable {V : Type*}

/-- Closed-form PWC forward re-centred vector coefficient (`SI:eq:theta-plus-pwc`). -/
noncomputable def pwcThetaPlus [AddCommGroup V] [Module ℝ V] (β t₀ φ : ℝ) (θ₀ ν : V)
    (t : ℝ) : V :=
  let ω := Real.sqrt β
  (Real.sinh φ / Real.sinh (ω * (t - t₀) + φ)) • θ₀ +
    (β / ω * ((Real.cosh (ω * (t - t₀) + φ) - Real.cosh φ) /
      Real.sinh (ω * (t - t₀) + φ))) • ν

@[simp]
theorem pwcThetaPlus_apply [AddCommGroup V] [Module ℝ V] (β t₀ φ : ℝ) (θ₀ ν : V) (t : ℝ) :
    pwcThetaPlus β t₀ φ θ₀ ν t =
      (Real.sinh φ / Real.sinh (Real.sqrt β * (t - t₀) + φ)) • θ₀ +
        (β / Real.sqrt β * ((Real.cosh (Real.sqrt β * (t - t₀) + φ) - Real.cosh φ) /
          Real.sinh (Real.sqrt β * (t - t₀) + φ))) • ν := by rfl

theorem pwcThetaPlus_at_left [AddCommGroup V] [Module ℝ V] (β t₀ : ℝ) {φ : ℝ} (hφ : φ ≠ 0)
    (θ₀ ν : V) :
    pwcThetaPlus β t₀ φ θ₀ ν t₀ = θ₀ := by
  simp [pwcThetaPlus_apply, div_self (Real.sinh_ne_zero.mpr hφ)]

private theorem pwcThetaPlus_c1_hasDerivAt_aux {β t₀ φ t : ℝ}
    (harg : Real.sqrt β * (t - t₀) + φ ≠ 0) :
    HasDerivAt (fun s ↦ Real.sinh φ / Real.sinh (Real.sqrt β * (s - t₀) + φ))
      (-(pwcAPlus β t₀ φ t) * (Real.sinh φ / Real.sinh (Real.sqrt β * (t - t₀) + φ))) t := by
  let u : ℝ → ℝ := fun s ↦ Real.sqrt β * (s - t₀) + φ
  have hu : HasDerivAt u (Real.sqrt β) t := hasDerivAt_linear_shift_aux _ t₀ φ t
  have hsinh : Real.sinh (u t) ≠ 0 := Real.sinh_ne_zero.mpr harg
  have hq := ((hasDerivAt_const t (Real.sinh φ)).div
    ((Real.hasDerivAt_sinh (u t)).comp t hu) hsinh).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hq.congr_deriv ?_
  have hpwc : pwcAPlus β t₀ φ t = Real.sqrt β * Real.cosh (u t) / Real.sinh (u t) := by
    rw [pwcAPlus_apply]
  simp only [Function.comp_apply]
  rw [hpwc]
  dsimp only [u] at hsinh ⊢
  field_simp; ring

private theorem pwcThetaPlus_c2_hasDerivAt_aux {β t₀ φ t : ℝ} (hβ : 0 < β)
    (harg : Real.sqrt β * (t - t₀) + φ ≠ 0) :
    HasDerivAt
      (fun s ↦ β / Real.sqrt β *
        ((Real.cosh (Real.sqrt β * (s - t₀) + φ) - Real.cosh φ) /
          Real.sinh (Real.sqrt β * (s - t₀) + φ)))
      (-(pwcAPlus β t₀ φ t) * (β / Real.sqrt β *
        ((Real.cosh (Real.sqrt β * (t - t₀) + φ) - Real.cosh φ) /
          Real.sinh (Real.sqrt β * (t - t₀) + φ))) + β) t := by
  let u : ℝ → ℝ := fun s ↦ Real.sqrt β * (s - t₀) + φ
  have hu : HasDerivAt u (Real.sqrt β) t := hasDerivAt_linear_shift_aux _ t₀ φ t
  have hsinh : Real.sinh (u t) ≠ 0 := Real.sinh_ne_zero.mpr harg
  have hωne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hq := (((((Real.hasDerivAt_cosh (u t)).comp t hu).sub_const (Real.cosh φ)).div
    ((Real.hasDerivAt_sinh (u t)).comp t hu) hsinh).const_mul
      (β / Real.sqrt β)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hq.congr_deriv ?_
  have hpwc : pwcAPlus β t₀ φ t = Real.sqrt β * Real.cosh (u t) / Real.sinh (u t) := by
    rw [pwcAPlus_apply]
  simp only [Function.comp_apply]
  rw [hpwc]
  dsimp only [u] at hsinh ⊢
  field_simp; ring

theorem pwcThetaPlus_hasDerivAt [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β t₀ φ t : ℝ} (hβ : 0 < β) (harg : Real.sqrt β * (t - t₀) + φ ≠ 0) (θ₀ ν : V) :
    HasDerivAt (pwcThetaPlus β t₀ φ θ₀ ν)
      (-(pwcAPlus β t₀ φ t) • pwcThetaPlus β t₀ φ θ₀ ν t + β • ν) t := by
  have htot := ((pwcThetaPlus_c1_hasDerivAt_aux harg).smul_const θ₀).add
    ((pwcThetaPlus_c2_hasDerivAt_aux hβ harg).smul_const ν)
  refine htot.congr_deriv ?_
  rw [pwcThetaPlus_apply, smul_add, smul_smul, smul_smul, add_smul, add_assoc]

/-- Closed-form PWC backward $x$-linear coefficient (`SI:eq:theta-x-pwc`). -/
noncomputable def pwcThetaXMinus [AddCommGroup V] [Module ℝ V] (β t₁ a₁ b₁ : ℝ)
    (θx₁ ν : V) (t : ℝ) : V :=
  (pwcBMinus β t₁ a₁ b₁ t / b₁) • θx₁ +
    (pwcAMinus β t₁ a₁ t - pwcBMinus β t₁ a₁ b₁ t / b₁ * a₁) • ν

@[simp]
theorem pwcThetaXMinus_apply [AddCommGroup V] [Module ℝ V] (β t₁ a₁ b₁ : ℝ)
    (θx₁ ν : V) (t : ℝ) :
    pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν t =
      (pwcBMinus β t₁ a₁ b₁ t / b₁) • θx₁ +
        (pwcAMinus β t₁ a₁ t - pwcBMinus β t₁ a₁ b₁ t / b₁ * a₁) • ν := by rfl

theorem pwcThetaXMinus_at_right [AddCommGroup V] [Module ℝ V] {β t₁ a₁ b₁ : ℝ}
    (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β) (hb : 0 < b₁) (θx₁ ν : V) :
    pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν t₁ = θx₁ := by
  rw [pwcThetaXMinus_apply, pwcAMinus_at_right hβ, pwcBMinus_at_right hβ hne,
    div_self hb.ne', one_smul, one_mul, sub_self, zero_smul, add_zero]

theorem pwcThetaXMinus_hasDerivAt [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β t₁ a₁ b₁ t : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β)
    (hD : 0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t)))
    (θx₁ ν : V) :
    HasDerivAt (pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν)
      (pwcAMinus β t₁ a₁ t • pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν t - β • ν) t := by
  have ha := pwcAMinus_hasDerivAt hβ hD.ne'
  have hb' := pwcBMinus_hasDerivAt (b₁ := b₁) hβ hne hD
  refine (((hb'.div_const b₁).smul_const θx₁).add
    ((ha.sub ((hb'.div_const b₁).mul_const a₁)).smul_const ν)).congr_deriv ?_
  rw [pwcThetaXMinus_apply, smul_add, smul_smul, smul_smul, add_sub_assoc, ← sub_smul]
  refine congrArg₂ (· + ·) (congrArg (· • θx₁) (by ring)) (congrArg (· • ν) (by ring))

/-- Closed-form PWC backward $y$-linear coefficient (`SI:eq:theta-y-pwc`). -/
noncomputable def pwcThetaYMinus [AddCommGroup V] [Module ℝ V] (β t₁ a₁ b₁ c₁ : ℝ)
    (θx₁ θy₁ ν : V) (t : ℝ) : V :=
  θy₁ + ((c₁ - pwcCMinus β t₁ a₁ b₁ c₁ t) / b₁) • θx₁ +
    ((b₁ - pwcBMinus β t₁ a₁ b₁ t) - a₁ * ((c₁ - pwcCMinus β t₁ a₁ b₁ c₁ t) / b₁)) • ν

@[simp]
theorem pwcThetaYMinus_apply [AddCommGroup V] [Module ℝ V] (β t₁ a₁ b₁ c₁ : ℝ)
    (θx₁ θy₁ ν : V) (t : ℝ) :
    pwcThetaYMinus β t₁ a₁ b₁ c₁ θx₁ θy₁ ν t =
      θy₁ + ((c₁ - pwcCMinus β t₁ a₁ b₁ c₁ t) / b₁) • θx₁ +
        ((b₁ - pwcBMinus β t₁ a₁ b₁ t) - a₁ * ((c₁ - pwcCMinus β t₁ a₁ b₁ c₁ t) / b₁)) • ν := by
  rfl

theorem pwcThetaYMinus_at_right [AddCommGroup V] [Module ℝ V] {β t₁ a₁ b₁ c₁ : ℝ}
    (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β) (_hb : b₁ ≠ 0) (θx₁ θy₁ ν : V) :
    pwcThetaYMinus β t₁ a₁ b₁ c₁ θx₁ θy₁ ν t₁ = θy₁ := by
  rw [pwcThetaYMinus_apply, pwcBMinus_at_right hβ hne, pwcCMinus_at_right hβ]
  simp

theorem pwcThetaYMinus_hasDerivAt [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β t₁ a₁ b₁ c₁ t : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β) (_hb : b₁ ≠ 0)
    (hD : 0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t)))
    (θx₁ θy₁ ν : V) :
    HasDerivAt (pwcThetaYMinus β t₁ a₁ b₁ c₁ θx₁ θy₁ ν)
      (-(pwcBMinus β t₁ a₁ b₁ t) • pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν t) t := by
  have hb' := pwcBMinus_hasDerivAt (b₁ := b₁) hβ hne hD
  have hc' := pwcCMinus_hasDerivAt (b₁ := b₁) (c₁ := c₁) hβ hne hD.ne'
  have hq := ((hasDerivAt_const t c₁).sub hc').div_const b₁
  have hν := ((hasDerivAt_const t b₁).sub hb').sub (hq.const_mul a₁)
  refine (((hasDerivAt_const t θy₁).add (hq.smul_const θx₁)).add
    (hν.smul_const ν)).congr_deriv ?_
  rw [pwcThetaXMinus_apply, zero_add, smul_add, smul_smul, smul_smul]
  refine congrArg₂ (· + ·) (congrArg (· • θx₁) (by ring)) (congrArg (· • ν) (by ring))

end PWCVectorCoefficients

end PWCClosedForms

section ShiftedPropagators

/-- Forward scalar shift propagator (`SI:eq:theta-shifted`, `ν = 1`). -/
noncomputable def lambdaPlus (β t₀ φ lam0 t : ℝ) : ℝ :=
  pwcThetaPlus β t₀ φ lam0 (1 : ℝ) t

@[simp]
theorem lambdaPlus_apply (β t₀ φ lam0 t : ℝ) :
    lambdaPlus β t₀ φ lam0 t = pwcThetaPlus β t₀ φ lam0 (1 : ℝ) t := by rfl

/-- Backward $x$-shift propagator (`SI:eq:theta-shifted`, `ν = 1`). -/
noncomputable def lambdaXMinus (β t₁ a₁ b₁ lamx1 t : ℝ) : ℝ :=
  pwcThetaXMinus β t₁ a₁ b₁ lamx1 (1 : ℝ) t

@[simp]
theorem lambdaXMinus_apply (β t₁ a₁ b₁ lamx1 t : ℝ) :
    lambdaXMinus β t₁ a₁ b₁ lamx1 t = pwcThetaXMinus β t₁ a₁ b₁ lamx1 (1 : ℝ) t := by rfl

/-- Backward $y$-shift propagator (`SI:eq:theta-shifted`, `ν = 1`). -/
noncomputable def lambdaYMinus (β t₁ a₁ b₁ c₁ lamx1 lamy1 t : ℝ) : ℝ :=
  pwcThetaYMinus β t₁ a₁ b₁ c₁ lamx1 lamy1 (1 : ℝ) t

@[simp]
theorem lambdaYMinus_apply (β t₁ a₁ b₁ c₁ lamx1 lamy1 t : ℝ) :
    lambdaYMinus β t₁ a₁ b₁ c₁ lamx1 lamy1 t =
      pwcThetaYMinus β t₁ a₁ b₁ c₁ lamx1 lamy1 (1 : ℝ) t := by rfl

theorem lambdaPlus_hasDerivAt {β t₀ φ t : ℝ} (hβ : 0 < β)
    (harg : Real.sqrt β * (t - t₀) + φ ≠ 0) (lam0 : ℝ) :
    HasDerivAt (lambdaPlus β t₀ φ lam0)
      (-(pwcAPlus β t₀ φ t) * lambdaPlus β t₀ φ lam0 t + β) t := by
  have htot := ((pwcThetaPlus_c1_hasDerivAt_aux harg).mul_const lam0).add
    (pwcThetaPlus_c2_hasDerivAt_aux hβ harg)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [lambdaPlus_apply, pwcThetaPlus_apply]
  · simp [lambdaPlus_apply, pwcThetaPlus_apply]; ring

theorem lambdaXMinus_hasDerivAt {β t₁ a₁ b₁ t : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β)
    (hD : 0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) (lamx1 : ℝ) :
    HasDerivAt (lambdaXMinus β t₁ a₁ b₁ lamx1)
      (pwcAMinus β t₁ a₁ t * lambdaXMinus β t₁ a₁ b₁ lamx1 t - β) t := by
  have ha := pwcAMinus_hasDerivAt hβ hD.ne'
  have hb' := pwcBMinus_hasDerivAt (b₁ := b₁) hβ hne hD
  have htot := ((hb'.div_const b₁).mul_const lamx1).add (ha.sub ((hb'.div_const b₁).mul_const a₁))
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [lambdaXMinus_apply, pwcThetaXMinus_apply]
  · simp [lambdaXMinus_apply, pwcThetaXMinus_apply]; ring

theorem lambdaYMinus_hasDerivAt {β t₁ a₁ b₁ c₁ t : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β)
    (_hb : b₁ ≠ 0)
    (hD : 0 < Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
      a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) (lamx1 lamy1 : ℝ) :
    HasDerivAt (lambdaYMinus β t₁ a₁ b₁ c₁ lamx1 lamy1)
      (-(pwcBMinus β t₁ a₁ b₁ t) * lambdaXMinus β t₁ a₁ b₁ lamx1 t) t := by
  have hb' := pwcBMinus_hasDerivAt (b₁ := b₁) hβ hne hD
  have hc' := pwcCMinus_hasDerivAt (b₁ := b₁) (c₁ := c₁) hβ hne hD.ne'
  have hq := ((hasDerivAt_const t c₁).sub hc').div_const b₁
  have hν := ((hasDerivAt_const t b₁).sub hb').sub (hq.const_mul a₁)
  have htot := ((hasDerivAt_const t lamy1).add (hq.mul_const lamx1)).add hν
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [lambdaYMinus_apply, pwcThetaYMinus_apply]
  · simp [lambdaXMinus_apply, pwcThetaXMinus_apply]; ring

theorem lambdaXMinusTerminal_hasDerivAt {β t : ℝ} (hβ : 0 < β) (ht : t < 1) :
    HasDerivAt (fun s ↦ pwcAMinusTerminal β s - pwcBMinusTerminal β s)
      (pwcAMinusTerminal β t * (pwcAMinusTerminal β t - pwcBMinusTerminal β t) - β) t := by
  refine ((pwcAMinusTerminal_hasDerivAt hβ ht).sub
    (pwcBMinusTerminal_hasDerivAt hβ ht)).congr_deriv ?_
  ring

theorem lambdaYMinusTerminal_hasDerivAt {β t : ℝ} (hβ : 0 < β) (ht : t < 1) :
    HasDerivAt (fun s ↦ pwcCMinusTerminal β s - pwcBMinusTerminal β s)
      (-(pwcBMinusTerminal β t) * (pwcAMinusTerminal β t - pwcBMinusTerminal β t)) t := by
  refine ((pwcCMinusTerminal_hasDerivAt hβ ht).sub
    (pwcBMinusTerminal_hasDerivAt hβ ht)).congr_deriv ?_
  ring

private theorem pwcAMinusTerminal_sub_pwcBMinusTerminal_eq_aux (β s : ℝ) :
    pwcAMinusTerminal β s - pwcBMinusTerminal β s =
      Real.sqrt β * Real.tanh (Real.sqrt β * (1 - s) / 2) := by
  set ω := Real.sqrt β
  set x := ω * (1 - s) / 2
  have h2x : ω * (1 - s) = 2 * x := by ring
  rw [pwcAMinusTerminal_apply, pwcBMinusTerminal_apply]
  change ω * Real.cosh (ω * (1 - s)) / Real.sinh (ω * (1 - s)) -
    ω / Real.sinh (ω * (1 - s)) = ω * Real.tanh x
  rw [h2x]
  by_cases hs : Real.sinh x = 0
  · have hsh2 : Real.sinh (2 * x) = 0 := by rw [Real.sinh_two_mul, hs]; ring
    have hth : Real.tanh x = 0 := by rw [Real.tanh_eq_sinh_div_cosh, hs, zero_div]
    rw [hsh2, hth]; simp
  · have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hsh2 : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := Real.sinh_two_mul x
    have hsh2ne : Real.sinh (2 * x) ≠ 0 := by
      rw [hsh2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hs) hc
    have hch2 : Real.cosh (2 * x) - 1 = 2 * Real.sinh x ^ 2 := by
      rw [Real.cosh_two_mul]
      linear_combination Real.cosh_sq_sub_sinh_sq x
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    rw [hch2, hsh2]
    ring

theorem tendsto_lambdaXMinusTerminal_one (β : ℝ) :
    Filter.Tendsto (fun s ↦ pwcAMinusTerminal β s - pwcBMinusTerminal β s) (𝓝[<] 1) (𝓝 0) := by
  simp_rw [pwcAMinusTerminal_sub_pwcBMinusTerminal_eq_aux]
  have hcont : Continuous fun s : ℝ ↦ Real.sqrt β * Real.tanh (Real.sqrt β * (1 - s) / 2) :=
    continuous_const.mul (Real.continuous_tanh.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2))
  have h0 : Real.sqrt β * Real.tanh (Real.sqrt β * (1 - (1 : ℝ)) / 2) = 0 := by simp
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [h0])

theorem tendsto_lambdaYMinusTerminal_one (β : ℝ) :
    Filter.Tendsto (fun s ↦ pwcCMinusTerminal β s - pwcBMinusTerminal β s) (𝓝[<] 1) (𝓝 0) :=
  tendsto_lambdaXMinusTerminal_one β

section ShiftIdentities

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exact linearity of `pwcThetaPlus` under guidance shift `ν ↦ ν - z` (`SI:eq:theta-shifted`). -/
theorem pwcThetaPlus_shift (β t₀ φ : ℝ) (θ₀ ν z : V) (lam0 t : ℝ) :
    pwcThetaPlus β t₀ φ (θ₀ - lam0 • z) (ν - z) t =
      pwcThetaPlus β t₀ φ θ₀ ν t - (lambdaPlus β t₀ φ lam0 t) • z := by
  simp only [pwcThetaPlus_apply, lambdaPlus_apply, smul_eq_mul]; module

/-- Repaired linearity of `pwcThetaXMinus` under guidance shift `ν ↦ ν - z`:
the correction is `-λ_x^{(-)}(t) • z`, not `+λ_x^{(-)}(t) • z`. -/
theorem pwcThetaXMinus_shift (β t₁ a₁ b₁ : ℝ) (θx₁ ν z : V) (lamx1 t : ℝ) :
    pwcThetaXMinus β t₁ a₁ b₁ (θx₁ - lamx1 • z) (ν - z) t =
      pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν t - (lambdaXMinus β t₁ a₁ b₁ lamx1 t) • z := by
  simp only [pwcThetaXMinus_apply, lambdaXMinus_apply, smul_eq_mul]; module

/-- Repaired linearity of `pwcThetaYMinus` under guidance shift `ν ↦ ν - z`:
the correction is `-λ_y^{(-)}(t) • z`, not `+λ_y^{(-)}(t) • z`. -/
theorem pwcThetaYMinus_shift (β t₁ a₁ b₁ c₁ : ℝ) (θx₁ θy₁ ν z : V) (lamx1 lamy1 t : ℝ) :
    pwcThetaYMinus β t₁ a₁ b₁ c₁ (θx₁ - lamx1 • z) (θy₁ - lamy1 • z) (ν - z) t =
      pwcThetaYMinus β t₁ a₁ b₁ c₁ θx₁ θy₁ ν t -
        (lambdaYMinus β t₁ a₁ b₁ c₁ lamx1 lamy1 t) • z := by
  simp only [pwcThetaYMinus_apply, lambdaYMinus_apply, smul_eq_mul]; module

end ShiftIdentities

private theorem one_lt_cosh_of_pos_aux {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  have hsq : 1 < Real.cosh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x, sq_pos_of_pos (Real.sinh_pos_iff.mpr hx)]
  nlinarith [Real.cosh_pos x]

theorem lambdaXMinus_pos {β t₁ a₁ b₁ lamx1 t : ℝ} (hβ : 0 < β) (ha : 0 ≤ a₁) (hb : 0 < b₁)
    (hne : a₁ ^ 2 ≠ β) (hlam : 0 ≤ lamx1) (ht : t < t₁) :
    0 < lambdaXMinus β t₁ a₁ b₁ lamx1 t := by
  have hD := pwcDenom_pos hβ ha ht.le
  have hω := Real.sqrt_pos.mpr hβ
  have harg := mul_pos hω (sub_pos.mpr ht)
  have hch := one_lt_cosh_of_pos_aux harg
  have hsh := Real.sinh_pos_iff.mpr harg
  have hB := pwcBMinus_pos hβ hne hb hD
  have hdiff : pwcAMinus β t₁ a₁ t - pwcBMinus β t₁ a₁ b₁ t / b₁ * a₁ =
      (Real.sqrt β * a₁ * (Real.cosh (Real.sqrt β * (t₁ - t)) - 1) +
        Real.sqrt β ^ 2 * Real.sinh (Real.sqrt β * (t₁ - t))) /
        (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
          a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) := by
    rw [pwcAMinus_eq_cosh_sinh hD.ne', pwcBMinus_eq_cosh_sinh hβ hne hD]
    have hbne := hb.ne'; field_simp; ring
  rw [lambdaXMinus_apply, pwcThetaXMinus_apply, smul_eq_mul, smul_eq_mul, mul_one, hdiff]
  have h1 : 0 ≤ pwcBMinus β t₁ a₁ b₁ t / b₁ * lamx1 :=
    mul_nonneg (div_nonneg hB.le hb.le) hlam
  have h2 : 0 < (Real.sqrt β * a₁ * (Real.cosh (Real.sqrt β * (t₁ - t)) - 1) +
      Real.sqrt β ^ 2 * Real.sinh (Real.sqrt β * (t₁ - t))) /
      (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
        a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) :=
    div_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hω.le ha) (sub_nonneg.mpr hch.le))
      (mul_pos (sq_pos_of_pos hω) hsh)) hD
  linarith

theorem lambdaYMinus_pos {β t₁ a₁ b₁ c₁ lamx1 lamy1 t : ℝ} (hβ : 0 < β) (ha : 0 ≤ a₁)
    (hb : 0 < b₁) (hne : a₁ ^ 2 ≠ β) (hlamx : 0 ≤ lamx1) (hlamy : 0 ≤ lamy1) (ht : t < t₁) :
    0 < lambdaYMinus β t₁ a₁ b₁ c₁ lamx1 lamy1 t := by
  have hD := pwcDenom_pos hβ ha ht.le
  have hω := Real.sqrt_pos.mpr hβ
  have harg := mul_pos hω (sub_pos.mpr ht)
  have hch := one_lt_cosh_of_pos_aux harg
  have hsh := Real.sinh_pos_iff.mpr harg
  have hcratio : (c₁ - pwcCMinus β t₁ a₁ b₁ c₁ t) / b₁ =
      b₁ * Real.sinh (Real.sqrt β * (t₁ - t)) /
        (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
          a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) := by
    have hsub : β - a₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
    have hbne := hb.ne'
    have hcsub : c₁ - pwcCMinus β t₁ a₁ b₁ c₁ t =
        b₁ ^ 2 / (β - a₁ ^ 2) * (pwcAMinus β t₁ a₁ t - a₁) := by
      rw [pwcCMinus_apply]; ring
    rw [hcsub, pwcAMinus_eq_cosh_sinh hD.ne']
    set ω := Real.sqrt β
    set C := Real.cosh (ω * (t₁ - t))
    set S := Real.sinh (ω * (t₁ - t))
    have hD' : ω * C + a₁ * S ≠ 0 := hD.ne'
    have hω2 : ω ^ 2 = β := Real.sq_sqrt hβ.le
    field_simp
    rw [← hω2]; ring
  have hnu : (b₁ - pwcBMinus β t₁ a₁ b₁ t) - a₁ * ((c₁ - pwcCMinus β t₁ a₁ b₁ c₁ t) / b₁) =
      b₁ * Real.sqrt β * (Real.cosh (Real.sqrt β * (t₁ - t)) - 1) /
        (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
          a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) := by
    rw [pwcBMinus_eq_cosh_sinh hβ hne hD, hcratio]; field_simp; ring
  rw [lambdaYMinus_apply, pwcThetaYMinus_apply, smul_eq_mul, smul_eq_mul, mul_one, hnu, hcratio]
  have hterm1 : 0 ≤ b₁ * Real.sinh (Real.sqrt β * (t₁ - t)) /
      (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
        a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) * lamx1 :=
    mul_nonneg (div_nonneg (mul_nonneg hb.le hsh.le) hD.le) hlamx
  have hterm2 : 0 < b₁ * Real.sqrt β * (Real.cosh (Real.sqrt β * (t₁ - t)) - 1) /
      (Real.sqrt β * Real.cosh (Real.sqrt β * (t₁ - t)) +
        a₁ * Real.sinh (Real.sqrt β * (t₁ - t))) :=
    div_pos (mul_pos (mul_pos hb hω) (sub_pos.mpr hch)) hD
  linarith

/-- **Formalized counterexample (backward shift sign)**: on `[0, 1]` with `β = 1`, `ν = 0`,
`z = 1`, at `t = 0` both backward shift propagators are positive, so the shifted backward
coefficients equal `-λ • z` and disagree with the `+` signs in `SI:eq:theta-shifted`
(`mf_arXiv02_23_26.tex`, lines 1644-1646). -/
theorem erratum4a_backward_shift_sign_counterexample :
    0 < lambdaXMinus 1 1 2 1 0 0 ∧
      0 < lambdaYMinus 1 1 2 1 2 0 0 0 ∧
      pwcThetaXMinus 1 1 2 1 (0 : ℝ) (0 - 1) 0 = -lambdaXMinus 1 1 2 1 0 0 * 1 ∧
      pwcThetaXMinus 1 1 2 1 (0 : ℝ) (0 - 1) 0 ≠
        pwcThetaXMinus 1 1 2 1 (0 : ℝ) 0 0 + lambdaXMinus 1 1 2 1 0 0 * 1 ∧
      pwcThetaYMinus 1 1 2 1 2 (0 : ℝ) 0 (0 - 1) 0 = -lambdaYMinus 1 1 2 1 2 0 0 0 * 1 ∧
      pwcThetaYMinus 1 1 2 1 2 (0 : ℝ) 0 (0 - 1) 0 ≠
        pwcThetaYMinus 1 1 2 1 2 (0 : ℝ) 0 0 0 + lambdaYMinus 1 1 2 1 2 0 0 0 * 1 := by
  have hxpos := lambdaXMinus_pos (a₁ := 2) one_pos (by norm_num) one_pos (by norm_num)
    le_rfl one_pos
  have hypos := lambdaYMinus_pos (a₁ := 2) (c₁ := 2) one_pos (by norm_num) one_pos (by norm_num)
    le_rfl le_rfl one_pos
  have hx0 : pwcThetaXMinus 1 1 2 1 (0 : ℝ) 0 0 = 0 := by simp [pwcThetaXMinus_apply]
  have hy0 : pwcThetaYMinus 1 1 2 1 2 (0 : ℝ) 0 0 0 = 0 := by simp [pwcThetaYMinus_apply]
  have hxshift : pwcThetaXMinus 1 1 2 1 (0 : ℝ) (0 - 1) 0 = -lambdaXMinus 1 1 2 1 0 0 * 1 := by
    have h := pwcThetaXMinus_shift 1 1 2 1 (0 : ℝ) 0 1 0 0
    simp only [zero_smul, sub_zero] at h; rw [h, hx0]; ring
  have hyshift :
      pwcThetaYMinus 1 1 2 1 2 (0 : ℝ) 0 (0 - 1) 0 = -lambdaYMinus 1 1 2 1 2 0 0 0 * 1 := by
    have h := pwcThetaYMinus_shift 1 1 2 1 2 (0 : ℝ) 0 0 1 0 0 0
    simp only [zero_smul, sub_zero] at h; rw [h, hy0]; ring
  refine ⟨hxpos, hypos, hxshift, ?_, hyshift, ?_⟩ <;> linarith

end ShiftedPropagators

section AR1Covariance

/-- Spatial AR(1) covariance matrix $\Sigma_{ij} = \sigma^2 \rho^{|i - j|}$ (`eq:ar1-cov`,
L817-821). -/
def ar1CovMatrix (d : ℕ) (σsq ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ σsq * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

@[simp]
theorem ar1CovMatrix_apply (d : ℕ) (σsq ρ : ℝ) (i j : Fin d) :
    ar1CovMatrix d σsq ρ i j = σsq * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by rfl

theorem ar1CovMatrix_isSymm (d : ℕ) (σsq ρ : ℝ) : (ar1CovMatrix d σsq ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ar1CovMatrix_apply]
  rw [← Int.natAbs_neg ((j : ℤ) - (i : ℤ)), neg_sub]

/-- Explicit lower-triangular Cholesky factor `M` satisfying `M * Mᵀ = ar1CovMatrix d 1 ρ` for
`|ρ| < 1`. -/
noncomputable def ar1CholeskyFactor (d : ℕ) (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = 0 then ρ ^ (i : ℕ)
    else if (j : ℕ) ≤ (i : ℕ) then Real.sqrt (1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ))
    else 0

@[simp]
theorem ar1CholeskyFactor_apply (d : ℕ) (ρ : ℝ) (i j : Fin d) :
    ar1CholeskyFactor d ρ i j =
      if (j : ℕ) = 0 then ρ ^ (i : ℕ)
      else if (j : ℕ) ≤ (i : ℕ) then Real.sqrt (1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ))
      else 0 := by rfl

theorem ar1CholeskyFactor_isLowerTriangular (d : ℕ) (ρ : ℝ) :
    (ar1CholeskyFactor d ρ).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
  have h1 : (j : ℕ) ≠ 0 := by omega
  have h2 : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
  simp [ar1CholeskyFactor_apply, h1, h2]

theorem ar1CholeskyFactor_det_ne_zero (d : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (ar1CholeskyFactor d ρ).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular (ar1CholeskyFactor d ρ)
    (ar1CholeskyFactor_isLowerTriangular d ρ)]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  by_cases hi : (i : ℕ) = 0
  · simp [ar1CholeskyFactor_apply, hi]
  · have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
    simp [ar1CholeskyFactor_apply, hi, (Real.sqrt_pos.mpr h1m).ne']

private theorem ar1CholeskyFactor_mul_transpose_entry_le_aux {d : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {i k : Fin d} (hik : (i : ℕ) ≤ (k : ℕ)) :
    (ar1CholeskyFactor d ρ * (ar1CholeskyFactor d ρ)ᵀ) i k = ρ ^ ((k : ℕ) - (i : ℕ)) := by
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1m
  let f : ℕ → ℝ := fun j ↦
    if j = 0 then ρ ^ (i : ℕ) * ρ ^ (k : ℕ)
    else if j ≤ (i : ℕ) then (1 - ρ ^ 2) * (ρ ^ ((i : ℕ) - j) * ρ ^ ((k : ℕ) - j))
    else 0
  rw [Matrix.mul_apply]
  have hsum : (∑ j : Fin d, ar1CholeskyFactor d ρ i j * (ar1CholeskyFactor d ρ)ᵀ j k) =
      ∑ j ∈ Finset.range d, f j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_apply, ar1CholeskyFactor_apply, ar1CholeskyFactor_apply]
    by_cases hj : (j : ℕ) = 0
    · simp [f, hj]
    · by_cases hji : (j : ℕ) ≤ (i : ℕ)
      · have hjk : (j : ℕ) ≤ (k : ℕ) := hji.trans hik
        simp only [f, hj, ↓reduceIte, hji, hjk]
        calc Real.sqrt (1 - ρ ^ 2) * ρ ^ ((i : ℕ) - (j : ℕ)) *
              (Real.sqrt (1 - ρ ^ 2) * ρ ^ ((k : ℕ) - (j : ℕ)))
            = Real.sqrt (1 - ρ ^ 2) ^ 2 *
                (ρ ^ ((i : ℕ) - (j : ℕ)) * ρ ^ ((k : ℕ) - (j : ℕ))) := by ring
          _ = (1 - ρ ^ 2) * (ρ ^ ((i : ℕ) - (j : ℕ)) * ρ ^ ((k : ℕ) - (j : ℕ))) := by rw [hsq]
      · simp [f, hj, hji]
  have hsub : ∑ j ∈ Finset.range d, f j = ∑ j ∈ Finset.range ((i : ℕ) + 1), f j :=
    (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjnot ↦ by
      have hgt : (i : ℕ) < j := by simpa [Finset.mem_range] using hjnot
      dsimp only [f]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]).symm
  rw [hsum, hsub, Finset.sum_range_succ']
  have h0 : f 0 = ρ ^ (i : ℕ) * ρ ^ (k : ℕ) := by simp [f]
  have htail : ∑ m ∈ Finset.range (i : ℕ), f (m + 1) =
      ∑ m ∈ Finset.range (i : ℕ),
        (ρ ^ ((i : ℕ) - (m + 1)) * ρ ^ ((k : ℕ) - (m + 1)) -
          ρ ^ ((i : ℕ) - m) * ρ ^ ((k : ℕ) - m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < (i : ℕ) := Finset.mem_range.mp hm
    have hsi : (i : ℕ) - m = ((i : ℕ) - (m + 1)) + 1 := by omega
    have hsk : (k : ℕ) - m = ((k : ℕ) - (m + 1)) + 1 := by omega
    simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      (by omega : m + 1 ≤ (i : ℕ))]
    rw [hsi, hsk, pow_succ, pow_succ]; ring
  rw [h0, htail,
    Finset.sum_range_sub (fun m ↦ ρ ^ ((i : ℕ) - m) * ρ ^ ((k : ℕ) - m)) (i : ℕ)]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.sub_zero]; ring

theorem ar1CholeskyFactor_mul_transpose (d : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ar1CholeskyFactor d ρ * (ar1CholeskyFactor d ρ)ᵀ = ar1CovMatrix d 1 ρ := by
  ext i k
  rw [ar1CovMatrix_apply, one_mul]
  rcases le_total (i : ℕ) (k : ℕ) with hik | hki
  · rw [(by omega : Int.natAbs ((i : ℤ) - (k : ℤ)) = (k : ℕ) - (i : ℕ))]
    exact ar1CholeskyFactor_mul_transpose_entry_le_aux hρ hik
  · have ht := Matrix.transpose_mul (ar1CholeskyFactor d ρ) (ar1CholeskyFactor d ρ)ᵀ
    rw [Matrix.transpose_transpose] at ht
    have hsym : (ar1CholeskyFactor d ρ * (ar1CholeskyFactor d ρ)ᵀ) i k =
        (ar1CholeskyFactor d ρ * (ar1CholeskyFactor d ρ)ᵀ) k i := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M k i) ht
      simpa [Matrix.transpose_apply] using h
    rw [hsym, (by omega : Int.natAbs ((i : ℤ) - (k : ℤ)) = (i : ℕ) - (k : ℕ))]
    exact ar1CholeskyFactor_mul_transpose_entry_le_aux hρ hki

theorem ar1CovMatrix_quadForm_eq (d : ℕ) (σsq : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) (x : Fin d → ℝ) :
    x ⬝ᵥ (ar1CovMatrix d σsq ρ) *ᵥ x =
      σsq * ∑ j : Fin d, ((ar1CholeskyFactor d ρ)ᵀ *ᵥ x) j ^ 2 := by
  have har : ar1CovMatrix d σsq ρ = σsq • ar1CovMatrix d 1 ρ := by
    ext i j; simp [ar1CovMatrix_apply]
  rw [har, Matrix.smul_mulVec, ← ar1CholeskyFactor_mul_transpose d hρ, ← Matrix.mulVec_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
    ← Matrix.transpose_transpose (ar1CholeskyFactor d ρ), Matrix.vecMul_transpose,
    Matrix.transpose_transpose]
  congr 1; simp only [dotProduct, sq]

/-- For `0 < σsq` and `|ρ| < 1` (covering all `ρ ∈ [0, 1)`), the spatial AR(1) covariance matrix
`ar1CovMatrix d σsq ρ` is strictly positive definite (`eq:ar1-cov`). -/
theorem ar1CovMatrix_posDef (d : ℕ) {σsq ρ : ℝ} (hσ : 0 < σsq) (hρ : |ρ| < 1) :
    (ar1CovMatrix d σsq ρ).PosDef := by
  have hH : (ar1CovMatrix d σsq ρ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ar1CovMatrix_isSymm d σsq ρ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH ?_
  intro x hx
  simp only [star_trivial]
  rw [ar1CovMatrix_quadForm_eq d σsq hρ x]
  have hdet : (ar1CholeskyFactor d ρ)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact ar1CholeskyFactor_det_ne_zero d hρ
  have hmul : (ar1CholeskyFactor d ρ)ᵀ *ᵥ x ≠ 0 := by
    intro h0; apply hx
    have hinv : ((ar1CholeskyFactor d ρ)ᵀ)⁻¹ *ᵥ ((ar1CholeskyFactor d ρ)ᵀ *ᵥ x) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec] at hinv
    exact hinv
  have hne : ∃ j, ((ar1CholeskyFactor d ρ)ᵀ *ᵥ x) j ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hmul (funext hnone)
  rcases hne with ⟨j₀, hj₀⟩
  exact mul_pos hσ (Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩)

end AR1Covariance

end Papers.arxiv_2605_00007
