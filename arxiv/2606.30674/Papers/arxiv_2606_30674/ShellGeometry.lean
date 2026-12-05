module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConvectiveCurl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Kirchhoff–Love Electroelastic Shell Geometry and Curvilinear Frames

Formalizes the mid-surface differential geometry, Kirchhoff–Love reference and deformed shell-space
parametrizations, covariant and contravariant metric tensors, second fundamental form, Weingarten
identity, and a smooth curved cylindrical shell witness from `arXiv:2606.30674`
(`arXiv:2606.30674v1`) over `TauCeti.PDE.crossVec3` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_30674.norm_crossVec3_sq`.
- `Papers.arxiv_2606_30674.deformedMidSurface`, `Papers.arxiv_2606_30674.surfPartial`,
  `Papers.arxiv_2606_30674.surfScalarPartial`, `Papers.arxiv_2606_30674.midSurfaceTangent`,
  `Papers.arxiv_2606_30674.midSurfaceJacobian`, `Papers.arxiv_2606_30674.midSurfaceNormal`,
  `Papers.arxiv_2606_30674.midSurfaceBasis`, `Papers.arxiv_2606_30674.midSurfaceMetric`,
  `Papers.arxiv_2606_30674.midSurfaceMetric2D`,
  `Papers.arxiv_2606_30674.midSurfaceContraMetric`.
- `Papers.arxiv_2606_30674.thicknessStretch`, `Papers.arxiv_2606_30674.shellDirector`,
  `Papers.arxiv_2606_30674.refShellMap`, `Papers.arxiv_2606_30674.defShellMap`,
  `Papers.arxiv_2606_30674.refShellBasis`, `Papers.arxiv_2606_30674.defShellBasis`,
  `Papers.arxiv_2606_30674.fderiv_refShellMap_inPlane`,
  `Papers.arxiv_2606_30674.deriv_refShellMap_thickness`,
  `Papers.arxiv_2606_30674.fderiv_defShellMap_inPlane`,
  `Papers.arxiv_2606_30674.deriv_defShellMap_thickness`,
  `Papers.arxiv_2606_30674.refShellMetric`, `Papers.arxiv_2606_30674.defShellMetric`,
  `Papers.arxiv_2606_30674.refShellMetric_block_diag`, `Papers.arxiv_2606_30674.dualBasis`.
- `Papers.arxiv_2606_30674.secondFundamentalForm`,
  `Papers.arxiv_2606_30674.isSymm_secondFundamentalForm`,
  `Papers.arxiv_2606_30674.secondFundamentalForm_eq_neg_inner_surfPartial_normal`,
  `Papers.arxiv_2606_30674.cylindricalMidSurface`,
  `Papers.arxiv_2606_30674.cylindricalMidSurface_regular_curved`.

## Source correspondence

Corresponds to `dielectric_shells.tex`:
- Section 2.1 (`\label{subsec:geom_desc}`, lines 452–554): `\label{eq: r x n relation}`,
  `\label{eq:deform_tensor}`.
- Section 2.2 curvature components (lines 596–599): `secondFundamentalForm` and Weingarten
  relation.

## Formalization Notes

None in Section 2.1.
-/

public section

namespace Papers.arxiv_2606_30674

open Filter Matrix
open TauCeti.PDE (crossVec3 crossVec3_apply_zero crossVec3_apply_one crossVec3_apply_two)
open scoped Topology Matrix

noncomputable section

/-! ### Three-dimensional Euclidean cross-product helpers on `TauCeti.PDE.crossVec3` -/

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Orthogonality of `TauCeti.PDE.crossVec3 u v` to its first factor on the right. -/
theorem inner_crossVec3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (TauCeti.PDE.crossVec3 u v) u = 0 := by
  rw [real_inner_comm]; exact TauCeti.PDE.inner_left_crossVec3 u v
/-- Orthogonality of `TauCeti.PDE.crossVec3 u v` to its second factor on the right. -/
theorem inner_crossVec3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (TauCeti.PDE.crossVec3 u v) v = 0 := by
  rw [real_inner_comm]; exact TauCeti.PDE.inner_right_crossVec3 u v

/-- Lagrange identity expressing `‖TauCeti.PDE.crossVec3 u v‖ ^ 2` via norms and inner product. -/
theorem norm_crossVec3_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖TauCeti.PDE.crossVec3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  linarith [TauCeti.PDE.norm_crossVec3_sq_add_inner_sq u v]

/-! ### Mid-surface geometry and covariant/contravariant mid-surface metrics -/

/-- Deformed mid-surface parametrization from reference mid-surface `xbar` and displacement `u`. -/
def deformedMidSurface (xbar u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := xbar θ + u θ
/-- Unapplied definitional equation for `deformedMidSurface`. -/
theorem deformedMidSurface_def (xbar u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    deformedMidSurface xbar u = fun θ ↦ xbar θ + u θ := by rfl
/-- Pointwise evaluation of `deformedMidSurface`. -/
@[simp, grind =] theorem deformedMidSurface_apply
    (xbar u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : deformedMidSurface xbar u θ = xbar θ + u θ := by rfl

/-- Partial derivative of a vector-valued surface field along parametric coordinate `α`. -/
def surfPartial (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ f θ (EuclideanSpace.single α 1)
/-- Definitional Fréchet derivative formula for `surfPartial`. -/
theorem surfPartial_def (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    surfPartial f α θ = fderiv ℝ f θ (EuclideanSpace.single α 1) := by rfl

/-- Partial derivative of a scalar surface field along parametric coordinate `α`. -/
def surfScalarPartial (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ φ θ (EuclideanSpace.single α 1)
/-- Definitional Fréchet derivative formula for `surfScalarPartial`. -/
theorem surfScalarPartial_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    surfScalarPartial φ α θ = fderiv ℝ φ θ (EuclideanSpace.single α 1) := by rfl

/-- Vanishing of `surfPartial` on a constant vector field. -/
@[simp] theorem surfPartial_const (c : EuclideanSpace ℝ (Fin 3)) (α : Fin 2)
    (θ : EuclideanSpace ℝ (Fin 2)) : surfPartial (fun _ ↦ c) α θ = 0 := by simp [surfPartial_def]
/-- Vanishing of `surfScalarPartial` on a constant scalar field. -/
@[simp] theorem surfScalarPartial_const (c : ℝ) (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    surfScalarPartial (fun _ ↦ c) α θ = 0 := by simp [surfScalarPartial_def]

/-- Linearity of `surfPartial` under vector-field addition. -/
theorem surfPartial_add {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ)
    (α : Fin 2) :
    surfPartial (fun θ' ↦ f θ' + g θ') α θ = surfPartial f α θ + surfPartial g α θ := by
  simp [surfPartial_def, fderiv_fun_add hf hg]

/-- Constant scalar multiple rule for `surfPartial`. -/
theorem surfPartial_const_smul {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (c : ℝ) (hf : DifferentiableAt ℝ f θ) (α : Fin 2) :
    surfPartial (fun θ' ↦ c • f θ') α θ = c • surfPartial f α θ := by
  simp [surfPartial_def, fderiv_fun_const_smul hf c]

/-- Product rule for `surfPartial` of a scalar field times a vector field. -/
theorem surfPartial_smul {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ θ) (hf : DifferentiableAt ℝ f θ)
    (α : Fin 2) :
    surfPartial (fun θ' ↦ φ θ' • f θ') α θ =
      surfScalarPartial φ α θ • f θ + φ θ • surfPartial f α θ := by
  simp [surfPartial_def, surfScalarPartial_def, fderiv_fun_smul hφ hf, add_comm]

/-- Product rule for `surfScalarPartial` of an Euclidean inner product of surface vector fields. -/
theorem surfScalarPartial_inner {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ)
    (α : Fin 2) :
    surfScalarPartial (fun θ' ↦ inner ℝ (f θ') (g θ')) α θ =
      inner ℝ (f θ) (surfPartial g α θ) + inner ℝ (surfPartial f α θ) (g θ) := by
  have h := (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv
  simp [surfScalarPartial_def, surfPartial_def, h]

/-- Covariant mid-surface tangent vector `a_α = ∂x / ∂θ^α` along parametric coordinate `α`. -/
def midSurfaceTangent (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := surfPartial x α θ
/-- Definitional formula for `midSurfaceTangent`. -/
theorem midSurfaceTangent_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceTangent x α θ = surfPartial x α θ := by rfl

/-- Additive decomposition of deformed covariant mid-surface tangent vectors into reference
tangent vectors plus displacement partial derivatives. -/
theorem midSurfaceTangent_deformedMidSurface
    {xbar u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hxbar : DifferentiableAt ℝ xbar θ)
    (hu : DifferentiableAt ℝ u θ) (α : Fin 2) :
    midSurfaceTangent (deformedMidSurface xbar u) α θ =
      midSurfaceTangent xbar α θ + surfPartial u α θ := by
  rw [midSurfaceTangent_def, midSurfaceTangent_def, deformedMidSurface_def]
  exact surfPartial_add hxbar hu α

/-- Differentiability of `midSurfaceTangent x α` at `θ` for a `C²` mid-surface immersion. -/
theorem diffAt_midSurfaceTangent_of_contDiffAt_two
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hx : ContDiffAt ℝ 2 x θ) (α : Fin 2) :
    DifferentiableAt ℝ (midSurfaceTangent x α) θ := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ x) θ := hx.fderiv_right (by norm_num)
  have hfun : midSurfaceTangent x α = fun y ↦ fderiv ℝ x y (EuclideanSpace.single α 1) :=
    funext fun y ↦ by rw [midSurfaceTangent_def, surfPartial_def]
  rw [hfun]
  exact (hD.clm_apply contDiffAt_const).differentiableAt one_ne_zero

/-- Symmetry of second-order surface partial derivatives `a_{α,β} = a_{β,α}` for a `C²`
mid-surface immersion. -/
theorem surfPartial_midSurfaceTangent_comm
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hx : ContDiffAt ℝ 2 x θ) (α β : Fin 2) :
    surfPartial (midSurfaceTangent x α) β θ = surfPartial (midSurfaceTangent x β) α θ := by
  have hD : DifferentiableAt ℝ (fderiv ℝ x) θ :=
    (hx.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfun : ∀ γ : Fin 2,
      midSurfaceTangent x γ = fun y ↦ fderiv ℝ x y (EuclideanSpace.single γ 1) :=
    fun γ ↦ funext fun y ↦ by rw [midSurfaceTangent_def, surfPartial_def]
  rw [surfPartial_def, surfPartial_def, hfun α, hfun β,
    TauCeti.fderiv_clm_apply_const_apply hD, TauCeti.fderiv_clm_apply_const_apply hD]
  exact (hx.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Mid-surface area Jacobian `J = ‖a₁ × a₂‖`. -/
def midSurfaceJacobian (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖crossVec3 (midSurfaceTangent x 0 θ) (midSurfaceTangent x 1 θ)‖
/-- Definitional norm formula for `midSurfaceJacobian`. -/
theorem midSurfaceJacobian_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceJacobian x θ =
      ‖crossVec3 (midSurfaceTangent x 0 θ) (midSurfaceTangent x 1 θ)‖ := by rfl
/-- Nonnegativity of `midSurfaceJacobian`. -/
theorem midSurfaceJacobian_nonneg (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ midSurfaceJacobian x θ := by
  rw [midSurfaceJacobian_def]; exact norm_nonneg _

/-- Unit normal vector `n = a³ = (a₁ × a₂) / J` on the shell mid-surface. -/
def midSurfaceNormal (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (midSurfaceJacobian x θ)⁻¹ • crossVec3 (midSurfaceTangent x 0 θ) (midSurfaceTangent x 1 θ)
/-- Definitional formula for `midSurfaceNormal`. -/
theorem midSurfaceNormal_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceNormal x θ =
      (midSurfaceJacobian x θ)⁻¹ •
        crossVec3 (midSurfaceTangent x 0 θ) (midSurfaceTangent x 1 θ) := by rfl

/-- Unit Euclidean norm of `midSurfaceNormal` whenever `midSurfaceJacobian x θ ≠ 0`. -/
theorem norm_midSurfaceNormal_of_ne_zero
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : midSurfaceJacobian x θ ≠ 0) :
    ‖midSurfaceNormal x θ‖ = 1 := by
  rw [midSurfaceNormal_def, norm_smul, Real.norm_eq_abs, ← midSurfaceJacobian_def,
    abs_inv, abs_of_nonneg (midSurfaceJacobian_nonneg x θ), inv_mul_cancel₀ hJ]

/-- Unit Euclidean norm of `midSurfaceNormal` whenever `0 < midSurfaceJacobian x θ`. -/
theorem norm_midSurfaceNormal
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : 0 < midSurfaceJacobian x θ) :
    ‖midSurfaceNormal x θ‖ = 1 :=
  norm_midSurfaceNormal_of_ne_zero (ne_of_gt hJ)

/-- Self inner product of `midSurfaceNormal` equals `1` whenever `midSurfaceJacobian x θ ≠ 0`. -/
theorem inner_midSurfaceNormal_self
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : midSurfaceJacobian x θ ≠ 0) :
    inner ℝ (midSurfaceNormal x θ) (midSurfaceNormal x θ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_midSurfaceNormal_of_ne_zero hJ, one_pow]

/-- Orthogonality of every mid-surface tangent vector `a_α` to `midSurfaceNormal`. -/
@[simp] theorem inner_midSurfaceTangent_midSurfaceNormal
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (midSurfaceTangent x α θ) (midSurfaceNormal x θ) = 0 := by
  rw [midSurfaceNormal_def, inner_smul_right]; fin_cases α <;> simp
/-- Orthogonality of `midSurfaceNormal` on the left to every mid-surface tangent vector `a_α`. -/
@[simp] theorem inner_midSurfaceNormal_midSurfaceTangent
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (midSurfaceNormal x θ) (midSurfaceTangent x α θ) = 0 := by
  rw [real_inner_comm, inner_midSurfaceTangent_midSurfaceNormal]

/-- Differentiability of `midSurfaceNormal` and local non-vanishing of `midSurfaceJacobian`
when both tangent vectors are differentiable and `midSurfaceJacobian x θ ≠ 0`. -/
theorem differentiableAt_midSurfaceNormal
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)}
    (ha0 : DifferentiableAt ℝ (midSurfaceTangent x 0) θ)
    (ha1 : DifferentiableAt ℝ (midSurfaceTangent x 1) θ)
    (hJ : midSurfaceJacobian x θ ≠ 0) :
    DifferentiableAt ℝ (midSurfaceNormal x) θ ∧
      (∀ᶠ θ' in 𝓝 θ, midSurfaceJacobian x θ' ≠ 0) := by
  have ha0c := differentiableAt_euclidean.mp ha0
  have ha1c := differentiableAt_euclidean.mp ha1
  have hcross : DifferentiableAt ℝ
      (fun θ' ↦ crossVec3 (midSurfaceTangent x 0 θ') (midSurfaceTangent x 1 θ')) θ := by
    rw [differentiableAt_euclidean]; intro i; fin_cases i
    · simp only [Fin.zero_eta, crossVec3_apply_zero]
      exact ((ha0c 1).fun_mul (ha1c 2)).fun_sub ((ha0c 2).fun_mul (ha1c 1))
    · simp only [Fin.mk_one, crossVec3_apply_one]
      exact ((ha0c 2).fun_mul (ha1c 0)).fun_sub ((ha0c 0).fun_mul (ha1c 2))
    · simp only [Fin.reduceFinMk, crossVec3_apply_two]
      exact ((ha0c 0).fun_mul (ha1c 1)).fun_sub ((ha0c 1).fun_mul (ha1c 0))
  have hc_ne : crossVec3 (midSurfaceTangent x 0 θ) (midSurfaceTangent x 1 θ) ≠ 0 := by
    rwa [← norm_ne_zero_iff, ← midSurfaceJacobian_def]
  have hJdiff : DifferentiableAt ℝ (midSurfaceJacobian x) θ := by
    rw [show midSurfaceJacobian x = fun θ' ↦
      ‖crossVec3 (midSurfaceTangent x 0 θ') (midSurfaceTangent x 1 θ')‖ from
      funext (midSurfaceJacobian_def x)]
    exact hcross.norm ℝ hc_ne
  refine ⟨?_, hJdiff.continuousAt.eventually_ne hJ⟩
  rw [show midSurfaceNormal x = fun θ' ↦ (midSurfaceJacobian x θ')⁻¹ •
      crossVec3 (midSurfaceTangent x 0 θ') (midSurfaceTangent x 1 θ') from
    funext (midSurfaceNormal_def x)]
  exact (hJdiff.inv hJ).smul hcross

/-- Full three-vector mid-surface frame `(a₁, a₂, a₃)` with `a₃ = n`. -/
def midSurfaceBasis (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  ![midSurfaceTangent x 0 θ, midSurfaceTangent x 1 θ, midSurfaceNormal x θ] i
/-- Definitional tuple formula for `midSurfaceBasis`. -/
theorem midSurfaceBasis_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceBasis x i θ =
      ![midSurfaceTangent x 0 θ, midSurfaceTangent x 1 θ, midSurfaceNormal x θ] i := by rfl
/-- First vector of `midSurfaceBasis`. -/
@[simp, grind =] theorem midSurfaceBasis_zero
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceBasis x 0 θ = midSurfaceTangent x 0 θ := by rfl
/-- Second vector of `midSurfaceBasis`. -/
@[simp, grind =] theorem midSurfaceBasis_one
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceBasis x 1 θ = midSurfaceTangent x 1 θ := by rfl
/-- Third (normal) vector of `midSurfaceBasis`. -/
@[simp, grind =] theorem midSurfaceBasis_two
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceBasis x 2 θ = midSurfaceNormal x θ := by rfl
/-- Tangential embedding indexing of `midSurfaceBasis` via `Fin.castSucc`. -/
@[simp] theorem midSurfaceBasis_castSucc
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceBasis x (Fin.castSucc α) θ = midSurfaceTangent x α θ := by fin_cases α <;> rfl

/-- Full `3 × 3` covariant mid-surface metric tensor `a_{ij} = a_i · a_j`. -/
def midSurfaceMetric (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (midSurfaceBasis x i θ) (midSurfaceBasis x j θ)
/-- Definitional Gram matrix formula for `midSurfaceMetric`. -/
theorem midSurfaceMetric_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceMetric x θ =
      Matrix.of fun i j ↦ inner ℝ (midSurfaceBasis x i θ) (midSurfaceBasis x j θ) := by rfl
/-- Entrywise evaluation of `midSurfaceMetric`. -/
@[simp, grind =] theorem midSurfaceMetric_apply
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    midSurfaceMetric x θ i j = inner ℝ (midSurfaceBasis x i θ) (midSurfaceBasis x j θ) := by rfl

/-- Tangential `2 × 2` covariant mid-surface metric tensor `a_{αβ} = a_α · a_β`. -/
def midSurfaceMetric2D (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ inner ℝ (midSurfaceTangent x α θ) (midSurfaceTangent x β θ)
/-- Definitional Gram matrix formula for `midSurfaceMetric2D`. -/
theorem midSurfaceMetric2D_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceMetric2D x θ =
      Matrix.of fun α β ↦ inner ℝ (midSurfaceTangent x α θ) (midSurfaceTangent x β θ) := by rfl
/-- Entrywise evaluation of `midSurfaceMetric2D`. -/
@[simp, grind =] theorem midSurfaceMetric2D_apply
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    midSurfaceMetric2D x θ α β =
      inner ℝ (midSurfaceTangent x α θ) (midSurfaceTangent x β θ) := by rfl

/-- Symmetry of `midSurfaceMetric`. -/
theorem isSymm_midSurfaceMetric (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : (midSurfaceMetric x θ).IsSymm := by
  ext i j; simp [real_inner_comm]
/-- Symmetry of `midSurfaceMetric2D`. -/
theorem isSymm_midSurfaceMetric2D (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : (midSurfaceMetric2D x θ).IsSymm := by
  ext α β; simp [real_inner_comm]

/-- Determinant of the `2 × 2` mid-surface metric equals the squared mid-surface Jacobian. -/
theorem det_midSurfaceMetric2D (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    (midSurfaceMetric2D x θ).det = midSurfaceJacobian x θ ^ 2 := by
  rw [Matrix.det_fin_two, midSurfaceJacobian_def, norm_crossVec3_sq]
  simp only [midSurfaceMetric2D_apply, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (midSurfaceTangent x 1 θ) (midSurfaceTangent x 0 θ)]; ring

/-- Off-block vanishing `(α, 3)` of `midSurfaceMetric`. -/
theorem midSurfaceMetric_castSucc_two
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    midSurfaceMetric x θ (Fin.castSucc α) 2 = 0 := by simp
/-- Off-block vanishing `(3, α)` of `midSurfaceMetric`. -/
theorem midSurfaceMetric_two_castSucc
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    midSurfaceMetric x θ 2 (Fin.castSucc α) = 0 := by simp
/-- Normal-normal entry `a_{33} = 1` of `midSurfaceMetric` when `midSurfaceJacobian x θ ≠ 0`. -/
theorem midSurfaceMetric_two_two {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : midSurfaceJacobian x θ ≠ 0) :
    midSurfaceMetric x θ 2 2 = 1 := by
  rw [midSurfaceMetric_apply, midSurfaceBasis_two, inner_midSurfaceNormal_self hJ]

/-- Determinant of the `3 × 3` mid-surface metric equals `midSurfaceJacobian x θ ^ 2`
whenever `midSurfaceJacobian x θ ≠ 0`. -/
theorem det_midSurfaceMetric {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : midSurfaceJacobian x θ ≠ 0) :
    (midSurfaceMetric x θ).det = midSurfaceJacobian x θ ^ 2 := by
  rw [Matrix.det_fin_three, ← det_midSurfaceMetric2D x θ, Matrix.det_fin_two]
  have h02 : midSurfaceMetric x θ 0 2 = 0 := midSurfaceMetric_castSucc_two x θ 0
  have h12 : midSurfaceMetric x θ 1 2 = 0 := midSurfaceMetric_castSucc_two x θ 1
  have h20 : midSurfaceMetric x θ 2 0 = 0 := midSurfaceMetric_two_castSucc x θ 0
  have h21 : midSurfaceMetric x θ 2 1 = 0 := midSurfaceMetric_two_castSucc x θ 1
  have h22 : midSurfaceMetric x θ 2 2 = 1 := midSurfaceMetric_two_two hJ
  simp only [h02, h12, h20, h21, h22, midSurfaceMetric_apply, midSurfaceBasis_zero,
    midSurfaceBasis_one, midSurfaceMetric2D_apply]
  ring

/-- Contravariant `3 × 3` mid-surface metric tensor `a^{ij}`. -/
def midSurfaceContraMetric (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ := (midSurfaceMetric x θ)⁻¹
/-- Definitional inverse formula for `midSurfaceContraMetric`. -/
theorem midSurfaceContraMetric_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceContraMetric x θ = (midSurfaceMetric x θ)⁻¹ := by rfl

/-- Contravariant-covariant Kronecker identity `a^{ik} a_{kj} = δ^i_j` on the mid-surface
when `0 < midSurfaceJacobian x θ`. -/
theorem midSurfaceContraMetric_mul_midSurfaceMetric
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : 0 < midSurfaceJacobian x θ) :
    midSurfaceContraMetric x θ * midSurfaceMetric x θ = 1 := by
  rw [midSurfaceContraMetric_def]; apply Matrix.nonsing_inv_mul
  rw [isUnit_iff_ne_zero, det_midSurfaceMetric (ne_of_gt hJ)]
  exact pow_ne_zero 2 (ne_of_gt hJ)

/-- Covariant-contravariant Kronecker identity `a_{ik} a^{kj} = δ^i_j` on the mid-surface
when `0 < midSurfaceJacobian x θ`. -/
theorem midSurfaceMetric_mul_midSurfaceContraMetric
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : 0 < midSurfaceJacobian x θ) :
    midSurfaceMetric x θ * midSurfaceContraMetric x θ = 1 := by
  rw [midSurfaceContraMetric_def]; apply Matrix.mul_nonsing_inv
  rw [isUnit_iff_ne_zero, det_midSurfaceMetric (ne_of_gt hJ)]
  exact pow_ne_zero 2 (ne_of_gt hJ)

/-! ### Three-dimensional Kirchhoff–Love shell space and covariant/contravariant bases -/

/-- Through-thickness stretch ratio `λ₃ = h / h̄`. -/
def thicknessStretch (h hbar : ℝ) : ℝ := h / hbar
/-- Definitional ratio formula for `thicknessStretch`. -/
theorem thicknessStretch_def (h hbar : ℝ) : thicknessStretch h hbar = h / hbar := by rfl
/-- Unit thickness stretch in the undeformed thickness configuration. -/
@[simp] theorem thicknessStretch_self {hbar : ℝ} (hh : hbar ≠ 0) :
    thicknessStretch hbar hbar = 1 := by rw [thicknessStretch_def, div_self hh]

/-- Deformed shell director vector `d = λ₃ n`. -/
def shellDirector (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  lam3 θ • midSurfaceNormal x θ
/-- Unapplied definitional equation for `shellDirector`. -/
theorem shellDirector_def (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    shellDirector lam3 x = fun θ ↦ lam3 θ • midSurfaceNormal x θ := by rfl
/-- Pointwise evaluation of `shellDirector`. -/
@[simp, grind =] theorem shellDirector_apply (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    shellDirector lam3 x θ = lam3 θ • midSurfaceNormal x θ := by rfl

/-- Reference Kirchhoff–Love shell body parametrization `r̄(θ, θ³) = x̄(θ) + θ³ n̄(θ)`. -/
def refShellMap (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  xbar θ + θ3 • midSurfaceNormal xbar θ
/-- Unapplied definitional equation for `refShellMap`. -/
theorem refShellMap_def (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    refShellMap xbar = fun θ θ3 ↦ xbar θ + θ3 • midSurfaceNormal xbar θ := by rfl
/-- Pointwise evaluation of `refShellMap`. -/
@[simp, grind =] theorem refShellMap_apply
    (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    refShellMap xbar θ θ3 = xbar θ + θ3 • midSurfaceNormal xbar θ := by rfl

/-- Deformed Kirchhoff–Love shell body parametrization `r(θ, θ³) = x(θ) + θ³ d(θ)`. -/
def defShellMap (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x θ + θ3 • shellDirector lam3 x θ
/-- Unapplied definitional equation for `defShellMap`. -/
theorem defShellMap_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ) :
    defShellMap x lam3 = fun θ θ3 ↦ x θ + θ3 • shellDirector lam3 x θ := by rfl
/-- Pointwise evaluation of `defShellMap`. -/
@[simp, grind =] theorem defShellMap_apply
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    defShellMap x lam3 θ θ3 = x θ + θ3 • shellDirector lam3 x θ := by rfl

/-- Reference covariant three-dimensional shell basis `(ḡ₁, ḡ₂, ḡ₃)`. -/
def refShellBasis (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ![midSurfaceTangent xbar 0 θ + θ3 • surfPartial (midSurfaceNormal xbar) 0 θ,
    midSurfaceTangent xbar 1 θ + θ3 • surfPartial (midSurfaceNormal xbar) 1 θ,
    midSurfaceNormal xbar θ] i
/-- Definitional tuple formula for `refShellBasis`. -/
theorem refShellBasis_def (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    refShellBasis xbar i θ θ3 =
      ![midSurfaceTangent xbar 0 θ + θ3 • surfPartial (midSurfaceNormal xbar) 0 θ,
        midSurfaceTangent xbar 1 θ + θ3 • surfPartial (midSurfaceNormal xbar) 1 θ,
        midSurfaceNormal xbar θ] i := by rfl
/-- Tangential components `ḡ_α = ā_α + θ³ n̄_{,α}` of `refShellBasis`. -/
@[simp] theorem refShellBasis_castSucc (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    refShellBasis xbar (Fin.castSucc α) θ θ3 =
      midSurfaceTangent xbar α θ + θ3 • surfPartial (midSurfaceNormal xbar) α θ := by
  fin_cases α <;> rfl
/-- Transverse component `ḡ₃ = n̄` of `refShellBasis`. -/
@[simp, grind =] theorem refShellBasis_two
    (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    refShellBasis xbar 2 θ θ3 = midSurfaceNormal xbar θ := by rfl
/-- Mid-surface restriction `θ³ = 0` of `refShellBasis`. -/
@[simp] theorem refShellBasis_zero_thickness
    (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 2)) :
    refShellBasis xbar i θ 0 = midSurfaceBasis xbar i θ := by
  fin_cases i <;> simp [refShellBasis_def, midSurfaceBasis_def]

/-- Deformed covariant three-dimensional shell basis `(g₁, g₂, g₃)`. -/
def defShellBasis (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ![midSurfaceTangent x 0 θ + θ3 • surfPartial (shellDirector lam3 x) 0 θ,
    midSurfaceTangent x 1 θ + θ3 • surfPartial (shellDirector lam3 x) 1 θ,
    shellDirector lam3 x θ] i
/-- Definitional tuple formula for `defShellBasis`. -/
theorem defShellBasis_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    defShellBasis x lam3 i θ θ3 =
      ![midSurfaceTangent x 0 θ + θ3 • surfPartial (shellDirector lam3 x) 0 θ,
        midSurfaceTangent x 1 θ + θ3 • surfPartial (shellDirector lam3 x) 1 θ,
        shellDirector lam3 x θ] i := by rfl
/-- Tangential components `g_α = a_α + θ³ d_{,α}` of `defShellBasis`. -/
@[simp] theorem defShellBasis_castSucc (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    defShellBasis x lam3 (Fin.castSucc α) θ θ3 =
      midSurfaceTangent x α θ + θ3 • surfPartial (shellDirector lam3 x) α θ := by
  fin_cases α <;> rfl
/-- Transverse component `g₃ = d` of `defShellBasis`. -/
@[simp, grind =] theorem defShellBasis_two
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    defShellBasis x lam3 2 θ θ3 = shellDirector lam3 x θ := by rfl

/-- In-plane Fréchet derivative of `refShellMap` recovers `refShellBasis`. -/
theorem fderiv_refShellMap_inPlane
    {xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hxbar : DifferentiableAt ℝ xbar θ)
    (hn : DifferentiableAt ℝ (midSurfaceNormal xbar) θ) (α : Fin 2) (θ3 : ℝ) :
    fderiv ℝ (fun θ' ↦ refShellMap xbar θ' θ3) θ (EuclideanSpace.single α 1) =
      midSurfaceTangent xbar α θ + θ3 • surfPartial (midSurfaceNormal xbar) α θ := by
  rw [show (fun θ' ↦ refShellMap xbar θ' θ3) =
      fun θ' ↦ xbar θ' + θ3 • midSurfaceNormal xbar θ' from
      funext fun θ' ↦ refShellMap_apply xbar θ' θ3,
    ← surfPartial_def, surfPartial_add hxbar ((differentiableAt_const θ3).fun_smul hn) α,
    surfPartial_const_smul θ3 hn α, midSurfaceTangent_def]

/-- Through-thickness derivative of `refShellMap` recovers `midSurfaceNormal`. -/
theorem deriv_refShellMap_thickness
    (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    deriv (fun t ↦ refShellMap xbar θ t) θ3 = midSurfaceNormal xbar θ := by
  have hd : HasDerivAt (fun t : ℝ ↦ xbar θ + t • midSurfaceNormal xbar θ)
      (midSurfaceNormal xbar θ) θ3 := by
    simpa [one_smul] using
      ((hasDerivAt_id θ3).smul_const (midSurfaceNormal xbar θ)).const_add (xbar θ)
  simpa [refShellMap_apply] using hd.deriv

/-- In-plane Fréchet derivative of `defShellMap` recovers `defShellBasis`. -/
theorem fderiv_defShellMap_inPlane
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {lam3 : EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hx : DifferentiableAt ℝ x θ)
    (hd : DifferentiableAt ℝ (shellDirector lam3 x) θ) (α : Fin 2) (θ3 : ℝ) :
    fderiv ℝ (fun θ' ↦ defShellMap x lam3 θ' θ3) θ (EuclideanSpace.single α 1) =
      midSurfaceTangent x α θ + θ3 • surfPartial (shellDirector lam3 x) α θ := by
  rw [show (fun θ' ↦ defShellMap x lam3 θ' θ3) =
      fun θ' ↦ x θ' + θ3 • shellDirector lam3 x θ' from
      funext fun θ' ↦ defShellMap_apply x lam3 θ' θ3,
    ← surfPartial_def, surfPartial_add hx ((differentiableAt_const θ3).fun_smul hd) α,
    surfPartial_const_smul θ3 hd α, midSurfaceTangent_def]

/-- Through-thickness derivative of `defShellMap` recovers `shellDirector`. -/
theorem deriv_defShellMap_thickness
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    deriv (fun t ↦ defShellMap x lam3 θ t) θ3 = shellDirector lam3 x θ := by
  have hd : HasDerivAt (fun t : ℝ ↦ x θ + t • shellDirector lam3 x θ)
      (shellDirector lam3 x θ) θ3 := by
    simpa [one_smul] using
      ((hasDerivAt_id θ3).smul_const (shellDirector lam3 x θ)).const_add (x θ)
  simpa [defShellMap_apply] using hd.deriv

/-- Gram matrix `G_{ij} = g_i · g_j` of a three-vector shell basis. -/
def shellBasisGram (gvec : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (gvec i) (gvec j)
/-- Definitional formula for `shellBasisGram`. -/
theorem shellBasisGram_def (gvec : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    shellBasisGram gvec = Matrix.of fun i j ↦ inner ℝ (gvec i) (gvec j) := by rfl
/-- Entrywise evaluation of `shellBasisGram`. -/
@[simp, grind =] theorem shellBasisGram_apply (gvec : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : shellBasisGram gvec i j = inner ℝ (gvec i) (gvec j) := by rfl
/-- Symmetry of `shellBasisGram`. -/
theorem isSymm_shellBasisGram (gvec : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (shellBasisGram gvec).IsSymm := by ext i j; simp [real_inner_comm]

/-- Reference covariant shell metric `ḡ_{ij} = ḡ_i · ḡ_j`. -/
def refShellMetric (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  shellBasisGram fun i ↦ refShellBasis xbar i θ θ3
/-- Definitional formula for `refShellMetric`. -/
theorem refShellMetric_def (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    refShellMetric xbar θ θ3 = shellBasisGram fun i ↦ refShellBasis xbar i θ θ3 := by rfl
/-- Entrywise evaluation of `refShellMetric`. -/
@[simp, grind =] theorem refShellMetric_apply
    (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) (i j : Fin 3) :
    refShellMetric xbar θ θ3 i j =
      inner ℝ (refShellBasis xbar i θ θ3) (refShellBasis xbar j θ θ3) := by rfl

/-- Deformed covariant shell metric `g_{ij} = g_i · g_j`. -/
def defShellMetric (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  shellBasisGram fun i ↦ defShellBasis x lam3 i θ θ3
/-- Definitional formula for `defShellMetric`. -/
theorem defShellMetric_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    defShellMetric x lam3 θ θ3 = shellBasisGram fun i ↦ defShellBasis x lam3 i θ θ3 := by rfl
/-- Entrywise evaluation of `defShellMetric`. -/
@[simp, grind =] theorem defShellMetric_apply
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) (i j : Fin 3) :
    defShellMetric x lam3 θ θ3 i j =
      inner ℝ (defShellBasis x lam3 i θ θ3) (defShellBasis x lam3 j θ θ3) := by rfl

/-- Orthogonality `n̄_{,α} · n̄ = 0` of unit-normal surface derivatives to the unit normal. -/
theorem inner_surfPartial_midSurfaceNormal_self
    {xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hn : DifferentiableAt ℝ (midSurfaceNormal xbar) θ)
    (hJ : ∀ᶠ θ' in 𝓝 θ, midSurfaceJacobian xbar θ' ≠ 0) (α : Fin 2) :
    inner ℝ (surfPartial (midSurfaceNormal xbar) α θ) (midSurfaceNormal xbar θ) = 0 := by
  have hev : (fun θ' ↦ inner ℝ (midSurfaceNormal xbar θ') (midSurfaceNormal xbar θ')) =ᶠ[𝓝 θ]
      fun _ ↦ (1 : ℝ) := hJ.mono fun θ' hθ' ↦ inner_midSurfaceNormal_self hθ'
  have h0 : surfScalarPartial
      (fun θ' ↦ inner ℝ (midSurfaceNormal xbar θ') (midSurfaceNormal xbar θ')) α θ = 0 := by
    rw [surfScalarPartial_def, hev.fderiv_eq]; simp
  rw [surfScalarPartial_inner hn hn α] at h0
  linarith [real_inner_comm (midSurfaceNormal xbar θ) (surfPartial (midSurfaceNormal xbar) α θ)]

/-- Exact block-diagonality of the reference shell metric `refShellMetric`:
`ḡ_{α3} = 0`, `ḡ_{3α} = 0`, and `ḡ_{33} = 1`. -/
theorem refShellMetric_block_diag
    {xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hn : DifferentiableAt ℝ (midSurfaceNormal xbar) θ)
    (hJ : ∀ᶠ θ' in 𝓝 θ, midSurfaceJacobian xbar θ' ≠ 0) (θ3 : ℝ) :
    (∀ α : Fin 2, refShellMetric xbar θ θ3 (Fin.castSucc α) 2 = 0 ∧
      refShellMetric xbar θ θ3 2 (Fin.castSucc α) = 0) ∧
      refShellMetric xbar θ θ3 2 2 = 1 := by
  refine ⟨fun α ↦ ?_, ?_⟩
  · have hα := inner_surfPartial_midSurfaceNormal_self hn hJ α
    have h1 : refShellMetric xbar θ θ3 (Fin.castSucc α) 2 = 0 := by
      simp [inner_add_left, inner_smul_left, hα]
    exact ⟨h1, by simpa [real_inner_comm] using h1⟩
  · rw [refShellMetric_apply, refShellBasis_two, inner_midSurfaceNormal_self hJ.self_of_nhds]

/-- Contravariant dual basis `g^i = ∑_j (G⁻¹)_{ij} g_j` associated with a three-vector basis. -/
def dualBasis (gvec : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) := ∑ j : Fin 3, (shellBasisGram gvec)⁻¹ i j • gvec j
/-- Definitional linear-combination formula for `dualBasis`. -/
theorem dualBasis_def (gvec : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    dualBasis gvec i = ∑ j : Fin 3, (shellBasisGram gvec)⁻¹ i j • gvec j := by rfl

/-- Kronecker biorthogonality `g^i · g_j = δ^i_j` between `dualBasis` and the covariant basis. -/
theorem inner_dualBasis_basis {gvec : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hdet : (shellBasisGram gvec).det ≠ 0) (i j : Fin 3) :
    inner ℝ (dualBasis gvec i) (gvec j) = if i = j then 1 else 0 := by
  rw [dualBasis_def, sum_inner]
  simp_rw [inner_smul_left, RCLike.conj_to_real, ← shellBasisGram_apply]
  have hmul : ((shellBasisGram gvec)⁻¹ * shellBasisGram gvec) i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
  rwa [Matrix.mul_apply, Matrix.one_apply] at hmul

/-- Contravariant metric identity `g^i · g^j = (G⁻¹)_{ij}` for `dualBasis`. -/
theorem inner_dualBasis_self {gvec : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hdet : (shellBasisGram gvec).det ≠ 0) (i j : Fin 3) :
    inner ℝ (dualBasis gvec i) (dualBasis gvec j) = (shellBasisGram gvec)⁻¹ i j := by
  nth_rw 2 [dualBasis_def]
  rw [inner_sum]
  simp_rw [inner_smul_right, inner_dualBasis_basis hdet]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsymm : ((shellBasisGram gvec)⁻¹)ᵀ = (shellBasisGram gvec)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_shellBasisGram gvec).eq]
  simpa using congr_fun (congr_fun hsymm i) j

/-! ### Second fundamental form, Weingarten identity, and curved cylindrical shell witness -/

/-- Second fundamental form `b_{αβ} = a_{α,β} · n` of a mid-surface immersion. -/
def secondFundamentalForm (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ inner ℝ (surfPartial (midSurfaceTangent x α) β θ) (midSurfaceNormal x θ)
/-- Definitional matrix formula for `secondFundamentalForm`. -/
theorem secondFundamentalForm_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    secondFundamentalForm x θ =
      Matrix.of fun α β ↦
        inner ℝ (surfPartial (midSurfaceTangent x α) β θ) (midSurfaceNormal x θ) := by rfl
/-- Entrywise evaluation of `secondFundamentalForm`. -/
@[simp, grind =] theorem secondFundamentalForm_apply
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    secondFundamentalForm x θ α β =
      inner ℝ (surfPartial (midSurfaceTangent x α) β θ) (midSurfaceNormal x θ) := by rfl

/-- Symmetry `b_{αβ} = b_{βα}` of `secondFundamentalForm` for a `C²` mid-surface immersion. -/
theorem isSymm_secondFundamentalForm
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hx : ContDiffAt ℝ 2 x θ) :
    (secondFundamentalForm x θ).IsSymm := by
  ext α β; simp [surfPartial_midSurfaceTangent_comm hx β α]

/-- Weingarten identity `b_{αβ} = -a_α · n_{,β}` relating normal curvature components to
surface partial derivatives of the unit normal. -/
theorem secondFundamentalForm_eq_neg_inner_surfPartial_normal
    {x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} {α : Fin 2}
    (ha : DifferentiableAt ℝ (midSurfaceTangent x α) θ)
    (hn : DifferentiableAt ℝ (midSurfaceNormal x) θ) (β : Fin 2) :
    secondFundamentalForm x θ α β =
      -inner ℝ (midSurfaceTangent x α θ) (surfPartial (midSurfaceNormal x) β θ) := by
  have hzero : surfScalarPartial
      (fun θ' ↦ inner ℝ (midSurfaceTangent x α θ') (midSurfaceNormal x θ')) β θ = 0 := by
    simp [inner_midSurfaceTangent_midSurfaceNormal]
  rw [surfScalarPartial_inner ha hn β] at hzero
  rw [secondFundamentalForm_apply]; linarith

/-- Smooth curved cylindrical shell mid-surface of radius `R` in `EuclideanSpace ℝ (Fin 3)`. -/
def cylindricalMidSurface (R : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![R * Real.cos (θ 0), R * Real.sin (θ 0), θ 1]
/-- Definitional formula for `cylindricalMidSurface`. -/
theorem cylindricalMidSurface_def (R : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    cylindricalMidSurface R θ =
      WithLp.toLp 2 ![R * Real.cos (θ 0), R * Real.sin (θ 0), θ 1] := by rfl

private lemma euclidean3_fderiv_coord {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ v : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f θ) (i : Fin 3) :
    (fderiv ℝ f θ v) i = fderiv ℝ (fun y ↦ f y i) θ v := by
  have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp θ
    hf.hasFDerivAt).fderiv
  exact (congr_arg (fun L ↦ L v) h).symm

/-- Smoothness and non-degenerate positive Jacobian with nonzero curvature for
`cylindricalMidSurface R` whenever `0 < R`. -/
theorem cylindricalMidSurface_regular_curved {R : ℝ} (hR : 0 < R)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 (cylindricalMidSurface R) θ ∧
      midSurfaceJacobian (cylindricalMidSurface R) θ = R ∧
      0 < midSurfaceJacobian (cylindricalMidSurface R) θ ∧
      DifferentiableAt ℝ (midSurfaceNormal (cylindricalMidSurface R)) θ ∧
      secondFundamentalForm (cylindricalMidSurface R) θ 0 0 = -R := by
  have hcoord0 : ContDiff ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ θ' 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hcoord1 : ContDiff ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ θ' 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hc2 : ContDiff ℝ 2 (cylindricalMidSurface R) := by
    rw [contDiff_euclidean]; intro i; fin_cases i
    · simpa [cylindricalMidSurface_def] using contDiff_const.mul (Real.contDiff_cos.comp hcoord0)
    · simpa [cylindricalMidSurface_def] using contDiff_const.mul (Real.contDiff_sin.comp hcoord0)
    · simpa [cylindricalMidSurface_def] using hcoord1
  have ha0_eq : ∀ θ', midSurfaceTangent (cylindricalMidSurface R) 0 θ' =
      WithLp.toLp 2 ![-R * Real.sin (θ' 0), R * Real.cos (θ' 0), 0] := fun θ' ↦ by
    have hp0 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := θ')
    have hp1 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := θ')
    have hdf := (hc2.contDiffAt (x := θ')).differentiableAt (by norm_num)
    ext i; rw [midSurfaceTangent_def, surfPartial_def, euclidean3_fderiv_coord hdf i]
    fin_cases i
    · have h := (((Real.hasDerivAt_cos (θ' 0)).comp_hasFDerivAt θ' hp0).const_mul R).fderiv
      simpa [cylindricalMidSurface_def, PiLp.single_apply] using
        congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h
    · have h := (((Real.hasDerivAt_sin (θ' 0)).comp_hasFDerivAt θ' hp0).const_mul R).fderiv
      simpa [cylindricalMidSurface_def, PiLp.single_apply] using
        congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h
    · have h := hp1.fderiv
      simpa [cylindricalMidSurface_def, PiLp.single_apply] using
        congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h
  have ha1_eq : ∀ θ', midSurfaceTangent (cylindricalMidSurface R) 1 θ' =
      WithLp.toLp 2 ![0, 0, 1] := fun θ' ↦ by
    have hp0 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := θ')
    have hp1 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := θ')
    have hdf := (hc2.contDiffAt (x := θ')).differentiableAt (by norm_num)
    ext i; rw [midSurfaceTangent_def, surfPartial_def, euclidean3_fderiv_coord hdf i]
    fin_cases i
    · have h := (((Real.hasDerivAt_cos (θ' 0)).comp_hasFDerivAt θ' hp0).const_mul R).fderiv
      simpa [cylindricalMidSurface_def, PiLp.single_apply] using
        congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
    · have h := (((Real.hasDerivAt_sin (θ' 0)).comp_hasFDerivAt θ' hp0).const_mul R).fderiv
      simpa [cylindricalMidSurface_def, PiLp.single_apply] using
        congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
    · have h := hp1.fderiv
      simpa [cylindricalMidSurface_def, PiLp.single_apply] using
        congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
  have hcross_eq : crossVec3 (midSurfaceTangent (cylindricalMidSurface R) 0 θ)
      (midSurfaceTangent (cylindricalMidSurface R) 1 θ) =
      WithLp.toLp 2 ![R * Real.cos (θ 0), R * Real.sin (θ 0), 0] := by
    ext i; fin_cases i <;> simp [ha0_eq θ, ha1_eq θ]
  have hJ_eq : midSurfaceJacobian (cylindricalMidSurface R) θ = R := by
    have hsq : ‖crossVec3 (midSurfaceTangent (cylindricalMidSurface R) 0 θ)
        (midSurfaceTangent (cylindricalMidSurface R) 1 θ)‖ ^ 2 = R ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hcross_eq, inner_fin3_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc R * Real.cos (θ 0) * (R * Real.cos (θ 0)) +
            R * Real.sin (θ 0) * (R * Real.sin (θ 0)) + 0 * 0
        _ = R ^ 2 * (Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [midSurfaceJacobian_def]
    nlinarith [norm_nonneg (crossVec3 (midSurfaceTangent (cylindricalMidSurface R) 0 θ)
      (midSurfaceTangent (cylindricalMidSurface R) 1 θ)), hR]
  have ha0_diff := diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) 0
  have hn_diff := (differentiableAt_midSurfaceNormal ha0_diff
    (diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) 1)
    (by rw [hJ_eq]; exact ne_of_gt hR)).1
  have ha00 : surfPartial (midSurfaceTangent (cylindricalMidSurface R) 0) 0 θ =
      WithLp.toLp 2 ![-R * Real.cos (θ 0), -R * Real.sin (θ 0), 0] := by
    have hp0 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := θ)
    ext i; rw [surfPartial_def, euclidean3_fderiv_coord ha0_diff i]
    have hfun : (fun y ↦ midSurfaceTangent (cylindricalMidSurface R) 0 y i) =
        fun y ↦ (![-R * Real.sin (y 0), R * Real.cos (y 0), 0] : Fin 3 → ℝ) i :=
      funext fun y ↦ by simp [ha0_eq y]
    rw [hfun]; fin_cases i
    · have h := (((Real.hasDerivAt_sin (θ 0)).comp_hasFDerivAt θ hp0).const_mul (-R)).fderiv
      simpa [PiLp.single_apply] using
        congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h
    · have h := (((Real.hasDerivAt_cos (θ 0)).comp_hasFDerivAt θ hp0).const_mul R).fderiv
      simpa [PiLp.single_apply] using
        congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h
    · simp
  have hb00 : secondFundamentalForm (cylindricalMidSurface R) θ 0 0 = -R := by
    rw [secondFundamentalForm_apply, ha00, midSurfaceNormal_def, hJ_eq, hcross_eq,
      inner_smul_right, inner_fin3_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hne : R ≠ 0 := ne_of_gt hR
    calc R⁻¹ * (-R * Real.cos (θ 0) * (R * Real.cos (θ 0)) +
          -R * Real.sin (θ 0) * (R * Real.sin (θ 0)) + 0 * 0)
      _ = R⁻¹ * (-R ^ 2 * (Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2)) := by ring
      _ = R⁻¹ * (-R ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = -R := by field_simp [hne]
  exact ⟨hc2.contDiffAt, hJ_eq, by rw [hJ_eq]; exact hR, hn_diff, hb00⟩

end

end Papers.arxiv_2606_30674

end
