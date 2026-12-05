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

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.StokesOseenExterior.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions for Mean-Field Path-Integral Diffusion

This module defines the interaction potentials, governing partial differential equation predicates,
and optimal score/density functionals for Mean-Field Path-Integral Diffusion (MF-PID), together
with linear-field and divergence calculus helpers extending `TauCeti.PDE.pointwiseDiv`.

## Main declarations

* `Papers.arxiv_2605_00007.pointwiseDiv_eq_sum_orthonormalBasis`, `pointwiseDiv_add`,
  `pointwiseDiv_sub`, `pointwiseDiv_const_smul`, and `pointwiseDiv_affine_toEuclideanLin`:
  orthonormal-basis expansion, linearity, and affine-field helpers for `TauCeti.PDE.pointwiseDiv`.
* `Papers.arxiv_2605_00007.effectivePotential` and
  `Papers.arxiv_2605_00007.effectivePotentialDensity`: mean-field effective potential
  $V_t^{(\mathrm{eff})}(x) = \int V_t(x - y) \, \mathrm{d}p_t(y)$.
* `Papers.arxiv_2605_00007.quadMatrixPotential`,
  `Papers.arxiv_2605_00007.isotropicQuadPotential`, and
  `Papers.arxiv_2605_00007.guidedQuadPotential`: quadratic matrix, isotropic, and guided
  interaction potentials.
* `Papers.arxiv_2605_00007.IsMFHJBSolutionAt`, `Papers.arxiv_2605_00007.IsLinearHJBSolutionAt`,
  `Papers.arxiv_2605_00007.IsForwardGreenSolutionAt`, and
  `Papers.arxiv_2605_00007.IsKFPSolutionAt`: pointwise governing PDE predicates for the nonlinear
  HJB, Hopf-Cole linear HJB, forward Green, and Kolmogorov-Fokker-Planck equations.
* `Papers.arxiv_2605_00007.scoreFromPsi`, `Papers.arxiv_2605_00007.terminalPsi`,
  `Papers.arxiv_2605_00007.greenMarginalDensity`, `Papers.arxiv_2605_00007.sotPsi`,
  `Papers.arxiv_2605_00007.sotScore`, and `Papers.arxiv_2605_00007.linearInterpolant`:
  optimal score, Green-function representations, and linear mean interpolant.
* `Papers.arxiv_2605_00007.PWCGrid` and `Papers.arxiv_2605_00007.pwcGuidance`:
  strictly increasing PWC time partition $0 = t_0 < t_1 < \cdots < t_M = 1$ and explicit
  piecewise-constant guidance evaluation.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 486-538, 931-1061, and 1422-1461 (`\label{SI:theory}`,
  `\label{SI:eq:kfp-mf}`, `\label{SI:eq:cost-J}`, `\label{SI:eq:hjb-mf}`,
  `\label{SI:eq:lin-hjb}`, `\label{SI:eq:u-star-terminal}`, `\label{SI:eq:kfp-optimal}`,
  `\label{SI:eq:green-minus}`, `\label{SI:eq:green-plus}`, `\label{SI:eq:psi-p-green}`,
  `\label{SI:eq:u-star-SOT}`, `\label{SI:quad:pwc}`, `\label{SI:eq:nu-pwc-explicit}`) in
  `arXiv:2605.00007` (v1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory InnerProductSpace TauCeti.PDE
open scoped RealInnerProductSpace Laplacian Matrix Gradient

section DivergenceBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expansion of the trace of a linear endomorphism along an orthonormal basis. -/
theorem trace_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (L : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E L = ∑ i, ⟪b i, L (b i)⟫ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis L, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

/-- Expansion of `TauCeti.PDE.pointwiseDiv` along an orthonormal basis. -/
theorem pointwiseDiv_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (v : E → E) (x : E) :
    pointwiseDiv v x = ∑ i, ⟪b i, fderiv ℝ v x (b i)⟫ := by
  rw [pointwiseDiv_apply]
  exact trace_eq_sum_orthonormalBasis b (fderiv ℝ v x : E →ₗ[ℝ] E)

/-- Additivity of `TauCeti.PDE.pointwiseDiv` for differentiable fields. -/
theorem pointwiseDiv_add {v w : E → E} {x : E} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    pointwiseDiv (fun y ↦ v y + w y) x = pointwiseDiv v x + pointwiseDiv w x := by
  have hfd : fderiv ℝ (fun y ↦ v y + w y) x = fderiv ℝ v x + fderiv ℝ w x :=
    (hv.hasFDerivAt.add hw.hasFDerivAt).fderiv
  simp [pointwiseDiv_apply, hfd]

/-- Linearity under subtraction of `TauCeti.PDE.pointwiseDiv` for differentiable fields. -/
theorem pointwiseDiv_sub {v w : E → E} {x : E} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    pointwiseDiv (fun y ↦ v y - w y) x = pointwiseDiv v x - pointwiseDiv w x := by
  have hfd : fderiv ℝ (fun y ↦ v y - w y) x = fderiv ℝ v x - fderiv ℝ w x :=
    (hv.hasFDerivAt.sub hw.hasFDerivAt).fderiv
  simp [pointwiseDiv_apply, hfd]

/-- Scalar homogeneity of `TauCeti.PDE.pointwiseDiv` for differentiable fields. -/
theorem pointwiseDiv_const_smul (c : ℝ) {v : E → E} {x : E} (hv : DifferentiableAt ℝ v x) :
    pointwiseDiv (fun y ↦ c • v y) x = c * pointwiseDiv v x := by
  have hfd : fderiv ℝ (fun y ↦ c • v y) x = c • fderiv ℝ v x :=
    (hv.hasFDerivAt.const_smul c).fderiv
  simp [pointwiseDiv_apply, hfd]

end DivergenceBasic

section DivergenceFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Differentiability of `∇ g` at a $C^2$ point. -/
theorem differentiableAt_gradient {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    DifferentiableAt ℝ (∇ g) x :=
  (hg.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- Symmetry of the Hessian operator `fderiv ℝ (∇ g) x` for a $C^2$ scalar function $g$. -/
theorem inner_fderiv_gradient_comm {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (u w : E) :
    ⟪u, fderiv ℝ (∇ g) x w⟫ = ⟪w, fderiv ℝ (∇ g) x u⟫ := by
  rw [real_inner_comm (fderiv ℝ (∇ g) x w) u, TauCeti.PDE.inner_fderiv_gradient_eq,
    real_inner_comm (fderiv ℝ (∇ g) x u) w, TauCeti.PDE.inner_fderiv_gradient_eq]
  exact (hg.isSymmSndFDerivAt (by simp)).eq w u

/-- For $u = \nabla g$ with $g \in C^2$, $\nabla(\frac{1}{2}\|\nabla g\|^2)(x) =
\mathrm{D}(\nabla g)(x)(\nabla g(x)) = (u \cdot \nabla) u(x)$. -/
theorem gradient_half_norm_sq_gradient {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    ∇ (fun y ↦ (1 / 2 : ℝ) * ‖∇ g y‖ ^ 2) x = fderiv ℝ (∇ g) x (∇ g x) := by
  have h1 : ∇ (fun y ↦ (1 / 2 : ℝ) * ‖∇ g y‖ ^ 2) x = (fderiv ℝ (∇ g) x).adjoint (∇ g x) := by
    rw [TauCeti.PDE.adjoint_fderiv_apply_self (differentiableAt_gradient hg)]
    change ∇ ((1 / 2 : ℝ) • fun y ↦ ‖∇ g y‖ ^ 2) x = (1 / 2 : ℝ) • ∇ (fun y ↦ ‖∇ g y‖ ^ 2) x
    rw [TauCeti.gradient_const_smul (𝕜 := ℝ)]
    simp
  rw [h1]
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, inner_fderiv_gradient_comm hg]

end DivergenceFiniteDimensional

section EuclideanMatrixCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Divergence of an affine vector field $x \mapsto A x + b$ on `EuclideanSpace ℝ ι` equals
$\mathrm{Tr}(A)$. -/
theorem pointwiseDiv_affine_toEuclideanLin (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    pointwiseDiv (fun y ↦ A.toEuclideanLin y + b) x = A.trace := by
  let e := EuclideanSpace.basisFun ι ℝ
  have hclm : (fun y ↦ A.toEuclideanLin y + b) =
      fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + b := by
    ext y i
    simp [Matrix.toEuclideanCLM_apply]
  rw [hclm]
  have hfd : fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + b) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    simpa using ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.add_const b).fderiv
  rw [pointwiseDiv_eq_sum_orthonormalBasis e, hfd, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hei : e i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply ι ℝ i
  rw [hei, EuclideanSpace.inner_single_left, Matrix.toEuclideanCLM_apply_apply]
  simp [EuclideanSpace.single]

/-- Symmetric real matrices are self-adjoint on `EuclideanSpace ℝ ι`. -/
theorem inner_toEuclideanLin_symm {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (x w : EuclideanSpace ℝ ι) :
    ⟪x, Q.toEuclideanLin w⟫ = ⟪Q.toEuclideanLin x, w⟫ := by
  have hadj := Matrix.adjoint_toEuclideanCLM (𝕜 := ℝ) Q
  have h1 : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) Q w⟫ =
      ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) Q).adjoint x, w⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [hadj] at h1
  simpa [Matrix.toEuclideanCLM_apply, Matrix.conjTranspose_eq_transpose_of_trivial, hQ.eq] using h1

/-- Gradient of a symmetric quadratic form $\frac{1}{2}\langle x, Q x \rangle$ on
`EuclideanSpace ℝ ι` equals $Q x$. -/
theorem hasGradientAt_half_quadForm {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y, Q.toEuclideanLin y⟫)
      (Q.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have hid : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y) (ContinuousLinearMap.id ℝ _) x :=
    hasFDerivAt_id x
  have hL : HasFDerivAt L L x := L.hasFDerivAt
  have hinner := hid.inner ℝ hL
  have hhalf := hinner.const_mul (1 / 2 : ℝ)
  have heq : (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y, Q.toEuclideanLin y⟫) =
      (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y, L y⟫) := by
    ext y
    simp [L, Matrix.toEuclideanCLM_apply]
  rw [heq]
  convert hhalf using 1
  ext w
  simp only [toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, L,
    Matrix.toEuclideanCLM_apply, smul_eq_mul]
  have hsymm := inner_toEuclideanLin_symm hQ x w
  have hcomm2 : ⟪w, Q.toEuclideanLin x⟫ = ⟪Q.toEuclideanLin x, w⟫ := real_inner_comm _ _
  linarith

/-- Gradient of $\frac{1}{2}\langle x, Q x \rangle$ for symmetric $Q$. -/
theorem gradient_half_quadForm {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    ∇ (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y, Q.toEuclideanLin y⟫) x =
      Q.toEuclideanLin x :=
  (hasGradientAt_half_quadForm hQ x).gradient

/-- Laplacian of $\frac{1}{2}\langle x, S x \rangle$ for symmetric $S$ equals $\mathrm{Tr}(S)$. -/
theorem laplacian_half_quadForm {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    Δ (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y, S.toEuclideanLin y⟫) x = S.trace := by
  let f : EuclideanSpace ℝ ι → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪y, S.toEuclideanLin y⟫
  change Δ f x = S.trace
  rw [← pointwiseDiv_gradient f x]
  have hgrad : ∇ f = fun y ↦ S.toEuclideanLin y + 0 := by
    funext y
    change ∇ (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪z, S.toEuclideanLin z⟫) y =
      S.toEuclideanLin y + 0
    rw [gradient_half_quadForm hS, add_zero]
  rw [hgrad, pointwiseDiv_affine_toEuclideanLin]

end EuclideanMatrixCalculus

section Potentials

/-- Mean-field effective interaction potential
$V^{(\mathrm{eff})}(x) = \int V(x - y) \, \mathrm{d}\mu(y)$ associated with an interaction kernel
$V$ and a population measure $\mu$. -/
noncomputable def effectivePotential {E : Type*} [AddGroup E] [MeasurableSpace E]
    (V : E → ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y, V (x - y) ∂μ

theorem effectivePotential_def {E : Type*} [AddGroup E] [MeasurableSpace E]
    (V : E → ℝ) (μ : Measure E) (x : E) :
    effectivePotential V μ x = ∫ y, V (x - y) ∂μ := by
  rfl

/-- Density-form effective interaction potential
$V^{(\mathrm{eff})}(x) = \int V(x - y) \, p(y) \, \mathrm{d}y$ with respect to the canonical
ambient measure. -/
noncomputable def effectivePotentialDensity {E : Type*} [AddGroup E] [MeasureSpace E]
    (V : E → ℝ) (p : E → ℝ) (x : E) : ℝ :=
  ∫ y, V (x - y) * p y

theorem effectivePotentialDensity_def {E : Type*} [AddGroup E] [MeasureSpace E]
    (V : E → ℝ) (p : E → ℝ) (x : E) :
    effectivePotentialDensity V p x = ∫ y, V (x - y) * p y := by
  rfl

/-- Quadratic matrix interaction potential $V(z) = \frac{1}{2}\langle z, Q z \rangle$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def quadMatrixPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫

@[simp]
theorem quadMatrixPotential_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    quadMatrixPotential Q z = (1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫ := by
  rfl

/-- Isotropic quadratic interaction potential $V(z) = \frac{\beta}{2}\|z\|^2$. -/
noncomputable def isotropicQuadPotential {E : Type*} [SeminormedAddCommGroup E]
    (β : ℝ) (z : E) : ℝ :=
  (β / 2) * ‖z‖ ^ 2

@[simp]
theorem isotropicQuadPotential_apply {E : Type*} [SeminormedAddCommGroup E] (β : ℝ) (z : E) :
    isotropicQuadPotential β z = (β / 2) * ‖z‖ ^ 2 := by
  rfl

/-- Guided H-PID quadratic steering potential $V(x; \nu) = \frac{\beta}{2}\|x - \nu\|^2$. -/
noncomputable def guidedQuadPotential {E : Type*} [SeminormedAddCommGroup E]
    (β : ℝ) (ν x : E) : ℝ :=
  (β / 2) * ‖x - ν‖ ^ 2

@[simp]
theorem guidedQuadPotential_apply {E : Type*} [SeminormedAddCommGroup E] (β : ℝ) (ν x : E) :
    guidedQuadPotential β ν x = (β / 2) * ‖x - ν‖ ^ 2 := by
  rfl

/-- Gradient of the guided quadratic potential:
$\nabla_x \bigl(\frac{\beta}{2}\|x - \nu\|^2\bigr) = \beta (x - \nu)$. -/
theorem hasGradientAt_guidedQuadPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (β : ℝ) (ν x : E) :
    HasGradientAt (guidedQuadPotential β ν) (β • (x - ν)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : E ↦ y - ν) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const ν
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - ν‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (x - ν)).comp (ContinuousLinearMap.id ℝ E)) x := by
    convert hsub.norm_sq using 1
    ext w
    simp [two_smul]
  have hsc : HasFDerivAt (guidedQuadPotential β ν)
      ((β / 2) • ((2 : ℝ) • (innerSL ℝ (x - ν)).comp (ContinuousLinearMap.id ℝ E))) x :=
    hsq.const_mul (β / 2)
  convert hsc using 1
  ext w
  simp only [toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

@[simp]
theorem gradient_guidedQuadPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (β : ℝ) (ν x : E) :
    ∇ (guidedQuadPotential β ν) x = β • (x - ν) :=
  (hasGradientAt_guidedQuadPotential β ν x).gradient

end Potentials

section GoverningPDEs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise nonlinear mean-field Hamilton-Jacobi-Bellman (MF-HJB) equation:
$-\partial_t J_t = V_t^{(\mathrm{eff})} + \langle f_t, \nabla J_t \rangle +
\frac{1}{2}\Delta J_t - \frac{1}{2}\|\nabla J_t\|^2$. -/
def IsMFHJBSolutionAt (Veff : ℝ → E → ℝ) (f : ℝ → E → E) (J : ℝ → E → ℝ)
    (t : ℝ) (x : E) : Prop :=
  -deriv (fun s ↦ J s x) t =
    Veff t x + ⟪f t x, ∇ (J t) x⟫ + (1 / 2 : ℝ) * Δ (J t) x -
      (1 / 2 : ℝ) * ‖∇ (J t) x‖ ^ 2

@[simp]
theorem isMFHJBSolutionAt_iff (Veff : ℝ → E → ℝ) (f : ℝ → E → E) (J : ℝ → E → ℝ)
    (t : ℝ) (x : E) :
    IsMFHJBSolutionAt Veff f J t x ↔
      -deriv (fun s ↦ J s x) t =
        Veff t x + ⟪f t x, ∇ (J t) x⟫ + (1 / 2 : ℝ) * Δ (J t) x -
          (1 / 2 : ℝ) * ‖∇ (J t) x‖ ^ 2 := by
  rfl

/-- Pointwise Hopf-Cole linear HJB / backward Green-function PDE:
$-\partial_t \psi_t + V_t^{(\mathrm{eff})} \psi_t =
\langle f_t, \nabla \psi_t \rangle + \frac{1}{2}\Delta \psi_t$. -/
def IsLinearHJBSolutionAt (Veff : ℝ → E → ℝ) (f : ℝ → E → E) (ψ : ℝ → E → ℝ)
    (t : ℝ) (x : E) : Prop :=
  -deriv (fun s ↦ ψ s x) t + Veff t x * ψ t x =
    ⟪f t x, ∇ (ψ t) x⟫ + (1 / 2 : ℝ) * Δ (ψ t) x

@[simp]
theorem isLinearHJBSolutionAt_iff (Veff : ℝ → E → ℝ) (f : ℝ → E → E) (ψ : ℝ → E → ℝ)
    (t : ℝ) (x : E) :
    IsLinearHJBSolutionAt Veff f ψ t x ↔
      -deriv (fun s ↦ ψ s x) t + Veff t x * ψ t x =
        ⟪f t x, ∇ (ψ t) x⟫ + (1 / 2 : ℝ) * Δ (ψ t) x := by
  rfl

end GoverningPDEs

section ForwardGreenAndKFP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise forward Green-function PDE:
$\partial_t G_t^{(+)} + V_t^{(\mathrm{eff})} G_t^{(+)} =
-\nabla \cdot (G_t^{(+)} f_t) + \frac{1}{2}\Delta G_t^{(+)}$. -/
def IsForwardGreenSolutionAt (Veff : ℝ → E → ℝ) (f : ℝ → E → E) (Gplus : ℝ → E → ℝ)
    (t : ℝ) (x : E) : Prop :=
  deriv (fun s ↦ Gplus s x) t + Veff t x * Gplus t x =
    -pointwiseDiv (fun z ↦ Gplus t z • f t z) x + (1 / 2 : ℝ) * Δ (Gplus t) x

@[simp]
theorem isForwardGreenSolutionAt_iff (Veff : ℝ → E → ℝ) (f : ℝ → E → E) (Gplus : ℝ → E → ℝ)
    (t : ℝ) (x : E) :
    IsForwardGreenSolutionAt Veff f Gplus t x ↔
      deriv (fun s ↦ Gplus s x) t + Veff t x * Gplus t x =
        -pointwiseDiv (fun z ↦ Gplus t z • f t z) x + (1 / 2 : ℝ) * Δ (Gplus t) x := by
  rfl

/-- Pointwise Kolmogorov-Fokker-Planck (KFP) PDE:
$\partial_t p_t + \nabla \cdot (p_t (f_t + u_t)) = \frac{1}{2}\Delta p_t$. -/
def IsKFPSolutionAt (f u : ℝ → E → E) (p : ℝ → E → ℝ) (t : ℝ) (x : E) : Prop :=
  deriv (fun s ↦ p s x) t + pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x =
    (1 / 2 : ℝ) * Δ (p t) x

@[simp]
theorem isKFPSolutionAt_iff (f u : ℝ → E → E) (p : ℝ → E → ℝ) (t : ℝ) (x : E) :
    IsKFPSolutionAt f u p t x ↔
      deriv (fun s ↦ p s x) t + pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x =
        (1 / 2 : ℝ) * Δ (p t) x := by
  rfl

end ForwardGreenAndKFP

section ScoreAndFunctionals

/-- Optimal score field $u^*(x) = \nabla_x \log \psi(x)$ associated with a Hopf-Cole potential
$\psi$. -/
noncomputable def scoreFromPsi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E → ℝ) (x : E) : E :=
  ∇ (fun z ↦ Real.log (ψ z)) x

theorem scoreFromPsi_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E → ℝ) (x : E) :
    scoreFromPsi ψ x = ∇ (fun z ↦ Real.log (ψ z)) x := by
  rfl

/-- Evaluation of $\nabla \log \psi(x) = \psi(x)^{-1} \nabla \psi(x)$ when $\psi(x) \neq 0$. -/
theorem scoreFromPsi_eq_inv_smul_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {x : E}
    (hψ : DifferentiableAt ℝ ψ x) (hne : ψ x ≠ 0) :
    scoreFromPsi ψ x = (ψ x)⁻¹ • ∇ ψ x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlog : HasFDerivAt (fun z ↦ Real.log (ψ z)) ((ψ x)⁻¹ • fderiv ℝ ψ x) x :=
    hψ.hasFDerivAt.log hne
  convert hlog using 1
  rw [map_smul, toDual_gradient]

/-- Terminal-cost Hopf-Cole potential
$\psi_t(x) = \int e^{-\varphi(y)} G_t^{(-)}(x; y) \, \mathrm{d}y$. -/
noncomputable def terminalPsi {E : Type*} [MeasureSpace E]
    (φ : E → ℝ) (Gminus : E → E → ℝ) (x : E) : ℝ :=
  ∫ y, Real.exp (-φ y) * Gminus x y

theorem terminalPsi_def {E : Type*} [MeasureSpace E]
    (φ : E → ℝ) (Gminus : E → E → ℝ) (x : E) :
    terminalPsi φ Gminus x = ∫ y, Real.exp (-φ y) * Gminus x y := by
  rfl

/-- Green-function representation of the optimal marginal density
$p_t^*(x) = G_t^{(+)}(x; 0) \, \psi_t(x) / \psi_0(0)$. -/
noncomputable def greenMarginalDensity {E : Type*} (Gplus ψ : E → ℝ) (ψ₀ : ℝ) (x : E) : ℝ :=
  Gplus x * (ψ x / ψ₀)

@[simp]
theorem greenMarginalDensity_apply {E : Type*} (Gplus ψ : E → ℝ) (ψ₀ : ℝ) (x : E) :
    greenMarginalDensity Gplus ψ ψ₀ x = Gplus x * (ψ x / ψ₀) := by
  rfl

/-- Stochastic Optimal Transport (SOT) backward potential
$\psi_t(x) = \int p^{(\mathrm{tar})}(y) \frac{G_t^{(-)}(x; y)}{G_1^{(+)}(y; 0)} \, \mathrm{d}y$. -/
noncomputable def sotPsi {E : Type*} [MeasureSpace E]
    (ptar : E → ℝ) (Gminus : E → E → ℝ) (Gplus1 : E → ℝ) (x : E) : ℝ :=
  ∫ y, ptar y * (Gminus x y / Gplus1 y)

theorem sotPsi_def {E : Type*} [MeasureSpace E]
    (ptar : E → ℝ) (Gminus : E → E → ℝ) (Gplus1 : E → ℝ) (x : E) :
    sotPsi ptar Gminus Gplus1 x = ∫ y, ptar y * (Gminus x y / Gplus1 y) := by
  rfl

/-- Stochastic Optimal Transport (SOT) optimal score
$u_t^*(x) = \nabla_x \log \int p^{(\mathrm{tar})}(y)
\frac{G_t^{(-)}(x; y)}{G_1^{(+)}(y; 0)} \, \mathrm{d}y$. -/
noncomputable def sotScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasureSpace E]
    (ptar : E → ℝ) (Gminus : E → E → ℝ) (Gplus1 : E → ℝ) (x : E) : E :=
  scoreFromPsi (sotPsi ptar Gminus Gplus1) x

theorem sotScore_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasureSpace E]
    (ptar : E → ℝ) (Gminus : E → E → ℝ) (Gplus1 : E → ℝ) (x : E) :
    sotScore ptar Gminus Gplus1 x = scoreFromPsi (sotPsi ptar Gminus Gplus1) x := by
  rfl

/-- Linear mean interpolant $\nu_t = (1 - t) \bar m^{(\mathrm{in})} + t \bar m^{(\mathrm{tar})}$
between initial and target global means. -/
def linearInterpolant {V : Type*} [AddCommGroup V] [Module ℝ V] (mIn mTar : V) (t : ℝ) : V :=
  (1 - t) • mIn + t • mTar

theorem linearInterpolant_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (mIn mTar : V) (t : ℝ) :
    linearInterpolant mIn mTar t = (1 - t) • mIn + t • mTar := by
  rfl

@[simp]
theorem linearInterpolant_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (mIn mTar : V) :
    linearInterpolant mIn mTar 0 = mIn := by
  simp [linearInterpolant]

@[simp]
theorem linearInterpolant_one {V : Type*} [AddCommGroup V] [Module ℝ V] (mIn mTar : V) :
    linearInterpolant mIn mTar 1 = mTar := by
  simp [linearInterpolant]

@[simp]
theorem linearInterpolant_zero_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (mTar : V) (t : ℝ) :
    linearInterpolant 0 mTar t = t • mTar := by
  simp [linearInterpolant]

end ScoreAndFunctionals

section GridAndGuidance

/-- Time partition $0 = t_0 < t_1 < \cdots < t_M = 1$ for a piecewise-constant (PWC) protocol
(`SI:quad:pwc`). -/
structure PWCGrid (M : ℕ) where
  /-- Strictly increasing knot times $0 = t_0 < t_1 < \cdots < t_M = 1$. -/
  knots : Fin (M + 1) → ℝ
  /-- Left boundary condition $t_0 = 0$. -/
  knot_zero : knots 0 = 0
  /-- Right boundary condition $t_M = 1$. -/
  knot_last : knots (Fin.last M) = 1
  /-- Strict monotonicity of the partition knots. -/
  strictMono : StrictMono knots

/-- Any valid `PWCGrid M` has at least one subinterval ($M \ge 1$). -/
theorem PWCGrid.pos {M : ℕ} (g : PWCGrid M) : 0 < M := by
  by_contra h
  have hM : M = 0 := Nat.eq_zero_of_not_pos h
  subst hM
  have h01 : (0 : ℝ) = 1 := by
    calc (0 : ℝ) = g.knots 0 := g.knot_zero.symm
      _ = g.knots (Fin.last 0) := rfl
      _ = 1 := g.knot_last
  norm_num at h01

/-- Every knot of `PWCGrid M` lies in $[0, 1]$. -/
theorem PWCGrid.knots_mem_Icc {M : ℕ} (g : PWCGrid M) (i : Fin (M + 1)) :
    g.knots i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← g.knot_zero]; exact g.strictMono.monotone (Fin.zero_le i)
  · rw [← g.knot_last]; exact g.strictMono.monotone (Fin.le_last i)

/-- Consecutive grid knots satisfy $t_i < t_{i+1}$. -/
theorem PWCGrid.knot_lt_succ {M : ℕ} (g : PWCGrid M) (i : Fin M) :
    g.knots i.castSucc < g.knots i.succ :=
  g.strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i)

/-- Unfolding of `knots` on a constructed `PWCGrid`. -/
theorem PWCGrid.knots_mk {M : ℕ} (knots : Fin (M + 1) → ℝ) (knot_zero : knots 0 = 0)
    (knot_last : knots (Fin.last M) = 1) (strictMono : StrictMono knots) :
    (PWCGrid.mk knots knot_zero knot_last strictMono).knots = knots :=
  rfl

/-- Piecewise-constant guidance $\nu_i = (1 - t_i)\bar m^{(\mathrm{in})} +
t_i\bar m^{(\mathrm{tar})}$ evaluated at grid knot $t_i$ (`SI:eq:nu-pwc-explicit`). -/
def pwcGuidance {V : Type*} [AddCommGroup V] [Module ℝ V] {M : ℕ}
    (g : PWCGrid M) (mIn mTar : V) (i : Fin (M + 1)) : V :=
  linearInterpolant mIn mTar (g.knots i)

/-- Unapplied definitional equality for `pwcGuidance`. -/
theorem pwcGuidance_def {V : Type*} [AddCommGroup V] [Module ℝ V] {M : ℕ}
    (g : PWCGrid M) (mIn mTar : V) :
    pwcGuidance g mIn mTar = fun i ↦ linearInterpolant mIn mTar (g.knots i) := by
  rfl

/-- Pointwise evaluation formula for `pwcGuidance`. -/
theorem pwcGuidance_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {M : ℕ}
    (g : PWCGrid M) (mIn mTar : V) (i : Fin (M + 1)) :
    pwcGuidance g mIn mTar i = linearInterpolant mIn mTar (g.knots i) := by rfl

/-- At the initial knot $i = 0$, `pwcGuidance` equals `mIn`. -/
@[simp]
theorem pwcGuidance_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {M : ℕ}
    (g : PWCGrid M) (mIn mTar : V) :
    pwcGuidance g mIn mTar 0 = mIn := by
  simp [pwcGuidance_apply, g.knot_zero]

/-- At the terminal knot $i = M$, `pwcGuidance` equals `mTar`. -/
@[simp]
theorem pwcGuidance_last {V : Type*} [AddCommGroup V] [Module ℝ V] {M : ℕ}
    (g : PWCGrid M) (mIn mTar : V) :
    pwcGuidance g mIn mTar (Fin.last M) = mTar := by
  simp [pwcGuidance_apply, g.knot_last]

end GridAndGuidance

end Papers.arxiv_2605_00007
