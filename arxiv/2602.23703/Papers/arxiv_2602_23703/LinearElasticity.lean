module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, Wei Wang, "A Boundary
   Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703,
   https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, and Wei Wang,
"A Boundary Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703 (v1),
https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 Zhengyu Wu, Jun Liu,
and Wei Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2602_23703/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Plane-Strain Linear Elasticity Kinematics and Constitutive Matrix

Two-dimensional plane-strain linear elasticity kinematics and constitutive matrix foundations from
Section 2 (`Linear Elasticity-based Mesh Deformation`) and Section 6 (`Experiment`) of Zhengyu Wu,
Jun Liu, and Wei Wang, *"A Boundary Integral-based Neural Operator for Mesh Deformation"*
(`arXiv:2602.23703v1`), on `EuclideanSpace ℝ (Fin 2)`:

* **Planar real coordinate calculus**: `planarRealBasis`, `planarRealPartial`, Schwarz symmetry
  `contDiffAt_planarRealPartial_comm`, `planarRealGrad`, `planarRealVecDiv`, `planarRealLaplacian`,
  and `planarVecRealLaplacian`.
* **Voigt kinematics and stress divergence**: `planeStrainVoigtOp` ($L$), `planeStressVoigtDivOp`
  ($L^T$), `realStrainTensor`, symmetry `isSymm_realStrainTensor`, and Voigt component bridges.
* **Plane-strain constitutive matrix and Lamé moduli**: `shearModulus` ($G$), `firstLameModulus`
  ($\lambda$), and `planeStrainConstitutiveMatrix` ($c(E, \nu)$), with Lamé entry identities,
  symmetry, determinant, sum-of-squares energy, sharp iff positive definiteness, uniform bounds on
  $\nu \in [3/10, 9/20]$ and $(E, \nu) = (2000, 3/10)$, and volumetric-locking divergence
  $\lambda / G = 2\nu / (1 - 2\nu) \to +\infty$ as $\nu \to (1/2)^-$.

## Main declarations

* `Papers.arxiv_2602_23703.planarRealBasis`, `Papers.arxiv_2602_23703.planarRealPartial`,
  `Papers.arxiv_2602_23703.contDiffAt_planarRealPartial_comm`,
  `Papers.arxiv_2602_23703.planarRealGrad`, `Papers.arxiv_2602_23703.planarRealVecDiv`,
  `Papers.arxiv_2602_23703.planarRealLaplacian`,
  `Papers.arxiv_2602_23703.planarVecRealLaplacian`.
* `Papers.arxiv_2602_23703.planeStrainVoigtOp`,
  `Papers.arxiv_2602_23703.planeStressVoigtDivOp`, `Papers.arxiv_2602_23703.realStrainTensor`,
  `Papers.arxiv_2602_23703.isSymm_realStrainTensor`.
* `Papers.arxiv_2602_23703.shearModulus`, `Papers.arxiv_2602_23703.firstLameModulus`,
  `Papers.arxiv_2602_23703.planeStrainConstitutiveMatrix`,
  `Papers.arxiv_2602_23703.det_planeStrainConstitutiveMatrix`,
  `Papers.arxiv_2602_23703.dotProduct_mulVec_planeStrainConstitutiveMatrix`,
  `Papers.arxiv_2602_23703.posDef_planeStrainConstitutiveMatrix_iff`,
  `Papers.arxiv_2602_23703.posDef_planeStrainConstitutiveMatrix_iff_of_nonneg`,
  `Papers.arxiv_2602_23703.posDef_planeStrainConstitutiveMatrix_of_mem_recommended`,
  `Papers.arxiv_2602_23703.posDef_planeStrainConstitutiveMatrix_paperParams`,
  `Papers.arxiv_2602_23703.tendsto_firstLameModulus_div_shearModulus_atTop`.

## Source correspondence

* Section 2 (Eqs. (2)–(3), line 131) and Section 6 (line 239) of `arXiv:2602.23703v1`:
  - Strain-displacement operator $L$ (Eq. (2)): `planeStrainVoigtOp`,
    `planeStressVoigtDivOp`.
  - Constitutive matrix $c(E, \nu)$ (Eq. (3)), Poisson-ratio range $[0.3, 0.45]$ (line 131), and
    training parameters $(E, \nu) = (2000, 0.3)$ (line 239): `planeStrainConstitutiveMatrix`,
    `posDef_planeStrainConstitutiveMatrix_iff`,
    `posDef_planeStrainConstitutiveMatrix_of_mem_recommended`,
    `posDef_planeStrainConstitutiveMatrix_paperParams`,
    `tendsto_firstLameModulus_div_shearModulus_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_23703

open Bornology Filter Matrix Metric Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Planar Real Coordinate Calculus on `EuclideanSpace ℝ (Fin 2)` -/

/-- Standard orthonormal coordinate basis vector $e_i$ of `EuclideanSpace ℝ (Fin 2)`. -/
def planarRealBasis (i : Fin 2) : ℝ² := EuclideanSpace.single i 1
/-- Unfolds `planarRealBasis`. -/
theorem planarRealBasis_def (i : Fin 2) : planarRealBasis i = EuclideanSpace.single i 1 := by rfl
@[simp, grind =] theorem planarRealBasis_apply (i j : Fin 2) :
    planarRealBasis i j = if j = i then 1 else 0 := by simp [planarRealBasis, PiLp.single_apply]
@[simp, grind =] theorem norm_planarRealBasis (i : Fin 2) : ‖planarRealBasis i‖ = 1 := by
  simp [planarRealBasis]
@[simp, grind =] theorem inner_planarRealBasis_right (x : ℝ²) (i : Fin 2) :
    ⟪x, planarRealBasis i⟫ = x i := by
  rw [planarRealBasis_def, PiLp.inner_apply]; fin_cases i <;> simp [PiLp.single_apply]
@[simp, grind =] theorem inner_planarRealBasis_left (i : Fin 2) (x : ℝ²) :
    ⟪planarRealBasis i, x⟫ = x i := by rw [real_inner_comm, inner_planarRealBasis_right]
/-- Coordinate decomposition of `x : EuclideanSpace ℝ (Fin 2)` along `planarRealBasis`. -/
theorem eq_planarRealBasis_sum (x : ℝ²) :
    x = x 0 • planarRealBasis 0 + x 1 • planarRealBasis 1 := by ext j; fin_cases j <;> simp

/-- Directional coordinate partial derivative $\partial_j f(x) = Df(x)(e_j)$ of `f : ℝ² → ℝ`. -/
def planarRealPartial (j : Fin 2) (f : ℝ² → ℝ) (x : ℝ²) : ℝ := fderiv ℝ f x (planarRealBasis j)
/-- Unfolds `planarRealPartial`. -/
theorem planarRealPartial_def (j : Fin 2) (f : ℝ² → ℝ) (x : ℝ²) :
    planarRealPartial j f x = fderiv ℝ f x (planarRealBasis j) := by rfl
/-- Evaluation of `planarRealPartial` from a `HasFDerivAt` witness. -/
theorem hasFDerivAt_planarRealPartial {f : ℝ² → ℝ} {f' : ℝ² →L[ℝ] ℝ} {x : ℝ²}
    (hf : HasFDerivAt f f' x) (j : Fin 2) : planarRealPartial j f x = f' (planarRealBasis j) := by
  rw [planarRealPartial_def, hf.fderiv]
@[simp] theorem planarRealPartial_const (j : Fin 2) (c : ℝ) (x : ℝ²) :
    planarRealPartial j (fun _ ↦ c) x = 0 := by simp [planarRealPartial]
@[simp, grind =] theorem planarRealPartial_zero (j : Fin 2) (x : ℝ²) :
    planarRealPartial j (0 : ℝ² → ℝ) x = 0 := by simp [planarRealPartial]
@[simp] theorem planarRealPartial_coord (j i : Fin 2) (x : ℝ²) :
    planarRealPartial j (fun y : ℝ² ↦ y i) x = if i = j then 1 else 0 := by
  simpa [planarRealBasis_apply] using
    hasFDerivAt_planarRealPartial ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt (x := x)) j
/-- Functions agreeing on a neighborhood of `x` have identical `planarRealPartial` at `x`. -/
theorem planarRealPartial_congr_nhds (j : Fin 2) {f₁ f₂ : ℝ² → ℝ} {x : ℝ²} (h : f₁ =ᶠ[𝓝 x] f₂) :
    planarRealPartial j f₁ x = planarRealPartial j f₂ x := by
  rw [planarRealPartial_def, planarRealPartial_def, h.fderiv_eq]
@[simp] theorem planarRealPartial_neg (j : Fin 2) (f : ℝ² → ℝ) (x : ℝ²) :
    planarRealPartial j (fun y ↦ -f y) x = -planarRealPartial j f x := by
  rw [planarRealPartial_def, planarRealPartial_def, show (fun y ↦ -f y) = -f from rfl, fderiv_neg]
  rfl
@[simp, grind =] theorem planarRealPartial_smul (j : Fin 2) (c : ℝ) (f : ℝ² → ℝ) (x : ℝ²) :
    planarRealPartial j (c • f) x = c * planarRealPartial j f x := by
  rw [planarRealPartial_def, planarRealPartial_def]
  have h := congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) x
  simpa using congr_arg (fun L : ℝ² →L[ℝ] ℝ ↦ L (planarRealBasis j)) h
@[simp] theorem planarRealPartial_const_mul (j : Fin 2) (c : ℝ) (f : ℝ² → ℝ) (x : ℝ²) :
    planarRealPartial j (fun y ↦ c * f y) x = c * planarRealPartial j f x :=
  planarRealPartial_smul j c f x
/-- Additivity of `planarRealPartial` for scalar functions differentiable at `x`. -/
theorem planarRealPartial_add (j : Fin 2) {f g : ℝ² → ℝ} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarRealPartial j (fun y ↦ f y + g y) x =
      planarRealPartial j f x + planarRealPartial j g x := by
  rw [planarRealPartial_def, planarRealPartial_def, planarRealPartial_def, fderiv_fun_add hf hg]
  rfl
/-- Subtractivity of `planarRealPartial` for scalar functions differentiable at `x`. -/
theorem planarRealPartial_sub (j : Fin 2) {f g : ℝ² → ℝ} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarRealPartial j (fun y ↦ f y - g y) x =
      planarRealPartial j f x - planarRealPartial j g x := by
  rw [planarRealPartial_def, planarRealPartial_def, planarRealPartial_def, fderiv_fun_sub hf hg]
  rfl
/-- Leibniz product rule for `planarRealPartial` at a point of differentiability. -/
theorem planarRealPartial_mul (j : Fin 2) {f g : ℝ² → ℝ} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarRealPartial j (fun y ↦ f y * g y) x =
      planarRealPartial j f x * g x + f x * planarRealPartial j g x := by
  rw [planarRealPartial_def, planarRealPartial_def, planarRealPartial_def, fderiv_fun_mul hf hg]
  change f x * fderiv ℝ g x (planarRealBasis j) + g x * fderiv ℝ f x (planarRealBasis j) = _; ring

/-- First coordinate partial derivatives of a $C^2$ scalar function are differentiable at `x`. -/
theorem contDiffAt_differentiableAt_planarRealPartial {f : ℝ² → ℝ} {x : ℝ²}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin 2) : DifferentiableAt ℝ (planarRealPartial j f) x :=
  (ContinuousLinearMap.apply ℝ ℝ (planarRealBasis j)).differentiableAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-- Pointwise Schwarz symmetry of mixed planar real partial derivatives at a $C^2$ point `x`. -/
theorem contDiffAt_planarRealPartial_comm {f : ℝ² → ℝ} {x : ℝ²}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    planarRealPartial i (planarRealPartial j f) x =
      planarRealPartial j (planarRealPartial i f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval (k : Fin 2) : fderiv ℝ (planarRealPartial k f) x =
      (ContinuousLinearMap.apply ℝ ℝ (planarRealBasis k)).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (planarRealBasis k)).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  rw [planarRealPartial_def, planarRealPartial_def, heval j, heval i]
  simpa using hsymm.eq (planarRealBasis i) (planarRealBasis j)

/-- Coordinate projection of a $C^n$ planar vector field is $C^n$. -/
theorem contDiffAt_planarCoord {n : ℕ∞ω} {u : ℝ² → ℝ²} {x : ℝ²} (hu : ContDiffAt ℝ n u x)
    (i : Fin 2) : ContDiffAt ℝ n (fun y ↦ u y i) x :=
  ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.of_le le_top).contDiffAt.comp x hu

/-- Coordinate projection of a differentiable planar vector field is differentiable. -/
theorem differentiableAt_planarCoord {u : ℝ² → ℝ²} {x : ℝ²} (hu : DifferentiableAt ℝ u x)
    (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).differentiableAt.comp x hu

/-- Planar gradient $\nabla f(x) = (\partial_0 f(x), \partial_1 f(x))$ in `ℝ²`. -/
def planarRealGrad (f : ℝ² → ℝ) (x : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![planarRealPartial 0 f x, planarRealPartial 1 f x]
/-- Unfolds `planarRealGrad`. -/
theorem planarRealGrad_def (f : ℝ² → ℝ) (x : ℝ²) :
    planarRealGrad f x = WithLp.toLp 2 ![planarRealPartial 0 f x, planarRealPartial 1 f x] := by rfl
@[simp, grind =] theorem planarRealGrad_apply (f : ℝ² → ℝ) (x : ℝ²) (i : Fin 2) :
    planarRealGrad f x i = planarRealPartial i f x := by fin_cases i <;> rfl

/-- Planar vector divergence $\nabla \cdot u(x) = \partial_0 u_0(x) + \partial_1 u_1(x)$. -/
def planarRealVecDiv (u : ℝ² → ℝ²) (x : ℝ²) : ℝ :=
  planarRealPartial 0 (fun y ↦ u y 0) x + planarRealPartial 1 (fun y ↦ u y 1) x
/-- Unfolds `planarRealVecDiv`. -/
theorem planarRealVecDiv_def (u : ℝ² → ℝ²) (x : ℝ²) :
    planarRealVecDiv u x =
      planarRealPartial 0 (fun y ↦ u y 0) x + planarRealPartial 1 (fun y ↦ u y 1) x := by rfl
@[simp, grind =] theorem planarRealVecDiv_zero (x : ℝ²) : planarRealVecDiv 0 x = 0 := by
  simp [planarRealVecDiv]
@[simp] theorem planarRealVecDiv_const (c x : ℝ²) : planarRealVecDiv (fun _ ↦ c) x = 0 := by
  simp [planarRealVecDiv]
@[simp, grind =] theorem planarRealVecDiv_smul (c : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    planarRealVecDiv (c • u) x = c * planarRealVecDiv u x := by
  simp only [planarRealVecDiv_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    planarRealPartial_const_mul]; ring
@[simp] theorem planarRealVecDiv_neg (u : ℝ² → ℝ²) (x : ℝ²) :
    planarRealVecDiv (-u) x = -planarRealVecDiv u x := by
  simpa using planarRealVecDiv_smul (-1) u x
/-- Additivity of `planarRealVecDiv` at a point of differentiability. -/
theorem planarRealVecDiv_add {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    planarRealVecDiv (u + v) x = planarRealVecDiv u x + planarRealVecDiv v x := by
  simp only [planarRealVecDiv_def, Pi.add_apply, PiLp.add_apply]
  rw [planarRealPartial_add 0 (differentiableAt_planarCoord hu 0)
      (differentiableAt_planarCoord hv 0),
    planarRealPartial_add 1 (differentiableAt_planarCoord hu 1)
      (differentiableAt_planarCoord hv 1)]
  ring
/-- Subtractivity of `planarRealVecDiv` at a point of differentiability. -/
theorem planarRealVecDiv_sub {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    planarRealVecDiv (u - v) x = planarRealVecDiv u x - planarRealVecDiv v x := by
  rw [sub_eq_add_neg, planarRealVecDiv_add hu hv.neg, planarRealVecDiv_neg, sub_eq_add_neg]

/-- Planar scalar Laplacian $\Delta f(x) = \partial_0^2 f(x) + \partial_1^2 f(x)$. -/
def planarRealLaplacian (f : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  planarRealPartial 0 (planarRealPartial 0 f) x + planarRealPartial 1 (planarRealPartial 1 f) x
/-- Unfolds `planarRealLaplacian`. -/
theorem planarRealLaplacian_def (f : ℝ² → ℝ) (x : ℝ²) :
    planarRealLaplacian f x =
      planarRealPartial 0 (planarRealPartial 0 f) x +
        planarRealPartial 1 (planarRealPartial 1 f) x := by rfl
@[simp, grind =] theorem planarRealLaplacian_zero (x : ℝ²) : planarRealLaplacian 0 x = 0 := by
  have h0 (j : Fin 2) : planarRealPartial j (0 : ℝ² → ℝ) = 0 := by ext; simp
  simp [planarRealLaplacian_def, h0]
@[simp] theorem planarRealLaplacian_const (c : ℝ) (x : ℝ²) :
    planarRealLaplacian (fun _ ↦ c) x = 0 := by
  have hc (j : Fin 2) : planarRealPartial j (fun _ : ℝ² ↦ c) = 0 := by ext; simp
  simp [planarRealLaplacian_def, hc]
@[simp, grind =] theorem planarRealVecDiv_planarRealGrad (f : ℝ² → ℝ) (x : ℝ²) :
    planarRealVecDiv (planarRealGrad f) x = planarRealLaplacian f x := by rfl

/-- Componentwise planar vector Laplacian $\Delta u(x) = (\Delta u_0(x), \Delta u_1(x))$. -/
def planarVecRealLaplacian (u : ℝ² → ℝ²) (x : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![planarRealLaplacian (fun y ↦ u y 0) x, planarRealLaplacian (fun y ↦ u y 1) x]
/-- Unfolds `planarVecRealLaplacian`. -/
theorem planarVecRealLaplacian_def (u : ℝ² → ℝ²) (x : ℝ²) :
    planarVecRealLaplacian u x =
      WithLp.toLp 2
        ![planarRealLaplacian (fun y ↦ u y 0) x, planarRealLaplacian (fun y ↦ u y 1) x] := by rfl
@[simp, grind =] theorem planarVecRealLaplacian_apply (u : ℝ² → ℝ²) (x : ℝ²) (i : Fin 2) :
    planarVecRealLaplacian u x i = planarRealLaplacian (fun y ↦ u y i) x := by fin_cases i <;> rfl

/-! ### Section 2: Plane-Strain Voigt Operator $L$, Transpose $L^T$, and Strain Tensor -/

/-- Engineering Voigt plane-strain differential operator $L u(x) \in \mathbb{R}^3$. -/
def planeStrainVoigtOp (u : ℝ² → ℝ²) (x : ℝ²) : Fin 3 → ℝ :=
  ![planarRealPartial 0 (fun y ↦ u y 0) x, planarRealPartial 1 (fun y ↦ u y 1) x,
    planarRealPartial 1 (fun y ↦ u y 0) x + planarRealPartial 0 (fun y ↦ u y 1) x]
/-- Unfolds `planeStrainVoigtOp`. -/
theorem planeStrainVoigtOp_def (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainVoigtOp u x =
      ![planarRealPartial 0 (fun y ↦ u y 0) x, planarRealPartial 1 (fun y ↦ u y 1) x,
        planarRealPartial 1 (fun y ↦ u y 0) x + planarRealPartial 0 (fun y ↦ u y 1) x] := by rfl
@[simp, grind =] theorem planeStrainVoigtOp_zero_apply (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainVoigtOp u x 0 = planarRealPartial 0 (fun y ↦ u y 0) x := by rfl
@[simp, grind =] theorem planeStrainVoigtOp_one_apply (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainVoigtOp u x 1 = planarRealPartial 1 (fun y ↦ u y 1) x := by rfl
@[simp, grind =] theorem planeStrainVoigtOp_two_apply (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainVoigtOp u x 2 =
      planarRealPartial 1 (fun y ↦ u y 0) x + planarRealPartial 0 (fun y ↦ u y 1) x := by rfl
@[simp, grind =] theorem planeStrainVoigtOp_zero (x : ℝ²) : planeStrainVoigtOp 0 x = 0 := by
  ext i; fin_cases i <;> simp
@[simp] theorem planeStrainVoigtOp_const (c x : ℝ²) : planeStrainVoigtOp (fun _ ↦ c) x = 0 := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem planeStrainVoigtOp_smul (c : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainVoigtOp (c • u) x = c • planeStrainVoigtOp u x := by
  ext i; fin_cases i <;> simp [mul_add]
@[simp] theorem planeStrainVoigtOp_neg (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainVoigtOp (-u) x = -planeStrainVoigtOp u x := by
  simpa using planeStrainVoigtOp_smul (-1) u x
/-- Additivity of `planeStrainVoigtOp` at a point of differentiability. -/
theorem planeStrainVoigtOp_add {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    planeStrainVoigtOp (u + v) x = planeStrainVoigtOp u x + planeStrainVoigtOp v x := by
  ext i; fin_cases i
  · simp [planarRealPartial_add 0 (differentiableAt_planarCoord hu 0)
      (differentiableAt_planarCoord hv 0)]
  · simp [planarRealPartial_add 1 (differentiableAt_planarCoord hu 1)
      (differentiableAt_planarCoord hv 1)]
  · change planeStrainVoigtOp (u + v) x 2 = planeStrainVoigtOp u x 2 + planeStrainVoigtOp v x 2
    rw [planeStrainVoigtOp_two_apply, planeStrainVoigtOp_two_apply, planeStrainVoigtOp_two_apply]
    simp only [Pi.add_apply, PiLp.add_apply]
    rw [planarRealPartial_add 1 (differentiableAt_planarCoord hu 0)
      (differentiableAt_planarCoord hv 0),
      planarRealPartial_add 0 (differentiableAt_planarCoord hu 1)
      (differentiableAt_planarCoord hv 1)]; ring
/-- Subtractivity of `planeStrainVoigtOp` at a point of differentiability. -/
theorem planeStrainVoigtOp_sub {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    planeStrainVoigtOp (u - v) x = planeStrainVoigtOp u x - planeStrainVoigtOp v x := by
  rw [sub_eq_add_neg, planeStrainVoigtOp_add hu hv.neg, planeStrainVoigtOp_neg, sub_eq_add_neg]

/-- Matrix-transpose Voigt stress-divergence operator $L^T s(x)$. -/
def planeStressVoigtDivOp (s : ℝ² → Fin 3 → ℝ) (x : ℝ²) : ℝ² :=
  WithLp.toLp 2
    ![planarRealPartial 0 (fun y ↦ s y 0) x + planarRealPartial 1 (fun y ↦ s y 2) x,
      planarRealPartial 1 (fun y ↦ s y 1) x + planarRealPartial 0 (fun y ↦ s y 2) x]
/-- Unfolds `planeStressVoigtDivOp`. -/
theorem planeStressVoigtDivOp_def (s : ℝ² → Fin 3 → ℝ) (x : ℝ²) :
    planeStressVoigtDivOp s x =
      WithLp.toLp 2
        ![planarRealPartial 0 (fun y ↦ s y 0) x + planarRealPartial 1 (fun y ↦ s y 2) x,
          planarRealPartial 1 (fun y ↦ s y 1) x + planarRealPartial 0 (fun y ↦ s y 2) x] := by rfl
@[simp, grind =] theorem planeStressVoigtDivOp_zero_apply (s : ℝ² → Fin 3 → ℝ) (x : ℝ²) :
    planeStressVoigtDivOp s x 0 =
      planarRealPartial 0 (fun y ↦ s y 0) x + planarRealPartial 1 (fun y ↦ s y 2) x := by rfl
@[simp, grind =] theorem planeStressVoigtDivOp_one_apply (s : ℝ² → Fin 3 → ℝ) (x : ℝ²) :
    planeStressVoigtDivOp s x 1 =
      planarRealPartial 1 (fun y ↦ s y 1) x + planarRealPartial 0 (fun y ↦ s y 2) x := by rfl
@[simp, grind =] theorem planeStressVoigtDivOp_zero (x : ℝ²) : planeStressVoigtDivOp 0 x = 0 := by
  ext i; fin_cases i <;> simp
@[simp] theorem planeStressVoigtDivOp_const (c : Fin 3 → ℝ) (x : ℝ²) :
    planeStressVoigtDivOp (fun _ ↦ c) x = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem planeStressVoigtDivOp_smul (c : ℝ) (s : ℝ² → Fin 3 → ℝ) (x : ℝ²) :
    planeStressVoigtDivOp (c • s) x = c • planeStressVoigtDivOp s x := by
  ext i; fin_cases i <;> simp [mul_add]

/-- Planar $2 \times 2$ infinitesimal Cauchy strain tensor
$\varepsilon_{ij}(u)(x) = \frac{1}{2}(\partial_j u_i(x) + \partial_i u_j(x))$. -/
def realStrainTensor (u : ℝ² → ℝ²) (x : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    2⁻¹ * (planarRealPartial j (fun y ↦ u y i) x + planarRealPartial i (fun y ↦ u y j) x)
/-- Unfolds `realStrainTensor`. -/
theorem realStrainTensor_def (u : ℝ² → ℝ²) (x : ℝ²) :
    realStrainTensor u x = Matrix.of fun i j ↦
      2⁻¹ * (planarRealPartial j (fun y ↦ u y i) x + planarRealPartial i (fun y ↦ u y j) x) := by
  rfl
@[simp, grind =] theorem realStrainTensor_apply (u : ℝ² → ℝ²) (x : ℝ²) (i j : Fin 2) :
    realStrainTensor u x i j =
      2⁻¹ * (planarRealPartial j (fun y ↦ u y i) x + planarRealPartial i (fun y ↦ u y j) x) := by
  rfl
/-- Symmetry of `realStrainTensor u x`. -/
theorem isSymm_realStrainTensor (u : ℝ² → ℝ²) (x : ℝ²) : (realStrainTensor u x).IsSymm := by
  ext i j; simp [add_comm]
/-- Normal $(0, 0)$ strain component agrees with $(Lu)_0$. -/
theorem realStrainTensor_zero_zero_eq_voigt (u : ℝ² → ℝ²) (x : ℝ²) :
    realStrainTensor u x 0 0 = planeStrainVoigtOp u x 0 := by simp; ring
/-- Normal $(1, 1)$ strain component agrees with $(Lu)_1$. -/
theorem realStrainTensor_one_one_eq_voigt (u : ℝ² → ℝ²) (x : ℝ²) :
    realStrainTensor u x 1 1 = planeStrainVoigtOp u x 1 := by simp; ring
/-- Off-diagonal shear strain $\varepsilon_{01}(u)$ equals $\frac{1}{2}(Lu)_2$. -/
theorem realStrainTensor_zero_one_eq_half_voigt (u : ℝ² → ℝ²) (x : ℝ²) :
    realStrainTensor u x 0 1 = 2⁻¹ * planeStrainVoigtOp u x 2 := by rfl
/-- Off-diagonal shear strain $\varepsilon_{10}(u)$ equals $\frac{1}{2}(Lu)_2$. -/
theorem realStrainTensor_one_zero_eq_half_voigt (u : ℝ² → ℝ²) (x : ℝ²) :
    realStrainTensor u x 1 0 = 2⁻¹ * planeStrainVoigtOp u x 2 := by simp [add_comm]
@[simp, grind =] theorem trace_realStrainTensor (u : ℝ² → ℝ²) (x : ℝ²) :
    (realStrainTensor u x).trace = planarRealVecDiv u x := by
  rw [Matrix.trace_fin_two, realStrainTensor_zero_zero_eq_voigt, realStrainTensor_one_one_eq_voigt]
  rfl

/-! ### Section 3: Plane-Strain Constitutive Matrix $c(E, \nu)$ and Lamé Moduli -/

/-- Isotropic shear modulus $G = \frac{E}{2(1 + \nu)}$. -/
def shearModulus (E ν : ℝ) : ℝ := E / (2 * (1 + ν))
/-- Unfolds `shearModulus`. -/
theorem shearModulus_def (E ν : ℝ) : shearModulus E ν = E / (2 * (1 + ν)) := by rfl
/-- First Lamé modulus $\lambda = \frac{E\nu}{(1 + \nu)(1 - 2\nu)}$. -/
def firstLameModulus (E ν : ℝ) : ℝ := E * ν / ((1 + ν) * (1 - 2 * ν))
/-- Unfolds `firstLameModulus`. -/
theorem firstLameModulus_def (E ν : ℝ) :
    firstLameModulus E ν = E * ν / ((1 + ν) * (1 - 2 * ν)) := by rfl
/-- Positivity of `shearModulus E ν` for $E > 0$ and $\nu > -1$. -/
theorem shearModulus_pos {E ν : ℝ} (hE : 0 < E) (hν : -1 < ν) : 0 < shearModulus E ν :=
  div_pos hE (by linarith)

/-- Algebraic identity $2 G \nu / (1 - 2\nu) = \lambda$ for $1 + \nu \ne 0$. -/
theorem two_mul_shearModulus_mul_div_eq_firstLameModulus {E ν : ℝ} (h1 : 1 + ν ≠ 0) :
    2 * shearModulus E ν * ν / (1 - 2 * ν) = firstLameModulus E ν := by
  by_cases h2 : 1 - 2 * ν = 0
  · simp [shearModulus_def, firstLameModulus_def, h2]
  · rw [shearModulus_def, firstLameModulus_def, div_eq_div_iff h2 (mul_ne_zero h1 h2)]
    linear_combination ν * (1 - 2 * ν) * div_mul_cancel₀ E (mul_ne_zero two_ne_zero h1)

/-- Algebraic identity $\lambda + G = \frac{G}{1 - 2\nu}$ for $1 + \nu \ne 0$, $1 - 2\nu \ne 0$. -/
theorem firstLameModulus_add_shearModulus {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    firstLameModulus E ν + shearModulus E ν = shearModulus E ν / (1 - 2 * ν) := by
  rw [firstLameModulus_def, shearModulus_def]
  have hd1 := mul_ne_zero h1 h2; have hd2 := mul_ne_zero two_ne_zero h1
  rw [div_add_div _ _ hd1 hd2, div_div, div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd2 h2)]
  ring

/-- Plane-strain $3 \times 3$ Voigt constitutive matrix
$c(E, \nu) = \frac{E}{(1+\nu)(1-2\nu)}
\begin{bmatrix} 1-\nu & \nu & 0 \\ \nu & 1-\nu & 0 \\ 0 & 0 & \frac{1-2\nu}{2} \end{bmatrix}$. -/
def planeStrainConstitutiveMatrix (E ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (E / ((1 + ν) * (1 - 2 * ν))) •
    Matrix.of ![![1 - ν, ν, 0], ![ν, 1 - ν, 0], ![0, 0, (1 - 2 * ν) / 2]]
/-- Unfolds `planeStrainConstitutiveMatrix`. -/
theorem planeStrainConstitutiveMatrix_def (E ν : ℝ) :
    planeStrainConstitutiveMatrix E ν =
      (E / ((1 + ν) * (1 - 2 * ν))) •
        Matrix.of ![![1 - ν, ν, 0], ![ν, 1 - ν, 0], ![0, 0, (1 - 2 * ν) / 2]] := by rfl
/-- Symmetry of `planeStrainConstitutiveMatrix E ν`. -/
theorem isSymm_planeStrainConstitutiveMatrix (E ν : ℝ) :
    (planeStrainConstitutiveMatrix E ν).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeStrainConstitutiveMatrix]

/-- Lamé-parameter representation of `planeStrainConstitutiveMatrix E ν` when $1 + \nu \ne 0$ and
$1 - 2\nu \ne 0$. -/
theorem planeStrainConstitutiveMatrix_eq_lame {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    planeStrainConstitutiveMatrix E ν =
      Matrix.of
        ![![firstLameModulus E ν + 2 * shearModulus E ν, firstLameModulus E ν, 0],
          ![firstLameModulus E ν, firstLameModulus E ν + 2 * shearModulus E ν, 0],
          ![0, 0, shearModulus E ν]] := by
  have hd1 := mul_ne_zero h1 h2; have hd2 := mul_ne_zero two_ne_zero h1
  have hdiag : E / ((1 + ν) * (1 - 2 * ν)) * (1 - ν) =
      firstLameModulus E ν + 2 * shearModulus E ν := by
    apply mul_right_cancel₀ hd1
    rw [firstLameModulus_def, shearModulus_def]
    linear_combination (1 - ν) * div_mul_cancel₀ E hd1 - div_mul_cancel₀ (E * ν) hd1 -
      (1 - 2 * ν) * div_mul_cancel₀ E hd2
  ext i j; fin_cases i <;> fin_cases j
  · exact hdiag
  · dsimp [planeStrainConstitutiveMatrix, firstLameModulus]; exact div_mul_eq_mul_div _ _ _
  · simp [planeStrainConstitutiveMatrix]
  · dsimp [planeStrainConstitutiveMatrix, firstLameModulus]; exact div_mul_eq_mul_div _ _ _
  · exact hdiag
  · simp [planeStrainConstitutiveMatrix]
  · simp [planeStrainConstitutiveMatrix]
  · simp [planeStrainConstitutiveMatrix]
  · change E / ((1 + ν) * (1 - 2 * ν)) * ((1 - 2 * ν) / 2) = E / (2 * (1 + ν))
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd1 two_ne_zero) hd2]; ring

/-- Exact determinant of `planeStrainConstitutiveMatrix E ν` for $1 + \nu \ne 0$ and
$1 - 2\nu \ne 0$. -/
theorem det_planeStrainConstitutiveMatrix {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    (planeStrainConstitutiveMatrix E ν).det = E ^ 3 / (2 * (1 + ν) ^ 3 * (1 - 2 * ν)) := by
  rw [planeStrainConstitutiveMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [div_pow, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 3 (mul_ne_zero h1 h2))
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 h1)) h2)]; ring

/-- Orthogonal sum-of-squares decomposition of $\varepsilon^T c(E, \nu) \varepsilon$ when
$1 - 2\nu \ne 0$. -/
theorem dotProduct_mulVec_planeStrainConstitutiveMatrix {E ν : ℝ} (h2 : 1 - 2 * ν ≠ 0)
    (ε : Fin 3 → ℝ) :
    dotProduct ε ((planeStrainConstitutiveMatrix E ν).mulVec ε) =
      E / (2 * (1 + ν) * (1 - 2 * ν)) * (ε 0 + ε 1) ^ 2 +
        E / (2 * (1 + ν)) * (ε 0 - ε 1) ^ 2 + E / (2 * (1 + ν)) * (ε 2) ^ 2 := by
  by_cases h1 : 1 + ν = 0
  · simp [planeStrainConstitutiveMatrix, dotProduct, Matrix.mulVec, h1]
  · rw [planeStrainConstitutiveMatrix_eq_lame h1 h2]
    simp only [Fin.isValue, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, firstLameModulus_def,
      shearModulus_def]
    have hd1 := mul_ne_zero h1 h2; have hd2 := mul_ne_zero two_ne_zero h1
    have hd3 := mul_ne_zero hd2 h2
    apply mul_right_cancel₀ hd3
    linear_combination (2 * (ε 0 + ε 1) ^ 2) * div_mul_cancel₀ (E * ν) hd1 +
      ((2 * ε 0 ^ 2 + 2 * ε 1 ^ 2 - (ε 0 - ε 1) ^ 2) * (1 - 2 * ν)) * div_mul_cancel₀ E hd2 -
      (ε 0 + ε 1) ^ 2 * div_mul_cancel₀ E hd3

/-- Lamé-parameter form of the plane-strain quadratic energy density when $1 + \nu \ne 0$ and
$1 - 2\nu \ne 0$. -/
theorem dotProduct_mulVec_planeStrainConstitutiveMatrix_eq_lame {E ν : ℝ}
    (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (ε : Fin 3 → ℝ) :
    dotProduct ε ((planeStrainConstitutiveMatrix E ν).mulVec ε) =
      (firstLameModulus E ν + shearModulus E ν) * (ε 0 + ε 1) ^ 2 +
        shearModulus E ν * (ε 0 - ε 1) ^ 2 + shearModulus E ν * (ε 2) ^ 2 := by
  rw [dotProduct_mulVec_planeStrainConstitutiveMatrix h2, firstLameModulus_add_shearModulus h1 h2,
    shearModulus_def, div_div, mul_assoc (2 : ℝ) (1 + ν) (1 - 2 * ν)]

/-- Exact unconditional characterization of positive definiteness of
`planeStrainConstitutiveMatrix E ν` over all real pairs `(E, ν)`. -/
theorem posDef_planeStrainConstitutiveMatrix_iff (E ν : ℝ) :
    (planeStrainConstitutiveMatrix E ν).PosDef ↔
      (0 < E ∧ -1 < ν ∧ ν < 1 / 2) ∨ (E < 0 ∧ ν < -1) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hv_ne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun hv0 ↦ by
      have := congr_fun hv0 0; norm_num at this
    have h1 : 1 + ν ≠ 0 := fun h0 ↦ by
      have hv := @hpos (![1, 0, 0] : Fin 3 → ℝ) hv_ne
      simp [planeStrainConstitutiveMatrix, h0] at hv
    have h2 : 1 - 2 * ν ≠ 0 := fun h0 ↦ by
      have hv := @hpos (![1, 0, 0] : Fin 3 → ℝ) hv_ne
      simp [planeStrainConstitutiveMatrix, h0] at hv
    have hG := @hpos (![0, 0, 1] : Fin 3 → ℝ) (fun hv0 ↦ by
      have := congr_fun hv0 2; norm_num at this)
    rw [star_trivial, dotProduct_mulVec_planeStrainConstitutiveMatrix h2] at hG; norm_num at hG
    have hK := @hpos (![1, 1, 0] : Fin 3 → ℝ) (fun hv0 ↦ by
      have := congr_fun hv0 0; norm_num at this)
    rw [star_trivial, dotProduct_mulVec_planeStrainConstitutiveMatrix h2] at hK; norm_num at hK
    have h12_pos : 0 < 1 - 2 * ν := by
      by_contra hle; push Not at hle
      have hneg := div_neg_of_pos_of_neg hG (lt_of_le_of_ne hle h2)
      rw [div_div] at hneg; linarith
    rcases lt_trichotomy (1 + ν) 0 with h1neg | h1zero | h1pos
    · right; refine ⟨?_, by linarith⟩; by_contra hEge; push Not at hEge
      linarith [div_nonpos_of_nonneg_of_nonpos hEge (by linarith : 2 * (1 + ν) ≤ 0)]
    · exact absurd h1zero h1
    · left; refine ⟨?_, by linarith, by linarith⟩; by_contra hEle; push Not at hEle
      linarith [div_nonpos_of_nonpos_of_nonneg hEle (by linarith : 0 ≤ 2 * (1 + ν))]
  · intro h
    obtain ⟨hG, h12⟩ : 0 < E / (2 * (1 + ν)) ∧ 0 < 1 - 2 * ν :=
      h.elim (fun ⟨hE, hν1, hν2⟩ ↦ ⟨div_pos hE (by linarith), by linarith⟩)
        (fun ⟨hE, hν1⟩ ↦ ⟨div_pos_of_neg_of_neg hE (by linarith), by linarith⟩)
    have hK : 0 < E / (2 * (1 + ν) * (1 - 2 * ν)) := by rw [← div_div]; exact div_pos hG h12
    refine ⟨isSymm_planeStrainConstitutiveMatrix E ν, fun ε hε ↦ ?_⟩
    rw [star_trivial, dotProduct_mulVec_planeStrainConstitutiveMatrix h12.ne']
    by_contra hle; push Not at hle
    have hsq1 : 0 ≤ E / (2 * (1 + ν) * (1 - 2 * ν)) * (ε 0 + ε 1) ^ 2 := by positivity
    have hsq2 : 0 ≤ E / (2 * (1 + ν)) * (ε 0 - ε 1) ^ 2 := by positivity
    have hsq3 : 0 ≤ E / (2 * (1 + ν)) * (ε 2) ^ 2 := by positivity
    have he1 := sq_eq_zero_iff.mp (by nlinarith : (ε 0 + ε 1) ^ 2 = 0)
    have he2 := sq_eq_zero_iff.mp (by nlinarith : (ε 0 - ε 1) ^ 2 = 0)
    have he3 := sq_eq_zero_iff.mp (by nlinarith : (ε 2) ^ 2 = 0)
    apply hε; ext i; fin_cases i
    · change ε 0 = 0; linarith
    · change ε 1 = 0; linarith
    · exact he3

/-- Under $E \ge 0$, `planeStrainConstitutiveMatrix E ν` is `PosDef` iff $E > 0$ and
$-1 < \nu < 1/2$. -/
theorem posDef_planeStrainConstitutiveMatrix_iff_of_nonneg {E : ℝ} (hE : 0 ≤ E) (ν : ℝ) :
    (planeStrainConstitutiveMatrix E ν).PosDef ↔ 0 < E ∧ -1 < ν ∧ ν < 1 / 2 := by
  rw [posDef_planeStrainConstitutiveMatrix_iff]
  exact ⟨fun h ↦ h.elim id (fun ⟨hEneg, _⟩ ↦ by linarith), Or.inl⟩

/-- For $E > 0$, `-1 < ν`, and `ν < 1 / 2`, `planeStrainConstitutiveMatrix E ν` is `PosDef`. -/
theorem posDef_planeStrainConstitutiveMatrix {E ν : ℝ} (hE : 0 < E) (hν₁ : -1 < ν)
    (hν₂ : ν < 1 / 2) : (planeStrainConstitutiveMatrix E ν).PosDef :=
  (posDef_planeStrainConstitutiveMatrix_iff E ν).mpr (Or.inl ⟨hE, hν₁, hν₂⟩)

/-- Coercivity lower bound for `planeStrainConstitutiveMatrix E ν` across $E > 0$,
$-1 < \nu < 1/2$. -/
theorem min_eigenvalue_mul_dotProduct_le_planeStrainConstitutiveMatrix {E ν : ℝ}
    (hE : 0 < E) (hν₁ : -1 < ν) (hν₂ : ν < 1 / 2) (ε : Fin 3 → ℝ) :
    min (E / ((1 + ν) * (1 - 2 * ν))) (E / (2 * (1 + ν))) * dotProduct ε ε ≤
      dotProduct ε ((planeStrainConstitutiveMatrix E ν).mulVec ε) := by
  rw [dotProduct_mulVec_planeStrainConstitutiveMatrix (by linarith)]
  set μ := min (E / ((1 + ν) * (1 - 2 * ν))) (E / (2 * (1 + ν)))
  have hμ1 : μ / 2 ≤ E / (2 * (1 + ν) * (1 - 2 * ν)) := by
    have hle : μ ≤ E / ((1 + ν) * (1 - 2 * ν)) := min_le_left _ _
    have hrew : E / (2 * (1 + ν) * (1 - 2 * ν)) = E / ((1 + ν) * (1 - 2 * ν)) / 2 := by
      rw [div_div]; congr 1; ring
    linarith
  have hμ2 : μ / 2 ≤ E / (2 * (1 + ν)) := by
    linarith [min_le_right (E / ((1 + ν) * (1 - 2 * ν))) (E / (2 * (1 + ν))),
      div_pos hE (by linarith : 0 < 2 * (1 + ν))]
  have hμ3 : μ ≤ E / (2 * (1 + ν)) := min_le_right _ _
  have hdot : dotProduct ε ε = (ε 0) ^ 2 + (ε 1) ^ 2 + (ε 2) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hdot, show μ * ((ε 0) ^ 2 + (ε 1) ^ 2 + (ε 2) ^ 2) =
    (μ / 2) * (ε 0 + ε 1) ^ 2 + (μ / 2) * (ε 0 - ε 1) ^ 2 + μ * (ε 2) ^ 2 by ring]
  nlinarith [sq_nonneg (ε 0 + ε 1), sq_nonneg (ε 0 - ε 1), sq_nonneg (ε 2)]

/-- Positive definiteness on the recommended Poisson-ratio interval $\nu \in [3/10, 9/20]$. -/
theorem posDef_planeStrainConstitutiveMatrix_of_mem_recommended {E ν : ℝ} (hE : 0 < E)
    (hν : ν ∈ Icc (3 / 10 : ℝ) (9 / 20)) : (planeStrainConstitutiveMatrix E ν).PosDef :=
  posDef_planeStrainConstitutiveMatrix hE (by linarith [hν.1]) (by linarith [hν.2])

/-- Uniform sharp quadratic bounds on $\nu \in [3/10, 9/20]$:
$\frac{10}{29} E \|\varepsilon\|_2^2 \le \varepsilon^T c(E, \nu) \varepsilon
\le \frac{200}{29} E \|\varepsilon\|_2^2$. -/
theorem recommended_quadratic_bounds_planeStrainConstitutiveMatrix {E ν : ℝ} (hE : 0 ≤ E)
    (hν : ν ∈ Icc (3 / 10 : ℝ) (9 / 20)) (ε : Fin 3 → ℝ) :
    (10 / 29 : ℝ) * E * dotProduct ε ε ≤
        dotProduct ε ((planeStrainConstitutiveMatrix E ν).mulVec ε) ∧
      dotProduct ε ((planeStrainConstitutiveMatrix E ν).mulVec ε) ≤
        (200 / 29 : ℝ) * E * dotProduct ε ε := by
  rcases hν with ⟨hlo, hhi⟩
  have h1 : 0 < 1 + ν := by linarith
  have h2 : 0 < 1 - 2 * ν := by linarith
  have hprod_lo : 29 / 200 ≤ (1 + ν) * (1 - 2 * ν) := by nlinarith
  have hprod_hi : (1 + ν) * (1 - 2 * ν) ≤ 26 / 50 := by nlinarith
  have hdot : dotProduct ε ε = (ε 0) ^ 2 + (ε 1) ^ 2 + (ε 2) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [dotProduct_mulVec_planeStrainConstitutiveMatrix h2.ne', hdot]
  have hc1_lo : (5 / 29 : ℝ) * E ≤ E / (2 * (1 + ν) * (1 - 2 * ν)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc1_hi : E / (2 * (1 + ν) * (1 - 2 * ν)) ≤ (100 / 29 : ℝ) * E := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc2_lo : (10 / 29 : ℝ) * E ≤ E / (2 * (1 + ν)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc2_hi : E / (2 * (1 + ν)) ≤ (100 / 29 : ℝ) * E := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  exact ⟨by rw [show (10 / 29 : ℝ) * E * ((ε 0) ^ 2 + (ε 1) ^ 2 + (ε 2) ^ 2) =
      (5 / 29 : ℝ) * E * (ε 0 + ε 1) ^ 2 + (5 / 29 : ℝ) * E * (ε 0 - ε 1) ^ 2 +
        (10 / 29 : ℝ) * E * (ε 2) ^ 2 by ring]; nlinarith [sq_nonneg (ε 0 + ε 1),
      sq_nonneg (ε 0 - ε 1), sq_nonneg (ε 2)],
    by rw [show (200 / 29 : ℝ) * E * ((ε 0) ^ 2 + (ε 1) ^ 2 + (ε 2) ^ 2) =
      (100 / 29 : ℝ) * E * (ε 0 + ε 1) ^ 2 + (100 / 29 : ℝ) * E * (ε 0 - ε 1) ^ 2 +
        (200 / 29 : ℝ) * E * (ε 2) ^ 2 by ring]; nlinarith [sq_nonneg (ε 0 + ε 1),
      sq_nonneg (ε 0 - ε 1), sq_nonneg (ε 2)]⟩

/-- Positive definiteness of `planeStrainConstitutiveMatrix` at $(E, \nu) = (2000, 3/10)$. -/
theorem posDef_planeStrainConstitutiveMatrix_paperParams :
    (planeStrainConstitutiveMatrix 2000 (3 / 10)).PosDef :=
  posDef_planeStrainConstitutiveMatrix_of_mem_recommended (by norm_num) ⟨le_rfl, by norm_num⟩

/-- Exact Lamé moduli $(\lambda, G) = (15000/13, 10000/13)$ at $(E, \nu) = (2000, 3/10)$. -/
theorem lameModuli_paperParams :
    shearModulus 2000 (3 / 10) = 10000 / 13 ∧ firstLameModulus 2000 (3 / 10) = 15000 / 13 := by
  simp only [shearModulus_def, firstLameModulus_def]; norm_num

/-- Ratio identity $\frac{\lambda}{G} = \frac{2\nu}{1 - 2\nu}$ for $E \ne 0$, $1 + \nu \ne 0$, and
$1 - 2\nu \ne 0$. -/
theorem firstLameModulus_div_shearModulus {E ν : ℝ} (hE : E ≠ 0) (h1 : 1 + ν ≠ 0)
    (h2 : 1 - 2 * ν ≠ 0) :
    firstLameModulus E ν / shearModulus E ν = 2 * ν / (1 - 2 * ν) := by
  rw [firstLameModulus_def, shearModulus_def, div_div_div_eq,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) hE) h2]; ring

/-- Volumetric-locking divergence: as $\nu \to (1/2)^-$, $\frac{2\nu}{1 - 2\nu} \to +\infty$. -/
theorem tendsto_two_mul_div_one_sub_two_mul_atTop :
    Tendsto (fun ν : ℝ ↦ 2 * ν / (1 - 2 * ν)) (𝓝[<] (1 / 2)) atTop := by
  have hsub : Tendsto (fun ν : ℝ ↦ 1 - 2 * ν) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ν : ℝ ↦ 1 - 2 * ν) := by fun_prop
      simpa using hc.tendsto (1 / 2) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      simp only [mem_Iio] at hν; simp only [mem_Ioi]; linarith
  have hinv : Tendsto (fun ν : ℝ ↦ (1 - 2 * ν)⁻¹ + (-1 : ℝ)) (𝓝[<] (1 / 2)) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsub).atTop_add tendsto_const_nhds
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  simp only [mem_Iio] at hν
  rw [inv_eq_one_div, ← sub_eq_add_neg, div_sub_one (by linarith : 1 - 2 * ν ≠ 0)]; ring_nf

/-- Volumetric-locking divergence $\lambda / G \to +\infty$ as $\nu \to (1/2)^-$ for $E \ne 0$. -/
theorem tendsto_firstLameModulus_div_shearModulus_atTop {E : ℝ} (hE : E ≠ 0) :
    Tendsto (fun ν : ℝ ↦ firstLameModulus E ν / shearModulus E ν) (𝓝[<] (1 / 2)) atTop := by
  refine tendsto_two_mul_div_one_sub_two_mul_atTop.congr' ?_
  have hmem : Ioo (-1 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Ioi (-1), isOpen_Ioi, by norm_num, fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  filter_upwards [hmem] with ν ⟨hν1, hν2⟩
  exact (firstLameModulus_div_shearModulus hE (by linarith) (by linarith)).symm

end Papers.arxiv_2602_23703
