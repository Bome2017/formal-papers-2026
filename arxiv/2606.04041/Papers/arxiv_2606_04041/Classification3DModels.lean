module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Sun, Zeyu Hao, Ziyi Zhang, Liangyun
   Chen, "$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations",
   arXiv:2606.04041 (v1), https://arxiv.org/abs/2606.04041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2606.04041/README.md.
-/

public import Papers.arxiv_2606_04041.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Explicit Three-Dimensional Complex Generalized Hessian Pre-Lie Models

This module formalizes the 13 explicit families of three-dimensional complex `u`-generalized
Hessian pre-Lie algebras with `u ≠ 0` from Theorem 4.7 (`thm:classification-3d-GHLSA`) of
Y. Sun, Z. Hao, Z. Zhang, and L. Chen,
*$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`), together with complete proofs that:

1. Every model in the 13-family catalogue `Model3D` satisfies `m.u ≠ 0` and
   `IsGenHessianPreLie m.mul m.u m.gamma`.
2. Two models `m₁, m₂ : Model3D` are isomorphic via `GenHessianPreLieEquiv` if and only if
   `m₁.ParamEq m₂` holds (equality on all families except the unordered swap `(c, d, f) ↔ (d, c, f)`
   in family `(6)`), establishing irredundancy across families and parameter completeness within
   each family under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_04041

open LinearMap

/-! ### 1. Matrix Bilinear Form and Underlying 3D Multiplication Helpers -/

private def symMat (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a₁₁, a₁₂, a₁₃; a₁₂, a₂₂, a₂₃; a₁₃, a₂₃, a₃₃]

private theorem symMat_toBilin'_apply (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℂ) (x y : Fin 3 → ℂ) :
    (symMat a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toBilin' x y =
      a₁₁ * x 0 * y 0 + a₁₂ * (x 0 * y 1 + x 1 * y 0) + a₁₃ * (x 0 * y 2 + x 2 * y 0) +
        a₂₂ * x 1 * y 1 + a₂₃ * (x 1 * y 2 + x 2 * y 1) + a₃₃ * x 2 * y 2 := by
  simp [Matrix.toBilin'_apply, Fin.sum_univ_three, symMat]
  ring

private theorem symMat_toBilin'_isSymm (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℂ) :
    (symMat a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toBilin'.IsSymm := by
  refine ⟨fun x y => ?_⟩
  rw [symMat_toBilin'_apply, symMat_toBilin'_apply]
  ring

private theorem symMat_det (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℂ) :
    (symMat a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).det =
      a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₂₃) - a₁₂ * (a₁₂ * a₃₃ - a₂₃ * a₁₃) +
        a₁₃ * (a₁₂ * a₂₃ - a₂₂ * a₁₃) := by
  simp [symMat, Matrix.det_fin_three]
  ring

private def mkMul3 (f : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (h1 : ∀ x₁ x₂ y i, f (x₁ + x₂) y i = f x₁ y i + f x₂ y i)
    (h2 : ∀ c x y i, f (c • x) y i = c * f x y i)
    (h3 : ∀ x y₁ y₂ i, f x (y₁ + y₂) i = f x y₁ i + f x y₂ i)
    (h4 : ∀ c x y i, f x (c • y) i = c * f x y i) :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ f
    (fun x₁ x₂ y => funext fun i => h1 x₁ x₂ y i)
    (fun c x y => funext fun i => h2 c x y i)
    (fun x y₁ y₂ => funext fun i => h3 x y₁ y₂ i)
    (fun c x y => funext fun i => h4 c x y i)

@[simp] private theorem mkMul3_apply (f : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (h1 h2 h3 h4) (x y : Fin 3 → ℂ) : mkMul3 f h1 h2 h3 h4 x y = f x y := rfl

private def mulA33 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![0, x 0 * y 0, x 0 * y 1 + x 1 * y 0])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

private def mulA34 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![0, 0, x 0 * y 0 + x 1 * y 1])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

private def mulDualNum : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, 0])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

private def mulSplit : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![x 0 * y 0, x 1 * y 1, 0])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

private def mulCPlusA22 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![x 0 * y 0, 0, x 1 * y 1])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

private def mulN1 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![0, x 2 * y 1, 2 * x 2 * y 2])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

private def mulN20 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![0, x 2 * y 1, x 1 * y 1 + 2 * x 2 * y 2])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

private def mulN21 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![x 1 * y 2 + x 2 * y 1, x 2 * y 1, -(x 2 * y 2)])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

private def mulN44 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMul3 (fun x y => ![x 1 * y 1, -2 * x 1 * y 2 - x 2 * y 1, -2 * x 2 * y 2])
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))
    (fun _ _ _ i => by fin_cases i <;> (dsimp; ring))

/-! ### 2. The 13 Explicit Families of Three-Dimensional Generalized Hessian Pre-Lie Algebras -/

/-- Parameter index for the 13 families of three-dimensional complex `u`-generalized Hessian
pre-Lie algebras with `u ≠ 0` from Theorem 4.7 (`thm:classification-3d-GHLSA`). -/
inductive Model3D : Type where
  /-- Family (1): `A_{33}^κ` (`κ ∈ ℂˣ`). -/
  | a33 (κ : ℂˣ)
  /-- Family (2): `A_{34}^κ` (`κ ∈ ℂˣ`). -/
  | a34 (κ : ℂˣ)
  /-- Family (3): `(ℂ[ε]/ε²) ⊕ 0`, type I (`α ∈ ℂ`). -/
  | dualNumI (α : ℂ)
  /-- Family (4): `(ℂ[ε]/ε²) ⊕ 0`, type II (`c ∈ ℂ`, `f ∈ ℂˣ`). -/
  | dualNumII (c : ℂ) (f : ℂˣ)
  /-- Family (5): `ℂ ⊕ ℂ ⊕ 0`, isotropic `u` (`α ∈ ℂ`, `β ∈ ℂˣ`). -/
  | splitIso (α : ℂ) (β : ℂˣ)
  /-- Family (6): `ℂ ⊕ ℂ ⊕ 0`, non-isotropic `u` (`c, d, f ∈ ℂˣ`). -/
  | splitNonIso (c d f : ℂˣ)
  /-- Family (7): `ℂ ⊕ A₂₂`, type I (`α, c ∈ ℂˣ`). -/
  | cPlusA22I (α c : ℂˣ)
  /-- Family (8): `ℂ ⊕ A₂₂`, type II (`f ∈ ℂ`). -/
  | cPlusA22II (f : ℂ)
  /-- Family (9): `N1_{2,κ}` (`κ ∈ ℂ`). -/
  | n1 (κ : ℂ)
  /-- Family (10): `N20_{α,d}` (`α, d ∈ ℂˣ`). -/
  | n20 (α d : ℂˣ)
  /-- Family (11): `N21_{α,β}` (`α ∈ ℂˣ`, `β ∈ ℂ`). -/
  | n21 (α : ℂˣ) (β : ℂ)
  /-- Family (12): `N44_{α,β}` (`α, β ∈ ℂˣ`). -/
  | n44NonIso (α β : ℂˣ)
  /-- Family (13): `N44_{0,κ}` (`κ ∈ ℂ`). -/
  | n44Iso (κ : ℂ)

/-- Pre-Lie multiplication on `Fin 3 → ℂ` for each model in `Model3D`. -/
def Model3D.mul : Model3D → ((Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
  | .a33 _ => mulA33
  | .a34 _ => mulA34
  | .dualNumI _ => mulDualNum
  | .dualNumII _ _ => mulDualNum
  | .splitIso _ _ => mulSplit
  | .splitNonIso _ _ _ => mulSplit
  | .cPlusA22I _ _ => mulCPlusA22
  | .cPlusA22II _ => mulCPlusA22
  | .n1 _ => mulN1
  | .n20 _ _ => mulN20
  | .n21 _ _ => mulN21
  | .n44NonIso _ _ => mulN44
  | .n44Iso _ => mulN44

/-- Distinguished nonzero annihilator element `u ∈ Fin 3 → ℂ` for each model in `Model3D`. -/
noncomputable def Model3D.u : Model3D → (Fin 3 → ℂ)
  | .a33 _ | .a34 _ | .dualNumI _ | .dualNumII _ _
  | .splitIso _ _ | .splitNonIso _ _ _ | .cPlusA22I _ _ | .cPlusA22II _ => ![0, 0, 1]
  | .n1 _ => ![2, 0, 0]
  | .n20 α d => ![-((α : ℂ) * (d : ℂ))⁻¹, 0, 0]
  | .n21 _ _ | .n44NonIso _ _ | .n44Iso _ => ![-1, 0, 0]

/-- Symmetric Gram matrix of the bilinear form `γ` in the standard basis of `Fin 3 → ℂ`. -/
noncomputable def Model3D.gammaMatrix : Model3D → Matrix (Fin 3) (Fin 3) ℂ
  | .a33 κ => symMat 0 (-1) 0 0 0 (κ : ℂ)
  | .a34 κ => symMat (-1) 0 0 (-1) 0 (κ : ℂ)
  | .dualNumI α => symMat α 0 1 1 0 0
  | .dualNumII c f =>
      symMat (c * (c - 1) / (f : ℂ)) ((c - 1) / (f : ℂ)) c (1 / (f : ℂ)) 1 (f : ℂ)
  | .splitIso α β => symMat α (β : ℂ) 1 (-(β : ℂ)) 0 0
  | .splitNonIso c d f =>
      symMat ((c : ℂ) * ((c : ℂ) - 1) / (f : ℂ)) ((c : ℂ) * (d : ℂ) / (f : ℂ)) (c : ℂ)
        ((d : ℂ) * ((d : ℂ) - 1) / (f : ℂ)) (d : ℂ) (f : ℂ)
  | .cPlusA22I α c =>
      symMat (α : ℂ) 0 (c : ℂ) (-1) 0 ((c : ℂ) * ((c : ℂ) - 1) / (α : ℂ))
  | .cPlusA22II f => symMat 0 0 1 (-1) 0 f
  | .n1 κ => symMat 0 0 1 1 0 κ
  | .n20 α d => symMat (α : ℂ) 0 1 (d : ℂ) 0 ((α : ℂ)⁻¹ + 2 * (d : ℂ))
  | .n21 α β => symMat (α : ℂ) 0 β 0 1 (β * (β - 1) / (α : ℂ))
  | .n44NonIso α β =>
      symMat (α : ℂ) 0 (β : ℂ) 1 0 ((β : ℂ) * ((β : ℂ) - 2) / (α : ℂ))
  | .n44Iso κ => symMat 0 0 2 1 0 κ

/-- Symmetric nondegenerate generalized Hessian bilinear form `γ` on `Fin 3 → ℂ`. -/
noncomputable def Model3D.gamma (m : Model3D) : LinearMap.BilinForm ℂ (Fin 3 → ℂ) :=
  m.gammaMatrix.toBilin'

/-- Definitional unfolding of `Model3D.gamma`. -/
theorem Model3D.gamma_def (m : Model3D) : m.gamma = m.gammaMatrix.toBilin' := by rfl

/-! #### Explicit Coordinate Evaluation Lemmas -/

@[simp] theorem Model3D.mul_a33_apply (κ : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.a33 κ).mul x y = ![0, x 0 * y 0, x 0 * y 1 + x 1 * y 0] := by rfl

@[simp] theorem Model3D.mul_a34_apply (κ : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.a34 κ).mul x y = ![0, 0, x 0 * y 0 + x 1 * y 1] := by rfl

@[simp] theorem Model3D.mul_dualNumI_apply (α : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.dualNumI α).mul x y = ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, 0] := by rfl

@[simp] theorem Model3D.mul_dualNumII_apply (c : ℂ) (f : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.dualNumII c f).mul x y = ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, 0] := by rfl

@[simp] theorem Model3D.mul_splitIso_apply (α : ℂ) (β : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.splitIso α β).mul x y = ![x 0 * y 0, x 1 * y 1, 0] := by rfl

@[simp] theorem Model3D.mul_splitNonIso_apply (c d f : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.splitNonIso c d f).mul x y = ![x 0 * y 0, x 1 * y 1, 0] := by rfl

@[simp] theorem Model3D.mul_cPlusA22I_apply (α c : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.cPlusA22I α c).mul x y = ![x 0 * y 0, 0, x 1 * y 1] := by rfl

@[simp] theorem Model3D.mul_cPlusA22II_apply (f : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.cPlusA22II f).mul x y = ![x 0 * y 0, 0, x 1 * y 1] := by rfl

@[simp] theorem Model3D.mul_n1_apply (κ : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.n1 κ).mul x y = ![0, x 2 * y 1, 2 * x 2 * y 2] := by rfl

@[simp] theorem Model3D.mul_n20_apply (α d : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.n20 α d).mul x y = ![0, x 2 * y 1, x 1 * y 1 + 2 * x 2 * y 2] := by rfl

@[simp] theorem Model3D.mul_n21_apply (α : ℂˣ) (β : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.n21 α β).mul x y = ![x 1 * y 2 + x 2 * y 1, x 2 * y 1, -(x 2 * y 2)] := by rfl

@[simp] theorem Model3D.mul_n44NonIso_apply (α β : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.n44NonIso α β).mul x y =
      ![x 1 * y 1, -2 * x 1 * y 2 - x 2 * y 1, -2 * x 2 * y 2] := by rfl

@[simp] theorem Model3D.mul_n44Iso_apply (κ : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.n44Iso κ).mul x y =
      ![x 1 * y 1, -2 * x 1 * y 2 - x 2 * y 1, -2 * x 2 * y 2] := by rfl

@[simp] theorem Model3D.u_a33 (κ : ℂˣ) : (Model3D.a33 κ).u = ![0, 0, 1] := by rfl
@[simp] theorem Model3D.u_a34 (κ : ℂˣ) : (Model3D.a34 κ).u = ![0, 0, 1] := by rfl
@[simp] theorem Model3D.u_dualNumI (α : ℂ) : (Model3D.dualNumI α).u = ![0, 0, 1] := by rfl
@[simp] theorem Model3D.u_dualNumII (c : ℂ) (f : ℂˣ) :
    (Model3D.dualNumII c f).u = ![0, 0, 1] := by rfl
@[simp] theorem Model3D.u_splitIso (α : ℂ) (β : ℂˣ) :
    (Model3D.splitIso α β).u = ![0, 0, 1] := by rfl
@[simp] theorem Model3D.u_splitNonIso (c d f : ℂˣ) :
    (Model3D.splitNonIso c d f).u = ![0, 0, 1] := by rfl
@[simp] theorem Model3D.u_cPlusA22I (α c : ℂˣ) :
    (Model3D.cPlusA22I α c).u = ![0, 0, 1] := by rfl
@[simp] theorem Model3D.u_cPlusA22II (f : ℂ) : (Model3D.cPlusA22II f).u = ![0, 0, 1] := by rfl
@[simp] theorem Model3D.u_n1 (κ : ℂ) : (Model3D.n1 κ).u = ![2, 0, 0] := by rfl
@[simp] theorem Model3D.u_n20 (α d : ℂˣ) :
    (Model3D.n20 α d).u = ![-((α : ℂ) * (d : ℂ))⁻¹, 0, 0] := by rfl
@[simp] theorem Model3D.u_n21 (α : ℂˣ) (β : ℂ) : (Model3D.n21 α β).u = ![-1, 0, 0] := by rfl
@[simp] theorem Model3D.u_n44NonIso (α β : ℂˣ) :
    (Model3D.n44NonIso α β).u = ![-1, 0, 0] := by rfl
@[simp] theorem Model3D.u_n44Iso (κ : ℂ) : (Model3D.n44Iso κ).u = ![-1, 0, 0] := by rfl

@[simp] theorem Model3D.gamma_a33_apply (κ : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.a33 κ).gamma x y = -(x 0 * y 1 + x 1 * y 0) + (κ : ℂ) * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_a34_apply (κ : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.a34 κ).gamma x y = -(x 0 * y 0) - x 1 * y 1 + (κ : ℂ) * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_dualNumI_apply (α : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.dualNumI α).gamma x y =
      α * x 0 * y 0 + (x 0 * y 2 + x 2 * y 0) + x 1 * y 1 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_dualNumII_apply (c : ℂ) (f : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.dualNumII c f).gamma x y =
      c * (c - 1) / (f : ℂ) * x 0 * y 0 + (c - 1) / (f : ℂ) * (x 0 * y 1 + x 1 * y 0) +
        c * (x 0 * y 2 + x 2 * y 0) + 1 / (f : ℂ) * x 1 * y 1 + (x 1 * y 2 + x 2 * y 1) +
        (f : ℂ) * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_splitIso_apply (α : ℂ) (β : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.splitIso α β).gamma x y =
      α * x 0 * y 0 + (β : ℂ) * (x 0 * y 1 + x 1 * y 0) + (x 0 * y 2 + x 2 * y 0) -
        (β : ℂ) * x 1 * y 1 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_splitNonIso_apply (c d f : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.splitNonIso c d f).gamma x y =
      (c : ℂ) * ((c : ℂ) - 1) / (f : ℂ) * x 0 * y 0 +
        (c : ℂ) * (d : ℂ) / (f : ℂ) * (x 0 * y 1 + x 1 * y 0) +
        (c : ℂ) * (x 0 * y 2 + x 2 * y 0) +
        (d : ℂ) * ((d : ℂ) - 1) / (f : ℂ) * x 1 * y 1 +
        (d : ℂ) * (x 1 * y 2 + x 2 * y 1) + (f : ℂ) * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]

@[simp] theorem Model3D.gamma_cPlusA22I_apply (α c : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.cPlusA22I α c).gamma x y =
      (α : ℂ) * x 0 * y 0 + (c : ℂ) * (x 0 * y 2 + x 2 * y 0) - x 1 * y 1 +
        (c : ℂ) * ((c : ℂ) - 1) / (α : ℂ) * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_cPlusA22II_apply (f : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.cPlusA22II f).gamma x y =
      (x 0 * y 2 + x 2 * y 0) - x 1 * y 1 + f * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_n1_apply (κ : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.n1 κ).gamma x y = (x 0 * y 2 + x 2 * y 0) + x 1 * y 1 + κ * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_n20_apply (α d : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.n20 α d).gamma x y =
      (α : ℂ) * x 0 * y 0 + (x 0 * y 2 + x 2 * y 0) + (d : ℂ) * x 1 * y 1 +
        ((α : ℂ)⁻¹ + 2 * (d : ℂ)) * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_n21_apply (α : ℂˣ) (β : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.n21 α β).gamma x y =
      (α : ℂ) * x 0 * y 0 + β * (x 0 * y 2 + x 2 * y 0) + (x 1 * y 2 + x 2 * y 1) +
        β * (β - 1) / (α : ℂ) * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_n44NonIso_apply (α β : ℂˣ) (x y : Fin 3 → ℂ) :
    (Model3D.n44NonIso α β).gamma x y =
      (α : ℂ) * x 0 * y 0 + (β : ℂ) * (x 0 * y 2 + x 2 * y 0) + x 1 * y 1 +
        (β : ℂ) * ((β : ℂ) - 2) / (α : ℂ) * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

@[simp] theorem Model3D.gamma_n44Iso_apply (κ : ℂ) (x y : Fin 3 → ℂ) :
    (Model3D.n44Iso κ).gamma x y =
      2 * (x 0 * y 2 + x 2 * y 0) + x 1 * y 1 + κ * x 2 * y 2 := by
  rw [Model3D.gamma_def, Model3D.gammaMatrix, symMat_toBilin'_apply]; ring

/-! ### 3. Verification That All 13 Models Are `u`-Generalized Hessian Pre-Lie Algebras -/

/-- The distinguished annihilator element `m.u` is nonzero for every model `m : Model3D`. -/
theorem Model3D.u_ne_zero (m : Model3D) : m.u ≠ 0 := by
  cases m with
  | n20 α d =>
    intro h; have h0 := congr_fun h 0
    simp only [Model3D.u_n20, Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero,
      inv_eq_zero, mul_eq_zero] at h0
    exact h0.elim α.ne_zero d.ne_zero
  | n1 _ | n21 _ _ | n44NonIso _ _ | n44Iso _ =>
    intro h; have h0 := congr_fun h 0; simp at h0
  | _ =>
    intro h; have h2 := congr_fun h 2; simp at h2

private theorem Model3D.mul_isLeftSymmetric (m : Model3D) : IsLeftSymmetric m.mul := by
  cases m <;> (intro x y z; ext i; fin_cases i <;> simp; all_goals ring)

private theorem Model3D.u_mem_annihilator (m : Model3D) : m.u ∈ annihilator m.mul := by
  rw [mem_annihilator]
  cases m <;> (intro x; constructor <;> (ext i; fin_cases i <;> simp))

private theorem Model3D.gamma_isSymm (m : Model3D) : m.gamma.IsSymm := by
  cases m <;> exact symMat_toBilin'_isSymm _ _ _ _ _ _

private theorem Model3D.gamma_nondegenerate (m : Model3D) : m.gamma.Nondegenerate := by
  rw [Model3D.gamma_def]
  refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ ?_
  cases m with
  | a33 κ =>
    rw [Model3D.gammaMatrix, symMat_det]; intro h; apply κ.ne_zero; linear_combination -h
  | a34 κ =>
    rw [Model3D.gammaMatrix, symMat_det]; intro h; apply κ.ne_zero; linear_combination h
  | dualNumI _ => rw [Model3D.gammaMatrix, symMat_det]; norm_num
  | dualNumII c f =>
    have hf : (f : ℂ) ≠ 0 := f.ne_zero
    have hdet : (Model3D.dualNumII c f).gammaMatrix.det = -(1 / (f : ℂ)) := by
      rw [Model3D.gammaMatrix, symMat_det]; field_simp; ring
    rw [hdet]; simp [hf]
  | splitIso _ β =>
    rw [Model3D.gammaMatrix, symMat_det]; intro h; apply β.ne_zero; linear_combination h
  | splitNonIso c d f =>
    have hc : (c : ℂ) ≠ 0 := c.ne_zero
    have hd : (d : ℂ) ≠ 0 := d.ne_zero
    have hf : (f : ℂ) ≠ 0 := f.ne_zero
    have hdet : (Model3D.splitNonIso c d f).gammaMatrix.det = (c : ℂ) * (d : ℂ) / (f : ℂ) := by
      rw [Model3D.gammaMatrix, symMat_det]; field_simp; ring
    rw [hdet]; exact div_ne_zero (mul_ne_zero hc hd) hf
  | cPlusA22I α c =>
    have hα : (α : ℂ) ≠ 0 := α.ne_zero
    have hdet : (Model3D.cPlusA22I α c).gammaMatrix.det = (c : ℂ) := by
      rw [Model3D.gammaMatrix, symMat_det]; field_simp; ring
    rw [hdet]; exact c.ne_zero
  | cPlusA22II _ => rw [Model3D.gammaMatrix, symMat_det]; norm_num
  | n1 _ => rw [Model3D.gammaMatrix, symMat_det]; norm_num
  | n20 α d =>
    have hα : (α : ℂ) ≠ 0 := α.ne_zero
    have hd : (d : ℂ) ≠ 0 := d.ne_zero
    have hdet : (Model3D.n20 α d).gammaMatrix.det = 2 * (α : ℂ) * (d : ℂ) * (d : ℂ) := by
      rw [Model3D.gammaMatrix, symMat_det]; field_simp; ring
    rw [hdet]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα) hd) hd
  | n21 α _ =>
    rw [Model3D.gammaMatrix, symMat_det]; intro h; apply α.ne_zero; linear_combination -h
  | n44NonIso α β =>
    have hα : (α : ℂ) ≠ 0 := α.ne_zero
    have hdet : (Model3D.n44NonIso α β).gammaMatrix.det = -2 * (β : ℂ) := by
      rw [Model3D.gammaMatrix, symMat_det]; field_simp; ring
    rw [hdet]; exact mul_ne_zero (by norm_num) β.ne_zero
  | n44Iso _ => rw [Model3D.gammaMatrix, symMat_det]; norm_num

private theorem Model3D.isGenHessianCocycle (m : Model3D) :
    IsGenHessianCocycle m.mul m.u m.gamma := by
  rw [isGenHessianCocycle_iff]
  cases m with
  | dualNumII c f => have hf : (f : ℂ) ≠ 0 := f.ne_zero; intro x y z; simp; field_simp; ring
  | splitNonIso c d f => have hf : (f : ℂ) ≠ 0 := f.ne_zero; intro x y z; simp; field_simp; ring
  | cPlusA22I α c => have hα : (α : ℂ) ≠ 0 := α.ne_zero; intro x y z; simp; field_simp; ring
  | n20 α d =>
    have hα : (α : ℂ) ≠ 0 := α.ne_zero
    have hd : (d : ℂ) ≠ 0 := d.ne_zero
    intro x y z; simp; field_simp; ring
  | n21 α β => have hα : (α : ℂ) ≠ 0 := α.ne_zero; intro x y z; simp; field_simp; ring
  | n44NonIso α β => have hα : (α : ℂ) ≠ 0 := α.ne_zero; intro x y z; simp; field_simp; ring
  | _ => intro x y z; simp; ring

/-- Every model in the 13-family list of Theorem 4.7 is a `u`-generalized Hessian pre-Lie
algebra. -/
theorem Model3D.isGenHessianPreLie (m : Model3D) :
    IsGenHessianPreLie m.mul m.u m.gamma := by
  rw [isGenHessianPreLie_iff]
  exact ⟨m.mul_isLeftSymmetric, m.u_mem_annihilator, m.gamma_isSymm, m.gamma_nondegenerate,
    m.isGenHessianCocycle⟩

/-! ### 4. Parameter Equivalence and the Coordinate-Swap Isomorphism in Family (6) -/

/-- Exact parameter equivalence relation on `Model3D`: equality on every family except
`splitNonIso c d f`, which is equivalent to `splitNonIso c' d' f'` iff
`(c, d, f) = (c', d', f')` or `(c, d, f) = (d', c', f')`. -/
def Model3D.ParamEq : Model3D → Model3D → Prop
  | .splitNonIso c d f, .splitNonIso c' d' f' =>
      (c = c' ∧ d = d' ∧ f = f') ∨ (c = d' ∧ d = c' ∧ f = f')
  | m₁, m₂ => m₁ = m₂

theorem Model3D.paramEq_refl (m : Model3D) : m.ParamEq m := by
  cases m <;> simp [Model3D.ParamEq]

@[simp] theorem Model3D.paramEq_splitNonIso_iff (c d f c' d' f' : ℂˣ) :
    (Model3D.splitNonIso c d f).ParamEq (Model3D.splitNonIso c' d' f') ↔
      (c = c' ∧ d = d' ∧ f = f') ∨ (c = d' ∧ d = c' ∧ f = f') := by
  exact Iff.rfl

private theorem Model3D.paramEq_eq_of_ne_splitNonIso {m₁ m₂ : Model3D}
    (h1 : ∀ c d f, m₁ ≠ .splitNonIso c d f) (h : m₁.ParamEq m₂) : m₁ = m₂ := by
  cases m₁ with
  | splitNonIso c d f => exact absurd rfl (h1 c d f)
  | _ => cases m₂ <;> exact h

theorem Model3D.paramEq_symm {m₁ m₂ : Model3D} (h : m₁.ParamEq m₂) : m₂.ParamEq m₁ := by
  by_cases h1 : ∃ c d f, m₁ = .splitNonIso c d f
  · rcases h1 with ⟨c, d, f, rfl⟩
    cases m₂ with
    | splitNonIso c' d' f' =>
      rw [Model3D.paramEq_splitNonIso_iff] at h ⊢
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    | _ => simp [Model3D.ParamEq] at h
  · push Not at h1
    have heq := Model3D.paramEq_eq_of_ne_splitNonIso h1 h
    subst heq; exact Model3D.paramEq_refl _

theorem Model3D.paramEq_trans {m₁ m₂ m₃ : Model3D}
    (h₁₂ : m₁.ParamEq m₂) (h₂₃ : m₂.ParamEq m₃) : m₁.ParamEq m₃ := by
  by_cases h1 : ∃ c d f, m₁ = .splitNonIso c d f
  · rcases h1 with ⟨c, d, f, rfl⟩
    cases m₂ with
    | splitNonIso c' d' f' =>
      cases m₃ with
      | splitNonIso c'' d'' f'' =>
        rw [Model3D.paramEq_splitNonIso_iff] at h₁₂ h₂₃ ⊢
        rcases h₁₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases h₂₃ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
      | _ => simp [Model3D.ParamEq] at h₂₃
    | _ => simp [Model3D.ParamEq] at h₁₂
  · push Not at h1
    have heq := Model3D.paramEq_eq_of_ne_splitNonIso h1 h₁₂
    subst heq; exact h₂₃

/-- Explicit isomorphism swapping the two idempotent factors `e₁ ↔ e₂` in family `(6)`. -/
def Model3D.splitNonIsoSwap (c d f : ℂˣ) :
    GenHessianPreLieEquiv
      (Model3D.splitNonIso c d f).mul (Model3D.splitNonIso c d f).u
        (Model3D.splitNonIso c d f).gamma
      (Model3D.splitNonIso d c f).mul (Model3D.splitNonIso d c f).u
        (Model3D.splitNonIso d c f).gamma where
  toLinearEquiv :=
    { toFun := fun x => ![x 1, x 0, x 2]
      invFun := fun x => ![x 1, x 0, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }
  map_mul' x y := by ext i; fin_cases i <;> simp
  map_u' := by ext i; fin_cases i <;> simp
  map_gamma' x y := by simp; ring

/-- Parameter-equivalent models in `Model3D` are isomorphic. -/
theorem Model3D.iso_of_paramEq {m₁ m₂ : Model3D} (h : m₁.ParamEq m₂) :
    Nonempty (GenHessianPreLieEquiv m₁.mul m₁.u m₁.gamma m₂.mul m₂.u m₂.gamma) := by
  by_cases h1 : ∃ c d f, m₁ = .splitNonIso c d f
  · rcases h1 with ⟨c, d, f, rfl⟩
    cases m₂ with
    | splitNonIso c' d' f' =>
      rw [Model3D.paramEq_splitNonIso_iff] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨GenHessianPreLieEquiv.refl _ _ _⟩
      · exact ⟨Model3D.splitNonIsoSwap c d f⟩
    | _ => simp [Model3D.ParamEq] at h
  · push Not at h1
    have heq := Model3D.paramEq_eq_of_ne_splitNonIso h1 h
    subst heq; exact ⟨GenHessianPreLieEquiv.refl _ _ _⟩

/-! ### 5. Isomorphism Invariants Separating All 13 Families -/

private def IsComm (mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) : Prop :=
  ∀ x y : Fin 3 → ℂ, mul x y = mul y x

private def HasNonzeroIdemp (mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) : Prop :=
  ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ mul x x = x

private def HasTripleProd (mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) : Prop :=
  ∃ x y z : Fin 3 → ℂ, mul (mul x y) z ≠ 0

private def HasTwoOrthIdemp (mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) : Prop :=
  ∃ x y : Fin 3 → ℂ, x ≠ 0 ∧ y ≠ 0 ∧ mul x x = x ∧ mul y y = y ∧ mul x y = 0

private def HasSqEqU (mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (u : Fin 3 → ℂ) : Prop :=
  ∃ x : Fin 3 → ℂ, mul x x = u

private def UInImMul (mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (u : Fin 3 → ℂ) : Prop :=
  ∃ x y : Fin 3 → ℂ, mul x y = u

private def IsIsoU (u : Fin 3 → ℂ) (γ : LinearMap.BilinForm ℂ (Fin 3 → ℂ)) : Prop :=
  γ u u = 0

private def HasIsoIdemp (mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (γ : LinearMap.BilinForm ℂ (Fin 3 → ℂ)) : Prop :=
  ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ mul x x = x ∧ γ x x = 0

section InvariantPreservation

variable {mul₁ mul₂ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)}
variable {u₁ u₂ : Fin 3 → ℂ} {γ₁ γ₂ : LinearMap.BilinForm ℂ (Fin 3 → ℂ)}

private theorem isComm_of_equiv (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂)
    (h : IsComm mul₁) : IsComm mul₂ := fun x y => by
  have := congrArg e.toLinearEquiv (h (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
  simpa [e.map_mul'] using this

private theorem hasNonzeroIdemp_of_equiv (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂)
    (h : HasNonzeroIdemp mul₁) : HasNonzeroIdemp mul₂ := by
  rcases h with ⟨x, hx, hxx⟩
  exact ⟨e.toLinearEquiv x, fun h0 => hx (e.toLinearEquiv.injective (by simpa using h0)),
    by rw [← e.map_mul', hxx]⟩

private theorem hasTripleProd_of_equiv (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂)
    (h : HasTripleProd mul₁) : HasTripleProd mul₂ := by
  rcases h with ⟨x, y, z, hne⟩
  refine ⟨e.toLinearEquiv x, e.toLinearEquiv y, e.toLinearEquiv z, ?_⟩
  rw [← e.map_mul', ← e.map_mul']
  exact fun h0 => hne (e.toLinearEquiv.injective (by simpa using h0))

private theorem hasTwoOrthIdemp_of_equiv (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂)
    (h : HasTwoOrthIdemp mul₁) : HasTwoOrthIdemp mul₂ := by
  rcases h with ⟨x, y, hx, hy, hxx, hyy, hxy⟩
  exact ⟨e.toLinearEquiv x, e.toLinearEquiv y,
    fun h0 => hx (e.toLinearEquiv.injective (by simpa using h0)),
    fun h0 => hy (e.toLinearEquiv.injective (by simpa using h0)),
    by rw [← e.map_mul', hxx], by rw [← e.map_mul', hyy], by rw [← e.map_mul', hxy, map_zero]⟩

private theorem hasSqEqU_of_equiv (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂)
    (h : HasSqEqU mul₁ u₁) : HasSqEqU mul₂ u₂ := by
  rcases h with ⟨x, hx⟩
  exact ⟨e.toLinearEquiv x, by rw [← e.map_mul', hx, e.map_u']⟩

private theorem uInImMul_of_equiv (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂)
    (h : UInImMul mul₁ u₁) : UInImMul mul₂ u₂ := by
  rcases h with ⟨x, y, hxy⟩
  exact ⟨e.toLinearEquiv x, e.toLinearEquiv y, by rw [← e.map_mul', hxy, e.map_u']⟩

private theorem hasIsoIdemp_of_equiv (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂)
    (h : HasIsoIdemp mul₁ γ₁) : HasIsoIdemp mul₂ γ₂ := by
  rcases h with ⟨x, hx, hxx, hγ⟩
  exact ⟨e.toLinearEquiv x, fun h0 => hx (e.toLinearEquiv.injective (by simpa using h0)),
    by rw [← e.map_mul', hxx], by rw [e.map_gamma', hγ]⟩

end InvariantPreservation

private noncomputable def invariantTag
    (mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (u : Fin 3 → ℂ) (γ : LinearMap.BilinForm ℂ (Fin 3 → ℂ)) : Fin 13 := by
  classical
  exact
    if IsComm mul then
      if HasNonzeroIdemp mul then
        if HasTwoOrthIdemp mul then
          if IsIsoU u γ then 4 else 5
        else if HasSqEqU mul u then
          if HasIsoIdemp mul γ then 7 else 6
        else
          if IsIsoU u γ then 2 else 3
      else
        if HasTripleProd mul then 0 else 1
    else
      if UInImMul mul u then
        if HasSqEqU mul u then
          if IsIsoU u γ then 12 else 11
        else 10
      else
        if IsIsoU u γ then 8 else 9

private theorem invariantTag_eq_of_equiv
    {mul₁ mul₂ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)}
    {u₁ u₂ : Fin 3 → ℂ} {γ₁ γ₂ : LinearMap.BilinForm ℂ (Fin 3 → ℂ)}
    (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂) :
    invariantTag mul₁ u₁ γ₁ = invariantTag mul₂ u₂ γ₂ := by
  have h1 : IsComm mul₁ = IsComm mul₂ := propext ⟨isComm_of_equiv e, isComm_of_equiv e.symm⟩
  have h2 : HasNonzeroIdemp mul₁ = HasNonzeroIdemp mul₂ :=
    propext ⟨hasNonzeroIdemp_of_equiv e, hasNonzeroIdemp_of_equiv e.symm⟩
  have h3 : HasTripleProd mul₁ = HasTripleProd mul₂ :=
    propext ⟨hasTripleProd_of_equiv e, hasTripleProd_of_equiv e.symm⟩
  have h4 : HasTwoOrthIdemp mul₁ = HasTwoOrthIdemp mul₂ :=
    propext ⟨hasTwoOrthIdemp_of_equiv e, hasTwoOrthIdemp_of_equiv e.symm⟩
  have h5 : HasSqEqU mul₁ u₁ = HasSqEqU mul₂ u₂ :=
    propext ⟨hasSqEqU_of_equiv e, hasSqEqU_of_equiv e.symm⟩
  have h6 : UInImMul mul₁ u₁ = UInImMul mul₂ u₂ :=
    propext ⟨uInImMul_of_equiv e, uInImMul_of_equiv e.symm⟩
  have h7 : IsIsoU u₁ γ₁ = IsIsoU u₂ γ₂ := by
    simp only [IsIsoU, ← e.map_u', e.map_gamma']
  have h8 : HasIsoIdemp mul₁ γ₁ = HasIsoIdemp mul₂ γ₂ :=
    propext ⟨hasIsoIdemp_of_equiv e, hasIsoIdemp_of_equiv e.symm⟩
  simp only [invariantTag]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

private def Model3D.ctorTag : Model3D → Fin 13
  | .a33 _ => 0 | .a34 _ => 1 | .dualNumI _ => 2 | .dualNumII _ _ => 3
  | .splitIso _ _ => 4 | .splitNonIso _ _ _ => 5 | .cPlusA22I _ _ => 6 | .cPlusA22II _ => 7
  | .n1 _ => 8 | .n20 _ _ => 9 | .n21 _ _ => 10 | .n44NonIso _ _ => 11 | .n44Iso _ => 12

/-! #### Algebraic Characterization of Idempotents and Basis Eigenvectors -/

private theorem sq_eq_self_zero_or_one {z : ℂ} (h : z * z = z) : z = 0 ∨ z = 1 := by
  have hfac : z * (z - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with hz | h1
  · exact Or.inl hz
  · exact Or.inr (sub_eq_zero.mp h1)

private theorem dualNum_idemp_eq {x : Fin 3 → ℂ} (hx : x ≠ 0) (hxx : mulDualNum x x = x) :
    x = ![1, 0, 0] := by
  have h0 : x 0 * x 0 = x 0 := by simpa [mulDualNum] using congr_fun hxx 0
  have h1 : x 0 * x 1 + x 1 * x 0 = x 1 := by simpa [mulDualNum] using congr_fun hxx 1
  have h2 : (0 : ℂ) = x 2 := by simpa [mulDualNum] using congr_fun hxx 2
  rcases sq_eq_self_zero_or_one h0 with hx0 | hx0
  · have hx1 : x 1 = 0 := by rw [hx0] at h1; linear_combination -h1
    exfalso; apply hx; ext i; fin_cases i <;> simp [hx0, hx1, ← h2]
  · have hx1 : x 1 = 0 := by rw [hx0] at h1; linear_combination h1
    ext i; fin_cases i <;> simp [hx0, hx1, ← h2]

private theorem cPlusA22_idemp_eq {x : Fin 3 → ℂ} (hx : x ≠ 0) (hxx : mulCPlusA22 x x = x) :
    x = ![1, 0, 0] := by
  have h0 : x 0 * x 0 = x 0 := by simpa [mulCPlusA22] using congr_fun hxx 0
  have h1 : (0 : ℂ) = x 1 := by simpa [mulCPlusA22] using congr_fun hxx 1
  have h2 : x 1 * x 1 = x 2 := by simpa [mulCPlusA22] using congr_fun hxx 2
  have hx2 : x 2 = 0 := by rw [← h1] at h2; simpa using h2.symm
  rcases sq_eq_self_zero_or_one h0 with hx0 | hx0
  · exfalso; apply hx; ext i; fin_cases i <;> simp [hx0, ← h1, hx2]
  · ext i; fin_cases i <;> simp [hx0, ← h1, hx2]

private theorem split_orth_idemp {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxx : mulSplit x x = x) (hyy : mulSplit y y = y) (hxy : mulSplit x y = 0) :
    (x = ![1, 0, 0] ∧ y = ![0, 1, 0]) ∨ (x = ![0, 1, 0] ∧ y = ![1, 0, 0]) := by
  have hx0 := sq_eq_self_zero_or_one (by simpa [mulSplit] using congr_fun hxx 0)
  have hx1 := sq_eq_self_zero_or_one (by simpa [mulSplit] using congr_fun hxx 1)
  have hx2 : (0 : ℂ) = x 2 := by simpa [mulSplit] using congr_fun hxx 2
  have hy0 := sq_eq_self_zero_or_one (by simpa [mulSplit] using congr_fun hyy 0)
  have hy1 := sq_eq_self_zero_or_one (by simpa [mulSplit] using congr_fun hyy 1)
  have hy2 : (0 : ℂ) = y 2 := by simpa [mulSplit] using congr_fun hyy 2
  have hxy0 : x 0 * y 0 = 0 := by simpa [mulSplit] using congr_fun hxy 0
  have hxy1 : x 1 * y 1 = 0 := by simpa [mulSplit] using congr_fun hxy 1
  rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1
  · exfalso; apply hx; ext i; fin_cases i <;> simp [hx0, hx1, ← hx2]
  · have hy1' : y 1 = 0 := by rw [hx1, one_mul] at hxy1; exact hxy1
    rcases hy0 with hy0 | hy0
    · exfalso; apply hy; ext i; fin_cases i <;> simp [hy0, hy1', ← hy2]
    · exact Or.inr ⟨by ext i; fin_cases i <;> simp [hx0, hx1, ← hx2],
        by ext i; fin_cases i <;> simp [hy0, hy1', ← hy2]⟩
  · have hy0' : y 0 = 0 := by rw [hx0, one_mul] at hxy0; exact hxy0
    rcases hy1 with hy1 | hy1
    · exfalso; apply hy; ext i; fin_cases i <;> simp [hy0', hy1, ← hy2]
    · exact Or.inl ⟨by ext i; fin_cases i <;> simp [hx0, hx1, ← hx2],
        by ext i; fin_cases i <;> simp [hy0', hy1, ← hy2]⟩
  · have hy0' : y 0 = 0 := by rw [hx0, one_mul] at hxy0; exact hxy0
    have hy1' : y 1 = 0 := by rw [hx1, one_mul] at hxy1; exact hxy1
    exfalso; apply hy; ext i; fin_cases i <;> simp [hy0', hy1', ← hy2]

private theorem mulDualNum_props :
    IsComm mulDualNum ∧ HasNonzeroIdemp mulDualNum ∧ ¬ HasTwoOrthIdemp mulDualNum ∧
      ¬ HasSqEqU mulDualNum ![0, 0, 1] := by
  refine ⟨fun x y => by ext i; fin_cases i <;> simp [mulDualNum]; all_goals ring,
    ⟨![1, 0, 0], fun h => by have := congr_fun h 0; simp at this,
      by ext i; fin_cases i <;> simp [mulDualNum]⟩, ?_, ?_⟩
  · rintro ⟨x, y, hx, hy, hxx, hyy, hxy⟩
    rw [dualNum_idemp_eq hx hxx, dualNum_idemp_eq hy hyy] at hxy
    have h0 := congr_fun hxy 0; simp [mulDualNum] at h0
  · rintro ⟨x, hx⟩; have h2 := congr_fun hx 2; simp [mulDualNum] at h2

private theorem mulSplit_props :
    IsComm mulSplit ∧ HasNonzeroIdemp mulSplit ∧ HasTwoOrthIdemp mulSplit :=
  ⟨fun x y => by ext i; fin_cases i <;> simp [mulSplit]; all_goals ring,
    ⟨![1, 0, 0], fun h => by have := congr_fun h 0; simp at this,
      by ext i; fin_cases i <;> simp [mulSplit]⟩,
    ⟨![1, 0, 0], ![0, 1, 0],
      fun h => by have := congr_fun h 0; simp at this,
      fun h => by have := congr_fun h 1; simp at this,
      by ext i; fin_cases i <;> simp [mulSplit],
      by ext i; fin_cases i <;> simp [mulSplit],
      by ext i; fin_cases i <;> simp [mulSplit]⟩⟩

private theorem mulCPlusA22_props :
    IsComm mulCPlusA22 ∧ HasNonzeroIdemp mulCPlusA22 ∧ ¬ HasTwoOrthIdemp mulCPlusA22 ∧
      HasSqEqU mulCPlusA22 ![0, 0, 1] := by
  refine ⟨fun x y => by ext i; fin_cases i <;> simp [mulCPlusA22]; all_goals ring,
    ⟨![1, 0, 0], fun h => by have := congr_fun h 0; simp at this,
      by ext i; fin_cases i <;> simp [mulCPlusA22]⟩, ?_,
    ⟨![0, 1, 0], by ext i; fin_cases i <;> simp [mulCPlusA22]⟩⟩
  rintro ⟨x, y, hx, hy, hxx, hyy, hxy⟩
  rw [cPlusA22_idemp_eq hx hxx, cPlusA22_idemp_eq hy hyy] at hxy
  have h0 := congr_fun hxy 0; simp [mulCPlusA22] at h0

private theorem mulN44_props :
    ¬ IsComm mulN44 ∧ UInImMul mulN44 ![-1, 0, 0] ∧ HasSqEqU mulN44 ![-1, 0, 0] :=
  ⟨fun h => by have h1 := congr_fun (h ![0, 0, 1] ![0, 1, 0]) 1; simp [mulN44] at h1,
    ⟨![0, -1, 0], ![0, 1, 0], by ext i; fin_cases i <;> simp [mulN44]⟩,
    ⟨![0, Complex.I, 0], by ext i; fin_cases i <;> simp [mulN44]⟩⟩

private theorem invariantTag_model (m : Model3D) :
    invariantTag m.mul m.u m.gamma = m.ctorTag := by
  cases m with
  | a33 κ =>
    have hcomm : IsComm (Model3D.a33 κ).mul := fun x y => by
      ext i; fin_cases i <;> simp; all_goals ring
    have hid : ¬ HasNonzeroIdemp (Model3D.a33 κ).mul := by
      rintro ⟨x, hx, hxx⟩
      have h0 : (0 : ℂ) = x 0 := by simpa using congr_fun hxx 0
      have h1 : x 0 * x 0 = x 1 := by simpa using congr_fun hxx 1
      have h2 : x 0 * x 1 + x 1 * x 0 = x 2 := by simpa using congr_fun hxx 2
      apply hx; ext i; fin_cases i <;> simp [← h0, ← h1, ← h2]
    have htr : HasTripleProd (Model3D.a33 κ).mul :=
      ⟨![1, 0, 0], ![1, 0, 0], ![1, 0, 0], fun h => by have := congr_fun h 2; simp at this⟩
    simp only [invariantTag, Model3D.ctorTag, hcomm, hid, htr, ↓reduceIte]
  | a34 κ =>
    have hcomm : IsComm (Model3D.a34 κ).mul := fun x y => by
      ext i; fin_cases i <;> simp; ring
    have hid : ¬ HasNonzeroIdemp (Model3D.a34 κ).mul := by
      rintro ⟨x, hx, hxx⟩
      have h0 : (0 : ℂ) = x 0 := by simpa using congr_fun hxx 0
      have h1 : (0 : ℂ) = x 1 := by simpa using congr_fun hxx 1
      have h2 : x 0 * x 0 + x 1 * x 1 = x 2 := by simpa using congr_fun hxx 2
      apply hx; ext i; fin_cases i <;> simp [← h0, ← h1, ← h2]
    have htr : ¬ HasTripleProd (Model3D.a34 κ).mul := by
      rintro ⟨x, y, z, h⟩; apply h; ext i; fin_cases i <;> simp
    simp only [invariantTag, Model3D.ctorTag, hcomm, hid, htr, ↓reduceIte]
  | dualNumI α =>
    rcases mulDualNum_props with ⟨hcomm, hid, h2, hsq⟩
    have hiso : IsIsoU (Model3D.dualNumI α).u (Model3D.dualNumI α).gamma := by simp [IsIsoU]
    simp only [invariantTag, Model3D.ctorTag, Model3D.mul, Model3D.u, hcomm, hid, h2, hsq,
      show IsIsoU ![0, 0, 1] (Model3D.dualNumI α).gamma from hiso, ↓reduceIte]
  | dualNumII c f =>
    rcases mulDualNum_props with ⟨hcomm, hid, h2, hsq⟩
    have hiso : ¬ IsIsoU ![0, 0, 1] (Model3D.dualNumII c f).gamma := by simp [IsIsoU, f.ne_zero]
    simp only [invariantTag, Model3D.ctorTag, Model3D.mul, Model3D.u, hcomm, hid, h2, hsq, hiso,
      ↓reduceIte]
  | splitIso α β =>
    rcases mulSplit_props with ⟨hcomm, hid, h2⟩
    have hiso : IsIsoU ![0, 0, 1] (Model3D.splitIso α β).gamma := by simp [IsIsoU]
    simp only [invariantTag, Model3D.ctorTag, Model3D.mul, Model3D.u, hcomm, hid, h2, hiso,
      ↓reduceIte]
  | splitNonIso c d f =>
    rcases mulSplit_props with ⟨hcomm, hid, h2⟩
    have hiso : ¬ IsIsoU ![0, 0, 1] (Model3D.splitNonIso c d f).gamma := by
      simp [IsIsoU, f.ne_zero]
    simp only [invariantTag, Model3D.ctorTag, Model3D.mul, Model3D.u, hcomm, hid, h2, hiso,
      ↓reduceIte]
  | cPlusA22I α c =>
    rcases mulCPlusA22_props with ⟨hcomm, hid, h2, hsq⟩
    have hisoId : ¬ HasIsoIdemp mulCPlusA22 (Model3D.cPlusA22I α c).gamma := by
      rintro ⟨x, hx, hxx, hγ⟩
      rw [cPlusA22_idemp_eq hx hxx] at hγ
      simp [α.ne_zero] at hγ
    simp only [invariantTag, Model3D.ctorTag, Model3D.mul, Model3D.u, hcomm, hid, h2, hsq, hisoId,
      ↓reduceIte]
  | cPlusA22II f =>
    rcases mulCPlusA22_props with ⟨hcomm, hid, h2, hsq⟩
    have hisoId : HasIsoIdemp mulCPlusA22 (Model3D.cPlusA22II f).gamma :=
      ⟨![1, 0, 0], fun h => by have := congr_fun h 0; simp at this,
        by ext i; fin_cases i <;> simp [mulCPlusA22], by simp⟩
    simp only [invariantTag, Model3D.ctorTag, Model3D.mul, Model3D.u, hcomm, hid, h2, hsq, hisoId,
      ↓reduceIte]
  | n1 κ =>
    have hcomm : ¬ IsComm (Model3D.n1 κ).mul := fun h => by
      have h1 := congr_fun (h ![0, 0, 1] ![0, 1, 0]) 1; simp at h1
    have him : ¬ UInImMul (Model3D.n1 κ).mul (Model3D.n1 κ).u := by
      rintro ⟨x, y, hxy⟩; have h0 := congr_fun hxy 0; simp at h0
    have hiso : IsIsoU (Model3D.n1 κ).u (Model3D.n1 κ).gamma := by simp [IsIsoU]
    simp only [invariantTag, Model3D.ctorTag, hcomm, him, hiso, ↓reduceIte]
  | n20 α d =>
    have hcomm : ¬ IsComm (Model3D.n20 α d).mul := fun h => by
      have h1 := congr_fun (h ![0, 0, 1] ![0, 1, 0]) 1; simp at h1
    have him : ¬ UInImMul (Model3D.n20 α d).mul (Model3D.n20 α d).u := by
      rintro ⟨x, y, hxy⟩
      have h0 := congr_fun hxy 0
      simp only [Model3D.mul_n20_apply, Model3D.u_n20, Matrix.cons_val_zero,
        zero_eq_neg, inv_eq_zero, mul_eq_zero] at h0
      exact h0.elim α.ne_zero d.ne_zero
    have hiso : ¬ IsIsoU (Model3D.n20 α d).u (Model3D.n20 α d).gamma := by
      simp only [IsIsoU, Model3D.gamma_n20_apply, Model3D.u_n20]
      simp [α.ne_zero, d.ne_zero]
    simp only [invariantTag, Model3D.ctorTag, hcomm, him, hiso, ↓reduceIte]
  | n21 α β =>
    have hcomm : ¬ IsComm (Model3D.n21 α β).mul := fun h => by
      have h1 := congr_fun (h ![0, 0, 1] ![0, 1, 0]) 1; simp at h1
    have him : UInImMul (Model3D.n21 α β).mul (Model3D.n21 α β).u :=
      ⟨![0, -1, 0], ![0, 0, 1], by ext i; fin_cases i <;> simp⟩
    have hsq : ¬ HasSqEqU (Model3D.n21 α β).mul (Model3D.n21 α β).u := by
      rintro ⟨x, hx⟩
      have h2 := congr_fun hx 2; simp at h2
      have h0 := congr_fun hx 0; simp [h2] at h0
    simp only [invariantTag, Model3D.ctorTag, hcomm, him, hsq, ↓reduceIte]
  | n44NonIso α β =>
    rcases mulN44_props with ⟨hcomm, him, hsq⟩
    have hiso : ¬ IsIsoU ![-1, 0, 0] (Model3D.n44NonIso α β).gamma := by simp [IsIsoU, α.ne_zero]
    simp only [invariantTag, Model3D.ctorTag, Model3D.mul, Model3D.u, hcomm, him, hsq, hiso,
      ↓reduceIte]
  | n44Iso κ =>
    rcases mulN44_props with ⟨hcomm, him, hsq⟩
    have hiso : IsIsoU ![-1, 0, 0] (Model3D.n44Iso κ).gamma := by simp [IsIsoU]
    simp only [invariantTag, Model3D.ctorTag, Model3D.mul, Model3D.u, hcomm, him, hsq, hiso,
      ↓reduceIte]

/-! ### 6. Within-Family Rigidity and Complete Classification of Isomorphisms -/

private theorem n1_e3_fixed {v : Fin 3 → ℂ} (hv : v ≠ 0) (hvv : mulN1 v v = (2 : ℂ) • v) :
    v = ![0, 0, 1] := by
  have h0 : (0 : ℂ) = 2 * v 0 := by simpa [mulN1] using congr_fun hvv 0
  have h1 : v 2 * v 1 = 2 * v 1 := by simpa [mulN1] using congr_fun hvv 1
  have h2 : 2 * v 2 * v 2 = 2 * v 2 := by simpa [mulN1] using congr_fun hvv 2
  have hv0 : v 0 = 0 := by linear_combination -h0 / 2
  rcases sq_eq_self_zero_or_one (by linear_combination h2 / 2 : v 2 * v 2 = v 2) with hv2 | hv2
  · have hv1 : v 1 = 0 := by rw [hv2] at h1; linear_combination -h1 / 2
    exfalso; apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  · have hv1 : v 1 = 0 := by rw [hv2] at h1; linear_combination -h1
    ext i; fin_cases i <;> simp [hv0, hv1, hv2]

private theorem n21_e3_fixed {v : Fin 3 → ℂ} (hv : v ≠ 0) (hvv : mulN21 v v = -v) :
    v = ![0, 0, 1] := by
  have h0 : v 1 * v 2 + v 2 * v 1 = -v 0 := by simpa [mulN21] using congr_fun hvv 0
  have h1 : v 2 * v 1 = -v 1 := by simpa [mulN21] using congr_fun hvv 1
  have h2 : -(v 2 * v 2) = -v 2 := by simpa [mulN21] using congr_fun hvv 2
  rcases sq_eq_self_zero_or_one (by linear_combination -h2 : v 2 * v 2 = v 2) with hv2 | hv2
  · have hv1 : v 1 = 0 := by rw [hv2] at h1; linear_combination h1
    have hv0 : v 0 = 0 := by rw [hv2] at h0; linear_combination h0
    exfalso; apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  · have hv1 : v 1 = 0 := by rw [hv2] at h1; linear_combination h1 / 2
    have hv0 : v 0 = 0 := by rw [hv1, hv2] at h0; linear_combination h0
    ext i; fin_cases i <;> simp [hv0, hv1, hv2]

private theorem n44_e3_fixed {v : Fin 3 → ℂ} (hv : v ≠ 0) (hvv : mulN44 v v = (-2 : ℂ) • v) :
    v = ![0, 0, 1] := by
  have h0 : v 1 * v 1 = -2 * v 0 := by simpa [mulN44] using congr_fun hvv 0
  have h1 : -2 * v 1 * v 2 - v 2 * v 1 = -2 * v 1 := by simpa [mulN44] using congr_fun hvv 1
  have h2 : -2 * v 2 * v 2 = -2 * v 2 := by simpa [mulN44] using congr_fun hvv 2
  rcases sq_eq_self_zero_or_one (by linear_combination -h2 / 2 : v 2 * v 2 = v 2) with hv2 | hv2
  · have hv1 : v 1 = 0 := by rw [hv2] at h1; linear_combination h1 / 2
    have hv0 : v 0 = 0 := by rw [hv1] at h0; linear_combination h0 / 2
    exfalso; apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  · have hv1 : v 1 = 0 := by rw [hv2] at h1; linear_combination -h1
    have hv0 : v 0 = 0 := by rw [hv1] at h0; linear_combination h0 / 2
    ext i; fin_cases i <;> simp [hv0, hv1, hv2]

private theorem n20_rigid {α d α' d' : ℂˣ}
    (e : GenHessianPreLieEquiv
      (Model3D.n20 α d).mul (Model3D.n20 α d).u (Model3D.n20 α d).gamma
      (Model3D.n20 α' d').mul (Model3D.n20 α' d').u (Model3D.n20 α' d').gamma) :
    α = α' ∧ d = d' := by
  let φ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := e.toLinearEquiv
  let v := φ ![0, 0, 1]
  let w := φ ![0, 1, 0]
  have hu1 : (Model3D.n20 α d).u = (-((α : ℂ) * (d : ℂ))⁻¹) • (![1, 0, 0] : Fin 3 → ℂ) := by
    ext i; fin_cases i <;> simp
  have hu2 : (Model3D.n20 α' d').u = (-((α' : ℂ) * (d' : ℂ))⁻¹) • (![1, 0, 0] : Fin 3 → ℂ) := by
    ext i; fin_cases i <;> simp
  have hφ1 : φ ![1, 0, 0] = (((α : ℂ) * (d : ℂ)) / ((α' : ℂ) * (d' : ℂ))) • ![1, 0, 0] := by
    have hmap : φ (Model3D.n20 α d).u = (Model3D.n20 α' d').u := e.map_u'
    rw [hu1, hu2, map_smul] at hmap
    have hmul := congrArg (fun x => (-((α : ℂ) * (d : ℂ))) • x) hmap
    simp only [smul_smul] at hmul
    have hl : -((α : ℂ) * (d : ℂ)) * -((α : ℂ) * (d : ℂ))⁻¹ = 1 := by
      field_simp [α.ne_zero, d.ne_zero]
    have hr : -((α : ℂ) * (d : ℂ)) * -((α' : ℂ) * (d' : ℂ))⁻¹ =
        ((α : ℂ) * (d : ℂ)) / ((α' : ℂ) * (d' : ℂ)) := by
      field_simp [α'.ne_zero, d'.ne_zero]
    rw [hl, one_smul, hr] at hmul
    exact hmul
  have hvv : mulN20 v v = (2 : ℂ) • v := by
    change (Model3D.n20 α' d').mul (φ ![0, 0, 1]) (φ ![0, 0, 1]) = (2 : ℂ) • φ ![0, 0, 1]
    rw [← e.map_mul', ← map_smul]; congr 1; ext i; fin_cases i <;> simp
  have hwv : mulN20 w v = 0 := by
    change (Model3D.n20 α' d').mul (φ ![0, 1, 0]) (φ ![0, 0, 1]) = 0
    rw [← e.map_mul']
    have hz : (Model3D.n20 α d).mul ![0, 1, 0] ![0, 0, 1] = 0 := by ext i; fin_cases i <;> simp
    rw [hz, map_zero]
  have hv1 : v 1 = 0 := by
    by_contra hv1ne
    have hw2 : w 2 = 0 := by
      have h : w 2 * v 1 = 0 := by simpa [mulN20] using congr_fun hwv 1
      exact (mul_eq_zero.mp h).resolve_right hv1ne
    have hw1 : w 1 = 0 := by
      have h : w 1 * v 1 + 2 * w 2 * v 2 = 0 := by simpa [mulN20] using congr_fun hwv 2
      rw [hw2, mul_zero, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hv1ne
    have hk : ((α : ℂ) * (d : ℂ)) / ((α' : ℂ) * (d' : ℂ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero α.ne_zero d.ne_zero) (mul_ne_zero α'.ne_zero d'.ne_zero)
    have hweq : φ ![0, 1, 0] = φ ((w 0 / (((α : ℂ) * (d : ℂ)) / ((α' : ℂ) * (d' : ℂ)))) •
        ![1, 0, 0]) := by
      rw [map_smul, hφ1, smul_smul, div_mul_cancel₀ _ hk]
      ext i; fin_cases i <;> simp [w, hw1, hw2]
    have hinj := congr_fun (φ.injective hweq) 1
    simp at hinj
  have hv0 : v 0 = 0 := by
    have h : (0 : ℂ) = 2 * v 0 := by simpa [mulN20] using congr_fun hvv 0
    linear_combination -h / 2
  have hv2 : v 2 = 1 := by
    have h : v 1 * v 1 + 2 * v 2 * v 2 = 2 * v 2 := by simpa [mulN20] using congr_fun hvv 2
    rw [hv1, zero_mul, zero_add] at h
    rcases sq_eq_self_zero_or_one (by linear_combination h / 2 : v 2 * v 2 = v 2) with hz | h1
    · exfalso
      have hvzero : φ ![0, 0, 1] = φ 0 := by
        rw [map_zero]; ext i; fin_cases i <;> simp [v, hv0, hv1, hz]
      have hcontr := congr_fun (φ.injective hvzero) 2
      simp at hcontr
    · exact h1
  have hv_eq : v = ![0, 0, 1] := by ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  have hw2 : w 2 = 0 := by
    have h : w 1 * v 1 + 2 * w 2 * v 2 = 0 := by simpa [mulN20] using congr_fun hwv 2
    rw [hv1, hv2] at h; linear_combination h / 2
  have hvw : mulN20 v w = w := by
    change (Model3D.n20 α' d').mul (φ ![0, 0, 1]) (φ ![0, 1, 0]) = φ ![0, 1, 0]
    rw [← e.map_mul']; congr 1; ext i; fin_cases i <;> simp
  have hw0 : w 0 = 0 := by
    have h : (0 : ℂ) = w 0 := by simpa [mulN20] using congr_fun hvw 0
    exact h.symm
  have hww : mulN20 w w = v := by
    change (Model3D.n20 α' d').mul (φ ![0, 1, 0]) (φ ![0, 1, 0]) = φ ![0, 0, 1]
    rw [← e.map_mul']; congr 1; ext i; fin_cases i <;> simp
  have hw1sq : w 1 * w 1 = 1 := by
    have h : w 1 * w 1 + 2 * w 2 * w 2 = v 2 := by simpa [mulN20] using congr_fun hww 2
    rw [hw2, hv2] at h; linear_combination h
  have hd_eq : (d : ℂ) = (d' : ℂ) := by
    have hγ := e.map_gamma' ![0, 1, 0] ![0, 1, 0]
    change (Model3D.n20 α' d').gamma w w = (Model3D.n20 α d).gamma ![0, 1, 0] ![0, 1, 0] at hγ
    simp only [Model3D.gamma_n20_apply, hw0, hw2] at hγ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero, zero_add, mul_one] at hγ
    rw [mul_assoc, hw1sq, mul_one] at hγ
    exact hγ.symm
  have hα_eq : (α : ℂ) = (α' : ℂ) := by
    have hγ := e.map_gamma' ![0, 0, 1] ![0, 0, 1]
    change (Model3D.n20 α' d').gamma v v = (Model3D.n20 α d).gamma ![0, 0, 1] ![0, 0, 1] at hγ
    rw [hv_eq] at hγ
    simp only [Model3D.gamma_n20_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero,
      zero_add, mul_one] at hγ
    rw [hd_eq] at hγ
    exact inv_injective (by linear_combination -hγ : (α : ℂ)⁻¹ = (α' : ℂ)⁻¹)
  exact ⟨Units.ext hα_eq, Units.ext hd_eq⟩

private theorem map_ne_zero_of_ne_zero (f : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    {x : Fin 3 → ℂ} (hx : x ≠ 0) : f x ≠ 0 :=
  fun h0 => hx (f.injective (by rw [map_zero]; exact h0))

private theorem split_orth_of_equiv {u₁ u₂ : Fin 3 → ℂ} {γ₁ γ₂ : LinearMap.BilinForm ℂ (Fin 3 → ℂ)}
    (e : GenHessianPreLieEquiv mulSplit u₁ γ₁ mulSplit u₂ γ₂) :
    (e.toLinearEquiv ![1, 0, 0] = ![1, 0, 0] ∧ e.toLinearEquiv ![0, 1, 0] = ![0, 1, 0]) ∨
      (e.toLinearEquiv ![1, 0, 0] = ![0, 1, 0] ∧ e.toLinearEquiv ![0, 1, 0] = ![1, 0, 0]) := by
  refine split_orth_idemp
    (map_ne_zero_of_ne_zero e.toLinearEquiv fun h => by have := congr_fun h 0; simp at this)
    (map_ne_zero_of_ne_zero e.toLinearEquiv fun h => by have := congr_fun h 1; simp at this)
    (by rw [← e.map_mul']; congr 1; ext i; fin_cases i <;> simp [mulSplit])
    (by rw [← e.map_mul']; congr 1; ext i; fin_cases i <;> simp [mulSplit])
    (by
      rw [← e.map_mul']
      have hz : mulSplit ![1, 0, 0] ![0, 1, 0] = 0 := by ext i; fin_cases i <;> simp [mulSplit]
      rw [hz, map_zero])

private theorem n44_e3_of_equiv {u₁ u₂ : Fin 3 → ℂ} {γ₁ γ₂ : LinearMap.BilinForm ℂ (Fin 3 → ℂ)}
    (e : GenHessianPreLieEquiv mulN44 u₁ γ₁ mulN44 u₂ γ₂) :
    e.toLinearEquiv ![0, 0, 1] = ![0, 0, 1] := by
  refine n44_e3_fixed
    (map_ne_zero_of_ne_zero e.toLinearEquiv fun h => by have := congr_fun h 2; simp at this)
    (by rw [← e.map_mul', ← map_smul]; congr 1; ext i; fin_cases i <;> simp [mulN44])

/-- Any isomorphism between two models in `Model3D` implies `Model3D.ParamEq`. -/
theorem Model3D.paramEq_of_iso {m₁ m₂ : Model3D}
    (e : GenHessianPreLieEquiv m₁.mul m₁.u m₁.gamma m₂.mul m₂.u m₂.gamma) :
    m₁.ParamEq m₂ := by
  have htag : m₁.ctorTag = m₂.ctorTag := by
    rw [← invariantTag_model m₁, ← invariantTag_model m₂]
    exact invariantTag_eq_of_equiv e
  cases m₁ <;> cases m₂
  all_goals try (exfalso; simp [Model3D.ctorTag] at htag; done)
  case a33.a33 κ κ' =>
    have hγ := e.map_gamma' (Model3D.a33 κ).u (Model3D.a33 κ).u
    rw [e.map_u'] at hγ; simp at hγ; simp [Model3D.ParamEq, Units.ext hγ.symm]
  case a34.a34 κ κ' =>
    have hγ := e.map_gamma' (Model3D.a34 κ).u (Model3D.a34 κ).u
    rw [e.map_u'] at hγ; simp at hγ; simp [Model3D.ParamEq, Units.ext hγ.symm]
  case dualNumI.dualNumI α α' =>
    have he1 : e.toLinearEquiv ![1, 0, 0] = ![1, 0, 0] := dualNum_idemp_eq
      (map_ne_zero_of_ne_zero e.toLinearEquiv fun h => by have := congr_fun h 0; simp at this)
      (by change (Model3D.dualNumI α').mul _ _ = _; rw [← e.map_mul']; congr 1
          ext i; fin_cases i <;> simp)
    have hγ := e.map_gamma' ![1, 0, 0] ![1, 0, 0]
    rw [he1] at hγ; simp at hγ; simp [Model3D.ParamEq, hγ.symm]
  case dualNumII.dualNumII c f c' f' =>
    have hf : f = f' := by
      have hγ := e.map_gamma' (Model3D.dualNumII c f).u (Model3D.dualNumII c f).u
      rw [e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
    have he1 : e.toLinearEquiv ![1, 0, 0] = ![1, 0, 0] := dualNum_idemp_eq
      (map_ne_zero_of_ne_zero e.toLinearEquiv fun h => by have := congr_fun h 0; simp at this)
      (by change (Model3D.dualNumII c' f').mul _ _ = _; rw [← e.map_mul']; congr 1
          ext i; fin_cases i <;> simp)
    have hc : c = c' := by
      have hγ := e.map_gamma' ![1, 0, 0] (Model3D.dualNumII c f).u
      rw [he1, e.map_u'] at hγ; simp at hγ; exact hγ.symm
    simp [Model3D.ParamEq, hc, hf]
  case splitIso.splitIso α β α' β' =>
    rcases split_orth_of_equiv e with ⟨he1, he2⟩ | ⟨he1, _⟩
    · have hα : α = α' := by
        have hγ := e.map_gamma' ![1, 0, 0] ![1, 0, 0]
        rw [he1] at hγ; simp at hγ; exact hγ.symm
      have hβ : β = β' := by
        have hγ := e.map_gamma' ![1, 0, 0] ![0, 1, 0]
        rw [he1, he2] at hγ; simp at hγ; exact Units.ext hγ.symm
      simp [Model3D.ParamEq, hα, hβ]
    · exfalso
      have hγ := e.map_gamma' ![1, 0, 0] (Model3D.splitIso α β).u
      rw [he1, e.map_u'] at hγ; simp at hγ
  case splitNonIso.splitNonIso c d f c' d' f' =>
    have hf : f = f' := by
      have hγ := e.map_gamma' (Model3D.splitNonIso c d f).u (Model3D.splitNonIso c d f).u
      rw [e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
    rw [Model3D.paramEq_splitNonIso_iff]
    rcases split_orth_of_equiv e with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · left
      have hc : c = c' := by
        have hγ := e.map_gamma' ![1, 0, 0] (Model3D.splitNonIso c d f).u
        rw [he1, e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
      have hd : d = d' := by
        have hγ := e.map_gamma' ![0, 1, 0] (Model3D.splitNonIso c d f).u
        rw [he2, e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
      exact ⟨hc, hd, hf⟩
    · right
      have hc : c = d' := by
        have hγ := e.map_gamma' ![1, 0, 0] (Model3D.splitNonIso c d f).u
        rw [he1, e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
      have hd : d = c' := by
        have hγ := e.map_gamma' ![0, 1, 0] (Model3D.splitNonIso c d f).u
        rw [he2, e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
      exact ⟨hc, hd, hf⟩
  case cPlusA22I.cPlusA22I α c α' c' =>
    have he1 : e.toLinearEquiv ![1, 0, 0] = ![1, 0, 0] := cPlusA22_idemp_eq
      (map_ne_zero_of_ne_zero e.toLinearEquiv fun h => by have := congr_fun h 0; simp at this)
      (by change (Model3D.cPlusA22I α' c').mul _ _ = _; rw [← e.map_mul']; congr 1
          ext i; fin_cases i <;> simp)
    have hα : α = α' := by
      have hγ := e.map_gamma' ![1, 0, 0] ![1, 0, 0]
      rw [he1] at hγ; simp at hγ; exact Units.ext hγ.symm
    have hc : c = c' := by
      have hγ := e.map_gamma' ![1, 0, 0] (Model3D.cPlusA22I α c).u
      rw [he1, e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
    simp [Model3D.ParamEq, hα, hc]
  case cPlusA22II.cPlusA22II f f' =>
    have hγ := e.map_gamma' (Model3D.cPlusA22II f).u (Model3D.cPlusA22II f).u
    rw [e.map_u'] at hγ; simp at hγ; simp [Model3D.ParamEq, hγ.symm]
  case n1.n1 κ κ' =>
    have he3 : e.toLinearEquiv ![0, 0, 1] = ![0, 0, 1] := n1_e3_fixed
      (map_ne_zero_of_ne_zero e.toLinearEquiv fun h => by have := congr_fun h 2; simp at this)
      (by change (Model3D.n1 κ').mul _ _ = _; rw [← e.map_mul', ← map_smul]; congr 1
          ext i; fin_cases i <;> simp)
    have hγ := e.map_gamma' ![0, 0, 1] ![0, 0, 1]
    rw [he3] at hγ; simp at hγ; simp [Model3D.ParamEq, hγ.symm]
  case n20.n20 α d α' d' =>
    rcases n20_rigid e with ⟨hα, hd⟩
    simp [Model3D.ParamEq, hα, hd]
  case n21.n21 α β α' β' =>
    have hα : α = α' := by
      have hγ := e.map_gamma' (Model3D.n21 α β).u (Model3D.n21 α β).u
      rw [e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
    have he3 : e.toLinearEquiv ![0, 0, 1] = ![0, 0, 1] := n21_e3_fixed
      (map_ne_zero_of_ne_zero e.toLinearEquiv fun h => by have := congr_fun h 2; simp at this)
      (by change (Model3D.n21 α' β').mul _ _ = _; rw [← e.map_mul', ← map_neg]; congr 1
          ext i; fin_cases i <;> simp)
    have hβ : β = β' := by
      have hγ := e.map_gamma' (Model3D.n21 α β).u ![0, 0, 1]
      rw [e.map_u', he3] at hγ; simp at hγ; exact hγ.symm
    simp [Model3D.ParamEq, hα, hβ]
  case n44NonIso.n44NonIso α β α' β' =>
    have hα : α = α' := by
      have hγ := e.map_gamma' (Model3D.n44NonIso α β).u (Model3D.n44NonIso α β).u
      rw [e.map_u'] at hγ; simp at hγ; exact Units.ext hγ.symm
    have he3 : e.toLinearEquiv ![0, 0, 1] = ![0, 0, 1] := n44_e3_of_equiv e
    have hβ : β = β' := by
      have hγ := e.map_gamma' (Model3D.n44NonIso α β).u ![0, 0, 1]
      rw [e.map_u', he3] at hγ; simp at hγ; exact Units.ext hγ.symm
    simp [Model3D.ParamEq, hα, hβ]
  case n44Iso.n44Iso κ κ' =>
    have he3 : e.toLinearEquiv ![0, 0, 1] = ![0, 0, 1] := n44_e3_of_equiv e
    have hγ := e.map_gamma' ![0, 0, 1] ![0, 0, 1]
    rw [he3] at hγ; simp at hγ; simp [Model3D.ParamEq, hγ.symm]

/-- Irredundancy and parameter completeness for the 13 explicit families of Theorem 4.7
(`thm:classification-3d-GHLSA`): two models are isomorphic if and only if they satisfy
`Model3D.ParamEq`. -/
theorem model3D_iso_iff (m₁ m₂ : Model3D) :
    Nonempty (GenHessianPreLieEquiv m₁.mul m₁.u m₁.gamma m₂.mul m₂.u m₂.gamma) ↔
      m₁.ParamEq m₂ :=
  ⟨fun ⟨e⟩ => Model3D.paramEq_of_iso e, Model3D.iso_of_paramEq⟩

end Papers.arxiv_2606_04041
