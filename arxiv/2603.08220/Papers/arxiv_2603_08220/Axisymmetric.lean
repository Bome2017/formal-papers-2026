module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Pretti, Robert E. Bird, William M.
   Coombs, Charles E. Augarde, "Caveats on formulating finite elasto-plasticity in curvilinear
   coordinates", arXiv:2603.08220 (v1), https://arxiv.org/abs/2603.08220. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Papers.arxiv_2603_08220.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axisymmetric 2π Reduction, Weighted Sobolev Space, FEM Discretisation & Workflows

Section 5 (5.1–5.5, Algorithms 1–2) and Appendix C of Pretti, Bird, Coombs, and Augarde
(`arXiv:2603.08220v1`), using standard Lean axioms (`MainArxiv.tex` lines 1358–1598, 2085–2308,
3791–3920).
-/

public section
namespace Papers.arxiv_2603_08220
open Matrix MeasureTheory Set PaperLib
open scoped Real InnerProductSpace

section PrivateHelpers
private theorem ax_fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by intro i; fin_cases i <;> assumption
private theorem ax_mat3_ext {A B : Matrix (Fin 3) (Fin 3) ℝ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1)
    (h12 : A 1 2 = B 1 2) (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) :
    A = B := by ext i j; fin_cases i <;> fin_cases j <;> assumption
private theorem ax_coord_diff (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
private theorem ax_pd_cos {f : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) : Curvilinear.partialDeriv i
      (fun y ↦ Real.cos (f y)) x = -Real.sin (f x) * Curvilinear.partialDeriv i f x := by
  simp only [Curvilinear.partialDeriv_eq_fderiv, fderiv_cos hf, smul_apply, smul_eq_mul]
private theorem ax_pd_sin {f : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) : Curvilinear.partialDeriv i
      (fun y ↦ Real.sin (f y)) x = Real.cos (f x) * Curvilinear.partialDeriv i f x := by
  simp only [Curvilinear.partialDeriv_eq_fderiv, fderiv_sin hf, smul_apply, smul_eq_mul]
private theorem ax_pd_zero {U : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ} (h : ∀ y, U 1 y = 0)
    (x : EuclideanSpace ℝ (Fin 3)) (B : Fin 3) : Curvilinear.partialDeriv B (U 1) x = 0 := by
  rw [show U 1 = fun _ ↦ (0 : ℝ) from funext h, Curvilinear.partialDeriv_const]
private theorem ax_diag3_inv {d₀ d₁ d₂ : ℝ} (h0 : d₀ ≠ 0) (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    (Matrix.diagonal ![d₀, d₁, d₂])⁻¹ = Matrix.diagonal ![d₀⁻¹, d₁⁻¹, d₂⁻¹] := by
  apply Matrix.inv_eq_right_inv
  apply ax_mat3_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2]
private theorem ax_diag_eq_of (d₀ d₁ d₂ : ℝ) :
    Matrix.diagonal ![d₀, d₁, d₂] = Matrix.of ![![d₀, 0, 0], ![0, d₁, 0], ![0, 0, d₂]] := by
  apply ax_mat3_ext <;> simp
private theorem ax_sparse_mul (a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℝ) :
    Matrix.of ![![a₁, 0, b₁], ![0, c₁, 0], ![d₁, 0, e₁]] *
      Matrix.of ![![a₂, 0, b₂], ![0, c₂, 0], ![d₂, 0, e₂]] =
      Matrix.of ![![a₁ * a₂ + b₁ * d₂, 0, a₁ * b₂ + b₁ * e₂], ![0, c₁ * c₂, 0],
        ![d₁ * a₂ + e₁ * d₂, 0, d₁ * b₂ + e₁ * e₂]] := by
  apply ax_mat3_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
private theorem ax_one_add_sparse (a b c d e : ℝ) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of ![![a, 0, b], ![0, c, 0], ![d, 0, e]] =
      Matrix.of ![![1 + a, 0, b], ![0, 1 + c, 0], ![d, 0, 1 + e]] := by
  apply ax_mat3_ext <;> simp
private theorem ax_one_sub_sparse (a b c d e : ℝ) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.of ![![a, 0, b], ![0, c, 0], ![d, 0, e]] =
      Matrix.of ![![1 - a, 0, -b], ![0, 1 - c, 0], ![-d, 0, 1 - e]] := by
  apply ax_mat3_ext <;> simp
private theorem ax_jacobianMatrix_cylindrical (x : EuclideanSpace ℝ (Fin 3)) :
    Curvilinear.jacobianMatrix cylindricalToCartesian x = Matrix.of ![![Real.cos (x 1),
      -x 0 * Real.sin (x 1), 0], ![Real.sin (x 1), x 0 * Real.cos (x 1), 0], ![0, 0, 1]] := by
  have d0 := ax_coord_diff 0 x; have d1 := ax_coord_diff 1 x
  ext i j; rw [Curvilinear.jacobianMatrix_apply, Matrix.of_apply]; revert i j
  refine ax_fin3_forall ?_ ?_ ?_ <;> refine ax_fin3_forall ?_ ?_ ?_
  all_goals simp only [cylindricalToCartesian_zero, cylindricalToCartesian_one,
    cylindricalToCartesian_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | (rw [Curvilinear.partialDeriv_mul d0 d1.cos, ax_pd_cos d1, Curvilinear.partialDeriv_coord,
        Curvilinear.partialDeriv_coord]; simp)
    | (rw [Curvilinear.partialDeriv_mul d0 d1.sin, ax_pd_sin d1, Curvilinear.partialDeriv_coord,
        Curvilinear.partialDeriv_coord]; simp)
    | (rw [Curvilinear.partialDeriv_coord]; simp)
private theorem ax_jacobianMatrix_cylindrical_inv {x : EuclideanSpace ℝ (Fin 3)} (hR : x 0 ≠ 0) :
    (Curvilinear.jacobianMatrix cylindricalToCartesian x)⁻¹ = Matrix.of ![![Real.cos (x 1),
      Real.sin (x 1), 0], ![-Real.sin (x 1) / x 0, Real.cos (x 1) / x 0, 0], ![0, 0, 1]] := by
  rw [ax_jacobianMatrix_cylindrical]; apply Matrix.inv_eq_right_inv
  apply ax_mat3_ext <;> simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
    zero_add, mul_one, neg_mul]
  all_goals (field_simp [hR]; nlinarith [Real.cos_sq_add_sin_sq (x 1)])
private theorem ax_partialDeriv_cylindrical_jacobian (x : EuclideanSpace ℝ (Fin 3))
    (J A B : Fin 3) : Curvilinear.partialDeriv B (fun y ↦
      Curvilinear.jacobianMatrix cylindricalToCartesian y J A) x = if J = 0 ∧ A = 0 ∧ B = 1
    then -Real.sin (x 1) else if J = 0 ∧ A = 1 ∧ B = 0 then -Real.sin (x 1) else if J = 0 ∧
    A = 1 ∧ B = 1 then -x 0 * Real.cos (x 1) else if J = 1 ∧ A = 0 ∧ B = 1 then Real.cos (x 1)
    else if J = 1 ∧ A = 1 ∧ B = 0 then Real.cos (x 1) else if J = 1 ∧ A = 1 ∧ B = 1 then
    -x 0 * Real.sin (x 1) else 0 := by
  have d0 := ax_coord_diff 0 x; have d1 := ax_coord_diff 1 x
  simp_rw [ax_jacobianMatrix_cylindrical]; revert J A B
  refine ax_fin3_forall ?_ ?_ ?_ <;> refine ax_fin3_forall ?_ ?_ ?_ <;>
    refine ax_fin3_forall ?_ ?_ ?_
  all_goals simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | (rw [ax_pd_cos d1, Curvilinear.partialDeriv_coord]; simp)
    | (rw [Curvilinear.partialDeriv_mul d0.fun_neg d1.sin, Curvilinear.partialDeriv_neg,
        ax_pd_sin d1, Curvilinear.partialDeriv_coord, Curvilinear.partialDeriv_coord]; simp)
    | (rw [ax_pd_sin d1, Curvilinear.partialDeriv_coord]; simp)
    | (rw [Curvilinear.partialDeriv_mul d0 d1.cos, ax_pd_cos d1, Curvilinear.partialDeriv_coord,
        Curvilinear.partialDeriv_coord]; simp)
    | (rw [Curvilinear.partialDeriv_const]; simp)
private theorem ax_christoffel_cylindrical {x : EuclideanSpace ℝ (Fin 3)} (hR : x 0 ≠ 0)
    (C A B : Fin 3) : christoffelSymbol cylindricalToCartesian x C A B =
      if C = 1 ∧ ((A = 0 ∧ B = 1) ∨ (A = 1 ∧ B = 0)) then (x 0)⁻¹
      else if C = 0 ∧ A = 1 ∧ B = 1 then -x 0 else 0 := by
  rw [christoffelSymbol_def, ax_jacobianMatrix_cylindrical_inv hR, Fin.sum_univ_three]
  simp_rw [ax_partialDeriv_cylindrical_jacobian]; revert C A B
  refine ax_fin3_forall ?_ ?_ ?_ <;> refine ax_fin3_forall ?_ ?_ ?_ <;>
    refine ax_fin3_forall ?_ ?_ ?_ <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_ne_one,
      one_ne_zero, Fin.reduceEq, and_false, and_true, false_or, or_false, ↓reduceIte, mul_zero,
      add_zero, mul_neg, neg_mul]
  all_goals (field_simp [hR]; nlinarith [Real.cos_sq_add_sin_sq (x 1)])
private theorem ax_christoffel_contract_twoPoint {xₜ x₀ : EuclideanSpace ℝ (Fin 3)}
    (hxₜ : xₜ 0 ≠ 0) (M : Matrix (Fin 3) (Fin 3) ℝ) {W : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hW1 : W 1 x₀ = 0) (a B : Fin 3) : ∑ b : Fin 3, ∑ c : Fin 3,
      christoffelSymbol cylindricalToCartesian xₜ a b c * M c B * W b x₀ =
      if a = 1 then M 1 B * W 0 x₀ / xₜ 0 else 0 := by
  rw [Fin.sum_univ_three]; simp only [Fin.sum_univ_three, ax_christoffel_cylindrical hxₜ, hW1]
  fin_cases a <;> simp [div_eq_mul_inv, mul_comm, mul_assoc]
private theorem ax_christoffel_contract_vec {x : EuclideanSpace ℝ (Fin 3)} (hx0 : x 0 ≠ 0)
    {W : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ} (hW1 : W 1 x = 0) (A B : Fin 3) :
    ∑ C : Fin 3, christoffelSymbol cylindricalToCartesian x A B C * W C x =
      if A = 1 ∧ B = 1 then W 0 x / x 0 else 0 := by
  rw [Fin.sum_univ_three]; simp only [ax_christoffel_cylindrical hx0, hW1]
  fin_cases A <;> fin_cases B <;> simp [div_eq_mul_inv, mul_comm]
end PrivateHelpers

/-! ### Appendix C: Axisymmetric Cylindrical Particularisations -/
section AppendixC

/-- Axisymmetric two-point shifter `S^{ax} = diag(1, R / r, 1)` (`eq:axisymmetric_shifter`). -/
noncomputable def axShifter (R r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, R / r, 1]
theorem axShifter_def (R r : ℝ) : axShifter R r = Matrix.diagonal ![1, R / r, 1] := by rfl
@[simp, grind =] theorem axShifter_apply (R r : ℝ) (i j : Fin 3) :
    axShifter R r i j = Matrix.diagonal ![1, R / r, 1] i j := by rfl
private theorem ax_shifter_eq (R r : ℝ) :
    axShifter R r = Matrix.of ![![1, 0, 0], ![0, R / r, 0], ![0, 0, 1]] := by
  rw [axShifter_def, ax_diag_eq_of]

/-- Axisymmetric deformation gradient matrix `X^{ax}` (Appendix C, Eq. (3858)). -/
def axDefGrad (dUr_dR dUr_dZ dUz_dR dUz_dZ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 + dUr_dR, 0, dUr_dZ], ![0, 1, 0], ![dUz_dR, 0, 1 + dUz_dZ]]
theorem axDefGrad_def (a b c d : ℝ) :
    axDefGrad a b c d = Matrix.of ![![1 + a, 0, b], ![0, 1, 0], ![c, 0, 1 + d]] := by rfl
@[simp, grind =] theorem axDefGrad_apply (a b c d : ℝ) (i j : Fin 3) : axDefGrad a b c d i j =
    (![![1 + a, 0, b], ![0, 1, 0], ![c, 0, 1 + d]] : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- Axisymmetric spatial covariant gradient `grad(w^{ax})` (Appendix C, Eq. (3896)). -/
noncomputable def axGradSpatial (dwr_dr dwr_dz dwz_dr dwz_dz wr r : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![dwr_dr, 0, dwr_dz], ![0, wr / r, 0], ![dwz_dr, 0, dwz_dz]]
theorem axGradSpatial_def (a b c d wr r : ℝ) :
    axGradSpatial a b c d wr r = Matrix.of ![![a, 0, b], ![0, wr / r, 0], ![c, 0, d]] := by rfl
@[simp, grind =] theorem axGradSpatial_apply (a b c d wr r : ℝ) (i j : Fin 3) :
    axGradSpatial a b c d wr r i j =
      (![![a, 0, b], ![0, wr / r, 0], ![c, 0, d]] : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- Axisymmetric material two-point gradient `Grad(W^{ax})` (Appendix C, Eq. (3911)). -/
noncomputable def axGradMaterial (dWr_dR dWr_dZ dWz_dR dWz_dZ Wr r : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![dWr_dR, 0, dWr_dZ], ![0, Wr / r, 0], ![dWz_dR, 0, dWz_dZ]]
theorem axGradMaterial_def (a b c d Wr r : ℝ) :
    axGradMaterial a b c d Wr r = Matrix.of ![![a, 0, b], ![0, Wr / r, 0], ![c, 0, d]] := by rfl
@[simp, grind =] theorem axGradMaterial_apply (a b c d Wr r : ℝ) (i j : Fin 3) :
    axGradMaterial a b c d Wr r i j =
      (![![a, 0, b], ![0, Wr / r, 0], ![c, 0, d]] : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- Cylindrical metric matrix at `(R, θ, Z)` equals `diag(1, R², 1)` (Eq. (3799)). -/
theorem axMetric_cylindrical_eq (R θ Z : ℝ) : metricMatrix cylindricalToCartesian
    (WithLp.toLp 2 ![R, θ, Z]) = Matrix.diagonal ![1, R ^ 2, 1] := by
  rw [metricMatrix_def, ax_jacobianMatrix_cylindrical]
  apply ax_mat3_ext <;> simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, Fin.reduceEq,
    ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_mul]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Cylindrical shifter between coaxial `(R, θ, Z)` and `(r, θ, z)` is `axShifter R r`. -/
theorem axShifter_cylindrical_eq {R r : ℝ} (θ z Z : ℝ) (hr : 0 < r) :
    shifterMatrix cylindricalToCartesian cylindricalToCartesian (WithLp.toLp 2 ![r, θ, z])
      (WithLp.toLp 2 ![R, θ, Z]) = axShifter R r := by
  rw [shifterMatrix_def, ax_jacobianMatrix_cylindrical_inv (by simpa using hr.ne'),
    ax_jacobianMatrix_cylindrical, axShifter_def]
  apply ax_mat3_ext <;> simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
    zero_add, mul_one, neg_mul]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · field_simp [hr.ne']; ring
  · field_simp [hr.ne']; linear_combination R * Real.cos_sq_add_sin_sq θ

/-- Evaluating `S_{t←0} * (1 + Grad U)` for axisymmetric `U` yields `axDefGrad` (Eq. (3858)). -/
theorem axDefGrad_from_displacement {R r θ z Z : ℝ} {U : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hr : 0 < r) (hr_eq : r = R + U 0 (WithLp.toLp 2 ![R, θ, Z]))
    (hU1 : ∀ y, U 1 y = 0) (hU0_th : Curvilinear.partialDeriv 1 (U 0) (WithLp.toLp 2 ![R, θ, Z])
      = 0) (hU2_th : Curvilinear.partialDeriv 1 (U 2) (WithLp.toLp 2 ![R, θ, Z]) = 0) :
    shifterMatrix cylindricalToCartesian cylindricalToCartesian (WithLp.toLp 2 ![r, θ, z])
        (WithLp.toLp 2 ![R, θ, Z]) * (1 + covariantDerivVec cylindricalToCartesian U
        (WithLp.toLp 2 ![R, θ, Z])) = axDefGrad
      (Curvilinear.partialDeriv 0 (U 0) (WithLp.toLp 2 ![R, θ, Z]))
      (Curvilinear.partialDeriv 2 (U 0) (WithLp.toLp 2 ![R, θ, Z]))
      (Curvilinear.partialDeriv 0 (U 2) (WithLp.toLp 2 ![R, θ, Z]))
      (Curvilinear.partialDeriv 2 (U 2) (WithLp.toLp 2 ![R, θ, Z])) := by
  have hx₀0 : (WithLp.toLp 2 ![R, θ, Z] : EuclideanSpace ℝ (Fin 3)) 0 = R := rfl
  rw [axShifter_cylindrical_eq θ z Z hr, axShifter_def, axDefGrad_def]
  apply ax_mat3_ext <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    covariantDerivVec_apply, Fin.sum_univ_three, ax_christoffel_contract_vec (hx₀0 ▸ hR.ne')
    (hU1 _), Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_ne_one,
    one_ne_zero, Fin.reduceEq, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero,
    zero_add, one_mul, ax_pd_zero hU1, hU0_th, hU2_th]
  field_simp [hR.ne', hr.ne']; exact hr_eq.symm

/-- Metric-adjoint transpose `(X^{ax})ᵀ = G₀⁻¹ * Xᵀ * Gₜ` (Appendix C, Eq. (3871)). -/
theorem axMetricAdjoint_eq {R : ℝ} (hR : R ≠ 0) (r a b c d : ℝ) :
    metricAdjoint (Matrix.diagonal ![1, R ^ 2, 1]) (Matrix.diagonal ![1, r ^ 2, 1])
      (axDefGrad a b c d) =
      Matrix.of ![![1 + a, 0, c], ![0, (r / R) ^ 2, 0], ![b, 0, 1 + d]] := by
  rw [metricAdjoint_def, ax_diag3_inv one_ne_zero (pow_ne_zero 2 hR) one_ne_zero, axDefGrad_def,
    show (Matrix.of ![![1 + a, 0, b], ![0, 1, 0], ![c, 0, 1 + d]] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      Matrix.of ![![1 + a, 0, c], ![0, 1, 0], ![b, 0, 1 + d]] from by apply ax_mat3_ext <;> rfl,
    ax_diag_eq_of, ax_diag_eq_of, ax_sparse_mul, ax_sparse_mul]
  apply ax_mat3_ext <;> simp; field_simp [hR]

/-- Axisymmetric volume Jacobian `J^{ax} = det(X^{ax}) * (r / R)` (Appendix C, Eq. (3886)). -/
theorem axJacobian_eq {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (X_ax : Matrix (Fin 3) (Fin 3) ℝ) :
    curvilinearJacobian (Matrix.diagonal ![1, R ^ 2, 1]) (Matrix.diagonal ![1, r ^ 2, 1]) X_ax =
      X_ax.det * (r / R) := by
  rw [curvilinearJacobian_def, Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_three,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul, mul_one, Real.sqrt_sq hR.le, Real.sqrt_sq hr.le]

/-- Spatial covariant gradient `grad(w)` of axisymmetric `w` equals `axGradSpatial` (3896). -/
theorem axGradSpatial_eq {r θ z : ℝ} (hr : 0 < r) {w : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw1 : ∀ y, w 1 y = 0) (hw0_th : Curvilinear.partialDeriv 1 (w 0) (WithLp.toLp 2 ![r, θ, z])
      = 0) (hw2_th : Curvilinear.partialDeriv 1 (w 2) (WithLp.toLp 2 ![r, θ, z]) = 0) :
    covariantDerivVec cylindricalToCartesian w (WithLp.toLp 2 ![r, θ, z]) = axGradSpatial
      (Curvilinear.partialDeriv 0 (w 0) (WithLp.toLp 2 ![r, θ, z]))
      (Curvilinear.partialDeriv 2 (w 0) (WithLp.toLp 2 ![r, θ, z]))
      (Curvilinear.partialDeriv 0 (w 2) (WithLp.toLp 2 ![r, θ, z]))
      (Curvilinear.partialDeriv 2 (w 2) (WithLp.toLp 2 ![r, θ, z]))
      (w 0 (WithLp.toLp 2 ![r, θ, z])) r := by
  have hxₜ0 : (WithLp.toLp 2 ![r, θ, z] : EuclideanSpace ℝ (Fin 3)) 0 = r := rfl
  rw [axGradSpatial_def]; apply ax_mat3_ext <;>
    simp only [covariantDerivVec_apply, ax_christoffel_contract_vec (hxₜ0 ▸ hr.ne') (hw1 _),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_ne_one, Fin.reduceEq, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, ax_pd_zero hw1, hw0_th, hw2_th]

/-- Material two-point covariant gradient `Grad(W)` equals `axGradMaterial` (Eq. (3911)). -/
theorem axGradMaterial_eq {R r θ z Z dUr_dR dUr_dZ dUz_dR dUz_dZ : ℝ} (hr : 0 < r)
    {xₜOf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {X : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {W : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ} (hxₜ : xₜOf (WithLp.toLp 2 ![R, θ, Z]) =
      WithLp.toLp 2 ![r, θ, z]) (hX : X (WithLp.toLp 2 ![R, θ, Z]) =
      axDefGrad dUr_dR dUr_dZ dUz_dR dUz_dZ) (hW1 : ∀ y, W 1 y = 0)
    (hW0_th : Curvilinear.partialDeriv 1 (W 0) (WithLp.toLp 2 ![R, θ, Z]) = 0)
    (hW2_th : Curvilinear.partialDeriv 1 (W 2) (WithLp.toLp 2 ![R, θ, Z]) = 0) :
    twoPointCovariantGrad cylindricalToCartesian xₜOf X W (WithLp.toLp 2 ![R, θ, Z]) =
      axGradMaterial (Curvilinear.partialDeriv 0 (W 0) (WithLp.toLp 2 ![R, θ, Z]))
        (Curvilinear.partialDeriv 2 (W 0) (WithLp.toLp 2 ![R, θ, Z]))
        (Curvilinear.partialDeriv 0 (W 2) (WithLp.toLp 2 ![R, θ, Z]))
        (Curvilinear.partialDeriv 2 (W 2) (WithLp.toLp 2 ![R, θ, Z]))
        (W 0 (WithLp.toLp 2 ![R, θ, Z])) r := by
  have hxₜ0 : (xₜOf (WithLp.toLp 2 ![R, θ, Z])) 0 = r := by rw [hxₜ]; rfl
  ext i j; rw [twoPointCovariantGrad_apply, ax_christoffel_contract_twoPoint (hxₜ0 ▸ hr.ne')
    (X _) (hW1 _), hxₜ0, hX, axGradMaterial_apply]; simp_rw [axDefGrad_apply]; revert i j
  refine ax_fin3_forall ?_ ?_ ?_ <;> refine ax_fin3_forall ?_ ?_ ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_ne_one, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_div,
      add_zero, zero_add, ax_pd_zero hW1, hW0_th, hW2_th]

end AppendixC

/-! ### Section 5.1–5.2: Axisymmetric 2π Integral Reduction and Weak Forms -/
section AxisymmetricIntegration

/-- Three-dimensional domain of revolution of an `RZ`-section `Ω_ax` around the `Z`-axis. -/
def revolveDomain (Ω_ax : Set (ℝ × ℝ)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (Real.sqrt (p 0 ^ 2 + p 1 ^ 2), p 2) ∈ Ω_ax ∧ ¬(p 0 = 0 ∧ p 1 = 0)}
theorem revolveDomain_def (Ω_ax : Set (ℝ × ℝ)) : revolveDomain Ω_ax =
    {p | (Real.sqrt (p 0 ^ 2 + p 1 ^ 2), p 2) ∈ Ω_ax ∧ ¬(p 0 = 0 ∧ p 1 = 0)} := by rfl
@[simp, grind =] theorem mem_revolveDomain_iff (Ω_ax : Set (ℝ × ℝ))
    (p : EuclideanSpace ℝ (Fin 3)) : p ∈ revolveDomain Ω_ax ↔
      (Real.sqrt (p 0 ^ 2 + p 1 ^ 2), p 2) ∈ Ω_ax ∧ ¬(p 0 = 0 ∧ p 1 = 0) := by rfl

/-- The revolution of a measurable `RZ`-section `Ω_ax` is measurable in `ℝ³`. -/
theorem measurableSet_revolveDomain {Ω_ax : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω_ax) :
    MeasurableSet (revolveDomain Ω_ax) :=
  (hΩ.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦
    (Real.sqrt (p 0 ^ 2 + p 1 ^ 2), p 2)).measurable).inter ((isClosed_eq (by fun_prop)
      continuous_const).inter (isClosed_eq (by fun_prop)
      continuous_const)).isOpen_compl.measurableSet

private noncomputable def euclid3ToProd : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ where
  toFun p := ((p 0, p 1), p 2); invFun w := WithLp.toLp 2 ![w.1.1, w.1.2, w.2]
  left_inv _ := PiLp.ext (ax_fin3_forall rfl rfl rfl); right_inv _ := rfl
  measurable_toFun := let hm := WithLp.measurable_ofLp 2 (Fin 3 → ℝ)
    ((measurable_pi_apply 0 |>.comp hm).prodMk (measurable_pi_apply 1 |>.comp hm)).prodMk
      (measurable_pi_apply 2 |>.comp hm)
  measurable_invFun := (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    (measurable_pi_iff.mpr (ax_fin3_forall (by fun_prop) (by fun_prop) (by fun_prop)))
private theorem measurePreserving_euclid3ToProd :
    MeasurePreserving euclid3ToProd volume volume := by
  convert (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ)))).comp (((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_finTwoArrow ℝ)).comp ((volume_preserving_piFinSuccAbove
        (fun _ : Fin 3 ↦ ℝ) 2).comp (PiLp.volume_preserving_ofLp (Fin 3)))) using 1; ext p <;> rfl
private noncomputable def polarSwap : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) where
  toFun x := (x.1.2, (x.1.1, x.2)); invFun y := ((y.2.1, y.1), y.2.2)
  left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  measurable_invFun := ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)
private theorem measurePreserving_polarSwap : MeasurePreserving polarSwap volume volume := by
  convert (MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure ℝ) (volume : Measure ℝ)).comp (((Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).prod
      (MeasurePreserving.id (volume : Measure ℝ)))) using 1; ext x <;> rfl
private theorem ax_polar_sqrt_ne (r θ : ℝ) (hr : 0 < r) :
    Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r ∧
      ¬(r * Real.cos θ = 0 ∧ r * Real.sin θ = 0) := by
  have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  refine ⟨by rw [h1, Real.sqrt_sq hr.le], fun ⟨hc, hs⟩ ↦ hr.ne' (sq_eq_zero_iff.mp ?_)⟩
  linear_combination r * Real.cos θ * hc + r * Real.sin θ * hs - r ^ 2 * Real.cos_sq_add_sin_sq θ
private theorem ax_proj1_ker_zero : volume (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ)
    (1 : Fin 3)).toLinearMap : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  apply Measure.addHaar_submodule; rw [Ne, LinearMap.ker_eq_top]
  intro h; simpa using congrArg (fun f ↦ f (EuclideanSpace.single 1 1)) h
private noncomputable abbrev cylProdMap : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := Prod.map polarCoord.symm id
private abbrev cylS₀ (Ω_ax : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {x | x.1.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧ (x.1.1, x.2) ∈ Ω_ax}
private theorem measurableSet_cylS₀ {Ω_ax : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω_ax) :
    MeasurableSet (cylS₀ Ω_ax) := (measurableSet_Ioo.prod hΩ).preimage polarSwap.measurable
private theorem hasFDerivAt_cylProdMap (x : (ℝ × ℝ) × ℝ) :
    HasFDerivAt cylProdMap ((fderivPolarCoordSymm x.1).prodMap (ContinuousLinearMap.id ℝ ℝ)) x :=
  HasFDerivAt.prodMap x (hasFDerivAt_polarCoord_symm x.1) (hasFDerivAt_id (𝕜 := ℝ) x.2)
private theorem det_fderiv_cylProdMap (x : (ℝ × ℝ) × ℝ) :
    ((fderivPolarCoordSymm x.1).prodMap (ContinuousLinearMap.id ℝ ℝ)).det = x.1.1 := by
  rw [ContinuousLinearMap.det, show (((fderivPolarCoordSymm x.1).prodMap
      (ContinuousLinearMap.id ℝ ℝ) : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ) :
      (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) = LinearMap.prodMap (fderivPolarCoordSymm x.1 :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) LinearMap.id from rfl, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact det_fderivPolarCoordSymm x.1
private theorem cylProd_injOn {Ω_ax : Set (ℝ × ℝ)} (hpos : Ω_ax ⊆ {q : ℝ × ℝ | 0 < q.1}) :
    Set.InjOn cylProdMap (cylS₀ Ω_ax) := fun x hx y hy h ↦ by
  have hx1 : 0 < x.1.1 := @hpos (x.1.1, x.2) hx.2
  have hy1 : 0 < y.1.1 := @hpos (y.1.1, y.2) hy.2
  have h1 : polarCoord.symm x.1 = polarCoord.symm y.1 := congrArg Prod.fst h
  have h2 : (cylProdMap x).2 = (cylProdMap y).2 := congrArg Prod.snd h
  exact Prod.ext (polarCoord.symm.injOn ⟨hx1, hx.1⟩ ⟨hy1, hy.1⟩ h1) h2
private theorem cylProd_ae_eq {Ω_ax : Set (ℝ × ℝ)} (hpos : Ω_ax ⊆ {q : ℝ × ℝ | 0 < q.1}) :
    cylProdMap '' cylS₀ Ω_ax =ᵐ[volume] {w : (ℝ × ℝ) × ℝ |
      (Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2), w.2) ∈ Ω_ax ∧ ¬(w.1.1 = 0 ∧ w.1.2 = 0)} := by
  have hsub : cylProdMap '' cylS₀ Ω_ax ⊆ {w : (ℝ × ℝ) × ℝ |
      (Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2), w.2) ∈ Ω_ax ∧ ¬(w.1.1 = 0 ∧ w.1.2 = 0)} := by
    rintro _ ⟨⟨⟨r, θ⟩, Z⟩, hx, rfl⟩
    obtain ⟨hsq, hne⟩ := ax_polar_sqrt_ne r θ (@hpos (r, Z) hx.2)
    exact ⟨by simpa only [cylProdMap, Prod.map_apply, id_eq, polarCoord_symm_apply, hsq]
      using hx.2, by simpa only [cylProdMap, Prod.map_apply, polarCoord_symm_apply] using hne⟩
  have hK0 : volume {w : (ℝ × ℝ) × ℝ | w.1.2 = 0} = 0 := by
    have hset : {w : (ℝ × ℝ) × ℝ | w.1.2 = 0} = (Prod.snd ∘ Prod.fst) ⁻¹' {(0 : ℝ)} := rfl
    have hpre : euclid3ToProd ⁻¹' ((Prod.snd ∘ Prod.fst) ⁻¹' {(0 : ℝ)}) =
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap :
          Set (EuclideanSpace ℝ (Fin 3))) := by ext p; rfl
    have hm : NullMeasurableSet ((Prod.snd ∘ Prod.fst : (ℝ × ℝ) × ℝ → ℝ) ⁻¹' {(0 : ℝ)}) volume :=
      ((measurableSet_singleton (0 : ℝ)).preimage
        (measurable_snd.comp measurable_fst)).nullMeasurableSet
    rw [hset, ← measurePreserving_euclid3ToProd.measure_preimage hm, hpre]
    exact ax_proj1_ker_zero
  have hdiff : {w : (ℝ × ℝ) × ℝ | (Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2), w.2) ∈ Ω_ax ∧
      ¬(w.1.1 = 0 ∧ w.1.2 = 0)} \ (cylProdMap '' cylS₀ Ω_ax) ⊆
      {w : (ℝ × ℝ) × ℝ | w.1.2 = 0} := by
    rintro ⟨⟨x, y⟩, Z⟩ ⟨hwU, hwC⟩; by_contra hy
    have hmem : (x, y) ∈ polarCoord.source := Or.inr hy
    exact hwC ⟨(polarCoord (x, y), Z), ⟨(polarCoord.map_source hmem).2,
      by simpa [polarCoord_apply] using hwU.1⟩,
      by simp only [Prod.map_apply, id_eq, polarCoord.left_inv hmem]⟩
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null hdiff hK0⟩
private theorem ax_cylProd_integrand_eq {Ω_ax : Set (ℝ × ℝ)} {f_ax : ℝ × ℝ → ℝ}
    (hpos : Ω_ax ⊆ {q : ℝ × ℝ | 0 < q.1}) : EqOn (fun x : (ℝ × ℝ) × ℝ ↦
      |((fderivPolarCoordSymm x.1).prodMap (ContinuousLinearMap.id ℝ ℝ)).det| •
        f_ax (Real.sqrt ((cylProdMap x).1.1 ^ 2 + (cylProdMap x).1.2 ^ 2), (cylProdMap x).2))
      (fun x : (ℝ × ℝ) × ℝ ↦ (1 : ℝ) * (f_ax (polarSwap x).2 * (polarSwap x).2.1))
      (cylS₀ Ω_ax) := by
  intro x hx; dsimp only [cylProdMap]; have hr : 0 < x.1.1 := @hpos (x.1.1, x.2) hx.2
  obtain ⟨hsq, _⟩ := ax_polar_sqrt_ne x.1.1 x.1.2 hr
  rw [det_fderiv_cylProdMap, abs_of_pos hr, smul_eq_mul, Prod.map_apply, id_eq,
    polarCoord_symm_apply, hsq]
  simp only [polarSwap, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]; ring

/-- Integrability over `revolveDomain Ω_ax` follows from weighted integrability on `Ω_ax`. -/
theorem integrableOn_revolveDomain {Ω_ax : Set (ℝ × ℝ)} {f_ax : ℝ × ℝ → ℝ}
    (hΩ : MeasurableSet Ω_ax) (hpos : Ω_ax ⊆ {q : ℝ × ℝ | 0 < q.1})
    (hf : IntegrableOn (fun q ↦ f_ax q * q.1) Ω_ax volume) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦
      f_ax (Real.sqrt (p 0 ^ 2 + p 1 ^ 2), p 2)) (revolveDomain Ω_ax) volume := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h2d : IntegrableOn (fun y : ℝ × (ℝ × ℝ) ↦ (1 : ℝ) * (f_ax y.2 * y.2.1))
      (Set.Ioo (-Real.pi) Real.pi ×ˢ Ω_ax) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mul_prod hf
  have hS_int := ((measurePreserving_polarSwap.integrableOn_comp_preimage
    polarSwap.measurableEmbedding).mpr h2d).congr_fun
    (ax_cylProd_integrand_eq hpos).symm (measurableSet_cylS₀ hΩ)
  let g : (ℝ × ℝ) × ℝ → ℝ := fun w ↦ f_ax (Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2), w.2)
  change IntegrableOn (g ∘ euclid3ToProd) (euclid3ToProd ⁻¹' {w : (ℝ × ℝ) × ℝ |
    (Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2), w.2) ∈ Ω_ax ∧ ¬(w.1.1 = 0 ∧ w.1.2 = 0)}) volume
  exact (measurePreserving_euclid3ToProd.integrableOn_comp_preimage
    euclid3ToProd.measurableEmbedding).mpr
    (((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurableSet_cylS₀ hΩ)
      (fun x _ ↦ (hasFDerivAt_cylProdMap x).hasFDerivWithinAt)
      (cylProd_injOn hpos) _).mpr hS_int).congr_set_ae (cylProd_ae_eq hpos).symm)

/-- Integrating an `RZ`-function over `revolveDomain Ω_ax` equals `2π * ∫ Ω_ax, f_ax q * q.1`. -/
theorem integral_revolveDomain_eq_two_pi_mul {Ω_ax : Set (ℝ × ℝ)} {f_ax : ℝ × ℝ → ℝ}
    (hΩ : MeasurableSet Ω_ax) (hpos : Ω_ax ⊆ {q : ℝ × ℝ | 0 < q.1}) :
    (∫ p in revolveDomain Ω_ax, f_ax (Real.sqrt (p 0 ^ 2 + p 1 ^ 2), p 2)) =
      (2 * Real.pi) * ∫ q in Ω_ax, f_ax q * q.1 := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let g : (ℝ × ℝ) × ℝ → ℝ := fun w ↦ f_ax (Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2), w.2)
  change (∫ p in euclid3ToProd ⁻¹' {w : (ℝ × ℝ) × ℝ | (Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2), w.2)
    ∈ Ω_ax ∧ ¬(w.1.1 = 0 ∧ w.1.2 = 0)}, g (euclid3ToProd p)) = _
  rw [measurePreserving_euclid3ToProd.setIntegral_preimage_emb euclid3ToProd.measurableEmbedding,
    ← setIntegral_congr_set (cylProd_ae_eq hpos),
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_cylS₀ hΩ)
      (fun x _ ↦ (hasFDerivAt_cylProdMap x).hasFDerivWithinAt) (cylProd_injOn hpos),
    setIntegral_congr_fun (measurableSet_cylS₀ hΩ) (ax_cylProd_integrand_eq hpos),
    show cylS₀ Ω_ax = polarSwap ⁻¹' (Set.Ioo (-Real.pi) Real.pi ×ˢ Ω_ax) from rfl,
    measurePreserving_polarSwap.setIntegral_preimage_emb polarSwap.measurableEmbedding
      (fun y : ℝ × (ℝ × ℝ) ↦ (1 : ℝ) * (f_ax y.2 * y.2.1)) (Set.Ioo (-Real.pi) Real.pi ×ˢ Ω_ax),
    Measure.volume_eq_prod, setIntegral_prod_mul (fun _ ↦ (1 : ℝ)) (fun q ↦ f_ax q * q.1),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring_nf

private theorem ax_cyl_complex_repr (p : EuclideanSpace ℝ (Fin 3)) (Θ : ℝ)
    (hcs : Real.cos Θ = Real.cos (Complex.arg (p 0 + p 1 * Complex.I)) ∧
      Real.sin Θ = Real.sin (Complex.arg (p 0 + p 1 * Complex.I))) :
    p = cylindricalToCartesian (WithLp.toLp 2 ![Real.sqrt (p 0 ^ 2 + p 1 ^ 2), Θ, p 2]) := by
  let z : ℂ := p 0 + p 1 * Complex.I
  have hn : ‖z‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  refine PiLp.ext (ax_fin3_forall ?_ ?_ (by rw [cylindricalToCartesian_two]; rfl))
  · calc p 0 = z.re := by simp [z]
      _ = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
      _ = _ := by rw [cylindricalToCartesian_zero, hn, ← hcs.1]; rfl
  · calc p 1 = z.im := by simp [z]
      _ = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
      _ = _ := by rw [cylindricalToCartesian_one, hn, ← hcs.2]; rfl

/-- Variant of `integral_revolveDomain_eq_two_pi_mul` for any 3D integrand `F` matching `f_ax`
along `cylindricalToCartesian (R, Θ, Z)`. -/
theorem integral_revolveDomain_congr_two_pi_mul {Ω_ax : Set (ℝ × ℝ)}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} {f_ax : ℝ × ℝ → ℝ} (hΩ : MeasurableSet Ω_ax)
    (hpos : Ω_ax ⊆ {q : ℝ × ℝ | 0 < q.1}) (hF : ∀ R Θ Z, (R, Z) ∈ Ω_ax →
      F (cylindricalToCartesian (WithLp.toLp 2 ![R, Θ, Z])) = f_ax (R, Z)) :
    (∫ p in revolveDomain Ω_ax, F p) = (2 * Real.pi) * ∫ q in Ω_ax, f_ax q * q.1 := by
  rw [← integral_revolveDomain_eq_two_pi_mul hΩ hpos]
  refine setIntegral_congr_fun (measurableSet_revolveDomain hΩ) fun p hp ↦ ?_
  rw [congrArg F (ax_cyl_complex_repr p _ ⟨rfl, rfl⟩), hF _ _ _ hp.1]

/-- Cylindrical parametrization image for `Θ ∈ (0, 2π)` agrees a.e. with `revolveDomain Ω_ax`. -/
theorem revolveDomain_ae_eq_cylindricalImage {Ω_ax : Set (ℝ × ℝ)}
    (hpos : Ω_ax ⊆ {q : ℝ × ℝ | 0 < q.1}) :
    {p | ∃ R Θ Z, (R, Z) ∈ Ω_ax ∧ Θ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      p = cylindricalToCartesian (WithLp.toLp 2 ![R, Θ, Z])} =ᵐ[volume]
      revolveDomain Ω_ax := by
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∃ R Θ Z, (R, Z) ∈ Ω_ax ∧
    Θ ∈ Set.Ioo 0 (2 * Real.pi) ∧ p = cylindricalToCartesian (WithLp.toLp 2 ![R, Θ, Z])}
  have hCsub : C ⊆ revolveDomain Ω_ax := by
    rintro p ⟨R, Θ, Z, hRZ, _, rfl⟩
    obtain ⟨hsq, hne⟩ := ax_polar_sqrt_ne R Θ (hpos hRZ)
    rw [mem_revolveDomain_iff, cylindricalToCartesian_zero, cylindricalToCartesian_one,
      cylindricalToCartesian_two]
    exact ⟨by simpa [hsq] using hRZ, hne⟩
  have hdiff : revolveDomain Ω_ax \ C ⊆ (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ)
      (1 : Fin 3)).toLinearMap : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro p ⟨hp, hpC⟩; by_contra hp1; have hp1' : p 1 ≠ 0 := by simpa using hp1
    let z : ℂ := p 0 + p 1 * Complex.I; let α := Complex.arg z
    have hα := Complex.arg_mem_Ioc z; have hzim : z.im ≠ 0 := by simpa [z] using hp1'
    refine hpC ⟨Real.sqrt (p 0 ^ 2 + p 1 ^ 2), if 0 < α then α else α + 2 * Real.pi, p 2,
      hp.1, ?_, ax_cyl_complex_repr p _ ?_⟩
    · split_ifs with h
      · exact ⟨h, by linarith [hα.2, Real.pi_pos]⟩
      · have : α < 0 :=
          lt_of_le_of_ne (le_of_not_gt h) fun h0 ↦ hzim (Complex.arg_eq_zero_iff.mp h0).2
        exact ⟨by linarith [hα.1], by linarith⟩
    · split_ifs with h <;> simp [α, z, Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hCsub, measure_empty],
    measure_mono_null hdiff ax_proj1_ker_zero⟩

/-- Surface-of-revolution cross product `T_s × T_θ` of `(R(s), Z(s))` at azimuth `θ`. -/
noncomputable def axSurfaceCrossProduct (R dR dZ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-R * dZ * Real.cos θ, -R * dZ * Real.sin θ, R * dR]
theorem axSurfaceCrossProduct_def (R dR dZ θ : ℝ) : axSurfaceCrossProduct R dR dZ θ =
    WithLp.toLp 2 ![-R * dZ * Real.cos θ, -R * dZ * Real.sin θ, R * dR] := by rfl

/-- The Euclidean norm of `axSurfaceCrossProduct` equals `R * √(dR² + dZ²)`. -/
theorem norm_axSurfaceCrossProduct {R : ℝ} (hR : 0 ≤ R) (dR dZ θ : ℝ) :
    ‖axSurfaceCrossProduct R dR dZ θ‖ = R * Real.sqrt (dR ^ 2 + dZ ^ 2) := by
  have hsq : ‖axSurfaceCrossProduct R dR dZ θ‖ ^ 2 = (R * Real.sqrt (dR ^ 2 + dZ ^ 2)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [axSurfaceCrossProduct_def, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ dR ^ 2 + dZ ^ 2)]
    linear_combination (R * dZ) ^ 2 * Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (axSurfaceCrossProduct R dR dZ θ),
    mul_nonneg hR (Real.sqrt_nonneg (dR ^ 2 + dZ ^ 2))]

/-- Axisymmetric stress-power contraction `G : S = ∑ a b, G^a_b S_a^b` for mixed stress
components `S_a^b = g_{ac} S^{cb}` (`MainArxiv.tex` line 2906). -/
def axStressPower (G S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, G a b * S a b
theorem axStressPower_def (G S : Matrix (Fin 3) (Fin 3) ℝ) :
    axStressPower G S = ∑ a : Fin 3, ∑ b : Fin 3, G a b * S a b := by rfl

/-- Expansion of `axStressPower` for an axisymmetric gradient matrix against any stress `S`. -/
theorem axStressPower_axGrad_eq (g00 g02 g11 g20 g22 : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    axStressPower (Matrix.of ![![g00, 0, g02], ![0, g11, 0], ![g20, 0, g22]]) S =
      g00 * S 0 0 + g02 * S 0 2 + g11 * S 1 1 + g20 * S 2 0 + g22 * S 2 2 := by
  rw [axStressPower_def, Fin.sum_univ_three]; simp_rw [Fin.sum_univ_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- Axisymmetric boundary curve arc-length Jacobian `R(s) √(R'(s)² + Z'(s)²)`. -/
noncomputable def axCurveJac (γ : ℝ → ℝ × ℝ) (s : ℝ) : ℝ :=
  (γ s).1 * Real.sqrt ((deriv (fun u ↦ (γ u).1) s) ^ 2 + (deriv (fun u ↦ (γ u).2) s) ^ 2)
theorem axCurveJac_def (γ : ℝ → ℝ × ℝ) (s : ℝ) : axCurveJac γ s = (γ s).1 *
    Real.sqrt ((deriv (fun u ↦ (γ u).1) s) ^ 2 + (deriv (fun u ↦ (γ u).2) s) ^ 2) := by rfl

/-- Axisymmetric Updated Lagrangian 2D weak form using mixed
Cauchy stress components `σ_a^b = g_{ac} σ^{cb}`. -/
noncomputable def axWeakFormUL (Ω_t : Set (ℝ × ℝ)) (I_N : Set ℝ) (γ_t : ℝ → ℝ × ℝ)
    (gradW σ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρ_t : ℝ × ℝ → ℝ)
    (w_t b_t : ℝ × ℝ → Fin 2 → ℝ) (t_bar : ℝ → Fin 2 → ℝ) : ℝ :=
  (∫ q in Ω_t, (axStressPower (gradW q) (σ q) -
      ρ_t q * (w_t q 0 * b_t q 0 + w_t q 1 * b_t q 1)) * q.1) -
    ∫ s in I_N, (w_t (γ_t s) 0 * t_bar s 0 + w_t (γ_t s) 1 * t_bar s 1) * axCurveJac γ_t s
theorem axWeakFormUL_def (Ω I γ g σ ρ w b t) : axWeakFormUL Ω I γ g σ ρ w b t =
    (∫ q in Ω, (axStressPower (g q) (σ q) - ρ q * (w q 0 * b q 0 + w q 1 * b q 1)) * q.1) -
      ∫ s in I, (w (γ s) 0 * t s 0 + w (γ s) 1 * t s 1) * axCurveJac γ s := by rfl

/-- Axisymmetric Total Lagrangian 2D weak form using mixed
first Piola-Kirchhoff stress components `P_a^A = g_{ac} P^{cA}`. -/
noncomputable def axWeakFormTL (Ω_0 : Set (ℝ × ℝ)) (I_N : Set ℝ) (γ_0 : ℝ → ℝ × ℝ)
    (gradW_0 P : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρ_0 : ℝ × ℝ → ℝ)
    (W_0 B_0 : ℝ × ℝ → Fin 2 → ℝ) (T_bar : ℝ → Fin 2 → ℝ) : ℝ :=
  axWeakFormUL Ω_0 I_N γ_0 gradW_0 P ρ_0 W_0 B_0 T_bar
theorem axWeakFormTL_def (Ω I γ g P ρ W B T) :
    axWeakFormTL Ω I γ g P ρ W B T = axWeakFormUL Ω I γ g P ρ W B T := by rfl

/-- Axisymmetric `2π` equivalence (`eq:updated_lagrangian_2D` & `eq:total_lagrangian_2D`,
Eq. (1470)): 3D weak form over `revolveDomain Ω_ax` and `I_N × (0, 2π)` equals `2π * G_ax`. -/
theorem axisymmetric_weak_form_two_pi_equiv {Ω_ax : Set (ℝ × ℝ)} {I_N : Set ℝ} {γ : ℝ → ℝ × ℝ}
    {F_vol : EuclideanSpace ℝ (Fin 3) → ℝ} {gradW S : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ρ : ℝ × ℝ → ℝ} {w b : ℝ × ℝ → Fin 2 → ℝ} {t_bar : ℝ → Fin 2 → ℝ}
    (hΩ : MeasurableSet Ω_ax) (hpos : Ω_ax ⊆ {q : ℝ × ℝ | 0 < q.1}) (hI : MeasurableSet I_N)
    (hγ_pos : ∀ s ∈ I_N, 0 ≤ (γ s).1) (hF_vol : ∀ R Θ Z, (R, Z) ∈ Ω_ax →
      F_vol (cylindricalToCartesian (WithLp.toLp 2 ![R, Θ, Z])) = axStressPower (gradW (R, Z))
        (S (R, Z)) - ρ (R, Z) * (w (R, Z) 0 * b (R, Z) 0 + w (R, Z) 1 * b (R, Z) 1)) :
    ((∫ p in revolveDomain Ω_ax, F_vol p) - ∫ q in I_N ×ˢ Set.Ioo 0 (2 * Real.pi),
      (w (γ q.1) 0 * t_bar q.1 0 + w (γ q.1) 1 * t_bar q.1 1) *
        ‖axSurfaceCrossProduct (γ q.1).1 (deriv (fun u ↦ (γ u).1) q.1)
          (deriv (fun u ↦ (γ u).2) q.1) q.2‖) =
      (2 * Real.pi) * axWeakFormUL Ω_ax I_N γ gradW S ρ w b t_bar := by
  have hvol := @integral_revolveDomain_congr_two_pi_mul Ω_ax F_vol
    (fun q ↦ axStressPower (gradW q) (S q) - ρ q * (w q 0 * b q 0 + w q 1 * b q 1))
    hΩ hpos hF_vol
  let g_s : ℝ → ℝ := fun s ↦ (w (γ s) 0 * t_bar s 0 + w (γ s) 1 * t_bar s 1) * axCurveJac γ s
  have hsurf : (∫ q in I_N ×ˢ Set.Ioo 0 (2 * Real.pi), (w (γ q.1) 0 * t_bar q.1 0 +
      w (γ q.1) 1 * t_bar q.1 1) * ‖axSurfaceCrossProduct (γ q.1).1
        (deriv (fun u ↦ (γ u).1) q.1) (deriv (fun u ↦ (γ u).2) q.1) q.2‖) =
      (2 * Real.pi) * ∫ s in I_N, g_s s := by
    rw [setIntegral_congr_fun (hI.prod measurableSet_Ioo) (fun ⟨s, _⟩ ⟨hs, _⟩ ↦ by
        simp only [g_s, axCurveJac_def, norm_axSurfaceCrossProduct (hγ_pos s hs), mul_one] :
        EqOn _ (fun q : ℝ × ℝ ↦ g_s q.1 * (1 : ℝ)) (I_N ×ˢ Set.Ioo 0 (2 * Real.pi))),
      Measure.volume_eq_prod, setIntegral_prod_mul g_s (fun _ ↦ (1 : ℝ)), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  rw [hvol, hsurf, axWeakFormUL_def]; dsimp only [g_s]; ring

end AxisymmetricIntegration

/-! ### Section 5.2: Weighted Axisymmetric Sobolev Space -/
section WeightedSobolev

/-- Weighted axisymmetric Sobolev space `\mathscr{W}_{\bar{\phi}}({^0}\mathcal{B}^{ax})`
(`\label{eq:axisymmetric_space}`, Eq. (1443)–(1460)) on a bounded Lipschitz meridian domain `Ω`,
consisting of `H¹(Ω; ℝ²)` vector fields whose canonical Sobolev boundary traces vanish radially on
`Γ₀` and match `φBar` on `Γ_D`, with finite hoop-weighted radial `L²` norm `∫_Ω (v_r)² / R < ∞`.
-/
@[ext]
structure AxisymmetricSobolevSpace
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2)))
    (φBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  /-- Weak vector-valued `H¹(Ω; ℝ²)` Sobolev element. -/
  sobolev : TauCeti.PDE.SobolevH1Vec Ω
  /-- Vanishing radial boundary trace along the symmetry axis `Γ₀`. -/
  axis_bc :
    TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ₀ (sobolev 0) = 0
  /-- Prescribed Dirichlet boundary trace along `Γ_D`. -/
  dirichlet_bc : ∀ i : Fin 2,
    TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ_D (sobolev i) =ᵐ[
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ_D]
      fun x ↦ φBar x i
  /-- Axisymmetric hoop weight condition `∫_Ω (v_r)² / R < ∞`. -/
  weighted_sq_integrable :
    IntegrableOn (fun x ↦ (TauCeti.W1p.value (sobolev 0) x) ^ 2 / x 0)
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))

/-- Construct an `AxisymmetricSobolevSpace` element from a weak `H¹(Ω; ℝ²)` field admitting a
representative `rep` continuous on `closure Ω` that satisfies the pointwise boundary and
hoop-weight conditions. -/
noncomputable def AxisymmetricSobolevSpace.ofContinuousRep
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))}
    {φBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (sobolev : TauCeti.PDE.SobolevH1Vec Ω)
    (rep : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (rep_continuousOn : ContinuousOn rep (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (rep_ae : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      rep x i = TauCeti.W1p.value (sobolev i) x)
    (hΓ₀ : MeasurableSet Γ₀)
    (axis_bc : ∀ x ∈ Γ₀, rep x 0 = 0)
    (hΓD : MeasurableSet Γ_D)
    (dirichlet_bc : ∀ x ∈ Γ_D, rep x = φBar x)
    (weighted_sq_integrable :
      IntegrableOn (fun x ↦ (rep x 0) ^ 2 / x 0) (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D φBar where
  sobolev := sobolev
  axis_bc := by
    have htr : TauCeti.PDE.frontierTraceEuclidL (by norm_num : (0 : ℕ) < 2) hΩ (sobolev 0) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ rep x 0 :=
      TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn (by norm_num) hΩ
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          rep_continuousOn)
        ((rep_ae 0).mono fun _ h ↦ h.symm)
    apply Lp.ext
    filter_upwards [TauCeti.PDE.partialBoundaryTraceL_ae_eq (by norm_num : (0 : ℕ) < 2) hΩ Γ₀
        (sobolev 0),
      ae_restrict_of_ae htr, ae_restrict_mem hΓ₀, Lp.coeFn_zero ℝ 2
        ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict
          Γ₀)] with x hx1 hx2 hxΓ h0
    rw [hx1, hx2, axis_bc x hxΓ, h0, Pi.zero_apply]
  dirichlet_bc := fun i ↦ by
    have htr : TauCeti.PDE.frontierTraceEuclidL (by norm_num : (0 : ℕ) < 2) hΩ (sobolev i) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ rep x i :=
      TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn (by norm_num) hΩ
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn rep_continuousOn)
        ((rep_ae i).mono fun _ h ↦ h.symm)
    filter_upwards [TauCeti.PDE.partialBoundaryTraceL_ae_eq (by norm_num : (0 : ℕ) < 2) hΩ Γ_D
        (sobolev i),
      ae_restrict_of_ae htr, ae_restrict_mem hΓD] with x hx1 hx2 hxΓ
    rw [hx1, hx2, dirichlet_bc x hxΓ]
  weighted_sq_integrable :=
    weighted_sq_integrable.congr ((rep_ae 0).mono fun x hx ↦ by dsimp only; rw [hx])

@[simp] theorem AxisymmetricSobolevSpace.ofContinuousRep_sobolev
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))}
    {φBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (sobolev : TauCeti.PDE.SobolevH1Vec Ω)
    (rep : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (rep_continuousOn : ContinuousOn rep (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (rep_ae : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      rep x i = TauCeti.W1p.value (sobolev i) x)
    (hΓ₀ : MeasurableSet Γ₀) (axis_bc : ∀ x ∈ Γ₀, rep x 0 = 0)
    (hΓD : MeasurableSet Γ_D) (dirichlet_bc : ∀ x ∈ Γ_D, rep x = φBar x)
    (weighted_sq_integrable :
      IntegrableOn (fun x ↦ (rep x 0) ^ 2 / x 0) (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (AxisymmetricSobolevSpace.ofContinuousRep hΩ sobolev rep rep_continuousOn rep_ae hΓ₀ axis_bc
      hΓD dirichlet_bc weighted_sq_integrable).sobolev = sobolev := by rfl

/-- Zero element in `AxisymmetricSobolevSpace` for homogeneous Dirichlet data `φBar = 0`. -/
noncomputable def axSobolevZero (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))) :
    AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0 where
  sobolev := 0
  axis_bc := by rw [PiLp.zero_apply, map_zero]
  dirichlet_bc := fun i ↦ by
    rw [PiLp.zero_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ_D)
  weighted_sq_integrable := by
    have hval : TauCeti.W1p.value ((0 : TauCeti.PDE.SobolevH1Vec Ω) 0) = 0 := by
      rw [PiLp.zero_apply, TauCeti.W1p.value_zero]
    rw [hval]
    refine (integrableOn_zero (μ := volume)
      (s := (Ω : Set (EuclideanSpace ℝ (Fin 2))))).congr ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
      with x hx
    rw [hx, Pi.zero_apply, zero_pow two_ne_zero, zero_div]

@[simp] theorem axSobolevZero_sobolev (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))) :
    (axSobolevZero Ω hΩ Γ₀ Γ_D).sobolev = 0 := by rfl

/-- Closure of `AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0` under addition. -/
noncomputable def axSobolevAdd {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))}
    (s₁ s₂ : AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0) :
    AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0 where
  sobolev := s₁.sobolev + s₂.sobolev
  axis_bc := by rw [PiLp.add_apply, map_add, s₁.axis_bc, s₂.axis_bc, add_zero]
  dirichlet_bc := fun i ↦ by
    rw [PiLp.add_apply, map_add]
    filter_upwards [Lp.coeFn_add
        (TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ_D (s₁.sobolev i))
        (TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ_D (s₂.sobolev i)),
      s₁.dirichlet_bc i, s₂.dirichlet_bc i] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Pi.zero_apply, PiLp.zero_apply, add_zero]
  weighted_sq_integrable := by
    rw [PiLp.add_apply]
    have hae : (fun x ↦ (TauCeti.W1p.value (s₁.sobolev 0 + s₂.sobolev 0) x) ^ 2 / x 0) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ (TauCeti.W1p.value (s₁.sobolev 0) x +
          TauCeti.W1p.value (s₂.sobolev 0) x) ^ 2 / x 0 := by
      filter_upwards [TauCeti.W1p.value_add_ae (s₁.sobolev 0) (s₂.sobolev 0)] with x hx
      rw [hx, Pi.add_apply]
    have haesm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (TauCeti.W1p.value (s₁.sobolev 0) x + TauCeti.W1p.value (s₂.sobolev 0) x) ^ 2 / x 0)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (((Lp.aestronglyMeasurable _).add (Lp.aestronglyMeasurable _)).pow 2).div₀
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.aestronglyMeasurable
    refine Integrable.congr ?_ hae.symm
    refine ((s₁.weighted_sq_integrable.norm.const_mul 2).add
      (s₂.weighted_sq_integrable.norm.const_mul 2)).mono' haesm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsq : (TauCeti.W1p.value (s₁.sobolev 0) x + TauCeti.W1p.value (s₂.sobolev 0) x) ^ 2 ≤
        2 * (TauCeti.W1p.value (s₁.sobolev 0) x) ^ 2 +
          2 * (TauCeti.W1p.value (s₂.sobolev 0) x) ^ 2 := by
      nlinarith [sq_nonneg (TauCeti.W1p.value (s₁.sobolev 0) x -
        TauCeti.W1p.value (s₂.sobolev 0) x)]
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_div, abs_pow, sq_abs]
    exact (div_le_div_of_nonneg_right hsq (abs_nonneg _)).trans_eq (by ring)

@[simp] theorem axSobolevAdd_sobolev {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))}
    (s₁ s₂ : AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0) :
    (axSobolevAdd s₁ s₂).sobolev = s₁.sobolev + s₂.sobolev := by rfl

/-- Closure of `AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0` under scalar multiplication. -/
noncomputable def axSobolevSmul {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    (s : AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0) :
    AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0 where
  sobolev := c • s.sobolev
  axis_bc := by rw [PiLp.smul_apply, map_smul, s.axis_bc, smul_zero]
  dirichlet_bc := fun i ↦ by
    rw [PiLp.smul_apply, map_smul]
    filter_upwards [Lp.coeFn_smul c
        (TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ_D (s.sobolev i)),
      s.dirichlet_bc i] with x hsm hs
    rw [hsm, Pi.smul_apply, hs, Pi.zero_apply, PiLp.zero_apply, smul_zero]
  weighted_sq_integrable := by
    rw [PiLp.smul_apply]
    have hae : (fun x ↦ c ^ 2 * ((TauCeti.W1p.value (s.sobolev 0) x) ^ 2 / x 0)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ (TauCeti.W1p.value (c • s.sobolev 0) x) ^ 2 / x 0 := by
      filter_upwards [TauCeti.W1p.value_smul_ae c (s.sobolev 0)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
      ring
    exact (s.weighted_sq_integrable.const_mul (c ^ 2)).congr hae

@[simp] theorem axSobolevSmul_sobolev {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    (s : AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0) :
    (axSobolevSmul c s).sobolev = c • s.sobolev := by rfl

/-- Underlying `SobolevH1Vec Ω` subspace for homogeneous axisymmetric boundary data. -/
noncomputable def axSobolevSubmodule (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))) : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω) where
  carrier := {u | ∃ s : AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0, s.sobolev = u}
  zero_mem' := ⟨axSobolevZero Ω hΩ Γ₀ Γ_D, rfl⟩
  add_mem' := by rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩; exact ⟨axSobolevAdd s₁ s₂, rfl⟩
  smul_mem' := by rintro c _ ⟨s, rfl⟩; exact ⟨axSobolevSmul c s, rfl⟩

/-- Membership characterization for `axSobolevSubmodule`. -/
theorem mem_axSobolevSubmodule_iff
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))} (u : TauCeti.PDE.SobolevH1Vec Ω) :
    u ∈ axSobolevSubmodule Ω hΩ Γ₀ Γ_D ↔
      ∃ s : AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D 0, s.sobolev = u := by rfl

/-- On a bounded Lipschitz domain `Ω`, the partial Sobolev trace of the radial component
`s.sobolev 0` along the symmetry axis `Γ₀` vanishes identically. -/
theorem axisymmetricSobolevSpace_partialBoundaryTraceL_axis
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))}
    {φBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (s : AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D φBar) :
    TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ₀ (s.sobolev 0) = 0 :=
  s.axis_bc

/-- On a bounded Lipschitz domain `Ω`, the partial Sobolev trace of `s.sobolev i` along `Γ_D`
equals `φBar · i` surface-a.e. -/
theorem axisymmetricSobolevSpace_partialBoundaryTraceL_dirichlet
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))}
    {φBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (s : AxisymmetricSobolevSpace Ω hΩ Γ₀ Γ_D φBar) (i : Fin 2) :
    TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ_D (s.sobolev i) =ᵐ[
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ_D]
      fun x ↦ φBar x i :=
  s.dirichlet_bc i

/-- Every element of `axSobolevSubmodule Ω hΩ Γ₀ Γ_D` belongs to the mixed-Dirichlet Sobolev
space `TauCeti.PDE.mixedDirichletSubmodule` on `Γ_D`. -/
theorem axSobolevSubmodule_le_mixedDirichletSubmodule
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))) :
    axSobolevSubmodule Ω hΩ Γ₀ Γ_D ≤
      TauCeti.PDE.mixedDirichletSubmodule (by norm_num : (0 : ℕ) < 2) hΩ Γ_D := by
  rintro u ⟨s, rfl⟩
  rw [TauCeti.PDE.mem_mixedDirichletSubmodule_iff]
  refine PiLp.ext fun i ↦ ?_
  rw [TauCeti.PDE.vecPartialBoundaryTraceL_apply, PiLp.zero_apply]
  apply Lp.ext
  filter_upwards [s.dirichlet_bc i, Lp.coeFn_zero ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ_D)]
    with x hx h0
  rw [hx, Pi.zero_apply, PiLp.zero_apply, h0, Pi.zero_apply]

/-- Characterization of membership in `axSobolevSubmodule` via `mixedDirichletSubmodule`, the
vanishing radial trace on `Γ₀`, and the weighted radial square-integrability condition. -/
theorem mem_axSobolevSubmodule_iff_mem_mixedDirichlet
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {Γ₀ Γ_D : Set (EuclideanSpace ℝ (Fin 2))} (u : TauCeti.PDE.SobolevH1Vec Ω) :
    u ∈ axSobolevSubmodule Ω hΩ Γ₀ Γ_D ↔
      u ∈ TauCeti.PDE.mixedDirichletSubmodule (by norm_num : (0 : ℕ) < 2) hΩ Γ_D ∧
        TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ₀ (u 0) = 0 ∧
        IntegrableOn (fun x ↦ (TauCeti.W1p.value (u 0) x) ^ 2 / x 0)
          (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨axSobolevSubmodule_le_mixedDirichletSubmodule hΩ Γ₀ Γ_D
      ((mem_axSobolevSubmodule_iff s.sobolev).mpr ⟨s, rfl⟩), s.axis_bc, s.weighted_sq_integrable⟩
  · rintro ⟨hdir, hax, hwt⟩
    rw [TauCeti.PDE.mem_mixedDirichletSubmodule_iff] at hdir
    refine ⟨⟨u, hax, fun i ↦ ?_, hwt⟩, rfl⟩
    have hi : TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2) hΩ Γ_D (u i) = 0 := by
      have hcongr := congrArg (fun v ↦ v i) hdir
      rwa [TauCeti.PDE.vecPartialBoundaryTraceL_apply, PiLp.zero_apply] at hcongr
    rw [hi]
    exact (Lp.coeFn_zero ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        Γ_D)).mono fun x hx ↦ by simp only [hx, Pi.zero_apply, PiLp.zero_apply]

/-- When the meridian domain `Ω` stays bounded away from the symmetry axis (`0 < r ≤ x 0`) and
`frontier Ω` is disjoint from `Γ₀`, `axSobolevSubmodule` coincides with
`TauCeti.PDE.mixedDirichletSubmodule`. -/
theorem axSobolevSubmodule_eq_mixedDirichletSubmodule_of_disjoint
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {Γ₀ : Set (EuclideanSpace ℝ (Fin 2))} (Γ_D : Set (EuclideanSpace ℝ (Fin 2)))
    {r : ℝ} (hr : 0 < r) (hpos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), r ≤ x 0)
    (hdisj : Disjoint (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) Γ₀) :
    axSobolevSubmodule Ω hΩ Γ₀ Γ_D =
      TauCeti.PDE.mixedDirichletSubmodule (by norm_num : (0 : ℕ) < 2) hΩ Γ_D := by
  refine le_antisymm (axSobolevSubmodule_le_mixedDirichletSubmodule hΩ Γ₀ Γ_D) fun u hu ↦ ?_
  rw [mem_axSobolevSubmodule_iff_mem_mixedDirichlet]
  refine ⟨hu, ?_, ?_⟩
  · have hmeas0 : ((TauCeti.PDE.euclideanSurfaceMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ₀) Set.univ = 0 := by
      rw [Measure.restrict_apply_univ, TauCeti.PDE.euclideanSurfaceMeasure_def,
        Measure.restrict_apply' isClosed_frontier.measurableSet, hdisj.symm.inter_eq,
        measure_empty]
    refine Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.mpr ?_)
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq hmeas0) zero_le
  · have hsq : IntegrableOn (fun x ↦ (TauCeti.W1p.value (u 0) x) ^ 2)
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (Lp.memLp (TauCeti.W1p.value (u 0))).integrable_sq
    have haesm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (TauCeti.W1p.value (u 0) x) ^ 2 / x 0)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ((Lp.aestronglyMeasurable _).pow 2).div₀
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.aestronglyMeasurable
    refine (hsq.const_mul r⁻¹).mono' haesm ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hx_pos : 0 < x 0 := hr.trans_le (hpos x hx)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hx_pos]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hr (hpos x hx)).trans_eq
      (by rw [div_eq_mul_inv, mul_comm])

end WeightedSobolev

/-! ### Sections 5.3 & 5.5: Galerkin Discretisation and UL/TL Workflow Consistency -/
section DiscretisationAndWorkflows

/-- Embed an in-plane 2D vector `(v^R, v^Z)` into cylindrical 3D components `(v^R, 0, v^Z)`. -/
def axVec3 (v : Fin 2 → ℝ) : Fin 3 → ℝ := ![v 0, 0, v 1]
theorem axVec3_def (v : Fin 2 → ℝ) : axVec3 v = ![v 0, 0, v 1] := by rfl
@[simp, grind =] theorem axVec3_apply (v : Fin 2 → ℝ) (i : Fin 3) :
    axVec3 v i = (![v 0, 0, v 1] : Fin 3 → ℝ) i := by rfl

/-- In-plane components are invariant under `axShifter` (`eq:same_curvilinear_components`). -/
theorem axShifter_mulVec_axVec3 (R r : ℝ) (v : Fin 2 → ℝ) :
    (axShifter R r).mulVec (axVec3 v) = axVec3 v := by
  ext i; rw [axShifter_def, axVec3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- Discrete finite-element axisymmetric field `u^h(x) = ∑_N u^N φ_N(x)` (Eq. (1533)–(1540)). -/
def discreteAxisymmetricTrial {ι : Type*} [Fintype ι] (shape : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (nodal : ι → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  fun a ↦ ∑ n : ι, nodal n a * shape n x
theorem discreteAxisymmetricTrial_def {ι : Type*} [Fintype ι]
    (sh : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (nd : ι → Fin 2 → ℝ) (x) :
    discreteAxisymmetricTrial sh nd x = fun a ↦ ∑ n : ι, nd n a * sh n x := by rfl
@[simp, grind =] theorem discreteAxisymmetricTrial_apply {ι : Type*} [Fintype ι]
    (sh : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (nd : ι → Fin 2 → ℝ) (x) (a : Fin 2) :
    discreteAxisymmetricTrial sh nd x a = ∑ n : ι, nd n a * sh n x := by rfl

/-- Discrete nodal residual pairing `w^N · r_N` (Eq. (1588)–(1598)). -/
def discreteAxisymmetricResidual {ι : Type*} [Fintype ι] (testNode residualNode : ι → Fin 2 → ℝ) :
    ℝ := ∑ n : ι, ∑ a : Fin 2, testNode n a * residualNode n a
theorem discreteAxisymmetricResidual_def {ι : Type*} [Fintype ι] (w r : ι → Fin 2 → ℝ) :
    discreteAxisymmetricResidual w r = ∑ n : ι, ∑ a : Fin 2, w n a * r n a := by rfl

/-- Updated Lagrangian nodal residual `(r^{UL}_N)_a`. -/
noncomputable def axNodalResidualUL {ι : Type*} (Ω_t : Set (ℝ × ℝ)) (I_N : Set ℝ)
    (γ_t : ℝ → ℝ × ℝ) (gradShape : ι → Fin 2 → ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (shape : ι → ℝ × ℝ → ℝ) (σ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρ_t : ℝ × ℝ → ℝ)
    (b_t : ℝ × ℝ → Fin 2 → ℝ) (t_bar : ℝ → Fin 2 → ℝ) (n : ι) (a : Fin 2) : ℝ :=
  (∫ q in Ω_t, (axStressPower (gradShape n a q) (σ q) - ρ_t q * (shape n q * b_t q a)) * q.1) -
    ∫ s in I_N, (shape n (γ_t s) * t_bar s a) * axCurveJac γ_t s
theorem axNodalResidualUL_def {ι : Type*} (Ω I γ gs sh σ ρ b t) (n : ι) (a : Fin 2) :
    axNodalResidualUL Ω I γ gs sh σ ρ b t n a =
      (∫ q in Ω, (axStressPower (gs n a q) (σ q) - ρ q * (sh n q * b q a)) * q.1) -
        ∫ s in I, (sh n (γ s) * t s a) * axCurveJac γ s := by rfl

/-- Total Lagrangian nodal residual `(r^{TL}_N)_a`. -/
noncomputable def axNodalResidualTL {ι : Type*} (Ω_0 : Set (ℝ × ℝ)) (I_N : Set ℝ)
    (γ_0 : ℝ → ℝ × ℝ) (gradShape : ι → Fin 2 → ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (shape : ι → ℝ × ℝ → ℝ) (P : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρ_0 : ℝ × ℝ → ℝ)
    (B_0 : ℝ × ℝ → Fin 2 → ℝ) (T_bar : ℝ → Fin 2 → ℝ) (n : ι) (a : Fin 2) : ℝ :=
  axNodalResidualUL Ω_0 I_N γ_0 gradShape shape P ρ_0 B_0 T_bar n a
theorem axNodalResidualTL_def {ι : Type*} (Ω I γ gs sh P ρ B T) (n : ι) (a : Fin 2) :
    axNodalResidualTL Ω I γ gs sh P ρ B T n a =
      axNodalResidualUL Ω I γ gs sh P ρ B T n a := by rfl

private theorem axStressPower_add (G₁ G₂ S : Matrix (Fin 3) (Fin 3) ℝ) :
    axStressPower (G₁ + G₂) S = axStressPower G₁ S + axStressPower G₂ S := by
  simp only [axStressPower_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
private theorem axStressPower_finsetSum {κ : Type*} (s : Finset κ)
    (G : κ → Matrix (Fin 3) (Fin 3) ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    axStressPower (∑ i ∈ s, G i) S = ∑ i ∈ s, axStressPower (G i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [axStressPower_def]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
    exact axStressPower_add _ _ _
private theorem axStressPower_smul (c : ℝ) (G S : Matrix (Fin 3) (Fin 3) ℝ) :
    axStressPower (c • G) S = c * axStressPower G S := by
  simp only [axStressPower_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
private theorem ax_sum_fin2_integral {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : ι → Fin 2 → α → ℝ}
    (hf : ∀ n a, IntegrableOn (f n a) s μ) (w : ι → Fin 2 → ℝ) :
    (∑ n : ι, ∑ a : Fin 2, w n a * ∫ x in s, f n a x ∂μ) =
      ∫ x in s, ∑ n : ι, ∑ a : Fin 2, w n a * f n a x ∂μ := by
  simp_rw [← integral_const_mul]
  trans ∑ n : ι, ∫ x in s, ∑ a : Fin 2, w n a * f n a x ∂μ
  · exact Finset.sum_congr rfl fun n _ ↦
      (integral_finsetSum Finset.univ fun a _ ↦ (hf n a).const_mul (w n a)).symm
  · exact (integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ (hf n a).const_mul (w n a)).symm

/-- Galerkin assembly of the discrete axisymmetric Updated Lagrangian weak form
(`\label{eq:updated_lagrangian_discrete_equilibrium}`, Eq. (1550)–(1562)). -/
theorem discreteAxisymmetric_ul_assembly {ι : Type*} [Fintype ι] (Ω_t : Set (ℝ × ℝ))
    (I_N : Set ℝ) (γ_t : ℝ → ℝ × ℝ) (gradShape : ι → Fin 2 → ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (shape : ι → ℝ × ℝ → ℝ) (σ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρ_t : ℝ × ℝ → ℝ)
    (b_t : ℝ × ℝ → Fin 2 → ℝ) (t_bar : ℝ → Fin 2 → ℝ) (wNode : ι → Fin 2 → ℝ)
    (hvol : ∀ n a, IntegrableOn (fun q ↦ (axStressPower (gradShape n a q) (σ q) -
      ρ_t q * (shape n q * b_t q a)) * q.1) Ω_t volume) (hsurf : ∀ n a, IntegrableOn
      (fun s ↦ (shape n (γ_t s) * t_bar s a) * axCurveJac γ_t s) I_N volume) :
    discreteAxisymmetricResidual wNode (axNodalResidualUL Ω_t I_N γ_t gradShape shape σ ρ_t
      b_t t_bar) = axWeakFormUL Ω_t I_N γ_t (fun q ↦ ∑ n : ι, ∑ a : Fin 2,
      wNode n a • gradShape n a q) σ ρ_t (fun q ↦ discreteAxisymmetricTrial
        (fun n x ↦ shape n (x 0, x 1)) wNode (WithLp.toLp 2 ![q.1, q.2])) b_t t_bar := by
  have hsh (n : ι) (p : ℝ × ℝ) : shape n ((WithLp.toLp 2 ![p.1, p.2] :
      EuclideanSpace ℝ (Fin 2)) 0, (WithLp.toLp 2 ![p.1, p.2] :
      EuclideanSpace ℝ (Fin 2)) 1) = shape n p := rfl
  simp only [discreteAxisymmetricResidual_def, axNodalResidualUL_def, axWeakFormUL_def,
    discreteAxisymmetricTrial_apply, mul_sub]; simp_rw [Finset.sum_sub_distrib]
  rw [ax_sum_fin2_integral hvol wNode, ax_sum_fin2_integral hsurf wNode]; congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib, axStressPower_add,
      axStressPower_finsetSum, axStressPower_smul, hsh, mul_sub, sub_mul, add_mul, mul_add,
      Finset.sum_mul, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Fin.sum_univ_two, Finset.sum_mul, ← Finset.sum_add_distrib, hsh]
    refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Galerkin assembly of the discrete axisymmetric Total Lagrangian weak form
(`\label{eq:total_lagrangian_discrete_equilibrium}`, Eq. (1572)–(1583)). -/
theorem discreteAxisymmetric_tl_assembly {ι : Type*} [Fintype ι] (Ω_0 : Set (ℝ × ℝ))
    (I_N : Set ℝ) (γ_0 : ℝ → ℝ × ℝ) (gradShape : ι → Fin 2 → ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (shape : ι → ℝ × ℝ → ℝ) (P : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρ_0 : ℝ × ℝ → ℝ)
    (B_0 : ℝ × ℝ → Fin 2 → ℝ) (T_bar : ℝ → Fin 2 → ℝ) (WNode : ι → Fin 2 → ℝ)
    (hvol : ∀ n a, IntegrableOn (fun q ↦ (axStressPower (gradShape n a q) (P q) -
      ρ_0 q * (shape n q * B_0 q a)) * q.1) Ω_0 volume) (hsurf : ∀ n a, IntegrableOn
      (fun s ↦ (shape n (γ_0 s) * T_bar s a) * axCurveJac γ_0 s) I_N volume) :
    discreteAxisymmetricResidual WNode (axNodalResidualTL Ω_0 I_N γ_0 gradShape shape P ρ_0
      B_0 T_bar) = axWeakFormTL Ω_0 I_N γ_0 (fun q ↦ ∑ n : ι, ∑ a : Fin 2,
      WNode n a • gradShape n a q) P ρ_0 (fun q ↦ discreteAxisymmetricTrial
        (fun n x ↦ shape n (x 0, x 1)) WNode (WithLp.toLp 2 ![q.1, q.2])) B_0 T_bar :=
  discreteAxisymmetric_ul_assembly Ω_0 I_N γ_0 gradShape shape P ρ_0 B_0 T_bar WNode hvol hsurf

private theorem axStressPower_piola_eq {J : ℝ} {X G σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : IsUnit X.det) :
    axStressPower (G * X) (firstPiolaKirchhoff J X σ) = J * axStressPower G σ := by
  have h1 : ∀ a, ∑ A : Fin 3, (G * X) a A * firstPiolaKirchhoff J X σ a A =
      J * ∑ b : Fin 3, G a b * σ a b := fun a ↦ by
    rw [firstPiolaKirchhoff_def]
    calc ∑ A : Fin 3, (G * X) a A * (J • (σ * X⁻¹ᵀ)) a A
        = J * ∑ A : Fin 3, (G * X) a A * (X⁻¹ * σᵀ) A a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Matrix.smul_apply, smul_eq_mul, ← Matrix.transpose_apply (X⁻¹ * σᵀ) a A,
            Matrix.transpose_mul, Matrix.transpose_transpose, mul_left_comm]
      _ = J * ((G * X) * (X⁻¹ * σᵀ)) a a := by rw [Matrix.mul_apply]
      _ = J * (G * σᵀ) a a := by
          rw [Matrix.mul_assoc G X, ← Matrix.mul_assoc X, Matrix.mul_nonsing_inv _ hX,
            Matrix.one_mul]
      _ = J * ∑ b : Fin 3, G a b * σ a b := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp only [axStressPower_def, h1, ← Finset.mul_sum]

/-- Equivalence of discrete axisymmetric TL and UL Galerkin weak forms (Eq. (1588)–(1598)):
when `U^{\tilde A} = u^{\tilde a}`, `W^N · r_N(U^h) = w^N · r_N(u^h)`. -/
theorem discreteAxisymmetric_ul_tl_equiv {ι : Type*} [Fintype ι] {Ω_0 : Set (ℝ × ℝ)}
    {I_N : Set ℝ} {φ_ax : ℝ × ℝ → ℝ × ℝ} {γ_0 γ_t : ℝ → ℝ × ℝ}
    {gradShape_0 gradShape_t : ι → Fin 2 → ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {shape_0 shape_t : ι → ℝ × ℝ → ℝ} {X_ax P σ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {J ρ_0 ρ_t : ℝ × ℝ → ℝ} {B_0 b_t : ℝ × ℝ → Fin 2 → ℝ} {T_bar t_bar : ℝ → Fin 2 → ℝ}
    {WNode wNode : ι → Fin 2 → ℝ} {R_s r_s : ℝ} (hΩ_0 : MeasurableSet Ω_0)
    (hI : MeasurableSet I_N) (hinj : Set.InjOn φ_ax Ω_0) (hpos0 : ∀ q ∈ Ω_0, 0 < q.1)
    (hpost : ∀ q ∈ Ω_0, 0 < (φ_ax q).1) (hφ : ∀ q ∈ Ω_0, HasFDerivWithinAt φ_ax (Matrix.toLin
      (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![X_ax q 0 0, X_ax q 0 2;
      X_ax q 2 0, X_ax q 2 2]).toContinuousLinearMap Ω_0 q) (hX_shape : ∀ q ∈ Ω_0, X_ax q 0 1 = 0
      ∧ X_ax q 1 0 = 0 ∧ X_ax q 1 1 = 1 ∧ X_ax q 1 2 = 0 ∧ X_ax q 2 1 = 0)
    (hdet : ∀ q ∈ Ω_0, 0 < (X_ax q).det) (hJ : ∀ q ∈ Ω_0, J q = curvilinearJacobian
      (Matrix.diagonal ![1, q.1 ^ 2, 1]) (Matrix.diagonal ![1, (φ_ax q).1 ^ 2, 1]) (X_ax q))
    (hP : ∀ q ∈ Ω_0, P q = firstPiolaKirchhoff (J q) (X_ax q) (σ (φ_ax q)))
    (hρ : ∀ q ∈ Ω_0, ρ_0 q = J q * ρ_t (φ_ax q)) (hB : ∀ q ∈ Ω_0, B_0 q = b_t (φ_ax q))
    (hshape : ∀ n, ∀ q ∈ Ω_0, shape_0 n q = shape_t n (φ_ax q))
    (hgrad : ∀ n a, ∀ q ∈ Ω_0, gradShape_0 n a q = gradShape_t n a (φ_ax q) * X_ax q)
    (hsurf : ∀ n a, ∀ s ∈ I_N, (shape_0 n (γ_0 s) * T_bar s a) * axCurveJac γ_0 s =
      (shape_t n (γ_t s) * t_bar s a) * axCurveJac γ_t s)
    (hcomp : ∀ n, (axShifter R_s r_s).mulVec (axVec3 (WNode n)) = axVec3 (wNode n)) :
    discreteAxisymmetricResidual WNode (axNodalResidualTL Ω_0 I_N γ_0 gradShape_0 shape_0 P ρ_0
      B_0 T_bar) = discreteAxisymmetricResidual wNode (axNodalResidualUL (φ_ax '' Ω_0) I_N γ_t
        gradShape_t shape_t σ ρ_t b_t t_bar) := by
  have hW_eq : WNode = wNode := by
    ext n a
    have hv : axVec3 (WNode n) = axVec3 (wNode n) := by
      simpa only [axShifter_mulVec_axVec3] using hcomp n
    fin_cases a <;> [simpa [axVec3_apply] using congrFun hv 0;
      simpa [axVec3_apply] using congrFun hv 2]
  have hres : ∀ n a, axNodalResidualTL Ω_0 I_N γ_0 gradShape_0 shape_0 P ρ_0 B_0 T_bar n a =
      axNodalResidualUL (φ_ax '' Ω_0) I_N γ_t gradShape_t shape_t σ ρ_t b_t t_bar n a := by
    intro n a; rw [axNodalResidualTL_def, axNodalResidualUL_def, axNodalResidualUL_def]; congr 1
    · rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩ_0 hφ hinj]
      refine setIntegral_congr_fun hΩ_0 fun q hq ↦ ?_
      obtain ⟨h01, h10, h11, h12, h21⟩ := hX_shape q hq
      have hdet_eq : (X_ax q).det = X_ax q 0 0 * X_ax q 2 2 - X_ax q 0 2 * X_ax q 2 0 := by
        rw [Matrix.det_fin_three, h01, h10, h11, h12, h21]; ring
      have hfdet : |(Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
            !![X_ax q 0 0, X_ax q 0 2; X_ax q 2 0, X_ax q 2 2]).toContinuousLinearMap.det| =
          (X_ax q).det := by
        rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
          ← hdet_eq, abs_of_pos (hdet q hq)]
      rw [hfdet, smul_eq_mul, hP q hq, hgrad n a q hq, axStressPower_piola_eq
        (isUnit_iff_ne_zero.mpr (hdet q hq).ne'), hρ q hq, hB q hq, hshape n q hq, hJ q hq,
        axJacobian_eq (hpos0 q hq) (hpost q hq)]; field_simp [(hpos0 q hq).ne']
    · exact setIntegral_congr_fun hI fun s hs ↦ hsurf n a s hs
  rw [hW_eq]; simp_rw [discreteAxisymmetricResidual_def, hres]

/-- Incremental displacement chain rule in the `RZ`-plane: when `u = uₙ + Δu ∘ φ` and
`φ(x) = x + u(x)`, `∂_B u^a = ∂_B uₙ^a + ∑_c ∂_c Δu^a (δ^c_B + ∂_B u^c)`. -/
theorem ax_chain_rule_partials {u_n Δu u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hu_n : ∀ a, DifferentiableAt ℝ (u_n a) x₀) (hΔu : ∀ a, DifferentiableAt ℝ (Δu a) (φ x₀))
    (hφ_diff : DifferentiableAt ℝ φ x₀) (hφ_eq : ∀ y c, φ y c = y c + u c y)
    (hu_eq : ∀ y a, u a y = u_n a y + Δu a (φ y)) (a B : Fin 2) :
    Curvilinear.partialDeriv B (u a) x₀ = Curvilinear.partialDeriv B (u_n a) x₀ +
      ∑ c : Fin 2, Curvilinear.partialDeriv c (Δu a) (φ x₀) *
        ((if c = B then 1 else 0) + Curvilinear.partialDeriv B (u c) x₀) := by
  have hcomp : DifferentiableAt ℝ (fun y ↦ Δu a (φ y)) x₀ := (hΔu a).comp x₀ hφ_diff
  rw [show u a = fun y ↦ u_n a y + Δu a (φ y) from funext fun y ↦ hu_eq y a,
    Curvilinear.partialDeriv_add (hu_n a) hcomp B,
    Curvilinear.partialDeriv_comp (hΔu a) hφ_diff B]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hu_c : DifferentiableAt ℝ (u c) x₀ := ((hu_n c).add ((hΔu c).comp x₀
    hφ_diff)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ hu_eq y c)
  have hc_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y c) x₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).differentiableAt
  rw [show (fun y ↦ φ y c) = fun y ↦ y c + u c y from funext fun y ↦ hφ_eq y c,
    Curvilinear.partialDeriv_add hc_diff hu_c B, Curvilinear.partialDeriv_coord]

private theorem ax_metricAdjoint_push {G₀ Gₙ Gₜ A X : Matrix (Fin 3) (Fin 3) ℝ}
    (hGₙ : Gₙ * Gₙ⁻¹ = 1) : X * (A * metricAdjoint G₀ Gₙ A) * metricAdjoint Gₙ Gₜ X =
      (X * A) * metricAdjoint G₀ Gₜ (X * A) := by
  rw [metricAdjoint_def, metricAdjoint_def, metricAdjoint_def]
  calc X * (A * (G₀⁻¹ * Aᵀ * Gₙ)) * (Gₙ⁻¹ * Xᵀ * Gₜ)
      = (X * A) * (G₀⁻¹ * Aᵀ * (Gₙ * Gₙ⁻¹) * Xᵀ * Gₜ) := by simp only [Matrix.mul_assoc]
    _ = (X * A) * (G₀⁻¹ * (X * A)ᵀ * Gₜ) := by
        rw [hGₙ, Matrix.mul_one, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Step-level consistency between Algorithm 1 (UL, lines 2142–2158) and Algorithm 2 (TL, lines
2267–2284): UL incremental updates match TL `X_{0→t}`, `J`, and `b^{e,tr}`. -/
theorem ul_tl_algorithm_step_consistency {R r_n r Δu_r u_r : ℝ}
    {dUnr_dR dUnr_dZ dUnz_dR dUnz_dZ dDur_dr dDur_dz dDuz_dr dDuz_dz : ℝ}
    {dUr_dR dUr_dZ dUz_dR dUz_dZ : ℝ} {X_inc X_e_n G_int : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : 0 < R) (hr_n : 0 < r_n) (hr : 0 < r) (hr_inc : r = r_n + Δu_r) (hr_tot : r = R + u_r)
    (hcr00 : dUr_dR = dUnr_dR + dDur_dr * (1 + dUr_dR) + dDur_dz * dUz_dR)
    (hcr01 : dUr_dZ = dUnr_dZ + dDur_dr * dUr_dZ + dDur_dz * (1 + dUz_dZ))
    (hcr10 : dUz_dR = dUnz_dR + dDuz_dr * (1 + dUr_dR) + dDuz_dz * dUz_dR)
    (hcr11 : dUz_dZ = dUnz_dZ + dDuz_dr * dUr_dZ + dDuz_dz * (1 + dUz_dZ)) (hX_inc_inv : X_inc *
      (axShifter r r_n * (1 - axGradSpatial dDur_dr dDur_dz dDuz_dr dDuz_dz Δu_r r)) = 1) :
    let F_n := axDefGrad dUnr_dR dUnr_dZ dUnz_dR dUnz_dZ; let X_0t_UL := X_inc * F_n
    let X_0t_TL := axShifter R r *
      (1 + axShifter r R * axGradMaterial dUr_dR dUr_dZ dUz_dR dUz_dZ u_r r)
    let G₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, R ^ 2, 1]
    let Gₙ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, r_n ^ 2, 1]
    let Gₜ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, r ^ 2, 1]
    let b_e_n := X_e_n * metricAdjoint G_int Gₙ X_e_n
    X_0t_UL = X_0t_TL ∧ curvilinearJacobian G₀ Gₜ X_0t_UL = curvilinearJacobian G₀ Gₜ X_0t_TL ∧
      X_inc * curvilinearLeftCG G₀ Gₙ F_n * metricAdjoint Gₙ Gₜ X_inc =
        curvilinearLeftCG G₀ Gₜ X_0t_TL ∧ X_inc * b_e_n * metricAdjoint Gₙ Gₜ X_inc =
        (X_inc * X_e_n) * metricAdjoint G_int Gₜ (X_inc * X_e_n) := by
  intro F_n X_0t_UL X_0t_TL G₀ Gₙ Gₜ b_e_n; let F_tot := axDefGrad dUr_dR dUr_dZ dUz_dR dUz_dZ
  have hX_TL : X_0t_TL = F_tot := by
    dsimp only [X_0t_TL, F_tot]; rw [ax_shifter_eq, ax_shifter_eq, axGradMaterial_def,
      axDefGrad_def, ax_sparse_mul, ax_one_add_sparse, ax_sparse_mul]
    apply ax_mat3_ext <;> simp; field_simp [hR.ne', hr.ne']; exact hr_tot.symm
  have hX_inv_mul : (axShifter r r_n *
      (1 - axGradSpatial dDur_dr dDur_dz dDuz_dr dDuz_dz Δu_r r)) * F_tot = F_n := by
    dsimp only [F_tot, F_n]; rw [ax_shifter_eq, axGradSpatial_def, axDefGrad_def, axDefGrad_def,
      ax_one_sub_sparse, ax_sparse_mul, ax_sparse_mul]
    apply ax_mat3_ext <;> simp
    · linarith
    · linarith
    · field_simp [hr_n.ne', hr.ne']; linarith
    · linarith
    · linarith
  have hX_eq : X_0t_UL = X_0t_TL := by
    have hUL : X_0t_UL = F_tot := by
      dsimp only [X_0t_UL]; rw [← hX_inv_mul, ← Matrix.mul_assoc, hX_inc_inv, Matrix.one_mul]
    exact hUL.trans hX_TL.symm
  have hGₙ_inv : Gₙ * Gₙ⁻¹ = 1 := Matrix.mul_nonsing_inv Gₙ (isUnit_iff_ne_zero.mpr
    (by simp [Gₙ, Matrix.det_diagonal, Fin.prod_univ_three, hr_n.ne']))
  have hbe : X_inc * curvilinearLeftCG G₀ Gₙ F_n * metricAdjoint Gₙ Gₜ X_inc =
      curvilinearLeftCG G₀ Gₜ X_0t_TL := by
    rw [← hX_eq, curvilinearLeftCG_def, curvilinearLeftCG_def]
    exact ax_metricAdjoint_push hGₙ_inv
  exact ⟨hX_eq, congrArg (curvilinearJacobian G₀ Gₜ) hX_eq, hbe, ax_metricAdjoint_push hGₙ_inv⟩

end DiscretisationAndWorkflows
end Papers.arxiv_2603_08220
