module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20287.Basic

/-!
# Affine Triangular Interpolation and Dyadic Triangle Strain Estimates

This module formalizes the piecewise affine interpolation construction on planar triangles from
Scardia and Tolotti (`arXiv:2604.20287`, Section 2.2) and the pointwise distance-squared bound
to `\mathrm{SO}(2)` on the dyadic transition triangles `\Delta_{i,k}^{a,n}` and
`\Delta_{i,k}^{b,n}` (Section 2.4).

## Main declarations

* `matMulVec`: matrix-vector product `A x` on `EuclideanSpace ℝ (Fin 2)`.
* `triDet`, `interpTriangleGrad`, `interpTriangle`: planar triangle determinant, constant
  interpolation gradient `\nabla I_\Delta`, and affine interpolation map `I_\Delta`.
* `interpTriangle_at_p₁`, `interpTriangle_at_p₂`, `interpTriangle_at_p₃`: vertex interpolation
  identities.
* `interpTriangleGrad_add_const`, `interpTriangleGrad_affine_shift`: translation invariance and
  linear-map equivariance of `\nabla I_\Delta`.
* `sideSign`, `grainAngle`, `gradDeltaA`, `gradDeltaB`, `defDeltaA`, `defDeltaB`: affine
  deformations and constant gradients on the dyadic triangles `\Delta_{i,k}^{a,n}` and
  `\Delta_{i,k}^{b,n}`.
* `gradDeltaA_eq`, `gradDeltaB_eq`: explicit rank-one perturbations of `R_{\theta_i}` on dyadic
  triangles.
* `distSqSO2_gradDeltaA_le`, `distSqSO2_gradDeltaB_le`: pointwise upper bounds on
  `\mathrm{dist}^2(\beta, \mathrm{SO}(2))` in `\Delta_{i,k}^{a,n}` and `\Delta_{i,k}^{b,n}`.

## Source correspondence

* `main.tex`, Section 2.2 (Eqs. (10)--(11), `\Delta_{i,k}^{a,n}`, `\Delta_{i,k}^{b,n}`) and
  Section 2.4 (Eq. (17)).
-/

@[expose] public section

namespace Papers.arxiv_2604_20287

open scoped Matrix

/-- Matrix-vector product `A x \in \mathbb{R}^2` for `A \in \mathbb{R}^{2 \times 2}` and
`x \in \mathbb{R}^2`. -/
noncomputable def matMulVec (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkVec (A 0 0 * x 0 + A 0 1 * x 1) (A 1 0 * x 0 + A 1 1 * x 1)

@[simp]
theorem matMulVec_apply_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    matMulVec A x 0 = A 0 0 * x 0 + A 0 1 * x 1 := rfl

@[simp]
theorem matMulVec_apply_one (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    matMulVec A x 1 = A 1 0 * x 0 + A 1 1 * x 1 := rfl

theorem matMulVec_sub (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    matMulVec A (x - y) = matMulVec A x - matMulVec A y := by
  ext <;> simp <;> ring

/-- Signed twice-area determinant `\det(p_2 - p_1, p_3 - p_1)` of a planar triangle
`(p_1, p_2, p_3)`. -/
def triDet (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₃ 0 - p₁ 0) * (p₂ 1 - p₁ 1)

/-- Constant gradient `\nabla I_\Delta` of the affine interpolation on `(p_1, p_2, p_3)` with
vertex values `(v_1, v_2, v_3)`. -/
noncomputable def interpTriangleGrad
    (p₁ p₂ p₃ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (triDet p₁ p₂ p₃)⁻¹ •
    (rankOne v₁ (mkVec ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0))) +
     rankOne v₂ (mkVec (p₃ 1 - p₁ 1) (-(p₃ 0 - p₁ 0))) +
     rankOne v₃ (mkVec (-(p₂ 1 - p₁ 1)) (p₂ 0 - p₁ 0)))

/-- Affine triangular interpolation map `I_\Delta(x)` taking values `v_1, v_2, v_3` at
`p_1, p_2, p_3`. -/
noncomputable def interpTriangle
    (p₁ p₂ p₃ v₁ v₂ v₃ x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v₁ + mkVec
    (interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃ 0 0 * (x 0 - p₁ 0) +
     interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃ 0 1 * (x 1 - p₁ 1))
    (interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃ 1 0 * (x 0 - p₁ 0) +
     interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃ 1 1 * (x 1 - p₁ 1))

theorem interpTriangle_eq_add_matMulVec
    (p₁ p₂ p₃ v₁ v₂ v₃ x : EuclideanSpace ℝ (Fin 2)) :
    interpTriangle p₁ p₂ p₃ v₁ v₂ v₃ x =
      v₁ + matMulVec (interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃) (x - p₁) := rfl

theorem interpTriangle_sub
    (p₁ p₂ p₃ v₁ v₂ v₃ x y : EuclideanSpace ℝ (Fin 2)) :
    interpTriangle p₁ p₂ p₃ v₁ v₂ v₃ x - interpTriangle p₁ p₂ p₃ v₁ v₂ v₃ y =
      matMulVec (interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃) (x - y) := by
  ext <;> simp [interpTriangle] <;> ring

/-- The affine interpolation `I_\Delta` attains `v_1` at `p_1`. -/
theorem interpTriangle_at_p₁ (p₁ p₂ p₃ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    interpTriangle p₁ p₂ p₃ v₁ v₂ v₃ p₁ = v₁ := by
  ext <;> simp [interpTriangle]

/-- The affine interpolation `I_\Delta` attains `v_2` at `p_2` when `\det P \neq 0`. -/
theorem interpTriangle_at_p₂
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (hdet : triDet p₁ p₂ p₃ ≠ 0)
    (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    interpTriangle p₁ p₂ p₃ v₁ v₂ v₃ p₂ = v₂ := by
  ext
  · simp only [PiLp.add_apply, interpTriangle, interpTriangleGrad, Matrix.smul_apply,
      Matrix.add_apply, rankOne_apply, mkVec_apply_zero, mkVec_apply_one, smul_eq_mul]
    have h :
        (((v₁ 0 * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + v₂ 0 * (p₃ 1 - p₁ 1) +
            v₃ 0 * -(p₂ 1 - p₁ 1)) * (p₂ 0 - p₁ 0) +
          (v₁ 0 * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + v₂ 0 * -(p₃ 0 - p₁ 0) +
            v₃ 0 * (p₂ 0 - p₁ 0)) * (p₂ 1 - p₁ 1))) =
        (v₂ 0 - v₁ 0) * triDet p₁ p₂ p₃ := by
      unfold triDet; ring
    calc
      v₁ 0 + ((triDet p₁ p₂ p₃)⁻¹ *
          (v₁ 0 * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + v₂ 0 * (p₃ 1 - p₁ 1) +
            v₃ 0 * -(p₂ 1 - p₁ 1)) * (p₂ 0 - p₁ 0) +
        (triDet p₁ p₂ p₃)⁻¹ *
          (v₁ 0 * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + v₂ 0 * -(p₃ 0 - p₁ 0) +
            v₃ 0 * (p₂ 0 - p₁ 0)) * (p₂ 1 - p₁ 1)) =
        v₁ 0 + (triDet p₁ p₂ p₃)⁻¹ * ((v₂ 0 - v₁ 0) * triDet p₁ p₂ p₃) := by
          rw [← h]; ring
      _ = v₂ 0 := by
          field_simp [hdet]; ring
  · simp only [PiLp.add_apply, interpTriangle, interpTriangleGrad, Matrix.smul_apply,
      Matrix.add_apply, rankOne_apply, mkVec_apply_zero, mkVec_apply_one, smul_eq_mul]
    have h :
        (((v₁ 1 * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + v₂ 1 * (p₃ 1 - p₁ 1) +
            v₃ 1 * -(p₂ 1 - p₁ 1)) * (p₂ 0 - p₁ 0) +
          (v₁ 1 * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + v₂ 1 * -(p₃ 0 - p₁ 0) +
            v₃ 1 * (p₂ 0 - p₁ 0)) * (p₂ 1 - p₁ 1))) =
        (v₂ 1 - v₁ 1) * triDet p₁ p₂ p₃ := by
      unfold triDet; ring
    calc
      v₁ 1 + ((triDet p₁ p₂ p₃)⁻¹ *
          (v₁ 1 * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + v₂ 1 * (p₃ 1 - p₁ 1) +
            v₃ 1 * -(p₂ 1 - p₁ 1)) * (p₂ 0 - p₁ 0) +
        (triDet p₁ p₂ p₃)⁻¹ *
          (v₁ 1 * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + v₂ 1 * -(p₃ 0 - p₁ 0) +
            v₃ 1 * (p₂ 0 - p₁ 0)) * (p₂ 1 - p₁ 1)) =
        v₁ 1 + (triDet p₁ p₂ p₃)⁻¹ * ((v₂ 1 - v₁ 1) * triDet p₁ p₂ p₃) := by
          rw [← h]; ring
      _ = v₂ 1 := by
          field_simp [hdet]; ring

/-- The affine interpolation `I_\Delta` attains `v_3` at `p_3` when `\det P \neq 0`. -/
theorem interpTriangle_at_p₃
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (hdet : triDet p₁ p₂ p₃ ≠ 0)
    (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    interpTriangle p₁ p₂ p₃ v₁ v₂ v₃ p₃ = v₃ := by
  ext
  · simp only [PiLp.add_apply, interpTriangle, interpTriangleGrad, Matrix.smul_apply,
      Matrix.add_apply, rankOne_apply, mkVec_apply_zero, mkVec_apply_one, smul_eq_mul]
    have h :
        (((v₁ 0 * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + v₂ 0 * (p₃ 1 - p₁ 1) +
            v₃ 0 * -(p₂ 1 - p₁ 1)) * (p₃ 0 - p₁ 0) +
          (v₁ 0 * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + v₂ 0 * -(p₃ 0 - p₁ 0) +
            v₃ 0 * (p₂ 0 - p₁ 0)) * (p₃ 1 - p₁ 1))) =
        (v₃ 0 - v₁ 0) * triDet p₁ p₂ p₃ := by
      unfold triDet; ring
    calc
      v₁ 0 + ((triDet p₁ p₂ p₃)⁻¹ *
          (v₁ 0 * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + v₂ 0 * (p₃ 1 - p₁ 1) +
            v₃ 0 * -(p₂ 1 - p₁ 1)) * (p₃ 0 - p₁ 0) +
        (triDet p₁ p₂ p₃)⁻¹ *
          (v₁ 0 * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + v₂ 0 * -(p₃ 0 - p₁ 0) +
            v₃ 0 * (p₂ 0 - p₁ 0)) * (p₃ 1 - p₁ 1)) =
        v₁ 0 + (triDet p₁ p₂ p₃)⁻¹ * ((v₃ 0 - v₁ 0) * triDet p₁ p₂ p₃) := by
          rw [← h]; ring
      _ = v₃ 0 := by
          field_simp [hdet]; ring
  · simp only [PiLp.add_apply, interpTriangle, interpTriangleGrad, Matrix.smul_apply,
      Matrix.add_apply, rankOne_apply, mkVec_apply_zero, mkVec_apply_one, smul_eq_mul]
    have h :
        (((v₁ 1 * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + v₂ 1 * (p₃ 1 - p₁ 1) +
            v₃ 1 * -(p₂ 1 - p₁ 1)) * (p₃ 0 - p₁ 0) +
          (v₁ 1 * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + v₂ 1 * -(p₃ 0 - p₁ 0) +
            v₃ 1 * (p₂ 0 - p₁ 0)) * (p₃ 1 - p₁ 1))) =
        (v₃ 1 - v₁ 1) * triDet p₁ p₂ p₃ := by
      unfold triDet; ring
    calc
      v₁ 1 + ((triDet p₁ p₂ p₃)⁻¹ *
          (v₁ 1 * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + v₂ 1 * (p₃ 1 - p₁ 1) +
            v₃ 1 * -(p₂ 1 - p₁ 1)) * (p₃ 0 - p₁ 0) +
        (triDet p₁ p₂ p₃)⁻¹ *
          (v₁ 1 * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + v₂ 1 * -(p₃ 0 - p₁ 0) +
            v₃ 1 * (p₂ 0 - p₁ 0)) * (p₃ 1 - p₁ 1)) =
        v₁ 1 + (triDet p₁ p₂ p₃)⁻¹ * ((v₃ 1 - v₁ 1) * triDet p₁ p₂ p₃) := by
          rw [← h]; ring
      _ = v₃ 1 := by
          field_simp [hdet]; ring

/-- Adding a common translation vector `c` to all three vertex values leaves `\nabla I_\Delta`
unchanged. -/
theorem interpTriangleGrad_add_const
    (p₁ p₂ p₃ v₁ v₂ v₃ c : EuclideanSpace ℝ (Fin 2)) :
    interpTriangleGrad p₁ p₂ p₃ (v₁ + c) (v₂ + c) (v₃ + c) =
      interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃ := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    · simp only [interpTriangleGrad, Matrix.smul_apply, Matrix.add_apply, rankOne_apply,
        PiLp.add_apply, Fin.zero_eta, Fin.mk_one, mkVec_apply_zero, mkVec_apply_one, smul_eq_mul]
      congr 1
      ring

/-- If `v_j = A p_j + w_j` for `j = 1, 2, 3`, then `\nabla I_\Delta = A + \nabla I_\Delta^w`. -/
theorem interpTriangleGrad_affine_shift
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (hdet : triDet p₁ p₂ p₃ ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 2)) :
    interpTriangleGrad p₁ p₂ p₃
      (matMulVec A p₁ + w₁) (matMulVec A p₂ + w₂) (matMulVec A p₃ + w₃) =
      A + interpTriangleGrad p₁ p₂ p₃ w₁ w₂ w₃ := by
  ext r s
  have h0 :
      ∀ a₀ a₁ u₁ u₂ u₃ : ℝ,
        ((a₀ * p₁ 0 + a₁ * p₁ 1 + u₁) * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) +
          (a₀ * p₂ 0 + a₁ * p₂ 1 + u₂) * (p₃ 1 - p₁ 1) +
          (a₀ * p₃ 0 + a₁ * p₃ 1 + u₃) * -(p₂ 1 - p₁ 1)) =
        a₀ * triDet p₁ p₂ p₃ +
          (u₁ * ((p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1)) + u₂ * (p₃ 1 - p₁ 1) +
            u₃ * -(p₂ 1 - p₁ 1)) := by
    intro a₀ a₁ u₁ u₂ u₃; unfold triDet; ring
  have h1 :
      ∀ a₀ a₁ u₁ u₂ u₃ : ℝ,
        ((a₀ * p₁ 0 + a₁ * p₁ 1 + u₁) * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) +
          (a₀ * p₂ 0 + a₁ * p₂ 1 + u₂) * -(p₃ 0 - p₁ 0) +
          (a₀ * p₃ 0 + a₁ * p₃ 1 + u₃) * (p₂ 0 - p₁ 0)) =
        a₁ * triDet p₁ p₂ p₃ +
          (u₁ * ((p₃ 0 - p₁ 0) - (p₂ 0 - p₁ 0)) + u₂ * -(p₃ 0 - p₁ 0) +
            u₃ * (p₂ 0 - p₁ 0)) := by
    intro a₀ a₁ u₁ u₂ u₃; unfold triDet; ring
  fin_cases r <;> fin_cases s
  · simp only [interpTriangleGrad, rankOne_apply, Fin.zero_eta,
      matMulVec_apply_zero, mkVec_apply_zero, Matrix.smul_apply, Matrix.add_apply,
      PiLp.add_apply, smul_eq_mul]
    rw [h0, mul_add]
    congr 1
    field_simp [hdet]
  · simp only [interpTriangleGrad, rankOne_apply, Fin.zero_eta, Fin.mk_one,
      matMulVec_apply_zero, mkVec_apply_one, Matrix.smul_apply, Matrix.add_apply,
      PiLp.add_apply, smul_eq_mul]
    rw [h1, mul_add]
    congr 1
    field_simp [hdet]
  · simp only [interpTriangleGrad, rankOne_apply, Fin.zero_eta, Fin.mk_one,
      matMulVec_apply_one, mkVec_apply_zero, Matrix.smul_apply, Matrix.add_apply,
      PiLp.add_apply, smul_eq_mul]
    rw [h0, mul_add]
    congr 1
    field_simp [hdet]
  · simp only [interpTriangleGrad, rankOne_apply, Fin.mk_one,
      matMulVec_apply_one, mkVec_apply_one, Matrix.smul_apply, Matrix.add_apply,
      PiLp.add_apply, smul_eq_mul]
    rw [h1, mul_add]
    congr 1
    field_simp [hdet]

/-- Strip sign `(-1)^{i+1}` encoded for `i : Fin 2` (`1` for `i = 0`, `-1` for `i = 1`). -/
def sideSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- Grain rotation angle `\theta_i = (-1)^i \theta` encoded for `i : Fin 2` (`-\theta` for
`i = 0`, `\theta` for `i = 1`). -/
def grainAngle (i : Fin 2) (θ : ℝ) : ℝ := if i = 0 then -θ else θ

@[simp]
theorem sideSign_zero : sideSign 0 = 1 := rfl

@[simp]
theorem sideSign_one : sideSign 1 = -1 := rfl

@[simp]
theorem grainAngle_zero (θ : ℝ) : grainAngle 0 θ = -θ := rfl

@[simp]
theorem grainAngle_one (θ : ℝ) : grainAngle 1 θ = θ := rfl

theorem sideSign_eq_one_or_neg_one (i : Fin 2) : sideSign i = 1 ∨ sideSign i = -1 := by
  fin_cases i
  · exact Or.inl sideSign_zero
  · exact Or.inr sideSign_one

theorem sideSign_mul_self (i : Fin 2) : sideSign i * sideSign i = 1 := by
  fin_cases i <;> norm_num [sideSign]

theorem sideSign_ne_zero (i : Fin 2) : sideSign i ≠ 0 := by
  fin_cases i <;> norm_num [sideSign]

/-- Constant gradient `\nabla I_{\Delta_{i,k}^{a,n}}` on the upper dyadic triangle
`\Delta_{i,k}^{a,n}`. -/
noncomputable def gradDeltaA (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  let p₂ := mkVec (sideSign i * rCurr) rCurr + t
  let p₃ := mkVec (sideSign i * rPrev) rPrev + t
  let R := rotMat (grainAngle i θ)
  let v₁ := matMulVec R p₁ + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b
  let v₂ := matMulVec R p₂ + (sideSign i * (k : ℝ) * τ * eps) • b
  let v₃ := matMulVec R p₃ + (sideSign i * (k : ℝ) * τ * eps) • b
  interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃

/-- Constant gradient `\nabla I_{\Delta_{i,k}^{b,n}}` on the lower dyadic triangle
`\Delta_{i,k}^{b,n}`. -/
noncomputable def gradDeltaB (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  let p₂ := mkVec (sideSign i * rCurr) (-rCurr) + t
  let p₃ := mkVec (sideSign i * rCurr) rCurr + t
  let R := rotMat (grainAngle i θ)
  let v₁ := matMulVec R p₁ + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b
  let v₂ := matMulVec R p₂ + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b
  let v₃ := matMulVec R p₃ + (sideSign i * (k : ℝ) * τ * eps) • b
  interpTriangleGrad p₁ p₂ p₃ v₁ v₂ v₃

/-- Affine deformation `I_{\Delta_{i,k}^{a,n}}` on the upper dyadic triangle
`\Delta_{i,k}^{a,n}`. -/
noncomputable def defDeltaA (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  let p₂ := mkVec (sideSign i * rCurr) rCurr + t
  let p₃ := mkVec (sideSign i * rPrev) rPrev + t
  let R := rotMat (grainAngle i θ)
  let v₁ := matMulVec R p₁ + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b
  let v₂ := matMulVec R p₂ + (sideSign i * (k : ℝ) * τ * eps) • b
  let v₃ := matMulVec R p₃ + (sideSign i * (k : ℝ) * τ * eps) • b
  interpTriangle p₁ p₂ p₃ v₁ v₂ v₃ x

/-- Affine deformation `I_{\Delta_{i,k}^{b,n}}` on the lower dyadic triangle
`\Delta_{i,k}^{b,n}`. -/
noncomputable def defDeltaB (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  let p₂ := mkVec (sideSign i * rCurr) (-rCurr) + t
  let p₃ := mkVec (sideSign i * rCurr) rCurr + t
  let R := rotMat (grainAngle i θ)
  let v₁ := matMulVec R p₁ + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b
  let v₂ := matMulVec R p₂ + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b
  let v₃ := matMulVec R p₃ + (sideSign i * (k : ℝ) * τ * eps) • b
  interpTriangle p₁ p₂ p₃ v₁ v₂ v₃ x

/-- `defDeltaA` is affine with constant gradient `gradDeltaA`. -/
theorem defDeltaA_sub (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) :
    defDeltaA i θ τ eps rPrev rCurr b t k x - defDeltaA i θ τ eps rPrev rCurr b t k y =
      matMulVec (gradDeltaA i θ τ eps rPrev rCurr b t k) (x - y) :=
  interpTriangle_sub _ _ _ _ _ _ x y

/-- `defDeltaB` is affine with constant gradient `gradDeltaB`. -/
theorem defDeltaB_sub (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) :
    defDeltaB i θ τ eps rPrev rCurr b t k x - defDeltaB i θ τ eps rPrev rCurr b t k y =
      matMulVec (gradDeltaB i θ τ eps rPrev rCurr b t k) (x - y) :=
  interpTriangle_sub _ _ _ _ _ _ x y

/-- The gradient `gradDeltaA` of `defDeltaA` is independent of the square index `k`. -/
theorem gradDeltaA_indep_k (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : ℕ) :
    gradDeltaA i θ τ eps rPrev rCurr b t k₁ = gradDeltaA i θ τ eps rPrev rCurr b t k₂ := by
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  let p₂ := mkVec (sideSign i * rCurr) rCurr + t
  let p₃ := mkVec (sideSign i * rPrev) rPrev + t
  let R := rotMat (grainAngle i θ)
  let δ := (sideSign i * τ * eps) • b
  let c₁ := (sideSign i * (k₁ : ℝ) * τ * eps) • b
  let c₂ := (sideSign i * (k₂ : ℝ) * τ * eps) • b
  have h₁ :
      gradDeltaA i θ τ eps rPrev rCurr b t k₁ =
        interpTriangleGrad p₁ p₂ p₃ (matMulVec R p₁ + δ) (matMulVec R p₂) (matMulVec R p₃) := by
    have hv₁ : matMulVec R p₁ + (sideSign i * ((k₁ : ℝ) + 1) * τ * eps) • b =
        (matMulVec R p₁ + δ) + c₁ := by
      ext <;> simp [δ, c₁] <;> ring
    have hv₂ : matMulVec R p₂ + (sideSign i * (k₁ : ℝ) * τ * eps) • b = matMulVec R p₂ + c₁ := rfl
    have hv₃ : matMulVec R p₃ + (sideSign i * (k₁ : ℝ) * τ * eps) • b = matMulVec R p₃ + c₁ := rfl
    dsimp only [gradDeltaA]
    rw [hv₁, hv₂, hv₃, interpTriangleGrad_add_const]
  have h₂ :
      gradDeltaA i θ τ eps rPrev rCurr b t k₂ =
        interpTriangleGrad p₁ p₂ p₃ (matMulVec R p₁ + δ) (matMulVec R p₂) (matMulVec R p₃) := by
    have hv₁ : matMulVec R p₁ + (sideSign i * ((k₂ : ℝ) + 1) * τ * eps) • b =
        (matMulVec R p₁ + δ) + c₂ := by
      ext <;> simp [δ, c₂] <;> ring
    have hv₂ : matMulVec R p₂ + (sideSign i * (k₂ : ℝ) * τ * eps) • b = matMulVec R p₂ + c₂ := rfl
    have hv₃ : matMulVec R p₃ + (sideSign i * (k₂ : ℝ) * τ * eps) • b = matMulVec R p₃ + c₂ := rfl
    dsimp only [gradDeltaA]
    rw [hv₁, hv₂, hv₃, interpTriangleGrad_add_const]
  rw [h₁, h₂]

/-- The gradient `gradDeltaB` of `defDeltaB` is independent of the square index `k`. -/
theorem gradDeltaB_indep_k (i : Fin 2) (θ τ eps rPrev rCurr : ℝ)
    (b t : EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : ℕ) :
    gradDeltaB i θ τ eps rPrev rCurr b t k₁ = gradDeltaB i θ τ eps rPrev rCurr b t k₂ := by
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  let p₂ := mkVec (sideSign i * rCurr) (-rCurr) + t
  let p₃ := mkVec (sideSign i * rCurr) rCurr + t
  let R := rotMat (grainAngle i θ)
  let δ := (sideSign i * τ * eps) • b
  let c₁ := (sideSign i * (k₁ : ℝ) * τ * eps) • b
  let c₂ := (sideSign i * (k₂ : ℝ) * τ * eps) • b
  have h₁ :
      gradDeltaB i θ τ eps rPrev rCurr b t k₁ =
        interpTriangleGrad p₁ p₂ p₃
          (matMulVec R p₁ + δ) (matMulVec R p₂ + δ) (matMulVec R p₃) := by
    have hv₁ : matMulVec R p₁ + (sideSign i * ((k₁ : ℝ) + 1) * τ * eps) • b =
        (matMulVec R p₁ + δ) + c₁ := by
      ext <;> simp [δ, c₁] <;> ring
    have hv₂ : matMulVec R p₂ + (sideSign i * ((k₁ : ℝ) + 1) * τ * eps) • b =
        (matMulVec R p₂ + δ) + c₁ := by
      ext <;> simp [δ, c₁] <;> ring
    have hv₃ : matMulVec R p₃ + (sideSign i * (k₁ : ℝ) * τ * eps) • b = matMulVec R p₃ + c₁ := rfl
    dsimp only [gradDeltaB]
    rw [hv₁, hv₂, hv₃, interpTriangleGrad_add_const]
  have h₂ :
      gradDeltaB i θ τ eps rPrev rCurr b t k₂ =
        interpTriangleGrad p₁ p₂ p₃
          (matMulVec R p₁ + δ) (matMulVec R p₂ + δ) (matMulVec R p₃) := by
    have hv₁ : matMulVec R p₁ + (sideSign i * ((k₂ : ℝ) + 1) * τ * eps) • b =
        (matMulVec R p₁ + δ) + c₂ := by
      ext <;> simp [δ, c₂] <;> ring
    have hv₂ : matMulVec R p₂ + (sideSign i * ((k₂ : ℝ) + 1) * τ * eps) • b =
        (matMulVec R p₂ + δ) + c₂ := by
      ext <;> simp [δ, c₂] <;> ring
    have hv₃ : matMulVec R p₃ + (sideSign i * (k₂ : ℝ) * τ * eps) • b = matMulVec R p₃ + c₂ := rfl
    dsimp only [gradDeltaB]
    rw [hv₁, hv₂, hv₃, interpTriangleGrad_add_const]
  rw [h₁, h₂]

private lemma triDet_deltaA_eq (i : Fin 2) {rPrev rCurr : ℝ} (hr_rel : rCurr = 2 * rPrev)
    (t : EuclideanSpace ℝ (Fin 2)) :
    triDet
      (mkVec (sideSign i * rPrev) (-rPrev) + t)
      (mkVec (sideSign i * rCurr) rCurr + t)
      (mkVec (sideSign i * rPrev) rPrev + t) =
      2 * sideSign i * rPrev ^ 2 := by
  simp only [triDet, PiLp.add_apply, mkVec_apply_zero, mkVec_apply_one, hr_rel]
  ring

private lemma triDet_deltaB_eq (i : Fin 2) {rPrev rCurr : ℝ} (hr_rel : rCurr = 2 * rPrev)
    (t : EuclideanSpace ℝ (Fin 2)) :
    triDet
      (mkVec (sideSign i * rPrev) (-rPrev) + t)
      (mkVec (sideSign i * rCurr) (-rCurr) + t)
      (mkVec (sideSign i * rCurr) rCurr + t) =
      4 * sideSign i * rPrev ^ 2 := by
  simp only [triDet, PiLp.add_apply, mkVec_apply_zero, mkVec_apply_one, hr_rel]
  ring

/-- Explicit formula for `\nabla I_{\Delta_{i,k}^{a,n}}` when `r_n = 2 r_{n-1} \neq 0`. -/
theorem gradDeltaA_eq (i : Fin 2) (θ τ eps : ℝ) {rPrev rCurr : ℝ}
    (hr : rPrev ≠ 0) (hr_rel : rCurr = 2 * rPrev)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    gradDeltaA i θ τ eps rPrev rCurr b t k =
      rotMat (grainAngle i θ) + (τ * eps / rCurr) • rankOne b (mkVec 1 (-sideSign i)) := by
  rw [gradDeltaA_indep_k i θ τ eps rPrev rCurr b t k 0]
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  let p₂ := mkVec (sideSign i * rCurr) rCurr + t
  let p₃ := mkVec (sideSign i * rPrev) rPrev + t
  let R := rotMat (grainAngle i θ)
  let δ := (sideSign i * τ * eps) • b
  have hdet : triDet p₁ p₂ p₃ ≠ 0 := by
    rw [triDet_deltaA_eq i hr_rel t]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sideSign_ne_zero i)) (pow_ne_zero 2 hr)
  have h0 : gradDeltaA i θ τ eps rPrev rCurr b t 0 =
      R + interpTriangleGrad p₁ p₂ p₃ δ 0 0 := by
    have hv₁ : matMulVec R p₁ + (sideSign i * ((0 : ℕ) + 1) * τ * eps) • b =
        matMulVec R p₁ + δ := by
      ext <;> simp [δ]
    have hv₂ : matMulVec R p₂ + (sideSign i * ((0 : ℕ) : ℝ) * τ * eps) • b =
        matMulVec R p₂ + 0 := by
      ext <;> simp
    have hv₃ : matMulVec R p₃ + (sideSign i * ((0 : ℕ) : ℝ) * τ * eps) • b =
        matMulVec R p₃ + 0 := by
      ext <;> simp
    dsimp only [gradDeltaA]
    rw [hv₁, hv₂, hv₃, interpTriangleGrad_affine_shift hdet]
  rw [h0]
  congr 1
  ext r c
  have hdet_val : triDet p₁ p₂ p₃ = 2 * sideSign i * rPrev ^ 2 := triDet_deltaA_eq i hr_rel t
  fin_cases r <;> fin_cases c <;>
    · simp only [interpTriangleGrad, rankOne_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
      rw [hdet_val]
      simp only [δ, p₁, p₂, p₃, PiLp.zero_apply, PiLp.smul_apply, PiLp.add_apply,
        Fin.zero_eta, Fin.mk_one, mkVec_apply_zero, mkVec_apply_one, smul_eq_mul, hr_rel]
      field_simp [hr, sideSign_ne_zero i]
      ring_nf

/-- Explicit formula for `\nabla I_{\Delta_{i,k}^{b,n}}` when `r_n = 2 r_{n-1} \neq 0`. -/
theorem gradDeltaB_eq (i : Fin 2) (θ τ eps : ℝ) {rPrev rCurr : ℝ}
    (hr : rPrev ≠ 0) (hr_rel : rCurr = 2 * rPrev)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    gradDeltaB i θ τ eps rPrev rCurr b t k =
      rotMat (grainAngle i θ) +
        (τ * eps / (2 * rCurr)) • rankOne b (mkVec (-1) (-sideSign i)) := by
  rw [gradDeltaB_indep_k i θ τ eps rPrev rCurr b t k 0]
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  let p₂ := mkVec (sideSign i * rCurr) (-rCurr) + t
  let p₃ := mkVec (sideSign i * rCurr) rCurr + t
  let R := rotMat (grainAngle i θ)
  let δ := (sideSign i * τ * eps) • b
  have hdet : triDet p₁ p₂ p₃ ≠ 0 := by
    rw [triDet_deltaB_eq i hr_rel t]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sideSign_ne_zero i)) (pow_ne_zero 2 hr)
  have h0 : gradDeltaB i θ τ eps rPrev rCurr b t 0 =
      R + interpTriangleGrad p₁ p₂ p₃ δ δ 0 := by
    have hv₁ : matMulVec R p₁ + (sideSign i * ((0 : ℕ) + 1) * τ * eps) • b =
        matMulVec R p₁ + δ := by
      ext <;> simp [δ]
    have hv₂ : matMulVec R p₂ + (sideSign i * ((0 : ℕ) + 1) * τ * eps) • b =
        matMulVec R p₂ + δ := by
      ext <;> simp [δ]
    have hv₃ : matMulVec R p₃ + (sideSign i * ((0 : ℕ) : ℝ) * τ * eps) • b =
        matMulVec R p₃ + 0 := by
      ext <;> simp
    dsimp only [gradDeltaB]
    rw [hv₁, hv₂, hv₃, interpTriangleGrad_affine_shift hdet]
  rw [h0]
  congr 1
  ext r c
  have hdet_val : triDet p₁ p₂ p₃ = 4 * sideSign i * rPrev ^ 2 := triDet_deltaB_eq i hr_rel t
  fin_cases r <;> fin_cases c <;>
    · simp only [interpTriangleGrad, rankOne_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
      rw [hdet_val]
      simp only [δ, p₁, p₂, p₃, PiLp.zero_apply, PiLp.smul_apply, PiLp.add_apply,
        Fin.zero_eta, Fin.mk_one, mkVec_apply_zero, mkVec_apply_one, smul_eq_mul, hr_rel]
      field_simp [hr, sideSign_ne_zero i]
      ring_nf

/-- Explicit affine formula for `I_{\Delta_{i,k}^{a,n}}(x)` when `r_n = 2 r_{n-1} \neq 0`:
`I_{\Delta_{i,k}^{a,n}}(x) = R_i x + (-1)^{i+1} k \tau\varepsilon b_i +
((-1)^{i+1} \tau\varepsilon / r_n) ((-1)^{i+1} y_0 - y_1) b_i`, where `y = x - t`. -/
theorem defDeltaA_eq (i : Fin 2) (θ τ eps : ℝ) {rPrev rCurr : ℝ}
    (hr : rPrev ≠ 0) (hr_rel : rCurr = 2 * rPrev)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    let y := x - t
    defDeltaA i θ τ eps rPrev rCurr b t k x =
      matMulVec (rotMat (grainAngle i θ)) x +
        (sideSign i * (k : ℝ) * τ * eps +
          sideSign i * (τ * eps / rCurr) * (sideSign i * y 0 - y 1)) • b := by
  intro y
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  have hsub := defDeltaA_sub i θ τ eps rPrev rCurr b t k x p₁
  have hp₁ : defDeltaA i θ τ eps rPrev rCurr b t k p₁ =
      matMulVec (rotMat (grainAngle i θ)) p₁ +
        (sideSign i * ((k : ℝ) + 1) * τ * eps) • b :=
    interpTriangle_at_p₁ _ _ _ _ _ _
  have hgrad := gradDeltaA_eq i θ τ eps hr hr_rel b t k
  have hval : defDeltaA i θ τ eps rPrev rCurr b t k x =
      defDeltaA i θ τ eps rPrev rCurr b t k p₁ +
        matMulVec (gradDeltaA i θ τ eps rPrev rCurr b t k) (x - p₁) := by
    rw [← hsub]; abel
  rw [hval, hp₁, hgrad]
  rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
    ext <;>
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, matMulVec_apply_zero,
        matMulVec_apply_one, Matrix.add_apply, Matrix.smul_apply, rankOne_apply,
        mkVec_apply_zero, mkVec_apply_one, smul_eq_mul, p₁, y, hr_rel, hs]
      field_simp [hr]
      ring

/-- Explicit affine formula for `I_{\Delta_{i,k}^{b,n}}(x)` when `r_n = 2 r_{n-1} \neq 0`:
`I_{\Delta_{i,k}^{b,n}}(x) = R_i x + (-1)^{i+1} (k + 1) \tau\varepsilon b_i -
((-1)^{i+1} \tau\varepsilon / (2 r_n)) ((-1)^{i+1} y_0 + y_1) b_i`, where `y = x - t`. -/
theorem defDeltaB_eq (i : Fin 2) (θ τ eps : ℝ) {rPrev rCurr : ℝ}
    (hr : rPrev ≠ 0) (hr_rel : rCurr = 2 * rPrev)
    (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    let y := x - t
    defDeltaB i θ τ eps rPrev rCurr b t k x =
      matMulVec (rotMat (grainAngle i θ)) x +
        (sideSign i * ((k : ℝ) + 1) * τ * eps -
          sideSign i * (τ * eps / (2 * rCurr)) * (sideSign i * y 0 + y 1)) • b := by
  intro y
  let p₁ := mkVec (sideSign i * rPrev) (-rPrev) + t
  have hsub := defDeltaB_sub i θ τ eps rPrev rCurr b t k x p₁
  have hp₁ : defDeltaB i θ τ eps rPrev rCurr b t k p₁ =
      matMulVec (rotMat (grainAngle i θ)) p₁ +
        (sideSign i * ((k : ℝ) + 1) * τ * eps) • b :=
    interpTriangle_at_p₁ _ _ _ _ _ _
  have hgrad := gradDeltaB_eq i θ τ eps hr hr_rel b t k
  have hval : defDeltaB i θ τ eps rPrev rCurr b t k x =
      defDeltaB i θ τ eps rPrev rCurr b t k p₁ +
        matMulVec (gradDeltaB i θ τ eps rPrev rCurr b t k) (x - p₁) := by
    rw [← hsub]; abel
  rw [hval, hp₁, hgrad]
  rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
    ext <;>
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, matMulVec_apply_zero,
        matMulVec_apply_one, Matrix.add_apply, Matrix.smul_apply, rankOne_apply,
        mkVec_apply_zero, mkVec_apply_one, smul_eq_mul, p₁, y, hr_rel, hs]
      field_simp [hr]
      ring

private lemma frobeniusNormSq_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNormSq (c • A) = c ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- Pointwise bound `\mathrm{dist}^2(\nabla I_{\Delta_{i,k}^{a,n}}, \mathrm{SO}(2)) \le
2 (\tau\varepsilon / r_n)^2` for unit Burgers vector `\|b\| = 1`. -/
theorem distSqSO2_gradDeltaA_le (i : Fin 2) (θ τ eps : ℝ) {rPrev rCurr : ℝ}
    (hr : rPrev ≠ 0) (hr_rel : rCurr = 2 * rPrev)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1)
    (t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    distSqSO2 (gradDeltaA i θ τ eps rPrev rCurr b t k) ≤ 2 * (τ * eps / rCurr) ^ 2 := by
  have hs := sideSign_mul_self i
  calc
    distSqSO2 (gradDeltaA i θ τ eps rPrev rCurr b t k) ≤
        frobeniusNormSq (gradDeltaA i θ τ eps rPrev rCurr b t k - rotMat (grainAngle i θ)) :=
      distSqSO2_le_of_mem_SO2 (rotMat_mem_SO2 (grainAngle i θ))
    _ = (τ * eps / rCurr) ^ 2 * (1 ^ 2 + (-sideSign i) ^ 2) := by
      rw [gradDeltaA_eq i θ τ eps hr hr_rel b t k, add_sub_cancel_left,
        frobeniusNormSq_smul, frobeniusNormSq_rankOne, hb, norm_sq_vec]
      simp only [mkVec_apply_zero, mkVec_apply_one, one_pow, one_mul]
    _ = 2 * (τ * eps / rCurr) ^ 2 := by
      have hnorm : 1 ^ 2 + (-sideSign i) ^ 2 = 2 := by nlinarith
      rw [hnorm]; ring

/-- Pointwise bound `\mathrm{dist}^2(\nabla I_{\Delta_{i,k}^{b,n}}, \mathrm{SO}(2)) \le
2 (\tau\varepsilon / r_n)^2` for unit Burgers vector `\|b\| = 1`. -/
theorem distSqSO2_gradDeltaB_le (i : Fin 2) (θ τ eps : ℝ) {rPrev rCurr : ℝ}
    (hr : rPrev ≠ 0) (hr_rel : rCurr = 2 * rPrev)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1)
    (t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    distSqSO2 (gradDeltaB i θ τ eps rPrev rCurr b t k) ≤ 2 * (τ * eps / rCurr) ^ 2 := by
  have hs := sideSign_mul_self i
  have hle :
      distSqSO2 (gradDeltaB i θ τ eps rPrev rCurr b t k) ≤
        (1 / 2) * (τ * eps / rCurr) ^ 2 := by
    calc
      distSqSO2 (gradDeltaB i θ τ eps rPrev rCurr b t k) ≤
          frobeniusNormSq (gradDeltaB i θ τ eps rPrev rCurr b t k - rotMat (grainAngle i θ)) :=
        distSqSO2_le_of_mem_SO2 (rotMat_mem_SO2 (grainAngle i θ))
      _ = (τ * eps / (2 * rCurr)) ^ 2 * ((-1) ^ 2 + (-sideSign i) ^ 2) := by
        rw [gradDeltaB_eq i θ τ eps hr hr_rel b t k, add_sub_cancel_left,
          frobeniusNormSq_smul, frobeniusNormSq_rankOne, hb, norm_sq_vec]
        simp only [mkVec_apply_zero, mkVec_apply_one, one_pow, one_mul]
      _ = (1 / 2) * (τ * eps / rCurr) ^ 2 := by
        have hnorm : (-1 : ℝ) ^ 2 + (-sideSign i) ^ 2 = 2 := by nlinarith
        rw [hnorm]; ring
  nlinarith [sq_nonneg (τ * eps / rCurr)]

end Papers.arxiv_2604_20287
