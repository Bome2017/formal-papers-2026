module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Chebyshev

/-!
# Isotropic Compliance, Uniform Cartesian Macro-Mesh, and Jump Norms (`arXiv:2609.38871`)

Foundational finite-dimensional matrix algebra and uniform Cartesian macro-mesh infrastructure for
Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly
Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`).

## Main declarations

* **Isotropic compliance & orthogonal dev/sph splitting**: `complianceOp`,
  `complianceOp_eq_dev_add_sph`, `complianceOp_eq_isotropicTensor_of_isSymm`,
  `complianceOp_frobenius_inner`, `complianceOp_orthogonal_split`, `complianceOp_symm`,
  `complianceOp_pos`, `complianceOp_zero_lam`, `complianceOp_one`, and the 2D/3D asymmetry
  operators `as2`, `xi2`, `as3`, `xi3`, `frobInner_xi2`, `frobInner_xi3`.
* **Uniform Cartesian macro-mesh & volumetric operator**: `Cell`, `Vertex`, `DispSpace`,
  `VertexScalar`, `Incident`, `incidentCells`, `sideSign`, `interactionRegionVol`, `divWeight`,
  `unweightedDiv`, `discreteDiv`, `unweightedDivLin`, `discreteDivLin`, `volumetricKernel`,
  and `ker_discreteDivLin_eq_ker_unweightedDivLin`.
* **Primary subfaces, jump norm, and volumetric/inverse bounds**: `PrimarySubface`,
  `subfaceJump`, `subfaceVertex`, `subfaceArea`, `jumpSqNorm`, `jumpBilin`, `jumpMatrix`,
  `jumpSqNorm_nonneg`, `jumpSqNorm_eq_zero_iff`, `jumpMatrix_posDef`,
  `unweightedDiv_eq_subface_sum`, `discreteDiv_norm_sq_le_jumpSqNorm`, `dispL2SqNorm`, and
  `jumpSqNorm_le_inv_sq_dispL2SqNorm`.

## Source correspondence

`nearly-2g-arxiv.tex` (`arXiv:2609.38871`):

* Section 2.1: `complianceOp`, `complianceOp_symm`,
  `complianceOp_pos`, `complianceOp_zero_lam`, `complianceOp_one`.
* Section 2.2: `Cell`,
  `Vertex`, `DispSpace`, `VertexScalar`, `PrimarySubface`, `subfaceJump`, `subfaceArea`,
  `jumpSqNorm`, `jumpBilin`, `jumpMatrix`, `jumpSqNorm_nonneg`, `jumpSqNorm_eq_zero_iff`,
  `jumpMatrix_posDef`.
* Section 2.4: `as2`, `xi2`, `as3`, `xi3`.
* Section 3.1: `Incident`, `incidentCells`,
  `sideSign`, `interactionRegionVol`, `divWeight`, `unweightedDiv`, `discreteDiv`,
  `unweightedDivLin`, `discreteDivLin`, `volumetricKernel`,
  `ker_discreteDivLin_eq_ker_unweightedDivLin`.
* Section 4.1:
  `complianceOp_eq_dev_add_sph`, `complianceOp_eq_isotropicTensor_of_isSymm`,
  `complianceOp_frobenius_inner`, `complianceOp_orthogonal_split`, `unweightedDiv_eq_subface_sum`.
* Section 4.3 (cellwise inverse estimate): `dispL2SqNorm`, `jumpSqNorm_le_inv_sq_dispL2SqNorm`.
* Section 4.5: `discreteDiv_norm_sq_le_jumpSqNorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_38871

open Matrix

/-! ### 1. Isotropic Compliance Operator and Orthogonal Splitting -/

section Compliance

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {d : ℕ}

private lemma frobInner_eq_real_inner {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : Matrix.frobInner A B = ⟪A, B⟫_ℝ := by
  rw [Matrix.frobInner_eq_sum, Matrix.frobenius_real_inner_eq_sum_mul]

private lemma frobInner_one_right_mat (τ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner τ 1 = Matrix.trace τ := by
  rw [Matrix.frobInner_eq_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij; simp [hij.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma frobInner_one_left_mat (ω : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner 1 ω = Matrix.trace ω := by
  rw [Matrix.frobInner_comm, frobInner_one_right_mat]

private lemma real_inner_one_one :
    ⟪(1 : Matrix (Fin d) (Fin d) ℝ), (1 : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ = (d : ℝ) := by
  rw [← frobInner_eq_real_inner, frobInner_one_right_mat, Matrix.trace_one, Fintype.card_fin]

/-- Isotropic linear-elastic compliance operator with Lamé parameters `μ` and `lam`
(`eq:compliance`), acting on general (not necessarily symmetric) `d × d` stress matrices. -/
noncomputable def complianceOp (μ lam : ℝ) (τ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / (2 * μ)) • (τ - (lam / ((d : ℝ) * lam + 2 * μ)) •
    (Matrix.trace τ • (1 : Matrix (Fin d) (Fin d) ℝ)))

/-- Definitional expansion of `complianceOp`. -/
theorem complianceOp_def (μ lam : ℝ) (τ : Matrix (Fin d) (Fin d) ℝ) :
    complianceOp μ lam τ = (1 / (2 * μ)) • (τ - (lam / ((d : ℝ) * lam + 2 * μ)) •
      (Matrix.trace τ • (1 : Matrix (Fin d) (Fin d) ℝ))) := rfl

/-- Operator-level decomposition of `complianceOp` into `Elasticity.deviatoric` and
`Elasticity.applyMatrix Elasticity.sphericalProjector`. -/
theorem complianceOp_eq_dev_add_sph (hd : d ≠ 0) {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (τ : Matrix (Fin d) (Fin d) ℝ) :
    complianceOp μ lam τ =
      (1 / (2 * μ)) • Elasticity.deviatoric τ +
        (1 / ((d : ℝ) * lam + 2 * μ)) •
          Elasticity.applyMatrix Elasticity.sphericalProjector τ := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h2μ : 2 * μ ≠ 0 := by positivity
  have hden : (d : ℝ) * lam + 2 * μ ≠ 0 := by positivity
  rw [complianceOp_def, Elasticity.deviatoric_def, Elasticity.applyMatrix_sphericalProjector,
    Fintype.card_fin]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hdR, h2μ, hden]
  ring

/-- On symmetric tensors, `complianceOp` coincides with applying the Walpole isotropic
compliance tensor `Elasticity.isotropicTensor (1 / (d * lam + 2 * μ)) (1 / (2 * μ))`. -/
theorem complianceOp_eq_isotropicTensor_of_isSymm (hd : d ≠ 0) {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) {τ : Matrix (Fin d) (Fin d) ℝ} (hτ : τ.IsSymm) :
    complianceOp μ lam τ =
      Elasticity.applyMatrix
        (Elasticity.isotropicTensor (1 / ((d : ℝ) * lam + 2 * μ)) (1 / (2 * μ))) τ := by
  rw [complianceOp_eq_dev_add_sph hd hμ hlam,
    Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ hτ,
    Elasticity.applyMatrix_sphericalProjector, smul_smul, smul_smul, mul_assoc, add_comm]

/-- Frobenius inner-product orthogonal decomposition of `complianceOp`:
`⟪complianceOp μ lam τ, τ⟫_ℝ = (1 / (2 * μ)) * ‖deviatoric τ‖ ^ 2 +
(1 / (d * lam + 2 * μ)) * (d⁻¹ * (tr τ) ^ 2)`. -/
theorem complianceOp_frobenius_inner (hd : d ≠ 0) {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (τ : Matrix (Fin d) (Fin d) ℝ) :
    ⟪complianceOp μ lam τ, τ⟫_ℝ =
      (1 / (2 * μ)) * ‖Elasticity.deviatoric τ‖ ^ 2 +
        (1 / ((d : ℝ) * lam + 2 * μ)) * ((d : ℝ)⁻¹ * τ.trace ^ 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have inner_smul_r : ∀ (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ),
      ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := fun r A B ↦ by
    rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
  rw [complianceOp_eq_dev_add_sph hd hμ hlam, Elasticity.applyMatrix_sphericalProjector,
    Fintype.card_fin, smul_smul, inner_add_left, inner_smul_r, inner_smul_r, inner_smul_r,
    Elasticity.frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq,
    ← frobInner_eq_real_inner, frobInner_one_left_mat]
  ring

/-- Orthogonal decomposition of the compliance quadratic form `A τ : τ` via `Matrix.frobInner`,
`Elasticity.deviatoric`, and `Elasticity.sphericalProjector`. -/
theorem complianceOp_orthogonal_split (hd : d ≠ 0) {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (τ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (complianceOp μ lam τ) τ =
      (1 / (2 * μ)) *
          Matrix.frobInner (Elasticity.deviatoric τ) (Elasticity.deviatoric τ) +
        (1 / ((d : ℝ) * lam + 2 * μ)) *
          Matrix.frobInner (Elasticity.applyMatrix Elasticity.sphericalProjector τ)
            (Elasticity.applyMatrix Elasticity.sphericalProjector τ) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have inner_smul_r : ∀ (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ),
      ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := fun r A B ↦ by
    rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
  have inner_r_smul : ∀ (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ),
      ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := fun r A B ↦ by
    rw [real_inner_comm, inner_smul_r, real_inner_comm]
  rw [frobInner_eq_real_inner, complianceOp_frobenius_inner hd hμ hlam, frobInner_eq_real_inner,
    real_inner_self_eq_norm_sq, frobInner_eq_real_inner, Elasticity.applyMatrix_sphericalProjector,
    Fintype.card_fin, smul_smul, inner_smul_r, inner_r_smul, real_inner_one_one]
  congr 1
  field_simp [hdR]

/-- Symmetry of the compliance operator under `Matrix.frobInner`. -/
theorem complianceOp_symm (μ lam : ℝ) (τ ω : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (complianceOp μ lam τ) ω = Matrix.frobInner τ (complianceOp μ lam ω) := by
  rw [complianceOp_def, complianceOp_def, Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
    Matrix.frobInner_sub_left, Matrix.frobInner_sub_right, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_left, Matrix.frobInner_smul_right, Matrix.frobInner_smul_right,
    frobInner_one_left_mat, frobInner_one_right_mat, Matrix.frobInner_comm τ ω]
  ring

/-- Strict positivity of the compliance quadratic form on nonzero matrices. -/
theorem complianceOp_pos (hd : d ≠ 0) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {τ : Matrix (Fin d) (Fin d) ℝ} (hτ : τ ≠ 0) :
    0 < Matrix.frobInner (complianceOp μ lam τ) τ := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  rw [frobInner_eq_real_inner, complianceOp_frobenius_inner hd hμ hlam]
  have hsum_pos : 0 < (d : ℝ)⁻¹ * τ.trace ^ 2 + ‖Elasticity.deviatoric τ‖ ^ 2 := by
    have hnorm := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric τ
    rw [Fintype.card_fin] at hnorm
    rw [← hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hτ)
  have hdev_nn : 0 ≤ ‖Elasticity.deviatoric τ‖ ^ 2 := sq_nonneg _
  have htr_nn : 0 ≤ (d : ℝ)⁻¹ * τ.trace ^ 2 := by positivity
  rcases lt_or_eq_of_le hdev_nn with hdev_pos | _
  · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hdev_pos)
      (mul_nonneg (by positivity) htr_nn)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hdev_nn)
      (mul_pos (by positivity) (by linarith))

/-- Specialization of `complianceOp` at `lam = 0`. -/
@[simp] theorem complianceOp_zero_lam (μ : ℝ) (τ : Matrix (Fin d) (Fin d) ℝ) :
    complianceOp μ 0 τ = (1 / (2 * μ)) • τ := by simp [complianceOp_def]
@[simp] theorem complianceOp_zero (μ lam : ℝ) :
    complianceOp μ lam (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [complianceOp_def]
/-- Additivity of `complianceOp` in the matrix argument. -/
theorem complianceOp_add (μ lam : ℝ) (τ ω : Matrix (Fin d) (Fin d) ℝ) :
    complianceOp μ lam (τ + ω) = complianceOp μ lam τ + complianceOp μ lam ω := by
  ext i j; simp [complianceOp_def]; ring
/-- Homogeneity of `complianceOp` in the matrix argument. -/
theorem complianceOp_smul (μ lam c : ℝ) (τ : Matrix (Fin d) (Fin d) ℝ) :
    complianceOp μ lam (c • τ) = c • complianceOp μ lam τ := by
  ext i j; simp [complianceOp_def]; ring

/-- Action of `complianceOp` on the identity matrix `1`. -/
theorem complianceOp_one {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    complianceOp μ lam (1 : Matrix (Fin d) (Fin d) ℝ) =
      (1 / ((d : ℝ) * lam + 2 * μ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h2μ : 2 * μ ≠ 0 := by positivity
  have hden : (d : ℝ) * lam + 2 * μ ≠ 0 := by positivity
  rw [complianceOp_def, Matrix.trace_one, Fintype.card_fin, smul_smul]
  conv_lhs => arg 2; arg 1; rw [← one_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ)]
  rw [← sub_smul, smul_smul]; congr 1; field_simp [h2μ, hden]; ring

end Compliance

section Asymmetry

/-- Scalar asymmetry operator `τ 1 0 - τ 0 1` on `2 × 2` real matrices. -/
def as2 (τ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := τ 1 0 - τ 0 1
/-- Definitional expansion of `as2`. -/
theorem as2_def (τ : Matrix (Fin 2) (Fin 2) ℝ) : as2 τ = τ 1 0 - τ 0 1 := rfl
/-- Skew-symmetric matrix representation of a 2D rotation scalar `η`. -/
def xi2 (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => -η | 1, 0 => η | _, _ => 0
/-- Definitional entry formula for `xi2`. -/
theorem xi2_def (η : ℝ) :
    xi2 η = Matrix.of fun i j ↦ match i, j with | 0, 1 => -η | 1, 0 => η | _, _ => 0 := rfl
/-- Vector asymmetry operator `(τ 2 1 - τ 1 2, τ 0 2 - τ 2 0, τ 1 0 - τ 0 1)` on `3 × 3`
matrices. -/
def as3 (τ : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ
  | 0 => τ 2 1 - τ 1 2 | 1 => τ 0 2 - τ 2 0 | 2 => τ 1 0 - τ 0 1
@[simp] theorem as3_zero (τ : Matrix (Fin 3) (Fin 3) ℝ) : as3 τ 0 = τ 2 1 - τ 1 2 := rfl
@[simp] theorem as3_one_apply (τ : Matrix (Fin 3) (Fin 3) ℝ) : as3 τ 1 = τ 0 2 - τ 2 0 := rfl
@[simp] theorem as3_two (τ : Matrix (Fin 3) (Fin 3) ℝ) : as3 τ 2 = τ 1 0 - τ 0 1 := rfl
/-- Skew-symmetric matrix representation `v ↦ η × v` of a 3D rotation vector `η`. -/
def xi3 (η : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -η 2 | 0, 2 => η 1 | 1, 0 => η 2
    | 1, 2 => -η 0 | 2, 0 => -η 1 | 2, 1 => η 0 | _, _ => 0
/-- Definitional entry formula for `xi3`. -/
theorem xi3_def (η : Fin 3 → ℝ) :
    xi3 η = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => -η 2 | 0, 2 => η 1 | 1, 0 => η 2
      | 1, 2 => -η 0 | 2, 0 => -η 1 | 2, 1 => η 0 | _, _ => 0 := rfl
/-- Adjoint identity `τ : xi2 η = as2 τ * η` in two dimensions. -/
theorem frobInner_xi2 (τ : Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ) :
    Matrix.frobInner τ (xi2 η) = as2 τ * η := by
  rw [Matrix.frobInner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, as2_def,
    xi2_def]
  simp only [Matrix.of_apply]; ring
/-- Adjoint identity `τ : xi3 η = as3 τ ⬝ᵥ η` in three dimensions. -/
theorem frobInner_xi3 (τ : Matrix (Fin 3) (Fin 3) ℝ) (η : Fin 3 → ℝ) :
    Matrix.frobInner τ (xi3 η) = dotProduct (as3 τ) η := by
  rw [Matrix.frobInner_eq_sum, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, xi3_def]
  simp only [Matrix.of_apply, as3_zero, as3_one_apply, as3_two]; ring
/-- Zero asymmetry of the `2 × 2` identity matrix. -/
@[simp] theorem as2_one : as2 1 = 0 := by simp [as2_def]
/-- Zero asymmetry of the `3 × 3` identity matrix. -/
@[simp] theorem as3_one : as3 1 = 0 := by ext i; fin_cases i <;> simp

end Asymmetry

/-! ### 2. Uniform Cartesian Macro-Mesh and Discrete Volumetric Operator -/

section CartesianGrid

/-- Macro-element cell index in an `n^d` uniform Cartesian mesh on `(0, 1)^d`. -/
abbrev Cell (d n : ℕ) := Fin d → Fin n
/-- Macro-grid vertex index in an `n^d` uniform Cartesian mesh on `(0, 1)^d`. -/
abbrev Vertex (d n : ℕ) := Fin d → Fin (n + 1)
/-- Cell-centered piecewise-constant displacement space `U_h` on the `n^d` macro-mesh. -/
abbrev DispSpace (d n : ℕ) := Cell d n → Fin d → ℝ
/-- Vertex-centered scalar space `Q_h^v` on the `n^d` macro-mesh. -/
abbrev VertexScalar (d n : ℕ) := Vertex d n → ℝ

/-- Incidence predicate expressing that macro-cell `c` contains a subcell incident to vertex `a`. -/
def Incident {d n : ℕ} (a : Vertex d n) (c : Cell d n) : Prop :=
  ∀ j : Fin d, (c j).val = (a j).val ∨ (c j).val + 1 = (a j).val
/-- Decidability of macro-cell incidence at a vertex. -/
instance instDecidableIncident {d n : ℕ} (a : Vertex d n) (c : Cell d n) :
    Decidable (Incident a c) :=
  inferInstanceAs (Decidable (∀ j : Fin d, (c j).val = (a j).val ∨ (c j).val + 1 = (a j).val))
@[simp, grind =] theorem incident_iff {d n : ℕ} (a : Vertex d n) (c : Cell d n) :
    Incident a c ↔ ∀ j : Fin d, (c j).val = (a j).val ∨ (c j).val + 1 = (a j).val := Iff.rfl

/-- Finset of macro-cells incident to vertex `a`. -/
def incidentCells {d n : ℕ} (a : Vertex d n) : Finset (Cell d n) := Finset.univ.filter (Incident a)
/-- Definitional expansion of `incidentCells`. -/
theorem incidentCells_def {d n : ℕ} (a : Vertex d n) :
    incidentCells a = Finset.univ.filter (Incident a) := rfl
@[simp] theorem mem_incidentCells {d n : ℕ} {a : Vertex d n} {c : Cell d n} :
    c ∈ incidentCells a ↔ Incident a c := by simp [incidentCells_def]

/-- Signed coordinate incidence weight `s_{aM}^{(j)}`: `+1` on the negative `j`-side of `a`,
`-1` on the positive `j`-side of `a`, and `0` otherwise. -/
def sideSign {d n : ℕ} (a : Vertex d n) (c : Cell d n) (j : Fin d) : ℝ :=
  if (c j).val + 1 = (a j).val then 1 else if (c j).val = (a j).val then -1 else 0
/-- Definitional expansion of `sideSign`. -/
theorem sideSign_def {d n : ℕ} (a : Vertex d n) (c : Cell d n) (j : Fin d) :
    sideSign a c j =
      if (c j).val + 1 = (a j).val then 1 else if (c j).val = (a j).val then -1 else 0 := rfl

/-- Volume `|D_a|` of the interaction region around vertex `a` on a uniform mesh of width `h`. -/
noncomputable def interactionRegionVol {d n : ℕ} (h : ℝ) (a : Vertex d n) : ℝ :=
  ((incidentCells a).card : ℝ) * (h / 2) ^ d
/-- Definitional expansion of `interactionRegionVol`. -/
theorem interactionRegionVol_def {d n : ℕ} (h : ℝ) (a : Vertex d n) :
    interactionRegionVol h a = ((incidentCells a).card : ℝ) * (h / 2) ^ d := rfl

/-- Normalization factor `θ_a = (h / 2)^(d - 1) / √|D_a|` in the discrete divergence `D_h`. -/
noncomputable def divWeight {d n : ℕ} (h : ℝ) (a : Vertex d n) : ℝ :=
  (h / 2) ^ (d - 1) / Real.sqrt (interactionRegionVol h a)
/-- Definitional expansion of `divWeight`. -/
theorem divWeight_def {d n : ℕ} (h : ℝ) (a : Vertex d n) :
    divWeight h a = (h / 2) ^ (d - 1) / Real.sqrt (interactionRegionVol h a) := rfl

/-- Every vertex has at least one incident macro-cell when `0 < n`. -/
theorem incidentCells_nonempty {d n : ℕ} (hn : 0 < n) (a : Vertex d n) :
    (incidentCells a).Nonempty := by
  let c : Cell d n := fun j ↦
    if hlt : (a j).val < n then ⟨(a j).val, hlt⟩ else ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  refine ⟨c, mem_incidentCells.mpr fun j ↦ ?_⟩
  by_cases hlt : (a j).val < n
  · left; simp [c, hlt]
  · right; have hle := Nat.lt_succ_iff.mp (a j).isLt; simp only [c, hlt, ↓reduceDIte]; omega
/-- At least one macro-cell is incident to each vertex when `0 < n`. -/
theorem one_le_card_incidentCells {d n : ℕ} (hn : 0 < n) (a : Vertex d n) :
    1 ≤ (incidentCells a).card := (incidentCells_nonempty hn a).card_pos
/-- At most `2^d` macro-cells are incident to any vertex. -/
theorem card_incidentCells_le {d n : ℕ} (a : Vertex d n) : (incidentCells a).card ≤ 2 ^ d := by
  let encode : Cell d n → Fin d → Bool := fun c j ↦ decide ((c j).val + 1 = (a j).val)
  have hinj : Set.InjOn encode (incidentCells a : Set (Cell d n)) := by
    intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_coe, mem_incidentCells] at hc₁ hc₂
    funext j; have hj := congrFun heq j
    rcases hc₁ j with h₁ | h₁ <;> rcases hc₂ j with h₂ | h₂
    · exact Fin.ext (h₁.trans h₂.symm)
    · have hb : encode c₁ j = encode c₂ j := hj; simp [encode, h₂] at hb; omega
    · have hb : encode c₁ j = encode c₂ j := hj; simp [encode, h₁] at hb; omega
    · exact Fin.ext (by omega)
  simpa using Finset.card_le_card_of_injOn encode (fun _ _ ↦ Finset.mem_univ _) hinj
/-- Strict positivity of the interaction-region volume `|D_a|` for `0 < n` and `0 < h`. -/
theorem interactionRegionVol_pos {d n : ℕ} {h : ℝ} (hn : 0 < n) (hh : 0 < h)
    (a : Vertex d n) : 0 < interactionRegionVol h a := by
  rw [interactionRegionVol_def]
  have hc : (0 : ℝ) < (incidentCells a).card := by
    exact_mod_cast (incidentCells_nonempty hn a).card_pos
  exact mul_pos hc (by positivity)
/-- Strict positivity of the divergence weight `θ_a` for `0 < n` and `0 < h`. -/
theorem divWeight_pos {d n : ℕ} {h : ℝ} (hn : 0 < n) (hh : 0 < h) (a : Vertex d n) :
    0 < divWeight h a := by
  rw [divWeight_def]
  exact div_pos (by positivity) (Real.sqrt_pos.mpr (interactionRegionVol_pos hn hh a))
/-- Unweighted vertex incidence operator `(Θ_h⁻¹ D_h v)_a`. -/
def unweightedDiv {d n : ℕ} (v : DispSpace d n) (a : Vertex d n) : ℝ :=
  ∑ c ∈ incidentCells a, ∑ j : Fin d, sideSign a c j * v c j
/-- Definitional expansion of `unweightedDiv`. -/
theorem unweightedDiv_def {d n : ℕ} (v : DispSpace d n) (a : Vertex d n) :
    unweightedDiv v a = ∑ c ∈ incidentCells a, ∑ j : Fin d, sideSign a c j * v c j := rfl
/-- Weighted discrete volumetric divergence operator `(D_h v)_a`. -/
noncomputable def discreteDiv {d n : ℕ} (h : ℝ) (v : DispSpace d n) (a : Vertex d n) : ℝ :=
  divWeight h a * unweightedDiv v a
/-- Definitional expansion of `discreteDiv`. -/
theorem discreteDiv_def {d n : ℕ} (h : ℝ) (v : DispSpace d n) (a : Vertex d n) :
    discreteDiv h v a = divWeight h a * unweightedDiv v a := rfl
/-- Bundled `ℝ`-linear map for the unweighted discrete divergence `Θ_h⁻¹ D_h`. -/
def unweightedDivLin {d n : ℕ} : DispSpace d n →ₗ[ℝ] VertexScalar d n where
  toFun := unweightedDiv
  map_add' _ _ := by ext a; simp [unweightedDiv_def, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext a; simp [unweightedDiv_def, Finset.mul_sum, mul_left_comm]
@[simp] theorem unweightedDivLin_apply {d n : ℕ} (v : DispSpace d n) (a : Vertex d n) :
    unweightedDivLin v a = unweightedDiv v a := rfl
/-- Bundled `ℝ`-linear map for the weighted discrete divergence `D_h`. -/
noncomputable def discreteDivLin {d n : ℕ} (h : ℝ) : DispSpace d n →ₗ[ℝ] VertexScalar d n where
  toFun := discreteDiv h
  map_add' _ _ := by
    ext a; simp [discreteDiv_def, unweightedDiv_def, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext a; simp only [discreteDiv_def, unweightedDiv_def, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem discreteDivLin_apply {d n : ℕ} (h : ℝ) (v : DispSpace d n) (a : Vertex d n) :
    discreteDivLin h v a = discreteDiv h v a := rfl
/-- Discrete incompressible kernel `Z_h = ker(D_h)`. -/
noncomputable def volumetricKernel {d n : ℕ} (h : ℝ) : Submodule ℝ (DispSpace d n) :=
  LinearMap.ker (discreteDivLin h)
@[simp] theorem mem_volumetricKernel_iff {d n : ℕ} {h : ℝ} (v : DispSpace d n) :
    v ∈ volumetricKernel h ↔ discreteDiv h v = 0 := Iff.rfl
/-- Equivalence of the weighted and unweighted discrete divergence kernels when `0 < n`, `0 < h`. -/
theorem ker_discreteDivLin_eq_ker_unweightedDivLin {d n : ℕ} {h : ℝ}
    (hn : 0 < n) (hh : 0 < h) :
    LinearMap.ker (discreteDivLin (d := d) (n := n) h) =
      LinearMap.ker (unweightedDivLin (d := d) (n := n)) := by
  ext v; simp only [LinearMap.mem_ker]; constructor
  · intro hv; ext a; have ha : discreteDiv h v a = 0 := congrFun hv a
    rw [discreteDiv_def] at ha; exact (mul_eq_zero.mp ha).resolve_left (divWeight_pos hn hh a).ne'
  · intro hv; ext a; have ha : unweightedDiv v a = 0 := congrFun hv a
    rw [discreteDivLin_apply, discreteDiv_def, ha, mul_zero]; rfl

end CartesianGrid

/-! ### 3. Primary Subfaces, Jump Norm, and Volumetric/Inverse Bounds -/

section SubfacesAndNorms

/-- A primary half-face (2D) or quarter-face (3D) in `F_h^{pr,1/2}` on the uniform `n^d`
macro-mesh, given by normal direction `dir`, hyperplane index `slab`, and transverse subcell
indices `trans`. -/
@[ext]
structure PrimarySubface (d n : ℕ) where
  /-- Normal coordinate direction of the subface. -/
  dir : Fin d
  /-- Macro-grid hyperplane coordinate along `dir` (`0` and `n` are boundary slabs). -/
  slab : Fin (n + 1)
  /-- Transverse subcell indices in `{0, ..., 2n - 1}` for directions `j ≠ dir`. -/
  trans : { j : Fin d // j ≠ dir } → Fin (2 * n)

/-- Equivalence between `PrimarySubface d n` and its dependent sigma representation. -/
def PrimarySubface.sigmaEquiv (d n : ℕ) :
    PrimarySubface d n ≃ (k : Fin d) × Fin (n + 1) × ({ j : Fin d // j ≠ k } → Fin (2 * n)) where
  toFun e := ⟨e.dir, e.slab, e.trans⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Decidable equality on `PrimarySubface d n`. -/
instance instDecidableEqPrimarySubface (d n : ℕ) : DecidableEq (PrimarySubface d n) :=
  (PrimarySubface.sigmaEquiv d n).decidableEq
/-- Finiteness instance for `PrimarySubface d n`. -/
instance instFintypePrimarySubface (d n : ℕ) : Fintype (PrimarySubface d n) :=
  Fintype.ofEquiv _ (PrimarySubface.sigmaEquiv d n).symm

/-- Macro-cell on the positive (`+`) side of `e` when `e.slab < n`. -/
def PrimarySubface.plusCell {d n : ℕ} (e : PrimarySubface d n) (h : e.slab.val < n) :
    Cell d n := fun j ↦
  if hj : j = e.dir then ⟨e.slab.val, h⟩
  else ⟨(e.trans ⟨j, hj⟩).val / 2, by have := (e.trans ⟨j, hj⟩).isLt; omega⟩

/-- Macro-cell on the negative (`-`) side of `e` when `0 < e.slab`. -/
def PrimarySubface.minusCell {d n : ℕ} (e : PrimarySubface d n) (h : 0 < e.slab.val) :
    Cell d n := fun j ↦
  if hj : j = e.dir then ⟨e.slab.val - 1, by have := e.slab.isLt; omega⟩
  else ⟨(e.trans ⟨j, hj⟩).val / 2, by have := (e.trans ⟨j, hj⟩).isLt; omega⟩

/-- Displacement jump `⟦v⟧_e = v^+ - v^-` across primary subface `e`, where exterior cells beyond
`slab = 0` or `slab = n` take value `0`. -/
def subfaceJump {d n : ℕ} (v : DispSpace d n) (e : PrimarySubface d n) : Fin d → ℝ :=
  (if h : e.slab.val < n then v (e.plusCell h) else 0) -
    (if h : 0 < e.slab.val then v (e.minusCell h) else 0)
/-- Definitional expansion of `subfaceJump`. -/
theorem subfaceJump_def {d n : ℕ} (v : DispSpace d n) (e : PrimarySubface d n) :
    subfaceJump v e = (if h : e.slab.val < n then v (e.plusCell h) else 0) -
      (if h : 0 < e.slab.val then v (e.minusCell h) else 0) := rfl
@[simp] theorem subfaceJump_zero {d n : ℕ} (e : PrimarySubface d n) :
    subfaceJump (0 : DispSpace d n) e = 0 := by simp [subfaceJump_def]
/-- Additivity of `subfaceJump` in the displacement field. -/
theorem subfaceJump_add {d n : ℕ} (v w : DispSpace d n) (e : PrimarySubface d n) :
    subfaceJump (v + w) e = subfaceJump v e + subfaceJump w e := by
  ext j; by_cases h₁ : e.slab.val < n <;> by_cases h₂ : 0 < e.slab.val <;>
    simp [subfaceJump_def, h₁, h₂] <;> ring
/-- Homogeneity of `subfaceJump` in the displacement field. -/
theorem subfaceJump_smul {d n : ℕ} (r : ℝ) (v : DispSpace d n) (e : PrimarySubface d n) :
    subfaceJump (r • v) e = r • subfaceJump v e := by
  ext j; by_cases h₁ : e.slab.val < n <;> by_cases h₂ : 0 < e.slab.val <;>
    simp [subfaceJump_def, h₁, h₂]; ring

/-- Unique macro-grid vertex `a` whose interaction region `D_a` contains primary subface `e`. -/
def subfaceVertex {d n : ℕ} (e : PrimarySubface d n) : Vertex d n := fun j ↦
  if hj : j = e.dir then e.slab
  else ⟨((e.trans ⟨j, hj⟩).val + 1) / 2, by have := (e.trans ⟨j, hj⟩).isLt; omega⟩
/-- Definitional expansion of `subfaceVertex`. -/
theorem subfaceVertex_def {d n : ℕ} (e : PrimarySubface d n) (j : Fin d) :
    subfaceVertex e j = if hj : j = e.dir then e.slab
      else ⟨((e.trans ⟨j, hj⟩).val + 1) / 2, by have := (e.trans ⟨j, hj⟩).isLt; omega⟩ := rfl
@[simp] theorem subfaceVertex_dir {d n : ℕ} (e : PrimarySubface d n) :
    subfaceVertex e e.dir = e.slab := by simp [subfaceVertex_def]

/-- Measure `(h / 2)^(d - 1)` of a single primary subface on a uniform mesh of width `h`. -/
noncomputable def subfaceArea {d : ℕ} (h : ℝ) : ℝ := (h / 2) ^ (d - 1)
/-- Definitional expansion of `subfaceArea`. -/
theorem subfaceArea_def {d : ℕ} (h : ℝ) : subfaceArea (d := d) h = (h / 2) ^ (d - 1) := rfl

/-- Squared discrete jump norm `‖v‖_{1,h}^2` over all primary subfaces. -/
noncomputable def jumpSqNorm {d n : ℕ} (h : ℝ) (v : DispSpace d n) : ℝ :=
  ∑ e : PrimarySubface d n, h⁻¹ * subfaceArea (d := d) h * ∑ j : Fin d, (subfaceJump v e j) ^ 2
/-- Definitional expansion of `jumpSqNorm`. -/
theorem jumpSqNorm_def {d n : ℕ} (h : ℝ) (v : DispSpace d n) :
    jumpSqNorm h v = ∑ e : PrimarySubface d n,
      h⁻¹ * subfaceArea (d := d) h * ∑ j : Fin d, (subfaceJump v e j) ^ 2 := rfl

/-- Symmetric bilinear form associated with `jumpSqNorm`. -/
noncomputable def jumpBilin {d n : ℕ} (h : ℝ) : LinearMap.BilinForm ℝ (DispSpace d n) where
  toFun v :=
    { toFun := fun w ↦ ∑ e : PrimarySubface d n,
        h⁻¹ * subfaceArea (d := d) h * ∑ j : Fin d, subfaceJump v e j * subfaceJump w e j
      map_add' := fun _ _ ↦ by
        simp only [subfaceJump_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [subfaceJump_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, subfaceJump_add, Pi.add_apply,
      add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, subfaceJump_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Evaluation formula for `jumpBilin`. -/
theorem jumpBilin_apply {d n : ℕ} (h : ℝ) (v w : DispSpace d n) :
    jumpBilin h v w = ∑ e : PrimarySubface d n,
      h⁻¹ * subfaceArea (d := d) h * ∑ j : Fin d, subfaceJump v e j * subfaceJump w e j := rfl
/-- Symmetry of `jumpBilin`. -/
theorem jumpBilin_symm {d n : ℕ} (h : ℝ) (v w : DispSpace d n) :
    jumpBilin h v w = jumpBilin h w v := by
  simp only [jumpBilin_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
@[simp] theorem jumpBilin_self {d n : ℕ} (h : ℝ) (v : DispSpace d n) :
    jumpBilin h v v = jumpSqNorm h v := by simp only [jumpBilin_apply, jumpSqNorm_def, sq]

/-- Matrix representation `J_h` of `jumpBilin h` in the canonical basis of `Cell d n × Fin d`. -/
noncomputable def jumpMatrix {d n : ℕ} (h : ℝ) :
    Matrix (Cell d n × Fin d) (Cell d n × Fin d) ℝ :=
  Matrix.of fun p q ↦
    jumpBilin h (Function.curry (Pi.single p (1 : ℝ))) (Function.curry (Pi.single q (1 : ℝ)))
/-- Entry formula for `jumpMatrix`. -/
theorem jumpMatrix_def {d n : ℕ} (h : ℝ) (p q : Cell d n × Fin d) :
    jumpMatrix h p q = jumpBilin h (Function.curry (Pi.single p (1 : ℝ)))
      (Function.curry (Pi.single q (1 : ℝ))) := rfl
/-- Symmetry of `jumpMatrix`. -/
theorem jumpMatrix_isSymm {d n : ℕ} (h : ℝ) : (jumpMatrix (d := d) (n := n) h).IsSymm := by
  ext p q; exact jumpBilin_symm h _ _

/-- Recovery of `jumpBilin` from `jumpMatrix` via `dotProduct` and `mulVec`. -/
theorem dotProduct_jumpMatrix_mulVec {d n : ℕ} (h : ℝ) (x y : Cell d n × Fin d → ℝ) :
    dotProduct x ((jumpMatrix h) *ᵥ y) = jumpBilin h (Function.curry x) (Function.curry y) := by
  let b : Cell d n × Fin d → DispSpace d n := fun p ↦ Function.curry (Pi.single p (1 : ℝ))
  have hcur : ∀ z : Cell d n × Fin d → ℝ,
      Function.curry z = ∑ p : Cell d n × Fin d, z p • b p := fun z ↦ by
    ext c j; simp only [Function.curry_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b]
    rw [Finset.sum_eq_single (c, j)]
    · simp
    · intro p _ hp; simp [hp.symm]
    · intro hm; exact absurd (Finset.mem_univ (c, j)) hm
  rw [hcur x, hcur y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    dotProduct, mulVec, Finset.mul_sum, jumpMatrix_def]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Quadratic form identity `x ⬝ᵥ J_h *ᵥ x = ‖curry x‖_{1,h}^2`. -/
theorem dotProduct_jumpMatrix_mulVec_self {d n : ℕ} (h : ℝ) (x : Cell d n × Fin d → ℝ) :
    dotProduct x ((jumpMatrix h) *ᵥ x) = jumpSqNorm h (Function.curry x) := by
  rw [dotProduct_jumpMatrix_mulVec, jumpBilin_self]

/-- Nonnegativity of `jumpSqNorm h v` for `0 < h`. -/
theorem jumpSqNorm_nonneg {d n : ℕ} {h : ℝ} (hh : 0 < h) (v : DispSpace d n) :
    0 ≤ jumpSqNorm h v := by
  rw [jumpSqNorm_def]
  have hw : 0 ≤ h⁻¹ * subfaceArea (d := d) h := by rw [subfaceArea_def]; positivity
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nondegeneracy of the jump norm `‖v‖_{1,h} = 0 ↔ v = 0` under homogeneous boundary data. -/
theorem jumpSqNorm_eq_zero_iff {d n : ℕ} {h : ℝ} (hd : 0 < d) (hn : 0 < n) (hh : 0 < h)
    (v : DispSpace d n) : jumpSqNorm h v = 0 ↔ v = 0 := by
  constructor
  · intro hv; rw [jumpSqNorm_def] at hv
    have hw : 0 < h⁻¹ * subfaceArea (d := d) h := by rw [subfaceArea_def]; positivity
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg hw.le (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).mp hv
    have hjump : ∀ (e : PrimarySubface d n) (j : Fin d), subfaceJump v e j = 0 := fun e j ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        ((mul_eq_zero.mp (hterm e (Finset.mem_univ e))).resolve_left hw.ne') j (Finset.mem_univ j))
    let k0 : Fin d := ⟨0, hd⟩
    let mkSub (m : ℕ) (hm : m < n) (c : Cell d n) : PrimarySubface d n :=
      ⟨k0, ⟨m, Nat.lt_succ_of_lt hm⟩, fun j ↦ ⟨2 * (c j.1).val, by have := (c j.1).isLt; omega⟩⟩
    have hplus : ∀ m hm c, (c k0).val = m → (mkSub m hm c).plusCell hm = c :=
      fun m hm c hc ↦ funext fun j ↦ by
        by_cases hj : j = k0
        · subst hj; exact Fin.ext hc.symm
        · simp [mkSub, PrimarySubface.plusCell, hj]
    have hind : ∀ m : ℕ, ∀ c : Cell d n, (c k0).val = m → v c = 0 := fun m ↦ by
      induction m with
      | zero =>
        intro c hc; ext j; have hz := hjump (mkSub 0 hn c) j
        simp only [subfaceJump_def, Pi.sub_apply, show (mkSub 0 hn c).slab.val < n from hn,
          show ¬(0 < (mkSub 0 hn c).slab.val) from Nat.not_lt_zero _, ↓reduceDIte,
          hplus 0 hn c hc, Pi.zero_apply, sub_zero] at hz; exact hz
      | succ m ih =>
        intro c hc; have hcm : m + 1 < n := hc ▸ (c k0).isLt
        have hpos : 0 < (mkSub (m + 1) hcm c).slab.val := Nat.succ_pos m
        have hprev := ih ((mkSub (m + 1) hcm c).minusCell hpos)
          (by simp [mkSub, PrimarySubface.minusCell])
        ext j; have hz := hjump (mkSub (m + 1) hcm c) j
        simp only [subfaceJump_def, Pi.sub_apply, show (mkSub (m + 1) hcm c).slab.val < n from hcm,
          hpos, ↓reduceDIte, hplus (m + 1) hcm c hc, hprev, Pi.zero_apply, sub_zero] at hz
        exact hz
    funext c; exact hind (c k0).val c rfl
  · rintro rfl; simp [jumpSqNorm_def]

/-- Positive definiteness of the jump-norm matrix `J_h`. -/
theorem jumpMatrix_posDef {d n : ℕ} {h : ℝ} (hd : 0 < d) (hn : 0 < n) (hh : 0 < h) :
    (jumpMatrix (d := d) (n := n) h).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (jumpMatrix_isSymm h)) ?_
  intro x hx; simp only [star_trivial, dotProduct_jumpMatrix_mulVec_self]
  have hcur : Function.curry x ≠ 0 := fun h0 ↦
    hx (funext fun p ↦ by simpa using congrFun (congrFun h0 p.1) p.2)
  exact lt_of_le_of_ne (jumpSqNorm_nonneg hh _)
    (fun h0 ↦ hcur ((jumpSqNorm_eq_zero_iff hd hn hh _).mp h0.symm))

private def subIdx {n : ℕ} (c : Fin n) (a : Fin (n + 1)) : Fin (2 * n) :=
  if c.val = a.val then ⟨2 * c.val, by omega⟩ else ⟨2 * c.val + 1, by omega⟩
private theorem subIdx_div_two {n : ℕ} (c : Fin n) (a : Fin (n + 1)) :
    (subIdx c a).val / 2 = c.val := by by_cases h : c.val = a.val <;> simp [subIdx, h]; omega
private theorem subIdx_succ_div_two {n : ℕ} {c : Fin n} {a : Fin (n + 1)}
    (hc : c.val = a.val ∨ c.val + 1 = a.val) : ((subIdx c a).val + 1) / 2 = a.val := by
  rcases hc with h | h
  · simp [subIdx, h]; omega
  · have hne : c.val ≠ a.val := by omega
    simp [subIdx, hne]; omega
private theorem subIdx_of_div_eq {n : ℕ} {q : Fin (2 * n)} {a : Fin (n + 1)}
    (hq : (q.val + 1) / 2 = a.val) : subIdx ⟨q.val / 2, by omega⟩ a = q := by
  apply Fin.ext; by_cases he : q.val / 2 = a.val <;> simp [subIdx, he] <;> omega

private def cellOfTrans {d n : ℕ} (k : Fin d) (p : Fin n)
    (q : { j : Fin d // j ≠ k } → Fin (2 * n)) : Cell d n := fun j ↦
  if hj : j = k then p else ⟨(q ⟨j, hj⟩).val / 2, by have := (q ⟨j, hj⟩).isLt; omega⟩

private theorem plusCell_eq_cellOfTrans {d n : ℕ} (k : Fin d) (p : Fin (n + 1))
    (hp : p.val < n) (q : { j : Fin d // j ≠ k } → Fin (2 * n)) :
    PrimarySubface.plusCell ⟨k, p, q⟩ hp = cellOfTrans k ⟨p.val, hp⟩ q := funext fun j ↦ by
  by_cases hj : j = k <;> simp [PrimarySubface.plusCell, cellOfTrans, hj]

private theorem minusCell_eq_cellOfTrans {d n : ℕ} (k : Fin d) (p : Fin (n + 1))
    (hm : 0 < p.val) (q : { j : Fin d // j ≠ k } → Fin (2 * n)) :
    PrimarySubface.minusCell ⟨k, p, q⟩ hm =
      cellOfTrans k ⟨p.val - 1, by have := p.isLt; omega⟩ q := funext fun j ↦ by
  by_cases hj : j = k <;> simp [PrimarySubface.minusCell, cellOfTrans, hj]

private def transAt {d n : ℕ} (a : Vertex d n) (k : Fin d) :
    Finset ({ j : Fin d // j ≠ k } → Fin (2 * n)) :=
  Finset.univ.filter fun q ↦ ∀ j, ((q j).val + 1) / 2 = (a j.1).val

private theorem sum_cellOfTrans_eq_filter {d n : ℕ} (v : DispSpace d n)
    (a : Vertex d n) (k : Fin d) (p : Fin n) (hp : p.val = (a k).val ∨ p.val + 1 = (a k).val) :
    ∑ q ∈ transAt a k, v (cellOfTrans k p q) k = ∑ c ∈ incidentCells a with c k = p, v c k := by
  have hleft : ∀ c ∈ (incidentCells a).filter (fun c ↦ c k = p),
      cellOfTrans k p (fun j ↦ subIdx (c j.1) (a j.1)) = c := fun c hc ↦ by
    simp only [Finset.mem_filter] at hc; funext j; by_cases hj : j = k
    · subst hj; simp [cellOfTrans, hc.2]
    · simp [cellOfTrans, hj, subIdx_div_two]
  symm; refine Finset.sum_nbij' (fun c j ↦ subIdx (c j.1) (a j.1)) (cellOfTrans k p) ?_ ?_
    hleft ?_ (fun c hc ↦ congrArg (fun x ↦ v x k) (hleft c hc).symm)
  · intro c hc; simp only [Finset.mem_filter, mem_incidentCells, incident_iff] at hc
    simp only [transAt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j ↦ subIdx_succ_div_two (hc.1 j.1)
  · intro q hq; simp only [transAt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_filter, mem_incidentCells, incident_iff]
    refine ⟨fun j ↦ ?_, by simp [cellOfTrans]⟩
    by_cases hj : j = k
    · subst hj; simpa [cellOfTrans] using hp
    · have hqj := hq ⟨j, hj⟩; dsimp only at hqj; simp only [cellOfTrans, hj, ↓reduceDIte]; omega
  · intro q hq; simp only [transAt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    funext j; simp only [cellOfTrans, j.2, ↓reduceDIte]; exact subIdx_of_div_eq (hq j)

private theorem unweightedDiv_eq_subface_sum_dir {d n : ℕ} (v : DispSpace d n)
    (a : Vertex d n) (k : Fin d) :
    ∑ c ∈ incidentCells a, sideSign a c k * v c k =
      ∑ q ∈ transAt a k, (-subfaceJump v ⟨k, a k, q⟩ k) := by
  have hsplit : ∑ c ∈ incidentCells a, sideSign a c k * v c k =
      (∑ c ∈ incidentCells a, if (c k).val + 1 = (a k).val then v c k else 0) -
        (∑ c ∈ incidentCells a, if (c k).val = (a k).val then v c k else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [sideSign_def]
    by_cases h₁ : (c k).val + 1 = (a k).val
    · have h₂ : (c k).val ≠ (a k).val := by omega
      simp [h₁, h₂]
    · by_cases h₂ : (c k).val = (a k).val <;> simp [h₁, h₂]
  have hrhs : ∑ q ∈ transAt a k, (-subfaceJump v ⟨k, a k, q⟩ k) =
      (∑ q ∈ transAt a k,
          if hm : 0 < (a k).val then v (PrimarySubface.minusCell ⟨k, a k, q⟩ hm) k else 0) -
        (∑ q ∈ transAt a k,
          if hp : (a k).val < n then v (PrimarySubface.plusCell ⟨k, a k, q⟩ hp) k else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [subfaceJump_def, Pi.sub_apply, neg_sub]
    by_cases hm : 0 < (a k).val <;> by_cases hp : (a k).val < n <;> simp [hm, hp]
  rw [hsplit, hrhs]; congr 1
  · by_cases hm : 0 < (a k).val
    · let pm : Fin n := ⟨(a k).val - 1, by have := (a k).isLt; omega⟩
      rw [show (∑ c ∈ incidentCells a, if (c k).val + 1 = (a k).val then v c k else 0) =
          ∑ c ∈ incidentCells a with c k = pm, v c k by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun c _ ↦ by
            simp [show (c k).val + 1 = (a k).val ↔ c k = pm from
              ⟨fun h ↦ Fin.ext (by simp [pm]; omega), fun h ↦ by rw [h]; simp [pm]; omega⟩],
        ← sum_cellOfTrans_eq_filter v a k pm (Or.inr (by simp [pm]; omega))]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [hm, minusCell_eq_cellOfTrans, pm]
    · have h0 : (a k).val = 0 := Nat.eq_zero_of_not_pos hm; simp [h0]
  · by_cases hp : (a k).val < n
    · let pp : Fin n := ⟨(a k).val, hp⟩
      rw [show (∑ c ∈ incidentCells a, if (c k).val = (a k).val then v c k else 0) =
          ∑ c ∈ incidentCells a with c k = pp, v c k by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun c _ ↦ by
            simp [show (c k).val = (a k).val ↔ c k = pp from
              ⟨fun h ↦ Fin.ext h, fun h ↦ by rw [h]⟩],
        ← sum_cellOfTrans_eq_filter v a k pp (Or.inl rfl)]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [hp, plusCell_eq_cellOfTrans, pp]
    · have hz : ∀ c : Cell d n, (c k).val ≠ (a k).val := fun c ↦ by have := (c k).isLt; omega
      simp [hp, hz]

/-- Identity equating `unweightedDiv v a` to the sum of `-subfaceJump v e e.dir` over all
primary subfaces `e` incident to vertex `a`. -/
theorem unweightedDiv_eq_subface_sum {d n : ℕ} (v : DispSpace d n) (a : Vertex d n) :
    unweightedDiv v a =
      ∑ e ∈ Finset.univ.filter (fun e : PrimarySubface d n ↦ subfaceVertex e = a),
        (-subfaceJump v e e.dir) := by
  rw [unweightedDiv_def, Finset.sum_comm, Finset.sum_filter,
    Fintype.sum_equiv (PrimarySubface.sigmaEquiv d n) _
      (fun x ↦ if subfaceVertex ⟨x.1, x.2.1, x.2.2⟩ = a then
        -subfaceJump v ⟨x.1, x.2.1, x.2.2⟩ x.1 else 0) (fun ⟨_, _, _⟩ ↦ rfl)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [unweightedDiv_eq_subface_sum_dir]
  have hcond : ∀ p (q : { j : Fin d // j ≠ k } → Fin (2 * n)), subfaceVertex ⟨k, p, q⟩ = a ↔
      p = a k ∧ ∀ j : { j : Fin d // j ≠ k }, ((q j).val + 1) / 2 = (a j.1).val := fun p q ↦ by
    constructor
    · intro h; refine ⟨by simpa [subfaceVertex_def] using congrFun h k, fun j ↦ ?_⟩
      have hj := congrFun h j.1; simp only [subfaceVertex_def, j.2, ↓reduceDIte] at hj
      exact congrArg Fin.val hj
    · rintro ⟨hp, hq⟩; funext j; by_cases hj : j = k
      · subst hj; simpa [subfaceVertex_def] using hp
      · simp only [subfaceVertex_def, hj, ↓reduceDIte]; exact Fin.ext (hq ⟨j, hj⟩)
  have hpt : ∀ p (q : { j : Fin d // j ≠ k } → Fin (2 * n)),
      (if subfaceVertex ⟨k, p, q⟩ = a then -subfaceJump v ⟨k, p, q⟩ k else 0) =
        if p = a k ∧ ∀ j : { j : Fin d // j ≠ k }, ((q j).val + 1) / 2 = (a j.1).val then
          -subfaceJump v ⟨k, p, q⟩ k else 0 := fun p q ↦ if_congr (hcond p q) rfl rfl
  simp_rw [hpt]; rw [Finset.sum_comm, transAt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : ∀ j : { j : Fin d // j ≠ k }, ((q j).val + 1) / 2 = (a j.1).val
  · simp [hq]
  · simp only [hq, and_false, ↓reduceIte, Finset.sum_const_zero]

private theorem card_vertexSubfaces_le {d n : ℕ} (hn : 0 < n) (a : Vertex d n) :
    (Finset.univ.filter (fun e : PrimarySubface d n ↦ subfaceVertex e = a)).card ≤
      d * (incidentCells a).card := by
  let S := Finset.univ.filter (fun e : PrimarySubface d n ↦ subfaceVertex e = a)
  have hpart : S.card = ∑ k : Fin d, (S.filter (fun e ↦ e.dir = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp
    · intro k₁ _ k₂ _ hne s hs₁ hs₂ e he
      exact absurd ((Finset.mem_filter.mp (hs₁ he)).2.symm.trans
        (Finset.mem_filter.mp (hs₂ he)).2) hne
  have hdir : ∀ k : Fin d, (S.filter (fun e ↦ e.dir = k)).card ≤ (incidentCells a).card := by
    intro k
    have hcard_eq : (transAt a k).card = (S.filter (fun e ↦ e.dir = k)).card := by
      refine Finset.card_bij (fun q _ ↦ ⟨k, a k, q⟩) ?_ (fun _ _ _ _ h ↦ by cases h; rfl) ?_
      · intro q hq; simp only [transAt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        funext j; by_cases hj : j = k
        · subst hj; simp [subfaceVertex_def]
        · simp only [subfaceVertex_def, hj, ↓reduceDIte]; exact Fin.ext (hq ⟨j, hj⟩)
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at he
        rcases he with ⟨hva, hde⟩; rcases e with ⟨d', s', t'⟩; simp only at hde; subst hde
        have hs : s' = a d' := by simpa [subfaceVertex_def] using congrFun hva d'
        subst hs; refine ⟨t', ?_, rfl⟩
        simp only [transAt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun j ↦ by simpa [subfaceVertex_def, j.2] using congrArg Fin.val (congrFun hva j.1)
    rw [← hcard_eq]
    let pk : Fin n :=
      if hlt : (a k).val < n then ⟨(a k).val, hlt⟩ else ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    refine Finset.card_le_card_of_injOn (cellOfTrans k pk) ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, transAt, Finset.mem_filter, Finset.mem_univ,
        true_and] at hq; rw [Finset.mem_coe, mem_incidentCells, incident_iff]
      intro j; by_cases hj : j = k
      · subst hj; by_cases hlt : (a j).val < n
        · left; simp [cellOfTrans, pk, hlt]
        · right; have := Nat.lt_succ_iff.mp (a j).isLt; simp only [cellOfTrans, ↓reduceDIte,
            pk, hlt]; omega
      · have hqj := hq ⟨j, hj⟩; dsimp only at hqj; simp only [cellOfTrans, hj, ↓reduceDIte]; omega
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, transAt, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      funext ⟨j, hj⟩; have hdiv := congrArg Fin.val (congrFun heq j)
      simp only [cellOfTrans, hj, ↓reduceDIte] at hdiv
      have hs₁ := hq₁ ⟨j, hj⟩; have hs₂ := hq₂ ⟨j, hj⟩; exact Fin.ext (by omega)
  rw [hpart]
  exact (Finset.sum_le_sum fun k _ ↦ hdir k).trans (by simp)

/-- Uniform mesh-independent volumetric bound `‖D_h v‖_2^2 ≤ 2d ‖v‖_{1,h}^2` (independent of
`n` and `h`). -/
theorem discreteDiv_norm_sq_le_jumpSqNorm {d n : ℕ} {h : ℝ} (hn : 0 < n) (hh : 0 < h)
    (v : DispSpace d n) :
    ∑ a : Vertex d n, (discreteDiv h v a) ^ 2 ≤ (2 * d : ℝ) * jumpSqNorm h v := by
  cases d with
  | zero => simp [jumpSqNorm_def, discreteDiv_def, unweightedDiv_def]
  | succ d' =>
    have hpt : ∀ a : Vertex (d' + 1) n, (discreteDiv h v a) ^ 2 ≤ (2 * ((d' + 1 : ℕ) : ℝ)) *
        ∑ e ∈ Finset.univ.filter (fun e : PrimarySubface (d' + 1) n ↦ subfaceVertex e = a),
          h⁻¹ * subfaceArea (d := d' + 1) h * ∑ j : Fin (d' + 1), (subfaceJump v e j) ^ 2 := by
      intro a; let S := Finset.univ.filter (fun e : PrimarySubface (d' + 1) n ↦ subfaceVertex e = a)
      have hc_pos : (0 : ℝ) < (incidentCells a).card := by
        exact_mod_cast (incidentCells_nonempty hn a).card_pos
      have hw : (divWeight h a) ^ 2 =
          2 * h⁻¹ * subfaceArea (d := d' + 1) h / ((incidentCells a).card : ℝ) := by
        rw [divWeight_def, div_pow, Real.sq_sqrt (interactionRegionVol_pos hn hh a).le,
          interactionRegionVol_def, subfaceArea_def]
        have hh0 : h ≠ 0 := hh.ne'
        simp only [Nat.add_sub_cancel, pow_succ', div_pow]; field_simp [hc_pos.ne', hh0]
      have hcs : (unweightedDiv v a) ^ 2 ≤
          (S.card : ℝ) * ∑ e ∈ S, ∑ j : Fin (d' + 1), (subfaceJump v e j) ^ 2 := by
        rw [unweightedDiv_eq_subface_sum]
        have h1 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun e ↦ -subfaceJump v e e.dir)
        simp only [neg_sq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e.dir)) (Nat.cast_nonneg _))
      have hcard_le : (S.card : ℝ) / ((incidentCells a).card : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hc_pos]; exact_mod_cast card_vertexSubfaces_le hn a
      have hw_nn : 0 ≤ h⁻¹ * subfaceArea (d := d' + 1) h := by rw [subfaceArea_def]; positivity
      have hw2_nn : 0 ≤ 2 * h⁻¹ * subfaceArea (d := d' + 1) h / ((incidentCells a).card : ℝ) := by
        rw [subfaceArea_def]; positivity
      rw [discreteDiv_def, mul_pow, hw]
      have hmid := mul_le_mul_of_nonneg_left hcs hw2_nn
      rw [show 2 * h⁻¹ * subfaceArea (d := d' + 1) h / ((incidentCells a).card : ℝ) *
          ((S.card : ℝ) * ∑ e ∈ S, ∑ j : Fin (d' + 1), (subfaceJump v e j) ^ 2) =
          2 * ((S.card : ℝ) / ((incidentCells a).card : ℝ)) * ∑ e ∈ S,
            h⁻¹ * subfaceArea (d := d' + 1) h * ∑ j : Fin (d' + 1), (subfaceJump v e j) ^ 2 by
          rw [← Finset.mul_sum]; ring] at hmid
      exact hmid.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard_le (by norm_num)) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg hw_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    calc ∑ a : Vertex (d' + 1) n, (discreteDiv h v a) ^ 2
        ≤ ∑ a : Vertex (d' + 1) n, (2 * ((d' + 1 : ℕ) : ℝ)) * ∑ e ∈ Finset.univ.filter
            (fun e : PrimarySubface (d' + 1) n ↦ subfaceVertex e = a), h⁻¹ *
            subfaceArea (d := d' + 1) h * ∑ j : Fin (d' + 1), (subfaceJump v e j) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hpt a
      _ = (2 * ((d' + 1 : ℕ) : ℝ)) * jumpSqNorm h v := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise _ subfaceVertex]; rfl

/-- Discrete cell-centered `L^2` squared norm `h^d ∑_c ∑_j (v c j)^2`. -/
noncomputable def dispL2SqNorm {d n : ℕ} (h : ℝ) (v : DispSpace d n) : ℝ :=
  h ^ d * ∑ c : Cell d n, ∑ j : Fin d, (v c j) ^ 2
/-- Definitional expansion of `dispL2SqNorm`. -/
theorem dispL2SqNorm_def {d n : ℕ} (h : ℝ) (v : DispSpace d n) :
    dispL2SqNorm h v = h ^ d * ∑ c : Cell d n, ∑ j : Fin d, (v c j) ^ 2 := rfl

private theorem sum_cellOfTrans_le {d n : ℕ} (k : Fin d) (f : Cell d n → ℝ) (hf : ∀ c, 0 ≤ f c) :
    ∑ p : Fin n, ∑ q : { j : Fin d // j ≠ k } → Fin (2 * n), f (cellOfTrans k p q) ≤
      (2 : ℝ) ^ (d - 1) * ∑ c : Cell d n, f c := by
  rw [show ∑ p : Fin n, ∑ q : { j : Fin d // j ≠ k } → Fin (2 * n), f (cellOfTrans k p q) =
      ∑ c : Cell d n, ∑ pq ∈ Finset.univ.filter (fun pq : Fin n ×
        ({ j : Fin d // j ≠ k } → Fin (2 * n)) ↦ cellOfTrans k pq.1 pq.2 = c),
        f (cellOfTrans k pq.1 pq.2) by
    rw [← Fintype.sum_prod_type']; exact (Finset.sum_fiberwise Finset.univ (fun pq : Fin n ×
      ({ j : Fin d // j ≠ k } → Fin (2 * n)) ↦ cellOfTrans k pq.1 pq.2) _).symm, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  let fib := Finset.univ.filter
    (fun pq : Fin n × ({ j : Fin d // j ≠ k } → Fin (2 * n)) ↦ cellOfTrans k pq.1 pq.2 = c)
  rw [show ∑ pq ∈ fib, f (cellOfTrans k pq.1 pq.2) = (fib.card : ℝ) * f c by
    rw [Finset.sum_congr rfl fun pq hpq ↦ by rw [(Finset.mem_filter.mp hpq).2],
      Finset.sum_const, nsmul_eq_mul]]
  refine mul_le_mul_of_nonneg_right ?_ (hf c)
  let enc : Fin n × ({ j : Fin d // j ≠ k } → Fin (2 * n)) → ({ j : Fin d // j ≠ k } → Bool) :=
    fun pq j ↦ decide ((pq.2 j).val % 2 = 1)
  have hinj : Set.InjOn enc (fib : Set (Fin n × ({ j : Fin d // j ≠ k } → Fin (2 * n)))) := by
    intro pq₁ hpq₁ pq₂ hpq₂ heq
    have hc₁ := (Finset.mem_filter.mp hpq₁).2; have hc₂ := (Finset.mem_filter.mp hpq₂).2
    have hp₁ : pq₁.1 = c k := by simpa [cellOfTrans] using congrFun hc₁ k
    have hp₂ : pq₂.1 = c k := by simpa [cellOfTrans] using congrFun hc₂ k
    ext1
    · exact hp₁.trans hp₂.symm
    · funext ⟨j, hj⟩
      have hdiv₁ := congrArg Fin.val (congrFun hc₁ j)
      have hdiv₂ := congrArg Fin.val (congrFun hc₂ j)
      simp only [cellOfTrans, hj, ↓reduceDIte] at hdiv₁ hdiv₂
      have hmod : decide ((pq₁.2 ⟨j, hj⟩).val % 2 = 1) =
          decide ((pq₂.2 ⟨j, hj⟩).val % 2 = 1) := congrFun heq ⟨j, hj⟩
      apply Fin.ext; by_cases hb : (pq₁.2 ⟨j, hj⟩).val % 2 = 1
      · have := of_decide_eq_true (hmod ▸ decide_eq_true hb); omega
      · have := of_decide_eq_false (hmod ▸ decide_eq_false hb); omega
  have hpow : (Finset.univ : Finset ({ j : Fin d // j ≠ k } → Bool)).card = 2 ^ (d - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  exact_mod_cast (Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj).trans hpow.le

/-- Cellwise inverse estimate `‖v‖_{1,h}^2 ≤ 4 d h^{-2} ‖v‖_{L^2}^2`. -/
theorem jumpSqNorm_le_inv_sq_dispL2SqNorm {d n : ℕ} {h : ℝ} (hh : 0 < h) (v : DispSpace d n) :
    jumpSqNorm h v ≤ (4 * d : ℝ) * h⁻¹ ^ 2 * dispL2SqNorm h v := by
  cases d with
  | zero => simp [jumpSqNorm_def]
  | succ d' =>
    let sqCell : Cell (d' + 1) n → ℝ := fun c ↦ ∑ j : Fin (d' + 1), (v c j) ^ 2
    have hsqCell_nn : ∀ c, 0 ≤ sqCell c := fun c ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hj_term : ∀ e : PrimarySubface (d' + 1) n, ∑ j : Fin (d' + 1), (subfaceJump v e j) ^ 2 ≤
        2 * ((if hp : e.slab.val < n then sqCell (e.plusCell hp) else 0) +
          (if hm : 0 < e.slab.val then sqCell (e.minusCell hm) else 0)) := fun e ↦ by
      have h1 : ∑ j : Fin (d' + 1), (subfaceJump v e j) ^ 2 ≤ ∑ j : Fin (d' + 1), 2 *
          ((if hp : e.slab.val < n then (v (e.plusCell hp) j) ^ 2 else 0) +
            (if hm : 0 < e.slab.val then (v (e.minusCell hm) j) ^ 2 else 0)) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [subfaceJump_def, Pi.sub_apply]
          by_cases hp : e.slab.val < n <;> by_cases hm : 0 < e.slab.val
          · simp only [hp, hm, ↓reduceDIte]
            nlinarith [sq_nonneg (v (e.plusCell hp) j + v (e.minusCell hm) j)]
          · simp only [hp, hm, ↓reduceDIte, Pi.zero_apply, sub_zero, add_zero]; nlinarith
          · simp only [hp, hm, ↓reduceDIte, Pi.zero_apply, zero_sub, neg_sq, zero_add]; nlinarith
          · simp [hp, hm]
      refine h1.trans_eq ?_; rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 1
      by_cases hp : e.slab.val < n <;> by_cases hm : 0 < e.slab.val <;> simp [sqCell, hp, hm]
    have hw_nn : 0 ≤ h⁻¹ * subfaceArea (d := d' + 1) h := by rw [subfaceArea_def]; positivity
    have hdir_bound :
        ∑ e : PrimarySubface (d' + 1) n,
          ((if hp : e.slab.val < n then sqCell (e.plusCell hp) else 0) +
            (if hm : 0 < e.slab.val then sqCell (e.minusCell hm) else 0)) ≤
          ((d' + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ d' * ∑ c : Cell (d' + 1) n, sqCell c) := by
      rw [Fintype.sum_equiv (PrimarySubface.sigmaEquiv (d' + 1) n) _ (fun x ↦
          (if hp : x.2.1.val < n then sqCell (PrimarySubface.plusCell ⟨x.1, x.2.1, x.2.2⟩ hp)
            else 0) + (if hm : 0 < x.2.1.val then
            sqCell (PrimarySubface.minusCell ⟨x.1, x.2.1, x.2.2⟩ hm) else 0)) (fun ⟨_, _, _⟩ ↦ rfl)]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
      rw [show ∑ k : Fin (d' + 1), ∑ p : Fin (n + 1),
          ∑ q : { j : Fin (d' + 1) // j ≠ k } → Fin (2 * n),
            ((if hp : p.val < n then sqCell (PrimarySubface.plusCell ⟨k, p, q⟩ hp) else 0) +
              (if hm : 0 < p.val then sqCell (PrimarySubface.minusCell ⟨k, p, q⟩ hm) else 0)) =
          ∑ k : Fin (d' + 1), ((∑ p : Fin n, ∑ q : { j : Fin (d' + 1) // j ≠ k } → Fin (2 * n),
                sqCell (cellOfTrans k p q)) + (∑ p : Fin n,
                ∑ q : { j : Fin (d' + 1) // j ≠ k } → Fin (2 * n), sqCell (cellOfTrans k p q))) by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp_rw [Finset.sum_add_distrib]; congr 1
        · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte,
            Finset.sum_const_zero, add_zero]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            simp only [Fin.val_castSucc, p.isLt, ↓reduceDIte]; rw [plusCell_eq_cellOfTrans]; rfl
        · rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
            Finset.sum_const_zero, zero_add]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte]; rw [minusCell_eq_cellOfTrans]; rfl]
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦ by
        have hk := sum_cellOfTrans_le k sqCell hsqCell_nn
        simp only [Nat.add_sub_cancel] at hk; exact add_le_add hk hk
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1; linarith
    have hstep1 : jumpSqNorm h v ≤ (h⁻¹ * subfaceArea (d := d' + 1) h * 2) *
        ∑ e : PrimarySubface (d' + 1) n, ((if hp : e.slab.val < n then sqCell (e.plusCell hp)
          else 0) + (if hm : 0 < e.slab.val then sqCell (e.minusCell hm) else 0)) := by
      rw [jumpSqNorm_def, Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [mul_assoc (h⁻¹ * subfaceArea (d := d' + 1) h) 2]
      exact mul_le_mul_of_nonneg_left (hj_term e) hw_nn
    have hstep2 := hstep1.trans
      (mul_le_mul_of_nonneg_left hdir_bound (mul_nonneg hw_nn (by norm_num)))
    rwa [show (h⁻¹ * subfaceArea (d := d' + 1) h * 2) *
        (((d' + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ d' * ∑ c : Cell (d' + 1) n, sqCell c)) =
        (4 * ((d' + 1 : ℕ) : ℝ)) * h⁻¹ ^ 2 * dispL2SqNorm h v by
      rw [dispL2SqNorm_def, subfaceArea_def]; simp only [Nat.add_sub_cancel]
      have hh0 : h ≠ 0 := hh.ne'; rw [div_pow, pow_succ']; field_simp [hh0]; ring] at hstep2

end SubfacesAndNorms

end Papers.arxiv_2609_38871
