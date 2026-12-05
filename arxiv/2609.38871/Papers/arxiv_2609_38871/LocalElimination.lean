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

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local Stress/Rotation Elimination and Orthogonal Spherical Splitting

Formalization of the local Schur complement elimination and parameter-dependent spherical-mode
energy splitting from Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner for
Cell-Centered Nearly Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`).

1. **Local elimination of stress and rotation**: reduced displacement operator `reducedMat`
   expressed via `Matrix.schurComplement1` and `Matrix.PosDef.posDef_schurComplement1`,
   mixed-system equivalence, symmetry and positive semidefiniteness, minimization
   characterization, constrained dual supremum characterization, and unconstrained min-sup
   representation.
2. **Orthogonal spherical-mode splitting**: exact splitting of the reduced local energy into the
   bulk mode `(d * lam + 2 * μ) * (dVal B J v) ^ 2` and remainder `remDualSup`, bilinear
   realization via the augmented constraint `augC`, uniform deviatoric coercivity on `kerC0`, and
   parameter-uniform equivalence `r_0 ≤ r_λ ≤ C_dev * r_0`.

## Main declarations

- Local elimination: `reducedMat`, `reducedMat_def`, `mixedSystem_iff_reduced`,
  `isSymm_reducedMat`, `posSemidef_reducedMat`, `dotProduct_reducedMat_mulVec_eq_sInf`,
  `dotProduct_reducedMat_mulVec_eq_sSup`, `dotProduct_mulVec_inv_eq_sSup`,
  `dotProduct_reducedMat_mulVec_eq_sInf_sSup`.
- Orthogonal spherical splitting: `complianceMat`, `posDef_complianceMat`, `kerC0`, `dVal`,
  `remDualSup`, `augC`, `remDualSup_eq_reducedMat_augC`, `spherical_splitting_eq`,
  `deviatoric_coercivity`, `remDualSup_uniform_equiv_of_coercivity`,
  `spherical_splitting_uniform`.

## Source correspondence

- `nearly-2g-arxiv.tex` (`arXiv:2609.38871`):
  - Section 2.2 (`\label{eq:disc1}`--`\label{eq:reduced}`): `Matrix.schurComplement1`,
    `reducedMat`, `mixedSystem_iff_reduced`.
  - Section 4.1:
    `dotProduct_reducedMat_mulVec_eq_sSup`, `dotProduct_reducedMat_mulVec_eq_sInf`,
    `dotProduct_reducedMat_mulVec_eq_sInf_sSup`.
  - Section 4.1 (`\label{lem:sphericalsplit}`,
    `\label{eq:localsphericalenergy}`--`\label{eq:localdevcoercivity}`): `complianceMat`,
    `posDef_complianceMat`, `kerC0`, `dVal`, `remDualSup`, `augC`,
    `remDualSup_eq_reducedMat_augC`, `spherical_splitting_eq`, `deviatoric_coercivity`,
    `remDualSup_uniform_equiv_of_coercivity`, `spherical_splitting_uniform`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_38871

open Matrix

/-! ### Private Algebraic and Variational Utilities -/

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]

private lemma transpose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]

private lemma inv_isSymm_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : M⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.isHermitian.isSymm.eq]

private lemma mul_inv_self_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit)

private lemma inv_mul_self_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM.isUnit)

private lemma dotProduct_mulVec_pos_real {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hx

private lemma dotProduct_mulVec_nonneg_real {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma cauchy_schwarz_posDef_real {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosDef) (x y : n → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  simpa only [star_trivial, sq] using hM.star_dotProduct_mulVec_mul_le x y

private lemma dual_riesz_bound {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) (w τ : n → ℝ) :
    (τ ⬝ᵥ w) ^ 2 ≤ (w ⬝ᵥ (M⁻¹ *ᵥ w)) * (τ ⬝ᵥ (M *ᵥ τ)) := by
  let τw := M⁻¹ *ᵥ w
  have h1 : τ ⬝ᵥ w = τw ⬝ᵥ (M *ᵥ τ) := by
    rw [hM.isHermitian.isSymm.dotProduct_mulVec_comm]
    simp only [τw, mulVec_mulVec, mul_inv_self_of_posDef hM, one_mulVec, dotProduct_comm]
  have h2 : τw ⬝ᵥ (M *ᵥ τw) = w ⬝ᵥ (M⁻¹ *ᵥ w) := by
    simp only [τw, mulVec_mulVec, mul_inv_self_of_posDef hM, one_mulVec]
    rw [dotProduct_comm, (inv_isSymm_of_posDef hM).dotProduct_mulVec_comm, dotProduct_comm]
  rw [h1, ← h2]
  exact cauchy_schwarz_posDef_real hM τw τ

private lemma isSymm_schurComplement1_real {Nσ Nu : Type*} [Fintype Nσ] [DecidableEq Nσ]
    {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ) :
    (Matrix.schurComplement1 Mσ B).IsSymm := by
  rw [Matrix.IsSymm, Matrix.schurComplement1_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (inv_isSymm_of_posDef hMσ).eq, Matrix.mul_assoc]

private lemma transpose_mul_inv_mul_transpose {Nσ Nu Nγ : Type*} [Fintype Nσ] [DecidableEq Nσ]
    {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) :
    (B * Mσ⁻¹ * Cᵀ)ᵀ = C * Mσ⁻¹ * Bᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (inv_isSymm_of_posDef hMσ).eq, Matrix.mul_assoc]

private lemma posDef_schurComplement1_of_inj {Nσ Nγ : Type*} [Fintype Nσ] [DecidableEq Nσ]
    [Fintype Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) {C : Matrix Nγ Nσ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) : (Matrix.schurComplement1 Mσ C).PosDef :=
  hMσ.posDef_schurComplement1 (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr hC)

/-! ### 1. Local Elimination of Stress and Rotation -/

section LocalSchur

variable {Nσ Nu Nγ : Type*}

/-- Locally condensed displacement operator
`S_{uu} - (B M_σ⁻¹ Cᵀ) S_{γγ}⁻¹ (C M_σ⁻¹ Bᵀ)` written via `Matrix.schurComplement1`. -/
noncomputable def reducedMat [Fintype Nσ] [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ]
    (Mσ : Matrix Nσ Nσ ℝ) (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) : Matrix Nu Nu ℝ :=
  Matrix.schurComplement1 Mσ B -
    (B * Mσ⁻¹ * Cᵀ) * (Matrix.schurComplement1 Mσ C)⁻¹ * (C * Mσ⁻¹ * Bᵀ)

/-- Definitional unfolding of `reducedMat`. -/
theorem reducedMat_def [Fintype Nσ] [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ]
    (Mσ : Matrix Nσ Nσ ℝ) (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) :
    reducedMat Mσ B C =
      Matrix.schurComplement1 Mσ B -
        (B * Mσ⁻¹ * Cᵀ) * (Matrix.schurComplement1 Mσ C)⁻¹ * (C * Mσ⁻¹ * Bᵀ) := rfl

/-- Symmetry of `reducedMat` when `Mσ` is positive definite and `Cᵀ *ᵥ ·` is injective. -/
theorem isSymm_reducedMat [Fintype Nσ] [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ]
    {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) : (reducedMat Mσ B C).IsSymm := by
  have hSγγ := posDef_schurComplement1_of_inj hMσ hC
  rw [Matrix.IsSymm, reducedMat_def, Matrix.transpose_sub,
    (isSymm_schurComplement1_real hMσ B).eq, Matrix.transpose_mul,
    transpose_mul_inv_mul_transpose hMσ C B, Matrix.transpose_mul,
    transpose_mul_inv_mul_transpose hMσ B C, (inv_isSymm_of_posDef hSγγ).eq, ← Matrix.mul_assoc]

/-- Mixed-system block elimination equivalence between the three-field saddle-point system and
the locally reduced displacement system with recovered rotation and stress. -/
theorem mixedSystem_iff_reduced [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ)
    {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (σ : Nσ → ℝ) (u f : Nu → ℝ)
    (γ : Nγ → ℝ) :
    (Mσ *ᵥ σ + Bᵀ *ᵥ u + Cᵀ *ᵥ γ = 0 ∧ B *ᵥ σ = -f ∧ C *ᵥ σ = 0) ↔
      (reducedMat Mσ B C *ᵥ u = f ∧
        γ = -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ u) ∧
        σ = -Mσ⁻¹ *ᵥ (Bᵀ *ᵥ u + Cᵀ *ᵥ γ)) := by
  have hSγγ := posDef_schurComplement1_of_inj hMσ hC
  have h1 : Mσ *ᵥ σ + Bᵀ *ᵥ u + Cᵀ *ᵥ γ = 0 ↔ σ = -Mσ⁻¹ *ᵥ (Bᵀ *ᵥ u + Cᵀ *ᵥ γ) := by
    constructor
    · intro h
      have h' : Mσ *ᵥ σ = -(Bᵀ *ᵥ u + Cᵀ *ᵥ γ) :=
        eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using h)
      have h'' := congr_arg (Mσ⁻¹ *ᵥ ·) h'
      rwa [mulVec_mulVec, inv_mul_self_of_posDef hMσ, one_mulVec, mulVec_neg, ← neg_mulVec] at h''
    · intro h
      have h' := congr_arg (Mσ *ᵥ ·) h
      rw [neg_mulVec, mulVec_neg, mulVec_mulVec, mul_inv_self_of_posDef hMσ, one_mulVec] at h'
      rw [h', add_assoc, neg_add_cancel]
  constructor
  · rintro ⟨hσ, hB, hCσ⟩
    have hσ' := h1.mp hσ
    have hB' : Matrix.schurComplement1 Mσ B *ᵥ u + (B * Mσ⁻¹ * Cᵀ) *ᵥ γ = f := by
      have hB1 : B *ᵥ (-Mσ⁻¹ *ᵥ (Bᵀ *ᵥ u + Cᵀ *ᵥ γ)) =
          -(Matrix.schurComplement1 Mσ B *ᵥ u + (B * Mσ⁻¹ * Cᵀ) *ᵥ γ) := by
        rw [neg_mulVec, mulVec_neg, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
          mulVec_mulVec, mulVec_mulVec, ← Matrix.schurComplement1_def, neg_add]
      rw [hσ', hB1] at hB
      exact neg_inj.mp hB
    have hC' : Matrix.schurComplement1 Mσ C *ᵥ γ = -((C * Mσ⁻¹ * Bᵀ) *ᵥ u) := by
      have hC1 : C *ᵥ (-Mσ⁻¹ *ᵥ (Bᵀ *ᵥ u + Cᵀ *ᵥ γ)) =
          -((C * Mσ⁻¹ * Bᵀ) *ᵥ u + Matrix.schurComplement1 Mσ C *ᵥ γ) := by
        rw [neg_mulVec, mulVec_neg, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
          mulVec_mulVec, mulVec_mulVec, ← Matrix.schurComplement1_def, neg_add]
      rw [hσ', hC1] at hCσ
      exact eq_neg_of_add_eq_zero_right (neg_eq_zero.mp hCσ)
    have hγ : γ = -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ u) := by
      have h'' := congr_arg ((Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ·) hC'
      rwa [mulVec_mulVec, inv_mul_self_of_posDef hSγγ, one_mulVec, mulVec_neg,
        ← neg_mulVec] at h''
    have hu : reducedMat Mσ B C *ᵥ u = f := by
      have hB1 : Matrix.schurComplement1 Mσ B *ᵥ u +
          (B * Mσ⁻¹ * Cᵀ) *ᵥ
            (-(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ u)) = f :=
        hγ ▸ hB'
      rw [neg_mulVec, mulVec_neg, ← sub_eq_add_neg, mulVec_mulVec] at hB1
      rwa [reducedMat_def, sub_mulVec, ← mulVec_mulVec]
    exact ⟨hu, hγ, hσ'⟩
  · rintro ⟨hu, hγ, hσ⟩
    refine ⟨h1.mpr hσ, ?_, ?_⟩
    · have hB1 : B *ᵥ (-Mσ⁻¹ *ᵥ (Bᵀ *ᵥ u + Cᵀ *ᵥ γ)) =
          -(Matrix.schurComplement1 Mσ B *ᵥ u + (B * Mσ⁻¹ * Cᵀ) *ᵥ γ) := by
        rw [neg_mulVec, mulVec_neg, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
          mulVec_mulVec, mulVec_mulVec, ← Matrix.schurComplement1_def, neg_add]
      rw [hσ, hB1, hγ, neg_mulVec, mulVec_neg, ← sub_eq_add_neg, mulVec_mulVec]
      rw [reducedMat_def, sub_mulVec, ← mulVec_mulVec] at hu
      rw [hu]
    · have hC1 : C *ᵥ (-Mσ⁻¹ *ᵥ (Bᵀ *ᵥ u + Cᵀ *ᵥ γ)) =
          -((C * Mσ⁻¹ * Bᵀ) *ᵥ u + Matrix.schurComplement1 Mσ C *ᵥ γ) := by
        rw [neg_mulVec, mulVec_neg, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
          mulVec_mulVec, mulVec_mulVec, ← Matrix.schurComplement1_def, neg_add]
      rw [hσ, hC1, hγ, neg_mulVec, mulVec_neg, mulVec_mulVec, mul_inv_self_of_posDef hSγγ,
        one_mulVec, add_neg_cancel, neg_zero]

private lemma quadratic_completing_square [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ)
    (C : Matrix Nγ Nσ ℝ) (hC : Function.Injective Cᵀ.mulVec) (v : Nu → ℝ) (η : Nγ → ℝ) :
    let ηStar := -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v)
    (Bᵀ *ᵥ v + Cᵀ *ᵥ η) ⬝ᵥ (Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ η)) =
      v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) +
        (η - ηStar) ⬝ᵥ (Matrix.schurComplement1 Mσ C *ᵥ (η - ηStar)) := by
  intro ηStar
  have hSγγ := posDef_schurComplement1_of_inj hMσ hC
  have h1 : (Bᵀ *ᵥ v) ⬝ᵥ (Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v)) = v ⬝ᵥ (Matrix.schurComplement1 Mσ B *ᵥ v) := by
    rw [transpose_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, ← Matrix.schurComplement1_def]
  have h2 : (Cᵀ *ᵥ η) ⬝ᵥ (Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v)) = η ⬝ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v) := by
    rw [transpose_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]
  have h3 : (Bᵀ *ᵥ v) ⬝ᵥ (Mσ⁻¹ *ᵥ (Cᵀ *ᵥ η)) = η ⬝ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v) := by
    rw [(inv_isSymm_of_posDef hMσ).dotProduct_mulVec_comm, h2]
  have h4 : (Cᵀ *ᵥ η) ⬝ᵥ (Mσ⁻¹ *ᵥ (Cᵀ *ᵥ η)) = η ⬝ᵥ (Matrix.schurComplement1 Mσ C *ᵥ η) := by
    rw [transpose_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, ← Matrix.schurComplement1_def]
  have h6 : Matrix.schurComplement1 Mσ C *ᵥ ηStar = -((C * Mσ⁻¹ * Bᵀ) *ᵥ v) := by
    rw [show ηStar = -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v) from rfl,
      neg_mulVec, mulVec_neg, mulVec_mulVec, mul_inv_self_of_posDef hSγγ, one_mulVec]
  have h5 : ((C * Mσ⁻¹ * Bᵀ) *ᵥ v) ⬝ᵥ ηStar =
      -(v ⬝ᵥ (((B * Mσ⁻¹ * Cᵀ) * (Matrix.schurComplement1 Mσ C)⁻¹ * (C * Mσ⁻¹ * Bᵀ)) *ᵥ v)) := by
    rw [show ηStar = -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v) from rfl,
      neg_mulVec, dotProduct_neg, ← dotProduct_transpose_mulVec,
      transpose_mul_inv_mul_transpose hMσ C B, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have h7 : ηStar ⬝ᵥ (Matrix.schurComplement1 Mσ C *ᵥ η) = -(η ⬝ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v)) := by
    rw [hSγγ.isHermitian.isSymm.dotProduct_mulVec_comm, h6, dotProduct_neg, dotProduct_comm]
  have h8 : η ⬝ᵥ (Matrix.schurComplement1 Mσ C *ᵥ ηStar) = -(η ⬝ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v)) := by
    rw [h6, dotProduct_neg]
  have h9 : ηStar ⬝ᵥ (Matrix.schurComplement1 Mσ C *ᵥ ηStar) =
      v ⬝ᵥ (((B * Mσ⁻¹ * Cᵀ) * (Matrix.schurComplement1 Mσ C)⁻¹ * (C * Mσ⁻¹ * Bᵀ)) *ᵥ v) := by
    rw [h6, dotProduct_neg, dotProduct_comm, h5, neg_neg]
  simp only [add_dotProduct, mulVec_add, dotProduct_add, h1, h2, h3, h4, reducedMat_def, sub_mulVec,
    dotProduct_sub, sub_dotProduct, mulVec_sub, h7, h8, h9]
  ring

/-- Positive semidefiniteness of `reducedMat Mσ B C`. -/
theorem posSemidef_reducedMat [Fintype Nσ] [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ]
    [Finite Nu] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ)
    {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) : (reducedMat Mσ B C).PosSemidef := by
  have := Fintype.ofFinite Nu
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_reducedMat hMσ B hC)) fun v ↦ ?_
  let ηStar := -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v)
  have hq := quadratic_completing_square hMσ B C hC v ηStar
  dsimp only at hq
  rw [sub_self, mulVec_zero, dotProduct_zero, add_zero] at hq
  rw [star_trivial, ← hq]
  exact dotProduct_mulVec_nonneg_real hMσ.inv.posSemidef _

/-- Quadratic lower bound for the variational minimization characterization of `reducedMat`. -/
theorem dotProduct_reducedMat_mulVec_le [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ)
    {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (v : Nu → ℝ) (η : Nγ → ℝ) :
    v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) ≤
      (Bᵀ *ᵥ v + Cᵀ *ᵥ η) ⬝ᵥ (Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ η)) := by
  have hSγγ := posDef_schurComplement1_of_inj hMσ hC
  rw [quadratic_completing_square hMσ B C hC v η]
  exact le_add_of_nonneg_right (dotProduct_mulVec_nonneg_real hSγγ.posSemidef _)

/-- Attainment of the variational minimization characterization of `reducedMat` at `η⋆`. -/
theorem dotProduct_reducedMat_mulVec_attained [Fintype Nσ] [Fintype Nu] [Fintype Nγ]
    [DecidableEq Nσ] [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (v : Nu → ℝ) :
    let ηStar := -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v)
    (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar) ⬝ᵥ (Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)) =
      v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) := by
  intro ηStar
  rw [quadratic_completing_square hMσ B C hC v ηStar, sub_self, mulVec_zero, dotProduct_zero,
    add_zero]

/-- **Minimization characterization** of the reduced displacement quadratic form. -/
theorem dotProduct_reducedMat_mulVec_eq_sInf [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ)
    {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (v : Nu → ℝ) :
    v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) =
      sInf (Set.range fun η : Nγ → ℝ ↦
        (Bᵀ *ᵥ v + Cᵀ *ᵥ η) ⬝ᵥ (Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ η))) := by
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨η, rfl⟩; exact dotProduct_reducedMat_mulVec_le hMσ B hC v η
  · rw [← dotProduct_reducedMat_mulVec_attained hMσ B hC v]
    exact csInf_le ⟨v ⬝ᵥ (reducedMat Mσ B C *ᵥ v), by
      rintro _ ⟨η, rfl⟩; exact dotProduct_reducedMat_mulVec_le hMσ B hC v η⟩ ⟨_, rfl⟩

private lemma riesz_rep_reduced [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (B : Matrix Nu Nσ ℝ)
    {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (v : Nu → ℝ) :
    let ηStar := -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v)
    let τStar := -Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)
    C *ᵥ τStar = 0 ∧
      (∀ ω : Nσ → ℝ, C *ᵥ ω = 0 → τStar ⬝ᵥ (Mσ *ᵥ ω) = -(ω ⬝ᵥ (Bᵀ *ᵥ v))) ∧
      τStar ⬝ᵥ (Mσ *ᵥ τStar) = v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) := by
  intro ηStar τStar
  have hSγγ := posDef_schurComplement1_of_inj hMσ hC
  have hCτ : C *ᵥ τStar = 0 := by
    have h1 : C *ᵥ (-Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)) =
        -((C * Mσ⁻¹ * Bᵀ) *ᵥ v + Matrix.schurComplement1 Mσ C *ᵥ ηStar) := by
      rw [neg_mulVec, mulVec_neg, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
        mulVec_mulVec, mulVec_mulVec, ← Matrix.schurComplement1_def, neg_add]
    change C *ᵥ (-Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)) = 0
    rw [h1]
    change -((C * Mσ⁻¹ * Bᵀ) *ᵥ v +
      Matrix.schurComplement1 Mσ C *ᵥ
        (-(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v))) = 0
    rw [neg_mulVec, mulVec_neg, mulVec_mulVec, mul_inv_self_of_posDef hSγγ, one_mulVec,
      add_neg_cancel, neg_zero]
  have hMω : Mσ *ᵥ τStar = -(Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar) := by
    change Mσ *ᵥ (-Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)) = -(Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)
    rw [neg_mulVec, mulVec_neg, mulVec_mulVec, mul_inv_self_of_posDef hMσ, one_mulVec]
  have hRiesz : ∀ ω : Nσ → ℝ, C *ᵥ ω = 0 → τStar ⬝ᵥ (Mσ *ᵥ ω) = -(ω ⬝ᵥ (Bᵀ *ᵥ v)) := by
    intro ω hCω
    rw [hMσ.isHermitian.isSymm.dotProduct_mulVec_comm, hMω, dotProduct_neg, dotProduct_add,
      dotProduct_comm _ (Bᵀ *ᵥ v), dotProduct_comm _ (Cᵀ *ᵥ ηStar),
      dotProduct_comm (Cᵀ *ᵥ ηStar) ω, dotProduct_transpose_mulVec, hCω, zero_dotProduct,
      add_zero, dotProduct_comm (Bᵀ *ᵥ v) ω]
  have hnorm : τStar ⬝ᵥ (Mσ *ᵥ τStar) = v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) := by
    rw [← dotProduct_reducedMat_mulVec_attained hMσ B hC v, hMω]
    change (-Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)) ⬝ᵥ (-(Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)) = _
    rw [neg_mulVec, neg_dotProduct_neg, dotProduct_comm]
  exact ⟨hCτ, hRiesz, hnorm⟩

private lemma dotProduct_reducedMat_mulVec_eq_sSup_nonempty [Fintype Nσ] [Fintype Nu]
    [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (v : Nu → ℝ)
    (hne : ({ r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ C *ᵥ τ = 0 ∧
      r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) }).Nonempty) :
    v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) =
      sSup { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ C *ᵥ τ = 0 ∧
        r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) } := by
  let S : Set ℝ := { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ C *ᵥ τ = 0 ∧
    r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) }
  obtain ⟨hCτ, hRiesz, hnorm⟩ := riesz_rep_reduced hMσ B hC v
  set ηStar := -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v)
  set τStar := -Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)
  have hbdd : ∀ r ∈ S, r ≤ v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) := by
    rintro r ⟨τ, hτ, hCτ', rfl⟩
    rw [div_le_iff₀ (dotProduct_mulVec_pos_real hMσ hτ)]
    have hcs := cauchy_schwarz_posDef_real hMσ τStar τ
    rw [← neg_sq (τStar ⬝ᵥ (Mσ *ᵥ τ)), hRiesz τ hCτ', neg_sq, hnorm] at hcs
    linarith
  refine le_antisymm ?_ (csSup_le hne hbdd)
  by_cases hτ0 : τStar = 0
  · obtain ⟨r₀, hr₀⟩ := hne
    rcases hr₀ with ⟨τ₀, hτ₀, hCτ₀, rfl⟩
    have hval := hRiesz τ₀ hCτ₀
    rw [hτ0, zero_dotProduct, eq_comm, neg_eq_zero] at hval
    rw [← hnorm, hτ0, zero_dotProduct]
    have h0mem : (0 : ℝ) ∈ S := ⟨τ₀, hτ₀, hCτ₀, by simp [hval]⟩
    exact le_csSup ⟨_, hbdd⟩ h0mem
  · have hpos : 0 < τStar ⬝ᵥ (Mσ *ᵥ τStar) := dotProduct_mulVec_pos_real hMσ hτ0
    have h1 : (τStar ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 = (v ⬝ᵥ (reducedMat Mσ B C *ᵥ v)) ^ 2 := by
      rw [← neg_sq (τStar ⬝ᵥ (Bᵀ *ᵥ v)), ← hRiesz τStar hCτ, hnorm]
    exact le_csSup ⟨_, hbdd⟩ ⟨τStar, hτ0, hCτ, by
      rw [h1, hnorm, sq, mul_div_cancel_right₀ _ (by rw [← hnorm]; exact hpos.ne')]⟩

private lemma dotProduct_reducedMat_mulVec_eq_sSup_uncond [Fintype Nσ] [Fintype Nu] [Fintype Nγ]
    [DecidableEq Nσ] [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (v : Nu → ℝ) :
    v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) =
      sSup { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ C *ᵥ τ = 0 ∧
        r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) } := by
  by_cases hne : ({ r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ C *ᵥ τ = 0 ∧
      r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) }).Nonempty
  · exact dotProduct_reducedMat_mulVec_eq_sSup_nonempty hMσ B hC v hne
  · obtain ⟨hCτ, -, hnorm⟩ := riesz_rep_reduced hMσ B hC v
    set ηStar := -(Matrix.schurComplement1 Mσ C)⁻¹ *ᵥ ((C * Mσ⁻¹ * Bᵀ) *ᵥ v)
    set τStar := -Mσ⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)
    have hτ0 : τStar = 0 := by
      by_contra hne0
      exact hne ⟨_, τStar, hne0, hCτ, rfl⟩
    rw [← hnorm, hτ0, zero_dotProduct]
    exact (Set.not_nonempty_iff_eq_empty.mp hne ▸ Real.sSup_empty).symm

/-- Constrained local Schur complement characterization: when `C *ᵥ τ = 0` admits a nonzero
solution, the local reduced quadratic form equals the dual supremum over nonzero stresses in
`ker C`. -/
theorem dotProduct_reducedMat_mulVec_eq_sSup [Fintype Nσ] [Fintype Nu] [Fintype Nγ]
    [DecidableEq Nσ] [DecidableEq Nγ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    (hker : ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ C *ᵥ τ = 0) (v : Nu → ℝ) :
    v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) =
      sSup { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ C *ᵥ τ = 0 ∧
        r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) } := by
  obtain ⟨τ₀, hτ₀, hCτ₀⟩ := hker
  exact dotProduct_reducedMat_mulVec_eq_sSup_nonempty hMσ B hC v ⟨_, τ₀, hτ₀, hCτ₀, rfl⟩

/-- **Unconstrained dual supremum identity**: `w ⬝ᵥ Mσ⁻¹ *ᵥ w` equals the supremum over `τ ≠ 0`
of `(w ⬝ᵥ τ)^2 / (τ ⬝ᵥ Mσ *ᵥ τ)`. -/
theorem dotProduct_mulVec_inv_eq_sSup [Fintype Nσ] [DecidableEq Nσ] [Nonempty Nσ]
    {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef) (w : Nσ → ℝ) :
    w ⬝ᵥ (Mσ⁻¹ *ᵥ w) =
      sSup { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ r = (w ⬝ᵥ τ) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) } := by
  let S : Set ℝ := { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧ r = (w ⬝ᵥ τ) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) }
  obtain ⟨i₀⟩ := ‹Nonempty Nσ›
  have hsing_ne : (fun j : Nσ ↦ if j = i₀ then (1 : ℝ) else 0) ≠ 0 :=
    fun h ↦ by simpa using congr_fun h i₀
  have hne : S.Nonempty := ⟨_, _, hsing_ne, rfl⟩
  have hbdd : ∀ r ∈ S, r ≤ w ⬝ᵥ (Mσ⁻¹ *ᵥ w) := by
    rintro r ⟨τ, hτ, rfl⟩
    rw [div_le_iff₀ (dotProduct_mulVec_pos_real hMσ hτ), dotProduct_comm w τ]
    exact dual_riesz_bound hMσ w τ
  refine le_antisymm ?_ (csSup_le hne hbdd)
  set τw := Mσ⁻¹ *ᵥ w
  by_cases hτ : τw = 0
  · have hw : w = 0 := by
      simpa only [τw, mulVec_mulVec, mul_inv_self_of_posDef hMσ, one_mulVec, mulVec_zero] using
        congr_arg (Mσ *ᵥ ·) hτ
    have h0le : 0 ≤ sSup S :=
      (div_nonneg (sq_nonneg _) (dotProduct_mulVec_pos_real hMσ hsing_ne).le).trans
        (le_csSup ⟨_, hbdd⟩ ⟨_, hsing_ne, rfl⟩)
    rw [hw, zero_dotProduct]
    exact h0le.trans_eq (by congr 1; ext r; simp [S, hw])
  · have hpos : 0 < τw ⬝ᵥ (Mσ *ᵥ τw) := dotProduct_mulVec_pos_real hMσ hτ
    have hnorm : τw ⬝ᵥ (Mσ *ᵥ τw) = w ⬝ᵥ (Mσ⁻¹ *ᵥ w) := by
      simp only [τw, mulVec_mulVec, mul_inv_self_of_posDef hMσ, one_mulVec]
      rw [dotProduct_comm, (inv_isSymm_of_posDef hMσ).dotProduct_mulVec_comm, dotProduct_comm]
    have hmem : w ⬝ᵥ (Mσ⁻¹ *ᵥ w) ∈ S := ⟨τw, hτ, by
      have hwt : w ⬝ᵥ τw = w ⬝ᵥ (Mσ⁻¹ *ᵥ w) := rfl
      rw [hwt, hnorm, sq, mul_div_cancel_right₀ _ (by rw [← hnorm]; exact hpos.ne')]⟩
    exact le_csSup ⟨_, hbdd⟩ hmem

/-- **Unconstrained min-sup characterization** of the reduced displacement quadratic form. -/
theorem dotProduct_reducedMat_mulVec_eq_sInf_sSup [Fintype Nσ] [Fintype Nu] [Fintype Nγ]
    [DecidableEq Nσ] [DecidableEq Nγ] [Nonempty Nσ] {Mσ : Matrix Nσ Nσ ℝ} (hMσ : Mσ.PosDef)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (v : Nu → ℝ) :
    v ⬝ᵥ (reducedMat Mσ B C *ᵥ v) =
      sInf (Set.range fun η : Nγ → ℝ ↦
        sSup { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧
          r = ((Bᵀ *ᵥ v + Cᵀ *ᵥ η) ⬝ᵥ τ) ^ 2 / (τ ⬝ᵥ (Mσ *ᵥ τ)) }) := by
  rw [dotProduct_reducedMat_mulVec_eq_sInf hMσ B hC v]
  congr 1; ext x; simp only [Set.mem_range]
  exact ⟨fun ⟨η, h⟩ ↦ ⟨η, (dotProduct_mulVec_inv_eq_sSup hMσ (Bᵀ *ᵥ v + Cᵀ *ᵥ η)).symm.trans h⟩,
    fun ⟨η, h⟩ ↦ ⟨η, (dotProduct_mulVec_inv_eq_sSup hMσ (Bᵀ *ᵥ v + Cᵀ *ᵥ η)).trans h⟩⟩

end LocalSchur

/-! ### 2. Orthogonal Spherical-Mode Splitting -/

section SphericalSplitting

variable {Nσ Nu Nγ : Type*}

/-- Parameter-dependent compliance matrix
`M_λ = (1 / (2 * μ)) • M_dev + (1 / (d * λ + 2 * μ)) • M_sph`. -/
noncomputable def complianceMat (d : ℕ) (M_dev M_sph : Matrix Nσ Nσ ℝ) (μ lam : ℝ) :
    Matrix Nσ Nσ ℝ :=
  (1 / (2 * μ)) • M_dev + (1 / ((d : ℝ) * lam + 2 * μ)) • M_sph

/-- Definitional unfolding of `complianceMat`. -/
theorem complianceMat_def (d : ℕ) (M_dev M_sph : Matrix Nσ Nσ ℝ) (μ lam : ℝ) :
    complianceMat d M_dev M_sph μ lam =
      (1 / (2 * μ)) • M_dev + (1 / ((d : ℝ) * lam + 2 * μ)) • M_sph := rfl

/-- At `λ = 0`, `complianceMat` simplifies to `(1 / (2 * μ)) • M_L2` when `M_L2 = M_dev + M_sph`. -/
theorem complianceMat_zero_eq (d : ℕ) {M_L2 M_dev M_sph : Matrix Nσ Nσ ℝ}
    (hsplit : M_L2 = M_dev + M_sph) (μ : ℝ) :
    complianceMat d M_dev M_sph μ 0 = (1 / (2 * μ)) • M_L2 := by
  rw [complianceMat_def, mul_zero, zero_add, ← smul_add, ← hsplit]

/-- When `M_L2 = M_dev + M_sph` with `M_L2.PosDef` and `M_dev, M_sph.PosSemidef`, the compliance
matrix `complianceMat d M_dev M_sph μ lam` is positive definite for `d ≠ 0`, `0 < μ`, `0 ≤ lam`. -/
theorem posDef_complianceMat [Finite Nσ] {d : ℕ} (hd : d ≠ 0) {M_L2 M_dev M_sph : Matrix Nσ Nσ ℝ}
    (hL2 : M_L2.PosDef) (hdev : M_dev.PosSemidef) (hsph : M_sph.PosSemidef)
    (hsplit : M_L2 = M_dev + M_sph) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    (complianceMat d M_dev M_sph μ lam).PosDef := by
  have := Fintype.ofFinite Nσ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have h2μ_pos : 0 < 2 * μ := by linarith
  have hdl_pos : 0 < (d : ℝ) * lam + 2 * μ := by positivity
  have hdiff_nonneg : 0 ≤ 1 / (2 * μ) - 1 / ((d : ℝ) * lam + 2 * μ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le h2μ_pos
      (le_add_of_nonneg_left (mul_nonneg hd_pos.le hlam)))
  have hHerm : (complianceMat d M_dev M_sph μ lam).IsHermitian :=
    ((hdev.smul (div_nonneg zero_le_one h2μ_pos.le)).add
      (hsph.smul (div_nonneg zero_le_one hdl_pos.le))).isHermitian
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have heq : complianceMat d M_dev M_sph μ lam =
      (1 / ((d : ℝ) * lam + 2 * μ)) • M_L2 +
        (1 / (2 * μ) - 1 / ((d : ℝ) * lam + 2 * μ)) • M_dev := by
    rw [complianceMat_def, hsplit, smul_add, sub_smul]; abel
  rw [heq]
  simpa only [star_trivial] using ((hL2.smul (div_pos one_pos hdl_pos)).add_posSemidef
    (hdev.smul hdiff_nonneg)).dotProduct_mulVec_pos hx

/-- Submodule `{ τ | C *ᵥ τ = 0 ∧ τ ⬝ᵥ (M_L2 *ᵥ J) = 0 }`. -/
def kerC0 [Fintype Nσ] (C : Matrix Nγ Nσ ℝ) (M_L2 : Matrix Nσ Nσ ℝ) (J : Nσ → ℝ) :
    Submodule ℝ (Nσ → ℝ) where
  carrier := { τ : Nσ → ℝ | C *ᵥ τ = 0 ∧ τ ⬝ᵥ (M_L2 *ᵥ J) = 0 }
  zero_mem' := ⟨mulVec_zero C, zero_dotProduct _⟩
  add_mem' {x y} hx hy := ⟨by rw [mulVec_add, hx.1, hy.1, add_zero],
    by rw [add_dotProduct, hx.2, hy.2, add_zero]⟩
  smul_mem' c {x} hx := ⟨by rw [mulVec_smul, hx.1, smul_zero],
    by rw [smul_dotProduct, hx.2, smul_zero]⟩

/-- Definitional unfolding of `kerC0`. -/
theorem kerC0_def [Fintype Nσ] (C : Matrix Nγ Nσ ℝ) (M_L2 : Matrix Nσ Nσ ℝ) (J : Nσ → ℝ) :
    (kerC0 C M_L2 J : Set (Nσ → ℝ)) =
      { τ : Nσ → ℝ | C *ᵥ τ = 0 ∧ τ ⬝ᵥ (M_L2 *ᵥ J) = 0 } := rfl

/-- Membership characterization for `kerC0`. -/
@[simp]
theorem mem_kerC0_iff [Fintype Nσ] {C : Matrix Nγ Nσ ℝ} {M_L2 : Matrix Nσ Nσ ℝ} {J τ : Nσ → ℝ} :
    τ ∈ kerC0 C M_L2 J ↔ C *ᵥ τ = 0 ∧ τ ⬝ᵥ (M_L2 *ᵥ J) = 0 := Iff.rfl

/-- Local volumetric divergence pairing `J ⬝ᵥ (Bᵀ *ᵥ v)`. -/
def dVal [Fintype Nσ] [Fintype Nu] (B : Matrix Nu Nσ ℝ) (J : Nσ → ℝ) (v : Nu → ℝ) : ℝ :=
  J ⬝ᵥ (Bᵀ *ᵥ v)

/-- Definitional unfolding of `dVal`. -/
theorem dVal_def [Fintype Nσ] [Fintype Nu] (B : Matrix Nu Nσ ℝ) (J : Nσ → ℝ) (v : Nu → ℝ) :
    dVal B J v = J ⬝ᵥ (Bᵀ *ᵥ v) := rfl

/-- Remainder dual supremum over nonzero stresses in `kerC0 C M_L2 J`. -/
noncomputable def remDualSup [Fintype Nσ] [Fintype Nu] (M_lam : Matrix Nσ Nσ ℝ)
    (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) (M_L2 : Matrix Nσ Nσ ℝ) (J : Nσ → ℝ)
    (v : Nu → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ τ ∈ kerC0 C M_L2 J, τ ≠ 0 ∧ r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (M_lam *ᵥ τ)) }

/-- Definitional unfolding of `remDualSup`. -/
theorem remDualSup_def [Fintype Nσ] [Fintype Nu] (M_lam : Matrix Nσ Nσ ℝ) (B : Matrix Nu Nσ ℝ)
    (C : Matrix Nγ Nσ ℝ) (M_L2 : Matrix Nσ Nσ ℝ) (J : Nσ → ℝ) (v : Nu → ℝ) :
    remDualSup M_lam B C M_L2 J v =
      sSup { r : ℝ | ∃ τ ∈ kerC0 C M_L2 J, τ ≠ 0 ∧
        r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (M_lam *ᵥ τ)) } := rfl

/-- Augmented constraint matrix extending `C` by the row `M_L2 *ᵥ J`, with kernel `kerC0`. -/
def augC [Fintype Nσ] (C : Matrix Nγ Nσ ℝ) (M_L2 : Matrix Nσ Nσ ℝ) (J : Nσ → ℝ) :
    Matrix (Nγ ⊕ Fin 1) Nσ ℝ :=
  Matrix.fromRows C (Matrix.of fun _ j ↦ (M_L2 *ᵥ J) j)

/-- Definitional unfolding of `augC`. -/
theorem augC_def [Fintype Nσ] (C : Matrix Nγ Nσ ℝ) (M_L2 : Matrix Nσ Nσ ℝ) (J : Nσ → ℝ) :
    augC C M_L2 J = Matrix.fromRows C (Matrix.of fun _ j ↦ (M_L2 *ᵥ J) j) := rfl

/-- Kernel characterization: `augC C M_L2 J *ᵥ τ = 0 ↔ τ ∈ kerC0 C M_L2 J`. -/
@[simp]
theorem augC_mulVec_eq_zero_iff [Fintype Nσ] (C : Matrix Nγ Nσ ℝ) (M_L2 : Matrix Nσ Nσ ℝ)
    (J τ : Nσ → ℝ) : augC C M_L2 J *ᵥ τ = 0 ↔ τ ∈ kerC0 C M_L2 J := by
  rw [augC_def, Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congr_fun h (Sum.inl i),
      by simpa [mulVec, dotProduct, mul_comm] using congr_fun h (Sum.inr 0)⟩
  · rintro ⟨hCτ, hJτ⟩
    ext (i | _)
    · exact congr_fun hCτ i
    · simpa [mulVec, dotProduct, mul_comm] using hJτ

/-- Full row rank of `augC C M_L2 J`: `Function.Injective (augC C M_L2 J)ᵀ.mulVec`. -/
theorem augC_transpose_mulVec_injective [Fintype Nσ] [Fintype Nγ] {C : Matrix Nγ Nσ ℝ}
    {M_L2 : Matrix Nσ Nσ ℝ} {J : Nσ → ℝ} (hC : Function.Injective Cᵀ.mulVec)
    (hCJ : C *ᵥ J = 0) (hJ_norm : J ⬝ᵥ (M_L2 *ᵥ J) = 1) :
    Function.Injective (augC C M_L2 J)ᵀ.mulVec := by
  intro η₁ η₂ hη
  have hsub : (augC C M_L2 J)ᵀ *ᵥ (η₁ - η₂) = 0 := by rw [mulVec_sub, hη, sub_self]
  have hrow : Cᵀ *ᵥ ((η₁ - η₂) ∘ Sum.inl) + ((η₁ - η₂) (Sum.inr 0)) • (M_L2 *ᵥ J) = 0 := by
    ext j
    have hj := congr_fun hsub j
    simpa [augC_def, Matrix.transpose_fromRows, Matrix.fromCols_mulVec, mulVec, dotProduct,
      mul_comm] using hj
  have hdot := congr_arg (J ⬝ᵥ ·) hrow
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec, hCJ,
    zero_dotProduct, zero_add, hJ_norm, mul_one, dotProduct_zero] at hdot
  have hη1 : ((η₁ - η₂) ∘ Sum.inl) = 0 := by
    rw [hdot, zero_smul, add_zero] at hrow
    exact hC (by simpa only [mulVec_zero] using hrow)
  ext (i | k)
  · exact sub_eq_zero.mp (congr_fun hη1 i)
  · rw [Fin.eq_zero k]; exact sub_eq_zero.mp hdot

/-- **Bilinear form realization** of `remDualSup` via `reducedMat M_lam B (augC C M_L2 J)`. -/
theorem remDualSup_eq_reducedMat_augC [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {M_lam : Matrix Nσ Nσ ℝ} (hM : M_lam.PosDef) (B : Matrix Nu Nσ ℝ)
    {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (M_L2 : Matrix Nσ Nσ ℝ)
    {J : Nσ → ℝ} (hCJ : C *ᵥ J = 0) (hJ_norm : J ⬝ᵥ (M_L2 *ᵥ J) = 1) (v : Nu → ℝ) :
    remDualSup M_lam B C M_L2 J v =
      v ⬝ᵥ (reducedMat M_lam B (augC C M_L2 J) *ᵥ v) := by
  have haug := augC_transpose_mulVec_injective hC hCJ hJ_norm
  rw [dotProduct_reducedMat_mulVec_eq_sSup_uncond hM B haug v, remDualSup_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, augC_mulVec_eq_zero_iff]
  exact ⟨fun ⟨τ, hm, hn, hr⟩ ↦ ⟨τ, hn, hm, hr⟩, fun ⟨τ, hn, hm, hr⟩ ↦ ⟨τ, hm, hn, hr⟩⟩

/-- Symmetry of the remainder matrix `reducedMat M_lam B (augC C M_L2 J)`. -/
theorem isSymm_reducedMat_augC [Fintype Nσ] [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ]
    {M_lam : Matrix Nσ Nσ ℝ} (hM : M_lam.PosDef) (B : Matrix Nu Nσ ℝ)
    {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (M_L2 : Matrix Nσ Nσ ℝ)
    {J : Nσ → ℝ} (hCJ : C *ᵥ J = 0) (hJ_norm : J ⬝ᵥ (M_L2 *ᵥ J) = 1) :
    (reducedMat M_lam B (augC C M_L2 J)).IsSymm :=
  isSymm_reducedMat hM B (augC_transpose_mulVec_injective hC hCJ hJ_norm)

/-- Positive semidefiniteness of `reducedMat M_lam B (augC C M_L2 J)`. -/
theorem posSemidef_reducedMat_augC [Fintype Nσ] [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ]
    [Finite Nu] {M_lam : Matrix Nσ Nσ ℝ} (hM : M_lam.PosDef) (B : Matrix Nu Nσ ℝ)
    {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) (M_L2 : Matrix Nσ Nσ ℝ)
    {J : Nσ → ℝ} (hCJ : C *ᵥ J = 0) (hJ_norm : J ⬝ᵥ (M_L2 *ᵥ J) = 1) :
    (reducedMat M_lam B (augC C M_L2 J)).PosSemidef :=
  posSemidef_reducedMat hM B (augC_transpose_mulVec_injective hC hCJ hJ_norm)

/-- Exact orthogonal spherical-mode splitting of the reduced local quadratic form into the
bulk term `((d : ℝ) * lam + 2 * μ) * (dVal B J v) ^ 2` and remainder `remDualSup`. -/
theorem spherical_splitting_eq [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {d : ℕ} (hd : d ≠ 0) {M_L2 M_dev M_sph : Matrix Nσ Nσ ℝ}
    (hL2 : M_L2.PosDef) (hdev : M_dev.PosSemidef) (hsph : M_sph.PosSemidef)
    (hsplit : M_L2 = M_dev + M_sph) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    {J : Nσ → ℝ} (hCJ : C *ᵥ J = 0) (hJ_norm : J ⬝ᵥ (M_L2 *ᵥ J) = 1)
    (hdevJ : M_dev *ᵥ J = 0) (hsphJ : M_sph *ᵥ J = M_L2 *ᵥ J) (v : Nu → ℝ) :
    let M_lam := complianceMat d M_dev M_sph μ lam
    v ⬝ᵥ (reducedMat M_lam B C *ᵥ v) =
      ((d : ℝ) * lam + 2 * μ) * (dVal B J v) ^ 2 + remDualSup M_lam B C M_L2 J v := by
  intro M_lam
  have hMlam : M_lam.PosDef := posDef_complianceMat hd hL2 hdev hsph hsplit hμ hlam
  have haug := augC_transpose_mulVec_injective hC hCJ hJ_norm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hdl_pos : 0 < (d : ℝ) * lam + 2 * μ := by positivity
  have hMJ : M_lam *ᵥ J = (1 / ((d : ℝ) * lam + 2 * μ)) • (M_L2 *ᵥ J) := by
    simp only [M_lam, complianceMat_def, add_mulVec, smul_mulVec, hdevJ, smul_zero, zero_add, hsphJ]
  have hJJ : J ⬝ᵥ (M_lam *ᵥ J) = 1 / ((d : ℝ) * lam + 2 * μ) := by
    rw [hMJ, dotProduct_smul, smul_eq_mul, hJ_norm, mul_one]
  obtain ⟨hCτ, hRiesz, hnorm⟩ := riesz_rep_reduced hMlam B hC v
  obtain ⟨hCτ_ext, hRiesz_ext, hnorm_ext⟩ := riesz_rep_reduced hMlam B haug v
  set ηStar := -(Matrix.schurComplement1 M_lam C)⁻¹ *ᵥ ((C * M_lam⁻¹ * Bᵀ) *ᵥ v)
  set τStar := -M_lam⁻¹ *ᵥ (Bᵀ *ᵥ v + Cᵀ *ᵥ ηStar)
  set ηExt := -(Matrix.schurComplement1 M_lam (augC C M_L2 J))⁻¹ *ᵥ
    (((augC C M_L2 J) * M_lam⁻¹ * Bᵀ) *ᵥ v)
  set τExt := -M_lam⁻¹ *ᵥ (Bᵀ *ᵥ v + (augC C M_L2 J)ᵀ *ᵥ ηExt)
  have hτExt_mem : τExt ∈ kerC0 C M_L2 J := (augC_mulVec_eq_zero_iff C M_L2 J τExt).mp hCτ_ext
  set c := τStar ⬝ᵥ (M_L2 *ᵥ J)
  set τ0 := τStar - c • J
  have hτ0_mem : τ0 ∈ kerC0 C M_L2 J :=
    ⟨by rw [mulVec_sub, mulVec_smul, hCτ, hCJ, smul_zero, sub_zero],
      by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hJ_norm, mul_one, sub_self]⟩
  have hc_val : c = -((d : ℝ) * lam + 2 * μ) * dVal B J v := by
    have h1 := hRiesz J hCJ
    rw [hMJ, dotProduct_smul, smul_eq_mul] at h1
    change (1 / ((d : ℝ) * lam + 2 * μ)) * c = -(dVal B J v) at h1
    have h1' := congr_arg (((d : ℝ) * lam + 2 * μ) * ·) h1
    rw [← mul_assoc, mul_one_div_cancel hdl_pos.ne', one_mul] at h1'
    linarith
  have hM_orth : ∀ ω ∈ kerC0 C M_L2 J, J ⬝ᵥ (M_lam *ᵥ ω) = 0 := fun ω hω ↦ by
    rw [hMlam.isHermitian.isSymm.dotProduct_mulVec_comm, hMJ, dotProduct_smul, smul_eq_mul, hω.2,
      mul_zero]
  have hτ0_eq : τ0 = τExt := by
    have hdiff_mem : τ0 - τExt ∈ kerC0 C M_L2 J := (kerC0 C M_L2 J).sub_mem hτ0_mem hτExt_mem
    have h0 : (τ0 - τExt) ⬝ᵥ (M_lam *ᵥ (τ0 - τExt)) = 0 := by
      have hLHS : τ0 ⬝ᵥ (M_lam *ᵥ (τ0 - τExt)) = -((τ0 - τExt) ⬝ᵥ (Bᵀ *ᵥ v)) := by
        rw [show τ0 = τStar - c • J from rfl, sub_dotProduct, smul_dotProduct, smul_eq_mul,
          hM_orth _ hdiff_mem, mul_zero, sub_zero]
        exact hRiesz (τ0 - τExt) hdiff_mem.1
      have hRHS : τExt ⬝ᵥ (M_lam *ᵥ (τ0 - τExt)) = -((τ0 - τExt) ⬝ᵥ (Bᵀ *ᵥ v)) :=
        hRiesz_ext (τ0 - τExt) ((augC_mulVec_eq_zero_iff C M_L2 J (τ0 - τExt)).mpr hdiff_mem)
      rw [sub_dotProduct, hLHS, hRHS, sub_self]
    by_contra hne
    exact (dotProduct_mulVec_pos_real hMlam (sub_ne_zero.mpr hne)).ne' h0
  have hsplit_norm : τStar ⬝ᵥ (M_lam *ᵥ τStar) =
      c ^ 2 / ((d : ℝ) * lam + 2 * μ) + τ0 ⬝ᵥ (M_lam *ᵥ τ0) := by
    have hdecomp : τStar = c • J + τ0 := by simp only [τ0, add_sub_cancel]
    have hcomm : τ0 ⬝ᵥ (M_lam *ᵥ J) = J ⬝ᵥ (M_lam *ᵥ τ0) :=
      hMlam.isHermitian.isSymm.dotProduct_mulVec_comm
    rw [hdecomp, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add,
      smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm, hM_orth _ hτ0_mem, hJJ]
    ring
  rw [remDualSup_eq_reducedMat_augC hMlam B hC M_L2 hCJ hJ_norm v, ← hnorm, ← hnorm_ext,
    hsplit_norm, hτ0_eq, hc_val]
  congr 1
  field_simp [hdl_pos.ne']

/-- Deviatoric coercivity on `kerC0 C M_L2 J`: when `C *ᵥ τ = 0` and `M_dev *ᵥ τ = 0` imply
`τ ∈ span {J}`, there exists `C_dev ≥ 1` bounding `M_L2` by `C_dev * M_dev` on `kerC0`. -/
theorem deviatoric_coercivity [Fintype Nσ] {M_L2 M_dev : Matrix Nσ Nσ ℝ}
    (hL2 : M_L2.PosDef) (hdev : M_dev.PosSemidef) (C : Matrix Nγ Nσ ℝ) {J : Nσ → ℝ}
    (hJ_norm : J ⬝ᵥ (M_L2 *ᵥ J) = 1)
    (hker_dev : ∀ τ : Nσ → ℝ, C *ᵥ τ = 0 → M_dev *ᵥ τ = 0 → ∃ α : ℝ, τ = α • J) :
    ∃ C_dev : ℝ, 1 ≤ C_dev ∧
      ∀ τ ∈ kerC0 C M_L2 J, τ ⬝ᵥ (M_L2 *ᵥ τ) ≤ C_dev * (τ ⬝ᵥ (M_dev *ᵥ τ)) := by
  by_cases hbot : ∀ τ ∈ kerC0 C M_L2 J, τ = 0
  · exact ⟨1, le_rfl, fun τ hτ ↦ by rw [hbot τ hτ, zero_dotProduct, zero_dotProduct, mul_zero]⟩
  · push Not at hbot
    obtain ⟨τ₀, hτ₀_mem, hτ₀_ne⟩ := hbot
    let K : Set (Nσ → ℝ) := (kerC0 C M_L2 J : Set (Nσ → ℝ))
    let S : Set (Nσ → ℝ) := Metric.sphere (0 : Nσ → ℝ) 1 ∩ K
    have hK_closed : IsClosed K :=
      (isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.dotProduct continuous_const) continuous_const)
    have hS_compact : IsCompact S := (isCompact_sphere (0 : Nσ → ℝ) 1).inter_right hK_closed
    have hS_ne : S.Nonempty := ⟨‖τ₀‖⁻¹ • τ₀,
      by simp [norm_smul, norm_ne_zero_iff.mpr hτ₀_ne],
      (kerC0 C M_L2 J).smul_mem _ hτ₀_mem⟩
    have hcont : ∀ M : Matrix Nσ Nσ ℝ, Continuous fun τ : Nσ → ℝ ↦ τ ⬝ᵥ (M *ᵥ τ) :=
      fun M ↦ continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨τ_min, hτ_min_mem, hmin⟩ := hS_compact.exists_isMinOn hS_ne (hcont M_dev).continuousOn
    obtain ⟨τ_max, hτ_max_mem, hmax⟩ := hS_compact.exists_isMaxOn hS_ne (hcont M_L2).continuousOn
    have hm_pos : 0 < τ_min ⬝ᵥ (M_dev *ᵥ τ_min) := by
      have hτ_ne : τ_min ≠ 0 := fun h0 ↦ by simp [S, h0] at hτ_min_mem
      refine lt_of_le_of_ne (dotProduct_mulVec_nonneg_real hdev τ_min) fun heq ↦ hτ_ne ?_
      have hMdev_eq : M_dev *ᵥ τ_min = 0 :=
        hdev.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using heq.symm)
      obtain ⟨α, hαeq⟩ := hker_dev τ_min hτ_min_mem.2.1 hMdev_eq
      have hα0 : α = 0 := by
        have hdot := hτ_min_mem.2.2
        rwa [hαeq, smul_dotProduct, smul_eq_mul, hJ_norm, mul_one] at hdot
      rw [hαeq, hα0, zero_smul]
    set m := τ_min ⬝ᵥ (M_dev *ᵥ τ_min)
    set M := τ_max ⬝ᵥ (M_L2 *ᵥ τ_max)
    have hM_nn : 0 ≤ M := dotProduct_mulVec_nonneg_real hL2.posSemidef τ_max
    refine ⟨max 1 (M / m), le_max_left 1 (M / m), fun τ hτ ↦ ?_⟩
    by_cases h0 : τ = 0
    · rw [h0, zero_dotProduct, zero_dotProduct, mul_zero]
    · have hu_mem : ‖τ‖⁻¹ • τ ∈ S :=
        ⟨by simp [norm_smul, norm_ne_zero_iff.mpr h0], (kerC0 C M_L2 J).smul_mem _ hτ⟩
      have h3 : (‖τ‖⁻¹ • τ) ⬝ᵥ (M_L2 *ᵥ (‖τ‖⁻¹ • τ)) ≤
          max 1 (M / m) * ((‖τ‖⁻¹ • τ) ⬝ᵥ (M_dev *ᵥ (‖τ‖⁻¹ • τ))) := calc
        (‖τ‖⁻¹ • τ) ⬝ᵥ (M_L2 *ᵥ (‖τ‖⁻¹ • τ)) ≤ M := hmax hu_mem
        _ = (M / m) * m := (div_mul_cancel₀ M hm_pos.ne').symm
        _ ≤ max 1 (M / m) * ((‖τ‖⁻¹ • τ) ⬝ᵥ (M_dev *ᵥ (‖τ‖⁻¹ • τ))) :=
            mul_le_mul (le_max_right 1 (M / m)) (hmin hu_mem) hm_pos.le
              (le_trans (div_nonneg hM_nn hm_pos.le) (le_max_right 1 (M / m)))
      simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h3
      have h3' : ‖τ‖⁻¹ * (‖τ‖⁻¹ * (τ ⬝ᵥ (M_L2 *ᵥ τ))) ≤
          ‖τ‖⁻¹ * (‖τ‖⁻¹ * (max 1 (M / m) * (τ ⬝ᵥ (M_dev *ᵥ τ)))) := by linarith
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h3' (inv_pos.mpr (norm_pos_iff.mpr h0)))
        (inv_pos.mpr (norm_pos_iff.mpr h0))

/-- Parameter-uniform remainder equivalence given a deviatoric coercivity constant `C_dev ≥ 1`
on `kerC0 C M_L2 J`. -/
theorem remDualSup_uniform_equiv_of_coercivity [Fintype Nσ] [Fintype Nu]
    {d : ℕ} (hd : d ≠ 0) {M_L2 M_dev M_sph : Matrix Nσ Nσ ℝ}
    (hL2 : M_L2.PosDef) (hdev : M_dev.PosSemidef) (hsph : M_sph.PosSemidef)
    (hsplit : M_L2 = M_dev + M_sph) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) (J : Nσ → ℝ)
    {C_dev : ℝ} (hCdev_ge : 1 ≤ C_dev)
    (hCdev : ∀ τ ∈ kerC0 C M_L2 J, τ ⬝ᵥ (M_L2 *ᵥ τ) ≤ C_dev * (τ ⬝ᵥ (M_dev *ᵥ τ)))
    (v : Nu → ℝ) :
    let M_0 := complianceMat d M_dev M_sph μ 0
    let M_lam := complianceMat d M_dev M_sph μ lam
    remDualSup M_0 B C M_L2 J v ≤ remDualSup M_lam B C M_L2 J v ∧
      remDualSup M_lam B C M_L2 J v ≤ C_dev * remDualSup M_0 B C M_L2 J v := by
  classical
  intro M_0 M_lam
  have hM0 : M_0.PosDef := posDef_complianceMat hd hL2 hdev hsph hsplit hμ le_rfl
  have hMlam : M_lam.PosDef := posDef_complianceMat hd hL2 hdev hsph hsplit hμ hlam
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have h2μ_pos : 0 < 2 * μ := by linarith
  have hdl_pos : 0 < (d : ℝ) * lam + 2 * μ := by positivity
  have hCdev_pos : 0 < C_dev := lt_of_lt_of_le zero_lt_one hCdev_ge
  have hM0_val : ∀ τ : Nσ → ℝ, τ ⬝ᵥ (M_0 *ᵥ τ) = (1 / (2 * μ)) * (τ ⬝ᵥ (M_L2 *ᵥ τ)) := fun τ ↦ by
    rw [show M_0 = (1 / (2 * μ)) • M_L2 from complianceMat_zero_eq d hsplit μ,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hMlam_le : ∀ τ : Nσ → ℝ, τ ⬝ᵥ (M_lam *ᵥ τ) ≤ τ ⬝ᵥ (M_0 *ᵥ τ) := fun τ ↦ by
    have hsph_nn : 0 ≤ τ ⬝ᵥ (M_sph *ᵥ τ) := dotProduct_mulVec_nonneg_real hsph τ
    have hinv_le : 1 / ((d : ℝ) * lam + 2 * μ) ≤ 1 / (2 * μ) :=
      one_div_le_one_div_of_le h2μ_pos (le_add_of_nonneg_left (mul_nonneg hd_pos.le hlam))
    rw [hM0_val, hsplit, add_mulVec, dotProduct_add]
    simp only [M_lam, complianceMat_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    nlinarith
  have hM0_le_lam : ∀ τ ∈ kerC0 C M_L2 J,
      τ ⬝ᵥ (M_0 *ᵥ τ) ≤ C_dev * (τ ⬝ᵥ (M_lam *ᵥ τ)) := fun τ hτ ↦ by
    have hsph_nn : 0 ≤ τ ⬝ᵥ (M_sph *ᵥ τ) := dotProduct_mulVec_nonneg_real hsph τ
    rw [hM0_val]
    simp only [M_lam, complianceMat_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have h1 : (1 / (2 * μ)) * (τ ⬝ᵥ (M_L2 *ᵥ τ)) ≤
        C_dev * ((1 / (2 * μ)) * (τ ⬝ᵥ (M_dev *ᵥ τ))) := by
      calc (1 / (2 * μ)) * (τ ⬝ᵥ (M_L2 *ᵥ τ))
          ≤ (1 / (2 * μ)) * (C_dev * (τ ⬝ᵥ (M_dev *ᵥ τ))) :=
              mul_le_mul_of_nonneg_left (hCdev τ hτ) (div_nonneg zero_le_one h2μ_pos.le)
        _ = C_dev * ((1 / (2 * μ)) * (τ ⬝ᵥ (M_dev *ᵥ τ))) := by ring
    have h2 : 0 ≤ C_dev * ((1 / ((d : ℝ) * lam + 2 * μ)) * (τ ⬝ᵥ (M_sph *ᵥ τ))) := by positivity
    linarith
  let S0 : Set ℝ := { r : ℝ | ∃ τ ∈ kerC0 C M_L2 J, τ ≠ 0 ∧
    r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (M_0 *ᵥ τ)) }
  let Slam : Set ℝ := { r : ℝ | ∃ τ ∈ kerC0 C M_L2 J, τ ≠ 0 ∧
    r = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (M_lam *ᵥ τ)) }
  by_cases hne : ∃ τ ∈ kerC0 C M_L2 J, τ ≠ 0
  · obtain ⟨τ₀, hτ₀_mem, hτ₀_ne⟩ := hne
    have hS0_bdd : BddAbove S0 := ⟨(Bᵀ *ᵥ v) ⬝ᵥ (M_0⁻¹ *ᵥ (Bᵀ *ᵥ v)), by
      rintro r ⟨τ, -, hτ, rfl⟩; rw [div_le_iff₀ (dotProduct_mulVec_pos_real hM0 hτ)]
      exact dual_riesz_bound hM0 (Bᵀ *ᵥ v) τ⟩
    have hSlam_bdd : BddAbove Slam := ⟨(Bᵀ *ᵥ v) ⬝ᵥ (M_lam⁻¹ *ᵥ (Bᵀ *ᵥ v)), by
      rintro r ⟨τ, -, hτ, rfl⟩; rw [div_le_iff₀ (dotProduct_mulVec_pos_real hMlam hτ)]
      exact dual_riesz_bound hMlam (Bᵀ *ᵥ v) τ⟩
    refine ⟨csSup_le ⟨_, τ₀, hτ₀_mem, hτ₀_ne, rfl⟩ ?_, csSup_le ⟨_, τ₀, hτ₀_mem, hτ₀_ne, rfl⟩ ?_⟩
    · rintro r ⟨τ, hτ_mem, hτ_ne, rfl⟩
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (dotProduct_mulVec_pos_real hMlam hτ_ne)
        (hMlam_le τ)).trans (le_csSup hSlam_bdd ⟨τ, hτ_mem, hτ_ne, rfl⟩)
    · rintro r ⟨τ, hτ_mem, hτ_ne, rfl⟩
      have hdiv : 1 / (τ ⬝ᵥ (M_lam *ᵥ τ)) ≤ C_dev / (τ ⬝ᵥ (M_0 *ᵥ τ)) := by
        rw [div_le_div_iff₀ (dotProduct_mulVec_pos_real hMlam hτ_ne)
          (dotProduct_mulVec_pos_real hM0 hτ_ne), one_mul]
        calc τ ⬝ᵥ (M_0 *ᵥ τ) ≤ C_dev * (τ ⬝ᵥ (M_lam *ᵥ τ)) := hM0_le_lam τ hτ_mem
          _ = τ ⬝ᵥ (M_lam *ᵥ τ) * C_dev := mul_comm C_dev _
          _ ≤ C_dev * (τ ⬝ᵥ (M_lam *ᵥ τ)) := le_of_eq (mul_comm _ C_dev)
      have hle : (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (M_lam *ᵥ τ)) ≤
          C_dev * ((τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (M_0 *ᵥ τ))) := by
        calc (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (M_lam *ᵥ τ))
            = (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 * (1 / (τ ⬝ᵥ (M_lam *ᵥ τ))) := div_eq_mul_one_div _ _
          _ ≤ (τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 * (C_dev / (τ ⬝ᵥ (M_0 *ᵥ τ))) :=
              mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
          _ = C_dev * ((τ ⬝ᵥ (Bᵀ *ᵥ v)) ^ 2 / (τ ⬝ᵥ (M_0 *ᵥ τ))) := by ring
      exact hle.trans (mul_le_mul_of_nonneg_left (le_csSup hS0_bdd ⟨τ, hτ_mem, hτ_ne, rfl⟩)
        hCdev_pos.le)
  · push Not at hne
    have hS0_e : S0 = ∅ := Set.eq_empty_of_forall_notMem fun r ⟨τ, hτm, hτn, _⟩ ↦ hτn (hne τ hτm)
    have hSlam_e : Slam = ∅ :=
      Set.eq_empty_of_forall_notMem fun r ⟨τ, hτm, hτn, _⟩ ↦ hτn (hne τ hτm)
    change sSup S0 ≤ sSup Slam ∧ sSup Slam ≤ C_dev * sSup S0
    rw [hS0_e, hSlam_e, Real.sSup_empty, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- Combined uniform spherical-mode splitting: existence of a parameter-independent constant
`C_dev ≥ 1` yielding deviatoric coercivity on `kerC0 C M_L2 J`, exact splitting of `reducedMat`,
and two-sided uniform remainder equivalence for `0 < μ` and `0 ≤ lam`. -/
theorem spherical_splitting_uniform [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {d : ℕ} (hd : d ≠ 0) {M_L2 M_dev M_sph : Matrix Nσ Nσ ℝ}
    (hL2 : M_L2.PosDef) (hdev : M_dev.PosSemidef) (hsph : M_sph.PosSemidef)
    (hsplit : M_L2 = M_dev + M_sph) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    {J : Nσ → ℝ} (hCJ : C *ᵥ J = 0) (hJ_norm : J ⬝ᵥ (M_L2 *ᵥ J) = 1)
    (hdevJ : M_dev *ᵥ J = 0) (hsphJ : M_sph *ᵥ J = M_L2 *ᵥ J)
    (hker_dev : ∀ τ : Nσ → ℝ, C *ᵥ τ = 0 → M_dev *ᵥ τ = 0 → ∃ α : ℝ, τ = α • J) :
    ∃ C_dev : ℝ, 1 ≤ C_dev ∧
      (∀ τ ∈ kerC0 C M_L2 J, τ ⬝ᵥ (M_L2 *ᵥ τ) ≤ C_dev * (τ ⬝ᵥ (M_dev *ᵥ τ))) ∧
      (∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam → ∀ (B : Matrix Nu Nσ ℝ) (v : Nu → ℝ),
        v ⬝ᵥ (reducedMat (complianceMat d M_dev M_sph μ lam) B C *ᵥ v) =
          ((d : ℝ) * lam + 2 * μ) * (dVal B J v) ^ 2 +
            remDualSup (complianceMat d M_dev M_sph μ lam) B C M_L2 J v ∧
        remDualSup (complianceMat d M_dev M_sph μ 0) B C M_L2 J v ≤
          remDualSup (complianceMat d M_dev M_sph μ lam) B C M_L2 J v ∧
        remDualSup (complianceMat d M_dev M_sph μ lam) B C M_L2 J v ≤
          C_dev * remDualSup (complianceMat d M_dev M_sph μ 0) B C M_L2 J v) := by
  obtain ⟨C_dev, hCdev_ge, hCdev⟩ := deviatoric_coercivity hL2 hdev C hJ_norm hker_dev
  exact ⟨C_dev, hCdev_ge, hCdev, fun {μ lam} hμ hlam B v ↦
    ⟨spherical_splitting_eq hd hL2 hdev hsph hsplit hμ hlam B hC hCJ hJ_norm hdevJ hsphJ v,
     remDualSup_uniform_equiv_of_coercivity hd hL2 hdev hsph hsplit hμ hlam B C J
       hCdev_ge hCdev v⟩⟩

end SphericalSplitting

end Papers.arxiv_2609_38871
