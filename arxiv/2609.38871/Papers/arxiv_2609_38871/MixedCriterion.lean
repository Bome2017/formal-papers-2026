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

public import Papers.arxiv_2609_38871.LocalElimination

/-!
# Block Criterion for Mixed Shear Stability

Formalization of the block criterion relating the reduced displacement energy lower bound at
`λ = 0` to the global mixed inf-sup stability condition from Shubin Fu and Xiang Zhong, *A
Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity*
(`arXiv:2609.38871`, `nearly-2g-arxiv.tex`).

## Main declarations

- `mixedGramMat`
- `rotTransferMat`
- `mixedInfSupConst`
- `mixedInfSupConst_pos`
- `mixedGramMat_eq_fromBlocks`
- `mixedGramMat_factorization`
- `dotProduct_mixedGramMat_mulVec_sumElim`
- `rotTransferMat_Sγγ_le`
- `rotTransferMat_MΓ_le`
- `mixedGramMat_energy_equiv`
- `mixed_inf_sup_of_reduced_lower`

## Source correspondence

- `nearly-2g-arxiv.tex` (`arXiv:2609.38871`):
  - Section 4.1: `mixedGramMat`, `rotTransferMat`, `mixedInfSupConst`,
    `mixedInfSupConst_pos`, `mixedGramMat_eq_fromBlocks`, `mixedGramMat_factorization`,
    `dotProduct_mixedGramMat_mulVec_sumElim`, `rotTransferMat_Sγγ_le`, `rotTransferMat_MΓ_le`,
    `mixedGramMat_energy_equiv`, `mixed_inf_sup_of_reduced_lower`.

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

private lemma quadratic_form_sub_ineq {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {r : ℝ} (hr : 0 < r) (a b : n → ℝ) :
    (a - b) ⬝ᵥ (S *ᵥ (a - b)) ≤
      (1 + r) * (a ⬝ᵥ (S *ᵥ a)) + (1 + r⁻¹) * (b ⬝ᵥ (S *ᵥ b)) := by
  have h0 : 0 ≤ (r • a + b) ⬝ᵥ (S *ᵥ (r • a + b)) := dotProduct_mulVec_nonneg_real hS _
  have hcomm : b ⬝ᵥ (S *ᵥ a) = a ⬝ᵥ (S *ᵥ b) := hS.isHermitian.isSymm.dotProduct_mulVec_comm
  have hexp : (r • a + b) ⬝ᵥ (S *ᵥ (r • a + b)) =
      r * ((1 + r) * (a ⬝ᵥ (S *ᵥ a)) + (1 + r⁻¹) * (b ⬝ᵥ (S *ᵥ b)) -
        (a - b) ⬝ᵥ (S *ᵥ (a - b))) := by
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, mulVec_add, mulVec_sub, mulVec_smul,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hcomm]
    field_simp [hr.ne']
    ring
  rw [hexp] at h0
  nlinarith [mul_nonneg_iff.mp h0]

/-! ### Block Criterion for Mixed Shear Stability -/

section MixedStabilityCriterion

variable {Nσ Nu Nγ : Type*}

/-- Displacement-rotation Gram matrix at `λ = 0`, assembled from `B`, `C`, and `M_0⁻¹`. -/
noncomputable def mixedGramMat [Fintype Nσ] [DecidableEq Nσ]
    (M_0 : Matrix Nσ Nσ ℝ) (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) :
    Matrix (Nu ⊕ Nγ) (Nu ⊕ Nγ) ℝ :=
  Matrix.fromRows B C * M_0⁻¹ * (Matrix.fromRows B C)ᵀ

/-- Rotation transfer operator `(Matrix.schurComplement1 M_0 C)⁻¹ * (C * M_0⁻¹ * Bᵀ)`. -/
noncomputable def rotTransferMat [Fintype Nσ] [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ]
    (M_0 : Matrix Nσ Nσ ℝ) (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) : Matrix Nγ Nu ℝ :=
  (Matrix.schurComplement1 M_0 C)⁻¹ * (C * M_0⁻¹ * Bᵀ)

/-- Explicit mixed inf-sup constant `√(min (c0 / 4) (c0 * cγ / (4 * c0 + 8 * Cb ^ 2)))`. -/
noncomputable def mixedInfSupConst (c0 cγ Cb : ℝ) : ℝ :=
  Real.sqrt (min (c0 / 4) (c0 * cγ / (4 * c0 + 8 * Cb ^ 2)))

/-- Definitional unfolding of `mixedGramMat`. -/
theorem mixedGramMat_def [Fintype Nσ] [DecidableEq Nσ]
    (M_0 : Matrix Nσ Nσ ℝ) (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) :
    mixedGramMat M_0 B C = Matrix.fromRows B C * M_0⁻¹ * (Matrix.fromRows B C)ᵀ := rfl

/-- Definitional unfolding of `rotTransferMat`. -/
theorem rotTransferMat_def [Fintype Nσ] [Fintype Nγ] [DecidableEq Nσ] [DecidableEq Nγ]
    (M_0 : Matrix Nσ Nσ ℝ) (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) :
    rotTransferMat M_0 B C = (Matrix.schurComplement1 M_0 C)⁻¹ * (C * M_0⁻¹ * Bᵀ) := rfl

/-- Definitional unfolding of `mixedInfSupConst`. -/
theorem mixedInfSupConst_def (c0 cγ Cb : ℝ) :
    mixedInfSupConst c0 cγ Cb =
      Real.sqrt (min (c0 / 4) (c0 * cγ / (4 * c0 + 8 * Cb ^ 2))) := rfl

/-- Positivity of `mixedInfSupConst c0 cγ Cb` whenever `0 < c0` and `0 < cγ`. -/
theorem mixedInfSupConst_pos {c0 cγ : ℝ} (hc0 : 0 < c0) (hcγ : 0 < cγ) (Cb : ℝ) :
    0 < mixedInfSupConst c0 cγ Cb := by
  rw [mixedInfSupConst_def]
  exact Real.sqrt_pos.mpr (lt_min (by linarith) (div_pos (mul_pos hc0 hcγ) (by positivity)))

/-- Block-matrix expansion of `mixedGramMat M_0 B C` via `Matrix.schurComplement1`. -/
theorem mixedGramMat_eq_fromBlocks [Fintype Nσ] [DecidableEq Nσ]
    (M_0 : Matrix Nσ Nσ ℝ) (B : Matrix Nu Nσ ℝ) (C : Matrix Nγ Nσ ℝ) :
    mixedGramMat M_0 B C =
      Matrix.fromBlocks (Matrix.schurComplement1 M_0 B) (B * M_0⁻¹ * Cᵀ)
        (C * M_0⁻¹ * Bᵀ) (Matrix.schurComplement1 M_0 C) := by
  rw [mixedGramMat_def, Matrix.transpose_fromRows, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols, Matrix.schurComplement1_def, Matrix.schurComplement1_def]

private lemma inv_smul_posDef [Fintype Nσ] [DecidableEq Nσ] {M_L2 : Matrix Nσ Nσ ℝ}
    (hL2 : M_L2.PosDef) {μ : ℝ} (hμ : 0 < μ) :
    ((1 / (2 * μ)) • M_L2)⁻¹ = (2 * μ) • M_L2⁻¹ := by
  have h2μ : 2 * μ ≠ 0 := by linarith
  apply Matrix.inv_eq_left_inv
  simp only [Matrix.smul_mul, Matrix.mul_smul, inv_mul_self_of_posDef hL2, smul_smul]
  rw [one_div_mul_cancel h2μ, one_smul]

/-- Block factorization of `mixedGramMat M_0 B C` into `reducedMat M_0 B C`,
`Matrix.schurComplement1 M_0 C`, and the unitriangular factor built from
`rotTransferMat M_0 B C`. -/
theorem mixedGramMat_factorization [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nu] [DecidableEq Nγ] {M_0 : Matrix Nσ Nσ ℝ} (hM0 : M_0.PosDef)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec) :
    mixedGramMat M_0 B C =
      Matrix.fromBlocks 1 (rotTransferMat M_0 B C)ᵀ 0 1 *
        Matrix.fromBlocks (reducedMat M_0 B C) 0 0 (Matrix.schurComplement1 M_0 C) *
        Matrix.fromBlocks 1 0 (rotTransferMat M_0 B C) 1 := by
  have hSγγ :=
    hM0.posDef_schurComplement1 (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr hC)
  have hS_mul := mul_inv_self_of_posDef hSγγ
  have hS_inv := inv_mul_self_of_posDef hSγγ
  have hT_trans : (rotTransferMat M_0 B C)ᵀ =
      (B * M_0⁻¹ * Cᵀ) * (Matrix.schurComplement1 M_0 C)⁻¹ := by
    rw [rotTransferMat_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (inv_isSymm_of_posDef hM0).eq, (inv_isSymm_of_posDef hSγγ).eq]
    simp only [Matrix.mul_assoc]
  rw [mixedGramMat_eq_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · rw [hT_trans, rotTransferMat_def]
    calc Matrix.schurComplement1 M_0 B
        = reducedMat M_0 B C + (B * M_0⁻¹ * Cᵀ) * (Matrix.schurComplement1 M_0 C)⁻¹ *
            (C * M_0⁻¹ * Bᵀ) := by rw [reducedMat_def]; abel
      _ = reducedMat M_0 B C + ((B * M_0⁻¹ * Cᵀ) * (Matrix.schurComplement1 M_0 C)⁻¹) *
            ((Matrix.schurComplement1 M_0 C * (Matrix.schurComplement1 M_0 C)⁻¹) *
              (C * M_0⁻¹ * Bᵀ)) := by
          rw [hS_mul, Matrix.one_mul]
      _ = reducedMat M_0 B C + (B * M_0⁻¹ * Cᵀ) * (Matrix.schurComplement1 M_0 C)⁻¹ *
            Matrix.schurComplement1 M_0 C *
              ((Matrix.schurComplement1 M_0 C)⁻¹ * (C * M_0⁻¹ * Bᵀ)) := by
          simp only [Matrix.mul_assoc]
  · rw [hT_trans]; simp only [Matrix.mul_assoc]; rw [hS_inv, Matrix.mul_one]
  · rw [rotTransferMat_def, ← Matrix.mul_assoc, hS_mul, Matrix.one_mul]

/-- Quadratic-form identity for `mixedGramMat M_0 B C` evaluated on `Sum.elim v η`. -/
theorem dotProduct_mixedGramMat_mulVec_sumElim [Fintype Nσ] [Fintype Nu] [Fintype Nγ]
    [DecidableEq Nσ] [DecidableEq Nγ] {M_0 : Matrix Nσ Nσ ℝ} (hM0 : M_0.PosDef)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    (v : Nu → ℝ) (η : Nγ → ℝ) :
    Sum.elim v η ⬝ᵥ (mixedGramMat M_0 B C *ᵥ Sum.elim v η) =
      v ⬝ᵥ (reducedMat M_0 B C *ᵥ v) +
        (rotTransferMat M_0 B C *ᵥ v + η) ⬝ᵥ
          (Matrix.schurComplement1 M_0 C *ᵥ (rotTransferMat M_0 B C *ᵥ v + η)) := by
  classical
  have hfac := mixedGramMat_factorization hM0 B hC
  have h1 : Matrix.fromBlocks (1 : Matrix Nu Nu ℝ) 0 (rotTransferMat M_0 B C) 1 *ᵥ Sum.elim v η =
      Sum.elim v (rotTransferMat M_0 B C *ᵥ v + η) := by
    rw [Matrix.fromBlocks_mulVec]; simp
  have ht : Matrix.fromBlocks (1 : Matrix Nu Nu ℝ) (rotTransferMat M_0 B C)ᵀ 0
        (1 : Matrix Nγ Nγ ℝ) =
      (Matrix.fromBlocks (1 : Matrix Nu Nu ℝ) 0 (rotTransferMat M_0 B C) 1)ᵀ := by
    simp [Matrix.fromBlocks_transpose]
  rw [hfac, ← mulVec_mulVec, ← mulVec_mulVec, h1, ht,
    dotProduct_transpose_mulVec, h1, Matrix.fromBlocks_mulVec]
  simp [sumElim_dotProduct_sumElim]

/-- Bound on `rotTransferMat` in the `Matrix.schurComplement1`-norm via Schur ordering and
coupling continuity. -/
theorem rotTransferMat_Sγγ_le [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {M_L2 : Matrix Nσ Nσ ℝ} (hL2 : M_L2.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    {J_h : Matrix Nu Nu ℝ} (hJh : J_h.PosDef) {C_b : ℝ} (hCb_nn : 0 ≤ C_b)
    (hCb : ∀ (τ : Nσ → ℝ) (v : Nu → ℝ),
      |v ⬝ᵥ (B *ᵥ τ)| ≤ C_b * Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v)))
    (v : Nu → ℝ) :
    let M_0 := (1 / (2 * μ)) • M_L2
    (rotTransferMat M_0 B C *ᵥ v) ⬝ᵥ
        (Matrix.schurComplement1 M_0 C *ᵥ (rotTransferMat M_0 B C *ᵥ v)) ≤
      v ⬝ᵥ (Matrix.schurComplement1 M_0 B *ᵥ v) ∧
      v ⬝ᵥ (Matrix.schurComplement1 M_0 B *ᵥ v) ≤ 2 * C_b ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v)) := by
  intro M_0
  have h2μ_pos : 0 < 2 * μ := by linarith
  have hM0 : M_0.PosDef := hL2.smul (div_pos one_pos h2μ_pos)
  have hA0 := posSemidef_reducedMat hM0 B hC
  have h1 : (rotTransferMat M_0 B C *ᵥ v) ⬝ᵥ
      (Matrix.schurComplement1 M_0 C *ᵥ (rotTransferMat M_0 B C *ᵥ v)) ≤
      v ⬝ᵥ (Matrix.schurComplement1 M_0 B *ᵥ v) := by
    have hq := dotProduct_mixedGramMat_mulVec_sumElim hM0 B hC v 0
    have hlhs : Sum.elim v (0 : Nγ → ℝ) ⬝ᵥ
        (mixedGramMat M_0 B C *ᵥ Sum.elim v (0 : Nγ → ℝ)) =
        v ⬝ᵥ (Matrix.schurComplement1 M_0 B *ᵥ v) := by
      rw [mixedGramMat_eq_fromBlocks, Matrix.fromBlocks_mulVec]
      simp [sumElim_dotProduct_sumElim]
    rw [hlhs, add_zero] at hq
    linarith [dotProduct_mulVec_nonneg_real hA0 v]
  have hSuu_eq : v ⬝ᵥ (Matrix.schurComplement1 M_0 B *ᵥ v) =
      (2 * μ) * ((Bᵀ *ᵥ v) ⬝ᵥ (M_L2⁻¹ *ᵥ (Bᵀ *ᵥ v))) := by
    rw [Matrix.schurComplement1_def, inv_smul_posDef hL2 hμ, Matrix.mul_smul, Matrix.smul_mul,
      smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_comm v, ← dotProduct_transpose_mulVec,
      dotProduct_comm (M_L2⁻¹ *ᵥ (Bᵀ *ᵥ v))]
  set τ := M_L2⁻¹ *ᵥ (Bᵀ *ᵥ v)
  have hMτ : M_L2 *ᵥ τ = Bᵀ *ᵥ v := by
    change M_L2 *ᵥ (M_L2⁻¹ *ᵥ (Bᵀ *ᵥ v)) = Bᵀ *ᵥ v
    rw [mulVec_mulVec, mul_inv_self_of_posDef hL2, one_mulVec]
  have hτ_norm : τ ⬝ᵥ (M_L2 *ᵥ τ) = (Bᵀ *ᵥ v) ⬝ᵥ (M_L2⁻¹ *ᵥ (Bᵀ *ᵥ v)) := by
    rw [hMτ, dotProduct_comm]
  have hτ_eq_B : τ ⬝ᵥ (M_L2 *ᵥ τ) = v ⬝ᵥ (B *ᵥ τ) := by
    rw [hMτ, dotProduct_transpose_mulVec, dotProduct_comm]
  set s := Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = τ ⬝ᵥ (M_L2 *ᵥ τ) :=
    Real.sq_sqrt (dotProduct_mulVec_nonneg_real hL2.posSemidef τ)
  have hs_le : s ≤ C_b * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v)) := by
    by_cases hs0 : s = 0
    · rw [hs0]; exact mul_nonneg hCb_nn (Real.sqrt_nonneg _)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      have hsq_le : s * s ≤ (C_b * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v))) * s := calc
        s * s = s ^ 2 := (sq s).symm
        _ = v ⬝ᵥ (B *ᵥ τ) := hs_sq.trans hτ_eq_B
        _ ≤ |v ⬝ᵥ (B *ᵥ τ)| := le_abs_self _
        _ ≤ C_b * s * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v)) := hCb τ v
        _ = (C_b * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v))) * s := by ring
      exact le_of_mul_le_mul_right hsq_le hs_pos
  have hL2_le : (Bᵀ *ᵥ v) ⬝ᵥ (M_L2⁻¹ *ᵥ (Bᵀ *ᵥ v)) ≤ C_b ^ 2 * (v ⬝ᵥ (J_h *ᵥ v)) := by
    rw [← hτ_norm, ← hs_sq]
    calc s ^ 2 ≤ (C_b * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v))) ^ 2 := pow_le_pow_left₀ hs_nn hs_le 2
      _ = C_b ^ 2 * (v ⬝ᵥ (J_h *ᵥ v)) := by
          rw [mul_pow, Real.sq_sqrt (dotProduct_mulVec_nonneg_real hJh.posSemidef v)]
  refine ⟨h1, ?_⟩
  rw [hSuu_eq]
  calc (2 * μ) * ((Bᵀ *ᵥ v) ⬝ᵥ (M_L2⁻¹ *ᵥ (Bᵀ *ᵥ v)))
      ≤ (2 * μ) * (C_b ^ 2 * (v ⬝ᵥ (J_h *ᵥ v))) := mul_le_mul_of_nonneg_left hL2_le h2μ_pos.le
    _ = 2 * C_b ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v)) := by ring

/-- Uniform bound on `rotTransferMat` in the rotation mass norm `M_Γ`. -/
theorem rotTransferMat_MΓ_le [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {M_L2 : Matrix Nσ Nσ ℝ} (hL2 : M_L2.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    (M_Γ : Matrix Nγ Nγ ℝ) {J_h : Matrix Nu Nu ℝ} (hJh : J_h.PosDef)
    {c_γ C_b : ℝ} (hcγ_pos : 0 < c_γ) (hCb_nn : 0 ≤ C_b)
    (hcγ : ∀ η : Nγ → ℝ,
      c_γ * μ * (η ⬝ᵥ (M_Γ *ᵥ η)) ≤
        η ⬝ᵥ (Matrix.schurComplement1 ((1 / (2 * μ)) • M_L2) C *ᵥ η))
    (hCb : ∀ (τ : Nσ → ℝ) (v : Nu → ℝ),
      |v ⬝ᵥ (B *ᵥ τ)| ≤ C_b * Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v)))
    (v : Nu → ℝ) :
    let M_0 := (1 / (2 * μ)) • M_L2
    (rotTransferMat M_0 B C *ᵥ v) ⬝ᵥ (M_Γ *ᵥ (rotTransferMat M_0 B C *ᵥ v)) ≤
      (2 * C_b ^ 2 / c_γ) * (v ⬝ᵥ (J_h *ᵥ v)) := by
  intro M_0
  obtain ⟨hS, hJ⟩ := rotTransferMat_Sγγ_le hL2 hμ B hC hJh hCb_nn hCb v
  have hcomb : ((rotTransferMat M_0 B C *ᵥ v) ⬝ᵥ
      (M_Γ *ᵥ (rotTransferMat M_0 B C *ᵥ v)) * c_γ) * μ ≤
      (2 * C_b ^ 2 * (v ⬝ᵥ (J_h *ᵥ v))) * μ := by
    have := (hcγ _).trans (hS.trans hJ)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hcγ_pos]
  exact le_of_mul_le_mul_right hcomb hμ

private lemma mixedGramMat_lower_core [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {M_L2 : Matrix Nσ Nσ ℝ} (hL2 : M_L2.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    {M_Γ : Matrix Nγ Nγ ℝ} (hMΓ : M_Γ.PosDef) {J_h : Matrix Nu Nu ℝ} (hJh : J_h.PosDef)
    {c_γ C_b c_0 : ℝ} (hcγ_pos : 0 < c_γ) (hCb_nn : 0 ≤ C_b) (hc0_pos : 0 < c_0)
    (hcγ : ∀ η : Nγ → ℝ,
      c_γ * μ * (η ⬝ᵥ (M_Γ *ᵥ η)) ≤
        η ⬝ᵥ (Matrix.schurComplement1 ((1 / (2 * μ)) • M_L2) C *ᵥ η))
    (hCb : ∀ (τ : Nσ → ℝ) (v : Nu → ℝ),
      |v ⬝ᵥ (B *ᵥ τ)| ≤ C_b * Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v)))
    (hc0 : ∀ v : Nu → ℝ,
      c_0 * μ * (v ⬝ᵥ (J_h *ᵥ v)) ≤ v ⬝ᵥ (reducedMat ((1 / (2 * μ)) • M_L2) B C *ᵥ v))
    (v : Nu → ℝ) (η : Nγ → ℝ) :
    let M_0 := (1 / (2 * μ)) • M_L2
    2 * (mixedInfSupConst c_0 c_γ C_b) ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v) + η ⬝ᵥ (M_Γ *ᵥ η)) ≤
      Sum.elim v η ⬝ᵥ (mixedGramMat M_0 B C *ᵥ Sum.elim v η) := by
  intro M_0
  have h2μ_pos : 0 < 2 * μ := by linarith
  have hM0 : M_0.PosDef := hL2.smul (div_pos one_pos h2μ_pos)
  have hSγγ :=
    hM0.posDef_schurComplement1 (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr hC)
  obtain ⟨hS_bd, hJ_bd⟩ := rotTransferMat_Sγγ_le hL2 hμ B hC hJh hCb_nn hCb v
  have hTx_le : (rotTransferMat M_0 B C *ᵥ v) ⬝ᵥ
      (Matrix.schurComplement1 M_0 C *ᵥ (rotTransferMat M_0 B C *ᵥ v)) ≤
      2 * C_b ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v)) := hS_bd.trans hJ_bd
  set r : ℝ := 4 * C_b ^ 2 / c_0 + 1
  have hr_pos : 0 < r := by positivity
  have hr1_pos : 0 < 1 + r := by linarith
  have hquad := quadratic_form_sub_ineq hSγγ.posSemidef hr_pos
    (rotTransferMat M_0 B C *ᵥ v + η) (rotTransferMat M_0 B C *ᵥ v)
  simp only [add_sub_cancel_left] at hquad
  have h1 : (1 + r)⁻¹ * (η ⬝ᵥ (Matrix.schurComplement1 M_0 C *ᵥ η)) ≤
      (rotTransferMat M_0 B C *ᵥ v + η) ⬝ᵥ
        (Matrix.schurComplement1 M_0 C *ᵥ (rotTransferMat M_0 B C *ᵥ v + η)) +
      r⁻¹ * ((rotTransferMat M_0 B C *ᵥ v) ⬝ᵥ
        (Matrix.schurComplement1 M_0 C *ᵥ (rotTransferMat M_0 B C *ᵥ v))) := by
    have hq' := mul_le_mul_of_nonneg_left hquad (inv_pos.mpr hr1_pos).le
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hr1_pos.ne', one_mul] at hq'
    have hcoeff : (1 + r)⁻¹ * (1 + r⁻¹) = r⁻¹ := by
      field_simp [hr_pos.ne', hr1_pos.ne']; ring
    rwa [← mul_assoc, hcoeff] at hq'
  have h2 : (1 + r)⁻¹ * (c_γ * μ * (η ⬝ᵥ (M_Γ *ᵥ η))) -
      r⁻¹ * (2 * C_b ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v))) ≤
      (rotTransferMat M_0 B C *ᵥ v + η) ⬝ᵥ
        (Matrix.schurComplement1 M_0 C *ᵥ (rotTransferMat M_0 B C *ᵥ v + η)) := by
    have ha := mul_le_mul_of_nonneg_left (hcγ η) (inv_pos.mpr hr1_pos).le
    have hb := mul_le_mul_of_nonneg_left hTx_le (inv_pos.mpr hr_pos).le
    linarith
  have hc_v : c_0 / 2 ≤ c_0 - r⁻¹ * (2 * C_b ^ 2) := by
    have h4 : 4 * C_b ^ 2 / c_0 < r := by simp [r]
    have hmul : 2 * C_b ^ 2 ≤ (c_0 / 2) * r := by
      have h' : 4 * C_b ^ 2 ≤ c_0 * r := by rw [div_lt_iff₀ hc0_pos] at h4; linarith
      linarith
    have hdiv : r⁻¹ * (2 * C_b ^ 2) ≤ c_0 / 2 := by rw [inv_mul_le_iff₀ hr_pos]; linarith
    linarith
  have hc_η : c_0 * c_γ / (2 * c_0 + 4 * C_b ^ 2) = (1 + r)⁻¹ * c_γ := by
    simp only [r]; field_simp [hc0_pos.ne']; ring
  have hc_sq : (mixedInfSupConst c_0 c_γ C_b) ^ 2 =
      min (c_0 / 4) (c_0 * c_γ / (4 * c_0 + 8 * C_b ^ 2)) := by
    rw [mixedInfSupConst_def, Real.sq_sqrt]
    exact le_min (by positivity) (div_nonneg (mul_nonneg hc0_pos.le hcγ_pos.le) (by positivity))
  have hmin1 : 2 * (mixedInfSupConst c_0 c_γ C_b) ^ 2 ≤ c_0 - r⁻¹ * (2 * C_b ^ 2) := by
    rw [hc_sq]; linarith [min_le_left (c_0 / 4) (c_0 * c_γ / (4 * c_0 + 8 * C_b ^ 2))]
  have hmin2 : 2 * (mixedInfSupConst c_0 c_γ C_b) ^ 2 ≤ (1 + r)⁻¹ * c_γ := by
    rw [hc_sq, ← hc_η]
    have hhalf : 2 * (c_0 * c_γ / (4 * c_0 + 8 * C_b ^ 2)) =
        c_0 * c_γ / (2 * c_0 + 4 * C_b ^ 2) := by
      field_simp; ring
    linarith [min_le_right (c_0 / 4) (c_0 * c_γ / (4 * c_0 + 8 * C_b ^ 2)), hhalf]
  have hJv_nn : 0 ≤ v ⬝ᵥ (J_h *ᵥ v) := dotProduct_mulVec_nonneg_real hJh.posSemidef v
  have hMη_nn : 0 ≤ η ⬝ᵥ (M_Γ *ᵥ η) := dotProduct_mulVec_nonneg_real hMΓ.posSemidef η
  rw [dotProduct_mixedGramMat_mulVec_sumElim hM0 B hC v η]
  have hA0_v := hc0 v
  have hterm1 : 2 * (mixedInfSupConst c_0 c_γ C_b) ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v)) ≤
      (c_0 - r⁻¹ * (2 * C_b ^ 2)) * μ * (v ⬝ᵥ (J_h *ᵥ v)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin1 hμ.le) hJv_nn
  have hterm2 : 2 * (mixedInfSupConst c_0 c_γ C_b) ^ 2 * μ * (η ⬝ᵥ (M_Γ *ᵥ η)) ≤
      (1 + r)⁻¹ * c_γ * μ * (η ⬝ᵥ (M_Γ *ᵥ η)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin2 hμ.le) hMη_nn
  simp only [mul_assoc] at h2 hterm2 ⊢
  linarith

/-- Two-sided energy equivalence for `mixedGramMat ((1 / (2 * μ)) • M_L2) B C` with respect to
the weighted `J_h` and `M_Γ` norms, using both `c_γ` and `C_γ`. -/
theorem mixedGramMat_energy_equiv [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {M_L2 : Matrix Nσ Nσ ℝ} (hL2 : M_L2.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    {M_Γ : Matrix Nγ Nγ ℝ} (hMΓ : M_Γ.PosDef) {J_h : Matrix Nu Nu ℝ} (hJh : J_h.PosDef)
    {c_γ C_γ C_b c_0 : ℝ} (hcγ_pos : 0 < c_γ) (hCb_nn : 0 ≤ C_b) (hc0_pos : 0 < c_0)
    (hcγ : ∀ η : Nγ → ℝ,
      c_γ * μ * (η ⬝ᵥ (M_Γ *ᵥ η)) ≤
        η ⬝ᵥ (Matrix.schurComplement1 ((1 / (2 * μ)) • M_L2) C *ᵥ η))
    (hCγ : ∀ η : Nγ → ℝ,
      η ⬝ᵥ (Matrix.schurComplement1 ((1 / (2 * μ)) • M_L2) C *ᵥ η) ≤
        C_γ * μ * (η ⬝ᵥ (M_Γ *ᵥ η)))
    (hCb : ∀ (τ : Nσ → ℝ) (v : Nu → ℝ),
      |v ⬝ᵥ (B *ᵥ τ)| ≤ C_b * Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v)))
    (hc0 : ∀ v : Nu → ℝ,
      c_0 * μ * (v ⬝ᵥ (J_h *ᵥ v)) ≤ v ⬝ᵥ (reducedMat ((1 / (2 * μ)) • M_L2) B C *ᵥ v))
    (v : Nu → ℝ) (η : Nγ → ℝ) :
    let M_0 := (1 / (2 * μ)) • M_L2
    2 * (mixedInfSupConst c_0 c_γ C_b) ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v) + η ⬝ᵥ (M_Γ *ᵥ η)) ≤
      Sum.elim v η ⬝ᵥ (mixedGramMat M_0 B C *ᵥ Sum.elim v η) ∧
    Sum.elim v η ⬝ᵥ (mixedGramMat M_0 B C *ᵥ Sum.elim v η) ≤
      max (6 * C_b ^ 2) (2 * C_γ) * μ * (v ⬝ᵥ (J_h *ᵥ v) + η ⬝ᵥ (M_Γ *ᵥ η)) := by
  intro M_0
  refine ⟨mixedGramMat_lower_core hL2 hμ B hC hMΓ hJh hcγ_pos hCb_nn hc0_pos hcγ hCb hc0 v η, ?_⟩
  have hM0 : M_0.PosDef := hL2.smul (div_pos one_pos (by linarith))
  have hSγγ :=
    hM0.posDef_schurComplement1 (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr hC)
  obtain ⟨hS_bd, hJ_bd⟩ := rotTransferMat_Sγγ_le hL2 hμ B hC hJh hCb_nn hCb v
  have hA0_le : v ⬝ᵥ (reducedMat M_0 B C *ᵥ v) ≤ v ⬝ᵥ (Matrix.schurComplement1 M_0 B *ᵥ v) := by
    have hq := dotProduct_mixedGramMat_mulVec_sumElim hM0 B hC v 0
    have hlhs : Sum.elim v (0 : Nγ → ℝ) ⬝ᵥ
        (mixedGramMat M_0 B C *ᵥ Sum.elim v (0 : Nγ → ℝ)) =
        v ⬝ᵥ (Matrix.schurComplement1 M_0 B *ᵥ v) := by
      rw [mixedGramMat_eq_fromBlocks, Matrix.fromBlocks_mulVec]
      simp [sumElim_dotProduct_sumElim]
    rw [hlhs, add_zero] at hq
    linarith [dotProduct_mulVec_nonneg_real hSγγ.posSemidef (rotTransferMat M_0 B C *ᵥ v)]
  have hquad := quadratic_form_sub_ineq hSγγ.posSemidef one_pos (rotTransferMat M_0 B C *ᵥ v) (-η)
  rw [sub_neg_eq_add] at hquad
  have hneg : (-η) ⬝ᵥ (Matrix.schurComplement1 M_0 C *ᵥ (-η)) =
      η ⬝ᵥ (Matrix.schurComplement1 M_0 C *ᵥ η) := by
    rw [mulVec_neg, neg_dotProduct_neg]
  rw [hneg] at hquad
  have hJv_nn : 0 ≤ v ⬝ᵥ (J_h *ᵥ v) := dotProduct_mulVec_nonneg_real hJh.posSemidef v
  have hMη_nn : 0 ≤ η ⬝ᵥ (M_Γ *ᵥ η) := dotProduct_mulVec_nonneg_real hMΓ.posSemidef η
  have h1 : v ⬝ᵥ (reducedMat M_0 B C *ᵥ v) ≤ 2 * C_b ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v)) :=
    hA0_le.trans hJ_bd
  have h2 : (rotTransferMat M_0 B C *ᵥ v + η) ⬝ᵥ
      (Matrix.schurComplement1 M_0 C *ᵥ (rotTransferMat M_0 B C *ᵥ v + η)) ≤
      4 * C_b ^ 2 * μ * (v ⬝ᵥ (J_h *ᵥ v)) + 2 * C_γ * μ * (η ⬝ᵥ (M_Γ *ᵥ η)) := by
    have hTx_le := hS_bd.trans hJ_bd
    have hCγ_le := hCγ η
    linarith
  have hup1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left (6 * C_b ^ 2) (2 * C_γ)) hμ.le) hJv_nn
  have hup2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right (6 * C_b ^ 2) (2 * C_γ)) hμ.le) hMη_nn
  rw [dotProduct_mixedGramMat_mulVec_sumElim hM0 B hC v η]
  linarith

/-- Block criterion for mixed shear stability: given uniform coercivity of
`reducedMat ((1 / (2 * μ)) • M_L2) B C` in `J_h`, rotation Schur lower control in `M_Γ`, and
`M_L2`-`J_h` continuity of `B`, the mixed inf-sup inequality holds with explicit positive constant
`mixedInfSupConst c_0 c_γ C_b` depending only on `c_0`, `c_γ`, and `C_b`. -/
theorem mixed_inf_sup_of_reduced_lower [Fintype Nσ] [Fintype Nu] [Fintype Nγ] [DecidableEq Nσ]
    [DecidableEq Nγ] {M_L2 : Matrix Nσ Nσ ℝ} (hL2 : M_L2.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (B : Matrix Nu Nσ ℝ) {C : Matrix Nγ Nσ ℝ} (hC : Function.Injective Cᵀ.mulVec)
    {M_Γ : Matrix Nγ Nγ ℝ} (hMΓ : M_Γ.PosDef) {J_h : Matrix Nu Nu ℝ} (hJh : J_h.PosDef)
    {c_γ C_b c_0 : ℝ} (hcγ_pos : 0 < c_γ) (hCb_nn : 0 ≤ C_b) (hc0_pos : 0 < c_0)
    (hcγ : ∀ η : Nγ → ℝ,
      c_γ * μ * (η ⬝ᵥ (M_Γ *ᵥ η)) ≤
        η ⬝ᵥ (Matrix.schurComplement1 ((1 / (2 * μ)) • M_L2) C *ᵥ η))
    (hCb : ∀ (τ : Nσ → ℝ) (v : Nu → ℝ),
      |v ⬝ᵥ (B *ᵥ τ)| ≤ C_b * Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v)))
    (hc0 : ∀ v : Nu → ℝ,
      c_0 * μ * (v ⬝ᵥ (J_h *ᵥ v)) ≤ v ⬝ᵥ (reducedMat ((1 / (2 * μ)) • M_L2) B C *ᵥ v))
    (v : Nu → ℝ) (η : Nγ → ℝ) :
    mixedInfSupConst c_0 c_γ C_b * Real.sqrt (v ⬝ᵥ (J_h *ᵥ v) + η ⬝ᵥ (M_Γ *ᵥ η)) ≤
      sSup { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧
        r = (v ⬝ᵥ (B *ᵥ τ) + η ⬝ᵥ (C *ᵥ τ)) / Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) } := by
  let M_0 := (1 / (2 * μ)) • M_L2
  have h2μ_pos : 0 < 2 * μ := by linarith
  have hlower := mixedGramMat_lower_core hL2 hμ B hC hMΓ hJh hcγ_pos hCb_nn hc0_pos hcγ hCb hc0 v η
  let w : Nσ → ℝ := Bᵀ *ᵥ v + Cᵀ *ᵥ η
  have hK_eq : Sum.elim v η ⬝ᵥ (mixedGramMat M_0 B C *ᵥ Sum.elim v η) =
      (2 * μ) * (w ⬝ᵥ (M_L2⁻¹ *ᵥ w)) := by
    have hm : mixedGramMat M_0 B C *ᵥ Sum.elim v η =
        Sum.elim (B *ᵥ (M_0⁻¹ *ᵥ w)) (C *ᵥ (M_0⁻¹ *ᵥ w)) := by
      rw [mixedGramMat_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        Matrix.transpose_fromRows, Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec]
    rw [hm, sumElim_dotProduct_sumElim, ← transpose_mulVec_dotProduct B,
      ← transpose_mulVec_dotProduct C, ← add_dotProduct,
      show Bᵀ *ᵥ v + Cᵀ *ᵥ η = w from rfl, inv_smul_posDef hL2 hμ, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hw_lower : (mixedInfSupConst c_0 c_γ C_b) ^ 2 * (v ⬝ᵥ (J_h *ᵥ v) + η ⬝ᵥ (M_Γ *ᵥ η)) ≤
      w ⬝ᵥ (M_L2⁻¹ *ᵥ w) := by
    dsimp only [M_0] at hlower
    rw [hK_eq] at hlower
    exact le_of_mul_le_mul_left (by linarith) h2μ_pos
  have hJv_nn : 0 ≤ v ⬝ᵥ (J_h *ᵥ v) := dotProduct_mulVec_nonneg_real hJh.posSemidef v
  have hMη_nn : 0 ≤ η ⬝ᵥ (M_Γ *ᵥ η) := dotProduct_mulVec_nonneg_real hMΓ.posSemidef η
  have hβ_nn : 0 ≤ mixedInfSupConst c_0 c_γ C_b := by
    rw [mixedInfSupConst_def]; exact Real.sqrt_nonneg _
  have hsqrt_le : mixedInfSupConst c_0 c_γ C_b *
      Real.sqrt (v ⬝ᵥ (J_h *ᵥ v) + η ⬝ᵥ (M_Γ *ᵥ η)) ≤
      Real.sqrt (w ⬝ᵥ (M_L2⁻¹ *ᵥ w)) := by
    rw [← Real.sqrt_sq hβ_nn, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hw_lower
  let S : Set ℝ := { r : ℝ | ∃ τ : Nσ → ℝ, τ ≠ 0 ∧
    r = (v ⬝ᵥ (B *ᵥ τ) + η ⬝ᵥ (C *ᵥ τ)) / Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) }
  have hpairing : ∀ τ : Nσ → ℝ, v ⬝ᵥ (B *ᵥ τ) + η ⬝ᵥ (C *ᵥ τ) = w ⬝ᵥ τ := fun τ ↦ by
    simp only [w, add_dotProduct, transpose_mulVec_dotProduct]
  have hbdd : BddAbove S := ⟨Real.sqrt (w ⬝ᵥ (M_L2⁻¹ *ᵥ w)), by
    rintro r ⟨τ, hτ, rfl⟩
    have hden : 0 < Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) :=
      Real.sqrt_pos.mpr (dotProduct_mulVec_pos_real hL2 hτ)
    rw [hpairing τ, div_le_iff₀ hden]
    have hcs' : |τ ⬝ᵥ w| ≤ Real.sqrt (w ⬝ᵥ (M_L2⁻¹ *ᵥ w)) * Real.sqrt (τ ⬝ᵥ (M_L2 *ᵥ τ)) := by
      rw [← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_mul (dotProduct_mulVec_nonneg_real hL2.inv.posSemidef w)]
      exact Real.sqrt_le_sqrt (dual_riesz_bound hL2 w τ)
    rw [dotProduct_comm w τ]
    exact (le_abs_self _).trans hcs'⟩
  set τw := M_L2⁻¹ *ᵥ w
  by_cases hτw : τw = 0
  · have hw0 : w = 0 := by
      simpa only [τw, mulVec_mulVec, mul_inv_self_of_posDef hL2, one_mulVec, mulVec_zero] using
        congr_arg (M_L2 *ᵥ ·) hτw
    rw [hw0, zero_dotProduct] at hw_lower
    have hJ0 : v ⬝ᵥ (J_h *ᵥ v) + η ⬝ᵥ (M_Γ *ᵥ η) = 0 := by
      nlinarith [sq_pos_of_pos (mixedInfSupConst_pos hc0_pos hcγ_pos C_b)]
    rw [hJ0, Real.sqrt_zero, mul_zero]
    by_cases hne : S.Nonempty
    · obtain ⟨_, ⟨τ₀, hτ₀, rfl⟩⟩ := hne
      have hr0 : (v ⬝ᵥ (B *ᵥ τ₀) + η ⬝ᵥ (C *ᵥ τ₀)) / Real.sqrt (τ₀ ⬝ᵥ (M_L2 *ᵥ τ₀)) = 0 := by
        rw [hpairing τ₀, hw0, zero_dotProduct, zero_div]
      exact hr0 ▸ le_csSup hbdd ⟨τ₀, hτ₀, rfl⟩
    · change 0 ≤ sSup S
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · have hpos : 0 < τw ⬝ᵥ (M_L2 *ᵥ τw) := dotProduct_mulVec_pos_real hL2 hτw
    have hnorm : τw ⬝ᵥ (M_L2 *ᵥ τw) = w ⬝ᵥ (M_L2⁻¹ *ᵥ w) := by
      simp only [τw, mulVec_mulVec, mul_inv_self_of_posDef hL2, one_mulVec]
      rw [dotProduct_comm, (inv_isSymm_of_posDef hL2).dotProduct_mulVec_comm, dotProduct_comm]
    have hmem : Real.sqrt (w ⬝ᵥ (M_L2⁻¹ *ᵥ w)) ∈ S := ⟨τw, hτw, by
      rw [hpairing τw, show w ⬝ᵥ τw = τw ⬝ᵥ (M_L2 *ᵥ τw) from hnorm.symm, hnorm, Real.div_sqrt]⟩
    exact hsqrt_le.trans (le_csSup hbdd hmem)

end MixedStabilityCriterion

end Papers.arxiv_2609_38871
