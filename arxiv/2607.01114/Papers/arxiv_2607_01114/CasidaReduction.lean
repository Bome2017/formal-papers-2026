module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Min Roh, Chao Yang, Jonathan Engel,
   Matthew L. Dai, "Lanczos Method for QRPA Strength Functions in Atomic Nuclei",
   arXiv:2607.01114 (v1), https://arxiv.org/abs/2607.01114v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ParticleHoleReduction
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.MetricLanczos
public import Papers.arxiv_2607_01114.KLDivergence

/-!
# Real Casida Reduction and $K$-Metric Lanczos Ritz System

Formalization under standard Lean axioms of the real QRPA dimension reduction, reduced transition
amplitudes via $J$-insertion, $K$-metric self-adjointness and positive definiteness of $MK$ and
$KM$, and the $f_+$-initialized $K$-metric Lanczos Ritz system from `arXiv:2607.01114v1`.

## Main declarations

- `Papers.arxiv_2607_01114.qrpaStiffnessMatrix`, `Papers.arxiv_2607_01114.qrpaMassInvMatrix`,
  `Papers.arxiv_2607_01114.casida_column_reduction`,
  `Papers.arxiv_2607_01114.real_casida_eigendecomp_and_reduction`.
- `Papers.arxiv_2607_01114.reducedPosAmplitudes`,
  `Papers.arxiv_2607_01114.reducedNegAmplitudes`,
  `Papers.arxiv_2607_01114.reducedAmplitudes_eq_blockTranspose_mulVec`.
- `Papers.arxiv_2607_01114.mk_isMetricSelfAdjoint`,
  `Papers.arxiv_2607_01114.mk_isMetricPosDef`, `Papers.arxiv_2607_01114.km_isMetricSelfAdjoint`,
  `Papers.arxiv_2607_01114.km_isMetricPosDef`, `Papers.arxiv_2607_01114.mk_qInner_comm`.
- `Papers.arxiv_2607_01114.mkLanczos_ritzValues_pos`,
  `Papers.arxiv_2607_01114.mkLanczosApproxFreqs`,
  `Papers.arxiv_2607_01114.mkLanczosRitzVectors`,
  `Papers.arxiv_2607_01114.exists_mkLanczos_from_fieldSum`.

## Source correspondence

`main.tex` (`arXiv:2607.01114v1`): Section 2.4
(`\label{eq:eigendecomp_real}`--`\label{eq:Ri}`) and Section 3.2
(`\label{eq:Kinner}`--`\label{eq:MK_Ritzvecs}`).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

noncomputable section

namespace Papers.arxiv_2607_01114

/-! ### 1. Real Reduced QRPA Matrices and Casida Dimension Reduction -/

section RealCasidaReduction

/-- Real reduced QRPA stiffness matrix $M := A + B$. -/
def qrpaStiffnessMatrix {n : Type*} (A B : Matrix n n ℝ) : Matrix n n ℝ := A + B
/-- Definitional expansion of `qrpaStiffnessMatrix`. -/
theorem qrpaStiffnessMatrix_def {n : Type*} (A B : Matrix n n ℝ) :
    qrpaStiffnessMatrix A B = A + B := rfl
@[simp, grind =] theorem qrpaStiffnessMatrix_apply {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    qrpaStiffnessMatrix A B i j = A i j + B i j := rfl

/-- Real reduced QRPA inverse-mass matrix $K := A - B$. -/
def qrpaMassInvMatrix {n : Type*} (A B : Matrix n n ℝ) : Matrix n n ℝ := A - B
/-- Definitional expansion of `qrpaMassInvMatrix`. -/
theorem qrpaMassInvMatrix_def {n : Type*} (A B : Matrix n n ℝ) :
    qrpaMassInvMatrix A B = A - B := rfl
@[simp, grind =] theorem qrpaMassInvMatrix_apply {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    qrpaMassInvMatrix A B i j = A i j - B i j := rfl

/-- Symmetry of `A` and `B` extracted from `(Matrix.realParticleHoleMatrix A B).PosDef`. -/
theorem isSymm_of_realParticleHole_posDef {n : Type*} {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) : A.IsSymm ∧ B.IsSymm := by
  have hsymm := hH.isHermitian.isSymm
  rw [Matrix.realParticleHoleMatrix_def, Matrix.isSymm_fromBlocks_iff] at hsymm
  exact ⟨hsymm.1, hsymm.2.1⟩

/-- Symmetry of `qrpaStiffnessMatrix A B` from symmetry of `A` and `B`. -/
theorem isSymm_qrpaStiffnessMatrix {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (qrpaStiffnessMatrix A B).IsSymm := hA.add hB
/-- Symmetry of `qrpaMassInvMatrix A B` from symmetry of `A` and `B`. -/
theorem isSymm_qrpaMassInvMatrix {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (qrpaMassInvMatrix A B).IsSymm := hA.sub hB
/-- Symmetry of `qrpaStiffnessMatrix A B` when `(Matrix.realParticleHoleMatrix A B).PosDef`. -/
theorem isSymm_qrpaStiffnessMatrix_of_posDef {n : Type*} {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) : (qrpaStiffnessMatrix A B).IsSymm :=
  let h := isSymm_of_realParticleHole_posDef hH; isSymm_qrpaStiffnessMatrix h.1 h.2
/-- Symmetry of `qrpaMassInvMatrix A B` when `(Matrix.realParticleHoleMatrix A B).PosDef`. -/
theorem isSymm_qrpaMassInvMatrix_of_posDef {n : Type*} {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) : (qrpaMassInvMatrix A B).IsSymm :=
  let h := isSymm_of_realParticleHole_posDef hH; isSymm_qrpaMassInvMatrix h.1 h.2
/-- Positive definiteness of `qrpaStiffnessMatrix A B = A + B`. -/
theorem posDef_qrpaStiffnessMatrix {n : Type*} [Finite n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) : (qrpaStiffnessMatrix A B).PosDef :=
  Matrix.posDef_add_of_realParticleHole_posDef hH
/-- Positive definiteness of `qrpaMassInvMatrix A B = A - B`. -/
theorem posDef_qrpaMassInvMatrix {n : Type*} [Finite n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) : (qrpaMassInvMatrix A B).PosDef :=
  Matrix.posDef_sub_of_realParticleHole_posDef hH
/-- Equivalence `(Matrix.realParticleHoleMatrix A B).PosDef ↔ M.PosDef ∧ K.PosDef`. -/
theorem realParticleHole_posDef_iff_qrpa {n : Type*} [Finite n] {A B : Matrix n n ℝ} :
    (Matrix.realParticleHoleMatrix A B).PosDef ↔
      (qrpaStiffnessMatrix A B).PosDef ∧ (qrpaMassInvMatrix A B).PosDef :=
  Matrix.realParticleHole_posDef_iff
/-- Orthogonal similarity of `Matrix.casidaMatrix A B` by `Matrix.casidaTransform n`. -/
theorem casidaTransform_mul_casidaMatrix_mul_casidaTransform_qrpa {n : Type*}
    [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    Matrix.casidaTransform n * Matrix.casidaMatrix A B * Matrix.casidaTransform n =
      Matrix.fromBlocks 0 (qrpaMassInvMatrix A B) (qrpaStiffnessMatrix A B) 0 :=
  Matrix.casidaTransform_mul_casidaMatrix_mul_casidaTransform A B

private lemma block_antiDiag_fromBlocks_mul {n : Type*} [Fintype n] [DecidableEq n]
    (M K X Y : Matrix n n ℝ) (ω : n → ℝ)
    (hK : K * (X - Y) = (X + Y) * Matrix.diagonal ω)
    (hM : M * (X + Y) = (X - Y) * Matrix.diagonal ω) :
    Matrix.fromBlocks 0 K M 0 * Matrix.fromBlocks (X + Y) (X + Y) (X - Y) (-(X - Y)) =
      Matrix.fromBlocks (X + Y) (X + Y) (X - Y) (-(X - Y)) *
        Matrix.diagonal (Sum.elim ω (-ω)) := by
  have hD : Matrix.diagonal (Sum.elim ω (-ω)) =
      Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (-Matrix.diagonal ω) := by
    rw [Matrix.diagonal_neg ω]; exact (Matrix.fromBlocks_diagonal ω (-ω)).symm
  rw [hD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, neg_zero, add_zero,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, hK, hM]

/-- Column-wise Casida eigenvector reduction: any eigenpair `(x, y, ω₀)` of
`Matrix.casidaMatrix A B` satisfies the transformed anti-diagonal eigenproblem on `(x + y, x - y)`,
coupled `(M, K)` relations, squared eigenproblems on `MK` and `KM`, and recovery from `x - y`. -/
theorem casida_column_reduction {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} {x y : n → ℝ} {ω₀ : ℝ}
    (hEig : Matrix.casidaMatrix A B *ᵥ Sum.elim x y = ω₀ • Sum.elim x y) :
    let M := qrpaStiffnessMatrix A B; let K := qrpaMassInvMatrix A B
    Matrix.fromBlocks 0 K M 0 *ᵥ Sum.elim (x + y) (x - y) = ω₀ • Sum.elim (x + y) (x - y) ∧
      K *ᵥ (x - y) = ω₀ • (x + y) ∧ M *ᵥ (x + y) = ω₀ • (x - y) ∧
      (M * K) *ᵥ (x - y) = (ω₀ ^ 2) • (x - y) ∧ (K * M) *ᵥ (x + y) = (ω₀ ^ 2) • (x + y) ∧
      (ω₀ ≠ 0 → x + y = ω₀⁻¹ • (K *ᵥ (x - y)) ∧
        x = (1 / 2 : ℝ) • ((x + y) + (x - y)) ∧ y = (1 / 2 : ℝ) • ((x + y) - (x - y))) := by
  intro M K; rw [Matrix.casidaMatrix_def, Matrix.fromBlocks_mulVec] at hEig
  have h1 : A *ᵥ x + B *ᵥ y = ω₀ • x :=
    funext fun i ↦ by simpa using congr_fun hEig (Sum.inl i)
  have h2 : -(B *ᵥ x) - A *ᵥ y = ω₀ • y := funext fun i ↦ by
    have hi := congr_fun hEig (Sum.inr i)
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
    change -(B *ᵥ x) i - (A *ᵥ y) i = ω₀ * y i; linarith
  have hK_vec : K *ᵥ (x - y) = ω₀ • (x + y) := funext fun i ↦ by
    have hi1 := congr_fun h1 i; have hi2 := congr_fun h2 i
    simp only [K, qrpaMassInvMatrix_def, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢; linarith
  have hM_vec : M *ᵥ (x + y) = ω₀ • (x - y) := funext fun i ↦ by
    have hi1 := congr_fun h1 i; have hi2 := congr_fun h2 i
    simp only [M, qrpaStiffnessMatrix_def, Matrix.add_mulVec, Matrix.mulVec_add,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢; linarith
  have hAnti : Matrix.fromBlocks 0 K M 0 *ᵥ Sum.elim (x + y) (x - y) =
      ω₀ • Sum.elim (x + y) (x - y) := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, add_zero,
      hK_vec, hM_vec]
    ext (i | i) <;> simp [mul_add, mul_sub]
  refine ⟨hAnti, hK_vec, hM_vec,
    by rw [← Matrix.mulVec_mulVec, hK_vec, Matrix.mulVec_smul, hM_vec, smul_smul, ← sq],
    by rw [← Matrix.mulVec_mulVec, hM_vec, Matrix.mulVec_smul, hK_vec, smul_smul, ← sq],
    fun hne ↦ ⟨by rw [hK_vec, smul_smul, inv_mul_cancel₀ hne, one_smul],
      funext fun i ↦ by change x i = (1 / 2 : ℝ) * ((x i + y i) + (x i - y i)); ring,
      funext fun i ↦ by change y i = (1 / 2 : ℝ) * ((x i + y i) - (x i - y i)); ring⟩⟩

/-- Comprehensive real Casida eigendecomposition and reduced $(M, K)$ formulation. -/
theorem real_casida_eigendecomp_and_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef) :
    let M := qrpaStiffnessMatrix A B; let K := qrpaMassInvMatrix A B
    ∃ (X Y : Matrix n n ℝ) (ω : n → ℝ),
      (∀ i, 0 < ω i) ∧
      Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
        Matrix.signatureMatrix n ℝ * Matrix.realParticleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim ω (-ω)) ∧
      (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.signatureMatrix n ℝ *
          Matrix.realParticleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℝ ∧
      Matrix.realParticleHoleEigenvectorMatrix X Y * Matrix.signatureMatrix n ℝ *
          (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ = Matrix.signatureMatrix n ℝ ∧
      (Matrix.realParticleHoleEigenvectorMatrix X Y)⁻¹ =
        Matrix.signatureMatrix n ℝ * (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ *
          Matrix.signatureMatrix n ℝ ∧
      Xᵀ * X - Yᵀ * Y = 1 ∧ Xᵀ * Y - Yᵀ * X = 0 ∧
      X * Xᵀ - Y * Yᵀ = 1 ∧ X * Yᵀ - Y * Xᵀ = 0 ∧
      (X + Y)⁻¹ = (X - Y)ᵀ ∧ (X - Y)⁻¹ = (X + Y)ᵀ ∧
      Matrix.casidaMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
        Matrix.realParticleHoleEigenvectorMatrix X Y * Matrix.diagonal (Sum.elim ω (-ω)) ∧
      Matrix.fromBlocks 0 K M 0 * Matrix.fromBlocks (X + Y) (X + Y) (X - Y) (-(X - Y)) =
        Matrix.fromBlocks (X + Y) (X + Y) (X - Y) (-(X - Y)) *
          Matrix.diagonal (Sum.elim ω (-ω)) ∧
      K * (X - Y) = (X + Y) * Matrix.diagonal ω ∧ M * (X + Y) = (X - Y) * Matrix.diagonal ω ∧
      (M * K) * (X - Y) = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) ∧
      (K * M) * (X + Y) = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) ∧
      M = (X - Y) * Matrix.diagonal ω * (X - Y)ᵀ ∧ K = (X + Y) * Matrix.diagonal ω * (X + Y)ᵀ ∧
      M * K = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X - Y)⁻¹ ∧
      K * M = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X + Y)⁻¹ ∧
      ∀ i : n, let x_i : n → ℝ := fun r ↦ X r i; let y_i : n → ℝ := fun r ↦ Y r i
        Matrix.fromBlocks 0 K M 0 *ᵥ Sum.elim (x_i + y_i) (x_i - y_i) =
          ω i • Sum.elim (x_i + y_i) (x_i - y_i) ∧
        K *ᵥ (x_i - y_i) = ω i • (x_i + y_i) ∧ M *ᵥ (x_i + y_i) = ω i • (x_i - y_i) ∧
        (M * K) *ᵥ (x_i - y_i) = (ω i ^ 2) • (x_i - y_i) ∧
        (K * M) *ᵥ (x_i + y_i) = (ω i ^ 2) • (x_i + y_i) ∧
        x_i + y_i = (ω i)⁻¹ • (K *ᵥ (x_i - y_i)) := by
  intro M K
  obtain ⟨X, Y, ω, hω, hEig, hU, hU_dual, hU_inv⟩ :=
    Matrix.PosDef.exists_real_particleHole_eigendecomp hH
  have hCas := Matrix.casidaMatrix_mul_realParticleHoleEigenvectorMatrix hEig
  refine ⟨X, Y, ω, hω, hEig, hU, hU_dual, hU_inv,
    Matrix.transpose_mul_sub_transpose_mul_of_symplectic hU,
    Matrix.transpose_mul_sub_transpose_mul_eq_zero_of_symplectic hU,
    Matrix.mul_transpose_sub_mul_transpose_of_symplectic hU,
    Matrix.mul_transpose_sub_mul_transpose_eq_zero_of_symplectic hU,
    Matrix.inv_add_of_symplectic hU, Matrix.inv_sub_of_symplectic hU, hCas,
    block_antiDiag_fromBlocks_mul M K X Y ω
      (Matrix.sub_mul_sub_eq_add_mul_diagonal hEig) (Matrix.add_mul_add_eq_sub_mul_diagonal hEig),
    Matrix.sub_mul_sub_eq_add_mul_diagonal hEig, Matrix.add_mul_add_eq_sub_mul_diagonal hEig,
    Matrix.add_mul_sub_mul_sub_eq_diagonal_sq hEig, Matrix.sub_mul_add_mul_add_eq_diagonal_sq hEig,
    Matrix.add_eq_sub_mul_diagonal_mul_sub_transpose hEig hU,
    Matrix.sub_eq_add_mul_diagonal_mul_add_transpose hEig hU,
    Matrix.add_mul_sub_eq_conj_diagonal_sq hEig hU, Matrix.sub_mul_add_eq_conj_diagonal_sq hEig hU,
    fun i ↦ ?_⟩
  intro x_i y_i
  obtain ⟨hAnti_i, hK_i, hM_i, hMK_i, hKM_i, hRec_i⟩ := casida_column_reduction
    (show Matrix.casidaMatrix A B *ᵥ Sum.elim x_i y_i = ω i • Sum.elim x_i y_i by
      ext (r | r) <;> [have hij := congr_fun (congr_fun hCas (Sum.inl r)) (Sum.inl i);
        have hij := congr_fun (congr_fun hCas (Sum.inr r)) (Sum.inl i)] <;>
      · rw [Matrix.mul_diagonal] at hij
        simpa [x_i, y_i, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hij)
  exact ⟨hAnti_i, hK_i, hM_i, hMK_i, hKM_i, (hRec_i (hω i).ne').1⟩

end RealCasidaReduction

/-! ### 2. Reduced Transition Amplitudes and Orthogonal $J$-Insertion -/

section ReducedAmplitudes

/-- Reduced positive-frequency QRPA transition amplitude vector $R(\hat{F})$. -/
def reducedPosAmplitudes {n k : Type*} [Fintype n]
    (X Y : Matrix n k ℝ) (F20 F02 : n → ℝ) : k → ℝ :=
  (1 / 2 : ℝ) • ((X + Y)ᵀ *ᵥ (F20 + F02) + (X - Y)ᵀ *ᵥ (F20 - F02))
/-- Definitional expansion of `reducedPosAmplitudes`. -/
theorem reducedPosAmplitudes_def {n k : Type*} [Fintype n]
    (X Y : Matrix n k ℝ) (F20 F02 : n → ℝ) :
    reducedPosAmplitudes X Y F20 F02 =
      (1 / 2 : ℝ) • ((X + Y)ᵀ *ᵥ (F20 + F02) + (X - Y)ᵀ *ᵥ (F20 - F02)) := rfl
@[simp, grind =] theorem reducedPosAmplitudes_apply {n k : Type*} [Fintype n]
    (X Y : Matrix n k ℝ) (F20 F02 : n → ℝ) (j : k) :
    reducedPosAmplitudes X Y F20 F02 j =
      (1 / 2 : ℝ) * (((X + Y)ᵀ *ᵥ (F20 + F02)) j + ((X - Y)ᵀ *ᵥ (F20 - F02)) j) := rfl

/-- Reduced negative-frequency QRPA transition amplitude vector $\tilde{R}(\hat{F})$. -/
def reducedNegAmplitudes {n k : Type*} [Fintype n]
    (X Y : Matrix n k ℝ) (F20 F02 : n → ℝ) : k → ℝ :=
  (1 / 2 : ℝ) • ((X + Y)ᵀ *ᵥ (F20 + F02) - (X - Y)ᵀ *ᵥ (F20 - F02))
/-- Definitional expansion of `reducedNegAmplitudes`. -/
theorem reducedNegAmplitudes_def {n k : Type*} [Fintype n]
    (X Y : Matrix n k ℝ) (F20 F02 : n → ℝ) :
    reducedNegAmplitudes X Y F20 F02 =
      (1 / 2 : ℝ) • ((X + Y)ᵀ *ᵥ (F20 + F02) - (X - Y)ᵀ *ᵥ (F20 - F02)) := rfl
@[simp, grind =] theorem reducedNegAmplitudes_apply {n k : Type*} [Fintype n]
    (X Y : Matrix n k ℝ) (F20 F02 : n → ℝ) (j : k) :
    reducedNegAmplitudes X Y F20 F02 j =
      (1 / 2 : ℝ) * (((X + Y)ᵀ *ᵥ (F20 + F02)) j - ((X - Y)ᵀ *ᵥ (F20 - F02)) j) := rfl

/-- Orthogonal $J$-insertion identity `(Uᵀ * J) *ᵥ (J *ᵥ Sum.elim F20 F02)`. -/
theorem blockTranspose_mulVec_via_casidaTransform {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℝ) (F20 F02 : n → ℝ) :
    ((Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.casidaTransform n) *ᵥ
        (Matrix.casidaTransform n *ᵥ Sum.elim F20 F02) =
      Sum.elim (reducedPosAmplitudes X Y F20 F02) (reducedNegAmplitudes X Y F20 F02) := by
  have hJF : Matrix.casidaTransform n *ᵥ Sum.elim F20 F02 =
      (Real.sqrt 2)⁻¹ • Sum.elim (F20 + F02) (F20 - F02) := by
    rw [Matrix.casidaTransform_def, Matrix.smul_mulVec, Matrix.fromBlocks_mulVec]
    ext (i | i) <;> simp [Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
  have hUJ : (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.casidaTransform n =
      (Real.sqrt 2)⁻¹ • Matrix.fromBlocks (X + Y)ᵀ (X - Y)ᵀ (X + Y)ᵀ (-(X - Y)ᵀ) := by
    rw [Matrix.realParticleHoleEigenvectorMatrix_def, Matrix.casidaTransform_def,
      Matrix.mul_smul, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg]
    congr 1; rw [Matrix.fromBlocks_inj]
    refine ⟨Matrix.transpose_add X Y, Matrix.transpose_sub X Y,
      by rw [Matrix.transpose_add, add_comm], by rw [Matrix.transpose_sub, neg_sub]⟩
  rw [hJF, hUJ, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) from by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div],
    Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, ← sub_eq_add_neg]
  ext (i | i) <;> rfl

/-- Equivalence of `reducedPosAmplitudes` and `reducedNegAmplitudes` with `Uᵀ *ᵥ Sum.elim F20 F02`.
-/
theorem reducedAmplitudes_eq_blockTranspose_mulVec {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (F20 F02 : n → ℝ) :
    Sum.elim (reducedPosAmplitudes X Y F20 F02) (reducedNegAmplitudes X Y F20 F02) =
      (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ *ᵥ Sum.elim F20 F02 ∧
    reducedPosAmplitudes X Y F20 F02 = Xᵀ *ᵥ F20 + Yᵀ *ᵥ F02 ∧
    reducedNegAmplitudes X Y F20 F02 = Yᵀ *ᵥ F20 + Xᵀ *ᵥ F02 := by
  classical
  have hElim : Sum.elim (reducedPosAmplitudes X Y F20 F02) (reducedNegAmplitudes X Y F20 F02) =
      (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ *ᵥ Sum.elim F20 F02 := by
    rw [← blockTranspose_mulVec_via_casidaTransform, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.casidaTransform_mul_self, Matrix.mul_one]
  have hFull := hElim.trans (show (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ *ᵥ
      Sum.elim F20 F02 = Sum.elim (Xᵀ *ᵥ F20 + Yᵀ *ᵥ F02) (Yᵀ *ᵥ F20 + Xᵀ *ᵥ F02) from by
    rw [Matrix.realParticleHoleEigenvectorMatrix_def, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_mulVec]; rfl)
  exact ⟨hElim, funext fun i ↦ congr_fun hFull (Sum.inl i),
    funext fun i ↦ congr_fun hFull (Sum.inr i)⟩

end ReducedAmplitudes

/-! ### 3. Metric Self-Adjointness and Metric Positive Definiteness of $MK$ and $KM$ -/

section MetricSelfAdjointAndPosDef

/-- `M * K` is `K`-self-adjoint when `A` and `B` are symmetric. -/
theorem mk_isMetricSelfAdjoint_of_isSymm {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    Matrix.IsMetricSelfAdjoint (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) :=
  (Matrix.isMetricSelfAdjoint_mul_of_isSymm
    (isSymm_qrpaStiffnessMatrix hA hB) (isSymm_qrpaMassInvMatrix hA hB)).1
/-- `M * K` is `K`-self-adjoint when `(Matrix.realParticleHoleMatrix A B).PosDef`. -/
theorem mk_isMetricSelfAdjoint {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) :
    Matrix.IsMetricSelfAdjoint (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) :=
  let h := isSymm_of_realParticleHole_posDef hH; mk_isMetricSelfAdjoint_of_isSymm h.1 h.2
/-- `M * K` is `K`-positive definite when `(Matrix.realParticleHoleMatrix A B).PosDef`. -/
theorem mk_isMetricPosDef {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) :
    Matrix.IsMetricPosDef (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) :=
  (Matrix.isMetricPosDef_mul_of_posDef
    (posDef_qrpaStiffnessMatrix hH) (posDef_qrpaMassInvMatrix hH)).1
/-- `K * M` is `M`-self-adjoint when `A` and `B` are symmetric. -/
theorem km_isMetricSelfAdjoint_of_isSymm {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    Matrix.IsMetricSelfAdjoint (qrpaStiffnessMatrix A B)
      (qrpaMassInvMatrix A B * qrpaStiffnessMatrix A B) :=
  (Matrix.isMetricSelfAdjoint_mul_of_isSymm
    (isSymm_qrpaStiffnessMatrix hA hB) (isSymm_qrpaMassInvMatrix hA hB)).2
/-- `K * M` is `M`-self-adjoint when `(Matrix.realParticleHoleMatrix A B).PosDef`. -/
theorem km_isMetricSelfAdjoint {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) :
    Matrix.IsMetricSelfAdjoint (qrpaStiffnessMatrix A B)
      (qrpaMassInvMatrix A B * qrpaStiffnessMatrix A B) :=
  let h := isSymm_of_realParticleHole_posDef hH; km_isMetricSelfAdjoint_of_isSymm h.1 h.2
/-- `K * M` is `M`-positive definite when `(Matrix.realParticleHoleMatrix A B).PosDef`. -/
theorem km_isMetricPosDef {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) :
    Matrix.IsMetricPosDef (qrpaStiffnessMatrix A B)
      (qrpaMassInvMatrix A B * qrpaStiffnessMatrix A B) :=
  (Matrix.isMetricPosDef_mul_of_posDef
    (posDef_qrpaStiffnessMatrix hH) (posDef_qrpaMassInvMatrix hH)).2

/-- Explicit $K$-inner product self-adjointness identity
$\langle x, M K y \rangle_K = x^{\mathsf{T}} K M K y = \langle M K x, y \rangle_K =
\langle y, M K x \rangle_K$. -/
theorem mk_qInner_comm {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (x y : n → ℝ) :
    let M := qrpaStiffnessMatrix A B; let K := qrpaMassInvMatrix A B
    Matrix.qInner K x ((M * K) *ᵥ y) = x ⬝ᵥ (K * M * K) *ᵥ y ∧
      Matrix.qInner K x ((M * K) *ᵥ y) = Matrix.qInner K ((M * K) *ᵥ x) y ∧
      Matrix.qInner K x ((M * K) *ᵥ y) = Matrix.qInner K y ((M * K) *ᵥ x) := by
  intro M K; have hsa := mk_isMetricSelfAdjoint_of_isSymm hA hB
  refine ⟨?_, hsa.qInner_mulVec_right x y,
    hsa.qInner_mulVec_comm (isSymm_qrpaMassInvMatrix hA hB) x y⟩
  rw [Matrix.qInner_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end MetricSelfAdjointAndPosDef

/-! ### 4. $K$-Metric Lanczos Decomposition on $MK$, Ritz System, and $f_+$ Initialization -/

section MKLanczosAndRitz

/-- Equivalence between columnwise $K$-orthogonality and `(Qᵀ * K) *ᵥ f = 0`. -/
theorem qInner_col_residual_iff_transpose_mul_mulVec {n : Type*} [Fintype n] {m : ℕ}
    (K : Matrix n n ℝ) (Q : Matrix n (Fin m) ℝ) (f : n → ℝ) :
    (∀ j : Fin m, Matrix.qInner K (fun i ↦ Q i j) f = 0) ↔ (Qᵀ * K) *ᵥ f = 0 := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  rw [Matrix.qInner_def, ← Matrix.mulVec_mulVec]; rfl

/-- Symmetry of `T` in any $K$-metric Lanczos decomposition of `M * K`. -/
theorem isSymm_tridiag_of_mkLanczos {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f) : T.IsSymm :=
  hLanczos.isSymm_tridiag (mk_isMetricSelfAdjoint hH)

/-- Positive definiteness of `T` in any $K$-metric Lanczos decomposition of `M * K`. -/
theorem posDef_tridiag_of_mkLanczos {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f) : T.PosDef :=
  hLanczos.posDef_tridiag (mk_isMetricPosDef hH) (mk_isMetricSelfAdjoint hH)

/-- Strict positivity of canonical Ritz values `θ_j` of `T`. -/
theorem mkLanczos_ritzValues_pos {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f) (j : Fin m) :
    0 < (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_tridiag_of_mkLanczos hH hLanczos)).eigenvalues j := by
  simpa using hLanczos.ritzValues_pos (mk_isMetricPosDef hH) (mk_isMetricSelfAdjoint hH) j

/-- Strict positivity of Ritz values for any orthogonal spectral factorization
`T * Y = Y * Matrix.diagonal θ` with `Yᵀ * Y = 1`. -/
theorem mkLanczos_ritzValues_pos_of_eigendecomp {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f)
    {Y : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hY : Yᵀ * Y = 1) (hTY : T * Y = Y * Matrix.diagonal θ) (j : Fin m) : 0 < θ j := by
  have hT_pos := posDef_tridiag_of_mkLanczos hH hLanczos
  let yj : Fin m → ℝ := fun i ↦ Y i j
  have hyj_ne : yj ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congr_fun hY j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    have hsum0 : ∑ x : Fin m, Y x j * Y x j = 0 := Finset.sum_eq_zero fun x _ ↦ by
      rw [show Y x j = yj x from rfl, h0, Pi.zero_apply, zero_mul]
    linarith
  have hquad : yj ⬝ᵥ (T *ᵥ yj) = θ j := by
    have hcol : T *ᵥ yj = θ j • yj := by
      ext i; have hij := congr_fun (congr_fun hTY i) j; rw [Matrix.mul_diagonal] at hij
      simpa [yj, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hij
    have hnorm1 : yj ⬝ᵥ yj = 1 := by
      simpa [yj, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using
        congr_fun (congr_fun hY j) j
    rw [hcol, dotProduct_smul, smul_eq_mul, hnorm1, mul_one]
  have hpos := hT_pos.dotProduct_mulVec_pos hyj_ne
  simp only [star_trivial] at hpos; linarith

/-- Approximate QRPA excitation energies $\sqrt{\theta_j}$ from Ritz values $\theta_j$. -/
def mkLanczosApproxFreqs {k : Type*} (θ : k → ℝ) : k → ℝ := fun j ↦ Real.sqrt (θ j)
/-- Definitional expansion of `mkLanczosApproxFreqs`. -/
theorem mkLanczosApproxFreqs_def {k : Type*} (θ : k → ℝ) :
    mkLanczosApproxFreqs θ = fun j ↦ Real.sqrt (θ j) := rfl
@[simp, grind =] theorem mkLanczosApproxFreqs_apply {k : Type*} (θ : k → ℝ) (j : k) :
    mkLanczosApproxFreqs θ j = Real.sqrt (θ j) := rfl
/-- Strict positivity of `mkLanczosApproxFreqs θ j` when `0 < θ j`. -/
theorem mkLanczosApproxFreqs_pos {k : Type*} {θ : k → ℝ} (hθ : ∀ j, 0 < θ j) (j : k) :
    0 < mkLanczosApproxFreqs θ j := Real.sqrt_pos.mpr (hθ j)
/-- Squaring `mkLanczosApproxFreqs θ j` recovers `θ j` when `0 ≤ θ j`. -/
theorem mkLanczosApproxFreqs_sq {k : Type*} {θ : k → ℝ} (hθ : ∀ j, 0 ≤ θ j) (j : k) :
    mkLanczosApproxFreqs θ j ^ 2 = θ j := Real.sq_sqrt (hθ j)

/-- Ritz vectors $Z_m := Q_m Y_m$. -/
def mkLanczosRitzVectors {n : Type*} {m : ℕ}
    (Q : Matrix n (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) : Matrix n (Fin m) ℝ :=
  Matrix.ritzVectors Q Y
/-- Definitional expansion of `mkLanczosRitzVectors`. -/
theorem mkLanczosRitzVectors_def {n : Type*} {m : ℕ}
    (Q : Matrix n (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    mkLanczosRitzVectors Q Y = Matrix.ritzVectors Q Y := rfl
/-- Matrix-product expansion `mkLanczosRitzVectors Q Y = Q * Y`. -/
theorem mkLanczosRitzVectors_eq_mul {n : Type*} {m : ℕ}
    (Q : Matrix n (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    mkLanczosRitzVectors Q Y = Q * Y := by rw [mkLanczosRitzVectors_def, Matrix.ritzVectors_def]
@[simp, grind =] theorem mkLanczosRitzVectors_apply {n : Type*} {m : ℕ}
    (Q : Matrix n (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) (i : n) (j : Fin m) :
    mkLanczosRitzVectors Q Y i j = (Q * Y) i j := by
  rw [mkLanczosRitzVectors_def, Matrix.ritzVectors_def]

/-- $K$-orthonormality of Ritz vectors $Z_m = Q_m Y_m$ whenever $Y_m^{\mathsf{T}} Y_m = I_m$. -/
theorem isQOrthonormal_mkLanczosRitzVectors {n : Type*} [Fintype n] {A B : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f)
    {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Yᵀ * Y = 1) :
    Matrix.IsQOrthonormal (qrpaMassInvMatrix A B) (mkLanczosRitzVectors Q Y) :=
  hLanczos.isQOrthonormal_ritzVectors hY

/-- $K$-orthonormality of the canonical Ritz vectors formed from the spectral unitary of `T`. -/
theorem isQOrthonormal_canonical_mkLanczosRitzVectors {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef) {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f) :
    let hT : T.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiag_of_mkLanczos hH hLanczos)
    let U : Matrix (Fin m) (Fin m) ℝ := (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    Matrix.IsQOrthonormal (qrpaMassInvMatrix A B) (mkLanczosRitzVectors Q U) := by
  intro hT U
  have hUU : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hT.eigenvectorUnitary
  exact isQOrthonormal_mkLanczosRitzVectors hLanczos hUU

/-- External field sum combination $f_+ := F^{20} + F^{02}$. -/
def fieldSum {n : Type*} (F20 F02 : n → ℝ) : n → ℝ := F20 + F02
/-- Definitional expansion of `fieldSum`. -/
theorem fieldSum_def {n : Type*} (F20 F02 : n → ℝ) : fieldSum F20 F02 = F20 + F02 := rfl
@[simp, grind =] theorem fieldSum_apply {n : Type*} (F20 F02 : n → ℝ) (i : n) :
    fieldSum F20 F02 i = F20 i + F02 i := rfl

/-- External field difference combination $f_- := F^{20} - F^{02}$. -/
def fieldDiff {n : Type*} (F20 F02 : n → ℝ) : n → ℝ := F20 - F02
/-- Definitional expansion of `fieldDiff`. -/
theorem fieldDiff_def {n : Type*} (F20 F02 : n → ℝ) : fieldDiff F20 F02 = F20 - F02 := rfl
@[simp, grind =] theorem fieldDiff_apply {n : Type*} (F20 F02 : n → ℝ) (i : n) :
    fieldDiff F20 F02 i = F20 i - F02 i := rfl

/-- $K$-normalized initial Lanczos vector $q_1 := f_+ / \|f_+\|_K$. -/
def normalizedFieldSum {n : Type*} [Fintype n] (K : Matrix n n ℝ) (F20 F02 : n → ℝ) : n → ℝ :=
  (Matrix.qNorm K (fieldSum F20 F02))⁻¹ • fieldSum F20 F02
/-- Definitional expansion of `normalizedFieldSum`. -/
theorem normalizedFieldSum_def {n : Type*} [Fintype n] (K : Matrix n n ℝ) (F20 F02 : n → ℝ) :
    normalizedFieldSum K F20 F02 =
      (Matrix.qNorm K (fieldSum F20 F02))⁻¹ • fieldSum F20 F02 := rfl

/-- Unit $K$-norm property $\|q_1\|_K = 1$ for `normalizedFieldSum K F20 F02`. -/
theorem qNorm_normalizedFieldSum_eq_one {n : Type*} [Fintype n] {K : Matrix n n ℝ}
    (hK : K.PosDef) {F20 F02 : n → ℝ} (hf : fieldSum F20 F02 ≠ 0) :
    Matrix.qNorm K (normalizedFieldSum K F20 F02) = 1 := by
  rw [normalizedFieldSum_def, Matrix.qNorm_smul]
  have hpos : 0 < Matrix.qNorm K (fieldSum F20 F02) := Matrix.qNorm_pos hK hf
  rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Unconditional existence of an $m$-step $K$-metric Lanczos decomposition of $MK$ initialized at
$q_1 = f_+ / \|f_+\|_K$ with $\|q_1\|_K = 1$. -/
theorem exists_mkLanczos_from_fieldSum {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hH : (Matrix.realParticleHoleMatrix A B).PosDef) {m : ℕ} (hm : m ≤ Fintype.card n)
    (F20 F02 : n → ℝ) :
    let M := qrpaStiffnessMatrix A B; let K := qrpaMassInvMatrix A B
    ∃ (Q : Matrix n (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (f : n → ℝ),
      Matrix.IsMetricLanczosDecomp K (M * K) Q T f ∧
      (∀ j : Fin m, Matrix.qNorm K (fun i ↦ Q i j) = 1) ∧
      (∀ (hm0 : 0 < m), fieldSum F20 F02 ≠ 0 →
        (fun i ↦ Q i ⟨0, hm0⟩) = normalizedFieldSum K F20 F02 ∧
        Matrix.qNorm K (fun i ↦ Q i ⟨0, hm0⟩) = 1) := by
  intro M K; have hK := posDef_qrpaMassInvMatrix hH
  obtain ⟨Q, T, f, hLanczos, hInit⟩ :=
    Matrix.PosDef.exists_isMetricLanczosDecomp hK (mk_isMetricSelfAdjoint hH) hm (fieldSum F20 F02)
  refine ⟨Q, T, f, hLanczos, fun j ↦ ?_, fun hm0 hf_ne ↦ ?_⟩
  · have hQQ := congr_fun
      (congr_fun ((Matrix.isQOrthonormal_def K Q).mp hLanczos.isQOrthonormal) j) j
    have hsq : Matrix.qNormSq K (fun i ↦ Q i j) = 1 := by
      rw [Matrix.qNormSq_def, Matrix.qInner_def]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hQQ
      rw [← hQQ]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.qNorm_def, hsq, Real.sqrt_one]
  · have hq0 : (fun i ↦ Q i ⟨0, hm0⟩) = normalizedFieldSum K F20 F02 := hInit hm0 hf_ne
    exact ⟨hq0, hq0 ▸ qNorm_normalizedFieldSum_eq_one hK hf_ne⟩

end MKLanczosAndRitz


end Papers.arxiv_2607_01114

end
