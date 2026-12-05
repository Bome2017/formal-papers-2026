module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2606_03599.WeightedLocalSVD

/-!
# Weighted Fourier SVD Block Reduction and Core Linear System

Global `Ψ`-weighted biorthogonality, transformed core unknown and right-hand side
(`w_{ξ,e}, b_{ξ,e}`), material core matrices `A_{ξ,h,e}`, compact positive singular-value
restrictions `compactCoreMat`, and exact two-sided linear-system reduction for 3D rotated
staggered discretizations.

## Main declarations

- `Papers.arxiv_2606_03599.globalLeftSVD_mem_unitaryGroup`,
  `Papers.arxiv_2606_03599.globalRightAdjointSVD_eq_blockDiagonal`,
  `Papers.arxiv_2606_03599.globalRightAdjointSVD_mul_globalRightWeightedSVD`,
  `Papers.arxiv_2606_03599.globalRightWeightedSVD_mul_globalRightAdjointSVD`,
  `Papers.arxiv_2606_03599.globalSigmaSVD_pinv`,
  `Papers.arxiv_2606_03599.globalSigmaSVD_pinv_mul_self`.
- `Papers.arxiv_2606_03599.coreUnknown`, `Papers.arxiv_2606_03599.coreRhs`,
  `Papers.arxiv_2606_03599.PosSVIdx`,
  `Papers.arxiv_2606_03599.transformedDivMat_eq_weightedSVD`,
  `Papers.arxiv_2606_03599.materialCoreMat`, `Papers.arxiv_2606_03599.compactCoreMat`,
  `Papers.arxiv_2606_03599.isHermitian_materialCoreMat`,
  `Papers.arxiv_2606_03599.posSemidef_materialCoreMat`,
  `Papers.arxiv_2606_03599.posDef_transformedStiffCoeff`,
  `Papers.arxiv_2606_03599.posDef_materialCoreMat`,
  `Papers.arxiv_2606_03599.posDef_compactCoreMat`,
  `Papers.arxiv_2606_03599.compactCoreSystem_iff`,
  `Papers.arxiv_2606_03599.reducedVelOp_eq_weightedSVD`,
  `Papers.arxiv_2606_03599.coreSystem_of_reducedVelOp_mulVec`,
  `Papers.arxiv_2606_03599.reducedVelOp_mulVec_of_coreSystem`,
  `Papers.arxiv_2606_03599.reducedVelOp_mulVec_iff_coreSystem`,
  `Papers.arxiv_2606_03599.reducedVelOp_mulVec_iff_compactCoreSystem_of_pos`,
  `Papers.arxiv_2606_03599.compactCoreSystem_nonvacuity`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 5.4
  (`\label{eq:weighted_svd_local_unified}`,
  `\label{eq:Bhat_xi_wsvd}`–`\label{eq:core_system_unified}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker ComplexOrder MatrixOrder

section GlobalCoreSystem
variable (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
  (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)

/-- `globalLeftSVD` (`P_ξ`) is unitary (`P_ξᴴ * P_ξ = 1` and `P_ξ * P_ξᴴ = 1`). -/
theorem globalLeftSVD_mem_unitaryGroup (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ ∈
      Matrix.unitaryGroup (Fin 3 × ModeIdx n₁ n₂ n₃ R ξ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ *
      (globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ = 1
  rw [globalLeftSVD_def, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    show (fun m ↦ localLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m *
        (localLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m)ᴴ) = 1 from funext fun m ↦ by
      rw [localLeftSVD_def, Pi.one_apply]
      exact (localWeightedSVD_isUnitarySVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).mul_conjTranspose_left,
    Matrix.blockDiagonal_one]

/-- Block-diagonal expansion of `Q_ξ^{H,Ψ}`. -/
theorem globalRightAdjointSVD_eq_blockDiagonal (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ =
      Matrix.blockDiagonal (localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) := by
  rw [globalRightAdjointSVD_def, globalRightWeightedSVD_def, globalWeight_def,
    Matrix.blockDiagonal_conjTranspose, kronecker_one_eq_blockDiagonal,
    ← Matrix.blockDiagonal_mul]
  congr 1; funext m; rw [localRightAdjointSVD_def]

/-- Global `Ψ`-weighted orthogonality `Q_ξ^{H,Ψ} * Q_ξ = 1`. -/
theorem globalRightAdjointSVD_mul_globalRightWeightedSVD {Ψ : Matrix (Fin 6) (Fin 6) ℂ}
    (hΨ : Ψ.PosDef) : globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ *
      globalRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ = 1 := by
  rw [globalRightAdjointSVD_eq_blockDiagonal, globalRightWeightedSVD_def,
    ← Matrix.blockDiagonal_mul, show (fun m ↦ localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m *
        localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m) = 1 from funext fun m ↦
      localRightAdjointSVD_mul_localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ hΨ m,
    Matrix.blockDiagonal_one]

/-- Global two-sided inverse identity `Q_ξ * Q_ξ^{H,Ψ} = 1`. -/
theorem globalRightWeightedSVD_mul_globalRightAdjointSVD {Ψ : Matrix (Fin 6) (Fin 6) ℂ}
    (hΨ : Ψ.PosDef) : globalRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ *
      globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ = 1 := by
  rw [globalRightAdjointSVD_eq_blockDiagonal, globalRightWeightedSVD_def,
    ← Matrix.blockDiagonal_mul, show (fun m ↦ localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m *
        localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m) = 1 from funext fun m ↦
      localRightWeightedSVD_mul_localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ hΨ m,
    Matrix.blockDiagonal_one]

/-- Transformed core unknown variable `w_{ξ,e} := Σ_ξᴴ *ᵥ (P_ξᴴ *ᵥ w)`. -/
noncomputable def coreUnknown (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (w : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) : Fin 6 × ModeIdx n₁ n₂ n₃ R ξ → ℂ :=
  (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ ((globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ w)
/-- Definitional unfolding of `coreUnknown`. -/
lemma coreUnknown_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (w : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) :
    coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w = (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ
      ((globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ w) := by rfl

/-- Transformed core right-hand side `b_{ξ,e} := Σ_ξ.pinv *ᵥ (P_ξᴴ *ᵥ b)`. -/
noncomputable def coreRhs (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (b : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) : Fin 6 × ModeIdx n₁ n₂ n₃ R ξ → ℂ :=
  (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *ᵥ
    ((globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ b)
/-- Definitional unfolding of `coreRhs`. -/
lemma coreRhs_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (b : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) :
    coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b = (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *ᵥ
      ((globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ b) := by rfl

private lemma blockDiagonal_pinv {o m n : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [Fintype n] (M : o → Matrix m n ℂ) :
    (Matrix.blockDiagonal M).pinv = Matrix.blockDiagonal fun k ↦ (M k).pinv := by
  classical
  symm; rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [← Matrix.blockDiagonal_mul]; congr 1; funext k; exact Matrix.mul_pinv_mul_self _
  · simp only [← Matrix.blockDiagonal_mul]; congr 1; funext k
    exact Matrix.pinv_mul_self_mul_pinv _
  · change (Matrix.blockDiagonal M * Matrix.blockDiagonal fun k ↦ (M k).pinv)ᴴ = _
    rw [← Matrix.blockDiagonal_mul, Matrix.blockDiagonal_conjTranspose]
    congr 1; funext k; exact (Matrix.isHermitian_mul_pinv _).eq
  · change ((Matrix.blockDiagonal fun k ↦ (M k).pinv) * Matrix.blockDiagonal M)ᴴ = _
    rw [← Matrix.blockDiagonal_mul, Matrix.blockDiagonal_conjTranspose]
    congr 1; funext k; exact (Matrix.isHermitian_pinv_mul _).eq

/-- Explicit block-diagonal formula for `Σ_ξ.pinv`. -/
theorem globalSigmaSVD_pinv (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv = Matrix.blockDiagonal fun m ↦
      (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).pinvSigmaMatrix := by
  rw [globalSigmaSVD_def, blockDiagonal_pinv]
  congr 1; funext m; rw [localSigmaSVD_def, Matrix.UnitarySVD.pinv_sigmaMatrix]

/-- Explicit diagonal projector formula for `Σ_ξ.pinv * Σ_ξ` onto nonzero singular values. -/
theorem globalSigmaSVD_pinv_mul_self (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv * globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ =
      Matrix.diagonal fun p : Fin 6 × ModeIdx n₁ n₂ n₃ R ξ ↦ if hp : p.1.1 < 3 then
        if (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ p.2).σ ⟨p.1.1, hp⟩ ≠ 0 then (1 : ℂ) else 0
      else 0 := by
  rw [globalSigmaSVD_pinv, globalSigmaSVD_def, ← Matrix.blockDiagonal_mul,
    show (fun m ↦ (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).pinvSigmaMatrix *
        localSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m) = _ from funext fun m ↦ by
      rw [localSigmaSVD_def, Matrix.UnitarySVD.pinvSigmaMatrix_mul_sigmaMatrix],
    Matrix.blockDiagonal_diagonal]
  simp only [show (min 3 6 : ℕ) = 3 by decide]

/-- Index subtype of strictly positive singular values of `Σ_ξ`. -/
abbrev PosSVIdx (Ψ : Matrix (Fin 6) (Fin 6) ℂ) : Type :=
  { p : Fin 6 × ModeIdx n₁ n₂ n₃ R ξ //
    ∃ hp : p.1.1 < 3, 0 < (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ p.2).σ ⟨p.1.1, hp⟩ }

private lemma globalSigmaSVD_pinv_mul_self_mulVec_coreUnknown (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (w : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) :
    ((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
        globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ
      coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w = coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w := by
  rw [coreUnknown_def, Matrix.mulVec_mulVec]; congr 1
  let S := globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ
  have hS : S * (S.pinv * S) = S := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hct := congrArg Matrix.conjTranspose hS
  rwa [Matrix.conjTranspose_mul, (Matrix.isHermitian_pinv_mul S).eq] at hct

private lemma globalSigmaSVD_pinv_mul_self_mulVec_coreRhs (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (b : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) :
    ((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
        globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ
      coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b = coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b := by
  rw [coreRhs_def, Matrix.mulVec_mulVec, Matrix.pinv_mul_self_mul_pinv]

private lemma eq_zero_of_pinv_mul_self_fix (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    {x : Fin 6 × ModeIdx n₁ n₂ n₃ R ξ → ℂ}
    (hx : ((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
        globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ x = x)
    (q : Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) (hq : ¬ ∃ hp : q.1.1 < 3,
      0 < (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).σ ⟨q.1.1, hp⟩) : x q = 0 := by
  have hfix := congrFun hx q; rw [globalSigmaSVD_pinv_mul_self, Matrix.mulVec_diagonal] at hfix
  by_cases hp : q.1.1 < 3
  · have hle : (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).σ ⟨q.1.1, hp⟩ = 0 := by
      by_contra hne; exact hq ⟨hp, lt_of_le_of_ne
        ((localWeightedSVD_isUnitarySVD n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).nonneg ⟨q.1.1, hp⟩)
        (Ne.symm hne)⟩
    simp [hp, hle] at hfix; exact hfix.symm
  · simp [hp] at hfix; exact hfix.symm

end GlobalCoreSystem

/-- Global weighted SVD factorization `B̂_{ξ,h} = P_ξ * Σ_ξ * Q_ξ^{H,Ψ}`. -/
theorem transformedDivMat_eq_weightedSVD (n₁ n₂ n₃ : ℕ)
    [NeZero n₁] [NeZero n₂] [NeZero n₃] (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (ξ : BlockMode)
    {Ψ : Matrix (Fin 6) (Fin 6) ℂ} (hΨ : Ψ.PosDef) :
    transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ =
      globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ * globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ *
        globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ := by
  rw [transformedDivMat_eq_blockDiagonal n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ,
    globalLeftSVD_def, globalSigmaSVD_def, globalRightAdjointSVD_eq_blockDiagonal,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1; funext m; exact localSymbolBlock_eq_weightedSVD n₁ n₂ n₃ A_lat h φ R ξ hΨ m

section CoreMaterialSystem
variable (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
  (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
  (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)

/-- Material core matrix `A_{ξ,h,e} := Q_ξ^{H,Ψ} * C_{ξ,h}^{(F)} * (Q_ξ^{H,Ψ})ᴴ`. -/
noncomputable def materialCoreMat (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    Matrix (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ * transformedStiffCoeff n₁ n₂ n₃ φ R ξ C_h *
    (globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ
/-- Definitional unfolding of `materialCoreMat`. -/
lemma materialCoreMat_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h =
      globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ * transformedStiffCoeff n₁ n₂ n₃ φ R ξ C_h *
        (globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ := by rfl

/-- Hermiticity of `materialCoreMat` when `C_h` is Hermitian. -/
theorem isHermitian_materialCoreMat (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.IsHermitian) :
    (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h).IsHermitian := by
  rw [materialCoreMat_def]; exact Matrix.isHermitian_mul_mul_conjTranspose _
    (isHermitian_transformedStiffCoeff n₁ n₂ n₃ φ R ξ hC)

/-- Positive semidefiniteness of `materialCoreMat` when `C_h` is positive semidefinite. -/
theorem posSemidef_materialCoreMat (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosSemidef) :
    (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h).PosSemidef := by
  rw [materialCoreMat_def]
  exact (posSemidef_transformedStiffCoeff n₁ n₂ n₃ φ R ξ hC).mul_mul_conjTranspose_same _

/-- Positive definiteness of `transformedStiffCoeff` (`C_{ξ,h}^{(F)}`) when `C_h` is positive
definite on even grids. -/
theorem posDef_transformedStiffCoeff (hn₁ : Even n₁) (hn₂ : Even n₂) (φ : Fin 3 → ℝ)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (ξ : BlockMode)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef) :
    (transformedStiffCoeff n₁ n₂ n₃ φ R ξ C_h).PosDef := by
  let U : Matrix (StressIdx n₁ n₂ n₃) (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
    (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ
  have hU : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, unifiedFourierBasis_conjTranspose_mul_self n₁ n₂ n₃ hn₁ hn₂ φ hR ξ,
      Matrix.one_kronecker_one]
  have hinj : Function.Injective U.mulVec := fun x y hxy ↦ by
    calc x = (Uᴴ * U) *ᵥ x := by rw [hU, Matrix.one_mulVec]
      _ = Uᴴ *ᵥ (U *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
      _ = y := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [transformedStiffCoeff_def]
  exact hC.conjTranspose_mul_mul_same hinj

/-- Positive definiteness of `materialCoreMat` (`A_{ξ,h,e}`) when `Ψ` and `C_h` are positive
definite on even grids. -/
theorem posDef_materialCoreMat (hn₁ : Even n₁) (hn₂ : Even n₂)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (ξ : BlockMode)
    {Ψ : Matrix (Fin 6) (Fin 6) ℂ} (hΨ : Ψ.PosDef)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef) :
    (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h).PosDef := by
  let Q := globalRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ
  let QH := globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ
  have hQ : QH * Q = 1 :=
    globalRightAdjointSVD_mul_globalRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ hΨ
  have hinj : Function.Injective QH.vecMul := fun x y hxy ↦ by
    dsimp only at hxy
    calc x = x ᵥ* (QH * Q) := by rw [hQ, Matrix.vecMul_one]
      _ = (x ᵥ* QH) ᵥ* Q := (Matrix.vecMul_vecMul x QH Q).symm
      _ = (y ᵥ* QH) ᵥ* Q := by rw [hxy]
      _ = y := by rw [Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]
  rw [materialCoreMat_def]
  exact (posDef_transformedStiffCoeff n₁ n₂ n₃ hn₁ hn₂ φ hR ξ hC).mul_mul_conjTranspose_same hinj

/-- Compact restriction of `materialCoreMat` to `PosSVIdx`. -/
noncomputable def compactCoreMat (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    Matrix (PosSVIdx n₁ n₂ n₃ A_lat h φ R ξ Ψ) (PosSVIdx n₁ n₂ n₃ A_lat h φ R ξ Ψ) ℂ :=
  (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h).submatrix Subtype.val Subtype.val
/-- Definitional unfolding of `compactCoreMat`. -/
lemma compactCoreMat_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    compactCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h =
      (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h).submatrix Subtype.val Subtype.val := by rfl

/-- Positive definiteness of `compactCoreMat` when `Ψ` and `C_h` are positive definite on even
grids. -/
theorem posDef_compactCoreMat (hn₁ : Even n₁) (hn₂ : Even n₂)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (ξ : BlockMode)
    {Ψ : Matrix (Fin 6) (Fin 6) ℂ} (hΨ : Ψ.PosDef)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef) :
    (compactCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h).PosDef := by
  rw [compactCoreMat_def]
  exact (posDef_materialCoreMat n₁ n₂ n₃ hn₁ hn₂ A_lat h φ hR ξ hΨ hC).submatrix
    Subtype.val_injective

/-- Exact equivalence between the projected core system and the unprojected compact core
system `compactCoreMat *ᵥ w_e⁺ = b_e⁺` on `PosSVIdx`. -/
theorem compactCoreSystem_iff (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (w b : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) :
    compactCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h *ᵥ
        (fun p : PosSVIdx n₁ n₂ n₃ A_lat h φ R ξ Ψ ↦
          coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w p.1) =
        (fun p : PosSVIdx n₁ n₂ n₃ A_lat h φ R ξ Ψ ↦
          coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b p.1) ↔
      ((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
          globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ
        (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h *ᵥ
          coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w) = coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b := by
  let S := globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ
  let Ae := materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h
  let we := coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w
  let be := coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b
  have hSproj := globalSigmaSVD_pinv_mul_self n₁ n₂ n₃ A_lat h φ R ξ Ψ
  have hpos_diag : ∀ p : PosSVIdx n₁ n₂ n₃ A_lat h φ R ξ Ψ,
      ((S.pinv * S) *ᵥ (Ae *ᵥ we)) p.1 = (Ae *ᵥ we) p.1 := fun p ↦ by
    change (((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
        globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ (Ae *ᵥ we)) p.1 = _
    rw [hSproj, Matrix.mulVec_diagonal]; rcases p.2 with ⟨hp, hgt⟩; simp [hp, hgt.ne']
  have hzero_we : ∀ q, (¬ ∃ hp : q.1.1 < 3,
      0 < (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).σ ⟨q.1.1, hp⟩) → we q = 0 :=
    eq_zero_of_pinv_mul_self_fix n₁ n₂ n₃ A_lat h φ R ξ Ψ
      (globalSigmaSVD_pinv_mul_self_mulVec_coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w)
  have hzero_be : ∀ q, (¬ ∃ hp : q.1.1 < 3,
      0 < (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).σ ⟨q.1.1, hp⟩) → be q = 0 :=
    eq_zero_of_pinv_mul_self_fix n₁ n₂ n₃ A_lat h φ R ξ Ψ
      (globalSigmaSVD_pinv_mul_self_mulVec_coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b)
  have hmul_eq : ∀ p : PosSVIdx n₁ n₂ n₃ A_lat h φ R ξ Ψ,
      (compactCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h *ᵥ fun q ↦ we q.1) p = (Ae *ᵥ we) p.1 := by
    intro p; rw [compactCoreMat_def, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    simp only [Matrix.submatrix_apply]
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun q : Fin 6 × ModeIdx n₁ n₂ n₃ R ξ ↦ ∃ hp : q.1.1 < 3,
        0 < (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).σ ⟨q.1.1, hp⟩)
      (fun q ↦ Ae p.1 q * we q)
    rw [show (∑ q : {q // ¬ ∃ hp : q.1.1 < 3,
          0 < (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).σ ⟨q.1.1, hp⟩},
          Ae p.1 q.1 * we q.1) = 0 from
        Finset.sum_eq_zero fun q _ ↦ by rw [hzero_we q.1 q.2, mul_zero], add_zero] at hsplit
    exact hsplit
  refine ⟨fun hcomp ↦ ?_, fun hfull ↦ ?_⟩
  · ext q; by_cases hq : ∃ hp : q.1.1 < 3,
        0 < (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).σ ⟨q.1.1, hp⟩
    · exact (hpos_diag ⟨q, hq⟩).trans ((hmul_eq ⟨q, hq⟩).symm.trans (congrFun hcomp ⟨q, hq⟩))
    · change (((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
          globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ (Ae *ᵥ we)) q = be q
      rw [hzero_be q hq, hSproj, Matrix.mulVec_diagonal]
      split_ifs with hp hne
      · exact False.elim (hq ⟨hp, lt_of_le_of_ne ((localWeightedSVD_isUnitarySVD
          n₁ n₂ n₃ A_lat h φ R ξ Ψ q.2).nonneg ⟨q.1.1, hp⟩) (Ne.symm hne)⟩)
      · rw [zero_mul]
      · rw [zero_mul]
  · ext p; rw [hmul_eq p, ← hpos_diag p]; exact congrFun hfull p.1

end CoreMaterialSystem

section WeightedCoreSystem
variable (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
  (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
  (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
  {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (ξ : BlockMode)
  {Ψ : Matrix (Fin 6) (Fin 6) ℂ} (hΨ : Ψ.PosDef)
include hn₁ hn₂ hn₃ hR hΨ

/-- Weighted SVD factorization of the reduced velocity operator
`A_{ξ,h}^{(v)} = P_ξ * Σ_ξ * A_{ξ,h,e} * Σ_ξᴴ * P_ξᴴ`. -/
theorem reducedVelOp_eq_weightedSVD (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h =
      globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ * globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ *
        materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h *
        (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *
        (globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ := by
  rw [reducedVelOp_def,
    transformedDivMat_eq_weightedSVD n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ hΨ, materialCoreMat_def]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Forward core-system reduction: every solution of `A_{ξ,h}^{(v)} *ᵥ w = b` satisfies the
projected core system `(Σ_ξ.pinv * Σ_ξ) *ᵥ (A_{ξ,h,e} *ᵥ w_{ξ,e}) = b_{ξ,e}`, and
`P_ξᴴ *ᵥ b` lies in the range of `Σ_ξ`. -/
theorem coreSystem_of_reducedVelOp_mulVec
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (w b : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ)
    (hw : reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h *ᵥ w = b) :
    ((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
          globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ
        (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h *ᵥ
          coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w) = coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b ∧
    (globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ b ∈
      LinearMap.range (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).mulVecLin := by
  let P := globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ
  let S := globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ
  let Ae := materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h
  have hPP : Pᴴ * P = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (globalLeftSVD_mem_unitaryGroup n₁ n₂ n₃ A_lat h φ R ξ Ψ)
  have hEq : S *ᵥ (Ae *ᵥ coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w) = Pᴴ *ᵥ b := by
    have hPb := congrArg (Pᴴ *ᵥ ·) hw
    rw [reducedVelOp_eq_weightedSVD n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ hΨ C_h] at hPb
    change Pᴴ *ᵥ ((P * S * Ae * Sᴴ * Pᴴ) *ᵥ w) = Pᴴ *ᵥ b at hPb
    rw [Matrix.mulVec_mulVec] at hPb; simp only [Matrix.mul_assoc] at hPb
    rw [← Matrix.mul_assoc Pᴴ P, hPP, Matrix.one_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← coreUnknown_def] at hPb; exact hPb
  refine ⟨?_, ⟨Ae *ᵥ coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w, hEq⟩⟩
  have hS := congrArg (S.pinv *ᵥ ·) hEq
  rw [Matrix.mulVec_mulVec] at hS; rw [coreRhs_def]; exact hS

/-- Reverse core-system reconstruction: if `P_ξᴴ *ᵥ b` lies in the range of `Σ_ξ` and
`(Σ_ξ.pinv * Σ_ξ) *ᵥ (A_{ξ,h,e} *ᵥ w_{ξ,e}) = b_{ξ,e}`, then `A_{ξ,h}^{(v)} *ᵥ w = b`. -/
theorem reducedVelOp_mulVec_of_coreSystem
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (w b : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ)
    (hb_range : (globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ b ∈
      LinearMap.range (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).mulVecLin)
    (hcore : ((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
        globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ
      (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h *ᵥ
        coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w) = coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b) :
    reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h *ᵥ w = b := by
  let P := globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ
  let S := globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ
  let Ae := materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h
  have hPP : P * Pᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (globalLeftSVD_mem_unitaryGroup n₁ n₂ n₃ A_lat h φ R ξ Ψ)
  rcases hb_range with ⟨z, hz⟩
  rw [Matrix.mulVecLin_apply] at hz; change S *ᵥ z = Pᴴ *ᵥ b at hz
  have hS : S *ᵥ (Ae *ᵥ coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w) = Pᴴ *ᵥ b := by
    have h1 := congrArg (S *ᵥ ·) hcore
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc S S.pinv S, Matrix.mul_pinv_mul_self] at h1
    rw [h1, coreRhs_def]; change S *ᵥ (S.pinv *ᵥ (Pᴴ *ᵥ b)) = Pᴴ *ᵥ b
    rw [← hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self, hz]
  have hP : P *ᵥ (S *ᵥ (Ae *ᵥ coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w)) = b :=
    (congrArg (P *ᵥ ·) hS).trans (by rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec])
  rw [reducedVelOp_eq_weightedSVD n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ hΨ C_h]
  change (P * S * Ae * Sᴴ * Pᴴ) *ᵥ w = b
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← coreUnknown_def]
  exact hP

/-- Two-sided equivalence between `A_{ξ,h}^{(v)} *ᵥ w = b` and the projected core system. -/
theorem reducedVelOp_mulVec_iff_coreSystem
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (w b : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) :
    reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h *ᵥ w = b ↔
      (globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ b ∈
          LinearMap.range (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).mulVecLin ∧
        ((globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *
            globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) *ᵥ
          (materialCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h *ᵥ
            coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w) = coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b :=
  ⟨fun hw ↦
    ⟨(coreSystem_of_reducedVelOp_mulVec n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ hΨ C_h w b hw).2,
     (coreSystem_of_reducedVelOp_mulVec n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ hΨ C_h w b hw).1⟩,
   fun ⟨hr, hc⟩ ↦
     reducedVelOp_mulVec_of_coreSystem n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ hΨ C_h w b hr hc⟩

/-- Full-row-rank equivalence: when every local singular-value matrix has rank `3`,
`A_{ξ,h}^{(v)} *ᵥ w = b` is unconditionally equivalent to `compactCoreMat *ᵥ w_e⁺ = b_e⁺`. -/
theorem reducedVelOp_mulVec_iff_compactCoreSystem_of_pos
    (hpos : ∀ (m : ModeIdx n₁ n₂ n₃ R ξ) (i : Fin 3),
      0 < (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).σ i)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (w b : Fin 3 × ModeIdx n₁ n₂ n₃ R ξ → ℂ) :
    reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h *ᵥ w = b ↔
      compactCoreMat n₁ n₂ n₃ A_lat h φ R ξ Ψ C_h *ᵥ
          (fun p : PosSVIdx n₁ n₂ n₃ A_lat h φ R ξ Ψ ↦
            coreUnknown n₁ n₂ n₃ A_lat h φ R ξ Ψ w p.1) =
        (fun p : PosSVIdx n₁ n₂ n₃ A_lat h φ R ξ Ψ ↦ coreRhs n₁ n₂ n₃ A_lat h φ R ξ Ψ b p.1) := by
  have hmul_pinv : globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ *
      (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv = 1 := by
    rw [globalSigmaSVD_pinv, globalSigmaSVD_def, ← Matrix.blockDiagonal_mul,
      show (fun m ↦ localSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m *
          (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).pinvSigmaMatrix) = 1 by
        ext m i j; rw [localSigmaSVD_def, Matrix.UnitarySVD.sigmaMatrix_mul_pinvSigmaMatrix,
          Matrix.diagonal_apply, Pi.one_apply, Matrix.one_apply]
        simp [(hpos m i).ne'],
      Matrix.blockDiagonal_one]
  have hrange : (globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ b ∈
      LinearMap.range (globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).mulVecLin :=
    ⟨(globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ).pinv *ᵥ
        ((globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ *ᵥ b),
      by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmul_pinv, Matrix.one_mulVec]⟩
  rw [reducedVelOp_mulVec_iff_coreSystem n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ hΨ C_h w b,
    compactCoreSystem_iff]; simp [hrange]

end WeightedCoreSystem

private lemma cartDerivSymbol_two_witness (m : Grid3D 2 2 2) :
    cartDerivSymbol 2 2 2 1 (fun _ ↦ 1) ![Real.pi, 0, 0] 0 m ≠ 0 ∧
      cartDerivSymbol 2 2 2 1 (fun _ ↦ 1) ![Real.pi, 0, 0] 1 m = 0 ∧
      cartDerivSymbol 2 2 2 1 (fun _ ↦ 1) ![Real.pi, 0, 0] 2 m = 0 := by
  have hhd : bodyDiagLength (fun _ : Fin 3 ↦ (1 : ℝ)) = Real.sqrt 3 := by
    rw [bodyDiagLength_def]; norm_num
  have hrec (s : Fin 3) : reconCoeff (fun _ : Fin 3 ↦ (1 : ℝ)) s = Real.sqrt 3 / 4 := by
    rw [reconCoeff_def, hhd]; norm_num
  let α : ℝ := blochAngle1D 2 (![Real.pi, 0, 0] 0) m.2.2
  let β : ℝ := blochAngle1D 2 (![Real.pi, 0, 0] 1) m.2.1
  let γ : ℝ := blochAngle1D 2 (![Real.pi, 0, 0] 2) m.1
  have hα : α = Real.pi / 2 ∨ α = 3 * Real.pi / 2 := by
    have hm : (m.2.2 : ℕ) = 0 ∨ (m.2.2 : ℕ) = 1 := by omega
    rcases hm with hm | hm
    · left; simp only [α, blochAngle1D_def, Matrix.cons_val_zero, hm]; norm_num
    · right; simp only [α, blochAngle1D_def, Matrix.cons_val_zero, hm]; norm_num; ring
  have hβ : β = 0 ∨ β = Real.pi := by
    have hm : (m.2.1 : ℕ) = 0 ∨ (m.2.1 : ℕ) = 1 := by omega
    rcases hm with hm | hm
    · left; simp only [β, blochAngle1D_def, Matrix.cons_val_one, Matrix.cons_val_zero, hm]
      norm_num
    · right; simp only [β, blochAngle1D_def, Matrix.cons_val_one, Matrix.cons_val_zero, hm]
      norm_num
  have hγ : γ = 0 ∨ γ = Real.pi := by
    have hm : (m.1 : ℕ) = 0 ∨ (m.1 : ℕ) = 1 := by omega
    rcases hm with hm | hm
    · left; simp only [γ, blochAngle1D_def, Matrix.cons_val_two, hm]; norm_num
    · right; simp only [γ, blochAngle1D_def, Matrix.cons_val_two, hm]; norm_num
  have hsin_α : Real.sin α ≠ 0 := by
    rcases hα with h | h <;> rw [h]
    · simp
    · rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]; simp
  have hsin_β : Real.sin β = 0 := by rcases hβ with h | h <;> rw [h] <;> simp
  have hsin_γ : Real.sin γ = 0 := by rcases hγ with h | h <;> rw [h] <;> simp
  have hcos_β : Real.cos β ≠ 0 := by rcases hβ with h | h <;> rw [h] <;> simp
  have hcos_γ : Real.cos γ ≠ 0 := by rcases hγ with h | h <;> rw [h] <;> simp
  have hexp_pm (x y : ℝ) : Complex.exp (Complex.I * ((x + y : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) =
      2 * Complex.exp (Complex.I * (x : ℂ)) * Complex.cos (y : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, mul_comm Complex.I (y : ℂ),
      Complex.exp_mul_I, show -((y : ℂ) * Complex.I) = (-y : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hexp_sub (x y : ℝ) : Complex.exp (Complex.I * ((x + y : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) =
      2 * Complex.I * Complex.exp (Complex.I * (x : ℂ)) * Complex.sin (y : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, mul_comm Complex.I (y : ℂ),
      Complex.exp_mul_I, show -((y : ℂ) * Complex.I) = (-y : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hs0 : bodyDiagShiftSymbol 2 2 2 ![Real.pi, 0, 0] 0 m =
      Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) := by
    rw [bodyDiagShiftSymbol_def]
  have hs1 : bodyDiagShiftSymbol 2 2 2 ![Real.pi, 0, 0] 1 m =
      Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ)) := by
    rw [bodyDiagShiftSymbol_def]
  have hs2 : bodyDiagShiftSymbol 2 2 2 ![Real.pi, 0, 0] 2 m =
      Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) := by
    rw [bodyDiagShiftSymbol_def]
  have hs3 : bodyDiagShiftSymbol 2 2 2 ![Real.pi, 0, 0] 3 m =
      Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) := by
    rw [bodyDiagShiftSymbol_def]
  have hsqrt : (Real.sqrt 3 / 4 : ℝ) * (1 / Real.sqrt 3 : ℝ) = 1 / 4 := by
    have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs3_ne]
  have hsum0 : reconDerivSymbol 2 2 2 (fun _ ↦ 1) ![Real.pi, 0, 0] 0 m =
      (Complex.exp (Complex.I * (α : ℂ)) * Complex.cos (β : ℂ) * Complex.cos (γ : ℂ) - 1) := by
    rw [reconDerivSymbol_def]; dsimp only
    simp only [bodyDiagDiffSymbol_def, hrec, hhd, hs0, hs1, hs2, hs3]
    have h01 : Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ)) =
        2 * Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) * Complex.cos (γ : ℂ) := by
      simpa [add_assoc, add_sub_assoc] using hexp_pm (α + β) γ
    have h23 : Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) =
        2 * Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) * Complex.cos (γ : ℂ) := by
      simpa [add_assoc, sub_sub] using hexp_pm (α - β) γ
    have h0123 : Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) =
        2 * Complex.exp (Complex.I * (α : ℂ)) * Complex.cos (β : ℂ) := hexp_pm α β
    calc ((Real.sqrt 3 / 4 : ℝ) : ℂ) *
          (((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) - 1) +
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ)) - 1) +
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) - 1) +
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) - 1))
        = (((Real.sqrt 3 / 4 : ℝ) * (1 / Real.sqrt 3 : ℝ) : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ))) +
             (Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ))) - 4) := by
          push_cast; ring
      _ = (1 / 4 : ℂ) * (2 * (Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((α - β : ℝ) : ℂ))) * Complex.cos (γ : ℂ) - 4) := by
          rw [hsqrt, h01, h23]; push_cast; ring
      _ = (1 / 4 : ℂ) * (4 * Complex.exp (Complex.I * (α : ℂ)) *
            Complex.cos (β : ℂ) * Complex.cos (γ : ℂ) - 4) := by
          rw [h0123]; ring
      _ = Complex.exp (Complex.I * (α : ℂ)) * Complex.cos (β : ℂ) * Complex.cos (γ : ℂ) - 1 := by
          ring
  have hsum1 : reconDerivSymbol 2 2 2 (fun _ ↦ 1) ![Real.pi, 0, 0] 1 m = 0 := by
    rw [reconDerivSymbol_def]; dsimp only
    simp only [bodyDiagDiffSymbol_def, hrec, hhd, hs0, hs1, hs2, hs3]
    have h01 : Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ)) =
        2 * Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) * Complex.cos (γ : ℂ) := by
      simpa [add_assoc, add_sub_assoc] using hexp_pm (α + β) γ
    have h23 : Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) =
        2 * Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) * Complex.cos (γ : ℂ) := by
      simpa [add_assoc, sub_sub] using hexp_pm (α - β) γ
    calc ((Real.sqrt 3 / 4 : ℝ) : ℂ) *
          (((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) - 1) +
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ)) - 1) -
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) - 1) -
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) - 1))
        = ((Real.sqrt 3 / 4 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ))) -
             (Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)))) := by ring
      _ = ((Real.sqrt 3 / 4 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) *
            (2 * (Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((α - β : ℝ) : ℂ))) * Complex.cos (γ : ℂ)) := by
          rw [h01, h23]; ring
      _ = 0 := by rw [hexp_sub α β, ← Complex.ofReal_sin, hsin_β]; simp
  have hsum2 : reconDerivSymbol 2 2 2 (fun _ ↦ 1) ![Real.pi, 0, 0] 2 m = 0 := by
    rw [reconDerivSymbol_def]; dsimp only
    simp only [bodyDiagDiffSymbol_def, hrec, hhd, hs0, hs1, hs2, hs3]
    have h01 : Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ)) =
        2 * Complex.I * Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) * Complex.sin (γ : ℂ) := by
      simpa [add_assoc, add_sub_assoc] using hexp_sub (α + β) γ
    have h23 : Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) =
        2 * Complex.I * Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) * Complex.sin (γ : ℂ) := by
      simpa [add_assoc, sub_sub] using hexp_sub (α - β) γ
    calc ((Real.sqrt 3 / 4 : ℝ) : ℂ) *
          (((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) - 1) -
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ)) - 1) +
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) - 1) -
           ((1 / Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) - 1))
        = ((Real.sqrt 3 / 4 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ))) +
             (Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)))) := by ring
      _ = 0 := by rw [h01, h23, ← Complex.ofReal_sin, hsin_γ]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [cartDerivSymbol_one, hsum0]
    refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
    intro hzero
    have him := congr_arg Complex.im (sub_eq_zero.mp hzero)
    rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cos] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im] at him
    have hprod : Real.sin α * (Real.cos β * Real.cos γ) = 0 := by linarith
    exact mul_ne_zero hsin_α (mul_ne_zero hcos_β hcos_γ) hprod
  · rw [cartDerivSymbol_one, hsum1, mul_zero]
  · rw [cartDerivSymbol_one, hsum2, mul_zero]

/-- Unconditional joint-hypothesis non-vacuity witness for
`reducedVelOp_mulVec_iff_compactCoreSystem_of_pos` and `posDef_compactCoreMat` on a `2 × 2 × 2`
grid with `A_lat = 1`, `h = 1`, `φ = ![π, 0, 0]`, `R = canonicalRepSet 2 2 2`, `Ψ = 1`, and
`C_h = 1`. -/
theorem compactCoreSystem_nonvacuity :
    let h : Fin 3 → ℝ := fun _ ↦ 1
    let φ : Fin 3 → ℝ := ![Real.pi, 0, 0]
    let R : Finset (Grid3D 2 2 2) := canonicalRepSet 2 2 2
    let Ψ : Matrix (Fin 6) (Fin 6) ℂ := 1
    let C_h : Matrix (StressIdx 2 2 2) (StressIdx 2 2 2) ℂ := 1
    IsQuotientRepSet R ∧ Ψ.PosDef ∧ C_h.PosDef ∧
      (∀ (ξ : BlockMode) (m : ModeIdx 2 2 2 R ξ) (i : Fin 3),
        0 < (localWeightedSVD 2 2 2 1 h φ R ξ Ψ m).σ i) ∧
      (∀ ξ : BlockMode, (compactCoreMat 2 2 2 1 h φ R ξ Ψ C_h).PosDef) ∧
      (∀ (ξ : BlockMode) (w b : Fin 3 × ModeIdx 2 2 2 R ξ → ℂ),
        reducedVelOp 2 2 2 1 h φ R ξ C_h *ᵥ w = b ↔
          compactCoreMat 2 2 2 1 h φ R ξ Ψ C_h *ᵥ
              (fun p : PosSVIdx 2 2 2 1 h φ R ξ Ψ ↦
                coreUnknown 2 2 2 1 h φ R ξ Ψ w p.1) =
            (fun p : PosSVIdx 2 2 2 1 h φ R ξ Ψ ↦
              coreRhs 2 2 2 1 h φ R ξ Ψ b p.1)) := by
  intro h φ R Ψ C_h
  have he2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have hR : IsQuotientRepSet R := isQuotientRepSet_canonicalRepSet 2 2 2 he2 he2 he2
  have hΨ : Ψ.PosDef := Matrix.PosDef.one
  have hC : C_h.PosDef := Matrix.PosDef.one
  have hpos : ∀ (ξ : BlockMode) (m : ModeIdx 2 2 2 R ξ) (i : Fin 3),
      0 < (localWeightedSVD 2 2 2 1 h φ R ξ Ψ m).σ i := by
    intro ξ m i
    obtain ⟨h0, h1, h2⟩ := cartDerivSymbol_two_witness (modeToGrid m)
    have h1' : cartDerivSymbol 2 2 2 1 h φ 1 (modeToGrid m) = 0 := h1
    have h2' : cartDerivSymbol 2 2 2 1 h φ 2 (modeToGrid m) = 0 := h2
    set η₀ := cartDerivSymbol 2 2 2 1 h φ 0 (modeToGrid m)
    have hBBH : localSymbolBlock 2 2 2 1 h φ R ξ m *
        (localSymbolBlock 2 2 2 1 h φ R ξ m)ᴴ =
        (η₀ * star η₀) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext u v; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp only [Matrix.conjTranspose_apply, localSymbolBlock_apply, Fin.sum_univ_six,
        voigtDivEntry_def, h1', h2']
      fin_cases u <;> fin_cases v <;> simp <;> rfl
    have hunit : IsUnit (localSymbolBlock 2 2 2 1 h φ R ξ m *
        (localSymbolBlock 2 2 2 1 h φ R ξ m)ᴴ) := by
      rw [hBBH, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
        Fintype.card_fin]
      exact (pow_ne_zero 3 (mul_ne_zero h0 (star_ne_zero.mpr h0))).isUnit
    have hrank : (localSymbolBlock 2 2 2 1 h φ R ξ m * weightInvSqrt Ψ).rank = 3 := by
      rw [show Ψ = 1 from rfl, weightInvSqrt_one, Matrix.mul_one]
      simpa [Fintype.card_fin] using
        (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card
          (localSymbolBlock 2 2 2 1 h φ R ξ m)).mp hunit
    have hlt : (i : ℕ) < (localSymbolBlock 2 2 2 1 h φ R ξ m * weightInvSqrt Ψ).rank := by
      rw [hrank]; exact i.isLt
    exact (localWeightedSVD_isUnitarySVD 2 2 2 1 h φ R ξ Ψ m).sigma_pos_iff_lt_rank i |>.mpr hlt
  exact ⟨hR, hΨ, hC, hpos, fun ξ ↦ posDef_compactCoreMat 2 2 2 he2 he2 1 h φ hR ξ hΨ hC,
    fun ξ w b ↦ reducedVelOp_mulVec_iff_compactCoreSystem_of_pos 2 2 2 he2 he2 he2 1 h φ hR ξ
      hΨ (hpos ξ) C_h w b⟩

end Papers.arxiv_2606_03599
