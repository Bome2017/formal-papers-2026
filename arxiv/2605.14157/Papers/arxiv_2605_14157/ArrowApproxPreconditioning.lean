module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14157.ArrowDiagRayleigh
public import Papers.arxiv_2605_14157.ArrowPrincipalAngle

/-!
# Approximate Block-Diagonal Preconditioning for Unregularized Block-Arrow Systems

Formalization of Section 5.1.2 (Assumption 1, Lemma 5, and Theorem 10 repaired) of Susanne
Bradley and Chen Greif (`arXiv:2605.14157v2`), verified under standard Lean axioms:

1. **Normalized operators and principal-angle parameter**: `approxQ₀`, `approxB₁`, `approxB₂`,
   and `approxTau` (`\tilde{\tau}`), together with positive definiteness
   `posDef_approxArrowDiagPrecond₁`, congruence
   `approxDiagSqrtPrecond_mul_inv_mul_unregArrowMatrix`, and similarity
   `approxDiagSqrtPrecond_mul_precond_inv_mul_unregArrowMatrix`.
2. **Block spectral and singular-value bounds (Lemma 5, `bg_arxiv_R.tex:1803-1806`)**:
   `posDef_approxQ₀`, `hasFullRowRank_approxB₁`, `hasFullRowRank_approxB₂`,
   `eigenvalues_approxQ₀_mem_Icc`, `alpha₀_le_minEig_approxQ₀`, `maxEig_approxQ₀_le_beta₀`,
   `singularValues_approxB₁_mem_Icc`, and `singularValues_approxB₂_mem_Icc`.
3. **Repaired spectral enclosure (Theorem 10, `bg_arxiv_R.tex:1824-1836`, replacing `α₁` by
   `β₀` in the positive upper endpoint and dropping the unnecessary disjoint-range assumption)**:
   `eigenvalue_approxArrowDiagPrecond₁_inv_mul_unregArrowMatrix_mem`,
   `spectrum_complex_approxArrowDiagPrecond₁_inv_mul_unregArrowMatrix`, and the joint
   non-degenerate witness `thm10_nondegenerate_witness`.

## Main definitions

- `approxQ₀` (`approxQ₀_def`), `approxB₁` (`approxB₁_def`), `approxB₂` (`approxB₂_def`),
  `approxTau` (`approxTau_def`).

## Main results

- `approxTau_nonneg`, `approxTau_pos`.
- `posDef_approxArrowDiagPrecond₁`, `approxDiagSqrtPrecond_mul_inv_mul_unregArrowMatrix`,
  `approxDiagSqrtPrecond_mul_precond_inv_mul_unregArrowMatrix`.
- `posDef_approxQ₀`, `hasFullRowRank_approxB₁`, `hasFullRowRank_approxB₂`,
  `eigenvalues_approxQ₀_mem_Icc`, `alpha₀_le_minEig_approxQ₀`, `maxEig_approxQ₀_le_beta₀`,
  `singularValues_approxB₁_mem_Icc`, `singularValues_approxB₂_mem_Icc`.
- `eigenvalue_approxArrowDiagPrecond₁_inv_mul_unregArrowMatrix_mem`,
  `spectrum_complex_approxArrowDiagPrecond₁_inv_mul_unregArrowMatrix`,
  `thm10_nondegenerate_witness`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 5.1.2
  (lines 1751–1837): Assumption 1 (`\label{thm:spec_equiv_unreg}`), Lemma 5 (lines 1803–1806),
  and Theorem 10 (lines 1824–1836, repaired with `β₀` in place of `α₁` in the positive upper
  endpoint).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### 1. Normalized Blocks and Principal-Angle Parameter -/

section ApproximateDefs

/-- Symmetrically preconditioned leading block $\tilde{Q}_0 = \tilde{A}_1^{-1/2} A_1
\tilde{A}_1^{-1/2}$ (`bg_arxiv_R.tex:1791-1796`). -/
noncomputable def approxQ₀ {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ tildeA₁ : Matrix n₁ n₁ ℝ) : Matrix n₁ n₁ ℝ :=
  (CFC.sqrt tildeA₁)⁻¹ * A₁ * (CFC.sqrt tildeA₁)⁻¹

theorem approxQ₀_def {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ tildeA₁ : Matrix n₁ n₁ ℝ) :
    approxQ₀ A₁ tildeA₁ = (CFC.sqrt tildeA₁)⁻¹ * A₁ * (CFC.sqrt tildeA₁)⁻¹ := by
  rfl

/-- Symmetrically preconditioned first coupling block $\tilde{B}_1 = \tilde{S}_1^{-1/2} B_1
\tilde{A}_1^{-1/2}$ (`bg_arxiv_R.tex:1792-1797`). -/
noncomputable def approxB₁ {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₁ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    Matrix n₂ n₁ ℝ :=
  (CFC.sqrt tildeS₁)⁻¹ * B₁ * (CFC.sqrt tildeA₁)⁻¹

theorem approxB₁_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₁ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    approxB₁ tildeA₁ tildeS₁ B₁ = (CFC.sqrt tildeS₁)⁻¹ * B₁ * (CFC.sqrt tildeA₁)⁻¹ := by
  rfl

/-- Symmetrically preconditioned second coupling block $\tilde{B}_2 = \tilde{S}_2^{-1/2} B_2
\tilde{A}_1^{-1/2}$ (`bg_arxiv_R.tex:1793-1798`). -/
noncomputable def approxB₂ {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₃]
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₂ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix n₃ n₁ ℝ :=
  (CFC.sqrt tildeS₂)⁻¹ * B₂ * (CFC.sqrt tildeA₁)⁻¹

theorem approxB₂_def {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₃]
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₂ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    approxB₂ tildeA₁ tildeS₂ B₂ = (CFC.sqrt tildeS₂)⁻¹ * B₂ * (CFC.sqrt tildeA₁)⁻¹ := by
  rfl

/-- Principal-angle parameter $\tilde{\tau} = (1 - \cos \tilde{\theta}_{\min})
\min(\sqrt{\alpha_0 \alpha_1}, \sqrt{\alpha_0 \alpha_2})$ (`bg_arxiv_R.tex:1833`). -/
noncomputable def approxTau {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₁ : Matrix n₂ n₂ ℝ) (tildeS₂ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) (α₀ α₁ α₂ : ℝ) : ℝ :=
  (1 - Real.cos (minPrincipalAngle
    (LinearMap.range (approxB₁ tildeA₁ tildeS₁ B₁)ᵀ.mulVecLin)
    (LinearMap.range (approxB₂ tildeA₁ tildeS₂ B₂)ᵀ.mulVecLin))) *
    min (Real.sqrt (α₀ * α₁)) (Real.sqrt (α₀ * α₂))

theorem approxTau_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₁ : Matrix n₂ n₂ ℝ) (tildeS₂ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) (α₀ α₁ α₂ : ℝ) :
    approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂ =
      (1 - Real.cos (minPrincipalAngle
        (LinearMap.range (approxB₁ tildeA₁ tildeS₁ B₁)ᵀ.mulVecLin)
        (LinearMap.range (approxB₂ tildeA₁ tildeS₂ B₂)ᵀ.mulVecLin))) *
        min (Real.sqrt (α₀ * α₁)) (Real.sqrt (α₀ * α₂)) := by
  rfl

theorem approxTau_nonneg {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₁ : Matrix n₂ n₂ ℝ) (tildeS₂ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) (α₀ α₁ α₂ : ℝ) :
    0 ≤ approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂ := by
  rw [approxTau_def, cos_minPrincipalAngle]
  exact mul_nonneg (sub_nonneg.mpr (minPrincipalAngleCos_le_one _ _))
    (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end ApproximateDefs

/-! ### 2. Preconditioner Positivity, Split Congruence, and Similarity -/

section PreconditionerSimilarity

/-- Positive definiteness of the approximate block-diagonal preconditioner
$\tilde{\mathcal{P}}_{D,1}^a = \mathrm{diag}(\tilde{A}_1, \tilde{S}_1, \tilde{S}_2)$. -/
theorem posDef_approxArrowDiagPrecond₁ {n₁ n₂ n₃ : Type*}
    [Finite n₁] [Finite n₂] [Finite n₃]
    {tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    (htildeA₁ : tildeA₁.PosDef) (htildeS₁ : tildeS₁.PosDef) (htildeS₂ : tildeS₂.PosDef) :
    (approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂).PosDef := by
  rw [approxArrowDiagPrecond₁_def]
  exact posDef_blockDiag₃ htildeA₁ htildeS₁ htildeS₂

/-- Split-preconditioned conjugation identity (`bg_arxiv_R.tex:1790-1800`):
$(\tilde{\mathcal{P}}_{D,1}^a)^{-1/2} \mathcal{A}_0 (\tilde{\mathcal{P}}_{D,1}^a)^{-1/2}$
equals `unregArrowMatrix (approxQ₀ A₁ tildeA₁) (approxB₁ ...) (approxB₂ ...)`. -/
theorem approxDiagSqrtPrecond_mul_inv_mul_unregArrowMatrix {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) {tildeA₁ : Matrix n₁ n₁ ℝ}
    {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (htildeA₁ : tildeA₁.PosDef) (htildeS₁ : tildeS₁.PosDef) (htildeS₂ : tildeS₂.PosDef) :
    blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt *
        unregArrowMatrix A₁ B₁ B₂ *
        blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt =
      unregArrowMatrix (approxQ₀ A₁ tildeA₁) (approxB₁ tildeA₁ tildeS₁ B₁)
        (approxB₂ tildeA₁ tildeS₂ B₂) := by
  let R₀ := htildeA₁.invSqrt
  let R₁ := htildeS₁.invSqrt
  let R₂ := htildeS₂.invSqrt
  have hQ₀ : approxQ₀ A₁ tildeA₁ = R₀ * A₁ * R₀ := by
    rw [approxQ₀_def, ← htildeA₁.invSqrt_def]
  have hB₁ : approxB₁ tildeA₁ tildeS₁ B₁ = R₁ * B₁ * R₀ := by
    rw [approxB₁_def, ← htildeS₁.invSqrt_def, ← htildeA₁.invSqrt_def]
  have hB₂ : approxB₂ tildeA₁ tildeS₂ B₂ = R₂ * B₂ * R₀ := by
    rw [approxB₂_def, ← htildeS₂.invSqrt_def, ← htildeA₁.invSqrt_def]
  have hR₀t : R₀ᵀ = R₀ := htildeA₁.isSymm_invSqrt.eq
  have hR₁t : R₁ᵀ = R₁ := htildeS₁.isSymm_invSqrt.eq
  have hR₂t : R₂ᵀ = R₂ := htildeS₂.isSymm_invSqrt.eq
  have hB₁t : (approxB₁ tildeA₁ tildeS₁ B₁)ᵀ = R₀ * B₁ᵀ * R₁ := by
    rw [hB₁, transpose_mul, transpose_mul, hR₀t, hR₁t, ← Matrix.mul_assoc]
  have hB₂t : (approxB₂ tildeA₁ tildeS₂ B₂)ᵀ = R₀ * B₂ᵀ * R₂ := by
    rw [hB₂, transpose_mul, transpose_mul, hR₀t, hR₂t, ← Matrix.mul_assoc]
  change blockDiag₃ R₀ R₁ R₂ * unregArrowMatrix A₁ B₁ B₂ * blockDiag₃ R₀ R₁ R₂ = _
  rw [blockDiag₃_def, unregArrowMatrix_def, unregArrowMatrix_def, arrowMatrix_def, arrowMatrix_def]
  simp only [Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    neg_zero]
  rw [Matrix.fromBlocks3_ext_iff]
  exact ⟨hQ₀.symm, hB₁t.symm, hB₂t.symm, hB₁.symm, rfl, rfl, hB₂.symm, rfl, rfl⟩

/-- Similarity identity intertwining the left-preconditioned operator
$(\tilde{\mathcal{P}}_{D,1}^a)^{-1} \mathcal{A}_0$ with the symmetric split-preconditioned
unregularized block-arrow matrix. -/
theorem approxDiagSqrtPrecond_mul_precond_inv_mul_unregArrowMatrix {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) {tildeA₁ : Matrix n₁ n₁ ℝ}
    {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (htildeA₁ : tildeA₁.PosDef) (htildeS₁ : tildeS₁.PosDef) (htildeS₂ : tildeS₂.PosDef) :
    blockDiag₃ (CFC.sqrt tildeA₁) (CFC.sqrt tildeS₁) (CFC.sqrt tildeS₂) *
        ((approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) =
      unregArrowMatrix (approxQ₀ A₁ tildeA₁) (approxB₁ tildeA₁ tildeS₁ B₁)
        (approxB₂ tildeA₁ tildeS₂ B₂) *
        blockDiag₃ (CFC.sqrt tildeA₁) (CFC.sqrt tildeS₁) (CFC.sqrt tildeS₂) := by
  let S_D := blockDiag₃ (CFC.sqrt tildeA₁) (CFC.sqrt tildeS₁) (CFC.sqrt tildeS₂)
  let R_D := blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt
  have hSR : S_D * R_D = 1 := by
    rw [show S_D * R_D = blockDiag₃ (CFC.sqrt tildeA₁) (CFC.sqrt tildeS₁) (CFC.sqrt tildeS₂) *
      blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt from rfl,
      blockDiag₃_mul, htildeA₁.sqrt_mul_invSqrt, htildeS₁.sqrt_mul_invSqrt,
      htildeS₂.sqrt_mul_invSqrt, blockDiag₃_one]
  have hRS : R_D * S_D = 1 := by
    rw [show R_D * S_D = blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt *
      blockDiag₃ (CFC.sqrt tildeA₁) (CFC.sqrt tildeS₁) (CFC.sqrt tildeS₂) from rfl,
      blockDiag₃_mul, htildeA₁.invSqrt_mul_sqrt, htildeS₁.invSqrt_mul_sqrt,
      htildeS₂.invSqrt_mul_sqrt, blockDiag₃_one]
  have hRR : R_D * R_D = (approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ := by
    let _ := htildeA₁.isUnit.invertible
    let _ := htildeS₁.isUnit.invertible
    let _ := htildeS₂.isUnit.invertible
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂ * (R_D * R_D)
        = blockDiag₃ (tildeA₁ * (htildeA₁.invSqrt * htildeA₁.invSqrt))
            (tildeS₁ * (htildeS₁.invSqrt * htildeS₁.invSqrt))
            (tildeS₂ * (htildeS₂.invSqrt * htildeS₂.invSqrt)) := by
          rw [approxArrowDiagPrecond₁_def]
          change blockDiag₃ tildeA₁ tildeS₁ tildeS₂ *
            (blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt *
              blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt) = _
          rw [blockDiag₃_mul, blockDiag₃_mul]
      _ = 1 := by
          rw [htildeA₁.invSqrt_mul_invSqrt, htildeS₁.invSqrt_mul_invSqrt,
            htildeS₂.invSqrt_mul_invSqrt, mul_inv_of_invertible, mul_inv_of_invertible,
            mul_inv_of_invertible, blockDiag₃_one]
  have hRAR : R_D * unregArrowMatrix A₁ B₁ B₂ * R_D =
      unregArrowMatrix (approxQ₀ A₁ tildeA₁) (approxB₁ tildeA₁ tildeS₁ B₁)
        (approxB₂ tildeA₁ tildeS₂ B₂) :=
    approxDiagSqrtPrecond_mul_inv_mul_unregArrowMatrix A₁ B₁ B₂ htildeA₁ htildeS₁ htildeS₂
  calc S_D * ((approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ *
          unregArrowMatrix A₁ B₁ B₂)
      = S_D * ((R_D * R_D) * unregArrowMatrix A₁ B₁ B₂) := by rw [← hRR]
    _ = (S_D * R_D) * (R_D * unregArrowMatrix A₁ B₁ B₂ * 1) := by
        simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = (R_D * unregArrowMatrix A₁ B₁ B₂ * R_D) * S_D := by
        rw [← hRS, hSR, Matrix.one_mul, ← Matrix.mul_assoc]
    _ = unregArrowMatrix (approxQ₀ A₁ tildeA₁) (approxB₁ tildeA₁ tildeS₁ B₁)
          (approxB₂ tildeA₁ tildeS₂ B₂) * S_D := by rw [hRAR]

end PreconditionerSimilarity

/-! ### 3. Lemma 5: Spectral and Singular-Value Bounds for Split Blocks -/

section Lemma5

private lemma spectrum_invSqrt_mul_mul_invSqrt_eq {m : Type*} [Fintype m] [DecidableEq m]
    {P A : Matrix m m ℝ} (hP : P.PosDef) :
    spectrum ℝ (hP.invSqrt * A * hP.invSqrt) = spectrum ℝ (P⁻¹ * A) := by
  have hchar : (hP.invSqrt * A * hP.invSqrt).charpoly = (P⁻¹ * A).charpoly := by
    rw [Matrix.charpoly_mul_comm (hP.invSqrt * A) hP.invSqrt, ← Matrix.mul_assoc,
      hP.invSqrt_mul_invSqrt]
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]

private lemma loewner_Icc_of_isHermitian_spectrum {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) {α β : ℝ}
    (hspec : ∀ μ ∈ spectrum ℝ M, μ ∈ Set.Icc α β) :
    α • (1 : Matrix m m ℝ) ≤ M ∧ M ≤ β • (1 : Matrix m m ℝ) := by
  rcases isEmpty_or_nonempty m with hemp | hne
  · have h0 : ∀ X : Matrix m m ℝ, X = 0 := fun X ↦ by
      ext i j; exact False.elim (hemp.false i)
    rw [Matrix.le_iff, h0 (M - α • 1), Matrix.le_iff, h0 (β • 1 - M)]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  · have : Nonempty m := hne
    have hlo : α ≤ minEig hM := by
      obtain ⟨k, hk⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
      rw [minEig_eq_minEigenvalue, ← hk]
      exact (hspec _ (hM.eigenvalues_mem_spectrum_real k)).1
    have hhi : maxEig hM ≤ β := by
      obtain ⟨k, hk⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
      rw [maxEig_eq_maxEigenvalue, ← hk]
      exact (hspec _ (hM.eigenvalues_mem_spectrum_real k)).2
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all α)), fun x ↦ ?_⟩
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg]
      exact (mul_le_mul_of_nonneg_right hlo (dotProduct_self_nonneg_real x)).trans
        (minEig_mul_dotProduct_le hM x)
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all β)).sub hM, fun x ↦ ?_⟩
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg]
      exact (dotProduct_le_maxEig_mul hM x).trans
        (mul_le_mul_of_nonneg_right hhi (dotProduct_self_nonneg_real x))

private lemma loewner_conj_of_loewner {m n : Type*} [Fintype m]
    {X Y : Matrix m m ℝ} (U : Matrix n m ℝ) (hXY : X ≤ Y) :
    U * X * Uᵀ ≤ U * Y * Uᵀ := by
  rw [Matrix.le_iff]
  have hsub : U * Y * Uᵀ - U * X * Uᵀ = U * (Y - X) * Uᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact (Matrix.le_iff.mp hXY).mul_mul_conjTranspose_same U

private lemma loewner_smul_le_smul {m : Type*}
    {X Y : Matrix m m ℝ} {c : ℝ} (hc : 0 ≤ c) (hXY : X ≤ Y) :
    c • X ≤ c • Y := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hXY).smul hc

private lemma loewner_sandwich_of_spectrum_Icc {m : Type*} [Fintype m] [DecidableEq m]
    {P A : Matrix m m ℝ} (hP : P.PosDef) (hA : A.IsSymm) {α β : ℝ}
    (hspec : ∀ μ ∈ spectrum ℝ (P⁻¹ * A), μ ∈ Set.Icc α β) :
    α • P ≤ A ∧ A ≤ β • P := by
  let M := hP.invSqrt * A * hP.invSqrt
  have hM : M.IsHermitian := hP.isSymm_invSqrt_mul_mul_invSqrt hA
  have hspecM : ∀ μ ∈ spectrum ℝ M, μ ∈ Set.Icc α β := fun μ hμ ↦
    hspec μ ((spectrum_invSqrt_mul_mul_invSqrt_eq hP) ▸ hμ)
  obtain ⟨hlo, hhi⟩ := loewner_Icc_of_isHermitian_spectrum hM hspecM
  let S := CFC.sqrt P
  have hSR : S * hP.invSqrt = 1 := hP.sqrt_mul_invSqrt
  have hRS : hP.invSqrt * S = 1 := hP.invSqrt_mul_sqrt
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hSMS : S * M * S = A := by
    calc S * (hP.invSqrt * A * hP.invSqrt) * S
        = (S * hP.invSqrt) * A * (hP.invSqrt * S) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hSR, hRS, Matrix.one_mul, Matrix.mul_one]
  have hS_symm : Sᵀ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hS_smul : ∀ c : ℝ, S * (c • (1 : Matrix m m ℝ)) * S = c • P := fun c ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS]
  have h1 := loewner_conj_of_loewner S hlo
  have h2 := loewner_conj_of_loewner S hhi
  rw [hS_symm, hS_smul, hSMS] at h1 h2
  exact ⟨h1, h2⟩

private lemma inv_smul_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]

private lemma loewner_approxB_mul_transpose {n₁ m : Type*} [Fintype n₁] [Fintype m]
    [DecidableEq n₁] [DecidableEq m]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS : Matrix m m ℝ} {B : Matrix m n₁ ℝ}
    {α₀ β₀ α β : ℝ} (hA₁ : A₁.PosDef) (htildeA₁ : tildeA₁.PosDef) (htildeS : tildeS.PosDef)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hspec₀ : ∀ μ ∈ spectrum ℝ (tildeA₁⁻¹ * A₁), μ ∈ Set.Icc α₀ β₀)
    (hspecS : ∀ μ ∈ spectrum ℝ (tildeS⁻¹ * (B * A₁⁻¹ * Bᵀ)), μ ∈ Set.Icc α β) :
    let tildeB := (CFC.sqrt tildeS)⁻¹ * B * (CFC.sqrt tildeA₁)⁻¹
    (α₀ * α) • (1 : Matrix m m ℝ) ≤ tildeB * tildeBᵀ ∧
      tildeB * tildeBᵀ ≤ (β₀ * β) • (1 : Matrix m m ℝ) := by
  obtain ⟨hA_lo, hA_hi⟩ :=
    loewner_sandwich_of_spectrum_Icc htildeA₁ hA₁.isHermitian.isSymm hspec₀
  have hinv_hi : A₁⁻¹ ≤ α₀⁻¹ • tildeA₁⁻¹ := by
    rw [← inv_smul_posDef htildeA₁ hα₀.ne']
    exact (htildeA₁.smul hα₀).inv_le_inv hA_lo
  have hinv_lo : β₀⁻¹ • tildeA₁⁻¹ ≤ A₁⁻¹ := by
    rw [← inv_smul_posDef htildeA₁ hβ₀.ne']
    exact hA₁.inv_le_inv hA_hi
  have hB_hi : B * A₁⁻¹ * Bᵀ ≤ α₀⁻¹ • (B * tildeA₁⁻¹ * Bᵀ) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using loewner_conj_of_loewner B hinv_hi
  have hB_lo : β₀⁻¹ • (B * tildeA₁⁻¹ * Bᵀ) ≤ B * A₁⁻¹ * Bᵀ := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using loewner_conj_of_loewner B hinv_lo
  have hB_lo' : α₀ • (B * A₁⁻¹ * Bᵀ) ≤ B * tildeA₁⁻¹ * Bᵀ := by
    simpa only [smul_smul, mul_inv_cancel₀ hα₀.ne', one_smul] using
      loewner_smul_le_smul hα₀.le hB_hi
  have hB_hi' : B * tildeA₁⁻¹ * Bᵀ ≤ β₀ • (B * A₁⁻¹ * Bᵀ) := by
    simpa only [smul_smul, mul_inv_cancel₀ hβ₀.ne', one_smul] using
      loewner_smul_le_smul hβ₀.le hB_lo
  have hS_symm : (B * A₁⁻¹ * Bᵀ).IsSymm :=
    (hA₁.inv.posSemidef.mul_mul_conjTranspose_same B).isHermitian.isSymm
  obtain ⟨hS_lo, hS_hi⟩ := loewner_sandwich_of_spectrum_Icc htildeS hS_symm hspecS
  have hmid_lo : (α₀ * α) • tildeS ≤ B * tildeA₁⁻¹ * Bᵀ := by
    rw [mul_smul]
    exact (loewner_smul_le_smul hα₀.le hS_lo).trans hB_lo'
  have hmid_hi : B * tildeA₁⁻¹ * Bᵀ ≤ (β₀ * β) • tildeS := by
    rw [mul_smul]
    exact hB_hi'.trans (loewner_smul_le_smul hβ₀.le hS_hi)
  have hconj_lo := loewner_conj_of_loewner htildeS.invSqrt hmid_lo
  have hconj_hi := loewner_conj_of_loewner htildeS.invSqrt hmid_hi
  have hS_scale :
      ∀ c : ℝ, htildeS.invSqrt * (c • tildeS) * htildeS.invSqrtᵀ = c • 1 := fun c ↦ by
    rw [htildeS.isSymm_invSqrt.eq, Matrix.mul_smul, Matrix.smul_mul,
      htildeS.invSqrt_mul_self_mul_invSqrt]
  have hBBt_eq : htildeS.invSqrt * (B * tildeA₁⁻¹ * Bᵀ) * htildeS.invSqrtᵀ =
      ((CFC.sqrt tildeS)⁻¹ * B * (CFC.sqrt tildeA₁)⁻¹) *
        ((CFC.sqrt tildeS)⁻¹ * B * (CFC.sqrt tildeA₁)⁻¹)ᵀ := by
    rw [← htildeS.invSqrt_def, ← htildeA₁.invSqrt_def, transpose_mul, transpose_mul,
      htildeA₁.isSymm_invSqrt.eq, htildeS.isSymm_invSqrt.eq, ← htildeA₁.invSqrt_mul_invSqrt]
    simp only [Matrix.mul_assoc]
  rw [hS_scale, hBBt_eq] at hconj_lo hconj_hi
  exact ⟨hconj_lo, hconj_hi⟩

private lemma eigenvalues_mem_Icc_of_loewner_one {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) {a b : ℝ}
    (hlo : a • (1 : Matrix m m ℝ) ≤ M) (hhi : M ≤ b • (1 : Matrix m m ℝ)) (k : m) :
    a ≤ hM.eigenvalues k ∧ hM.eigenvalues k ≤ b := by
  set y : m → ℝ := ⇑(hM.eigenvectorBasis k)
  have hy1 : y ⬝ᵥ y = 1 := by
    have hinner : ⟪hM.eigenvectorBasis k, hM.eigenvectorBasis k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
    exact hinner
  have hMy : y ⬝ᵥ (M *ᵥ y) = hM.eigenvalues k := by
    have hmul : M *ᵥ y = hM.eigenvalues k • y := hM.mulVec_eigenvectorBasis k
    rw [hmul, dotProduct_smul, smul_eq_mul, hy1, mul_one]
  have h1 := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg y
  have h2 := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg y
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hy1, mul_one, hMy, sub_nonneg] at h1 h2
  exact ⟨h1, h2⟩

private lemma singularValues_of_loewner_one {n₁ m : Type*} [Fintype n₁] [Fintype m]
    [DecidableEq m] [Nonempty m] (B : Matrix m n₁ ℝ) (hBB : (B * Bᵀ).IsHermitian)
    {a b : ℝ} (hlo : a • (1 : Matrix m m ℝ) ≤ B * Bᵀ)
    (hhi : B * Bᵀ ≤ b • (1 : Matrix m m ℝ)) :
    Real.sqrt a ≤ minRowSingularValue B ∧ maxRowSingularValue B ≤ Real.sqrt b ∧
      ∀ k : m, Real.sqrt a ≤ Real.sqrt (hBB.eigenvalues k) ∧
        Real.sqrt (hBB.eigenvalues k) ≤ Real.sqrt b := by
  have hall := fun k ↦ eigenvalues_mem_Icc_of_loewner_one hBB hlo hhi k
  have hBB' := (Matrix.posSemidef_transpose_mul_self Bᵀ).isHermitian
  have hcongr : hBB'.eigenvalues = hBB.eigenvalues :=
    eigenvalues_congr (by rw [transpose_transpose] : Bᵀᵀ * Bᵀ = B * Bᵀ) hBB' hBB
  obtain ⟨kmin, hkmin⟩ := hBB'.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨kmax, hkmax⟩ := hBB'.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hmin_le : a ≤ minEig hBB' := by
    rw [minEig_eq_minEigenvalue, ← hkmin, hcongr]
    exact (hall kmin).1
  have hmax_le : maxEig hBB' ≤ b := by
    rw [maxEig_eq_maxEigenvalue, ← hkmax, hcongr]
    exact (hall kmax).2
  refine ⟨?_, ?_, fun k ↦ ⟨Real.sqrt_le_sqrt (hall k).1, Real.sqrt_le_sqrt (hall k).2⟩⟩
  · rw [minRowSingularValue_def]; exact Real.sqrt_le_sqrt hmin_le
  · rw [maxRowSingularValue_def]; exact Real.sqrt_le_sqrt hmax_le

/-- Positive definiteness of $\tilde{Q}_0 = \tilde{A}_1^{-1/2} A_1 \tilde{A}_1^{-1/2}$. -/
theorem posDef_approxQ₀ {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) (htildeA₁ : tildeA₁.PosDef) :
    (approxQ₀ A₁ tildeA₁).PosDef := by
  rw [approxQ₀_def, ← htildeA₁.invSqrt_def]
  exact htildeA₁.posDef_invSqrt_mul_mul_invSqrt hA₁

/-- Full row rank of $\tilde{B}_1 = \tilde{S}_1^{-1/2} B_1 \tilde{A}_1^{-1/2}$. -/
theorem hasFullRowRank_approxB₁ {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    {tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {B₁ : Matrix n₂ n₁ ℝ}
    (htildeA₁ : tildeA₁.PosDef) (htildeS₁ : tildeS₁.PosDef) (hB₁ : B₁.HasFullRowRank) :
    (approxB₁ tildeA₁ tildeS₁ B₁).HasFullRowRank := by
  rw [approxB₁_def, ← htildeS₁.invSqrt_def, ← htildeA₁.invSqrt_def]
  exact (hB₁.mul_left_of_isUnit htildeS₁.isUnit_invSqrt).mul_right_of_isUnit
    htildeA₁.isUnit_invSqrt

/-- Full row rank of $\tilde{B}_2 = \tilde{S}_2^{-1/2} B_2 \tilde{A}_1^{-1/2}$. -/
theorem hasFullRowRank_approxB₂ {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₃]
    {tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (htildeA₁ : tildeA₁.PosDef) (htildeS₂ : tildeS₂.PosDef) (hB₂ : B₂.HasFullRowRank) :
    (approxB₂ tildeA₁ tildeS₂ B₂).HasFullRowRank := by
  rw [approxB₂_def, ← htildeS₂.invSqrt_def, ← htildeA₁.invSqrt_def]
  exact (hB₂.mul_left_of_isUnit htildeS₂.isUnit_invSqrt).mul_right_of_isUnit
    htildeA₁.isUnit_invSqrt

/-- **Lemma 5 (part 1, `bg_arxiv_R.tex:1803-1806`)**: under `SpecEquivAssump`, the real
spectrum and every eigenvalue of $\tilde{Q}_0$ lie in $[\alpha_0, \beta_0]$. -/
theorem eigenvalues_approxQ₀_mem_Icc {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}
    (hA₁ : A₁.PosDef)
    (hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂)
    (hQ₀ : (approxQ₀ A₁ tildeA₁).IsHermitian :=
      (posDef_approxQ₀ hA₁ hSpec.posDef_tildeA₁).isHermitian) :
    (∀ μ ∈ spectrum ℝ (approxQ₀ A₁ tildeA₁), μ ∈ Set.Icc α₀ β₀) ∧
      ∀ k : n₁, hQ₀.eigenvalues k ∈ Set.Icc α₀ β₀ := by
  have hspec : ∀ μ ∈ spectrum ℝ (approxQ₀ A₁ tildeA₁), μ ∈ Set.Icc α₀ β₀ := by
    intro μ hμ
    rw [approxQ₀_def, ← hSpec.posDef_tildeA₁.invSqrt_def,
      spectrum_invSqrt_mul_mul_invSqrt_eq hSpec.posDef_tildeA₁] at hμ
    exact hSpec.spec_Q₀ μ hμ
  exact ⟨hspec, fun k ↦ hspec _ (hQ₀.eigenvalues_mem_spectrum_real k)⟩

/-- Lower extremal bound $\alpha_0 \le \lambda_{\min}(\tilde{Q}_0)$ from Lemma 5. -/
theorem alpha₀_le_minEig_approxQ₀ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}
    (hA₁ : A₁.PosDef)
    (hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂)
    (hQ₀ : (approxQ₀ A₁ tildeA₁).IsHermitian :=
      (posDef_approxQ₀ hA₁ hSpec.posDef_tildeA₁).isHermitian) :
    α₀ ≤ minEig hQ₀ := by
  obtain ⟨k, hk⟩ := hQ₀.isLeast_range_eigenvalues_minEigenvalue.1
  rw [minEig_eq_minEigenvalue, ← hk]
  exact ((eigenvalues_approxQ₀_mem_Icc hA₁ hSpec hQ₀).2 k).1

/-- Upper extremal bound $\lambda_{\max}(\tilde{Q}_0) \le \beta_0$ from Lemma 5. -/
theorem maxEig_approxQ₀_le_beta₀ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}
    (hA₁ : A₁.PosDef)
    (hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂)
    (hQ₀ : (approxQ₀ A₁ tildeA₁).IsHermitian :=
      (posDef_approxQ₀ hA₁ hSpec.posDef_tildeA₁).isHermitian) :
    maxEig hQ₀ ≤ β₀ := by
  obtain ⟨k, hk⟩ := hQ₀.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [maxEig_eq_maxEigenvalue, ← hk]
  exact ((eigenvalues_approxQ₀_mem_Icc hA₁ hSpec hQ₀).2 k).2

/-- **Lemma 5 (part 2, `bg_arxiv_R.tex:1804-1806`)**: under `SpecEquivAssump`, the row singular
values of $\tilde{B}_1 = \tilde{S}_1^{-1/2} B_1 \tilde{A}_1^{-1/2}$ lie in
$[\sqrt{\alpha_0 \alpha_1}, \sqrt{\beta_0 \beta_1}]$. -/
theorem singularValues_approxB₁_mem_Icc {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}
    (hA₁ : A₁.PosDef)
    (hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂)
    (hBB₁ : (approxB₁ tildeA₁ tildeS₁ B₁ * (approxB₁ tildeA₁ tildeS₁ B₁)ᵀ).IsHermitian :=
      (posSemidef_self_mul_conjTranspose _).isHermitian) :
    Real.sqrt (α₀ * α₁) ≤ minRowSingularValue (approxB₁ tildeA₁ tildeS₁ B₁) ∧
      maxRowSingularValue (approxB₁ tildeA₁ tildeS₁ B₁) ≤ Real.sqrt (β₀ * β₁) ∧
      ∀ k : n₂, Real.sqrt (α₀ * α₁) ≤ Real.sqrt (hBB₁.eigenvalues k) ∧
        Real.sqrt (hBB₁.eigenvalues k) ≤ Real.sqrt (β₀ * β₁) := by
  obtain ⟨hlo, hhi⟩ := loewner_approxB_mul_transpose hA₁ hSpec.posDef_tildeA₁ hSpec.posDef_tildeS₁
    hSpec.α₀_pos (lt_of_lt_of_le zero_lt_one hSpec.one_le_β₀) hSpec.spec_Q₀ hSpec.spec_Q₁
  exact singularValues_of_loewner_one (approxB₁ tildeA₁ tildeS₁ B₁) hBB₁ hlo hhi

/-- **Lemma 5 (part 3, `bg_arxiv_R.tex:1805-1806`)**: under `SpecEquivAssump`, the row singular
values of $\tilde{B}_2 = \tilde{S}_2^{-1/2} B_2 \tilde{A}_1^{-1/2}$ lie in
$[\sqrt{\alpha_0 \alpha_2}, \sqrt{\beta_0 \beta_2}]$. -/
theorem singularValues_approxB₂_mem_Icc {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₃]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}
    (hA₁ : A₁.PosDef)
    (hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂)
    (hBB₂ : (approxB₂ tildeA₁ tildeS₂ B₂ * (approxB₂ tildeA₁ tildeS₂ B₂)ᵀ).IsHermitian :=
      (posSemidef_self_mul_conjTranspose _).isHermitian) :
    Real.sqrt (α₀ * α₂) ≤ minRowSingularValue (approxB₂ tildeA₁ tildeS₂ B₂) ∧
      maxRowSingularValue (approxB₂ tildeA₁ tildeS₂ B₂) ≤ Real.sqrt (β₀ * β₂) ∧
      ∀ k : n₃, Real.sqrt (α₀ * α₂) ≤ Real.sqrt (hBB₂.eigenvalues k) ∧
        Real.sqrt (hBB₂.eigenvalues k) ≤ Real.sqrt (β₀ * β₂) := by
  obtain ⟨hlo, hhi⟩ := loewner_approxB_mul_transpose hA₁ hSpec.posDef_tildeA₁ hSpec.posDef_tildeS₂
    hSpec.α₀_pos (lt_of_lt_of_le zero_lt_one hSpec.one_le_β₀) hSpec.spec_Q₀ hSpec.spec_Q₂
  exact singularValues_of_loewner_one (approxB₂ tildeA₁ tildeS₂ B₂) hBB₂ hlo hhi

end Lemma5

/-! ### 4. Theorem 10 (Repaired): Spectral Enclosure for
$(\tilde{\mathcal{P}}_{D,1}^a)^{-1} \mathcal{A}_0$ -/

section Theorem10Repaired

private lemma exists_eigenvalue_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0)
    (heig : M *ᵥ v = μ • v) : ∃ k : n, hM.eigenvalues k = μ := by
  have hmem := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩))
  rw [show M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val by
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using hM.roots_charpoly_eq_eigenvalues,
    Multiset.mem_map] at hmem
  obtain ⟨k, _, hk⟩ := hmem
  exact ⟨k, hk⟩

private lemma range_transpose_ne_bot_of_hasFullRowRank {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    LinearMap.range Bᵀ.mulVecLin ≠ ⊥ := by
  classical
  intro hbot
  let i₀ : m := Classical.arbitrary m
  have hm : Bᵀ *ᵥ Pi.single i₀ (1 : ℝ) = 0 := by
    have hmem : Bᵀ *ᵥ Pi.single i₀ (1 : ℝ) ∈ LinearMap.range Bᵀ.mulVecLin :=
      ⟨Pi.single i₀ 1, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  have h1 := congr_fun ((hasFullRowRank_iff_transpose_mulVec_zero.mp hB) _ hm) i₀
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

private lemma disjoint_range_approxB_iff {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    (htildeA₁ : tildeA₁.PosDef) (htildeS₁ : tildeS₁.PosDef) (htildeS₂ : tildeS₂.PosDef)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    LinearMap.range (approxB₁ tildeA₁ tildeS₁ B₁)ᵀ.mulVecLin ⊓
      LinearMap.range (approxB₂ tildeA₁ tildeS₂ B₂)ᵀ.mulVecLin = ⊥ ↔
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
  have hB₁t : (approxB₁ tildeA₁ tildeS₁ B₁)ᵀ =
      htildeA₁.invSqrt * B₁ᵀ * htildeS₁.invSqrt := by
    rw [approxB₁_def, ← htildeS₁.invSqrt_def, ← htildeA₁.invSqrt_def, transpose_mul,
      transpose_mul, htildeA₁.isSymm_invSqrt.eq, htildeS₁.isSymm_invSqrt.eq, ← Matrix.mul_assoc]
  have hB₂t : (approxB₂ tildeA₁ tildeS₂ B₂)ᵀ =
      htildeA₁.invSqrt * B₂ᵀ * htildeS₂.invSqrt := by
    rw [approxB₂_def, ← htildeS₂.invSqrt_def, ← htildeA₁.invSqrt_def, transpose_mul,
      transpose_mul, htildeA₁.isSymm_invSqrt.eq, htildeS₂.isSymm_invSqrt.eq, ← Matrix.mul_assoc]
  constructor
  · intro hbot
    rw [Submodule.eq_bot_iff]
    rintro w ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    have hz1 : (approxB₁ tildeA₁ tildeS₁ B₁)ᵀ *ᵥ (CFC.sqrt tildeS₁ *ᵥ y₁) =
        htildeA₁.invSqrt *ᵥ w := by
      rw [hB₁t, mulVec_mulVec, Matrix.mul_assoc, htildeS₁.invSqrt_mul_sqrt, Matrix.mul_one,
        ← mulVec_mulVec]
      exact congrArg (htildeA₁.invSqrt *ᵥ ·) hy₁
    have hz2 : (approxB₂ tildeA₁ tildeS₂ B₂)ᵀ *ᵥ (CFC.sqrt tildeS₂ *ᵥ y₂) =
        htildeA₁.invSqrt *ᵥ w := by
      rw [hB₂t, mulVec_mulVec, Matrix.mul_assoc, htildeS₂.invSqrt_mul_sqrt, Matrix.mul_one,
        ← mulVec_mulVec]
      exact congrArg (htildeA₁.invSqrt *ᵥ ·) hy₂
    have hmem : htildeA₁.invSqrt *ᵥ w ∈
        LinearMap.range (approxB₁ tildeA₁ tildeS₁ B₁)ᵀ.mulVecLin ⊓
          LinearMap.range (approxB₂ tildeA₁ tildeS₂ B₂)ᵀ.mulVecLin :=
      ⟨⟨CFC.sqrt tildeS₁ *ᵥ y₁, hz1⟩, ⟨CFC.sqrt tildeS₂ *ᵥ y₂, hz2⟩⟩
    rw [hbot, Submodule.mem_bot] at hmem
    calc w = (CFC.sqrt tildeA₁ * htildeA₁.invSqrt) *ᵥ w := by
          rw [htildeA₁.sqrt_mul_invSqrt, one_mulVec]
      _ = CFC.sqrt tildeA₁ *ᵥ (htildeA₁.invSqrt *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmem, mulVec_zero]
  · intro hbot
    rw [Submodule.eq_bot_iff]
    rintro z ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    have hw1 : B₁ᵀ *ᵥ (htildeS₁.invSqrt *ᵥ y₁) = CFC.sqrt tildeA₁ *ᵥ z := by
      rw [← hy₁]
      change B₁ᵀ *ᵥ (htildeS₁.invSqrt *ᵥ y₁) =
        CFC.sqrt tildeA₁ *ᵥ ((approxB₁ tildeA₁ tildeS₁ B₁)ᵀ *ᵥ y₁)
      rw [hB₁t, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        htildeA₁.sqrt_mul_invSqrt, Matrix.one_mul]
    have hw2 : B₂ᵀ *ᵥ (htildeS₂.invSqrt *ᵥ y₂) = CFC.sqrt tildeA₁ *ᵥ z := by
      rw [← hy₂]
      change B₂ᵀ *ᵥ (htildeS₂.invSqrt *ᵥ y₂) =
        CFC.sqrt tildeA₁ *ᵥ ((approxB₂ tildeA₁ tildeS₂ B₂)ᵀ *ᵥ y₂)
      rw [hB₂t, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        htildeA₁.sqrt_mul_invSqrt, Matrix.one_mul]
    have hmem : CFC.sqrt tildeA₁ *ᵥ z ∈
        LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin :=
      ⟨⟨htildeS₁.invSqrt *ᵥ y₁, hw1⟩, ⟨htildeS₂.invSqrt *ᵥ y₂, hw2⟩⟩
    rw [hbot, Submodule.mem_bot] at hmem
    calc z = (htildeA₁.invSqrt * CFC.sqrt tildeA₁) *ᵥ z := by
          rw [htildeA₁.invSqrt_mul_sqrt, one_mulVec]
      _ = htildeA₁.invSqrt *ᵥ (CFC.sqrt tildeA₁ *ᵥ z) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmem, mulVec_zero]

private lemma sub_sqrt_le_sub_sqrt {x₁ x₂ s₁ s₂ : ℝ}
    (hx : x₁ ≤ x₂) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    x₁ - Real.sqrt (x₁ ^ 2 + 4 * s₂) ≤ x₂ - Real.sqrt (x₂ ^ 2 + 4 * s₁) := by
  set r₁ := Real.sqrt (x₁ ^ 2 + 4 * s₁)
  set r₂ := Real.sqrt (x₂ ^ 2 + 4 * s₁)
  have hs_le : r₁ ≤ Real.sqrt (x₁ ^ 2 + 4 * s₂) := Real.sqrt_le_sqrt (by linarith)
  have hr₁_sq : r₁ ^ 2 = x₁ ^ 2 + 4 * s₁ := Real.sq_sqrt (by linarith [sq_nonneg x₁])
  have hr₂_sq : r₂ ^ 2 = x₂ ^ 2 + 4 * s₁ := Real.sq_sqrt (by linarith [sq_nonneg x₂])
  have hx₁_le : x₁ ≤ r₁ := Real.le_sqrt_of_sq_le (by linarith)
  have hx₂_le : x₂ ≤ r₂ := Real.le_sqrt_of_sq_le (by linarith)
  have hr_diff : r₂ - r₁ ≤ x₂ - x₁ := by
    by_cases hr : r₂ ≤ r₁
    · linarith
    · have hr_lt : r₁ < r₂ := lt_of_not_ge hr
      have hr_pos : 0 < r₂ + r₁ := by linarith [Real.sqrt_nonneg (x₁ ^ 2 + 4 * s₁)]
      have hsq_eq : (r₂ - r₁) * (r₂ + r₁) = (x₂ - x₁) * (x₂ + x₁) := by
        linear_combination hr₂_sq - hr₁_sq
      have hmul : (r₂ - r₁) * (r₂ + r₁) ≤ (x₂ - x₁) * (r₂ + r₁) := by
        rw [hsq_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hx)
      exact le_of_mul_le_mul_right hmul hr_pos
  linarith

private lemma dotProduct_mulVec_le_of_mul_transpose_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (B : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hBBt : B * Bᵀ ≤ c • (1 : Matrix m m ℝ)) (x : n → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  have hBt : ∀ y : m → ℝ, (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) ≤ Real.sqrt c ^ 2 * (y ⬝ᵥ y) := fun y ↦ by
    rw [Real.sq_sqrt hc]
    have hle := (Matrix.le_iff.mp hBBt).dotProduct_mulVec_nonneg y
    have hquad : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
      rw [dotProduct_transpose_mulVec_comm B (Bᵀ *ᵥ y) y, mulVec_mulVec]
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hle
    rwa [hquad]
  set y : m → ℝ := B *ᵥ x
  have hcs := abs_dotProduct_transpose_le (Real.sqrt_nonneg c) hBt x y
  have hdot : x ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ y := dotProduct_transpose_mulVec_comm B x y
  rw [hdot] at hcs
  have hy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg_real y
  have hle_sqrt : y ⬝ᵥ y ≤ Real.sqrt c * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) :=
    (le_abs_self _).trans hcs
  by_cases hy0 : y ⬝ᵥ y = 0
  · rw [hy0]; exact mul_nonneg hc (dotProduct_self_nonneg_real x)
  · have hy_pos : 0 < y ⬝ᵥ y := lt_of_le_of_ne hy_nn (Ne.symm hy0)
    have hsy_pos : 0 < Real.sqrt (y ⬝ᵥ y) := Real.sqrt_pos.mpr hy_pos
    have hmul : Real.sqrt (y ⬝ᵥ y) * Real.sqrt (y ⬝ᵥ y) ≤
        (Real.sqrt c * Real.sqrt (x ⬝ᵥ x)) * Real.sqrt (y ⬝ᵥ y) := by
      rwa [Real.mul_self_sqrt hy_nn]
    have h1 : Real.sqrt (y ⬝ᵥ y) ≤ Real.sqrt c * Real.sqrt (x ⬝ᵥ x) :=
      le_of_mul_le_mul_right hmul hsy_pos
    have h2 : Real.sqrt (y ⬝ᵥ y) ^ 2 ≤ (Real.sqrt c * Real.sqrt (x ⬝ᵥ x)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hy_nn, mul_pow, Real.sq_sqrt hc,
      Real.sq_sqrt (dotProduct_self_nonneg_real x)] at h2

/-- Strict positivity $0 < \tilde{\tau}$ under full row rank of $B_1, B_2$, disjoint ranges of
$B_1^T, B_2^T$, and positive spectral lower bounds $\alpha_0, \alpha_1, \alpha_2 > 0$. -/
theorem approxTau_pos {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂] [Nonempty n₃]
    {tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (htildeA₁ : tildeA₁.PosDef) (htildeS₁ : tildeS₁.PosDef) (htildeS₂ : tildeS₂.PosDef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    {α₀ α₁ α₂ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    0 < approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂ := by
  have htildeB₁ := hasFullRowRank_approxB₁ htildeA₁ htildeS₁ hB₁
  have htildeB₂ := hasFullRowRank_approxB₂ htildeA₁ htildeS₂ hB₂
  have hdisj_tilde := (disjoint_range_approxB_iff htildeA₁ htildeS₁ htildeS₂ B₁ B₂).mpr hdisj
  rw [approxTau_def, cos_minPrincipalAngle]
  exact mul_pos
    (sub_pos.mpr (minPrincipalAngleCos_lt_one_of_disjoint
      (range_transpose_ne_bot_of_hasFullRowRank htildeB₁)
      (range_transpose_ne_bot_of_hasFullRowRank htildeB₂) hdisj_tilde))
    (lt_min (Real.sqrt_pos.mpr (mul_pos hα₀ hα₁)) (Real.sqrt_pos.mpr (mul_pos hα₀ hα₂)))

/-- **Theorem 10 (repaired, `bg_arxiv_R.tex:1824-1836`, Case-1 fix `α₁ → β₀`)**: under
$A_1 \succ 0$, full row rank of $B_1, B_2$, and `SpecEquivAssump` (without requiring
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$), every real eigenvalue $\mu$ of
$(\tilde{\mathcal{P}}_{D,1}^a)^{-1} \mathcal{A}_0$ lies in
$[(\alpha_0 - \sqrt{\alpha_0^2 + 4(\beta_0\beta_1 + \beta_0\beta_2)})/2,
 (\beta_0 - \sqrt{\beta_0^2 + 4\tilde{\tau}^2})/2] \cup
 [\alpha_0, (\beta_0 + \sqrt{\beta_0^2 + 4(\beta_0\beta_1 + \beta_0\beta_2)})/2]$. -/
theorem eigenvalue_approxArrowDiagPrecond₁_inv_mul_unregArrowMatrix_mem
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : ((approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ *
      unregArrowMatrix A₁ B₁ B₂) *ᵥ v = μ • v) :
    μ ∈ Set.Icc ((α₀ - Real.sqrt (α₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂))) / 2)
        ((β₀ - Real.sqrt (β₀ ^ 2 +
          4 * (approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂) ^ 2)) / 2) ∪
      Set.Icc α₀ ((β₀ + Real.sqrt (β₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂))) / 2) := by
  have htildeA₁ := hSpec.posDef_tildeA₁
  have htildeS₁ := hSpec.posDef_tildeS₁
  have htildeS₂ := hSpec.posDef_tildeS₂
  let tildeQ₀ := approxQ₀ A₁ tildeA₁
  let tildeB₁ := approxB₁ tildeA₁ tildeS₁ B₁
  let tildeB₂ := approxB₂ tildeA₁ tildeS₂ B₂
  have htildeQ₀ : tildeQ₀.PosDef := posDef_approxQ₀ hA₁ htildeA₁
  have htildeB₁ : tildeB₁.HasFullRowRank := hasFullRowRank_approxB₁ htildeA₁ htildeS₁ hB₁
  have htildeB₂ : tildeB₂.HasFullRowRank := hasFullRowRank_approxB₂ htildeA₁ htildeS₂ hB₂
  have htildeM : (unregArrowMatrix tildeQ₀ tildeB₁ tildeB₂).IsHermitian := by
    rw [unregArrowMatrix_def]
    exact isHermitian_arrowMatrix htildeQ₀.isHermitian isHermitian_zero isHermitian_zero
      tildeB₁ tildeB₂
  let S_D := blockDiag₃ (CFC.sqrt tildeA₁) (CFC.sqrt tildeS₁) (CFC.sqrt tildeS₂)
  let R_D := blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt
  have hRS : R_D * S_D = 1 := by
    rw [show R_D * S_D = blockDiag₃ htildeA₁.invSqrt htildeS₁.invSqrt htildeS₂.invSqrt *
      blockDiag₃ (CFC.sqrt tildeA₁) (CFC.sqrt tildeS₁) (CFC.sqrt tildeS₂) from rfl,
      blockDiag₃_mul, htildeA₁.invSqrt_mul_sqrt, htildeS₁.invSqrt_mul_sqrt,
      htildeS₂.invSqrt_mul_sqrt, blockDiag₃_one]
  have hsim := approxDiagSqrtPrecond_mul_precond_inv_mul_unregArrowMatrix A₁ B₁ B₂
    htildeA₁ htildeS₁ htildeS₂
  let u : (n₁ ⊕ n₂) ⊕ n₃ → ℝ := S_D *ᵥ v
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv <| by
    calc v = (R_D * S_D) *ᵥ v := by rw [hRS, one_mulVec]
      _ = R_D *ᵥ u := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hu0, mulVec_zero]
  have heig_u : unregArrowMatrix tildeQ₀ tildeB₁ tildeB₂ *ᵥ u = μ • u := by
    calc unregArrowMatrix tildeQ₀ tildeB₁ tildeB₂ *ᵥ (S_D *ᵥ v)
        = (unregArrowMatrix tildeQ₀ tildeB₁ tildeB₂ * S_D) *ᵥ v := mulVec_mulVec _ _ _
      _ = (S_D * ((approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ *
            unregArrowMatrix A₁ B₁ B₂)) *ᵥ v := by rw [← hsim]
      _ = S_D *ᵥ (((approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ *
            unregArrowMatrix A₁ B₁ B₂) *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = μ • (S_D *ᵥ v) := by rw [heig, mulVec_smul]
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le zero_lt_one hSpec.one_le_β₀
  have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le zero_lt_one hSpec.one_le_β₁
  have hβ₂_pos : 0 < β₂ := lt_of_lt_of_le zero_lt_one hSpec.one_le_β₂
  by_cases hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥
  · have hdisj_tilde : LinearMap.range tildeB₁ᵀ.mulVecLin ⊓
        LinearMap.range tildeB₂ᵀ.mulVecLin = ⊥ :=
      (disjoint_range_approxB_iff htildeA₁ htildeS₁ htildeS₂ B₁ B₂).mpr hdisj
    obtain ⟨k, hk⟩ := exists_eigenvalue_of_mulVec htildeM hu_ne heig_u
    have hmem := eigenvalues_unregArrowMatrix_mem_Icc_union htildeQ₀ htildeB₁ htildeB₂
      hdisj_tilde htildeM k
    rw [hk] at hmem
    set μ₁min := minEig htildeQ₀.isHermitian
    set μ₁max := maxEig htildeQ₀.isHermitian
    set σ₁max := maxRowSingularValue tildeB₁
    set σ₂max := maxRowSingularValue tildeB₂
    set τ := arrowTau tildeB₁ tildeB₂
    have hα₀_le : α₀ ≤ μ₁min := alpha₀_le_minEig_approxQ₀ hA₁ hSpec htildeQ₀.isHermitian
    have hβ₀_ge : μ₁max ≤ β₀ := maxEig_approxQ₀_le_beta₀ hA₁ hSpec htildeQ₀.isHermitian
    have hμ₁max_nn : 0 ≤ μ₁max :=
      (hSpec.α₀_pos.le.trans hα₀_le).trans (minEig_le_maxEig htildeQ₀.isHermitian)
    obtain ⟨hσ₁min_ge, hσ₁max_le, _⟩ := singularValues_approxB₁_mem_Icc hA₁ hSpec
    obtain ⟨hσ₂min_ge, hσ₂max_le, _⟩ := singularValues_approxB₂_mem_Icc hA₁ hSpec
    have hσ₁_sq : σ₁max ^ 2 ≤ β₀ * β₁ := by
      have hsq := pow_le_pow_left₀ (maxRowSingularValue_nonneg _) hσ₁max_le 2
      rwa [Real.sq_sqrt (mul_pos hβ₀_pos hβ₁_pos).le] at hsq
    have hσ₂_sq : σ₂max ^ 2 ≤ β₀ * β₂ := by
      have hsq := pow_le_pow_left₀ (maxRowSingularValue_nonneg _) hσ₂max_le 2
      rwa [Real.sq_sqrt (mul_pos hβ₀_pos hβ₂_pos).le] at hsq
    have hs_le : σ₁max ^ 2 + σ₂max ^ 2 ≤ β₀ * β₁ + β₀ * β₂ := by linarith
    have hs_nn : 0 ≤ σ₁max ^ 2 + σ₂max ^ 2 := by positivity
    have hlo_left : (α₀ - Real.sqrt (α₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂))) / 2 ≤
        (μ₁min - Real.sqrt (μ₁min ^ 2 + 4 * (σ₁max ^ 2 + σ₂max ^ 2))) / 2 :=
      div_le_div_of_nonneg_right (sub_sqrt_le_sub_sqrt hα₀_le hs_nn hs_le) (by norm_num)
    have htau_le : approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂ ≤ τ := by
      dsimp only [τ]
      rw [approxTau_def, arrowTau_def]
      refine mul_le_mul_of_nonneg_left ?_ ?_
      · exact le_min ((min_le_left _ _).trans hσ₁min_ge) ((min_le_right _ _).trans hσ₂min_ge)
      · rw [cos_minPrincipalAngle]; exact sub_nonneg.mpr (minPrincipalAngleCos_le_one _ _)
    have htau_sq : approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂ ^ 2 ≤ τ ^ 2 :=
      pow_le_pow_left₀ (approxTau_nonneg _ _ _ _ _ _ _ _) htau_le 2
    have hhi_left : (μ₁max - Real.sqrt (μ₁max ^ 2 + 4 * τ ^ 2)) / 2 ≤
        (β₀ - Real.sqrt (β₀ ^ 2 +
          4 * (approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂) ^ 2)) / 2 :=
      div_le_div_of_nonneg_right
        (sub_sqrt_le_sub_sqrt hβ₀_ge (sq_nonneg _) htau_sq) (by norm_num)
    have hhi_right : (μ₁max + Real.sqrt (μ₁max ^ 2 + 4 * (σ₁max ^ 2 + σ₂max ^ 2))) / 2 ≤
        (β₀ + Real.sqrt (β₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂))) / 2 := by
      have hμ_sq : μ₁max ^ 2 ≤ β₀ ^ 2 := pow_le_pow_left₀ hμ₁max_nn hβ₀_ge 2
      have hsqrt_le : Real.sqrt (μ₁max ^ 2 + 4 * (σ₁max ^ 2 + σ₂max ^ 2)) ≤
          Real.sqrt (β₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂)) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hlo_left.trans h1, h2.trans hhi_left⟩
    · exact Or.inr ⟨hα₀_le.trans h1, h2.trans hhi_right⟩
  · have hnot_disj : LinearMap.range tildeB₁ᵀ.mulVecLin ⊓
        LinearMap.range tildeB₂ᵀ.mulVecLin ≠ ⊥ :=
      mt (disjoint_range_approxB_iff htildeA₁ htildeS₁ htildeS₂ B₁ B₂).mp hdisj
    have hcos1 : Real.cos (minPrincipalAngle (LinearMap.range tildeB₁ᵀ.mulVecLin)
        (LinearMap.range tildeB₂ᵀ.mulVecLin)) = 1 := by
      rw [cos_minPrincipalAngle, minPrincipalAngleCos_eq_one_of_ne_bot hnot_disj]
    have htau0 : approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂ = 0 := by
      rw [approxTau_def, hcos1, sub_self, zero_mul]
    have hup0 : (β₀ - Real.sqrt (β₀ ^ 2 +
        4 * (approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂) ^ 2)) / 2 = 0 := by
      rw [htau0, zero_pow (by decide), mul_zero, add_zero, Real.sqrt_sq hβ₀_pos.le,
        sub_self, zero_div]
    by_cases hμ0 : μ = 0
    · have hα₀_le : α₀ ≤ Real.sqrt (α₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂)) :=
        Real.le_sqrt_of_sq_le (by linarith [mul_pos hβ₀_pos hβ₁_pos, mul_pos hβ₀_pos hβ₂_pos])
      exact Or.inl ⟨by linarith, by rw [hup0, hμ0]⟩
    · set x : n₁ → ℝ := u ∘ Sum.inl ∘ Sum.inl
      set y : n₂ → ℝ := u ∘ Sum.inl ∘ Sum.inr
      set z : n₃ → ℝ := u ∘ Sum.inr
      have h_eq : unregArrowMatrix tildeQ₀ tildeB₁ tildeB₂ *ᵥ Matrix.vec3 x y z =
          μ • Matrix.vec3 x y z := by
        dsimp only [x, y, z]; rw [← eq_vec3 u]; exact heig_u
      rw [unregArrowMatrix_def, arrowMatrix_def, Matrix.fromBlocks3_mulVec_vec3,
        Matrix.vec3_smul, Matrix.vec3_ext_iff] at h_eq
      simp only [neg_zero, zero_mulVec, add_zero] at h_eq
      rcases h_eq with ⟨h1, h2, h3⟩
      have hy_eq : y = μ⁻¹ • (tildeB₁ *ᵥ x) := by
        calc y = μ⁻¹ • (μ • y) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
          _ = μ⁻¹ • (tildeB₁ *ᵥ x) := by rw [← h2]
      have hz_eq : z = μ⁻¹ • (tildeB₂ *ᵥ x) := by
        calc z = μ⁻¹ • (μ • z) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
          _ = μ⁻¹ • (tildeB₂ *ᵥ x) := by rw [← h3]
      have hx : x ≠ 0 := fun hx0 ↦ hu_ne <| by
        have hy0 : y = 0 := by rw [hy_eq, hx0, mulVec_zero, smul_zero]
        have hz0 : z = 0 := by rw [hz_eq, hx0, mulVec_zero, smul_zero]
        rw [eq_vec3 u]
        change Matrix.vec3 x y z = 0
        rw [hx0, hy0, hz0, Matrix.vec3_zero]
      have ha_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
      have hdot1 : x ⬝ᵥ (tildeB₁ᵀ *ᵥ y) = μ⁻¹ * ((tildeB₁ *ᵥ x) ⬝ᵥ (tildeB₁ *ᵥ x)) := by
        rw [hy_eq, mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec_comm]
      have hdot2 : x ⬝ᵥ (tildeB₂ᵀ *ᵥ z) = μ⁻¹ * ((tildeB₂ *ᵥ x) ⬝ᵥ (tildeB₂ *ᵥ x)) := by
        rw [hz_eq, mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec_comm]
      have hdot_eq : x ⬝ᵥ (tildeQ₀ *ᵥ x) + μ⁻¹ * ((tildeB₁ *ᵥ x) ⬝ᵥ (tildeB₁ *ᵥ x) +
          (tildeB₂ *ᵥ x) ⬝ᵥ (tildeB₂ *ᵥ x)) = μ * (x ⬝ᵥ x) := by
        have h := congrArg (x ⬝ᵥ ·) h1
        rw [dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot1, hdot2] at h
        linarith
      have hq_lo : α₀ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (tildeQ₀ *ᵥ x) :=
        (mul_le_mul_of_nonneg_right (alpha₀_le_minEig_approxQ₀ hA₁ hSpec htildeQ₀.isHermitian)
          ha_pos.le).trans (minEig_mul_dotProduct_le htildeQ₀.isHermitian x)
      have hq_hi : x ⬝ᵥ (tildeQ₀ *ᵥ x) ≤ β₀ * (x ⬝ᵥ x) :=
        (dotProduct_le_maxEig_mul htildeQ₀.isHermitian x).trans
          (mul_le_mul_of_nonneg_right (maxEig_approxQ₀_le_beta₀ hA₁ hSpec htildeQ₀.isHermitian)
            ha_pos.le)
      obtain ⟨_, hB₁_hi⟩ := loewner_approxB_mul_transpose hA₁ htildeA₁ htildeS₁
        hSpec.α₀_pos hβ₀_pos hSpec.spec_Q₀ hSpec.spec_Q₁
      obtain ⟨_, hB₂_hi⟩ := loewner_approxB_mul_transpose hA₁ htildeA₁ htildeS₂
        hSpec.α₀_pos hβ₀_pos hSpec.spec_Q₀ hSpec.spec_Q₂
      have hb1_le : (tildeB₁ *ᵥ x) ⬝ᵥ (tildeB₁ *ᵥ x) ≤ (β₀ * β₁) * (x ⬝ᵥ x) :=
        dotProduct_mulVec_le_of_mul_transpose_le tildeB₁
          (mul_pos hβ₀_pos hβ₁_pos).le hB₁_hi x
      have hb2_le : (tildeB₂ *ᵥ x) ⬝ᵥ (tildeB₂ *ᵥ x) ≤ (β₀ * β₂) * (x ⬝ᵥ x) :=
        dotProduct_mulVec_le_of_mul_transpose_le tildeB₂
          (mul_pos hβ₀_pos hβ₂_pos).le hB₂_hi x
      rcases lt_or_gt_of_ne hμ0 with hμ_neg | hμ_pos
      · have hinv_neg : μ⁻¹ < 0 := inv_lt_zero.mpr hμ_neg
        have hsum_le : (tildeB₁ *ᵥ x) ⬝ᵥ (tildeB₁ *ᵥ x) + (tildeB₂ *ᵥ x) ⬝ᵥ (tildeB₂ *ᵥ x) ≤
            (β₀ * β₁ + β₀ * β₂) * (x ⬝ᵥ x) := by linarith
        have hprod_ge : μ⁻¹ * ((β₀ * β₁ + β₀ * β₂) * (x ⬝ᵥ x)) ≤
            μ⁻¹ * ((tildeB₁ *ᵥ x) ⬝ᵥ (tildeB₁ *ᵥ x) +
              (tildeB₂ *ᵥ x) ⬝ᵥ (tildeB₂ *ᵥ x)) :=
          mul_le_mul_of_nonpos_left hsum_le hinv_neg.le
        have hmul_a : (α₀ + μ⁻¹ * (β₀ * β₁ + β₀ * β₂)) * (x ⬝ᵥ x) ≤ μ * (x ⬝ᵥ x) := by
          linarith
        have hdiv : α₀ + μ⁻¹ * (β₀ * β₁ + β₀ * β₂) ≤ μ :=
          le_of_mul_le_mul_right hmul_a ha_pos
        have hmul_mu := mul_le_mul_of_nonpos_left hdiv hμ_neg.le
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul] at hmul_mu
        have hid : (α₀ - 2 * μ) ^ 2 = α₀ ^ 2 - 4 * (μ * α₀) + 4 * (μ * μ) := by ring
        have hsq_le : (α₀ - 2 * μ) ^ 2 ≤ α₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂) := by
          rw [hid]; linarith
        have hle_sqrt := Real.le_sqrt_of_sq_le hsq_le
        exact Or.inl ⟨by linarith, by rw [hup0]; exact hμ_neg.le⟩
      · have hinv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ_pos
        have hnn_b : 0 ≤ μ⁻¹ * ((tildeB₁ *ᵥ x) ⬝ᵥ (tildeB₁ *ᵥ x) +
            (tildeB₂ *ᵥ x) ⬝ᵥ (tildeB₂ *ᵥ x)) :=
          mul_nonneg hinv_pos.le
            (add_nonneg (dotProduct_self_nonneg_real _) (dotProduct_self_nonneg_real _))
        have hα_mul : α₀ * (x ⬝ᵥ x) ≤ μ * (x ⬝ᵥ x) := by linarith
        have hα_le : α₀ ≤ μ := le_of_mul_le_mul_right hα_mul ha_pos
        have hsum_le : (tildeB₁ *ᵥ x) ⬝ᵥ (tildeB₁ *ᵥ x) + (tildeB₂ *ᵥ x) ⬝ᵥ (tildeB₂ *ᵥ x) ≤
            (β₀ * β₁ + β₀ * β₂) * (x ⬝ᵥ x) := by linarith
        have hprod_le : μ⁻¹ * ((tildeB₁ *ᵥ x) ⬝ᵥ (tildeB₁ *ᵥ x) +
              (tildeB₂ *ᵥ x) ⬝ᵥ (tildeB₂ *ᵥ x)) ≤
            μ⁻¹ * ((β₀ * β₁ + β₀ * β₂) * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left hsum_le hinv_pos.le
        have hμ_mul : μ * (x ⬝ᵥ x) ≤ (β₀ + μ⁻¹ * (β₀ * β₁ + β₀ * β₂)) * (x ⬝ᵥ x) := by
          linarith
        have hdiv : μ ≤ β₀ + μ⁻¹ * (β₀ * β₁ + β₀ * β₂) :=
          le_of_mul_le_mul_right hμ_mul ha_pos
        have hmul_mu := mul_le_mul_of_nonneg_left hdiv hμ_pos.le
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul] at hmul_mu
        have hid : (2 * μ - β₀) ^ 2 = β₀ ^ 2 - 4 * (μ * β₀) + 4 * (μ * μ) := by ring
        have hsq_le : (2 * μ - β₀) ^ 2 ≤ β₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂) := by
          rw [hid]; linarith
        have hle_sqrt := Real.le_sqrt_of_sq_le hsq_le
        exact Or.inr ⟨hα_le, by linarith⟩

/-- **Complex spectrum enclosure for $(\tilde{\mathcal{P}}_{D,1}^a)^{-1} \mathcal{A}_0$**:
every complex eigenvalue is real and lies in the repaired spectral union of Theorem 10. -/
theorem spectrum_complex_approxArrowDiagPrecond₁_inv_mul_unregArrowMatrix
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    {A₁ tildeA₁ : Matrix n₁ n₁ ℝ} {tildeS₁ : Matrix n₂ n₂ ℝ} {tildeS₂ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ}
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂)
    {z : ℂ} (hz : z ∈ spectrum ℂ
      (((approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ *
        unregArrowMatrix A₁ B₁ B₂).map Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧
      μ ∈ Set.Icc ((α₀ - Real.sqrt (α₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂))) / 2)
          ((β₀ - Real.sqrt (β₀ ^ 2 +
            4 * (approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂) ^ 2)) / 2) ∪
        Set.Icc α₀ ((β₀ + Real.sqrt (β₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂))) / 2) := by
  have hP := posDef_approxArrowDiagPrecond₁ hSpec.posDef_tildeA₁ hSpec.posDef_tildeS₁
    hSpec.posDef_tildeS₂
  have hA₀s : (unregArrowMatrix A₁ B₁ B₂).IsSymm := by
    rw [unregArrowMatrix_def]
    exact isSymm_arrowMatrix hA₁.isHermitian.isSymm isSymm_zero isSymm_zero B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hA₀s
  obtain ⟨μ, rfl, _, hv, heig⟩ := mem_spectrum_real_of_conj_hermitian hS hMsym hconj hz
  exact ⟨μ, rfl,
    eigenvalue_approxArrowDiagPrecond₁_inv_mul_unregArrowMatrix_mem hA₁ hB₁ hB₂ hSpec hv heig⟩

/-! ### 5. Joint Non-Degenerate Witness for Assumption 1, Lemma 5, and Theorem 10 -/

private lemma inv_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ)
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact mul_inv_cancel₀ (hd i)
  · rfl

private lemma mem_spectrum_diagonal_iff {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ (Matrix.diagonal d) ↔ ∃ i : n, μ = d i := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal, Polynomial.isRoot_prod]
  simp only [Finset.mem_univ, true_and, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]

/-- **Joint non-degenerate witness for Assumption 1, Lemma 5, and Theorem 10** on
`(Fin 2 ⊕ Fin 1) ⊕ Fin 1` with non-orthogonal $B_1 = [1, 0]$, $B_2 = [1, 1]$, non-identity
preconditioner blocks $\tilde{A}_1, \tilde{S}_1, \tilde{S}_2$, $\alpha_i < 1 < \beta_i$, and
$\tilde{\tau} > 0$. -/
theorem thm10_nondegenerate_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 18]
    let tildeA₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let tildeS₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let tildeS₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![4]
    let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let α₀ : ℝ := 1 / 2
    let β₀ : ℝ := 2
    let α₁ : ℝ := 1 / 4
    let β₁ : ℝ := 2
    let α₂ : ℝ := 5 / 36
    let β₂ : ℝ := 2
    A₁.PosDef ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      B₁ * B₂ᵀ ≠ 0 ∧ tildeA₁ ≠ 1 ∧ tildeS₁ ≠ 1 ∧ tildeS₂ ≠ 1 ∧
      α₀ < 1 ∧ 1 < β₀ ∧ α₁ < 1 ∧ 1 < β₁ ∧ α₂ < 1 ∧ 1 < β₂ ∧
      SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂ ∧
      0 < approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂ := by
  intro A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂
  have hA₁ : A₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> norm_num
  have htildeA₁ : tildeA₁.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> norm_num
  have htildeS₁ : tildeS₁.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i; dsimp; norm_num
  have htildeS₂ : tildeS₂.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i; dsimp; norm_num
  have hB₁ : B₁.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    ext i; fin_cases i; simpa [B₁, mulVec, dotProduct] using congr_fun hy 0
  have hB₂ : B₂.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    ext i; fin_cases i; simpa [B₂, mulVec, dotProduct] using congr_fun hy 1
  have hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩; rw [Submodule.mem_bot]
    change B₁ᵀ *ᵥ y₁ = z at hy₁; change B₂ᵀ *ᵥ y₂ = z at hy₂
    have heq := hy₁.trans hy₂.symm
    have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
    simp [B₁, B₂, mulVec, dotProduct] at h0 h1
    have hy₁0 : y₁ = 0 := by ext i; fin_cases i; change y₁ 0 = 0; linarith
    rw [← hy₁, hy₁0, mulVec_zero]
  have hnonorth : B₁ * B₂ᵀ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have htildeA₁_ne : tildeA₁ ≠ 1 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    dsimp only [tildeA₁] at h00
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.cons_val_zero] at h00
    norm_num at h00
  have htildeS₁_ne : tildeS₁ ≠ 1 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    dsimp only [tildeS₁] at h00
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.cons_val_zero] at h00
    norm_num at h00
  have htildeS₂_ne : tildeS₂ ≠ 1 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    dsimp only [tildeS₂] at h00
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.cons_val_zero] at h00
    norm_num at h00
  have hA₁_inv : A₁⁻¹ = Matrix.diagonal ![2⁻¹, 18⁻¹] := by
    rw [show A₁ = Matrix.diagonal ![2, 18] from rfl,
      inv_diagonal_eq _ fun i ↦ by fin_cases i <;> dsimp <;> norm_num]
    congr 1; ext i; fin_cases i <;> dsimp
  have htildeA₁_inv : tildeA₁⁻¹ = Matrix.diagonal ![4⁻¹, 9⁻¹] := by
    rw [show tildeA₁ = Matrix.diagonal ![4, 9] from rfl,
      inv_diagonal_eq _ fun i ↦ by fin_cases i <;> dsimp <;> norm_num]
    congr 1; ext i; fin_cases i <;> dsimp
  have htildeS₁_inv : tildeS₁⁻¹ = Matrix.diagonal ![2⁻¹] := by
    rw [show tildeS₁ = Matrix.diagonal ![2] from rfl,
      inv_diagonal_eq _ fun i ↦ by fin_cases i; dsimp; norm_num]
    congr 1; ext i; fin_cases i; dsimp
  have htildeS₂_inv : tildeS₂⁻¹ = Matrix.diagonal ![4⁻¹] := by
    rw [show tildeS₂ = Matrix.diagonal ![4] from rfl,
      inv_diagonal_eq _ fun i ↦ by fin_cases i; dsimp; norm_num]
    congr 1; ext i; fin_cases i; dsimp
  have hQ₀_eq : tildeA₁⁻¹ * A₁ = Matrix.diagonal ![1 / 2, 2] := by
    rw [htildeA₁_inv, show A₁ = Matrix.diagonal ![2, 18] from rfl, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> dsimp <;> norm_num
  have hS₁_eq : B₁ * A₁⁻¹ * B₁ᵀ = Matrix.diagonal ![2⁻¹] := by
    rw [hA₁_inv]; ext i j; fin_cases i; fin_cases j
    simp [B₁, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  have hQ₁_eq : tildeS₁⁻¹ * (B₁ * A₁⁻¹ * B₁ᵀ) = Matrix.diagonal ![1 / 4] := by
    rw [htildeS₁_inv, hS₁_eq, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i; dsimp; norm_num
  have hS₂_eq : B₂ * A₁⁻¹ * B₂ᵀ = Matrix.diagonal ![5 / 9] := by
    rw [hA₁_inv]; ext i j; fin_cases i; fin_cases j
    simp [B₂, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]; norm_num
  have hQ₂_eq : tildeS₂⁻¹ * (B₂ * A₁⁻¹ * B₂ᵀ) = Matrix.diagonal ![5 / 36] := by
    rw [htildeS₂_inv, hS₂_eq, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i; dsimp; norm_num
  have hspec₀ : ∀ μ ∈ spectrum ℝ (tildeA₁⁻¹ * A₁), μ ∈ Set.Icc α₀ β₀ := by
    intro μ hμ
    rw [hQ₀_eq, mem_spectrum_diagonal_iff] at hμ
    rcases hμ with ⟨i, rfl⟩
    dsimp only [α₀, β₀]
    fin_cases i <;> constructor <;> dsimp <;> norm_num
  have hspec₁ : ∀ μ ∈ spectrum ℝ (tildeS₁⁻¹ * (B₁ * A₁⁻¹ * B₁ᵀ)), μ ∈ Set.Icc α₁ β₁ := by
    intro μ hμ
    rw [hQ₁_eq, mem_spectrum_diagonal_iff] at hμ
    rcases hμ with ⟨i, rfl⟩
    dsimp only [α₁, β₁]
    fin_cases i; constructor <;> dsimp <;> norm_num
  have hspec₂ : ∀ μ ∈ spectrum ℝ (tildeS₂⁻¹ * (B₂ * A₁⁻¹ * B₂ᵀ)), μ ∈ Set.Icc α₂ β₂ := by
    intro μ hμ
    rw [hQ₂_eq, mem_spectrum_diagonal_iff] at hμ
    rcases hμ with ⟨i, rfl⟩
    dsimp only [α₂, β₂]
    fin_cases i; constructor <;> dsimp <;> norm_num
  have hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂ :=
    ⟨htildeA₁, htildeS₁, htildeS₂, by norm_num [α₀], by norm_num [α₀], by norm_num [β₀],
      by norm_num [α₁], by norm_num [α₁], by norm_num [β₁],
      by norm_num [α₂], by norm_num [α₂], by norm_num [β₂],
      hspec₀, hspec₁, hspec₂⟩
  exact ⟨hA₁, hB₁, hB₂, hnonorth, htildeA₁_ne, htildeS₁_ne, htildeS₂_ne,
    by norm_num [α₀], by norm_num [β₀], by norm_num [α₁], by norm_num [β₁],
    by norm_num [α₂], by norm_num [β₂], hSpec,
    approxTau_pos htildeA₁ htildeS₁ htildeS₂ hB₁ hB₂ hdisj
      hSpec.α₀_pos hSpec.α₁_pos hSpec.α₂_pos⟩

end Theorem10Repaired

end Papers.arxiv_2605_14157
