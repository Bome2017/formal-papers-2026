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

public import Papers.arxiv_2605_14157.OptimizationAndMultiple
public import Papers.arxiv_2605_14157.SpectralHelpers

/-!
# Shared Errata Helpers and Model / Partitioning Counterexamples

Shared diagonal/spectral/rank helper lemmas and genuine-carrier counterexamples for Sections
2.1.1, 2.2.3, and 4.1.3 of Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`), under standard
Lean axioms:

1. **Shared helpers**: `inv_diagonal_eq`, `inv_diagonal_fin_one`, `inv_diagonal_fin_two`,
   `quad_eigenvectorBasis`, `minEig_eq_of_eq_diagonal`, `maxEig_eq_of_eq_diagonal`,
   `maxRowSingularValue_one`, `minRowSingularValue_fin_one`, `exists_eigenvalue_of_mulVec`,
   `hasFullRowRank_one`, `hasFullRowRank_fin_one_of_ne`, `hasFullRowRank_lower_fin_two`,
   `disjoint_range_of_eq_zero`.
2. **Application-model discrepancies (§§2.1.1, 2.2.3)**:
   `erratum_pdeco_distributed_negated`, `erratum_stokesDarcy_literal_not_symm`.
3. **Classical-partitioning LDL discrepancy (§4.1.3)**:
   `erratum_classicalPartition₁_arrow_line996`.

## References

- Susanne Bradley and Chen Greif, *Classification of Double Saddle-Point Systems*,
  `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): §§2.1.1 (lines 269–273),
  2.2.3 (lines 506–511), and 4.1.3 (line 996); see `Papers/arxiv-2605.14157/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix
open scoped Finset

/-! ### Shared Diagonal, Spectral, and Full-Row-Rank Helpers -/

section Helpers

theorem inv_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ)
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; rw [Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ (hd i)]
  · simp [h]

theorem inv_diagonal_fin_one (a : ℝ) (ha : a ≠ 0) :
    (Matrix.diagonal ![a])⁻¹ = Matrix.diagonal ![a⁻¹] := by
  rw [inv_diagonal_eq ![a] (fun i ↦ by fin_cases i; exact ha)]
  ext i j; fin_cases i; fin_cases j; simp

theorem inv_diagonal_fin_two (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  rw [inv_diagonal_eq ![a, b] (fun i ↦ by fin_cases i <;> assumption)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem quad_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (k : n) :
    let v : n → ℝ := (hM.eigenvectorBasis k).ofLp
    v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (M *ᵥ v) = hM.eigenvalues k := by
  intro v
  have hsq : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hM.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  have hv : v ⬝ᵥ v = 1 := by simpa [v, dotProduct, Real.norm_eq_abs, sq] using hsq
  exact ⟨hv, by rw [hM.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hv, mul_one]⟩

theorem minEig_eq_of_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {d : n → ℝ} (hMd : M = Matrix.diagonal d)
    {i₀ : n} (hle : ∀ i, d i₀ ≤ d i) : minEig hM = d i₀ := by
  have hup := minEig_mul_dotProduct_le hM (Pi.single i₀ 1)
  rw [show Pi.single i₀ (1 : ℝ) ⬝ᵥ Pi.single i₀ 1 = 1 by simp, mul_one,
    show Pi.single i₀ (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i₀ 1) = d i₀ by
      simp [hMd, dotProduct, mulVec_diagonal, Pi.single_apply]] at hup
  obtain ⟨k, hk⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨hv, hMv⟩ := quad_eigenvectorBasis hM k
  set v : n → ℝ := (hM.eigenvectorBasis k).ofLp
  have hle' : d i₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
    simp only [hMd, dotProduct, mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hle i, mul_self_nonneg (v i)]
  rw [hv, mul_one, hMv, hk, ← minEig_eq_minEigenvalue] at hle'
  exact le_antisymm hup hle'

theorem maxEig_eq_of_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {d : n → ℝ} (hMd : M = Matrix.diagonal d)
    {i₀ : n} (hle : ∀ i, d i ≤ d i₀) : maxEig hM = d i₀ := by
  have hlo := dotProduct_le_maxEig_mul hM (Pi.single i₀ 1)
  rw [show Pi.single i₀ (1 : ℝ) ⬝ᵥ Pi.single i₀ 1 = 1 by simp, mul_one,
    show Pi.single i₀ (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i₀ 1) = d i₀ by
      simp [hMd, dotProduct, mulVec_diagonal, Pi.single_apply]] at hlo
  obtain ⟨k, hk⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨hv, hMv⟩ := quad_eigenvectorBasis hM k
  set v : n → ℝ := (hM.eigenvectorBasis k).ofLp
  have hle' : v ⬝ᵥ (M *ᵥ v) ≤ d i₀ * (v ⬝ᵥ v) := by
    simp only [hMd, dotProduct, mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hle i, mul_self_nonneg (v i)]
  rw [hv, mul_one, hMv, hk, ← maxEig_eq_maxEigenvalue] at hle'
  exact le_antisymm hle' hlo

theorem maxRowSingularValue_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    maxRowSingularValue (1 : Matrix n n ℝ) = 1 := by
  rw [maxRowSingularValue_def, maxEig_eq_of_eq_diagonal _
    (by simp [Matrix.diagonal_one] : ((1 : Matrix n n ℝ)ᵀ)ᵀ * (1 : Matrix n n ℝ)ᵀ =
      Matrix.diagonal (fun _ : n ↦ (1 : ℝ))) (i₀ := Classical.arbitrary n) (fun _ ↦ le_rfl),
    Real.sqrt_one]

theorem minRowSingularValue_fin_one {n : Type*} [Fintype n] (B : Matrix (Fin 1) n ℝ) :
    minRowSingularValue B = Real.sqrt (B 0 ⬝ᵥ B 0) := by
  rw [minRowSingularValue_def, minEig_eq_of_eq_diagonal _
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, dotProduct] :
      (Bᵀ)ᵀ * Bᵀ = Matrix.diagonal (fun _ : Fin 1 ↦ B 0 ⬝ᵥ B 0)) (i₀ := 0) (fun _ ↦ le_rfl)]

theorem exists_eigenvalue_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0)
    (heig : M *ᵥ v = μ • v) : ∃ k : n, hM.eigenvalues k = μ := by
  have hmem := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩))
  rw [show M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val by
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using hM.roots_charpoly_eq_eigenvalues,
    Multiset.mem_map] at hmem
  obtain ⟨k, _, hk⟩ := hmem; exact ⟨k, hk⟩

theorem hasFullRowRank_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ).HasFullRowRank :=
  hasFullRowRank_iff_transpose_mulVec_zero.mpr fun _ hy ↦ by simpa using hy

theorem hasFullRowRank_fin_one_of_ne {n : Type*} [Fintype n] {B : Matrix (Fin 1) n ℝ}
    (j : n) (hj : B 0 j ≠ 0) : B.HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y hy
  have h0 : B 0 j * y 0 = 0 := by simpa [mulVec, dotProduct] using congr_fun hy j
  ext i; fin_cases i; exact (mul_eq_zero.mp h0).resolve_left hj

theorem hasFullRowRank_lower_fin_two :
    (Matrix.of ![![(1 : ℝ), 0], ![1, 1]]).HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y hy
  have h0 := congr_fun hy 0; have h1 := congr_fun hy 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

theorem disjoint_range_of_eq_zero {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    {B₁ : Matrix m₁ n ℝ} {B₂ : Matrix m₂ n ℝ}
    (h : ∀ y₁ y₂, B₁ᵀ *ᵥ y₁ = B₂ᵀ *ᵥ y₂ → y₁ = 0) :
    LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro w ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
  rw [h y₁ y₂ (hy₁.trans hy₂.symm)] at hy₁; simpa using hy₁.symm

end Helpers

/-! ### 1. Section 2.1.1 Distributed-Control PDECO Negated Block Counterexample -/

/-- **§2.1.1 Distributed-control PDECO counterexample (`bg_arxiv_R.tex`, lines 269–273)**: on
`Fin 2` with $M = \mathrm{diag}(2, 3) \succ 0$, $K = I_2$, and $\beta = 1 > 0$, the literal block
matrix with $-\beta M$ in the $(3,3)$ block equals `tridiagMatrix M 0 (-(β • M)) K (-M)`, fails
`[C2]` (`¬ (-(β • M)).PosSemidef`) and hence fails `IsS3Tridiag`, and differs from the true system
`tridiagMatrix M 0 (β • M) K (-M)` (which satisfies `IsS3Tridiag`). -/
theorem erratum_pdeco_distributed_negated :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let β : ℝ := 1
    let T_lit := Matrix.fromBlocks3 M K 0 K 0 (-M) 0 (-M) (-(β • M))
    let T_true := tridiagMatrix M 0 (β • M) K (-M)
    M.PosDef ∧ K.IsSymm ∧ IsUnit K ∧ 0 < β ∧
      T_lit = tridiagMatrix M 0 (-(β • M)) K (-M) ∧
      ¬ (-(β • M)).PosSemidef ∧
      ¬ IsS3Tridiag M 0 (-(β • M)) K (-M) ∧
      T_lit ≠ T_true ∧
      IsS3Tridiag M 0 (β • M) K (-M) := by
  intro M K β T_lit T_true
  have hM : M.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hnot_psd : ¬ (-(β • M)).PosSemidef := by
    intro hpsd
    have h0 := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [M, β, dotProduct, mulVec, Fin.sum_univ_two] at h0
    linarith
  refine ⟨hM, isSymm_one, isUnit_one, by norm_num,
    pdeco_distributed_negated_eq hM.isHermitian.isSymm isSymm_one β,
    hnot_psd, fun hS3 ↦ hnot_psd hS3.posSemidef₃, fun heq ↦ ?_,
    isS3Tridiag_pdeco_distributed hM (by norm_num) isUnit_one⟩
  have h33 := congr_fun (congr_fun heq (Sum.inr 0)) (Sum.inr 0)
  simp [T_lit, T_true, tridiagMatrix_def, M, β] at h33
  linarith

/-! ### 2. Section 2.2.3 Stokes–Darcy Discrepancy -/

/-- **§2.2.3 Stokes–Darcy counterexample (`bg_arxiv_R.tex`, lines 506–511)**: with SPD $A_p, A_f$
and $B_f = ![![1, 0], ![1, 1]]$, the literal matrix with $B_f^T$ in $(3,1)$ is neither symmetric
nor equal to `arrowMatrix A_f A_p 0 (-A_Γᵀ) B_f`. -/
theorem erratum_stokesDarcy_literal_not_symm :
    let A_p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let A_f : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 5]
    let A_Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let B_f : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let M_lit := Matrix.fromBlocks3 A_f (-A_Γ) B_fᵀ (-A_Γᵀ) (-A_p) 0 B_fᵀ 0 0
    A_p.PosDef ∧ A_f.PosDef ∧ B_f.HasFullRowRank ∧
      ¬ M_lit.IsSymm ∧ M_lit ≠ arrowMatrix A_f A_p 0 (-A_Γᵀ) B_f := by
  intro A_p A_f A_Γ B_f M_lit
  refine ⟨Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num),
    Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num),
    hasFullRowRank_lower_fin_two, fun hsym ↦ ?_, fun heq ↦ ?_⟩
  · have h13 := congr_fun (congr_fun hsym.eq (Sum.inl (Sum.inl 1))) (Sum.inr 0)
    simp [M_lit, B_f] at h13
  · have h31 := congr_fun (congr_fun heq (Sum.inr 0)) (Sum.inl (Sum.inl 1))
    simp [M_lit, B_f, arrowMatrix_def] at h31

/-! ### 3. Section 4.1.3 Classical-Partitioning LDL Discrepancy -/

/-- **§4.1.3 Classical partition 1 counterexample (`bg_arxiv_R.tex`, line 996)**: substituting `1`
for `A₁` in the $(1,1)$ block of the middle factor fails to reproduce
`arrowMatrix A₁ A₂ A₃ B₁ B₂`. -/
theorem erratum_classicalPartition₁_arrow_line996 :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let prod_lit :=
      Matrix.fromBlocks3 1 0 0 (B₁ * A₁⁻¹) 1 0 (B₂ * A₁⁻¹) 0 1 *
        Matrix.fromBlocks3 1 0 0 0 (-(A₂ + B₁ * A₁⁻¹ * B₁ᵀ)) (-(B₁ * A₁⁻¹ * B₂ᵀ))
          0 (-(B₂ * A₁⁻¹ * B₁ᵀ)) (-(A₃ + B₂ * A₁⁻¹ * B₂ᵀ)) *
        Matrix.fromBlocks3 1 (A₁⁻¹ * B₁ᵀ) (A₁⁻¹ * B₂ᵀ) 0 1 0 0 0 1
    IsS3Arrow A₁ A₂ A₃ B₁ B₂ ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      prod_lit ≠ arrowMatrix A₁ A₂ A₃ B₁ B₂ := by
  intro A₁ A₂ A₃ B₁ B₂ prod_lit
  have hA₁ : A₁.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i; norm_num)
  refine ⟨isS3Arrow_of_posDef₃_or_disjoint_range hA₁ PosSemidef.one PosSemidef.one
      hasFullRowRank_one hasFullRowRank_one (Or.inl PosDef.one),
    hasFullRowRank_one, hasFullRowRank_one, fun heq ↦ ?_⟩
  have h11 := congr_fun (congr_fun heq (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl 0))
  simp [prod_lit, A₁, arrowMatrix_def, Matrix.fromBlocks3_mul] at h11

end Papers.arxiv_2605_14157
