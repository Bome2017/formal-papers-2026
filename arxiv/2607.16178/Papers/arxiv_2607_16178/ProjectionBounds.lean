module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Samberg, YoonHaeng Hur, Yuehaw
   Khoo, Nir Sharon, "Cluster-Aware Matching via Laplacian Optimal Transport", arXiv:2607.16178
   (v1), https://arxiv.org/abs/2607.16178. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16178.LowRank
public import Papers.arxiv_2607_16178.SpectralProjection
import Mathlib.Analysis.Convex.Jensen

/-!
# Non-Asymptotic Spectral Projection Bounds and Exact Low-Rank Recovery for LapOT

Formalizes Section 3 (Theorem 1 and Corollary 1) of Samberg, Hur, Khoo, and Sharon,
*"Cluster-Aware Matching via Laplacian Optimal Transport"*, `arXiv:2607.16178v1`, under standard
Lean axioms (`main.tex` L293–376).

## Main declarations

- **Coupling preservation & block-constancy**: `transpose_rowBlockAvg`, `transpose_colBlockAvg`,
  `blockAvgMatrix_mulVec_eq_self_of_isBlockConstant`, `blockAvgMatrix_mulVec_one`,
  `rowBlockAvg_mem_transportPolytope`, `colBlockAvg_mem_transportPolytope`,
  `rowBlockAvg_eq_self_iff_isBlockConstant`, `colBlockAvg_eq_self_iff_isBlockConstant_transpose`,
  `spectralProj_mul_eq_self_iff_isBlockConstant`, `mul_spectralProj_eq_self_iff_isBlockConstant`,
  `nonnegRank_transpose`, `nonnegRank_le_of_isBlockConstant`.
- **Entropy concavity, cross-Laplacian contraction, sup-norm bound & transpose duality**:
  `matrixEntropy_le_rowBlockAvg`, `matrixEntropy_le_colBlockAvg`,
  `colLaplacianQuad_eq_add_spectralProj_mul`, `colLaplacianQuad_spectralProj_mul_le`,
  `rowLaplacianQuad_mul_spectralProj_le`, `inner_le_supNorm_of_mem_transportPolytope`,
  `transpose_lapOTMinimizer`.
- **Theorem 1**:
  `lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_obj_diff`,
  `lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_inner`,
  `lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_supNorm`,
  `norm_sq_lapOTMinimizer_sub_spectralProj_mul_le`,
  `norm_sq_lapOTMinimizer_sub_mul_spectralProj_le`,
  `lapOTMinimizer_blockAvg_and_projection_bounds`.
- **Corollary 1 (`main.tex` L369–376)**:
  `lapOTMinimizer_row_blockConstant_of_spectralProj_mul_eq`,
  `lapOTMinimizer_col_blockConstant_of_mul_spectralProj_eq`,
  `spectralProj_mul_eq_and_mul_spectralProj_eq_iff`,
  `lapOTMinimizer_blockConstant_of_spectralProj_mul_spectralProj_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Coupling Preservation, Block-Constancy, and Nonnegative Rank -/

/-- Transposing a row-wise block-averaged matrix yields column-wise block averaging of the
transpose. -/
theorem transpose_rowBlockAvg {ι κ : Type*} [Fintype ι] {r : ℕ}
    (A : Fin r → Finset ι) (P : Matrix ι κ ℝ) : (rowBlockAvg A P)ᵀ = colBlockAvg A Pᵀ := by
  rw [rowBlockAvg_def, colBlockAvg_def, Matrix.transpose_mul, (isSymm_blockAvgMatrix A).eq]

/-- Transposing a column-wise block-averaged matrix yields row-wise block averaging of the
transpose. -/
theorem transpose_colBlockAvg {ι κ : Type*} [Fintype κ] {s : ℕ}
    (B : Fin s → Finset κ) (P : Matrix ι κ ℝ) : (colBlockAvg B P)ᵀ = rowBlockAvg B Pᵀ := by
  rw [colBlockAvg_def, rowBlockAvg_def, Matrix.transpose_mul, (isSymm_blockAvgMatrix B).eq]

private lemma rowBlockAvg_nonneg {ι κ : Type*} [Fintype ι] {r : ℕ}
    (A : Fin r → Finset ι) {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j) (i : ι) (j : κ) :
    0 ≤ rowBlockAvg A P i j := by
  rw [rowBlockAvg_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun i' _ ↦ mul_nonneg (blockAvgMatrix_nonneg A i i') (hP i' j)

/-- `blockAvgMatrix A` fixes every vector `a` that is block-constant with respect to an index
partition `A`. -/
theorem blockAvgMatrix_mulVec_eq_self_of_isBlockConstant {ι : Type*} [Fintype ι] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) {a : ι → ℝ} (hbc : IsBlockConstant A a) :
    blockAvgMatrix A *ᵥ a = a := by
  classical
  ext i; rcases (isIndexPartition_iff.mp hA).2.2 i with ⟨α, hi⟩
  rw [Matrix.mulVec, dotProduct]
  have hrew : ∀ i' : ι, blockAvgMatrix A i i' * a i' =
      if i' ∈ A α then (((A α).card : ℝ))⁻¹ * a i else 0 := fun i' ↦ by
    rw [blockAvgMatrix_apply_of_mem hA hi i']
    by_cases hi' : i' ∈ A α <;> simp [hi', isBlockConstant_iff.mp hbc α i' _ i hi]
  simp_rw [hrew, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ A α) = A α := by ext x; simp
  have hcard : (((A α).card : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((isIndexPartition_iff.mp hA).1 α).card_pos.ne'
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- `blockAvgMatrix A` fixes the all-ones vector for any index partition `A`. -/
theorem blockAvgMatrix_mulVec_one {ι : Type*} [Fintype ι] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) : blockAvgMatrix A *ᵥ (1 : ι → ℝ) = 1 :=
  blockAvgMatrix_mulVec_eq_self_of_isBlockConstant hA (isBlockConstant_iff.mpr fun _ _ _ _ _ ↦ rfl)

private lemma transpose_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    Pᵀ ∈ Matrix.transportPolytope b a := by
  rcases mem_transportPolytope_iff_mulVec_one.mp hP with ⟨hP0, hPa, hPb⟩
  exact mem_transportPolytope_iff_mulVec_one.mpr ⟨fun j i ↦ hP0 i j, hPb, hPa⟩

/-- Row-wise block averaging preserves membership in `Matrix.transportPolytope a b` whenever the
row marginal `a` is block-constant with respect to `A`. -/
theorem rowBlockAvg_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) {a : ι → ℝ} {b : κ → ℝ}
    (ha : IsBlockConstant A a) {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    rowBlockAvg A P ∈ Matrix.transportPolytope a b := by
  rcases mem_transportPolytope_iff_mulVec_one.mp hP with ⟨hP0, hPa, hPb⟩
  refine mem_transportPolytope_iff_mulVec_one.mpr ⟨rowBlockAvg_nonneg A hP0, ?_, ?_⟩
  · rw [rowBlockAvg_def, ← Matrix.mulVec_mulVec, hPa,
      blockAvgMatrix_mulVec_eq_self_of_isBlockConstant hA ha]
  · rw [rowBlockAvg_def, Matrix.transpose_mul, (isSymm_blockAvgMatrix A).eq,
      ← Matrix.mulVec_mulVec, blockAvgMatrix_mulVec_one hA, hPb]

/-- Column-wise block averaging preserves membership in `Matrix.transportPolytope a b` whenever the
column marginal `b` is block-constant with respect to `B`. -/
theorem colBlockAvg_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ] {s : ℕ}
    {B : Fin s → Finset κ} (hB : IsIndexPartition B) {a : ι → ℝ} {b : κ → ℝ}
    (hb : IsBlockConstant B b) {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    colBlockAvg B P ∈ Matrix.transportPolytope a b := by
  rw [← Matrix.transpose_transpose (colBlockAvg B P), transpose_colBlockAvg]
  exact transpose_mem_transportPolytope
    (rowBlockAvg_mem_transportPolytope hB hb (transpose_mem_transportPolytope hP))

private lemma isBlockConstant_rowBlockAvg {ι κ : Type*} [Fintype ι] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) (M : Matrix ι κ ℝ) :
    IsBlockConstant A (rowBlockAvg A M) :=
  isBlockConstant_iff.mpr fun _ _ hi₁ _ hi₂ ↦ funext fun j ↦
    (rowBlockAvg_apply_of_mem hA hi₁ M j).trans (rowBlockAvg_apply_of_mem hA hi₂ M j).symm

/-- A matrix `M` is fixed by `rowBlockAvg A` if and only if its rows are block-constant on `A`. -/
theorem rowBlockAvg_eq_self_iff_isBlockConstant {ι κ : Type*} [Fintype ι] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) (M : Matrix ι κ ℝ) :
    rowBlockAvg A M = M ↔ IsBlockConstant A M := by
  refine ⟨fun h ↦ h ▸ isBlockConstant_rowBlockAvg hA M, fun hbc ↦ Matrix.ext fun i j ↦ ?_⟩
  rcases (isIndexPartition_iff.mp hA).2.2 i with ⟨α, hi⟩
  have hsum : ∑ i' ∈ A α, M i' j = ((A α).card : ℝ) * M i j := by
    rw [Finset.sum_congr rfl fun i' hi' ↦ congrFun (isBlockConstant_iff.mp hbc α i' hi' i hi) j,
      Finset.sum_const, nsmul_eq_mul]
  have hcard : (((A α).card : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((isIndexPartition_iff.mp hA).1 α).card_pos.ne'
  rw [rowBlockAvg_apply_of_mem hA hi M j, hsum, mul_div_cancel_left₀ _ hcard]

/-- A matrix `M` is fixed by `colBlockAvg B` iff its columns are block-constant on `B`. -/
theorem colBlockAvg_eq_self_iff_isBlockConstant_transpose {ι κ : Type*} [Fintype κ] {s : ℕ}
    {B : Fin s → Finset κ} (hB : IsIndexPartition B) (M : Matrix ι κ ℝ) :
    colBlockAvg B M = M ↔ IsBlockConstant B Mᵀ := by
  rw [← Matrix.transpose_inj, transpose_colBlockAvg, rowBlockAvg_eq_self_iff_isBlockConstant hB]

/-- Under connected-component partition `A`, `spectralProj Φ hr * M = M ↔ IsBlockConstant A M`. -/
theorem spectralProj_mul_eq_self_iff_isBlockConstant {n r : ℕ} {κ : Type*}
    {K Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} (hKsym : K.IsSymm)
    (hKnn : K.IsNonnegWeightMatrix) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K) A)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hr : r ≤ n) (M : Matrix (Fin n) κ ℝ) :
    spectralProj Φ hr * M = M ↔ IsBlockConstant A M := by
  rw [spectralProj_mul_eq_rowBlockAvg hKsym hKnn hA hEig hr M,
    rowBlockAvg_eq_self_iff_isBlockConstant hA.isIndexPartition M]

/-- Under connected-component partition `B`, `M * spectralProj Φ hs = M ↔ IsBlockConstant B Mᵀ`. -/
theorem mul_spectralProj_eq_self_iff_isBlockConstant {ι : Type*} {m s : ℕ}
    {K Φ : Matrix (Fin m) (Fin m) ℝ} {μ : Fin m → ℝ} (hKsym : K.IsSymm)
    (hKnn : K.IsNonnegWeightMatrix) {B : Fin s → Finset (Fin m)}
    (hB : IsComponentPartition (similarityGraph K) B)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hs : s ≤ m) (M : Matrix ι (Fin m) ℝ) :
    M * spectralProj Φ hs = M ↔ IsBlockConstant B Mᵀ := by
  rw [mul_spectralProj_eq_colBlockAvg hKsym hKnn hB hEig hs M,
    colBlockAvg_eq_self_iff_isBlockConstant_transpose hB.isIndexPartition M]

/-- Nonnegative matrix rank of an entrywise nonnegative matrix is invariant under
transposition. -/
theorem nonnegRank_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι κ ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : nonnegRank Mᵀ = nonnegRank M := by
  refine le_antisymm ?_ ?_
  · rcases exists_nonnegRank_decomp hM with ⟨R, hRnn, hRrk, hRM⟩
    rw [nonnegRank_def]
    exact Nat.sInf_le ⟨fun k ↦ (R k)ᵀ, fun k j i ↦ hRnn k i j,
      fun k ↦ (Matrix.rank_transpose (R k)).trans (hRrk k),
      by simpa [Matrix.transpose_sum] using congrArg Matrix.transpose hRM⟩
  · rcases exists_nonnegRank_decomp (M := Mᵀ) (fun j i ↦ hM i j) with ⟨R, hRnn, hRrk, hRM⟩
    rw [nonnegRank_def]
    exact Nat.sInf_le ⟨fun k ↦ (R k)ᵀ, fun k i j ↦ hRnn k j i,
      fun k ↦ (Matrix.rank_transpose (R k)).trans (hRrk k),
      by simpa [Matrix.transpose_sum] using congrArg Matrix.transpose hRM⟩

/-- Every entrywise nonnegative matrix row block-constant on `A` has `nonnegRank M ≤ r`. -/
theorem nonnegRank_le_of_isBlockConstant {ι κ : Type*} [Fintype κ] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) {M : Matrix ι κ ℝ}
    (hM0 : ∀ i j, 0 ≤ M i j) (hMbc : IsBlockConstant A M) : nonnegRank M ≤ r := by
  classical
  have ⟨hAne, hAdisj, hAcov⟩ := isIndexPartition_iff.mp hA
  refine nonnegRank_le_of_sum_vecMulVec
    (u := fun α i ↦ if i ∈ A α then 1 else 0) (v := fun α j ↦ M (hAne α).choose j)
    (fun α i ↦ by split_ifs <;> norm_num) (fun α j ↦ hM0 _ j) ?_
  ext i j; rcases hAcov i with ⟨α₀, hi₀⟩
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]; rw [Finset.sum_eq_single α₀]
  · simp only [hi₀, ↓reduceIte, one_mul]
    exact congrFun (isBlockConstant_iff.mp hMbc α₀ i hi₀ (hAne α₀).choose (hAne α₀).choose_spec) j
  · intro α _ hα; simp [Finset.disjoint_left.mp (hAdisj hα.symm) hi₀]
  · intro habs; exact absurd (Finset.mem_univ α₀) habs

/-! ### 2. Jensen Block-Averaging Entropy Concavity -/

private lemma concaveOn_negMulLog_add_self :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ Real.negMulLog t + t) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := Real.strictConcaveOn_negMulLog.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢; linarith

/-- Row-wise block averaging of an entrywise nonnegative matrix does not decrease
`matrixEntropy`. -/
theorem matrixEntropy_le_rowBlockAvg {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) : matrixEntropy P ≤ matrixEntropy (rowBlockAvg A P) := by
  let f : ℝ → ℝ := fun t ↦ Real.negMulLog t + t
  rw [matrixEntropy_eq_sum_negMulLog_add, matrixEntropy_eq_sum_negMulLog_add]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← hA.sum_blocks (fun i ↦ f (P i j)), ← hA.sum_blocks (fun i ↦ f (rowBlockAvg A P i j))]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have hcard : (0 : ℝ) < ((A α).card : ℝ) :=
    Nat.cast_pos.mpr ((isIndexPartition_iff.mp hA).1 α).card_pos
  let w : ι → ℝ := fun _ ↦ (((A α).card : ℝ))⁻¹
  have hw1 : ∑ i' ∈ A α, w i' = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have hjensen := concaveOn_negMulLog_add_self.le_map_sum
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) hw1 (fun i' _ ↦ show 0 ≤ P i' j from hP i' j)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hlhs : ∑ i ∈ A α, f (P i j) =
      ((A α).card : ℝ) * ((((A α).card : ℝ))⁻¹ * ∑ i' ∈ A α, f (P i' j)) := by
    rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
  have hrhs : ∑ i ∈ A α, f (rowBlockAvg A P i j) =
      ((A α).card : ℝ) * f ((((A α).card : ℝ))⁻¹ * ∑ i' ∈ A α, P i' j) := by
    have hcongr : ∀ i ∈ A α, f (rowBlockAvg A P i j) =
        f ((((A α).card : ℝ))⁻¹ * ∑ i' ∈ A α, P i' j) := fun i hi ↦ by
      rw [rowBlockAvg_apply_of_mem hA hi P j, div_eq_inv_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, hrhs]; exact mul_le_mul_of_nonneg_left hjensen hcard.le

/-- Column-wise block averaging of an entrywise nonnegative matrix does not decrease
`matrixEntropy`. -/
theorem matrixEntropy_le_colBlockAvg {ι κ : Type*} [Fintype ι] [Fintype κ] {s : ℕ}
    {B : Fin s → Finset κ} (hB : IsIndexPartition B) {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) : matrixEntropy P ≤ matrixEntropy (colBlockAvg B P) := by
  rw [← matrixEntropy_transpose P, ← matrixEntropy_transpose (colBlockAvg B P),
    transpose_colBlockAvg]
  exact matrixEntropy_le_rowBlockAvg hB (fun j i ↦ hP i j)

/-! ### 3. Cross-Laplacian Contraction, Sup-Norm Bound, and Transpose Duality -/

/-- Orthogonal decomposition of `colLaplacianQuad L_Y P` along a spectral projection
`spectralProj Φ hr` and its orthogonal complement `1 - spectralProj Φ hr`. -/
theorem colLaplacianQuad_eq_add_spectralProj_mul {n r : ℕ} {κ : Type*} [Fintype κ]
    {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hr : r ≤ n)
    (L_Y : Matrix κ κ ℝ) (P : Matrix (Fin n) κ ℝ) :
    colLaplacianQuad L_Y P = colLaplacianQuad L_Y (spectralProj Φ hr * P) +
      colLaplacianQuad L_Y ((1 - spectralProj Φ hr) * P) := by
  let Q := spectralProj Φ hr
  let M := P * L_Y * Pᵀ
  have hQsym : Qᵀ = Q := (isSymm_spectralProj Φ hr).eq
  have hQidem : Q * Q = Q := spectralProj_mul_self hΦ hr
  have hRidem : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hQidem, sub_self, sub_zero]
  have h1 : colLaplacianQuad L_Y (Q * P) = (Q * M).trace := by
    rw [colLaplacianQuad_eq_trace, Matrix.transpose_mul, hQsym,
      show Q * P * L_Y * (Pᵀ * Q) = (Q * M) * Q by simp [M, Matrix.mul_assoc],
      Matrix.trace_mul_comm (Q * M) Q, ← Matrix.mul_assoc, hQidem]
  have h2 : colLaplacianQuad L_Y ((1 - Q) * P) = ((1 - Q) * M).trace := by
    rw [colLaplacianQuad_eq_trace, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, hQsym,
      show (1 - Q) * P * L_Y * (Pᵀ * (1 - Q)) = ((1 - Q) * M) * (1 - Q) by
        simp [M, Matrix.mul_assoc],
      Matrix.trace_mul_comm ((1 - Q) * M) (1 - Q), ← Matrix.mul_assoc, hRidem]
  rw [colLaplacianQuad_eq_trace, h1, h2, ← Matrix.trace_add, ← add_mul, add_sub_cancel, one_mul]

/-- Left multiplication by `spectralProj Φ hr` contracts `colLaplacianQuad L_Y` for PSD `L_Y`. -/
theorem colLaplacianQuad_spectralProj_mul_le {n r : ℕ} {κ : Type*} [Fintype κ]
    {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hr : r ≤ n)
    {L_Y : Matrix κ κ ℝ} (hLY : L_Y.PosSemidef) (P : Matrix (Fin n) κ ℝ) :
    colLaplacianQuad L_Y (spectralProj Φ hr * P) ≤ colLaplacianQuad L_Y P := by
  rw [colLaplacianQuad_eq_add_spectralProj_mul hΦ hr L_Y P]
  linarith [colLaplacianQuad_nonneg hLY ((1 - spectralProj Φ hr) * P)]

/-- Right multiplication by `spectralProj Φ hs` contracts `rowLaplacianQuad L_X` for PSD `L_X`. -/
theorem rowLaplacianQuad_mul_spectralProj_le {ι : Type*} [Fintype ι] {m s : ℕ}
    {Φ : Matrix (Fin m) (Fin m) ℝ} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hs : s ≤ m)
    {L_X : Matrix ι ι ℝ} (hLX : L_X.PosSemidef) (P : Matrix ι (Fin m) ℝ) :
    rowLaplacianQuad L_X (P * spectralProj Φ hs) ≤ rowLaplacianQuad L_X P := by
  have hLXsym : L_X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hLX.isHermitian
  have h1 := colLaplacianQuad_eq_rowLaplacianQuad_transpose hLXsym (P * spectralProj Φ hs)ᵀ
  have h2 := colLaplacianQuad_eq_rowLaplacianQuad_transpose hLXsym Pᵀ
  rw [Matrix.transpose_transpose] at h1 h2
  rw [← h1, ← h2, Matrix.transpose_mul, (isSymm_spectralProj Φ hs).eq]
  exact colLaplacianQuad_spectralProj_mul_le hΦ hs hLX Pᵀ

/-- Hölder bound `⟪P, M⟫ ≤ ‖M‖_∞` for `P ∈ Matrix.transportPolytope a b` and `a ∈ probSimplex`. -/
theorem inner_le_supNorm_of_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex ι) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) (M : Matrix ι κ ℝ) :
    ⟪P, M⟫ ≤ ‖fun i j ↦ M i j‖ := by
  have hP0 : ∀ i j, 0 ≤ P i j := (Matrix.mem_transportPolytope.mp hP).1
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  calc ∑ i, ∑ j, P i j * M i j ≤ ∑ i, ∑ j, P i j * ‖fun i' j' ↦ M i' j'‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self (M i j)).trans <| (Real.norm_eq_abs (M i j)).symm.le.trans <|
            (norm_le_pi_norm (fun j' ↦ M i j') j).trans
              (norm_le_pi_norm (fun i' j' ↦ M i' j') i)) (hP0 i j)
    _ = ‖fun i j ↦ M i j‖ := by
        simp_rw [← Finset.sum_mul]; rw [sum_sum_eq_one_of_mem_transportPolytope ha hP, one_mul]

private lemma lapOTObjective_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.IsSymm) (hLY : L_Y.IsSymm) (P : Matrix ι κ ℝ) :
    lapOTObjective lamY lamX lam Cᵀ L_Y L_X Pᵀ = lapOTObjective lamX lamY lam C L_X L_Y P := by
  have hinner : ⟪Pᵀ, Cᵀ⟫ = ⟪P, C⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]; simp [Matrix.transpose_apply]
  rw [lapOTObjective_def, lapOTObjective_def, hinner,
    ← colLaplacianQuad_eq_rowLaplacianQuad_transpose hLY P,
    colLaplacianQuad_eq_rowLaplacianQuad_transpose hLX Pᵀ, Matrix.transpose_transpose,
    matrixEntropy_transpose]; ring

/-- Transpose symmetry of `lapOTMinimizer` under swapping row and column parameters. -/
theorem transpose_lapOTMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    (lapOTMinimizer lamX lamY lam a b C L_X L_Y)ᵀ =
      lapOTMinimizer lamY lamX lam b a Cᵀ L_Y L_X := by
  let P := lapOTMinimizer lamX lamY lam a b C L_X L_Y
  have hLXsym : L_X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hLX.isHermitian
  have hLYsym : L_Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hLY.isHermitian
  refine (eq_lapOTMinimizer_iff hlamY hlamX hlam Cᵀ hLY hLX
    (transpose_mem_transportPolytope (lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY))).mpr
    (isMinOn_iff.mpr fun Q hQ ↦ ?_)
  rw [lapOTObjective_transpose lamX lamY lam C hLXsym hLYsym P,
    show Q = Qᵀᵀ from rfl, lapOTObjective_transpose lamX lamY lam C hLXsym hLYsym Qᵀ]
  exact isMinOn_iff.mp (isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY) Qᵀ
    (transpose_mem_transportPolytope hQ)

private lemma frobenius_norm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ‖M‖ ^ 2 = ∑ i : ι, ∑ j : κ, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]

private lemma frobenius_norm_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; simp [Matrix.transpose_apply]

private lemma pi_norm_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ‖fun j i ↦ Mᵀ j i‖ = ‖fun i j ↦ M i j‖ := by
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
        simpa only [Matrix.transpose_apply] using
          (norm_le_pi_norm (fun j' ↦ M i j') j).trans (norm_le_pi_norm (fun i' j' ↦ M i' j') i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
        simpa only [Matrix.transpose_apply] using
          (norm_le_pi_norm (fun i' ↦ Mᵀ j i') i).trans (norm_le_pi_norm (fun j' i' ↦ Mᵀ j' i') j))

/-! ### 4. Optimal Coupling Spectral Projection Bounds -/

/-- Exact objective-comparison inequality between `π*` and `spectralProj Φ_X hr * π*`. -/
theorem lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_obj_diff {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix) {L_Y : Matrix κ κ ℝ}
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r ≤ n) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y
    let P_X := spectralProj Φ_X hr
    lam * (matrixEntropy (P_X * P) - matrixEntropy P) +
        lamX * rowLaplacianQuad K_X.outLaplacian P ≤
      ⟪P, P_X * C - C⟫ + lamY * (colLaplacianQuad L_Y (P_X * P) - colLaplacianQuad L_Y P) := by
  intro P P_X
  have hLX : K_X.outLaplacian.PosSemidef := posSemidef_outLaplacian hKXsym hKXnn
  have hPX_mem : P_X * P ∈ Matrix.transportPolytope a b := by
    rw [spectralProj_mul_eq_rowBlockAvg hKXsym hKXnn hA hEigX hr P]
    exact rowBlockAvg_mem_transportPolytope hA.isIndexPartition ha_bc
      (lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY)
  have hopt := isMinOn_iff.mp (isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY)
    (P_X * P) hPX_mem
  have hquad0 : rowLaplacianQuad K_X.outLaplacian (P_X * P) = 0 := by
    rw [rowLaplacianQuad_def, ← Matrix.mul_assoc,
      outLaplacian_mul_spectralProj_eq_zero hKXsym hKXnn hA hEigX le_rfl hr,
      Matrix.zero_mul, inner_zero_right]
  have hinner : ⟪P_X * P, C⟫ - ⟪P, C⟫ = ⟪P, P_X * C - C⟫ := by
    rw [inner_spectralProj_mul_left Φ_X hr P C, inner_sub_right]
  rw [lapOTObjective_def, lapOTObjective_def, hquad0, mul_zero, add_zero] at hopt; linarith

/-- Inner-product upper bound `lamX * ⟪π*, L_X π*⟫ ≤ ⟪π*, P_{X,r} C - C⟫` for `lapOTMinimizer`. -/
theorem lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_inner {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix) {L_Y : Matrix κ κ ℝ}
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r ≤ n) :
    lamX * rowLaplacianQuad K_X.outLaplacian
        (lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y) ≤
      ⟪lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y,
        spectralProj Φ_X hr * C - C⟫ := by
  let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y
  have hP_mem := lapOTMinimizer_mem hlamX hlamY hlam hne C
    (posSemidef_outLaplacian hKXsym hKXnn) hLY
  have hdiff := lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_obj_diff hlamX hlamY hlam hne C
    hKXsym hKXnn hLY hA ha_bc hEigX hr
  dsimp only at hdiff
  have hent : 0 ≤ lam * (matrixEntropy (spectralProj Φ_X hr * P) - matrixEntropy P) := by
    rw [spectralProj_mul_eq_rowBlockAvg hKXsym hKXnn hA hEigX hr P]
    exact mul_nonneg hlam.le (sub_nonneg.mpr
      (matrixEntropy_le_rowBlockAvg hA.isIndexPartition (Matrix.mem_transportPolytope.mp hP_mem).1))
  have hcol : lamY *
      (colLaplacianQuad L_Y (spectralProj Φ_X hr * P) - colLaplacianQuad L_Y P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlamY
      (sub_nonpos.mpr (colLaplacianQuad_spectralProj_mul_le hEigX.orth hr hLY P))
  linarith

/-- Sup-norm upper bound `lamX * ⟪π*, L_X π*⟫ ≤ ‖P_{X,r} C - C‖_∞` for `lapOTMinimizer`. -/
theorem lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_supNorm {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex κ)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix) {L_Y : Matrix κ κ ℝ}
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r ≤ n) :
    lamX * rowLaplacianQuad K_X.outLaplacian
        (lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y) ≤
      ‖fun i j ↦ (spectralProj Φ_X hr * C - C) i j‖ := by
  have hne := transportPolytope_nonempty ha hb
  exact (lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_inner hlamX hlamY hlam hne C
    hKXsym hKXnn hLY hA ha_bc hEigX hr).trans
    (inner_le_supNorm_of_mem_transportPolytope ha
      (lapOTMinimizer_mem hlamX hlamY hlam hne C (posSemidef_outLaplacian hKXsym hKXnn) hLY)
      (spectralProj Φ_X hr * C - C))

/-- Non-asymptotic row spectral projection bound
`‖π* - P_{X,r} π*‖_F^2 ≤ ‖P_{X,r} C - C‖_∞ / (lamX * μ_X r)` for the LapOT minimizer `π*`. -/
theorem norm_sq_lapOTMinimizer_sub_spectralProj_mul_le {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 < lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex κ)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix) {L_Y : Matrix κ κ ℝ}
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r < n) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y
    ‖P - spectralProj Φ_X hr.le * P‖ ^ 2 ≤
      ‖fun i j ↦ (spectralProj Φ_X hr.le * C - C) i j‖ / (lamX * μ_X ⟨r, hr⟩) := by
  intro P
  have hμ : 0 < μ_X ⟨r, hr⟩ := eigenvalue_pos_of_lt hKXsym hKXnn hA hEigX hr
  have hray :=
    rayleigh_tail_le_rowLaplacianQuad hEigX (posSemidef_outLaplacian hKXsym hKXnn) hr P
  have hsup := lamX_mul_rowLaplacianQuad_lapOTMinimizer_le_supNorm hlamX.le hlamY hlam ha hb C
    hKXsym hKXnn hLY hA ha_bc hEigX hr.le
  rw [le_div_iff₀ (mul_pos hlamX hμ)]
  calc ‖P - spectralProj Φ_X hr.le * P‖ ^ 2 * (lamX * μ_X ⟨r, hr⟩)
        = lamX * (μ_X ⟨r, hr⟩ * ‖P - spectralProj Φ_X hr.le * P‖ ^ 2) := by ring
    _ ≤ lamX * rowLaplacianQuad K_X.outLaplacian P := mul_le_mul_of_nonneg_left hray hlamX.le
    _ ≤ ‖fun i j ↦ (spectralProj Φ_X hr.le * C - C) i j‖ := hsup

/-- Non-asymptotic column spectral projection bound
`‖π* - π* P_{Y,s}‖_F^2 ≤ ‖C P_{Y,s} - C‖_∞ / (lamY * μ_Y s)` for the LapOT minimizer `π*`. -/
theorem norm_sq_lapOTMinimizer_sub_mul_spectralProj_le {ι : Type*} [Fintype ι] {m s : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 < lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix ι (Fin m) ℝ) {L_X : Matrix ι ι ℝ} (hLX : L_X.PosSemidef)
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ} (hKYsym : K_Y.IsSymm)
    (hKYnn : K_Y.IsNonnegWeightMatrix) {B : Fin s → Finset (Fin m)}
    (hB : IsComponentPartition (similarityGraph K_Y) B) (hb_bc : IsBlockConstant B b)
    (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y) (hs : s < m) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X K_Y.outLaplacian
    ‖P - P * spectralProj Φ_Y hs.le‖ ^ 2 ≤
      ‖fun i j ↦ (C * spectralProj Φ_Y hs.le - C) i j‖ / (lamY * μ_Y ⟨s, hs⟩) := by
  intro P
  have hLY : K_Y.outLaplacian.PosSemidef := posSemidef_outLaplacian hKYsym hKYnn
  have hrow := norm_sq_lapOTMinimizer_sub_spectralProj_mul_le hlamY hlamX hlam hb ha Cᵀ
    hKYsym hKYnn hLX hB hb_bc hEigY hs
  dsimp only at hrow
  rw [← transpose_lapOTMinimizer hlamX hlamY.le hlam (transportPolytope_nonempty ha hb) C hLX hLY]
    at hrow
  have hnorm : ‖Pᵀ - spectralProj Φ_Y hs.le * Pᵀ‖ = ‖P - P * spectralProj Φ_Y hs.le‖ := by
    rw [← frobenius_norm_transpose (P - P * spectralProj Φ_Y hs.le), Matrix.transpose_sub,
      Matrix.transpose_mul, (isSymm_spectralProj Φ_Y hs.le).eq]
  have hsup : ‖fun j i ↦ (spectralProj Φ_Y hs.le * Cᵀ - Cᵀ) j i‖ =
      ‖fun i j ↦ (C * spectralProj Φ_Y hs.le - C) i j‖ := by
    rw [show spectralProj Φ_Y hs.le * Cᵀ - Cᵀ = (C * spectralProj Φ_Y hs.le - C)ᵀ by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, (isSymm_spectralProj Φ_Y hs.le).eq],
      pi_norm_transpose]
  rwa [hnorm, hsup] at hrow

/-- Complete statement of the optimal-coupling block-averaging and spectral projection bounds:
for Laplacians `K_X.outLaplacian` and `K_Y.outLaplacian` with `r` and `s` connected components and
block-constant probability marginals `a` and `b`, `P_{X,r} π*` and `π* P_{Y,s}` equal the row and
column block-averages of `π*` and satisfy both non-asymptotic Frobenius deviation bounds. -/
theorem lapOTMinimizer_blockAvg_and_projection_bounds {n m r s : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix (Fin n) (Fin m) ℝ)
    {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K_X) A)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K_Y) B)
    (ha_bc : IsBlockConstant A a) (hb_bc : IsBlockConstant B b)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X)
    (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y) (hr : r < n) (hs : s < m) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian K_Y.outLaplacian
    spectralProj Φ_X hr.le * P = rowBlockAvg A P ∧
      P * spectralProj Φ_Y hs.le = colBlockAvg B P ∧
      ‖P - spectralProj Φ_X hr.le * P‖ ^ 2 ≤
        ‖fun i j ↦ (spectralProj Φ_X hr.le * C - C) i j‖ / (lamX * μ_X ⟨r, hr⟩) ∧
      ‖P - P * spectralProj Φ_Y hs.le‖ ^ 2 ≤
        ‖fun i j ↦ (C * spectralProj Φ_Y hs.le - C) i j‖ / (lamY * μ_Y ⟨s, hs⟩) :=
  ⟨spectralProj_mul_eq_rowBlockAvg hKXsym hKXnn hA hEigX hr.le _,
    mul_spectralProj_eq_colBlockAvg hKYsym hKYnn hB hEigY hs.le _,
    norm_sq_lapOTMinimizer_sub_spectralProj_mul_le hlamX hlamY.le hlam ha hb C hKXsym hKXnn
      (posSemidef_outLaplacian hKYsym hKYnn) hA ha_bc hEigX hr,
    norm_sq_lapOTMinimizer_sub_mul_spectralProj_le hlamX.le hlamY hlam ha hb C
      (posSemidef_outLaplacian hKXsym hKXnn) hKYsym hKYnn hB hb_bc hEigY hs⟩

/-! ### 5. Exact Block-Constancy and Nonnegative Rank Bounds under Cluster-Level Costs -/

/-- If `spectralProj Φ_X hr * C = C` (for any `r ≤ n`), then the LapOT minimizer `π*` satisfies
`π* = spectralProj Φ_X hr * π*`, is row block-constant on `A`, and has `nonnegRank π* ≤ r`. -/
theorem lapOTMinimizer_row_blockConstant_of_spectralProj_mul_eq {n r : ℕ} {κ : Type*} [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 < lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex κ)
    (C : Matrix (Fin n) κ ℝ) {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix) {L_Y : Matrix κ κ ℝ}
    (hLY : L_Y.PosSemidef) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K_X) A) (ha_bc : IsBlockConstant A a)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X) (hr : r ≤ n)
    (hC : spectralProj Φ_X hr * C = C) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian L_Y
    P = spectralProj Φ_X hr * P ∧ IsBlockConstant A P ∧ nonnegRank P ≤ r := by
  intro P
  have hP_mem := lapOTMinimizer_mem hlamX.le hlamY hlam (transportPolytope_nonempty ha hb) C
    (posSemidef_outLaplacian hKXsym hKXnn) hLY
  have hfix : P = spectralProj Φ_X hr * P := by
    rcases lt_or_eq_of_le hr with hr_lt | rfl
    · have hbd := norm_sq_lapOTMinimizer_sub_spectralProj_mul_le hlamX hlamY hlam ha hb C
        hKXsym hKXnn hLY hA ha_bc hEigX hr_lt
      dsimp only at hbd
      have hzero : (fun i j ↦ (spectralProj Φ_X hr_lt.le * C - C) i j) = 0 := by
        have hC' : spectralProj Φ_X hr_lt.le * C = C := hC
        ext i j; simp [hC']
      rw [hzero, norm_zero, zero_div] at hbd
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hbd (sq_nonneg _))))
    · rw [spectralProj_self hEigX.orth, Matrix.one_mul]
  have hbc :=
    (spectralProj_mul_eq_self_iff_isBlockConstant hKXsym hKXnn hA hEigX hr P).mp hfix.symm
  exact ⟨hfix, hbc, nonnegRank_le_of_isBlockConstant hA.isIndexPartition
    (Matrix.mem_transportPolytope.mp hP_mem).1 hbc⟩

/-- If `C * spectralProj Φ_Y hs = C` (for any `s ≤ m`), then the LapOT minimizer `π*` satisfies
`π* = π* * spectralProj Φ_Y hs`, is column block-constant on `B`, and has `nonnegRank π* ≤ s`. -/
theorem lapOTMinimizer_col_blockConstant_of_mul_spectralProj_eq {ι : Type*} [Fintype ι] {m s : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 < lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix ι (Fin m) ℝ) {L_X : Matrix ι ι ℝ} (hLX : L_X.PosSemidef)
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ} (hKYsym : K_Y.IsSymm)
    (hKYnn : K_Y.IsNonnegWeightMatrix) {B : Fin s → Finset (Fin m)}
    (hB : IsComponentPartition (similarityGraph K_Y) B) (hb_bc : IsBlockConstant B b)
    (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y) (hs : s ≤ m)
    (hC : C * spectralProj Φ_Y hs = C) :
    let P := lapOTMinimizer lamX lamY lam a b C L_X K_Y.outLaplacian
    P = P * spectralProj Φ_Y hs ∧ IsBlockConstant B Pᵀ ∧ nonnegRank P ≤ s := by
  intro P
  have hLY : K_Y.outLaplacian.PosSemidef := posSemidef_outLaplacian hKYsym hKYnn
  have hCT : spectralProj Φ_Y hs * Cᵀ = Cᵀ := by
    simpa [Matrix.transpose_mul, (isSymm_spectralProj Φ_Y hs).eq] using
      congrArg Matrix.transpose hC
  have hrow := lapOTMinimizer_row_blockConstant_of_spectralProj_mul_eq hlamY hlamX hlam hb ha Cᵀ
    hKYsym hKYnn hLX hB hb_bc hEigY hs hCT
  dsimp only at hrow
  have hP_mem := lapOTMinimizer_mem hlamX hlamY.le hlam (transportPolytope_nonempty ha hb) C hLX hLY
  rw [← transpose_lapOTMinimizer hlamX hlamY.le hlam (transportPolytope_nonempty ha hb) C hLX hLY,
    nonnegRank_transpose (Matrix.mem_transportPolytope.mp hP_mem).1] at hrow
  rcases hrow with ⟨hfixT, hbcT, hrk⟩
  exact ⟨by simpa [Matrix.transpose_mul, (isSymm_spectralProj Φ_Y hs).eq] using
    congrArg Matrix.transpose hfixT, hbcT, hrk⟩

/-- Equivalence of `P_{X,r} C = C ∧ C P_{Y,s} = C` and `P_{X,r} C P_{Y,s} = C`. -/
theorem spectralProj_mul_eq_and_mul_spectralProj_eq_iff {n m r s : ℕ}
    {Φ_X : Matrix (Fin n) (Fin n) ℝ} (hΦX : Φ_X ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hr : r ≤ n)
    {Φ_Y : Matrix (Fin m) (Fin m) ℝ} (hΦY : Φ_Y ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hs : s ≤ m)
    (C : Matrix (Fin n) (Fin m) ℝ) :
    (spectralProj Φ_X hr * C = C ∧ C * spectralProj Φ_Y hs = C) ↔
      spectralProj Φ_X hr * C * spectralProj Φ_Y hs = C := by
  refine ⟨fun ⟨hX, hY⟩ ↦ by rw [hX, hY], fun hXY ↦ ⟨?_, ?_⟩⟩
  · calc spectralProj Φ_X hr * C
        = (spectralProj Φ_X hr * spectralProj Φ_X hr) * C * spectralProj Φ_Y hs := by
          simpa [Matrix.mul_assoc] using congrArg (spectralProj Φ_X hr * ·) hXY.symm
      _ = C := by rw [spectralProj_mul_self hΦX hr, hXY]
  · calc C * spectralProj Φ_Y hs
        = spectralProj Φ_X hr * C * (spectralProj Φ_Y hs * spectralProj Φ_Y hs) := by
          simpa [Matrix.mul_assoc] using congrArg (· * spectralProj Φ_Y hs) hXY.symm
      _ = C := by rw [spectralProj_mul_self hΦY hs, hXY]

/-- If `spectralProj Φ_X hr * C * spectralProj Φ_Y hs = C` (for any `r ≤ n` and `s ≤ m`), then the
LapOT minimizer `π*` satisfies `π* = spectralProj Φ_X hr * π* * spectralProj Φ_Y hs`, is
block-constant on every product block `A α × B β`, and has `nonnegRank π* ≤ min r s`. -/
theorem lapOTMinimizer_blockConstant_of_spectralProj_mul_spectralProj_eq {n m r s : ℕ}
    {lamX lamY lam : ℝ} (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : a ∈ probSimplex (Fin n)) (hb : b ∈ probSimplex (Fin m))
    (C : Matrix (Fin n) (Fin m) ℝ)
    {K_X Φ_X : Matrix (Fin n) (Fin n) ℝ} {μ_X : Fin n → ℝ}
    {K_Y Φ_Y : Matrix (Fin m) (Fin m) ℝ} {μ_Y : Fin m → ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K_X) A)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K_Y) B)
    (ha_bc : IsBlockConstant A a) (hb_bc : IsBlockConstant B b)
    (hEigX : IsAscendingEigenDecomp K_X.outLaplacian Φ_X μ_X)
    (hEigY : IsAscendingEigenDecomp K_Y.outLaplacian Φ_Y μ_Y) (hr : r ≤ n) (hs : s ≤ m)
    (hC : spectralProj Φ_X hr * C * spectralProj Φ_Y hs = C) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian K_Y.outLaplacian
    P = spectralProj Φ_X hr * P * spectralProj Φ_Y hs ∧
      (∀ (α : Fin r) (β : Fin s), ∀ i₁ ∈ A α, ∀ i₂ ∈ A α, ∀ j₁ ∈ B β, ∀ j₂ ∈ B β,
        P i₁ j₁ = P i₂ j₂) ∧
      nonnegRank P ≤ min r s := by
  intro P
  rcases (spectralProj_mul_eq_and_mul_spectralProj_eq_iff hEigX.orth hr hEigY.orth hs C).mpr hC
    with ⟨hCX, hCY⟩
  rcases lapOTMinimizer_row_blockConstant_of_spectralProj_mul_eq hlamX hlamY.le hlam ha hb C
      hKXsym hKXnn (posSemidef_outLaplacian hKYsym hKYnn) hA ha_bc hEigX hr hCX with
    ⟨hfixX, hbcX, hrkX⟩
  rcases lapOTMinimizer_col_blockConstant_of_mul_spectralProj_eq hlamX.le hlamY hlam ha hb C
      (posSemidef_outLaplacian hKXsym hKXnn) hKYsym hKYnn hB hb_bc hEigY hs hCY with
    ⟨hfixY, hbcY, hrkY⟩
  refine ⟨by rw [← hfixX, ← hfixY], fun α β i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ ↦ ?_, le_min hrkX hrkY⟩
  exact (congrFun (isBlockConstant_iff.mp hbcX α i₁ hi₁ i₂ hi₂) j₁).trans
    (congrFun (isBlockConstant_iff.mp hbcY β j₁ hj₁ j₂ hj₂) i₂)

end Papers.arxiv_2607_16178
