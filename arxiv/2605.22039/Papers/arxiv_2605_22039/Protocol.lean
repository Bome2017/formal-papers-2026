module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panth, "Secure and Parallel
   Determinant Computation for Large-Scale Matrices in Edge Environments", arXiv:2605.22039,
   https://arxiv.org/abs/2605.22039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22039.Augmentation
public import Papers.arxiv_2605_22039.Authentication
public import Papers.arxiv_2605_22039.Obfuscation
public import Papers.arxiv_2605_22039.ParallelLU
public import Papers.arxiv_2605_22039.Rotation

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# End-to-End SPDC Framework Integrity

Integrates all six protocol stages of the Secure Parallel Determinant Computation (SPDC) framework
(Sections 3.1, 4, and 5.1 of Prajwal Panth, *Secure and Parallel Determinant Computation for
Large-Scale Matrices in Edge Environments*, `arXiv:2605.22039`):
`SeedGen` → `KeyGen` → `Cipher` (EWO + PRT) → `Augment & Parallelize` (`N`-server block LU) →
`Authenticate` (`Q₁`, `Q₂`, `Q₃`) → `Decipher` (repaired PRT sign + seed scaling).

## Main definitions

- `Papers.arxiv_2605_22039.partitionAugmented`: minimally augments an `n × n` ciphertext matrix
  `X` to `(n + minPadding n N) × (n + minPadding n N)` and partitions it into an `N × N` grid of
  `paddedBlockSize n N × paddedBlockSize n N` server blocks (`main.tex:631-680`).

## Main results

- `Papers.arxiv_2605_22039.det_assembleBlocks_partitionAugmented`: minimal padding and block
  partitioning preserve `det X`.
- `Papers.arxiv_2605_22039.spdc_end_to_end_ewd`, `spdc_end_to_end_ewm`: full end-to-end SPDC
  integrity theorems proving exact reconstruction, authentication acceptance (`Q₁`, `Q₂`, `Q₃`),
  and exact recovery of `det M` under repaired `N`-server parallel LU and repaired PRT deciphering.
- `Papers.arxiv_2605_22039.spdc_end_to_end_nonvacuity`: unconditional non-degenerate concrete
  witness (`n = 4`, `N = 3` servers, `minPadding 4 3 = 2`, `6 × 6` augmented matrix, `2 × 2` blocks,
  non-diagonal `M` with `det M = 144`, `v = (3, 2, 2, 2)`, `90°` rotation, nonzero padding row)
  inhabiting every hypothesis of `spdc_end_to_end_ewd` simultaneously.
-/

public section

namespace Papers.arxiv_2605_22039

/-- Augment an `n × n` ciphertext matrix `X` using minimal padding `minPadding n N` and partition
the resulting `(n + minPadding n N) × (n + minPadding n N)` matrix into an `N × N` grid of
`paddedBlockSize n N × paddedBlockSize n N` server blocks (`main.tex:631-680`). -/
def partitionAugmented {n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (Rpad : Matrix (Fin (minPadding n N)) (Fin n) ℝ) :
    Fin N → Fin N → Matrix (Fin (paddedBlockSize n N)) (Fin (paddedBlockSize n N)) ℝ :=
  splitBlocks
    (Matrix.reindex (finCongr (mul_paddedBlockSize n hN).symm)
      (finCongr (mul_paddedBlockSize n hN).symm)
      (augmentLowerBlock X Rpad))

/-- Minimal augmentation followed by `N × N` block partitioning preserves the determinant. -/
theorem det_assembleBlocks_partitionAugmented {n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (Rpad : Matrix (Fin (minPadding n N)) (Fin n) ℝ) :
    (assembleBlocks (partitionAugmented hN X Rpad)).det = X.det := by
  unfold partitionAugmented
  rw [assembleBlocks_splitBlocks, Matrix.det_reindex_self, det_augmentLowerBlock]

/-- **End-to-End SPDC Protocol Integrity (EWD + PRT)** (Sections 3.1, 4, and 5.1,
`main.tex:439-473, 526-1067`): given any `n × n` matrix `M`, `N > 0` servers, nonzero seed `ψ`,
valid blinding vector `v`, rotation index `k`, arbitrary lower padding block `Rpad`, and a valid
repaired `N`-server parallel block LU factorization `(L, U)` of `partitionAugmented hN (cipherEWD
v k M) Rpad`:
1. `assembleBlocks L * assembleBlocks U` reconstructs the augmented ciphertext exactly;
2. `Q₁`, `Q₂`, `Q₃` (both trace-sum and per-entry forms) vanish identically and pass any positive
   threshold `ε > 0`;
3. `decipherEWD` applied to the LU diagonal product recovers `det M` exactly. -/
theorem spdc_end_to_end_ewd {n N : ℕ} (hN : 0 < N)
    {ψ : ℝ} {v : Fin n → ℝ} (hv : IsBlindingVector ψ v) (hψ : ψ ≠ 0)
    (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (Rpad : Matrix (Fin (minPadding n N)) (Fin n) ℝ)
    {L U : Fin N → Fin N → Matrix (Fin (paddedBlockSize n N)) (Fin (paddedBlockSize n N)) ℝ}
    (hLU : IsParallelBlockLU (partitionAugmented hN (cipherEWD v k M) Rpad) L U) :
    let Xaug := assembleBlocks (partitionAugmented hN (cipherEWD v k M) Rpad)
    let Lfull := assembleBlocks L
    let Ufull := assembleBlocks U
    Lfull * Ufull = Xaug ∧
    (∀ r, authQ1 Lfull Ufull Xaug r = 0 ∧ authQ2 Lfull Ufull Xaug r = 0) ∧
    authQ3Sum Lfull Ufull Xaug = 0 ∧
    authQ3Abs Lfull Ufull Xaug = 0 ∧
    (∀ r {ε : ℝ}, 0 < ε →
      AuthenticatePasses (authQ2 Lfull Ufull Xaug r) ε ∧
      AuthenticatePasses (authQ3Sum Lfull Ufull Xaug) ε ∧
      AuthenticatePasses (authQ3Abs Lfull Ufull Xaug) ε) ∧
    decipherEWD n (∏ idx, (Lfull idx idx * Ufull idx idx)) ψ k = M.det := by
  intro Xaug Lfull Ufull
  have hmul : Lfull * Ufull = Xaug := hLU.mul_eq
  have hLtri : Lfull.IsLowerTriangular := hLU.isLowerTriangular
  have hUtri : Ufull.IsUpperTriangular := hLU.isUpperTriangular
  refine ⟨hmul,
    fun r ↦ ⟨authQ1_eq_zero_of_mul_eq hmul r, authQ2_eq_zero_of_mul_eq hmul r⟩,
    authQ3Sum_eq_zero_of_lu hLtri hUtri hmul,
    authQ3Abs_eq_zero_of_lu hLtri hUtri hmul,
    fun r {_ε} hε ↦ authenticatePasses_of_lu hLtri hUtri hmul r hε, ?_⟩
  rw [← hLU.det_eq_prod_diag, det_assembleBlocks_partitionAugmented,
    decipherEWD_cipherEWD hv hψ k M]

/-- **End-to-End SPDC Protocol Integrity (EWM + PRT)** (Sections 3.1, 4, and 5.1,
`main.tex:439-473, 526-1067`): exact EWM counterpart of `spdc_end_to_end_ewd`. -/
theorem spdc_end_to_end_ewm {n N : ℕ} (hN : 0 < N)
    {ψ : ℝ} {v : Fin n → ℝ} (hv : IsBlindingVector ψ v) (hψ : ψ ≠ 0)
    (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (Rpad : Matrix (Fin (minPadding n N)) (Fin n) ℝ)
    {L U : Fin N → Fin N → Matrix (Fin (paddedBlockSize n N)) (Fin (paddedBlockSize n N)) ℝ}
    (hLU : IsParallelBlockLU (partitionAugmented hN (cipherEWM v k M) Rpad) L U) :
    let Xaug := assembleBlocks (partitionAugmented hN (cipherEWM v k M) Rpad)
    let Lfull := assembleBlocks L
    let Ufull := assembleBlocks U
    Lfull * Ufull = Xaug ∧
    (∀ r, authQ1 Lfull Ufull Xaug r = 0 ∧ authQ2 Lfull Ufull Xaug r = 0) ∧
    authQ3Sum Lfull Ufull Xaug = 0 ∧
    authQ3Abs Lfull Ufull Xaug = 0 ∧
    (∀ r {ε : ℝ}, 0 < ε →
      AuthenticatePasses (authQ2 Lfull Ufull Xaug r) ε ∧
      AuthenticatePasses (authQ3Sum Lfull Ufull Xaug) ε ∧
      AuthenticatePasses (authQ3Abs Lfull Ufull Xaug) ε) ∧
    decipherEWM n (∏ idx, (Lfull idx idx * Ufull idx idx)) ψ k = M.det := by
  intro Xaug Lfull Ufull
  have hmul : Lfull * Ufull = Xaug := hLU.mul_eq
  have hLtri : Lfull.IsLowerTriangular := hLU.isLowerTriangular
  have hUtri : Ufull.IsUpperTriangular := hLU.isUpperTriangular
  refine ⟨hmul,
    fun r ↦ ⟨authQ1_eq_zero_of_mul_eq hmul r, authQ2_eq_zero_of_mul_eq hmul r⟩,
    authQ3Sum_eq_zero_of_lu hLtri hUtri hmul,
    authQ3Abs_eq_zero_of_lu hLtri hUtri hmul,
    fun r {_ε} hε ↦ authenticatePasses_of_lu hLtri hUtri hmul r hε, ?_⟩
  rw [← hLU.det_eq_prod_diag, det_assembleBlocks_partitionAugmented,
    decipherEWM_cipherEWM hv hψ k M]

private lemma reindex_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℝ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact Matrix.mul_apply.symm

/-- **Unconditional Non-Degenerate End-to-End SPDC Witness**: instantiates all hypotheses of
`spdc_end_to_end_ewd` simultaneously on Example 1's dimensions (`n = 4`, `N = 3` servers,
`minPadding 4 3 = 2`, `paddedBlockSize 4 3 = 2`, augmented `6 × 6` matrix) with a non-diagonal
matrix `M` (`det M = 144`), non-constant blinding vector `v = (3, 2, 2, 2)` (`ψ = 24`), `90°`
rotation (`k = 1 = rotationDegree 0`), nonzero padding block `Rpad ≠ 0`, and non-diagonal
`3`-server parallel block LU factors `L, U`, recovering `det M = 144`. -/
theorem spdc_end_to_end_nonvacuity :
    ∃ (ψ : ℝ) (v : Fin 4 → ℝ) (k : ℕ) (M : Matrix (Fin 4) (Fin 4) ℝ)
      (Rpad : Matrix (Fin (minPadding 4 3)) (Fin 4) ℝ)
      (L U : Fin 3 → Fin 3 → Matrix (Fin (paddedBlockSize 4 3)) (Fin (paddedBlockSize 4 3)) ℝ),
      ψ ≠ 0 ∧ IsBlindingVector ψ v ∧ k = rotationDegree 0 ∧
      Rpad ≠ 0 ∧ M.det = 144 ∧
      IsParallelBlockLU (partitionAugmented (by decide : 0 < 3) (cipherEWD v k M) Rpad) L U ∧
      decipherEWD 4
        (∏ idx, (assembleBlocks L idx idx * assembleBlocks U idx idx)) ψ k = 144 := by
  let v : Fin 4 → ℝ := fun i ↦ if i = 0 then 3 else 2
  have hv : IsBlindingVector (24 : ℝ) v := by
    rw [isBlindingVector_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [v]⟩
    rw [Fin.prod_univ_four]
    simp [v]
    norm_num
  let L₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  let U₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2
    else if i = 2 ∧ j = 2 then 3
    else if i = j then 1
    else if i = 0 ∧ j = 1 then 1
    else 0
  let X₀ : Matrix (Fin 4) (Fin 4) ℝ := L₀ * U₀
  let M : Matrix (Fin 4) (Fin 4) ℝ := ewmMatrix v (rotate270 X₀)
  let R0 : Matrix (Fin (minPadding 4 3)) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j = 0 then 1 else 0
  let Rpad : Matrix (Fin (minPadding 4 3)) (Fin 4) ℝ := R0 * U₀
  have hL₀ : L₀.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L₀]
  have hU₀ : U₀.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [U₀]
  have hcipher : cipherEWD v 1 M = X₀ := by
    have hewd : ewdMatrix v M = rotate270 X₀ := by
      ext i j
      rw [ewdMatrix_apply]
      dsimp only [M]
      rw [ewmMatrix_apply]
      exact mul_div_cancel_right₀ _ (hv.ne_zero (by norm_num) i)
    rw [cipherEWD_eq, rotateQuarter_one, hewd, rotate90_rotate270]
  have hX₀det : X₀.det = 6 := by
    dsimp only [X₀]
    rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L₀ hL₀,
      Matrix.det_of_isUpperTriangular hU₀, Fin.prod_univ_four, Fin.prod_univ_four]
    simp [L₀, U₀]
    norm_num
  have hMdet : M.det = 144 := by
    dsimp only [M]
    rw [det_ewmMatrix, hv.prod_eq, det_rotate270_of_mod_four_eq_zero_or_one (Or.inl rfl), hX₀det]
    norm_num
  have hpad_pos : 0 < minPadding 4 3 := by
    rw [example_three_server_four_by_four.1]
    decide
  have hRpad_ne : Rpad ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h ⟨0, hpad_pos⟩) 0
    dsimp only [Rpad] at h00
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h00
    simp [R0, U₀] at h00
  let e : Fin (4 + minPadding 4 3) ≃ Fin (3 * paddedBlockSize 4 3) :=
    finCongr (mul_paddedBlockSize 4 (by decide : 0 < 3)).symm
  let Lfull : Matrix (Fin (3 * paddedBlockSize 4 3)) (Fin (3 * paddedBlockSize 4 3)) ℝ :=
    Matrix.reindex e e (augmentLowerBlock L₀ R0)
  let Ufull : Matrix (Fin (3 * paddedBlockSize 4 3)) (Fin (3 * paddedBlockSize 4 3)) ℝ :=
    Matrix.reindex e e (augmentLowerBlock U₀ 0)
  have hLfull_tri : Lfull.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    dsimp only [Lfull]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hij' : e.symm i < e.symm j := by
      simpa only [Fin.lt_def, e, finCongr_symm, finCongr_apply, Fin.val_cast] using hij
    exact isLowerTriangular_augmentLowerBlock hL₀ R0 hij'
  have hUfull_tri : Ufull.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    dsimp only [Ufull]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hij' : e.symm j < e.symm i := by
      simpa only [Fin.lt_def, e, finCongr_symm, finCongr_apply, Fin.val_cast] using hij
    exact isUpperTriangular_augmentLowerBlock_zero hU₀ hij'
  have hprod_full : Lfull * Ufull =
      assembleBlocks (partitionAugmented (by decide : 0 < 3) (cipherEWD v 1 M) Rpad) := by
    rw [hcipher]
    unfold partitionAugmented
    rw [assembleBlocks_splitBlocks]
    dsimp only [Lfull, Ufull, X₀, Rpad]
    rw [reindex_mul_self, augmentLowerBlock_mul_zero]
  have hPLU : IsParallelBlockLU
      (partitionAugmented (by decide : 0 < 3) (cipherEWD v 1 M) Rpad)
      (splitBlocks Lfull) (splitBlocks Ufull) :=
    isParallelBlockLU_of_full_lu hLfull_tri hUfull_tri hprod_full
  have hend := spdc_end_to_end_ewd (by decide : 0 < 3) hv (by norm_num) 1 M Rpad hPLU
  refine ⟨24, v, 1, M, Rpad, splitBlocks Lfull, splitBlocks Ufull,
    by norm_num, hv, rotationDegree_zero.symm, hRpad_ne, hMdet, hPLU, ?_⟩
  rw [← hMdet]
  exact hend.2.2.2.2.2

end Papers.arxiv_2605_22039
