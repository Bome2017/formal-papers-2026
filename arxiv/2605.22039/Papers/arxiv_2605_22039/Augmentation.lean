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

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Matrix Augmentation and Minimal Server-Aligned Padding

Formalization of Section 2.2 ("Matrix Augmentation", `main.tex:383-411`) and Section 4.4.1
("Matrix Partitioning and Augmentation", `main.tex:631-662`) of Prajwal Panth,
*Secure and Parallel Determinant Computation for Large-Scale Matrices in Edge Environments*
(`arXiv:2605.22039`).

## Main definitions

- `Papers.arxiv_2605_22039.augmentLower`, `augmentUpper`: single-step `(n + 1) × (n + 1)`
  determinant-preserving border augmentations (`main.tex:386-405`).
- `Papers.arxiv_2605_22039.augmentLowerBlock`, `augmentUpperBlock`: multi-step
  `(n + p) × (n + p)` block-triangular augmentations (`main.tex:631-639`).
- `Papers.arxiv_2605_22039.minPadding`, `paddedBlockSize`: minimal padding `p` ensuring
  `N ∣ n + p` and `(n + p) / N > 1` (`main.tex:632-639`).

## Main results

- `Papers.arxiv_2605_22039.det_augmentLower`, `det_augmentUpper`: single-step augmentation
  preserves the determinant (`main.tex:394`).
- `Papers.arxiv_2605_22039.det_augmentLowerBlock`, `det_augmentUpperBlock`: `p`-step block
  augmentation preserves the determinant (`main.tex:631-639`).
- `Papers.arxiv_2605_22039.dvd_add_minPadding`, `one_lt_paddedBlockSize`, `minPadding_le`,
  `minPadding_eq_zero_iff`: existence, exactness, and minimality of `minPadding`.
- `Papers.arxiv_2605_22039.example_three_server_four_by_four`,
  `example_two_server_six_by_six`: verification of Examples 1 and 2 (`main.tex:643-660`).
-/

public section

namespace Papers.arxiv_2605_22039

section MatrixAugmentation

variable {n p : ℕ} {R : Type*}

/-- Block lower-triangular `(n + p) × (n + p)` augmentation placing `A` in the upper-left
`n × n` block, `0` in the upper-right `n × p` block, arbitrary `Rblk` in the lower-left
`p × n` block, and the `p × p` identity matrix in the lower-right block (`main.tex:398-404,
631-639`). -/
def augmentLowerBlock [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Rblk : Matrix (Fin p) (Fin n) R) :
    Matrix (Fin (n + p)) (Fin (n + p)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A 0 Rblk (1 : Matrix (Fin p) (Fin p) R))

/-- Block upper-triangular `(n + p) × (n + p)` augmentation placing `A` in the upper-left
`n × n` block, arbitrary `Cblk` in the upper-right `n × p` block, `0` in the lower-left
`p × n` block, and the `p × p` identity matrix in the lower-right block (`main.tex:386-394`). -/
def augmentUpperBlock [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Cblk : Matrix (Fin n) (Fin p) R) :
    Matrix (Fin (n + p)) (Fin (n + p)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A Cblk 0 (1 : Matrix (Fin p) (Fin p) R))

/-- Single-step lower-bordered `(n + 1) × (n + 1)` augmentation with zero final column above
entry `(n, n) = 1` and arbitrary final row `r` (`main.tex:386-405`). -/
def augmentLower [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  augmentLowerBlock A (Matrix.of fun (_ : Fin 1) j ↦ r j)

/-- Single-step upper-bordered `(n + 1) × (n + 1)` augmentation with zero final row left of
entry `(n, n) = 1` and arbitrary final column `c` (`main.tex:386-394`). -/
def augmentUpper [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  augmentUpperBlock A (Matrix.of fun i (_ : Fin 1) ↦ c i)

/-- The upper-left `n × n` block of `augmentLowerBlock A Rblk` equals `A`. -/
@[simp]
theorem augmentLowerBlock_castAdd_castAdd [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Rblk : Matrix (Fin p) (Fin n) R) (i j : Fin n) :
    augmentLowerBlock A Rblk (Fin.castAdd p i) (Fin.castAdd p j) = A i j := by
  simp only [augmentLowerBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

/-- The upper-right `n × p` block of `augmentLowerBlock A Rblk` is zero. -/
@[simp]
theorem augmentLowerBlock_castAdd_natAdd [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Rblk : Matrix (Fin p) (Fin n) R) (i : Fin n) (j : Fin p) :
    augmentLowerBlock A Rblk (Fin.castAdd p i) (Fin.natAdd n j) = 0 := by
  simp only [augmentLowerBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- The lower-left `p × n` block of `augmentLowerBlock A Rblk` equals `Rblk`. -/
@[simp]
theorem augmentLowerBlock_natAdd_castAdd [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Rblk : Matrix (Fin p) (Fin n) R) (i : Fin p) (j : Fin n) :
    augmentLowerBlock A Rblk (Fin.natAdd n i) (Fin.castAdd p j) = Rblk i j := by
  simp only [augmentLowerBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₂₁]

/-- The lower-right `p × p` block of `augmentLowerBlock A Rblk` is the identity matrix. -/
@[simp]
theorem augmentLowerBlock_natAdd_natAdd [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Rblk : Matrix (Fin p) (Fin n) R) (i j : Fin p) :
    augmentLowerBlock A Rblk (Fin.natAdd n i) (Fin.natAdd n j) =
      (1 : Matrix (Fin p) (Fin p) R) i j := by
  simp only [augmentLowerBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

/-- The upper-left `n × n` block of `augmentUpperBlock A Cblk` equals `A`. -/
@[simp]
theorem augmentUpperBlock_castAdd_castAdd [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Cblk : Matrix (Fin n) (Fin p) R) (i j : Fin n) :
    augmentUpperBlock A Cblk (Fin.castAdd p i) (Fin.castAdd p j) = A i j := by
  simp only [augmentUpperBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

/-- The upper-right `n × p` block of `augmentUpperBlock A Cblk` equals `Cblk`. -/
@[simp]
theorem augmentUpperBlock_castAdd_natAdd [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Cblk : Matrix (Fin n) (Fin p) R) (i : Fin n) (j : Fin p) :
    augmentUpperBlock A Cblk (Fin.castAdd p i) (Fin.natAdd n j) = Cblk i j := by
  simp only [augmentUpperBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₂]

/-- The lower-left `p × n` block of `augmentUpperBlock A Cblk` is zero. -/
@[simp]
theorem augmentUpperBlock_natAdd_castAdd [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Cblk : Matrix (Fin n) (Fin p) R) (i : Fin p) (j : Fin n) :
    augmentUpperBlock A Cblk (Fin.natAdd n i) (Fin.castAdd p j) = 0 := by
  simp only [augmentUpperBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- The lower-right `p × p` block of `augmentUpperBlock A Cblk` is the identity matrix. -/
@[simp]
theorem augmentUpperBlock_natAdd_natAdd [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (Cblk : Matrix (Fin n) (Fin p) R) (i j : Fin p) :
    augmentUpperBlock A Cblk (Fin.natAdd n i) (Fin.natAdd n j) =
      (1 : Matrix (Fin p) (Fin p) R) i j := by
  simp only [augmentUpperBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

/-- Bottom-right entry of `augmentLower A r` equals `1` (`main.tex:390`). -/
@[simp]
theorem augmentLower_last_last [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    augmentLower A r (Fin.last n) (Fin.last n) = 1 := by
  have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    ext
    simp only [Fin.val_last, Fin.val_natAdd, Fin.val_zero, add_zero]
  rw [hlast, augmentLower, augmentLowerBlock_natAdd_natAdd, Matrix.one_apply_eq]

/-- Bottom-right entry of `augmentUpper A c` equals `1` (`main.tex:390`). -/
@[simp]
theorem augmentUpper_last_last [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    augmentUpper A c (Fin.last n) (Fin.last n) = 1 := by
  have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    ext
    simp only [Fin.val_last, Fin.val_natAdd, Fin.val_zero, add_zero]
  rw [hlast, augmentUpper, augmentUpperBlock_natAdd_natAdd, Matrix.one_apply_eq]

/-- Multi-step block lower-triangular augmentation preserves the determinant
(`main.tex:631-639`). -/
theorem det_augmentLowerBlock [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (Rblk : Matrix (Fin p) (Fin n) R) :
    (augmentLowerBlock A Rblk).det = A.det := by
  rw [augmentLowerBlock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one]

/-- Multi-step block upper-triangular augmentation preserves the determinant. -/
theorem det_augmentUpperBlock [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (Cblk : Matrix (Fin n) (Fin p) R) :
    (augmentUpperBlock A Cblk).det = A.det := by
  rw [augmentUpperBlock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one]

/-- **Matrix Augmentation Theorem — lower-bordered case** (`main.tex:386-405`):
augmenting `A` by a zero column, an arbitrary row `r`, and bottom-right `1` preserves `det A`. -/
theorem det_augmentLower [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    (augmentLower A r).det = A.det :=
  det_augmentLowerBlock A _

/-- **Matrix Augmentation Theorem — upper-bordered case** (`main.tex:386-394`):
augmenting `A` by a zero row, an arbitrary column `c`, and bottom-right `1` preserves `det A`. -/
theorem det_augmentUpper [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    (augmentUpper A c).det = A.det :=
  det_augmentUpperBlock A _

/-- Multiplying a lower-bordered augmentation by a block-diagonal upper augmentation. -/
theorem augmentLowerBlock_mul_zero [CommRing R]
    (L₀ U₀ : Matrix (Fin n) (Fin n) R) (Rblk : Matrix (Fin p) (Fin n) R) :
    augmentLowerBlock L₀ Rblk * augmentLowerBlock U₀ (0 : Matrix (Fin p) (Fin n) R) =
      augmentLowerBlock (L₀ * U₀) (Rblk * U₀) := by
  unfold augmentLowerBlock
  ext idx jdx
  obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective idx
  obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective jdx
  rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hmul :
      (∑ k : Fin n ⊕ Fin p,
        Matrix.fromBlocks L₀ 0 Rblk (1 : Matrix (Fin p) (Fin p) R) si k *
        Matrix.fromBlocks U₀ 0 (0 : Matrix (Fin p) (Fin n) R)
          (1 : Matrix (Fin p) (Fin p) R) k sj) =
      (Matrix.fromBlocks L₀ 0 Rblk (1 : Matrix (Fin p) (Fin p) R) *
        Matrix.fromBlocks U₀ 0 (0 : Matrix (Fin p) (Fin n) R)
          (1 : Matrix (Fin p) (Fin p) R)) si sj :=
    Matrix.mul_apply.symm
  rw [hmul, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]

/-- Lower-bordered block augmentation of a lower-triangular matrix is lower triangular. -/
theorem isLowerTriangular_augmentLowerBlock [Zero R] [One R]
    {L₀ : Matrix (Fin n) (Fin n) R} (hL₀ : L₀.IsLowerTriangular)
    (Rblk : Matrix (Fin p) (Fin n) R) :
    (augmentLowerBlock L₀ Rblk).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
  cases si with
  | inl a =>
    cases sj with
    | inl b =>
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, augmentLowerBlock_castAdd_castAdd]
      have hab : a < b := by
        simpa only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] using hij
      exact hL₀ hab
    | inr b =>
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, augmentLowerBlock_castAdd_natAdd]
  | inr a =>
    cases sj with
    | inl b =>
      exfalso
      have h1 : (finSumFinEquiv (Sum.inr a : Fin n ⊕ Fin p)).val = n + a.val := by
        simp [finSumFinEquiv_apply_right]
      have h2 : (finSumFinEquiv (Sum.inl b : Fin n ⊕ Fin p)).val = b.val := by
        simp [finSumFinEquiv_apply_left]
      have hb : b.val < n := b.2
      rw [Fin.lt_def, h1, h2] at hij
      omega
    | inr b =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, augmentLowerBlock_natAdd_natAdd]
      have hab : a < b := by
        rw [Fin.lt_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd,
          Fin.val_natAdd] at hij
        exact Nat.lt_of_add_lt_add_left hij
      exact Matrix.one_apply_ne (ne_of_lt hab)

/-- Zero-bordered block augmentation of an upper-triangular matrix is upper triangular. -/
theorem isUpperTriangular_augmentLowerBlock_zero [Zero R] [One R]
    {U₀ : Matrix (Fin n) (Fin n) R} (hU₀ : U₀.IsUpperTriangular) :
    (augmentLowerBlock U₀ (0 : Matrix (Fin p) (Fin n) R)).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
  cases si with
  | inl a =>
    cases sj with
    | inl b =>
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, augmentLowerBlock_castAdd_castAdd]
      have hba : b < a := by
        simpa only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] using hij
      exact hU₀ hba
    | inr b =>
      exfalso
      have h1 : (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin p)).val = a.val := by
        simp [finSumFinEquiv_apply_left]
      have h2 : (finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin p)).val = n + b.val := by
        simp [finSumFinEquiv_apply_right]
      have ha : a.val < n := a.2
      rw [Fin.lt_def, h1, h2] at hij
      omega
  | inr a =>
    cases sj with
    | inl b =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, augmentLowerBlock_natAdd_castAdd,
        Matrix.zero_apply]
    | inr b =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, augmentLowerBlock_natAdd_natAdd]
      have hba : b < a := by
        rw [Fin.lt_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd,
          Fin.val_natAdd] at hij
        exact Nat.lt_of_add_lt_add_left hij
      exact Matrix.one_apply_ne (ne_of_gt hba)

end MatrixAugmentation

section MinimalPadding

/-- Minimal non-negative padding `p` such that `(n + p)` is divisible by the number of servers `N`
and the resulting block dimension `(n + p) / N` is strictly greater than `1` (`main.tex:632-639`,
with `p = 0` when `n` already satisfies both conditions as in Example 2, `main.tex:652-660`). -/
def minPadding (n N : ℕ) : ℕ :=
  if n < 2 * N then 2 * N - n else (N - n % N) % N

/-- Submatrix block dimension `(n + minPadding n N) / N` assigned to each block of the `N × N`
server grid (`main.tex:639`). -/
def paddedBlockSize (n N : ℕ) : ℕ :=
  (n + minPadding n N) / N

/-- The augmented dimension `n + minPadding n N` is divisible by `N` (`main.tex:635`). -/
theorem dvd_add_minPadding (n : ℕ) {N : ℕ} (hN : 0 < N) :
    N ∣ n + minPadding n N := by
  unfold minPadding
  split_ifs with hlt
  · have hsum : n + (2 * N - n) = N * 2 := by omega
    rw [hsum]
    exact dvd_mul_right N 2
  · by_cases hmod : n % N = 0
    · have hzero : (N - n % N) % N = 0 := by rw [hmod, Nat.sub_zero, Nat.mod_self]
      rw [hzero, add_zero]
      exact Nat.dvd_of_mod_eq_zero hmod
    · have hlt_mod : n % N < N := Nat.mod_lt n hN
      have hpos : 0 < N - n % N := by omega
      have hlt_sub : N - n % N < N := by omega
      rw [Nat.mod_eq_of_lt hlt_sub]
      refine ⟨n / N + 1, ?_⟩
      have hdiv := Nat.div_add_mod n N
      have hsucc : N * (n / N + 1) = N * (n / N) + N := Nat.mul_succ N (n / N)
      omega

/-- The augmented submatrix block size satisfies `(n + minPadding n N) / N > 1`
(`main.tex:636`). -/
theorem one_lt_paddedBlockSize (n : ℕ) {N : ℕ} (hN : 0 < N) :
    1 < paddedBlockSize n N := by
  unfold paddedBlockSize minPadding
  split_ifs with hlt
  · have hsum : n + (2 * N - n) = 2 * N := by omega
    rw [hsum, Nat.mul_div_cancel _ hN]
    decide
  · have hge : 2 * N ≤ n + (N - n % N) % N := by omega
    have hdiv : 2 ≤ (n + (N - n % N) % N) / N := by
      calc
        2 = (2 * N) / N := (Nat.mul_div_cancel 2 hN).symm
        _ ≤ (n + (N - n % N) % N) / N := Nat.div_le_div_right hge
    omega

/-- Exact factorization `N * paddedBlockSize n N = n + minPadding n N` (`main.tex:639`). -/
theorem mul_paddedBlockSize (n : ℕ) {N : ℕ} (hN : 0 < N) :
    N * paddedBlockSize n N = n + minPadding n N :=
  Nat.mul_div_cancel' (dvd_add_minPadding n hN)

/-- `minPadding n N` is the minimum non-negative integer satisfying `N ∣ n + p` and
`(n + p) / N > 1` (`main.tex:632-637`). -/
theorem minPadding_le (n : ℕ) {N p : ℕ} (hN : 0 < N)
    (hdvd : N ∣ n + p) (hgt : 1 < (n + p) / N) :
    minPadding n N ≤ p := by
  rcases hdvd with ⟨q, hq⟩
  have hq_ge : 2 ≤ q := by
    have hdiv : (n + p) / N = q := by
      rw [hq, Nat.mul_div_right q hN]
    omega
  unfold minPadding
  split_ifs with hlt
  · have hge : 2 * N ≤ n + p := by
      calc
        2 * N ≤ q * N := Nat.mul_le_mul_right N hq_ge
        _ = N * q := Nat.mul_comm q N
        _ = n + p := hq.symm
    omega
  · by_cases hmod : n % N = 0
    · have hzero : (N - n % N) % N = 0 := by rw [hmod, Nat.sub_zero, Nat.mod_self]
      rw [hzero]
      exact Nat.zero_le p
    · have hlt_mod : n % N < N := Nat.mod_lt n hN
      have hlt_sub : N - n % N < N := by omega
      rw [Nat.mod_eq_of_lt hlt_sub]
      have hdiv := Nat.div_add_mod n N
      have hq_gt : n / N < q := by
        by_contra hle
        have hqle : q ≤ n / N := Nat.le_of_not_lt hle
        have hmul : N * q ≤ N * (n / N) := Nat.mul_le_mul_left N hqle
        omega
      have hq_ge' : n / N + 1 ≤ q := hq_gt
      have hmul : N * (n / N + 1) ≤ N * q := Nat.mul_le_mul_left N hq_ge'
      have hsucc : N * (n / N + 1) = N * (n / N) + N := Nat.mul_succ N (n / N)
      omega

/-- Zero padding is needed if and only if `N ∣ n` and `n / N > 1` (`main.tex:632-637, 658`). -/
theorem minPadding_eq_zero_iff (n : ℕ) {N : ℕ} (hN : 0 < N) :
    minPadding n N = 0 ↔ N ∣ n ∧ 1 < n / N := by
  constructor
  · intro h0
    have hdvd := dvd_add_minPadding n hN
    have hgt := one_lt_paddedBlockSize n hN
    unfold paddedBlockSize at hgt
    rw [h0, add_zero] at hdvd hgt
    exact ⟨hdvd, hgt⟩
  · rintro ⟨hdvd, hgt⟩
    have hle := minPadding_le n hN (p := 0) (by simpa only [add_zero] using hdvd)
      (by simpa only [add_zero] using hgt)
    exact Nat.eq_zero_of_le_zero hle

/-- Verification of Example 1 (`main.tex:643-649`): for `N = 3` servers and a `4 × 4` matrix,
`minPadding 4 3 = 2`, producing a `6 × 6` augmented matrix with `2 × 2` blocks. -/
theorem example_three_server_four_by_four :
    minPadding 4 3 = 2 ∧ 4 + minPadding 4 3 = 6 ∧ paddedBlockSize 4 3 = 2 := by
  decide

/-- Verification of Example 2 (`main.tex:652-660`): for `N = 2` servers and a `6 × 6` matrix,
`minPadding 6 2 = 0`, producing `3 × 3` blocks. -/
theorem example_two_server_six_by_six :
    minPadding 6 2 = 0 ∧ 6 + minPadding 6 2 = 6 ∧ paddedBlockSize 6 2 = 3 := by
  decide

end MinimalPadding

end Papers.arxiv_2605_22039
