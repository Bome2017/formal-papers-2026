module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov, "Perfectly equidistributed
Quasi-Monte Carlo sequences from Artin-Schreier polynomials", arXiv:2607.15141 (v1),
https://arxiv.org/abs/2607.15141v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2607_15141.SobolRecurrence

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Characteristic Pascal Powers and Diagonal-Conjugated Initializations

This module formalizes the tensorized Pascal characteristic matrix theorem for consecutive
polynomials from Section 4 (Lemma 1 `\label{lemma:pascal}` and Eq. `\label{eq:rec}`), its
arbitrary-size top-left truncation via `QMC.subMatrix` (including the initialization-unrestricted
right-factorization against the identity-initialized Sobol' matrix), and the diagonal-conjugated
Pascal initialization identity from Section 6 (first half of the proof of Proposition 3
`\label{prop:init}`, lines 673–696) of Bonneel, Coeurjolly, and Ostromoukhov
(arXiv:2607.15141v1), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_15141.pascalTensorBlock`,
  `Papers.arxiv_2607_15141.eq_pascalTensorBlock_of_rec`,
  `Papers.arxiv_2607_15141.tensorPascalInfinite`,
  `Papers.arxiv_2607_15141.subMatrix_tensorPascalInfinite_submatrix_finProdEquiv`: infinite
  block matrix $\mathcal{P}^\alpha \otimes K_0$, Eq. `\label{eq:rec}` uniqueness, and scalar
  flattening via `QMC.subMatrix`.
* `Papers.arxiv_2607_15141.sum_pascalTensorBlock_mul_sobolBlock`,
  `Papers.arxiv_2607_15141.sobolMatrix_mul_eq_kronecker_pascalMatrix`,
  `characteristicMatrix_block_eq_kronecker_pascalMatrix`: Lemma 1, yielding $\mathcal{P}^{c_1 -
  c_2} \otimes (W_2 W_1^{-1})$ on size
  $m e \times m e$.
* `Papers.arxiv_2607_15141.sobolMatrix_eq_subMatrix_tensorPascalInfinite_mul`,
  `Papers.arxiv_2607_15141.sobolMatrix_mul_inv_eq_subMatrix_tensorPascalInfinite`,
  `Papers.arxiv_2607_15141.sobolMatrix_eq_subMatrix_tensorPascalInfinite_mul_one`,
  `Papers.arxiv_2607_15141.sobolMatrix_mul_inv_one_eq_subMatrix_tensorPascalInfinite`:
  arbitrary-$m$ Lemma 1 factorizations for upper-triangular $W_1$ and for arbitrary $W$ against
  the identity-initialized Sobol' matrix.
* `Papers.arxiv_2607_15141.pascalConjInit`, `Papers.arxiv_2607_15141.periodicDiag`,
  `Papers.arxiv_2607_15141.subMatrix_tensorPascalInfinite_pascalConjInit_eq`: Proposition 3
  initialization $W(c) = D \mathcal{P}^c_{[b \times b]} D^{-1}$ and self-similarity reduction
  $K^{(\alpha_i)}_{[m \times m]} = \Delta \mathcal{P}^{\alpha_i}_{[m \times m]} \Delta^{-1}$.

## Source correspondence

* Section 4, Lemma 1 & Eq. `\label{eq:rec}` (lines 390–428):
  `pascalTensorBlock`, `eq_pascalTensorBlock_of_rec`, `tensorPascalInfinite`,
  `subMatrix_tensorPascalInfinite_submatrix_finProdEquiv`, `sum_pascalTensorBlock_mul_sobolBlock`,
  `sobolMatrix_mul_eq_kronecker_pascalMatrix`,
  `characteristicMatrix_block_eq_kronecker_pascalMatrix`,
  `sobolMatrix_eq_subMatrix_tensorPascalInfinite_mul`,
  `sobolMatrix_mul_inv_eq_subMatrix_tensorPascalInfinite`,
  `sobolMatrix_eq_subMatrix_tensorPascalInfinite_mul_one`,
  `sobolMatrix_mul_inv_one_eq_subMatrix_tensorPascalInfinite`.
* Section 6, proof of Proposition 3 (`\label{prop:init}`, lines 631, 673–696):
  `pascalConjInit`, `periodicDiag`, `subMatrix_tensorPascalInfinite_pascalConjInit_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15141

open Matrix Polynomial

/-! ### 1. Tensorized Pascal Blocks and Eq. `\label{eq:rec}` -/

section PascalTensorBlock

variable {R : Type*} [CommRing R] {e : ℕ}

/-- The $(i, j)$-th $e \times e$ block $\binom{j}{i} \alpha^{j - i} K_0$ of the infinite
tensorized Pascal matrix $\mathcal{P}^\alpha \otimes K_0$. -/
def pascalTensorBlock (α : R) (K₀ : Matrix (Fin e) (Fin e) R) (i j : ℕ) :
    Matrix (Fin e) (Fin e) R :=
  (((Nat.choose j i : ℕ) : R) * α ^ (j - i)) • K₀

/-- Defining equation for `pascalTensorBlock`. -/
theorem pascalTensorBlock_def (α : R) (K₀ : Matrix (Fin e) (Fin e) R) (i j : ℕ) :
    pascalTensorBlock α K₀ i j = (((Nat.choose j i : ℕ) : R) * α ^ (j - i)) • K₀ := by rfl

/-- Entry formula for `pascalTensorBlock`. -/
@[simp, grind =]
theorem pascalTensorBlock_apply (α : R) (K₀ : Matrix (Fin e) (Fin e) R) (i j : ℕ)
    (r c : Fin e) :
    pascalTensorBlock α K₀ i j r c =
      (((Nat.choose j i : ℕ) : R) * α ^ (j - i)) * K₀ r c := by rfl

/-- Blocks strictly below the main block diagonal of `pascalTensorBlock α K₀` vanish. -/
theorem pascalTensorBlock_eq_zero_of_gt (α : R) (K₀ : Matrix (Fin e) (Fin e) R)
    {i j : ℕ} (h : j < i) : pascalTensorBlock α K₀ i j = 0 := by
  simp [pascalTensorBlock_def, Nat.choose_eq_zero_of_lt h]

/-- Every diagonal block of `pascalTensorBlock α K₀` equals `K₀`. -/
@[simp]
theorem pascalTensorBlock_diag (α : R) (K₀ : Matrix (Fin e) (Fin e) R) (j : ℕ) :
    pascalTensorBlock α K₀ j j = K₀ := by
  simp [pascalTensorBlock_def]

/-- The $(0, 0)$ block of `pascalTensorBlock α K₀` is `K₀`. -/
@[grind =]
theorem pascalTensorBlock_zero_zero (α : R) (K₀ : Matrix (Fin e) (Fin e) R) :
    pascalTensorBlock α K₀ 0 0 = K₀ :=
  pascalTensorBlock_diag α K₀ 0

/-- Blocks in block-column $0$ strictly below block-row $0$ of `pascalTensorBlock α K₀`
vanish. -/
@[simp, grind =]
theorem pascalTensorBlock_succ_zero (α : R) (K₀ : Matrix (Fin e) (Fin e) R) (i : ℕ) :
    pascalTensorBlock α K₀ (i + 1) 0 = 0 :=
  pascalTensorBlock_eq_zero_of_gt α K₀ (Nat.succ_pos i)

/-- Top block-row recurrence for `pascalTensorBlock α K₀`: $K_{0, j+1} = \alpha K_{0, j}$. -/
theorem pascalTensorBlock_zero_succ (α : R) (K₀ : Matrix (Fin e) (Fin e) R) (j : ℕ) :
    pascalTensorBlock α K₀ 0 (j + 1) = α • pascalTensorBlock α K₀ 0 j := by
  simp [pascalTensorBlock_def, pow_succ', smul_smul]

/-- Pascal block recurrence for `pascalTensorBlock α K₀`:
$K_{i+1, j+1} = \alpha K_{i+1, j} + K_{i, j}$. -/
theorem pascalTensorBlock_succ_succ (α : R) (K₀ : Matrix (Fin e) (Fin e) R) (i j : ℕ) :
    pascalTensorBlock α K₀ (i + 1) (j + 1) =
      α • pascalTensorBlock α K₀ (i + 1) j + pascalTensorBlock α K₀ i j := by
  simp only [pascalTensorBlock_def, Nat.succ_sub_succ, smul_smul, ← add_smul]
  congr 1
  rw [Nat.choose_succ_succ' j i, Nat.cast_add, add_mul, add_comm]
  congr 1
  by_cases h : i + 1 ≤ j
  · have hsub : j - i = j - (i + 1) + 1 := by omega
    rw [hsub, pow_succ', mul_left_comm]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

/-- Uniqueness of the block Pascal recurrence: any block upper-triangular array `K` initialized
with `K 0 0 = K₀` and satisfying $K_{0, j+1} = \alpha K_{0, j}$ and
$K_{i+1, j+1} = \alpha K_{i+1, j} + K_{i, j}$ coincides with `pascalTensorBlock α K₀`. -/
theorem eq_pascalTensorBlock_of_rec (α : R) (K₀ : Matrix (Fin e) (Fin e) R)
    (K : ℕ → ℕ → Matrix (Fin e) (Fin e) R)
    (h00 : K 0 0 = K₀)
    (hzero : ∀ i j, j < i → K i j = 0)
    (hrow0 : ∀ j, K 0 (j + 1) = α • K 0 j)
    (hrec : ∀ i j, K (i + 1) (j + 1) = α • K (i + 1) j + K i j) :
    ∀ i j, K i j = pascalTensorBlock α K₀ i j := by
  intro i j
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => rw [h00, pascalTensorBlock_zero_zero]
    | succ i => rw [hzero (i + 1) 0 (Nat.succ_pos i), pascalTensorBlock_succ_zero]
  | succ j ih =>
    cases i with
    | zero => rw [hrow0 j, ih 0, pascalTensorBlock_zero_succ]
    | succ i => rw [hrec i j, ih (i + 1), ih i, pascalTensorBlock_succ_succ]

end PascalTensorBlock

/-- The infinite flattened tensorized Pascal matrix $\mathcal{P}^\alpha \otimes K_0$ of block
size `e ≥ 1`. -/
def tensorPascalInfinite {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e) (α : R)
    (K₀ : Matrix (Fin e) (Fin e) R) : ℕ → ℕ → R :=
  blockToScalar he (pascalTensorBlock α K₀)

/-- Defining equation for `tensorPascalInfinite`. -/
theorem tensorPascalInfinite_def {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e) (α : R)
    (K₀ : Matrix (Fin e) (Fin e) R) :
    tensorPascalInfinite he α K₀ = blockToScalar he (pascalTensorBlock α K₀) := by rfl

/-- Entry formula for `tensorPascalInfinite`. -/
@[simp, grind =]
theorem tensorPascalInfinite_apply {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e) (α : R)
    (K₀ : Matrix (Fin e) (Fin e) R) (u v : ℕ) :
    tensorPascalInfinite he α K₀ u v =
      pascalTensorBlock α K₀ (u / e) (v / e)
        ⟨u % e, Nat.mod_lt u he⟩ ⟨v % e, Nat.mod_lt v he⟩ := by
  rw [tensorPascalInfinite_def, blockToScalar_apply]

/-- On block size $m e \times m e$, reindexing the top-left truncation of `tensorPascalInfinite`
by `finProdEquiv m e` produces the Kronecker product $\mathcal{P}^\alpha_{[m \times m]} \otimes
K_0$. -/
theorem subMatrix_tensorPascalInfinite_submatrix_finProdEquiv {R : Type*} [CommRing R]
    {e : ℕ} (he : 1 ≤ e) (m : ℕ) (α : R) (K₀ : Matrix (Fin e) (Fin e) R) :
    (QMC.subMatrix (tensorPascalInfinite he α K₀) (m * e)).submatrix
        (finProdEquiv m e) (finProdEquiv m e) =
      Matrix.kroneckerMap (· * ·) (pascalMatrix m α) K₀ := by
  ext p q
  simp only [Matrix.submatrix_apply, QMC.subMatrix_apply, tensorPascalInfinite_def,
    blockToScalar_finProdEquiv, pascalTensorBlock_apply, Matrix.kroneckerMap_apply,
    pascalMatrix_apply]

/-! ### 2. Lemma 1 — Block and Arbitrary-`m` Factorizations -/

section Lemma1

variable {R : Type*} [CommRing R]

/-- For consecutive polynomials $p + c_1$ and $p + c_2$ and initialization blocks $W_1, W_2$ with
$K_0 W_1 = W_2$, block matrix multiplication of `pascalTensorBlock (c₁ - c₂) K₀` with
`sobolBlock e (shiftedPoly p c₁) W₁` produces `sobolBlock e (shiftedPoly p c₂) W₂`. -/
theorem sum_pascalTensorBlock_mul_sobolBlock (e : ℕ) (p : R[X]) (c₁ c₂ : R)
    {W₁ W₂ K₀ : Matrix (Fin e) (Fin e) R} (hK : K₀ * W₁ = W₂) (i j : ℕ) :
    ∑ k ∈ Finset.range (j + 1),
        pascalTensorBlock (c₁ - c₂) K₀ i k * sobolBlock e (shiftedPoly p c₁) W₁ k j =
      sobolBlock e (shiftedPoly p c₂) W₂ i j := by
  induction j generalizing i with
  | zero =>
    rw [Finset.sum_range_one, sobolBlock_zero_zero]
    cases i with
    | zero => rw [pascalTensorBlock_zero_zero, sobolBlock_zero_zero, hK]
    | succ i => rw [pascalTensorBlock_succ_zero, sobolBlock_succ_zero, Matrix.zero_mul]
  | succ j ih =>
    set α := c₁ - c₂
    set p₁ := shiftedPoly p c₁
    set p₂ := shiftedPoly p c₂
    set K := pascalTensorBlock α K₀
    set M₁ := sobolBlock e p₁ W₁
    set M₂ := sobolBlock e p₂ W₂
    have hF₁ : faureLemieuxF e p₁ = faureLemieuxF e p := faureLemieuxF_shiftedPoly e p c₁
    have hF₂ : faureLemieuxF e p₂ = faureLemieuxF e p := faureLemieuxF_shiftedPoly e p c₂
    have hM₁_zero : M₁ (j + 1) j = 0 := sobolBlock_eq_zero_of_gt e p₁ W₁ (Nat.lt_succ_self j)
    have hfirst :
        K i 0 * (M₁ 0 j * faureLemieuxQ e p₁) +
          ∑ k ∈ Finset.range (j + 1), K i (k + 1) * (M₁ (k + 1) j * faureLemieuxQ e p₁) =
        M₂ i j * faureLemieuxQ e p₁ := by
      have hpull :
          K i 0 * (M₁ 0 j * faureLemieuxQ e p₁) +
            ∑ k ∈ Finset.range (j + 1), K i (k + 1) * (M₁ (k + 1) j * faureLemieuxQ e p₁) =
          (∑ k ∈ Finset.range (j + 2), K i k * M₁ k j) * faureLemieuxQ e p₁ := by
        rw [Finset.sum_range_succ' (fun k ↦ K i k * M₁ k j),
          Matrix.add_mul, Finset.sum_mul, add_comm]
        simp only [Matrix.mul_assoc]
      rw [hpull, Finset.sum_range_succ, hM₁_zero, Matrix.mul_zero, add_zero, ih i]
    have hstep :
        ∑ k ∈ Finset.range (j + 2), K i k * M₁ k (j + 1) =
        ((K i 0 * (M₁ 0 j * faureLemieuxQ e p₁) +
            ∑ k ∈ Finset.range (j + 1), K i (k + 1) * (M₁ (k + 1) j * faureLemieuxQ e p₁)) +
          ∑ k ∈ Finset.range (j + 1), K i (k + 1) * M₁ k j) * faureLemieuxF e p := by
      rw [Finset.sum_range_succ' (fun k ↦ K i k * M₁ k (j + 1)), add_comm]
      simp only [M₁, sobolBlock_zero_succ, sobolBlock_succ_succ, hF₁]
      rw [Matrix.add_mul, Matrix.add_mul, add_assoc, ← Matrix.add_mul,
        ← Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · simp only [Matrix.mul_assoc]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hstep, hfirst]
    have hQ : ∀ A : Matrix (Fin e) (Fin e) R,
        A * faureLemieuxQ e p₁ + α • A = A * faureLemieuxQ e p₂ := by
      intro A
      have hα : α • A = A * (c₁ • (1 : Matrix (Fin e) (Fin e) R) -
          c₂ • (1 : Matrix (Fin e) (Fin e) R)) := by
        rw [← sub_smul, Matrix.mul_smul, Matrix.mul_one]
      rw [hα, faureLemieuxQ_shiftedPoly e p c₁, faureLemieuxQ_shiftedPoly e p c₂,
        ← Matrix.mul_add, sub_add_sub_cancel]
    cases i with
    | zero =>
      have hsecond : ∑ k ∈ Finset.range (j + 1), K 0 (k + 1) * M₁ k j = α • M₂ 0 j := by
        simp only [K, pascalTensorBlock_zero_succ, Matrix.smul_mul, ← Finset.smul_sum]
        rw [ih 0]
      rw [hsecond, hQ]; simp only [M₂, sobolBlock_zero_succ, hF₂]
    | succ i =>
      have hsecond :
          ∑ k ∈ Finset.range (j + 1), K (i + 1) (k + 1) * M₁ k j =
            α • M₂ (i + 1) j + M₂ i j := by
        simp_rw [K, pascalTensorBlock_succ_succ, Matrix.add_mul, Matrix.smul_mul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ih (i + 1), ih i]
      rw [hsecond, ← add_assoc, hQ]; simp only [M₂, sobolBlock_succ_succ, hF₂]

/-- On size $m e \times m e$, reindexed by `finProdEquiv m e`, the Sobol' matrix for $p + c_2$
with initialization $W_2$ equals $(\mathcal{P}^{c_1 - c_2}_{[m \times m]} \otimes K_0)$ times
the Sobol' matrix for $p + c_1$ with initialization $W_1$ whenever $K_0 W_1 = W_2$. -/
theorem sobolMatrix_mul_eq_kronecker_pascalMatrix {e : ℕ} (he : 1 ≤ e) (m : ℕ)
    (p : R[X]) (c₁ c₂ : R) {W₁ W₂ K₀ : Matrix (Fin e) (Fin e) R} (hK : K₀ * W₁ = W₂) :
    (sobolMatrix he (shiftedPoly p c₂) W₂ (m * e)).submatrix
        (finProdEquiv m e) (finProdEquiv m e) =
      Matrix.kroneckerMap (· * ·) (pascalMatrix m (c₁ - c₂)) K₀ *
        (sobolMatrix he (shiftedPoly p c₁) W₁ (m * e)).submatrix
          (finProdEquiv m e) (finProdEquiv m e) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.submatrix_apply, sobolMatrix_apply, sobolInfinite_def,
    blockToScalar_finProdEquiv, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, pascalMatrix_apply]
  have hsum_block :
      (∑ k : Fin m, ∑ s : Fin e,
        (((Nat.choose (k : ℕ) (i : ℕ) : ℕ) : R) * (c₁ - c₂) ^ ((k : ℕ) - (i : ℕ)) * K₀ r s) *
          sobolBlock e (shiftedPoly p c₁) W₁ (k : ℕ) (j : ℕ) s c) =
      (∑ k : Fin m,
        pascalTensorBlock (c₁ - c₂) K₀ (i : ℕ) (k : ℕ) *
          sobolBlock e (shiftedPoly p c₁) W₁ (k : ℕ) (j : ℕ)) r c := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [pascalTensorBlock_apply]
  rw [hsum_block, Fin.sum_univ_eq_sum_range
    (fun k ↦ pascalTensorBlock (c₁ - c₂) K₀ (i : ℕ) k *
      sobolBlock e (shiftedPoly p c₁) W₁ k (j : ℕ))]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.2))]
  · rw [sum_pascalTensorBlock_mul_sobolBlock e p c₁ c₂ hK (i : ℕ) (j : ℕ)]
  · intro k _ hk
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
    rw [sobolBlock_eq_zero_of_gt e (shiftedPoly p c₁) W₁ hk, Matrix.mul_zero]

/-- On size $m e \times m e$, the characteristic matrix
$M^{(c_2)}_{[m e \times m e]} (M^{(c_1)}_{[m e \times m e]})^{-1}$ reindexed by
`finProdEquiv m e` equals the Kronecker product
$\mathcal{P}^{c_1 - c_2}_{[m \times m]} \otimes (W_2 W_1^{-1})$. -/
theorem characteristicMatrix_block_eq_kronecker_pascalMatrix {e : ℕ} (he : 1 ≤ e) (m : ℕ)
    (p : R[X]) (c₁ c₂ : R) (W₁ W₂ : Matrix (Fin e) (Fin e) R) (hW₁ : IsUnit W₁.det) :
    ((sobolMatrix he (shiftedPoly p c₂) W₂ (m * e)) *
        (sobolMatrix he (shiftedPoly p c₁) W₁ (m * e))⁻¹).submatrix
        (finProdEquiv m e) (finProdEquiv m e) =
      Matrix.kroneckerMap (· * ·) (pascalMatrix m (c₁ - c₂)) (W₂ * W₁⁻¹) := by
  set M₁ := sobolMatrix he (shiftedPoly p c₁) W₁ (m * e)
  set M₂ := sobolMatrix he (shiftedPoly p c₂) W₂ (m * e)
  set σ := finProdEquiv m e
  have hK : (W₂ * W₁⁻¹) * W₁ = W₂ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul W₁ hW₁, Matrix.mul_one]
  have hM₁ : IsUnit M₁.det := isUnit_det_sobolMatrix_mul he m (shiftedPoly p c₁) hW₁
  have hmul := sobolMatrix_mul_eq_kronecker_pascalMatrix he m p c₁ c₂ hK
  have hsub_mul : (M₂ * M₁⁻¹).submatrix σ σ = M₂.submatrix σ σ * M₁⁻¹.submatrix σ σ :=
    (Matrix.submatrix_mul_equiv M₂ M₁⁻¹ σ σ σ).symm
  have hsub_inv : M₁.submatrix σ σ * M₁⁻¹.submatrix σ σ = 1 := by
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hM₁, Matrix.submatrix_one_equiv]
  rw [hsub_mul, hmul, Matrix.mul_assoc, hsub_inv, Matrix.mul_one]

/-- When $K_0 W_1 = W_2$ and $W_1$ is upper-triangular, the $m \times m$ top-left truncated Sobol'
matrix for $p + c_2$ with initialization $W_2$ equals `QMC.subMatrix` of
`tensorPascalInfinite he (c₁ - c₂) K₀` times the $m \times m$ top-left truncated Sobol' matrix
for $p + c_1$ with initialization $W_1$, for every $m \in \mathbb{N}$. -/
theorem sobolMatrix_eq_subMatrix_tensorPascalInfinite_mul {e : ℕ} (he : 1 ≤ e) (m : ℕ)
    (p : R[X]) (c₁ c₂ : R) {W₁ W₂ K₀ : Matrix (Fin e) (Fin e) R}
    (hK : K₀ * W₁ = W₂) (hW₁_tri : W₁.BlockTriangular id) :
    sobolMatrix he (shiftedPoly p c₂) W₂ m =
      QMC.subMatrix (tensorPascalInfinite he (c₁ - c₂) K₀) m *
        sobolMatrix he (shiftedPoly p c₁) W₁ m := by
  ext u v
  simp only [sobolMatrix_apply, Matrix.mul_apply, QMC.subMatrix_apply]
  set f : ℕ → R := fun w ↦
    tensorPascalInfinite he (c₁ - c₂) K₀ (u : ℕ) w *
      sobolInfinite he (shiftedPoly p c₁) W₁ w (v : ℕ)
  rw [Fin.sum_univ_eq_sum_range f]
  have htrim : ∀ N : ℕ, (v : ℕ) + 1 ≤ N →
      ∑ w ∈ Finset.range N, f w = ∑ w ∈ Finset.range ((v : ℕ) + 1), f w := by
    intro N hN
    symm
    refine Finset.sum_subset (Finset.range_mono hN) fun w _ hw ↦ ?_
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hw
    simp only [f, sobolInfinite_eq_zero_of_gt he (shiftedPoly p c₁) hW₁_tri hw, mul_zero]
  have hv_le_block : (v : ℕ) + 1 ≤ ((v : ℕ) / e + 1) * e := by
    have hmod := Nat.mod_lt (v : ℕ) he
    have hdiv := Nat.div_add_mod (v : ℕ) e
    nlinarith
  rw [htrim m (Nat.succ_le_of_lt v.2), ← htrim (((v : ℕ) / e + 1) * e) hv_le_block,
    ← Fin.sum_univ_eq_sum_range f, ← (finProdEquiv ((v : ℕ) / e + 1) e).sum_comp,
    Fintype.sum_prod_type]
  have hblock_sum :
      (∑ k : Fin ((v : ℕ) / e + 1), ∑ s : Fin e, f (finProdEquiv ((v : ℕ) / e + 1) e (k, s))) =
      (∑ k ∈ Finset.range ((v : ℕ) / e + 1),
        pascalTensorBlock (c₁ - c₂) K₀ ((u : ℕ) / e) k *
          sobolBlock e (shiftedPoly p c₁) W₁ k ((v : ℕ) / e))
        ⟨(u : ℕ) % e, Nat.mod_lt (u : ℕ) he⟩ ⟨(v : ℕ) % e, Nat.mod_lt (v : ℕ) he⟩ := by
    rw [← Fin.sum_univ_eq_sum_range, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [f, tensorPascalInfinite_apply, sobolInfinite_apply, finProdEquiv_apply]
    have hk_div : ((k : ℕ) * e + (s : ℕ)) / e = (k : ℕ) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt s.2, Nat.zero_add]
    have hk_mod : ((k : ℕ) * e + (s : ℕ)) % e = (s : ℕ) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.2]
    have hs : (⟨((k : ℕ) * e + (s : ℕ)) % e,
        Nat.mod_lt ((k : ℕ) * e + (s : ℕ)) he⟩ : Fin e) = s := Fin.ext hk_mod
    simp only [hk_div, hs]
  rw [hblock_sum,
    sum_pascalTensorBlock_mul_sobolBlock e p c₁ c₂ hK ((u : ℕ) / e) ((v : ℕ) / e),
    sobolInfinite_apply]

/-- When $W_1$ is upper-triangular with unit determinant, for every $m \in \mathbb{N}$ the
$m \times m$ characteristic matrix $M^{(c_2)}_{[m \times m]} (M^{(c_1)}_{[m \times m]})^{-1}$
equals `QMC.subMatrix` of `tensorPascalInfinite he (c₁ - c₂) (W₂ * W₁⁻¹)`. -/
theorem sobolMatrix_mul_inv_eq_subMatrix_tensorPascalInfinite {e : ℕ} (he : 1 ≤ e) (m : ℕ)
    (p : R[X]) (c₁ c₂ : R) (W₁ W₂ : Matrix (Fin e) (Fin e) R)
    (hW₁_tri : W₁.BlockTriangular id) (hW₁ : IsUnit W₁.det) :
    sobolMatrix he (shiftedPoly p c₂) W₂ m *
        (sobolMatrix he (shiftedPoly p c₁) W₁ m)⁻¹ =
      QMC.subMatrix (tensorPascalInfinite he (c₁ - c₂) (W₂ * W₁⁻¹)) m := by
  have hK : (W₂ * W₁⁻¹) * W₁ = W₂ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul W₁ hW₁, Matrix.mul_one]
  have hM₁ : IsUnit (sobolMatrix he (shiftedPoly p c₁) W₁ m).det :=
    isUnit_det_sobolMatrix_of_blockTriangular he m (shiftedPoly p c₁) hW₁_tri hW₁
  rw [sobolMatrix_eq_subMatrix_tensorPascalInfinite_mul he m p c₁ c₂ hK hW₁_tri,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM₁, Matrix.mul_one]

/-- For an arbitrary initialization matrix `W` (without triangularity assumptions) and every
$m \in \mathbb{N}$, the $m \times m$ Sobol' matrix for $p + c_2$ initialized with `W` factors as
`QMC.subMatrix (tensorPascalInfinite he (c₁ - c₂) W) m` times the identity-initialized Sobol'
matrix for $p + c_1$. -/
theorem sobolMatrix_eq_subMatrix_tensorPascalInfinite_mul_one {e : ℕ} (he : 1 ≤ e) (m : ℕ)
    (p : R[X]) (c₁ c₂ : R) (W : Matrix (Fin e) (Fin e) R) :
    sobolMatrix he (shiftedPoly p c₂) W m =
      QMC.subMatrix (tensorPascalInfinite he (c₁ - c₂) W) m *
        sobolMatrix he (shiftedPoly p c₁) 1 m :=
  sobolMatrix_eq_subMatrix_tensorPascalInfinite_mul he m p c₁ c₂ (Matrix.mul_one W)
    blockTriangular_one

/-- For an arbitrary initialization matrix `W` and every $m \in \mathbb{N}$, right-multiplying
`sobolMatrix he (shiftedPoly p c₂) W m` by the inverse of the identity-initialized Sobol' matrix
for $p + c_1$ yields `QMC.subMatrix (tensorPascalInfinite he (c₁ - c₂) W) m`. -/
theorem sobolMatrix_mul_inv_one_eq_subMatrix_tensorPascalInfinite {e : ℕ} (he : 1 ≤ e) (m : ℕ)
    (p : R[X]) (c₁ c₂ : R) (W : Matrix (Fin e) (Fin e) R) :
    sobolMatrix he (shiftedPoly p c₂) W m *
        (sobolMatrix he (shiftedPoly p c₁) 1 m)⁻¹ =
      QMC.subMatrix (tensorPascalInfinite he (c₁ - c₂) W) m := by
  rw [sobolMatrix_mul_inv_eq_subMatrix_tensorPascalInfinite he m p c₁ c₂ 1 W
    blockTriangular_one (by simp), Matrix.inv_eq_right_inv (Matrix.mul_one _), Matrix.mul_one]

end Lemma1

/-! ### 3. Diagonal-Conjugated Pascal Initialization Identity -/

/-- The diagonal-conjugated Pascal initialization matrix
$W(c) = D \mathcal{P}^c_{[b \times b]} D^{-1}$. -/
noncomputable def pascalConjInit {R : Type*} [CommRing R] (b : ℕ) (D : Matrix (Fin b) (Fin b) R)
    (c : R) : Matrix (Fin b) (Fin b) R :=
  D * pascalMatrix b c * D⁻¹

/-- Defining equation for `pascalConjInit`. -/
theorem pascalConjInit_def {R : Type*} [CommRing R] (b : ℕ) (D : Matrix (Fin b) (Fin b) R)
    (c : R) : pascalConjInit b D c = D * pascalMatrix b c * D⁻¹ := by rfl

/-- For any matrix `D` with unit determinant, `pascalConjInit b D c` has determinant $1$. -/
@[simp]
theorem det_pascalConjInit {R : Type*} [CommRing R] (b : ℕ)
    {D : Matrix (Fin b) (Fin b) R} (hD : IsUnit D.det) (c : R) :
    (pascalConjInit b D c).det = 1 := by
  have hmul : (D * D⁻¹).det = 1 := by rw [Matrix.mul_nonsing_inv D hD, Matrix.det_one]
  rw [pascalConjInit_def, Matrix.det_mul, Matrix.det_mul, det_pascalMatrix, mul_one,
    ← Matrix.det_mul, hmul]

/-- For any matrix `D` with unit determinant, `pascalConjInit b D c` has unit determinant. -/
theorem isUnit_det_pascalConjInit {R : Type*} [CommRing R] (b : ℕ)
    {D : Matrix (Fin b) (Fin b) R} (hD : IsUnit D.det) (c : R) :
    IsUnit (pascalConjInit b D c).det := by
  rw [det_pascalConjInit b hD c]; exact isUnit_one

private lemma blockTriangular_inv_diagonal {R : Type*} [CommRing R] {b : ℕ} (d : Fin b → R) :
    (Matrix.diagonal d)⁻¹.BlockTriangular id := by
  rw [Matrix.inv_def]
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  simp [Matrix.adjugate_diagonal, hne]

/-- For any diagonal matrix `D = Matrix.diagonal d`, `pascalConjInit b (Matrix.diagonal d) c` is
upper-triangular. -/
theorem blockTriangular_pascalConjInit {R : Type*} [CommRing R] (b : ℕ) (d : Fin b → R)
    (c : R) : (pascalConjInit b (Matrix.diagonal d) c).BlockTriangular id := by
  rw [pascalConjInit_def]
  exact ((blockTriangular_diagonal d).mul (blockTriangular_pascalMatrix b c)).mul
    (blockTriangular_inv_diagonal d)

/-- The infinite $b$-periodic diagonal sequence $u \mapsto d'_{u \bmod b}$ over `ZMod b`
representing the diagonal entries of $\Delta = \mathrm{diag}(D', D', \dots)$. -/
def periodicDiag {b : ℕ} (hb : 1 ≤ b) (d' : Fin b → ZMod b) (u : ℕ) : ZMod b :=
  d' ⟨u % b, Nat.mod_lt u hb⟩

/-- Defining equation for `periodicDiag`. -/
theorem periodicDiag_def {b : ℕ} (hb : 1 ≤ b) (d' : Fin b → ZMod b) :
    periodicDiag hb d' = fun u ↦ d' ⟨u % b, Nat.mod_lt u hb⟩ := by rfl

/-- Entry formula for `periodicDiag`. -/
@[simp, grind =]
theorem periodicDiag_apply {b : ℕ} (hb : 1 ≤ b) (d' : Fin b → ZMod b) (u : ℕ) :
    periodicDiag hb d' u = d' ⟨u % b, Nat.mod_lt u hb⟩ := by rfl

/-- Every entry of `periodicDiag hb d'` is nonzero whenever every entry of `d'` is nonzero. -/
theorem periodicDiag_ne_zero {b : ℕ} (hb : 1 ≤ b) {d' : Fin b → ZMod b}
    (hd' : ∀ r : Fin b, d' r ≠ 0) (u : ℕ) : periodicDiag hb d' u ≠ 0 :=
  hd' ⟨u % b, Nat.mod_lt u hb⟩

private lemma inv_diagonal_field {K : Type*} [Field K] {n : ℕ} {δ : Fin n → K}
    (hδ : ∀ i : Fin n, δ i ≠ 0) :
    (Matrix.diagonal δ)⁻¹ = Matrix.diagonal (fun i ↦ (δ i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hδ i)]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Over $\mathrm{GF}(b)$ for prime $b$, with diagonal-conjugated Pascal initialization
$W(c) = D \mathcal{P}^c_{[b \times b]} D^{-1}$ for an invertible diagonal matrix
$D = \mathrm{diag}(d)$, the $m \times m$ top-left truncation of the tensorized Pascal
characteristic matrix $(\mathcal{P}^{c_1 - c_2} \otimes (W(c_2) W(c_1)^{-1}))_{[m \times m]}$
simplifies by self-similarity to $\Delta \mathcal{P}^{c_1 - c_2}_{[m \times m]} \Delta^{-1}$,
where $\Delta = \mathrm{diag}(D', D', \dots)_{[m \times m]}$ and $D' = D S$ is independent of
$(c_1, c_2)$. -/
theorem subMatrix_tensorPascalInfinite_pascalConjInit_eq {b : ℕ} [Fact b.Prime]
    (d : Fin b → ZMod b) (hd : ∀ r : Fin b, d r ≠ 0) (c₁ c₂ : ZMod b) (m : ℕ) :
    let hb : 1 ≤ b := (Fact.out : b.Prime).one_le
    let D := Matrix.diagonal d
    let d' : Fin b → ZMod b := fun r ↦ d r * (-1 : ZMod b) ^ (r : ℕ)
    let Δ := Matrix.diagonal (fun u : Fin m ↦ periodicDiag hb d' (u : ℕ))
    QMC.subMatrix (tensorPascalInfinite hb (c₁ - c₂)
      (pascalConjInit b D c₂ * (pascalConjInit b D c₁)⁻¹)) m =
      Δ * pascalMatrix m (c₁ - c₂) * Δ⁻¹ := by
  intro hb D d' Δ
  have hD_det : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hd r
  have hd'_ne : ∀ r : Fin b, d' r ≠ 0 :=
    fun r ↦ mul_ne_zero (hd r) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hDS : D * signDiag b = Matrix.diagonal d' := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, d', signDiag_apply]
    · simp [D, signDiag_apply, Matrix.mul_apply, hij]
  have hconj : pascalConjInit b D c₂ * (pascalConjInit b D c₁)⁻¹ =
      Matrix.diagonal d' * pascalMatrix b (c₁ - c₂) * Matrix.diagonal (fun r ↦ (d' r)⁻¹) := by
    rw [pascalConjInit_def, pascalConjInit_def, conj_pascalMatrix_mul_inv_eq D hD_det c₁ c₂,
      hDS, inv_diagonal_field hd'_ne]
  have hΔ_inv : Δ⁻¹ = Matrix.diagonal (fun u : Fin m ↦ (periodicDiag hb d' (u : ℕ))⁻¹) :=
    inv_diagonal_field (fun u ↦ periodicDiag_ne_zero hb hd'_ne (u : ℕ))
  rw [hconj, hΔ_inv]
  ext u v
  simp only [QMC.subMatrix_apply, tensorPascalInfinite_apply, pascalTensorBlock_apply,
    Δ, Matrix.diagonal_mul, Matrix.mul_diagonal, periodicDiag_apply, pascalMatrix_apply]
  let p_idx : Fin (m + 1) × Fin b :=
    (⟨(u : ℕ) / b, lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_of_lt u.2)⟩,
      ⟨(u : ℕ) % b, Nat.mod_lt (u : ℕ) hb⟩)
  let q_idx : Fin (m + 1) × Fin b :=
    (⟨(v : ℕ) / b, lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_of_lt v.2)⟩,
      ⟨(v : ℕ) % b, Nat.mod_lt (v : ℕ) hb⟩)
  have hself :=
    congr_fun (congr_fun (pascalMatrix_self_similar_fine (c₁ - c₂) (m + 1)) p_idx) q_idx
  simp only [Matrix.submatrix_apply, finProdEquiv_apply, Matrix.kroneckerMap_apply,
    pascalMatrix_apply, p_idx, q_idx, Nat.div_add_mod' (u : ℕ) b,
    Nat.div_add_mod' (v : ℕ) b] at hself
  rw [hself]; ring

end Papers.arxiv_2607_15141

end
