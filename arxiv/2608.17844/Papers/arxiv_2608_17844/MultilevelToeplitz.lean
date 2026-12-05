module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Hultin, Lucas Åkerstedt, B. L. G.
   Jonsson, "Investigation of the Asymptotic Properties of Active Impedance in Large Finite
   Array Antennas", arXiv:2608.17844 (v2), https://arxiv.org/abs/2608.17844v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17844.BlockToeplitz1D

import Mathlib.Algebra.Group.Fin.Basic

/-!
# 2-Level Multilevel Block-Toeplitz (MBT) Fast Multiplication and 4D Data Layout

This module formalizes the 2-level Multilevel Block-Toeplitz (MBT) matrix structure for planar
regular antenna arrays, its $(2N^{[2]}-1) \times (2N^{[1]}-1)$ 2-level block-circulant embedding,
linear unique-block parameter scaling, zero-padded fast MLFFT matrix-vector and multi-excitation
multiplication, the 2-level commutative Hermitian conjugate property, and the four-dimensional
data-layout bijection from Sections II-A, II-D, and III-B of Hultin, Åkerstedt, and Jonsson
(`arXiv:2608.17844v2`).

## Main declarations

- `Papers.arxiv_2608_17844.IsBlockToeplitz2`, `Papers.arxiv_2608_17844.circulantFirstCol2`,
  `Papers.arxiv_2608_17844.blockCirculantExt2`, `Papers.arxiv_2608_17844.blockDft2`:
  2-level MBT matrices, $(2N^{[2]}-1) \times (2N^{[1]}-1)$ 2-level block-circulant embedding,
  and 2-level block discrete Fourier transform.
- `Papers.arxiv_2608_17844.eq_of_isBlockToeplitz2_of_circulantFirstCol2_eq`,
  `Papers.arxiv_2608_17844.circulantBlocks2_card_le_four_mul`: unique determination of 2-level
  MBT matrices by linear $O(N^{[2]} N^{[1]})$ blocks.
- `Papers.arxiv_2608_17844.blockCirculantExt2_eq_mlfft2_inv_mul_blockDiag2`,
  `Papers.arxiv_2608_17844.restrict2_blockCirculantExt2_mulVec_zeroPad2`,
  `Papers.arxiv_2608_17844.restrictRows2_blockCirculantExt2_mul_zeroPadRows2`:
  2-level MLFFT spectral factorization and exact zero-padded fast multiplication.
- `Papers.arxiv_2608_17844.blockDft2_circulantFirstCol2_conjTranspose`,
  `Papers.arxiv_2608_17844.mlfft2_mul_conjTranspose_blockCirculantExt2_mul_inv`,
  `Papers.arxiv_2608_17844.restrict2_conjTranspose_mlfft2_mulVec_zeroPad2`:
  2-level commutative Hermitian conjugate property and transform-domain adjoint multiplication.
- `Papers.arxiv_2608_17844.layout2DTo4DEquiv`,
  `Papers.arxiv_2608_17844.dft4D_eq_blockDft2`: 4D data arrangement bijection aligning
  dimensions 3 and 4 with the two FFT axes.

## Source correspondence

- `eq:multL` & `eq:eqProb` (`bare_jrnl.tex:158, 166-170, 250-254`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.eq_of_isBlockToeplitz2_of_circulantFirstCol2_eq`,
  `Papers.arxiv_2608_17844.circulantBlocks2_card_le_four_mul`,
  `Papers.arxiv_2608_17844.blockCirculantExt2_eq_mlfft2_inv_mul_blockDiag2`,
  `Papers.arxiv_2608_17844.blockCirculantExt2_mulVec_eq_mlfft2`,
  `Papers.arxiv_2608_17844.restrict2_blockCirculantExt2_mulVec_zeroPad2`,
  `Papers.arxiv_2608_17844.restrictRows2_blockCirculantExt2_mul_zeroPadRows2`.
- `eq:multCom` (`bare_jrnl.tex:239-247`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.blockDft2_eq_iterated_blockDft1`,
  `Papers.arxiv_2608_17844.blockDft2_circulantFirstCol2_conjTranspose`,
  `Papers.arxiv_2608_17844.mlfft2_mul_conjTranspose_blockCirculantExt2_mul_inv`,
  `Papers.arxiv_2608_17844.restrict2_conjTranspose_mlfft2_mulVec_zeroPad2`.
- `sec:dataStruct` (`bare_jrnl.tex:404-415`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.layout2DTo4DEquiv`,
  `Papers.arxiv_2608_17844.dft4D`, `Papers.arxiv_2608_17844.dft4D_eq_blockDft2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_17844

open Matrix
open scoped Matrix Kronecker

noncomputable section

/-! ### 2-Level Multilevel Block-Toeplitz (MBT) Structure and Fast MLFFT Multiplication -/

/-- Extraction of the $((i_2, i_1), (j_2, j_1))$ inner $N_0 \times N_0$ mesh block of a 2-level
matrix on `Fin N₂ × Fin N₁ × Fin N₀`. -/
def block2 {N₂ N₁ N₀ : ℕ} {R : Type*}
    (M : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R)
    (i j : Fin N₂ × Fin N₁) : Matrix (Fin N₀) (Fin N₀) R :=
  Matrix.of fun p q ↦ M (i.1, i.2, p) (j.1, j.2, q)

theorem block2_def {N₂ N₁ N₀ : ℕ} {R : Type*}
    (M : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R)
    (i j : Fin N₂ × Fin N₁) :
    block2 M i j = Matrix.of fun p q ↦ M (i.1, i.2, p) (j.1, j.2, q) := by
  rfl

@[simp]
theorem block2_apply {N₂ N₁ N₀ : ℕ} {R : Type*}
    (M : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R)
    (i j : Fin N₂ × Fin N₁) (p q : Fin N₀) :
    block2 M i j p q = M (i.1, i.2, p) (j.1, j.2, q) := by
  rfl

@[simp]
theorem block2_transpose {N₂ N₁ N₀ : ℕ} {R : Type*}
    (M : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R)
    (i j : Fin N₂ × Fin N₁) :
    block2 Mᵀ i j = (block2 M j i)ᵀ := by
  ext p q
  rfl

@[simp]
theorem block2_conjTranspose {N₂ N₁ N₀ : ℕ} {R : Type*} [Star R]
    (M : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R)
    (i j : Fin N₂ × Fin N₁) :
    block2 Mᴴ i j = (block2 M j i)ᴴ := by
  ext p q
  rfl

@[simp]
theorem block2_map {N₂ N₁ N₀ : ℕ} {R S : Type*}
    (M : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R)
    (f : R → S) (i j : Fin N₂ × Fin N₁) :
    block2 (M.map f) i j = (block2 M i j).map f := by
  ext p q
  rfl

/-- A matrix on `Fin N₂ × Fin N₁ × Fin N₀` is 2-level Multilevel Block-Toeplitz (MBT) if its
inner $N_0 \times N_0$ block depends only on the 2D grid displacement
$(i_2 - j_2, i_1 - j_1) \in \mathbb{Z}^2$. -/
def IsBlockToeplitz2 {N₂ N₁ N₀ : ℕ} {R : Type*}
    (Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R) : Prop :=
  ∀ i j i' j' : Fin N₂ × Fin N₁,
    (i.1.1 : ℤ) - (j.1.1 : ℤ) = (i'.1.1 : ℤ) - (j'.1.1 : ℤ) →
    (i.2.1 : ℤ) - (j.2.1 : ℤ) = (i'.2.1 : ℤ) - (j'.2.1 : ℤ) →
      block2 Z_A i j = block2 Z_A i' j'

theorem isBlockToeplitz2_def {N₂ N₁ N₀ : ℕ} {R : Type*}
    (Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R) :
    IsBlockToeplitz2 Z_A ↔
      ∀ i j i' j' : Fin N₂ × Fin N₁,
        (i.1.1 : ℤ) - (j.1.1 : ℤ) = (i'.1.1 : ℤ) - (j'.1.1 : ℤ) →
        (i.2.1 : ℤ) - (j.2.1 : ℤ) = (i'.2.1 : ℤ) - (j'.2.1 : ℤ) →
          block2 Z_A i j = block2 Z_A i' j' := by
  rfl

theorem IsBlockToeplitz2.conjTranspose {N₂ N₁ N₀ : ℕ} {R : Type*} [Star R]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) R}
    (hZ : IsBlockToeplitz2 Z_A) :
    IsBlockToeplitz2 Z_Aᴴ := by
  intro i j i' j' hd2 hd1
  rw [block2_conjTranspose, block2_conjTranspose]
  exact congrArg Matrix.conjTranspose (hZ j i j' i' (by omega) (by omega))

/-- Block-diagonal matrix $\mathrm{diag}_{N_0}(D)$ on `Fin K₂ × Fin K₁ × Fin N₀`. -/
def blockDiag2 {K₂ K₁ N₀ : ℕ}
    (D : Fin K₂ → Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    Matrix (Fin K₂ × Fin K₁ × Fin N₀) (Fin K₂ × Fin K₁ × Fin N₀) ℂ :=
  Matrix.of fun k k' ↦
    if k.1 = k'.1 ∧ k.2.1 = k'.2.1 then D k.1 k.2.1 k.2.2 k'.2.2 else 0

theorem blockDiag2_def {K₂ K₁ N₀ : ℕ}
    (D : Fin K₂ → Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    blockDiag2 D =
      Matrix.of fun k k' ↦
        if k.1 = k'.1 ∧ k.2.1 = k'.2.1 then D k.1 k.2.1 k.2.2 k'.2.2 else 0 := by
  rfl

@[simp]
theorem blockDiag2_apply {K₂ K₁ N₀ : ℕ}
    (D : Fin K₂ → Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ)
    (k k' : Fin K₂ × Fin K₁ × Fin N₀) :
    blockDiag2 D k k' =
      if k.1 = k'.1 ∧ k.2.1 = k'.2.1 then D k.1 k.2.1 k.2.2 k'.2.2 else 0 := by
  rfl

@[simp]
theorem conjTranspose_blockDiag2 {K₂ K₁ N₀ : ℕ}
    (D : Fin K₂ → Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    (blockDiag2 D)ᴴ = blockDiag2 (fun k₂ k₁ ↦ (D k₂ k₁)ᴴ) := by
  ext ⟨k₂, k₁, p⟩ ⟨k₂', k₁', q⟩
  by_cases h : k₂ = k₂' ∧ k₁ = k₁'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬ (k₂' = k₂ ∧ k₁' = k₁) := fun ⟨h2, h1⟩ ↦ h ⟨h2.symm, h1.symm⟩
    simp [h, h']

/-- Two-level block-circulant matrix on `Fin K₂ × Fin K₁ × Fin N₀` generated by its first
block-column `c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ` via `Matrix.circulant`. -/
def blockCirculant2 {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    Matrix (Fin K₂ × Fin K₁ × Fin N₀) (Fin K₂ × Fin K₁ × Fin N₀) ℂ :=
  Matrix.of fun r s ↦ Matrix.circulant c (r.1, r.2.1) (s.1, s.2.1) r.2.2 s.2.2

theorem blockCirculant2_def {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    blockCirculant2 c =
      Matrix.of fun r s ↦ Matrix.circulant c (r.1, r.2.1) (s.1, s.2.1) r.2.2 s.2.2 := by
  rfl

@[simp]
theorem blockCirculant2_apply {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ)
    (r s : Fin K₂ × Fin K₁ × Fin N₀) :
    blockCirculant2 c r s = c (r.1 - s.1, r.2.1 - s.2.1) r.2.2 s.2.2 := by
  rfl

/-- Two-level block discrete Fourier transform of `c`:
$[\mathcal{F}^{[2]}(c)]_{k_2, k_1} = \sum_{n_2, n_1} c_{n_2, n_1}
\exp(-2\pi i k_2 n_2 / K_2) \exp(-2\pi i k_1 n_1 / K_1)$. -/
def blockDft2 {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    Fin K₂ → Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ :=
  fun k₂ k₁ ↦
    ∑ n₂ : Fin K₂, ∑ n₁ : Fin K₁,
      (dftCoeff K₂ k₂ n₂ * dftCoeff K₁ k₁ n₁) • c (n₂, n₁)

theorem blockDft2_def {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    blockDft2 c =
      fun k₂ k₁ ↦
        ∑ n₂ : Fin K₂, ∑ n₁ : Fin K₁,
          (dftCoeff K₂ k₂ n₂ * dftCoeff K₁ k₁ n₁) • c (n₂, n₁) := by
  rfl

@[simp]
theorem blockDft2_apply {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) (k₂ : Fin K₂) (k₁ : Fin K₁) :
    blockDft2 c k₂ k₁ =
      ∑ n₂ : Fin K₂, ∑ n₁ : Fin K₁,
        (dftCoeff K₂ k₂ n₂ * dftCoeff K₁ k₁ n₁) • c (n₂, n₁) := by
  rfl

/-- The 2-level block DFT equals applying the 1-level block DFT successively along both levels
(`bare_jrnl.tex:247`). -/
theorem blockDft2_eq_iterated_blockDft1 {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) (k₂ : Fin K₂) (k₁ : Fin K₁) :
    blockDft2 c k₂ k₁ =
      blockDft1 (fun n₂ ↦ blockDft1 (fun n₁ ↦ c (n₂, n₁)) k₁) k₂ := by
  simp [blockDft2_apply, blockDft1_apply, Finset.smul_sum, smul_smul]

private lemma mlfft2_mul_blockCirculant2 {K₂ K₁ N₀ : ℕ} [NeZero K₂] [NeZero K₁]
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    mlfft2 K₂ K₁ N₀ * blockCirculant2 c = blockDiag2 (blockDft2 c) * mlfft2 K₂ K₁ N₀ := by
  ext ⟨k₂, k₁, p⟩ ⟨s₂, s₁, q⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs :
      (∑ r : Fin K₂ × Fin K₁ × Fin N₀,
          mlfft2 K₂ K₁ N₀ (k₂, k₁, p) r * blockCirculant2 c r (s₂, s₁, q)) =
        ∑ r₂ : Fin K₂, ∑ r₁ : Fin K₁,
          dftCoeff K₂ k₂ r₂ * dftCoeff K₁ k₁ r₁ * c (r₂ - s₂, r₁ - s₁) p q := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    simp [mlfft2_apply, mul_assoc]
  have hrhs :
      (∑ r : Fin K₂ × Fin K₁ × Fin N₀,
          blockDiag2 (blockDft2 c) (k₂, k₁, p) r * mlfft2 K₂ K₁ N₀ r (s₂, s₁, q)) =
        (∑ n₂ : Fin K₂, ∑ n₁ : Fin K₁,
          dftCoeff K₂ k₂ n₂ * dftCoeff K₁ k₁ n₁ * c (n₂, n₁) p q) *
          (dftCoeff K₂ k₂ s₂ * dftCoeff K₁ k₁ s₁) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k₂]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single k₁]
      · rw [Fintype.sum_eq_single q]
        · simp [blockDiag2_apply, mlfft2_apply, blockDft2_apply, Matrix.sum_apply,
            Matrix.smul_apply, mul_assoc]
        · intro p' hp'
          simp [mlfft2_apply, hp']
      · intro k₁' _ hk₁'
        simp [blockDiag2_apply, Ne.symm hk₁']
      · intro hk₁
        exact absurd (Finset.mem_univ k₁) hk₁
    · intro k₂' _ hk₂'
      simp [blockDiag2_apply, Ne.symm hk₂']
    · intro hk₂
      exact absurd (Finset.mem_univ k₂) hk₂
  rw [hlhs, hrhs, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight s₂) _ _ fun r₂ ↦ ?_
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight s₁) _ _ fun r₁ ↦ ?_
  have hadd2 : dftCoeff K₂ k₂ r₂ = dftCoeff K₂ k₂ (r₂ - s₂) * dftCoeff K₂ k₂ s₂ := by
    simpa [sub_add_cancel] using dftCoeff_add k₂ (r₂ - s₂) s₂
  have hadd1 : dftCoeff K₁ k₁ r₁ = dftCoeff K₁ k₁ (r₁ - s₁) * dftCoeff K₁ k₁ s₁ := by
    simpa [sub_add_cancel] using dftCoeff_add k₁ (r₁ - s₁) s₁
  rw [Equiv.subRight_apply, Equiv.subRight_apply, hadd2, hadd1]
  ring

/-- General 2-level MLFFT block-diagonalization of a 2-level block-circulant matrix. -/
theorem mlfft2_mul_blockCirculant2_mul_inv {K₂ K₁ N₀ : ℕ} [NeZero K₂] [NeZero K₁]
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    mlfft2 K₂ K₁ N₀ * blockCirculant2 c * (mlfft2 K₂ K₁ N₀)⁻¹ =
      blockDiag2 (blockDft2 c) := by
  rw [mlfft2_mul_blockCirculant2, Matrix.mul_assoc, mlfft2_mul_inv, Matrix.mul_one]

/-- Index-pair helper mapping a circulant index $n \in \{0, \dots, 2N-2\}$ to a first-column or
first-row pair $(i, j) \in \{0, \dots, N-1\}^2$ with displacement $i - j$. -/
def circulantPair {N : ℕ} [NeZero N] (n : Fin (2 * N - 1)) : Fin N × Fin N :=
  if h : n.1 < N then
    (⟨n.1, h⟩, 0)
  else
    (0, ⟨2 * N - 1 - n.1, by have := NeZero.pos N; omega⟩)

theorem circulantPair_def {N : ℕ} [NeZero N] (n : Fin (2 * N - 1)) :
    circulantPair n =
      if h : n.1 < N then
        (⟨n.1, h⟩, 0)
      else
        (0, ⟨2 * N - 1 - n.1, by have := NeZero.pos N; omega⟩) := by
  rfl

private lemma circulantPair_neg {N : ℕ} [NeZero N] (n : Fin (2 * N - 1)) :
    circulantPair (-n) = (circulantPair n).swap := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : (0 : Fin (2 * N - 1)).1 < N := by simp [NeZero.pos N]
    simp only [neg_zero, circulantPair, h0, ↓reduceDIte, Prod.swap_prod_mk]
    ext <;> simp
  · have hpos : 0 < n.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hn0)
    have hlt_sub : 2 * N - 1 - n.1 < 2 * N - 1 := by omega
    have hneg_val : (-n).1 = 2 * N - 1 - n.1 := by
      rw [Fin.neg_def]
      exact Nat.mod_eq_of_lt hlt_sub
    by_cases hlt : n.1 < N
    · have hnot : ¬ (-n).1 < N := by omega
      simp only [circulantPair, hnot, hlt, ↓reduceDIte, Prod.swap_prod_mk]
      ext <;> simp [hneg_val]; omega
    · have hlt_neg : (-n).1 < N := by omega
      simp only [circulantPair, hlt_neg, hlt, ↓reduceDIte, Prod.swap_prod_mk]
      ext <;> simp [hneg_val]

private lemma circulantPair_castLE_sub {N : ℕ} [NeZero N] (i j : Fin N) :
    (((circulantPair
        (Fin.castLE (m := 2 * N - 1) (by have := NeZero.pos N; omega) i -
          Fin.castLE (m := 2 * N - 1) (by have := NeZero.pos N; omega) j)).1.1 : ℤ) -
      ((circulantPair
        (Fin.castLE (m := 2 * N - 1) (by have := NeZero.pos N; omega) i -
          Fin.castLE (m := 2 * N - 1) (by have := NeZero.pos N; omega) j)).2.1 : ℤ)) =
      (i.1 : ℤ) - (j.1 : ℤ) := by
  let i' : Fin (2 * N - 1) := Fin.castLE (by have := NeZero.pos N; omega) i
  let j' : Fin (2 * N - 1) := Fin.castLE (by have := NeZero.pos N; omega) j
  change ((circulantPair (i' - j')).1.1 : ℤ) - ((circulantPair (i' - j')).2.1 : ℤ) =
    (i.1 : ℤ) - (j.1 : ℤ)
  by_cases hij : j.1 ≤ i.1
  · have hsub : (i' - j').1 = i.1 - j.1 := fin_sub_val_of_le hij
    have hlt : (i' - j').1 < N := by omega
    simp only [circulantPair, hlt, ↓reduceDIte]
    simp only [Fin.val_zero, hsub]
    omega
  · have hlt_ij : i.1 < j.1 := not_le.mp hij
    have hsub : (i' - j').1 = 2 * N - 1 - j.1 + i.1 := fin_sub_val_of_lt hlt_ij
    have hge : ¬ (i' - j').1 < N := by omega
    simp only [circulantPair, hge, ↓reduceDIte]
    simp only [Fin.val_zero, hsub]
    omega

/-- First block-column $C_1^{[2]}(Z_A)$ of the $(2N^{[2]}-1) \times (2N^{[1]}-1)$ 2-level
block-circulant extension of `Z_A`. -/
def circulantFirstCol2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ) :
    Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) → Matrix (Fin N₀) (Fin N₀) ℂ :=
  fun n ↦
    block2 Z_A
      ((circulantPair n.1).1, (circulantPair n.2).1)
      ((circulantPair n.1).2, (circulantPair n.2).2)

theorem circulantFirstCol2_def {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ)
    (n : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1)) :
    circulantFirstCol2 Z_A n =
      block2 Z_A
        ((circulantPair n.1).1, (circulantPair n.2).1)
        ((circulantPair n.1).2, (circulantPair n.2).2) := by
  rfl

/-- Two-level block-circulant extension $C^{[2]}(Z_A)$ of an MBT matrix `Z_A`. -/
def blockCirculantExt2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ) :
    Matrix
      (Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀)
      (Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀) ℂ :=
  blockCirculant2 (circulantFirstCol2 Z_A)

theorem blockCirculantExt2_def {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ) :
    blockCirculantExt2 Z_A = blockCirculant2 (circulantFirstCol2 Z_A) := by
  rfl

/-- The top-left $(N^{[2]} \times N^{[1]})$ block submatrix of $C^{[2]}(Z_A)$ recovers $Z_A$. -/
theorem block2_blockCirculantExt2_castLE {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hZ : IsBlockToeplitz2 Z_A) (i j : Fin N₂ × Fin N₁) :
    Matrix.of (fun p q ↦
      blockCirculantExt2 Z_A
        (Fin.castLE (by have := NeZero.pos N₂; omega) i.1,
          Fin.castLE (by have := NeZero.pos N₁; omega) i.2, p)
        (Fin.castLE (by have := NeZero.pos N₂; omega) j.1,
          Fin.castLE (by have := NeZero.pos N₁; omega) j.2, q)) =
      block2 Z_A i j := by
  ext p q
  simp only [blockCirculantExt2, blockCirculant2_apply, Matrix.of_apply, block2_apply]
  let n₂ := Fin.castLE (m := 2 * N₂ - 1) (by have := NeZero.pos N₂; omega) i.1 -
    Fin.castLE (m := 2 * N₂ - 1) (by have := NeZero.pos N₂; omega) j.1
  let n₁ := Fin.castLE (m := 2 * N₁ - 1) (by have := NeZero.pos N₁; omega) i.2 -
    Fin.castLE (m := 2 * N₁ - 1) (by have := NeZero.pos N₁; omega) j.2
  have hd2 := circulantPair_castLE_sub i.1 j.1
  have hd1 := circulantPair_castLE_sub i.2 j.2
  have htoe := hZ ((circulantPair n₂).1, (circulantPair n₁).1)
    ((circulantPair n₂).2, (circulantPair n₁).2) i j hd2 hd1
  exact congrFun (congrFun htoe p) q

/-- Every 2-level MBT matrix is uniquely determined by its $(2N^{[2]}-1)(2N^{[1]}-1)$ circulant
first-column blocks (`bare_jrnl.tex:158`). -/
theorem eq_of_isBlockToeplitz2_of_circulantFirstCol2_eq {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    {Z₁ Z₂ : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hZ₁ : IsBlockToeplitz2 Z₁) (hZ₂ : IsBlockToeplitz2 Z₂)
    (hcol : circulantFirstCol2 Z₁ = circulantFirstCol2 Z₂) :
    Z₁ = Z₂ := by
  ext ⟨i₂, i₁, p⟩ ⟨j₂, j₁, q⟩
  have hb₁ := block2_blockCirculantExt2_castLE hZ₁ (i₂, i₁) (j₂, j₁)
  have hb₂ := block2_blockCirculantExt2_castLE hZ₂ (i₂, i₁) (j₂, j₁)
  have hcext : blockCirculantExt2 Z₁ = blockCirculantExt2 Z₂ := by
    simp [blockCirculantExt2, hcol]
  rw [hcext] at hb₁
  have hblock : block2 Z₁ (i₂, i₁) (j₂, j₁) = block2 Z₂ (i₂, i₁) (j₂, j₁) :=
    hb₁.symm.trans hb₂
  exact congrFun (congrFun hblock p) q

/-- The number of blocks stored in $C_1^{[2]}(Z_A)$ scales linearly as $O(N^{[2]} N^{[1]})$:
$(2N^{[2]}-1)(2N^{[1]}-1) < 4 N^{[2]} N^{[1]}$ (`bare_jrnl.tex:158`). -/
theorem circulantBlocks2_card_le_four_mul (N₂ N₁ : ℕ) [NeZero N₂] [NeZero N₁] :
    Fintype.card (Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1)) < 4 * (N₂ * N₁) := by
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N₂)
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N₁)
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hsub2 : 2 * (m₂ + 1) - 1 = 2 * m₂ + 1 := by omega
  have hsub1 : 2 * (m₁ + 1) - 1 = 2 * m₁ + 1 := by omega
  rw [hsub2, hsub1]
  nlinarith

/-- Zero-padded embedding of an array current vector $I_A \in \mathbb{C}^{N_2 N_1 N_0}$ into the
2-level circulant space $\mathbb{C}^{(2N_2-1)(2N_1-1)N_0}$. -/
def zeroPad2 {N₂ N₁ N₀ : ℕ}
    (I_A : Fin N₂ × Fin N₁ × Fin N₀ → ℂ) :
    Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀ → ℂ :=
  fun j ↦
    if h : j.1.1 < N₂ ∧ j.2.1.1 < N₁ then
      I_A (⟨j.1.1, h.1⟩, ⟨j.2.1.1, h.2⟩, j.2.2)
    else
      0

theorem zeroPad2_def {N₂ N₁ N₀ : ℕ}
    (I_A : Fin N₂ × Fin N₁ × Fin N₀ → ℂ)
    (j : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀) :
    zeroPad2 I_A j =
      if h : j.1.1 < N₂ ∧ j.2.1.1 < N₁ then
        I_A (⟨j.1.1, h.1⟩, ⟨j.2.1.1, h.2⟩, j.2.2)
      else
        0 := by
  rfl

/-- Restriction of a padded circulant vector $V^{[2]}$ back to the physical array indices
`Fin N₂ × Fin N₁ × Fin N₀`. -/
def restrict2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (V : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀ → ℂ) :
    Fin N₂ × Fin N₁ × Fin N₀ → ℂ :=
  fun i ↦
    V (Fin.castLE (by have := NeZero.pos N₂; omega) i.1,
      Fin.castLE (by have := NeZero.pos N₁; omega) i.2.1, i.2.2)

theorem restrict2_def {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (V : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀ → ℂ)
    (i : Fin N₂ × Fin N₁ × Fin N₀) :
    restrict2 V i =
      V (Fin.castLE (by have := NeZero.pos N₂; omega) i.1,
        Fin.castLE (by have := NeZero.pos N₁; omega) i.2.1, i.2.2) := by
  rfl

/-- Zero-padded embedding of multi-excitation matrices $I \in \mathbb{C}^{(N_2 N_1 N_0) \times R}$
for simultaneous embedded element pattern (EEP) solves (`eq:eqProb`, `bare_jrnl.tex:254`). -/
def zeroPadRows2 {N₂ N₁ N₀ : ℕ} {ι : Type*}
    (I_mat : Matrix (Fin N₂ × Fin N₁ × Fin N₀) ι ℂ) :
    Matrix (Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀) ι ℂ :=
  Matrix.of fun j r ↦ zeroPad2 (fun i ↦ I_mat i r) j

/-- Row restriction of padded multi-excitation matrices back to `Fin N₂ × Fin N₁ × Fin N₀`. -/
def restrictRows2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁] {ι : Type*}
    (V_mat : Matrix (Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀) ι ℂ) :
    Matrix (Fin N₂ × Fin N₁ × Fin N₀) ι ℂ :=
  Matrix.of fun i r ↦ restrict2 (fun j ↦ V_mat j r) i

/-- **2-Level MLFFT Spectral Factorization** (`eq:multL`, `bare_jrnl.tex:166-170`):
$C^{[2]}(Z_A) = (\mathcal{F}^{[2]})^{-1} \mathrm{diag}_{N_0}(\mathcal{F}^{[2]} C_1^{[2]}(Z_A))
\mathcal{F}^{[2]}$. -/
theorem blockCirculantExt2_eq_mlfft2_inv_mul_blockDiag2 {N₂ N₁ N₀ : ℕ}
    [NeZero N₂] [NeZero N₁]
    (Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ) :
    blockCirculantExt2 Z_A =
      (mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀)⁻¹ *
        blockDiag2 (blockDft2 (circulantFirstCol2 Z_A)) *
        mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀ := by
  have hdiag := mlfft2_mul_blockCirculant2 (circulantFirstCol2 Z_A)
  calc
    blockCirculantExt2 Z_A
        = 1 * blockCirculant2 (circulantFirstCol2 Z_A) := by
          rw [one_mul, blockCirculantExt2]
    _ = ((mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀)⁻¹ *
          mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀) *
          blockCirculant2 (circulantFirstCol2 Z_A) := by rw [mlfft2_inv_mul]
    _ = (mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀)⁻¹ *
          (mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀ *
            blockCirculant2 (circulantFirstCol2 Z_A)) := by rw [Matrix.mul_assoc]
    _ = (mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀)⁻¹ *
          blockDiag2 (blockDft2 (circulantFirstCol2 Z_A)) *
          mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀ := by
          rw [hdiag, ← Matrix.mul_assoc]

/-- Fast MLFFT vector-multiplication identity (`eq:multL`, `bare_jrnl.tex:166-170`). -/
theorem blockCirculantExt2_mulVec_eq_mlfft2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ)
    (I_pad : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀ → ℂ) :
    blockCirculantExt2 Z_A *ᵥ I_pad =
      ((mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀)⁻¹ *
        blockDiag2 (blockDft2 (circulantFirstCol2 Z_A)) *
        mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀) *ᵥ I_pad := by
  rw [← blockCirculantExt2_eq_mlfft2_inv_mul_blockDiag2]

private def padEmb2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁] :
    (Fin N₂ × Fin N₁ × Fin N₀) ↪ (Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀) where
  toFun j :=
    (Fin.castLE (by have := NeZero.pos N₂; omega) j.1,
      Fin.castLE (by have := NeZero.pos N₁; omega) j.2.1, j.2.2)
  inj' := by
    rintro ⟨a₂, a₁, p⟩ ⟨b₂, b₁, q⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h₂, h₁, rfl⟩
    have ha₂ : a₂ = b₂ := Fin.castLE_injective _ h₂
    have ha₁ : a₁ = b₁ := Fin.castLE_injective _ h₁
    subst ha₂ ha₁
    rfl

@[simp]
private lemma padEmb2_apply {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (j : Fin N₂ × Fin N₁ × Fin N₀) :
    padEmb2 j =
      (Fin.castLE (by have := NeZero.pos N₂; omega) j.1,
        Fin.castLE (by have := NeZero.pos N₁; omega) j.2.1, j.2.2) :=
  rfl

private lemma zeroPad2_padEmb2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (I_A : Fin N₂ × Fin N₁ × Fin N₀ → ℂ) (j : Fin N₂ × Fin N₁ × Fin N₀) :
    zeroPad2 I_A (padEmb2 j) = I_A j := by
  rcases j with ⟨j₂, j₁, q⟩
  simp [zeroPad2, padEmb2_apply, j₂.2, j₁.2]

private lemma zeroPad2_eq_zero_of_not_mem {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    (I_A : Fin N₂ × Fin N₁ × Fin N₀ → ℂ)
    {k : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀}
    (hk : k ∉ Finset.univ.map padEmb2) :
    zeroPad2 I_A k = 0 := by
  by_cases hlt : k.1.1 < N₂ ∧ k.2.1.1 < N₁
  · exfalso
    apply hk
    rw [Finset.mem_map]
    refine ⟨(⟨k.1.1, hlt.1⟩, ⟨k.2.1.1, hlt.2⟩, k.2.2), Finset.mem_univ _, ?_⟩
    rcases k with ⟨k₂, k₁, q⟩
    ext <;> simp [padEmb2_apply]
  · simp only [zeroPad2, hlt, ↓reduceDIte]

/-- Multiplying $C^{[2]}(Z_A)$ (via MLFFT) by the zero-padded current vector $I_A^{[2]}$ and
restricting recovers $V_A = Z_A I_A$ exactly (`bare_jrnl.tex:165-171`). -/
theorem restrict2_blockCirculantExt2_mulVec_zeroPad2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hZ : IsBlockToeplitz2 Z_A) (I_A : Fin N₂ × Fin N₁ × Fin N₀ → ℂ) :
    restrict2 (blockCirculantExt2 Z_A *ᵥ zeroPad2 I_A) = Z_A *ᵥ I_A := by
  ext i
  simp only [restrict2, Matrix.mulVec, dotProduct]
  change (∑ k : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1) × Fin N₀,
      blockCirculantExt2 Z_A (padEmb2 i) k * zeroPad2 I_A k) =
    ∑ j : Fin N₂ × Fin N₁ × Fin N₀, Z_A i j * I_A j
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map padEmb2))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zeroPad2_padEmb2]
    have hb := block2_blockCirculantExt2_castLE hZ (i.1, i.2.1) (j.1, j.2.1)
    have hentry := congrFun (congrFun hb i.2.2) j.2.2
    rw [padEmb2_apply, padEmb2_apply]
    exact congrArg (· * I_A j) hentry
  · intro k _ hk
    rw [zeroPad2_eq_zero_of_not_mem I_A hk, mul_zero]

/-- Multi-excitation matrix version of fast MLFFT multiplication for simultaneous EEP solves
(`eq:eqProb`, `bare_jrnl.tex:254`). -/
theorem restrictRows2_blockCirculantExt2_mul_zeroPadRows2 {N₂ N₁ N₀ : ℕ}
    [NeZero N₂] [NeZero N₁] {ι : Type*}
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hZ : IsBlockToeplitz2 Z_A) (I_mat : Matrix (Fin N₂ × Fin N₁ × Fin N₀) ι ℂ) :
    restrictRows2 (blockCirculantExt2 Z_A * zeroPadRows2 I_mat) = Z_A * I_mat := by
  ext i r
  have hcol := restrict2_blockCirculantExt2_mulVec_zeroPad2 hZ (fun j ↦ I_mat j r)
  exact congrFun hcol i

/-! ### 2-Level Commutative Hermitian Conjugate Property (`eq:multCom`) -/

private lemma circulantFirstCol2_neg_eq_transpose {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hSymm : Z_A.IsSymm) (n : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1)) :
    circulantFirstCol2 Z_A (-n) = (circulantFirstCol2 Z_A n)ᵀ := by
  rcases n with ⟨n₂, n₁⟩
  change block2 Z_A
      ((circulantPair (-n₂)).1, (circulantPair (-n₁)).1)
      ((circulantPair (-n₂)).2, (circulantPair (-n₁)).2) =
    (block2 Z_A
      ((circulantPair n₂).1, (circulantPair n₁).1)
      ((circulantPair n₂).2, (circulantPair n₁).2))ᵀ
  rw [circulantPair_neg, circulantPair_neg]
  simp only [Prod.fst_swap, Prod.snd_swap]
  conv_rhs => rw [← block2_transpose, hSymm.eq]

/-- Symmetry of an MBT matrix $Z_A$ implies symmetry of its 2-level circulant extension
$C^{[2]}(Z_A)$. -/
theorem isSymm_blockCirculantExt2 {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hSymm : Z_A.IsSymm) :
    (blockCirculantExt2 Z_A).IsSymm := by
  ext ⟨r₂, r₁, p⟩ ⟨s₂, s₁, q⟩
  simp only [Matrix.transpose_apply, blockCirculantExt2, blockCirculant2_apply]
  have hneg : (s₂ - r₂, s₁ - r₁) = -(r₂ - s₂, r₁ - s₁) := by
    ext <;> simp [neg_sub]
  rw [hneg, circulantFirstCol2_neg_eq_transpose hSymm]
  rfl

/-- First block-column identity $C_1^{[2]}(Z_A^{\mathrm{H}}) = C_1^{[2]}(Z_A)^*$ under symmetry. -/
theorem circulantFirstCol2_conjTranspose_eq_map_star {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hSymm : Z_A.IsSymm) (n : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1)) :
    circulantFirstCol2 Z_Aᴴ n = (circulantFirstCol2 Z_A n).map star := by
  have hZH : Z_Aᴴ = Z_A.map star := by
    ext ip jq
    have h := congrFun (congrFun hSymm.eq ip) jq
    simp only [Matrix.transpose_apply] at h
    simp [Matrix.conjTranspose_apply, ← h]
  simp [circulantFirstCol2, hZH]

/-- Under symmetry of $Z_A$, $C^{[2]}(Z_A^{\mathrm{H}}) = C^{[2]}(Z_A)^{\mathrm{H}}$. -/
theorem blockCirculantExt2_conjTranspose_eq {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hSymm : Z_A.IsSymm) :
    blockCirculantExt2 Z_Aᴴ = (blockCirculantExt2 Z_A)ᴴ := by
  have hmap : blockCirculantExt2 Z_Aᴴ = (blockCirculantExt2 Z_A).map star := by
    ext ⟨r₂, r₁, p⟩ ⟨s₂, s₁, q⟩
    simp [blockCirculantExt2, circulantFirstCol2_conjTranspose_eq_map_star hSymm]
  rw [hmap]
  ext ⟨r₂, r₁, p⟩ ⟨s₂, s₁, q⟩
  have hsym := congrFun (congrFun (isSymm_blockCirculantExt2 hSymm).eq (r₂, r₁, p)) (s₂, s₁, q)
  simp only [Matrix.transpose_apply] at hsym
  simp [Matrix.conjTranspose_apply, hsym]

/-- **2-Level Commutative Hermitian Conjugate Property** (`eq:multCom`, `bare_jrnl.tex:240-241`):
for every complex-symmetric 2-level MBT matrix $Z_A$, the 2-level MLFFT of $C_1^{[2]}(Z_A^H)$
equals the blockwise Hermitian conjugate of $\mathcal{F}^{[2]}(C_1^{[2]}(Z_A))$. -/
theorem blockDft2_circulantFirstCol2_conjTranspose {N₂ N₁ N₀ : ℕ} [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hSymm : Z_A.IsSymm) (k₂ : Fin (2 * N₂ - 1)) (k₁ : Fin (2 * N₁ - 1)) :
    blockDft2 (circulantFirstCol2 Z_Aᴴ) k₂ k₁ =
      (blockDft2 (circulantFirstCol2 Z_A) k₂ k₁)ᴴ := by
  have hlhs :
      blockDft2 (circulantFirstCol2 Z_Aᴴ) k₂ k₁ =
        ∑ n : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1),
          (dftCoeff (2 * N₂ - 1) k₂ n.1 * dftCoeff (2 * N₁ - 1) k₁ n.2) •
            (circulantFirstCol2 Z_A n).map star := by
    rw [Fintype.sum_prod_type]
    simp [blockDft2_apply, circulantFirstCol2_conjTranspose_eq_map_star hSymm]
  have hrhs :
      (blockDft2 (circulantFirstCol2 Z_A) k₂ k₁)ᴴ =
        ∑ m : Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1),
          (star (dftCoeff (2 * N₂ - 1) k₂ m.1) * star (dftCoeff (2 * N₁ - 1) k₁ m.2)) •
            (circulantFirstCol2 Z_A m)ᴴ := by
    rw [Fintype.sum_prod_type]
    ext p q
    simp [blockDft2_apply, Matrix.sum_apply, mul_comm]
  rw [hlhs, hrhs]
  refine Fintype.sum_equiv (Equiv.neg (Fin (2 * N₂ - 1) × Fin (2 * N₁ - 1))) _ _ fun n ↦ ?_
  rw [Equiv.neg_apply]
  have hn1 : (-n).1 = -n.1 := rfl
  have hn2 : (-n).2 = -n.2 := rfl
  rw [hn1, hn2, dftCoeff_neg, dftCoeff_neg, star_star, star_star]
  refine congrArg
    (fun M : Matrix (Fin N₀) (Fin N₀) ℂ ↦
      (dftCoeff (2 * N₂ - 1) k₂ n.1 * dftCoeff (2 * N₁ - 1) k₁ n.2) • M) ?_
  have htr := circulantFirstCol2_neg_eq_transpose hSymm n
  ext p q
  have hqp := congrFun (congrFun htr q) p
  simp only [Matrix.transpose_apply] at hqp
  simp [Matrix.conjTranspose_apply, hqp]

/-- Operator-level 2-level MLFFT Hermitian block-diagonalization:
$\mathcal{F}^{[2]} C^{[2]}(Z_A)^{\mathrm{H}} (\mathcal{F}^{[2]})^{-1} =
(\mathrm{diag}_{N_0}(\mathcal{F}^{[2]}(C_1^{[2]}(Z_A))))^{\mathrm{H}}$. -/
theorem mlfft2_mul_conjTranspose_blockCirculantExt2_mul_inv {N₂ N₁ N₀ : ℕ}
    [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hSymm : Z_A.IsSymm) :
    mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀ *
        (blockCirculantExt2 Z_A)ᴴ *
        (mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀)⁻¹ =
      (blockDiag2 (blockDft2 (circulantFirstCol2 Z_A)))ᴴ := by
  rw [← blockCirculantExt2_conjTranspose_eq hSymm, blockCirculantExt2,
    mlfft2_mul_blockCirculant2_mul_inv, conjTranspose_blockDiag2]
  congr 1
  ext k₂ k₁ p q
  rw [blockDft2_circulantFirstCol2_conjTranspose hSymm k₂ k₁]

/-- Adjoint matrix-vector product $Z_A^{\mathrm{H}} w$ computed from stored
$\mathcal{F}^{[2]}(C_1^{[2]}(Z_A))$ alone by applying blockwise Hermitian conjugation during
transform-domain multiplication (`bare_jrnl.tex:243-245`). -/
theorem restrict2_conjTranspose_mlfft2_mulVec_zeroPad2 {N₂ N₁ N₀ : ℕ}
    [NeZero N₂] [NeZero N₁]
    {Z_A : Matrix (Fin N₂ × Fin N₁ × Fin N₀) (Fin N₂ × Fin N₁ × Fin N₀) ℂ}
    (hZ : IsBlockToeplitz2 Z_A) (hSymm : Z_A.IsSymm)
    (w : Fin N₂ × Fin N₁ × Fin N₀ → ℂ) :
    restrict2
      (((mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀)⁻¹ *
        (blockDiag2 (blockDft2 (circulantFirstCol2 Z_A)))ᴴ *
        mlfft2 (2 * N₂ - 1) (2 * N₁ - 1) N₀) *ᵥ zeroPad2 w) =
      Z_Aᴴ *ᵥ w := by
  have hblock :
      (blockDiag2 (blockDft2 (circulantFirstCol2 Z_A)))ᴴ =
        blockDiag2 (blockDft2 (circulantFirstCol2 Z_Aᴴ)) := by
    rw [conjTranspose_blockDiag2]
    congr 1
    ext k₂ k₁ p q
    rw [blockDft2_circulantFirstCol2_conjTranspose hSymm k₂ k₁]
  rw [hblock, ← blockCirculantExt2_eq_mlfft2_inv_mul_blockDiag2]
  exact restrict2_blockCirculantExt2_mulVec_zeroPad2 hZ.conjTranspose w

/-! ### 4D Data Arrangement Permutation for Fast MLFFT (`sec:dataStruct`) -/

/-- Coordinate bijection between the 2D stacked block-column layout
`((n₂, n₁, p), q)` (Fig. 1b) and the 4D array layout `(p, q, n₁, n₂)` keeping inner blocks in
dimensions 1–2 and stacking circulant levels along dimensions 3–4 (Fig. 1c & Fig. 3,
`bare_jrnl.tex:404-415`). -/
def layout2DTo4DEquiv (K₂ K₁ N₀ : ℕ) :
    ((Fin K₂ × Fin K₁ × Fin N₀) × Fin N₀) ≃ (Fin N₀ × Fin N₀ × Fin K₁ × Fin K₂) where
  toFun idx := (idx.1.2.2, idx.2, idx.1.2.1, idx.1.1)
  invFun idx := ((idx.2.2.2, idx.2.2.1, idx.1), idx.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem layout2DTo4DEquiv_apply (K₂ K₁ N₀ : ℕ)
    (idx : (Fin K₂ × Fin K₁ × Fin N₀) × Fin N₀) :
    layout2DTo4DEquiv K₂ K₁ N₀ idx = (idx.1.2.2, idx.2, idx.1.2.1, idx.1.1) := by
  rfl

@[simp]
theorem layout2DTo4DEquiv_symm_apply (K₂ K₁ N₀ : ℕ)
    (idx : Fin N₀ × Fin N₀ × Fin K₁ × Fin K₂) :
    (layout2DTo4DEquiv K₂ K₁ N₀).symm idx = ((idx.2.2.2, idx.2.2.1, idx.1), idx.2.1) := by
  rfl

/-- Four-dimensional tensor representation of the circulant first block-column `c`. -/
def to4DArray {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ) :
    Fin N₀ × Fin N₀ × Fin K₁ × Fin K₂ → ℂ :=
  fun idx ↦ c (idx.2.2.2, idx.2.2.1) idx.1 idx.2.1

/-- Sequential 1D DFTs applied along dimension 3 (`Fin K₁`) and dimension 4 (`Fin K₂`) of a
4D array (`bare_jrnl.tex:408`). -/
def dft4D {K₂ K₁ N₀ : ℕ}
    (A : Fin N₀ × Fin N₀ × Fin K₁ × Fin K₂ → ℂ) :
    Fin N₀ × Fin N₀ × Fin K₁ × Fin K₂ → ℂ :=
  fun idx ↦
    ∑ n₂ : Fin K₂, dftCoeff K₂ idx.2.2.2 n₂ *
      (∑ n₁ : Fin K₁, dftCoeff K₁ idx.2.2.1 n₁ *
        A (idx.1, idx.2.1, n₁, n₂))

/-- Applying the two 1D FFTs along dimensions 3 and 4 of `to4DArray c` yields the exact
coordinate permutation of the 2-level MLFFT `blockDft2 c` (`bare_jrnl.tex:408`). -/
theorem dft4D_eq_blockDft2 {K₂ K₁ N₀ : ℕ}
    (c : Fin K₂ × Fin K₁ → Matrix (Fin N₀) (Fin N₀) ℂ)
    (idx : (Fin K₂ × Fin K₁ × Fin N₀) × Fin N₀) :
    dft4D (to4DArray c) (layout2DTo4DEquiv K₂ K₁ N₀ idx) =
      blockDft2 c idx.1.1 idx.1.2.1 idx.1.2.2 idx.2 := by
  rcases idx with ⟨⟨k₂, k₁, p⟩, q⟩
  simp only [dft4D, layout2DTo4DEquiv_apply, to4DArray, blockDft2_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  ring

end

end Papers.arxiv_2608_17844
