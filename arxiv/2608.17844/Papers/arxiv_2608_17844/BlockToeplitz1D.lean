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

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Group.Fin.Basic

/-!
# Discrete Fourier Transform and 1-Level Block-Toeplitz Hermitian Commutation

This module formalizes the discrete Fourier transform matrix, the 1-level and 2-level MLFFT
Kronecker operators, the $(2N-1)$-block circulant embedding of 1-level block-Toeplitz matrices,
1-level block-Fourier diagonalization, and the commutative Hermitian conjugate property of
complex-symmetric 1-level block-Toeplitz matrices from Sections II-A, II-D, and Appendix A
(`app:herm`) of Hultin, Åkerstedt, and Jonsson (`arXiv:2608.17844v2`), built on the canonical
`PaperLib` and `Mathlib` carriers `Matrix.IsBlockToeplitz`, `Matrix.blockCirculant`, and
`Matrix.blockDiagonal`.

## Main declarations

- `Papers.arxiv_2608_17844.dftMatrix`, `Papers.arxiv_2608_17844.mlfft1`,
  `Papers.arxiv_2608_17844.mlfft2`: discrete Fourier transform matrix and 1-level / 2-level
  MLFFT Kronecker operators, together with orthogonality and explicit inverse theorems.
- `Papers.arxiv_2608_17844.circulantFirstCol1`,
  `Papers.arxiv_2608_17844.blockCirculantExt1`, `Papers.arxiv_2608_17844.blockDft1`:
  $(2N-1)$-block circulant extensions of `Matrix.IsBlockToeplitz` matrices (via
  `Matrix.blockCirculant`) and 1-level block DFT.
- `Papers.arxiv_2608_17844.exists_blockDft1_conjTranspose_ne`: non-commutativity of the 1-level
  block DFT with blockwise Hermitian conjugation on general block arrays.
- `Papers.arxiv_2608_17844.blockCirculantExt1_conjTranspose_eq_map_star`,
  `Papers.arxiv_2608_17844.mlfft1_mul_blockCirculantExt1_mul_inv`,
  `Papers.arxiv_2608_17844.blockDft1_circulantFirstCol1_conjTranspose`,
  `Papers.arxiv_2608_17844.mlfft1_mul_conjTranspose_blockCirculantExt1_mul_inv`:
  1-level circulant conjugation, Fourier block-diagonalization, and blockwise commutation of the
  1-level block DFT with Hermitian conjugation for complex-symmetric block-Toeplitz matrices.

## Source correspondence

- `eq:F2` (`bare_jrnl.tex:162-164`, `arXiv:2608.17844v2`): `Papers.arxiv_2608_17844.mlfft2`,
  `Papers.arxiv_2608_17844.mlfft2_def`, `Papers.arxiv_2608_17844.mlfft2_inv`,
  `Papers.arxiv_2608_17844.isUnit_mlfft2`.
- `eq:scalarC`, `eq:CHerm`, `eq:FHerm`, `eq:FCC`, `eq:FHC`, `eq:FHC2` & Appendix A (`app:herm`)
  block-diagonalization displays (`bare_jrnl.tex:238, 608-672`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.exists_blockDft1_conjTranspose_ne`,
  `Papers.arxiv_2608_17844.circulantFirstCol1_of_lt`,
  `Papers.arxiv_2608_17844.circulantFirstCol1_of_isSymm_ge`,
  `Papers.arxiv_2608_17844.blockCirculantExt1_conjTranspose_eq_map_star`,
  `Papers.arxiv_2608_17844.mlfft1_mul_blockCirculantExt1_conjTranspose_eq_map_star`,
  `Papers.arxiv_2608_17844.mlfft1_mul_blockCirculantExt1_mul_inv`,
  `Papers.arxiv_2608_17844.dftCoeff_eq_star_sub`,
  `Papers.arxiv_2608_17844.blockDft1_circulantFirstCol1_conjTranspose_expand`,
  `Papers.arxiv_2608_17844.conjTranspose_blockDft1_circulantFirstCol1_expand`,
  `Papers.arxiv_2608_17844.blockDft1_circulantFirstCol1_conjTranspose`,
  `Papers.arxiv_2608_17844.mlfft1_mul_conjTranspose_blockCirculantExt1_mul_inv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_17844

open Matrix
open scoped Matrix Kronecker

noncomputable section

/-! ### Discrete Fourier Transform and Multilevel FFT Operators -/

/-- Unnormalized discrete Fourier transform phase $\exp(-2\pi i k n / K)$ on `Fin K`. -/
def dftCoeff (K : ℕ) (k n : Fin K) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (K : ℂ))

theorem dftCoeff_def (K : ℕ) (k n : Fin K) :
    dftCoeff K k n =
      Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (K : ℂ)) := by
  rfl

@[simp]
theorem dftCoeff_zero_right {K : ℕ} [NeZero K] (k : Fin K) :
    dftCoeff K k 0 = 1 := by
  simp [dftCoeff]

@[simp]
theorem dftCoeff_zero_left {K : ℕ} [NeZero K] (n : Fin K) :
    dftCoeff K 0 n = 1 := by
  simp [dftCoeff]

private lemma cexp_neg_two_pi_I_int_mul (m : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
  have h : -2 * Real.pi * Complex.I * (m : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-m)

/-- Conjugate symmetry of equispaced Fourier coefficients around the unit circle:
$\exp(-2\pi i k n / K) = \overline{\exp(-2\pi i k (K - n) / K)}$ for $1 \le n < K$. -/
theorem dftCoeff_eq_star_sub {K : ℕ} (k n : Fin K) (hn : 0 < n.1) :
    dftCoeff K k n = star (dftCoeff K k ⟨K - n.1, by omega⟩) := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans hn n.2))
  have hsub : ((K - n.1 : ℕ) : ℂ) = (K : ℂ) - (n.1 : ℂ) := Nat.cast_sub (le_of_lt n.2)
  rw [dftCoeff, dftCoeff, Complex.star_def, ← Complex.exp_conj]
  simp only [hsub, map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, map_sub]
  have hexp :
      -2 * (Real.pi : ℂ) * (-Complex.I) * (k.1 : ℂ) * ((K : ℂ) - (n.1 : ℂ)) / (K : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (K : ℂ) +
          ((k.1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hK]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Modular negation in `Fin K` conjugates the discrete Fourier coefficient. -/
theorem dftCoeff_neg {K : ℕ} [NeZero K] (k n : Fin K) :
    dftCoeff K k (-n) = star (dftCoeff K k n) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : 0 < n.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hn)
    have hlt_sub : K - n.1 < K := by omega
    have hneg : (-n : Fin K) = ⟨K - n.1, hlt_sub⟩ := by
      ext
      rw [Fin.neg_def]
      exact Nat.mod_eq_of_lt hlt_sub
    rw [hneg]
    simpa only [star_star] using (congrArg star (dftCoeff_eq_star_sub k n hpos)).symm

/-- Modular addition in `Fin K` multiplies discrete Fourier coefficients. -/
theorem dftCoeff_add {K : ℕ} [NeZero K] (k r s : Fin K) :
    dftCoeff K k (r + s) = dftCoeff K k r * dftCoeff K k s := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [dftCoeff, dftCoeff, dftCoeff, ← Complex.exp_add]
  by_cases hlt : r.1 + s.1 < K
  · have hnotle : ¬ K ≤ r.1 + s.1 := not_le.mpr hlt
    have hval : (r + s).1 = r.1 + s.1 := by
      rw [Fin.val_add_eq_ite]
      simp [hnotle]
    rw [hval, Nat.cast_add]
    congr 1
    field_simp [hK]
    ring
  · have hle : K ≤ r.1 + s.1 := not_lt.mp hlt
    have hval : (r + s).1 = r.1 + s.1 - K := by
      rw [Fin.val_add_eq_ite]
      simp [hle]
    rw [hval, Nat.cast_sub hle, Nat.cast_add]
    have hsplit :
        -2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * ((r.1 : ℂ) + (s.1 : ℂ) - (K : ℂ)) /
            (K : ℂ) =
          (-2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (r.1 : ℂ) / (K : ℂ) +
            -2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (s.1 : ℂ) / (K : ℂ)) +
            ((k.1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hK]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Modular subtraction in `Fin K` multiplies by the conjugate Fourier coefficient. -/
theorem dftCoeff_sub {K : ℕ} [NeZero K] (k r s : Fin K) :
    dftCoeff K k (r - s) = dftCoeff K k r * star (dftCoeff K k s) := by
  rw [sub_eq_add_neg, dftCoeff_add, dftCoeff_neg]

/-- Unnormalized $K \times K$ discrete Fourier transform matrix $\mathcal{F}_K$. -/
def dftMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun k n ↦ dftCoeff K k n

theorem dftMatrix_def (K : ℕ) :
    dftMatrix K = Matrix.of fun k n ↦ dftCoeff K k n := by
  rfl

@[simp]
theorem dftMatrix_apply (K : ℕ) (k n : Fin K) :
    dftMatrix K k n = dftCoeff K k n := by
  rfl

private lemma dftCoeff_orthogonality {K : ℕ} [NeZero K] (k k' : Fin K) :
    ∑ n : Fin K, dftCoeff K k n * star (dftCoeff K k' n) =
      if k = k' then (K : ℂ) else 0 := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  let z : ℂ := -2 * Real.pi * Complex.I * ((k.1 : ℂ) - (k'.1 : ℂ)) / (K : ℂ)
  let ζ : ℂ := Complex.exp z
  have hterm (n : Fin K) : dftCoeff K k n * star (dftCoeff K k' n) = ζ ^ n.1 := by
    rw [dftCoeff, dftCoeff, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [ζ, z, ← Complex.exp_nat_mul, map_div₀, map_mul, map_neg, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    congr 1
    field_simp [hK]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ζ ^ m) K]
  split_ifs with hkk
  · subst hkk
    have hz : ζ = 1 := by simp [ζ, z]
    simp [hz]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcast : -((k.1 : ℂ) - (k'.1 : ℂ)) = (m : ℂ) * (K : ℂ) := by
        have hm' :
            (-((k.1 : ℂ) - (k'.1 : ℂ)) / (K : ℂ)) * (2 * Real.pi * Complex.I) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
          have hrew :
              z = (-((k.1 : ℂ) - (k'.1 : ℂ)) / (K : ℂ)) * (2 * Real.pi * Complex.I) := by
            simp only [z]
            ring
          rwa [← hrew]
        have hdiv := mul_right_cancel₀ hpi hm'
        exact (div_eq_iff hK).mp hdiv
      have hint : -((k.1 : ℤ) - (k'.1 : ℤ)) = m * (K : ℤ) := by
        exact_mod_cast hcast
      have hk1 : k.1 < K := k.2
      have hk2 : k'.1 < K := k'.2
      have hlt1 : -(K : ℤ) < -((k.1 : ℤ) - (k'.1 : ℤ)) := by omega
      have hlt2 : -((k.1 : ℤ) - (k'.1 : ℤ)) < (K : ℤ) := by omega
      have hm0 : m = 0 := by
        by_contra hm0
        rcases lt_or_gt_of_ne hm0 with hneg | hpos
        · have hle : m * (K : ℤ) ≤ -1 * (K : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        · have hge : 1 * (K : ℤ) ≤ m * (K : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
      rw [hm0, zero_mul] at hint
      apply hkk
      ext
      omega
    have hζK : ζ ^ K = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (K : ℂ) * z = -2 * Real.pi * Complex.I * (((k.1 : ℤ) - (k'.1 : ℤ) : ℤ) : ℂ) := by
        simp only [z]
        push_cast
        field_simp [hK]
      rw [hexp]
      exact cexp_neg_two_pi_I_int_mul ((k.1 : ℤ) - (k'.1 : ℤ))
    rw [geom_sum_eq hζ_ne, hζK, sub_self, zero_div]

/-- The DFT matrix is complex symmetric: $\mathcal{F}_K^{\mathrm{T}} = \mathcal{F}_K$. -/
theorem isSymm_dftMatrix (K : ℕ) : (dftMatrix K).IsSymm := by
  ext k n
  simp [dftMatrix, dftCoeff, mul_comm, mul_left_comm]

/-- Right orthogonality of the unnormalized DFT matrix:
$\mathcal{F}_K \mathcal{F}_K^{\mathrm{H}} = K \mathbb{I}_K$. -/
theorem dftMatrix_mul_conjTranspose {K : ℕ} [NeZero K] :
    dftMatrix K * (dftMatrix K)ᴴ = (K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, dftMatrix]
  simpa [Matrix.one_apply] using dftCoeff_orthogonality k k'

/-- Left orthogonality of the unnormalized DFT matrix:
$\mathcal{F}_K^{\mathrm{H}} \mathcal{F}_K = K \mathbb{I}_K$. -/
theorem conjTranspose_mul_dftMatrix {K : ℕ} [NeZero K] :
    (dftMatrix K)ᴴ * dftMatrix K = (K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  ext n n'
  rw [Matrix.mul_apply]
  have hswap :
      (∑ k : Fin K, ((dftMatrix K)ᴴ n k) * dftMatrix K k n') =
        ∑ k : Fin K, dftCoeff K n' k * star (dftCoeff K n k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : dftCoeff K k n = dftCoeff K n k := by
      simp [dftCoeff, mul_comm, mul_left_comm]
    have h2 : dftCoeff K k n' = dftCoeff K n' k := by
      simp [dftCoeff, mul_comm, mul_left_comm]
    simp [dftMatrix, h1, h2, mul_comm]
  rw [hswap, dftCoeff_orthogonality]
  by_cases h : n' = n
  · subst h
    simp
  · have hne : n ≠ n' := Ne.symm h
    simp [h, hne]

/-- Right inverse identity for $K^{-1} \mathcal{F}_K^{\mathrm{H}}$. -/
theorem dftMatrix_mul_inv_conjTranspose {K : ℕ} [NeZero K] :
    dftMatrix K * ((K : ℂ)⁻¹ • (dftMatrix K)ᴴ) = 1 := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [Matrix.mul_smul, dftMatrix_mul_conjTranspose, smul_smul, inv_mul_cancel₀ hK, one_smul]

/-- Left inverse identity for $K^{-1} \mathcal{F}_K^{\mathrm{H}}$. -/
theorem inv_conjTranspose_mul_dftMatrix {K : ℕ} [NeZero K] :
    ((K : ℂ)⁻¹ • (dftMatrix K)ᴴ) * dftMatrix K = 1 := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [Matrix.smul_mul, conjTranspose_mul_dftMatrix, smul_smul, inv_mul_cancel₀ hK, one_smul]

/-- The unnormalized DFT matrix $\mathcal{F}_K$ is invertible for $K \ge 1$. -/
theorem isUnit_dftMatrix {K : ℕ} [NeZero K] : IsUnit (dftMatrix K) :=
  ⟨⟨dftMatrix K, (K : ℂ)⁻¹ • (dftMatrix K)ᴴ,
    dftMatrix_mul_inv_conjTranspose, inv_conjTranspose_mul_dftMatrix⟩, rfl⟩

/-- Explicit inverse of $\mathcal{F}_K$:
$\mathcal{F}_K^{-1} = K^{-1} \mathcal{F}_K^{\mathrm{H}}$. -/
theorem dftMatrix_inv {K : ℕ} [NeZero K] :
    (dftMatrix K)⁻¹ = (K : ℂ)⁻¹ • (dftMatrix K)ᴴ :=
  Matrix.inv_eq_right_inv dftMatrix_mul_inv_conjTranspose

/-- One-level block-Fourier transform $\mathcal{F}^{[1]} = \mathcal{F}_K \otimes \mathbb{I}_l$. -/
def mlfft1 (K l : ℕ) : Matrix (Fin K × Fin l) (Fin K × Fin l) ℂ :=
  dftMatrix K ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)

theorem mlfft1_def (K l : ℕ) :
    mlfft1 K l = dftMatrix K ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
  rfl

@[simp]
theorem mlfft1_apply (K l : ℕ) (kp nq : Fin K × Fin l) :
    mlfft1 K l kp nq = dftCoeff K kp.1 nq.1 * (if kp.2 = nq.2 then 1 else 0) := by
  simp [mlfft1, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Two-level MLFFT matrix
$\mathcal{F}^{[2]} = \mathcal{F}_{K_2} \otimes (\mathcal{F}_{K_1} \otimes \mathbb{I}_{N_0})$. -/
def mlfft2 (K₂ K₁ N₀ : ℕ) :
    Matrix (Fin K₂ × Fin K₁ × Fin N₀) (Fin K₂ × Fin K₁ × Fin N₀) ℂ :=
  dftMatrix K₂ ⊗ₖ (dftMatrix K₁ ⊗ₖ (1 : Matrix (Fin N₀) (Fin N₀) ℂ))

theorem mlfft2_def (K₂ K₁ N₀ : ℕ) :
    mlfft2 K₂ K₁ N₀ = dftMatrix K₂ ⊗ₖ (dftMatrix K₁ ⊗ₖ (1 : Matrix (Fin N₀) (Fin N₀) ℂ)) := by
  rfl

theorem mlfft2_eq_kronecker_mlfft1 (K₂ K₁ N₀ : ℕ) :
    mlfft2 K₂ K₁ N₀ = dftMatrix K₂ ⊗ₖ mlfft1 K₁ N₀ := by
  rfl

@[simp]
theorem mlfft2_apply (K₂ K₁ N₀ : ℕ) (k n : Fin K₂ × Fin K₁ × Fin N₀) :
    mlfft2 K₂ K₁ N₀ k n =
      dftCoeff K₂ k.1 n.1 *
        (dftCoeff K₁ k.2.1 n.2.1 * (if k.2.2 = n.2.2 then 1 else 0)) := by
  simp [mlfft2, Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma mlfft1_mul_invCandidate {K l : ℕ} [NeZero K] :
    mlfft1 K l * (((K : ℂ)⁻¹ • (dftMatrix K)ᴴ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) = 1 := by
  rw [mlfft1, ← Matrix.mul_kronecker_mul, dftMatrix_mul_inv_conjTranspose, mul_one,
    Matrix.one_kronecker_one]

private lemma invCandidate_mul_mlfft1 {K l : ℕ} [NeZero K] :
    (((K : ℂ)⁻¹ • (dftMatrix K)ᴴ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) * mlfft1 K l = 1 := by
  rw [mlfft1, ← Matrix.mul_kronecker_mul, inv_conjTranspose_mul_dftMatrix, one_mul,
    Matrix.one_kronecker_one]

/-- Invertibility of the 1-level block-Fourier transform $\mathcal{F}^{[1]}$. -/
theorem isUnit_mlfft1 {K l : ℕ} [NeZero K] : IsUnit (mlfft1 K l) :=
  ⟨⟨mlfft1 K l, ((K : ℂ)⁻¹ • (dftMatrix K)ᴴ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ),
    mlfft1_mul_invCandidate, invCandidate_mul_mlfft1⟩, rfl⟩

/-- Explicit inverse of the 1-level block-Fourier transform $\mathcal{F}^{[1]}$. -/
theorem mlfft1_inv {K l : ℕ} [NeZero K] :
    (mlfft1 K l)⁻¹ = ((K : ℂ)⁻¹ • (dftMatrix K)ᴴ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) :=
  Matrix.inv_eq_right_inv mlfft1_mul_invCandidate

private lemma mlfft2_mul_invCandidate {K₂ K₁ N₀ : ℕ} [NeZero K₂] [NeZero K₁] :
    mlfft2 K₂ K₁ N₀ *
      (((K₂ : ℂ)⁻¹ • (dftMatrix K₂)ᴴ) ⊗ₖ
        (((K₁ : ℂ)⁻¹ • (dftMatrix K₁)ᴴ) ⊗ₖ (1 : Matrix (Fin N₀) (Fin N₀) ℂ))) = 1 := by
  rw [mlfft2_eq_kronecker_mlfft1, ← Matrix.mul_kronecker_mul, dftMatrix_mul_inv_conjTranspose,
    mlfft1_mul_invCandidate, Matrix.one_kronecker_one]

private lemma invCandidate_mul_mlfft2 {K₂ K₁ N₀ : ℕ} [NeZero K₂] [NeZero K₁] :
    (((K₂ : ℂ)⁻¹ • (dftMatrix K₂)ᴴ) ⊗ₖ
      (((K₁ : ℂ)⁻¹ • (dftMatrix K₁)ᴴ) ⊗ₖ (1 : Matrix (Fin N₀) (Fin N₀) ℂ))) *
      mlfft2 K₂ K₁ N₀ = 1 := by
  rw [mlfft2_eq_kronecker_mlfft1, ← Matrix.mul_kronecker_mul, inv_conjTranspose_mul_dftMatrix,
    invCandidate_mul_mlfft1, Matrix.one_kronecker_one]

/-- Invertibility of the 2-level MLFFT matrix $\mathcal{F}^{[2]}$. -/
theorem isUnit_mlfft2 {K₂ K₁ N₀ : ℕ} [NeZero K₂] [NeZero K₁] :
    IsUnit (mlfft2 K₂ K₁ N₀) :=
  ⟨⟨mlfft2 K₂ K₁ N₀,
    ((K₂ : ℂ)⁻¹ • (dftMatrix K₂)ᴴ) ⊗ₖ
      (((K₁ : ℂ)⁻¹ • (dftMatrix K₁)ᴴ) ⊗ₖ (1 : Matrix (Fin N₀) (Fin N₀) ℂ)),
    mlfft2_mul_invCandidate, invCandidate_mul_mlfft2⟩, rfl⟩

/-- Explicit inverse of the 2-level MLFFT matrix $\mathcal{F}^{[2]}$. -/
theorem mlfft2_inv {K₂ K₁ N₀ : ℕ} [NeZero K₂] [NeZero K₁] :
    (mlfft2 K₂ K₁ N₀)⁻¹ =
      ((K₂ : ℂ)⁻¹ • (dftMatrix K₂)ᴴ) ⊗ₖ
        (((K₁ : ℂ)⁻¹ • (dftMatrix K₁)ᴴ) ⊗ₖ (1 : Matrix (Fin N₀) (Fin N₀) ℂ)) :=
  Matrix.inv_eq_right_inv mlfft2_mul_invCandidate

/-- Right inverse product $\mathcal{F}^{[2]} (\mathcal{F}^{[2]})^{-1} = \mathbb{I}$. -/
theorem mlfft2_mul_inv {K₂ K₁ N₀ : ℕ} [NeZero K₂] [NeZero K₁] :
    mlfft2 K₂ K₁ N₀ * (mlfft2 K₂ K₁ N₀)⁻¹ = 1 := by
  rw [mlfft2_inv]
  exact mlfft2_mul_invCandidate

/-- Left inverse product $(\mathcal{F}^{[2]})^{-1} \mathcal{F}^{[2]} = \mathbb{I}$. -/
theorem mlfft2_inv_mul {K₂ K₁ N₀ : ℕ} [NeZero K₂] [NeZero K₁] :
    (mlfft2 K₂ K₁ N₀)⁻¹ * mlfft2 K₂ K₁ N₀ = 1 := by
  rw [mlfft2_inv]
  exact invCandidate_mul_mlfft2

/-! ### 1-Level Block-Toeplitz Matrices, Circulant Extensions, and Hermitian Commutation -/

/-- Extraction of the $(i, j)$ inner $l \times l$ block of a 1-level block matrix. -/
def block1 {N l : ℕ} {R : Type*} (M : Matrix (Fin N × Fin l) (Fin N × Fin l) R)
    (i j : Fin N) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun p q ↦ M (i, p) (j, q)

theorem block1_def {N l : ℕ} {R : Type*} (M : Matrix (Fin N × Fin l) (Fin N × Fin l) R)
    (i j : Fin N) :
    block1 M i j = Matrix.of fun p q ↦ M (i, p) (j, q) := by
  rfl

@[simp]
theorem block1_apply {N l : ℕ} {R : Type*} (M : Matrix (Fin N × Fin l) (Fin N × Fin l) R)
    (i j : Fin N) (p q : Fin l) :
    block1 M i j p q = M (i, p) (j, q) := by
  rfl

@[simp]
theorem block1_transpose {N l : ℕ} {R : Type*} (M : Matrix (Fin N × Fin l) (Fin N × Fin l) R)
    (i j : Fin N) :
    block1 Mᵀ i j = (block1 M j i)ᵀ := by
  ext p q
  rfl

@[simp]
theorem block1_conjTranspose {N l : ℕ} {R : Type*} [Star R]
    (M : Matrix (Fin N × Fin l) (Fin N × Fin l) R) (i j : Fin N) :
    block1 Mᴴ i j = (block1 M j i)ᴴ := by
  ext p q
  rfl

@[simp]
theorem block1_map {N l : ℕ} {R S : Type*} (M : Matrix (Fin N × Fin l) (Fin N × Fin l) R)
    (f : R → S) (i j : Fin N) :
    block1 (M.map f) i j = (block1 M i j).map f := by
  ext p q
  rfl

/-- One-level block discrete Fourier transform of a block-column `c`:
$[\mathcal{F}^{[1]}(c)]_k = \sum_{n=0}^{K-1} c_n \exp(-2\pi i k n / K)$. -/
def blockDft1 {K l : ℕ} (c : Fin K → Matrix (Fin l) (Fin l) ℂ) :
    Fin K → Matrix (Fin l) (Fin l) ℂ :=
  fun k ↦ ∑ n : Fin K, dftCoeff K k n • c n

theorem blockDft1_def {K l : ℕ} (c : Fin K → Matrix (Fin l) (Fin l) ℂ) :
    blockDft1 c = fun k ↦ ∑ n : Fin K, dftCoeff K k n • c n := by
  rfl

@[simp]
theorem blockDft1_apply {K l : ℕ} (c : Fin K → Matrix (Fin l) (Fin l) ℂ) (k : Fin K) :
    blockDft1 c k = ∑ n : Fin K, dftCoeff K k n • c n := by
  rfl

/-- For an arbitrary block array `G`, the 1-level block DFT does not commute with blockwise
Hermitian conjugation (`bare_jrnl.tex:238`). -/
theorem exists_blockDft1_conjTranspose_ne :
    ∃ (G : Fin 3 → Matrix (Fin 1) (Fin 1) ℂ) (k : Fin 3),
      blockDft1 (fun n ↦ (G n)ᴴ) k ≠ (blockDft1 G k)ᴴ := by
  let G : Fin 3 → Matrix (Fin 1) (Fin 1) ℂ := fun n ↦ if n = 1 then 1 else 0
  refine ⟨G, 1, ?_⟩
  intro hEq
  have hentry00 : dftCoeff 3 1 1 = star (dftCoeff 3 1 1) := by
    have h00 := congrFun (congrFun hEq 0) 0
    simpa [G, blockDft1_apply, Fin.sum_univ_three] using h00
  have him := congrArg Complex.im hentry00
  rw [Complex.star_def, Complex.conj_im, dftCoeff] at him
  have h1val : ((1 : Fin 3).1 : ℂ) = 1 := by simp
  have harg :
      -2 * (Real.pi : ℂ) * Complex.I * ((1 : Fin 3).1 : ℂ) * ((1 : Fin 3).1 : ℂ) /
          ((3 : ℕ) : ℂ) =
        ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    rw [h1val]
    push_cast
    ring
  rw [harg, Complex.exp_mul_I] at him
  simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero,
    zero_add] at him
  have hneg : Real.sin (-2 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
    have hrew : -2 * Real.pi / 3 = -(2 * Real.pi / 3) := by ring
    rw [hrew, Real.sin_neg]
  rw [hneg] at him
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma mlfft1_mul_blockCirculant {K l : ℕ} [NeZero K]
    (c : Fin K → Matrix (Fin l) (Fin l) ℂ) :
    mlfft1 K l * Matrix.blockCirculant c =
      (Matrix.blockDiagonal (blockDft1 c)).submatrix Prod.swap Prod.swap * mlfft1 K l := by
  ext ⟨k, p⟩ ⟨s, q⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs :
      (∑ r : Fin K × Fin l, mlfft1 K l (k, p) r * Matrix.blockCirculant c r (s, q)) =
        ∑ r : Fin K, dftCoeff K k r * c (r - s) p q := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mlfft1_apply, Matrix.blockCirculant_apply]
  have hrhs :
      (∑ r : Fin K × Fin l,
          (Matrix.blockDiagonal (blockDft1 c)).submatrix Prod.swap Prod.swap (k, p) r *
            mlfft1 K l r (s, q)) =
        (∑ n : Fin K, dftCoeff K k n * c n p q) * dftCoeff K k s := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp only [Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply,
        ↓reduceIte, mlfft1_apply]
      rw [Fintype.sum_eq_single q]
      · simp [blockDft1_apply, Matrix.sum_apply, Matrix.smul_apply]
      · intro p' hp'
        simp [hp']
    · intro k' _ hk'
      simp [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, Ne.symm hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hlhs, hrhs, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun r ↦ ?_
  have hadd : dftCoeff K k r = dftCoeff K k (r - s) * dftCoeff K k s := by
    simpa [sub_add_cancel] using dftCoeff_add k (r - s) s
  rw [Equiv.subRight_apply, hadd]
  ring

/-- General 1-level block-Fourier diagonalization of a block-circulant matrix:
$\mathcal{F}^{[1]} C(c) (\mathcal{F}^{[1]})^{-1} = \mathrm{diag}_l(\mathcal{F}^{[1]}(c))$. -/
theorem mlfft1_mul_blockCirculant1_mul_inv {K l : ℕ} [NeZero K]
    (c : Fin K → Matrix (Fin l) (Fin l) ℂ) :
    mlfft1 K l * Matrix.blockCirculant c * (mlfft1 K l)⁻¹ =
      (Matrix.blockDiagonal (blockDft1 c)).submatrix Prod.swap Prod.swap := by
  have hinv : mlfft1 K l * (mlfft1 K l)⁻¹ = 1 := by
    rw [mlfft1_inv]
    exact mlfft1_mul_invCandidate
  rw [mlfft1_mul_blockCirculant, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- First block-column $C_1(T^{[1]})$ of the $(2N-1) \times (2N-1)$ block-circulant extension of
a 1-level block-Toeplitz matrix `T`. -/
def circulantFirstCol1 {N l : ℕ} [NeZero N]
    (T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ) :
    Fin (2 * N - 1) → Matrix (Fin l) (Fin l) ℂ :=
  fun n ↦
    if h : n.1 < N then
      block1 T ⟨n.1, h⟩ 0
    else
      block1 T 0 ⟨2 * N - 1 - n.1, by
        have hN : 1 ≤ N := NeZero.pos N
        omega⟩

theorem circulantFirstCol1_def {N l : ℕ} [NeZero N]
    (T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ) (n : Fin (2 * N - 1)) :
    circulantFirstCol1 T n =
      if h : n.1 < N then
        block1 T ⟨n.1, h⟩ 0
      else
        block1 T 0 ⟨2 * N - 1 - n.1, by
          have hN : 1 ≤ N := NeZero.pos N
          omega⟩ := by
  rfl

/-- For $0 \le n < N$, the $n$-th block of $C_1(T^{[1]})$ is $t_n = T_{n, 0}$ (`eq:scalarC`). -/
theorem circulantFirstCol1_of_lt {N l : ℕ} [NeZero N]
    (T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ) {n : Fin (2 * N - 1)} (hn : n.1 < N) :
    circulantFirstCol1 T n = block1 T ⟨n.1, hn⟩ 0 := by
  simp [circulantFirstCol1, hn]

/-- When $T^{[1]}$ is complex symmetric ($T^{\mathrm{T}} = T$), the remaining blocks
$N \le n \le 2N-2$ of $C_1(T^{[1]})$ are $t_{2N-1-n}^{\mathrm{T}}$ (`eq:scalarC`). -/
theorem circulantFirstCol1_of_isSymm_ge {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm)
    {n : Fin (2 * N - 1)} (hn : N ≤ n.1) :
    circulantFirstCol1 T n =
      (block1 T ⟨2 * N - 1 - n.1, by have := NeZero.pos N; omega⟩ 0)ᵀ := by
  have hnot : ¬ n.1 < N := not_lt.mpr hn
  simp only [circulantFirstCol1, hnot, ↓reduceDIte]
  conv_lhs => rw [← hSymm.eq]
  rw [block1_transpose]

/-- Block-circulant extension $C(T^{[1]})$ of a 1-level block-Toeplitz matrix `T`. -/
def blockCirculantExt1 {N l : ℕ} [NeZero N]
    (T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ) :
    Matrix (Fin (2 * N - 1) × Fin l) (Fin (2 * N - 1) × Fin l) ℂ :=
  Matrix.blockCirculant (circulantFirstCol1 T)

theorem blockCirculantExt1_def {N l : ℕ} [NeZero N]
    (T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ) :
    blockCirculantExt1 T = Matrix.blockCirculant (circulantFirstCol1 T) := by
  rfl

scoped instance instNeZeroCirculantDim (N : ℕ) [NeZero N] : NeZero (2 * N - 1) :=
  ⟨by have := NeZero.pos N; omega⟩

lemma fin_sub_val_of_le {K : ℕ} {a b : Fin K} (h : b.1 ≤ a.1) :
    (a - b).1 = a.1 - b.1 := by
  change (K - b.1 + a.1) % K = a.1 - b.1
  have hsum : K - b.1 + a.1 = K + (a.1 - b.1) := by omega
  rw [hsum, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

lemma fin_sub_val_of_lt {K : ℕ} {a b : Fin K} (h : a.1 < b.1) :
    (a - b).1 = K - b.1 + a.1 := by
  change (K - b.1 + a.1) % K = K - b.1 + a.1
  exact Nat.mod_eq_of_lt (by omega)

/-- The top-left $N \times N$ block submatrix of $C(T^{[1]})$ recovers $T^{[1]}$ exactly. -/
theorem block1_blockCirculantExt1_castLE {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hT : Matrix.IsBlockToeplitz T)
    (i j : Fin N) :
    Matrix.of (fun p q ↦
      blockCirculantExt1 T
        (Fin.castLE (by have := NeZero.pos N; omega) i, p)
        (Fin.castLE (by have := NeZero.pos N; omega) j, q)) = block1 T i j := by
  ext p q
  simp only [blockCirculantExt1, Matrix.blockCirculant_apply, Matrix.of_apply, block1_apply]
  let i' : Fin (2 * N - 1) := Fin.castLE (by have := NeZero.pos N; omega) i
  let j' : Fin (2 * N - 1) := Fin.castLE (by have := NeZero.pos N; omega) j
  change circulantFirstCol1 T (i' - j') p q = T (i, p) (j, q)
  have hT_int := Matrix.isBlockToeplitz_iff_int_sub.mp hT
  by_cases hij : j.1 ≤ i.1
  · have hsub : (i' - j').1 = i.1 - j.1 := fin_sub_val_of_le hij
    have hlt : (i' - j').1 < N := by omega
    rw [circulantFirstCol1_of_lt T hlt, block1_apply]
    exact hT_int ⟨(i' - j').1, hlt⟩ 0 i j p q (by simp [hsub]; omega)
  · have hlt_ij : i.1 < j.1 := not_le.mp hij
    have hsub : (i' - j').1 = 2 * N - 1 - j.1 + i.1 := fin_sub_val_of_lt hlt_ij
    have hge : ¬ (i' - j').1 < N := by omega
    simp only [circulantFirstCol1, hge, ↓reduceDIte, block1_apply]
    have hidx : 2 * N - 1 - (i' - j').1 = j.1 - i.1 := by omega
    exact hT_int 0 ⟨2 * N - 1 - (i' - j').1, by omega⟩ i j p q (by simp [hidx]; omega)

private lemma circulantFirstCol1_neg_eq_transpose {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm)
    (n : Fin (2 * N - 1)) :
    circulantFirstCol1 T (-n) = (circulantFirstCol1 T n)ᵀ := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : (0 : Fin (2 * N - 1)).1 < N := NeZero.pos N
    simp only [neg_zero, circulantFirstCol1_of_lt T h0]
    have hz : (⟨(0 : Fin (2 * N - 1)).1, h0⟩ : Fin N) = 0 := by ext; rfl
    rw [hz]
    conv_rhs => rw [← block1_transpose, hSymm.eq]
  · have hpos : 0 < n.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hn0)
    have hlt_sub : 2 * N - 1 - n.1 < 2 * N - 1 := by omega
    have hneg_val : (-n).1 = 2 * N - 1 - n.1 := by
      rw [Fin.neg_def]
      exact Nat.mod_eq_of_lt hlt_sub
    by_cases hlt : n.1 < N
    · have hge : N ≤ (-n).1 := by omega
      rw [circulantFirstCol1_of_isSymm_ge hSymm hge, circulantFirstCol1_of_lt T hlt]
      congr 2
      ext
      simp only [hneg_val]
      omega
    · have hge : N ≤ n.1 := not_lt.mp hlt
      have hlt_neg : (-n).1 < N := by omega
      rw [circulantFirstCol1_of_lt T hlt_neg, circulantFirstCol1_of_isSymm_ge hSymm hge,
        Matrix.transpose_transpose]
      congr 1
      ext
      simp only [hneg_val]

/-- Symmetry of $T^{[1]}$ implies symmetry of its circulant extension $C(T^{[1]})$. -/
theorem isSymm_blockCirculantExt1 {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm) :
    (blockCirculantExt1 T).IsSymm := by
  ext ⟨r, p⟩ ⟨s, q⟩
  simp only [Matrix.transpose_apply, blockCirculantExt1, Matrix.blockCirculant_apply]
  have hneg : s - r = -(r - s) := (neg_sub r s).symm
  rw [hneg, circulantFirstCol1_neg_eq_transpose hSymm]
  rfl

/-- First block-column identity $C_1((T^{[1]})^{\mathrm{H}}) = C_1(T^{[1]})^*$ under symmetry. -/
theorem circulantFirstCol1_conjTranspose_eq_map_star {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm)
    (n : Fin (2 * N - 1)) :
    circulantFirstCol1 Tᴴ n = (circulantFirstCol1 T n).map star := by
  have hTH : Tᴴ = T.map star := by
    ext ip jq
    have h := congrFun (congrFun hSymm.eq ip) jq
    simp only [Matrix.transpose_apply] at h
    simp [Matrix.conjTranspose_apply, ← h]
  rw [hTH]
  by_cases hlt : n.1 < N <;> simp [circulantFirstCol1, hlt]

/-- Circulant conjugation identity $C((T^{[1]})^{\mathrm{H}}) = C(T^{[1]})^*$ (`eq:CHerm`). -/
theorem blockCirculantExt1_conjTranspose_eq_map_star {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm) :
    blockCirculantExt1 Tᴴ = (blockCirculantExt1 T).map star := by
  ext ⟨r, p⟩ ⟨s, q⟩
  simp [blockCirculantExt1, Matrix.blockCirculant_apply,
    circulantFirstCol1_conjTranspose_eq_map_star hSymm]

/-- Under symmetry of $T^{[1]}$, $C((T^{[1]})^{\mathrm{H}}) = C(T^{[1]})^{\mathrm{H}}$. -/
theorem blockCirculantExt1_conjTranspose_eq {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm) :
    blockCirculantExt1 Tᴴ = (blockCirculantExt1 T)ᴴ := by
  rw [blockCirculantExt1_conjTranspose_eq_map_star hSymm]
  ext ⟨r, p⟩ ⟨s, q⟩
  have h := congrFun (congrFun (isSymm_blockCirculantExt1 hSymm).eq (r, p)) (s, q)
  simp only [Matrix.transpose_apply] at h
  simp [Matrix.conjTranspose_apply, h]

/-- Transform-domain consequence $\mathcal{F}^{[1]} C((T^{[1]})^{\mathrm{H}}) =
\mathcal{F}^{[1]} C(T^{[1]})^*$ (`eq:FHerm`). -/
theorem mlfft1_mul_blockCirculantExt1_conjTranspose_eq_map_star {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm) :
    mlfft1 (2 * N - 1) l * blockCirculantExt1 Tᴴ =
      mlfft1 (2 * N - 1) l * (blockCirculantExt1 T).map star := by
  rw [blockCirculantExt1_conjTranspose_eq_map_star hSymm]

/-- One-level block-Fourier diagonalization of $C(T^{[1]})$ (Appendix A `app:herm`,
`bare_jrnl.tex:641-643`). -/
theorem mlfft1_mul_blockCirculantExt1_mul_inv {N l : ℕ} [NeZero N]
    (T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ) :
    mlfft1 (2 * N - 1) l * blockCirculantExt1 T * (mlfft1 (2 * N - 1) l)⁻¹ =
      (Matrix.blockDiagonal (blockDft1 (circulantFirstCol1 T))).submatrix Prod.swap Prod.swap :=
  mlfft1_mul_blockCirculant1_mul_inv (circulantFirstCol1 T)

/-- Split-sum expansion of $[\mathcal{F}^{[1]}(C_1((T^{[1]})^{\mathrm{H}}))]_k$ into $t_n^*$ and
$t_m^{\mathrm{H}}$ terms (`eq:FCC`, `bare_jrnl.tex:647-653`). -/
theorem blockDft1_circulantFirstCol1_conjTranspose_expand {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm)
    (k : Fin (2 * N - 1)) :
    blockDft1 (circulantFirstCol1 Tᴴ) k =
      ∑ n : Fin (2 * N - 1),
        dftCoeff (2 * N - 1) k n • (circulantFirstCol1 T n).map star := by
  simp [blockDft1_apply, circulantFirstCol1_conjTranspose_eq_map_star hSymm]

/-- Expansion of $([\mathcal{F}^{[1]}(C_1(T^{[1]}))]_k)^{\mathrm{H}}$ with conjugated Fourier
phases (`eq:FHC`, `bare_jrnl.tex:655-660`). -/
theorem conjTranspose_blockDft1_circulantFirstCol1_expand {N l : ℕ} [NeZero N]
    (T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ) (k : Fin (2 * N - 1)) :
    (blockDft1 (circulantFirstCol1 T) k)ᴴ =
      ∑ n : Fin (2 * N - 1),
        star (dftCoeff (2 * N - 1) k n) • (circulantFirstCol1 T n)ᴴ := by
  ext p q
  simp [blockDft1_apply, Matrix.sum_apply, mul_comm]

/-- **1-Level Commutative Hermitian Conjugate Property** (`eq:FHC2`, `bare_jrnl.tex:662-668`):
for every complex-symmetric 1-level block-Toeplitz matrix $T^{[1]}$, the $k$-th block of
$\mathcal{F}^{[1]}(C_1((T^{[1]})^H))$ equals the Hermitian conjugate of the $k$-th block of
$\mathcal{F}^{[1]}(C_1(T^{[1]}))$. -/
theorem blockDft1_circulantFirstCol1_conjTranspose {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm)
    (k : Fin (2 * N - 1)) :
    blockDft1 (circulantFirstCol1 Tᴴ) k = (blockDft1 (circulantFirstCol1 T) k)ᴴ := by
  rw [blockDft1_circulantFirstCol1_conjTranspose_expand hSymm,
    conjTranspose_blockDft1_circulantFirstCol1_expand]
  refine Fintype.sum_equiv (Equiv.neg (Fin (2 * N - 1))) _ _ fun n ↦ ?_
  rw [Equiv.neg_apply, dftCoeff_neg, star_star]
  refine congrArg
    (fun M : Matrix (Fin l) (Fin l) ℂ ↦ dftCoeff (2 * N - 1) k n • M) ?_
  have htr := circulantFirstCol1_neg_eq_transpose hSymm n
  ext p q
  have hqp := congrFun (congrFun htr q) p
  simp only [Matrix.transpose_apply] at hqp
  simp [Matrix.conjTranspose_apply, hqp]

/-- Operator-level 1-level Hermitian block-diagonalization (Appendix A `app:herm`,
`bare_jrnl.tex:670-672`):
$\mathcal{F}^{[1]} C(T^{[1]})^{\mathrm{H}} (\mathcal{F}^{[1]})^{-1} =
(\mathrm{diag}_l(\mathcal{F}^{[1]}(C_1(T^{[1]}))))^{\mathrm{H}}$. -/
theorem mlfft1_mul_conjTranspose_blockCirculantExt1_mul_inv {N l : ℕ} [NeZero N]
    {T : Matrix (Fin N × Fin l) (Fin N × Fin l) ℂ} (hSymm : T.IsSymm) :
    mlfft1 (2 * N - 1) l * (blockCirculantExt1 T)ᴴ * (mlfft1 (2 * N - 1) l)⁻¹ =
      ((Matrix.blockDiagonal (blockDft1 (circulantFirstCol1 T))).submatrix
        Prod.swap Prod.swap)ᴴ := by
  rw [← blockCirculantExt1_conjTranspose_eq hSymm, mlfft1_mul_blockCirculantExt1_mul_inv]
  ext ⟨k, p⟩ ⟨k', q⟩
  by_cases h : k = k'
  · subst h
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
      Matrix.blockDiagonal_apply, ↓reduceIte]
    exact congrFun (congrFun (blockDft1_circulantFirstCol1_conjTranspose hSymm k) p) q
  · have h' : k' ≠ k := Ne.symm h
    simp [Matrix.blockDiagonal_apply, h, h']

end

end Papers.arxiv_2608_17844
