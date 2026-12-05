module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengchang Chen, "A Spectral-Domain
   Pseudo-Inverse Construction Method for Unitary Diagonalizable Linear Inverse Problems",
   arXiv:2607.26951, https://arxiv.org/abs/2607.26951. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2607_26951.SpectralPseudoInverse

/-!
# Fourier Transform Specialization and Circulant Convolution Deconvolution

This module formalizes Section 5 of Shengchang Chen, *"A Spectral-Domain Pseudo-Inverse
Construction Method for Unitary Diagonalizable Linear Inverse Problems"* (`arXiv:2607.26951v1`), in
standard Lean axioms.

Specializing the unitary transform $T$ to the normalized $N \times N$ discrete Fourier transform
matrix $F = \mathrm{dftMatrix}\,N$, we establish the exact unitary diagonalization
$G = F^{\mathrm{H}} \Lambda F$ of every complex circulant convolution matrix
$G = \mathrm{circulant}(c)$ with discrete Fourier eigenvalue spectrum
$\lambda_k = \sum_{r=0}^{N-1} c_r e^{-2\pi i k r / N}$, together with the converse inverse-DFT
characterization showing that every matrix conjugated from a diagonal matrix by $F$ is circulant.
Combining this Fourier diagonalization with the general spectral theory of Sections 3 and 4 yields
the analytical singular value decomposition, spectral rank formula, exact Moore--Penrose
generalized inverse, and regularized frequency-domain deconvolution operator
$$G_\alpha^\# = F^{\mathrm{H}}
  \mathrm{diag}\!\left\{\frac{\overline{\lambda_k}}{|\lambda_k|^2 + \alpha}\right\} F$$
with its sharp $\ell^2$-stability bound $\|G_\alpha^\#\|_2 \le 1 / (2\sqrt{\alpha})$, consistency
$G_\alpha^\# \to G^+$ as $\alpha \to 0^+$, componentwise spectral division formula, and closure of
circulant matrices under both $G^+$ and $G_\alpha^\#$. Finally, we instantiate the entire framework
on the rank-deficient $3 \times 3$ first-difference circulant convolution matrix with kernel
$(1, -1, 0)$.

## Main declarations

- `Papers.arxiv_2607_26951.circulantSpectrum`,
  `Papers.arxiv_2607_26951.circulantSpectrum_eq_sqrt_mul_dftMatrix_mulVec`: discrete Fourier
  eigenvalue spectrum $\lambda_k = \sum_{r=0}^{N-1} c_r e^{-2\pi i k r / N}$ of a circulant
  convolution kernel $c : \mathrm{Fin}\,N \to \mathbb{C}$ and its rescaled DFT vector formula
  $\lambda_k = \sqrt{N} (F c)_k$.
- `Papers.arxiv_2607_26951.dftMatrix_mul_circulant`,
  `Papers.arxiv_2607_26951.circulant_eq_dftMatrix_conj`,
  `Papers.arxiv_2607_26951.isDiagByUnitary_circulant_dftMatrix`,
  `Papers.arxiv_2607_26951.isUnitarilyDiagonalizable_circulant`: unitary diagonalization
  $\mathrm{circulant}(c) = F^{\mathrm{H}} \mathrm{diag}(\lambda) F$ of any $N \times N$ complex
  circulant matrix by `Matrix.dftMatrix N`.
- `Papers.arxiv_2607_26951.dftMatrix_conj_diagonal_eq_circulant`,
  `Papers.arxiv_2607_26951.exists_circulant_of_dftMatrix_conj`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_circulant_of_dftMatrix`,
  `Papers.arxiv_2607_26951.exists_isDiagByUnitary_dftMatrix_iff_exists_circulant`: inverse-DFT
  reconstruction showing that matrices diagonalized by `Matrix.dftMatrix N` are precisely
  circulant matrices.
- `Papers.arxiv_2607_26951.circulant_eq_analyticSVD`,
  `Papers.arxiv_2607_26951.isUnorderedSVD_circulant_dftMatrix`,
  `Papers.arxiv_2607_26951.exists_perm_isSquareOrderedSVD_circulant`,
  `Papers.arxiv_2607_26951.card_circulantSpectrum_ne_zero_eq_rank`: analytical singular value
  decomposition, permutation-sorted ordered SVD, and Fourier spectral rank identity for circulant
  matrices.
- `Papers.arxiv_2607_26951.pinv_circulant`, `Papers.arxiv_2607_26951.exists_circulant_eq_pinv`:
  Fourier spectral representation and circulant closure of the Moore--Penrose generalized inverse
  $(\mathrm{circulant}(c))^+$.
- `Papers.arxiv_2607_26951.spectralPseudoInv_dftMatrix_circulantSpectrum`,
  `Papers.arxiv_2607_26951.isDiagByUnitary_spectralPseudoInv_circulantSpectrum`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_dftMatrix_circulantSpectrum_le`,
  `Papers.arxiv_2607_26951.opNorm_toEuclideanCLM_spectralPseudoInv_circulantSpectrum_le`,
  `Papers.arxiv_2607_26951.norm_toEuclideanLin_spectralPseudoInv_circulantSpectrum_le`,
  `Papers.arxiv_2607_26951.tendsto_spectralPseudoInv_dftMatrix_circulantSpectrum_pinv`,
  `Papers.arxiv_2607_26951.dftMatrix_mulVec_spectralPseudoInv_circulantSpectrum_apply`,
  `Papers.arxiv_2607_26951.dftMatrix_conjTranspose_mulVec_transform_circulantSpectrum`,
  `Papers.arxiv_2607_26951.exists_circulant_eq_spectralPseudoInv_dftMatrix_circulantSpectrum`:
  frequency-domain deconvolution pseudo-inverse $G_\alpha^\#$, bounded stability, consistency as
  $\alpha \to 0^+$, pointwise frequency-domain spectral division, and circulant closure.
- `Papers.arxiv_2607_26951.circulantDiffKernel3`, `Papers.arxiv_2607_26951.circulantDiffMatrix3`,
  `Papers.arxiv_2607_26951.isDiagByUnitary_circulantDiffMatrix3`,
  `Papers.arxiv_2607_26951.circulantSpectrum_circulantDiffKernel3_zero`,
  `Papers.arxiv_2607_26951.norm_circulantSpectrum_circulantDiffKernel3_one`,
  `Papers.arxiv_2607_26951.norm_circulantSpectrum_circulantDiffKernel3_two`,
  `Papers.arxiv_2607_26951.rank_circulantDiffMatrix3`,
  `Papers.arxiv_2607_26951.circulantDiffMatrix3_ne_zero`,
  `Papers.arxiv_2607_26951.not_isUnit_circulantDiffMatrix3`,
  `Papers.arxiv_2607_26951.circulantDiffMatrix3_ne_dftMatrix_conj_spectralModDiag`,
  `Papers.arxiv_2607_26951.not_antitone_norm_circulantSpectrum_circulantDiffKernel3`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_circulantDiffKernel3_three`,
  `Papers.arxiv_2607_26951.circulantDiffMatrix3_joint_witness`: concrete singular $3 \times 3$
  circulant difference operator demonstrating complex phase necessity, unordered DFT spectral
  moduli, sharp stability attainment, and joint satisfaction of the analytical SVD and regularized
  deconvolution theorems.

## Source correspondence

- Section 5 (`arXiv:2607.26951v1`, lines 223–234, Eq. (18) on line 230):
  `Papers.arxiv_2607_26951.circulantSpectrum`,
  `Papers.arxiv_2607_26951.circulantSpectrum_eq_sqrt_mul_dftMatrix_mulVec`,
  `Papers.arxiv_2607_26951.dftMatrix_mul_circulant`,
  `Papers.arxiv_2607_26951.circulant_eq_dftMatrix_conj`,
  `Papers.arxiv_2607_26951.isDiagByUnitary_circulant_dftMatrix`,
  `Papers.arxiv_2607_26951.isUnitarilyDiagonalizable_circulant`,
  `Papers.arxiv_2607_26951.dftMatrix_conj_diagonal_eq_circulant`,
  `Papers.arxiv_2607_26951.exists_circulant_of_dftMatrix_conj`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_circulant_of_dftMatrix`,
  `Papers.arxiv_2607_26951.exists_isDiagByUnitary_dftMatrix_iff_exists_circulant`,
  `Papers.arxiv_2607_26951.circulant_eq_analyticSVD`,
  `Papers.arxiv_2607_26951.isUnorderedSVD_circulant_dftMatrix`,
  `Papers.arxiv_2607_26951.exists_perm_isSquareOrderedSVD_circulant`,
  `Papers.arxiv_2607_26951.card_circulantSpectrum_ne_zero_eq_rank`,
  `Papers.arxiv_2607_26951.pinv_circulant`,
  `Papers.arxiv_2607_26951.exists_circulant_eq_pinv`,
  `Papers.arxiv_2607_26951.spectralPseudoInv_dftMatrix_circulantSpectrum`,
  `Papers.arxiv_2607_26951.isDiagByUnitary_spectralPseudoInv_circulantSpectrum`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_dftMatrix_circulantSpectrum_le`,
  `Papers.arxiv_2607_26951.opNorm_toEuclideanCLM_spectralPseudoInv_circulantSpectrum_le`,
  `Papers.arxiv_2607_26951.norm_toEuclideanLin_spectralPseudoInv_circulantSpectrum_le`,
  `Papers.arxiv_2607_26951.tendsto_spectralPseudoInv_dftMatrix_circulantSpectrum_pinv`,
  `Papers.arxiv_2607_26951.dftMatrix_mulVec_spectralPseudoInv_circulantSpectrum_apply`,
  `Papers.arxiv_2607_26951.dftMatrix_conjTranspose_mulVec_transform_circulantSpectrum`,
  `Papers.arxiv_2607_26951.exists_circulant_eq_spectralPseudoInv_dftMatrix_circulantSpectrum`.
- Section 3 (`arXiv:2607.26951v1`, lines 125–157) & Section 5 (`arXiv:2607.26951v1`, lines 225–233)
  intended-domain circulant witness: `Papers.arxiv_2607_26951.circulantDiffKernel3`,
  `Papers.arxiv_2607_26951.circulantDiffMatrix3`,
  `Papers.arxiv_2607_26951.circulantDiffMatrix3_ne_dftMatrix_conj_spectralModDiag`,
  `Papers.arxiv_2607_26951.not_antitone_norm_circulantSpectrum_circulantDiffKernel3`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_circulantDiffKernel3_three`,
  `Papers.arxiv_2607_26951.circulantDiffMatrix3_joint_witness`.
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2607_26951

open Matrix

/-! ### Discrete Fourier Eigenvalue Spectrum and Unitary Diagonalization of Circulant Matrices -/

section CirculantDFT

/-- The discrete Fourier eigenvalue spectrum of an $N$-periodic convolution kernel
$c : \mathrm{Fin}\,N \to \mathbb{C}$, given at wavenumber index $k \in \mathrm{Fin}\,N$ by
$\lambda_k = \sum_{r=0}^{N-1} c_r \exp(-2\pi i k r / N)$. -/
noncomputable def circulantSpectrum {N : ℕ} (c : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ r : Fin N, c r * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ))

lemma circulantSpectrum_def {N : ℕ} (c : Fin N → ℂ) (k : Fin N) :
    circulantSpectrum c k =
      ∑ r : Fin N, c r * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) := by
  rfl

@[simp, grind =]
theorem circulantSpectrum_zero {N : ℕ} : circulantSpectrum (0 : Fin N → ℂ) = 0 := by
  ext k
  simp [circulantSpectrum]

/-- At zero wavenumber $k = 0$, the circulant Fourier eigenvalue equals the sum of the kernel
entries $\sum_{r=0}^{N-1} c_r$. -/
@[grind =]
theorem circulantSpectrum_apply_zero {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    circulantSpectrum c 0 = ∑ r : Fin N, c r := by
  simp [circulantSpectrum]

/-- Linearity of `circulantSpectrum` with respect to kernel addition. -/
theorem circulantSpectrum_add {N : ℕ} (c₁ c₂ : Fin N → ℂ) :
    circulantSpectrum (c₁ + c₂) = circulantSpectrum c₁ + circulantSpectrum c₂ := by
  ext k
  simp [circulantSpectrum, add_mul, Finset.sum_add_distrib]

/-- Linearity of `circulantSpectrum` with respect to complex scalar multiplication. -/
theorem circulantSpectrum_smul {N : ℕ} (z : ℂ) (c : Fin N → ℂ) :
    circulantSpectrum (z • c) = z • circulantSpectrum c := by
  ext k
  simp [circulantSpectrum, mul_assoc, Finset.mul_sum]

/-- For $N \neq 0$, the $k$-th circulant Fourier eigenvalue equals $\sqrt{N}$ times the $k$-th
component of the normalized DFT vector `dftMatrix N *ᵥ c`. -/
theorem circulantSpectrum_eq_sqrt_mul_dftMatrix_mulVec {N : ℕ} [NeZero N] (c : Fin N → ℂ)
    (k : Fin N) :
    circulantSpectrum c k = (Real.sqrt N : ℂ) * (dftMatrix N *ᵥ c) k := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hNpos)
  rw [mulVec, dotProduct]
  have hsum :
      ∑ r : Fin N, dftMatrix N k r * c r =
        (Real.sqrt N : ℂ)⁻¹ * circulantSpectrum c k := by
    rw [circulantSpectrum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [dftMatrix_apply]
    ring
  rw [hsum, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

private lemma exp_two_pi_I_mul_add_fin {N : ℕ} [NeZero N] (ε : ℤ) (k r j : Fin N) :
    Complex.exp
        ((ε : ℂ) * (2 * Real.pi * Complex.I) * (k : ℂ) * ((r + j : Fin N) : ℂ) / (N : ℂ)) =
      Complex.exp ((ε : ℂ) * (2 * Real.pi * Complex.I) * (k : ℂ) * (r : ℂ) / (N : ℂ)) *
        Complex.exp ((ε : ℂ) * (2 * Real.pi * Complex.I) * (k : ℂ) * (j : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let q : ℕ := ((r : ℕ) + (j : ℕ)) / N
  have hmod : N * q + ((r + j : Fin N) : ℕ) = (r : ℕ) + (j : ℕ) := by
    rw [Fin.val_add]
    exact Nat.div_add_mod ((r : ℕ) + (j : ℕ)) N
  have hcast : ((r + j : Fin N) : ℂ) = (r : ℂ) + (j : ℂ) - (N : ℂ) * (q : ℂ) := by
    have hmodC : (N : ℂ) * (q : ℂ) + ((r + j : Fin N) : ℂ) = (r : ℂ) + (j : ℂ) := by
      exact_mod_cast hmod
    linear_combination hmodC
  have hexp_split :
      (ε : ℂ) * (2 * Real.pi * Complex.I) * (k : ℂ) * ((r + j : Fin N) : ℂ) / (N : ℂ) =
        ((ε : ℂ) * (2 * Real.pi * Complex.I) * (k : ℂ) * (r : ℂ) / (N : ℂ) +
          (ε : ℂ) * (2 * Real.pi * Complex.I) * (k : ℂ) * (j : ℂ) / (N : ℂ)) +
        ((-ε * (k : ℤ) * (q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    push_cast
    field_simp [hN]
    ring
  rw [hexp_split, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Intertwining identity between the normalized DFT matrix and any circulant matrix:
`dftMatrix N * Matrix.circulant c = diagonal (circulantSpectrum c) * dftMatrix N`. -/
theorem dftMatrix_mul_circulant {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    dftMatrix N * Matrix.circulant c = diagonal (circulantSpectrum c) * dftMatrix N := by
  ext k j
  rw [Matrix.mul_apply, diagonal_mul, circulantSpectrum_def, Finset.sum_mul]
  refine (Fintype.sum_equiv (Equiv.addRight j) _ _ fun r ↦ ?_).symm
  simp only [Equiv.coe_addRight, circulant_apply, add_sub_cancel_right, dftMatrix_apply]
  have hexp := exp_two_pi_I_mul_add_fin (-1) k r j
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hexp
  have hneg : ∀ x : Fin N,
      -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) / (N : ℂ) =
        -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (N : ℂ) := fun _ ↦ by ring
  rw [hneg, hneg, hneg] at hexp
  rw [hexp]
  ring

/-- Every $N \times N$ complex circulant convolution matrix ($N \neq 0$) admits the Fourier spectral
factorization `Matrix.circulant c = (dftMatrix N)ᴴ * diagonal (circulantSpectrum c) * dftMatrix N`.
-/
theorem circulant_eq_dftMatrix_conj {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    Matrix.circulant c = (dftMatrix N)ᴴ * diagonal (circulantSpectrum c) * dftMatrix N := by
  calc Matrix.circulant c
      = 1 * Matrix.circulant c := (Matrix.one_mul _).symm
    _ = ((dftMatrix N)ᴴ * dftMatrix N) * Matrix.circulant c := by
          rw [dftMatrix_conjTranspose_mul_self]
    _ = (dftMatrix N)ᴴ * (dftMatrix N * Matrix.circulant c) := Matrix.mul_assoc _ _ _
    _ = (dftMatrix N)ᴴ * (diagonal (circulantSpectrum c) * dftMatrix N) := by
          rw [dftMatrix_mul_circulant]
    _ = (dftMatrix N)ᴴ * diagonal (circulantSpectrum c) * dftMatrix N :=
          (Matrix.mul_assoc _ _ _).symm

/-- Every $N \times N$ complex circulant matrix ($N \neq 0$) is unitarily diagonalized by
`dftMatrix N` with eigenvalue vector `circulantSpectrum c`. -/
theorem isDiagByUnitary_circulant_dftMatrix {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    IsDiagByUnitary (Matrix.circulant c) (dftMatrix N) (circulantSpectrum c) :=
  (isDiagByUnitary_iff _ _ _).mpr ⟨dftMatrix_mem_unitaryGroup N, circulant_eq_dftMatrix_conj c⟩

/-- Every $N \times N$ complex circulant matrix ($N \neq 0$) is unitarily diagonalizable. -/
theorem isUnitarilyDiagonalizable_circulant {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    IsUnitarilyDiagonalizable (Matrix.circulant c) :=
  (isUnitarilyDiagonalizable_iff _).mpr
    ⟨dftMatrix N, circulantSpectrum c, isDiagByUnitary_circulant_dftMatrix c⟩

/-- Explicit inverse-DFT representation: for $N \neq 0$ and any spectral vector
$d : \mathrm{Fin}\,N \to \mathbb{C}$, conjugating `diagonal d` by `dftMatrix N` produces the
circulant matrix whose kernel is the inverse discrete Fourier transform of $d$. -/
theorem dftMatrix_conj_diagonal_eq_circulant {N : ℕ} [NeZero N] (d : Fin N → ℂ) :
    (dftMatrix N)ᴴ * diagonal d * dftMatrix N =
      Matrix.circulant (fun i : Fin N ↦
        ((N : ℂ)⁻¹) * ∑ k : Fin N,
          d k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ))) := by
  have hsqrt_sq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  ext i j
  rw [Matrix.mul_apply, circulant_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, RCLike.star_def,
    map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ (-2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ) := by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hconj]
  have hadd := exp_two_pi_I_mul_add_fin 1 k (i - j) j
  simp only [Int.cast_one, one_mul, sub_add_cancel] at hadd
  have hexp_sub :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((i - j : Fin N) : ℂ) / (N : ℂ)) := by
    rw [hadd, mul_assoc, ← Complex.exp_add]
    have hcancel :
        2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) +
          -2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) = 0 := by ring
    rw [hcancel, Complex.exp_zero, mul_one]
  calc (((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ))) * d k) *
        ((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)))
      = (((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * d k) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))) := by ring
    _ = (N : ℂ)⁻¹ * (d k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((i - j : Fin N) : ℂ) / (N : ℂ))) := by
          rw [hsqrt_sq, hexp_sub, mul_assoc]

/-- Every matrix of the form `(dftMatrix N)ᴴ * diagonal d * dftMatrix N` ($N \neq 0$) is a
circulant matrix. -/
theorem exists_circulant_of_dftMatrix_conj {N : ℕ} [NeZero N] (d : Fin N → ℂ) :
    ∃ c : Fin N → ℂ, (dftMatrix N)ᴴ * diagonal d * dftMatrix N = Matrix.circulant c :=
  ⟨_, dftMatrix_conj_diagonal_eq_circulant d⟩

/-- Any $N \times N$ matrix ($N \neq 0$) unitarily diagonalized by `dftMatrix N` is a circulant
matrix. -/
theorem IsDiagByUnitary.exists_circulant_of_dftMatrix {N : ℕ} [NeZero N]
    {G : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℂ}
    (hG : IsDiagByUnitary G (dftMatrix N) d) :
    ∃ c : Fin N → ℂ, G = Matrix.circulant c := by
  rw [hG.eq]
  exact exists_circulant_of_dftMatrix_conj d

/-- An $N \times N$ complex matrix ($N \neq 0$) is unitarily diagonalized by `dftMatrix N` for some
spectral vector $d$ if and only if it is a circulant matrix. -/
theorem exists_isDiagByUnitary_dftMatrix_iff_exists_circulant {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℂ) :
    (∃ d : Fin N → ℂ, IsDiagByUnitary G (dftMatrix N) d) ↔
      ∃ c : Fin N → ℂ, G = Matrix.circulant c := by
  refine ⟨fun ⟨d, hG⟩ ↦ hG.exists_circulant_of_dftMatrix, ?_⟩
  rintro ⟨c, rfl⟩
  exact ⟨circulantSpectrum c, isDiagByUnitary_circulant_dftMatrix c⟩

end CirculantDFT

/-! ### Analytical SVD, Exact Generalized Inverse, and Frequency-Domain Deconvolution -/

section CirculantSpectralDeconvolution

/-- Explicit analytical singular value factorization $G = U \Sigma V^{\mathrm{H}}$ of a circulant
matrix $G = \mathrm{circulant}(c)$ ($N \neq 0$) with $U = F^{\mathrm{H}} P$,
$\Sigma = \mathrm{diag}(|\lambda_k|)$, and $V = F^{\mathrm{H}}$ for $F = \mathrm{dftMatrix}\,N$. -/
theorem circulant_eq_analyticSVD {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    Matrix.circulant c =
      analyticLeftUnitary (dftMatrix N) (circulantSpectrum c) *
        (spectralModDiag (circulantSpectrum c)).map Complex.ofReal *
        (analyticRightUnitary (dftMatrix N))ᴴ :=
  (isDiagByUnitary_circulant_dftMatrix c).analytic_svd_eq

/-- Analytical unordered singular value decomposition of a circulant convolution matrix
`Matrix.circulant c` ($N \neq 0$) constructed directly from `dftMatrix N` and
`circulantSpectrum c`. -/
theorem isUnorderedSVD_circulant_dftMatrix {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    IsUnorderedSVD (Matrix.circulant c)
      (analyticLeftUnitary (dftMatrix N) (circulantSpectrum c))
      (fun k ↦ ‖circulantSpectrum c k‖)
      (analyticRightUnitary (dftMatrix N)) :=
  (isDiagByUnitary_circulant_dftMatrix c).isUnorderedSVD_analytic

/-- Every $N \times N$ complex circulant matrix ($N \neq 0$) admits a unitary permutation matrix
$P_\pi$ sorting its Fourier spectral moduli $|\lambda_{\pi(k)}|$ into a square ordered SVD and
identifying all operator singular values of `Matrix.circulant c`. -/
theorem exists_perm_isSquareOrderedSVD_circulant {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    ∃ π : Equiv.Perm (Fin N),
      let P_π : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if π j = i then 1 else 0
      P_π ∈ unitaryGroup (Fin N) ℂ ∧
        IsSquareOrderedSVD (Matrix.circulant c)
          (analyticLeftUnitary (dftMatrix N) (circulantSpectrum c) * P_π)
          (fun k ↦ ‖circulantSpectrum c (π k)‖)
          (analyticRightUnitary (dftMatrix N) * P_π) ∧
        ∀ k : Fin N,
          (toEuclideanLin (Matrix.circulant c)).singularValues k =
            ‖circulantSpectrum c (π k)‖ :=
  (isDiagByUnitary_circulant_dftMatrix c).exists_perm_isSquareOrderedSVD

/-- The matrix rank of an $N \times N$ complex circulant matrix ($N \neq 0$) equals the number of
nonzero entries in its discrete Fourier spectrum `circulantSpectrum c`. -/
theorem card_circulantSpectrum_ne_zero_eq_rank {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    (Finset.univ.filter fun k : Fin N ↦ circulantSpectrum c k ≠ 0).card =
      (Matrix.circulant c).rank := by
  rw [← (isDiagByUnitary_circulant_dftMatrix c).card_norm_ne_zero_eq_rank]
  congr 1
  ext k
  simp

/-- Exact Fourier spectral representation of the Moore--Penrose generalized inverse of a circulant
matrix ($N \neq 0$):
`(Matrix.circulant c).pinv = (dftMatrix N)ᴴ * spectralDiagPinv (circulantSpectrum c) * dftMatrix N`.
-/
theorem pinv_circulant {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    (Matrix.circulant c).pinv =
      (dftMatrix N)ᴴ * spectralDiagPinv (circulantSpectrum c) * dftMatrix N :=
  (isDiagByUnitary_circulant_dftMatrix c).pinv_eq

/-- The Moore--Penrose generalized inverse of any $N \times N$ complex circulant matrix ($N \neq 0$)
is itself a circulant matrix. -/
theorem exists_circulant_eq_pinv {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    ∃ c' : Fin N → ℂ, (Matrix.circulant c).pinv = Matrix.circulant c' := by
  rw [pinv_circulant, spectralDiagPinv_def]
  exact exists_circulant_of_dftMatrix_conj _

/-- Explicit frequency-domain deconvolution formula for the spectral-domain pseudo-inverse of a
circulant convolution matrix for $\alpha > 0$:
$$G_\alpha^\# = F^{\mathrm{H}}
  \mathrm{diag}\!\left\{\frac{\overline{\lambda_k}}{|\lambda_k|^2 + \alpha}\right\} F.$$ -/
theorem spectralPseudoInv_dftMatrix_circulantSpectrum {N : ℕ} (c : Fin N → ℂ) {α : ℝ}
    (hα : 0 < α) :
    spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α =
      (dftMatrix N)ᴴ *
        diagonal (fun k ↦
          star (circulantSpectrum c k) / ((‖circulantSpectrum c k‖ ^ 2 + α : ℝ) : ℂ)) *
        dftMatrix N := by
  rw [spectralPseudoInv_def, spectralFilterDiag_def]
  simp only [spectralFilter_of_pos hα]

/-- For $N \neq 0$, the frequency-domain pseudo-inverse operator
`spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α` is unitarily diagonalized by
`dftMatrix N` with filtered eigenvalues `spectralFilter α (circulantSpectrum c k)`. -/
theorem isDiagByUnitary_spectralPseudoInv_circulantSpectrum {N : ℕ} [NeZero N] (c : Fin N → ℂ)
    (α : ℝ) :
    IsDiagByUnitary (spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α) (dftMatrix N)
      (fun k ↦ spectralFilter α (circulantSpectrum c k)) :=
  isDiagByUnitary_spectralPseudoInv (dftMatrix_mem_unitaryGroup N) (circulantSpectrum c) α

open scoped Matrix.Norms.L2Operator in
/-- Bounded stability of frequency-domain deconvolution: for $N \neq 0$ and $\alpha > 0$, the
$\ell^2$-operator norm of `spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α` is at most
$1 / (2\sqrt{\alpha})$. -/
theorem l2_opNorm_spectralPseudoInv_dftMatrix_circulantSpectrum_le {N : ℕ} [NeZero N]
    (c : Fin N → ℂ) {α : ℝ} (hα : 0 < α) :
    ‖spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α‖ ≤ 1 / (2 * Real.sqrt α) :=
  l2_opNorm_spectralPseudoInv_le (dftMatrix_mem_unitaryGroup N) (circulantSpectrum c) hα

/-- Bounded stability of the continuous linear operator on `EuclideanSpace ℂ (Fin N)` induced by
the frequency-domain pseudo-inverse for $N \neq 0$ and $\alpha > 0$. -/
theorem opNorm_toEuclideanCLM_spectralPseudoInv_circulantSpectrum_le {N : ℕ} [NeZero N]
    (c : Fin N → ℂ) {α : ℝ} (hα : 0 < α) :
    ‖toEuclideanCLM (𝕜 := ℂ) (spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α)‖ ≤
      1 / (2 * Real.sqrt α) :=
  opNorm_toEuclideanCLM_spectralPseudoInv_le (dftMatrix_mem_unitaryGroup N)
    (circulantSpectrum c) hα

/-- Euclidean vector stability of frequency-domain deconvolution: for $N \neq 0$, $\alpha > 0$, and
any observed data vector $d \in \mathbb{C}^N$,
$\|G_\alpha^\# d\|_2 \le (1 / (2\sqrt{\alpha})) \|d\|_2$. -/
theorem norm_toEuclideanLin_spectralPseudoInv_circulantSpectrum_le {N : ℕ} [NeZero N]
    (c : Fin N → ℂ) {α : ℝ} (hα : 0 < α) (d : EuclideanSpace ℂ (Fin N)) :
    ‖(spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α).toEuclideanLin d‖ ≤
      (1 / (2 * Real.sqrt α)) * ‖d‖ :=
  norm_toEuclideanLin_spectralPseudoInv_le (dftMatrix_mem_unitaryGroup N)
    (circulantSpectrum c) hα d

/-- Consistency of frequency-domain deconvolution: for $N \neq 0$, as $\alpha \to 0^+$,
`spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α` converges to the Moore--Penrose
generalized inverse `(Matrix.circulant c).pinv`. -/
theorem tendsto_spectralPseudoInv_dftMatrix_circulantSpectrum_pinv {N : ℕ} [NeZero N]
    (c : Fin N → ℂ) :
    Filter.Tendsto
      (fun α : ℝ ↦ spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Matrix.circulant c).pinv) :=
  (isDiagByUnitary_circulant_dftMatrix c).tendsto_spectralPseudoInv_pinv

/-- Componentwise frequency-domain spectral division formula: for $N \neq 0$, $\alpha > 0$, and data
vector $d : \mathrm{Fin}\,N \to \mathbb{C}$, the $k$-th DFT coefficient of the deconvolved solution
$m_\alpha = G_\alpha^\# d$ equals $(\overline{\lambda_k} / (|\lambda_k|^2 + \alpha)) (F d)_k$. -/
theorem dftMatrix_mulVec_spectralPseudoInv_circulantSpectrum_apply {N : ℕ} [NeZero N]
    (c : Fin N → ℂ) {α : ℝ} (hα : 0 < α) (d : Fin N → ℂ) (k : Fin N) :
    (dftMatrix N *ᵥ (spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α *ᵥ d)) k =
      (star (circulantSpectrum c k) / ((‖circulantSpectrum c k‖ ^ 2 + α : ℝ) : ℂ)) *
        (dftMatrix N *ᵥ d) k :=
  mulVec_spectralPseudoInv_transform_apply (dftMatrix_mem_unitaryGroup N)
    (circulantSpectrum c) hα d k

/-- Inverse-DFT reconstruction of the regularized deconvolved solution $m_\alpha = G_\alpha^\# d$
from its DFT spectrum $F m_\alpha$: $F^{\mathrm{H}} (F m_\alpha) = m_\alpha$. -/
theorem dftMatrix_conjTranspose_mulVec_transform_circulantSpectrum {N : ℕ} [NeZero N]
    (c : Fin N → ℂ) (α : ℝ) (d : Fin N → ℂ) :
    (dftMatrix N)ᴴ *ᵥ
        (dftMatrix N *ᵥ (spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α *ᵥ d)) =
      spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α *ᵥ d :=
  conjTranspose_mulVec_transform_spectralPseudoInv (dftMatrix_mem_unitaryGroup N)
    (circulantSpectrum c) α d

/-- Circulant closure of frequency-domain deconvolution: for $N \neq 0$ and any
$\alpha \in \mathbb{R}$, the regularized operator
`spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α` is itself a circulant matrix. -/
theorem exists_circulant_eq_spectralPseudoInv_dftMatrix_circulantSpectrum {N : ℕ} [NeZero N]
    (c : Fin N → ℂ) (α : ℝ) :
    ∃ c' : Fin N → ℂ,
      spectralPseudoInv (dftMatrix N) (circulantSpectrum c) α = Matrix.circulant c' := by
  rw [spectralPseudoInv_def, spectralFilterDiag_def]
  exact exists_circulant_of_dftMatrix_conj _

end CirculantSpectralDeconvolution

/-! ### Non-Degenerate $3 \times 3$ Circulant Difference Witness and Ordering Counterexample -/

section CirculantDiffWitness3

/-- Discrete first-difference convolution kernel $(1, -1, 0)$ of length $N = 3$ over
$\mathbb{C}$. -/
def circulantDiffKernel3 : Fin 3 → ℂ := ![1, -1, 0]

lemma circulantDiffKernel3_def : circulantDiffKernel3 = ![1, -1, 0] := by rfl

@[simp, grind =]
theorem circulantDiffKernel3_zero : circulantDiffKernel3 0 = 1 := by rfl

@[simp, grind =]
theorem circulantDiffKernel3_one : circulantDiffKernel3 1 = -1 := by rfl

@[simp, grind =]
theorem circulantDiffKernel3_two : circulantDiffKernel3 2 = 0 := by rfl

/-- The $3 \times 3$ periodic first-difference circulant convolution matrix generated by
`circulantDiffKernel3`. -/
def circulantDiffMatrix3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.circulant circulantDiffKernel3

lemma circulantDiffMatrix3_def :
    circulantDiffMatrix3 = Matrix.circulant circulantDiffKernel3 := by rfl

/-- The $3 \times 3$ circulant difference matrix is unitarily diagonalized by `dftMatrix 3` with
eigenvalues `circulantSpectrum circulantDiffKernel3`. -/
theorem isDiagByUnitary_circulantDiffMatrix3 :
    IsDiagByUnitary circulantDiffMatrix3 (dftMatrix 3)
      (circulantSpectrum circulantDiffKernel3) :=
  isDiagByUnitary_circulant_dftMatrix circulantDiffKernel3

/-- Closed-form expression $1 - \exp(-2\pi i k / 3)$ for the $k$-th DFT eigenvalue of
`circulantDiffKernel3`. -/
theorem circulantSpectrum_circulantDiffKernel3_eq (k : Fin 3) :
    circulantSpectrum circulantDiffKernel3 k =
      1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 3) := by
  rw [circulantSpectrum_def, Fin.sum_univ_three]
  simp only [Fin.isValue, circulantDiffKernel3_zero, circulantDiffKernel3_one,
    circulantDiffKernel3_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero, mul_one, zero_mul, add_zero]
  ring

/-- The DC ($k = 0$) Fourier eigenvalue of `circulantDiffKernel3` vanishes. -/
@[simp, grind =]
theorem circulantSpectrum_circulantDiffKernel3_zero :
    circulantSpectrum circulantDiffKernel3 0 = 0 := by
  rw [circulantSpectrum_circulantDiffKernel3_eq]
  simp

private lemma norm_sq_one_sub_exp_mul_I (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (1 - Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - Real.cos θ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (1 - Complex.exp ((θ : ℂ) * Complex.I)).im = -Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  linear_combination Real.cos_sq_add_sin_sq θ

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have hsub : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The imaginary part of the $k = 1$ DFT eigenvalue of `circulantDiffKernel3` equals
$\sqrt{3} / 2$. -/
theorem im_circulantSpectrum_circulantDiffKernel3_one :
    (circulantSpectrum circulantDiffKernel3 1).im = Real.sqrt 3 / 2 := by
  rw [circulantSpectrum_circulantDiffKernel3_eq]
  have hexp :
      -2 * Real.pi * Complex.I * ((1 : Fin 3) : ℂ) / 3 =
        ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.isValue, Fin.val_one, Nat.cast_one]
    push_cast
    ring
  rw [hexp, Complex.sub_im, Complex.one_im, zero_sub, Complex.exp_ofReal_mul_I_im]
  have hneg : (-2 * Real.pi / 3 : ℝ) = -(Real.pi - Real.pi / 3) := by ring
  rw [hneg, Real.sin_neg, neg_neg, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The squared modulus of the $k = 1$ DFT eigenvalue of `circulantDiffKernel3` equals $3$.
-/
theorem norm_sq_circulantSpectrum_circulantDiffKernel3_one :
    ‖circulantSpectrum circulantDiffKernel3 1‖ ^ 2 = 3 := by
  rw [circulantSpectrum_circulantDiffKernel3_eq]
  have hexp :
      -2 * Real.pi * Complex.I * ((1 : Fin 3) : ℂ) / 3 =
        ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    simp only [Fin.isValue, Fin.val_one, Nat.cast_one]
    push_cast
    ring
  rw [hexp, norm_sq_one_sub_exp_mul_I, Real.cos_neg, cos_two_pi_div_three]
  norm_num

/-- The modulus of the $k = 1$ DFT eigenvalue of `circulantDiffKernel3` equals $\sqrt{3}$. -/
@[simp, grind =]
theorem norm_circulantSpectrum_circulantDiffKernel3_one :
    ‖circulantSpectrum circulantDiffKernel3 1‖ = Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_circulantSpectrum_circulantDiffKernel3_one]

/-- The modulus of the $k = 2$ DFT eigenvalue of `circulantDiffKernel3` equals $\sqrt{3}$. -/
@[simp, grind =]
theorem norm_circulantSpectrum_circulantDiffKernel3_two :
    ‖circulantSpectrum circulantDiffKernel3 2‖ = Real.sqrt 3 := by
  have hsq : ‖circulantSpectrum circulantDiffKernel3 2‖ ^ 2 = 3 := by
    rw [circulantSpectrum_circulantDiffKernel3_eq]
    have hexp :
        -2 * Real.pi * Complex.I * ((2 : Fin 3) : ℂ) / 3 =
          ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I +
            ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Fin.isValue, Fin.val_two, Nat.cast_ofNat]
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      norm_sq_one_sub_exp_mul_I, cos_two_pi_div_three]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- The $3 \times 3$ circulant difference matrix has matrix rank $2$. -/
@[simp, grind =]
theorem rank_circulantDiffMatrix3 : circulantDiffMatrix3.rank = 2 := by
  rw [circulantDiffMatrix3_def, ← card_circulantSpectrum_ne_zero_eq_rank]
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 : circulantSpectrum circulantDiffKernel3 1 ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_circulantSpectrum_circulantDiffKernel3_one]
    exact hsqrt
  have h2 : circulantSpectrum circulantDiffKernel3 2 ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_circulantSpectrum_circulantDiffKernel3_two]
    exact hsqrt
  have hfilt :
      (Finset.univ.filter fun k : Fin 3 ↦ circulantSpectrum circulantDiffKernel3 k ≠ 0) =
        ({1, 2} : Finset (Fin 3)) := by
    ext k
    fin_cases k <;> simp [h1, h2]
  rw [hfilt]
  decide

/-- The $3 \times 3$ circulant difference matrix is nonzero. -/
theorem circulantDiffMatrix3_ne_zero : circulantDiffMatrix3 ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp [circulantDiffMatrix3_def] at h00

/-- The $3 \times 3$ circulant difference matrix is singular (`¬ IsUnit circulantDiffMatrix3`). -/
theorem not_isUnit_circulantDiffMatrix3 : ¬ IsUnit circulantDiffMatrix3 := by
  intro hu
  have hF : IsUnit (dftMatrix 3) :=
    (isUnit_and_inv_eq_conjTranspose_of_mem_unitaryGroup (dftMatrix_mem_unitaryGroup 3)).1
  have hFh : IsUnit (dftMatrix 3)ᴴ :=
    (isUnit_and_inv_eq_conjTranspose_of_mem_unitaryGroup
      (Unitary.star_mem (dftMatrix_mem_unitaryGroup 3))).1
  have hdiag_unit : IsUnit (diagonal (circulantSpectrum circulantDiffKernel3)) := by
    rw [← isDiagByUnitary_circulantDiffMatrix3.mul_conjTranspose_eq_diagonal]
    exact (hF.mul hu).mul hFh
  have hdet : IsUnit (diagonal (circulantSpectrum circulantDiffKernel3)).det :=
    (isUnit_iff_isUnit_det _).mp hdiag_unit
  rw [det_diagonal, Fin.prod_univ_three, circulantSpectrum_circulantDiffKernel3_zero, zero_mul,
    zero_mul] at hdet
  exact not_isUnit_zero hdet

/-- On `circulantDiffMatrix3`, omitting the complex phase diagonal matrix $P$ fails:
`circulantDiffMatrix3` is not equal to $F^{\mathrm{H}} |\Lambda| F$. -/
theorem circulantDiffMatrix3_ne_dftMatrix_conj_spectralModDiag :
    circulantDiffMatrix3 ≠
      (dftMatrix 3)ᴴ *
        (spectralModDiag (circulantSpectrum circulantDiffKernel3)).map Complex.ofReal *
        dftMatrix 3 := by
  intro hEq
  have h1 :=
    (isDiagByUnitary_circulantDiffMatrix3.eq_conjTranspose_mul_spectralModDiag_iff.mp hEq) 1
  have him := congrArg Complex.im h1
  rw [im_circulantSpectrum_circulantDiffKernel3_one, Complex.ofReal_im] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos
  linarith

/-- The DFT spectral moduli $(0, \sqrt{3}, \sqrt{3})$ of `circulantDiffKernel3` are not
arranged in nonincreasing order on `Fin 3`, demonstrating that permutation sorting is needed to
obtain an ordered SVD of circulant convolution matrices. -/
theorem not_antitone_norm_circulantSpectrum_circulantDiffKernel3 :
    ¬ Antitone (fun k : Fin 3 ↦ ‖circulantSpectrum circulantDiffKernel3 k‖) := by
  intro hanti
  have hle :
      ‖circulantSpectrum circulantDiffKernel3 1‖ ≤
        ‖circulantSpectrum circulantDiffKernel3 0‖ :=
    hanti (show (0 : Fin 3) ≤ 1 by decide)
  rw [norm_circulantSpectrum_circulantDiffKernel3_one,
    circulantSpectrum_circulantDiffKernel3_zero, norm_zero] at hle
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

open scoped Matrix.Norms.L2Operator in
/-- At regularization parameter $\alpha = 3$, the frequency-domain pseudo-inverse of
`circulantDiffMatrix3` attains the sharp bounded-stability upper bound $1 / (2\sqrt{3})$. -/
theorem l2_opNorm_spectralPseudoInv_circulantDiffKernel3_three :
    ‖spectralPseudoInv (dftMatrix 3) (circulantSpectrum circulantDiffKernel3) 3‖ =
      1 / (2 * Real.sqrt 3) := by
  rw [l2_opNorm_spectralPseudoInv_eq_iff (dftMatrix_mem_unitaryGroup 3)
    (circulantSpectrum circulantDiffKernel3) (by norm_num : (0 : ℝ) < 3)]
  exact ⟨1, norm_circulantSpectrum_circulantDiffKernel3_one⟩

open scoped Matrix.Norms.L2Operator in
/-- Joint intended-domain witness for the singular $3 \times 3$ circulant convolution operator
`circulantDiffMatrix3`, bundling its DFT unitary diagonalization, rank deficiency (`rank = 2`),
permutation-sorted square ordered SVD, bounded $\ell^2$-stability across all $\alpha > 0$, and
convergence of the frequency-domain pseudo-inverse to `circulantDiffMatrix3.pinv` as
$\alpha \to 0^+$. -/
theorem circulantDiffMatrix3_joint_witness :
    IsDiagByUnitary circulantDiffMatrix3 (dftMatrix 3)
      (circulantSpectrum circulantDiffKernel3) ∧
    circulantDiffMatrix3.rank = 2 ∧
    (∃ π : Equiv.Perm (Fin 3),
      let P_π : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if π j = i then 1 else 0
      P_π ∈ unitaryGroup (Fin 3) ℂ ∧
        IsSquareOrderedSVD circulantDiffMatrix3
          (analyticLeftUnitary (dftMatrix 3) (circulantSpectrum circulantDiffKernel3) * P_π)
          (fun k ↦ ‖circulantSpectrum circulantDiffKernel3 (π k)‖)
          (analyticRightUnitary (dftMatrix 3) * P_π)) ∧
    (∀ α : ℝ, 0 < α →
      ‖spectralPseudoInv (dftMatrix 3) (circulantSpectrum circulantDiffKernel3) α‖ ≤
        1 / (2 * Real.sqrt α)) ∧
    Filter.Tendsto
      (fun α : ℝ ↦
        spectralPseudoInv (dftMatrix 3) (circulantSpectrum circulantDiffKernel3) α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds circulantDiffMatrix3.pinv) := by
  obtain ⟨π, hP, hSVD, -⟩ := exists_perm_isSquareOrderedSVD_circulant circulantDiffKernel3
  exact ⟨isDiagByUnitary_circulantDiffMatrix3, rank_circulantDiffMatrix3, ⟨π, hP, hSVD⟩,
    fun α hα ↦ l2_opNorm_spectralPseudoInv_dftMatrix_circulantSpectrum_le
      circulantDiffKernel3 hα,
    tendsto_spectralPseudoInv_dftMatrix_circulantSpectrum_pinv circulantDiffKernel3⟩

end CirculantDiffWitness3

end Papers.arxiv_2607_26951
