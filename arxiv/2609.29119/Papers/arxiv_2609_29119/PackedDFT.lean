module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Unnormalised DFT, Real-to-Complex Packing, Spectral Untangling/Retangling, and CQT Filterbanks

This module formalizes the foundational Discrete Fourier Transform (DFT) matrices, conjugate
symmetry of real-input spectra, real-to-complex sample packing, spectral untangling and retangling
identities, and the multi-band constant-Q transform (CQT) filterbank operators from Sections 2 and 3
of Franchino, Moliner, and Välimäki (arXiv:2609.29119v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29119.dftMatrix`, `Papers.arxiv_2609_29119.invDftMatrix`: the unnormalised
  length-`n` DFT matrix `F_n` with entries `[F_n]_{kj} = exp(-2πi k j / n)` and its inverse
  `F_n⁻¹ = n⁻¹ F_nᴴ`.
* `Papers.arxiv_2609_29119.dftMatrix_mul_invDftMatrix`,
  `Papers.arxiv_2609_29119.invDftMatrix_mul_dftMatrix`,
  `Papers.arxiv_2609_29119.dftMatrix_inv`: exact orthogonality and matrix inversion
  `F_n F_n⁻¹ = I` and `F_n⁻¹ = n⁻¹ F_nᴴ`.
* `Papers.arxiv_2609_29119.fullSpectrum`, `Papers.arxiv_2609_29119.fullSpectrum_sub_eq_conj`:
  the length-`n` DFT spectrum `X = F_n x` of a real signal `x` and its Hermitian symmetry
  `X_{n - k} = conj(X_k)`.
* `Papers.arxiv_2609_29119.packSignal`, `Papers.arxiv_2609_29119.unpackSignal`,
  `Papers.arxiv_2609_29119.packLinearEquiv`: the real-linear packing equivalence
  `P : ℝ^{2L} ≃ₗ[ℝ] ℂ^L` defined by `z_j = x_{2j} + i x_{2j+1}` and its inverse `P⁻¹`.
* `Papers.arxiv_2609_29119.packedSpectrum`, `Papers.arxiv_2609_29119.untangleBin`,
  `Papers.arxiv_2609_29119.retangleBin`: the half-length packed spectrum `Z = F_L P x`, spectral
  untangling from `Z` to `X`, and spectral retangling from `X` back to `Z`.
* `Papers.arxiv_2609_29119.fullSpectrum_eq_untangleBin`,
  `Papers.arxiv_2609_29119.packedSpectrum_eq_retangleBin`,
  `Papers.arxiv_2609_29119.retangleBin_untangleBin`: exact proofs of the untangling identity,
  the retangling identity, and their direct algebraic inversion.
* `Papers.arxiv_2609_29119.CQTFilterbank`, `Papers.arxiv_2609_29119.bandSpectrum`,
  `Papers.arxiv_2609_29119.bandAnalysis`, `Papers.arxiv_2609_29119.cqtAnalysis`,
  `Papers.arxiv_2609_29119.fullSpectrumSynthesis`, `Papers.arxiv_2609_29119.bandRouter`,
  `Papers.arxiv_2609_29119.dualRouter`, `Papers.arxiv_2609_29119.packedSynthesis`: multi-band
  CQT filterbank structures, full-spectrum analysis/synthesis operators, and packed routers.

## Source correspondence

* `\label{sec:transform}`, `\label{eq:dft}` (Section 2, Equation 1, lines 179–190) ↔
  `dftMatrix`, `invDftMatrix`, `dftMatrix_mul_conjTranspose`, `dftMatrix_mul_invDftMatrix`,
  `invDftMatrix_mul_dftMatrix`, `dftMatrix_inv`.
* `\label{eq:analysis}`, `\label{eq:synthesis}` (Section 2, Equations
  2–4, lines 196–278) ↔ `CQTFilterbank`, `selectionMatrix`, `bandSpectrum`, `bandAnalysis`,
  `cqtAnalysis`, `aggregateWeight`, `dualWindow`, `fullSpectrumSynthesisComplex`,
  `fullSpectrumSynthesis`.
* `\label{sec:structure}` (Section 3, line 284) ↔ `fullSpectrum`, `fullSpectrum_zero_im`,
  `fullSpectrum_nyquist_im`, `fullSpectrum_sub_eq_conj`.
* `\label{eq:pack}` (Section 3, Equation 5, lines 288–293) ↔ `packSignal`, `unpackSignal`,
  `unpackSignal_packSignal`, `packSignal_unpackSignal`, `packLinearEquiv`.
* `\label{eq:untangle}` (Section 3, Equation 6, lines 294–301) ↔ `packedSpectrum`, `twiddleFactor`,
  `modPackedIdx`, `negModPackedIdx`, `untangleBin`, `fullSpectrum_eq_untangleBin`.
* `\label{eq:route}` (Section 3, Equation 7, lines 303–318) ↔ `bandRouter`,
  `bandRouter_packedSpectrum_eq_bandSpectrum`.
* `\label{eq:retangle}` (Section 3, Equation 9, lines 320–330) ↔ `retangleBin`,
  `retangleBin_untangleBin`, `packedSpectrum_eq_retangleBin`.
* `\label{eq:packed-synthesis}` (Section 3, Equation 10, lines 331–345) ↔
  `bandHalfSpectrumContrib`, `dualRouter`, `bandPackedSynthesis`, `packedSynthesis`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 1. Unnormalised DFT Matrix and Inverse -/

/-- The unnormalised Discrete Fourier Transform (DFT) matrix `F_n ∈ ℂ^{n × n}` with entries
`[F_n]_{kj} = exp(-2πi k j / n)`. -/
noncomputable def dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j ↦
    Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ))

/-- The inverse DFT matrix `F_n⁻¹ = n⁻¹ F_nᴴ ∈ ℂ^{n × n}`. -/
noncomputable def invDftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (n : ℂ)⁻¹ • (dftMatrix n)ᴴ

theorem dftMatrix_def (n : ℕ) :
    dftMatrix n = Matrix.of fun k j ↦
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) := by
  rfl

@[simp, grind =]
theorem dftMatrix_apply {n : ℕ} (k j : Fin n) :
    dftMatrix n k j =
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) := by
  rfl

theorem invDftMatrix_def (n : ℕ) :
    invDftMatrix n = (n : ℂ)⁻¹ • (dftMatrix n)ᴴ := by
  rfl

@[simp]
theorem dftMatrix_transpose (n : ℕ) : (dftMatrix n)ᵀ = dftMatrix n := by
  ext k j
  simp only [Matrix.transpose_apply, dftMatrix_apply]
  ring_nf

@[grind =]
theorem dftMatrix_conjTranspose_apply {n : ℕ} (j k : Fin n) :
    (dftMatrix n)ᴴ j k =
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) := by
  rw [Matrix.conjTranspose_apply, dftMatrix_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]
  ring

@[simp, grind =]
theorem invDftMatrix_apply {n : ℕ} (j k : Fin n) :
    invDftMatrix n j k =
      (n : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) := by
  rw [invDftMatrix, Matrix.smul_apply, smul_eq_mul, dftMatrix_conjTranspose_apply]

/-- Expression of `dftMatrix n k j` in terms of the primitive additive character
`ZMod.stdAddChar` on `ZMod n`. -/
lemma dftMatrix_eq_stdAddChar {n : ℕ} [NeZero n] (k j : Fin n) :
    dftMatrix n k j = ZMod.stdAddChar (-((k.val : ZMod n) * (j.val : ZMod n))) := by
  have hcast : (-((k.val : ZMod n) * (j.val : ZMod n))) =
      (((-((k.val : ℤ) * (j.val : ℤ)) : ℤ) : ZMod n)) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe, dftMatrix_apply]
  congr 1
  push_cast
  ring

/-- Expression of `(dftMatrix n)ᴴ j k` in terms of `ZMod.stdAddChar` on `ZMod n`. -/
lemma dftMatrix_conjTranspose_eq_stdAddChar {n : ℕ} [NeZero n] (j k : Fin n) :
    (dftMatrix n)ᴴ j k = ZMod.stdAddChar ((j.val : ZMod n) * (k.val : ZMod n)) := by
  have hcast : ((j.val : ZMod n) * (k.val : ZMod n)) =
      ((((j.val : ℤ) * (k.val : ℤ) : ℤ) : ZMod n)) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe, dftMatrix_conjTranspose_apply]
  congr 1
  push_cast
  ring

private lemma sum_fin_stdAddChar_mul {n : ℕ} [NeZero n] (t : ZMod n) :
    (∑ j : Fin n, ZMod.stdAddChar (t * (j.val : ZMod n))) =
      if t = 0 then (n : ℂ) else 0 := by
  have heq : (∑ j : Fin n, ZMod.stdAddChar (t * (j.val : ZMod n))) =
      ∑ x : ZMod n, ZMod.stdAddChar (t * x) := by
    refine Fintype.sum_bijective (fun j : Fin n ↦ (j.val : ZMod n))
      ⟨fun a b hab ↦ Fin.ext (by
        simpa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using
          congrArg ZMod.val hab),
       fun x ↦ ⟨⟨x.val, x.val_lt⟩, ZMod.natCast_zmod_val x⟩⟩ _ _ (fun _ ↦ rfl)
  rw [heq]
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

private lemma natCast_zmod_eq_iff_of_fin {n : ℕ} (k l : Fin n) :
    (k.val : ZMod n) = (l.val : ZMod n) ↔ k = l := by
  constructor
  · intro h
    ext
    have hval := congrArg ZMod.val h
    simpa [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] using hval
  · rintro rfl
    rfl

/-- Row orthogonality of the unnormalised DFT matrix: `F_n F_nᴴ = n I`. -/
theorem dftMatrix_mul_conjTranspose (n : ℕ) [NeZero n] :
    dftMatrix n * (dftMatrix n)ᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext k l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n, dftMatrix n k j * (dftMatrix n)ᴴ j l =
      ZMod.stdAddChar (((l.val : ZMod n) - (k.val : ZMod n)) * (j.val : ZMod n)) := by
    intro j
    rw [dftMatrix_eq_stdAddChar, dftMatrix_conjTranspose_eq_stdAddChar,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm, sum_fin_stdAddChar_mul, sub_eq_zero, natCast_zmod_eq_iff_of_fin, eq_comm]
  split_ifs <;> ring

/-- Column orthogonality of the unnormalised DFT matrix: `F_nᴴ F_n = n I`. -/
theorem conjTranspose_mul_dftMatrix (n : ℕ) [NeZero n] :
    (dftMatrix n)ᴴ * dftMatrix n = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext k l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n, (dftMatrix n)ᴴ k j * dftMatrix n j l =
      ZMod.stdAddChar (((k.val : ZMod n) - (l.val : ZMod n)) * (j.val : ZMod n)) := by
    intro j
    rw [dftMatrix_conjTranspose_eq_stdAddChar, dftMatrix_eq_stdAddChar,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm, sum_fin_stdAddChar_mul, sub_eq_zero, natCast_zmod_eq_iff_of_fin]
  split_ifs <;> ring

/-- Right inverse identity for the unnormalised DFT matrix: `F_n F_n⁻¹ = I`. -/
@[simp]
theorem dftMatrix_mul_invDftMatrix (n : ℕ) [NeZero n] :
    dftMatrix n * invDftMatrix n = 1 := by
  rw [invDftMatrix, Matrix.mul_smul, dftMatrix_mul_conjTranspose, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]

/-- Left inverse identity for the unnormalised DFT matrix: `F_n⁻¹ F_n = I`. -/
@[simp]
theorem invDftMatrix_mul_dftMatrix (n : ℕ) [NeZero n] :
    invDftMatrix n * dftMatrix n = 1 := by
  rw [invDftMatrix, Matrix.smul_mul, conjTranspose_mul_dftMatrix, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]

/-- Applying `F_n` after `F_n⁻¹` recovers any complex vector `v ∈ ℂ^n`. -/
theorem dftMatrix_mulVec_invDftMatrix_mulVec {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    (dftMatrix n).mulVec ((invDftMatrix n).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, dftMatrix_mul_invDftMatrix, Matrix.one_mulVec]

/-- Applying `F_n⁻¹` after `F_n` recovers any complex vector `v ∈ ℂ^n`. -/
theorem invDftMatrix_mulVec_dftMatrix_mulVec {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    (invDftMatrix n).mulVec ((dftMatrix n).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, invDftMatrix_mul_dftMatrix, Matrix.one_mulVec]

/-- The nonsingular matrix inverse `(F_n)⁻¹` coincides with `invDftMatrix n = n⁻¹ F_nᴴ`. -/
theorem dftMatrix_inv (n : ℕ) [NeZero n] :
    (dftMatrix n)⁻¹ = invDftMatrix n :=
  Matrix.inv_eq_right_inv (dftMatrix_mul_invDftMatrix n)

/-! ### 2. Real Signal Spectrum and Conjugate Symmetry -/

/-- Inclusion of a real signal `x ∈ ℝ^n` into `ℂ^n`. -/
def realToComplexVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ (x j : ℂ)

theorem realToComplexVec_def {n : ℕ} (x : Fin n → ℝ) :
    realToComplexVec x = fun j ↦ (x j : ℂ) := by
  rfl

@[simp, grind =]
theorem realToComplexVec_apply {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    realToComplexVec x j = (x j : ℂ) := by
  rfl

@[simp]
theorem realToComplexVec_zero (n : ℕ) :
    realToComplexVec (0 : Fin n → ℝ) = 0 := by
  ext j
  simp

@[simp]
theorem realToComplexVec_add {n : ℕ} (x y : Fin n → ℝ) :
    realToComplexVec (x + y) = realToComplexVec x + realToComplexVec y := by
  ext j
  simp

@[simp]
theorem realToComplexVec_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    realToComplexVec (c • x) = (c : ℂ) • realToComplexVec x := by
  ext j
  simp

/-- The full length-`n` DFT spectrum `X = F_n x ∈ ℂ^n` of a real signal `x ∈ ℝ^n`. -/
noncomputable def fullSpectrum {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ :=
  (dftMatrix n).mulVec (realToComplexVec x)

theorem fullSpectrum_def {n : ℕ} (x : Fin n → ℝ) :
    fullSpectrum x = (dftMatrix n).mulVec (realToComplexVec x) := by
  rfl

@[simp, grind =]
theorem fullSpectrum_apply {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    fullSpectrum x k = ∑ j : Fin n, dftMatrix n k j * (x j : ℂ) := by
  simp [fullSpectrum, Matrix.mulVec, dotProduct]

@[simp]
theorem fullSpectrum_zero (n : ℕ) :
    fullSpectrum (0 : Fin n → ℝ) = 0 := by
  simp [fullSpectrum]

@[simp]
theorem fullSpectrum_add {n : ℕ} (x y : Fin n → ℝ) :
    fullSpectrum (x + y) = fullSpectrum x + fullSpectrum y := by
  simp [fullSpectrum, Matrix.mulVec_add]

@[simp]
theorem fullSpectrum_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    fullSpectrum (c • x) = (c : ℂ) • fullSpectrum x := by
  simp [fullSpectrum, Matrix.mulVec_smul]

/-- The DC component `X_0` of the DFT spectrum of a real signal has zero imaginary part. -/
theorem fullSpectrum_zero_im {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (fullSpectrum x ⟨0, NeZero.pos n⟩).im = 0 := by
  rw [fullSpectrum_apply]
  have hsum : (∑ j : Fin n, dftMatrix n ⟨0, NeZero.pos n⟩ j * (x j : ℂ)) =
      ∑ j : Fin n, (x j : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [dftMatrix_apply]
  rw [hsum, Complex.im_sum]
  simp

/-- The DC component `X_0` of the DFT spectrum of a real signal is real (`conj(X_0) = X_0`). -/
theorem fullSpectrum_zero_conj {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    star (fullSpectrum x ⟨0, NeZero.pos n⟩) = fullSpectrum x ⟨0, NeZero.pos n⟩ :=
  Complex.conj_eq_iff_im.mpr (fullSpectrum_zero_im x)

/-- Conjugate symmetry of the DFT spectrum of a real signal: `X_{n - k} = conj(X_k)` for
`1 ≤ k < n`. -/
theorem fullSpectrum_sub_eq_conj {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (hk : 0 < k.val) :
    fullSpectrum x ⟨n - k.val, by omega⟩ = star (fullSpectrum x k) := by
  have : NeZero n := ⟨by omega⟩
  rw [fullSpectrum_apply, fullSpectrum_apply, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def,
    ← Matrix.conjTranspose_apply, dftMatrix_eq_stdAddChar, dftMatrix_conjTranspose_eq_stdAddChar]
  congr 2
  have hsub : ((n - k.val : ℕ) : ZMod n) = -(k.val : ZMod n) := by
    rw [Nat.cast_sub (le_of_lt k.isLt), ZMod.natCast_self, zero_sub]
  simp only [hsub]
  ring

/-- The Nyquist component `X_L` of a real signal of even length `2 * L` is equal to its complex
conjugate (`conj(X_L) = X_L`). -/
theorem fullSpectrum_nyquist_conj {L : ℕ} [NeZero L] (x : Fin (2 * L) → ℝ) :
    star (fullSpectrum x ⟨L, by have := NeZero.pos L; omega⟩) =
      fullSpectrum x ⟨L, by have := NeZero.pos L; omega⟩ := by
  have hL : 0 < L := NeZero.pos L
  have h := (fullSpectrum_sub_eq_conj x ⟨L, by omega⟩ hL).symm
  have hidx : (⟨2 * L - L, by omega⟩ : Fin (2 * L)) = ⟨L, by omega⟩ := by
    ext
    dsimp
    omega
  rwa [hidx] at h

/-- The Nyquist component `X_L` of a real signal of even length `2 * L` has zero imaginary part. -/
theorem fullSpectrum_nyquist_im {L : ℕ} [NeZero L] (x : Fin (2 * L) → ℝ) :
    (fullSpectrum x ⟨L, by have := NeZero.pos L; omega⟩).im = 0 :=
  Complex.conj_eq_iff_im.mp (fullSpectrum_nyquist_conj x)

/-! ### 3. Real-to-Complex Packing `P` and Unpacking `P⁻¹` -/

/-- Real-to-complex sample packing `P : ℝ^{2L} → ℂ^L`, pairing consecutive real samples as
`z_j = x_{2j} + i x_{2j+1}`. -/
def packSignal {L : ℕ} (x : Fin (2 * L) → ℝ) (j : Fin L) : ℂ :=
  (x ⟨2 * j.val, by omega⟩ : ℂ) + Complex.I * (x ⟨2 * j.val + 1, by omega⟩ : ℂ)

/-- Complex-to-real sample unpacking `P⁻¹ : ℂ^L → ℝ^{2L}`, extracting real and imaginary parts into
even and odd sample indices. -/
def unpackSignal {L : ℕ} (z : Fin L → ℂ) (m : Fin (2 * L)) : ℝ :=
  if m.val % 2 = 0 then (z ⟨m.val / 2, by omega⟩).re else (z ⟨m.val / 2, by omega⟩).im

theorem packSignal_def {L : ℕ} (x : Fin (2 * L) → ℝ) :
    packSignal x = fun j ↦
      (x ⟨2 * j.val, by omega⟩ : ℂ) + Complex.I * (x ⟨2 * j.val + 1, by omega⟩ : ℂ) := by
  rfl

@[simp, grind =]
theorem packSignal_apply {L : ℕ} (x : Fin (2 * L) → ℝ) (j : Fin L) :
    packSignal x j =
      (x ⟨2 * j.val, by omega⟩ : ℂ) + Complex.I * (x ⟨2 * j.val + 1, by omega⟩ : ℂ) := by
  rfl

theorem unpackSignal_def {L : ℕ} (z : Fin L → ℂ) :
    unpackSignal z = fun m ↦
      if m.val % 2 = 0 then (z ⟨m.val / 2, by omega⟩).re else (z ⟨m.val / 2, by omega⟩).im := by
  rfl

lemma packSignal_re {L : ℕ} (x : Fin (2 * L) → ℝ) (j : Fin L) :
    (packSignal x j).re = x ⟨2 * j.val, by omega⟩ := by
  simp [packSignal]

lemma packSignal_im {L : ℕ} (x : Fin (2 * L) → ℝ) (j : Fin L) :
    (packSignal x j).im = x ⟨2 * j.val + 1, by omega⟩ := by
  simp [packSignal]

@[simp]
lemma unpackSignal_even {L : ℕ} (z : Fin L → ℂ) (j : Fin L) :
    unpackSignal z ⟨2 * j.val, by omega⟩ = (z j).re := by
  dsimp [unpackSignal]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.mul_mod_right 2 j.val) h]
  congr 2
  ext
  dsimp
  omega

@[simp]
lemma unpackSignal_odd {L : ℕ} (z : Fin L → ℂ) (j : Fin L) :
    unpackSignal z ⟨2 * j.val + 1, by omega⟩ = (z j).im := by
  dsimp [unpackSignal]
  have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
  congr 2
  ext
  dsimp
  omega

/-- Unpacking a packed real signal recovers the original signal (`P⁻¹ P x = x`). -/
@[simp]
theorem unpackSignal_packSignal {L : ℕ} (x : Fin (2 * L) → ℝ) :
    unpackSignal (packSignal x) = x := by
  ext m
  dsimp [unpackSignal]
  split_ifs with h
  · rw [packSignal_re]
    congr 1
    ext
    dsimp
    omega
  · rw [packSignal_im]
    congr 1
    ext
    dsimp
    omega

/-- Packing an unpacked complex sequence recovers the complex sequence (`P P⁻¹ z = z`). -/
@[simp]
theorem packSignal_unpackSignal {L : ℕ} (z : Fin L → ℂ) :
    packSignal (unpackSignal z) = z := by
  ext j
  rw [packSignal_apply, unpackSignal_even, unpackSignal_odd, mul_comm Complex.I, Complex.re_add_im]

/-- Real-to-complex sample packing `P : (Fin (2 * L) → ℝ) ≃ₗ[ℝ] (Fin L → ℂ)` bundled as an
`ℝ`-linear equivalence with inverse `unpackSignal`. -/
def packLinearEquiv (L : ℕ) : (Fin (2 * L) → ℝ) ≃ₗ[ℝ] (Fin L → ℂ) where
  toFun := packSignal
  map_add' x y := by
    ext j
    simp [packSignal]
    ring
  map_smul' c x := by
    ext j
    simp [packSignal, Complex.real_smul]
    ring
  invFun := unpackSignal
  left_inv := unpackSignal_packSignal
  right_inv := packSignal_unpackSignal

@[simp]
theorem packLinearEquiv_apply {L : ℕ} (x : Fin (2 * L) → ℝ) :
    packLinearEquiv L x = packSignal x := by
  rfl

@[simp]
theorem packLinearEquiv_symm_apply {L : ℕ} (z : Fin L → ℂ) :
    (packLinearEquiv L).symm z = unpackSignal z := by
  rfl

/-! ### 4. Packed Spectrum `Z = F_L P x`, Untangling, and Retangling -/

/-- The half-length packed DFT spectrum `Z = F_L P x ∈ ℂ^L` of a real signal `x ∈ ℝ^{2L}`. -/
noncomputable def packedSpectrum {L : ℕ} (x : Fin (2 * L) → ℝ) : Fin L → ℂ :=
  (dftMatrix L).mulVec (packSignal x)

theorem packedSpectrum_def {L : ℕ} (x : Fin (2 * L) → ℝ) :
    packedSpectrum x = (dftMatrix L).mulVec (packSignal x) := by
  rfl

@[simp, grind =]
theorem packedSpectrum_apply {L : ℕ} (x : Fin (2 * L) → ℝ) (q : Fin L) :
    packedSpectrum x q = ∑ j : Fin L, dftMatrix L q j * packSignal x j := by
  simp [packedSpectrum, Matrix.mulVec, dotProduct]

/-- The untangling twiddle factor `ω_k = exp(-2πi k / (2L))`. -/
noncomputable def twiddleFactor (L : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / ((2 * L : ℕ) : ℂ))

theorem twiddleFactor_def (L k : ℕ) :
    twiddleFactor L k =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / ((2 * L : ℕ) : ℂ)) := by
  rfl

/-- Wrapped packed bin index `k mod L ∈ Fin L`. -/
def modPackedIdx (L : ℕ) [NeZero L] (k : ℕ) : Fin L :=
  ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩

/-- Wrapped negative packed bin index `(-k) mod L ∈ Fin L`. -/
def negModPackedIdx (L : ℕ) [NeZero L] (k : ℕ) : Fin L :=
  ⟨(L - k % L) % L, Nat.mod_lt _ (NeZero.pos L)⟩

@[simp, grind =]
theorem modPackedIdx_val (L : ℕ) [NeZero L] (k : ℕ) :
    (modPackedIdx L k).val = k % L := by
  rfl

@[simp, grind =]
theorem negModPackedIdx_val (L : ℕ) [NeZero L] (k : ℕ) :
    (negModPackedIdx L k).val = (L - k % L) % L := by
  rfl

@[simp]
theorem modPackedIdx_coe_fin {L : ℕ} [NeZero L] (q : Fin L) :
    modPackedIdx L q.val = q := by
  ext
  simp [Nat.mod_eq_of_lt q.isLt]

@[simp]
theorem modPackedIdx_sub_self {L : ℕ} [NeZero L] (q : Fin L) :
    modPackedIdx L (L - q.val) = negModPackedIdx L q.val := by
  ext
  simp [Nat.mod_eq_of_lt q.isLt]

@[simp]
theorem negModPackedIdx_sub_self {L : ℕ} [NeZero L] (q : Fin L) :
    negModPackedIdx L (L - q.val) = q := by
  ext
  dsimp [negModPackedIdx]
  rcases eq_or_lt_of_le (Nat.zero_le q.val) with hq | hq
  · simp [← hq]
  · have hlt : L - q.val < L := Nat.sub_lt (NeZero.pos L) hq
    rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self (le_of_lt q.isLt), Nat.mod_eq_of_lt q.isLt]

@[simp]
theorem twiddleFactor_zero (L : ℕ) : twiddleFactor L 0 = 1 := by
  simp [twiddleFactor]

@[simp]
theorem twiddleFactor_self (L : ℕ) [NeZero L] : twiddleFactor L L = -1 := by
  rw [twiddleFactor]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * (L : ℂ) / ((2 * L : ℕ) : ℂ) =
      -(Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

theorem star_twiddleFactor (L k : ℕ) :
    star (twiddleFactor L k) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((2 * L : ℕ) : ℂ)) := by
  rw [twiddleFactor, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]
  ring

theorem star_twiddleFactor_mul_self (L k : ℕ) :
    star (twiddleFactor L k) * twiddleFactor L k = 1 := by
  rw [star_twiddleFactor, twiddleFactor, ← Complex.exp_add]
  have hadd : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((2 * L : ℕ) : ℂ) +
      -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((2 * L : ℕ) : ℂ) = 0 := by
    ring
  rw [hadd, Complex.exp_zero]

theorem twiddleFactor_mul_star_self (L k : ℕ) :
    twiddleFactor L k * star (twiddleFactor L k) = 1 := by
  rw [mul_comm, star_twiddleFactor_mul_self]

theorem twiddleFactor_sub {L : ℕ} [NeZero L] (q : Fin L) :
    twiddleFactor L (L - q.val) = -star (twiddleFactor L q.val) := by
  rw [twiddleFactor, star_twiddleFactor, Nat.cast_sub (le_of_lt q.isLt)]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((L : ℂ) - (q.val : ℂ)) / ((2 * L : ℕ) : ℂ) =
      -(Real.pi * Complex.I) +
        2 * (Real.pi : ℂ) * Complex.I * (q.val : ℂ) / ((2 * L : ℕ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [hexp, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_mul]

/-- Spectral untangling formula recovering bin `k` of the full length-`2L` spectrum `X` from two
bins `Z_{k mod L}` and `Z_{-k mod L}` of the length-`L` packed spectrum `Z`. -/
noncomputable def untangleBin (L : ℕ) [NeZero L] (Z : Fin L → ℂ) (k : ℕ) : ℂ :=
  (2 : ℂ)⁻¹ * (1 - Complex.I * twiddleFactor L k) * Z (modPackedIdx L k) +
    (2 : ℂ)⁻¹ * (1 + Complex.I * twiddleFactor L k) * star (Z (negModPackedIdx L k))

theorem untangleBin_def (L : ℕ) [NeZero L] (Z : Fin L → ℂ) (k : ℕ) :
    untangleBin L Z k =
      (2 : ℂ)⁻¹ * (1 - Complex.I * twiddleFactor L k) * Z (modPackedIdx L k) +
        (2 : ℂ)⁻¹ * (1 + Complex.I * twiddleFactor L k) * star (Z (negModPackedIdx L k)) := by
  rfl

/-- Spectral retangling formula recovering packed bin `q ∈ Fin L` of `Z` from two bins `X_q` and
`X_{L - q}` of the half-spectrum. -/
noncomputable def retangleBin (L : ℕ) (X : Fin (2 * L) → ℂ) (q : Fin L) : ℂ :=
  (2 : ℂ)⁻¹ *
    ((1 + Complex.I * star (twiddleFactor L q.val)) * X ⟨q.val, by omega⟩ +
      (1 - Complex.I * star (twiddleFactor L q.val)) * star (X ⟨L - q.val, by omega⟩))

theorem retangleBin_def (L : ℕ) (X : Fin (2 * L) → ℂ) (q : Fin L) :
    retangleBin L X q =
      (2 : ℂ)⁻¹ *
        ((1 + Complex.I * star (twiddleFactor L q.val)) * X ⟨q.val, by omega⟩ +
          (1 - Complex.I * star (twiddleFactor L q.val)) * star (X ⟨L - q.val, by omega⟩)) := by
  rfl

private def finSumEquivFinTwoMul (L : ℕ) : Fin L ⊕ Fin L ≃ Fin (2 * L) where
  toFun s :=
    match s with
    | Sum.inl j => ⟨2 * j.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun m :=
    if m.val % 2 = 0 then Sum.inl ⟨m.val / 2, by omega⟩ else Sum.inr ⟨m.val / 2, by omega⟩
  left_inv s := by
    rcases s with j | j
    · have hmod : (2 * j.val) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq]
      ext
      dsimp
      omega
    · have hmod : (2 * j.val + 1) % 2 = 1 := by omega
      simp only [hmod, one_ne_zero, ↓reduceIte, Sum.inr.injEq]
      ext
      dsimp
      omega
  right_inv m := by
    dsimp
    split_ifs with h <;>
    · ext
      dsimp
      omega

private lemma sum_fin_two_mul {L : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * L) → M) :
    (∑ m : Fin (2 * L), f m) =
      ∑ j : Fin L, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  rw [← Equiv.sum_comp (finSumEquivFinTwoMul L) f, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

private lemma dftMatrix_two_mul_even {L : ℕ} [NeZero L] (k : Fin (2 * L)) (j : Fin L) :
    dftMatrix (2 * L) k ⟨2 * j.val, by omega⟩ = dftMatrix L (modPackedIdx L k.val) j := by
  rw [dftMatrix_apply, dftMatrix_eq_stdAddChar]
  have hcast : (-(((modPackedIdx L k.val).val : ZMod L) * (j.val : ZMod L))) =
      (((-((k.val : ℤ) * (j.val : ℤ)) : ℤ) : ZMod L)) := by
    simp only [modPackedIdx_val, ZMod.natCast_mod]
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  field_simp

private lemma dftMatrix_two_mul_odd {L : ℕ} [NeZero L] (k : Fin (2 * L)) (j : Fin L) :
    dftMatrix (2 * L) k ⟨2 * j.val + 1, by omega⟩ =
      twiddleFactor L k.val * dftMatrix L (modPackedIdx L k.val) j := by
  rw [← dftMatrix_two_mul_even k j, dftMatrix_apply, dftMatrix_apply, twiddleFactor,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_dftMatrix_negModPackedIdx {L : ℕ} [NeZero L] (k : ℕ) (j : Fin L) :
    star (dftMatrix L (negModPackedIdx L k) j) = dftMatrix L (modPackedIdx L k) j := by
  rw [← Matrix.conjTranspose_apply, dftMatrix_conjTranspose_eq_stdAddChar,
    dftMatrix_eq_stdAddChar]
  congr 1
  have hneg : ((negModPackedIdx L k).val : ZMod L) = -((modPackedIdx L k).val : ZMod L) := by
    simp only [negModPackedIdx_val, modPackedIdx_val, ZMod.natCast_mod]
    rw [Nat.cast_sub (le_of_lt (Nat.mod_lt k (NeZero.pos L))), ZMod.natCast_self,
      ZMod.natCast_mod, zero_sub]
  rw [hneg]
  ring

/-- Untangling theorem: every bin `X_k` of the full length-`2L` DFT spectrum of a real signal
`x ∈ ℝ^{2L}` is recovered from two bins of the length-`L` packed spectrum `Z = F_L P x`. -/
theorem fullSpectrum_eq_untangleBin {L : ℕ} [NeZero L] (x : Fin (2 * L) → ℝ) (k : Fin (2 * L)) :
    fullSpectrum x k = untangleBin L (packedSpectrum x) k.val := by
  rw [fullSpectrum_apply, sum_fin_two_mul, untangleBin]
  simp only [packedSpectrum_apply, Complex.star_def, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dftMatrix_two_mul_even, dftMatrix_two_mul_odd, packSignal_apply, map_mul, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def,
    star_dftMatrix_negModPackedIdx]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Direct algebraic inversion between `untangleBin` and `retangleBin` on any complex packed
spectrum `Z ∈ ℂ^L`. -/
theorem retangleBin_untangleBin {L : ℕ} [NeZero L] (Z : Fin L → ℂ) (q : Fin L) :
    retangleBin L (fun k : Fin (2 * L) ↦ untangleBin L Z k.val) q = Z q := by
  dsimp [retangleBin, untangleBin]
  rw [modPackedIdx_coe_fin, modPackedIdx_sub_self, negModPackedIdx_sub_self, twiddleFactor_sub]
  simp only [map_add, map_mul, map_sub, map_one, map_neg, map_inv₀, star_star,
    Complex.conj_I, map_ofNat, ← Complex.star_def]
  set ω := twiddleFactor L q.val
  set ωb := star ω
  set A := Z q
  set B := star (Z (negModPackedIdx L q.val))
  have halg :
      (2 : ℂ)⁻¹ *
        ((1 + Complex.I * ωb) *
          ((2 : ℂ)⁻¹ * (1 - Complex.I * ω) * A + (2 : ℂ)⁻¹ * (1 + Complex.I * ω) * B) +
         (1 - Complex.I * ωb) *
          ((2 : ℂ)⁻¹ * (1 - -Complex.I * -ω) * B + (2 : ℂ)⁻¹ * (1 + -Complex.I * -ω) * A)) =
      (2 : ℂ)⁻¹ * (1 - Complex.I ^ 2 * (ωb * ω)) * A +
        (2 : ℂ)⁻¹ * (1 + Complex.I ^ 2 * (ωb * ω)) * B := by
    ring
  rw [halg, Complex.I_sq, star_twiddleFactor_mul_self]
  ring

/-- Retangling theorem: every bin `Z_q` of the length-`L` packed spectrum `Z = F_L P x` of a real
signal `x ∈ ℝ^{2L}` is recovered from the half-spectrum bins `X_q` and `X_{L - q}` of
`X = F_{2L} x`. -/
theorem packedSpectrum_eq_retangleBin {L : ℕ} [NeZero L] (x : Fin (2 * L) → ℝ) (q : Fin L) :
    packedSpectrum x q = retangleBin L (fullSpectrum x) q := by
  have hfull : fullSpectrum x = fun k : Fin (2 * L) ↦ untangleBin L (packedSpectrum x) k.val :=
    funext (fullSpectrum_eq_untangleBin x)
  rw [hfull, retangleBin_untangleBin]

/-! ### 5. Core CQT Filterbank and Operator Definitions -/

/-- A multi-band constant-Q / nonstationary Gabor filterbank on a signal of even length `2 * L`
with band index type `Λ`, band coefficient lengths `bandLen`, real spectral windows `window`,
and local frequency-slot assignments `slotBin`. -/
@[ext]
structure CQTFilterbank (L : ℕ) (Λ : Type*) where
  /-- Number of time coefficients `M_λ` in band `λ`. -/
  bandLen : Λ → ℕ
  /-- Real spectral window `g_λ ∈ ℝ^{2L}` of band `λ`. -/
  window : Λ → Fin (2 * L) → ℝ
  /-- Frequency bin `k ∈ Fin (2 * L)`, if any, placed into local slot `m` of band `λ`. -/
  slotBin : (l : Λ) → Fin (bandLen l) → Option (Fin (2 * L))

/-- The selection matrix `E_λ ∈ ℝ^{M_λ × 2L}` placing active frequency bins of band `λ` into their
prescribed local frequency slots. -/
def selectionMatrix {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ) :
    Matrix (Fin (fb.bandLen l)) (Fin (2 * L)) ℝ :=
  Matrix.of fun m k ↦ if fb.slotBin l m = some k then 1 else 0

theorem selectionMatrix_def {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ) :
    selectionMatrix fb l = Matrix.of fun m k ↦ if fb.slotBin l m = some k then 1 else 0 := by
  rfl

@[simp, grind =]
theorem selectionMatrix_apply {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (m : Fin (fb.bandLen l)) (k : Fin (2 * L)) :
    selectionMatrix fb l m k = if fb.slotBin l m = some k then 1 else 0 := by
  rfl

/-- The weighted band spectrum `u_λ = E_λ diag(g_λ) F_{2L} x ∈ ℂ^{M_λ}` of band `λ`. -/
noncomputable def bandSpectrum {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (x : Fin (2 * L) → ℝ) : Fin (fb.bandLen l) → ℂ :=
  ((selectionMatrix fb l).map Complex.ofReal).mulVec
    ((Matrix.diagonal fun k ↦ (fb.window l k : ℂ)).mulVec (fullSpectrum x))

theorem bandSpectrum_def {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (x : Fin (2 * L) → ℝ) :
    bandSpectrum fb l x =
      ((selectionMatrix fb l).map Complex.ofReal).mulVec
        ((Matrix.diagonal fun k ↦ (fb.window l k : ℂ)).mulVec (fullSpectrum x)) := by
  rfl

@[simp, grind =]
theorem bandSpectrum_apply {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (x : Fin (2 * L) → ℝ) (m : Fin (fb.bandLen l)) :
    bandSpectrum fb l x m =
      match fb.slotBin l m with
      | none => 0
      | some k => (fb.window l k : ℂ) * fullSpectrum x k := by
  have hdiag : ∀ k : Fin (2 * L),
      (Matrix.diagonal fun i ↦ (fb.window l i : ℂ)).mulVec (fullSpectrum x) k =
        (fb.window l k : ℂ) * fullSpectrum x k := by
    intro k
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  change ∑ k : Fin (2 * L),
      ((selectionMatrix fb l m k : ℝ) : ℂ) *
        (Matrix.diagonal fun i ↦ (fb.window l i : ℂ)).mulVec (fullSpectrum x) k = _
  simp_rw [hdiag, selectionMatrix_apply]
  cases h : fb.slotBin l m with
  | none =>
    simp
  | some k =>
    simp [apply_ite Complex.ofReal]

/-- The band analysis operator `T_λ x = F_{M_λ}⁻¹ u_λ ∈ ℂ^{M_λ}` mapping a real signal `x ∈ ℝ^{2L}`
to the time coefficients `c_λ` of band `λ`. -/
noncomputable def bandAnalysis {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (x : Fin (2 * L) → ℝ) : Fin (fb.bandLen l) → ℂ :=
  (invDftMatrix (fb.bandLen l)).mulVec (bandSpectrum fb l x)

theorem bandAnalysis_def {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (x : Fin (2 * L) → ℝ) :
    bandAnalysis fb l x = (invDftMatrix (fb.bandLen l)).mulVec (bandSpectrum fb l x) := by
  rfl

/-- The complete multi-band CQT analysis operator `T : x ↦ {c_λ}_λ`. -/
noncomputable def cqtAnalysis {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (x : Fin (2 * L) → ℝ) (l : Λ) : Fin (fb.bandLen l) → ℂ :=
  bandAnalysis fb l x

theorem cqtAnalysis_def {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (x : Fin (2 * L) → ℝ) (l : Λ) :
    cqtAnalysis fb x l = bandAnalysis fb l x := by
  rfl

@[simp]
theorem cqtAnalysis_apply {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (x : Fin (2 * L) → ℝ) (l : Λ) :
    cqtAnalysis fb x l = bandAnalysis fb l x := by
  rfl

/-- The aggregate window weight `a_k = ∑_λ M_λ g_{λ, k}^2` at frequency bin `k`. -/
def aggregateWeight {L : ℕ} {Λ : Type*} [Fintype Λ] (fb : CQTFilterbank L Λ)
    (k : Fin (2 * L)) : ℝ :=
  ∑ l : Λ, (fb.bandLen l : ℝ) * (fb.window l k) ^ 2

theorem aggregateWeight_def {L : ℕ} {Λ : Type*} [Fintype Λ] (fb : CQTFilterbank L Λ)
    (k : Fin (2 * L)) :
    aggregateWeight fb k = ∑ l : Λ, (fb.bandLen l : ℝ) * (fb.window l k) ^ 2 := by
  rfl

/-- The painless dual synthesis window `h_{λ, k} = M_λ g_{λ, k} / a_k` of band `λ` at bin `k`. -/
noncomputable def dualWindow {L : ℕ} {Λ : Type*} [Fintype Λ] (fb : CQTFilterbank L Λ)
    (l : Λ) (k : Fin (2 * L)) : ℝ :=
  ((fb.bandLen l : ℝ) * fb.window l k) / aggregateWeight fb k

theorem dualWindow_def {L : ℕ} {Λ : Type*} [Fintype Λ] (fb : CQTFilterbank L Λ)
    (l : Λ) (k : Fin (2 * L)) :
    dualWindow fb l k = ((fb.bandLen l : ℝ) * fb.window l k) / aggregateWeight fb k := by
  rfl

/-- The complex full-spectrum synthesis operator
`F_{2L}⁻¹ ∑_λ diag(h_λ) E_λᵀ F_{M_λ} c_λ ∈ ℂ^{2L}`. -/
noncomputable def fullSpectrumSynthesisComplex {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) : Fin (2 * L) → ℂ :=
  (invDftMatrix (2 * L)).mulVec
    (∑ l : Λ,
      (Matrix.diagonal fun k ↦ (dualWindow fb l k : ℂ)).mulVec
        (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
          ((dftMatrix (fb.bandLen l)).mulVec (c l))))

theorem fullSpectrumSynthesisComplex_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    fullSpectrumSynthesisComplex fb c =
      (invDftMatrix (2 * L)).mulVec
        (∑ l : Λ,
          (Matrix.diagonal fun k ↦ (dualWindow fb l k : ℂ)).mulVec
            (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
              ((dftMatrix (fb.bandLen l)).mulVec (c l)))) := by
  rfl

/-- The real full-spectrum synthesis operator `S({c_λ}_λ) ∈ ℝ^{2L}`. -/
noncomputable def fullSpectrumSynthesis {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) (j : Fin (2 * L)) : ℝ :=
  (fullSpectrumSynthesisComplex fb c j).re

theorem fullSpectrumSynthesis_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) (j : Fin (2 * L)) :
    fullSpectrumSynthesis fb c j = (fullSpectrumSynthesisComplex fb c j).re := by
  rfl

/-- The packed band router `R_λ : ℂ^L → ℂ^{M_λ}` combining bin untangling, spectral windowing, and
slot selection directly from the packed spectrum `Z ∈ ℂ^L`. -/
noncomputable def bandRouter {L : ℕ} {Λ : Type*} [NeZero L] (fb : CQTFilterbank L Λ) (l : Λ)
    (Z : Fin L → ℂ) (m : Fin (fb.bandLen l)) : ℂ :=
  match fb.slotBin l m with
  | none => 0
  | some k =>
    (2 : ℂ)⁻¹ * (fb.window l k : ℂ) *
      ((1 - Complex.I * twiddleFactor L k.val) * Z (modPackedIdx L k.val) +
        (1 + Complex.I * twiddleFactor L k.val) * star (Z (negModPackedIdx L k.val)))

theorem bandRouter_def {L : ℕ} {Λ : Type*} [NeZero L] (fb : CQTFilterbank L Λ) (l : Λ)
    (Z : Fin L → ℂ) (m : Fin (fb.bandLen l)) :
    bandRouter fb l Z m =
      match fb.slotBin l m with
      | none => 0
      | some k =>
        (2 : ℂ)⁻¹ * (fb.window l k : ℂ) *
          ((1 - Complex.I * twiddleFactor L k.val) * Z (modPackedIdx L k.val) +
            (1 + Complex.I * twiddleFactor L k.val) * star (Z (negModPackedIdx L k.val))) := by
  rfl

theorem bandRouter_eq_untangleBin {L : ℕ} {Λ : Type*} [NeZero L] (fb : CQTFilterbank L Λ) (l : Λ)
    (Z : Fin L → ℂ) (m : Fin (fb.bandLen l)) :
    bandRouter fb l Z m =
      match fb.slotBin l m with
      | none => 0
      | some k => (fb.window l k : ℂ) * untangleBin L Z k.val := by
  dsimp [bandRouter, untangleBin]
  cases fb.slotBin l m with
  | none => rfl
  | some k => ring

/-- Routing the packed spectrum `Z = F_L P x` through `R_λ` equals the band spectrum
`u_λ = E_λ diag(g_λ) F_{2L} x`. -/
@[simp]
theorem bandRouter_packedSpectrum_eq_bandSpectrum {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (x : Fin (2 * L) → ℝ) :
    bandRouter fb l (packedSpectrum x) = bandSpectrum fb l x := by
  ext m
  rw [bandRouter_eq_untangleBin, bandSpectrum_apply]
  cases fb.slotBin l m with
  | none => rfl
  | some k =>
    dsimp
    rw [fullSpectrum_eq_untangleBin]

/-- The half-spectrum contribution `X^{(λ)}_k = h_{λ, k} [E_λᵀ u_λ]_k` of band `λ`, made real at DC
(`k = 0`) and Nyquist (`k = L`). -/
noncomputable def bandHalfSpectrumContrib {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (k : Fin (2 * L)) : ℂ :=
  let raw := (dualWindow fb l k : ℂ) * (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k
  if k.val = 0 ∨ k.val = L then (raw.re : ℂ) else raw

theorem bandHalfSpectrumContrib_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (k : Fin (2 * L)) :
    bandHalfSpectrumContrib fb l u k =
      let raw := (dualWindow fb l k : ℂ) * (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k
      if k.val = 0 ∨ k.val = L then (raw.re : ℂ) else raw := by
  rfl

/-- The dual router `R̃_λ : ℂ^{M_λ} → ℂ^L` mapping a band spectrum `u_λ` to its packed spectrum
contribution `Z^{(λ)}` via spectral retangling. -/
noncomputable def dualRouter {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (q : Fin L) : ℂ :=
  retangleBin L (bandHalfSpectrumContrib fb l u) q

theorem dualRouter_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (q : Fin L) :
    dualRouter fb l u q = retangleBin L (bandHalfSpectrumContrib fb l u) q := by
  rfl

/-- Single-band packed synthesis operator `P⁻¹ F_L⁻¹ R̃_λ F_{M_λ} c_λ ∈ ℝ^{2L}`. -/
noncomputable def bandPackedSynthesis {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (c_l : Fin (fb.bandLen l) → ℂ) : Fin (2 * L) → ℝ :=
  unpackSignal ((invDftMatrix L).mulVec (dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec c_l)))

theorem bandPackedSynthesis_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (c_l : Fin (fb.bandLen l) → ℂ) :
    bandPackedSynthesis fb l c_l =
      unpackSignal
        ((invDftMatrix L).mulVec (dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec c_l))) := by
  rfl

/-- Multi-band packed synthesis operator `P⁻¹ F_L⁻¹ ∑_λ R̃_λ F_{M_λ} c_λ ∈ ℝ^{2L}`. -/
noncomputable def packedSynthesis {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) : Fin (2 * L) → ℝ :=
  unpackSignal
    ((invDftMatrix L).mulVec
      (∑ l : Λ, dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec (c l))))

theorem packedSynthesis_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    packedSynthesis fb c =
      unpackSignal
        ((invDftMatrix L).mulVec
          (∑ l : Λ, dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec (c l)))) := by
  rfl

/-! ### 6. Canonical Mathlib DFT Bridges and Selection Matrix Characterisation -/

private lemma zmod_finEquiv_eq_natCast {n : ℕ} [NeZero n] (j : Fin n) :
    ZMod.finEquiv n j = (j.val : ZMod n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact (ZMod.natCast_zmod_val (n := m + 1) j).symm

/-- `dftMatrix n` acting on a vector `v : Fin n → ℂ` coincides with Mathlib's discrete Fourier
transform `ZMod.dft` under the canonical ring equivalence `ZMod.finEquiv n : Fin n ≃+* ZMod n`. -/
theorem dftMatrix_mulVec_eq_zmodDft {n : ℕ} [NeZero n] (v : Fin n → ℂ) (k : Fin n) :
    (dftMatrix n).mulVec v k =
      (ZMod.dft : (ZMod n → ℂ) ≃ₗ[ℂ] (ZMod n → ℂ)) (v ∘ (ZMod.finEquiv n).symm)
        (ZMod.finEquiv n k) := by
  rw [ZMod.dft_apply, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun j ↦ ?_
  have hcoe : (ZMod.finEquiv n).toEquiv j = ZMod.finEquiv n j := rfl
  rw [hcoe, Function.comp_apply, RingEquiv.symm_apply_apply]
  simp only [smul_eq_mul, zmod_finEquiv_eq_natCast, dftMatrix_eq_stdAddChar]
  rw [mul_comm (k.val : ZMod n) (j.val : ZMod n)]

/-- `invDftMatrix n` acting on a vector `v : Fin n → ℂ` coincides with Mathlib's inverse discrete
Fourier transform `ZMod.dft.symm` under the canonical equivalence `ZMod.finEquiv n`. -/
theorem invDftMatrix_mulVec_eq_zmodInvDft {n : ℕ} [NeZero n] (v : Fin n → ℂ) (j : Fin n) :
    (invDftMatrix n).mulVec v j =
      (ZMod.dft : (ZMod n → ℂ) ≃ₗ[ℂ] (ZMod n → ℂ)).symm (v ∘ (ZMod.finEquiv n).symm)
        (ZMod.finEquiv n j) := by
  rw [ZMod.invDFT_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
  simp only [invDftMatrix_def, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun k ↦ ?_
  have hcoe : (ZMod.finEquiv n).toEquiv k = ZMod.finEquiv n k := rfl
  rw [hcoe, Function.comp_apply, RingEquiv.symm_apply_apply]
  simp only [zmod_finEquiv_eq_natCast, dftMatrix_conjTranspose_eq_stdAddChar]
  rw [mul_comm (j.val : ZMod n) (k.val : ZMod n)]

/-- A real matrix `E ∈ ℝ^{m × n}` is a row-selection matrix if every entry lies in `{0, 1}` and
each row sums to at most `1` (hence contains at most one `1` entry). -/
def IsRowSelectionMatrix {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, E i j = 0 ∨ E i j = 1) ∧ (∀ i, ∑ j : Fin n, E i j ≤ 1)

theorem isRowSelectionMatrix_iff {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) :
    IsRowSelectionMatrix E ↔
      (∀ i j, E i j = 0 ∨ E i j = 1) ∧ (∀ i, ∑ j : Fin n, E i j ≤ 1) := by
  rfl

/-- Every entry of `selectionMatrix fb l` is either `0` or `1`. -/
theorem selectionMatrix_entry_zero_or_one {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (m : Fin (fb.bandLen l)) (k : Fin (2 * L)) :
    selectionMatrix fb l m k = 0 ∨ selectionMatrix fb l m k = 1 := by
  rw [selectionMatrix_apply]
  split_ifs <;> simp

/-- Every row of `selectionMatrix fb l` sums to at most `1` (namely `1` if slot `m` is assigned a
frequency bin and `0` if slot `m` is empty). -/
theorem selectionMatrix_row_sum_le_one {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (m : Fin (fb.bandLen l)) :
    ∑ k : Fin (2 * L), selectionMatrix fb l m k ≤ 1 := by
  simp_rw [selectionMatrix_apply]
  cases fb.slotBin l m with
  | none => simp
  | some k₀ =>
    have hsum :
        (∑ k : Fin (2 * L),
          if (some k₀ : Option (Fin (2 * L))) = some k then (1 : ℝ) else 0) = 1 := by
      simp
    exact hsum.le

/-- Every `selectionMatrix fb l` is a `{0, 1}` row-selection matrix with row sums at most `1`. -/
theorem isRowSelectionMatrix_selectionMatrix {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (l : Λ) : IsRowSelectionMatrix (selectionMatrix fb l) :=
  ⟨selectionMatrix_entry_zero_or_one fb l, selectionMatrix_row_sum_le_one fb l⟩

/-- Any `{0, 1}` matrix with row sums at most `1` has at most one `1` entry per row, and therefore
equals a slot-assignment selection matrix `fun i j ↦ if slot i = some j then 1 else 0`. -/
theorem exists_slot_eq_of_isRowSelectionMatrix {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ)
    (hE : IsRowSelectionMatrix E) :
    ∃ slot : Fin m → Option (Fin n),
      E = Matrix.of fun i j ↦ if slot i = some j then 1 else 0 := by
  classical
  have huniq : ∀ i (j₁ j₂ : Fin n), E i j₁ = 1 → E i j₂ = 1 → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    have hnonneg : ∀ j : Fin n, 0 ≤ E i j := fun j ↦ by
      rcases hE.1 i j with h0 | h1' <;> linarith
    have hle : E i j₁ + E i j₂ ≤ ∑ j : Fin n, E i j := by
      have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnonneg j
      rwa [Finset.sum_pair hne] at hsum_le
    have hrow := hE.2 i
    linarith
  refine ⟨fun i ↦ if h : ∃ j, E i j = 1 then some h.choose else none, ?_⟩
  ext i j
  simp only [Matrix.of_apply]
  by_cases h1 : ∃ j, E i j = 1
  · simp only [h1, ↓reduceDIte, Option.some.injEq]
    split_ifs with h2
    · exact h2 ▸ h1.choose_spec
    · rcases hE.1 i j with h0 | h1'
      · exact h0
      · exact absurd (huniq i h1.choose j h1.choose_spec h1') h2
  · simp only [h1, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
    rcases hE.1 i j with h0 | h1'
    · exact h0
    · exact absurd ⟨j, h1'⟩ h1

end Papers.arxiv_2609_29119
