module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aida Abiad and Nichola Castriota, "Spectral and Additive Combinatorial Methods for Cycles and
Absorbing Sets in Lifted-Product Quantum LDPC Codes", arXiv:2607.13666 (v1),
https://arxiv.org/abs/2607.13666. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2607_13666/README.md. -/

public import PaperLib.Analysis.EquiangularTightFrame.Fourier
public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2607_13666.LiftedProduct
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Matrix.Block

/-!
# Spectral Trace Framework for Lifted-Product and QC-GHP Tanner Graphs

This module formalizes the discrete Fourier transform, circulant diagonalization, DFT
block-diagonalization of QC-GHP parity-check matrices, the spectral trace formula, and the
generalized bicycle scalar specialization from `main.tex`
(`arXiv:2607.13666v1`), proved under standard Lean axioms. The `[[882, 24, d]]` QC-GHP spectral
and girth-$6$ analysis lives in `Papers.arxiv_2607_13666.GHP882Spectral`.

## Main declarations

- **DFT & circulant diagonalization (§2.4.1–2.4.2)**: `primRoot`, `isPrimitiveRoot_primRoot`,
  `isAbelianFourierMatrix_cyclicFourierMatrix_primRoot`, `dftZMod`, `idftZMod`,
  `idftZMod_dftZMod`, `parseval_dftZMod`, `unitaryFourierMatrix`,
  `unitaryFourierMatrix_mul_conjTranspose`, `conjTranspose_mul_unitaryFourierMatrix`,
  `unitaryFourierMatrix_conj_circulant`.
- **QC-GHP Fourier blocks & spectral trace (§4.1)**: `fourierEvalPoly`, `fourierEvalMat`,
  `qcGhpFourierBlock`, `qcGhpFourierGram`, `posSemidef_qcGhpFourierGram`,
  `isHermitian_qcGhpFourierGram`, `qcGhp_dft_blockDiagonal`, `qcGhp_gram_conj_eq_blockDiagonal`,
  `qcGhp_spectral_trace_complex`, `qcGhp_spectral_trace`, `qcGhp_spectral_trace_eigenvalues`,
  `qcGhp_spectral_trace_closedWalks`, `qcGhpFourierGram_eigenvalues₀_eq_add_norm_sq`.
- **Generalized bicycle specialization (§4.2.1)**: `gb_spectral_trace`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13666v1`):
- §2.4.1: `primRoot`, `dftZMod`, `idftZMod`, `parseval_dftZMod`.
- §2.4.2: `unitaryFourierMatrix`,
  `unitaryFourierMatrix_conj_circulant`.
- §4.1: `qcGhpFourierBlock`,
  `qcGhpFourierGram`, `qcGhp_dft_blockDiagonal`, `qcGhp_spectral_trace`,
  `qcGhp_spectral_trace_eigenvalues`, `qcGhp_spectral_trace_closedWalks`,
  `qcGhpFourierGram_eigenvalues₀_eq_add_norm_sq`.
- §4.2.1: `gb_spectral_trace`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_13666

open Finset SimpleGraph
open scoped Matrix ComplexOrder Kronecker

/-! ### 1. Discrete Fourier Transform on `ZMod ℓ` and Circulant Diagonalization (§2.4.1–2.4.2) -/

section DiscreteFourier

/-- Primitive `ℓ`-th root of unity `ω = exp(2πi / ℓ)`. -/
noncomputable def primRoot (ℓ : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))

theorem primRoot_def (ℓ : ℕ) :
    primRoot ℓ = Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ)) := by rfl

theorem isPrimitiveRoot_primRoot (ℓ : ℕ) [NeZero ℓ] : IsPrimitiveRoot (primRoot ℓ) ℓ := by
  rw [primRoot_def]
  exact Complex.isPrimitiveRoot_exp ℓ (NeZero.ne ℓ)

theorem isAbelianFourierMatrix_cyclicFourierMatrix_primRoot (ℓ : ℕ) [NeZero ℓ] :
    Matrix.IsAbelianFourierMatrix (Matrix.cyclicFourierMatrix ℓ (primRoot ℓ)) :=
  Matrix.isAbelianFourierMatrix_cyclicFourierMatrix (isPrimitiveRoot_primRoot ℓ)

@[simp] theorem norm_primRoot (ℓ : ℕ) [NeZero ℓ] : ‖primRoot ℓ‖ = 1 := by
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot ℓ
  have h1 := hF.norm_apply (1 : ZMod ℓ) (1 : ZMod ℓ)
  rw [Matrix.cyclicFourierMatrix_apply] at h1
  by_cases hℓ : ℓ = 1
  · subst hℓ
    rw [primRoot_def]
    simp [Complex.exp_two_pi_mul_I]
  · have : Fact (1 < ℓ) := ⟨by have := NeZero.pos ℓ; omega⟩
    have hv : (1 : ZMod ℓ).val = 1 := ZMod.val_one ℓ
    simpa [hv] using h1

private lemma primRoot_pow_mod (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    (primRoot ℓ) ^ (n % ℓ) = (primRoot ℓ) ^ n := by
  have hprim := isPrimitiveRoot_primRoot ℓ
  conv_rhs => rw [← Nat.mod_add_div n ℓ]
  rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]

theorem primRoot_pow_mul_zmod (ℓ : ℕ) [NeZero ℓ] (j k : ZMod ℓ) :
    (primRoot ℓ) ^ (j * k).val = (primRoot ℓ) ^ (j.val * k.val) := by
  rw [ZMod.val_mul, primRoot_pow_mod]

theorem primRoot_pow_add_zmod (ℓ : ℕ) [NeZero ℓ] (a b : ZMod ℓ) :
    (primRoot ℓ) ^ (a + b).val = (primRoot ℓ) ^ a.val * (primRoot ℓ) ^ b.val := by
  rw [ZMod.val_add, primRoot_pow_mod, pow_add]

theorem primRoot_zpow_eq_pow_intCast (ℓ : ℕ) [NeZero ℓ] (m : ℤ) :
    (primRoot ℓ) ^ m = (primRoot ℓ) ^ (m : ZMod ℓ).val := by
  have hprim := isPrimitiveRoot_primRoot ℓ
  have hne : primRoot ℓ ≠ 0 := hprim.ne_zero (NeZero.ne ℓ)
  have hdiv : (ℓ : ℤ) ∣ m - ((m : ZMod ℓ).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨q, hq⟩ := hdiv
  have hm : m = ((m : ZMod ℓ).val : ℤ) + (ℓ : ℤ) * q := by linarith
  conv_lhs => rw [hm]
  rw [zpow_add₀ hne, zpow_mul, zpow_natCast, zpow_natCast, hprim.pow_eq_one, one_zpow, mul_one]

theorem star_primRoot_pow (ℓ : ℕ) [NeZero ℓ] (j k : ZMod ℓ) :
    star ((primRoot ℓ) ^ (j.val * k.val)) = (primRoot ℓ) ^ (j.val * (-k).val) := by
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot ℓ
  simpa [Matrix.cyclicFourierMatrix_apply] using hF.star_apply_eq_neg_right j k

theorem sum_primRoot_mul_eq_ite (ℓ : ℕ) [NeZero ℓ] (d : ZMod ℓ) :
    ∑ j : ZMod ℓ, (primRoot ℓ) ^ (j.val * d.val) = if d = 0 then (ℓ : ℂ) else 0 := by
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot ℓ
  simpa [Matrix.cyclicFourierMatrix_apply, ZMod.card] using hF.sum_col_eq_ite d

/-- Discrete Fourier transform on `ZMod ℓ`:
`dftZMod f j = ∑ k : ZMod ℓ, f k * star ((primRoot ℓ) ^ (j.val * k.val))`. -/
noncomputable def dftZMod {ℓ : ℕ} [NeZero ℓ] (f : ZMod ℓ → ℂ) (j : ZMod ℓ) : ℂ :=
  ∑ k : ZMod ℓ, f k * star ((primRoot ℓ) ^ (j.val * k.val))

theorem dftZMod_apply {ℓ : ℕ} [NeZero ℓ] (f : ZMod ℓ → ℂ) (j : ZMod ℓ) :
    dftZMod f j = ∑ k : ZMod ℓ, f k * star ((primRoot ℓ) ^ (j.val * k.val)) := by rfl

/-- Inverse discrete Fourier transform on `ZMod ℓ`:
`idftZMod F k = (1 / ℓ) * ∑ j : ZMod ℓ, F j * (primRoot ℓ) ^ (j.val * k.val)`. -/
noncomputable def idftZMod {ℓ : ℕ} [NeZero ℓ] (F : ZMod ℓ → ℂ) (k : ZMod ℓ) : ℂ :=
  ((ℓ : ℂ)⁻¹) * ∑ j : ZMod ℓ, F j * (primRoot ℓ) ^ (j.val * k.val)

theorem idftZMod_apply {ℓ : ℕ} [NeZero ℓ] (F : ZMod ℓ → ℂ) (k : ZMod ℓ) :
    idftZMod F k = ((ℓ : ℂ)⁻¹) * ∑ j : ZMod ℓ, F j * (primRoot ℓ) ^ (j.val * k.val) := by rfl

/-- Fourier inversion `idftZMod (dftZMod f) = f` on `ZMod ℓ`. -/
theorem idftZMod_dftZMod {ℓ : ℕ} [NeZero ℓ] (f : ZMod ℓ → ℂ) :
    idftZMod (dftZMod f) = f := by
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot ℓ
  ext k
  rw [idftZMod_apply]
  simp_rw [dftZMod_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod ℓ,
      ∑ j : ZMod ℓ, f x * star ((primRoot ℓ) ^ (j.val * x.val)) * (primRoot ℓ) ^ (j.val * k.val) =
        f x * (if x = k then (ℓ : ℂ) else 0) := fun x ↦ by
    have hmul : ∀ j : ZMod ℓ,
        f x * star ((primRoot ℓ) ^ (j.val * x.val)) * (primRoot ℓ) ^ (j.val * k.val) =
          f x * (star (Matrix.cyclicFourierMatrix ℓ (primRoot ℓ) j x) *
            Matrix.cyclicFourierMatrix ℓ (primRoot ℓ) j k) := fun j ↦ by
      simp [Matrix.cyclicFourierMatrix_apply, mul_assoc]
    simp_rw [hmul, ← Finset.mul_sum]
    rw [hF.sum_star_col_mul x k, ZMod.card]
  simp_rw [hinner, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  field_simp [hℓ]

/-- Parseval identity on `ZMod ℓ`:
`∑ k : ZMod ℓ, ‖f k‖ ^ 2 = (1 / ℓ) * ∑ j : ZMod ℓ, ‖dftZMod f j‖ ^ 2`. -/
theorem parseval_dftZMod {ℓ : ℕ} [NeZero ℓ] (f : ZMod ℓ → ℂ) :
    ∑ k : ZMod ℓ, ‖f k‖ ^ 2 = ((ℓ : ℝ)⁻¹) * ∑ j : ZMod ℓ, ‖dftZMod f j‖ ^ 2 := by
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot ℓ
  have hcomplex : ((∑ j : ZMod ℓ, ‖dftZMod f j‖ ^ 2 : ℝ) : ℂ) =
      (ℓ : ℂ) * ((∑ k : ZMod ℓ, ‖f k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnorm, dftZMod_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    have hstep : ∀ k : ZMod ℓ,
        ∑ x : ZMod ℓ, ∑ j : ZMod ℓ,
            f k * star ((primRoot ℓ) ^ (j.val * k.val)) *
              (star (f x) * (primRoot ℓ) ^ (j.val * x.val)) =
          (ℓ : ℂ) * (f k * star (f k)) := fun k ↦ by
      have hre : ∀ x : ZMod ℓ,
          ∑ j : ZMod ℓ,
              f k * star ((primRoot ℓ) ^ (j.val * k.val)) *
                (star (f x) * (primRoot ℓ) ^ (j.val * x.val)) =
            f k * star (f x) * (if k = x then (ℓ : ℂ) else 0) := fun x ↦ by
        have hterm : ∀ j : ZMod ℓ,
            f k * star ((primRoot ℓ) ^ (j.val * k.val)) *
                (star (f x) * (primRoot ℓ) ^ (j.val * x.val)) =
              f k * star (f x) *
                (star (Matrix.cyclicFourierMatrix ℓ (primRoot ℓ) j k) *
                  Matrix.cyclicFourierMatrix ℓ (primRoot ℓ) j x) := fun j ↦ by
          simp only [Matrix.cyclicFourierMatrix_apply]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [hF.sum_star_col_mul k x, ZMod.card]
      simp_rw [hre, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hstep]
  have hreal : ∑ j : ZMod ℓ, ‖dftZMod f j‖ ^ 2 = (ℓ : ℝ) * ∑ k : ZMod ℓ, ‖f k‖ ^ 2 := by
    exact_mod_cast hcomplex
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [hreal]
  field_simp [hℓ]

/-- Unitary `ℓ × ℓ` DFT matrix `F_{j, k} = ω^{jk} / √ℓ` on `ZMod ℓ`. -/
noncomputable def unitaryFourierMatrix (ℓ : ℕ) : Matrix (ZMod ℓ) (ZMod ℓ) ℂ :=
  ((Real.sqrt ℓ : ℂ)⁻¹) • Matrix.cyclicFourierMatrix ℓ (primRoot ℓ)

theorem unitaryFourierMatrix_def (ℓ : ℕ) :
    unitaryFourierMatrix ℓ =
      ((Real.sqrt ℓ : ℂ)⁻¹) • Matrix.cyclicFourierMatrix ℓ (primRoot ℓ) := by rfl

theorem unitaryFourierMatrix_apply (ℓ : ℕ) (j k : ZMod ℓ) :
    unitaryFourierMatrix ℓ j k =
      ((Real.sqrt ℓ : ℂ)⁻¹) * (primRoot ℓ) ^ (j.val * k.val) := by
  simp [unitaryFourierMatrix_def, Matrix.cyclicFourierMatrix_apply]

theorem unitaryFourierMatrix_mul_conjTranspose (ℓ : ℕ) [NeZero ℓ] :
    unitaryFourierMatrix ℓ * (unitaryFourierMatrix ℓ)ᴴ = 1 := by
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot ℓ
  rw [unitaryFourierMatrix_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hF.mul_conjTranspose, smul_smul, ZMod.card]
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hsq : ((Real.sqrt ℓ : ℂ)⁻¹ * star ((Real.sqrt ℓ : ℂ)⁻¹)) * (ℓ : ℂ) = 1 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hmul : (Real.sqrt ℓ : ℂ) ^ 2 = (ℓ : ℂ) := by
      exact_mod_cast Real.sq_sqrt hℓ.le
    have hne : (Real.sqrt ℓ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hℓ)
    field_simp [hne]
    exact hmul.symm
  rw [hsq, one_smul]

theorem conjTranspose_mul_unitaryFourierMatrix (ℓ : ℕ) [NeZero ℓ] :
    (unitaryFourierMatrix ℓ)ᴴ * unitaryFourierMatrix ℓ = 1 := by
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot ℓ
  rw [unitaryFourierMatrix_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hF.conjTranspose_mul, smul_smul, ZMod.card]
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hsq : (star ((Real.sqrt ℓ : ℂ)⁻¹) * (Real.sqrt ℓ : ℂ)⁻¹) * (ℓ : ℂ) = 1 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hmul : (Real.sqrt ℓ : ℂ) ^ 2 = (ℓ : ℂ) := by
      exact_mod_cast Real.sq_sqrt hℓ.le
    have hne : (Real.sqrt ℓ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hℓ)
    field_simp [hne]
    exact hmul.symm
  rw [hsq, one_smul]

/-- Unitary circulant diagonalization over `ZMod ℓ`:
`F * Matrix.circulant c * Fᴴ = Matrix.diagonal (fun j ↦ ∑ s, c s * ω^{j s})`. -/
theorem unitaryFourierMatrix_conj_circulant {ℓ : ℕ} [NeZero ℓ] (c : ZMod ℓ → ℂ) :
    unitaryFourierMatrix ℓ * Matrix.circulant c * (unitaryFourierMatrix ℓ)ᴴ =
      Matrix.diagonal (fun j : ZMod ℓ ↦ ∑ s : ZMod ℓ, c s * (primRoot ℓ) ^ (j.val * s.val)) := by
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot ℓ
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hne : (Real.sqrt ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hℓ)
  have hmul : (Real.sqrt ℓ : ℂ) ^ 2 = (ℓ : ℂ) := by
    exact_mod_cast Real.sq_sqrt hℓ.le
  ext j k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.mul_apply, unitaryFourierMatrix_apply, Matrix.circulant_apply,
    Matrix.conjTranspose_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hinner : ∀ x : ZMod ℓ,
      (∑ y : ZMod ℓ, ((Real.sqrt ℓ : ℂ)⁻¹ * (primRoot ℓ) ^ (j.val * y.val)) * c (y - x)) =
        ((Real.sqrt ℓ : ℂ)⁻¹) * (primRoot ℓ) ^ (j.val * x.val) *
          ∑ s : ZMod ℓ, c s * (primRoot ℓ) ^ (j.val * s.val) := fun x ↦ by
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.addRight x)
      (fun y ↦ ((Real.sqrt ℓ : ℂ)⁻¹ * (primRoot ℓ) ^ (j.val * y.val)) * c (y - x))).symm.trans ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ((Real.sqrt ℓ : ℂ)⁻¹ * (primRoot ℓ) ^ (j.val * (s + x).val)) * c (s + x - x) =
      (Real.sqrt ℓ : ℂ)⁻¹ * (primRoot ℓ) ^ (j.val * x.val) * (c s * (primRoot ℓ) ^ (j.val * s.val))
    rw [add_sub_cancel_right]
    have hadd : (primRoot ℓ) ^ (j.val * (s + x).val) =
        (primRoot ℓ) ^ (j.val * s.val) * (primRoot ℓ) ^ (j.val * x.val) := by
      simpa [Matrix.cyclicFourierMatrix_apply] using hF.map_add_right j s x
    rw [hadd]; ring
  simp_rw [hinner]
  have hfactor : ∀ x : ZMod ℓ,
      ((Real.sqrt ℓ : ℂ)⁻¹ * (primRoot ℓ) ^ (j.val * x.val) *
          ∑ s : ZMod ℓ, c s * (primRoot ℓ) ^ (j.val * s.val)) *
        ((Real.sqrt ℓ : ℂ)⁻¹ * (starRingEnd ℂ) ((primRoot ℓ) ^ (k.val * x.val))) =
      (((Real.sqrt ℓ : ℂ)⁻¹ * (Real.sqrt ℓ : ℂ)⁻¹) *
          ∑ s : ZMod ℓ, c s * (primRoot ℓ) ^ (j.val * s.val)) *
        (Matrix.cyclicFourierMatrix ℓ (primRoot ℓ) j x *
          star (Matrix.cyclicFourierMatrix ℓ (primRoot ℓ) k x)) := fun x ↦ by
    simp only [Matrix.cyclicFourierMatrix_apply, Complex.star_def]; ring
  rw [Finset.sum_congr rfl fun x _ ↦ hfactor x, ← Finset.mul_sum, hF.sum_mul_star_row j k,
    ZMod.card]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hinv : ((Real.sqrt ℓ : ℂ)⁻¹ * (Real.sqrt ℓ : ℂ)⁻¹) * (ℓ : ℂ) = 1 := by
      field_simp [hne]; exact hmul.symm
    calc
      ((Real.sqrt ℓ : ℂ)⁻¹ * (Real.sqrt ℓ : ℂ)⁻¹ *
          ∑ s : ZMod ℓ, c s * (primRoot ℓ) ^ (j.val * s.val)) * (ℓ : ℂ)
          = (((Real.sqrt ℓ : ℂ)⁻¹ * (Real.sqrt ℓ : ℂ)⁻¹) * (ℓ : ℂ)) *
              ∑ s : ZMod ℓ, c s * (primRoot ℓ) ^ (j.val * s.val) := by ring
      _ = ∑ s : ZMod ℓ, c s * (primRoot ℓ) ^ (j.val * s.val) := by rw [hinv, one_mul]
  · simp only [hjk, ↓reduceIte, mul_zero]

end DiscreteFourier

/-! ### 2. QC-GHP Fourier Blocks and Spectral Trace Formula -/

section SpectralTrace

/-- Fourier evaluation `p(ω^j) = ∑ s : ZMod ℓ, zmodTwoToReal (p.coeff s) * ω^{j s}` of a binary
group-algebra polynomial `p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)`. -/
noncomputable def fourierEvalPoly {ℓ : ℕ} [NeZero ℓ]
    (p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) : ℂ :=
  ∑ s : ZMod ℓ, (zmodTwoToReal (p.coeff s) : ℂ) * (primRoot ℓ) ^ (j.val * s.val)

theorem fourierEvalPoly_def {ℓ : ℕ} [NeZero ℓ]
    (p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    fourierEvalPoly p j =
      ∑ s : ZMod ℓ, (zmodTwoToReal (p.coeff s) : ℂ) * (primRoot ℓ) ^ (j.val * s.val) := by rfl

theorem fourierEvalPoly_gbPoly {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) (j : ZMod ℓ) :
    fourierEvalPoly (gbPoly S) j = ∑ s ∈ S, (primRoot ℓ) ^ (j.val * s.val) := by
  rw [fourierEvalPoly_def]
  have hterm : ∀ s : ZMod ℓ,
      (zmodTwoToReal ((gbPoly S).coeff s) : ℂ) * (primRoot ℓ) ^ (j.val * s.val) =
        if s ∈ S then (primRoot ℓ) ^ (j.val * s.val) else 0 := fun s ↦ by
    rw [gbPoly_coeff]
    by_cases hs : s ∈ S <;> simp [hs, zmodTwoToReal_def]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem fourierEvalPoly_single_one {ℓ : ℕ} [NeZero ℓ] (a : ZMod ℓ) (j : ZMod ℓ) :
    fourierEvalPoly (AddMonoidAlgebra.single a (1 : ZMod 2)) j =
      (primRoot ℓ) ^ (j.val * a.val) := by
  rw [fourierEvalPoly_def, Finset.sum_eq_single a]
  · simp [AddMonoidAlgebra.coeff_single, zmodTwoToReal_def]
  · intro s _ hsa
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hsa]
    simp [zmodTwoToReal_def]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ a))

theorem fourierEvalPoly_zero {ℓ : ℕ} [NeZero ℓ] (j : ZMod ℓ) :
    fourierEvalPoly (0 : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) j = 0 := by
  simp [fourierEvalPoly_def, zmodTwoToReal_def]

theorem fourierEvalPoly_involution {ℓ : ℕ} [NeZero ℓ]
    (p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    fourierEvalPoly (groupRingInvolution p) j = star (fourierEvalPoly p j) := by
  rw [fourierEvalPoly_def, fourierEvalPoly_def, star_sum]
  refine (Equiv.sum_comp (Equiv.neg (ZMod ℓ))
    (fun s ↦ (zmodTwoToReal ((groupRingInvolution p).coeff s) : ℂ) *
      (primRoot ℓ) ^ (j.val * s.val))).symm.trans ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Equiv.neg_apply, groupRingInvolution_coeff, neg_neg, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, star_primRoot_pow, mul_comm]

theorem unitaryFourierMatrix_conj_circulantLift {ℓ : ℕ} [NeZero ℓ]
    (p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    unitaryFourierMatrix ℓ * (toRealMatrix (circulantLift p)).map Complex.ofReal *
        (unitaryFourierMatrix ℓ)ᴴ =
      Matrix.diagonal (fourierEvalPoly p) := by
  have hcirc : (toRealMatrix (circulantLift p)).map Complex.ofReal =
      Matrix.circulant (fun s : ZMod ℓ ↦ (zmodTwoToReal (p.coeff s) : ℂ)) := by
    ext g h
    simp [Matrix.map_apply, toRealMatrix_apply, circulantLift_apply, Matrix.circulant_apply]
  rw [hcirc, unitaryFourierMatrix_conj_circulant]
  congr 1

theorem unitaryFourierMatrix_conj_circulantLift_transpose {ℓ : ℕ} [NeZero ℓ]
    (p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    unitaryFourierMatrix ℓ * (toRealMatrix (circulantLift p)ᵀ).map Complex.ofReal *
        (unitaryFourierMatrix ℓ)ᴴ =
      Matrix.diagonal (fun j ↦ star (fourierEvalPoly p j)) := by
  have htr : (circulantLift p)ᵀ = circulantLift (groupRingInvolution p) := by
    ext g h
    simp [circulantLift_apply, groupRingInvolution_coeff, neg_sub]
  rw [htr, unitaryFourierMatrix_conj_circulantLift]
  congr 1; funext j
  exact fourierEvalPoly_involution p j

/-- Fourier-evaluated base matrix `A(ω^j) : Matrix (Fin r₁) (Fin n₁) ℂ`. -/
noncomputable def fourierEvalMat {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))) (j : ZMod ℓ) :
    Matrix (Fin r₁) (Fin n₁) ℂ :=
  Matrix.of fun r c ↦ fourierEvalPoly (H₁ r c) j

theorem fourierEvalMat_apply {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (j : ZMod ℓ) (r : Fin r₁) (c : Fin n₁) :
    fourierEvalMat H₁ j r c = fourierEvalPoly (H₁ r c) j := by rfl

/-- Frequency-`j` Fourier block `Ĥ_X^{(j)} = [A(ω^j) | conj(b(ω^j)) · I_{r₁}]`. -/
noncomputable def qcGhpFourierBlock {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    Matrix (Fin r₁) (Fin n₁ ⊕ Fin r₁) ℂ :=
  Matrix.fromCols (fourierEvalMat H₁ j)
    (star (fourierEvalPoly b j) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ))

theorem qcGhpFourierBlock_def {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    qcGhpFourierBlock H₁ b j =
      Matrix.fromCols (fourierEvalMat H₁ j)
        (star (fourierEvalPoly b j) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ)) := by rfl

/-- Frequency-`j` Hermitian Gram matrix `M_j = A(ω^j) A(ω^j)ᴴ + |b(ω^j)|² I_{r₁}`. -/
noncomputable def qcGhpFourierGram {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    Matrix (Fin r₁) (Fin r₁) ℂ :=
  fourierEvalMat H₁ j * (fourierEvalMat H₁ j)ᴴ +
    ((‖fourierEvalPoly b j‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ)

theorem qcGhpFourierGram_def {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    qcGhpFourierGram H₁ b j =
      fourierEvalMat H₁ j * (fourierEvalMat H₁ j)ᴴ +
        ((‖fourierEvalPoly b j‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ) := by rfl

theorem qcGhpFourierBlock_mul_conjTranspose {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    qcGhpFourierBlock H₁ b j * (qcGhpFourierBlock H₁ b j)ᴴ = qcGhpFourierGram H₁ b j := by
  ext r c
  rw [qcGhpFourierBlock_def, qcGhpFourierGram_def, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.add_apply, Matrix.mul_apply]
  have h1 : (∑ k : Fin n₁,
        (Matrix.fromCols (fourierEvalMat H₁ j)
          (star (fourierEvalPoly b j) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ))) r (.inl k) *
        (Matrix.fromCols (fourierEvalMat H₁ j)
          (star (fourierEvalPoly b j) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ)))ᴴ (.inl k) c) =
      ∑ k : Fin n₁, fourierEvalMat H₁ j r k * (fourierEvalMat H₁ j)ᴴ k c := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.conjTranspose_apply]
  have h2 : (∑ k : Fin r₁,
        (Matrix.fromCols (fourierEvalMat H₁ j)
          (star (fourierEvalPoly b j) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ))) r (.inr k) *
        (Matrix.fromCols (fourierEvalMat H₁ j)
          (star (fourierEvalPoly b j) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ)))ᴴ (.inr k) c) =
      (((‖fourierEvalPoly b j‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ)) r c := by
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.fromCols_apply_inr, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, star_mul', star_star]
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.one_apply_eq, mul_one, star_one]
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      · simp [hrc, Matrix.one_apply_ne (Ne.symm hrc)]
    · intro k _ hkr
      simp [Matrix.fromCols_apply_inr, Ne.symm hkr]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ r))
  rw [h1, h2]

/-- Each Fourier Gram matrix `M_j` is positive semidefinite. -/
theorem posSemidef_qcGhpFourierGram {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    (qcGhpFourierGram H₁ b j).PosSemidef := by
  rw [← qcGhpFourierBlock_mul_conjTranspose]
  have h := Matrix.posSemidef_conjTranspose_mul_self (qcGhpFourierBlock H₁ b j)ᴴ
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- Each Fourier Gram matrix `M_j` is Hermitian. -/
theorem isHermitian_qcGhpFourierGram {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) :
    (qcGhpFourierGram H₁ b j).IsHermitian :=
  (posSemidef_qcGhpFourierGram H₁ b j).isHermitian

/-- Left unitary DFT matrix `U_L = I_{r₁} ⊗ F_ℓ`. -/
noncomputable def qcGhpLeftUnitary (r₁ ℓ : ℕ) :
    Matrix (Fin r₁ × ZMod ℓ) (Fin r₁ × ZMod ℓ) ℂ :=
  (1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ unitaryFourierMatrix ℓ

theorem qcGhpLeftUnitary_def (r₁ ℓ : ℕ) :
    qcGhpLeftUnitary r₁ ℓ = (1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ unitaryFourierMatrix ℓ := by rfl

/-- Right unitary DFT matrix `U_R = diag(I_{n₁} ⊗ F_ℓᴴ, I_{r₁} ⊗ F_ℓᴴ)`. -/
noncomputable def qcGhpRightUnitary (r₁ n₁ ℓ : ℕ) :
    Matrix ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ))
      ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) ℂ :=
  Matrix.fromBlocks ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) ⊗ₖ (unitaryFourierMatrix ℓ)ᴴ) 0
    0 ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ (unitaryFourierMatrix ℓ)ᴴ)

theorem qcGhpRightUnitary_def (r₁ n₁ ℓ : ℕ) :
    qcGhpRightUnitary r₁ n₁ ℓ =
      Matrix.fromBlocks ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) ⊗ₖ (unitaryFourierMatrix ℓ)ᴴ) 0
        0 ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ (unitaryFourierMatrix ℓ)ᴴ) := by rfl

private lemma conjTranspose_kronecker_complex {α β γ δ : Type*}
    (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

theorem qcGhpLeftUnitary_mul_conjTranspose (r₁ ℓ : ℕ) [NeZero ℓ] :
    qcGhpLeftUnitary r₁ ℓ * (qcGhpLeftUnitary r₁ ℓ)ᴴ = 1 := by
  rw [qcGhpLeftUnitary_def, conjTranspose_kronecker_complex, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, mul_one, unitaryFourierMatrix_mul_conjTranspose,
    Matrix.one_kronecker_one]

theorem conjTranspose_mul_qcGhpLeftUnitary (r₁ ℓ : ℕ) [NeZero ℓ] :
    (qcGhpLeftUnitary r₁ ℓ)ᴴ * qcGhpLeftUnitary r₁ ℓ = 1 := by
  rw [qcGhpLeftUnitary_def, conjTranspose_kronecker_complex, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, mul_one, conjTranspose_mul_unitaryFourierMatrix,
    Matrix.one_kronecker_one]

theorem qcGhpRightUnitary_mul_conjTranspose (r₁ n₁ ℓ : ℕ) [NeZero ℓ] :
    qcGhpRightUnitary r₁ n₁ ℓ * (qcGhpRightUnitary r₁ n₁ ℓ)ᴴ = 1 := by
  rw [qcGhpRightUnitary_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [conjTranspose_kronecker_complex, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
    conjTranspose_mul_unitaryFourierMatrix, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.fromBlocks_one]

/-- Frequency-first column reindexing equivalence
`((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) ≃ ((Fin n₁ ⊕ Fin r₁) × ZMod ℓ)`. -/
def qcGhpColPermEquiv (r₁ n₁ ℓ : ℕ) :
    ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) ≃ (Fin n₁ ⊕ Fin r₁) × ZMod ℓ :=
  (Equiv.sumProdDistrib (Fin n₁) (Fin r₁) (ZMod ℓ)).symm

/-- DFT block-diagonalization of `H_X`:
conjugating the real lifted matrix `H_X` on the left by `U_L = I_{r₁} ⊗ F_ℓ` and on the right by
`U_R = diag(I_{n₁} ⊗ F_ℓᴴ, I_{r₁} ⊗ F_ℓᴴ)` and reindexing columns by `qcGhpColPermEquiv` yields
the frequency-indexed block-diagonal matrix `⨁_j Ĥ_X^{(j)}`. -/
theorem qcGhp_dft_blockDiagonal {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    (qcGhpLeftUnitary r₁ ℓ * (toRealMatrix (qcGhpHX H₁ b)).map Complex.ofReal *
        qcGhpRightUnitary r₁ n₁ ℓ).submatrix id (qcGhpColPermEquiv r₁ n₁ ℓ).symm =
      Matrix.of fun (ig : Fin r₁ × ZMod ℓ) (xh : (Fin n₁ ⊕ Fin r₁) × ZMod ℓ) ↦
        if ig.2 = xh.2 then qcGhpFourierBlock H₁ b ig.2 ig.1 xh.1 else 0 := by
  ext ⟨i, j⟩ ⟨x, k⟩
  rw [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  have hmap : (toRealMatrix (qcGhpHX H₁ b)).map Complex.ofReal =
      Matrix.fromCols ((toRealMatrix (binaryLift H₁)).map Complex.ofReal)
        ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ
          (toRealMatrix (circulantLift b)ᵀ).map Complex.ofReal) := by
    ext ⟨a, g⟩ (⟨c, h⟩ | ⟨c, h⟩)
    · simp [qcGhpHX_def, toRealMatrix_apply]
    · simp only [qcGhpHX_def, Matrix.map_apply, toRealMatrix_apply, Matrix.fromCols_apply_inr,
        Matrix.kroneckerMap_apply]
      by_cases hac : a = c
      · subst hac; simp
      · simp [hac, zmodTwoToReal_def]
  have hprod : qcGhpLeftUnitary r₁ ℓ * (toRealMatrix (qcGhpHX H₁ b)).map Complex.ofReal *
      qcGhpRightUnitary r₁ n₁ ℓ =
    Matrix.fromCols
      (qcGhpLeftUnitary r₁ ℓ * (toRealMatrix (binaryLift H₁)).map Complex.ofReal *
        ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) ⊗ₖ (unitaryFourierMatrix ℓ)ᴴ))
      (qcGhpLeftUnitary r₁ ℓ *
        ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ
          (toRealMatrix (circulantLift b)ᵀ).map Complex.ofReal) *
        ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ (unitaryFourierMatrix ℓ)ᴴ)) := by
    rw [hmap, qcGhpRightUnitary_def, Matrix.mul_fromCols]
    ext a (c | c) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hprod]
  rcases x with c | c
  · change (qcGhpLeftUnitary r₁ ℓ * (toRealMatrix (binaryLift H₁)).map Complex.ofReal *
        ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) ⊗ₖ (unitaryFourierMatrix ℓ)ᴴ)) (i, j) (c, k) =
      if j = k then fourierEvalPoly (H₁ i c) j else 0
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type, qcGhpLeftUnitary_def,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      have hrow : ∀ h : ZMod ℓ,
          (∑ i' : Fin r₁, ∑ g : ZMod ℓ,
            ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) i i' * unitaryFourierMatrix ℓ j g) *
              (toRealMatrix (binaryLift H₁)).map Complex.ofReal (i', g) (c, h)) =
          ∑ g : ZMod ℓ, unitaryFourierMatrix ℓ j g *
            (toRealMatrix (circulantLift (H₁ i c))).map Complex.ofReal g h := fun h ↦ by
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun g _ ↦ ?_
          simp [toRealMatrix_apply, binaryLift_apply, circulantLift_apply]
        · intro i' _ hi'; exact Finset.sum_eq_zero fun g _ ↦ by simp [Ne.symm hi']
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp_rw [hrow]
      have hmat : (∑ h : ZMod ℓ,
          (∑ g : ZMod ℓ, unitaryFourierMatrix ℓ j g *
            (toRealMatrix (circulantLift (H₁ i c))).map Complex.ofReal g h) *
            (unitaryFourierMatrix ℓ)ᴴ h k) =
          (unitaryFourierMatrix ℓ * (toRealMatrix (circulantLift (H₁ i c))).map Complex.ofReal *
            (unitaryFourierMatrix ℓ)ᴴ) j k := by
        simp [Matrix.mul_apply]
      rw [hmat, unitaryFourierMatrix_conj_circulantLift, Matrix.diagonal_apply]
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun h _ ↦ by simp [Matrix.kroneckerMap_apply, hc']
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  · change (qcGhpLeftUnitary r₁ ℓ *
        ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ
          (toRealMatrix (circulantLift b)ᵀ).map Complex.ofReal) *
        ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ (unitaryFourierMatrix ℓ)ᴴ)) (i, j) (c, k) =
      if j = k then (star (fourierEvalPoly b j) • (1 : Matrix (Fin r₁) (Fin r₁) ℂ)) i c else 0
    rw [qcGhpLeftUnitary_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
      mul_one, unitaryFourierMatrix_conj_circulantLift_transpose, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm]
    · simp [hjk]

/-- Unitary conjugation identity for `H_X H_Xᵀ`:
`U_L * (H_X H_Xᵀ) * U_Lᴴ = Matrix.blockDiagonal (qcGhpFourierGram H₁ b)`. -/
theorem qcGhp_gram_conj_eq_blockDiagonal {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    qcGhpLeftUnitary r₁ ℓ *
        ((toRealMatrix (qcGhpHX H₁ b) * (toRealMatrix (qcGhpHX H₁ b))ᵀ).map Complex.ofReal) *
        (qcGhpLeftUnitary r₁ ℓ)ᴴ =
      Matrix.blockDiagonal (qcGhpFourierGram H₁ b) := by
  let HC : Matrix (Fin r₁ × ZMod ℓ) ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) ℂ :=
    (toRealMatrix (qcGhpHX H₁ b)).map Complex.ofReal
  have hHC : ((toRealMatrix (qcGhpHX H₁ b) * (toRealMatrix (qcGhpHX H₁ b))ᵀ).map Complex.ofReal) =
      HC * HCᴴ := by
    ext a c
    simp only [HC, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def,
      Complex.conj_ofReal]
  have hU : qcGhpLeftUnitary r₁ ℓ * (HC * HCᴴ) * (qcGhpLeftUnitary r₁ ℓ)ᴴ =
      (qcGhpLeftUnitary r₁ ℓ * HC * qcGhpRightUnitary r₁ n₁ ℓ) *
        (qcGhpLeftUnitary r₁ ℓ * HC * qcGhpRightUnitary r₁ n₁ ℓ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      qcGhpLeftUnitary r₁ ℓ * (HC * HCᴴ) * (qcGhpLeftUnitary r₁ ℓ)ᴴ
          = qcGhpLeftUnitary r₁ ℓ * HC *
              (qcGhpRightUnitary r₁ n₁ ℓ * (qcGhpRightUnitary r₁ n₁ ℓ)ᴴ) *
              HCᴴ * (qcGhpLeftUnitary r₁ ℓ)ᴴ := by
            rw [qcGhpRightUnitary_mul_conjTranspose, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (qcGhpLeftUnitary r₁ ℓ * HC * qcGhpRightUnitary r₁ n₁ ℓ) *
            ((qcGhpRightUnitary r₁ n₁ ℓ)ᴴ * (HCᴴ * (qcGhpLeftUnitary r₁ ℓ)ᴴ)) := by
            simp only [Matrix.mul_assoc]
  rw [hHC, hU]
  let P := (qcGhpLeftUnitary r₁ ℓ * HC * qcGhpRightUnitary r₁ n₁ ℓ).submatrix id
    (qcGhpColPermEquiv r₁ n₁ ℓ).symm
  have hPP : (qcGhpLeftUnitary r₁ ℓ * HC * qcGhpRightUnitary r₁ n₁ ℓ) *
      (qcGhpLeftUnitary r₁ ℓ * HC * qcGhpRightUnitary r₁ n₁ ℓ)ᴴ = P * Pᴴ := by
    ext a c
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact (Equiv.sum_comp (qcGhpColPermEquiv r₁ n₁ ℓ).symm _).symm
  rw [hPP]
  have hPeq : P = Matrix.of fun (ig : Fin r₁ × ZMod ℓ) (xh : (Fin n₁ ⊕ Fin r₁) × ZMod ℓ) ↦
      if ig.2 = xh.2 then qcGhpFourierBlock H₁ b ig.2 ig.1 xh.1 else 0 :=
    qcGhp_dft_blockDiagonal H₁ b
  rw [hPeq]
  ext ⟨i, j⟩ ⟨i', k⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, ← qcGhpFourierBlock_mul_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  · intro m _ hmj
    exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hmj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Complex spectral trace formula for QC-GHP codes: for every `k : ℕ`,
`tr((H_X H_Xᵀ)^k) = ∑ j : ZMod ℓ, tr(M_j^k)` in `ℂ`. -/
theorem qcGhp_spectral_trace_complex {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (k : ℕ) :
    (((toRealMatrix (qcGhpHX H₁ b) * (toRealMatrix (qcGhpHX H₁ b))ᵀ) ^ k).trace : ℂ) =
      ∑ j : ZMod ℓ, (qcGhpFourierGram H₁ b j ^ k).trace := by
  let G := toRealMatrix (qcGhpHX H₁ b) * (toRealMatrix (qcGhpHX H₁ b))ᵀ
  let GC := G.map Complex.ofReal
  have hpow : (G ^ k).map Complex.ofReal = GC ^ k := by
    induction k with
    | zero =>
      ext a c; by_cases h : a = c <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext a c
      simp [GC, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have htr_cast : ((G ^ k).trace : ℂ) = (GC ^ k).trace := by
    rw [← hpow, Matrix.trace, Matrix.trace, Complex.ofReal_sum]
    rfl
  rw [htr_cast]
  have hconj_pow : ∀ m : ℕ,
      qcGhpLeftUnitary r₁ ℓ * GC ^ m * (qcGhpLeftUnitary r₁ ℓ)ᴴ =
        Matrix.blockDiagonal (qcGhpFourierGram H₁ b) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, qcGhpLeftUnitary_mul_conjTranspose]
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc
        qcGhpLeftUnitary r₁ ℓ * (GC ^ m * GC) * (qcGhpLeftUnitary r₁ ℓ)ᴴ
            = (qcGhpLeftUnitary r₁ ℓ * GC ^ m) *
                ((qcGhpLeftUnitary r₁ ℓ)ᴴ * qcGhpLeftUnitary r₁ ℓ) *
                (GC * (qcGhpLeftUnitary r₁ ℓ)ᴴ) := by
              rw [conjTranspose_mul_qcGhpLeftUnitary, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = (qcGhpLeftUnitary r₁ ℓ * GC ^ m * (qcGhpLeftUnitary r₁ ℓ)ᴴ) *
              (qcGhpLeftUnitary r₁ ℓ * GC * (qcGhpLeftUnitary r₁ ℓ)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = (qcGhpLeftUnitary r₁ ℓ * GC ^ m * (qcGhpLeftUnitary r₁ ℓ)ᴴ) *
              Matrix.blockDiagonal (qcGhpFourierGram H₁ b) := by
              rw [qcGhp_gram_conj_eq_blockDiagonal]
  calc
    (GC ^ k).trace = ((qcGhpLeftUnitary r₁ ℓ)ᴴ * (qcGhpLeftUnitary r₁ ℓ * GC ^ k)).trace := by
      rw [← Matrix.mul_assoc, conjTranspose_mul_qcGhpLeftUnitary, Matrix.one_mul]
    _ = (qcGhpLeftUnitary r₁ ℓ * GC ^ k * (qcGhpLeftUnitary r₁ ℓ)ᴴ).trace := by
      rw [Matrix.trace_mul_comm]
    _ = (Matrix.blockDiagonal (qcGhpFourierGram H₁ b) ^ k).trace := by
      rw [hconj_pow k]
    _ = (Matrix.blockDiagonal (fun j ↦ qcGhpFourierGram H₁ b j ^ k)).trace := by
      rw [← Matrix.blockDiagonal_pow]; rfl
    _ = ∑ j : ZMod ℓ, (qcGhpFourierGram H₁ b j ^ k).trace := by
      rw [Matrix.trace_blockDiagonal]

/-- Eigenvalue form of the spectral trace formula for QC-GHP codes:
`tr((H_X H_Xᵀ)^k) = ∑ j : ZMod ℓ, ∑ i, λ_i(M_j)^k` with `λ_i(M_j) ≥ 0`. -/
theorem qcGhp_spectral_trace_eigenvalues {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (k : ℕ) :
    ((toRealMatrix (qcGhpHX H₁ b) * (toRealMatrix (qcGhpHX H₁ b))ᵀ) ^ k).trace =
      ∑ j : ZMod ℓ, ∑ i : Fin (Fintype.card (Fin r₁)),
        ((isHermitian_qcGhpFourierGram H₁ b j).eigenvalues₀ i) ^ k := by
  have hc := qcGhp_spectral_trace_complex H₁ b k
  have hrhs : ∀ j : ZMod ℓ,
      (qcGhpFourierGram H₁ b j ^ k).trace =
        ((∑ i : Fin (Fintype.card (Fin r₁)),
          ((isHermitian_qcGhpFourierGram H₁ b j).eigenvalues₀ i) ^ k : ℝ) : ℂ) := fun j ↦ by
    rw [(isHermitian_qcGhpFourierGram H₁ b j).trace_pow_eq_sum_eigenvalues_pow k,
      Complex.ofReal_sum]
    refine (Equiv.sum_comp
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r₁))))
      (fun i : Fin r₁ ↦
        ((isHermitian_qcGhpFourierGram H₁ b j).eigenvalues i : ℂ) ^ k)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, Complex.ofReal_pow]
  simp_rw [hrhs, ← Complex.ofReal_sum] at hc
  exact Complex.ofReal_injective hc

/-- Real trace form of the spectral trace formula for QC-GHP codes:
`tr((H_X H_Xᵀ)^k) = ∑ j, Re(tr(M_j^k))`. -/
theorem qcGhp_spectral_trace {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (k : ℕ) :
    ((toRealMatrix (qcGhpHX H₁ b) * (toRealMatrix (qcGhpHX H₁ b))ᵀ) ^ k).trace =
      ∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ k).trace) := by
  have hc := congrArg RCLike.re (qcGhp_spectral_trace_complex H₁ b k)
  simpa [map_sum] using hc

/-- Check-rooted closed-walk count formula for QC-GHP Tanner graphs:
the number of closed walks of length `2k` in `tannerGraph (qcGhpHX H₁ b)` starting at check nodes
equals `∑ j, ∑ i, λ_i(M_j)^k`. -/
theorem qcGhp_spectral_trace_closedWalks {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (k : ℕ) :
    ((∑ c : Fin r₁ × ZMod ℓ,
        Fintype.card {w : (tannerGraph (qcGhpHX H₁ b)).Walk (.inr c) (.inr c) //
          w.length = 2 * k} : ℕ) : ℝ) =
      ∑ j : ZMod ℓ, ∑ i : Fin (Fintype.card (Fin r₁)),
        ((isHermitian_qcGhpFourierGram H₁ b j).eigenvalues₀ i) ^ k := by
  rw [← qcGhp_spectral_trace_eigenvalues H₁ b k]
  let H := qcGhpHX H₁ b
  have htr := trace_bipartite_mul_transpose_pow_eq_card_closedWalks (ofBiadjMatrix H)
    (isBipartiteWith_ofBiadjMatrix H) ℝ k
  rw [bipartiteBiadjMatrix_ofBiadjMatrix_real H] at htr
  rw [htr]
  norm_cast
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let iso := tannerGraphIsoOfBiadjMatrix H
  have hiso : iso (.inr c) = .inl c := by simp [iso]
  have hiso_symm : iso.symm (.inl c) = .inr c := by simp [iso]
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨(w.map iso.toHom).copy hiso hiso, by simp [hw]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨(w.map iso.symm.toHom).copy hiso_symm hiso_symm, by simp [hw]⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
        apply SimpleGraph.Walk.ext_support
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
          SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.map_map]
        simp)
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
        apply SimpleGraph.Walk.ext_support
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
          SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.map_map]
        simp) }

/-- Scalar-shift eigenvalue identity for `M_j`:
the eigenvalues of `M_j` are those of `A(ω^j) A(ω^j)ᴴ` shifted uniformly by `|b(ω^j)|²`. -/
theorem qcGhpFourierGram_eigenvalues₀_eq_add_norm_sq {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : ZMod ℓ) (i : Fin (Fintype.card (Fin r₁))) :
    (isHermitian_qcGhpFourierGram H₁ b j).eigenvalues₀ i =
      (Matrix.isHermitian_mul_conjTranspose_self (fourierEvalMat H₁ j)).eigenvalues₀ i +
        ‖fourierEvalPoly b j‖ ^ 2 := by
  have hshift :=
    (Matrix.isHermitian_mul_conjTranspose_self (fourierEvalMat H₁ j)).eigenvalues₀_add_smul_one
      (‖fourierEvalPoly b j‖ ^ 2) i
  have hcongr : (isHermitian_qcGhpFourierGram H₁ b j).eigenvalues₀ =
      ((Matrix.isHermitian_mul_conjTranspose_self (fourierEvalMat H₁ j)).add_smul_one
        (‖fourierEvalPoly b j‖ ^ 2)).eigenvalues₀ := by
    congr 1
  rw [hcongr, hshift]

end SpectralTrace

/-! ### 3. Generalised Bicycle Scalar Specialization -/

section GBTrace

/-- Scalar spectral trace formula for generalized bicycle codes: for `S_a, S_b : Finset (ZMod ℓ)`
with `a = gbPoly S_a` and `b = gbPoly S_b`,
`tr((H_X H_Xᵀ)^k) = ∑ j : ZMod ℓ, (|a(ω^j)|² + |b(ω^j)|²)^k`. -/
theorem gb_spectral_trace {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) (k : ℕ) :
    ((toRealMatrix (gbHX Sa Sb) * (toRealMatrix (gbHX Sa Sb))ᵀ) ^ k).trace =
      ∑ j : ZMod ℓ,
        (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) ^ k := by
  let H₁ : Matrix (Fin 1) (Fin 1) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :=
    Matrix.of fun _ _ ↦ gbPoly Sa
  let b' := groupRingInvolution (gbPoly Sb)
  have hsub := gbHX_eq_submatrix_qcGhpHX Sa Sb
  let eL : ZMod ℓ ≃ Fin 1 × ZMod ℓ :=
    { toFun := fun g ↦ (0, g)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, g⟩ ↦ by fin_cases i; rfl }
  let eR : ZMod ℓ ⊕ ZMod ℓ ≃ (Fin 1 × ZMod ℓ) ⊕ (Fin 1 × ZMod ℓ) :=
    Equiv.sumCongr eL eL
  have hreal : toRealMatrix (gbHX Sa Sb) =
      (toRealMatrix (qcGhpHX H₁ b')).submatrix eL eR := by
    ext g (h | h) <;> simp [toRealMatrix_apply, hsub, H₁, b', eL, eR]
  have hmul : toRealMatrix (gbHX Sa Sb) * (toRealMatrix (gbHX Sa Sb))ᵀ =
      (toRealMatrix (qcGhpHX H₁ b') * (toRealMatrix (qcGhpHX H₁ b'))ᵀ).submatrix eL eL := by
    rw [hreal]
    ext g g'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp eR
      (fun x ↦ toRealMatrix (qcGhpHX H₁ b') (eL g) x * toRealMatrix (qcGhpHX H₁ b') (eL g') x)
  have hpow : ∀ m : ℕ, (toRealMatrix (gbHX Sa Sb) * (toRealMatrix (gbHX Sa Sb))ᵀ) ^ m =
      ((toRealMatrix (qcGhpHX H₁ b') * (toRealMatrix (qcGhpHX H₁ b'))ᵀ) ^ m).submatrix eL eL := by
    intro m
    induction m with
    | zero => ext g g'; simp [Matrix.one_apply, eL.injective.eq_iff]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, hmul]
      ext g g'
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eL (fun x ↦
        ((toRealMatrix (qcGhpHX H₁ b') * (toRealMatrix (qcGhpHX H₁ b'))ᵀ) ^ m) (eL g) x *
          (toRealMatrix (qcGhpHX H₁ b') * (toRealMatrix (qcGhpHX H₁ b'))ᵀ) x (eL g'))
  have htr : ((toRealMatrix (gbHX Sa Sb) * (toRealMatrix (gbHX Sa Sb))ᵀ) ^ k).trace =
      ((toRealMatrix (qcGhpHX H₁ b') * (toRealMatrix (qcGhpHX H₁ b'))ᵀ) ^ k).trace := by
    rw [hpow k, Matrix.trace, Matrix.trace]
    exact Equiv.sum_comp eL (fun x ↦
      ((toRealMatrix (qcGhpHX H₁ b') * (toRealMatrix (qcGhpHX H₁ b'))ᵀ) ^ k) x x)
  rw [htr, qcGhp_spectral_trace H₁ b' k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb' : ‖fourierEvalPoly b' j‖ = ‖fourierEvalPoly (gbPoly Sb) j‖ := by
    rw [fourierEvalPoly_involution, norm_star]
  have hgram : qcGhpFourierGram H₁ b' j =
      (((‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 +
        ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext a c
    fin_cases a; fin_cases c
    simp only [qcGhpFourierGram_def, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Fin.sum_univ_one,
      fourierEvalMat_apply, H₁, Matrix.of_apply, hb']
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_pow]
  rw [hgram, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [Nat.cast_one, smul_eq_mul, mul_one, ← Complex.ofReal_pow]
  exact Complex.ofReal_re _

end GBTrace

end Papers.arxiv_2607_13666
