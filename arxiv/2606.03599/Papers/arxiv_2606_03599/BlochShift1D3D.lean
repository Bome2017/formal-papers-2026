module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2606_03599.Defs

import Mathlib.Algebra.Ring.GeomSum

/-!
# Spectral Decomposition of 1D and 3D Bloch Shifts

Algebraic, unitarity, circulant, and spectral diagonalization properties of the 1D and 3D Bloch
phase-shifted periodic shift operators and the unitary 1D and 3D Bloch discrete Fourier transform
bases.

## Main declarations

- 1D Bloch shifts, circulant form, and DFT: `blochShift1D_mulVec_apply`,
  `blochShift1D_conjTranspose_mulVec_apply`, `blochShift1D_mem_unitaryGroup`,
  `blochShift1D_pow_card`, `blochEigVal1D_pow_card`, `blochDFT1D_mem_unitaryGroup`,
  `blochShift1D_mul_blochDFT1D`, `blochShift1D_eq_dft_diag`, `blochShift1D_zero_eq_circulant`.
- 3D Bloch shifts and simultaneous diagonalization: `shiftH1_mem_unitaryGroup`,
  `shiftH2_mem_unitaryGroup`, `shiftH3_mem_unitaryGroup`, `commute_shiftH1_shiftH2`,
  `commute_shiftH1_shiftH3`, `commute_shiftH2_shiftH3`, `blochDFT3D_mem_unitaryGroup`,
  `blochDFT3D_eq_blochDFTFun`, `shiftH1_eq_dft_diag`, `shiftH2_eq_dft_diag`,
  `shiftH3_eq_dft_diag`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 3.1
  (`\label{eq:K_def_main}`–`\label{eq:H_def_main}`), Section 5.1, and Appendix B.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker ComplexOrder

private lemma isUnit_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : IsUnit U :=
  ⟨⟨U, Uᴴ, hU.2, hU.1⟩, rfl⟩

private lemma inv_eq_conj_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U⁻¹ = Uᴴ :=
  Matrix.inv_eq_left_inv hU.1

private lemma commute_conj_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B ∈ Matrix.unitaryGroup ι ℂ) (hAB : Commute A B) :
    Commute A Bᴴ := by
  have h1 : Bᴴ * B = 1 := hB.1
  have h2 : B * Bᴴ = 1 := hB.2
  change A * Bᴴ = Bᴴ * A
  calc
    A * Bᴴ = (Bᴴ * B) * (A * Bᴴ) := by rw [h1, Matrix.one_mul]
    _ = Bᴴ * (A * B) * Bᴴ := by simp only [Matrix.mul_assoc, hAB.eq]
    _ = Bᴴ * A := by simp only [Matrix.mul_assoc, h2, Matrix.mul_one]

private lemma fin_val_add_one {m : ℕ} [NeZero m] (r : Fin m) :
    ((r + 1 : Fin m) : ℕ) = if (r : ℕ) + 1 = m then 0 else (r : ℕ) + 1 := by
  rw [Fin.val_add, show ((1 : Fin m) : ℕ) = 1 % m from rfl, Nat.add_mod_mod]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_sub_one {m : ℕ} [NeZero m] (r : Fin m) :
    ((r - 1 : Fin m) : ℕ) = if (r : ℕ) = 0 then m - 1 else (r : ℕ) - 1 := by
  rw [Fin.val_sub, show ((1 : Fin m) : ℕ) = 1 % m from rfl]
  split_ifs with h
  · rw [h, Nat.add_zero]
    rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne m) with ⟨k, rfl⟩
    cases k with | zero => simp | succ k => simp [Nat.mod_eq_of_lt]
  · rw [Nat.mod_eq_of_lt (by omega : 1 < m),
      show m - 1 + (r : ℕ) = m + ((r : ℕ) - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]

/-! ### 1. One-Dimensional Bloch Shifts and DFT Diagonalization -/

section OneDimSpectrum

/-- Action of the 1D Bloch shift `blochShift1D m φ` on a vector `v : Fin m → ℂ`. -/
theorem blochShift1D_mulVec_apply {m : ℕ} [NeZero m] (φ : ℝ) (v : Fin m → ℂ) (r : Fin m) :
    (blochShift1D m φ *ᵥ v) r =
      if (r : ℕ) + 1 = m then Complex.exp (Complex.I * φ) * v (r + 1) else v (r + 1) := by
  rw [Matrix.mulVec]; simp only [dotProduct, blochShift1D_apply]
  have hv := fin_val_add_one r
  split_ifs with hr
  · simp only [hr, ↓reduceIte] at hv; rw [Finset.sum_eq_single (r + 1)]
    · simp [hr, hv, NeZero.ne m]
    · intro c _ hc; simp [show (r : ℕ) + 1 ≠ (c : ℕ) by omega,
        show (c : ℕ) ≠ 0 from fun h0 ↦ hc (Fin.ext (h0.trans hv.symm))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hr, ↓reduceIte] at hv; rw [Finset.sum_eq_single (r + 1)]
    · simp [hv]
    · intro c _ hc
      simp [hr, show (r : ℕ) + 1 ≠ (c : ℕ) from fun heq ↦ hc (Fin.ext (hv.trans heq).symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Action of `(blochShift1D m φ)ᴴ` on a vector `v : Fin m → ℂ`. -/
theorem blochShift1D_conjTranspose_mulVec_apply {m : ℕ} [NeZero m] (φ : ℝ) (v : Fin m → ℂ)
    (r : Fin m) :
    ((blochShift1D m φ)ᴴ *ᵥ v) r =
      if (r : ℕ) = 0 then Complex.exp (-Complex.I * φ) * v (r - 1) else v (r - 1) := by
  rw [Matrix.mulVec]; simp only [dotProduct, Matrix.conjTranspose_apply, blochShift1D_apply]
  have hv := fin_val_sub_one r
  split_ifs with hr
  · simp only [hr, ↓reduceIte] at hv; rw [Finset.sum_eq_single (r - 1)]
    · have hrm : ((r - 1 : Fin m) : ℕ) + 1 = m := by omega
      simp only [↓reduceIte, hrm, hr, true_and, NeZero.ne m]
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I, Complex.conj_ofReal]
    · intro c _ hc; simp [show (c : ℕ) + 1 ≠ (r : ℕ) by omega,
        show (c : ℕ) + 1 ≠ m from fun _ ↦ hc (Fin.ext (by omega))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hr, ↓reduceIte] at hv; rw [Finset.sum_eq_single (r - 1)]
    · simp [show ((r - 1 : Fin m) : ℕ) + 1 = (r : ℕ) by omega]
    · intro c _ hc; simp [show (c : ℕ) + 1 ≠ (r : ℕ) from fun _ ↦ hc (Fin.ext (by omega)), hr]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `blochShift1D m φ` is right-unitary (`K * Kᴴ = 1`). -/
theorem blochShift1D_mul_conjTranspose_self (m : ℕ) (φ : ℝ) :
    blochShift1D m φ * (blochShift1D m φ)ᴴ = 1 := by
  ext r c; have : NeZero m := ⟨(lt_of_le_of_lt (Nat.zero_le _) r.isLt).ne'⟩
  have hcol := congr_fun (Matrix.mulVec_single_one (blochShift1D m φ * (blochShift1D m φ)ᴴ) c) r
  simp only [Matrix.col_apply] at hcol
  rw [← hcol, ← Matrix.mulVec_mulVec, blochShift1D_mulVec_apply]; have hv := fin_val_add_one r
  split_ifs with hr
  · simp only [hr, ↓reduceIte] at hv; rw [blochShift1D_conjTranspose_mulVec_apply]
    simp [hv, ← Complex.exp_add, Matrix.one_apply, Pi.single_apply]
  · simp only [hr, ↓reduceIte] at hv; rw [blochShift1D_conjTranspose_mulVec_apply]
    simp [show ((r + 1 : Fin m) : ℕ) ≠ 0 by omega, Matrix.one_apply, Pi.single_apply]

/-- `blochShift1D m φ` is left-unitary (`Kᴴ * K = 1`). -/
theorem blochShift1D_conjTranspose_mul_self (m : ℕ) (φ : ℝ) :
    (blochShift1D m φ)ᴴ * blochShift1D m φ = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.mem_unitaryGroup_iff.mpr (blochShift1D_mul_conjTranspose_self m φ))

/-- `blochShift1D m φ` belongs to the unitary group `U(m)`. -/
theorem blochShift1D_mem_unitaryGroup (m : ℕ) (φ : ℝ) :
    blochShift1D m φ ∈ Matrix.unitaryGroup (Fin m) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (blochShift1D_mul_conjTranspose_self m φ)

/-- `blochShift1D m φ` is invertible (`IsUnit`). -/
theorem isUnit_blochShift1D (m : ℕ) (φ : ℝ) : IsUnit (blochShift1D m φ) :=
  isUnit_of_unitary (blochShift1D_mem_unitaryGroup m φ)

/-- The inverse of `blochShift1D m φ` equals its conjugate transpose. -/
theorem blochShift1D_inv_eq_conjTranspose (m : ℕ) (φ : ℝ) :
    (blochShift1D m φ)⁻¹ = (blochShift1D m φ)ᴴ :=
  inv_eq_conj_of_unitary (blochShift1D_mem_unitaryGroup m φ)

private lemma blochShift1D_pow_mulVec_apply {m : ℕ} [NeZero m] (φ : ℝ)
    (k : ℕ) (hk : k ≤ m) (v : Fin m → ℂ) (r : Fin m) :
    ((blochShift1D m φ ^ k) *ᵥ v) r =
      if h : (r : ℕ) + k < m then v ⟨(r : ℕ) + k, h⟩
      else Complex.exp (Complex.I * φ) * v ⟨(r : ℕ) + k - m, by omega⟩ := by
  induction k generalizing v r with
  | zero => simp [r.isLt]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih (Nat.le_of_succ_le hk) (blochShift1D m φ *ᵥ v) r]
    split_ifs with h1 h2 h3
    · have hne : ((⟨(r : ℕ) + k, h1⟩ : Fin m) : ℕ) + 1 ≠ m := by simp; omega
      rw [blochShift1D_mulVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      congr 1; ext; rw [fin_val_add_one]; simp [show (r : ℕ) + k + 1 ≠ m by omega]; omega
    · have heq : ((⟨(r : ℕ) + k, h1⟩ : Fin m) : ℕ) + 1 = m := by simp; omega
      rw [blochShift1D_mulVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      congr 2; ext; rw [fin_val_add_one]; simp [show (r : ℕ) + k + 1 = m by omega]; omega
    · exfalso; omega
    · have hlt : (r : ℕ) + k - m < m := by have := r.isLt; omega
      have hne : ((⟨(r : ℕ) + k - m, hlt⟩ : Fin m) : ℕ) + 1 ≠ m := by simp; omega
      rw [blochShift1D_mulVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      congr 2; ext; rw [fin_val_add_one]
      simp [show (r : ℕ) + k - m + 1 = (r : ℕ) + (k + 1) - m by omega]; omega

/-- Raising the 1D Bloch shift `blochShift1D m φ` to the power `m` yields `exp (I * φ) • 1`. -/
theorem blochShift1D_pow_card (m : ℕ) [NeZero m] (φ : ℝ) :
    blochShift1D m φ ^ m = Complex.exp (Complex.I * φ) • 1 := by
  ext r c
  have hcol := congr_fun (Matrix.mulVec_single_one (blochShift1D m φ ^ m) c) r
  simp only [Matrix.col_apply] at hcol
  rw [← hcol, blochShift1D_pow_mulVec_apply φ m le_rfl (Pi.single c 1) r]
  have hnot : ¬ (r : ℕ) + m < m := by omega
  simp only [hnot, ↓reduceDIte, show (⟨(r : ℕ) + m - m, by omega⟩ : Fin m) =
    r from Fin.ext (by simp)]
  simp [Matrix.one_apply, Pi.single_apply]

/-- Each eigenvalue `blochEigVal1D m φ p` satisfies `λ^m = exp (I * φ)`. -/
theorem blochEigVal1D_pow_card (m : ℕ) [NeZero m] (φ : ℝ) (p : Fin m) :
    blochEigVal1D m φ p ^ m = Complex.exp (Complex.I * φ) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [blochEigVal1D_def, blochAngle1D_def, ← Complex.exp_nat_mul]
  have harg : (m : ℂ) * (Complex.I * (((φ + 2 * Real.pi * (p : ℝ)) / (m : ℝ) : ℝ) : ℂ)) =
      Complex.I * (φ : ℂ) + (p : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hm]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma star_blochEigVal1D_mul (m : ℕ) (φ : ℝ) (p q : Fin m) :
    star (blochEigVal1D m φ p) * blochEigVal1D m φ q =
      Complex.exp (Complex.I * ((2 * Real.pi * ((q : ℝ) - (p : ℝ)) / (m : ℝ) : ℝ) : ℂ)) := by
  have hstar : star (blochEigVal1D m φ p) =
      Complex.exp (-Complex.I * ((blochAngle1D m φ p : ℝ) : ℂ)) := by
    rw [blochEigVal1D_def, Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hstar, blochEigVal1D_def, ← Complex.exp_add, blochAngle1D_def, blochAngle1D_def]
  congr 1; push_cast; ring

/-- The diagonal eigenvalue matrix `blochDiag1D m φ` is unitary. -/
theorem blochDiag1D_mem_unitaryGroup (m : ℕ) (φ : ℝ) :
    blochDiag1D m φ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [blochDiag1D_def, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> ext p <;> simp [blochEigVal1D_def, ← Complex.exp_conj, ← Complex.exp_add]

/-- The 1D Bloch DFT matrix `blochDFT1D m φ` satisfies `Xᴴ * X = 1`. -/
theorem blochDFT1D_conjTranspose_mul_self (m : ℕ) [NeZero m] (φ : ℝ) :
    (blochDFT1D m φ)ᴴ * blochDFT1D m φ = 1 := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hmR : (m : ℝ) ≠ 0 := hmpos.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  ext p q; rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, blochDFT1D_apply, Matrix.one_apply]
  have hterm : ∀ r : Fin m,
      star (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * blochEigVal1D m φ p ^ (r : ℕ)) *
          (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * blochEigVal1D m φ q ^ (r : ℕ)) =
        ((1 / (m : ℝ) : ℝ) : ℂ) * (star (blochEigVal1D m φ p) * blochEigVal1D m φ q) ^ (r : ℕ) := by
    intro r
    have hsr : star ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) = ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := by simp
    have hsq : ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) =
        ((1 / (m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hmpos.le]
    rw [star_mul', hsr, star_pow, mul_pow]
    calc _ = (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
          (star (blochEigVal1D m φ p) ^ (r : ℕ) * blochEigVal1D m φ q ^ (r : ℕ)) := by ring
      _ = _ := by rw [hsq]
  simp_rw [hterm, ← Finset.mul_sum]
  set ζ : ℂ := star (blochEigVal1D m φ p) * blochEigVal1D m φ q
  by_cases hpq : p = q
  · subst hpq; simp [ζ, star_blochEigVal1D_mul, hmC]
  · have hζ_pow : ζ ^ m = 1 := by
      dsimp only [ζ]; rw [star_blochEigVal1D_mul, ← Complex.exp_nat_mul]
      have hexp :
          (m : ℂ) * (Complex.I * ((2 * Real.pi * ((q : ℝ) - (p : ℝ)) / (m : ℝ) : ℝ) : ℂ)) =
            (((q : ℤ) - (p : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hmR]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; dsimp only [ζ] at h1; rw [star_blochEigVal1D_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hkIm : 2 * Real.pi * ((q : ℝ) - (p : ℝ)) / (m : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        simpa using congr_arg Complex.im hk
      have hmul : (q : ℝ) - (p : ℝ) = (k : ℝ) * (m : ℝ) := by
        have h' : 2 * Real.pi * ((q : ℝ) - (p : ℝ)) = 2 * Real.pi * ((k : ℝ) * (m : ℝ)) := by
          calc 2 * Real.pi * ((q : ℝ) - (p : ℝ))
              = (2 * Real.pi * ((q : ℝ) - (p : ℝ)) / (m : ℝ)) * (m : ℝ) := by field_simp [hmR]
            _ = (k : ℝ) * (2 * Real.pi) * (m : ℝ) := by rw [hkIm]
            _ = 2 * Real.pi * ((k : ℝ) * (m : ℝ)) := by ring
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h'
      have hkZ : (q : ℤ) - (p : ℤ) = k * (m : ℤ) := by exact_mod_cast hmul
      have hk0 : k = 0 := by
        rcases le_or_gt k (-1) with hk_le | _
        · have : k * (m : ℤ) ≤ -(m : ℤ) := by
            simpa using Int.mul_le_mul_of_nonneg_right hk_le (by omega)
          omega
        · rcases le_or_gt 1 k with hk_ge | _
          · have : (m : ℤ) ≤ k * (m : ℤ) := by
              simpa using Int.mul_le_mul_of_nonneg_right hk_ge (by omega)
            omega
          · omega
      rw [hk0, zero_mul] at hkZ; exact hpq (Fin.ext (by omega))
    simp only [hpq, ↓reduceIte, Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ r)]
    have hgeom : (∑ r ∈ Finset.range m, ζ ^ r) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne), mul_zero]

/-- The 1D Bloch DFT matrix `blochDFT1D m φ` satisfies `X * Xᴴ = 1`. -/
theorem blochDFT1D_mul_conjTranspose_self (m : ℕ) [NeZero m] (φ : ℝ) :
    blochDFT1D m φ * (blochDFT1D m φ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_unitaryGroup_iff'.mpr (blochDFT1D_conjTranspose_mul_self m φ))

/-- The 1D Bloch DFT matrix `blochDFT1D m φ` is unitary (`X ∈ U(m)`). -/
theorem blochDFT1D_mem_unitaryGroup (m : ℕ) [NeZero m] (φ : ℝ) :
    blochDFT1D m φ ∈ Matrix.unitaryGroup (Fin m) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (blochDFT1D_mul_conjTranspose_self m φ)

/-- `blochDFT1D m φ` is invertible (`IsUnit`). -/
theorem isUnit_blochDFT1D (m : ℕ) [NeZero m] (φ : ℝ) : IsUnit (blochDFT1D m φ) :=
  isUnit_of_unitary (blochDFT1D_mem_unitaryGroup m φ)

/-- The inverse of `blochDFT1D m φ` equals its conjugate transpose. -/
theorem blochDFT1D_inv_eq_conjTranspose (m : ℕ) [NeZero m] (φ : ℝ) :
    (blochDFT1D m φ)⁻¹ = (blochDFT1D m φ)ᴴ :=
  inv_eq_conj_of_unitary (blochDFT1D_mem_unitaryGroup m φ)

/-- The columns of `blochDFT1D m φ` are eigenvectors of `blochShift1D m φ`: `K * X = X * Λ`. -/
theorem blochShift1D_mul_blochDFT1D (m : ℕ) (φ : ℝ) :
    blochShift1D m φ * blochDFT1D m φ = blochDFT1D m φ * blochDiag1D m φ := by
  by_cases hm0 : m = 0
  · subst hm0; ext r; exact Fin.elim0 r
  · have : NeZero m := ⟨hm0⟩
    ext r p; rw [blochDiag1D_def, Matrix.mul_diagonal]
    change (blochShift1D m φ *ᵥ (fun i ↦ blochDFT1D m φ i p)) r =
      blochDFT1D m φ r p * blochEigVal1D m φ p
    rw [blochShift1D_mulVec_apply]; have hv := fin_val_add_one r
    split_ifs with hr
    · simp only [hr, ↓reduceIte] at hv; simp only [blochDFT1D_apply, hv, pow_zero, mul_one]
      rw [mul_assoc, ← pow_succ, hr, blochEigVal1D_pow_card, mul_comm]
    · simp only [hr, ↓reduceIte] at hv; simp only [blochDFT1D_apply, hv, mul_assoc, ← pow_succ]

/-- Spectral decomposition of the 1D Bloch shift: `K = X * Λ * Xᴴ`. -/
theorem blochShift1D_eq_dft_diag (m : ℕ) [NeZero m] (φ : ℝ) :
    blochShift1D m φ = blochDFT1D m φ * blochDiag1D m φ * (blochDFT1D m φ)ᴴ := by
  calc blochShift1D m φ
      = blochShift1D m φ * (blochDFT1D m φ * (blochDFT1D m φ)ᴴ) := by
          rw [blochDFT1D_mul_conjTranspose_self, Matrix.mul_one]
    _ = (blochShift1D m φ * blochDFT1D m φ) * (blochDFT1D m φ)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = blochDFT1D m φ * blochDiag1D m φ * (blochDFT1D m φ)ᴴ := by rw [blochShift1D_mul_blochDFT1D]

/-- Spectral decomposition of `(blochShift1D m φ)ᴴ`: `Kᴴ = X * Λᴴ * Xᴴ`. -/
theorem blochShift1D_conjTranspose_eq_dft_diag (m : ℕ) [NeZero m] (φ : ℝ) :
    (blochShift1D m φ)ᴴ = blochDFT1D m φ * (blochDiag1D m φ)ᴴ * (blochDFT1D m φ)ᴴ := by
  conv_lhs => rw [blochShift1D_eq_dft_diag m φ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Spectral decomposition of `(blochShift1D m φ)⁻¹`: `K⁻¹ = X * Λᴴ * Xᴴ`. -/
theorem blochShift1D_inv_eq_dft_diag (m : ℕ) [NeZero m] (φ : ℝ) :
    (blochShift1D m φ)⁻¹ = blochDFT1D m φ * (blochDiag1D m φ)ᴴ * (blochDFT1D m φ)ᴴ := by
  rw [blochShift1D_inv_eq_conjTranspose, blochShift1D_conjTranspose_eq_dft_diag]

/-- At the Gamma point (`φ = 0`), `blochShift1D m 0` coincides with the circulant matrix generated
by the standard basis vector at index `m - 1`. -/
theorem blochShift1D_zero_eq_circulant (m : ℕ) [NeZero m] :
    blochShift1D m 0 = Matrix.circulant (Pi.single (Fin.ofNat m (m - 1)) 1) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  ext r c
  simp only [blochShift1D_apply, Matrix.circulant_apply, Pi.single_apply, ofReal_zero, mul_zero,
    Complex.exp_zero]
  have hiff : r - c = Fin.ofNat m (m - 1) ↔
      ((r : ℕ) + 1 = (c : ℕ) ∨ ((r : ℕ) + 1 = m ∧ (c : ℕ) = 0)) := by
    rw [Fin.ext_iff, Fin.val_sub, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    by_cases hrc : (r : ℕ) < (c : ℕ)
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show m - (c : ℕ) + (r : ℕ) = m + ((r : ℕ) - (c : ℕ)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  split_ifs <;> simp_all

end OneDimSpectrum

/-! ### 2. Three-Dimensional Bloch Shifts and Tensor-Product Diagonalization -/

section ThreeDimSpectrum

/-- First-direction 3D Bloch shift `shiftH1 n₁ n₂ n₃ φ₁` is unitary. -/
theorem shiftH1_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) (φ₁ : ℝ) :
    shiftH1 n₁ n₂ n₃ φ₁ ∈ Matrix.unitaryGroup (Grid3D n₁ n₂ n₃) ℂ := by
  rw [shiftH1_def]; exact Matrix.kronecker_mem_unitary (one_mem _)
    (Matrix.kronecker_mem_unitary (one_mem _) (blochShift1D_mem_unitaryGroup n₁ φ₁))

/-- Second-direction 3D Bloch shift `shiftH2 n₁ n₂ n₃ φ₂` is unitary. -/
theorem shiftH2_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) (φ₂ : ℝ) :
    shiftH2 n₁ n₂ n₃ φ₂ ∈ Matrix.unitaryGroup (Grid3D n₁ n₂ n₃) ℂ := by
  rw [shiftH2_def]; exact Matrix.kronecker_mem_unitary (one_mem _)
    (Matrix.kronecker_mem_unitary (blochShift1D_mem_unitaryGroup n₂ φ₂) (one_mem _))

/-- Third-direction 3D Bloch shift `shiftH3 n₁ n₂ n₃ φ₃` is unitary. -/
theorem shiftH3_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) (φ₃ : ℝ) :
    shiftH3 n₁ n₂ n₃ φ₃ ∈ Matrix.unitaryGroup (Grid3D n₁ n₂ n₃) ℂ := by
  rw [shiftH3_def]; exact Matrix.kronecker_mem_unitary (blochShift1D_mem_unitaryGroup n₃ φ₃)
    (Matrix.kronecker_mem_unitary (one_mem _) (one_mem _))

/-- `shiftH1 n₁ n₂ n₃ φ₁` is invertible (`IsUnit`). -/
theorem isUnit_shiftH1 (n₁ n₂ n₃ : ℕ) (φ₁ : ℝ) : IsUnit (shiftH1 n₁ n₂ n₃ φ₁) :=
  isUnit_of_unitary (shiftH1_mem_unitaryGroup n₁ n₂ n₃ φ₁)

/-- `shiftH2 n₁ n₂ n₃ φ₂` is invertible (`IsUnit`). -/
theorem isUnit_shiftH2 (n₁ n₂ n₃ : ℕ) (φ₂ : ℝ) : IsUnit (shiftH2 n₁ n₂ n₃ φ₂) :=
  isUnit_of_unitary (shiftH2_mem_unitaryGroup n₁ n₂ n₃ φ₂)

/-- `shiftH3 n₁ n₂ n₃ φ₃` is invertible (`IsUnit`). -/
theorem isUnit_shiftH3 (n₁ n₂ n₃ : ℕ) (φ₃ : ℝ) : IsUnit (shiftH3 n₁ n₂ n₃ φ₃) :=
  isUnit_of_unitary (shiftH3_mem_unitaryGroup n₁ n₂ n₃ φ₃)

/-- The inverse of `shiftH1 n₁ n₂ n₃ φ₁` equals its conjugate transpose. -/
theorem shiftH1_inv_eq_conjTranspose (n₁ n₂ n₃ : ℕ) (φ₁ : ℝ) :
    (shiftH1 n₁ n₂ n₃ φ₁)⁻¹ = (shiftH1 n₁ n₂ n₃ φ₁)ᴴ :=
  inv_eq_conj_of_unitary (shiftH1_mem_unitaryGroup n₁ n₂ n₃ φ₁)

/-- The inverse of `shiftH2 n₁ n₂ n₃ φ₂` equals its conjugate transpose. -/
theorem shiftH2_inv_eq_conjTranspose (n₁ n₂ n₃ : ℕ) (φ₂ : ℝ) :
    (shiftH2 n₁ n₂ n₃ φ₂)⁻¹ = (shiftH2 n₁ n₂ n₃ φ₂)ᴴ :=
  inv_eq_conj_of_unitary (shiftH2_mem_unitaryGroup n₁ n₂ n₃ φ₂)

/-- The inverse of `shiftH3 n₁ n₂ n₃ φ₃` equals its conjugate transpose. -/
theorem shiftH3_inv_eq_conjTranspose (n₁ n₂ n₃ : ℕ) (φ₃ : ℝ) :
    (shiftH3 n₁ n₂ n₃ φ₃)⁻¹ = (shiftH3 n₁ n₂ n₃ φ₃)ᴴ :=
  inv_eq_conj_of_unitary (shiftH3_mem_unitaryGroup n₁ n₂ n₃ φ₃)

/-- `shiftH1` and `shiftH2` commute. -/
theorem commute_shiftH1_shiftH2 (n₁ n₂ n₃ : ℕ) (φ₁ φ₂ : ℝ) :
    Commute (shiftH1 n₁ n₂ n₃ φ₁) (shiftH2 n₁ n₂ n₃ φ₂) := by
  change shiftH1 n₁ n₂ n₃ φ₁ * shiftH2 n₁ n₂ n₃ φ₂ = shiftH2 n₁ n₂ n₃ φ₂ * shiftH1 n₁ n₂ n₃ φ₁
  simp only [shiftH1_def, shiftH2_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- `shiftH1` and `shiftH3` commute. -/
theorem commute_shiftH1_shiftH3 (n₁ n₂ n₃ : ℕ) (φ₁ φ₃ : ℝ) :
    Commute (shiftH1 n₁ n₂ n₃ φ₁) (shiftH3 n₁ n₂ n₃ φ₃) := by
  change shiftH1 n₁ n₂ n₃ φ₁ * shiftH3 n₁ n₂ n₃ φ₃ = shiftH3 n₁ n₂ n₃ φ₃ * shiftH1 n₁ n₂ n₃ φ₁
  simp only [shiftH1_def, shiftH3_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- `shiftH2` and `shiftH3` commute. -/
theorem commute_shiftH2_shiftH3 (n₁ n₂ n₃ : ℕ) (φ₂ φ₃ : ℝ) :
    Commute (shiftH2 n₁ n₂ n₃ φ₂) (shiftH3 n₁ n₂ n₃ φ₃) := by
  change shiftH2 n₁ n₂ n₃ φ₂ * shiftH3 n₁ n₂ n₃ φ₃ = shiftH3 n₁ n₂ n₃ φ₃ * shiftH2 n₁ n₂ n₃ φ₂
  simp only [shiftH2_def, shiftH3_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- `shiftH1` commutes with `(shiftH2)ᴴ`. -/
theorem commute_shiftH1_shiftH2_conjTranspose (n₁ n₂ n₃ : ℕ) (φ₁ φ₂ : ℝ) :
    Commute (shiftH1 n₁ n₂ n₃ φ₁) (shiftH2 n₁ n₂ n₃ φ₂)ᴴ :=
  commute_conj_right (shiftH2_mem_unitaryGroup n₁ n₂ n₃ φ₂) (commute_shiftH1_shiftH2 n₁ n₂ n₃ φ₁ φ₂)

/-- `shiftH1` commutes with `(shiftH3)ᴴ`. -/
theorem commute_shiftH1_shiftH3_conjTranspose (n₁ n₂ n₃ : ℕ) (φ₁ φ₃ : ℝ) :
    Commute (shiftH1 n₁ n₂ n₃ φ₁) (shiftH3 n₁ n₂ n₃ φ₃)ᴴ :=
  commute_conj_right (shiftH3_mem_unitaryGroup n₁ n₂ n₃ φ₃) (commute_shiftH1_shiftH3 n₁ n₂ n₃ φ₁ φ₃)

/-- `shiftH2` commutes with `(shiftH3)ᴴ`. -/
theorem commute_shiftH2_shiftH3_conjTranspose (n₁ n₂ n₃ : ℕ) (φ₂ φ₃ : ℝ) :
    Commute (shiftH2 n₁ n₂ n₃ φ₂) (shiftH3 n₁ n₂ n₃ φ₃)ᴴ :=
  commute_conj_right (shiftH3_mem_unitaryGroup n₁ n₂ n₃ φ₃) (commute_shiftH2_shiftH3 n₁ n₂ n₃ φ₂ φ₃)

/-- `(shiftH2)ᴴ` commutes with `shiftH3`. -/
theorem commute_shiftH2_conjTranspose_shiftH3 (n₁ n₂ n₃ : ℕ) (φ₂ φ₃ : ℝ) :
    Commute (shiftH2 n₁ n₂ n₃ φ₂)ᴴ (shiftH3 n₁ n₂ n₃ φ₃) :=
  (commute_conj_right (shiftH2_mem_unitaryGroup n₁ n₂ n₃ φ₂)
    (commute_shiftH2_shiftH3 n₁ n₂ n₃ φ₂ φ₃).symm).symm

/-- `shiftH1` commutes with `(shiftH2)⁻¹`. -/
theorem commute_shiftH1_shiftH2_inv (n₁ n₂ n₃ : ℕ) (φ₁ φ₂ : ℝ) :
    Commute (shiftH1 n₁ n₂ n₃ φ₁) (shiftH2 n₁ n₂ n₃ φ₂)⁻¹ := by
  rw [shiftH2_inv_eq_conjTranspose]; exact commute_shiftH1_shiftH2_conjTranspose n₁ n₂ n₃ φ₁ φ₂

/-- `shiftH1` commutes with `(shiftH3)⁻¹`. -/
theorem commute_shiftH1_shiftH3_inv (n₁ n₂ n₃ : ℕ) (φ₁ φ₃ : ℝ) :
    Commute (shiftH1 n₁ n₂ n₃ φ₁) (shiftH3 n₁ n₂ n₃ φ₃)⁻¹ := by
  rw [shiftH3_inv_eq_conjTranspose]; exact commute_shiftH1_shiftH3_conjTranspose n₁ n₂ n₃ φ₁ φ₃

/-- `(shiftH2)⁻¹` commutes with `shiftH3`. -/
theorem commute_shiftH2_inv_shiftH3 (n₁ n₂ n₃ : ℕ) (φ₂ φ₃ : ℝ) :
    Commute (shiftH2 n₁ n₂ n₃ φ₂)⁻¹ (shiftH3 n₁ n₂ n₃ φ₃) := by
  rw [shiftH2_inv_eq_conjTranspose]; exact commute_shiftH2_conjTranspose_shiftH3 n₁ n₂ n₃ φ₂ φ₃

/-- `(shiftH2)⁻¹` commutes with `(shiftH3)⁻¹`. -/
theorem commute_shiftH2_inv_shiftH3_inv (n₁ n₂ n₃ : ℕ) (φ₂ φ₃ : ℝ) :
    Commute (shiftH2 n₁ n₂ n₃ φ₂)⁻¹ (shiftH3 n₁ n₂ n₃ φ₃)⁻¹ := by
  rw [shiftH2_inv_eq_conjTranspose, shiftH3_inv_eq_conjTranspose]
  change (shiftH2 n₁ n₂ n₃ φ₂)ᴴ * (shiftH3 n₁ n₂ n₃ φ₃)ᴴ =
    (shiftH3 n₁ n₂ n₃ φ₃)ᴴ * (shiftH2 n₁ n₂ n₃ φ₂)ᴴ
  rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul,
    (commute_shiftH2_shiftH3 n₁ n₂ n₃ φ₂ φ₃).eq]

/-- The 3D Bloch DFT matrix `blochDFT3D n₁ n₂ n₃ φ` is unitary. -/
theorem blochDFT3D_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : blochDFT3D n₁ n₂ n₃ φ ∈ Matrix.unitaryGroup (Grid3D n₁ n₂ n₃) ℂ := by
  rw [blochDFT3D_def]; exact Matrix.kronecker_mem_unitary (blochDFT1D_mem_unitaryGroup n₃ (φ 2))
    (Matrix.kronecker_mem_unitary (blochDFT1D_mem_unitaryGroup n₂ (φ 1))
      (blochDFT1D_mem_unitaryGroup n₁ (φ 0)))

/-- The 3D Bloch DFT matrix satisfies `Tᴴ * T = 1`. -/
theorem blochDFT3D_conjTranspose_mul_self (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : (blochDFT3D n₁ n₂ n₃ φ)ᴴ * blochDFT3D n₁ n₂ n₃ φ = 1 :=
  (blochDFT3D_mem_unitaryGroup n₁ n₂ n₃ φ).1

/-- The 3D Bloch DFT matrix satisfies `T * Tᴴ = 1`. -/
theorem blochDFT3D_mul_conjTranspose_self (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : blochDFT3D n₁ n₂ n₃ φ * (blochDFT3D n₁ n₂ n₃ φ)ᴴ = 1 :=
  (blochDFT3D_mem_unitaryGroup n₁ n₂ n₃ φ).2

/-- The 3D Bloch DFT matrix is invertible (`IsUnit`). -/
theorem isUnit_blochDFT3D (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃] (φ : Fin 3 → ℝ) :
    IsUnit (blochDFT3D n₁ n₂ n₃ φ) := isUnit_of_unitary (blochDFT3D_mem_unitaryGroup n₁ n₂ n₃ φ)

/-- The inverse of `blochDFT3D n₁ n₂ n₃ φ` equals its conjugate transpose. -/
theorem blochDFT3D_inv_eq_conjTranspose (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : (blochDFT3D n₁ n₂ n₃ φ)⁻¹ = (blochDFT3D n₁ n₂ n₃ φ)ᴴ :=
  inv_eq_conj_of_unitary (blochDFT3D_mem_unitaryGroup n₁ n₂ n₃ φ)

/-- Entries of the 3D Bloch DFT matrix coincide with `blochDFTFun`. -/
theorem blochDFT3D_eq_blochDFTFun (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (x m : Grid3D n₁ n₂ n₃) :
    blochDFT3D n₁ n₂ n₃ φ x m = blochDFTFun n₁ n₂ n₃ φ m x := by
  rw [blochDFT3D_apply, blochDFTFun_def]
  simp only [blochDFT1D_apply, blochEigVal1D_def, ← Complex.exp_nat_mul]
  have hsqrt : Real.sqrt ((n₁ * n₂ * n₃ : ℕ) : ℝ) =
      Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ) * Real.sqrt (n₃ : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)), Real.sqrt_mul (Nat.cast_nonneg _)]
  have hpre : ((1 / Real.sqrt (n₃ : ℝ) : ℝ) : ℂ) * (((1 / Real.sqrt (n₂ : ℝ) : ℝ) : ℂ) *
      ((1 / Real.sqrt (n₁ : ℝ) : ℝ) : ℂ)) =
      ((1 / Real.sqrt ((n₁ * n₂ * n₃ : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hsqrt]; congr 1; ring
  calc _ = (((1 / Real.sqrt (n₃ : ℝ) : ℝ) : ℂ) * (((1 / Real.sqrt (n₂ : ℝ) : ℝ) : ℂ) *
        ((1 / Real.sqrt (n₁ : ℝ) : ℝ) : ℂ))) * (Complex.exp ((x.1 : ℕ) *
          (Complex.I * (blochAngle1D n₃ (φ 2) m.1 : ℂ))) * Complex.exp ((x.2.1 : ℕ) *
          (Complex.I * (blochAngle1D n₂ (φ 1) m.2.1 : ℂ))) * Complex.exp ((x.2.2 : ℕ) *
          (Complex.I * (blochAngle1D n₁ (φ 0) m.2.2 : ℂ)))) := by ring
    _ = _ := by rw [hpre, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Simultaneous diagonalization of `shiftH1`: `H₁ = T * (I ⊗ I ⊗ Λ₁) * Tᴴ`. -/
theorem shiftH1_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : shiftH1 n₁ n₂ n₃ (φ 0) = blochDFT3D n₁ n₂ n₃ φ *
      ((1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ
        blochDiag1D n₁ (φ 0))) * (blochDFT3D n₁ n₂ n₃ φ)ᴴ := by
  rw [shiftH1_def, blochDFT3D_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [blochDFT1D_mul_conjTranspose_self n₃ (φ 2), blochDFT1D_mul_conjTranspose_self n₂ (φ 1),
    ← blochShift1D_eq_dft_diag n₁ (φ 0)]

/-- Simultaneous diagonalization of `shiftH2`: `H₂ = T * (I ⊗ Λ₂ ⊗ I) * Tᴴ`. -/
theorem shiftH2_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : shiftH2 n₁ n₂ n₃ (φ 1) = blochDFT3D n₁ n₂ n₃ φ *
      ((1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ (blochDiag1D n₂ (φ 1) ⊗ₖ
        (1 : Matrix (Fin n₁) (Fin n₁) ℂ))) * (blochDFT3D n₁ n₂ n₃ φ)ᴴ := by
  rw [shiftH2_def, blochDFT3D_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [blochDFT1D_mul_conjTranspose_self n₃ (φ 2), blochDFT1D_mul_conjTranspose_self n₁ (φ 0),
    ← blochShift1D_eq_dft_diag n₂ (φ 1)]

/-- Simultaneous diagonalization of `shiftH3`: `H₃ = T * (Λ₃ ⊗ I ⊗ I) * Tᴴ`. -/
theorem shiftH3_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : shiftH3 n₁ n₂ n₃ (φ 2) = blochDFT3D n₁ n₂ n₃ φ *
      (blochDiag1D n₃ (φ 2) ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ
        (1 : Matrix (Fin n₁) (Fin n₁) ℂ))) * (blochDFT3D n₁ n₂ n₃ φ)ᴴ := by
  rw [shiftH3_def, blochDFT3D_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [blochDFT1D_mul_conjTranspose_self n₂ (φ 1), blochDFT1D_mul_conjTranspose_self n₁ (φ 0),
    ← blochShift1D_eq_dft_diag n₃ (φ 2)]

/-- Simultaneous diagonalization of `(shiftH1)⁻¹`. -/
theorem shiftH1_inv_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : (shiftH1 n₁ n₂ n₃ (φ 0))⁻¹ = blochDFT3D n₁ n₂ n₃ φ *
      ((1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ
        (blochDiag1D n₁ (φ 0))ᴴ)) * (blochDFT3D n₁ n₂ n₃ φ)ᴴ := by
  rw [shiftH1_inv_eq_conjTranspose, shiftH1_eq_dft_diag n₁ n₂ n₃ φ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]

/-- Simultaneous diagonalization of `(shiftH2)⁻¹`. -/
theorem shiftH2_inv_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : (shiftH2 n₁ n₂ n₃ (φ 1))⁻¹ = blochDFT3D n₁ n₂ n₃ φ *
      ((1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ ((blochDiag1D n₂ (φ 1))ᴴ ⊗ₖ
        (1 : Matrix (Fin n₁) (Fin n₁) ℂ))) * (blochDFT3D n₁ n₂ n₃ φ)ᴴ := by
  rw [shiftH2_inv_eq_conjTranspose, shiftH2_eq_dft_diag n₁ n₂ n₃ φ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]

/-- Simultaneous diagonalization of `(shiftH3)⁻¹`. -/
theorem shiftH3_inv_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) : (shiftH3 n₁ n₂ n₃ (φ 2))⁻¹ = blochDFT3D n₁ n₂ n₃ φ *
      ((blochDiag1D n₃ (φ 2))ᴴ ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ
        (1 : Matrix (Fin n₁) (Fin n₁) ℂ))) * (blochDFT3D n₁ n₂ n₃ φ)ᴴ := by
  rw [shiftH3_inv_eq_conjTranspose, shiftH3_eq_dft_diag n₁ n₂ n₃ φ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]

end ThreeDimSpectrum

end Papers.arxiv_2606_03599
