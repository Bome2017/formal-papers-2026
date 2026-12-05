module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Fourier
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2605_12756.Defs

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Fourier Diagonalization of Circulant Matrices

Unitary Discrete Fourier Transform (DFT) diagonalization of circulant matrices, normality,
and exact spectral singular-value and nuclear-norm formulas.

## Main declarations

- **Unitary DFT & cyclic shift**: `dftMatrix_apply_rpow`, `dftMatrix_transpose`,
  `dftMatrix_mul_conjTranspose`, `dftMatrix_conjTranspose_mul`, `shiftPermMatrix_pow_apply`,
  `circulant_eq_sum_smul_shiftPermMatrix`, `omegaDiag`, `shiftPermMatrix_map_ofReal_eq`.
- **Fourier diagonalization, normality, and nuclear norm**:
  `circulant_eq_conjTranspose_dftMatrix_mul_diagonal`,
  `exists_circulant_iff_exists_diagonal_dftMatrix`,
  `circulant_mul_conjTranspose_eq_conjTranspose_mul`, `isStarNormal_circulant`,
  `exists_equiv_singularValues_circulant`,
  `exists_equiv_singularValues_circulant_real`, `nuclearNorm_circulant`.

## Source correspondence

Corresponds to `\label{lem:fourier_diagonalization_circulant}` in
`main.tex` (`arXiv:2605.12756`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Unitary DFT Matrix API and Cyclic Fourier Bridge -/

section DftMatrixAPI

private lemma rpow_neg_half_eq_inv_sqrt (m : ℕ) :
    (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((Real.sqrt m : ℂ)⁻¹) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Real.rpow_neg]
  · have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [← Complex.ofReal_inv, Complex.ofReal_inj, Real.rpow_neg hmpos.le, Real.sqrt_eq_rpow]

/-- Explicit real-power entry formula for `Matrix.dftMatrix`. -/
theorem dftMatrix_apply_rpow (m : ℕ) (k l : Fin m) :
    dftMatrix m k l =
      (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m) := by
  rw [dftMatrix_apply, rpow_neg_half_eq_inv_sqrt]
  congr 2
  push_cast
  ring

/-- `Matrix.dftMatrix` is symmetric under matrix transposition. -/
@[simp]
theorem dftMatrix_transpose (m : ℕ) : (dftMatrix m)ᵀ = dftMatrix m := by
  ext k l
  simp only [transpose_apply, dftMatrix_apply]
  congr 2
  ring

private lemma isPrimitiveRoot_exp_neg_two_pi_div (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (Complex.exp (-2 * Real.pi * Complex.I / m)) m := by
  have hprim := Complex.isPrimitiveRoot_exp_of_isCoprime (-1) m (NeZero.ne m)
    ⟨-1, 0, by ring⟩
  convert hprim using 2
  push_cast
  ring

/-- Bridge expressing `Matrix.dftMatrix` entries in terms of `Matrix.cyclicFourierMatrix`. -/
theorem dftMatrix_apply_eq_cyclicFourierMatrix {m : ℕ} (k l : Fin m) :
    dftMatrix m k l =
      ((Real.sqrt m : ℂ)⁻¹) *
        cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
          (k.1 : ZMod m) (l.1 : ZMod m) := by
  rw [dftMatrix_apply, cyclicFourierMatrix_apply, ZMod.val_natCast_of_lt k.isLt,
    ZMod.val_natCast_of_lt l.isLt, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

private def finEquivZMod (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun k := (k.1 : ZMod m)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma inv_sqrt_mul_star_inv_sqrt (m : ℕ) :
    star ((Real.sqrt m : ℂ)⁻¹) * ((Real.sqrt m : ℂ)⁻¹) = (m : ℂ)⁻¹ := by
  rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]

/-- Unitarity (`Fᴴ * F = 1`) of `Matrix.dftMatrix` for `m ≠ 0`. -/
theorem dftMatrix_conjTranspose_mul (m : ℕ) [NeZero m] :
    (dftMatrix m)ᴴ * dftMatrix m = 1 :=
  dftMatrix_conjTranspose_mul_self m

/-- Unitarity (`F * Fᴴ = 1`) of `Matrix.dftMatrix` for `m ≠ 0`, deduced from
`Matrix.isAbelianFourierMatrix_cyclicFourierMatrix`. -/
theorem dftMatrix_mul_conjTranspose (m : ℕ) [NeZero m] :
    dftMatrix m * (dftMatrix m)ᴴ = 1 := by
  have hcyc := isAbelianFourierMatrix_cyclicFourierMatrix (isPrimitiveRoot_exp_neg_two_pi_div m)
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (r : Fin m) :
      dftMatrix m k r * (dftMatrix m)ᴴ r l =
        (m : ℂ)⁻¹ *
          (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
              (finEquivZMod m k) (finEquivZMod m r) *
            star (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
              (finEquivZMod m l) (finEquivZMod m r))) := by
    rw [conjTranspose_apply, dftMatrix_apply_eq_cyclicFourierMatrix k r,
      dftMatrix_apply_eq_cyclicFourierMatrix l r, star_mul]
    calc
      ((Real.sqrt m : ℂ)⁻¹) *
          cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m)) k.1 r.1 *
          (star (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m)) l.1 r.1) *
            star ((Real.sqrt m : ℂ)⁻¹))
          = (star ((Real.sqrt m : ℂ)⁻¹) * (Real.sqrt m : ℂ)⁻¹) *
              (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
                  (finEquivZMod m k) (finEquivZMod m r) *
                star (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
                  (finEquivZMod m l) (finEquivZMod m r))) := by
            change _ = (star ((Real.sqrt m : ℂ)⁻¹) * (Real.sqrt m : ℂ)⁻¹) *
              (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m)) k.1 r.1 *
                star (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m)) l.1 r.1))
            ring
      _ = (m : ℂ)⁻¹ *
            (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
                (finEquivZMod m k) (finEquivZMod m r) *
              star (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
                (finEquivZMod m l) (finEquivZMod m r))) := by
            rw [inv_sqrt_mul_star_inv_sqrt m]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (finEquivZMod m) _ (fun z ↦
      cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
        (finEquivZMod m k) z *
      star (cyclicFourierMatrix m (Complex.exp (-2 * Real.pi * Complex.I / m))
        (finEquivZMod m l) z)) (fun _ ↦ rfl),
    hcyc.sum_mul_star_row, ZMod.card]
  by_cases hkl : k = l
  · simp only [hkl, ↓reduceIte]
    field_simp [hmne]
  · have hkl' : finEquivZMod m k ≠ finEquivZMod m l :=
      fun h ↦ hkl ((finEquivZMod m).injective h)
    simp [hkl, hkl']

/-- For `m ≠ 0`, `(dftMatrix m)ᴴ` belongs to `Matrix.unitaryGroup (Fin m) ℂ`. -/
private theorem dftMatrix_conjTranspose_mem_unitaryGroup (m : ℕ) [NeZero m] :
    (dftMatrix m)ᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ :=
  Unitary.star_mem (dftMatrix_mem_unitaryGroup m)

end DftMatrixAPI


/-! ### 2. Cyclic Shift Matrix, `omegaDiag`, and Fourier Diagonalization -/

section FourierDiagonalization

/-- Powers of `shiftPermMatrix m` act as modular cyclic shifts. -/
theorem shiftPermMatrix_pow_apply {m : ℕ} [NeZero m] (t : ℕ) (i j : Fin m) :
    (shiftPermMatrix m ^ t) i j = if i - Fin.ofNat m t = j then 1 else 0 := by
  induction t generalizing i j with
  | zero =>
    change (1 : Matrix (Fin m) (Fin m) ℝ) i j = if i - 0 = j then 1 else 0
    simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (j + 1)]
    · rw [ih, shiftPermMatrix_apply_eq_ite_sub]
      have hsucc : Fin.ofNat m (t + 1) = Fin.ofNat m t + 1 := by
        apply Fin.ext
        rw [Fin.val_add]
        simp [Nat.add_mod]
      have hsub : i - Fin.ofNat m t = j + 1 ↔ i - Fin.ofNat m (t + 1) = j := by
        rw [hsucc, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_assoc, add_comm 1 (Fin.ofNat m t),
          ← add_assoc]
      by_cases h : i - Fin.ofNat m t = j + 1
      · have h' : i - Fin.ofNat m (t + 1) = j := hsub.mp h
        simp only [h, ↓reduceIte, add_sub_cancel_right, mul_one, h']
      · have h' : i - Fin.ofNat m (t + 1) ≠ j := mt hsub.mpr h
        simp only [h, ↓reduceIte, add_sub_cancel_right, mul_one, h']
    · intro k _ hkj
      have hne : k - 1 ≠ j := fun h ↦ hkj (by rw [← h, sub_add_cancel])
      rw [shiftPermMatrix_apply_eq_ite_sub, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Expansion of a real circulant matrix as a linear combination of shift powers. -/
theorem circulant_eq_sum_smul_shiftPermMatrix {m : ℕ} [NeZero m] (a : Fin m → ℝ) :
    Matrix.circulant a = ∑ l : Fin m, a l • shiftPermMatrix m ^ l.1 := by
  ext i j
  rw [circulant_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, shiftPermMatrix_pow_apply, Fin.ofNat_val_eq_self]
  rw [Finset.sum_eq_single (i - j)]
  · simp [sub_sub_cancel]
  · intro l _ hl
    have hne : i - l ≠ j := fun h ↦ hl (by rw [← h, sub_sub_cancel])
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Expansion of a complex circulant matrix as a linear combination of shift powers. -/
theorem circulant_eq_sum_smul_map_shiftPermMatrix {m : ℕ} [NeZero m] (a : Fin m → ℂ) :
    Matrix.circulant a = ∑ l : Fin m, a l • (shiftPermMatrix m).map Complex.ofReal ^ l.1 := by
  ext i j
  rw [circulant_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hpow (t : ℕ) :
      (shiftPermMatrix m).map Complex.ofReal ^ t =
        (shiftPermMatrix m ^ t).map Complex.ofReal := by
    induction t with
    | zero =>
      ext a b
      by_cases hab : a = b <;> simp [hab]
    | succ t ih =>
      rw [pow_succ, pow_succ, ih]
      ext a b
      simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hpow_apply (l : Fin m) :
      ((shiftPermMatrix m).map Complex.ofReal ^ l.1) i j =
        ((shiftPermMatrix m ^ l.1) i j : ℂ) := by
    rw [hpow]
    rfl
  simp_rw [hpow_apply, shiftPermMatrix_pow_apply, Fin.ofNat_val_eq_self]
  rw [Finset.sum_eq_single (i - j)]
  · simp [sub_sub_cancel]
  · intro l _ hl
    have hne : i - l ≠ j := fun h ↦ hl (by rw [← h, sub_sub_cancel])
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The diagonal phase matrix `Ω = diag(exp(-2πi k / m))_{k=0}^{m-1}`. -/
noncomputable def omegaDiag (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun k : Fin m ↦ Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) / m)

theorem omegaDiag_def (m : ℕ) :
    omegaDiag m = Matrix.diagonal fun k : Fin m ↦
      Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) / m) := rfl

@[simp, grind =]
theorem omegaDiag_apply (m : ℕ) (k l : Fin m) :
    omegaDiag m k l =
      if k = l then Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) / m) else 0 :=
  Matrix.diagonal_apply _ k l

private lemma omegaDiag_mul_dftMatrix_apply {m : ℕ} [NeZero m] (k l : Fin m) :
    (omegaDiag m * dftMatrix m) k l = dftMatrix m k (l + 1) := by
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [omegaDiag_def, Matrix.diagonal_mul, dftMatrix_apply_rpow, dftMatrix_apply_rpow]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) / m) *
          Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m) =
        Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * (l + 1).1 : ℕ) : ℂ) / m) := by
    rw [← Complex.exp_add]
    set q : ℕ := (l.1 + 1) / m
    have hmod : k.1 + k.1 * l.1 = k.1 * (l + 1).1 + k.1 * q * m := by
      have hdiv : m * q + (l + 1).1 = l.1 + 1 := by
        rw [Fin.val_add, show (1 : Fin m).1 = 1 % m from rfl, Nat.add_mod_mod]
        exact Nat.div_add_mod (l.1 + 1) m
      calc
        k.1 + k.1 * l.1 = k.1 * (l.1 + 1) := by ring
        _ = k.1 * (m * q + (l + 1).1) := by rw [hdiv]
        _ = k.1 * (l + 1).1 + k.1 * q * m := by ring
    have hmodC : (k.1 : ℂ) + (k.1 : ℂ) * (l.1 : ℂ) =
        (k.1 : ℂ) * ((l + 1).1 : ℂ) + (k.1 : ℂ) * (q : ℂ) * m := by
      exact_mod_cast hmod
    have hsum :
        -2 * Real.pi * Complex.I * (k.1 : ℂ) / m +
            -2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m =
          -2 * Real.pi * Complex.I * ((k.1 * (l + 1).1 : ℕ) : ℂ) / m +
            (-(k.1 * q : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      calc
        -2 * Real.pi * Complex.I * (k.1 : ℂ) / m +
            -2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m
            = -2 * Real.pi * Complex.I * ((k.1 : ℂ) + (k.1 : ℂ) * (l.1 : ℂ)) / m := by
              push_cast; ring
        _ = -2 * Real.pi * Complex.I *
              ((k.1 : ℂ) * ((l + 1).1 : ℂ) + (k.1 : ℂ) * (q : ℂ) * m) / m := by rw [hmodC]
        _ = -2 * Real.pi * Complex.I * ((k.1 * (l + 1).1 : ℕ) : ℂ) / m +
              (-(k.1 * q : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
              push_cast; field_simp [hmne]; ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc
    Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) / m) *
        ((((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m))
        = (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) / m) *
              Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m)) := by ring
    _ = (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * (l + 1).1 : ℕ) : ℂ) / m) := by
        rw [hexp]

/-- Unitary DFT diagonalization of the one-step cyclic-shift permutation matrix:
`Π = F_m^H Ω F_m`. -/
theorem shiftPermMatrix_map_ofReal_eq (m : ℕ) [NeZero m] :
    (shiftPermMatrix m).map Complex.ofReal = (dftMatrix m)ᴴ * omegaDiag m * dftMatrix m := by
  ext i j
  rw [Matrix.map_apply, shiftPermMatrix_apply_eq_ite_sub, Matrix.mul_assoc, Matrix.mul_apply]
  have hcol : ∑ k : Fin m, (dftMatrix m)ᴴ i k * (omegaDiag m * dftMatrix m) k j =
      ((dftMatrix m)ᴴ * dftMatrix m) i (j + 1) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [omegaDiag_mul_dftMatrix_apply]
  rw [hcol, dftMatrix_conjTranspose_mul, Matrix.one_apply]
  by_cases h : i - 1 = j
  · have h' : i = j + 1 := sub_eq_iff_eq_add.mp h
    simp only [h, ↓reduceIte, Complex.ofReal_one]
    simp only [h', ↓reduceIte]
  · have h' : i ≠ j + 1 := mt sub_eq_iff_eq_add.mpr h
    simp only [h, ↓reduceIte, Complex.ofReal_zero]
    simp only [h', ↓reduceIte]

private lemma conj_dftMatrix_pow {m : ℕ} [NeZero m] (D : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    ((dftMatrix m)ᴴ * D * dftMatrix m) ^ k = (dftMatrix m)ᴴ * D ^ k * dftMatrix m := by
  induction k with
  | zero => simp [dftMatrix_conjTranspose_mul m]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc
      ((dftMatrix m)ᴴ * D ^ k * dftMatrix m) * ((dftMatrix m)ᴴ * D * dftMatrix m)
          = (dftMatrix m)ᴴ * D ^ k * (dftMatrix m * (dftMatrix m)ᴴ) * D * dftMatrix m := by
            simp only [Matrix.mul_assoc]
      _ = (dftMatrix m)ᴴ * (D ^ k * D) * dftMatrix m := by
            rw [dftMatrix_mul_conjTranspose]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma diagonal_finset_sum {ι α : Type*} [DecidableEq ι] [AddCommMonoid α]
    {κ : Type*} (s : Finset κ) (f : κ → ι → α) :
    Matrix.diagonal (∑ k ∈ s, f k) = ∑ k ∈ s, Matrix.diagonal (f k) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.diagonal_apply, Finset.sum_apply]
  split_ifs with h <;> simp

/-- Explicit unitary DFT diagonalization of any complex circulant matrix `Matrix.circulant a`. -/
theorem circulant_eq_conjTranspose_dftMatrix_mul_diagonal {m : ℕ} [NeZero m] (a : Fin m → ℂ) :
    Matrix.circulant a =
      (dftMatrix m)ᴴ *
        Matrix.diagonal (fun k : Fin m ↦
          ∑ l : Fin m, a l * Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m)) *
        dftMatrix m := by
  rw [circulant_eq_sum_smul_map_shiftPermMatrix a]
  have hterm (l : Fin m) :
      a l • (shiftPermMatrix m).map Complex.ofReal ^ l.1 =
        (dftMatrix m)ᴴ *
          Matrix.diagonal (fun k : Fin m ↦
            a l * Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m)) *
          dftMatrix m := by
    rw [shiftPermMatrix_map_ofReal_eq, conj_dftMatrix_pow, omegaDiag_def, diagonal_pow,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 2
    ext k j
    by_cases hkj : k = j
    · subst hkj
      simp only [diagonal_apply_eq, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
        ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    · simp [hkj]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← diagonal_finset_sum]
  congr 2
  ext k j
  by_cases hkj : k = j <;> simp [hkj, Finset.sum_apply]

private lemma star_dftMatrix_mul_dftMatrix_eq {m : ℕ} [NeZero m] (k i j : Fin m) :
    star (dftMatrix m k i) * dftMatrix m k j = star (dftMatrix m k (i - j)) * dftMatrix m k 0 := by
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [dftMatrix_apply_rpow, dftMatrix_apply_rpow, dftMatrix_apply_rpow, dftMatrix_apply_rpow]
  simp only [Fin.val_zero, mul_zero, Nat.cast_zero, zero_div, Complex.exp_zero, mul_one,
    RCLike.star_def, map_mul, ← Complex.exp_conj]
  have hreal : starRingEnd ℂ (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := Complex.conj_ofReal _
  have hconj (n : ℕ) :
      starRingEnd ℂ (-2 * Real.pi * Complex.I * (n : ℂ) / m) =
        2 * Real.pi * Complex.I * (n : ℂ) / m := by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  rw [hreal, hconj (k.1 * i.1), hconj (k.1 * (i - j).1)]
  have hfactor :
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / m) *
          Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / m) =
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 * (i - j).1 : ℕ) : ℂ) / m) := by
    rw [← Complex.exp_add]
    have hdiv := Nat.div_add_mod ((i - j).1 + j.1) m
    have hmod_i : ((i - j).1 + j.1) % m = i.1 := by
      have hi : (i - j) + j = i := sub_add_cancel i j
      have hval := congrArg Fin.val hi
      rwa [Fin.val_add] at hval
    rw [hmod_i] at hdiv
    set q : ℕ := ((i - j).1 + j.1) / m
    have hmod : k.1 * (i - j).1 + k.1 * j.1 = k.1 * i.1 + k.1 * q * m := by
      nlinarith
    have hmodC : (k.1 : ℂ) * ((i - j).1 : ℂ) + (k.1 : ℂ) * (j.1 : ℂ) =
        (k.1 : ℂ) * (i.1 : ℂ) + (k.1 : ℂ) * (q : ℂ) * m := by
      exact_mod_cast hmod
    have harg :
        2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / m +
            -2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / m =
          2 * Real.pi * Complex.I * ((k.1 * (i - j).1 : ℕ) : ℂ) / m +
            (-(k.1 * q : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      calc
        2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / m +
            -2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / m
            = 2 * Real.pi * Complex.I *
                ((k.1 : ℂ) * (i.1 : ℂ) - (k.1 : ℂ) * (j.1 : ℂ)) / m := by
              push_cast; ring
        _ = 2 * Real.pi * Complex.I *
              ((k.1 : ℂ) * ((i - j).1 : ℂ) - (k.1 : ℂ) * (q : ℂ) * m) / m := by
              rw [show (k.1 : ℂ) * (i.1 : ℂ) - (k.1 : ℂ) * (j.1 : ℂ) =
                (k.1 : ℂ) * ((i - j).1 : ℂ) - (k.1 : ℂ) * (q : ℂ) * m from by
                linear_combination -hmodC]
        _ = 2 * Real.pi * Complex.I * ((k.1 * (i - j).1 : ℕ) : ℂ) / m +
              (-(k.1 * q : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
              push_cast; field_simp [hmne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc
    (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / m) *
        ((((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / m))
        = (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((k.1 * i.1 : ℕ) : ℂ) / m) *
              Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * j.1 : ℕ) : ℂ) / m)) := by ring
    _ = (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((k.1 * (i - j).1 : ℕ) : ℂ) / m) *
          (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by rw [hfactor]; ring

/-- **Fourier Diagonalization of Circulant Matrices**: a complex `m × m` matrix `A` (`m ≠ 0`) is
circulant if and only if it is diagonalized by the unitary DFT matrix `dftMatrix m`. -/
theorem exists_circulant_iff_exists_diagonal_dftMatrix {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℂ) :
    (∃ a, A = Matrix.circulant a) ↔
      ∃ d : Fin m → ℂ, A = (dftMatrix m)ᴴ * Matrix.diagonal d * dftMatrix m := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, circulant_eq_conjTranspose_dftMatrix_mul_diagonal a⟩
  · rintro ⟨d, rfl⟩
    refine ⟨fun r ↦ ((dftMatrix m)ᴴ * Matrix.diagonal d * dftMatrix m) r 0, ?_⟩
    ext i j
    rw [circulant_apply]
    conv_lhs => rw [Matrix.mul_assoc, Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diagonal_mul, conjTranspose_apply]
    calc
      star (dftMatrix m k i) * (d k * dftMatrix m k j)
          = d k * (star (dftMatrix m k i) * dftMatrix m k j) := by ring
      _ = d k * (star (dftMatrix m k (i - j)) * dftMatrix m k 0) := by
          rw [star_dftMatrix_mul_dftMatrix_eq]
      _ = star (dftMatrix m k (i - j)) * (d k * dftMatrix m k 0) := by ring

/-- Every complex circulant matrix is normal: `C * Cᴴ = Cᴴ * C`. -/
theorem circulant_mul_conjTranspose_eq_conjTranspose_mul {m : ℕ} (a : Fin m → ℂ) :
    Matrix.circulant a * (Matrix.circulant a)ᴴ = (Matrix.circulant a)ᴴ * Matrix.circulant a := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact Subsingleton.elim _ _
  · have hm_nz : NeZero m := ⟨hm⟩
    obtain ⟨d, hd⟩ := (exists_circulant_iff_exists_diagonal_dftMatrix (Matrix.circulant a)).mp
      ⟨a, rfl⟩
    have hdH : (Matrix.circulant a)ᴴ =
        (dftMatrix m)ᴴ * Matrix.diagonal (star d) * dftMatrix m := by
      rw [hd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        diagonal_conjTranspose, Matrix.mul_assoc]
    have hmul (x y : Fin m → ℂ) :
        ((dftMatrix m)ᴴ * Matrix.diagonal x * dftMatrix m) *
            ((dftMatrix m)ᴴ * Matrix.diagonal y * dftMatrix m) =
          (dftMatrix m)ᴴ * Matrix.diagonal (fun k ↦ x k * y k) * dftMatrix m := by
      calc
        ((dftMatrix m)ᴴ * Matrix.diagonal x * dftMatrix m) *
            ((dftMatrix m)ᴴ * Matrix.diagonal y * dftMatrix m)
            = (dftMatrix m)ᴴ * Matrix.diagonal x * (dftMatrix m * (dftMatrix m)ᴴ) *
                Matrix.diagonal y * dftMatrix m := by simp only [Matrix.mul_assoc]
        _ = (dftMatrix m)ᴴ * (Matrix.diagonal x * Matrix.diagonal y) * dftMatrix m := by
              rw [dftMatrix_mul_conjTranspose]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = (dftMatrix m)ᴴ * Matrix.diagonal (fun k ↦ x k * y k) * dftMatrix m := by
              rw [diagonal_mul_diagonal]
    rw [hdH, hd, hmul d (star d), hmul (star d) d]
    congr 2
    ext k j
    by_cases hkj : k = j <;> simp [hkj, mul_comm]

/-- Every complex circulant matrix satisfies `IsStarNormal`. -/
theorem isStarNormal_circulant {m : ℕ} (a : Fin m → ℂ) : IsStarNormal (Matrix.circulant a) :=
  ⟨by rw [commute_iff_eq, star_eq_conjTranspose, circulant_mul_conjTranspose_eq_conjTranspose_mul]⟩

/-- Every real circulant matrix commutes with its transpose: `C * Cᵀ = Cᵀ * C`. -/
theorem circulant_mul_transpose_eq_transpose_mul {m : ℕ} (a : Fin m → ℝ) :
    Matrix.circulant a * (Matrix.circulant a)ᵀ = (Matrix.circulant a)ᵀ * Matrix.circulant a := by
  rw [Matrix.Fin.transpose_circulant]
  exact Matrix.Fin.circulant_mul_comm _ _

/-- The singular values of `Matrix.circulant a` (`a : Fin m → ℂ`, `m ≠ 0`) are the sorted
moduli of its DFT eigenvalues. -/
theorem exists_equiv_singularValues_circulant {m : ℕ} [NeZero m] (a : Fin m → ℂ) :
    ∃ π : Fin m ≃ Fin m,
      Antitone (fun k : Fin m ↦ ‖∑ l : Fin m,
        a l * Complex.exp (-2 * Real.pi * Complex.I * (((π k).1 * l.1 : ℕ) : ℂ) / m)‖) ∧
      ∀ k : Fin m,
        (Matrix.toEuclideanLin (Matrix.circulant a)).singularValues k =
          ‖∑ l : Fin m, a l *
            Complex.exp (-2 * Real.pi * Complex.I * (((π k).1 * l.1 : ℕ) : ℂ) / m)‖ := by
  let d : Fin m → ℂ := fun k ↦
    ∑ l : Fin m, a l * Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m)
  let f : Fin m → ℝ := fun k ↦ ‖d k‖
  let π : Fin m ≃ Fin m := Fin.revPerm.trans (Tuple.sort f)
  have hπ : Antitone (fun k : Fin m ↦ ‖d (π k)‖) := fun _ _ hab ↦
    Tuple.monotone_sort f (Fin.rev_le_rev.mpr hab)
  refine ⟨π, hπ, fun k ↦ ?_⟩
  let F : Matrix.unitaryGroup (Fin m) ℂ := ⟨dftMatrix m, dftMatrix_mem_unitaryGroup m⟩
  let FH : Matrix.unitaryGroup (Fin m) ℂ :=
    ⟨(dftMatrix m)ᴴ, dftMatrix_conjTranspose_mem_unitaryGroup m⟩
  have hdiag : Matrix.circulant a = (FH : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal d * F :=
    circulant_eq_conjTranspose_dftMatrix_mul_diagonal a
  rw [hdiag, singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin m) ℂ) d π hπ k

/-- The singular values of a real circulant matrix `Matrix.circulant z` (`m ≠ 0`) are the sorted
moduli of the complex DFT eigenvalues of `z`. -/
theorem exists_equiv_singularValues_circulant_real {m : ℕ} [NeZero m] (z : Fin m → ℝ) :
    ∃ π : Fin m ≃ Fin m,
      Antitone (fun k : Fin m ↦ ‖∑ l : Fin m,
        (z l : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((π k).1 * l.1 : ℕ) : ℂ) / m)‖) ∧
      ∀ k : Fin m,
        (Matrix.toEuclideanLin (Matrix.circulant z)).singularValues k =
          ‖∑ l : Fin m, (z l : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (((π k).1 * l.1 : ℕ) : ℂ) / m)‖ := by
  obtain ⟨π, hπ, hsv⟩ := exists_equiv_singularValues_circulant (fun l ↦ (z l : ℂ))
  refine ⟨π, hπ, fun k ↦ ?_⟩
  rw [← singularValues_map_real_complex, map_circulant]
  exact hsv k

/-- Sum of singular values of a complex circulant matrix in terms of its DFT eigenvalues. -/
theorem sum_singularValues_circulant {m : ℕ} (a : Fin m → ℂ) :
    ∑ k : Fin m, (Matrix.toEuclideanLin (Matrix.circulant a)).singularValues k =
      ∑ k : Fin m, ‖∑ l : Fin m,
        a l * Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m)‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_nz : NeZero m := ⟨hm⟩
    obtain ⟨π, -, hsv⟩ := exists_equiv_singularValues_circulant a
    simp_rw [hsv]
    exact Fintype.sum_equiv π _ _ fun _ ↦ rfl

/-- Exact DFT formula for the nuclear norm of a real circulant matrix `Matrix.circulant z`. -/
theorem nuclearNorm_circulant {m : ℕ} (z : Fin m → ℝ) :
    nuclearNorm (Matrix.circulant z) =
      ∑ k : Fin m,
        ‖∑ l : Fin m,
          (z l : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m)‖ := by
  rw [nuclearNorm_eq_sum_singularValues, Fintype.card_fin]
  simp_rw [← singularValues_map_real_complex, map_circulant]
  exact sum_singularValues_circulant (fun l ↦ (z l : ℂ))

end FourierDiagonalization

end Papers.arxiv_2605_12756
