module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17883.Defs

import Mathlib.Tactic.FinCases

/-!
# Spin Operator Basis Actions and Canonical Commutation Relations

This module proves the single-site spin basis action formulas `\eqref{SpmonSm}` and the canonical
commutation relations `\eqref{CCR}` at both matrix and lattice-site operator levels, as well as
`(S_x^+)^2 = 0` for spin `S = 1/2` and `[S^+_x, S^+_y] = 0`.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`, Section 1.2
  (`\eqref{CCR}`, `\eqref{SpmonSm}`, and lines 180–215).
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

section CCRAndBasisAction

private lemma spin_coeff_formula (twoS : ℕ) (a : ℕ) (ha : a ≤ twoS) :
    ((twoS - a : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) =
      spinVal twoS * (spinVal twoS + 1) -
        ((a : ℝ) - spinVal twoS) * (((a : ℝ) - spinVal twoS) + 1) := by
  have ha' : (a : ℝ) ≤ twoS := Nat.cast_le.mpr ha
  rw [Nat.cast_sub ha, spinVal_def]
  push_cast
  ring

private lemma spin_minus_coeff_formula (twoS : ℕ) (a : ℕ) (ha0 : 0 < a) (ha : a ≤ twoS) :
    ((twoS - (a - 1) : ℕ) : ℝ) * ((a : ℕ) : ℝ) =
      spinVal twoS * (spinVal twoS + 1) -
        ((a : ℝ) - spinVal twoS) * (((a : ℝ) - spinVal twoS) - 1) := by
  have h1 : a - 1 ≤ twoS := by omega
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha0
  have ha2 : (a : ℝ) ≤ twoS := Nat.cast_le.mpr ha
  rw [Nat.cast_sub h1, Nat.cast_sub ha0, spinVal_def]
  push_cast
  ring

/-- Raising action on `|S, m⟩` matches `\eqref{SpmonSm}` in `spinVal`/`spinMag`. -/
theorem siteSpinPlusOp_siteKet_eq_mag (twoS : ℕ) (a : Fin (twoS + 1)) :
    siteSpinPlusOp twoS (siteKet twoS a) =
      if h : a.1 < twoS then
        (Real.sqrt (spinVal twoS * (spinVal twoS + 1) -
          spinMag twoS a * (spinMag twoS a + 1)) : ℂ) • siteKet twoS ⟨a.1 + 1, by omega⟩
      else 0 := by
  rw [siteSpinPlusOp_siteKet]
  split_ifs with h
  · congr 3
    rw [spinMag_def, ← spinVal_def]
    exact spin_coeff_formula twoS a.1 (le_of_lt h)
  · rfl

/-- Lowering action on `|S, m⟩` matches `\eqref{SpmonSm}` in `spinVal`/`spinMag`. -/
theorem siteSpinMinusOp_siteKet_eq_mag (twoS : ℕ) (a : Fin (twoS + 1)) :
    siteSpinMinusOp twoS (siteKet twoS a) =
      if h : 0 < a.1 then
        (Real.sqrt (spinVal twoS * (spinVal twoS + 1) -
          spinMag twoS a * (spinMag twoS a - 1)) : ℂ) • siteKet twoS ⟨a.1 - 1, by omega⟩
      else 0 := by
  rw [siteSpinMinusOp_siteKet]
  split_ifs with h
  · have hnat : ((a.1 - 1) + 1) = a.1 := by omega
    congr 3
    rw [hnat, spinMag_def, ← spinVal_def]
    exact spin_minus_coeff_formula twoS a.1 h (by omega)
  · rfl

private theorem siteSpinMinusMatrix_mul_plus (twoS : ℕ) (b a : Fin (twoS + 1)) :
    (siteSpinMinusMatrix twoS * siteSpinPlusMatrix twoS) b a =
      if b = a then
        if a.1 < twoS then (((twoS - a.1 : ℕ) : ℂ) * ((a.1 + 1 : ℕ) : ℂ)) else 0
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [siteSpinMinusMatrix_apply, siteSpinPlusMatrix_apply, mul_ite, mul_zero, ite_mul,
    zero_mul]
  by_cases ha : a.1 < twoS
  · let a1 : Fin (twoS + 1) := ⟨a.1 + 1, by omega⟩
    rw [Finset.sum_eq_single a1]
    · have ha1 : a1.1 = a.1 + 1 := rfl
      by_cases hba : b = a
      · subst hba
        simp only [ha, ha1, ↓reduceIte]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        push_cast; rfl
      · have hbne : a1.1 ≠ b.1 + 1 := fun h ↦ hba (Fin.ext (by dsimp [a1] at h; omega))
        simp [hba, hbne]
    · intro k _ hk
      have hk' : k.1 ≠ a.1 + 1 := fun h ↦ hk (Fin.ext h)
      simp [hk']
    · simp
  · have hzero : ∀ k : Fin (twoS + 1), k.1 ≠ a.1 + 1 := fun k h ↦ ha (by omega)
    simp [hzero, ha]

private theorem siteSpinPlusMatrix_mul_minus (twoS : ℕ) (b a : Fin (twoS + 1)) :
    (siteSpinPlusMatrix twoS * siteSpinMinusMatrix twoS) b a =
      if b = a then
        if 0 < a.1 then (((twoS - (a.1 - 1) : ℕ) : ℂ) * (a.1 : ℂ)) else 0
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [siteSpinPlusMatrix_apply, siteSpinMinusMatrix_apply, mul_ite, mul_zero, ite_mul,
    zero_mul]
  by_cases ha : 0 < a.1
  · let a1 : Fin (twoS + 1) := ⟨a.1 - 1, by omega⟩
    rw [Finset.sum_eq_single a1]
    · have ha1 : a.1 = a1.1 + 1 := by dsimp [a1]; omega
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, ha1]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        have hpos1 : 0 < a1.1 + 1 := by omega
        have hsub : twoS - (a1.1 + 1 - 1) = twoS - a1.1 := by omega
        simp only [hpos1, ↓reduceIte, hsub]
        push_cast; rfl
      · have hbne : b.1 ≠ a1.1 + 1 := fun h ↦ hba (Fin.ext (by omega))
        simp [hba, hbne]
    · intro k _ hk
      have hk' : a.1 ≠ k.1 + 1 := fun h ↦ hk (Fin.ext (by dsimp [a1]; omega))
      simp [hk']
    · simp
  · have hzero : ∀ k : Fin (twoS + 1), a.1 ≠ k.1 + 1 := fun k h ↦ ha (by omega)
    simp [hzero, ha]

/-- Matrix CCR `[S^-, S^+] = -2 S^3` (`\eqref{CCR}`). -/
theorem matrix_comm_spinMinus_spinPlus (twoS : ℕ) :
    siteSpinMinusMatrix twoS * siteSpinPlusMatrix twoS -
      siteSpinPlusMatrix twoS * siteSpinMinusMatrix twoS =
      (-2 : ℂ) • siteSpinThreeMatrix twoS := by
  ext b a
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    siteSpinMinusMatrix_mul_plus, siteSpinPlusMatrix_mul_minus, siteSpinThreeMatrix_apply]
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte, spinMag_def]
    by_cases hlt : b.1 < twoS <;> by_cases hpos : 0 < b.1
    · have hb1 : b.1 ≤ twoS := by omega
      have hb2 : b.1 - 1 ≤ twoS := by omega
      have hcast1 : ((twoS - b.1 : ℕ) : ℂ) = (twoS : ℂ) - (b.1 : ℂ) := Nat.cast_sub hb1
      have hcast2 : ((twoS - (b.1 - 1) : ℕ) : ℂ) = (twoS : ℂ) - ((b.1 : ℂ) - 1) := by
        rw [Nat.cast_sub hb2, Nat.cast_sub hpos]; push_cast; rfl
      simp only [hlt, ↓reduceIte, hpos]
      rw [hcast1, hcast2]
      push_cast; ring
    · have hb0 : b.1 = 0 := by omega
      have h0t : 0 < twoS := by omega
      simp [hb0, h0t]; ring
    · have hbt : b.1 = twoS := by omega
      have hpos' : 0 < twoS := by omega
      have h1t : 1 ≤ twoS := hpos'
      have hb2 : twoS - 1 ≤ twoS := by omega
      simp [hbt, hpos', Nat.cast_sub hb2, Nat.cast_sub h1t]
      ring
    · have hb0 : b.1 = 0 := by omega
      have hts : twoS = 0 := by omega
      simp [hb0, hts]
  · simp [hba]

/-- Matrix CCR `[S^3, S^+] = S^+` (`\eqref{CCR}`). -/
theorem matrix_comm_spinThree_spinPlus (twoS : ℕ) :
    siteSpinThreeMatrix twoS * siteSpinPlusMatrix twoS -
      siteSpinPlusMatrix twoS * siteSpinThreeMatrix twoS = siteSpinPlusMatrix twoS := by
  ext b a
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, siteSpinPlusMatrix_apply]
  rw [Finset.sum_eq_single b _ (by simp)]
  · rw [Finset.sum_eq_single a _ (by simp)]
    · simp only [siteSpinThreeMatrix_apply, ↓reduceIte, siteSpinPlusMatrix_apply, spinMag_def]
      split_ifs with h
      · rw [h]; push_cast; ring
      · ring
    · intro x _ hx; simp [siteSpinThreeMatrix_apply, hx]
  · intro x _ hx; simp [siteSpinThreeMatrix_apply, hx.symm]

/-- Matrix CCR `[S^3, S^-] = -S^-` (`\eqref{CCR}`). -/
theorem matrix_comm_spinThree_spinMinus (twoS : ℕ) :
    siteSpinThreeMatrix twoS * siteSpinMinusMatrix twoS -
      siteSpinMinusMatrix twoS * siteSpinThreeMatrix twoS = -siteSpinMinusMatrix twoS := by
  ext b a
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply,
    siteSpinMinusMatrix_apply]
  rw [Finset.sum_eq_single b _ (by simp)]
  · rw [Finset.sum_eq_single a _ (by simp)]
    · simp only [siteSpinThreeMatrix_apply, ↓reduceIte, siteSpinMinusMatrix_apply, spinMag_def]
      split_ifs with h
      · rw [h]; push_cast; ring
      · ring
    · intro x _ hx; simp [siteSpinThreeMatrix_apply, hx]
  · intro x _ hx; simp [siteSpinThreeMatrix_apply, hx.symm]

/-- Matrix CCR `[S^1, S^2] = i S^3` (`\eqref{CCR}`). -/
theorem matrix_comm_spinOne_spinTwo (twoS : ℕ) :
    siteSpinOneMatrix twoS * siteSpinTwoMatrix twoS -
      siteSpinTwoMatrix twoS * siteSpinOneMatrix twoS = Complex.I • siteSpinThreeMatrix twoS := by
  rw [siteSpinOneMatrix_def, siteSpinTwoMatrix_def]
  have hcm := matrix_comm_spinMinus_spinPlus twoS
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  ext b a
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hmul1 : (((siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) *
      (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS)) -
      ((siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) *
      (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS))) b a =
      ((-4 : ℂ) • siteSpinThreeMatrix twoS) b a := by
    have ha : (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) *
        (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) -
        (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) *
        (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) =
        (2 : ℂ) • (siteSpinMinusMatrix twoS * siteSpinPlusMatrix twoS -
          siteSpinPlusMatrix twoS * siteSpinMinusMatrix twoS) := by
      rw [two_smul]
      noncomm_ring
    rw [ha, hcm, smul_smul]
    norm_num
  have hM : (((2 : ℂ)⁻¹ • (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS)) *
      ((2 * Complex.I)⁻¹ • (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS))) b a -
      (((2 * Complex.I)⁻¹ • (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS)) *
      ((2 : ℂ)⁻¹ • (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS))) b a =
      ((2 : ℂ)⁻¹ * (2 * Complex.I)⁻¹) *
        (((siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) *
          (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) -
          (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) *
          (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS)) b a) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hM, hmul1, Matrix.smul_apply, smul_eq_mul]
  field_simp [hi]
  rw [Complex.I_sq]
  ring

/-- Matrix CCR `[S^2, S^3] = i S^1` (`\eqref{CCR}`). -/
theorem matrix_comm_spinTwo_spinThree (twoS : ℕ) :
    siteSpinTwoMatrix twoS * siteSpinThreeMatrix twoS -
      siteSpinThreeMatrix twoS * siteSpinTwoMatrix twoS = Complex.I • siteSpinOneMatrix twoS := by
  rw [siteSpinOneMatrix_def, siteSpinTwoMatrix_def]
  have hp := matrix_comm_spinThree_spinPlus twoS
  have hm := matrix_comm_spinThree_spinMinus twoS
  have hsub : (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) * siteSpinThreeMatrix twoS -
      siteSpinThreeMatrix twoS * (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) =
      -(siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) := by
    calc
      (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) * siteSpinThreeMatrix twoS -
          siteSpinThreeMatrix twoS * (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS)
        = -(siteSpinThreeMatrix twoS * siteSpinPlusMatrix twoS -
            siteSpinPlusMatrix twoS * siteSpinThreeMatrix twoS) +
          (siteSpinThreeMatrix twoS * siteSpinMinusMatrix twoS -
            siteSpinMinusMatrix twoS * siteSpinThreeMatrix twoS) := by noncomm_ring
      _ = -(siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) := by rw [hp, hm]; abel
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  ext b a
  have hsub_ba := congrArg (fun M : Matrix _ _ ℂ ↦ M b a) hsub
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.neg_apply, Matrix.add_apply, smul_eq_mul] at hsub_ba ⊢
  rw [← mul_sub, hsub_ba]
  field_simp [hi]
  rw [Complex.I_sq]
  ring

/-- Matrix CCR `[S^3, S^1] = i S^2` (`\eqref{CCR}`). -/
theorem matrix_comm_spinThree_spinOne (twoS : ℕ) :
    siteSpinThreeMatrix twoS * siteSpinOneMatrix twoS -
      siteSpinOneMatrix twoS * siteSpinThreeMatrix twoS = Complex.I • siteSpinTwoMatrix twoS := by
  rw [siteSpinOneMatrix_def, siteSpinTwoMatrix_def]
  have hp := matrix_comm_spinThree_spinPlus twoS
  have hm := matrix_comm_spinThree_spinMinus twoS
  have hsub : siteSpinThreeMatrix twoS * (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) -
      (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) * siteSpinThreeMatrix twoS =
      siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS := by
    calc
      siteSpinThreeMatrix twoS * (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) -
          (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) * siteSpinThreeMatrix twoS
        = (siteSpinThreeMatrix twoS * siteSpinPlusMatrix twoS -
            siteSpinPlusMatrix twoS * siteSpinThreeMatrix twoS) +
          (siteSpinThreeMatrix twoS * siteSpinMinusMatrix twoS -
            siteSpinMinusMatrix twoS * siteSpinThreeMatrix twoS) := by noncomm_ring
      _ = siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS := by rw [hp, hm]; abel
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  ext b a
  have hsub_ba := congrArg (fun M : Matrix _ _ ℂ ↦ M b a) hsub
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at hsub_ba ⊢
  rw [← mul_sub, hsub_ba]
  field_simp [hi]

private theorem spinSiteOp_comm {d L twoS : ℕ} [NeZero L]
    (A B : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L) :
    (spinSiteOp A x).comp (spinSiteOp B x) - (spinSiteOp B x).comp (spinSiteOp A x) =
      spinSiteOp (A * B - B * A) x := by
  rw [spinSiteOp_mul, spinSiteOp_mul, spinSiteOp_sub]

/-- Site-operator CCR `[S^-_x, S^+_y] = -2 δ_{xy} S^3_x` (`\eqref{CCR}`). -/
theorem comm_spinMinusAt_spinPlusAt {d L twoS : ℕ} [NeZero L] (x y : Site d L) :
    (spinMinusAt d L twoS x).comp (spinPlusAt d L twoS y) -
      (spinPlusAt d L twoS y).comp (spinMinusAt d L twoS x) =
      if x = y then (-2 : ℂ) • spinThreeAt d L twoS x else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, spinMinusAt_def, spinPlusAt_def, spinThreeAt_def, spinSiteOp_comm,
      matrix_comm_spinMinus_spinPlus, spinSiteOp_smul]
  · simp only [hxy, ↓reduceIte, spinMinusAt_def, spinPlusAt_def]
    rw [spinSiteOp_commute _ _ hxy, sub_self]

/-- Site-operator CCR `[S^3_x, S^+_y] = δ_{xy} S^+_x` (`\eqref{CCR}`). -/
theorem comm_spinThreeAt_spinPlusAt {d L twoS : ℕ} [NeZero L] (x y : Site d L) :
    (spinThreeAt d L twoS x).comp (spinPlusAt d L twoS y) -
      (spinPlusAt d L twoS y).comp (spinThreeAt d L twoS x) =
      if x = y then spinPlusAt d L twoS x else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, spinThreeAt_def, spinPlusAt_def, spinSiteOp_comm,
      matrix_comm_spinThree_spinPlus]
  · simp only [hxy, ↓reduceIte, spinThreeAt_def, spinPlusAt_def]
    rw [spinSiteOp_commute _ _ hxy, sub_self]

/-- Site-operator CCR `[S^3_x, S^-_y] = -δ_{xy} S^-_x` (`\eqref{CCR}`). -/
theorem comm_spinThreeAt_spinMinusAt {d L twoS : ℕ} [NeZero L] (x y : Site d L) :
    (spinThreeAt d L twoS x).comp (spinMinusAt d L twoS y) -
      (spinMinusAt d L twoS y).comp (spinThreeAt d L twoS x) =
      if x = y then -spinMinusAt d L twoS x else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, spinThreeAt_def, spinMinusAt_def, spinSiteOp_comm,
      matrix_comm_spinThree_spinMinus]
    ext1 ψ; ext σ; simp [spinSiteOp_apply]
  · simp only [hxy, ↓reduceIte, spinThreeAt_def, spinMinusAt_def]
    rw [spinSiteOp_commute _ _ hxy, sub_self]

/-- Site-operator CCR `[S^1_x, S^2_y] = i δ_{xy} S^3_x` (`\eqref{CCR}`). -/
theorem comm_spinOneAt_spinTwoAt {d L twoS : ℕ} [NeZero L] (x y : Site d L) :
    (spinOneAt d L twoS x).comp (spinTwoAt d L twoS y) -
      (spinTwoAt d L twoS y).comp (spinOneAt d L twoS x) =
      if x = y then Complex.I • spinThreeAt d L twoS x else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, spinOneAt_def, spinTwoAt_def, spinThreeAt_def, spinSiteOp_comm,
      matrix_comm_spinOne_spinTwo, spinSiteOp_smul]
  · simp only [hxy, ↓reduceIte, spinOneAt_def, spinTwoAt_def]
    rw [spinSiteOp_commute _ _ hxy, sub_self]

/-- Site-operator CCR `[S^2_x, S^3_y] = i δ_{xy} S^1_x` (`\eqref{CCR}`). -/
theorem comm_spinTwoAt_spinThreeAt {d L twoS : ℕ} [NeZero L] (x y : Site d L) :
    (spinTwoAt d L twoS x).comp (spinThreeAt d L twoS y) -
      (spinThreeAt d L twoS y).comp (spinTwoAt d L twoS x) =
      if x = y then Complex.I • spinOneAt d L twoS x else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, spinTwoAt_def, spinThreeAt_def, spinOneAt_def, spinSiteOp_comm,
      matrix_comm_spinTwo_spinThree, spinSiteOp_smul]
  · simp only [hxy, ↓reduceIte, spinTwoAt_def, spinThreeAt_def]
    rw [spinSiteOp_commute _ _ hxy, sub_self]

/-- Site-operator CCR `[S^3_x, S^1_y] = i δ_{xy} S^2_x` (`\eqref{CCR}`). -/
theorem comm_spinThreeAt_spinOneAt {d L twoS : ℕ} [NeZero L] (x y : Site d L) :
    (spinThreeAt d L twoS x).comp (spinOneAt d L twoS y) -
      (spinOneAt d L twoS y).comp (spinThreeAt d L twoS x) =
      if x = y then Complex.I • spinTwoAt d L twoS x else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, spinThreeAt_def, spinOneAt_def, spinTwoAt_def, spinSiteOp_comm,
      matrix_comm_spinThree_spinOne, spinSiteOp_smul]
  · simp only [hxy, ↓reduceIte, spinThreeAt_def, spinOneAt_def]
    rw [spinSiteOp_commute _ _ hxy, sub_self]

/-- For `S = 1/2` (`twoS = 1`), `(S^+_x)^2 = 0`. -/
theorem spinPlusAt_sq_half_eq_zero {d L : ℕ} [NeZero L] (x : Site d L) :
    (spinPlusAt d L 1 x).comp (spinPlusAt d L 1 x) = 0 := by
  rw [spinPlusAt_def, spinSiteOp_mul]
  have hm : siteSpinPlusMatrix 1 * siteSpinPlusMatrix 1 = 0 := by
    ext b a
    rw [Matrix.mul_apply, Matrix.zero_apply]
    fin_cases a <;> fin_cases b <;> simp [siteSpinPlusMatrix_apply, Fin.sum_univ_two]
  rw [hm]
  ext1 ψ; ext σ; simp [spinSiteOp_apply]

/-- Raising operators at any two sites commute (`[S^+_x, S^+_y] = 0`). -/
theorem spinPlusAt_commute {d L twoS : ℕ} [NeZero L] (x y : Site d L) :
    (spinPlusAt d L twoS x).comp (spinPlusAt d L twoS y) =
      (spinPlusAt d L twoS y).comp (spinPlusAt d L twoS x) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [spinPlusAt_def, spinPlusAt_def]; exact spinSiteOp_commute _ _ hxy

end CCRAndBasisAction

end Papers.arxiv_2610_17883
