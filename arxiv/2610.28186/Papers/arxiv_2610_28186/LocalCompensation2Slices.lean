module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.CommonTheta
public import Papers.arxiv_2610_28186.QuarticSlices
public import Papers.arxiv_2610_28186.CommonScalarBounds

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quartic Slice Decomposition and Odd Spectrum for $\mathcal{L}_2$

Formalization of the quartic slice decomposition and odd spectrum parts of Section 10
(`sec:local-L2`, Lemma `lem:l2-quartic-spectrum`) of `arXiv:2610.28186`.

## Main declarations

- `localL2`, `localL2_def`, `localL2_eq_kernelC_add`, `localR2`, `localR2_def`,
  `localL2_eq_thetaS_mul`: the five-factor local series $\mathcal{L}_2$ and quartic quotient
  $\mathcal{R}_2$.
- `l2EvenSlice`, `l2OddPlus`, `l2OddMinus` and
  `coeffU_localR2_{even,one_mod_four,neg_one_mod_four}`: the BG-rank slices of $\mathcal{R}_2$
  (`eq:l2-slices`).
- `coeff_l2OddPlus_one`, `isNonnegZ_l2OddPlus_add_X`, `coeff_l2OddMinus_four`,
  `isNonnegZ_l2OddMinus_add_two_X_pow_four`: the odd-slice positivity bounds in
  Lemma `lem:l2-quartic-spectrum` (`eq:l2-odd-spectrum`).

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 10:
  slice decomposition (`eq:l2-slices`) and odd spectrum (`eq:l2-odd-spectrum`) of
  Lemma `lem:l2-quartic-spectrum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Definitions and quartic slice decomposition (`eq:l2-slices`) -/

/-- The second local compensation series
$\mathcal{L}_2(u, q) = (\Theta^{(4)} + (q^3 - q) \Theta^{(2)} - q^4 \Theta^{(0)}) / D(q)$. -/
noncomputable def localL2 : SeriesUQ :=
  (thetaK 4 + (PowerSeries.X ^ 3 - PowerSeries.X) * thetaK 2 - PowerSeries.X ^ 4 * thetaK 0) *
    eulerDInvUQ

/-- Definitional formula for `localL2`. -/
lemma localL2_def :
    localL2 =
      (thetaK 4 + (PowerSeries.X ^ 3 - PowerSeries.X) * thetaK 2 -
        PowerSeries.X ^ 4 * thetaK 0) * eulerDInvUQ := by rfl

/-- Identification $\mathcal{L}_2 = \mathsf{C} + q^3 \mathsf{A}'$. -/
lemma localL2_eq_kernelC_add : localL2 = kernelC + PowerSeries.X ^ 3 * kernelA' := by
  rw [localL2_def, kernelC_def, kernelA'_def]; ring

/-- The quartic quotient series
$\mathcal{R}_2(u, q) = (U_{4, 4} + (q^3 - q) U_{4, 2} - q^4 U_{4, 0}) / D(q)$. -/
noncomputable def localR2 : SeriesUQ :=
  (thetaU 4 4 + (PowerSeries.X ^ 3 - PowerSeries.X) * thetaU 4 2 -
    PowerSeries.X ^ 4 * thetaU 4 0) * eulerDInvUQ

/-- Definitional formula for `localR2`. -/
lemma localR2_def :
    localR2 =
      (thetaU 4 4 + (PowerSeries.X ^ 3 - PowerSeries.X) * thetaU 4 2 -
        PowerSeries.X ^ 4 * thetaU 4 0) * eulerDInvUQ := by rfl

/-- Outer factorization $\mathcal{L}_2 = S(u, q) \mathcal{R}_2$. -/
lemma localL2_eq_thetaS_mul : localL2 = thetaS * localR2 := by
  have hk : ∀ k ∈ ({0, 2, 4} : Finset ℕ), thetaK k = thetaS * thetaU 4 k := by
    intro k hk
    rw [thetaK_def, thetaU_def, thetaU_def]
    have hsub : 5 - k = (4 - k) + 1 := by simp at hk; omega
    rw [hsub, pow_succ]; ring
  rw [localL2_def, localR2_def, hk 0 (by simp), hk 2 (by simp), hk 4 (by simp)]; ring

/-- Even BG-rank scalar slice $g(x) = (1 - x) T (4(1 + x) T^2 - P^2) / E(x)$
(`eq:l2-even-formula`). -/
noncomputable def l2EvenSlice : SeriesZ :=
  (1 - PowerSeries.X) * thetaT0 * (4 * (1 + PowerSeries.X) * thetaT0 ^ 2 - phiSeries ^ 2) *
    eulerEInv

/-- Definitional formula for `l2EvenSlice`. -/
lemma l2EvenSlice_def :
    l2EvenSlice =
      (1 - PowerSeries.X) * thetaT0 * (4 * (1 + PowerSeries.X) * thetaT0 ^ 2 - phiSeries ^ 2) *
        eulerEInv := by rfl

/-- Odd BG-rank scalar slice $F_+(x)$ for $s \equiv 1 \pmod 4$ (`eq:l2-plus-formula`). -/
noncomputable def l2OddPlus : SeriesZ :=
  (halfP3AddM3 - PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB -
    PowerSeries.X ^ 2 * halfP3SubM3) * eulerEInv

/-- Definitional formula for `l2OddPlus`. -/
lemma l2OddPlus_def :
    l2OddPlus =
      (halfP3AddM3 - PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB -
        PowerSeries.X ^ 2 * halfP3SubM3) * eulerEInv := by rfl

/-- Odd BG-rank scalar slice $F_-(x)$ for $s \equiv -1 \pmod 4$ (`eq:l2-minus-formula`). -/
noncomputable def l2OddMinus : SeriesZ :=
  (halfP3SubM3 - PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB -
    PowerSeries.X ^ 2 * halfP3AddM3) * eulerEInv

/-- Definitional formula for `l2OddMinus`. -/
lemma l2OddMinus_def :
    l2OddMinus =
      (halfP3SubM3 - PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB -
        PowerSeries.X ^ 2 * halfP3AddM3) * eulerEInv := by rfl

private lemma localR2_eq_comb :
    localR2 =
      liftZToUQ (-PowerSeries.X ^ 4 * eulerDInv) * thetaU 4 0 +
        liftZToUQ ((PowerSeries.X ^ 3 - PowerSeries.X) * eulerDInv) * thetaU 4 2 +
        liftZToUQ eulerDInv * thetaU 4 4 := by
  rw [localR2_def, eulerDInvUQ_def]
  simp only [map_mul, map_sub, map_neg, map_pow, liftZToUQ_X]; ring

private lemma coeffU_zero_localR2 :
    coeffU 0 localR2 = PowerSeries.X * expand 2 (NeZero.ne 2) l2EvenSlice := by
  rw [localR2_def, eulerDInvUQ_def, coeffU_mul_liftZToUQ, coeffU_sub, coeffU_add,
    show (PowerSeries.X ^ 3 - PowerSeries.X : SeriesUQ) =
        liftZToUQ (PowerSeries.X ^ 3 - PowerSeries.X) by
      simp only [map_sub, map_pow, liftZToUQ_X],
    coeffU_liftZToUQ_mul, coeffU_X_pow_mul, coeffU_zero_thetaU_4_4, coeffU_zero_thetaU_4_2,
    coeffU_zero_thetaU_4_0, l2EvenSlice_def, eulerDInv_def]
  have hx2 : (PowerSeries.X : SeriesZ) ^ 2 = expand 2 (NeZero.ne 2) PowerSeries.X := by
    rw [expand_X]
  have hx4 : (PowerSeries.X : SeriesZ) ^ 4 = expand 2 (NeZero.ne 2) (PowerSeries.X ^ 2) := by
    rw [map_pow, expand_X]; ring
  have h1 : (4 * PowerSeries.X * expand 2 (NeZero.ne 2) (thetaT0 ^ 3) +
        (PowerSeries.X ^ 3 - PowerSeries.X) *
          expand 2 (NeZero.ne 2) (phiSeries ^ 2 * thetaT0) -
        PowerSeries.X ^ 4 * (4 * PowerSeries.X * expand 2 (NeZero.ne 2) (thetaT0 ^ 3))) =
      PowerSeries.X *
        (4 * (1 - PowerSeries.X ^ 4) * expand 2 (NeZero.ne 2) (thetaT0 ^ 3) -
          (1 - PowerSeries.X ^ 2) *
            expand 2 (NeZero.ne 2) (phiSeries ^ 2 * thetaT0)) := by ring
  rw [h1, hx2, hx4]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat]
  ring

private lemma coeffU_one_localR2 :
    coeffU 1 localR2 = expand 2 (NeZero.ne 2) l2OddPlus := by
  rw [localR2_def, eulerDInvUQ_def, coeffU_mul_liftZToUQ, coeffU_sub, coeffU_add,
    show (PowerSeries.X ^ 3 - PowerSeries.X : SeriesUQ) =
        liftZToUQ (PowerSeries.X ^ 3 - PowerSeries.X) by
      simp only [map_sub, map_pow, liftZToUQ_X],
    coeffU_liftZToUQ_mul, coeffU_X_pow_mul, coeffU_one_thetaU_4_4, coeffU_one_thetaU_4_2,
    coeffU_one_thetaU_4_0, l2OddPlus_def, eulerDInv_def]
  have hx2 : (PowerSeries.X : SeriesZ) ^ 2 = expand 2 (NeZero.ne 2) PowerSeries.X := by
    rw [expand_X]
  have h2t : expand 2 (NeZero.ne 2) (2 * thetaT0 ^ 2) =
      expand 2 (NeZero.ne 2) (scalarA * scalarB) := by rw [two_mul_thetaT0_sq_eq]
  simp only [map_mul, map_sub, map_pow, map_one, map_ofNat] at h2t ⊢
  rw [show (PowerSeries.X ^ 3 - PowerSeries.X) * (2 * PowerSeries.X *
        (expand 2 (NeZero.ne 2) phiSeries * expand 2 (NeZero.ne 2) thetaT0 ^ 2)) =
      -(PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)) *
        expand 2 (NeZero.ne 2) phiSeries * (2 * expand 2 (NeZero.ne 2) thetaT0 ^ 2) by ring,
    h2t, show (PowerSeries.X : SeriesZ) ^ 4 = (PowerSeries.X ^ 2) ^ 2 by ring, hx2]
  ring

private lemma coeffU_neg_one_localR2 :
    coeffU (-1) localR2 = expand 2 (NeZero.ne 2) l2OddMinus := by
  rw [localR2_def, eulerDInvUQ_def, coeffU_mul_liftZToUQ, coeffU_sub, coeffU_add,
    show (PowerSeries.X ^ 3 - PowerSeries.X : SeriesUQ) =
        liftZToUQ (PowerSeries.X ^ 3 - PowerSeries.X) by
      simp only [map_sub, map_pow, liftZToUQ_X],
    coeffU_liftZToUQ_mul, coeffU_X_pow_mul, coeffU_neg_one_thetaU_4_4, coeffU_neg_one_thetaU_4_2,
    coeffU_neg_one_thetaU_4_0, l2OddMinus_def, eulerDInv_def]
  have hx2 : (PowerSeries.X : SeriesZ) ^ 2 = expand 2 (NeZero.ne 2) PowerSeries.X := by
    rw [expand_X]
  have h2t : expand 2 (NeZero.ne 2) (2 * thetaT0 ^ 2) =
      expand 2 (NeZero.ne 2) (scalarA * scalarB) := by rw [two_mul_thetaT0_sq_eq]
  simp only [map_mul, map_sub, map_pow, map_one, map_ofNat] at h2t ⊢
  rw [show (PowerSeries.X ^ 3 - PowerSeries.X) * (2 * PowerSeries.X *
        (expand 2 (NeZero.ne 2) phiSeries * expand 2 (NeZero.ne 2) thetaT0 ^ 2)) =
      -(PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)) *
        expand 2 (NeZero.ne 2) phiSeries * (2 * expand 2 (NeZero.ne 2) thetaT0 ^ 2) by ring,
    h2t, show (PowerSeries.X : SeriesZ) ^ 4 = (PowerSeries.X ^ 2) ^ 2 by ring, hx2]
  ring

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-slices`, even case):
$[u^s] \mathcal{R}_2 = q^{s^2 / 2 + 1} g(q^2)$ for every even $s \in \mathbb{Z}$. -/
theorem coeffU_localR2_even {s : ℤ} (hs : Even s) :
    coeffU s localR2 =
      PowerSeries.X ^ (s ^ 2 / 2 + 1).toNat * expand 2 (NeZero.ne 2) l2EvenSlice := by
  have h := coeffU_quartic_comb_even (-PowerSeries.X ^ 4 * eulerDInv)
    ((PowerSeries.X ^ 3 - PowerSeries.X) * eulerDInv) eulerDInv hs
  dsimp only at h
  rw [← localR2_eq_comb, coeffU_zero_localR2] at h
  have hnn : 0 ≤ s ^ 2 / 2 := by
    obtain ⟨k, rfl⟩ := hs
    rw [show (k + k) ^ 2 = 2 * (2 * k ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    nlinarith
  have hexp : (s ^ 2 / 2 + 1).toNat = (s ^ 2 / 2).toNat + 1 := by omega
  rw [h, hexp, pow_succ]; ring

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-slices`, $s \equiv 1 \pmod 4$ case):
$[u^{1 + 4h}] \mathcal{R}_2 = q^{((1 + 4h)^2 - 1)/2} F_+(q^2)$. -/
theorem coeffU_localR2_one_mod_four (h : ℤ) :
    coeffU (1 + 4 * h) localR2 =
      PowerSeries.X ^ (((1 + 4 * h) ^ 2 - 1) / 2).toNat * expand 2 (NeZero.ne 2) l2OddPlus := by
  have hstep := coeffU_quartic_comb_one_mod_four (-PowerSeries.X ^ 4 * eulerDInv)
    ((PowerSeries.X ^ 3 - PowerSeries.X) * eulerDInv) eulerDInv h
  dsimp only at hstep
  rw [← localR2_eq_comb, coeffU_one_localR2] at hstep
  exact hstep

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-slices`, $s \equiv -1 \pmod 4$ case):
$[u^{-1 + 4h}] \mathcal{R}_2 = q^{((-1 + 4h)^2 - 1)/2} F_-(q^2)$. -/
theorem coeffU_localR2_neg_one_mod_four (h : ℤ) :
    coeffU (-1 + 4 * h) localR2 =
      PowerSeries.X ^ (((-1 + 4 * h) ^ 2 - 1) / 2).toNat *
        expand 2 (NeZero.ne 2) l2OddMinus := by
  have hstep := coeffU_quartic_comb_neg_one_mod_four (-PowerSeries.X ^ 4 * eulerDInv)
    ((PowerSeries.X ^ 3 - PowerSeries.X) * eulerDInv) eulerDInv h
  dsimp only at hstep
  rw [← localR2_eq_comb, coeffU_neg_one_localR2] at hstep
  exact hstep

/-! ### Odd spectrum (`eq:l2-odd-spectrum`) -/

private noncomputable def l2HPlus : SeriesZ :=
  scalarAlpha * (scalarA + PowerSeries.X ^ 2 * scalarB)

private noncomputable def l2HMinus : SeriesZ :=
  scalarBeta * (scalarA + PowerSeries.X ^ 2 * scalarB)

private noncomputable def l2PMinus : SeriesZ :=
  scalarAlpha * (scalarB + PowerSeries.X * scalarA) * scalarG

private lemma l2OddPlus_eq_decomp :
    l2OddPlus =
      l2HPlus * scalarV +
        PowerSeries.X ^ 2 * scalarBeta * (scalarB + PowerSeries.X * scalarA) * scalarG -
        PowerSeries.X * l2HPlus := by
  have hnum :
      halfP3AddM3 - PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB -
          PowerSeries.X ^ 2 * halfP3SubM3 =
        l2HPlus * scalarK +
          PowerSeries.X ^ 2 * scalarBeta * (scalarB + PowerSeries.X * scalarA) * scalarL := by
    rw [halfP3AddM3_def, halfP3SubM3_def, phiSeries_eq_alpha_add, l2HPlus, scalarK_def,
      scalarL_def]
    linear_combination
      -(scalarAlpha - PowerSeries.X ^ 3 * scalarBeta) * scalarA_sq_eq +
        (PowerSeries.X ^ 3 * scalarAlpha - PowerSeries.X ^ 2 * scalarBeta) * scalarB_sq_eq
  rw [l2OddPlus_def, hnum, scalarV_def, scalarG_def]; ring

private lemma l2OddMinus_eq_decomp :
    l2OddMinus = PowerSeries.X * (l2PMinus + l2HMinus * scalarV - PowerSeries.X * l2HMinus) := by
  have hnum :
      halfP3SubM3 - PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB -
          PowerSeries.X ^ 2 * halfP3AddM3 =
        PowerSeries.X *
          (scalarAlpha * (scalarB + PowerSeries.X * scalarA) * scalarL +
            l2HMinus * scalarK) := by
    rw [halfP3AddM3_def, halfP3SubM3_def, phiSeries_eq_alpha_add, l2HMinus, scalarK_def,
      scalarL_def]
    linear_combination
      (PowerSeries.X ^ 2 * scalarAlpha - PowerSeries.X * scalarBeta) * scalarA_sq_eq +
        (-PowerSeries.X * scalarAlpha + PowerSeries.X ^ 4 * scalarBeta) * scalarB_sq_eq
  rw [l2OddMinus_def, hnum, l2PMinus, scalarV_def, scalarG_def]; ring

private lemma coeff_phiSeries_le_two (n : ℕ) : phiSeries.coeff n ≤ 2 := by
  rw [phiSeries_def, coeff_ramanujanPhi]; split_ifs <;> norm_num

private lemma coeff_psiSeries_le_one (n : ℕ) : psiSeries.coeff n ≤ 1 := by
  rw [psiSeries_def, coeff_ramanujanPsi]; dsimp only; split_ifs <;> norm_num

private lemma coeff_scalarA_le_two (n : ℕ) : scalarA.coeff n ≤ 2 := by
  rw [scalarA_def, theta0_def]
  by_cases hd : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hd; rw [coeff_expand_mul, ← phiSeries_def]; exact coeff_phiSeries_le_two m
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd]; norm_num

private lemma coeff_scalarB_le_two (n : ℕ) : scalarB.coeff n ≤ 2 := by
  rw [scalarB_def, theta1_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
    PowerSeries.coeff_C_mul]
  by_cases hd : 4 ∣ n
  · obtain ⟨m, rfl⟩ := hd; rw [coeff_expand_mul, ← psiSeries_def]
    have := coeff_psiSeries_le_one m; linarith
  · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hd]; norm_num

private lemma coeff_scalarBeta_le_two (n : ℕ) : scalarBeta.coeff n ≤ 2 := by
  rw [scalarBeta_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul]
  by_cases hd : 8 ∣ n
  · obtain ⟨m, rfl⟩ := hd; rw [coeff_expand_mul]
    have := coeff_psiSeries_le_one m; linarith
  · rw [coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ hd]; norm_num

private lemma coeff_even_zero_of_expand {m : ℕ} (hm : m ≠ 0) (he : 2 ∣ m) (f : SeriesZ)
    {n : ℕ} (hn : Odd n) : (expand m hm f).coeff n = 0 := by
  refine coeff_expand_of_not_dvd m hm f fun hdiv ↦ ?_
  have h2 : 2 ∣ n := dvd_trans he hdiv
  obtain ⟨k, rfl⟩ := hn; obtain ⟨j, hj⟩ := h2; omega

private lemma coeff_l2HPlus_odd (k : ℕ) : l2HPlus.coeff (2 * k + 1) = 0 := by
  rw [l2HPlus, PowerSeries.coeff_mul]
  refine sum_eq_zero fun p hp ↦ ?_
  have hsum := mem_antidiagonal.mp hp
  by_cases hp1 : Odd p.1
  · rw [scalarAlpha_def, coeff_even_zero_of_expand (NeZero.ne 4) ⟨2, rfl⟩ _ hp1, zero_mul]
  · have hp2 : Odd p.2 := by
      rw [Nat.not_odd_iff_even] at hp1; obtain ⟨a, ha⟩ := hp1; exact ⟨k - a, by omega⟩
    rw [map_add, scalarA_def, theta0_def,
      coeff_even_zero_of_expand (NeZero.ne 2) dvd_rfl _ hp2, zero_add, coeff_X_pow_mul']
    split_ifs with hle
    · have hp2' : Odd (p.2 - 2) := by obtain ⟨a, ha⟩ := hp2; exact ⟨a - 1, by omega⟩
      rw [scalarB_def, theta1_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
        PowerSeries.coeff_C_mul,
        coeff_even_zero_of_expand (NeZero.ne 4) ⟨2, rfl⟩ _ hp2', mul_zero, mul_zero]
    · rw [mul_zero]

private lemma coeff_l2HMinus_odd (k : ℕ) : l2HMinus.coeff (2 * k + 1) = 0 := by
  rw [l2HMinus, PowerSeries.coeff_mul]
  refine sum_eq_zero fun p hp ↦ ?_
  have hsum := mem_antidiagonal.mp hp
  by_cases hp1 : Odd p.1
  · rw [scalarBeta_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
      PowerSeries.coeff_C_mul,
      coeff_even_zero_of_expand (NeZero.ne 8) ⟨4, rfl⟩ _ hp1, mul_zero, zero_mul]
  · have hp2 : Odd p.2 := by
      rw [Nat.not_odd_iff_even] at hp1; obtain ⟨a, ha⟩ := hp1; exact ⟨k - a, by omega⟩
    rw [map_add, scalarA_def, theta0_def,
      coeff_even_zero_of_expand (NeZero.ne 2) dvd_rfl _ hp2, zero_add, coeff_X_pow_mul']
    split_ifs with hle
    · have hp2' : Odd (p.2 - 2) := by obtain ⟨a, ha⟩ := hp2; exact ⟨a - 1, by omega⟩
      rw [scalarB_def, theta1_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
        PowerSeries.coeff_C_mul,
        coeff_even_zero_of_expand (NeZero.ne 4) ⟨2, rfl⟩ _ hp2', mul_zero, mul_zero]
    · rw [mul_zero]

private lemma coeff_scalarAlpha_mul_le {g : SeriesZ} (hgnn : IsNonnegZ g)
    (hg2 : ∀ m, g.coeff m ≤ 2) (k : ℕ) :
    (scalarAlpha * g).coeff (2 * k) ≤ 4 * (Nat.sqrt (k / 2) : ℤ) + 2 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ scalarAlpha.coeff i * g.coeff j)]
  set s := Nat.sqrt (k / 2)
  have hsum :
      ∑ i ∈ range (2 * k + 1), scalarAlpha.coeff i * g.coeff (2 * k - i) =
        ∑ r ∈ range (s + 1), scalarAlpha.coeff (4 * r ^ 2) * g.coeff (2 * k - 4 * r ^ 2) := by
    symm
    refine sum_of_injOn (fun r ↦ 4 * r ^ 2) (fun r₁ _ r₂ _ heq ↦ by nlinarith)
      (fun r hr ↦ mem_range.mpr (by
        have hrs : r ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hr)
        have hsq : r ^ 2 ≤ k / 2 := by
          rw [sq]; exact le_trans (Nat.mul_le_mul hrs hrs) (Nat.sqrt_le (k / 2))
        dsimp only; omega))
      (fun i hi hnot ↦ ?_) (fun _ _ ↦ rfl)
    have hi_le : i ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases h4 : 4 ∣ i
    · obtain ⟨m, rfl⟩ := h4
      rw [scalarAlpha_def, coeff_expand_mul, phiSeries_def, coeff_ramanujanPhi]
      by_cases hm0 : m = 0
      · subst hm0; exfalso; apply hnot
        exact ⟨0, mem_coe.mpr (mem_range.mpr (Nat.succ_pos s)), by norm_num⟩
      · by_cases hsq : Nat.sqrt m ^ 2 = m
        · exfalso; apply hnot
          have hle : Nat.sqrt m ≤ s := Nat.sqrt_le_sqrt (by omega)
          exact ⟨Nat.sqrt m, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; rw [hsq]⟩
        · simp [hm0, hsq]
    · rw [scalarAlpha_def, coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4, zero_mul]
  rw [hsum, sum_range_eq_add_Ico _ (Nat.succ_pos s)]
  have h0 : scalarAlpha.coeff (4 * 0 ^ 2) * g.coeff (2 * k - 4 * 0 ^ 2) ≤ 2 := by
    rw [show 4 * 0 ^ 2 = 4 * 0 by norm_num, scalarAlpha_def, coeff_expand_mul, phiSeries_def,
      coeff_ramanujanPhi_zero, one_mul]
    exact hg2 _
  have hrest : ∑ r ∈ Ico 1 (s + 1),
      scalarAlpha.coeff (4 * r ^ 2) * g.coeff (2 * k - 4 * r ^ 2) ≤ 4 * (s : ℤ) := by
    calc ∑ r ∈ Ico 1 (s + 1), scalarAlpha.coeff (4 * r ^ 2) * g.coeff (2 * k - 4 * r ^ 2)
        ≤ ∑ _r ∈ Ico 1 (s + 1), (4 : ℤ) := by
          refine sum_le_sum fun r _ ↦ ?_
          have h1 : scalarAlpha.coeff (4 * r ^ 2) ≤ 2 := by
            rw [scalarAlpha_def, coeff_expand_mul]; exact coeff_phiSeries_le_two _
          have h1nn := isNonnegZ_iff.mp isNonnegZ_scalarAlpha (4 * r ^ 2)
          have h2nn := isNonnegZ_iff.mp hgnn (2 * k - 4 * r ^ 2)
          have h2 := hg2 (2 * k - 4 * r ^ 2)
          nlinarith
      _ = 4 * (s : ℤ) := by simp [Nat.card_Ico]; ring
  linarith

private lemma coeff_scalarBeta_mul_le {g : SeriesZ} (hgnn : IsNonnegZ g)
    (hg2 : ∀ m, g.coeff m ≤ 2) (k : ℕ) :
    (scalarBeta * g).coeff (2 * k) ≤ 4 * (Nat.sqrt (k / 2) : ℤ) + 4 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ scalarBeta.coeff i * g.coeff j)]
  set s := Nat.sqrt (k / 2)
  set F := (range (s + 1)).filter fun r ↦ 4 * r * (r + 1) ≤ 2 * k
  have hsum :
      ∑ i ∈ range (2 * k + 1), scalarBeta.coeff i * g.coeff (2 * k - i) =
        ∑ r ∈ F,
          scalarBeta.coeff (4 * r * (r + 1)) * g.coeff (2 * k - 4 * r * (r + 1)) := by
    symm
    refine sum_of_injOn (fun r ↦ 4 * r * (r + 1))
      (fun r₁ _ r₂ _ heq ↦ by dsimp only at heq; nlinarith)
      (fun r hr ↦ mem_range.mpr (by have := (mem_filter.mp hr).2; dsimp only; omega))
      (fun i hi hnot ↦ ?_) (fun _ _ ↦ rfl)
    have hi_le : i ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases h8 : 8 ∣ i
    · obtain ⟨m, rfl⟩ := h8
      rw [scalarBeta_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
        PowerSeries.coeff_C_mul, coeff_expand_mul, psiSeries_def, coeff_ramanujanPsi]
      dsimp only
      set r := (Nat.sqrt (8 * m + 1) - 1) / 2
      by_cases htri : r * (r + 1) / 2 = m
      · exfalso; apply hnot
        have h4r : 4 * r * (r + 1) = 8 * m := by
          have hev : Even (r * (r + 1)) := Nat.even_mul_succ_self r
          obtain ⟨t, ht⟩ := hev
          rw [ht] at htri
          rw [mul_assoc, ht]; omega
        have hrs : r ≤ s := by
          have h2sq : 2 * (r * r) ≤ k := by nlinarith
          exact Nat.le_sqrt.mpr (by omega)
        exact ⟨r, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩), h4r⟩
      · simp [htri]
    · rw [scalarBeta_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
        PowerSeries.coeff_C_mul, coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ h8, mul_zero, zero_mul]
  rw [hsum]
  calc ∑ r ∈ F, scalarBeta.coeff (4 * r * (r + 1)) * g.coeff (2 * k - 4 * r * (r + 1))
      ≤ ∑ _r ∈ F, (4 : ℤ) := by
        refine sum_le_sum fun r _ ↦ ?_
        have h1 := coeff_scalarBeta_le_two (4 * r * (r + 1))
        have h1nn := isNonnegZ_iff.mp isNonnegZ_scalarBeta (4 * r * (r + 1))
        have h2nn := isNonnegZ_iff.mp hgnn (2 * k - 4 * r * (r + 1))
        have h2 := hg2 (2 * k - 4 * r * (r + 1))
        nlinarith
    _ ≤ ∑ _r ∈ range (s + 1), (4 : ℤ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by norm_num)
    _ = 4 * (s : ℤ) + 4 := by simp; ring

private lemma coeff_l2HPlus_even_le (k : ℕ) :
    l2HPlus.coeff (2 * k) ≤ 8 * (Nat.sqrt (k / 2) : ℤ) + 4 := by
  rw [l2HPlus, mul_add, map_add,
    show scalarAlpha * (PowerSeries.X ^ 2 * scalarB) = PowerSeries.X ^ 2 * (scalarAlpha * scalarB)
      by ring, coeff_X_pow_mul']
  have h1 := coeff_scalarAlpha_mul_le isNonnegZ_scalarA coeff_scalarA_le_two k
  split_ifs with hle
  · have h2k : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [h2k]
    have h2 := coeff_scalarAlpha_mul_le isNonnegZ_scalarB coeff_scalarB_le_two (k - 1)
    have hsq : Nat.sqrt ((k - 1) / 2) ≤ Nat.sqrt (k / 2) := Nat.sqrt_le_sqrt (by omega)
    omega
  · omega

private lemma coeff_l2HMinus_even_le (k : ℕ) :
    l2HMinus.coeff (2 * k) ≤ 8 * (Nat.sqrt (k / 2) : ℤ) + 8 := by
  rw [l2HMinus, mul_add, map_add,
    show scalarBeta * (PowerSeries.X ^ 2 * scalarB) = PowerSeries.X ^ 2 * (scalarBeta * scalarB)
      by ring, coeff_X_pow_mul']
  have h1 := coeff_scalarBeta_mul_le isNonnegZ_scalarA coeff_scalarA_le_two k
  split_ifs with hle
  · have h2k : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [h2k]
    have h2 := coeff_scalarBeta_mul_le isNonnegZ_scalarB coeff_scalarB_le_two (k - 1)
    have hsq : Nat.sqrt ((k - 1) / 2) ≤ Nat.sqrt (k / 2) := Nat.sqrt_le_sqrt (by omega)
    omega
  · omega

private lemma coeff_scalarAlpha_small :
    scalarAlpha.coeff 0 = 1 ∧ scalarAlpha.coeff 1 = 0 ∧ scalarAlpha.coeff 2 = 0 ∧
      scalarAlpha.coeff 3 = 0 ∧ scalarAlpha.coeff 4 = 2 ∧ scalarAlpha.coeff 5 = 0 ∧
      scalarAlpha.coeff 6 = 0 := by
  have h4 : ∀ m, scalarAlpha.coeff (4 * m) = phiSeries.coeff m := fun m ↦ by
    rw [scalarAlpha_def, coeff_expand_mul]
  have hnd : ∀ n, ¬ 4 ∣ n → scalarAlpha.coeff n = 0 := fun n hn ↦ by
    rw [scalarAlpha_def, coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hn]
  refine ⟨?_, hnd 1 (by decide), hnd 2 (by decide), hnd 3 (by decide), ?_, hnd 5 (by decide),
    hnd 6 (by decide)⟩
  · simpa [phiSeries_def] using h4 0
  · simpa [phiSeries_def, coeff_ramanujanPhi] using h4 1

private lemma coeff_scalarBeta_small :
    scalarBeta.coeff 0 = 2 ∧ scalarBeta.coeff 1 = 0 ∧ scalarBeta.coeff 2 = 0 ∧
      scalarBeta.coeff 3 = 0 ∧ scalarBeta.coeff 4 = 0 ∧ scalarBeta.coeff 5 = 0 ∧
      scalarBeta.coeff 6 = 0 := by
  have hnd : ∀ n, ¬ 8 ∣ n → scalarBeta.coeff n = 0 := fun n hn ↦ by
    rw [scalarBeta_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
      PowerSeries.coeff_C_mul, coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ hn, mul_zero]
  refine ⟨?_, hnd 1 (by decide), hnd 2 (by decide), hnd 3 (by decide), hnd 4 (by decide),
    hnd 5 (by decide), hnd 6 (by decide)⟩
  rw [scalarBeta_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul,
    show (0 : ℕ) = 8 * 0 by rfl, coeff_expand_mul, psiSeries_def, coeff_ramanujanPsi]; norm_num

private lemma coeff_scalarA_small :
    scalarA.coeff 0 = 1 ∧ scalarA.coeff 1 = 0 ∧ scalarA.coeff 2 = 2 ∧ scalarA.coeff 3 = 0 ∧
      scalarA.coeff 4 = 0 ∧ scalarA.coeff 5 = 0 ∧ scalarA.coeff 6 = 0 := by
  have h2 : ∀ m, scalarA.coeff (2 * m) = phiSeries.coeff m := fun m ↦ by
    rw [scalarA_def, theta0_def, coeff_expand_mul, ← phiSeries_def]
  have hnd : ∀ n, ¬ 2 ∣ n → scalarA.coeff n = 0 := fun n hn ↦ by
    rw [scalarA_def, theta0_def, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hn]
  refine ⟨?_, hnd 1 (by decide), ?_, hnd 3 (by decide), ?_, hnd 5 (by decide), ?_⟩
  · simpa [phiSeries_def] using h2 0
  · simpa [phiSeries_def, coeff_ramanujanPhi] using h2 1
  · simpa [phiSeries_def, coeff_ramanujanPhi] using h2 2
  · have h3 : Nat.sqrt 3 = 1 := by
      have := Nat.sqrt_le 3; have := Nat.lt_succ_sqrt 3; nlinarith
    rw [show (6 : ℕ) = 2 * 3 by rfl, h2 3, phiSeries_def, coeff_ramanujanPhi, h3]; norm_num

private lemma coeff_scalarB_small :
    scalarB.coeff 0 = 2 ∧ scalarB.coeff 1 = 0 ∧ scalarB.coeff 2 = 0 ∧ scalarB.coeff 3 = 0 ∧
      scalarB.coeff 4 = 2 ∧ scalarB.coeff 5 = 0 ∧ scalarB.coeff 6 = 0 := by
  have h4 : ∀ m, scalarB.coeff (4 * m) = 2 * psiSeries.coeff m := fun m ↦ by
    rw [scalarB_def, theta1_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
      PowerSeries.coeff_C_mul, coeff_expand_mul, ← psiSeries_def]
  have hnd : ∀ n, ¬ 4 ∣ n → scalarB.coeff n = 0 := fun n hn ↦ by
    rw [scalarB_def, theta1_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
      PowerSeries.coeff_C_mul, coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hn, mul_zero]
  refine ⟨?_, hnd 1 (by decide), hnd 2 (by decide), hnd 3 (by decide), ?_, hnd 5 (by decide),
    hnd 6 (by decide)⟩
  · simpa [psiSeries_def, coeff_ramanujanPsi] using h4 0
  · have h9 : Nat.sqrt 9 = 3 := by rw [show (9 : ℕ) = 3 * 3 by rfl, Nat.sqrt_eq]
    rw [show (4 : ℕ) = 4 * 1 by rfl, h4 1, psiSeries_def, coeff_ramanujanPsi]
    dsimp only; rw [show 8 * 1 + 1 = 9 by rfl, h9]; norm_num

private lemma coeff_l2HPlus_small :
    l2HPlus.coeff 0 = 1 ∧ l2HPlus.coeff 2 = 4 ∧ l2HPlus.coeff 4 = 2 ∧ l2HPlus.coeff 6 = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [l2HPlus, PowerSeries.coeff_mul] <;>
    simp [Finset.Nat.antidiagonal_succ, coeff_X_pow_mul',
      coeff_scalarAlpha_small, coeff_scalarA_small, coeff_scalarB_small]

private lemma coeff_l2HMinus_small :
    l2HMinus.coeff 0 = 2 ∧ l2HMinus.coeff 2 = 8 ∧ l2HMinus.coeff 4 = 0 ∧ l2HMinus.coeff 6 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [l2HMinus, PowerSeries.coeff_mul] <;>
    simp [Finset.Nat.antidiagonal_succ, coeff_X_pow_mul',
      coeff_scalarBeta_small, coeff_scalarA_small, coeff_scalarB_small]

private lemma coeff_X_mul' (f : SeriesZ) (n : ℕ) :
    (PowerSeries.X * f).coeff n = if 1 ≤ n then f.coeff (n - 1) else 0 := by
  rw [← pow_one (PowerSeries.X : SeriesZ), coeff_X_pow_mul']

private lemma isNonnegZ_sub_const_of_coeff_zero {f : SeriesZ} (hf : IsNonnegZ f) {c : ℤ}
    (h0 : c ≤ f.coeff 0) : IsNonnegZ (f - PowerSeries.C c) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [map_sub, PowerSeries.coeff_C]
    split_ifs with hn
    · subst hn; linarith
    · rw [sub_zero]; exact isNonnegZ_iff.mp hf n

private lemma isNonnegZ_scalarB_add_X_scalarA_sub :
    IsNonnegZ (scalarB + PowerSeries.X * scalarA - (2 + PowerSeries.X)) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [map_sub, map_add, map_add, coeff_X_mul', PowerSeries.coeff_X,
      show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C]
    cases n with
    | zero => simp [coeff_scalarB_small]
    | succ m =>
      cases m with
      | zero => simp [coeff_scalarB_small, coeff_scalarA_small]
      | succ k =>
        have hb := isNonnegZ_iff.mp isNonnegZ_scalarB (k + 2)
        have ha := isNonnegZ_iff.mp isNonnegZ_scalarA (k + 1)
        simp; linarith

private lemma coeff_scalarG_ge_sum_Q3 {n : ℕ} (hn : 1 ≤ n) :
    scalarQ3.coeff n + scalarQ3.coeff (n - 1) ≤ scalarG.coeff n := by
  have h := isNonnegZ_iff.mp isNonnegZ_scalarG_sub n
  rw [map_sub, add_mul, one_mul, map_add, coeff_X_mul'] at h
  simp only [hn, ↓reduceIte] at h
  linarith

private lemma isNonnegZ_l2HPlus : IsNonnegZ l2HPlus :=
  isNonnegZ_mul isNonnegZ_scalarAlpha
    (isNonnegZ_add isNonnegZ_scalarA (isNonnegZ_mul (isNonnegZ_X_pow 2) isNonnegZ_scalarB))

private lemma isNonnegZ_l2HMinus : IsNonnegZ l2HMinus :=
  isNonnegZ_mul isNonnegZ_scalarBeta
    (isNonnegZ_add isNonnegZ_scalarA (isNonnegZ_mul (isNonnegZ_X_pow 2) isNonnegZ_scalarB))

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-odd-spectrum`): $[x] F_+ = -1$. -/
theorem coeff_l2OddPlus_one : l2OddPlus.coeff 1 = -1 := by
  rw [l2OddPlus_eq_decomp, map_sub, map_add,
    show PowerSeries.X ^ 2 * scalarBeta * (scalarB + PowerSeries.X * scalarA) * scalarG =
        PowerSeries.X ^ 2 * (scalarBeta * (scalarB + PowerSeries.X * scalarA) * scalarG) by ring,
    coeff_X_pow_mul', coeff_X_mul', PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_l2HPlus_small, coeff_l2HPlus_odd 0,
    coeff_scalarV_zero, coeff_scalarV_one]

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-odd-spectrum`): $F_+ + x \ge 0$. -/
theorem isNonnegZ_l2OddPlus_add_X : IsNonnegZ (l2OddPlus + PowerSeries.X) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  have hMge : IsNonnegZ (PowerSeries.X ^ 2 * scalarBeta * (scalarB + PowerSeries.X * scalarA) *
      scalarG - (4 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * scalarG) := by
    have hbeta : IsNonnegZ (scalarBeta - PowerSeries.C 2) :=
      isNonnegZ_sub_const_of_coeff_zero isNonnegZ_scalarBeta (by rw [coeff_scalarBeta_small.1])
    have hrew :
        PowerSeries.X ^ 2 * scalarBeta * (scalarB + PowerSeries.X * scalarA) * scalarG -
            (4 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * scalarG =
          PowerSeries.X ^ 2 *
              ((scalarBeta - PowerSeries.C 2) * (scalarB + PowerSeries.X * scalarA) +
                PowerSeries.C 2 * (scalarB + PowerSeries.X * scalarA - (2 + PowerSeries.X))) *
            scalarG := by
      rw [show (PowerSeries.C (2 : ℤ) : SeriesZ) = 2 by simp]; ring
    rw [hrew]
    exact isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_X_pow 2) (isNonnegZ_add
      (isNonnegZ_mul hbeta (isNonnegZ_add isNonnegZ_scalarB
        (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA)))
      (isNonnegZ_mul (isNonnegZ_C (by norm_num)) isNonnegZ_scalarB_add_X_scalarA_sub)))
      isNonnegZ_scalarG
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [map_add, l2OddPlus_eq_decomp, map_sub, map_add, coeff_X_mul']
    have hsub : (if 1 ≤ k + k then l2HPlus.coeff (k + k - 1) else 0) = 0 := by
      split_ifs with h1
      · have hodd : k + k - 1 = 2 * (k - 1) + 1 := by omega
        rw [hodd, coeff_l2HPlus_odd]
      · rfl
    have h1 := isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_l2HPlus isNonnegZ_scalarV) (k + k)
    have h2 := isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_X_pow 2)
      isNonnegZ_scalarBeta) (isNonnegZ_add isNonnegZ_scalarB
        (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA))) isNonnegZ_scalarG) (k + k)
    have h3 := isNonnegZ_iff.mp isNonnegZ_X (k + k)
    linarith
  · by_cases hk0 : k = 0
    · subst hk0
      rw [show 2 * 0 + 1 = 1 by rfl, map_add, coeff_l2OddPlus_one, PowerSeries.coeff_X]; norm_num
    · rw [map_add, l2OddPlus_eq_decomp, map_sub, map_add, coeff_X_mul',
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
        show 2 * k + 1 - 1 = 2 * k by omega]
      have hV := isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_l2HPlus isNonnegZ_scalarV) (2 * k + 1)
      have hX := isNonnegZ_iff.mp isNonnegZ_X (2 * k + 1)
      have hM := isNonnegZ_iff.mp hMge (2 * k + 1)
      rw [map_sub, add_mul, map_add,
        show (4 : SeriesZ) * PowerSeries.X ^ 2 * scalarG =
            PowerSeries.C 4 * (PowerSeries.X ^ 2 * scalarG) by simp; ring,
        show (2 : SeriesZ) * PowerSeries.X ^ 3 * scalarG =
            PowerSeries.C 2 * (PowerSeries.X ^ 3 * scalarG) by simp; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
        show 2 * k + 1 - 2 = 2 * k - 1 by omega, show 2 * k + 1 - 3 = 2 * k - 2 by omega] at hM
      have hGnn := isNonnegZ_iff.mp isNonnegZ_scalarG (2 * k - 2)
      by_cases hk4 : 4 ≤ k
      · have hH := coeff_l2HPlus_even_le k
        have hG := coeff_scalarG_ge_sum_Q3 (n := 2 * k - 1) (by omega)
        have hQ1 := coeff_scalarQ3_ge (n := 2 * k - 1) (by omega)
        have hQ2 := coeff_scalarQ3_ge (n := 2 * k - 2) (by omega)
        have hdiv1 : ((2 * k - 1) / 2 : ℕ) = k - 1 := by omega
        have hdiv2 : ((2 * k - 2) / 2 : ℕ) = k - 1 := by omega
        rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hG
        rw [hdiv1] at hQ1; rw [hdiv2] at hQ2
        have hsq : 8 * (Nat.sqrt (k / 2) : ℤ) + 4 ≤ 8 * (k : ℤ) - 16 := by
          set s := Nat.sqrt (k / 2)
          have hsqle : s * s ≤ k / 2 := Nat.sqrt_le (k / 2)
          by_cases hk5 : 5 ≤ k
          · have h2s : 2 * (s * s) ≤ k := by omega
            have h2sZ : (2 * (s * s) : ℤ) ≤ (k : ℤ) := by exact_mod_cast h2s
            have hle : (s : ℤ) ≤ (k : ℤ) - 3 := by nlinarith
            linarith
          · have hk4eq : k = 4 := by omega
            subst hk4eq; norm_num [s]
        have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hk1] at hQ1 hQ2
        linarith
      · have hk1 : 1 ≤ k := by omega
        interval_cases k
        · simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hV hX hM ⊢
          have := coeff_l2HPlus_small.2.1; have := coeff_scalarG_one; have := coeff_scalarG_zero
          linarith
        · simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hV hX hM hGnn ⊢
          have := coeff_l2HPlus_small.2.2.1; have := coeff_scalarG_three; linarith
        · simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hV hX hM hGnn ⊢
          have := coeff_l2HPlus_small.2.2.2; have := coeff_scalarG_five; linarith

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-odd-spectrum`): $[x^4] F_- = -2$. -/
theorem coeff_l2OddMinus_four : l2OddMinus.coeff 4 = -2 := by
  rw [l2OddMinus_eq_decomp, coeff_X_mul', ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
    show 4 - 1 = 3 by rfl, map_sub, map_add, coeff_X_mul',
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)), show 3 - 1 = 2 by rfl]
  have hP3 : l2PMinus.coeff 3 = 4 := by
    have hal : ∀ n ≤ 3, (scalarAlpha * (scalarB + PowerSeries.X * scalarA)).coeff n =
        if n = 0 then 2 else if n = 1 then 1 else if n = 3 then 2 else 0 := by
      intro n hn; rw [PowerSeries.coeff_mul]
      interval_cases n <;>
        simp [Finset.Nat.antidiagonal_succ, coeff_X_mul', coeff_scalarAlpha_small,
          coeff_scalarA_small, coeff_scalarB_small]
    rw [l2PMinus, PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hal, coeff_scalarG_zero, coeff_scalarG_one,
      coeff_scalarG_two, coeff_scalarG_three]
  have hHV3 : (l2HMinus * scalarV).coeff 3 = 2 := by
    rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, coeff_l2HMinus_small, coeff_l2HMinus_odd 0,
      coeff_l2HMinus_odd 1, coeff_scalarV_zero, coeff_scalarV_one, coeff_scalarV_three]
  rw [hP3, hHV3, coeff_l2HMinus_small.2.1]; norm_num

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-odd-spectrum`): $F_- + 2 x^4 \ge 0$. -/
theorem isNonnegZ_l2OddMinus_add_two_X_pow_four :
    IsNonnegZ (l2OddMinus + 2 * PowerSeries.X ^ 4) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  have hPge : IsNonnegZ (l2PMinus - (2 + PowerSeries.X) * scalarG) := by
    have hal : IsNonnegZ (scalarAlpha - PowerSeries.C 1) :=
      isNonnegZ_sub_const_of_coeff_zero isNonnegZ_scalarAlpha (by rw [coeff_scalarAlpha_small.1])
    have hrew :
        l2PMinus - (2 + PowerSeries.X) * scalarG =
          ((scalarAlpha - PowerSeries.C 1) * (scalarB + PowerSeries.X * scalarA) +
            (scalarB + PowerSeries.X * scalarA - (2 + PowerSeries.X))) * scalarG := by
      rw [l2PMinus, show (PowerSeries.C (1 : ℤ) : SeriesZ) = 1 by simp]; ring
    rw [hrew]
    exact isNonnegZ_mul (isNonnegZ_add
      (isNonnegZ_mul hal (isNonnegZ_add isNonnegZ_scalarB
        (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA)))
      isNonnegZ_scalarB_add_X_scalarA_sub) isNonnegZ_scalarG
  cases n with
  | zero =>
    rw [map_add, l2OddMinus_eq_decomp, coeff_X_mul',
      show (2 : SeriesZ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul, coeff_X_pow]
    norm_num
  | succ m =>
    by_cases hm3 : m = 3
    · subst hm3
      rw [map_add, coeff_l2OddMinus_four, show (2 : SeriesZ) = PowerSeries.C 2 by simp,
        PowerSeries.coeff_C_mul, coeff_X_pow]
      norm_num
    · rw [map_add, l2OddMinus_eq_decomp, coeff_X_mul',
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)), Nat.add_sub_cancel,
        map_sub, map_add, coeff_X_mul']
      have hX4 : 0 ≤ (2 * PowerSeries.X ^ 4 : SeriesZ).coeff (m + 1) := by
        simpa using
          isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_natCast 2) (isNonnegZ_X_pow 4)) (m + 1)
      have hHV := isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_l2HMinus isNonnegZ_scalarV) m
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hsub : (if 1 ≤ k + k then l2HMinus.coeff (k + k - 1) else 0) = 0 := by
          split_ifs with h1
          · rw [show k + k - 1 = 2 * (k - 1) + 1 by omega, coeff_l2HMinus_odd]
          · rfl
        have hP := isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_scalarAlpha
          (isNonnegZ_add isNonnegZ_scalarB (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA)))
          isNonnegZ_scalarG) (k + k)
        change 0 ≤ l2PMinus.coeff (k + k) at hP
        linarith
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
          show 2 * k + 1 - 1 = 2 * k by omega]
        have hP := isNonnegZ_iff.mp hPge (2 * k + 1)
        rw [map_sub, add_mul, map_add,
          show (2 : SeriesZ) * scalarG = PowerSeries.C 2 * scalarG by simp,
          PowerSeries.coeff_C_mul, coeff_X_mul',
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
          show 2 * k + 1 - 1 = 2 * k by omega] at hP
        by_cases hk4 : 4 ≤ k
        · have hH := coeff_l2HMinus_even_le k
          have hG1 := coeff_scalarG_ge_sum_Q3 (n := 2 * k + 1) (by omega)
          have hG0 := coeff_scalarG_ge_sum_Q3 (n := 2 * k) (by omega)
          rw [show 2 * k + 1 - 1 = 2 * k by omega] at hG1
          have hQ2 := coeff_scalarQ3_ge (n := 2 * k + 1) (by omega)
          have hQ1 := coeff_scalarQ3_ge (n := 2 * k) (by omega)
          have hQ0 := coeff_scalarQ3_ge (n := 2 * k - 1) (by omega)
          rw [show (2 * k + 1) / 2 = k by omega] at hQ2
          rw [show (2 * k) / 2 = k by omega] at hQ1
          rw [show (2 * k - 1) / 2 = k - 1 by omega] at hQ0
          have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [hk1] at hQ0
          have hsq : 8 * (Nat.sqrt (k / 2) : ℤ) + 8 ≤ 6 * (k : ℤ) - 7 := by
            set s := Nat.sqrt (k / 2)
            have hsqle : s * s ≤ k / 2 := Nat.sqrt_le (k / 2)
            by_cases hk5 : 5 ≤ k
            · have h2s : 2 * (s * s) ≤ k := by omega
              have h2sZ : (2 * (s * s) : ℤ) ≤ (k : ℤ) := by exact_mod_cast h2s
              nlinarith
            · have hk4eq : k = 4 := by omega
              subst hk4eq; norm_num [s]
          linarith
        · interval_cases k
          · simp only [mul_zero, zero_add] at hX4 hHV hP ⊢
            have := coeff_l2HMinus_small.1; have := coeff_scalarG_one; have := coeff_scalarG_zero
            linarith
          · exact False.elim (hm3 rfl)
          · simp only [Nat.reduceMul, Nat.reduceAdd] at hX4 hHV hP ⊢
            have := coeff_l2HMinus_small.2.2.1; have hG5 := isNonnegZ_iff.mp isNonnegZ_scalarG 5
            have hG4 := isNonnegZ_iff.mp isNonnegZ_scalarG 4; linarith
          · simp only [Nat.reduceMul, Nat.reduceAdd] at hX4 hHV hP ⊢
            have := coeff_l2HMinus_small.2.2.2; have := coeff_scalarG_seven
            have := coeff_scalarG_six; linarith

end Papers.arxiv_2610_28186
