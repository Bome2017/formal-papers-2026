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
# Sharp Compensated One-Factor Kernel

Formalization of Section 8 (`subsec:compensated-one-factor`, Proposition
`prop:two-slot-compensation`) of `arXiv:2610.28186`: exact nonnegativity threshold for the
compensated one-factor kernel
$\mathcal{C}_c(u, q) = (\Theta^{(2)} - q \Theta^{(0)} + c q^6 (1 - q^2) \Theta^{(2)}) / D(q)$.

## Main declarations

- `compensatedKernel`, `compensatedKernel_def`, `compensatedKernel_eq`: the family
  $\mathcal{C}_c = \mathsf{A}' + c q^6 \mathsf{E}$.
- `isNonnegUQ_compensatedKernel_two`, `isNonnegUQ_kernelA'_add_two_kernelE`: positivity of
  $\mathcal{C}_2 = \mathsf{A}' + 2 q^6 \mathsf{E}$ via quartic slices and coefficient allocation.
- `coeff_zero_compensatedKernel_six`: exact coefficient $[u^0 q^6] \mathcal{C}_c = c - 2$.
- `isNonnegUQ_compensatedKernel_iff`: Proposition `prop:two-slot-compensation`,
  $\mathcal{C}_c \ge 0 \iff c \ge 2$.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 8:
  Proposition `prop:two-slot-compensation` and Equations `eq:compensated-quartic-slices` through
  `eq:compensated-negative-part`.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Definition of the compensated one-factor kernel -/

/-- The compensated one-factor kernel
$\mathcal{C}_c(u, q) = (\Theta^{(2)} - q \Theta^{(0)} + c q^6 (1 - q^2) \Theta^{(2)}) / D(q)$
(Section 8, Proposition `prop:two-slot-compensation`). -/
noncomputable def compensatedKernel (c : ℕ) : SeriesUQ :=
  (thetaK 2 - PowerSeries.X * thetaK 0 +
    (c : SeriesUQ) * PowerSeries.X ^ 6 * (1 - PowerSeries.X ^ 2) * thetaK 2) * eulerDInvUQ

/-- Definitional formula for `compensatedKernel`. -/
lemma compensatedKernel_def (c : ℕ) :
    compensatedKernel c =
      (thetaK 2 - PowerSeries.X * thetaK 0 +
        (c : SeriesUQ) * PowerSeries.X ^ 6 * (1 - PowerSeries.X ^ 2) * thetaK 2) *
        eulerDInvUQ := by rfl

/-- Decomposition $\mathcal{C}_c = \mathsf{A}' + c q^6 \mathsf{E}$. -/
lemma compensatedKernel_eq (c : ℕ) :
    compensatedKernel c = kernelA' + (c : SeriesUQ) * PowerSeries.X ^ 6 * kernelE := by
  rw [compensatedKernel_def, kernelA'_def, kernelE_def]; ring

/-! ### Elementary coefficient and nonnegativity helpers -/

private lemma coeff_mul_ge_term {f g : SeriesZ} (hf : IsNonnegZ f) (hg : IsNonnegZ g)
    {a b n : ℕ} (hab : a + b = n) : f.coeff a * g.coeff b ≤ (f * g).coeff n := by
  rw [PowerSeries.coeff_mul]
  exact single_le_sum (a := (a, b))
    (fun x _ ↦ mul_nonneg (isNonnegZ_iff.mp hf x.1) (isNonnegZ_iff.mp hg x.2))
    (mem_antidiagonal.mpr hab)

private lemma coeff_mul_ge_two_terms {f g : SeriesZ} (hf : IsNonnegZ f) (hg : IsNonnegZ g)
    {a₁ b₁ a₂ b₂ n : ℕ} (h1 : a₁ + b₁ = n) (h2 : a₂ + b₂ = n) (hne : a₁ ≠ a₂) :
    f.coeff a₁ * g.coeff b₁ + f.coeff a₂ * g.coeff b₂ ≤ (f * g).coeff n := by
  rw [PowerSeries.coeff_mul]
  have hsub : ({(a₁, b₁), (a₂, b₂)} : Finset (ℕ × ℕ)) ⊆ antidiagonal n := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_antidiagonal.mpr ‹_›
  have hle := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
    mul_nonneg (isNonnegZ_iff.mp hf x.1) (isNonnegZ_iff.mp hg x.2)
  rwa [sum_pair (fun h ↦ hne (congrArg Prod.fst h))] at hle

private lemma isNonnegZ_sub_one {f : SeriesZ} (hf : IsNonnegZ f) (h0 : 1 ≤ f.coeff 0) :
    IsNonnegZ (f - 1) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [map_sub, PowerSeries.coeff_one]; split_ifs with h
    · subst h; linarith
    · rw [sub_zero]; exact isNonnegZ_iff.mp hf n

private lemma one_sub_X_mul_eulerEInv : (1 - X) * eulerEInv = scalarQ2 := by
  rw [← eulerProd_const_one, show (X : SeriesZ) = X ^ 1 by simp,
    one_sub_X_pow_mul_eulerProd le_rfl le_rfl, scalarQ2_def]
  exact eulerProd_congr fun k hk ↦ by
    by_cases hk1 : k = 1
    · subst hk1; simp [Function.update]
    · simp [Function.update, hk1, show 2 ≤ k by omega]

private lemma isNonnegUQ_kernelE : IsNonnegUQ kernelE := by
  have hfac : (1 - (X : SeriesUQ) ^ 2) * eulerDInvUQ =
      liftZToUQ (expand 2 (NeZero.ne 2) scalarQ2) := by
    rw [eulerDInvUQ_def, eulerDInv_def, ← one_sub_X_mul_eulerEInv, map_mul, map_sub, map_one,
      expand_X, map_mul, map_sub, map_one, map_pow, liftZToUQ_X]
  rw [kernelE_def, show (1 - (X : SeriesUQ) ^ 2) * thetaK 2 * eulerDInvUQ =
      thetaK 2 * ((1 - X ^ 2) * eulerDInvUQ) by ring, hfac]
  exact isNonnegUQ_mul (isNonnegUQ_thetaK 2)
    (isNonnegUQ_liftZToUQ (isNonnegZ_expand (NeZero.ne 2) isNonnegZ_scalarQ2))

private lemma coeff_psiSeries_le_one (k : ℕ) : psiSeries.coeff k ≤ 1 := by
  rw [psiSeries_def, coeff_ramanujanPsi]; dsimp only; split_ifs <;> norm_num

private lemma coeff_psiSeries_small :
    psiSeries.coeff 0 = 1 ∧ psiSeries.coeff 1 = 1 ∧ psiSeries.coeff 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [psiSeries_def]
  · simpa [psiSeries_def] using coeff_ramanujanPsi_tri ℤ 1
  · rw [psiSeries_def]
    exact coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ by
      rcases le_or_gt k 2 with hk2 | hk2
      · interval_cases k <;> simp at hk
      · have : 3 ≤ k := hk2
        have hmul : 6 ≤ k * (k + 1) := by nlinarith
        omega

private lemma coeff_thetaT0_small :
    thetaT0.coeff 0 = 1 ∧ thetaT0.coeff 1 = 0 ∧ thetaT0.coeff 2 = 1 ∧ thetaT0.coeff 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [thetaT0_def, show (0 : ℕ) = 2 * 0 by rfl, coeff_expand_mul, coeff_psiSeries_small.1]
  · rw [thetaT0_def]; exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide)
  · have h := coeff_expand_mul 2 (NeZero.ne 2) psiSeries 1
    simpa [thetaT0_def, coeff_psiSeries_small.2.1] using h
  · rw [thetaT0_def]; exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide)

private lemma coeff_scalarA_small :
    scalarA.coeff 0 = 1 ∧ scalarA.coeff 1 = 0 ∧ scalarA.coeff 2 = 2 ∧ scalarA.coeff 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scalarA_def, coeff_theta0_zero]
  · rw [scalarA_def]; exact coeff_theta0_eq_zero fun r hr ↦ by omega
  · rw [scalarA_def]; simpa using coeff_theta0_two_mul_sq (r := 1) one_pos
  · rw [scalarA_def]; exact coeff_theta0_eq_zero fun r hr ↦ by omega

private lemma coeff_scalarB_small :
    scalarB.coeff 0 = 2 ∧ scalarB.coeff 1 = 0 ∧ scalarB.coeff 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [scalarB_def, coeff_theta1_zero]
  · rw [scalarB_def]; exact coeff_theta1_eq_zero fun r hr ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | h <;> nlinarith
  · rw [scalarB_def]; exact coeff_theta1_eq_zero fun r hr ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | h <;> nlinarith

private lemma coeff_scalarAlpha_small :
    scalarAlpha.coeff 0 = 1 ∧ scalarAlpha.coeff 1 = 0 ∧ scalarAlpha.coeff 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [scalarAlpha_def, show (0 : ℕ) = 4 * 0 by rfl, coeff_expand_mul, phiSeries_def,
      coeff_ramanujanPhi_zero]
  · rw [scalarAlpha_def]; exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)
  · rw [scalarAlpha_def]; exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)

private lemma coeff_scalarBeta_small :
    scalarBeta.coeff 0 = 2 ∧ scalarBeta.coeff 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [scalarBeta_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
      PowerSeries.coeff_C_mul, show (0 : ℕ) = 8 * 0 by rfl, coeff_expand_mul,
      coeff_psiSeries_small.1, mul_one]
  · rw [scalarBeta_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
      PowerSeries.coeff_C_mul, coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ (by decide), mul_zero]

private lemma coeff_scalarG_ge_linear {n : ℕ} (hn : 7 ≤ n) :
    (n : ℤ) - 3 ≤ scalarG.coeff n := by
  have hsub := isNonnegZ_iff.mp isNonnegZ_scalarG_sub n
  rw [map_sub, add_mul, one_mul, map_add, ← pow_one (X : SeriesZ), coeff_X_pow_mul',
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega : 1 ≤ n))] at hsub
  have hq1 := coeff_scalarQ3_ge (by omega : 6 ≤ n)
  have hq2 := coeff_scalarQ3_ge (by omega : 6 ≤ n - 1)
  omega

/-! ### Quartic factorization $\mathcal{C}_2 = S(u, q) \mathcal{R}$ and slice formulas -/

private noncomputable def c0R : SeriesZ := -X * eulerDInv
private noncomputable def c2R : SeriesZ := (1 + 2 * X ^ 6 - 2 * X ^ 8) * eulerDInv

private noncomputable def compR : SeriesUQ :=
  liftZToUQ c0R * thetaU 4 0 + liftZToUQ c2R * thetaU 4 2 + liftZToUQ 0 * thetaU 4 4

private noncomputable def sliceFe : SeriesZ :=
  thetaT0 * ((1 + 2 * X ^ 3 - 2 * X ^ 4) * phiSeries ^ 2 - 4 * X * thetaT0 ^ 2) * eulerEInv

private noncomputable def sliceFplus : SeriesZ :=
  (2 * (1 + 2 * X ^ 3 - 2 * X ^ 4) * phiSeries * thetaT0 ^ 2 - halfP3SubM3) * eulerEInv

private noncomputable def sliceFminus : SeriesZ :=
  (2 * (1 + 2 * X ^ 3 - 2 * X ^ 4) * phiSeries * thetaT0 ^ 2 - halfP3AddM3) * eulerEInv

private noncomputable def sliceZ : SeriesZ := scalarB * scalarG - scalarA + 2 * X ^ 2
private noncomputable def sliceW : SeriesZ := phiSeries ^ 2 * scalarQ2
private noncomputable def sliceC : SeriesZ := 2 * X ^ 3 * phiSeries * scalarA * scalarB * scalarQ2

private lemma compensatedKernel_two_eq_quintic :
    compensatedKernel 2 =
      liftZToUQ c0R * thetaK 0 + liftZToUQ c2R * thetaK 2 + liftZToUQ 0 * thetaK 4 := by
  rw [compensatedKernel_def, c0R, c2R, eulerDInvUQ_def]
  simp only [map_zero, zero_mul, add_zero, map_mul, map_neg, map_sub, map_add, map_one, map_pow,
    map_ofNat, liftZToUQ_X]
  ring

private lemma compensatedKernel_two_eq_thetaS_mul :
    compensatedKernel 2 = thetaS * compR := by
  have hK0 : thetaK 0 = thetaS * thetaU 4 0 := by
    rw [thetaK_def, thetaU_def, thetaU_def]; ring
  have hK2 : thetaK 2 = thetaS * thetaU 4 2 := by
    rw [thetaK_def, thetaU_def, thetaU_def]; ring
  rw [compensatedKernel_two_eq_quintic, compR, hK0, hK2]
  simp only [map_zero, zero_mul, add_zero]; ring

private lemma expand2_poly_eq :
    expand 2 (NeZero.ne 2) (1 + 2 * X ^ 3 - 2 * X ^ 4 : SeriesZ) = 1 + 2 * X ^ 6 - 2 * X ^ 8 := by
  simp only [map_sub, map_add, map_one, map_mul, map_ofNat, map_pow, expand_X]
  ring

private lemma coeffU_zero_compR : coeffU 0 compR = expand 2 (NeZero.ne 2) sliceFe := by
  rw [compR, coeffU_add, coeffU_add, coeffU_liftZToUQ_mul, coeffU_liftZToUQ_mul,
    coeffU_liftZToUQ_mul, zero_mul, add_zero, coeffU_zero_thetaU_4_0, coeffU_zero_thetaU_4_2,
    c0R, c2R, eulerDInv_def, sliceFe, ← expand2_poly_eq]
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, expand_X]
  ring

private lemma coeffU_one_compR : coeffU 1 compR = X * expand 2 (NeZero.ne 2) sliceFplus := by
  rw [compR, coeffU_add, coeffU_add, coeffU_liftZToUQ_mul, coeffU_liftZToUQ_mul,
    coeffU_liftZToUQ_mul, zero_mul, add_zero, coeffU_one_thetaU_4_0, coeffU_one_thetaU_4_2,
    c0R, c2R, eulerDInv_def, sliceFplus, ← expand2_poly_eq]
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, expand_X]
  ring

private lemma coeffU_neg_one_compR :
    coeffU (-1) compR = X * expand 2 (NeZero.ne 2) sliceFminus := by
  rw [compR, coeffU_add, coeffU_add, coeffU_liftZToUQ_mul, coeffU_liftZToUQ_mul,
    coeffU_liftZToUQ_mul, zero_mul, add_zero, coeffU_neg_one_thetaU_4_0, coeffU_neg_one_thetaU_4_2,
    c0R, c2R, eulerDInv_def, sliceFminus, ← expand2_poly_eq]
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, expand_X]
  ring

private lemma coeffU_even_compR {s : ℤ} (hs : Even s) :
    coeffU s compR = X ^ (s ^ 2 / 2).toNat * expand 2 (NeZero.ne 2) sliceFe := by
  have h := coeffU_quartic_comb_even c0R c2R 0 hs
  dsimp only at h
  rw [← compR, coeffU_zero_compR] at h; exact h

private lemma coeffU_one_mod_four_compR (h : ℤ) :
    coeffU (1 + 4 * h) compR =
      X ^ (((1 + 4 * h) ^ 2 + 1) / 2).toNat * expand 2 (NeZero.ne 2) sliceFplus := by
  have hst := coeffU_quartic_comb_one_mod_four c0R c2R 0 h
  dsimp only at hst
  rw [← compR, coeffU_one_compR] at hst
  have hexp : (((1 + 4 * h) ^ 2 + 1) / 2).toNat = (((1 + 4 * h) ^ 2 - 1) / 2).toNat + 1 := by
    have h1 : ((1 + 4 * h) ^ 2 - 1) / 2 = 8 * h ^ 2 + 4 * h := by
      rw [show (1 + 4 * h) ^ 2 - 1 = 2 * (8 * h ^ 2 + 4 * h) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    have h2 : ((1 + 4 * h) ^ 2 + 1) / 2 = 8 * h ^ 2 + 4 * h + 1 := by
      rw [show (1 + 4 * h) ^ 2 + 1 = 2 * (8 * h ^ 2 + 4 * h + 1) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    have hnn : 0 ≤ 8 * h ^ 2 + 4 * h := by rcases le_or_gt h (-1) with hh | hh <;> nlinarith
    rw [h1, h2]; omega
  rw [hst, hexp, pow_succ]; ring

private lemma coeffU_neg_one_mod_four_compR (h : ℤ) :
    coeffU (-1 + 4 * h) compR =
      X ^ (((-1 + 4 * h) ^ 2 + 1) / 2).toNat * expand 2 (NeZero.ne 2) sliceFminus := by
  have hst := coeffU_quartic_comb_neg_one_mod_four c0R c2R 0 h
  dsimp only at hst
  rw [← compR, coeffU_neg_one_compR] at hst
  have hexp : (((-1 + 4 * h) ^ 2 + 1) / 2).toNat = (((-1 + 4 * h) ^ 2 - 1) / 2).toNat + 1 := by
    have h1 : ((-1 + 4 * h) ^ 2 - 1) / 2 = 8 * h ^ 2 - 4 * h := by
      rw [show (-1 + 4 * h) ^ 2 - 1 = 2 * (8 * h ^ 2 - 4 * h) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    have h2 : ((-1 + 4 * h) ^ 2 + 1) / 2 = 8 * h ^ 2 - 4 * h + 1 := by
      rw [show (-1 + 4 * h) ^ 2 + 1 = 2 * (8 * h ^ 2 - 4 * h + 1) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    have hnn : 0 ≤ 8 * h ^ 2 - 4 * h := by rcases le_or_gt h 0 with hh | hh <;> nlinarith
    rw [h1, h2]; omega
  rw [hst, hexp, pow_succ]; ring

/-! ### Even-slice positivity and capacity bounds (`eq:compensated-even-positive`,
`eq:compensated-capacity`) -/

private lemma sliceFe_eq :
    sliceFe = thetaT0 * (scalarA * scalarV + X * sliceZ + 2 * X ^ 3 * (sliceW - 1)) := by
  rw [sliceFe, sliceZ, sliceW, ← one_sub_X_mul_eulerEInv, scalarV_def, scalarK_def, scalarG_def,
    scalarL_def]
  linear_combination
    thetaT0 * eulerEInv * phiSeries_sq_eq -
    thetaT0 * (2 * X * eulerEInv) * two_mul_thetaT0_sq_eq

private lemma coeff_sliceZ_zero : sliceZ.coeff 0 = 1 := by
  rw [sliceZ, map_add, map_sub, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
    coeff_scalarB_small.1, coeff_scalarG_zero, coeff_scalarA_small.1,
    show (2 : SeriesZ) * X ^ 2 = X ^ 2 * PowerSeries.C 2 by simp [mul_comm], coeff_X_pow_mul']
  norm_num

private lemma isNonnegZ_sliceZ : IsNonnegZ sliceZ := by
  classical
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [sliceZ, map_add, map_sub]
  have h2x : (2 * (X : SeriesZ) ^ 2).coeff n = if n = 2 then 2 else 0 := by
    rw [show (2 : SeriesZ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul, coeff_X_pow]
    split_ifs <;> norm_num
  have hbg_nn := isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_scalarB isNonnegZ_scalarG) n
  have ha : scalarA.coeff n =
      if n = 0 then 1 else if ∃ r : ℕ, 0 < r ∧ 2 * r ^ 2 = n then 2 else 0 := by
    rw [scalarA_def]; exact coeff_theta0 n
  rw [ha, h2x]
  by_cases h0 : n = 0
  · subst h0
    have hbg0 : (scalarB * scalarG).coeff 0 = 2 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
        coeff_scalarB_small.1, coeff_scalarG_zero]; norm_num
    simp [hbg0]
  · by_cases h2 : n = 2
    · subst h2; simp; linarith
    · simp only [h0, h2, ↓reduceIte, add_zero]
      split_ifs with hex
      · obtain ⟨r, hr, rfl⟩ := hex
        have hr2 : 2 ≤ r := by
          rcases lt_or_ge r 2 with hlt | hge
          · have : r = 1 := by omega
            subst this; exact absurd rfl h2
          · exact hge
        have hn7 : 7 ≤ 2 * r ^ 2 := by nlinarith
        have hbg : 2 * scalarG.coeff (2 * r ^ 2) ≤ (scalarB * scalarG).coeff (2 * r ^ 2) := by
          simpa [coeff_scalarB_small.1] using
            coeff_mul_ge_term isNonnegZ_scalarB isNonnegZ_scalarG (zero_add (2 * r ^ 2))
        have hgl := coeff_scalarG_ge_linear hn7
        omega
      · linarith

private lemma isNonnegZ_sliceW_sub_one : IsNonnegZ (sliceW - 1) := by
  refine isNonnegZ_sub_one (isNonnegZ_mul (isNonnegZ_pow isNonnegZ_phiSeries 2) isNonnegZ_scalarQ2)
    ?_
  rw [sliceW, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, sq,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, phiSeries_def,
    coeff_ramanujanPhi_zero, scalarQ2_def, coeff_zero_eulerProd]
  norm_num

private lemma isNonnegZ_sliceFe : IsNonnegZ sliceFe := by
  rw [sliceFe_eq]
  exact isNonnegZ_mul isNonnegZ_thetaT0
    (isNonnegZ_add
      (isNonnegZ_add (isNonnegZ_mul isNonnegZ_scalarA isNonnegZ_scalarV)
        (isNonnegZ_mul isNonnegZ_X isNonnegZ_sliceZ))
      (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_natCast 2) (isNonnegZ_X_pow 3))
        isNonnegZ_sliceW_sub_one))

private lemma coeff_sliceFe_one : sliceFe.coeff 1 = 1 := by
  rw [sliceFe_eq, mul_add, mul_add, map_add, map_add]
  have h1 : (thetaT0 * (scalarA * scalarV)).coeff 1 = 0 := by
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_thetaT0_small,
      coeff_scalarA_small, coeff_scalarV_zero, coeff_scalarV_one]
  have h2 : (thetaT0 * (X * sliceZ)).coeff 1 = 1 := by
    rw [show thetaT0 * (X * sliceZ) = X * (thetaT0 * sliceZ) by ring, coeff_succ_X_mul,
      PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
      coeff_thetaT0_small.1, coeff_sliceZ_zero]; norm_num
  have h3 : (thetaT0 * (2 * X ^ 3 * (sliceW - 1))).coeff 1 = 0 := by
    rw [show thetaT0 * (2 * X ^ 3 * (sliceW - 1)) = X ^ 3 * (2 * thetaT0 * (sliceW - 1)) by ring,
      coeff_X_pow_mul']
    simp
  omega

private lemma two_le_coeff_sliceFe {n : ℕ} (hn : 2 ≤ n) : 2 ≤ sliceFe.coeff n := by
  rw [sliceFe_eq, mul_add, mul_add, map_add, map_add]
  have h1nn := isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_thetaT0
    (isNonnegZ_mul isNonnegZ_scalarA isNonnegZ_scalarV)) n
  have h2nn := isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_thetaT0
    (isNonnegZ_mul isNonnegZ_X isNonnegZ_sliceZ)) n
  have h3nn : 0 ≤ (thetaT0 * (2 * X ^ 3 * (sliceW - 1))).coeff n := by
    simpa using isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_thetaT0
      (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_natCast 2) (isNonnegZ_X_pow 3))
        isNonnegZ_sliceW_sub_one)) n
  have haV_ge : ∀ m : ℕ, scalarV.coeff m ≤ (scalarA * scalarV).coeff m := fun m ↦ by
    simpa [coeff_scalarA_small.1] using
      coeff_mul_ge_term isNonnegZ_scalarA isNonnegZ_scalarV (zero_add m)
  have hTaV_nn : IsNonnegZ (scalarA * scalarV) := isNonnegZ_mul isNonnegZ_scalarA isNonnegZ_scalarV
  by_cases hn2 : n = 2
  · subst hn2
    have h2 := coeff_mul_ge_two_terms isNonnegZ_thetaT0 hTaV_nn (zero_add 2) (add_zero 2)
      (by decide : (0 : ℕ) ≠ 2)
    rw [coeff_thetaT0_small.1, coeff_thetaT0_small.2.2.1, one_mul, one_mul] at h2
    have hv2 := one_le_coeff_scalarV le_rfl
    have hv0 := haV_ge 0; rw [coeff_scalarV_zero] at hv0
    have hge2 := haV_ge 2
    linarith
  · by_cases hn3 : n = 3
    · subst hn3
      have ht1 := coeff_mul_ge_term isNonnegZ_thetaT0 hTaV_nn (zero_add 3)
      rw [coeff_thetaT0_small.1, one_mul] at ht1
      have hv3 := haV_ge 3; rw [coeff_scalarV_three] at hv3
      have ht2 : 1 ≤ (thetaT0 * (X * sliceZ)).coeff 3 := by
        rw [show thetaT0 * (X * sliceZ) = X * (thetaT0 * sliceZ) by ring, coeff_succ_X_mul]
        have htz := coeff_mul_ge_term isNonnegZ_thetaT0 isNonnegZ_sliceZ (add_zero 2)
        rw [coeff_thetaT0_small.2.2.1, coeff_sliceZ_zero] at htz; linarith
      linarith
    · have hn4 : 4 ≤ n := by omega
      have h4 := coeff_mul_ge_two_terms isNonnegZ_thetaT0 hTaV_nn (zero_add n)
        (show 2 + (n - 2) = n by omega) (by decide : (0 : ℕ) ≠ 2)
      rw [coeff_thetaT0_small.1, coeff_thetaT0_small.2.2.1, one_mul, one_mul] at h4
      have hvn := one_le_coeff_scalarV (by omega : 2 ≤ n)
      have hvn2 := one_le_coeff_scalarV (by omega : 2 ≤ n - 2)
      have h1 := haV_ge n; have h2 := haV_ge (n - 2)
      linarith

private lemma coeff_sliceFe_three : sliceFe.coeff 3 = 2 := by
  rw [sliceFe_eq, mul_add, mul_add, map_add, map_add]
  have haV0 : (scalarA * scalarV).coeff 0 = 1 := by
    simp [PowerSeries.coeff_mul, coeff_scalarA_small, coeff_scalarV_zero]
  have haV1 : (scalarA * scalarV).coeff 1 = 0 := by
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_scalarA_small,
      coeff_scalarV_zero, coeff_scalarV_one]
  have haV3 : (scalarA * scalarV).coeff 3 = 1 := by
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_scalarA_small,
      coeff_scalarV_zero, coeff_scalarV_one, coeff_scalarV_three]
  have h1 : (thetaT0 * (scalarA * scalarV)).coeff 3 = 1 := by
    rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, coeff_thetaT0_small, haV1, haV3]
  have hZ2 : sliceZ.coeff 2 = 0 := by
    rw [sliceZ, map_add, map_sub, show (2 : SeriesZ) * X ^ 2 = PowerSeries.C 2 * X ^ 2 by simp,
      PowerSeries.coeff_C_mul, coeff_X_pow]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_scalarB_small,
      coeff_scalarG_zero, coeff_scalarG_one, coeff_scalarG_two, coeff_scalarA_small]
  have h2 : (thetaT0 * (X * sliceZ)).coeff 3 = 1 := by
    rw [show thetaT0 * (X * sliceZ) = X * (thetaT0 * sliceZ) by ring, coeff_succ_X_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_thetaT0_small,
      coeff_sliceZ_zero, hZ2]
  have hW0 : (sliceW - 1).coeff 0 = 0 := by
    rw [map_sub, PowerSeries.coeff_one, sliceW, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, sum_singleton, sq, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, sum_singleton, phiSeries_def, coeff_ramanujanPhi_zero,
      scalarQ2_def, coeff_zero_eulerProd]
    norm_num
  have h3 : (thetaT0 * (2 * X ^ 3 * (sliceW - 1))).coeff 3 = 0 := by
    rw [show thetaT0 * (2 * X ^ 3 * (sliceW - 1)) = X ^ 3 * (2 * thetaT0 * (sliceW - 1)) by ring,
      coeff_X_pow_mul']
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, sum_singleton, hW0, mul_zero]
  omega

/-! ### Odd-slice decompositions and positivity (`eq:compensated-fplus-positive`,
`eq:compensated-fminus-positive`) -/

private lemma sliceFplus_eq :
    sliceFplus =
      scalarAlpha * scalarB * scalarV +
        X * (scalarBeta * scalarA * scalarG - scalarAlpha * scalarB) + sliceC := by
  rw [sliceFplus, sliceC, ← one_sub_X_mul_eulerEInv, halfP3SubM3_def, scalarV_def, scalarK_def,
    scalarG_def, scalarL_def]
  linear_combination
    ((1 + 2 * X ^ 3 - 2 * X ^ 4) * phiSeries * eulerEInv) * two_mul_thetaT0_sq_eq +
    (scalarA * scalarB * eulerEInv) * phiSeries_eq_alpha_add +
    (X * scalarBeta * eulerEInv) * scalarA_sq_eq +
    (X * scalarAlpha * eulerEInv) * scalarB_sq_eq

private lemma sliceFminus_add_eq :
    sliceFminus + 2 * X ^ 2 =
      X * scalarBeta * scalarB * scalarV +
        (scalarAlpha * scalarA * scalarG - X ^ 2 * scalarBeta * scalarB + 2 * X ^ 2) +
        sliceC := by
  rw [sliceFminus, sliceC, ← one_sub_X_mul_eulerEInv, halfP3AddM3_def, scalarV_def, scalarK_def,
    scalarG_def, scalarL_def]
  linear_combination
    ((1 + 2 * X ^ 3 - 2 * X ^ 4) * phiSeries * eulerEInv) * two_mul_thetaT0_sq_eq +
    (scalarA * scalarB * eulerEInv) * phiSeries_eq_alpha_add +
    (scalarAlpha * eulerEInv) * scalarA_sq_eq +
    (X ^ 2 * scalarBeta * eulerEInv) * scalarB_sq_eq

private lemma isNonnegZ_sliceC : IsNonnegZ sliceC := by
  rw [sliceC]
  exact isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul
    (isNonnegZ_mul (isNonnegZ_natCast 2) (isNonnegZ_X_pow 3)) isNonnegZ_phiSeries)
    isNonnegZ_scalarA) isNonnegZ_scalarB) isNonnegZ_scalarQ2

private lemma coeff_mul_psiSeries_le_sum {f : SeriesZ} (hf : IsNonnegZ f) (m : ℕ) :
    (f * psiSeries).coeff m ≤ ∑ k ∈ range (m + 1), f.coeff k := by
  rw [PowerSeries.coeff_mul]
  calc ∑ x ∈ antidiagonal m, f.coeff x.1 * psiSeries.coeff x.2
      ≤ ∑ x ∈ antidiagonal m, f.coeff x.1 :=
        sum_le_sum fun x _ ↦ by
          have := mul_le_mul_of_nonneg_left (coeff_psiSeries_le_one x.2) (isNonnegZ_iff.mp hf x.1)
          linarith
    _ = ∑ k ∈ range (m + 1), f.coeff k := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ ↦ f.coeff a)]

private lemma sum_coeff_phiSeries_le (m : ℕ) :
    ∑ k ∈ range (m + 1), phiSeries.coeff k ≤ 2 * (Nat.sqrt m : ℤ) + 1 := by
  have hsub : (range (m + 1)).filter (fun k ↦ phiSeries.coeff k ≠ 0) ⊆
      (range (Nat.sqrt m + 1)).image (fun r ↦ r ^ 2) := by
    intro k hk
    have hk1 := mem_range.mp (mem_filter.mp hk).1
    have hk2 := (mem_filter.mp hk).2
    rw [phiSeries_def] at hk2
    have hsq : IsSquare k := by
      by_contra h; exact hk2 (coeff_ramanujanPhi_eq_zero ℤ h)
    obtain ⟨r, rfl⟩ := hsq
    refine mem_image.mpr ⟨r, mem_range.mpr ?_, by ring⟩
    have hr : r ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
    omega
  calc ∑ k ∈ range (m + 1), phiSeries.coeff k
      = ∑ k ∈ (range (m + 1)).filter (fun k ↦ phiSeries.coeff k ≠ 0), phiSeries.coeff k :=
        (sum_filter_ne_zero _).symm
    _ ≤ ∑ k ∈ (range (Nat.sqrt m + 1)).image (fun r ↦ r ^ 2), phiSeries.coeff k :=
        sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ isNonnegZ_iff.mp isNonnegZ_phiSeries k
    _ ≤ ∑ r ∈ range (Nat.sqrt m + 1), phiSeries.coeff (r ^ 2) :=
        sum_image_le_of_nonneg fun k _ ↦ isNonnegZ_iff.mp isNonnegZ_phiSeries k
    _ = 2 * (Nat.sqrt m : ℤ) + 1 := by
        rw [sum_range_eq_add_Ico _ (Nat.succ_pos _), zero_pow two_ne_zero, phiSeries_def,
          coeff_ramanujanPhi_zero]
        have hico : ∑ r ∈ Ico 1 (Nat.sqrt m + 1), (ramanujanPhi ℤ).coeff (r ^ 2) =
            ∑ _r ∈ Ico 1 (Nat.sqrt m + 1), (2 : ℤ) :=
          sum_congr rfl fun r hr ↦ coeff_ramanujanPhi_sq ℤ (by have := (mem_Ico.mp hr).1; omega)
        rw [hico, sum_const, Nat.card_Ico]; push_cast; ring

private lemma sum_coeff_thetaT0_le (m : ℕ) :
    ∑ k ∈ range (m + 1), thetaT0.coeff k ≤ (Nat.sqrt m : ℤ) + 1 := by
  have hsub : (range (m + 1)).filter (fun k ↦ thetaT0.coeff k ≠ 0) ⊆
      (range (Nat.sqrt m + 1)).image (fun r ↦ r * (r + 1)) := by
    intro k hk
    have hk1 := mem_range.mp (mem_filter.mp hk).1
    have hk2 := (mem_filter.mp hk).2
    rw [thetaT0_def] at hk2
    have h2 : 2 ∣ k := by
      by_contra h; exact hk2 (coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h)
    obtain ⟨t, rfl⟩ := h2
    rw [coeff_expand_mul, psiSeries_def] at hk2
    have hex : ∃ r : ℕ, r * (r + 1) / 2 = t := by
      by_contra h; push Not at h; exact hk2 (coeff_ramanujanPsi_eq_zero ℤ h)
    obtain ⟨r, hr⟩ := hex
    have hrt : r * (r + 1) = 2 * t := by
      have hdvd : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
      omega
    refine mem_image.mpr ⟨r, mem_range.mpr ?_, hrt⟩
    have hrle : r ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by nlinarith)
    omega
  have hle1 : ∀ k : ℕ, thetaT0.coeff k ≤ 1 := fun k ↦ by
    rw [thetaT0_def]; by_cases h2 : 2 ∣ k
    · obtain ⟨t, rfl⟩ := h2; rw [coeff_expand_mul]; exact coeff_psiSeries_le_one t
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]; norm_num
  calc ∑ k ∈ range (m + 1), thetaT0.coeff k
      = ∑ k ∈ (range (m + 1)).filter (fun k ↦ thetaT0.coeff k ≠ 0), thetaT0.coeff k :=
        (sum_filter_ne_zero _).symm
    _ ≤ ∑ k ∈ (range (Nat.sqrt m + 1)).image (fun r ↦ r * (r + 1)), thetaT0.coeff k :=
        sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ isNonnegZ_iff.mp isNonnegZ_thetaT0 k
    _ ≤ ∑ _r ∈ range (Nat.sqrt m + 1), (1 : ℤ) :=
        le_trans (sum_image_le_of_nonneg fun k _ ↦ isNonnegZ_iff.mp isNonnegZ_thetaT0 k)
          (sum_le_sum fun r _ ↦ hle1 _)
    _ = (Nat.sqrt m : ℤ) + 1 := by simp

private lemma isNonnegZ_beta_a_G_sub_alpha_b :
    IsNonnegZ (scalarBeta * scalarA * scalarG - scalarAlpha * scalarB) := by
  have hab : scalarAlpha * scalarB = 2 * expand 4 (NeZero.ne 4) (phiSeries * psiSeries) := by
    rw [scalarAlpha_def, scalarB_def, theta1_def, ← psiSeries_def, map_mul]; ring
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [map_sub, hab, show (2 : SeriesZ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul]
  have hbaG_nn := isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_scalarBeta
    isNonnegZ_scalarA) isNonnegZ_scalarG) n
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    rw [coeff_expand_mul]
    have hba0 : (scalarBeta * scalarA).coeff 0 = 2 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
        coeff_scalarBeta_small.1, coeff_scalarA_small.1]; norm_num
    have hbaG_ge : 2 * scalarG.coeff (4 * m) ≤ (scalarBeta * scalarA * scalarG).coeff (4 * m) := by
      simpa [hba0] using coeff_mul_ge_term (isNonnegZ_mul isNonnegZ_scalarBeta isNonnegZ_scalarA)
        isNonnegZ_scalarG (zero_add (4 * m))
    by_cases hm0 : m = 0
    · subst hm0
      have hpp0 : (phiSeries * psiSeries).coeff 0 = 1 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton, phiSeries_def,
          coeff_ramanujanPhi_zero, coeff_psiSeries_small.1]; norm_num
      rw [mul_zero] at hbaG_ge ⊢
      rw [coeff_scalarG_zero] at hbaG_ge; linarith
    · by_cases hm1 : m = 1
      · subst hm1
        have hphi0 : phiSeries.coeff 0 = 1 := by rw [phiSeries_def, coeff_ramanujanPhi_zero]
        have hphi1 : phiSeries.coeff 1 = 2 := by
          rw [phiSeries_def]; simpa using coeff_ramanujanPhi_sq ℤ one_ne_zero
        have hpp1 : (phiSeries * psiSeries).coeff 1 = 3 := by
          rw [PowerSeries.coeff_mul]
          simp [Finset.Nat.antidiagonal_succ, -PowerSeries.coeff_zero_eq_constantCoeff,
            hphi0, hphi1, coeff_psiSeries_small]
        rw [mul_one] at hbaG_ge ⊢
        rw [coeff_scalarG_four] at hbaG_ge; linarith
      · have hm2 : 2 ≤ m := by omega
        have hpp := le_trans (coeff_mul_psiSeries_le_sum isNonnegZ_phiSeries m)
          (sum_coeff_phiSeries_le m)
        have hgl := coeff_scalarG_ge_linear (by omega : 7 ≤ 4 * m)
        push_cast at hgl
        have hsq : Nat.sqrt m ≤ m - 1 := by
          have : Nat.sqrt m < m := Nat.sqrt_lt_self (by omega)
          omega
        have hsqZ : (Nat.sqrt m : ℤ) ≤ (m : ℤ) - 1 := by omega
        linarith
  · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4, mul_zero]; linarith

private lemma isNonnegZ_sliceFplus : IsNonnegZ sliceFplus := by
  rw [sliceFplus_eq]
  exact isNonnegZ_add
    (isNonnegZ_add
      (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_scalarAlpha isNonnegZ_scalarB) isNonnegZ_scalarV)
      (isNonnegZ_mul isNonnegZ_X isNonnegZ_beta_a_G_sub_alpha_b))
    isNonnegZ_sliceC

private lemma isNonnegZ_alpha_a_G_sub_beta_b :
    IsNonnegZ (scalarAlpha * scalarA * scalarG - X ^ 2 * scalarBeta * scalarB + 2 * X ^ 2) := by
  have hbb : scalarBeta * scalarB = 4 * expand 4 (NeZero.ne 4) (thetaT0 * psiSeries) := by
    have hexp : expand 4 (NeZero.ne 4) thetaT0 = expand 8 (NeZero.ne 8) psiSeries := by
      ext k; by_cases h8 : 8 ∣ k
      · obtain ⟨r, rfl⟩ := h8
        rw [show 8 * r = 4 * (2 * r) by ring, coeff_expand_mul, thetaT0_def, coeff_expand_mul,
          show 4 * (2 * r) = 8 * r by ring, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ h8]
        by_cases h4 : 4 ∣ k
        · obtain ⟨r, rfl⟩ := h4; rw [coeff_expand_mul, thetaT0_def]
          exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ fun ⟨q, hq⟩ ↦ h8 ⟨q, by omega⟩
        · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4
    rw [scalarBeta_def, scalarB_def, theta1_def, ← psiSeries_def, map_mul, hexp]; ring
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [map_add, map_sub, mul_assoc (X ^ 2), coeff_X_pow_mul']
  have haaG_nn := isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_scalarAlpha
    isNonnegZ_scalarA) isNonnegZ_scalarG) n
  have h2x_nn : 0 ≤ (2 * (X : SeriesZ) ^ 2).coeff n := by
    simpa using isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_natCast 2) (isNonnegZ_X_pow 2)) n
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceIte, hbb, show (4 : SeriesZ) = PowerSeries.C 4 by simp,
      PowerSeries.coeff_C_mul]
    by_cases h4 : 4 ∣ n - 2
    · obtain ⟨m, hm⟩ := h4
      have hne : n = 4 * m + 2 := by omega
      subst hne
      rw [show 4 * m + 2 - 2 = 4 * m by omega, coeff_expand_mul]
      have haa0 : (scalarAlpha * scalarA).coeff 0 = 1 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
          coeff_scalarAlpha_small.1, coeff_scalarA_small.1]; norm_num
      have haaG_ge : scalarG.coeff (4 * m + 2) ≤
          (scalarAlpha * scalarA * scalarG).coeff (4 * m + 2) := by
        simpa [haa0] using coeff_mul_ge_term (isNonnegZ_mul isNonnegZ_scalarAlpha isNonnegZ_scalarA)
          isNonnegZ_scalarG (zero_add (4 * m + 2))
      by_cases hm0 : m = 0
      · subst hm0
        have haa2 : 2 ≤ (scalarAlpha * scalarA).coeff 2 := by
          simpa [coeff_scalarAlpha_small.1, coeff_scalarA_small.2.2.1] using
            coeff_mul_ge_term isNonnegZ_scalarAlpha isNonnegZ_scalarA (zero_add 2)
        have haaG2 : 2 ≤ (scalarAlpha * scalarA * scalarG).coeff 2 := by
          have h := coeff_mul_ge_term (isNonnegZ_mul isNonnegZ_scalarAlpha isNonnegZ_scalarA)
            isNonnegZ_scalarG (add_zero 2)
          rw [coeff_scalarG_zero, mul_one] at h; linarith
        have htp0 : (thetaT0 * psiSeries).coeff 0 = 1 := by
          rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
            coeff_thetaT0_small.1, coeff_psiSeries_small.1]; norm_num
        have h2x2 : (2 * (X : SeriesZ) ^ 2).coeff 2 = 2 := by
          rw [show (2 : SeriesZ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul, coeff_X_pow]
          simp
        simp only [mul_zero, zero_add] at haaG2 h2x2 ⊢; linarith
      · by_cases hm1 : m = 1
        · subst hm1
          have htp1 : (thetaT0 * psiSeries).coeff 1 = 1 := by
            simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_thetaT0_small,
              coeff_psiSeries_small]
          rw [show 4 * 1 + 2 = 6 by norm_num] at haaG_ge h2x_nn ⊢
          rw [coeff_scalarG_six] at haaG_ge; linarith
        · by_cases hm2 : m = 2
          · subst hm2
            have htp2 : (thetaT0 * psiSeries).coeff 2 = 1 := by
              simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_thetaT0_small,
                coeff_psiSeries_small]
            have hgl := coeff_scalarG_ge_linear (by omega : 7 ≤ 4 * 2 + 2)
            push_cast at hgl
            linarith
          · have hm3 : 3 ≤ m := by omega
            have htp := le_trans (coeff_mul_psiSeries_le_sum isNonnegZ_thetaT0 m)
              (sum_coeff_thetaT0_le m)
            have hgl := coeff_scalarG_ge_linear (by omega : 7 ≤ 4 * m + 2)
            push_cast at hgl
            have hsq : Nat.sqrt m ≤ m - 2 := by
              have hlt : Nat.sqrt m < m - 1 := Nat.sqrt_lt'.mpr (by
                have hm1' : m = (m - 1) + 1 := by omega
                have h2le : 2 ≤ m - 1 := by omega
                nlinarith)
              omega
            have hsqZ : (Nat.sqrt m : ℤ) ≤ (m : ℤ) - 2 := by omega
            linarith
    · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4, mul_zero]; linarith
  · simp only [hn2, ↓reduceIte]; linarith

private lemma isNonnegZ_sliceFminus_add : IsNonnegZ (sliceFminus + 2 * X ^ 2) := by
  rw [sliceFminus_add_eq]
  exact isNonnegZ_add
    (isNonnegZ_add
      (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarBeta)
        isNonnegZ_scalarB) isNonnegZ_scalarV)
      isNonnegZ_alpha_a_G_sub_beta_b)
    isNonnegZ_sliceC

private lemma coeff_sliceFplus_one : sliceFplus.coeff 1 = 0 := by
  rw [sliceFplus_eq, map_add, map_add, coeff_succ_X_mul]
  have h1 : (scalarAlpha * scalarB * scalarV).coeff 1 = 0 := by
    have hab1 : (scalarAlpha * scalarB).coeff 1 = 0 := by
      simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_scalarAlpha_small,
        coeff_scalarB_small]
    rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hab1, coeff_scalarV_one]
  have h2 : (scalarBeta * scalarA * scalarG - scalarAlpha * scalarB).coeff 0 = 0 := by
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, sum_singleton, sum_singleton,
      PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
      coeff_scalarBeta_small.1, coeff_scalarA_small.1, coeff_scalarG_zero,
      coeff_scalarAlpha_small.1, coeff_scalarB_small.1]
    norm_num
  have h3 : sliceC.coeff 1 = 0 := by
    rw [sliceC, show 2 * (X : SeriesZ) ^ 3 * phiSeries * scalarA * scalarB * scalarQ2 =
        X ^ 3 * (2 * phiSeries * scalarA * scalarB * scalarQ2) by ring, coeff_X_pow_mul']
    simp
  omega

private lemma coeff_sliceFminus_two : sliceFminus.coeff 2 = -2 := by
  have h2x2 : (2 * (X : SeriesZ) ^ 2).coeff 2 = 2 := by
    rw [show (2 : SeriesZ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul, coeff_X_pow]
    simp
  have h := congrArg (PowerSeries.coeff 2) sliceFminus_add_eq
  rw [map_add, h2x2, map_add, map_add] at h
  have h1 : (X * scalarBeta * scalarB * scalarV).coeff 2 = 0 := by
    rw [show X * scalarBeta * scalarB * scalarV = X * (scalarBeta * scalarB * scalarV) by ring,
      coeff_succ_X_mul]
    have hbb1 : (scalarBeta * scalarB).coeff 1 = 0 := by
      simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_scalarBeta_small,
        coeff_scalarB_small]
    rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hbb1, coeff_scalarV_one]
  have h2 : (scalarAlpha * scalarA * scalarG - X ^ 2 * scalarBeta * scalarB + 2 * X ^ 2).coeff 2 =
      0 := by
    rw [map_add, map_sub, mul_assoc (X ^ 2), coeff_X_pow_mul', h2x2]
    simp only [le_rfl, ↓reduceIte, Nat.sub_self]
    have haaG2 : (scalarAlpha * scalarA * scalarG).coeff 2 = 2 := by
      have haa0 : (scalarAlpha * scalarA).coeff 0 = 1 := by
        simp [PowerSeries.coeff_mul, coeff_scalarAlpha_small, coeff_scalarA_small]
      have haa1 : (scalarAlpha * scalarA).coeff 1 = 0 := by
        simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_scalarAlpha_small,
          coeff_scalarA_small]
      have haa2 : (scalarAlpha * scalarA).coeff 2 = 2 := by
        simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_scalarAlpha_small,
          coeff_scalarA_small]
      rw [PowerSeries.coeff_mul]
      simp [Finset.Nat.antidiagonal_succ, -PowerSeries.coeff_zero_eq_constantCoeff,
        haa0, haa1, haa2, coeff_scalarG_zero, coeff_scalarG_one, coeff_scalarG_two]
    have hbb0 : (scalarBeta * scalarB).coeff 0 = 4 := by
      simp [PowerSeries.coeff_mul, coeff_scalarBeta_small, coeff_scalarB_small]
    omega
  have h3 : sliceC.coeff 2 = 0 := by
    rw [sliceC, show 2 * (X : SeriesZ) ^ 3 * phiSeries * scalarA * scalarB * scalarQ2 =
        X ^ 3 * (2 * phiSeries * scalarA * scalarB * scalarQ2) by ring, coeff_X_pow_mul']
    simp
  omega

/-! ### Compensation injection and positivity of $\mathcal{C}_2$ -/

private abbrev NegLabel : Type := ℤ × Fin 2

private abbrev PosLabel : Type :=
  {p : ℤ × ℕ × Fin 2 // Even p.1 ∧ 1 ≤ p.2.1 ∧ (p.2.1 = 1 → p.2.2 = 0)}

private def negDeg (j : ℤ) (n : NegLabel) : ℕ :=
  let s : ℤ := 4 * n.1 - 1
  let r : ℤ := j - s
  (r * (2 * r - 1) + (s ^ 2 + 9) / 2).toNat

private def posDeg (j : ℤ) (p : PosLabel) : ℕ :=
  let t : ℤ := p.1.1
  let r : ℤ := j - t
  (r * (2 * r - 1) + t ^ 2 / 2).toNat + 2 * p.1.2.1

private def allocMap (j : ℤ) (hj : j = -1 ∨ j = 0 ∨ j = 1) (n : NegLabel) : PosLabel :=
  have hj_lo : -1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hj_hi : j ≤ 1 := by rcases hj with rfl | rfl | rfl <;> norm_num
  if hle : n.1 ≤ 0 then
    if hex : n.1 = 0 ∧ j = -1 then
      if n.2 = 0 then
        ⟨(0, 1, 0), ⟨0, rfl⟩, le_rfl, fun _ ↦ rfl⟩
      else
        ⟨(-2, 1, 0), ⟨-1, rfl⟩, le_rfl, fun _ ↦ rfl⟩
    else
      ⟨(4 * n.1, (3 + 2 * j - 10 * n.1).toNat, n.2), ⟨2 * n.1, by ring⟩,
        by dsimp only; omega, fun hk ↦ False.elim (by dsimp only at hk; omega)⟩
  else
    ⟨(4 * n.1 - 2, (10 * n.1 - 1 - 2 * j).toNat, n.2), ⟨2 * n.1 - 1, by ring⟩,
      by dsimp only; omega, fun hk ↦ False.elim (by dsimp only at hk; omega)⟩

private lemma allocMap_inj (j : ℤ) (hj : j = -1 ∨ j = 0 ∨ j = 1) :
    Function.Injective (allocMap j hj) := by
  intro ⟨h₁, b₁⟩ ⟨h₂, b₂⟩ heq
  have ht := congrArg (fun p : PosLabel ↦ p.1.1) heq
  have hb := congrArg (fun p : PosLabel ↦ p.1.2.2) heq
  clear heq
  dsimp only [allocMap] at ht hb
  split_ifs at ht hb with h1 h1e h1b h2 h2e h2b h2e' h2b' h2' h2e'' h2b'' h2'' h2e''' h2b'''
  all_goals
    dsimp only at ht hb
    first
    | (exfalso; omega)
    | exact Prod.ext (by omega) (by fin_cases b₁ <;> fin_cases b₂ <;> simp_all)

private lemma allocMap_deg (j : ℤ) (hj : j = -1 ∨ j = 0 ∨ j = 1) (n : NegLabel) :
    posDeg j (allocMap j hj n) = negDeg j n := by
  have hj_lo : -1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hj_hi : j ≤ 1 := by rcases hj with rfl | rfl | rfl <;> norm_num
  rcases n with ⟨h, b⟩
  dsimp only [allocMap, posDeg, negDeg]
  have hs : ((4 * h - 1) ^ 2 + 9) / 2 = 8 * h ^ 2 - 4 * h + 5 := by
    rw [show (4 * h - 1) ^ 2 + 9 = 2 * (8 * h ^ 2 - 4 * h + 5) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hqr := quad_nonneg_2h (j - (4 * h - 1))
  have h8s : 0 ≤ 8 * h ^ 2 - 4 * h + 5 := by nlinarith
  split_ifs with hle hex hb
  · obtain ⟨rfl, rfl⟩ := hex; decide
  · obtain ⟨rfl, rfl⟩ := hex; decide
  · dsimp only
    have ht : (4 * h) ^ 2 / 2 = 8 * h ^ 2 := by
      rw [show (4 * h) ^ 2 = 2 * (8 * h ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    have hq' := quad_nonneg_2h (j - 4 * h)
    have h8t : 0 ≤ 8 * h ^ 2 := by positivity
    rw [hs, ht]
    have hlin : (j - 4 * h) * (2 * (j - 4 * h) - 1) + 8 * h ^ 2 + 2 * (3 + 2 * j - 10 * h) =
        (j - (4 * h - 1)) * (2 * (j - (4 * h - 1)) - 1) + (8 * h ^ 2 - 4 * h + 5) := by ring
    omega
  · dsimp only
    have ht : (4 * h - 2) ^ 2 / 2 = 8 * h ^ 2 - 8 * h + 2 := by
      rw [show (4 * h - 2) ^ 2 = 2 * (8 * h ^ 2 - 8 * h + 2) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    have hq' := quad_nonneg_2h (j - (4 * h - 2))
    have h8t : 0 ≤ 8 * h ^ 2 - 8 * h + 2 := by nlinarith
    rw [hs, ht]
    have hlin : (j - (4 * h - 2)) * (2 * (j - (4 * h - 2)) - 1) + (8 * h ^ 2 - 8 * h + 2) +
          2 * (10 * h - 1 - 2 * j) =
        (j - (4 * h - 1)) * (2 * (j - (4 * h - 1)) - 1) + (8 * h ^ 2 - 4 * h + 5) := by ring
    omega

private lemma negDeg_finite (j : ℤ) (M : ℕ) : Set.Finite {n : NegLabel | negDeg j n ≤ M} := by
  refine ((Icc (-(M : ℤ) - 1) ((M : ℤ) + 1) ×ˢ (univ : Finset (Fin 2))).finite_toSet).subset ?_
  intro ⟨h, b⟩ hn
  simp only [Set.mem_ofPred_eq, negDeg] at hn
  have hqr := quad_nonneg_2h (j - (4 * h - 1))
  have hs : ((4 * h - 1) ^ 2 + 9) / 2 = 8 * h ^ 2 - 4 * h + 5 := by
    rw [show (4 * h - 1) ^ 2 + 9 = 2 * (8 * h ^ 2 - 4 * h + 5) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [hs] at hn
  have hbound : 8 * h ^ 2 - 4 * h + 5 ≤ (M : ℤ) := by omega
  simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc, mem_univ, and_true]
  constructor <;> nlinarith

private lemma posDeg_finite (j : ℤ) (M : ℕ) : Set.Finite {p : PosLabel | posDeg j p ≤ M} := by
  let box : Finset (ℤ × ℕ × Fin 2) :=
    Icc (-(2 * (M : ℤ)) - 1) (2 * (M : ℤ) + 1) ×ˢ (range (M + 1) ×ˢ (univ : Finset (Fin 2)))
  refine ((box.finite_toSet).preimage (Subtype.val_injective.injOn)).subset ?_
  intro ⟨⟨t, k, b⟩, ht, _, _⟩ hp
  simp only [Set.mem_ofPred_eq, posDeg] at hp
  obtain ⟨m, hm'⟩ := ht
  dsimp only at hm'
  have hqr := quad_nonneg_2h (j - t)
  have hm : t ^ 2 / 2 = 2 * m ^ 2 := by
    rw [hm', show (m + m) ^ 2 = 2 * (2 * m ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [hm] at hp
  have h2m : 2 * m ^ 2 ≤ (M : ℤ) := by omega
  simp only [Set.mem_preimage, box, mem_coe, mem_product, mem_Icc, mem_range, mem_univ, and_true]
  exact ⟨⟨by nlinarith, by nlinarith⟩, by omega⟩

private lemma isNonnegZ_coeffU_compensatedKernel_two (j : ℤ) (hj : j = -1 ∨ j = 0 ∨ j = 1) :
    IsNonnegZ (coeffU j (compensatedKernel 2)) := by
  classical
  refine isNonnegZ_iff.mpr fun N ↦ ?_
  rw [compensatedKernel_two_eq_thetaS_mul,
    coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_support_le hn hh) j]
  have halloc := coefficient_allocation (r := 0) (posDeg j) (fun _ ↦ Fin.elim0)
    (negDeg j) (fun _ ↦ Fin.elim0) (posDeg_finite j) (negDeg_finite j)
    (allocMap j hj) (allocMap_inj j hj) (allocMap_deg j hj) (fun _ ↦ rfl) N Fin.elim0
  set PN : Finset PosLabel := (posDeg_finite j N).toFinset.filter (fun p ↦ posDeg j p = N)
  set NN : Finset NegLabel := (negDeg_finite j N).toFinset.filter (fun n ↦ negDeg j n = N)
  have hcard : (NN.card : ℤ) ≤ (PN.card : ℤ) := by
    have hcoeff : ∀ {α : Type} (s : Finset α),
        (∑ _x ∈ s, AddMonoidAlgebra.single (Fin.elim0 : Fin 0 → ℤ) (1 : ℤ)).coeff Fin.elim0 =
          (s.card : ℤ) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), card_insert_of_notMem ha]
        push_cast; ring
    rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk] at halloc
    change 0 ≤ (∑ _p ∈ PN, AddMonoidAlgebra.single (Fin.elim0 : Fin 0 → ℤ) (1 : ℤ)).coeff
        Fin.elim0 -
      (∑ _n ∈ NN, AddMonoidAlgebra.single (Fin.elim0 : Fin 0 → ℤ) (1 : ℤ)).coeff
        Fin.elim0 at halloc
    rw [hcoeff PN, hcoeff NN] at halloc
    linarith
  have hterm : ∀ r ∈ Icc (-(N : ℤ)) (N : ℤ),
      ((PN.filter (fun p ↦ j - p.1.1 = r)).card : ℤ) -
          ((NN.filter (fun n ↦ j - (4 * n.1 - 1) = r)).card : ℤ) ≤
        (coeffU r thetaS * coeffU (j - r) compR).coeff N := by
    intro r _
    set s : ℤ := j - r
    have hqr := quad_nonneg_2h r
    by_cases hev : Even s
    · have hN0 : NN.filter (fun n ↦ j - (4 * n.1 - 1) = r) = ∅ :=
        filter_eq_empty_iff.mpr fun n _ hnr ↦ by
          obtain ⟨m, hm⟩ := hev; omega
      rw [hN0, card_empty, Nat.cast_zero, sub_zero, coeffU_thetaS, coeffU_even_compR hev,
        ← mul_assoc, ← pow_add, coeff_X_pow_mul']
      obtain ⟨m, hm⟩ := hev
      have hs2 : s ^ 2 / 2 = 2 * m ^ 2 := by
        rw [hm, show (m + m) ^ 2 = 2 * (2 * m ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
      have hBase : (r * (2 * r - 1)).toNat + (s ^ 2 / 2).toNat =
          (r * (2 * r - 1) + s ^ 2 / 2).toNat := by
        have hm2 := sq_nonneg m
        rw [hs2]; omega
      by_cases hle : (r * (2 * r - 1)).toNat + (s ^ 2 / 2).toNat ≤ N
      · simp only [hle, ↓reduceIte]
        by_cases h2 : 2 ∣ N - ((r * (2 * r - 1)).toNat + (s ^ 2 / 2).toNat)
        · obtain ⟨k, hk⟩ := h2
          rw [hk, coeff_expand_mul]
          by_cases hk0 : k = 0
          · have hP0 : PN.filter (fun p ↦ j - p.1.1 = r) = ∅ :=
              filter_eq_empty_iff.mpr fun p hp hpr ↦ by
                have hpdeg := (mem_filter.mp hp).2
                have hpt : p.1.1 = s := by omega
                have hpk1 := p.2.2.1
                simp only [posDeg, hpt] at hpdeg
                rw [show j - s = r by omega] at hpdeg; omega
            rw [hP0, card_empty, Nat.cast_zero]; exact isNonnegZ_iff.mp isNonnegZ_sliceFe k
          · by_cases hk1 : k = 1
            · subst hk1
              have hP1 : (PN.filter (fun p ↦ j - p.1.1 = r)).card ≤ 1 :=
                card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
                  have h1d := (mem_filter.mp (mem_filter.mp hp₁).1).2
                  have h2d := (mem_filter.mp (mem_filter.mp hp₂).1).2
                  have h1t : p₁.1.1 = s := by have := (mem_filter.mp hp₁).2; omega
                  have h2t : p₂.1.1 = s := by have := (mem_filter.mp hp₂).2; omega
                  simp only [posDeg, h1t, show j - s = r by omega] at h1d
                  simp only [posDeg, h2t, show j - s = r by omega] at h2d
                  have h1k : p₁.1.2.1 = 1 := by omega
                  have h2k : p₂.1.2.1 = 1 := by omega
                  have h1b := p₁.2.2.2 h1k; have h2b := p₂.2.2.2 h2k
                  exact Subtype.ext (Prod.ext (by omega) (Prod.ext (by omega) (by rw [h1b, h2b])))
              rw [coeff_sliceFe_one]; exact_mod_cast hP1
            · have hk2 : 2 ≤ k := by omega
              have hP2 : (PN.filter (fun p ↦ j - p.1.1 = r)).card ≤ 2 := by
                have hinj : Set.InjOn (fun p : PosLabel ↦ p.1.2.2)
                    (PN.filter (fun p ↦ j - p.1.1 = r) : Set PosLabel) := by
                  intro p₁ hp₁ p₂ hp₂ hbe
                  rw [mem_coe] at hp₁ hp₂
                  have h1d := (mem_filter.mp (mem_filter.mp hp₁).1).2
                  have h2d := (mem_filter.mp (mem_filter.mp hp₂).1).2
                  have h1t : p₁.1.1 = s := by have := (mem_filter.mp hp₁).2; omega
                  have h2t : p₂.1.1 = s := by have := (mem_filter.mp hp₂).2; omega
                  simp only [posDeg, h1t, show j - s = r by omega] at h1d
                  simp only [posDeg, h2t, show j - s = r by omega] at h2d
                  exact Subtype.ext (Prod.ext (by omega) (Prod.ext (by omega) hbe))
                have hcard_le := card_le_card_of_injOn (fun p : PosLabel ↦ p.1.2.2)
                  (fun _ _ ↦ mem_univ _) hinj
                simpa using hcard_le
              have hfe2 := two_le_coeff_sliceFe hk2
              have hP2Z : ((PN.filter (fun p ↦ j - p.1.1 = r)).card : ℤ) ≤ 2 := by
                exact_mod_cast hP2
              linarith
        · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
          have hP0 : PN.filter (fun p ↦ j - p.1.1 = r) = ∅ :=
            filter_eq_empty_iff.mpr fun p hp hpr ↦ by
              have hpdeg := (mem_filter.mp hp).2
              have hpt : p.1.1 = s := by omega
              simp only [posDeg, hpt, show j - s = r by omega] at hpdeg
              exact h2 ⟨p.1.2.1, by omega⟩
          rw [hP0, card_empty, Nat.cast_zero]
      · simp only [hle, ↓reduceIte]
        have hP0 : PN.filter (fun p ↦ j - p.1.1 = r) = ∅ :=
          filter_eq_empty_iff.mpr fun p hp hpr ↦ by
            have hpdeg := (mem_filter.mp hp).2
            have hpt : p.1.1 = s := by omega
            simp only [posDeg, hpt, show j - s = r by omega] at hpdeg; omega
        rw [hP0, card_empty, Nat.cast_zero]
    · have hP0 : PN.filter (fun p ↦ j - p.1.1 = r) = ∅ :=
        filter_eq_empty_iff.mpr fun p _ hpr ↦ by
          have : p.1.1 = s := by omega
          exact hev (this ▸ p.2.1)
      rw [hP0, card_empty, Nat.cast_zero, zero_sub]
      obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp hev
      rcases Int.even_or_odd q with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · have hs1 : s = 1 + 4 * h := by omega
        have hN0 : NN.filter (fun n ↦ j - (4 * n.1 - 1) = r) = ∅ :=
          filter_eq_empty_iff.mpr fun n _ hnr ↦ by omega
        rw [hN0, card_empty, Nat.cast_zero, neg_zero, coeffU_thetaS, hs1,
          coeffU_one_mod_four_compR h]
        exact isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_X_pow _)
          (isNonnegZ_mul (isNonnegZ_X_pow _) (isNonnegZ_expand (NeZero.ne 2) isNonnegZ_sliceFplus)))
          N
      · have hsm : s = -1 + 4 * (h + 1) := by omega
        have hexp2 : expand 2 (NeZero.ne 2) sliceFminus =
            expand 2 (NeZero.ne 2) (sliceFminus + 2 * X ^ 2) - 2 * X ^ 4 := by
          rw [show sliceFminus = (sliceFminus + 2 * X ^ 2) - 2 * X ^ 2 by ring, map_sub,
            map_mul, map_ofNat, map_pow, expand_X]
          ring
        rw [coeffU_thetaS, hsm, coeffU_neg_one_mod_four_compR (h + 1), hexp2,
          mul_sub ((X : SeriesZ) ^ _), mul_sub ((X : SeriesZ) ^ _), map_sub]
        have hpos := isNonnegZ_iff.mp
          (isNonnegZ_mul (isNonnegZ_X_pow (r * (2 * r - 1)).toNat)
            (isNonnegZ_mul (isNonnegZ_X_pow (((-1 + 4 * (h + 1)) ^ 2 + 1) / 2).toNat)
              (isNonnegZ_expand (NeZero.ne 2) isNonnegZ_sliceFminus_add))) N
        have hexp : (r * (2 * r - 1)).toNat + (((-1 + 4 * (h + 1)) ^ 2 + 1) / 2).toNat + 4 =
            negDeg j (h + 1, 0) := by
          dsimp only [negDeg]
          have h1 : ((-1 + 4 * (h + 1)) ^ 2 + 1) / 2 = 8 * (h + 1) ^ 2 - 4 * (h + 1) + 1 := by
            rw [show (-1 + 4 * (h + 1)) ^ 2 + 1 = 2 * (8 * (h + 1) ^ 2 - 4 * (h + 1) + 1) by ring,
              Int.mul_ediv_cancel_left _ two_ne_zero]
          have h2 : ((4 * (h + 1) - 1) ^ 2 + 9) / 2 = 8 * (h + 1) ^ 2 - 4 * (h + 1) + 5 := by
            rw [show (4 * (h + 1) - 1) ^ 2 + 9 = 2 * (8 * (h + 1) ^ 2 - 4 * (h + 1) + 5) by ring,
              Int.mul_ediv_cancel_left _ two_ne_zero]
          have hnn : 0 ≤ 8 * (h + 1) ^ 2 - 4 * (h + 1) + 1 := by
            rcases le_or_gt (h + 1) 0 with hh | hh <;> nlinarith
          have hr_eq : j - (4 * (h + 1) - 1) = r := by omega
          rw [hr_eq, h1, h2]; omega
        have hsub_term : (X ^ (r * (2 * r - 1)).toNat *
              (X ^ (((-1 + 4 * (h + 1)) ^ 2 + 1) / 2).toNat * (2 * X ^ 4 : SeriesZ))).coeff N =
            if N = negDeg j (h + 1, 0) then 2 else 0 := by
          rw [← mul_assoc, ← pow_add, mul_comm (2 : SeriesZ), ← mul_assoc, ← pow_add,
            mul_comm _ (2 : SeriesZ), show (2 : SeriesZ) = PowerSeries.C 2 by simp,
            PowerSeries.coeff_C_mul, coeff_X_pow, hexp]
          split_ifs <;> norm_num
        rw [hsub_term]
        by_cases hNeq : N = negDeg j (h + 1, 0)
        · simp only [hNeq, ↓reduceIte] at hpos ⊢
          have hN2 : 2 ≤ (NN.filter (fun n ↦ j - (4 * n.1 - 1) = r)).card := by
            have hsub : ({(h + 1, (0 : Fin 2)), (h + 1, (1 : Fin 2))} : Finset NegLabel) ⊆
                NN.filter (fun n ↦ j - (4 * n.1 - 1) = r) := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;>
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨(negDeg_finite j N).mem_toFinset.mpr
                  (le_of_eq hNeq.symm), hNeq.symm⟩, by omega⟩
            simpa [card_pair (by simp : (h + 1, (0 : Fin 2)) ≠ (h + 1, (1 : Fin 2)))] using
              card_le_card hsub
          have hN2Z : (2 : ℤ) ≤ ((NN.filter (fun n ↦ j - (4 * n.1 - 1) = r)).card : ℤ) := by
            exact_mod_cast hN2
          linarith
        · simp only [hNeq, ↓reduceIte]
          linarith
  have hsumP : ∑ r ∈ Icc (-(N : ℤ)) (N : ℤ), ((PN.filter (fun p ↦ j - p.1.1 = r)).card : ℤ) =
      (PN.card : ℤ) := by
    norm_cast
    rw [← card_biUnion (fun r₁ _ r₂ _ hne ↦ disjoint_left.mpr fun p h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    congr 1; ext p; simp only [mem_biUnion, mem_filter, mem_Icc]
    refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨j - p.1.1, ?_, hp, rfl⟩⟩
    have hpdeg := (mem_filter.mp hp).2
    dsimp only [posDeg] at hpdeg
    obtain ⟨m, hm⟩ := p.2.1
    have h1 : (j - p.1.1) * (2 * (j - p.1.1) - 1) ≤ (N : ℤ) := by
      have hp2 : p.1.1 ^ 2 / 2 = 2 * m ^ 2 := by
        rw [hm, show (m + m) ^ 2 = 2 * (2 * m ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
      rw [hp2] at hpdeg
      have := quad_nonneg_2h (j - p.1.1)
      have := sq_nonneg m
      omega
    constructor <;> nlinarith
  have hsumN : ∑ r ∈ Icc (-(N : ℤ)) (N : ℤ),
      ((NN.filter (fun n ↦ j - (4 * n.1 - 1) = r)).card : ℤ) = (NN.card : ℤ) := by
    norm_cast
    rw [← card_biUnion (fun r₁ _ r₂ _ hne ↦ disjoint_left.mpr fun n h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    congr 1; ext n; simp only [mem_biUnion, mem_filter, mem_Icc]
    refine ⟨fun ⟨_, _, hn, _⟩ ↦ hn, fun hn ↦ ⟨j - (4 * n.1 - 1), ?_, hn, rfl⟩⟩
    have hndeg := (mem_filter.mp hn).2
    dsimp only [negDeg] at hndeg
    have hs : ((4 * n.1 - 1) ^ 2 + 9) / 2 = 8 * n.1 ^ 2 - 4 * n.1 + 5 := by
      rw [show (4 * n.1 - 1) ^ 2 + 9 = 2 * (8 * n.1 ^ 2 - 4 * n.1 + 5) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    rw [hs] at hndeg
    have h1 : (j - (4 * n.1 - 1)) * (2 * (j - (4 * n.1 - 1)) - 1) ≤ (N : ℤ) := by
      have := quad_nonneg_2h (j - (4 * n.1 - 1))
      have : 0 ≤ 8 * n.1 ^ 2 - 4 * n.1 + 5 := by rcases le_or_gt n.1 0 with hh | hh <;> nlinarith
      omega
    constructor <;> nlinarith
  have hle := sum_le_sum hterm
  rw [sum_sub_distrib, hsumP, hsumN] at hle
  linarith

/-- **Proposition `prop:two-slot-compensation`** (sufficiency at $c = 2$):
$\mathcal{C}_2(u, q) \in \mathbb{N}[u, u^{-1}][[q]]$. -/
theorem isNonnegUQ_compensatedKernel_two : IsNonnegUQ (compensatedKernel 2) := by
  rw [compensatedKernel_two_eq_quintic]
  refine isNonnegUQ_quintic_comb_of_three c0R c2R 0 ?_ ?_ ?_
  · rw [← compensatedKernel_two_eq_quintic]
    exact isNonnegZ_coeffU_compensatedKernel_two (-1) (Or.inl rfl)
  · rw [← compensatedKernel_two_eq_quintic]
    exact isNonnegZ_coeffU_compensatedKernel_two 0 (Or.inr (Or.inl rfl))
  · rw [← compensatedKernel_two_eq_quintic]
    exact isNonnegZ_coeffU_compensatedKernel_two 1 (Or.inr (Or.inr rfl))

/-- Equivalent one-factor lattice kernel form of `isNonnegUQ_compensatedKernel_two`:
$\mathsf{A}' + 2 q^6 \mathsf{E} \in \mathbb{N}[u, u^{-1}][[q]]$. -/
theorem isNonnegUQ_kernelA'_add_two_kernelE :
    IsNonnegUQ (kernelA' + 2 * PowerSeries.X ^ 6 * kernelE) := by
  simpa [compensatedKernel_eq 2] using isNonnegUQ_compensatedKernel_two

/-! ### Sharpness at $u^0 q^6$ and full characterization (`prop:two-slot-compensation`) -/

private lemma coeff_zero_compensatedKernel_two_six :
    ((compensatedKernel 2).coeff 6).coeff 0 = 0 := by
  rw [← coeff_coeffU, compensatedKernel_two_eq_thetaS_mul,
    coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_support_le hn hh) 0]
  have hsub : ({(-1 : ℤ), 0, 1} : Finset ℤ) ⊆ Icc (-(6 : ℕ) : ℤ) (6 : ℕ) := by decide
  rw [← sum_subset hsub]
  · simp only [sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      sum_pair (by decide : (0 : ℤ) ≠ 1)]
    have hneg1 : (coeffU (-1) thetaS * coeffU (0 - -1) compR).coeff 6 = 0 := by
      have h2 : (expand 2 (NeZero.ne 2) sliceFplus).coeff (2 * 1) = 0 := by
        rw [coeff_expand_mul, coeff_sliceFplus_one]
      rw [show (0 : ℤ) - -1 = 1 + 4 * 0 by norm_num, coeffU_thetaS,
        coeffU_one_mod_four_compR 0, ← mul_assoc, ← pow_add, coeff_X_pow_mul']
      simpa using h2
    have hzero : (coeffU 0 thetaS * coeffU (0 - 0) compR).coeff 6 = 2 := by
      have h6 : (expand 2 (NeZero.ne 2) sliceFe).coeff (2 * 3) = 2 := by
        rw [coeff_expand_mul, coeff_sliceFe_three]
      rw [sub_self, coeffU_thetaS, coeffU_even_compR (⟨0, rfl⟩ : Even (0 : ℤ)),
        ← mul_assoc, ← pow_add, coeff_X_pow_mul']
      simpa using h6
    have hone : (coeffU 1 thetaS * coeffU (0 - 1) compR).coeff 6 = -2 := by
      have h4 : (expand 2 (NeZero.ne 2) sliceFminus).coeff (2 * 2) = -2 := by
        rw [coeff_expand_mul, coeff_sliceFminus_two]
      rw [show (0 : ℤ) - 1 = -1 + 4 * 0 by norm_num, coeffU_thetaS,
        coeffU_neg_one_mod_four_compR 0, ← mul_assoc, ← pow_add, coeff_X_pow_mul']
      simpa using h4
    omega
  · intro r hr hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hrge : 6 ≤ (r * (2 * r - 1)).toNat := by
      have : r ≤ -2 ∨ 2 ≤ r := by omega
      rcases this with h | h <;> have : 6 ≤ r * (2 * r - 1) := by nlinarith
      all_goals omega
    rw [coeffU_thetaS]
    by_cases hev : Even (0 - r)
    · have ⟨m, hm⟩ := hev
      have hm0 : m ≠ 0 := by omega
      have hs2 : 2 ≤ ((0 - r) ^ 2 / 2).toNat := by
        have h1 : (0 - r) ^ 2 / 2 = 2 * m ^ 2 := by
          rw [hm, show (m + m) ^ 2 = 2 * (2 * m ^ 2) by ring,
            Int.mul_ediv_cancel_left _ two_ne_zero]
        have : 1 ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm0 with h | h <;> nlinarith
        rw [h1]; omega
      rw [coeffU_even_compR hev, ← mul_assoc, ← pow_add, coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)
    · obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp hev
      rcases Int.even_or_odd q with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · have hs1 : 0 - r = 1 + 4 * h := by omega
        have hpos : 1 ≤ (((1 + 4 * h) ^ 2 + 1) / 2).toNat := by
          have h1 : ((1 + 4 * h) ^ 2 + 1) / 2 = 8 * h ^ 2 + 4 * h + 1 := by
            rw [show (1 + 4 * h) ^ 2 + 1 = 2 * (8 * h ^ 2 + 4 * h + 1) by ring,
              Int.mul_ediv_cancel_left _ two_ne_zero]
          have : 0 ≤ 8 * h ^ 2 + 4 * h := by rcases le_or_gt h (-1) with hh | hh <;> nlinarith
          rw [h1]; omega
        rw [hs1, coeffU_one_mod_four_compR h, ← mul_assoc, ← pow_add, coeff_X_pow_mul']
        simp [show ¬ (r * (2 * r - 1)).toNat + (((1 + 4 * h) ^ 2 + 1) / 2).toNat ≤ 6 by omega]
      · have hsm : 0 - r = -1 + 4 * (h + 1) := by omega
        have hpos : 1 ≤ (((-1 + 4 * (h + 1)) ^ 2 + 1) / 2).toNat := by
          have h1 : ((-1 + 4 * (h + 1)) ^ 2 + 1) / 2 = 8 * (h + 1) ^ 2 - 4 * (h + 1) + 1 := by
            rw [show (-1 + 4 * (h + 1)) ^ 2 + 1 = 2 * (8 * (h + 1) ^ 2 - 4 * (h + 1) + 1) by ring,
              Int.mul_ediv_cancel_left _ two_ne_zero]
          have : 0 ≤ 8 * (h + 1) ^ 2 - 4 * (h + 1) := by
            rcases le_or_gt (h + 1) 0 with hh | hh <;> nlinarith
          rw [h1]; omega
        rw [hsm, coeffU_neg_one_mod_four_compR (h + 1), ← mul_assoc, ← pow_add, coeff_X_pow_mul']
        simp [show ¬ (r * (2 * r - 1)).toNat + (((-1 + 4 * (h + 1)) ^ 2 + 1) / 2).toNat ≤ 6 by
          omega]

private lemma coeff_zero_kernelE_zero : (kernelE.coeff 0).coeff 0 = 1 := by
  have hS0 : thetaS.coeff 0 = 1 := by
    rw [thetaS_def, PowerSeries.coeff_mk]; simp [LaurentPolynomial.T_zero]
  have hSInv0 : thetaSInv.coeff 0 = 1 := by
    rw [thetaSInv_def, coeff_invertU, hS0, map_one]
  have hK20 : (thetaK 2).coeff 0 = 1 := by
    rw [thetaK_def, thetaU_def, show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, T_zero, map_one,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hS0, hSInv0]
    norm_num
  have hD0 : eulerDInvUQ.coeff 0 = 1 := by
    rw [eulerDInvUQ_def, coeff_liftZToUQ, eulerDInv_def, show (0 : ℕ) = 2 * 0 by rfl,
      coeff_expand_mul, ← eulerProd_const_one, coeff_zero_eulerProd, map_one]
  have hE0 : kernelE.coeff 0 = 1 := by
    rw [kernelE_def, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_sub, map_one,
      map_pow, constantCoeff_X, zero_pow two_ne_zero, sub_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hK20, hD0, mul_one]
  rw [hE0]; simp

/-- Exact coefficient $[u^0 q^6] \mathcal{C}_c(u, q) = c - 2$
(Proposition `prop:two-slot-compensation`). -/
theorem coeff_zero_compensatedKernel_six (c : ℕ) :
    ((compensatedKernel c).coeff 6).coeff 0 = (c : ℤ) - 2 := by
  have hmul : ∀ m : ℕ, (((m : SeriesUQ) * PowerSeries.X ^ 6 * kernelE).coeff 6).coeff 0 =
      (m : ℤ) := fun m ↦ by
    rw [show (m : SeriesUQ) * PowerSeries.X ^ 6 * kernelE =
        PowerSeries.X ^ 6 * (PowerSeries.C (LaurentPolynomial.C (m : ℤ)) * kernelE) by
      simp only [map_natCast]; ring, coeff_X_pow_mul']
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_C_mul,
      LaurentPolynomial.coeff_C_mul, coeff_zero_kernelE_zero, mul_one]
  have hc : ((compensatedKernel c).coeff 6).coeff 0 =
      ((kernelA'.coeff 6).coeff 0) + (c : ℤ) := by
    rw [compensatedKernel_eq c, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmul c]
  have h2 : ((compensatedKernel 2).coeff 6).coeff 0 =
      ((kernelA'.coeff 6).coeff 0) + 2 := by
    rw [compensatedKernel_eq 2, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmul 2]
    norm_num
  rw [coeff_zero_compensatedKernel_two_six] at h2
  linarith

/-- **Proposition `prop:two-slot-compensation`**: for every $c \in \mathbb{N}$, the compensated
one-factor kernel $\mathcal{C}_c(u, q)$ has nonnegative Laurent coefficients if and only if
$c \ge 2$. -/
theorem isNonnegUQ_compensatedKernel_iff (c : ℕ) :
    IsNonnegUQ (compensatedKernel c) ↔ 2 ≤ c := by
  constructor
  · intro hnn
    have h6 := isNonnegUQ_iff.mp hnn 6 0
    rw [coeff_zero_compensatedKernel_six c] at h6
    omega
  · intro hc
    have hsplit : compensatedKernel c =
        compensatedKernel 2 + ((c - 2 : ℕ) : SeriesUQ) * PowerSeries.X ^ 6 * kernelE := by
      rw [compensatedKernel_eq c, compensatedKernel_eq 2]
      have hcast : (c : SeriesUQ) = (2 : SeriesUQ) + ((c - 2 : ℕ) : SeriesUQ) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_add, Nat.add_sub_of_le hc]
      rw [hcast]; ring
    rw [hsplit]
    exact isNonnegUQ_add isNonnegUQ_compensatedKernel_two
      (isNonnegUQ_mul
        (isNonnegUQ_mul (isNonnegUQ_C (isNonnegLaurent_C (Nat.cast_nonneg (c - 2))))
          (isNonnegUQ_X_pow 6))
        isNonnegUQ_kernelE)

end Papers.arxiv_2610_28186
