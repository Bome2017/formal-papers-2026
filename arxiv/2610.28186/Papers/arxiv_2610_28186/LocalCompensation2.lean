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

public import Papers.arxiv_2610_28186.LocalCompensation2Slices

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Second Local Compensation Inequality

Formalization of the even slice capacity (Lemma `lem:l2-quartic-spectrum`,
`eq:l2-scalar-capacity`) and the second local compensation inequality
$\mathcal{L}_2 = \mathsf{C} + q^3 \mathsf{A}' \ge 0$ (Proposition `prop:local-L2`) from
Section 10 (`sec:local-L2`) of `arXiv:2610.28186`.

The quartic slice definitions, slice decomposition (`eq:l2-slices`), and odd-slice spectrum
(`eq:l2-odd-spectrum`) are re-exported from `LocalCompensation2Slices`.

## Main declarations

- `isNonnegZ_l2EvenSlice`, `coeff_l2EvenSlice_zero`, `coeff_l2EvenSlice_one`,
  `two_le_coeff_l2EvenSlice`: even-slice capacity in Lemma `lem:l2-quartic-spectrum`
  (`eq:l2-scalar-capacity`).
- `isNonnegUQ_localL2`, `isNonnegUQ_kernelC_add_X_cube_kernelA'`:
  Proposition `prop:local-L2`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 10:
  even-slice capacity of Lemma `lem:l2-quartic-spectrum` and Proposition `prop:local-L2`.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Even slice capacity (`eq:l2-scalar-capacity`) -/

private lemma localL2_eq_comb :
    localL2 =
      liftZToUQ (-PowerSeries.X ^ 4 * eulerDInv) * thetaK 0 +
        liftZToUQ ((PowerSeries.X ^ 3 - PowerSeries.X) * eulerDInv) * thetaK 2 +
        liftZToUQ eulerDInv * thetaK 4 := by
  rw [localL2_def, eulerDInvUQ_def]
  simp only [map_mul, map_sub, map_neg, map_pow, liftZToUQ_X]; ring

private lemma isNonnegZ_sub_const_of_coeff_zero {f : SeriesZ} (hf : IsNonnegZ f) {c : ℤ}
    (h0 : c ≤ f.coeff 0) : IsNonnegZ (f - PowerSeries.C c) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [map_sub, PowerSeries.coeff_C]
    split_ifs with hn
    · subst hn; linarith
    · rw [sub_zero]; exact isNonnegZ_iff.mp hf n

private noncomputable def l2EvenH : SeriesZ :=
  4 * (1 + PowerSeries.X) * thetaT0 ^ 2 - phiSeries ^ 2

private noncomputable def l2EvenPoly : Polynomial ℤ :=
  3 + 8 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 5

private noncomputable def l2EvenRat : SeriesZ :=
  l2EvenPoly.toPowerSeries * (eulerFactorInv 2 * eulerFactorInv 3 * eulerFactorInv 4)

private lemma one_sub_X_mul_eulerEInv_eq_scalarQ2 :
    (1 - PowerSeries.X) * eulerEInv = scalarQ2 := by
  rw [← eulerProd_const_one, ← pow_one (PowerSeries.X : SeriesZ),
    one_sub_X_pow_mul_eulerProd (d := 1) le_rfl (by simp), scalarQ2_def]
  exact eulerProd_congr fun k hk ↦ by
    by_cases h2 : 2 ≤ k
    · simp [h2, show k ≠ 1 by omega]
    · simp [show k = 1 by omega]

private lemma l2EvenSlice_eq_mul_H : l2EvenSlice = thetaT0 * (l2EvenH * scalarQ2) := by
  rw [l2EvenSlice_def, l2EvenH, ← one_sub_X_mul_eulerEInv_eq_scalarQ2]; ring

private lemma scalarQ2_eq_rat_mul_tail :
    scalarQ2 =
      (eulerFactorInv 2 * eulerFactorInv 3 * eulerFactorInv 4) *
        eulerProd (fun k ↦ if 5 ≤ k then 1 else 0) := by
  have h1 : eulerFactorInv 2 * eulerFactorInv 3 * eulerFactorInv 4 =
      eulerProd (fun k ↦ if k = 2 ∨ k = 3 ∨ k = 4 then 1 else 0) := by
    rw [← pow_one (eulerFactorInv 2), ← pow_one (eulerFactorInv 3), ← pow_one (eulerFactorInv 4),
      ← eulerProd_single (by omega : 1 ≤ 2) 1, ← eulerProd_single (by omega : 1 ≤ 3) 1,
      ← eulerProd_single (by omega : 1 ≤ 4) 1, ← eulerProd_add, ← eulerProd_add]
    exact eulerProd_congr fun k _ ↦ by
      by_cases h2 : k = 2 <;> by_cases h3 : k = 3 <;> by_cases h4 : k = 4 <;> simp [h2, h3, h4]
  rw [h1, ← eulerProd_add, scalarQ2_def]
  exact eulerProd_congr fun k hk ↦ by
    by_cases h2 : k = 2 <;> by_cases h3 : k = 3 <;> by_cases h4 : k = 4 <;>
      by_cases h5 : 5 ≤ k <;> simp [h2, h3, h4, h5] <;> omega

private lemma isNonnegZ_one_sub_X_pow_mul_scalarQ2 {d : ℕ} (hd : 2 ≤ d) :
    IsNonnegZ ((1 - PowerSeries.X ^ d) * scalarQ2) := by
  rw [scalarQ2_def, one_sub_X_pow_mul_eulerProd (by omega : 1 ≤ d) (by simp [hd])]
  exact isNonnegZ_eulerProd _

private lemma coeff_thetaT0_eq_sum_range {n M : ℕ} (hM : n < M * (M + 1)) :
    thetaT0.coeff n = (∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ (r * (r + 1))).coeff n := by
  rw [map_sum, thetaT0_def]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    rw [coeff_expand_mul, psiSeries_def, coeff_ramanujanPsi]
    dsimp only
    set k := (Nat.sqrt (8 * m + 1) - 1) / 2
    by_cases htri : k * (k + 1) / 2 = m
    · have hk_eq : k * (k + 1) = 2 * m := by
        have hev := Nat.even_mul_succ_self k; obtain ⟨t, ht⟩ := hev; omega
      have hkM : k < M := by nlinarith
      simp only [htri, ↓reduceIte]
      rw [sum_eq_single k (fun r _ hrk ↦ by
          rw [coeff_X_pow]; refine ite_eq_right_iff.mpr fun h ↦ False.elim (hrk (by nlinarith)))
        (fun h ↦ False.elim (h (mem_range.mpr hkM))), coeff_X_pow,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hk_eq.symm)]
    · simp only [htri, ↓reduceIte]; symm
      refine sum_eq_zero fun r _ ↦ ?_
      rw [coeff_X_pow]; refine ite_eq_right_iff.mpr fun hr ↦ False.elim ?_
      have htri' : r * (r + 1) / 2 = m := by omega
      have hsq : Nat.sqrt (8 * m + 1) = 2 * r + 1 := by
        have : 8 * m + 1 = (2 * r + 1) * (2 * r + 1) := by nlinarith
        rw [this, Nat.sqrt_eq]
      have : k = r := by dsimp only [k]; rw [hsq]; omega
      exact htri (this ▸ htri')
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]; symm
    refine sum_eq_zero fun r _ ↦ ?_
    rw [coeff_X_pow]; refine ite_eq_right_iff.mpr fun hr ↦ False.elim (h2 ?_)
    rw [hr]; obtain ⟨t, ht⟩ := Nat.even_mul_succ_self r; exact ⟨t, by omega⟩

private lemma coeff_phiSeries_eq_sum_range {n M : ℕ} (hM : n < (M + 1) ^ 2) :
    phiSeries.coeff n =
      (1 + 2 * ∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ ((r + 1) ^ 2)).coeff n := by
  rw [map_add, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul,
    map_sum, phiSeries_def, coeff_ramanujanPhi, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, coeff_X_pow]
    have hzero : ∑ x ∈ range M, (if 0 = (x + 1) ^ 2 then (1 : ℤ) else 0) = 0 :=
      sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        have : 0 < (x + 1) ^ 2 := by positivity
        omega
    rw [hzero, mul_zero, add_zero]
  · simp only [hn0, ↓reduceIte, zero_add]
    by_cases hsq : Nat.sqrt n ^ 2 = n
    · simp only [hsq, ↓reduceIte]
      have hpos : 1 ≤ Nat.sqrt n := by
        by_contra h; push Not at h; interval_cases (Nat.sqrt n); simp at hsq; omega
      have hlt : Nat.sqrt n - 1 < M := by
        have : Nat.sqrt n < M + 1 := by nlinarith
        omega
      rw [sum_eq_single (Nat.sqrt n - 1) (fun r _ hr ↦ by
          rw [coeff_X_pow]
          refine ite_eq_right_iff.mpr fun h ↦ False.elim (hr ?_)
          have : r + 1 = Nat.sqrt n := by nlinarith
          omega)
        (fun h ↦ False.elim (h (mem_range.mpr hlt))), coeff_X_pow,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (by rw [Nat.sub_add_cancel hpos, hsq]))]
      norm_num
    · simp only [hsq, ↓reduceIte]; symm
      have hzero : ∑ r ∈ range M, ((PowerSeries.X : SeriesZ) ^ ((r + 1) ^ 2)).coeff n = 0 := by
        refine sum_eq_zero fun r _ ↦ ?_
        rw [coeff_X_pow]; refine ite_eq_right_iff.mpr fun hr ↦ False.elim (hsq ?_)
        rw [hr, show (r + 1) ^ 2 = (r + 1) * (r + 1) by ring, Nat.sqrt_eq]; ring
      rw [hzero, mul_zero]

private lemma coeff_l2EvenH_mul_scalarQ2_ge (n : ℕ) :
    (l2EvenPoly.toPowerSeries * scalarQ2).coeff n ≤ (l2EvenH * scalarQ2).coeff n := by
  set M := n + 3
  set T_M : SeriesZ := ∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ (r * (r + 1))
  set P_M : SeriesZ := 1 + 2 * ∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ ((r + 1) ^ 2)
  set H_M : SeriesZ := 4 * (1 + PowerSeries.X) * T_M ^ 2 - P_M ^ 2
  have hT_eq : ∀ k ≤ n, thetaT0.coeff k = T_M.coeff k := fun k hk ↦
    coeff_thetaT0_eq_sum_range (by dsimp only [M]; nlinarith)
  have hP_eq : ∀ k ≤ n, phiSeries.coeff k = P_M.coeff k := fun k hk ↦
    coeff_phiSeries_eq_sum_range (by dsimp only [M]; nlinarith)
  have hsq_eq : ∀ {f g : SeriesZ}, (∀ k ≤ n, f.coeff k = g.coeff k) →
      ∀ k ≤ n, (f ^ 2).coeff k = (g ^ 2).coeff k := fun hfg k hk ↦ by
    rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact sum_congr rfl fun p hp ↦ by
      have := mem_antidiagonal.mp hp
      rw [hfg p.1 (by omega), hfg p.2 (by omega)]
  have hH_eq : ∀ k ≤ n, l2EvenH.coeff k = H_M.coeff k := fun k hk ↦ by
    rw [l2EvenH, map_sub, map_sub]
    congr 1
    · rw [show 4 * (1 + PowerSeries.X) * thetaT0 ^ 2 = thetaT0 ^ 2 * (4 * (1 + PowerSeries.X))
          by ring,
        show 4 * (1 + PowerSeries.X) * T_M ^ 2 = T_M ^ 2 * (4 * (1 + PowerSeries.X)) by ring]
      exact coeff_mul_congr_left fun j hj ↦ hsq_eq hT_eq j (le_trans hj hk)
    · exact hsq_eq hP_eq k hk
  rw [coeff_mul_congr_left hH_eq]
  have hdiff :
      H_M = l2EvenPoly.toPowerSeries +
        (4 * ∑ p ∈ (range M ×ˢ range M).filter (fun p ↦ p ≠ (0, 0) ∧ p ≠ (1, 0)),
            (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) *
              (1 - PowerSeries.X ^ (p.1 + p.2 + 2))) +
        (4 * ∑ r ∈ Ico 2 M,
            (PowerSeries.X : SeriesZ) ^ (r * (r + 1) + 1) * (1 - PowerSeries.X ^ r)) +
        (4 * PowerSeries.X * ∑ p ∈ (range M ×ˢ Ico 1 M).filter (fun p ↦ p ≠ (0, 1)),
            (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1))) := by
    have hTsq : T_M ^ 2 = ∑ p ∈ range M ×ˢ range M,
        (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) := by
      rw [sq, sum_mul_sum, ← sum_product']
      exact sum_congr rfl fun p _ ↦ by rw [pow_add]
    have hPsq : P_M ^ 2 = 1 + 4 * (∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ ((r + 1) ^ 2)) +
        4 * ∑ p ∈ range M ×ˢ range M,
          (PowerSeries.X : SeriesZ) ^ ((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2) := by
      set S := ∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ ((r + 1) ^ 2)
      have hSsq : S ^ 2 = ∑ p ∈ range M ×ˢ range M,
          (PowerSeries.X : SeriesZ) ^ ((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2) := by
        rw [sq, sum_mul_sum, ← sum_product']
        exact sum_congr rfl fun p _ ↦ by rw [pow_add]
      have hPdef : P_M = 1 + 2 * S := rfl
      rw [hPdef, show (1 + 2 * S) ^ 2 = 1 + 4 * S + 4 * S ^ 2 by ring, hSsq]
    have hpair1 :
        (∑ p ∈ range M ×ˢ range M,
            (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1))) -
          (∑ p ∈ range M ×ˢ range M,
            (PowerSeries.X : SeriesZ) ^ ((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2)) =
          (1 - PowerSeries.X ^ 2) + PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) +
            ∑ p ∈ (range M ×ˢ range M).filter (fun p ↦ p ≠ (0, 0) ∧ p ≠ (1, 0)),
              (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) *
                (1 - PowerSeries.X ^ (p.1 + p.2 + 2)) := by
      rw [← sum_sub_distrib]
      have hterm : ∀ p : ℕ × ℕ,
          (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) -
            PowerSeries.X ^ ((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2) =
          PowerSeries.X ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) *
            (1 - PowerSeries.X ^ (p.1 + p.2 + 2)) := fun p ↦ by
        rw [mul_sub, mul_one, ← pow_add,
          show p.1 * (p.1 + 1) + p.2 * (p.2 + 1) + (p.1 + p.2 + 2) =
            (p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 by ring]
      rw [sum_congr rfl fun p _ ↦ hterm p]
      have h00 : (0, 0) ∈ range M ×ˢ range M := mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_range.mpr (by omega)⟩
      have h10 : (1, 0) ∈ range M ×ˢ range M := mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_range.mpr (by omega)⟩
      have hset : range M ×ˢ range M =
          insert (0, 0) (insert (1, 0)
            ((range M ×ˢ range M).filter (fun p ↦ p ≠ (0, 0) ∧ p ≠ (1, 0)))) := by
        ext p; simp only [mem_insert, mem_filter]
        constructor
        · intro hp; by_cases h1 : p = (0, 0)
          · exact Or.inl h1
          · by_cases h2 : p = (1, 0)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨hp, h1, h2⟩)
        · rintro (rfl | rfl | ⟨hp, _, _⟩); exacts [h00, h10, hp]
      conv_lhs => rw [hset]
      rw [sum_insert (by simp), sum_insert (by simp)]; norm_num; ring
    have hsplit2 :
        ∑ p ∈ range M ×ˢ range M,
            (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) =
          (∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ (r * (r + 1))) +
            PowerSeries.X ^ 2 +
            ∑ p ∈ (range M ×ˢ Ico 1 M).filter (fun p ↦ p ≠ (0, 1)),
              (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) := by
      have hMsplit : range M = insert 0 (Ico 1 M) := by
        ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
      have hprod : ∑ p ∈ range M ×ˢ range M,
          (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) =
          (∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ (r * (r + 1))) +
            ∑ p ∈ range M ×ˢ Ico 1 M,
              (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) := by
        rw [sum_product, sum_product]
        have hstep : ∀ r ∈ range M,
            ∑ y ∈ range M, (PowerSeries.X : SeriesZ) ^ (r * (r + 1) + y * (y + 1)) =
              (PowerSeries.X : SeriesZ) ^ (r * (r + 1)) +
                ∑ y ∈ Ico 1 M, (PowerSeries.X : SeriesZ) ^ (r * (r + 1) + y * (y + 1)) := by
          intro r _
          rw [hMsplit, sum_insert (by simp), zero_mul, add_zero]
        dsimp only
        rw [sum_congr rfl hstep, sum_add_distrib]
      rw [hprod]
      have h01 : (0, 1) ∈ range M ×ˢ Ico 1 M := mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have hset : range M ×ˢ Ico 1 M =
          insert (0, 1) ((range M ×ˢ Ico 1 M).filter (fun p ↦ p ≠ (0, 1))) := by
        ext p; simp only [mem_insert, mem_filter]
        constructor
        · intro hp; by_cases h : p = (0, 1)
          · exact Or.inl h
          · exact Or.inr ⟨hp, h⟩
        · rintro (rfl | ⟨hp, _⟩); exacts [h01, hp]
      conv_lhs => rw [hset]
      rw [sum_insert (by simp)]; norm_num; ring
    have haxis :
        PowerSeries.X * (∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ (r * (r + 1))) -
          (∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ ((r + 1) ^ 2)) =
          PowerSeries.X ^ 3 * (1 - PowerSeries.X) +
            ∑ r ∈ Ico 2 M,
              (PowerSeries.X : SeriesZ) ^ (r * (r + 1) + 1) * (1 - PowerSeries.X ^ r) := by
      rw [mul_sum, ← sum_sub_distrib]
      have hterm : ∀ r : ℕ,
          PowerSeries.X * (PowerSeries.X : SeriesZ) ^ (r * (r + 1)) -
            PowerSeries.X ^ ((r + 1) ^ 2) =
          PowerSeries.X ^ (r * (r + 1) + 1) * (1 - PowerSeries.X ^ r) := fun r ↦ by
        rw [mul_sub, mul_one, ← pow_add, ← pow_succ',
          show r * (r + 1) + 1 + r = (r + 1) ^ 2 by ring]
      rw [sum_congr rfl fun r _ ↦ hterm r,
        show range M = insert 0 (insert 1 (Ico 2 M)) by ext r; simp; omega,
        sum_insert (by simp), sum_insert (by simp)]
      norm_num
    have hpoly : l2EvenPoly.toPowerSeries =
        3 + 8 * PowerSeries.X ^ 3 - 4 * PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 5 := by
      change (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) l2EvenPoly = _
      simp only [l2EvenPoly, map_sub, map_add, map_mul, map_pow, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have hH : H_M = 4 * ((∑ p ∈ range M ×ˢ range M,
          (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1))) -
        (∑ p ∈ range M ×ˢ range M,
          (PowerSeries.X : SeriesZ) ^ ((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2))) +
        4 * (PowerSeries.X * (∑ p ∈ range M ×ˢ range M,
          (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1))) -
        (∑ r ∈ range M, (PowerSeries.X : SeriesZ) ^ ((r + 1) ^ 2))) - 1 := by
      dsimp only [H_M]; rw [hTsq, hPsq]; ring
    rw [hH, hpair1, hsplit2, hpoly]
    linear_combination 4 * haxis
  have hrem_nn : IsNonnegZ ((H_M - l2EvenPoly.toPowerSeries) * scalarQ2) := by
    have hsub :
        H_M - l2EvenPoly.toPowerSeries =
          (4 * ∑ p ∈ (range M ×ˢ range M).filter (fun p ↦ p ≠ (0, 0) ∧ p ≠ (1, 0)),
              (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1)) *
                (1 - PowerSeries.X ^ (p.1 + p.2 + 2))) +
          (4 * ∑ r ∈ Ico 2 M,
              (PowerSeries.X : SeriesZ) ^ (r * (r + 1) + 1) * (1 - PowerSeries.X ^ r)) +
          (4 * PowerSeries.X * ∑ p ∈ (range M ×ˢ Ico 1 M).filter (fun p ↦ p ≠ (0, 1)),
              (PowerSeries.X : SeriesZ) ^ (p.1 * (p.1 + 1) + p.2 * (p.2 + 1))) := by
      rw [hdiff]; ring
    rw [hsub, add_mul, add_mul]
    refine isNonnegZ_add (isNonnegZ_add ?_ ?_) ?_
    · rw [mul_assoc, sum_mul]
      refine isNonnegZ_mul (isNonnegZ_natCast 4) (isNonnegZ_sum _ fun p _ ↦ ?_)
      rw [mul_assoc]
      exact isNonnegZ_mul (isNonnegZ_X_pow _) (isNonnegZ_one_sub_X_pow_mul_scalarQ2 (by omega))
    · rw [mul_assoc, sum_mul]
      refine isNonnegZ_mul (isNonnegZ_natCast 4) (isNonnegZ_sum _ fun r hr ↦ ?_)
      rw [mul_assoc]
      exact isNonnegZ_mul (isNonnegZ_X_pow _)
        (isNonnegZ_one_sub_X_pow_mul_scalarQ2 (mem_Ico.mp hr).1)
    · exact isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_natCast 4) isNonnegZ_X)
        (isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _)) isNonnegZ_scalarQ2
  have hnn := isNonnegZ_iff.mp hrem_nn n
  rw [sub_mul, map_sub] at hnn; linarith

private def l2RatA : Fin 12 → ℤ := ![3, 0, 3, 11, 2, 7, 13, 14, 8, 21, 15, 24]
private def l2RatB : Fin 12 → ℤ := ![12, 27, 15, 8, 20, 19, 1, 8, 14, -3, 3, -6]
private def l2RatC : Fin 12 → ℤ := ![3, -9, 0, -1, -4, -8, 4, -4, -4, 0, 0, 0]

private noncomputable def l2ClearedPoly : Polynomial ℤ :=
  (∑ r : Fin 12, Polynomial.C (l2RatA r) * Polynomial.X ^ r.1) +
    (∑ r : Fin 12, Polynomial.C (l2RatB r) * Polynomial.X ^ (r.1 + 12)) +
    (∑ r : Fin 12, Polynomial.C (l2RatC r) * Polynomial.X ^ (r.1 + 24))

private lemma l2ClearedPoly_eq :
    l2EvenPoly *
        ∏ i : Fin 3, ∑ j ∈ range (12 / (![2, 3, 4] : Fin 3 → ℕ) i),
          (Polynomial.X : Polynomial ℤ) ^ (j * (![2, 3, 4] : Fin 3 → ℕ) i) =
      l2ClearedPoly := by
  simp only [l2EvenPoly, l2ClearedPoly, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    l2RatA, l2RatB, l2RatC]
  norm_num only
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sum_range_succ, sum_range_zero,
    Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    map_neg, map_ofNat, map_one, map_zero]
  ring

private lemma coeff_l2ClearedPoly (s : Fin 12) (j : ℕ) :
    l2ClearedPoly.coeff (s.1 + 12 * j) =
      if j = 0 then l2RatA s else if j = 1 then l2RatB s else if j = 2 then l2RatC s else 0 := by
  have hsum : ∀ (f : Fin 12 → ℤ) (k : ℕ),
      (∑ r : Fin 12, Polynomial.C (f r) * (Polynomial.X : Polynomial ℤ) ^ (r.1 + 12 * k)).coeff
        (s.1 + 12 * j) = if j = k then f s else 0 := fun f k ↦ by
    have hcoeff_sum : ∀ (t : Finset (Fin 12)) (g : Fin 12 → Polynomial ℤ) (m : ℕ),
        (∑ r ∈ t, g r).coeff m = ∑ r ∈ t, (g r).coeff m := fun t g m ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
    rw [hcoeff_sum]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      rw [sum_eq_single s (fun r _ hrs ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hrs (Fin.ext (by omega))))
        (fun h ↦ False.elim (h (mem_univ s))), Polynomial.coeff_C_mul_X_pow,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    · simp only [hjk, ↓reduceIte]
      refine sum_eq_zero fun r _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦
        False.elim (hjk (by have := s.2; have := r.2; omega))
  rw [l2ClearedPoly, Polynomial.coeff_add, Polynomial.coeff_add]
  have h0 := hsum l2RatA 0; simp only [mul_zero, add_zero] at h0
  have h1 := hsum l2RatB 1; simp only [mul_one] at h1
  have h2 := hsum l2RatC 2; simp only [show 12 * 2 = 24 by norm_num] at h2
  rw [h0, h1, h2]
  split_ifs <;> omega

private lemma coeff_l2EvenRat_formula (s : Fin 12) (m : ℕ) :
    l2EvenRat.coeff (s.1 + 12 * m) =
      l2RatA s + (2 * l2RatA s + l2RatB s) * (m : ℤ) +
        18 * ((Nat.choose m 2 : ℕ) : ℤ) := by
  have hrt := (residue_tail_formula (r := 3) (by omega) (d := ![2, 3, 4])
    (fun i ↦ by fin_cases i <;> decide) (L := 12) (by omega)
    (fun i ↦ by fin_cases i <;> decide) l2EvenPoly).2 s.1 s.2 2 m
    (fun j hj ↦ by rw [l2ClearedPoly_eq, coeff_l2ClearedPoly s j]; simp [show j ≠ 0 by omega,
      show j ≠ 1 by omega, show j ≠ 2 by omega]) (by omega)
  have hF : l2EvenRat = l2EvenPoly.toPowerSeries * ∏ i : Fin 3, eulerFactorInv (![2, 3, 4] i) := by
    rw [l2EvenRat, Fin.prod_univ_three]; rfl
  rw [← hF, l2ClearedPoly_eq] at hrt
  rw [hrt, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add,
    coeff_l2ClearedPoly s 0, coeff_l2ClearedPoly s 1, coeff_l2ClearedPoly s 2]
  simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, show (3 - 1 : ℕ) = 2 by rfl]
  have hb0 : intBinom ((m : ℤ) - (0 : ℕ) + ((2 : ℕ) : ℤ)) 2 =
      (Nat.choose m 2 : ℤ) + 2 * (m : ℤ) + 1 := by
    rw [show (m : ℤ) - (0 : ℕ) + ((2 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      intBinom_natCast, Nat.choose_succ_succ (m + 1) 1, Nat.choose_succ_succ m 1,
      Nat.choose_one_right, Nat.choose_one_right]; push_cast; ring
  have hb1 : intBinom ((m : ℤ) - (1 : ℕ) + ((2 : ℕ) : ℤ)) 2 =
      (Nat.choose m 2 : ℤ) + (m : ℤ) := by
    rw [show (m : ℤ) - (1 : ℕ) + ((2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      intBinom_natCast, Nat.choose_succ_succ m 1, Nat.choose_one_right]; push_cast; ring
  have hb2 : intBinom ((m : ℤ) - (2 : ℕ) + ((2 : ℕ) : ℤ)) 2 = (Nat.choose m 2 : ℤ) := by
    rw [show (m : ℤ) - (2 : ℕ) + ((2 : ℕ) : ℤ) = (m : ℤ) by push_cast; ring, intBinom_natCast]
  have hsum18 : l2RatA s + l2RatB s + l2RatC s = 18 := by
    fin_cases s <;> decide
  rw [hb0, hb1, hb2]
  linear_combination (Nat.choose m 2 : ℤ) * hsum18

private lemma isNonnegZ_l2EvenRat : IsNonnegZ l2EvenRat := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  set s : Fin 12 := ⟨n % 12, Nat.mod_lt n (by omega)⟩
  set m := n / 12
  have hn : n = s.1 + 12 * m := by dsimp only [s, m]; omega
  rw [hn, coeff_l2EvenRat_formula s m]
  have hA : 0 ≤ l2RatA s := (by decide : ∀ r : Fin 12, 0 ≤ l2RatA r) s
  have hB : 0 ≤ 2 * l2RatA s + l2RatB s :=
    (by decide : ∀ r : Fin 12, 0 ≤ 2 * l2RatA r + l2RatB r) s
  have hC : (0 : ℤ) ≤ (Nat.choose m 2 : ℕ) := Nat.cast_nonneg _
  nlinarith

private lemma two_le_coeff_l2EvenRat {n : ℕ} (hn : 2 ≤ n) : 2 ≤ l2EvenRat.coeff n := by
  set s : Fin 12 := ⟨n % 12, Nat.mod_lt n (by omega)⟩
  set m := n / 12
  have hneq : n = s.1 + 12 * m := by dsimp only [s, m]; omega
  rw [hneq, coeff_l2EvenRat_formula s m]
  have hC : (0 : ℤ) ≤ (Nat.choose m 2 : ℕ) := Nat.cast_nonneg _
  by_cases hs1 : s = 1
  · have hsval : s.1 = 1 := congrArg Fin.val hs1
    have hm1 : 1 ≤ m := by dsimp only [s, m] at hsval ⊢; omega
    rw [hs1]
    have hA : l2RatA 1 = 0 := by decide
    have hB : 2 * l2RatA 1 + l2RatB 1 = 27 := by decide
    rw [hB, hA]; nlinarith
  · have hA : 2 ≤ l2RatA s := (by decide : ∀ r : Fin 12, r ≠ 1 → 2 ≤ l2RatA r) s hs1
    have hB : 0 ≤ 2 * l2RatA s + l2RatB s :=
      (by decide : ∀ r : Fin 12, 0 ≤ 2 * l2RatA r + l2RatB r) s
    nlinarith

private lemma coeff_l2EvenRat_le_l2EvenSlice (n : ℕ) :
    l2EvenRat.coeff n ≤ l2EvenSlice.coeff n := by
  have htail : IsNonnegZ (eulerProd (fun k ↦ if 5 ≤ k then 1 else 0) - 1) := by
    have h := isNonnegZ_sub_const_of_coeff_zero
      (isNonnegZ_eulerProd (fun k ↦ if 5 ≤ k then 1 else 0))
      (c := 1) (by rw [coeff_zero_eulerProd])
    simpa using h
  have hpQ2 : IsNonnegZ (l2EvenPoly.toPowerSeries * scalarQ2 - l2EvenRat) := by
    rw [scalarQ2_eq_rat_mul_tail,
      show l2EvenPoly.toPowerSeries *
          ((eulerFactorInv 2 * eulerFactorInv 3 * eulerFactorInv 4) *
            eulerProd (fun k ↦ if 5 ≤ k then 1 else 0)) - l2EvenRat =
        l2EvenRat * (eulerProd (fun k ↦ if 5 ≤ k then 1 else 0) - 1) by
          rw [l2EvenRat]; ring]
    exact isNonnegZ_mul isNonnegZ_l2EvenRat htail
  have hHQ2_nn : IsNonnegZ (l2EvenH * scalarQ2) :=
    isNonnegZ_iff.mpr fun k ↦ by
      have h1 := coeff_l2EvenH_mul_scalarQ2_ge k
      have h2 := isNonnegZ_iff.mp hpQ2 k
      have h3 := isNonnegZ_iff.mp isNonnegZ_l2EvenRat k
      rw [map_sub] at h2; linarith
  have hT0 : IsNonnegZ (thetaT0 - 1) := by
    have h0 : thetaT0.coeff 0 = 1 := by
      rw [thetaT0_def, show (0 : ℕ) = 2 * 0 by rfl, coeff_expand_mul, psiSeries_def,
        coeff_ramanujanPsi]; norm_num
    simpa using isNonnegZ_sub_const_of_coeff_zero isNonnegZ_thetaT0 (c := 1) (by rw [h0])
  have hslice_sub : IsNonnegZ (l2EvenSlice - l2EvenH * scalarQ2) := by
    rw [l2EvenSlice_eq_mul_H,
      show thetaT0 * (l2EvenH * scalarQ2) - l2EvenH * scalarQ2 =
        (thetaT0 - 1) * (l2EvenH * scalarQ2) by ring]
    exact isNonnegZ_mul hT0 hHQ2_nn
  have h1 := isNonnegZ_iff.mp hslice_sub n
  have h2 := coeff_l2EvenH_mul_scalarQ2_ge n
  have h3 := isNonnegZ_iff.mp hpQ2 n
  rw [map_sub] at h1 h3; linarith

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-scalar-capacity`): $g \ge 0$. -/
theorem isNonnegZ_l2EvenSlice : IsNonnegZ l2EvenSlice :=
  isNonnegZ_iff.mpr fun n ↦
    le_trans (isNonnegZ_iff.mp isNonnegZ_l2EvenRat n) (coeff_l2EvenRat_le_l2EvenSlice n)

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-scalar-capacity`): $g_0 = 3$. -/
theorem coeff_l2EvenSlice_zero : l2EvenSlice.coeff 0 = 3 := by
  have ht0 : thetaT0.coeff 0 = 1 := by
    rw [thetaT0_def, show (0 : ℕ) = 2 * 0 by rfl, coeff_expand_mul, psiSeries_def,
      coeff_ramanujanPsi]; norm_num
  have hp0 : phiSeries.coeff 0 = 1 := by rw [phiSeries_def, coeff_ramanujanPhi_zero]
  have hq0 : scalarQ2.coeff 0 = 1 := by rw [scalarQ2_def, coeff_zero_eulerProd]
  rw [l2EvenSlice_eq_mul_H, l2EvenH,
    show 4 * (1 + PowerSeries.X) * thetaT0 ^ 2 =
      PowerSeries.C 4 * ((1 + PowerSeries.X) * thetaT0 ^ 2) by simp; ring]
  simp [PowerSeries.coeff_mul, sq, ht0, hp0, hq0]

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-scalar-capacity`): $g_1 = 0$. -/
theorem coeff_l2EvenSlice_one : l2EvenSlice.coeff 1 = 0 := by
  have ht0 : thetaT0.coeff 0 = 1 := by
    rw [thetaT0_def, show (0 : ℕ) = 2 * 0 by rfl, coeff_expand_mul, psiSeries_def,
      coeff_ramanujanPsi]; norm_num
  have ht1 : thetaT0.coeff 1 = 0 := by
    rw [thetaT0_def, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide)]
  have hp0 : phiSeries.coeff 0 = 1 := by rw [phiSeries_def, coeff_ramanujanPhi_zero]
  have hp1 : phiSeries.coeff 1 = 2 := by rw [phiSeries_def, coeff_ramanujanPhi]; norm_num
  have hq0 : scalarQ2.coeff 0 = 1 := by rw [scalarQ2_def, coeff_zero_eulerProd]
  have hq1 : scalarQ2.coeff 1 = 0 := by
    rw [scalarQ2_def, coeff_eulerProd_eq_prod_of_le _ le_rfl]
    simp
  have hH1 : l2EvenH.coeff 1 = 0 := by
    rw [l2EvenH, map_sub, sq, sq,
      show 4 * (1 + PowerSeries.X) * (thetaT0 * thetaT0) =
        PowerSeries.C 4 * ((1 + PowerSeries.X) * (thetaT0 * thetaT0)) by simp; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, PowerSeries.coeff_mul, ht0, ht1, hp0, hp1]
  rw [l2EvenSlice_eq_mul_H, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, PowerSeries.coeff_mul, ht0, ht1, hq0, hq1, hH1]

/-- **Lemma `lem:l2-quartic-spectrum`** (`eq:l2-scalar-capacity`): $g_n \ge 2$ for every
$n \ge 2$. -/
theorem two_le_coeff_l2EvenSlice {n : ℕ} (hn : 2 ≤ n) : 2 ≤ l2EvenSlice.coeff n :=
  le_trans (two_le_coeff_l2EvenRat hn) (coeff_l2EvenRat_le_l2EvenSlice n)

/-! ### Outer coefficient allocation and Proposition `prop:local-L2` -/

private inductive L2NegLbl where
  | pos (h : ℤ)
  | neg (h : ℤ) (slot : Fin 2)
  deriving DecidableEq

private abbrev L2PosLbl : Type :=
  {p : ℤ × ℕ × ℕ // Even p.1 ∧ p.2.2 < (l2EvenSlice.coeff p.2.1).toNat}

private def l2Quad (r : ℤ) : ℤ := r * (2 * r - 1)

private def l2DegP (j : ℤ) (p : L2PosLbl) : ℕ :=
  (l2Quad (j - p.1.1) + p.1.1 ^ 2 / 2 + 1 + 2 * (p.1.2.1 : ℤ)).toNat

private def l2DegN (j : ℤ) : L2NegLbl → ℕ
  | .pos h => (l2Quad (j - (1 + 4 * h)) + ((1 + 4 * h) ^ 2 + 3) / 2).toNat
  | .neg h _ => (l2Quad (j - (-1 + 4 * h)) + ((-1 + 4 * h) ^ 2 + 15) / 2).toNat

private lemma l2DegP_eq_int (j : ℤ) (p : L2PosLbl) :
    (l2DegP j p : ℤ) = l2Quad (j - p.1.1) + p.1.1 ^ 2 / 2 + 1 + 2 * (p.1.2.1 : ℤ) := by
  have h1 : 0 ≤ l2Quad (j - p.1.1) := quad_nonneg_2h _
  have h2 : 0 ≤ p.1.1 ^ 2 / 2 := Int.ediv_nonneg (sq_nonneg _) (by norm_num)
  dsimp only [l2DegP]; omega

private lemma l2DegN_pos_eq_int (j h : ℤ) :
    (l2DegN j (.pos h) : ℤ) = l2Quad (j - (1 + 4 * h)) + ((1 + 4 * h) ^ 2 + 3) / 2 := by
  have h1 : 0 ≤ l2Quad (j - (1 + 4 * h)) := quad_nonneg_2h _
  have h2 : 0 ≤ ((1 + 4 * h) ^ 2 + 3) / 2 := Int.ediv_nonneg (by nlinarith) (by norm_num)
  dsimp only [l2DegN]; omega

private lemma l2DegN_neg_eq_int (j h : ℤ) (slot : Fin 2) :
    (l2DegN j (.neg h slot) : ℤ) = l2Quad (j - (-1 + 4 * h)) + ((-1 + 4 * h) ^ 2 + 15) / 2 := by
  have h1 : 0 ≤ l2Quad (j - (-1 + 4 * h)) := quad_nonneg_2h _
  have h2 : 0 ≤ ((-1 + 4 * h) ^ 2 + 15) / 2 := Int.ediv_nonneg (by nlinarith) (by norm_num)
  dsimp only [l2DegN]; omega

private lemma l2FinP (j : ℤ) (M : ℕ) : Set.Finite {p : L2PosLbl | l2DegP j p ≤ M} := by
  let B : ℕ := ∑ m ∈ range (M + 1), (l2EvenSlice.coeff m).toNat + 1
  let box : Finset (ℤ × ℕ × ℕ) :=
    Icc (-(2 * (M : ℤ) + 2)) (2 * (M : ℤ) + 2) ×ˢ (range (M + 1) ×ˢ range B)
  refine (box.finite_toSet.preimage
    (Subtype.val_injective : Function.Injective (Subtype.val : L2PosLbl → ℤ × ℕ × ℕ)).injOn).subset
    fun (p : L2PosLbl) hp ↦ ?_
  change p.1 ∈ box
  have hdeg : (l2DegP j p : ℤ) ≤ (M : ℤ) := by exact_mod_cast hp
  rw [l2DegP_eq_int] at hdeg
  have hq : 0 ≤ l2Quad (j - p.1.1) := quad_nonneg_2h _
  have ht2 : 0 ≤ p.1.1 ^ 2 / 2 := Int.ediv_nonneg (sq_nonneg _) (by norm_num)
  have hm : p.1.2.1 ≤ M := by omega
  have ht : -(2 * (M : ℤ) + 2) ≤ p.1.1 ∧ p.1.1 ≤ 2 * (M : ℤ) + 2 := by
    have hsq : p.1.1 ^ 2 ≤ 2 * (M : ℤ) + 1 := by omega
    constructor <;> nlinarith
  have hk : p.1.2.2 < B := lt_of_lt_of_le p.2.2 (by
    have hle : (l2EvenSlice.coeff p.1.2.1).toNat ≤
        ∑ m ∈ range (M + 1), (l2EvenSlice.coeff m).toNat :=
      single_le_sum (f := fun m ↦ (l2EvenSlice.coeff m).toNat)
        (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hm))
    omega)
  exact mem_product.mpr
    ⟨mem_Icc.mpr ht, mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hk⟩⟩

private lemma l2FinN (j : ℤ) (M : ℕ) : Set.Finite {n : L2NegLbl | l2DegN j n ≤ M} := by
  let S : Finset L2NegLbl :=
    (Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)).image L2NegLbl.pos ∪
      ((Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)) ×ˢ (univ : Finset (Fin 2))).image
        fun p ↦ L2NegLbl.neg p.1 p.2
  refine S.finite_toSet.subset fun n hn ↦ ?_
  change n ∈ S
  have hdeg : (l2DegN j n : ℤ) ≤ (M : ℤ) := by exact_mod_cast hn
  cases n with
  | pos h =>
    rw [l2DegN_pos_eq_int] at hdeg
    have hq : 0 ≤ l2Quad (j - (1 + 4 * h)) := quad_nonneg_2h _
    have hsq : (1 + 4 * h) ^ 2 + 3 ≤ 2 * (M : ℤ) + 1 := by omega
    exact mem_union_left _ (mem_image.mpr ⟨h, mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, rfl⟩)
  | neg h slot =>
    rw [l2DegN_neg_eq_int] at hdeg
    have hq : 0 ≤ l2Quad (j - (-1 + 4 * h)) := quad_nonneg_2h _
    have hsq : (-1 + 4 * h) ^ 2 + 15 ≤ 2 * (M : ℤ) + 1 := by omega
    exact mem_union_right _ (mem_image.mpr
      ⟨(h, slot), mem_product.mpr ⟨mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, mem_univ _⟩, rfl⟩)

private def l2Alloc (j : ℤ) (hj : j = -1 ∨ j = 0 ∨ j = 1) : L2NegLbl → L2PosLbl
  | .pos h =>
      if hh : 0 ≤ h then
        ⟨(4 * h, (2 - 2 * j + 10 * h).toNat, 0), ⟨2 * h, by ring⟩, by
          dsimp only
          by_cases hm0 : (2 - 2 * j + 10 * h).toNat = 0
          · rw [hm0, coeff_l2EvenSlice_zero]; norm_num
          · have hm2 : 2 ≤ (2 - 2 * j + 10 * h).toNat := by
              rcases hj with rfl | rfl | rfl <;> omega
            have := two_le_coeff_l2EvenSlice hm2; omega⟩
      else
        ⟨(4 * h + 2, (2 * j - 4 - 10 * h).toNat, 0), ⟨2 * h + 1, by ring⟩, by
          dsimp only
          have hm2 : 2 ≤ (2 * j - 4 - 10 * h).toNat := by rcases hj with rfl | rfl | rfl <;> omega
          have := two_le_coeff_l2EvenSlice hm2; omega⟩
  | .neg h slot =>
      if hh : h ≤ 0 then
        ⟨(4 * h, (2 * j + 4 - 10 * h).toNat, slot.1), ⟨2 * h, by ring⟩, by
          dsimp only
          have hm2 : 2 ≤ (2 * j + 4 - 10 * h).toNat := by rcases hj with rfl | rfl | rfl <;> omega
          have := two_le_coeff_l2EvenSlice hm2; have := slot.2; omega⟩
      else
        ⟨(4 * h - 2, (10 * h - 2 * j).toNat, slot.1), ⟨2 * h - 1, by ring⟩, by
          dsimp only
          have hm2 : 2 ≤ (10 * h - 2 * j).toNat := by rcases hj with rfl | rfl | rfl <;> omega
          have := two_le_coeff_l2EvenSlice hm2; have := slot.2; omega⟩

private lemma l2Alloc_injective (j : ℤ) (hj : j = -1 ∨ j = 0 ∨ j = 1) :
    Function.Injective (l2Alloc j hj) := by
  intro a b hab
  have hval := congrArg Subtype.val hab
  cases a with
  | pos ha =>
    cases b with
    | pos hb =>
      dsimp only [l2Alloc] at hval
      split_ifs at hval <;> simp only [Prod.mk.injEq] at hval
      · exact congrArg L2NegLbl.pos (by omega)
      · omega
      · omega
      · exact congrArg L2NegLbl.pos (by omega)
    | neg hb sb =>
      dsimp only [l2Alloc] at hval
      split_ifs at hval <;> simp only [Prod.mk.injEq] at hval <;>
        (rcases hj with rfl | rfl | rfl <;> omega)
  | neg ha sa =>
    cases b with
    | pos hb =>
      dsimp only [l2Alloc] at hval
      split_ifs at hval <;> simp only [Prod.mk.injEq] at hval <;>
        (rcases hj with rfl | rfl | rfl <;> omega)
    | neg hb sb =>
      dsimp only [l2Alloc] at hval
      split_ifs at hval <;> simp only [Prod.mk.injEq] at hval
      · exact congrArg₂ L2NegLbl.neg (by omega) (Fin.ext hval.2.2)
      · omega
      · omega
      · exact congrArg₂ L2NegLbl.neg (by omega) (Fin.ext hval.2.2)

private lemma l2Alloc_deg (j : ℤ) (hj : j = -1 ∨ j = 0 ∨ j = 1) (n : L2NegLbl) :
    l2DegP j (l2Alloc j hj n) = l2DegN j n := by
  zify; rw [l2DegP_eq_int]
  cases n with
  | pos h =>
    rw [l2DegN_pos_eq_int]; dsimp only [l2Alloc]
    split_ifs with hh
    · have hm : ((2 - 2 * j + 10 * h).toNat : ℤ) = 2 - 2 * j + 10 * h := by
        rcases hj with rfl | rfl | rfl <;> omega
      rw [hm, show (4 * h) ^ 2 = 2 * (8 * h ^ 2) by ring,
        show (1 + 4 * h) ^ 2 + 3 = 2 * (8 * h ^ 2 + 4 * h + 2) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
      dsimp only [l2Quad]; ring
    · have hm : ((2 * j - 4 - 10 * h).toNat : ℤ) = 2 * j - 4 - 10 * h := by
        rcases hj with rfl | rfl | rfl <;> omega
      rw [hm, show (4 * h + 2) ^ 2 = 2 * (8 * h ^ 2 + 8 * h + 2) by ring,
        show (1 + 4 * h) ^ 2 + 3 = 2 * (8 * h ^ 2 + 4 * h + 2) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
      dsimp only [l2Quad]; ring
  | neg h slot =>
    rw [l2DegN_neg_eq_int]; dsimp only [l2Alloc]
    split_ifs with hh
    · have hm : ((2 * j + 4 - 10 * h).toNat : ℤ) = 2 * j + 4 - 10 * h := by
        rcases hj with rfl | rfl | rfl <;> omega
      rw [hm, show (4 * h) ^ 2 = 2 * (8 * h ^ 2) by ring,
        show (-1 + 4 * h) ^ 2 + 15 = 2 * (8 * h ^ 2 - 4 * h + 8) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
      dsimp only [l2Quad]; ring
    · have hm : ((10 * h - 2 * j).toNat : ℤ) = 10 * h - 2 * j := by
        rcases hj with rfl | rfl | rfl <;> omega
      rw [hm, show (4 * h - 2) ^ 2 = 2 * (8 * h ^ 2 - 8 * h + 2) by ring,
        show (-1 + 4 * h) ^ 2 + 15 = 2 * (8 * h ^ 2 - 4 * h + 8) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
      dsimp only [l2Quad]; ring

private lemma coeffU_localL2_nonneg_of_rep (j : ℤ) (hj : j = -1 ∨ j = 0 ∨ j = 1) :
    IsNonnegZ (coeffU j localL2) := by
  classical
  refine isNonnegZ_iff.mpr fun N ↦ ?_
  rw [localL2_eq_thetaS_mul,
    coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_support_le hn hh) j]
  have hcard := coefficient_allocation_card (r := 0) (l2DegP j) (fun _ ↦ Fin.elim0)
    (l2DegN j) (fun _ ↦ Fin.elim0) (l2FinP j) (l2FinN j) (l2Alloc j hj)
    (l2Alloc_injective j hj) (l2Alloc_deg j hj) (fun _ ↦ rfl) N Fin.elim0
  set finP := ((l2FinP j N).subset fun _ hp ↦ le_of_eq hp.1 :
    Set.Finite {p : L2PosLbl |
      l2DegP j p = N ∧ (fun _ : L2PosLbl ↦ Fin.elim0) p = Fin.elim0}).toFinset
  set finN := ((l2FinN j N).subset fun _ hn ↦ le_of_eq hn.1 :
    Set.Finite {n : L2NegLbl |
      l2DegN j n = N ∧ (fun _ : L2NegLbl ↦ Fin.elim0) n = Fin.elim0}).toFinset
  have hreidx :
      ∑ r ∈ Icc (-(N : ℤ)) (N : ℤ), (coeffU r thetaS * coeffU (j - r) localR2).coeff N =
        ∑ s ∈ Icc (-(N : ℤ) - 1) ((N : ℤ) + 1),
          (PowerSeries.X ^ (l2Quad (j - s)).toNat * coeffU s localR2).coeff N := by
    refine sum_bij_ne_zero (fun r _ _ ↦ j - r) ?_ (fun _ _ _ _ _ _ h ↦ by omega) ?_ ?_
    · intro r hr _; rw [mem_Icc] at hr ⊢; rcases hj with rfl | rfl | rfl <;> omega
    · intro s hs hne
      have hr_in : j - s ∈ Icc (-(N : ℤ)) (N : ℤ) := by
        rw [coeff_X_pow_mul'] at hne
        have hle : (l2Quad (j - s)).toNat ≤ N := by by_contra h; exact hne (by simp [h])
        have hq := quad_nonneg_2h (j - s)
        have hqle : (j - s) * (2 * (j - s) - 1) ≤ (N : ℤ) := by
          dsimp only [l2Quad] at hle; omega
        rw [mem_Icc]; constructor <;> nlinarith
      refine ⟨j - s, hr_in, ?_, by ring⟩
      simpa [coeffU_thetaS, l2Quad, sub_sub_cancel] using hne
    · intro r _ _; rw [coeffU_thetaS, sub_sub_cancel]; rfl
  rw [hreidx]
  set S : Finset ℤ := Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)
  have hPsum :
      (finP.card : ℤ) =
        ∑ s ∈ S.filter Even,
          (PowerSeries.X ^ (l2Quad (j - s)).toNat * coeffU s localR2).coeff N := by
    have hfib : finP.card =
        ∑ s ∈ S.filter Even, (finP.filter fun p ↦ p.1.1 = s).card := by
      rw [← card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hab (h1.symm.trans h2))]
      congr 1; ext p
      simp only [mem_biUnion, mem_filter]
      refine ⟨fun hp ↦ ⟨p.1.1, ⟨?_, p.2.1⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
      have hdeg : l2DegP j p = N := (Set.Finite.mem_toFinset _ |>.mp hp).1
      have hdegZ : (l2DegP j p : ℤ) = (N : ℤ) := by exact_mod_cast hdeg
      rw [l2DegP_eq_int] at hdegZ
      have hq := quad_nonneg_2h (j - p.1.1)
      have ht2 : 0 ≤ p.1.1 ^ 2 / 2 := Int.ediv_nonneg (sq_nonneg _) (by norm_num)
      have hqle : (j - p.1.1) * (2 * (j - p.1.1) - 1) ≤ (N : ℤ) := by
        dsimp only [l2Quad] at hdegZ; omega
      rw [mem_Icc]; rcases hj with rfl | rfl | rfl <;> constructor <;> nlinarith
    rw [hfib, Nat.cast_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    have hev : Even s := (mem_filter.mp hs).2
    rw [coeffU_localR2_even hev, ← mul_assoc, ← pow_add, coeff_X_pow_mul']
    set base : ℕ := (l2Quad (j - s)).toNat + (s ^ 2 / 2 + 1).toNat
    have hbaseZ : (base : ℤ) = l2Quad (j - s) + s ^ 2 / 2 + 1 := by
      have h1 : 0 ≤ l2Quad (j - s) := quad_nonneg_2h _
      have h2 : 0 ≤ s ^ 2 / 2 := Int.ediv_nonneg (sq_nonneg _) (by norm_num)
      dsimp only [base]; omega
    by_cases hcond : base ≤ N ∧ 2 ∣ (N - base)
    · obtain ⟨hle, m, hm⟩ := hcond
      simp only [hle, ↓reduceIte, hm, coeff_expand_mul]
      have hcard_s : (finP.filter fun p ↦ p.1.1 = s).card = (l2EvenSlice.coeff m).toNat := by
        rw [← card_range (l2EvenSlice.coeff m).toNat]
        refine Finset.card_bij (fun p _ ↦ p.1.2.2) ?_ ?_ ?_
        · intro p hp
          have hp_mem := (mem_filter.mp hp).1
          have hps : p.1.1 = s := (mem_filter.mp hp).2
          have hdeg : (l2DegP j p : ℤ) = (N : ℤ) := by
            exact_mod_cast (Set.Finite.mem_toFinset _ |>.mp hp_mem).1
          rw [l2DegP_eq_int, hps] at hdeg
          have hmeq : p.1.2.1 = m := by omega
          exact mem_range.mpr (hmeq ▸ p.2.2)
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp1_s : p₁.1.1 = s := (mem_filter.mp hp₁).2
          have hp2_s : p₂.1.1 = s := (mem_filter.mp hp₂).2
          have hd1 : (l2DegP j p₁ : ℤ) = (N : ℤ) := by
            exact_mod_cast (Set.Finite.mem_toFinset _ |>.mp (mem_filter.mp hp₁).1).1
          have hd2 : (l2DegP j p₂ : ℤ) = (N : ℤ) := by
            exact_mod_cast (Set.Finite.mem_toFinset _ |>.mp (mem_filter.mp hp₂).1).1
          rw [l2DegP_eq_int, hp1_s] at hd1; rw [l2DegP_eq_int, hp2_s] at hd2
          exact Subtype.ext (Prod.ext (hp1_s.trans hp2_s.symm) (Prod.ext (by omega) heq))
        · intro k hk
          let p0 : L2PosLbl := ⟨(s, m, k), hev, mem_range.mp hk⟩
          refine ⟨p0, mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
          dsimp only [finP]
          rw [Set.Finite.mem_toFinset]
          refine ⟨?_, rfl⟩
          zify; rw [l2DegP_eq_int]; dsimp only [p0]; omega
      rw [hcard_s, Int.toNat_of_nonneg (isNonnegZ_iff.mp isNonnegZ_l2EvenSlice m)]
    · have hempty : finP.filter (fun p ↦ p.1.1 = s) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro p hp
        have hps : p.1.1 = s := (mem_filter.mp hp).2
        have hd : (l2DegP j p : ℤ) = (N : ℤ) := by
          exact_mod_cast (Set.Finite.mem_toFinset _ |>.mp (mem_filter.mp hp).1).1
        rw [l2DegP_eq_int, hps] at hd
        exact hcond ⟨by omega, p.1.2.1, by omega⟩
      rw [hempty, card_empty, Nat.cast_zero]
      split_ifs with hle
      · have hnd : ¬ 2 ∣ (N - base) := fun hd ↦ hcond ⟨hle, hd⟩
        rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hnd]
      · rfl
  have hNsum :
      -(finN.card : ℤ) ≤
        ∑ s ∈ S.filter (fun s ↦ ¬ Even s),
          (PowerSeries.X ^ (l2Quad (j - s)).toNat * coeffU s localR2).coeff N := by
    have hfib : finN.card =
        ∑ s ∈ S.filter (fun s ↦ ¬ Even s),
          (finN.filter fun n ↦
            (match n with | .pos h => 1 + 4 * h | .neg h _ => -1 + 4 * h) = s).card := by
      rw [← card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hab (h1.symm.trans h2))]
      congr 1; ext n
      simp only [mem_biUnion, mem_filter]
      refine ⟨fun hn ↦ ?_, fun ⟨_, _, hn, _⟩ ↦ hn⟩
      have hd : (l2DegN j n : ℤ) = (N : ℤ) := by
        exact_mod_cast (Set.Finite.mem_toFinset _ |>.mp hn).1
      cases n with
      | pos h =>
        rw [l2DegN_pos_eq_int] at hd
        have h2 : 0 ≤ ((1 + 4 * h) ^ 2 + 3) / 2 := Int.ediv_nonneg (by nlinarith) (by norm_num)
        have hqle : (j - (1 + 4 * h)) * (2 * (j - (1 + 4 * h)) - 1) ≤ (N : ℤ) := by
          dsimp only [l2Quad] at hd; omega
        refine ⟨1 + 4 * h,
          ⟨mem_Icc.mpr ?_, Int.not_even_iff_odd.mpr ⟨2 * h, by ring⟩⟩, hn, rfl⟩
        rcases hj with rfl | rfl | rfl <;> constructor <;> nlinarith
      | neg h slot =>
        rw [l2DegN_neg_eq_int] at hd
        have h2 : 0 ≤ ((-1 + 4 * h) ^ 2 + 15) / 2 := Int.ediv_nonneg (by nlinarith) (by norm_num)
        have hqle : (j - (-1 + 4 * h)) * (2 * (j - (-1 + 4 * h)) - 1) ≤ (N : ℤ) := by
          dsimp only [l2Quad] at hd; omega
        refine ⟨-1 + 4 * h,
          ⟨mem_Icc.mpr ?_, Int.not_even_iff_odd.mpr ⟨2 * h - 1, by ring⟩⟩, hn, rfl⟩
        rcases hj with rfl | rfl | rfl <;> constructor <;> nlinarith
    rw [hfib, Nat.cast_sum, ← sum_neg_distrib]
    refine sum_le_sum fun s hs ↦ ?_
    have hodd : Odd s := Int.not_even_iff_odd.mp (mem_filter.mp hs).2
    obtain ⟨m, rfl⟩ := hodd
    rcases Int.even_or_odd m with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [show 2 * (h + h) + 1 = 1 + 4 * h by ring, coeffU_localR2_one_mod_four h,
        ← mul_assoc, ← pow_add]
      have hdecomp :
          expand 2 (NeZero.ne 2) l2OddPlus =
            expand 2 (NeZero.ne 2) (l2OddPlus + PowerSeries.X) - PowerSeries.X ^ 2 := by
        conv_lhs =>
          rw [show l2OddPlus = (l2OddPlus + PowerSeries.X) - PowerSeries.X by ring]
        rw [map_sub, expand_X]
      rw [hdecomp, mul_sub, map_sub]
      have hnn := isNonnegZ_iff.mp (isNonnegZ_mul
        (isNonnegZ_X_pow
          ((l2Quad (j - (1 + 4 * h))).toNat + (((1 + 4 * h) ^ 2 - 1) / 2).toNat))
        (isNonnegZ_expand (NeZero.ne 2) isNonnegZ_l2OddPlus_add_X)) N
      have hdeg_eq : (l2Quad (j - (1 + 4 * h))).toNat + (((1 + 4 * h) ^ 2 - 1) / 2).toNat + 2 =
          l2DegN j (.pos h) := by
        zify; rw [l2DegN_pos_eq_int]
        have hq : 0 ≤ l2Quad (j - (1 + 4 * h)) := quad_nonneg_2h _
        have h1 : ((1 + 4 * h) ^ 2 - 1) / 2 = 8 * h ^ 2 + 4 * h := by
          rw [show (1 + 4 * h) ^ 2 - 1 = 2 * (8 * h ^ 2 + 4 * h) by ring,
            Int.mul_ediv_cancel_left _ two_ne_zero]
        have h2 : ((1 + 4 * h) ^ 2 + 3) / 2 = 8 * h ^ 2 + 4 * h + 2 := by
          rw [show (1 + 4 * h) ^ 2 + 3 = 2 * (8 * h ^ 2 + 4 * h + 2) by ring,
            Int.mul_ediv_cancel_left _ two_ne_zero]
        have hnn1 : 0 ≤ 8 * h ^ 2 + 4 * h := by rcases le_or_gt h (-1) with h' | h' <;> nlinarith
        rw [h1, h2]; omega
      rw [← pow_add, hdeg_eq, coeff_X_pow]
      have hcard_s :
          ((finN.filter fun n ↦
              (match n with | .pos h' => 1 + 4 * h' | .neg h' _ => -1 + 4 * h') =
                1 + 4 * h).card : ℤ) = if N = l2DegN j (.pos h) then 1 else 0 := by
        by_cases hN : N = l2DegN j (.pos h)
        · simp only [hN, ↓reduceIte]
          have hsing : finN.filter (fun n ↦
              (match n with | .pos h' => 1 + 4 * h' | .neg h' _ => -1 + 4 * h') = 1 + 4 * h) =
              {.pos h} := by
            ext n; dsimp only [finN]
            simp only [mem_filter, mem_singleton, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            cases n with
            | pos h' =>
              simp only [L2NegLbl.pos.injEq]
              exact ⟨fun ⟨_, heq⟩ ↦ by omega, fun heq ↦ ⟨⟨heq ▸ hN.symm, trivial⟩, by omega⟩⟩
            | neg h' s' => simp only [reduceCtorEq, iff_false]; omega
          rw [hsing, card_singleton, Nat.cast_one]
        · simp only [hN, ↓reduceIte]
          have hemp : finN.filter (fun n ↦
              (match n with | .pos h' => 1 + 4 * h' | .neg h' _ => -1 + 4 * h') = 1 + 4 * h) =
              ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro n hn
            have hd := (Set.Finite.mem_toFinset _ |>.mp (mem_filter.mp hn).1).1
            have heq := (mem_filter.mp hn).2
            cases n with
            | pos h' =>
              dsimp only at heq
              have : h' = h := by omega
              subst this; exact hN hd.symm
            | neg h' s' => dsimp only at heq; omega
          rw [hemp, card_empty, Nat.cast_zero]
      rw [hcard_s]; linarith
    · rw [show 2 * (2 * h + 1) + 1 = -1 + 4 * (h + 1) by ring,
        coeffU_localR2_neg_one_mod_four (h + 1), ← mul_assoc, ← pow_add]
      set h' := h + 1
      have hdecomp :
          expand 2 (NeZero.ne 2) l2OddMinus =
            expand 2 (NeZero.ne 2) (l2OddMinus + 2 * PowerSeries.X ^ 4) -
              2 * ((PowerSeries.X : SeriesZ) ^ 2) ^ 4 := by
        conv_lhs =>
          rw [show l2OddMinus =
              (l2OddMinus + 2 * PowerSeries.X ^ 4) - 2 * PowerSeries.X ^ 4 by ring]
        rw [map_sub, map_mul, map_ofNat, map_pow, expand_X]
      rw [hdecomp, mul_sub, map_sub]
      have hnn := isNonnegZ_iff.mp (isNonnegZ_mul
        (isNonnegZ_X_pow
          ((l2Quad (j - (-1 + 4 * h'))).toNat + (((-1 + 4 * h') ^ 2 - 1) / 2).toNat))
        (isNonnegZ_expand (NeZero.ne 2) isNonnegZ_l2OddMinus_add_two_X_pow_four)) N
      have hdeg_eq :
          (l2Quad (j - (-1 + 4 * h'))).toNat + (((-1 + 4 * h') ^ 2 - 1) / 2).toNat + 8 =
            l2DegN j (.neg h' 0) := by
        zify; rw [l2DegN_neg_eq_int]
        have hq : 0 ≤ l2Quad (j - (-1 + 4 * h')) := quad_nonneg_2h _
        have h1 : ((-1 + 4 * h') ^ 2 - 1) / 2 = 8 * h' ^ 2 - 4 * h' := by
          rw [show (-1 + 4 * h') ^ 2 - 1 = 2 * (8 * h' ^ 2 - 4 * h') by ring,
            Int.mul_ediv_cancel_left _ two_ne_zero]
        have h2 : ((-1 + 4 * h') ^ 2 + 15) / 2 = 8 * h' ^ 2 - 4 * h' + 8 := by
          rw [show (-1 + 4 * h') ^ 2 + 15 = 2 * (8 * h' ^ 2 - 4 * h' + 8) by ring,
            Int.mul_ediv_cancel_left _ two_ne_zero]
        have hnn1 : 0 ≤ 8 * h' ^ 2 - 4 * h' := by rcases le_or_gt h' 0 with h0 | h0 <;> nlinarith
        rw [h1, h2]; omega
      have hterm :
          (PowerSeries.X : SeriesZ) ^ ((l2Quad (j - (-1 + 4 * h'))).toNat +
              (((-1 + 4 * h') ^ 2 - 1) / 2).toNat) * (2 * ((PowerSeries.X : SeriesZ) ^ 2) ^ 4) =
            PowerSeries.C 2 * PowerSeries.X ^ l2DegN j (.neg h' 0) := by
        rw [← hdeg_eq, show (PowerSeries.C (2 : ℤ) : SeriesZ) = 2 by simp, pow_add]
        ring
      rw [hterm, PowerSeries.coeff_C_mul, coeff_X_pow]
      have hcard_s :
          ((finN.filter fun n ↦
              (match n with | .pos h₁ => 1 + 4 * h₁ | .neg h₁ _ => -1 + 4 * h₁) =
                -1 + 4 * h').card : ℤ) = if N = l2DegN j (.neg h' 0) then 2 else 0 := by
        by_cases hN : N = l2DegN j (.neg h' 0)
        · simp only [hN, ↓reduceIte]
          have hpair : finN.filter (fun n ↦
              (match n with | .pos h₁ => 1 + 4 * h₁ | .neg h₁ _ => -1 + 4 * h₁) = -1 + 4 * h') =
              {.neg h' 0, .neg h' 1} := by
            ext n; dsimp only [finN]
            simp only [mem_filter, mem_insert, mem_singleton, Set.Finite.mem_toFinset,
              Set.mem_ofPred_eq]
            cases n with
            | pos h₁ => simp only [reduceCtorEq, or_self, iff_false]; omega
            | neg h₁ s₁ =>
              simp only [L2NegLbl.neg.injEq]
              constructor
              · intro ⟨_, heq⟩
                have : h₁ = h' := by omega
                fin_cases s₁ <;> [exact Or.inl ⟨this, rfl⟩; exact Or.inr ⟨this, rfl⟩]
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨hN.symm, trivial⟩, rfl⟩
                · exact ⟨⟨by dsimp only [l2DegN] at hN ⊢; exact hN.symm, trivial⟩, rfl⟩
          rw [hpair, card_pair (by simp), Nat.cast_ofNat]
        · simp only [hN, ↓reduceIte]
          have hemp : finN.filter (fun n ↦
              (match n with | .pos h₁ => 1 + 4 * h₁ | .neg h₁ _ => -1 + 4 * h₁) = -1 + 4 * h') =
              ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro n hn
            have hd := (Set.Finite.mem_toFinset _ |>.mp (mem_filter.mp hn).1).1
            have heq := (mem_filter.mp hn).2
            cases n with
            | pos h₁ => dsimp only at heq; omega
            | neg h₁ s₁ =>
              dsimp only at heq
              have : h₁ = h' := by omega
              subst this; exact hN (by dsimp only [l2DegN] at hd ⊢; exact hd.symm)
          rw [hemp, card_empty, Nat.cast_zero]
      rw [hcard_s]; split_ifs <;> linarith
  rw [← sum_filter_add_sum_filter_not S Even]
  have hcardZ : (finN.card : ℤ) ≤ (finP.card : ℤ) := by exact_mod_cast hcard
  linarith

/-- **Proposition `prop:local-L2`**:
$\mathcal{L}_2(u, q) = (\Theta^{(4)} + (q^3 - q) \Theta^{(2)} - q^4 \Theta^{(0)}) / D(q) \ge 0$.
-/
theorem isNonnegUQ_localL2 : IsNonnegUQ localL2 := by
  rw [localL2_eq_comb]
  refine isNonnegUQ_quintic_comb_of_three (-PowerSeries.X ^ 4 * eulerDInv)
    ((PowerSeries.X ^ 3 - PowerSeries.X) * eulerDInv) eulerDInv ?_ ?_ ?_
  · rw [← localL2_eq_comb]; exact coeffU_localL2_nonneg_of_rep (-1) (Or.inl rfl)
  · rw [← localL2_eq_comb]; exact coeffU_localL2_nonneg_of_rep 0 (Or.inr (Or.inl rfl))
  · rw [← localL2_eq_comb]; exact coeffU_localL2_nonneg_of_rep 1 (Or.inr (Or.inr rfl))

/-- **Proposition `prop:local-L2`** (kernel form):
$\mathsf{C} + q^3 \mathsf{A}' \ge 0$. -/
theorem isNonnegUQ_kernelC_add_X_cube_kernelA' :
    IsNonnegUQ (kernelC + PowerSeries.X ^ 3 * kernelA') := by
  rw [← localL2_eq_kernelC_add]
  exact isNonnegUQ_localL2

end Papers.arxiv_2610_28186
