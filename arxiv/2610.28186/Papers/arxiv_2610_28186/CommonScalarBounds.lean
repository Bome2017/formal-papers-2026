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


public import Papers.arxiv_2610_28186.QuarticSlices
public import Papers.arxiv_2610_28186.OneFactorBoundary

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common Scalar Bounds for the Local Inequalities

Formalization of Section 7.3 (`lem:common-scalar-bounds`) of `arXiv:2610.28186`: nonnegativity
and lower bounds for $V$, $G$, and $Q_3$, together with small-degree exact coefficients.

## Main declarations

- `isNonnegZ_scalarV`, `one_le_coeff_scalarV`, `isNonnegZ_scalarG_sub`, `isNonnegZ_scalarG`,
  `coeff_scalarV_zero`, `coeff_scalarV_one`, `coeff_scalarV_three`, `coeff_scalarG_zero`,
  `coeff_scalarG_one`, `coeff_scalarG_two`, `coeff_scalarG_three`, `coeff_scalarG_four`,
  `coeff_scalarG_five`, `coeff_scalarG_six`, `coeff_scalarG_seven`, `coeff_scalarQ3_ge`:
  Lemma `lem:common-scalar-bounds`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 7:
  Lemma `lem:common-scalar-bounds`.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Section 7.3: Common scalar bounds (`lem:common-scalar-bounds`) -/

/-- **Lemma `lem:common-scalar-bounds`** (`eq:compensated-basic-bounds`): $V = K/E + x \ge 0$. -/
theorem isNonnegZ_scalarV : IsNonnegZ scalarV := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [scalarV_def, scalarK_def, scalarA_def, scalarB_def, map_add,
    coeff_theta0_sub_X_mul_theta1_mul eulerEInv (M := n) (by nlinarith), ← map_add]
  have hsplit : (∑ m ∈ range (n + 1), (X : SeriesZ) ^ (2 * m ^ 2) * (1 - X ^ (2 * m + 1)) ^ 2 *
        eulerEInv) + X =
      ((1 - X) ^ 2 * eulerEInv + X) +
        ∑ m ∈ Icc 1 n, (X : SeriesZ) ^ (2 * m ^ 2) * ((1 - X ^ (2 * m + 1)) ^ 2 * eulerEInv) := by
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos n), show Ico 1 (n + 1) = Icc 1 n by ext k; simp]
    simp only [mul_assoc, sq, mul_zero, pow_zero, one_mul, zero_add, pow_one]; ring
  rw [hsplit]
  exact isNonnegZ_iff.mp (isNonnegZ_add exceptional_one_factor_square.1
    (isNonnegZ_sum (Icc 1 n) fun m hm ↦ isNonnegZ_mul (isNonnegZ_X_pow _)
      (one_factor_large_square (by have := (mem_Icc.mp hm).1; omega)))) n

/-- **Lemma `lem:common-scalar-bounds`** (`eq:compensated-basic-bounds`): $V_n \ge 1$ for
$n \ge 2$. -/
theorem one_le_coeff_scalarV {n : ℕ} (hn : 2 ≤ n) : 1 ≤ scalarV.coeff n := by
  rw [scalarV_def, scalarK_def, scalarA_def, scalarB_def, map_add,
    coeff_theta0_sub_X_mul_theta1_mul eulerEInv (M := n + 1) (by nlinarith), ← map_add]
  have hsplit : (∑ m ∈ range (n + 2), (X : SeriesZ) ^ (2 * m ^ 2) * (1 - X ^ (2 * m + 1)) ^ 2 *
        eulerEInv) + X =
      ((1 - X) ^ 2 * eulerEInv + X) + (X ^ 2 * ((1 - X ^ 3) ^ 2 * eulerEInv)) +
        ∑ m ∈ Icc 2 (n + 1),
          (X : SeriesZ) ^ (2 * m ^ 2) * ((1 - X ^ (2 * m + 1)) ^ 2 * eulerEInv) := by
    rw [sum_range_eq_add_Ico _ (by omega : 0 < n + 2),
      show Ico 1 (n + 2) = insert 1 (Icc 2 (n + 1)) by ext k; simp; omega, sum_insert (by simp)]
    simp only [mul_assoc, mul_zero, zero_add, pow_one, mul_one]; norm_num; ring
  rw [hsplit, map_add, map_add]
  have h0nn := isNonnegZ_iff.mp exceptional_one_factor_square.1 n
  have htnn := isNonnegZ_iff.mp (isNonnegZ_sum (Icc 2 (n + 1))
    (f := fun m ↦ (X : SeriesZ) ^ (2 * m ^ 2) * ((1 - X ^ (2 * m + 1)) ^ 2 * eulerEInv))
    fun m hm ↦ isNonnegZ_mul (isNonnegZ_X_pow _)
      (one_factor_large_square (d := 2 * m + 1) (by have := (mem_Icc.mp hm).1; omega))) n
  have hm1 : 1 ≤ (X ^ 2 * ((1 - X ^ 3) ^ 2 * eulerEInv)).coeff n := by
    rw [one_factor_large_square_eq (d := 3) (by omega)]
    set P : SeriesZ := eulerProd (fun k ↦ if k = 1 ∨ k = 3 then 0 else 1)
    have hmono : IsNonnegZ (P - eulerFactorInv 2) := by
      rw [← pow_one (eulerFactorInv 2), ← eulerProd_single (by omega : 1 ≤ 2) 1]
      exact eulerProd_mono fun k _ ↦ by by_cases h2 : k = 2 <;> simp [h2]
    have h1x : (1 + X) * eulerFactorInv 2 = eulerFactorInv 1 := by
      have h : (1 - X ^ 2) * eulerFactorInv 1 = 1 + X := by
        simpa [sum_range_succ] using
          one_sub_X_pow_mul_eulerFactorInv_dvd (d := 1) (m := 2) le_rfl (one_dvd 2)
      rw [← h, show (1 - X ^ 2) * eulerFactorInv 1 * eulerFactorInv 2 =
          ((1 - X ^ 2) * eulerFactorInv 2) * eulerFactorInv 1 by ring,
        one_sub_X_pow_mul_eulerFactorInv (by omega), one_mul]
    have hdiff : IsNonnegZ (X ^ 2 * ((∑ i ∈ range 3, (X : SeriesZ) ^ i) * P) -
        X ^ 2 * eulerFactorInv 1) := by
      rw [show (∑ i ∈ range 3, (X : SeriesZ) ^ i) = (1 + X) + X ^ 2 by simp [sum_range_succ],
        ← h1x, show X ^ 2 * (((1 + X) + X ^ 2) * P) - X ^ 2 * ((1 + X) * eulerFactorInv 2) =
          X ^ 2 * ((1 + X) * (P - eulerFactorInv 2) + X ^ 2 * P) by ring]
      exact isNonnegZ_mul (isNonnegZ_X_pow 2) (isNonnegZ_add
        (isNonnegZ_mul (isNonnegZ_add isNonnegZ_one isNonnegZ_X) hmono)
        (isNonnegZ_mul (isNonnegZ_X_pow 2) (isNonnegZ_eulerProd _)))
    have hge := isNonnegZ_iff.mp hdiff n
    have h1c : (X ^ 2 * eulerFactorInv 1).coeff n = 1 := by
      rw [coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ False.elim (h hn),
        coeff_eulerFactorInv le_rfl, ite_eq_left_iff.mpr fun h ↦ False.elim (h (one_dvd _))]
    rw [map_sub, h1c] at hge; linarith
  linarith

/-- **Lemma `lem:common-scalar-bounds`** (`eq:compensated-basic-bounds`):
$G \ge (1 + x) Q_3$. -/
theorem isNonnegZ_scalarG_sub : IsNonnegZ (scalarG - (1 + X) * scalarQ3) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [map_sub, scalarG_def, scalarL_def, scalarB_def, scalarA_def,
    coeff_theta1_sub_theta0_mul eulerEInv (M := n + 1) (by nlinarith), ← map_sub]
  have hm1 : (1 - X ^ 2) ^ 2 * eulerEInv = (1 + X) * scalarQ3 := by
    rw [one_factor_large_square_eq (d := 2) le_rfl, scalarQ3_def]; congr 1
    · simp [sum_range_succ]
    · exact eulerProd_congr fun k hk ↦ by
        by_cases h3 : 3 ≤ k <;> simp [h3, show (k = 1 ∨ k = 2) ↔ ¬ 3 ≤ k by omega]
  have hsplit : (∑ m ∈ Icc 1 (n + 1), (X : SeriesZ) ^ (2 * m * (m - 1)) * (1 - X ^ (2 * m)) ^ 2 *
        eulerEInv) - (1 + X) * scalarQ3 =
      ∑ m ∈ Icc 2 (n + 1),
        (X : SeriesZ) ^ (2 * m * (m - 1)) * ((1 - X ^ (2 * m)) ^ 2 * eulerEInv) := by
    rw [show Icc 1 (n + 1) = insert 1 (Icc 2 (n + 1)) by ext k; simp; omega, sum_insert (by simp)]
    simp only [mul_assoc, Nat.sub_self, mul_zero, pow_zero, one_mul, mul_one, hm1]; ring
  rw [hsplit]
  exact isNonnegZ_iff.mp (isNonnegZ_sum (Icc 2 (n + 1)) fun m hm ↦ isNonnegZ_mul (isNonnegZ_X_pow _)
    (one_factor_large_square (by have := (mem_Icc.mp hm).1; omega))) n

/-- Coefficientwise nonnegativity $G \ge 0$. -/
theorem isNonnegZ_scalarG : IsNonnegZ scalarG :=
  isNonnegZ_of_sub isNonnegZ_scalarG_sub
    (isNonnegZ_mul (isNonnegZ_add isNonnegZ_one isNonnegZ_X) isNonnegZ_scalarQ3)

private lemma coeff_eulerE_small :
    eulerE.coeff 0 = 1 ∧ eulerE.coeff 1 = -1 ∧ eulerE.coeff 2 = -1 ∧ eulerE.coeff 3 = 0 ∧
      eulerE.coeff 4 = 0 ∧ eulerE.coeff 5 = 1 ∧ eulerE.coeff 6 = 0 ∧ eulerE.coeff 7 = 1 := by
  have hpen : ∀ (k : ℤ) (n : ℕ) (v : ℤ), 2 * (n : ℤ) = k * (3 * k - 1) →
      (k.negOnePow : ℤ) = v → eulerE.coeff n = v := fun k n v h hv ↦ by
    have hp : pentagonal k = n := by have := two_mul_natCast_pentagonal k; omega
    rw [← hp, eulerE_def, PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) k, hv, Int.cast_id]
  have hnot : ∀ n : ℕ, (∀ k : ℤ, -2 ≤ k → k ≤ 2 → k * (3 * k - 1) ≠ 2 * (n : ℤ)) → n ≤ 7 →
      eulerE.coeff n = 0 := fun n h hn ↦ by
    rw [eulerE_def]; refine PowerSeries.coeff_pentagonalSeries_eq_zero (R := ℤ) fun ⟨k, hk⟩ ↦ ?_
    have h2 : 2 * (n : ℤ) = k * (3 * k - 1) := by rw [← hk]; exact two_mul_natCast_pentagonal k
    exact h k (by nlinarith) (by nlinarith) h2.symm
  exact ⟨hpen 0 0 1 (by decide) (by decide), hpen 1 1 (-1) (by decide) (by decide),
    hpen (-1) 2 (-1) (by decide) (by decide),
    hnot 3 (fun k h1 h2 ↦ by interval_cases k <;> decide) (by omega),
    hnot 4 (fun k h1 h2 ↦ by interval_cases k <;> decide) (by omega),
    hpen 2 5 1 (by decide) (by decide),
    hnot 6 (fun k h1 h2 ↦ by interval_cases k <;> decide) (by omega),
    hpen (-2) 7 1 (by decide) (by decide)⟩

private lemma coeff_eulerEInv_small :
    eulerEInv.coeff 0 = 1 ∧ eulerEInv.coeff 1 = 1 ∧ eulerEInv.coeff 2 = 2 ∧
      eulerEInv.coeff 3 = 3 ∧ eulerEInv.coeff 4 = 5 ∧ eulerEInv.coeff 5 = 7 ∧
      eulerEInv.coeff 6 = 11 ∧ eulerEInv.coeff 7 = 15 := by
  have hmul : ∀ n : ℕ, (eulerE * eulerEInv).coeff n = if n = 0 then 1 else 0 := fun n ↦ by
    rw [eulerE_mul_eulerEInv, PowerSeries.coeff_one]
  have h0 : eulerEInv.coeff 0 = 1 := by
    have h := hmul 0
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
      coeff_eulerE_small.1, one_mul] at h
    simp only [↓reduceIte] at h; exact h
  have h1 : eulerEInv.coeff 1 = 1 := by
    have h := hmul 1
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_small, h0] at h
    linarith
  have h2 : eulerEInv.coeff 2 = 2 := by
    have h := hmul 2
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_small, h0, h1] at h
    linarith
  have h3 : eulerEInv.coeff 3 = 3 := by
    have h := hmul 3
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_small,
      h0, h1, h2] at h; linarith
  have h4 : eulerEInv.coeff 4 = 5 := by
    have h := hmul 4
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_small,
      h0, h1, h2, h3] at h; linarith
  have h5 : eulerEInv.coeff 5 = 7 := by
    have h := hmul 5
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_small,
      h0, h1, h2, h3, h4] at h; linarith
  have h6 : eulerEInv.coeff 6 = 11 := by
    have h := hmul 6
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_small,
      h0, h1, h2, h3, h4, h5] at h; linarith
  have h7 : eulerEInv.coeff 7 = 15 := by
    have h := hmul 7
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_small,
      h0, h1, h2, h3, h4, h5, h6] at h; linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private lemma coeff_scalarK_small :
    scalarK.coeff 0 = 1 ∧ scalarK.coeff 1 = -2 ∧ scalarK.coeff 2 = 2 ∧ scalarK.coeff 3 = 0 := by
  have hk : ∀ n ≤ 3, scalarK.coeff n = (1 - 2 * X + 2 * X ^ 2 : SeriesZ).coeff n := fun n hn ↦ by
    rw [scalarK_def, scalarA_def, scalarB_def,
      coeff_theta0_sub_X_mul_theta1 (M := 1) (by omega : n < 2 * (1 + 1) ^ 2),
      show (∑ m ∈ range (1 + 1), (X : SeriesZ) ^ (2 * m ^ 2) * (1 - X ^ (2 * m + 1)) ^ 2) =
          (1 - 2 * X + 2 * X ^ 2) + X ^ 5 * (-2 + X ^ 3) by
        simp only [sum_range_succ, sum_range_zero, zero_add]; ring,
      map_add, coeff_X_pow_mul']
    simp [show ¬ 5 ≤ n by omega]
  have h2 : (2 : SeriesZ) = PowerSeries.C (2 : ℤ) := by simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hk _ (by omega), h2] <;>
    simp [map_add, map_sub, PowerSeries.coeff_one, coeff_X, coeff_X_pow]

private lemma coeff_scalarL_small :
    scalarL.coeff 0 = 1 ∧ scalarL.coeff 1 = 0 ∧ scalarL.coeff 2 = -2 ∧ scalarL.coeff 3 = 0 ∧
      scalarL.coeff 4 = 2 ∧ scalarL.coeff 5 = 0 ∧ scalarL.coeff 6 = 0 ∧ scalarL.coeff 7 = 0 := by
  have hl : ∀ n ≤ 7, scalarL.coeff n = (1 - 2 * X ^ 2 + 2 * X ^ 4 : SeriesZ).coeff n :=
    fun n hn ↦ by
      rw [scalarL_def, scalarB_def, scalarA_def,
        coeff_theta1_sub_theta0 (M := 2) (by omega : n < 2 * 2 * (2 + 1)),
        show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide : (1 : ℕ) ≠ 2),
        show (X : SeriesZ) ^ (2 * 1 * (1 - 1)) * (1 - X ^ (2 * 1)) ^ 2 +
              X ^ (2 * 2 * (2 - 1)) * (1 - X ^ (2 * 2)) ^ 2 =
            (1 - 2 * X ^ 2 + 2 * X ^ 4) + X ^ 8 * (-2 + X ^ 4) by norm_num; ring,
        map_add, coeff_X_pow_mul']
      simp [show ¬ 8 ≤ n by omega]
  have h2 : (2 : SeriesZ) = PowerSeries.C (2 : ℤ) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hl _ (by omega), h2] <;>
    simp [map_add, map_sub, PowerSeries.coeff_one, coeff_X_pow]

/-- Small coefficient (`eq:l2-basic-bounds`): $V_0 = 1$. -/
theorem coeff_scalarV_zero : scalarV.coeff 0 = 1 := by
  rw [scalarV_def, map_add, coeff_X, PowerSeries.coeff_mul]
  simp [coeff_scalarK_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-basic-bounds`): $V_1 = 0$. -/
theorem coeff_scalarV_one : scalarV.coeff 1 = 0 := by
  rw [scalarV_def, map_add, coeff_X, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarK_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-basic-bounds`): $V_3 = 1$. -/
theorem coeff_scalarV_three : scalarV.coeff 3 = 1 := by
  rw [scalarV_def, map_add, coeff_X, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarK_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-g-small`): $G_0 = 1$. -/
theorem coeff_scalarG_zero : scalarG.coeff 0 = 1 := by
  rw [scalarG_def, PowerSeries.coeff_mul]; simp [coeff_scalarL_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-g-small`): $G_1 = 1$. -/
theorem coeff_scalarG_one : scalarG.coeff 1 = 1 := by
  rw [scalarG_def, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarL_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-g-small`): $G_2 = 0$. -/
theorem coeff_scalarG_two : scalarG.coeff 2 = 0 := by
  rw [scalarG_def, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarL_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-g-small`): $G_3 = 1$. -/
theorem coeff_scalarG_three : scalarG.coeff 3 = 1 := by
  rw [scalarG_def, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarL_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-g-small`): $G_4 = 3$. -/
theorem coeff_scalarG_four : scalarG.coeff 4 = 3 := by
  rw [scalarG_def, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarL_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-g-small`): $G_5 = 3$. -/
theorem coeff_scalarG_five : scalarG.coeff 5 = 3 := by
  rw [scalarG_def, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarL_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-g-small`): $G_6 = 5$. -/
theorem coeff_scalarG_six : scalarG.coeff 6 = 5 := by
  rw [scalarG_def, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarL_small, coeff_eulerEInv_small]

/-- Small coefficient (`eq:l2-g-small`): $G_7 = 7$. -/
theorem coeff_scalarG_seven : scalarG.coeff 7 = 7 := by
  rw [scalarG_def, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_scalarL_small, coeff_eulerEInv_small]

/-- **Lemma `lem:common-scalar-bounds`** (`eq:compensated-partition-lower-bound`):
$(Q_3)_n \ge \lfloor n / 2 \rfloor - 1$ for every $n \ge 6$. -/
theorem coeff_scalarQ3_ge {n : ℕ} (hn : 6 ≤ n) :
    ((n / 2 : ℕ) : ℤ) - 1 ≤ scalarQ3.coeff n := by
  have hQ3 : scalarQ3.coeff n = (∏ k ∈ Icc 3 n, eulerFactorInv k).coeff n := by
    rw [scalarQ3_def, coeff_eulerProd_eq_prod_of_le _ le_rfl]; congr 1
    rw [show Icc 1 n = insert 1 (insert 2 (Icc 3 n)) by ext k; simp; omega,
      prod_insert (by simp), prod_insert (by simp)]
    simp only [show ¬ 3 ≤ 1 by omega, show ¬ 3 ≤ 2 by omega, ↓reduceIte, pow_zero, one_mul]
    exact prod_congr rfl fun k hk ↦ by simp [(mem_Icc.mp hk).1]
  have hge : ∀ M : ℕ, 2 ≤ M →
      IsNonnegZ ((∏ k ∈ Icc 3 M, eulerFactorInv k) -
        (1 + (∑ k ∈ Icc 3 M, (X : SeriesZ) ^ k) +
          ∑ a ∈ Icc 3 M, ∑ b ∈ Icc a M, (X : SeriesZ) ^ (a + b))) := by
    intro M hM; induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      have hIcc : Icc 3 (M + 1) = insert (M + 1) (Icc 3 M) := by ext k; simp; omega
      have hnot : M + 1 ∉ Icc 3 M := by simp
      have hfac : IsNonnegZ (eulerFactorInv (M + 1) - (1 + X ^ (M + 1) + X ^ (2 * (M + 1)))) :=
        isNonnegZ_iff.mpr fun m ↦ by
          rw [map_sub, map_add, map_add, coeff_eulerFactorInv (by omega : 1 ≤ M + 1),
            PowerSeries.coeff_one, coeff_X_pow, coeff_X_pow]
          by_cases h0 : m = 0
          · subst h0; simp [show (0 : ℕ) ≠ 2 * (M + 1) by omega]
          · by_cases h1 : m = M + 1
            · subst h1; simp [show M + 1 ≠ 2 * (M + 1) by omega]
            · by_cases h2 : m = 2 * (M + 1)
              · subst h2; simp [h0, h1, dvd_mul_left]
              · simp only [h0, h1, h2, ↓reduceIte, add_zero, sub_zero]; split_ifs <;> norm_num
      have hPnn : IsNonnegZ (∏ k ∈ Icc 3 M, eulerFactorInv k) := by
        induction (Icc 3 M) using Finset.induction_on with
        | empty => simpa using isNonnegZ_one
        | insert a s ha ihs =>
          rw [prod_insert ha]; exact isNonnegZ_mul (isNonnegZ_eulerFactorInv a) ihs
      set P : SeriesZ := ∏ k ∈ Icc 3 M, eulerFactorInv k
      set S1 : SeriesZ := ∑ k ∈ Icc 3 M, (X : SeriesZ) ^ k
      set S2 : SeriesZ := ∑ a ∈ Icc 3 M, ∑ b ∈ Icc a M, (X : SeriesZ) ^ (a + b)
      have hS1nn : IsNonnegZ S1 := isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _
      have hS2nn : IsNonnegZ S2 :=
        isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _
      have hsum2 : ∑ a ∈ Icc 3 (M + 1), ∑ b ∈ Icc a (M + 1), (X : SeriesZ) ^ (a + b) =
          S2 + X ^ (M + 1) * S1 + X ^ (2 * (M + 1)) := by
        rw [hIcc, sum_insert hnot, show Icc (M + 1) (M + 1) = {M + 1} by ext k; simp,
          sum_singleton, show (M + 1) + (M + 1) = 2 * (M + 1) by ring]
        have hinner : ∑ a ∈ Icc 3 M, ∑ b ∈ Icc a (M + 1), (X : SeriesZ) ^ (a + b) =
            S2 + X ^ (M + 1) * S1 := by
          rw [sum_congr rfl fun a ha ↦ show ∑ b ∈ Icc a (M + 1), (X : SeriesZ) ^ (a + b) =
              (∑ b ∈ Icc a M, (X : SeriesZ) ^ (a + b)) + X ^ (M + 1) * X ^ a by
            have haM := (mem_Icc.mp ha).2
            rw [show Icc a (M + 1) = insert (M + 1) (Icc a M) by ext k; simp; omega,
              sum_insert (by simp), add_comm, pow_add, mul_comm], sum_add_distrib, ← mul_sum]
        rw [hinner]; ring
      rw [hIcc, prod_insert hnot, sum_insert hnot, ← hIcc, hsum2,
        show eulerFactorInv (M + 1) * P -
            (1 + (X ^ (M + 1) + S1) + (S2 + X ^ (M + 1) * S1 + X ^ (2 * (M + 1)))) =
          (eulerFactorInv (M + 1) - (1 + X ^ (M + 1) + X ^ (2 * (M + 1)))) * P +
            (1 + X ^ (M + 1) + X ^ (2 * (M + 1))) * (P - (1 + S1 + S2)) +
            X ^ (M + 1) * S2 + X ^ (2 * (M + 1)) * (S1 + S2) by ring]
      exact isNonnegZ_add (isNonnegZ_add (isNonnegZ_add (isNonnegZ_mul hfac hPnn)
        (isNonnegZ_mul (isNonnegZ_add (isNonnegZ_add isNonnegZ_one (isNonnegZ_X_pow _))
          (isNonnegZ_X_pow _)) ih)) (isNonnegZ_mul (isNonnegZ_X_pow _) hS2nn))
        (isNonnegZ_mul (isNonnegZ_X_pow _) (isNonnegZ_add hS1nn hS2nn))
  have hge_n := isNonnegZ_iff.mp (hge n (by omega)) n
  rw [map_sub, ← hQ3] at hge_n
  have h1 : (1 : SeriesZ).coeff n = 0 := by rw [PowerSeries.coeff_one]; simp [show n ≠ 0 by omega]
  have hS1 : (∑ k ∈ Icc 3 n, (X : SeriesZ) ^ k).coeff n = 1 := by
    rw [map_sum, sum_eq_single n (fun k _ hkn ↦ by rw [coeff_X_pow]; simp [hkn.symm])
      (fun h ↦ False.elim (h (mem_Icc.mpr ⟨by omega, le_rfl⟩))), coeff_X_pow]; simp
  have hS2 : (∑ a ∈ Icc 3 n, ∑ b ∈ Icc a n, (X : SeriesZ) ^ (a + b)).coeff n =
      ((n / 2 - 2 : ℕ) : ℤ) := by
    rw [map_sum, sum_congr rfl fun a ha ↦ show (∑ b ∈ Icc a n, (X : SeriesZ) ^ (a + b)).coeff n =
        if a ≤ n / 2 then (1 : ℤ) else 0 by
      rw [map_sum]; by_cases hle : a ≤ n / 2
      · simp only [hle, ↓reduceIte]
        rw [sum_eq_single (n - a)
            (fun b _ hbn ↦ by rw [coeff_X_pow]; simp [show n ≠ a + b by omega])
          (fun h ↦ False.elim (h (mem_Icc.mpr ⟨by omega, by omega⟩))), coeff_X_pow,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]
      · simp only [hle, ↓reduceIte]
        exact sum_eq_zero fun b hb ↦ by
          have := (mem_Icc.mp hb).1; rw [coeff_X_pow]; simp [show n ≠ a + b by omega],
      sum_boole, show (Icc 3 n).filter (fun a ↦ a ≤ n / 2) = Icc 3 (n / 2) by
        ext a; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc]; omega
  rw [map_add, map_add, h1, hS1, hS2] at hge_n; omega

end Papers.arxiv_2610_28186
