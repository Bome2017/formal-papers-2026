module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "Weighted Hardy Inequality in
   $l_2$", arXiv:2606.09057, https://arxiv.org/abs/2606.09057. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09057.UpperBoundIntegrals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sharp Asymptotic Upper Bound on the Finite Weighted Hardy Constant

This module completes the upper-bound proof of Theorem `\ref{th2}` (`\eqref{S20}`), showing that for
every $n \ge 1$ and $0 \le \epsilon < 1$,
$$ d(n, \epsilon) \le \frac{4}{(1 - \epsilon)^2} -
   \frac{4\sqrt{2}}{(1 - \epsilon)^2(8 + (1 - \epsilon)^2)} \frac{1}{\ln^2(n + 1)}. $$

## Main declarations

* `Papers.arxiv_2606_09057.weightedHardyConst_le`:
  the main upper bound on $d(n, \epsilon)$ for all $n \ge 1$ and $0 \le \epsilon < 1$.

## Source correspondence

* `Weighted-Hardy-l2-01.11.24.tex` (`arXiv:2606.09057`):
  - Section 2 (lines 336–440, Eq. `\eqref{S15}`): `weightedHardyConst_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2606_09057

private noncomputable def upperMulWeight (n : ℕ) (β : ℝ) (i : ℕ) : ℝ :=
  let A : ℝ := 2 * (1 + 2 / β ^ 2)
  (i : ℝ) ^ (β - 1) -
    1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
      ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2

private lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma upperMulWeight_bounds {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (17 / 18 : ℝ) * (i : ℝ) ^ (β - 1) ≤ upperMulWeight n β i ∧
      upperMulWeight n β i ≤ (i : ℝ) ^ (β - 1) := by
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi_ge1
  have hlog3 : 1 < Real.log ((n : ℝ) + 1) := by
    refine lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ?_)
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_sq_gt1 : 1 < (Real.log ((n : ℝ) + 1)) ^ 2 := by nlinarith
  set A : ℝ := 2 * (1 + 2 / β ^ 2)
  have hA_ge18 : 18 ≤ A := by
    dsimp [A]
    have hβsq_le : β ^ 2 ≤ 1 / 4 := by nlinarith
    have hβsq_pos : 0 < β ^ 2 := sq_pos_of_pos hβ0
    have hdiv : 8 ≤ 2 / β ^ 2 := by
      rw [le_div_iff₀ hβsq_pos]; linarith
    linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (β - 1) * (Real.log x) ^ 2)
      (Set.Icc (i : ℝ) ((i : ℝ) + 1)) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hi_pos hx.1
    exact ((Real.continuousAt_rpow_const x _ (Or.inl hx_pos.ne')).mul
      ((Real.continuousAt_log hx_pos.ne').pow 2)).continuousWithinAt
  have hint_nonneg : 0 ≤ ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hi_pos hx.1).le _) (sq_nonneg _)
  have hint_le : ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 ≤
      (i : ℝ) ^ (β - 1) * (Real.log ((n : ℝ) + 1)) ^ 2 := by
    have hc : (i : ℝ) ^ (β - 1) * (Real.log ((n : ℝ) + 1)) ^ 2 =
        ∫ _x in (i : ℝ)..((i : ℝ) + 1), (i : ℝ) ^ (β - 1) * (Real.log ((n : ℝ) + 1)) ^ 2 := by
      simp
    rw [hc]
    refine intervalIntegral.integral_mono_on (by linarith)
      (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le (by linarith)]; exact hcont))
      intervalIntegrable_const ?_
    intro x hx
    have hx_ge1 : 1 ≤ x := le_trans hi_ge1 hx.1
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    have hp_le : x ^ (β - 1) ≤ (i : ℝ) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hi_pos hx.1 (by linarith)
    have hlog_le : Real.log x ≤ Real.log ((n : ℝ) + 1) := by
      refine Real.log_le_log hx_pos ?_
      have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
      linarith [hx.2]
    have hlog_sq : (Real.log x) ^ 2 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (Real.log_nonneg hx_ge1), abs_of_pos (by linarith)]
        exact hlog_le)
    exact mul_le_mul hp_le hlog_sq (sq_nonneg _) (Real.rpow_nonneg hi_pos.le _)
  unfold upperMulWeight
  dsimp only
  refine ⟨?_, ?_⟩
  · have hsub : 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
          ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 ≤
        (1 / 18 : ℝ) * (i : ℝ) ^ (β - 1) := by
      have h1 : 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
            ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 ≤
          1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
            ((i : ℝ) ^ (β - 1) * (Real.log ((n : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
      have hlog_ne : (Real.log ((n : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      have hA_ne : A ≠ 0 := by positivity
      have h2 : 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
            ((i : ℝ) ^ (β - 1) * (Real.log ((n : ℝ) + 1)) ^ 2) =
          (1 / A) * (i : ℝ) ^ (β - 1) := by
        field_simp [hA_ne, hlog_ne]
      have h3 : (1 / A) * (i : ℝ) ^ (β - 1) ≤ (1 / 18 : ℝ) * (i : ℝ) ^ (β - 1) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hA_ge18)
          (Real.rpow_nonneg hi_pos.le _)
      linarith
    linarith
  · have hnonneg : 0 ≤ 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
        ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 :=
      mul_nonneg (by positivity) hint_nonneg
    linarith

private lemma exists_integral_rpow_mul_log_sq_eq {β : ℝ} {i : ℕ} (hi1 : 1 ≤ i) :
    ∃ η ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1),
      η ^ (β - 1) * (Real.log η) ^ 2 =
        ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := by
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi_ge1
  set a : ℝ := (i : ℝ)
  set b : ℝ := (i : ℝ) + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (β - 1) * (Real.log x) ^ 2) (Set.Icc a b) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hi_pos hx.1
    exact ((Real.continuousAt_rpow_const x _ (Or.inl hx_pos.ne')).mul
      ((Real.continuousAt_log hx_pos.ne').pow 2)).continuousWithinAt
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  set Ival : ℝ := ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2
  have hlow : xmin ^ (β - 1) * (Real.log xmin) ^ 2 ≤ Ival := by
    have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      intervalIntegrable_const
      (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact hcont))
      fun x hx ↦ hxmin hx
    simpa [Ival, b, a] using h1
  have hhigh : Ival ≤ xmax ^ (β - 1) * (Real.log xmax) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact hcont))
      intervalIntegrable_const fun x hx ↦ hxmax hx
    simpa [Ival, b, a] using h1
  have huIcc : Set.uIcc xmin xmax ⊆ Set.Icc a b := Set.uIcc_subset_Icc hxmin_mem hxmax_mem
  have hmem_uIcc :
      Ival ∈ Set.uIcc (xmin ^ (β - 1) * (Real.log xmin) ^ 2)
        (xmax ^ (β - 1) * (Real.log xmax) ^ 2) :=
    ⟨le_trans (min_le_left _ _) hlow, le_trans hhigh (le_max_right _ _)⟩
  obtain ⟨η, hη_uIcc, hη_eq⟩ := intermediate_value_uIcc (hcont.mono huIcc) hmem_uIcc
  exact ⟨η, huIcc hη_uIcc, hη_eq⟩

private lemma weightedHardyConst_one_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    weightedHardyConst 1 ε ≤
      4 / (1 - ε) ^ 2 -
        4 * Real.sqrt 2 / ((1 - ε) ^ 2 * (8 + (1 - ε) ^ 2)) * (1 / (Real.log 2) ^ 2) := by
  have h1 : weightedHardyConst 1 ε ≤ 1 := by
    refine weightedHardyConst_le_of_isWeightedHardyConst le_rfl ?_
    rw [isWeightedHardyConst_iff]
    intro a
    simp [weightedHardyLhs_def, weightedHardyRhs_def]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1ε_le : 1 - ε ≤ 1 := by linarith
  have h1ε_sq_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1ε
  have h1ε_sq_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_sq : (47 / 100 : ℝ) < (Real.log 2) ^ 2 := by nlinarith
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden_gt : 3 < (8 + (1 - ε) ^ 2) * (Real.log 2) ^ 2 := by nlinarith
  have hfrac_lt : Real.sqrt 2 / ((8 + (1 - ε) ^ 2) * (Real.log 2) ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hmain : 2 ≤
      4 / (1 - ε) ^ 2 * (1 - Real.sqrt 2 / ((8 + (1 - ε) ^ 2) * (Real.log 2) ^ 2)) := by
    have h4_ge : 4 ≤ 4 / (1 - ε) ^ 2 := by
      rw [le_div_iff₀ h1ε_sq_pos]; nlinarith
    nlinarith
  have heq : 4 / (1 - ε) ^ 2 -
        4 * Real.sqrt 2 / ((1 - ε) ^ 2 * (8 + (1 - ε) ^ 2)) * (1 / (Real.log 2) ^ 2) =
      4 / (1 - ε) ^ 2 * (1 - Real.sqrt 2 / ((8 + (1 - ε) ^ 2) * (Real.log 2) ^ 2)) := by
    have hne1 : (1 - ε) ^ 2 ≠ 0 := h1ε_sq_pos.ne'
    have hne2 : 8 + (1 - ε) ^ 2 ≠ 0 := by positivity
    have hne3 : (Real.log 2) ^ 2 ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
  linarith

private lemma fn_boundary_nonneg {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    let A : ℝ := 2 * (1 + 2 / β ^ 2)
    0 ≤ 1 / β ^ 2 * (1 / (n : ℝ) ^ β - (1 - β) / (2 * (n : ℝ) ^ (2 * β))) -
      1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
        (((Real.log ((n : ℝ) + 1)) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * ((n : ℝ) + 1) ^ (-β)) /
          (β ^ 2 * ((n : ℝ) + 1) ^ β)) := by
  dsimp only
  set A : ℝ := 2 * (1 + 2 / β ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog3 : 1 < Real.log ((n : ℝ) + 1) := by
    refine lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ?_)
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_sq_gt1 : 1 < (Real.log ((n : ℝ) + 1)) ^ 2 := by nlinarith
  have hnβ_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hnp1_ge : (n : ℝ) ^ β ≤ ((n : ℝ) + 1) ^ β :=
    Real.rpow_le_rpow hn_pos.le (by linarith) hβ0.le
  have hfirst_ge : 1 / (2 * β ^ 2 * (n : ℝ) ^ β) ≤
      1 / β ^ 2 * (1 / (n : ℝ) ^ β - (1 - β) / (2 * (n : ℝ) ^ (2 * β))) := by
    have hn2β : (n : ℝ) ^ (2 * β) = (n : ℝ) ^ β * (n : ℝ) ^ β := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hnβ_ge1 : 1 ≤ (n : ℝ) ^ β :=
      Real.one_le_rpow (by exact_mod_cast (le_trans one_le_two hn)) hβ0.le
    rw [hn2β, one_div (β ^ 2), mul_comm ((β ^ 2)⁻¹), le_mul_inv_iff₀ (sq_pos_of_pos hβ0)]
    have hβ_ne : β ≠ 0 := hβ0.ne'
    have hnβ_ne : (n : ℝ) ^ β ≠ 0 := hnβ_pos.ne'
    calc 1 / (2 * β ^ 2 * (n : ℝ) ^ β) * β ^ 2
        = 1 / (2 * (n : ℝ) ^ β) := by field_simp [hβ_ne, hnβ_ne]
      _ ≤ 1 / (n : ℝ) ^ β - (1 - β) / (2 * ((n : ℝ) ^ β * (n : ℝ) ^ β)) := by
          rw [le_sub_iff_add_le,
            ← mul_le_mul_iff_left₀ (by positivity : 0 < 2 * ((n : ℝ) ^ β * (n : ℝ) ^ β))]
          field_simp [hnβ_ne]
          nlinarith
  have hsecond_le :
      1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
        (((Real.log ((n : ℝ) + 1)) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * ((n : ℝ) + 1) ^ (-β)) /
          (β ^ 2 * ((n : ℝ) + 1) ^ β)) ≤
      1 / (2 * β ^ 2 * (n : ℝ) ^ β) := by
    have hnum_le :
        (Real.log ((n : ℝ) + 1)) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * ((n : ℝ) + 1) ^ (-β) ≤
        (Real.log ((n : ℝ) + 1)) ^ 2 * (1 + 2 / β ^ 2) := by
      have hnonneg : 0 ≤ β⁻¹ ^ 2 * ((n : ℝ) + 1) ^ (-β) := by positivity
      have h2 : 2 * β⁻¹ ^ 2 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 * (2 / β ^ 2) := by
        have : 2 * β⁻¹ ^ 2 = 2 / β ^ 2 := by rw [div_eq_mul_inv, inv_pow]
        rw [this]
        nlinarith [show 0 ≤ 2 / β ^ 2 by positivity]
      linarith
    have h1 :
        ((Real.log ((n : ℝ) + 1)) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * ((n : ℝ) + 1) ^ (-β)) /
          (β ^ 2 * ((n : ℝ) + 1) ^ β) ≤
        ((Real.log ((n : ℝ) + 1)) ^ 2 * (1 + 2 / β ^ 2)) / (β ^ 2 * (n : ℝ) ^ β) :=
      div_le_div₀ (by positivity) hnum_le (by positivity)
        (mul_le_mul_of_nonneg_left hnp1_ge (sq_nonneg β))
    have h2 : 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
          (((Real.log ((n : ℝ) + 1)) ^ 2 * (1 + 2 / β ^ 2)) / (β ^ 2 * (n : ℝ) ^ β)) =
        1 / (2 * β ^ 2 * (n : ℝ) ^ β) := by
      dsimp [A]
      have hβ_ne : β ≠ 0 := hβ0.ne'
      have hnβ_ne : (n : ℝ) ^ β ≠ 0 := hnβ_pos.ne'
      have hlog_ne : (Real.log ((n : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      have h12_ne : 1 + 2 / β ^ 2 ≠ 0 := by positivity
      field_simp [hβ_ne, hnβ_ne, hlog_ne, h12_ne]
    linarith [mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) by positivity)]
  linarith

private lemma upperMulWeight_s15 {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    {i : ℕ} (hi1 : 1 ≤ i) {η : ℝ} (hη_mem : η ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1))
    (hη_eq : η ^ (β - 1) * (Real.log η) ^ 2 =
      ∫ x in (i : ℝ)..((i : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2) :
    let A : ℝ := 2 * (1 + 2 / β ^ 2)
    (i : ℝ) ^ (-β) - (Real.log η) ^ 2 / (A * (Real.log ((n : ℝ) + 1)) ^ 2 * η ^ β) ≤
      (i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i := by
  dsimp only
  set A : ℝ := 2 * (1 + 2 / β ^ 2)
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi_ge1
  have hη_ge1 : 1 ≤ η := le_trans hi_ge1 hη_mem.1
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη_ge1
  have hlog3 : 1 < Real.log ((n : ℝ) + 1) := by
    refine lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ?_)
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold upperMulWeight
  dsimp only
  rw [← hη_eq, mul_sub]
  have hp1 : (i : ℝ) ^ (1 - 2 * β) * (i : ℝ) ^ (β - 1) = (i : ℝ) ^ (-β) := by
    rw [← Real.rpow_add hi_pos]; congr 1; ring
  have hp2 : (i : ℝ) ^ (1 - 2 * β) ≤ η ^ (1 - 2 * β) :=
    Real.rpow_le_rpow hi_pos.le hη_mem.1 (by linarith)
  have hp3 : η ^ (1 - 2 * β) * η ^ (β - 1) = η ^ (-β) := by
    rw [← Real.rpow_add hη_pos]; congr 1; ring
  have hterm_le :
      (i : ℝ) ^ (1 - 2 * β) *
          (1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) * (η ^ (β - 1) * (Real.log η) ^ 2)) ≤
        (Real.log η) ^ 2 / (A * (Real.log ((n : ℝ) + 1)) ^ 2 * η ^ β) := by
    have hmul : (i : ℝ) ^ (1 - 2 * β) * (η ^ (β - 1) * (Real.log η) ^ 2) ≤
        η ^ (1 - 2 * β) * (η ^ (β - 1) * (Real.log η) ^ 2) :=
      mul_le_mul_of_nonneg_right hp2
        (mul_nonneg (Real.rpow_nonneg hη_pos.le _) (sq_nonneg _))
    have hrhs_eq : 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
          (η ^ (1 - 2 * β) * η ^ (β - 1) * (Real.log η) ^ 2) =
        (Real.log η) ^ 2 / (A * (Real.log ((n : ℝ) + 1)) ^ 2 * η ^ β) := by
      rw [hp3, Real.rpow_neg hη_pos.le]
      have hηβ_ne : η ^ β ≠ 0 := (Real.rpow_pos_of_pos hη_pos _).ne'
      have hA_ne : A ≠ 0 := by dsimp [A]; positivity
      have hlog_ne : (Real.log ((n : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      field_simp [hηβ_ne, hA_ne, hlog_ne]
    linarith [mul_le_mul_of_nonneg_left hmul
      (show 0 ≤ 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) by positivity)]
  linarith

private lemma upperMulWeight_sum_decomp (n : ℕ) (β : ℝ) {i : ℕ} (hi1 : 1 ≤ i) :
    let A : ℝ := 2 * (1 + 2 / β ^ 2)
    ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * β + 1)) *
        ∑ j ∈ Finset.Icc 1 k, upperMulWeight n β j =
      (∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(1 + 2 * β)) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (β - 1)) -
        1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
          ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(1 + 2 * β)) *
            ∫ x in (1 : ℝ)..((k : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := by
  dsimp only
  set A : ℝ := 2 * (1 + 2 / β ^ 2)
  have hexp : -(2 * β + 1) = -(1 + 2 * β) := by ring
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hik, _⟩
  rw [hexp]
  have hinner_sum : ∑ j ∈ Finset.Icc 1 k, upperMulWeight n β j =
      (∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (β - 1)) -
        1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
          ∫ x in (1 : ℝ)..((k : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := by
    have hsum_w : ∑ j ∈ Finset.Icc 1 k, upperMulWeight n β j =
        (∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (β - 1)) -
          1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
            ∑ j ∈ Finset.Icc 1 k,
              ∫ x in (j : ℝ)..((j : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rfl
    have h_adj : ∑ j ∈ Finset.Icc 1 k,
          ∫ x in (j : ℝ)..((j : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 =
        ∫ x in (1 : ℝ)..((k : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := by
      have hk1 : 1 ≤ k := le_trans hi1 hik
      have h_range : ∑ j ∈ Finset.Ico 1 (k + 1),
            ∫ x in (j : ℝ)..((j : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 =
          ∫ x in ((1 : ℕ) : ℝ)..(((k + 1 : ℕ) : ℝ)), x ^ (β - 1) * (Real.log x) ^ 2 := by
        simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun m : ℕ ↦ (m : ℝ)) (f := fun x : ℝ ↦ x ^ (β - 1) * (Real.log x) ^ 2)
          (Nat.le_succ_of_le hk1) fun j hj ↦
            ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le (by push_cast; linarith)]
              intro x hx
              have hx_pos : 0 < x := lt_of_lt_of_le
                (Nat.cast_pos.mpr (by have := hj.1; omega)) hx.1
              exact ((Real.continuousAt_rpow_const x _ (Or.inl hx_pos.ne')).mul
                ((Real.continuousAt_log hx_pos.ne').pow 2)).continuousWithinAt)
      have h_ico : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [h_ico] at h_range
      simpa using h_range
    rw [hsum_w, h_adj]
  rw [hinner_sum]; ring

private lemma upperMulWeight_step_bound {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (i : ℝ) ^ (2 * β - 1) * (Real.sqrt (upperMulWeight n β i))⁻¹ ^ 2 *
        (∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * β + 1)) *
          ∑ j ∈ Finset.Icc 1 k, (Real.sqrt (upperMulWeight n β j)) ^ 2) ≤
      1 / β ^ 2 - 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) := by
  set A : ℝ := 2 * (1 + 2 / β ^ 2)
  set B : ℝ :=
    1 / β ^ 2 - 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi_ge1
  have hlog3 : 1 < Real.log ((n : ℝ) + 1) := by
    refine lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ?_)
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_integral_rpow_mul_log_sq_eq (β := β) hi1
  have hη_ge1 : 1 ≤ η := le_trans hi_ge1 hη_mem.1
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη_ge1
  have hw_bounds := upperMulWeight_bounds hn hβ0 hβ1 hi1 hin
  have hw_pos : 0 < upperMulWeight n β i :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hi_pos _)) hw_bounds.1
  have hμ_sq : ∀ j ∈ Finset.Icc 1 n, (Real.sqrt (upperMulWeight n β j)) ^ 2 =
      upperMulWeight n β j := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwj := (upperMulWeight_bounds hn hβ0 hβ1 hj1 hjn).1
    exact Real.sq_sqrt (le_trans (mul_nonneg (by norm_num) (Real.rpow_nonneg hj_pos.le _)) hwj)
  have hsum_w :
      ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * β + 1)) *
        ∑ j ∈ Finset.Icc 1 k, (Real.sqrt (upperMulWeight n β j)) ^ 2 =
      ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * β + 1)) *
        ∑ j ∈ Finset.Icc 1 k, upperMulWeight n β j := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ hμ_sq j (Finset.Icc_subset_Icc_right hkn hj)
  have hMi_star_le :
      ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * β + 1)) *
          ∑ j ∈ Finset.Icc 1 k, upperMulWeight n β j ≤
        1 / β ^ 2 * ((i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i) -
          (2 - η ^ (-β)) / (β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2) := by
    have hdecomp := upperMulWeight_sum_decomp n β hi1
    have hM1 := majorantSumOne_le hβ0 hβ1 hi1 hin
    have hM2 := majorantSumTwo_ge hβ0 hi1 hin hη_mem
    have hFn := fn_boundary_nonneg hn hβ0 hβ1
    have hS15 := upperMulWeight_s15 hn hβ0 hβ1 hi1 hη_mem hη_eq
    dsimp only at hdecomp hFn hS15
    have hM2_scaled := mul_le_mul_of_nonneg_left hM2
      (show 0 ≤ 1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) by positivity)
    have hβ_ne : β ≠ 0 := hβ0.ne'
    have hiβ_ne : (i : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hi_pos _).ne'
    have hηβ_ne : η ^ β ≠ 0 := (Real.rpow_pos_of_pos hη_pos _).ne'
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hlog_ne : (Real.log ((n : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
    have halg1 : 1 / (β ^ 2 * (i : ℝ) ^ β) = 1 / β ^ 2 * (i : ℝ) ^ (-β) := by
      rw [Real.rpow_neg hi_pos.le]
      field_simp [hβ_ne, hiβ_ne]
    have halg2 :
        1 / (A * (Real.log ((n : ℝ) + 1)) ^ 2) *
          (((Real.log η) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * η ^ (-β)) / (β ^ 2 * η ^ β)) =
        1 / β ^ 2 * ((Real.log η) ^ 2 / (A * (Real.log ((n : ℝ) + 1)) ^ 2 * η ^ β)) +
          (2 - η ^ (-β)) / (β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2) := by
      field_simp [hβ_ne, hηβ_ne, hA_ne, hlog_ne]
      ring
    have hS15_scaled :
        1 / β ^ 2 * ((i : ℝ) ^ (-β) -
          (Real.log η) ^ 2 / (A * (Real.log ((n : ℝ) + 1)) ^ 2 * η ^ β)) ≤
        1 / β ^ 2 * ((i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i) :=
      mul_le_mul_of_nonneg_left hS15 (by positivity)
    linarith
  have hden_pos : 0 < (i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i :=
    mul_pos (Real.rpow_pos_of_pos hi_pos _) hw_pos
  have hden_le : (i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i ≤ (i : ℝ) ^ (-β) := by
    calc (i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i
        ≤ (i : ℝ) ^ (1 - 2 * β) * (i : ℝ) ^ (β - 1) :=
          mul_le_mul_of_nonneg_left hw_bounds.2 (Real.rpow_nonneg hi_pos.le _)
      _ = (i : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hi_pos]; congr 1; ring
  have h_rew :
      (i : ℝ) ^ (2 * β - 1) * (Real.sqrt (upperMulWeight n β i))⁻¹ ^ 2 *
        (∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * β + 1)) *
          ∑ j ∈ Finset.Icc 1 k, (Real.sqrt (upperMulWeight n β j)) ^ 2) =
      (∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * β + 1)) *
          ∑ j ∈ Finset.Icc 1 k, upperMulWeight n β j) /
        ((i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i) := by
    have hp : (i : ℝ) ^ (2 * β - 1) = ((i : ℝ) ^ (1 - 2 * β))⁻¹ := by
      rw [← Real.rpow_neg hi_pos.le]; congr 1; ring
    rw [hsum_w, hp, inv_pow, Real.sq_sqrt hw_pos.le, div_eq_mul_inv, mul_inv]
    ring
  rw [h_rew, div_le_iff₀ hden_pos]
  have hsub_bound :
      1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) *
        ((i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i) ≤
      (2 - η ^ (-β)) / (β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2) := by
    have hnum_ge1 : 1 ≤ 2 - η ^ (-β) := by
      have hη_neg_le : η ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hη_ge1 (by linarith)
      linarith
    have hratio_ge : 1 / Real.sqrt 2 ≤ (i : ℝ) ^ β / η ^ β := by
      have hη_le_2i : η ≤ 2 * (i : ℝ) := by linarith [hη_mem.2, hi_ge1]
      have hr1 : (1 / 2 : ℝ) ≤ (i : ℝ) / η := by
        rw [div_le_div_iff₀ (by norm_num) hη_pos]
        linarith
      have hr2 : ((1 / 2 : ℝ)) ^ β ≤ ((i : ℝ) / η) ^ β :=
        Real.rpow_le_rpow (by norm_num) hr1 hβ0.le
      have hr3 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ β :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ1
      have hsqrt_eq : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.sqrt_eq_rpow]
        norm_num
      rw [Real.div_rpow hi_pos.le hη_pos.le] at hr2
      rw [← hsqrt_eq]
      exact hr3.trans hr2
    have hprod_le : 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) *
          (i : ℝ) ^ (-β) ≤
        1 / (β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2) := by
      have hβ4A : β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2 =
          2 * β ^ 2 * (2 + β ^ 2) * η ^ β * (Real.log ((n : ℝ) + 1)) ^ 2 := by
        dsimp [A]; field_simp [hβ0.ne']; ring
      rw [hβ4A, Real.rpow_neg hi_pos.le]
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hβ_ne : β ≠ 0 := hβ0.ne'
      have h2β_ne : 2 + β ^ 2 ≠ 0 := by positivity
      have hlog_ne : (Real.log ((n : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      have hiβ_ne : (i : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hi_pos _).ne'
      have hηβ_ne : η ^ β ≠ 0 := (Real.rpow_pos_of_pos hη_pos _).ne'
      have hstep1 : 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) *
            ((i : ℝ) ^ β)⁻¹ =
          (1 / Real.sqrt 2) / (2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2 *
            (i : ℝ) ^ β) := by
        field_simp [hsqrt_ne, hβ_ne, h2β_ne, hlog_ne, hiβ_ne]
      have hstep2 : (1 / Real.sqrt 2) /
            (2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2 * (i : ℝ) ^ β) ≤
          ((i : ℝ) ^ β / η ^ β) /
            (2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2 * (i : ℝ) ^ β) :=
        div_le_div_of_nonneg_right hratio_ge (by positivity)
      have hstep3 : ((i : ℝ) ^ β / η ^ β) /
            (2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2 * (i : ℝ) ^ β) =
          1 / (2 * β ^ 2 * (2 + β ^ 2) * η ^ β * (Real.log ((n : ℝ) + 1)) ^ 2) := by
        field_simp [hiβ_ne, hηβ_ne, hβ_ne, h2β_ne, hlog_ne]
      exact hstep1.trans_le (hstep2.trans_eq hstep3)
    have hnum_le : 1 / (β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2) ≤
        (2 - η ^ (-β)) / (β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2) :=
      div_le_div_of_nonneg_right hnum_ge1 (by positivity)
    calc 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) *
          ((i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i)
        ≤ 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) *
            (i : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ ≤ 1 / (β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2) := hprod_le
      _ ≤ (2 - η ^ (-β)) / (β ^ 4 * η ^ β * A * (Real.log ((n : ℝ) + 1)) ^ 2) := hnum_le
  have hB_mul : B * ((i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i) =
      1 / β ^ 2 * ((i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i) -
        1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) *
          ((i : ℝ) ^ (1 - 2 * β) * upperMulWeight n β i) := by
    dsimp [B]; ring
  linarith [hMi_star_le, hsub_bound, hB_mul]

private lemma weightedHardyConst_le_of_two_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    weightedHardyConst n ε ≤
      4 / (1 - ε) ^ 2 -
        4 * Real.sqrt 2 / ((1 - ε) ^ 2 * (8 + (1 - ε) ^ 2)) *
          (1 / (Real.log ((n : ℝ) + 1)) ^ 2) := by
  set β : ℝ := (1 - ε) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβ1 : β ≤ 1 / 2 := by dsimp [β]; linarith
  have hlog3 : 1 < Real.log ((n : ℝ) + 1) := by
    refine lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ?_)
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_sq_gt1 : 1 < (Real.log ((n : ℝ) + 1)) ^ 2 := by nlinarith
  have hconst_eq :
      4 / (1 - ε) ^ 2 -
        4 * Real.sqrt 2 / ((1 - ε) ^ 2 * (8 + (1 - ε) ^ 2)) *
          (1 / (Real.log ((n : ℝ) + 1)) ^ 2) =
      1 / β ^ 2 - 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) := by
    have h1ε_eq : 1 - ε = 2 * β := by dsimp [β]; ring
    rw [h1ε_eq]
    have hβ_ne : β ≠ 0 := hβ0.ne'
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hlog_ne : Real.log ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2β_ne : 2 + β ^ 2 ≠ 0 := by positivity
    have h8β_ne : 8 + (2 * β) ^ 2 ≠ 0 := by positivity
    field_simp [hβ_ne, hsqrt_ne, hlog_ne, h2β_ne, h8β_ne]
    nlinarith [Real.mul_self_sqrt zero_le_two]
  rw [hconst_eq]
  set B : ℝ :=
    1 / β ^ 2 - 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have hden_ge :
        β ^ 2 ≤ 2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2 := by
      have hsqrt_ge : 1 ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h2b_ge : 1 ≤ 2 + β ^ 2 := by nlinarith [sq_nonneg β]
      calc β ^ 2
          = β ^ 2 * 1 * 1 * 1 := by ring
        _ ≤ β ^ 2 * (2 * Real.sqrt 2) * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β))
              h2b_ge zero_le_one (by positivity)) hlog_sq_gt1.le zero_le_one (by positivity)
        _ = 2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2 := by ring
    have hle : 1 / (2 * Real.sqrt 2 * β ^ 2 * (2 + β ^ 2) * (Real.log ((n : ℝ) + 1)) ^ 2) ≤
        1 / β ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hβ0) hden_ge
    linarith
  refine weightedHardyConst_le_of_mul_seq (le_trans one_le_two hn) hB_nonneg
    (μ := fun i ↦ Real.sqrt (upperMulWeight n β i)) (fun i hi ↦ ?_) ?_
  · rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw := (upperMulWeight_bounds hn hβ0 hβ1 hi1 hin).1
    have hw_pos : 0 < upperMulWeight n β i :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hi_pos _)) hw
    exact (Real.sqrt_pos.mpr hw_pos).ne'
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    exact upperMulWeight_step_bound hn hβ0 hβ1 hi1 hin

/-- Upper bound on the sharp finite weighted Hardy constant $d(n, \epsilon)$ for every $n \ge 1$
and $0 \le \epsilon < 1$ (Theorem `\ref{th2}`, Eq. `\eqref{S20}`):
$$ d(n, \epsilon) \le \frac{4}{(1 - \epsilon)^2} -
   \frac{4\sqrt{2}}{(1 - \epsilon)^2(8 + (1 - \epsilon)^2)} \frac{1}{\ln^2(n + 1)}. $$ -/
theorem weightedHardyConst_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    weightedHardyConst n ε ≤
      4 / (1 - ε) ^ 2 -
        4 * Real.sqrt 2 / ((1 - ε) ^ 2 * (8 + (1 - ε) ^ 2)) *
          (1 / (Real.log ((n : ℝ) + 1)) ^ 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · convert weightedHardyConst_one_le hε0 hε1 using 2
    norm_num
  · exact weightedHardyConst_le_of_two_le hn2 hε0 hε1

end Papers.arxiv_2606_09057
