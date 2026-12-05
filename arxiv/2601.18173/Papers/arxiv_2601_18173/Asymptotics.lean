module

public import Papers.arxiv_2601_18173.ClosedForms

import PaperLib.Combinatorics.Enumerative.CentralBinomial

/-!
# Asymptotic Degree Proportions for `213`- and `312`-Avoiding Permutations

Formalization of Section 9 and its
`\label{cor:312}` transfer from N. B. Huamaní,
*Vertex degrees in grid graphs associated with 213-avoiding permutations* (`arXiv:2601.18173v1`,
`CC0 1.0`): the Wallis central-binomial asymptotic `B_n ~ 4^n / \sqrt{\pi n}` and error bound for
`4^n / (n B_n)`, exact rational-plus-central-binomial simplifications of `Q_r(n) / V_n` for
`r \in \{1, 2, 3, 4\}`, limiting proportions `(0, 0, 0, 1)`, first-order asymptotic expansions
with leading corrections at orders `n^{-1}` and `n^{-1/2}`, verbatim transfer to
`\mathrm{Av}_n(312)`, and concrete small-`n` proportion benchmarks.

## Main declarations

- `centralBinom_isEquivalent`, `four_pow_div_mul_centralBinom_sub_isBigO`,
  `tendsto_four_pow_div_mul_centralBinom`, `totalVertCount_isEquivalent`: Wallis
  central-binomial asymptotic `B_n \sim 4^n / \sqrt{\pi n}`, `O(n^{-1})` expansion of
  `4^n / (n B_n) - \sqrt{\pi} n^{-1/2}`, vanishing limit of `4^n / (n B_n)`, and asymptotic
  formula for `V_n`.
- `totalDegCount_one_div_totalVertCount_eq`, `totalDegCount_two_div_totalVertCount_eq`,
  `totalDegCount_three_div_totalVertCount_eq`, `totalDegCount_four_div_totalVertCount_eq`: exact
  ratio simplifications for `Q_r(n) / V_n` when `2 ≤ n`.
- `tendsto_totalDegCount_one_div_totalVertCount`, `tendsto_totalDegCount_two_div_totalVertCount`,
  `tendsto_totalDegCount_three_div_totalVertCount`,
  `tendsto_totalDegCount_four_div_totalVertCount`: limiting proportions `Q_1(n) / V_n → 0`,
  `Q_2(n) / V_n → 0`, `Q_3(n) / V_n → 0`, `Q_4(n) / V_n → 1`.
- `totalDegCount_one_div_totalVertCount_isBigO`, `totalDegCount_two_div_totalVertCount_isBigO`,
  `totalDegCount_three_div_totalVertCount_isBigO`,
  `totalDegCount_four_div_totalVertCount_isBigO`, `cor_propsLeading`: leading asymptotic expansions
  of `Q_r(n) / V_n` for `r \in \{1, 2, 3, 4\}`.
- `perm312_propsLeading`: verbatim transfer of the limiting proportions and leading asymptotic
  expansions to `\mathrm{Av}_n(312)`.
- `totalDegCount_div_totalVertCount_two`, `totalDegCount_div_totalVertCount_three`,
  `totalDegCount_div_totalVertCount_four`: concrete small-`n` proportion benchmarks for
  `n = 2, 3, 4`.

## Source correspondence

Section 9 and Corollary `\ref{cor:312}` of
`sample-dmtcs-episciences.tex`:
- Classical Wallis central-binomial asymptotic `B_n \sim 4^n / \sqrt{\pi n}` and
  `V_n \sim \frac{\sqrt{n}}{2\sqrt{\pi}} 4^n` (lines 751, 775–777):
  `centralBinom_isEquivalent`, `four_pow_div_mul_centralBinom_sub_isBigO`,
  `tendsto_four_pow_div_mul_centralBinom`, `totalVertCount_isEquivalent`.
- Limiting degree proportions `(0, 0, 0, 1)` (lines 752–757):
  `totalDegCount_one_div_totalVertCount_eq`, `totalDegCount_two_div_totalVertCount_eq`,
  `totalDegCount_three_div_totalVertCount_eq`, `totalDegCount_four_div_totalVertCount_eq`,
  `tendsto_totalDegCount_one_div_totalVertCount`, `tendsto_totalDegCount_two_div_totalVertCount`,
  `tendsto_totalDegCount_three_div_totalVertCount`,
  `tendsto_totalDegCount_four_div_totalVertCount`.
- Corollary `\ref{cor:propsLeading}` (lines 759–781):
  `totalDegCount_one_div_totalVertCount_isBigO`, `totalDegCount_two_div_totalVertCount_isBigO`,
  `totalDegCount_three_div_totalVertCount_isBigO`,
  `totalDegCount_four_div_totalVertCount_isBigO`, `cor_propsLeading`.
- Corollary `\ref{cor:312}` transfer (lines 139, 793): `perm312_propsLeading`.
-/

@[expose] public section

namespace Papers.arxiv_2601_18173

open Equiv (Perm)
open Equiv.Perm

open Filter Asymptotics
open scoped Topology

section CentralBinomialAsymptotics

/-- Classical Wallis asymptotic for the central binomial coefficients:
`\binom{2n}{n} \sim 4^n / \sqrt{\pi n}` as `n → ∞`. -/
theorem centralBinom_isEquivalent :
    (fun n : ℕ ↦ (n.centralBinom : ℝ)) ~[atTop]
      fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * n) := by
  refine isEquivalent_of_tendsto_one ?_
  have hlow_lim :
      Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1 / 2))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have hsqrt_lo_pos : 0 < Real.sqrt (Real.pi * (n : ℝ)) := by
      exact Real.sqrt_pos.mpr (mul_pos Real.pi_pos hn_pos)
    have hsqrt_hi_pos : 0 < Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) := by
      exact Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))
    have hv_pos : 0 < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) :=
      div_pos h4_pos hsqrt_lo_pos
    have hlow := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom n
    have hdiv :
        (4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) /
            ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) ≤
          (n.centralBinom : ℝ) / ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) :=
      (div_le_div_iff_of_pos_right hv_pos).mpr hlow.le
    have hsimp :
        (4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) /
            ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) =
          Real.sqrt ((n : ℝ) / ((n : ℝ) + 1 / 2)) := by
      have hfrac :
          (4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) /
              ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) =
            Real.sqrt (Real.pi * (n : ℝ)) / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) := by
        field_simp [h4_pos.ne', hsqrt_lo_pos.ne', hsqrt_hi_pos.ne']
      rw [hfrac, ← Real.sqrt_div (mul_pos Real.pi_pos hn_pos).le]
      congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    simpa only [Pi.div_apply, hsimp] using hdiv
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_lo_pos : 0 < Real.sqrt (Real.pi * (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos hn_pos)
    have hv_pos : 0 < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) :=
      div_pos (by positivity) hsqrt_lo_pos
    exact ((div_le_one hv_pos).mpr (Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hn).le)

private lemma sqrt_pi_mul_rpow_neg_half {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt Real.pi * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (Real.pi * (n : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp [hsqrt_ne]
  exact (Real.sq_sqrt hn_pos.le).symm

/-- Sharp Wallis asymptotic expansion for `4^n / (n * \binom{2n}{n})`:
`4^n / (n * \binom{2n}{n}) = \sqrt{\pi} n^{-1/2} + O(n^{-1})` as `n → ∞`. -/
theorem four_pow_div_mul_centralBinom_sub_isBigO :
    (fun n : ℕ ↦
        (4 : ℝ) ^ n / ((n : ℝ) * n.centralBinom) -
          Real.sqrt Real.pi * (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
  refine IsBigO.of_bound (Real.sqrt Real.pi / 4) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hcb_pos : (0 : ℝ) < n.centralBinom := Nat.cast_pos.mpr n.centralBinom_pos
  have hden_pos : 0 < (n : ℝ) * (n.centralBinom : ℝ) := mul_pos hn_pos hcb_pos
  have hsqrt_lo_pos : 0 < Real.sqrt (Real.pi * (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hn_pos)
  have hsqrt_hi_pos : 0 < Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))
  have hlo : Real.sqrt (Real.pi * (n : ℝ)) / (n : ℝ) <
      (4 : ℝ) ^ n / ((n : ℝ) * (n.centralBinom : ℝ)) := by
    have hcb := (lt_div_iff₀ hsqrt_lo_pos).mp (Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hn)
    refine (div_lt_div_iff₀ hn_pos hden_pos).mpr ?_
    nlinarith
  have hhi : (4 : ℝ) ^ n / ((n : ℝ) * (n.centralBinom : ℝ)) <
      Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) / (n : ℝ) := by
    have hcb := (div_lt_iff₀ hsqrt_hi_pos).mp (Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom n)
    refine (div_lt_div_iff₀ hden_pos hn_pos).mpr ?_
    nlinarith
  have hdiff_sqrt :
      Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) - Real.sqrt (Real.pi * (n : ℝ)) ≤
        Real.sqrt Real.pi / 4 := by
    set a : ℝ := Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))
    set b : ℝ := Real.sqrt (Real.pi * (n : ℝ))
    have hba : b ≤ a := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    have hpi_le_b : Real.sqrt Real.pi ≤ b := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    have hab_sq : (a - b) * (a + b) = Real.pi / 2 := by
      have ha2 : a ^ 2 = Real.pi * ((n : ℝ) + 1 / 2) := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
      linarith [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]
    have hmul : (a - b) * (2 * Real.sqrt Real.pi) ≤
        (Real.sqrt Real.pi / 4) * (2 * Real.sqrt Real.pi) := by
      have h1 : (a - b) * (2 * Real.sqrt Real.pi) ≤ (a - b) * (a + b) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hba)
      have h2 : (Real.sqrt Real.pi / 4) * (2 * Real.sqrt Real.pi) = Real.pi / 2 := by
        have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt Real.pi_pos.le
        linarith [show (Real.sqrt Real.pi / 4) * (2 * Real.sqrt Real.pi) =
          (Real.sqrt Real.pi * Real.sqrt Real.pi) / 2 by ring]
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  rw [sqrt_pi_mul_rpow_neg_half hn]
  have hnonneg :
      0 ≤ (4 : ℝ) ^ n / ((n : ℝ) * (n.centralBinom : ℝ)) -
        Real.sqrt (Real.pi * (n : ℝ)) / (n : ℝ) := sub_nonneg.mpr hlo.le
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity), Real.rpow_neg_one]
  calc
    (4 : ℝ) ^ n / ((n : ℝ) * (n.centralBinom : ℝ)) - Real.sqrt (Real.pi * (n : ℝ)) / (n : ℝ)
      ≤ Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) / (n : ℝ) -
          Real.sqrt (Real.pi * (n : ℝ)) / (n : ℝ) := sub_le_sub_right hhi.le _
    _ = (Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) - Real.sqrt (Real.pi * (n : ℝ))) / (n : ℝ) := by
        ring
    _ ≤ (Real.sqrt Real.pi / 4) / (n : ℝ) := by
        exact div_le_div_of_nonneg_right hdiff_sqrt hn_pos.le
    _ = (Real.sqrt Real.pi / 4) * (n : ℝ)⁻¹ := div_eq_mul_inv _ _

/-- The normalized ratio `4^n / (n * \binom{2n}{n})` tends to `0` as `n → ∞`. -/
theorem tendsto_four_pow_div_mul_centralBinom :
    Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ n / ((n : ℝ) * n.centralBinom)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
  have hdiff :
      Tendsto (fun n : ℕ ↦
          (4 : ℝ) ^ n / ((n : ℝ) * n.centralBinom) -
            Real.sqrt Real.pi * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) :=
    four_pow_div_mul_centralBinom_sub_isBigO.trans_tendsto hinv
  have hlead :
      Tendsto (fun n : ℕ ↦ Real.sqrt Real.pi * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using tendsto_const_nhds.mul hr
  simpa only [sub_add_cancel, add_zero] using hdiff.add hlead

/-- Asymptotic formula for the total vertex count `V_n = (n / 2) \binom{2n}{n}` over
`\mathrm{Av}_n(213)`: `V_n \sim \frac{\sqrt{n}}{2 \sqrt{\pi}} 4^n` as `n → ∞`. -/
theorem totalVertCount_isEquivalent :
    (fun n : ℕ ↦ (totalVertCount n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (n : ℝ) / (2 * Real.sqrt Real.pi) * (4 : ℝ) ^ n := by
  have hV : (fun n : ℕ ↦ (totalVertCount n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) * (n.centralBinom : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := congrArg (Rat.cast (K := ℝ)) (totalVertCount_eq_rat hn)
    simpa using h
  have hmul :
      (fun n : ℕ ↦ ((n : ℝ) / 2) * (n.centralBinom : ℝ)) ~[atTop]
        fun n : ℕ ↦ ((n : ℝ) / 2) * ((4 : ℝ) ^ n / Real.sqrt (Real.pi * n)) :=
    (IsEquivalent.refl).mul centralBinom_isEquivalent
  refine hV.trans_isEquivalent (hmul.trans_eventuallyEq ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_mul Real.pi_pos.le]
  field_simp [hsqrt_ne, hpi_ne]
  exact (Real.sq_sqrt hn_pos.le).symm

end CentralBinomialAsymptotics

section ExactProportions

private lemma totalVertCount_eq_real {n : ℕ} (hn : 1 ≤ n) :
    (totalVertCount n : ℝ) = (n : ℝ) / 2 * (n.centralBinom : ℝ) := by
  have h := congrArg (Rat.cast (K := ℝ)) (totalVertCount_eq_rat hn)
  simpa using h

private lemma totalDegCount_one_eq_real {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 1 n : ℝ) =
      ((n : ℝ) + 2) / (2 * (2 * (n : ℝ) - 1)) * (n.centralBinom : ℝ) := by
  have h := congrArg (Rat.cast (K := ℝ)) (totalDegCount_one_eq_rat hn)
  simpa using h

private lemma totalDegCount_two_eq_real {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 2 n : ℝ) =
      ((12 * (n : ℝ) ^ 2 + 44 * (n : ℝ) - 112) * (n.centralBinom : ℝ) +
          (2 * (n : ℝ) ^ 2 + (n : ℝ) - 1) * (4 : ℝ) ^ n) /
        (16 * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) := by
  have h := congrArg (Rat.cast (K := ℝ)) (totalDegCount_two_eq_rat hn)
  simpa using h

private lemma totalDegCount_three_eq_real {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 3 n : ℝ) =
      ((8 * (n : ℝ) ^ 2 - 96 * (n : ℝ) + 88) * (n.centralBinom : ℝ) +
          (6 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 3) * (4 : ℝ) ^ n) /
        (8 * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) := by
  have h := congrArg (Rat.cast (K := ℝ)) (totalDegCount_three_eq_rat hn)
  simpa using h

private lemma totalDegCount_four_eq_real {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 4 n : ℝ) =
      (4 * (n : ℝ) ^ 3 - 7 * (n : ℝ) ^ 2 + 29 * (n : ℝ) - 20) /
          (4 * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) * (n.centralBinom : ℝ) -
        7 * (4 : ℝ) ^ (n - 2) := by
  have h := congrArg (Rat.cast (K := ℝ)) (totalDegCount_four_eq_rat hn)
  simpa using h

private lemma four_pow_sub_two_real {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℝ) ^ (n - 2) = (4 : ℝ) ^ n / 16 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pow_add]
  norm_num

private lemma field_two_le_discharger_aux {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ≤ (n : ℝ) ∧ (n.centralBinom : ℝ) ≠ 0 :=
  ⟨Nat.ofNat_le_cast.mpr hn, Nat.cast_ne_zero.mpr n.centralBinom_ne_zero⟩

/-- Exact simplification of the degree-`1` vertex proportion `Q_1(n) / V_n` for `2 ≤ n`. -/
theorem totalDegCount_one_div_totalVertCount_eq {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 1 n : ℝ) / (totalVertCount n : ℝ) =
      ((n : ℝ) + 2) / ((n : ℝ) * (2 * (n : ℝ) - 1)) := by
  rw [totalDegCount_one_eq_real hn, totalVertCount_eq_real (by omega)]
  obtain ⟨hn2, hcb⟩ := field_two_le_discharger_aux hn
  field (discharger := first | exact hcb | linarith)

/-- Exact simplification of the degree-`2` vertex proportion `Q_2(n) / V_n` for `2 ≤ n`. -/
theorem totalDegCount_two_div_totalVertCount_eq {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 2 n : ℝ) / (totalVertCount n : ℝ) =
      (12 * (n : ℝ) ^ 2 + 44 * (n : ℝ) - 112) /
          (8 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) +
        (1 / 8 : ℝ) * ((4 : ℝ) ^ n / ((n : ℝ) * n.centralBinom)) := by
  rw [totalDegCount_two_eq_real hn, totalVertCount_eq_real (by omega)]
  obtain ⟨hn2, hcb⟩ := field_two_le_discharger_aux hn
  field (discharger := first | exact hcb | linarith)

/-- Exact simplification of the degree-`3` vertex proportion `Q_3(n) / V_n` for `2 ≤ n`. -/
theorem totalDegCount_three_div_totalVertCount_eq {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 3 n : ℝ) / (totalVertCount n : ℝ) =
      (8 * (n : ℝ) ^ 2 - 96 * (n : ℝ) + 88) /
          (4 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) +
        (3 / 4 : ℝ) * ((4 : ℝ) ^ n / ((n : ℝ) * n.centralBinom)) := by
  rw [totalDegCount_three_eq_real hn, totalVertCount_eq_real (by omega)]
  obtain ⟨hn2, hcb⟩ := field_two_le_discharger_aux hn
  field (discharger := first | exact hcb | linarith)

/-- Exact simplification of the degree-`4` vertex proportion `Q_4(n) / V_n` for `2 ≤ n`. -/
theorem totalDegCount_four_div_totalVertCount_eq {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 4 n : ℝ) / (totalVertCount n : ℝ) =
      (4 * (n : ℝ) ^ 3 - 7 * (n : ℝ) ^ 2 + 29 * (n : ℝ) - 20) /
          (2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) -
        (7 / 8 : ℝ) * ((4 : ℝ) ^ n / ((n : ℝ) * n.centralBinom)) := by
  rw [totalDegCount_four_eq_real hn, totalVertCount_eq_real (by omega), four_pow_sub_two_real hn]
  obtain ⟨hn2, hcb⟩ := field_two_le_discharger_aux hn
  field (discharger := first | exact hcb | linarith)

end ExactProportions

section LimitingProportions

private lemma isBigO_quad_div_cubic (a b c d : ℝ) (hd : 0 < d) :
    (fun n : ℕ ↦
        (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c) /
          (d * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
  refine IsBigO.of_bound ((|a| + |b| + |c|) / d) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : 0 < d * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
    positivity
  have hnum : ‖a * (n : ℝ) ^ 2 + b * (n : ℝ) + c‖ ≤ (|a| + |b| + |c|) * (n : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs]
    have ha : |a * (n : ℝ) ^ 2| = |a| * (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
    have hb : |b * (n : ℝ)| = |b| * (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg hn_pos.le]
    have htri : |a * (n : ℝ) ^ 2 + b * (n : ℝ) + c| ≤
        |a| * (n : ℝ) ^ 2 + |b| * (n : ℝ) + |c| := by
      linarith [abs_add_le (a * (n : ℝ) ^ 2 + b * (n : ℝ)) c,
        abs_add_le (a * (n : ℝ) ^ 2) (b * (n : ℝ))]
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith [abs_nonneg b, abs_nonneg c]
  have hden : d * (n : ℝ) ^ 3 ≤ d * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1) := by
    have hstep : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) - 1) := by nlinarith
    nlinarith [mul_nonneg hd.le hn_pos.le]
  have hpow3 : (0 : ℝ) < d * (n : ℝ) ^ 3 := by positivity
  rw [norm_div, Real.norm_of_nonneg hden_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le (-1))]
  calc
    ‖a * (n : ℝ) ^ 2 + b * (n : ℝ) + c‖ / (d * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1))
      ≤ ((|a| + |b| + |c|) * (n : ℝ) ^ 2) / (d * (n : ℝ) ^ 3) := by
        exact div_le_div₀ (by positivity) hnum hpow3 hden
    _ = ((|a| + |b| + |c|) / d) * (n : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
        field_simp [hd.ne', hn_pos.ne']

private lemma tendsto_quad_div_cubic (a b c d : ℝ) (hd : 0 < d) :
    Tendsto
      (fun n : ℕ ↦
        (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c) /
          (d * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)))
      atTop (𝓝 0) :=
  (isBigO_quad_div_cubic a b c d hd).trans_tendsto
    ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)

/-- Leading asymptotic expansion for the degree-`1` vertex proportion:
`Q_1(n) / V_n = 1 / (2n) + O(n^{-2})` as `n → ∞`. -/
theorem totalDegCount_one_div_totalVertCount_isBigO :
    (fun n : ℕ ↦ (totalDegCount 1 n : ℝ) / (totalVertCount n : ℝ) - 1 / (2 * (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) := by
  refine IsBigO.of_bound (5 / 2 : ℝ) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [totalDegCount_one_div_totalVertCount_eq hn]
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hdiff :
      ((n : ℝ) + 2) / ((n : ℝ) * (2 * (n : ℝ) - 1)) - 1 / (2 * (n : ℝ)) =
        5 / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) := by
    field (discharger := linarith)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h2n1_ge : (n : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
  have hden_ge : 2 * (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) * (2 * (n : ℝ) - 1) := by nlinarith
  have hden_pos : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  rw [hdiff, Real.norm_of_nonneg (div_nonneg (by norm_num) (by positivity)),
    Real.norm_of_nonneg (by positivity)]
  calc
    5 / (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) ≤ 5 / (2 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = (5 / 2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
      ring

/-- Leading asymptotic expansion for the degree-`2` vertex proportion:
`Q_2(n) / V_n = (\sqrt{\pi} / 8) n^{-1/2} + O(n^{-1})` as `n → ∞`. -/
theorem totalDegCount_two_div_totalVertCount_isBigO :
    (fun n : ℕ ↦
        (totalDegCount 2 n : ℝ) / (totalVertCount n : ℝ) -
          Real.sqrt Real.pi / 8 * (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
  have hrat := isBigO_quad_div_cubic 12 44 (-112) 8 (by norm_num)
  have hcb := four_pow_div_mul_centralBinom_sub_isBigO.const_mul_left (1 / 8 : ℝ)
  refine (hrat.add hcb).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [totalDegCount_two_div_totalVertCount_eq hn]
  ring

/-- Leading asymptotic expansion for the degree-`3` vertex proportion:
`Q_3(n) / V_n = (3 \sqrt{\pi} / 4) n^{-1/2} + O(n^{-1})` as `n → ∞`. -/
theorem totalDegCount_three_div_totalVertCount_isBigO :
    (fun n : ℕ ↦
        (totalDegCount 3 n : ℝ) / (totalVertCount n : ℝ) -
          3 * Real.sqrt Real.pi / 4 * (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
  have hrat := isBigO_quad_div_cubic 8 (-96) 88 4 (by norm_num)
  have hcb := four_pow_div_mul_centralBinom_sub_isBigO.const_mul_left (3 / 4 : ℝ)
  refine (hrat.add hcb).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [totalDegCount_three_div_totalVertCount_eq hn]
  ring

/-- Leading asymptotic expansion for the degree-`4` vertex proportion:
`Q_4(n) / V_n = 1 - (7 \sqrt{\pi} / 8) n^{-1/2} + O(n^{-1})` as `n → ∞`. -/
theorem totalDegCount_four_div_totalVertCount_isBigO :
    (fun n : ℕ ↦
        (totalDegCount 4 n : ℝ) / (totalVertCount n : ℝ) -
          (1 - 7 * Real.sqrt Real.pi / 8 * (n : ℝ) ^ (-(1 / 2 : ℝ)))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
  have hrat := isBigO_quad_div_cubic (-9) 31 (-20) 2 (by norm_num)
  have hcb := four_pow_div_mul_centralBinom_sub_isBigO.const_mul_left (7 / 8 : ℝ)
  refine (hrat.sub hcb).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [totalDegCount_four_div_totalVertCount_eq hn]
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hrat_eq :
      (4 * (n : ℝ) ^ 3 - 7 * (n : ℝ) ^ 2 + 29 * (n : ℝ) - 20) /
            (2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) - 1 =
        (-9 * (n : ℝ) ^ 2 + 31 * (n : ℝ) + -20) /
          (2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) := by
    field (discharger := linarith)
  rw [← hrat_eq]
  ring

/-- Limiting proportion of degree-`1` vertices over `\mathrm{Av}_n(213)`:
`Q_1(n) / V_n → 0` as `n → ∞`. -/
theorem tendsto_totalDegCount_one_div_totalVertCount :
    Tendsto (fun n : ℕ ↦ (totalDegCount 1 n : ℝ) / (totalVertCount n : ℝ)) atTop (𝓝 0) := by
  have hpow2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hdiff := totalDegCount_one_div_totalVertCount_isBigO.trans_tendsto hpow2
  have hmain : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    simpa only [one_div, mul_inv_rev, zero_mul] using hinv.mul_const (2 : ℝ)⁻¹
  simpa only [sub_add_cancel, add_zero] using hdiff.add hmain

/-- Limiting proportion of degree-`2` vertices over `\mathrm{Av}_n(213)`:
`Q_2(n) / V_n → 0` as `n → ∞`. -/
theorem tendsto_totalDegCount_two_div_totalVertCount :
    Tendsto (fun n : ℕ ↦ (totalDegCount 2 n : ℝ) / (totalVertCount n : ℝ)) atTop (𝓝 0) := by
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          (12 * (n : ℝ) ^ 2 + 44 * (n : ℝ) - 112) /
              (8 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) +
            (1 / 8 : ℝ) * ((4 : ℝ) ^ n / ((n : ℝ) * n.centralBinom)))
        atTop (𝓝 0) := by
    have hq : Tendsto
        (fun n : ℕ ↦
          (12 * (n : ℝ) ^ 2 + 44 * (n : ℝ) - 112) /
            (8 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)))
        atTop (𝓝 0) := by
      simpa only [← sub_eq_add_neg] using tendsto_quad_div_cubic 12 44 (-112) 8 (by norm_num)
    have hcb := (tendsto_const_nhds (x := (1 / 8 : ℝ))).mul tendsto_four_pow_div_mul_centralBinom
    simpa only [mul_zero, add_zero] using hq.add hcb
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (totalDegCount_two_div_totalVertCount_eq hn).symm

/-- Limiting proportion of degree-`3` vertices over `\mathrm{Av}_n(213)`:
`Q_3(n) / V_n → 0` as `n → ∞`. -/
theorem tendsto_totalDegCount_three_div_totalVertCount :
    Tendsto (fun n : ℕ ↦ (totalDegCount 3 n : ℝ) / (totalVertCount n : ℝ)) atTop (𝓝 0) := by
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          (8 * (n : ℝ) ^ 2 - 96 * (n : ℝ) + 88) /
              (4 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)) +
            (3 / 4 : ℝ) * ((4 : ℝ) ^ n / ((n : ℝ) * n.centralBinom)))
        atTop (𝓝 0) := by
    have hq : Tendsto
        (fun n : ℕ ↦
          (8 * (n : ℝ) ^ 2 - 96 * (n : ℝ) + 88) /
            (4 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 1)))
        atTop (𝓝 0) := by
      simpa only [neg_mul, ← sub_eq_add_neg] using tendsto_quad_div_cubic 8 (-96) 88 4 (by norm_num)
    have hcb := (tendsto_const_nhds (x := (3 / 4 : ℝ))).mul tendsto_four_pow_div_mul_centralBinom
    simpa only [mul_zero, add_zero] using hq.add hcb
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (totalDegCount_three_div_totalVertCount_eq hn).symm

/-- Limiting proportion of degree-`4` vertices over `\mathrm{Av}_n(213)`:
`Q_4(n) / V_n → 1` as `n → ∞`. -/
theorem tendsto_totalDegCount_four_div_totalVertCount :
    Tendsto (fun n : ℕ ↦ (totalDegCount 4 n : ℝ) / (totalVertCount n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
  have hdiff := totalDegCount_four_div_totalVertCount_isBigO.trans_tendsto hinv
  have hmain :
      Tendsto
        (fun n : ℕ ↦ 1 - 7 * Real.sqrt Real.pi / 8 * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 1) := by
    have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hr)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hmain

/-- Packaged asymptotic expansions for all four vertex-degree proportions over
`\mathrm{Av}_n(213)` as `n → ∞`. -/
theorem cor_propsLeading :
    ((fun n : ℕ ↦ (totalDegCount 1 n : ℝ) / (totalVertCount n : ℝ) - 1 / (2 * (n : ℝ)))
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) ∧
      ((fun n : ℕ ↦
          (totalDegCount 2 n : ℝ) / (totalVertCount n : ℝ) -
            Real.sqrt Real.pi / 8 * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) ∧
      ((fun n : ℕ ↦
          (totalDegCount 3 n : ℝ) / (totalVertCount n : ℝ) -
            3 * Real.sqrt Real.pi / 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) ∧
      ((fun n : ℕ ↦
          (totalDegCount 4 n : ℝ) / (totalVertCount n : ℝ) -
            (1 - 7 * Real.sqrt Real.pi / 8 * (n : ℝ) ^ (-(1 / 2 : ℝ))))
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) :=
  ⟨totalDegCount_one_div_totalVertCount_isBigO, totalDegCount_two_div_totalVertCount_isBigO,
    totalDegCount_three_div_totalVertCount_isBigO, totalDegCount_four_div_totalVertCount_isBigO⟩

/-- Full reversal transfer of the limiting degree proportions `(0, 0, 0, 1)` and leading
asymptotic expansions to `\mathrm{Av}_n(312)`. -/
theorem perm312_propsLeading :
    Tendsto
        (fun n : ℕ ↦
          ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 1 π : ℕ) : ℝ) /
            ((∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card : ℕ) : ℝ))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 2 π : ℕ) : ℝ) /
            ((∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card : ℕ) : ℝ))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 3 π : ℕ) : ℝ) /
            ((∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card : ℕ) : ℝ))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 4 π : ℕ) : ℝ) /
            ((∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card : ℕ) : ℝ))
        atTop (𝓝 1) ∧
      ((fun n : ℕ ↦
          ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 1 π : ℕ) : ℝ) /
            ((∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card : ℕ) : ℝ) -
          1 / (2 * (n : ℝ))) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) ∧
      ((fun n : ℕ ↦
          ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 2 π : ℕ) : ℝ) /
            ((∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card : ℕ) : ℝ) -
          Real.sqrt Real.pi / 8 * (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) ∧
      ((fun n : ℕ ↦
          ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 3 π : ℕ) : ℝ) /
            ((∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card : ℕ) : ℝ) -
          3 * Real.sqrt Real.pi / 4 * (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) ∧
      ((fun n : ℕ ↦
          ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 4 π : ℕ) : ℝ) /
            ((∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card : ℕ) : ℝ) -
          (1 - 7 * Real.sqrt Real.pi / 8 * (n : ℝ) ^ (-(1 / 2 : ℝ)))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  simp only [sum_avoidsFinset_perm312_degCount, sum_avoidsFinset_perm312_card_gridVertexFinset]
  exact ⟨tendsto_totalDegCount_one_div_totalVertCount,
    tendsto_totalDegCount_two_div_totalVertCount,
    tendsto_totalDegCount_three_div_totalVertCount,
    tendsto_totalDegCount_four_div_totalVertCount,
    totalDegCount_one_div_totalVertCount_isBigO,
    totalDegCount_two_div_totalVertCount_isBigO,
    totalDegCount_three_div_totalVertCount_isBigO,
    totalDegCount_four_div_totalVertCount_isBigO⟩

end LimitingProportions

section SmallBenchmarks

private lemma centralBinom_two : Nat.centralBinom 2 = 6 := by decide
private lemma centralBinom_three : Nat.centralBinom 3 = 20 := by decide
private lemma centralBinom_four : Nat.centralBinom 4 = 70 := by decide

/-- Concrete degree-proportion benchmarks for `n = 2`:
`Q_1(2) / V_2 = 2 / 3`, `Q_2(2) / V_2 = 1 / 3`, `Q_3(2) / V_2 = 0`, `Q_4(2) / V_2 = 0`. -/
theorem totalDegCount_div_totalVertCount_two :
    (totalDegCount 1 2 : ℝ) / (totalVertCount 2 : ℝ) = 2 / 3 ∧
      (totalDegCount 2 2 : ℝ) / (totalVertCount 2 : ℝ) = 1 / 3 ∧
      (totalDegCount 3 2 : ℝ) / (totalVertCount 2 : ℝ) = 0 ∧
      (totalDegCount 4 2 : ℝ) / (totalVertCount 2 : ℝ) = 0 := by
  have hv : (totalVertCount 2 : ℝ) = 6 := by
    rw [totalVertCount_eq_real (by decide), centralBinom_two]
    norm_num
  have h4 : (totalDegCount 4 2 : ℝ) = 0 := by
    rw [totalDegCount_four_eq_real (by decide), centralBinom_two]
    norm_num
  rw [hv, totalDegCount_one_two, totalDegCount_two_two, totalDegCount_three_two, h4]
  norm_num

/-- Concrete degree-proportion benchmarks for `n = 3`:
`Q_1(3) / V_3 = 1 / 3`, `Q_2(3) / V_3 = 2 / 5`, `Q_3(3) / V_3 = 4 / 15`, `Q_4(3) / V_3 = 0`. -/
theorem totalDegCount_div_totalVertCount_three :
    (totalDegCount 1 3 : ℝ) / (totalVertCount 3 : ℝ) = 1 / 3 ∧
      (totalDegCount 2 3 : ℝ) / (totalVertCount 3 : ℝ) = 2 / 5 ∧
      (totalDegCount 3 3 : ℝ) / (totalVertCount 3 : ℝ) = 4 / 15 ∧
      (totalDegCount 4 3 : ℝ) / (totalVertCount 3 : ℝ) = 0 := by
  have hv : (totalVertCount 3 : ℝ) = 30 := by
    rw [totalVertCount_eq_real (by decide), centralBinom_three]
    norm_num
  have h4 : (totalDegCount 4 3 : ℝ) = 0 := by
    rw [totalDegCount_four_eq_real (by decide), centralBinom_three]
    norm_num
  rw [hv, totalDegCount_one_three, totalDegCount_two_three, totalDegCount_three_three, h4]
  norm_num

/-- Concrete degree-proportion benchmarks for `n = 4`:
`Q_1(4) / V_4 = 3 / 14`, `Q_2(4) / V_4 = 12 / 35`, `Q_3(4) / V_4 = 27 / 70`,
`Q_4(4) / V_4 = 2 / 35`. -/
theorem totalDegCount_div_totalVertCount_four :
    (totalDegCount 1 4 : ℝ) / (totalVertCount 4 : ℝ) = 3 / 14 ∧
      (totalDegCount 2 4 : ℝ) / (totalVertCount 4 : ℝ) = 12 / 35 ∧
      (totalDegCount 3 4 : ℝ) / (totalVertCount 4 : ℝ) = 27 / 70 ∧
      (totalDegCount 4 4 : ℝ) / (totalVertCount 4 : ℝ) = 2 / 35 := by
  have hv : (totalVertCount 4 : ℝ) = 140 := by
    rw [totalVertCount_eq_real (by decide), centralBinom_four]
    norm_num
  rw [hv, totalDegCount_one_four, totalDegCount_two_four, totalDegCount_three_four,
    totalDegCount_four_four]
  norm_num

end SmallBenchmarks

end Papers.arxiv_2601_18173
