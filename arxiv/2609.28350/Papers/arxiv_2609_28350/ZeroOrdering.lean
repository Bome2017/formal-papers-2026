module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Divyanshu Kala,
"On the monomials of Poincaré series of negative index", arXiv:2609.28350 (v1),
https://arxiv.org/abs/2609.28350. Original paper copyright (c) 2026 Divyanshu Kala,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ModularForms.PoincareSeries.BaselineZeros
public import Papers.arxiv_2609_28350.LambdaBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Baseline-Zero Spacing, Ordering, and Displacement Envelopes

This module formalizes Section 4.1 (Remarks 2–3 and the displacement envelopes and tail inequalities
of Lemmas 6–7) and all baseline-zero distance, ordering, and displacement-sum comparison bounds from
Section 4.2 (Lemmas 8–12 and Corollaries 1–4) of Divyanshu Kala,
*On the monomials of Poincaré series of negative index* (`arXiv:2609.28350v1`), proved under
standard Lean axioms.

## Source correspondence (`arXiv:2609.28350v1`)

- Section 4.1 (Remarks 2–3, , , ):
  `sub_gt_of_cos_poincarePhase_eq_zero`, `poincareBaselineZero_succ_sub_gt`,
  `two_pi_div_three_sub_poincareBaselineZero_last_gt`, `poincareBaselineZero_one_sub_pi_div_two_gt`,
  `poincareBaselineZero_sub_poincareSignPoint_gt`, `poincareSignPoint_sub_poincareBaselineZero_gt`.
- Section 4.1 (Lemmas 6–7, , ):
  `dispBoundOne`, `dispBoundTwo`, `dispBoundOne_pos`, `dispBoundTwo_pos`,
  `three_mul_dispBoundOne_div_pi_mul`, `three_mul_dispBoundTwo_div_pi_mul`,
  `dispBoundOne_le_pi_div_three`, `dispBoundTwo_le_pi_div_three`,
  `poincareBaselineZero_one_add_dispBoundOne_lt_168`,
  `poincareBaselineZero_two_add_dispBoundTwo_lt_178`,
  `two_mul_sin_168_sub_tan_84_ge_87`, `poincareArcP_168_add_tail_lt`,
  `poincareArcP_178_add_tail_lt`.
- Section 4.2 (Lemma 8 & Corollary 1, , ):
  `poincareBaselineZero_lt_of_two_zero`, `poincareBaselineZero_sub_gt_of_two_zero`,
  `dispBoundOne_add_lt_of_two_zero`.
- Section 4.2 (Lemma 9 & Corollary 2, , ):
  `not_poincareBaselineZero_sub_gt_typo_lequal`, `poincareBaselineZero_lt_of_weightModFour_eq_one`,
  `poincareBaselineZero_sub_gt_of_weightModFour_eq`, `dispBoundOne_add_lt_of_weightModFour_eq`.
- Section 4.2 (baseline ordering in $(0, 2)$, lines 758–764):
  `poincareBaselineZero_ordering_zero_two_le`, `poincareBaselineZero_ordering_zero_two_ge`.
- Section 4.2 (Lemma 10 & Corollary 3, , ):
  `not_poincareBaselineZero_sub_gt_without_fract_hi`,
  `poincareBaselineZero_sub_lambdaShift_sub_four_sub_gt`,
  `poincareBaselineZero_sub_lambdaShift_sub_four_sub_gt_sq`,
  `dispBoundOne_add_lt_sub_lambdaShift_sub_four`.
- Section 4.2 (Lemma 11 & Corollary 4, , ):
  `not_poincareBaselineZero_sub_lambdaShift_gt_without_fract_lo`,
  `poincareBaselineZero_sub_poincareBaselineZero_lambdaShift_gt_four_hundredths`,
  `poincareBaselineZero_sub_poincareBaselineZero_lambdaShift_gt`,
  `dispBoundOne_add_lt_sub_lambdaShift`.
- Section 4.2 (Lemma 12, ): `poincareBaselineZero_two_sub_one_gt`,
  `poincareBaselineZero_two_sub_one_ge`, `dispBoundOne_add_dispBoundTwo_lt_two_sub_one`.

## Formalization Notes

- Lemma 9 (line 699): statement prints denominator $2(k - 4m\pi)$ instead of
  $(l - 4m\pi)(k - 4m\pi)$ (derived at line 715 and used in Corollary 2); refuted at
  $k = 50, l = 102, m = -1$ by `not_poincareBaselineZero_sub_gt_typo_lequal`.
- See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_28350

open PaperLib.ModularForm

private lemma pi_gt_d4_rat : (31415 / 10000 : ℝ) < Real.pi := by
  simpa [show (3.1415 : ℝ) = 31415 / 10000 by norm_num] using Real.pi_gt_d4

private lemma pi_lt_d4_rat : Real.pi < (31416 / 10000 : ℝ) := by
  simpa [show (3.1416 : ℝ) = 31416 / 10000 by norm_num] using Real.pi_lt_d4

private lemma k_sub_four_m_pi_pos {k m : ℤ} (hk : 0 < k) (hm : m < 0) :
    0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by
  have hk_R : (0 : ℝ) < k := Int.cast_pos.mpr hk
  have hm_R : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  nlinarith [Real.pi_pos]

private lemma k_le_k_sub_two_sqrt3 {k m : ℤ} (hm : m ≤ -1) :
    (k : ℝ) ≤ (k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi := by
  have hm_pi : (m : ℝ) * Real.pi < 0 :=
    mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (by omega)) Real.pi_pos
  have hsqrt : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  have hterm : 2 * Real.sqrt 3 * ((m : ℝ) * Real.pi) < 0 := mul_neg_of_pos_of_neg hsqrt hm_pi
  linarith

private lemma k_sub_two_sqrt3_pos {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) :
    0 < (k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi := by
  have hk_R : (50 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [k_le_k_sub_two_sqrt3 (k := k) hm]

private lemma sqrt_three_gt_173 : (173 / 100 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### 1. Baseline zero spacing and endpoint/sign-point margins (Remarks 2–3) -/

/-- Any two distinct zeros $\theta_1 < \theta_2$ of $\cos b_{k,m}(\theta)$ in $(\pi/2, 2\pi/3)$
for $k > 0$ and $m < 0$ are separated by strictly more than $2\pi / (k - 4m\pi)$. -/
theorem sub_gt_of_cos_poincarePhase_eq_zero {k m : ℤ} (hk : 0 < k) (hm : m < 0)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) (hlt : θ₁ < θ₂)
    (hcos₁ : Real.cos (poincarePhase k m θ₁) = 0)
    (hcos₂ : Real.cos (poincarePhase k m θ₂) = 0) :
    2 * Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) < θ₂ - θ₁ := by
  obtain ⟨n₁, hn₁⟩ := Real.cos_eq_zero_iff.mp hcos₁
  obtain ⟨n₂, hn₂⟩ := Real.cos_eq_zero_iff.mp hcos₂
  have hphase_lt := strictMonoOn_poincarePhase hk hm.le (Set.Ioo_subset_Icc_self hθ₁)
    (Set.Ioo_subset_Icc_self hθ₂) hlt
  have hn_lt : n₁ < n₂ := by
    have hR : (n₁ : ℝ) < (n₂ : ℝ) := by rw [hn₁, hn₂] at hphase_lt; nlinarith [Real.pi_pos]
    exact_mod_cast hR
  have hpi_le_diff : Real.pi ≤ poincarePhase k m θ₂ - poincarePhase k m θ₁ := by
    rw [hn₁, hn₂]
    have hn_ge : (1 : ℝ) ≤ ((n₂ - n₁ : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n₂ - n₁)
    push_cast at hn_ge; nlinarith [Real.pi_pos]
  have hmvt := poincarePhase_sub_lt (k := k) hm (Set.Ioo_subset_Icc_self hθ₁)
    (Set.Ioo_subset_Icc_self hθ₂) hlt
  rw [div_lt_iff₀ (k_sub_four_m_pi_pos hk hm)]
  nlinarith

/-- Consecutive baseline zeros of $\cos b_{k,m}(\theta)$ for even $k \ge 4$ and $m < 0$ are
separated by strictly more than $2\pi / (k - 4m\pi)$. -/
theorem poincareBaselineZero_succ_sub_gt {k m i : ℤ}
    (hk_even : Even k) (hk : 4 ≤ k) (hm : m < 0)
    (hi₁ : 1 ≤ i) (hi₂ : i + 1 ≤ rankinQuotient k - m) :
    2 * Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      poincareBaselineZero k m (i + 1) - poincareBaselineZero k m i :=
  two_pi_div_lt_poincareBaselineZero_sub hk_even (lt_of_lt_of_le (by decide) hk) hm hi₁ hi₂

/-- The last baseline zero $\alpha_{k,m}^{(m(k) - m)}$ lies at distance strictly greater than
$\pi / (k - 4m\pi)$ from the right endpoint $2\pi/3$ for even $k \ge 4$ and $m < 0$. -/
theorem two_pi_div_three_sub_poincareBaselineZero_last_gt {k m : ℤ}
    (hk_even : Even k) (hk : 4 ≤ k) (hm : m < 0) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      2 * Real.pi / 3 - poincareBaselineZero k m (rankinQuotient k - m) := by
  have hq := rankinQuotient_nonneg hk_even hk
  exact pi_div_lt_two_pi_div_three_sub_poincareBaselineZero hk_even
    (lt_of_lt_of_le (by decide) hk) hm (by omega)

/-- The first baseline zero $\alpha_{k,m}^{(1)}$ lies at distance strictly greater than
$\pi / (k - 4m\pi)$ from the left endpoint $\pi/2$ for even $k \ge 4$ and $m < 0$. -/
theorem poincareBaselineZero_one_sub_pi_div_two_gt {k m : ℤ}
    (hk_even : Even k) (hk : 4 ≤ k) (hm : m < 0) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      poincareBaselineZero k m 1 - Real.pi / 2 := by
  have hq := rankinQuotient_nonneg hk_even hk
  exact pi_div_lt_poincareBaselineZero_one_sub_pi_div_two hk_even
    (lt_of_lt_of_le (by decide) hk) hm (by omega)

/-- Each baseline zero $\alpha_{k,m}^{(i)}$ lies at distance strictly greater than
$\pi / (k - 4m\pi)$ to the right of the preceding sign point $t_{k,m}^{(i-1)}$. -/
theorem poincareBaselineZero_sub_poincareSignPoint_gt {k m i : ℤ}
    (hk_even : Even k) (hk : 4 ≤ k) (hm : m < 0)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      poincareBaselineZero k m i - poincareSignPoint k m (i - 1) := by
  have hk_pos : 0 < k := lt_of_lt_of_le (by decide) hk
  have hmvt := poincarePhase_sub_lt (k := k) hm
    (poincareSignPoint_mem_Icc (m := m) (j := i - 1) hk_even (by omega) (by omega))
    (poincareBaselineZero_mem_Icc (m := m) hk_even hi₁ hi₂)
    (poincareSignPoint_lt_poincareBaselineZero hk_even hk_pos hm.le hi₁ hi₂)
  rw [poincarePhase_poincareBaselineZero hk_even hi₁ hi₂,
    poincareBaselineTarget_eq_add_pi_div_two hk_even i,
    poincarePhase_poincareSignPoint hk_even (by omega) (by omega)] at hmvt
  have hdiff : (((k + weightModFour k) / 4 + i - 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2 -
      (((k + weightModFour k) / 4 + (i - 1) : ℤ) : ℝ) * Real.pi = Real.pi / 2 := by
    push_cast; ring
  rw [hdiff] at hmvt; rw [div_lt_iff₀ (k_sub_four_m_pi_pos hk_pos hm)]; nlinarith

/-- Each baseline zero $\alpha_{k,m}^{(i)}$ lies at distance strictly greater than
$\pi / (k - 4m\pi)$ to the left of the following sign point $t_{k,m}^{(i)}$. -/
theorem poincareSignPoint_sub_poincareBaselineZero_gt {k m i : ℤ}
    (hk_even : Even k) (hk : 4 ≤ k) (hm : m < 0)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      poincareSignPoint k m i - poincareBaselineZero k m i := by
  have hk_pos : 0 < k := lt_of_lt_of_le (by decide) hk
  have hmvt := poincarePhase_sub_lt (k := k) hm
    (poincareBaselineZero_mem_Icc (m := m) hk_even hi₁ hi₂)
    (poincareSignPoint_mem_Icc (m := m) hk_even (by omega) hi₂)
    (poincareBaselineZero_lt_poincareSignPoint hk_even hk_pos hm.le hi₁ hi₂)
  rw [poincarePhase_poincareSignPoint hk_even (by omega) hi₂,
    poincarePhase_poincareBaselineZero hk_even hi₁ hi₂,
    poincareBaselineTarget_eq_add_pi_div_two hk_even i] at hmvt
  have hdiff : (((k + weightModFour k) / 4 + i : ℤ) : ℝ) * Real.pi -
      ((((k + weightModFour k) / 4 + i - 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2) =
      Real.pi / 2 := by push_cast; ring
  rw [hdiff] at hmvt; rw [div_lt_iff₀ (k_sub_four_m_pi_pos hk_pos hm)]; nlinarith

/-! ### 2. Baseline zero ordering and separation bounds (Section 4.2, Lemmas 8–12) -/

private lemma poincarePhase_diff_one_eq {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 4 ≤ k) (hl : 4 ≤ l) (hm : m < 0) :
    poincarePhase k m (poincareBaselineZero k m 1) -
      poincarePhase k m (poincareBaselineZero l m 1) =
      ((weightModFour k : ℝ) - (weightModFour l : ℝ)) * Real.pi / 4 +
        ((l : ℝ) - (k : ℝ)) / 2 * (poincareBaselineZero l m 1 - Real.pi / 2) := by
  have hqk := rankinQuotient_nonneg hk_even hk
  have hql := rankinQuotient_nonneg hl_even hl
  have hαk := poincarePhase_poincareBaselineZero (m := m) hk_even le_rfl (by omega)
  have hαl := poincarePhase_poincareBaselineZero (m := m) hl_even le_rfl (by omega)
  rw [hαk]
  calc poincareBaselineTarget k 1 - poincarePhase k m (poincareBaselineZero l m 1)
      = (poincareBaselineTarget k 1 - poincareBaselineTarget l 1) +
          (poincarePhase l m (poincareBaselineZero l m 1) -
            poincarePhase k m (poincareBaselineZero l m 1)) := by linarith [hαl]
    _ = ((weightModFour k : ℝ) - (weightModFour l : ℝ)) * Real.pi / 4 +
          ((l : ℝ) - (k : ℝ)) / 2 * (poincareBaselineZero l m 1 - Real.pi / 2) := by
        rw [poincareBaselineTarget_def, poincareBaselineTarget_def,
          poincarePhase_def, poincarePhase_def]
        push_cast; ring

/-- For even weights $50 \le k < l$ with $(r_k, r_l) = (2, 0)$ and negative index $m < 0$, the
first baseline zeros satisfy $\alpha_{l,m}^{(1)} < \alpha_{k,m}^{(1)}$. -/
theorem poincareBaselineZero_lt_of_two_zero {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hmodk : weightModFour k = 2) (hmodl : weightModFour l = 0) (hm : m < 0) :
    poincareBaselineZero l m 1 < poincareBaselineZero k m 1 := by
  have hqk := rankinQuotient_nonneg hk_even (le_trans (by decide) hk)
  have hql := rankinQuotient_nonneg hl_even (by omega)
  have hmem_k := poincareBaselineZero_mem_Icc (m := m) hk_even le_rfl (by omega)
  have hmem_l := poincareBaselineZero_mem_Ioo (m := m) hl_even le_rfl (by omega)
  have hdiff := poincarePhase_diff_one_eq hk_even hl_even (le_trans (by decide) hk) (by omega) hm
  rw [hmodk, hmodl] at hdiff
  have hlk_pos : (0 : ℝ) < (l : ℝ) - (k : ℝ) := by exact_mod_cast sub_pos.mpr hkl
  have hαl_gt : 0 < poincareBaselineZero l m 1 - Real.pi / 2 := sub_pos.mpr hmem_l.1
  have hphase_gt :
      poincarePhase k m (poincareBaselineZero l m 1) <
        poincarePhase k m (poincareBaselineZero k m 1) := by
    push_cast at hdiff; nlinarith [Real.pi_pos]
  by_contra! hle
  have hphase_le :=
    (strictMonoOn_poincarePhase (lt_of_lt_of_le (by decide) hk) hm.le).monotoneOn
      hmem_k (Set.Ioo_subset_Icc_self hmem_l) hle
  linarith

/-- For even weights $50 \le k < l$ with $(r_k, r_l) = (2, 0)$ and negative index $m < 0$, the
first baseline zeros are separated by strictly more than $\pi / (k - 4m\pi)$. -/
theorem poincareBaselineZero_sub_gt_of_two_zero {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hmodk : weightModFour k = 2) (hmodl : weightModFour l = 0) (hm : m < 0) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      poincareBaselineZero k m 1 - poincareBaselineZero l m 1 := by
  have hqk := rankinQuotient_nonneg hk_even (le_trans (by decide) hk)
  have hql := rankinQuotient_nonneg hl_even (by omega)
  have hmem_k := poincareBaselineZero_mem_Icc (m := m) hk_even le_rfl (by omega)
  have hmem_l := poincareBaselineZero_mem_Ioo (m := m) hl_even le_rfl (by omega)
  have hlt := poincareBaselineZero_lt_of_two_zero hk_even hl_even hk hkl hmodk hmodl hm
  have hdiff := poincarePhase_diff_one_eq hk_even hl_even (le_trans (by decide) hk) (by omega) hm
  rw [hmodk, hmodl] at hdiff
  have hlk_pos : (0 : ℝ) < (l : ℝ) - (k : ℝ) := by exact_mod_cast sub_pos.mpr hkl
  have hαl_gt : 0 < poincareBaselineZero l m 1 - Real.pi / 2 := sub_pos.mpr hmem_l.1
  have hphase_gt :
      Real.pi / 2 <
        poincarePhase k m (poincareBaselineZero k m 1) -
          poincarePhase k m (poincareBaselineZero l m 1) := by
    push_cast at hdiff; nlinarith
  have hmvt := poincarePhase_sub_lt (k := k) hm (Set.Ioo_subset_Icc_self hmem_l) hmem_k hlt
  rw [div_lt_iff₀ (k_sub_four_m_pi_pos (lt_of_lt_of_le (by decide) hk) hm)]
  nlinarith

/-- Counterexample refuting the literal display bound $\frac{(l-k)\pi}{2(k - 4m\pi)}$ printed in
the statement of the equal-residue separation lemma (at $k = 50, l = 102, m = -1$, where
$r_{50} = r_{102} = 2$ and $m = -1$ is admissible). -/
theorem not_poincareBaselineZero_sub_gt_typo_lequal :
    ¬ (((102 - 50 : ℝ) * Real.pi / (2 * ((50 : ℝ) - 4 * (-1 : ℝ) * Real.pi)) <
        poincareBaselineZero 50 (-1) 1 - poincareBaselineZero 102 (-1) 1)) := by
  have hpi_lo := pi_gt_d4_rat
  have hpi_hi := pi_lt_d4_rat
  have hq50 := rankinQuotient_nonneg (k := 50) (by decide) (by decide)
  have hq102 := rankinQuotient_nonneg (k := 102) (by decide) (by decide)
  have hmem50 := poincareBaselineZero_mem_Ioo (k := 50) (m := -1) (i := 1)
    (by decide) le_rfl (by omega)
  have hmem102 := poincareBaselineZero_mem_Ioo (k := 102) (m := -1) (i := 1)
    (by decide) le_rfl (by omega)
  have hden_pos : (0 : ℝ) < 2 * ((50 : ℝ) - 4 * (-1 : ℝ) * Real.pi) := by nlinarith
  have hge :
      Real.pi / 6 ≤ (102 - 50 : ℝ) * Real.pi / (2 * ((50 : ℝ) - 4 * (-1 : ℝ) * Real.pi)) := by
    rw [le_div_iff₀ hden_pos]; nlinarith
  linarith [hmem50.2, hmem102.1]

/-- For even weights $50 \le k < l$ with $r_k = r_l$ and $m \le -1$, the first baseline zeros
satisfy $\alpha_{l,m}^{(1)} < \alpha_{k,m}^{(1)}$. -/
theorem poincareBaselineZero_lt_of_weightModFour_eq_one {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hmod : weightModFour k = weightModFour l) (hm : m ≤ -1) :
    poincareBaselineZero l m 1 < poincareBaselineZero k m 1 := by
  have hqk := rankinQuotient_nonneg hk_even (le_trans (by decide) hk)
  exact poincareBaselineZero_lt_of_weightModFour_eq hk_even hl_even hk hkl hmod le_rfl hm
    le_rfl (by omega)

/-- Repaired equal-residue separation bound: for even weights $50 \le k < l$ with $r_k = r_l$
and $m \le -1$, one has
$\alpha_{k,m}^{(1)} - \alpha_{l,m}^{(1)} > \frac{(l - k)\pi}{(l - 4m\pi)(k - 4m\pi)}$. -/
theorem poincareBaselineZero_sub_gt_of_weightModFour_eq {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hmod : weightModFour k = weightModFour l) (hm : m ≤ -1) :
    ((l - k : ℝ) * Real.pi) /
        (((l : ℝ) - 4 * (m : ℝ) * Real.pi) * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) <
      poincareBaselineZero k m 1 - poincareBaselineZero l m 1 := by
  have hm_neg : m < 0 := by omega
  have hqk := rankinQuotient_nonneg hk_even (le_trans (by decide) hk)
  have hql := rankinQuotient_nonneg hl_even (by omega)
  have hmem_k := poincareBaselineZero_mem_Icc (m := m) hk_even le_rfl (by omega)
  have hmem_l := poincareBaselineZero_mem_Icc (m := m) hl_even le_rfl (by omega)
  have hlt := poincareBaselineZero_lt_of_weightModFour_eq_one hk_even hl_even hk hkl hmod hm
  have hdiff := poincarePhase_diff_one_eq hk_even hl_even (le_trans (by decide) hk)
    (by omega) hm_neg
  rw [hmod] at hdiff
  have hαl_lb := poincareBaselineZero_one_gt_linear hl_even (by omega) hm_neg
  have hwl_nonneg : (0 : ℝ) ≤ weightModFour l := by exact_mod_cast weightModFour_nonneg l
  have hdenl_pos := k_sub_four_m_pi_pos (by omega : 0 < l) hm_neg
  have hdenk_pos := k_sub_four_m_pi_pos (by omega : 0 < k) hm_neg
  have hαl_sub :
      Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) < poincareBaselineZero l m 1 - Real.pi / 2 := by
    have hpi_div_pos : 0 < Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) :=
      div_pos Real.pi_pos hdenl_pos
    nlinarith
  have hlk_pos : (0 : ℝ) < (l : ℝ) - (k : ℝ) := by exact_mod_cast sub_pos.mpr hkl
  have hphase_gt :
      ((l - k : ℝ) * Real.pi) / (2 * ((l : ℝ) - 4 * (m : ℝ) * Real.pi)) <
        poincarePhase k m (poincareBaselineZero k m 1) -
          poincarePhase k m (poincareBaselineZero l m 1) := by
    rw [hdiff]
    have hmul := mul_lt_mul_of_pos_left hαl_sub (by linarith : 0 < ((l : ℝ) - (k : ℝ)) / 2)
    have heq :
        ((l : ℝ) - (k : ℝ)) / 2 * (Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi)) =
          ((l - k : ℝ) * Real.pi) / (2 * ((l : ℝ) - 4 * (m : ℝ) * Real.pi)) := by
      rw [div_mul_div_comm, mul_comm (2 : ℝ)]
    linarith
  have hstep := lt_trans hphase_gt (poincarePhase_sub_lt (k := k) hm_neg hmem_l hmem_k hlt)
  rw [div_lt_iff₀ (mul_pos hdenl_pos hdenk_pos)]
  rw [div_lt_iff₀ (by linarith)] at hstep
  nlinarith

/-- Baseline ordering in the $(r_k, r_l) = (0, 2)$ regime below the lower threshold: when
$50 \le k \le (l - 2\lambda_{l,m} - 8)/2$, one has
$\alpha_{l,m}^{(1)} < \alpha_{(l - 2\lambda_{l,m} - 8)/2, m}^{(1)} \le \alpha_{k,m}^{(1)}$. -/
theorem poincareBaselineZero_ordering_zero_two_le {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k)
    (hkle : k ≤ (l - 2 * lambdaShift l m - 8) / 2)
    (hmodk : weightModFour k = 0) (hmodl : weightModFour l = 2) (hm : m ≤ -1) :
    poincareBaselineZero l m 1 < poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 ∧
      poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 ≤
        poincareBaselineZero k m 1 := by
  have hm_neg : m < 0 := by omega
  have hlam : 50 ≤ l / 2 - lambdaShift l m - 4 := by
    rw [← sub_two_mul_lambdaShift_sub_eight_div_two hl_even]; exact le_trans hk hkle
  have hpi_lo := pi_gt_d4_rat
  have hlam_pos : 0 < lambdaShift l m := by
    rw [lambdaShift_eq_lambdaPrime_of_sub_four_ge hlam]
    have hgt := neg_two_mul_pi_sub_four_lt_lambdaPrime l m
    have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    have h2 : (2 : ℝ) < (lambdaPrime l m : ℝ) := by nlinarith
    have h2Z : (2 : ℤ) < lambdaPrime l m := by exact_mod_cast h2
    omega
  have hl50 : 50 ≤ l := by rcases hl_even with ⟨r, rfl⟩; omega
  have hk₁_even := even_sub_two_mul_lambdaShift_sub_eight_div_two (m := m) hl_even
  have hk₁_mod := weightModFour_sub_two_mul_lambdaShift_sub_eight_div_two (m := m) hl_even
  have hqk := rankinQuotient_nonneg hk_even (le_trans (by decide) hk)
  exact ⟨poincareBaselineZero_lt_sub_lambdaShift_sub_four hl_even hl50 hmodl hm_neg hlam,
    poincareBaselineZero_le_of_weightModFour_eq hk_even hk₁_even hk hkle
      (by rw [hmodk, hk₁_mod]) le_rfl hm le_rfl (by omega)⟩

/-- Baseline ordering in the $(r_k, r_l) = (0, 2)$ regime above the upper threshold: when
$(l - 2\lambda_{l,m})/2 \le k$ and $0.06 \le \{-2m\pi\}$, one has
$\alpha_{k,m}^{(1)} \le \alpha_{(l - 2\lambda_{l,m})/2, m}^{(1)} < \alpha_{l,m}^{(1)}$. -/
theorem poincareBaselineZero_ordering_zero_two_ge {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hl : 50 ≤ l)
    (hlek : (l - 2 * lambdaShift l m) / 2 ≤ k) (hmodk : weightModFour k = 0)
    (hmodl : weightModFour l = 2) (hm : m ≤ -1)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    poincareBaselineZero k m 1 ≤ poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1 ∧
      poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1 <
        poincareBaselineZero l m 1 := by
  have hk₀_even := even_sub_two_mul_lambdaShift_div_two (m := m) hl_even
  have hk₀_ge := fifty_two_le_sub_two_mul_lambdaShift_div_two (m := m) hl_even
  have hk₀_mod := weightModFour_sub_two_mul_lambdaShift_div_two (m := m) hl_even
  have hqk₀ := rankinQuotient_nonneg hk₀_even (le_trans (by decide) hk₀_ge)
  exact ⟨poincareBaselineZero_le_of_weightModFour_eq hk₀_even hk_even
      (le_trans (by decide) hk₀_ge) hlek (by rw [hk₀_mod, hmodk]) le_rfl hm le_rfl (by omega),
    poincareBaselineZero_sub_lambdaShift_lt hl_even hl hmodl (by omega) hfract⟩

private lemma counterexample_l10_arith :
    let c1 : ℝ := 1 - (388 / 100000 : ℝ) ^ 2 / 6
    let c2 : ℝ := 1 - (388 / 100000 : ℝ) ^ 2 / 2
    ((754 : ℝ) - 240 * Real.pi * c1) *
        (((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi - 2 / 100) *
          ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi)) ≤
      (4 / 100 : ℝ) * (((56 : ℝ) + 240 * Real.pi * c1) * ((866 : ℝ) + 240 * Real.pi * c2)) := by
  intro c1 c2
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num] using Real.pi_gt_d6
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    simpa [show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num] using Real.pi_lt_d6
  have hc1_lo : (9999974 / 10000000 : ℝ) < c1 := by dsimp [c1]; norm_num
  have hc2_lo : (9999924 / 10000000 : ℝ) < c2 := by dsimp [c2]; norm_num
  have hprod1 : (753980 / 1000 : ℝ) < 240 * Real.pi * c1 := by
    linarith [mul_lt_mul'' hpi_lo hc1_lo (by norm_num) (by norm_num)]
  have hprod2 : (753976 / 1000 : ℝ) < 240 * Real.pi * c2 := by
    linarith [mul_lt_mul'' hpi_lo hc2_lo (by norm_num) (by norm_num)]
  have hfac_ub :
      ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi - 2 / 100) *
          ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi) < (2624320 : ℝ) := by nlinarith
  have hfac_pos :
      0 < ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi - 2 / 100) *
        ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi) := by nlinarith
  have hden_lb :
      (1312140 : ℝ) < ((56 : ℝ) + 240 * Real.pi * c1) * ((866 : ℝ) + 240 * Real.pi * c2) :=
    lt_trans (by norm_num : (1312140 : ℝ) < (80998 / 100 : ℝ) * (161997 / 100))
      (mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num))
  nlinarith

/-- Sharpness witness showing that the standing hypothesis $\{-2m\pi\} \le 0.99$ is necessary for
the lower-threshold separation inequality of Lemma 10: at $l = 866$ ($r_{866} = 2$) and
$m = -60$ (where $\{-2m\pi\} \approx 0.9911 > 0.99$, $\lambda_{866,-60} = 373$, and
$l/2 - \lambda_{866,-60} - 4 = 56 \ge 50$), the separation is strictly smaller than
$\frac{0.04\pi}{(l - 4m\pi - 0.02)(l - 4m\pi)}$. -/
theorem not_poincareBaselineZero_sub_gt_without_fract_hi :
    ¬ ((4 / 100 : ℝ) * Real.pi /
          (((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi - 2 / 100) *
            ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi)) <
        poincareBaselineZero ((866 - 2 * lambdaShift 866 (-60) - 8) / 2) (-60) 1 -
          poincareBaselineZero 866 (-60) 1) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num] using Real.pi_gt_d6
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    simpa [show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num] using Real.pi_lt_d6
  have hfloor : ⌊-2 * ((-60 : ℤ) : ℝ) * Real.pi⌋ = 376 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> nlinarith
  have hlp : lambdaPrime 866 (-60) = 373 := by rw [lambdaPrime_def, hfloor]; norm_num
  have hlam : lambdaShift 866 (-60) = 373 := by rw [lambdaShift_def, hlp]; norm_num
  have hk1_eq : (866 - 2 * lambdaShift 866 (-60) - 8) / 2 = 56 := by rw [hlam]; norm_num
  have hq56 := rankinQuotient_nonneg (k := 56) (by decide) (by decide)
  have hq866 := rankinQuotient_nonneg (k := 866) (by decide) (by decide)
  have hmem56 := poincareBaselineZero_mem_Ioo (k := 56) (m := -60) (i := 1)
    (by decide) le_rfl (by omega)
  have hmem866 := poincareBaselineZero_mem_Ioo (k := 866) (m := -60) (i := 1)
    (by decide) le_rfl (by omega)
  have hlt_order : poincareBaselineZero 866 (-60) 1 < poincareBaselineZero 56 (-60) 1 := by
    rw [← hk1_eq]
    exact poincareBaselineZero_lt_sub_lambdaShift_sub_four (l := 866) (m := -60)
      (by decide) (by decide) (by rw [weightModFour_def]; decide) (by decide) (by rw [hlam]; omega)
  set u := poincareBaselineZero 56 (-60) 1 - Real.pi / 2
  have hu_pos : 0 < u := sub_pos.mpr hmem56.1
  have hu_def : poincareBaselineZero 56 (-60) 1 = u + Real.pi / 2 := by dsimp [u]; ring
  have hphase56 : (28 : ℝ) * u + 120 * Real.pi * Real.sin u = Real.pi / 2 := by
    have h := poincarePhase_poincareBaselineZero (k := 56) (m := -60) (i := 1)
      (by decide) le_rfl (by omega)
    rw [poincarePhase_def, poincareBaselineTarget_def, hu_def, Real.cos_add_pi_div_two] at h
    have hw56 : weightModFour 56 = 0 := by rw [weightModFour_def]; decide
    rw [hw56] at h; push_cast at h; linarith
  have hu_lt_cap : u < (388 / 100000 : ℝ) := by
    by_contra! hge
    have h1 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 388 / 100000)
    have h2 : Real.sin (388 / 100000) ≤ Real.sin u :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [hmem56.1], by linarith [hmem56.2]⟩ hge
    nlinarith
  set c1 : ℝ := 1 - (388 / 100000 : ℝ) ^ 2 / 6
  set c2 : ℝ := 1 - (388 / 100000 : ℝ) ^ 2 / 2
  have hc1 : c1 * u < Real.sin u := by
    have hsin_cube := Real.sin_gt_sub_cube hu_pos
    have hu_sq_lt : u ^ 2 < (388 / 100000 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hu_lt_cap
    dsimp [c1]; nlinarith
  have hD1_pos : 0 < (56 : ℝ) + 240 * Real.pi * c1 := by dsimp [c1]; nlinarith
  have hu_ub : u < Real.pi / ((56 : ℝ) + 240 * Real.pi * c1) := by
    rw [lt_div_iff₀ hD1_pos]; nlinarith
  have hphase_eq :
      poincarePhase 866 (-60) (poincareBaselineZero 56 (-60) 1) -
          poincarePhase 866 (-60) (poincareBaselineZero 866 (-60) 1) =
        (405 : ℝ) * u - Real.pi / 2 := by
    have heq := poincarePhase_lambdaShift_sub_four_sub_eq (l := 866) (m := -60)
      (by decide) (by decide) (by rw [weightModFour_def]; decide) (by decide) (by rw [hlam]; omega)
    rw [hk1_eq, hlam] at heq; rw [heq]; dsimp [u]; norm_num
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (poincarePhase 866 (-60)) _ hlt_order
    (continuous_poincarePhase 866 (-60)).continuousOn
    (fun z _ ↦ hasDerivAt_poincarePhase 866 (-60) z)
  have hdiff_pos : 0 < poincareBaselineZero 56 (-60) 1 - poincareBaselineZero 866 (-60) 1 :=
    sub_pos.mpr hlt_order
  rw [eq_div_iff hdiff_pos.ne'] at hξ
  have hsinξ_ge : c2 ≤ Real.sin ξ := by
    have hcos_eq : Real.sin ξ = Real.cos (ξ - Real.pi / 2) := by
      have heq : ξ = ξ - Real.pi / 2 + Real.pi / 2 := by ring
      nth_rw 1 [heq]; exact Real.sin_add_pi_div_two _
    rw [hcos_eq]
    have hcos_lb := Real.one_sub_sq_div_two_le_cos (x := ξ - Real.pi / 2)
    have hsq : (ξ - Real.pi / 2) ^ 2 < (388 / 100000 : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith [hξ_mem.1, hmem866.1]) (by dsimp [u] at hu_lt_cap; linarith [hξ_mem.2])
    dsimp [c2]; nlinarith
  have hslope_ge :
      ((866 : ℝ) + 240 * Real.pi * c2) / 2 ≤
        ((866 : ℤ) : ℝ) / 2 - 2 * ((-60 : ℤ) : ℝ) * Real.pi * Real.sin ξ := by
    have h1 := mul_le_mul_of_nonneg_left hsinξ_ge (by positivity : (0 : ℝ) ≤ 120 * Real.pi)
    have hnorm : ((866 : ℤ) : ℝ) / 2 - 2 * ((-60 : ℤ) : ℝ) * Real.pi * Real.sin ξ =
        433 + 120 * Real.pi * Real.sin ξ := by push_cast; ring
    have hnorm2 : ((866 : ℝ) + 240 * Real.pi * c2) / 2 = 433 + 120 * Real.pi * c2 := by ring
    rw [hnorm, hnorm2]
    linarith
  have hD2_pos : 0 < (866 : ℝ) + 240 * Real.pi * c2 := by dsimp [c2]; nlinarith
  have hdiff_ub :
      poincareBaselineZero 56 (-60) 1 - poincareBaselineZero 866 (-60) 1 <
        Real.pi * ((754 : ℝ) - 240 * Real.pi * c1) /
          (((56 : ℝ) + 240 * Real.pi * c1) * ((866 : ℝ) + 240 * Real.pi * c2)) := by
    have hleft :
        ((866 : ℝ) + 240 * Real.pi * c2) / 2 *
            (poincareBaselineZero 56 (-60) 1 - poincareBaselineZero 866 (-60) 1) ≤
          (405 : ℝ) * u - Real.pi / 2 := by
      rw [← hphase_eq, ← hξ]; exact mul_le_mul_of_nonneg_right hslope_ge hdiff_pos.le
    have h1 :
        ((866 : ℝ) + 240 * Real.pi * c2) / 2 *
            (poincareBaselineZero 56 (-60) 1 - poincareBaselineZero 866 (-60) 1) <
          (405 : ℝ) * (Real.pi / ((56 : ℝ) + 240 * Real.pi * c1)) - Real.pi / 2 := by nlinarith
    have h2 :
        (405 : ℝ) * (Real.pi / ((56 : ℝ) + 240 * Real.pi * c1)) - Real.pi / 2 =
          Real.pi * ((754 : ℝ) - 240 * Real.pi * c1) / (2 * ((56 : ℝ) + 240 * Real.pi * c1)) := by
      rw [eq_div_iff (by linarith)]
      linear_combination 810 * div_mul_cancel₀ Real.pi hD1_pos.ne'
    rw [h2, lt_div_iff₀ (by linarith)] at h1
    rw [lt_div_iff₀ (mul_pos hD1_pos hD2_pos)]
    have hmul_eq :
        ((866 : ℝ) + 240 * Real.pi * c2) / 2 *
            (poincareBaselineZero 56 (-60) 1 - poincareBaselineZero 866 (-60) 1) *
            (2 * ((56 : ℝ) + 240 * Real.pi * c1)) =
          (poincareBaselineZero 56 (-60) 1 - poincareBaselineZero 866 (-60) 1) *
            (((56 : ℝ) + 240 * Real.pi * c1) * ((866 : ℝ) + 240 * Real.pi * c2)) := by ring
    exact hmul_eq ▸ h1
  rw [hk1_eq]
  have hden_rhs_pos :
      0 < ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi - 2 / 100) *
        ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi) := by nlinarith
  suffices hcmp :
      Real.pi * ((754 : ℝ) - 240 * Real.pi * c1) /
          (((56 : ℝ) + 240 * Real.pi * c1) * ((866 : ℝ) + 240 * Real.pi * c2)) ≤
        (4 / 100 : ℝ) * Real.pi /
          (((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi - 2 / 100) *
            ((866 : ℝ) - 4 * (-60 : ℝ) * Real.pi)) by linarith
  rw [div_le_div_iff₀ (mul_pos hD1_pos hD2_pos) hden_rhs_pos]
  linarith [mul_le_mul_of_nonneg_left counterexample_l10_arith Real.pi_pos.le]

/-- Lemma 10: for even $l \ge 50$ with $r_l = 2$, $m \le -1$,
$\{-2m\pi\} \le 0.99$, and $50 \le l/2 - \lambda_{l,m} - 4$, one has
$\alpha_{(l - 2\lambda_{l,m} - 8)/2, m}^{(1)} - \alpha_{l,m}^{(1)} >
\frac{0.04\pi}{(l - 4m\pi - 0.02)(l - 4m\pi)}$. -/
theorem poincareBaselineZero_sub_lambdaShift_sub_four_sub_gt {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m ≤ -1)
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100)
    (hlam : 50 ≤ l / 2 - lambdaShift l m - 4) :
    (4 / 100 : ℝ) * Real.pi /
        (((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100) * ((l : ℝ) - 4 * (m : ℝ) * Real.pi)) <
      poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 -
        poincareBaselineZero l m 1 := by
  have hm_neg : m < 0 := by omega
  set k₁ := (l - 2 * lambdaShift l m - 8) / 2
  have hk₁_even := even_sub_two_mul_lambdaShift_sub_eight_div_two (m := m) hl_even
  have hk₁_ge : 50 ≤ k₁ := by
    dsimp [k₁]; rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]; exact hlam
  have hql := rankinQuotient_nonneg hl_even (le_trans (by decide) hl)
  have hqk₁ := rankinQuotient_nonneg hk₁_even (le_trans (by decide) hk₁_ge)
  have hmem_l := poincareBaselineZero_mem_Icc (m := m) hl_even le_rfl (by omega)
  have hmem_k₁ := poincareBaselineZero_mem_Icc (m := m) hk₁_even le_rfl (by omega)
  have hlt := poincareBaselineZero_lt_sub_lambdaShift_sub_four hl_even hl hmod hm_neg hlam
  have hphase := poincarePhase_lambdaShift_sub_four_sub_gt hl_even hl hmod hm_neg hlam
  have hlam_ge : -2 * (m : ℝ) * Real.pi - 4 + (1 / 100 : ℝ) ≤ (lambdaShift l m : ℝ) := by
    rw [lambdaShift_eq_lambdaPrime_of_sub_four_ge hlam]
    exact le_lambdaPrime_of_fract_le hfract_hi
  have hl_R : (50 : ℝ) ≤ l := by exact_mod_cast hl
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hden_lam_pos :
      0 < (l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi := by
    have hk₁_two : 2 * k₁ = l - 2 * lambdaShift l m - 8 := by
      dsimp [k₁]; rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
      rcases hl_even with ⟨r, rfl⟩; omega
    have hk₁_R : (2 : ℝ) * (k₁ : ℝ) = (l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 := by
      exact_mod_cast hk₁_two
    have hk₁_50 : (50 : ℝ) ≤ k₁ := by exact_mod_cast hk₁_ge
    nlinarith [Real.pi_pos]
  have hden_sub_pos : 0 < (l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100 := by nlinarith [Real.pi_pos]
  have hden_l_pos : 0 < (l : ℝ) - 4 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  have hquot_ge :
      1 + (4 / 100 : ℝ) / ((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100) ≤
        ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) /
          ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi) := by
    have h1 :
        1 + (4 / 100 : ℝ) / ((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100) =
          ((l : ℝ) - 4 * (m : ℝ) * Real.pi + 2 / 100) /
            ((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100) := by
      rw [eq_div_iff hden_sub_pos.ne']
      linear_combination div_mul_cancel₀ (4 / 100 : ℝ) hden_sub_pos.ne'
    rw [h1, div_le_div_iff₀ hden_sub_pos hden_lam_pos]; push_cast; nlinarith
  have hphase_lb :
      (2 / 100 : ℝ) * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100) <
        poincarePhase l m (poincareBaselineZero k₁ m 1) -
          poincarePhase l m (poincareBaselineZero l m 1) := by
    have hstep :
        (2 / 100 : ℝ) * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100) ≤
          ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) / 4 *
              (2 * Real.pi / ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi)) -
            Real.pi / 2 := by
      have heq :
          ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) / 4 *
              (2 * Real.pi / ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi)) -
            Real.pi / 2 =
            (Real.pi / 2) *
              (((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) /
                ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi) - 1) := by ring
      have hsimp :
          (Real.pi / 2) * ((4 / 100 : ℝ) / ((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100)) =
            (2 / 100 : ℝ) * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100) := by ring
      rw [heq]; nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt hstep hphase
  have hcomb := lt_trans hphase_lb (poincarePhase_sub_lt (k := l) hm_neg hmem_l hmem_k₁ hlt)
  rw [div_lt_iff₀ (mul_pos hden_sub_pos hden_l_pos)]
  rw [div_lt_iff₀ hden_sub_pos] at hcomb
  nlinarith

/-- Simplified quadratic-denominator consequence of Lemma 10:
$\frac{0.04\pi}{(l - 4m\pi)^2} <
\alpha_{(l - 2\lambda_{l,m} - 8)/2, m}^{(1)} - \alpha_{l,m}^{(1)}$. -/
theorem poincareBaselineZero_sub_lambdaShift_sub_four_sub_gt_sq {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m ≤ -1)
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100)
    (hlam : 50 ≤ l / 2 - lambdaShift l m - 4) :
    (4 / 100 : ℝ) * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) ^ 2 <
      poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 -
        poincareBaselineZero l m 1 := by
  have hl_R : (50 : ℝ) ≤ l := by exact_mod_cast hl
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hden_sub_pos : 0 < (l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100 := by nlinarith [Real.pi_pos]
  have hden_l_pos : 0 < (l : ℝ) - 4 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  have hle :
      (4 / 100 : ℝ) * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) ^ 2 ≤
        (4 / 100 : ℝ) * Real.pi /
          (((l : ℝ) - 4 * (m : ℝ) * Real.pi - 2 / 100) * ((l : ℝ) - 4 * (m : ℝ) * Real.pi)) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hden_sub_pos hden_l_pos) (by nlinarith)
  exact lt_of_le_of_lt hle
    (poincareBaselineZero_sub_lambdaShift_sub_four_sub_gt hl_even hl hmod hm hfract_hi hlam)

/-- Sharpness witness showing that the standing hypothesis $0.06 \le \{-2m\pi\}$ is necessary for
the upper-threshold separation inequality of Lemma 11: at $l = 185370$ ($r_l = 2$) and
$m = -14743$ (where $\{-2m\pi\} \approx 0.000984 < 0.06$, $\lambda_{l,m} = 92633$, and
$l/2 - \lambda_{l,m} = 52 \ge 50$), the separation is strictly smaller than
$\frac{0.02\pi}{(l - 4m\pi)(l - 4m\pi + 8)}$. -/
theorem not_poincareBaselineZero_sub_lambdaShift_gt_without_fract_lo :
    ¬ ((2 / 100 : ℝ) * Real.pi /
          (((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) *
            ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi + 8)) <
        poincareBaselineZero 185370 (-14743) 1 -
          poincareBaselineZero ((185370 - 2 * lambdaShift 185370 (-14743)) / 2) (-14743) 1) := by
  have hpi_lo : (3141592653 / 1000000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3141592654 / 1000000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hfloor : ⌊-2 * ((-14743 : ℤ) : ℝ) * Real.pi⌋ = 92633 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> nlinarith
  have hlp : lambdaPrime 185370 (-14743) = 92633 := by rw [lambdaPrime_def, hfloor]; norm_num
  have hlam : lambdaShift 185370 (-14743) = 92633 := by rw [lambdaShift_def, hlp]; norm_num
  have hk0_eq : (185370 - 2 * lambdaShift 185370 (-14743)) / 2 = 52 := by rw [hlam]; norm_num
  rw [hk0_eq]
  have hq52 := rankinQuotient_nonneg (k := 52) (by decide) (by decide)
  have hql := rankinQuotient_nonneg (k := 185370) (by decide) (by decide)
  have hmem52 := poincareBaselineZero_mem_Icc (k := 52) (m := -14743) (i := 1)
    (by decide) le_rfl (by omega)
  have hmeml := poincareBaselineZero_mem_Icc (k := 185370) (m := -14743) (i := 1)
    (by decide) le_rfl (by omega)
  have hD_pos : (0 : ℝ) < (185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi := by nlinarith
  have hD8_pos : (0 : ℝ) < (185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi + 8 := by nlinarith
  by_cases hle_ord :
      poincareBaselineZero 185370 (-14743) 1 ≤ poincareBaselineZero 52 (-14743) 1
  · have hpos :
        0 < (2 / 100 : ℝ) * Real.pi /
          (((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) *
            ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi + 8)) :=
      div_pos (by positivity) (mul_pos hD_pos hD8_pos)
    linarith
  · push Not at hle_ord
    have hphase_eq := poincarePhase_sub_poincarePhase_lambdaShift_eq (l := 185370) (m := -14743)
      (by decide) (by decide) (by rw [weightModFour_def]; decide) (by decide)
    rw [hk0_eq, hlam] at hphase_eq
    have hαl_lb := poincareBaselineZero_one_gt_linear (k := 185370) (m := -14743)
      (by decide) (by decide) (by decide)
    have hwl : weightModFour 185370 = 2 := by rw [weightModFour_def]; decide
    rw [hwl] at hαl_lb
    have hαl_sub :
        2 * Real.pi / ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) <
          poincareBaselineZero 185370 (-14743) 1 - Real.pi / 2 := by
      push_cast at hαl_lb
      have heq :
          Real.pi / ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) * ((2 : ℝ) / 2 + 1) =
            2 * Real.pi / ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) := by ring
      linarith
    have hphase_ub :
        poincarePhase 52 (-14743) (poincareBaselineZero 185370 (-14743) 1) -
            poincarePhase 52 (-14743) (poincareBaselineZero 52 (-14743) 1) <
          Real.pi * (29486 * Real.pi - 92633) /
            ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) := by
      rw [hphase_eq]
      have hcoeff : ((185370 + 2 * 92633 : ℤ) : ℝ) / 4 = (370636 : ℝ) / 4 := by norm_num
      rw [hcoeff]
      have h2 :
          Real.pi / 2 -
              (370636 : ℝ) / 4 * (2 * Real.pi / ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi)) =
            Real.pi * (29486 * Real.pi - 92633) /
              ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) := by
        rw [eq_div_iff hD_pos.ne']
        linear_combination -(370636 / 4 : ℝ) * div_mul_cancel₀ (2 * Real.pi) hD_pos.ne'
      nlinarith
    have hphase_lb := le_poincarePhase_sub (k := 52) (m := -14743) (by decide)
      hmem52 hmeml hle_ord.le
    have hsqrt3_gt := sqrt_three_gt_173
    have hslope_gt :
        (52 : ℝ) / 2 + (173 / 100 : ℝ) * 14743 * Real.pi <
          ((52 : ℤ) : ℝ) / 2 - Real.sqrt 3 * ((-14743 : ℤ) : ℝ) * Real.pi := by
      push_cast; nlinarith
    have hstep :
        ((52 : ℝ) / 2 + (173 / 100 : ℝ) * 14743 * Real.pi) *
            (poincareBaselineZero 185370 (-14743) 1 - poincareBaselineZero 52 (-14743) 1) <
          Real.pi * (29486 * Real.pi - 92633) /
            ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) := by
      have h1 := mul_lt_mul_of_pos_right hslope_gt (sub_pos.mpr hle_ord)
      linarith
    intro hcontra
    have hS_pos : (0 : ℝ) < (52 : ℝ) / 2 + (173 / 100 : ℝ) * 14743 * Real.pi := by nlinarith
    have hcomb := lt_trans (mul_lt_mul_of_pos_left hcontra hS_pos) hstep
    have hleft_eq :
        ((52 : ℝ) / 2 + (173 / 100 : ℝ) * 14743 * Real.pi) *
            ((2 / 100 : ℝ) * Real.pi /
              (((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) *
                ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi + 8))) =
          Real.pi * ((2 / 100 : ℝ) * ((52 : ℝ) / 2 + (173 / 100 : ℝ) * 14743 * Real.pi)) /
            (((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi) *
              ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi + 8)) := by ring
    rw [hleft_eq, div_lt_div_iff₀ (mul_pos hD_pos hD8_pos) hD_pos] at hcomb
    have hcancel :
        (2 / 100 : ℝ) * ((52 : ℝ) / 2 + (173 / 100 : ℝ) * 14743 * Real.pi) <
          (29486 * Real.pi - 92633) * ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi + 8) := by
      have hrew :
          (Real.pi * ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi)) *
              ((2 / 100 : ℝ) * ((52 : ℝ) / 2 + (173 / 100 : ℝ) * 14743 * Real.pi)) <
            (Real.pi * ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi)) *
              ((29486 * Real.pi - 92633) *
                ((185370 : ℝ) - 4 * (-14743 : ℝ) * Real.pi + 8)) := by linarith
      exact lt_of_mul_lt_mul_left hrew (mul_pos Real.pi_pos hD_pos).le
    have hfr_ub : 29486 * Real.pi - 92633 < (11 / 10000 : ℝ) := by nlinarith
    nlinarith

/-- Stronger form of Lemma 11 (derived in its proof and used in Corollary 4): for even $l \ge 50$
with $r_l = 2$, $m \le -1$, and $0.06 \le \{-2m\pi\}$, one has
$\alpha_{l,m}^{(1)} - \alpha_{(l - 2\lambda_{l,m})/2, m}^{(1)} >
\frac{0.04\pi}{(l - 4m\pi)(l - 4m\pi + 8)}$. -/
theorem poincareBaselineZero_sub_poincareBaselineZero_lambdaShift_gt_four_hundredths {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m ≤ -1)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    (4 / 100 : ℝ) * Real.pi /
        (((l : ℝ) - 4 * (m : ℝ) * Real.pi) * ((l : ℝ) - 4 * (m : ℝ) * Real.pi + 8)) <
      poincareBaselineZero l m 1 -
        poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1 := by
  have hm_neg : m < 0 := by omega
  set k₀ := (l - 2 * lambdaShift l m) / 2
  have hk₀_even := even_sub_two_mul_lambdaShift_div_two (m := m) hl_even
  have hk₀_ge := fifty_two_le_sub_two_mul_lambdaShift_div_two (m := m) hl_even
  have hql := rankinQuotient_nonneg hl_even (le_trans (by decide) hl)
  have hqk₀ := rankinQuotient_nonneg hk₀_even (le_trans (by decide) hk₀_ge)
  have hmem_l := poincareBaselineZero_mem_Icc (m := m) hl_even le_rfl (by omega)
  have hmem_k₀ := poincareBaselineZero_mem_Icc (m := m) hk₀_even le_rfl (by omega)
  have hlt := poincareBaselineZero_sub_lambdaShift_lt hl_even hl hmod hm_neg hfract
  have hmvt := poincarePhase_sub_lt (k := k₀) hm_neg hmem_k₀ hmem_l hlt
  set D := (l : ℝ) - 4 * (m : ℝ) * Real.pi *
    (1 - (1 / 2 : ℝ) * (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2)
  have hε_pos := neg_mul_pi_mul_sq_pos hl hm_neg
  have hε_lt := neg_mul_pi_mul_sq_lt_five_hundredths hl hm_neg
  have hD_eq :
      D = (l : ℝ) - 4 * (m : ℝ) * Real.pi -
        2 * (-(m : ℝ) * Real.pi *
          (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2) := by
    dsimp [D]; ring
  have hl_R : (50 : ℝ) ≤ l := by exact_mod_cast hl
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hD_pos : 0 < D := by nlinarith [Real.pi_pos]
  have hD_lt : D < (l : ℝ) - 4 * (m : ℝ) * Real.pi := by linarith
  have hden_l_pos : 0 < (l : ℝ) - 4 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  have hden_l8_pos : 0 < (l : ℝ) - 4 * (m : ℝ) * Real.pi + 8 := by nlinarith [Real.pi_pos]
  by_cases h52 : 52 ≤ l / 2 - lambdaPrime l m
  · have hphase := poincarePhase_sub_poincarePhase_lambdaShift_gt_one_hundredth
      hl_even hl hmod hm_neg hfract
    have hphase_gt :
        (1 / 100 : ℝ) * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) <
          poincarePhase k₀ m (poincareBaselineZero l m 1) -
            poincarePhase k₀ m (poincareBaselineZero k₀ m 1) :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) hD_pos hD_lt.le) hphase
    have hlam_eq : lambdaShift l m = lambdaPrime l m := by rw [lambdaShift_def]; split_ifs; rfl
    have hk₀_two : 2 * k₀ = l - 2 * lambdaShift l m := by
      dsimp [k₀]; rw [sub_two_mul_lambdaShift_div_two hl_even]; rcases hl_even with ⟨r, rfl⟩; omega
    have hk₀_R : (2 : ℝ) * (k₀ : ℝ) = (l : ℝ) - 2 * (lambdaShift l m : ℝ) := by
      exact_mod_cast hk₀_two
    have hlam_gt : -2 * (m : ℝ) * Real.pi - 4 < (lambdaShift l m : ℝ) := by
      rw [hlam_eq]; exact neg_two_mul_pi_sub_four_lt_lambdaPrime l m
    have hslope_le :
        (k₀ : ℝ) / 2 - 2 * (m : ℝ) * Real.pi ≤ ((l : ℝ) - 4 * (m : ℝ) * Real.pi + 8) / 4 := by
      linarith
    have hcomb :
        (1 / 100 : ℝ) * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) <
          ((l : ℝ) - 4 * (m : ℝ) * Real.pi + 8) / 4 *
            (poincareBaselineZero l m 1 - poincareBaselineZero k₀ m 1) := by
      linarith [mul_le_mul_of_nonneg_right hslope_le (sub_pos.mpr hlt).le]
    rw [div_lt_iff₀ (mul_pos hden_l_pos hden_l8_pos)]
    rw [div_lt_iff₀ hden_l_pos] at hcomb; nlinarith
  · have hlt52 : l / 2 - lambdaPrime l m < 52 := lt_of_not_ge h52
    have hlam_eq := lambdaShift_eq_sub_fifty_two_of_lt hlt52
    have hk₀_52 : k₀ = 52 := by
      dsimp [k₀]; rw [sub_two_mul_lambdaShift_div_two hl_even, hlam_eq]; omega
    have hk₀_52R : (k₀ : ℝ) = 52 := by exact_mod_cast hk₀_52
    have hphase_big :
        2 * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) <
          poincarePhase k₀ m (poincareBaselineZero l m 1) -
            poincarePhase k₀ m (poincareBaselineZero k₀ m 1) := by
      by_cases hl54 : 54 ≤ l
      · have hgt := poincarePhase_sub_poincarePhase_lambdaShift_gt hl_even hl54 hmod hm_neg
        have hlam_le_R : (lambdaShift l m : ℝ) ≤ (lambdaPrime l m : ℝ) - 4 := by
          have h1 := lambdaShift_le_lambdaPrime_sub_four_of_lt hlt52; exact_mod_cast h1
        have hlp_le := lambdaPrime_le_sub_one_hundredth hl hm_neg hfract
        have hnum_le : ((l + 2 * lambdaShift l m : ℤ) : ℝ) ≤ D - 8 := by
          push_cast; dsimp [D]; linarith
        have hstep :
            4 * Real.pi / D ≤
              Real.pi / 2 - ((l + 2 * lambdaShift l m : ℤ) : ℝ) / 4 * (2 * Real.pi / D) := by
          have heq : Real.pi / 2 - (D - 8) / 4 * (2 * Real.pi / D) = 4 * Real.pi / D := by
            field_simp [hD_pos.ne']; ring
          rw [← heq]; nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hD_pos.le]
        have h2le4 : 2 * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) ≤ 4 * Real.pi / D :=
          le_trans (div_le_div_of_nonneg_left (by positivity) hD_pos hD_lt.le)
            (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hD_pos.le)
        exact lt_of_le_of_lt (le_trans h2le4 hstep) hgt
      · have hl_eq : l = 50 := by rw [weightModFour_def] at hmod; omega
        rw [poincarePhase_sub_poincarePhase_lambdaShift_eq hl_even hl hmod hm_neg]
        have hcoeff_nonpos : ((l + 2 * lambdaShift l m : ℤ) : ℝ) ≤ 0 := by
          rw [hlam_eq, hl_eq]; norm_num
        have hα_pos : 0 < poincareBaselineZero l m 1 - Real.pi / 2 :=
          sub_pos.mpr (poincareBaselineZero_mem_Ioo (m := m) hl_even le_rfl (by omega)).1
        have hsmall : 2 * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) < Real.pi / 2 := by
          rw [div_lt_iff₀ hden_l_pos]
          have hgt4 : (4 : ℝ) < (l : ℝ) - 4 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
          nlinarith [Real.pi_pos]
        nlinarith
    have hcomb :
        2 * Real.pi / ((l : ℝ) - 4 * (m : ℝ) * Real.pi) <
          (26 - 2 * (m : ℝ) * Real.pi) *
            (poincareBaselineZero l m 1 - poincareBaselineZero k₀ m 1) := by
      have h1 := lt_trans hphase_big hmvt; rw [hk₀_52R] at h1; linarith
    have hden52_pos : 0 < (26 : ℝ) - 2 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
    have hdiv :
        2 * Real.pi / (((l : ℝ) - 4 * (m : ℝ) * Real.pi) * (26 - 2 * (m : ℝ) * Real.pi)) <
          poincareBaselineZero l m 1 - poincareBaselineZero k₀ m 1 := by
      rw [div_lt_iff₀ (mul_pos hden_l_pos hden52_pos)]
      rw [div_lt_iff₀ hden_l_pos] at hcomb; nlinarith
    have hle_rhs :
        (4 / 100 : ℝ) * Real.pi /
            (((l : ℝ) - 4 * (m : ℝ) * Real.pi) * ((l : ℝ) - 4 * (m : ℝ) * Real.pi + 8)) ≤
          2 * Real.pi / (((l : ℝ) - 4 * (m : ℝ) * Real.pi) * (26 - 2 * (m : ℝ) * Real.pi)) := by
      rw [div_le_div_iff₀ (mul_pos hden_l_pos hden_l8_pos) (mul_pos hden_l_pos hden52_pos)]
      have hcmp :
          (4 / 100 : ℝ) * (26 - 2 * (m : ℝ) * Real.pi) ≤
            2 * ((l : ℝ) - 4 * (m : ℝ) * Real.pi + 8) := by nlinarith [Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left hcmp (mul_pos Real.pi_pos hden_l_pos).le]
    exact lt_of_le_of_lt hle_rhs hdiv

/-- Stated form of Lemma 11: for even $l \ge 50$ with $r_l = 2$, $m \le -1$, and
$0.06 \le \{-2m\pi\}$, one has
$\alpha_{l,m}^{(1)} - \alpha_{(l - 2\lambda_{l,m})/2, m}^{(1)} >
\frac{0.02\pi}{(l - 4m\pi)(l - 4m\pi + 8)}$. -/
theorem poincareBaselineZero_sub_poincareBaselineZero_lambdaShift_gt {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m ≤ -1)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    (2 / 100 : ℝ) * Real.pi /
        (((l : ℝ) - 4 * (m : ℝ) * Real.pi) * ((l : ℝ) - 4 * (m : ℝ) * Real.pi + 8)) <
      poincareBaselineZero l m 1 -
        poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1 := by
  have hl_R : (50 : ℝ) ≤ l := by exact_mod_cast hl
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hden_pos :
      0 < ((l : ℝ) - 4 * (m : ℝ) * Real.pi) * ((l : ℝ) - 4 * (m : ℝ) * Real.pi + 8) :=
    mul_pos (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hden_pos.le)
    (poincareBaselineZero_sub_poincareBaselineZero_lambdaShift_gt_four_hundredths
      hl_even hl hmod hm hfract)

/-- Strict baseline separation between the second baseline zero of weight $k$ and the first
baseline zero of weight $l > k$: for even $50 \le k < l$ and $m \le -1$, one has
$\alpha_{k,m}^{(2)} - \alpha_{l,m}^{(1)} > \frac{\pi}{k - 4m\pi}$. -/
theorem poincareBaselineZero_two_sub_one_gt {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l) (hm : m ≤ -1) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      poincareBaselineZero k m 2 - poincareBaselineZero l m 1 := by
  have hm_neg : m < 0 := by omega
  have hqk : 3 ≤ rankinQuotient k := by
    have hsum := twelve_mul_rankinQuotient_add_rankinRemainder k
    have hrem := rankinRemainder_le_fourteen k; omega
  have hql := rankinQuotient_nonneg hl_even (by omega)
  have hmem_k := poincareBaselineZero_mem_Icc (m := m) hk_even (by decide : (1 : ℤ) ≤ 2) (by omega)
  have hmem_l := poincareBaselineZero_mem_Ioo (m := m) hl_even le_rfl (by omega)
  have hαk := poincarePhase_poincareBaselineZero (m := m) hk_even
    (by decide : (1 : ℤ) ≤ 2) (by omega)
  have hαl := poincarePhase_poincareBaselineZero (m := m) hl_even le_rfl (by omega)
  have hwk_nonneg : (0 : ℝ) ≤ weightModFour k := by exact_mod_cast weightModFour_nonneg k
  have hwl_le : (weightModFour l : ℝ) ≤ 2 := by exact_mod_cast weightModFour_le_two hl_even
  have hlk_pos : (0 : ℝ) < (l : ℝ) - (k : ℝ) := by exact_mod_cast sub_pos.mpr hkl
  have hαl_gt : 0 < poincareBaselineZero l m 1 - Real.pi / 2 := sub_pos.mpr hmem_l.1
  have hphase_eq :
      poincarePhase k m (poincareBaselineZero k m 2) -
          poincarePhase k m (poincareBaselineZero l m 1) =
        Real.pi + ((weightModFour k : ℝ) - (weightModFour l : ℝ)) * Real.pi / 4 +
          ((l : ℝ) - (k : ℝ)) / 2 * (poincareBaselineZero l m 1 - Real.pi / 2) := by
    rw [hαk]
    calc poincareBaselineTarget k 2 - poincarePhase k m (poincareBaselineZero l m 1)
        = (poincareBaselineTarget k 2 - poincareBaselineTarget l 1) +
            (poincarePhase l m (poincareBaselineZero l m 1) -
              poincarePhase k m (poincareBaselineZero l m 1)) := by linarith [hαl]
      _ = Real.pi + ((weightModFour k : ℝ) - (weightModFour l : ℝ)) * Real.pi / 4 +
            ((l : ℝ) - (k : ℝ)) / 2 * (poincareBaselineZero l m 1 - Real.pi / 2) := by
          rw [poincareBaselineTarget_def, poincareBaselineTarget_def,
            poincarePhase_def, poincarePhase_def]; push_cast; ring
  have hphase_gt :
      Real.pi / 2 <
        poincarePhase k m (poincareBaselineZero k m 2) -
          poincarePhase k m (poincareBaselineZero l m 1) := by
    rw [hphase_eq]; nlinarith [Real.pi_pos]
  have hlt : poincareBaselineZero l m 1 < poincareBaselineZero k m 2 := by
    by_contra! hle
    have hphase_le :=
      (strictMonoOn_poincarePhase (lt_of_lt_of_le (by decide) hk) hm_neg.le).monotoneOn
        hmem_k (Set.Ioo_subset_Icc_self hmem_l) hle
    linarith [Real.pi_pos]
  have hmvt := poincarePhase_sub_lt (k := k) hm_neg (Set.Ioo_subset_Icc_self hmem_l) hmem_k hlt
  rw [div_lt_iff₀ (k_sub_four_m_pi_pos (lt_of_lt_of_le (by decide) hk) hm_neg)]
  nlinarith

/-- Non-strict baseline separation between the second baseline zero of weight $k$ and the first
baseline zero of weight $l > k$ (Lemma 12):
$\alpha_{k,m}^{(2)} - \alpha_{l,m}^{(1)} \ge \frac{\pi}{k - 4m\pi}$. -/
theorem poincareBaselineZero_two_sub_one_ge {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l) (hm : m ≤ -1) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) ≤
      poincareBaselineZero k m 2 - poincareBaselineZero l m 1 :=
  (poincareBaselineZero_two_sub_one_gt hk_even hl_even hk hkl hm).le

/-! ### 3. Explicit displacement envelopes and tail-dominance inequalities (Lemmas 6–7) -/

/-- The explicit displacement envelope
$\gamma_{k,m,1} = \frac{0.001\pi e^{0.87m\pi}}{k(k - 2\sqrt{3}m\pi)}$
for the first zero $\tilde\alpha_{k,m}^{(1)}$ in Lemma 6. -/
noncomputable def dispBoundOne (k m : ℤ) : ℝ :=
  (1 / 1000 : ℝ) * Real.pi * Real.exp ((87 / 100 : ℝ) * (m : ℝ) * Real.pi) /
    ((k : ℝ) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi))

theorem dispBoundOne_def (k m : ℤ) :
    dispBoundOne k m =
      (1 / 1000 : ℝ) * Real.pi * Real.exp ((87 / 100 : ℝ) * (m : ℝ) * Real.pi) /
        ((k : ℝ) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi)) := by rfl

/-- The explicit displacement envelope
$\gamma_{k,m,2} = \frac{0.1\pi}{k - 2\sqrt{3}m\pi}$
for the second zero $\tilde\alpha_{k,m}^{(2)}$ in Lemma 7. -/
noncomputable def dispBoundTwo (k m : ℤ) : ℝ :=
  (1 / 10 : ℝ) * Real.pi / ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi)

theorem dispBoundTwo_def (k m : ℤ) :
    dispBoundTwo k m =
      (1 / 10 : ℝ) * Real.pi / ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) := by rfl

/-- Strict positivity of `dispBoundOne k m` for $k \ge 50$ and $m \le -1$. -/
theorem dispBoundOne_pos {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) : 0 < dispBoundOne k m := by
  rw [dispBoundOne_def]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 50) hk
  exact div_pos (by positivity) (mul_pos hk_pos (k_sub_two_sqrt3_pos hk hm))

/-- Strict positivity of `dispBoundTwo k m` for $k \ge 50$ and $m \le -1$. -/
theorem dispBoundTwo_pos {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) : 0 < dispBoundTwo k m := by
  rw [dispBoundTwo_def]
  exact div_pos (by positivity) (k_sub_two_sqrt3_pos hk hm)

/-- Exact cancellation identity
$\frac{3\gamma_{k,m,1}}{\pi}(k - 2\sqrt{3}m\pi) = \frac{0.003 e^{0.87m\pi}}{k}$. -/
theorem three_mul_dispBoundOne_div_pi_mul {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) :
    (3 * dispBoundOne k m / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) =
      (3 / 1000 : ℝ) * Real.exp ((87 / 100 : ℝ) * (m : ℝ) * Real.pi) / (k : ℝ) := by
  rw [dispBoundOne_def]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 50) hk
  have hden_pos := k_sub_two_sqrt3_pos hk hm
  have hpi_pos := Real.pi_pos
  simp only [mul_div_assoc', div_div, div_mul_eq_mul_div]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Exact cancellation identity
$\frac{3\gamma_{k,m,2}}{\pi}(k - 2\sqrt{3}m\pi) = 0.3$. -/
theorem three_mul_dispBoundTwo_div_pi_mul {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) :
    (3 * dispBoundTwo k m / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) =
      (3 / 10 : ℝ) := by
  rw [dispBoundTwo_def]
  have hden_pos := k_sub_two_sqrt3_pos hk hm
  have hpi_pos := Real.pi_pos
  simp only [mul_div_assoc', div_div, div_mul_eq_mul_div]
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  ring

private lemma exp_neg_le_inv_poly {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
  have hsum := Real.sum_le_exp_of_nonneg hy 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (by linarith)

private lemma dispBoundOne_le_quarter_thousandth_sq {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) :
    dispBoundOne k m ≤
      (25 / 100000 : ℝ) * Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) ^ 2 := by
  rw [dispBoundOne_def]
  have hk_R : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hpi_lo := pi_gt_d4_rat
  set X : ℝ := -(m : ℝ) * Real.pi
  have hX_ge : (31415 / 10000 : ℝ) ≤ X := by dsimp [X]; nlinarith
  set y : ℝ := (87 / 100 : ℝ) * X
  have hy_ge : (273 / 100 : ℝ) ≤ y := by dsimp [y]; linarith
  have hexp_eq : Real.exp ((87 / 100 : ℝ) * (m : ℝ) * Real.pi) = Real.exp (-y) := by
    congr 1; dsimp [y, X]; ring
  have hexp_poly := exp_neg_le_inv_poly (y := y) (by linarith)
  have hexp_le_tenth : Real.exp (-y) ≤ (1 / 10 : ℝ) := by
    refine le_trans hexp_poly ?_; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hy_sq_exp : y ^ 2 * Real.exp (-y) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left hexp_poly (sq_nonneg y)) ?_
    rw [mul_one_div, div_le_one (by positivity)]
    have hcube : 0 ≤ (y - 2) ^ 2 * (y + 1) / 6 + (1 / 3 : ℝ) := by positivity
    nlinarith
  have hX_sq_exp : X ^ 2 * Real.exp (-y) ≤ (133 / 100 : ℝ) := by
    rw [show y ^ 2 = (87 / 100 : ℝ) ^ 2 * X ^ 2 by dsimp [y]; ring] at hy_sq_exp; nlinarith
  rw [div_le_div_iff₀ (mul_pos (by linarith) (k_sub_two_sqrt3_pos hk hm))
    (sq_pos_of_pos (by dsimp [X] at hX_ge; linarith))]
  have hquad_le : ((k : ℝ) - 4 * (m : ℝ) * Real.pi) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 32 * X ^ 2 := by
    rw [show (k : ℝ) - 4 * (m : ℝ) * Real.pi = (k : ℝ) + 4 * X by dsimp [X]; ring]
    nlinarith [sq_nonneg ((k : ℝ) - 4 * X)]
  have hden1_ge_ksq : (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) := by
    nlinarith [k_le_k_sub_two_sqrt3 (k := k) hm]
  have hmain :
      (1 / 1000 : ℝ) * Real.exp (-y) * ((k : ℝ) - 4 * (m : ℝ) * Real.pi) ^ 2 ≤
        (25 / 100000 : ℝ) * ((k : ℝ) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi)) := by
    have hterm1 : (2 * (k : ℝ) ^ 2) * Real.exp (-y) ≤ (2 / 10 : ℝ) * (k : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (k : ℝ)]
    have hterm2 : (32 * X ^ 2) * Real.exp (-y) ≤ (5 / 100 : ℝ) * (k : ℝ) ^ 2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hquad_le (Real.exp_pos (-y)).le
    nlinarith
  rw [hexp_eq]
  linarith [mul_le_mul_of_nonneg_left hmain Real.pi_pos.le]

/-- The first displacement envelope satisfies
$\gamma_{k,m,1} \le \frac{\pi}{3(k - 4m\pi)}$ for all $k \ge 50$ and $m \le -1$. -/
theorem dispBoundOne_le_pi_div_three {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) :
    dispBoundOne k m ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) := by
  have hk_R : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hD_ge : (50 : ℝ) < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  refine le_trans (dispBoundOne_le_quarter_thousandth_sq hk hm) ?_
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
  have hcmp : (25 / 100000 : ℝ) * (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) ≤
      ((k : ℝ) - 4 * (m : ℝ) * Real.pi) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hcmp Real.pi_pos.le]

/-- The second displacement envelope satisfies
$\gamma_{k,m,2} \le \frac{\pi}{3(k - 4m\pi)}$ for all $k \ge 50$ and $m \le -1$. -/
theorem dispBoundTwo_le_pi_div_three {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) :
    dispBoundTwo k m ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) := by
  rw [dispBoundTwo_def]
  have hk_R : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hm_pi : (m : ℝ) * Real.pi < 0 :=
    mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (by omega)) Real.pi_pos
  have hs := sqrt_three_gt_173
  rw [div_le_div_iff₀ (k_sub_two_sqrt3_pos hk hm) (by linarith)]
  have hcmp :
      (1 / 10 : ℝ) * (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) ≤
        (k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.sqrt 3 - 12 / 10)
      (by linarith : (0 : ℝ) ≤ -(m : ℝ) * Real.pi)]
  linarith [mul_le_mul_of_nonneg_left hcmp Real.pi_pos.le]

/-- Localization of the shifted first baseline zero:
$\alpha_{k,m}^{(1)} + \gamma_{k,m,1} < 1.68$ for all even $k \ge 50$ and $m \le -1$. -/
theorem poincareBaselineZero_one_add_dispBoundOne_lt_168 {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    poincareBaselineZero k m 1 + dispBoundOne k m < (168 / 100 : ℝ) := by
  have hα := poincareBaselineZero_one_lt_1672 hk_even hk hm
  have hpi_hi := pi_lt_d4_rat
  have hk_R : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hden_ge : (2500 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) := by
    nlinarith [k_le_k_sub_two_sqrt3 (k := k) hm]
  have hdisp_lt : dispBoundOne k m < (8 / 1000 : ℝ) := by
    rw [dispBoundOne_def, div_lt_iff₀ (mul_pos (by linarith) (k_sub_two_sqrt3_pos hk hm))]
    have hexp : Real.exp ((87 / 100 : ℝ) * (m : ℝ) * Real.pi) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    nlinarith [Real.pi_pos]
  linarith

/-- Localization of the shifted second baseline zero:
$\alpha_{k,m}^{(2)} + \gamma_{k,m,2} < 1.78$ for all even $k \ge 50$ and $m \le -1$. -/
theorem poincareBaselineZero_two_add_dispBoundTwo_lt_178 {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    poincareBaselineZero k m 2 + dispBoundTwo k m < (178 / 100 : ℝ) := by
  have hα := poincareBaselineZero_two_lt_1773 hk_even hk hm
  have hpi_hi := pi_lt_d4_rat
  have hk_R : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hden_ge : (50 : ℝ) ≤ (k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi :=
    le_trans hk_R (k_le_k_sub_two_sqrt3 hm)
  have hdisp_lt : dispBoundTwo k m < (7 / 1000 : ℝ) := by
    rw [dispBoundTwo_def, div_lt_iff₀ (k_sub_two_sqrt3_pos hk hm)]; nlinarith [Real.pi_pos]
  linarith

private lemma sin_ge_one_sub_shift_sq {x : ℝ} :
    1 - (x - Real.pi / 2) ^ 2 / 2 ≤ Real.sin x := by
  have heq : Real.sin x = Real.cos (x - Real.pi / 2) := by
    nth_rw 1 [show x = (x - Real.pi / 2) + Real.pi / 2 by ring]
    exact Real.sin_add_pi_div_two _
  rw [heq]; exact Real.one_sub_sq_div_two_le_cos

private lemma tan_add_pi_div_four_le {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < 1 / 5) :
    Real.tan (Real.pi / 4 + h) ≤ (1 + h) / (1 - h - h ^ 2 / 2) := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsin_eq : Real.sin (Real.pi / 4 + h) = (Real.cos h + Real.sin h) * (Real.sqrt 2 / 2) := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hcos_eq : Real.cos (Real.pi / 4 + h) = (Real.cos h - Real.sin h) * (Real.sqrt 2 / 2) := by
    rw [Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hsin_lt : Real.sin h < h := Real.sin_lt hh_pos
  have hcos_le : Real.cos h ≤ 1 := Real.cos_le_one h
  have hcos_ge : 1 - h ^ 2 / 2 ≤ Real.cos h := Real.one_sub_sq_div_two_le_cos
  have htan_eq :
      Real.tan (Real.pi / 4 + h) = (Real.cos h + Real.sin h) / (Real.cos h - Real.sin h) := by
    rw [Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq,
      mul_div_mul_right _ _ (div_ne_zero hsqrt2_pos.ne' (by norm_num))]
  rw [htan_eq]
  have hden_pos : 0 < 1 - h - h ^ 2 / 2 := by nlinarith
  exact le_trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
    (div_le_div_of_nonneg_left (by linarith) hden_pos (by linarith))

/-- Numerical exponent lower bound $0.87 \le 2\sin(1.68) - \tan(0.84)$ used in Lemma 6. -/
theorem two_mul_sin_168_sub_tan_84_ge_87 :
    (87 / 100 : ℝ) ≤ 2 * Real.sin (168 / 100) - Real.tan (84 / 100) := by
  have hpi_lo := pi_gt_d4_rat; have hpi_hi := pi_lt_d4_rat
  have hsin_ge : (1988 / 1000 : ℝ) ≤ 2 * Real.sin (168 / 100) := by
    have h := sin_ge_one_sub_shift_sq (x := 168 / 100)
    have hu_lo : 0 ≤ (168 / 100 : ℝ) - Real.pi / 2 := by linarith
    have hu_hi : (168 / 100 : ℝ) - Real.pi / 2 ≤ 168 / 100 - 31415 / 20000 := by linarith
    nlinarith
  set h : ℝ := (84 / 100 : ℝ) - Real.pi / 4
  have htan_ub : Real.tan (84 / 100 : ℝ) ≤ (1118 / 1000 : ℝ) := by
    rw [show (84 / 100 : ℝ) = Real.pi / 4 + h by dsimp [h]; ring]
    refine le_trans (tan_add_pi_div_four_le (by dsimp [h]; linarith) (by dsimp [h]; linarith)) ?_
    rw [div_le_iff₀ (by dsimp [h]; nlinarith)]; dsimp [h]; nlinarith
  linarith

private lemma two_mul_sin_178_sub_tan_89_nonneg :
    0 ≤ 2 * Real.sin (178 / 100) - Real.tan (89 / 100) := by
  have hpi_lo := pi_gt_d4_rat; have hpi_hi := pi_lt_d4_rat
  have hsin_ge : (195 / 100 : ℝ) ≤ 2 * Real.sin (178 / 100) := by
    have h := sin_ge_one_sub_shift_sq (x := 178 / 100)
    have hu_lo : 0 ≤ (178 / 100 : ℝ) - Real.pi / 2 := by linarith
    have hu_hi : (178 / 100 : ℝ) - Real.pi / 2 ≤ 178 / 100 - 31415 / 20000 := by linarith
    nlinarith
  set h : ℝ := (89 / 100 : ℝ) - Real.pi / 4
  have htan_ub : Real.tan (89 / 100 : ℝ) ≤ (13 / 10 : ℝ) := by
    rw [show (89 / 100 : ℝ) = Real.pi / 4 + h by dsimp [h]; ring]
    refine le_trans (tan_add_pi_div_four_le (by dsimp [h]; linarith) (by dsimp [h]; linarith)) ?_
    rw [div_le_iff₀ (by dsimp [h]; nlinarith)]; dsimp [h]; nlinarith
  linarith

private lemma nat_mul_lt_pow_five_fourths {n : ℕ} (hn : 50 ≤ n) :
    (2359 / 1000 : ℝ) * (n : ℝ) < (3 / 1000 : ℝ) * ((5 / 4 : ℝ) ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_R : (50 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [pow_succ]; push_cast; nlinarith

private lemma pow_five_fourths_le_two_pow_half {k : ℤ} (hk_even : Even k) (hk : 0 ≤ k) :
    (5 / 4 : ℝ) ^ k ≤ (2 : ℝ) ^ (k / 2) := by
  rcases hk_even with ⟨r, rfl⟩
  have hr : 0 ≤ r := by omega
  lift r to ℕ using hr
  rw [show ((r : ℤ) + (r : ℤ)) / 2 = (r : ℤ) by omega,
    show ((r : ℤ) + (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, zpow_natCast, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num : ((5 / 4 : ℝ) ^ 2) ≤ 2) r

/-- Tail-dominance inequality for Lemma 6: for even $k \ge 50$ and $m \le -1$,
$P_{k,m}(1.68) + \frac{e^{m\pi}}{2^{k/2}} + \frac{0.359 e^{1.039 m\pi}}{2^{k/2}} <
\frac{0.003 e^{0.87 m\pi}}{k}$. -/
theorem poincareArcP_168_add_tail_lt {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    poincareArcP k m (168 / 100) +
        Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) +
        (359 / 1000 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) <
      (3 / 1000 : ℝ) * Real.exp ((87 / 100 : ℝ) * (m : ℝ) * Real.pi) / (k : ℝ) := by
  rw [poincareArcP_def]
  have hk_nonneg : 0 ≤ k := le_trans (by decide) hk
  lift k to ℕ using hk_nonneg with n
  have hn : 50 ≤ n := by exact_mod_cast hk
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hm_pi_neg : (m : ℝ) * Real.pi < 0 := by nlinarith [Real.pi_pos]
  set E : ℝ := Real.exp ((87 / 100 : ℝ) * (m : ℝ) * Real.pi)
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp1 : Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin (168 / 100) -
      Real.tan ((168 / 100) / 2))) ≤ E := by
    apply Real.exp_le_exp.mpr
    rw [show (168 / 100 : ℝ) / 2 = 84 / 100 by norm_num]
    nlinarith [two_mul_sin_168_sub_tan_84_ge_87]
  have hexp2 : Real.exp ((m : ℝ) * Real.pi) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
  have hexp3 : Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) ≤ E :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcos_ge : (5 / 4 : ℝ) ≤ 2 * Real.cos ((168 / 100 : ℝ) / 2) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := (168 / 100 : ℝ) / 2)]
  have hpow_ge : (5 / 4 : ℝ) ^ n ≤ (2 * Real.cos ((168 / 100 : ℝ) / 2)) ^ (n : ℤ) := by
    rw [zpow_natCast]; exact pow_le_pow_left₀ (by norm_num) hcos_ge n
  have htwo_ge : (5 / 4 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n : ℤ) / 2) := by
    simpa [zpow_natCast] using pow_five_fourths_le_two_pow_half hk_even (Int.natCast_nonneg n)
  have h54_pos : (0 : ℝ) < (5 / 4 : ℝ) ^ n := by positivity
  have ht1 :
      Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin (168 / 100) - Real.tan ((168 / 100) / 2))) /
          (2 * Real.cos ((168 / 100 : ℝ) / 2)) ^ (n : ℤ) ≤ E / (5 / 4 : ℝ) ^ n :=
    le_trans (div_le_div_of_nonneg_right hexp1 (le_trans h54_pos.le hpow_ge))
      (div_le_div_of_nonneg_left hE_pos.le h54_pos hpow_ge)
  have ht2 : Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ ((n : ℤ) / 2) ≤ E / (5 / 4 : ℝ) ^ n :=
    le_trans (div_le_div_of_nonneg_right hexp2 (le_trans h54_pos.le htwo_ge))
      (div_le_div_of_nonneg_left hE_pos.le h54_pos htwo_ge)
  have ht3 :
      (359 / 1000 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) /
          (2 : ℝ) ^ ((n : ℤ) / 2) ≤ (359 / 1000 : ℝ) * E / (5 / 4 : ℝ) ^ n :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (le_trans h54_pos.le htwo_ge))
      (div_le_div_of_nonneg_left (by positivity) h54_pos htwo_ge)
  have hsum_eq :
      E / (5 / 4 : ℝ) ^ n + E / (5 / 4 : ℝ) ^ n + (359 / 1000 : ℝ) * E / (5 / 4 : ℝ) ^ n =
        (2359 / 1000 : ℝ) * E / (5 / 4 : ℝ) ^ n := by ring
  have hstrict :
      (2359 / 1000 : ℝ) * E / (5 / 4 : ℝ) ^ n < (3 / 1000 : ℝ) * E / ((n : ℤ) : ℝ) := by
    rw [Int.cast_natCast, div_lt_div_iff₀ h54_pos (by exact_mod_cast (by omega : 0 < n))]
    linarith [mul_lt_mul_of_pos_right (nat_mul_lt_pow_five_fourths hn) hE_pos]
  linarith

/-- Tail-dominance inequality for Lemma 7: for integer $k \ge 50$ and $m \le -1$,
$P_{k,m}(1.78) + \frac{e^{m\pi}}{2^{k/2}} + \frac{0.359 e^{1.039 m\pi}}{2^{k/2}} < 0.3$. -/
theorem poincareArcP_178_add_tail_lt {k m : ℤ} (hk : 50 ≤ k) (hm : m ≤ -1) :
    poincareArcP k m (178 / 100) +
        Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) +
        (359 / 1000 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) <
      (3 / 10 : ℝ) := by
  rw [poincareArcP_def]
  have hk_nonneg : 0 ≤ k := le_trans (by decide) hk
  lift k to ℕ using hk_nonneg with n
  have hn : 50 ≤ n := by exact_mod_cast hk
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  have hm_pi_neg : (m : ℝ) * Real.pi < 0 := by nlinarith [Real.pi_pos]
  have hexp1 : Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin (178 / 100) -
      Real.tan ((178 / 100) / 2))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [show (178 / 100 : ℝ) / 2 = 89 / 100 by norm_num]
    exact mul_nonpos_of_nonpos_of_nonneg hm_pi_neg.le two_mul_sin_178_sub_tan_89_nonneg
  have hexp2 : Real.exp ((m : ℝ) * Real.pi) ≤ 1 := Real.exp_le_one_iff.mpr hm_pi_neg.le
  have hexp3 : Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hcos_ge : (6 / 5 : ℝ) ≤ 2 * Real.cos ((178 / 100 : ℝ) / 2) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := (178 / 100 : ℝ) / 2)]
  have hpow_ge : (100 : ℝ) ≤ (2 * Real.cos ((178 / 100 : ℝ) / 2)) ^ (n : ℤ) := by
    rw [zpow_natCast]
    exact le_trans (by norm_num : (100 : ℝ) ≤ (6 / 5 : ℝ) ^ 50)
      (le_trans (pow_le_pow_right₀ (by norm_num) hn) (pow_le_pow_left₀ (by norm_num) hcos_ge n))
  have htwo_ge : (100 : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) / 2) :=
    le_trans (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (25 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (25 : ℤ) ≤ (n : ℤ) / 2))
  have ht1 :
      Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin (178 / 100) - Real.tan ((178 / 100) / 2))) /
          (2 * Real.cos ((178 / 100 : ℝ) / 2)) ^ (n : ℤ) ≤ 1 / 100 :=
    le_trans (div_le_div_of_nonneg_right hexp1 (by linarith))
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow_ge)
  have ht2 : Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ ((n : ℤ) / 2) ≤ 1 / 100 :=
    le_trans (div_le_div_of_nonneg_right hexp2 (by linarith))
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) htwo_ge)
  have ht3 :
      (359 / 1000 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) /
          (2 : ℝ) ^ ((n : ℤ) / 2) ≤ 1 / 100 :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) htwo_ge)
  linarith

/-! ### 4. Displacement-sum bounds for Corollaries 1–4 and Lemma 12 -/

private lemma two_div_three_mul_le {D : ℝ} (hD : 0 < D) :
    Real.pi / (3 * D) + Real.pi / (3 * D) ≤ Real.pi / D := by
  have heq : Real.pi / (3 * D) + Real.pi / (3 * D) = (2 / 3 : ℝ) * (Real.pi / D) := by
    rw [← add_div, ← two_mul, mul_div_assoc, div_mul_eq_div_div, div_mul_eq_mul_div]; ring
  rw [heq]; linarith [div_pos Real.pi_pos hD]

/-- Algebraic displacement-sum comparison for Corollary 1 (`(r_k, r_l) = (2, 0)`):
$\gamma_{k,m,1} + \gamma_{l,m,1} < \alpha_{k,m}^{(1)} - \alpha_{l,m}^{(1)}$. -/
theorem dispBoundOne_add_lt_of_two_zero {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hmodk : weightModFour k = 2) (hmodl : weightModFour l = 0) (hm : m ≤ -1) :
    dispBoundOne k m + dispBoundOne l m <
      poincareBaselineZero k m 1 - poincareBaselineZero l m 1 := by
  have hl_R : (k : ℝ) < l := by exact_mod_cast hkl
  have hDk_pos := k_sub_four_m_pi_pos (k := k) (m := m) (by omega) (by omega)
  have h2' : dispBoundOne l m ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) :=
    le_trans (dispBoundOne_le_pi_div_three (by omega) hm)
      (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith))
  exact lt_of_le_of_lt
    (le_trans (add_le_add (dispBoundOne_le_pi_div_three hk hm) h2') (two_div_three_mul_le hDk_pos))
    (poincareBaselineZero_sub_gt_of_two_zero hk_even hl_even hk hkl hmodk hmodl (by omega))

/-- Algebraic displacement-sum comparison for Corollary 2 (`r_k = r_l`):
$\gamma_{k,m,1} + \gamma_{l,m,1} < \alpha_{k,m}^{(1)} - \alpha_{l,m}^{(1)}$. -/
theorem dispBoundOne_add_lt_of_weightModFour_eq {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hmod : weightModFour k = weightModFour l) (hm : m ≤ -1) :
    dispBoundOne k m + dispBoundOne l m <
      poincareBaselineZero k m 1 - poincareBaselineZero l m 1 := by
  have hlk4 : 4 ≤ l - k := by rw [weightModFour_def, weightModFour_def] at hmod; omega
  have hk_R : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk_R : (4 : ℝ) ≤ (l : ℝ) - (k : ℝ) := by
    have h : (4 : ℤ) ≤ l - k := hlk4; exact_mod_cast h
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  set Dk : ℝ := (k : ℝ) - 4 * (m : ℝ) * Real.pi
  set Dl : ℝ := (l : ℝ) - 4 * (m : ℝ) * Real.pi
  have hDk_ge : (50 : ℝ) < Dk := by dsimp [Dk]; nlinarith [Real.pi_pos]
  have hDl_gt : Dk < Dl := by dsimp [Dk, Dl]; linarith
  have hDk_pos : 0 < Dk := by linarith
  have hDl_pos : 0 < Dl := by linarith
  have hd_l' : dispBoundOne l m ≤ (25 / 100000 : ℝ) * Real.pi / Dk ^ 2 :=
    le_trans (dispBoundOne_le_quarter_thousandth_sq (by omega) hm)
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hDk_pos)
        (sq_le_sq' (by linarith) hDl_gt.le))
  have hsum : dispBoundOne k m + dispBoundOne l m ≤ (5 / 10000 : ℝ) * Real.pi / Dk ^ 2 := by
    have hd_k := dispBoundOne_le_quarter_thousandth_sq hk hm
    have heq : (25 / 100000 : ℝ) * Real.pi / Dk ^ 2 + (25 / 100000 : ℝ) * Real.pi / Dk ^ 2 =
        (5 / 10000 : ℝ) * Real.pi / Dk ^ 2 := by ring
    linarith
  have hcmp : (5 / 10000 : ℝ) * Real.pi / Dk ^ 2 ≤ ((l - k : ℝ) * Real.pi) / (Dl * Dk) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hDk_pos) (mul_pos hDl_pos hDk_pos)]
    by_cases hcase : Dl ≤ 2 * Dk
    · linarith [mul_le_mul_of_nonneg_left (by nlinarith :
        (5 / 10000 : ℝ) * (Dl * Dk) ≤ (l - k : ℝ) * Dk ^ 2) Real.pi_pos.le]
    · push Not at hcase
      have hlk_big : Dl / 2 ≤ (l : ℝ) - (k : ℝ) := by
        have hdiff : Dl - Dk = (l : ℝ) - (k : ℝ) := by dsimp [Dk, Dl]; ring
        linarith
      have h1 : (5 / 10000 : ℝ) * (Dl * Dk) ≤ (l - k : ℝ) * Dk ^ 2 := by
        have ha : (5 / 10000 : ℝ) * (Dl * Dk) ≤ (Dl / 2 * Dk) * Dk := by
          nlinarith [mul_pos hDl_pos hDk_pos]
        have hb : (Dl / 2 * Dk) * Dk ≤ ((l : ℝ) - (k : ℝ)) * Dk ^ 2 := by
          nlinarith [sq_pos_of_pos hDk_pos]
        linarith
      linarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
  exact lt_of_le_of_lt (le_trans hsum hcmp)
    (poincareBaselineZero_sub_gt_of_weightModFour_eq hk_even hl_even hk hkl hmod hm)

/-- Algebraic displacement-sum comparison for Corollary 3 (lower threshold in $(0, 2)$):
$\gamma_{(l - 2\lambda_{l,m} - 8)/2, m, 1} + \gamma_{l,m,1} <
\alpha_{(l - 2\lambda_{l,m} - 8)/2, m}^{(1)} - \alpha_{l,m}^{(1)}$. -/
theorem dispBoundOne_add_lt_sub_lambdaShift_sub_four {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m ≤ -1)
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100)
    (hlam : 50 ≤ l / 2 - lambdaShift l m - 4) :
    dispBoundOne ((l - 2 * lambdaShift l m - 8) / 2) m + dispBoundOne l m <
      poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 -
        poincareBaselineZero l m 1 := by
  set k₁ := (l - 2 * lambdaShift l m - 8) / 2
  have hk₁_ge : 50 ≤ k₁ := by
    dsimp [k₁]; rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]; exact hlam
  have hk₁_R : (2 : ℝ) * (k₁ : ℝ) = (l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 := by
    have h2 : 2 * k₁ = l - 2 * lambdaShift l m - 8 := by
      dsimp [k₁]; rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
      rcases hl_even with ⟨r, rfl⟩; omega
    exact_mod_cast h2
  have hlam_le : (lambdaShift l m : ℝ) ≤ -2 * (m : ℝ) * Real.pi :=
    le_trans (by exact_mod_cast lambdaShift_le_lambdaPrime l m) (lambdaPrime_le_neg_two_mul_pi l m)
  have hl_R : (50 : ℝ) ≤ l := by exact_mod_cast hl
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  set Dl : ℝ := (l : ℝ) - 4 * (m : ℝ) * Real.pi
  set Dk₁ : ℝ := (k₁ : ℝ) - 4 * (m : ℝ) * Real.pi
  have hDl_gt : (50 : ℝ) < Dl := by dsimp [Dl]; nlinarith [Real.pi_pos]
  have hDk₁_ge : Dl / 3 ≤ Dk₁ := by dsimp [Dl, Dk₁]; linarith
  have hDl_pos : 0 < Dl := by linarith
  have hd_k₁' : dispBoundOne k₁ m ≤ (9 * 25 / 100000 : ℝ) * Real.pi / Dl ^ 2 := by
    have hle := div_le_div_of_nonneg_left (a := (25 / 100000 : ℝ) * Real.pi)
      (by positivity) (by positivity) (sq_le_sq' (by linarith) hDk₁_ge)
    have heq : (25 / 100000 : ℝ) * Real.pi / (Dl / 3) ^ 2 =
        (9 * 25 / 100000 : ℝ) * Real.pi / Dl ^ 2 := by field_simp [hDl_pos.ne']; ring
    linarith [dispBoundOne_le_quarter_thousandth_sq hk₁_ge hm]
  have hsum : dispBoundOne k₁ m + dispBoundOne l m ≤ (4 / 100 : ℝ) * Real.pi / Dl ^ 2 := by
    have hd_l := dispBoundOne_le_quarter_thousandth_sq hl hm
    have heq : (9 * 25 / 100000 : ℝ) * Real.pi / Dl ^ 2 + (25 / 100000 : ℝ) * Real.pi / Dl ^ 2 =
        (25 / 10000 : ℝ) * Real.pi / Dl ^ 2 := by ring
    have h1 := div_le_div_of_nonneg_right (c := Dl ^ 2)
      (by nlinarith [Real.pi_pos] : (25 / 10000 : ℝ) * Real.pi ≤ (4 / 100 : ℝ) * Real.pi)
      (sq_nonneg Dl)
    linarith
  exact lt_of_le_of_lt hsum
    (poincareBaselineZero_sub_lambdaShift_sub_four_sub_gt_sq hl_even hl hmod hm hfract_hi hlam)

/-- Algebraic displacement-sum comparison for Corollary 4 (upper threshold in $(0, 2)$):
$\gamma_{(l - 2\lambda_{l,m})/2, m, 1} + \gamma_{l,m,1} <
\alpha_{l,m}^{(1)} - \alpha_{(l - 2\lambda_{l,m})/2, m}^{(1)}$. -/
theorem dispBoundOne_add_lt_sub_lambdaShift {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m ≤ -1)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    dispBoundOne ((l - 2 * lambdaShift l m) / 2) m + dispBoundOne l m <
      poincareBaselineZero l m 1 - poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1 := by
  set k₀ := (l - 2 * lambdaShift l m) / 2
  have hk₀_ge : 50 ≤ k₀ :=
    le_trans (by decide) (fifty_two_le_sub_two_mul_lambdaShift_div_two (m := m) hl_even)
  have hk₀_R : (2 : ℝ) * (k₀ : ℝ) = (l : ℝ) - 2 * (lambdaShift l m : ℝ) := by
    have h2 : 2 * k₀ = l - 2 * lambdaShift l m := by
      dsimp [k₀]; rw [sub_two_mul_lambdaShift_div_two hl_even]; rcases hl_even with ⟨r, rfl⟩; omega
    exact_mod_cast h2
  have hlam_le : (lambdaShift l m : ℝ) ≤ -2 * (m : ℝ) * Real.pi :=
    le_trans (by exact_mod_cast lambdaShift_le_lambdaPrime l m) (lambdaPrime_le_neg_two_mul_pi l m)
  have hl_R : (50 : ℝ) ≤ l := by exact_mod_cast hl
  have hm_R : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  set Dl : ℝ := (l : ℝ) - 4 * (m : ℝ) * Real.pi
  set Dk₀ : ℝ := (k₀ : ℝ) - 4 * (m : ℝ) * Real.pi
  have hDl_gt : (50 : ℝ) < Dl := by dsimp [Dl]; nlinarith [Real.pi_pos]
  have hDl_pos : 0 < Dl := by linarith
  have hDl8_pos : 0 < Dl + 8 := by linarith
  have hDk₀_ge : (Dl + 8) / 3 ≤ Dk₀ := by dsimp [Dl, Dk₀]; linarith
  have hd_k₀' : dispBoundOne k₀ m ≤ (9 * 25 / 100000 : ℝ) * Real.pi / (Dl * (Dl + 8)) := by
    have hle1 := div_le_div_of_nonneg_left (a := (25 / 100000 : ℝ) * Real.pi)
      (by positivity) (by positivity) (sq_le_sq' (by linarith) hDk₀_ge)
    have heq : (25 / 100000 : ℝ) * Real.pi / ((Dl + 8) / 3) ^ 2 =
        (9 * 25 / 100000 : ℝ) * Real.pi / (Dl + 8) ^ 2 := by field_simp [hDl8_pos.ne']; ring
    have hle2 := div_le_div_of_nonneg_left (a := (9 * 25 / 100000 : ℝ) * Real.pi)
      (by positivity) (mul_pos hDl_pos hDl8_pos) (by nlinarith : Dl * (Dl + 8) ≤ (Dl + 8) ^ 2)
    linarith [dispBoundOne_le_quarter_thousandth_sq hk₀_ge hm]
  have hd_l' : dispBoundOne l m ≤ (2 * 25 / 100000 : ℝ) * Real.pi / (Dl * (Dl + 8)) := by
    refine le_trans (dispBoundOne_le_quarter_thousandth_sq hl hm) ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos hDl_pos) (mul_pos hDl_pos hDl8_pos)]
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : Dl * (Dl + 8) ≤ 2 * Dl ^ 2)
      (by positivity : (0 : ℝ) ≤ (25 / 100000 : ℝ) * Real.pi)]
  have hsum : dispBoundOne k₀ m + dispBoundOne l m ≤ (4 / 100 : ℝ) * Real.pi / (Dl * (Dl + 8)) := by
    have heq : (9 * 25 / 100000 : ℝ) * Real.pi / (Dl * (Dl + 8)) +
        (2 * 25 / 100000 : ℝ) * Real.pi / (Dl * (Dl + 8)) =
        (275 / 100000 : ℝ) * Real.pi / (Dl * (Dl + 8)) := by ring
    have h1 := div_le_div_of_nonneg_right (c := Dl * (Dl + 8))
      (by nlinarith [Real.pi_pos] : (275 / 100000 : ℝ) * Real.pi ≤ (4 / 100 : ℝ) * Real.pi)
      (mul_pos hDl_pos hDl8_pos).le
    linarith
  exact lt_of_le_of_lt hsum
    (poincareBaselineZero_sub_poincareBaselineZero_lambdaShift_gt_four_hundredths
      hl_even hl hmod hm hfract)

/-- Algebraic displacement-sum comparison for Lemma 12:
$\gamma_{l,m,1} + \gamma_{k,m,2} < \alpha_{k,m}^{(2)} - \alpha_{l,m}^{(1)}$
for all even $50 \le k < l$ and $m \le -1$. -/
theorem dispBoundOne_add_dispBoundTwo_lt_two_sub_one {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l) (hm : m ≤ -1) :
    dispBoundOne l m + dispBoundTwo k m <
      poincareBaselineZero k m 2 - poincareBaselineZero l m 1 := by
  have hl_R : (k : ℝ) < l := by exact_mod_cast hkl
  have hDk_pos := k_sub_four_m_pi_pos (k := k) (m := m) (by omega) (by omega)
  have h1' : dispBoundOne l m ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) :=
    le_trans (dispBoundOne_le_pi_div_three (by omega) hm)
      (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith))
  exact lt_of_le_of_lt
    (le_trans (add_le_add h1' (dispBoundTwo_le_pi_div_three hk hm)) (two_div_three_mul_le hDk_pos))
    (poincareBaselineZero_two_sub_one_gt hk_even hl_even hk hkl hm)

end Papers.arxiv_2609_28350
