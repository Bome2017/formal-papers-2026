module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ushangi Goginava, "A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue
Points", arXiv:2608.30575 (v1), https://arxiv.org/abs/2608.30575. Original paper copyright (c)
2026 Ushangi Goginava, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2608_30575.Function

/-!
# Lebesgue-Point Property of the Counterexample Function at the Origin

This module formalizes Section 2, Step 5 of Ushangi Goginava, *A Counterexample to Belinsky's
Conjecture on Cesàro Means at Lebesgue Points* (`arXiv:2608.30575v1`), establishing that the
origin is a Lebesgue point of the integrable counterexample function $f \in L^1(\mathbb{T})$.

For every scale $0 < h \le 1$, we select an index $j \ge 1$ with $\beta_{j+1} < h \le \beta_j$,
prove that all earlier blocks $u_k$ ($1 \le k < j$) vanish on $[0, h]$, split the integral
$\int_0^h |g(t)|\,dt$ into the active block $u_j$ and the tail $\sum_{k=j+1}^\infty u_k$, bound
both normalized contributions by constant multiples of $c_j = 2^{-j}$, and deduce both the
periodic circle Lebesgue-point property `Papers.arxiv_2608_30575.IsCircleLebesguePoint` of
`Papers.arxiv_2608_30575.belinskyComplexFun` at `0` and the Euclidean open-ball Lebesgue-point
property `Papers.arxiv_2608_30575.IsLebesguePoint` of the $2\pi$-periodic lift of
`Papers.arxiv_2608_30575.belinskyFun` at `0 : ℝ`.

## Main declarations

* `Papers.arxiv_2608_30575.exists_betaSeq_lt_le`,
  `Papers.arxiv_2608_30575.le_of_betaSeq_succ_lt_of_le_betaSeq`: threshold-scale
  localization $\beta_{j+1} < h \le \beta_j$ for $0 < h \le 1$ and monotonicity of the selected
  index $j$ as $h$ decreases below $\beta_J$.
* `Papers.arxiv_2608_30575.blockFun_eq_zero_of_le_betaSeq`,
  `Papers.arxiv_2608_30575.summable_intervalIntegral_abs_blockFun`,
  `Papers.arxiv_2608_30575.intervalIntegral_abs_limitG_le_split`: vanishing of $u_k$ ($1 \le k < j$)
  on $[0, h]$ for $h \le \beta_j$, summability of the tail interval integrals, and the
  active-plus-tail decomposition of $\int_0^h |g(t)|\,dt$.
* `Papers.arxiv_2608_30575.inv_mul_intervalIntegral_abs_blockFun_le`,
  `Papers.arxiv_2608_30575.inv_mul_tsum_intervalIntegral_abs_blockFun_le`,
  `Papers.arxiv_2608_30575.tendsto_inv_mul_intervalIntegral_abs_limitG`: normalized $O(c_j)$ bounds
  for the active block $u_j$ (`9 / 8 * cSeq j`) and tail blocks $u_{j+1+m}$ (`3 / 28 * cSeq j`),
  and right-hand convergence $h^{-1} \int_0^h |g(t)|\,dt \to 0$ as $h \to 0^+$.
* `Papers.arxiv_2608_30575.isCircleLebesguePoint_belinskyComplexFun_zero`,
  `Papers.arxiv_2608_30575.tendsto_symm_average_belinskyFun_zero`,
  `Papers.arxiv_2608_30575.preciseRep_belinskyFun_zero`,
  `Papers.arxiv_2608_30575.isLebesguePoint_belinskyFun_zero`: the origin as a circle Lebesgue point
  of `Papers.arxiv_2608_30575.belinskyComplexFun` and as a Euclidean Lebesgue point with precise
  representative `0` for the periodic real lift of `Papers.arxiv_2608_30575.belinskyFun`.

## Source correspondence

* Section 2, Step 5 (`belinsky_counterexample_31.08.tex`, 330–395):
  * Scale selection `\eqref{h1}` (lines 331–336): `Papers.arxiv_2608_30575.exists_betaSeq_lt_le`,
    `Papers.arxiv_2608_30575.le_of_betaSeq_succ_lt_of_le_betaSeq`.
  * Vanishing of earlier blocks and decomposition `\eqref{lab1}` (lines 337–348):
    `Papers.arxiv_2608_30575.blockFun_eq_zero_of_le_betaSeq`,
    `Papers.arxiv_2608_30575.summable_intervalIntegral_abs_blockFun`,
    `Papers.arxiv_2608_30575.intervalIntegral_abs_limitG_le_split`.
  * Active-block estimate `\eqref{leb2}` (lines 350–374):
    `Papers.arxiv_2608_30575.inv_mul_intervalIntegral_abs_blockFun_le`.
  * Tail-block estimate `\eqref{leb3}` (lines 376–388):
    `Papers.arxiv_2608_30575.inv_mul_tsum_intervalIntegral_abs_blockFun_le`.
  * Vanishing of symmetric averages and part (b) of Theorem 1 (lines 136, 389–395):
    `Papers.arxiv_2608_30575.tendsto_inv_mul_intervalIntegral_abs_limitG`,
    `Papers.arxiv_2608_30575.isCircleLebesguePoint_belinskyComplexFun_zero`,
    `Papers.arxiv_2608_30575.tendsto_symm_average_belinskyFun_zero`,
    `Papers.arxiv_2608_30575.preciseRep_belinskyFun_zero`,
    `Papers.arxiv_2608_30575.isLebesguePoint_belinskyFun_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Finset Topology

namespace Papers.arxiv_2608_30575

attribute [local instance] factTwoPiPos

/-! ### 1. Scale Selection and Vanishing of Earlier Blocks on `[0, h]` -/

private lemma exists_betaSeq_lt_le_of_lt {h : ℝ} (hh₁ : h ≤ 1) :
    ∀ m ≥ 1, betaSeq (m + 1) < h → ∃ j ≥ 1, betaSeq (j + 1) < h ∧ h ≤ betaSeq j := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hlt
    exact ⟨1, le_rfl, hlt, by simpa only [betaSeq_one] using hh₁⟩
  | succ k hk ih =>
    intro hlt
    rcases lt_or_ge (betaSeq (k + 1)) h with hk_lt | hk_ge
    · exact ih hk_lt
    · exact ⟨k + 1, by omega, hlt, hk_ge⟩

/-- For every scale `h` with `0 < h ≤ 1`, there exists an index `j ≥ 1` such that
`betaSeq (j + 1) < h ≤ betaSeq j`. -/
theorem exists_betaSeq_lt_le {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1) :
    ∃ j ≥ 1, betaSeq (j + 1) < h ∧ h ≤ betaSeq j := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_betaSeq_zero.eventually (gt_mem_nhds hh₀))
  exact exists_betaSeq_lt_le_of_lt hh₁ (max N 1) (le_max_right N 1)
    (hN (max N 1 + 1) (by omega))

/-- Monotonicity of the localized threshold index: if `h ≤ betaSeq J` and `betaSeq (j + 1) < h`,
then `J ≤ j`. -/
theorem le_of_betaSeq_succ_lt_of_le_betaSeq {J j : ℕ} {h : ℝ} (hhJ : h ≤ betaSeq J)
    (hj : betaSeq (j + 1) < h) : J ≤ j := by
  by_contra! hlt
  have hle : betaSeq J ≤ betaSeq (j + 1) :=
    betaSeq_le_of_le (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ J)
  linarith

/-- Whenever `1 ≤ k < j` and `h ≤ betaSeq j`, the earlier block function `blockFun k` vanishes on
the entire closed interval `[0, h]`. -/
theorem blockFun_eq_zero_of_le_betaSeq {k j : ℕ} (hk : 1 ≤ k) (hkj : k < j) {h t : ℝ}
    (hh : h ≤ betaSeq j) (ht : t ∈ Set.Icc 0 h) : blockFun k t = 0 := by
  refine blockFun_eq_zero_of_notMem_Ioo hk fun hmem ↦ ?_
  have hxk : betaSeq j ≤ xSeq (vSeq k) := betaSeq_le_xSeq_of_lt hk hkj
  linarith [ht.2, hmem.1]

/-! ### 2. Decomposition of `∫ t in 0..h, |limitG t|` into Active and Tail Blocks -/

private lemma summable_cSeq_tail (j : ℕ) : Summable fun m : ℕ ↦ cSeq (j + 1 + m) := by
  have heq : (fun m : ℕ ↦ cSeq (j + 1 + m)) =
      fun m : ℕ ↦ cSeq (j + 1) * ((2 : ℝ)⁻¹ ^ m) := by
    ext m
    rw [cSeq_def, cSeq_def, pow_add]
  rw [heq]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _

private lemma intervalIntegral_abs_blockFun_le_integral (k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ t in (0 : ℝ)..h, |blockFun k t| ≤ ∫ t, |blockFun k t| := by
  rw [intervalIntegral.integral_of_le hh]
  exact setIntegral_le_integral (integrable_blockFun k).abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- For every `j : ℕ` and `h ≥ 0`, the tail series of interval integrals
`m ↦ ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t|` is summable. -/
theorem summable_intervalIntegral_abs_blockFun (j : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    Summable fun m : ℕ ↦ ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t| := by
  refine Summable.of_nonneg_of_le
    (fun m ↦ intervalIntegral.integral_nonneg hh fun _ _ ↦ abs_nonneg _)
    (fun m ↦ (intervalIntegral_abs_blockFun_le_integral (j + 1 + m) hh).trans
      (integral_abs_blockFun_le_cSeq (by omega : 1 ≤ j + 1 + m)))
    ((summable_cSeq_tail j).mul_left (3 / 16 : ℝ))

/-- For `1 ≤ j` and `0 ≤ h ≤ betaSeq j`, the interval integral `∫ t in (0 : ℝ)..h, |limitG t|` is
bounded by the contribution of `blockFun j` plus the infinite sum of the tail block integrals
`∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t|`. -/
theorem intervalIntegral_abs_limitG_le_split {j : ℕ} (hj : 1 ≤ j) {h : ℝ} (hh₀ : 0 ≤ h)
    (hh : h ≤ betaSeq j) :
    ∫ t in (0 : ℝ)..h, |limitG t| ≤
      (∫ t in (0 : ℝ)..h, |blockFun j t|) +
        ∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t| := by
  obtain _ | j₀ := j
  · omega
  have hpoint : ∀ t ∈ Set.Icc 0 h,
      |limitG t| = |blockFun (j₀ + 1) t| + ∑' m : ℕ, |blockFun (j₀ + 2 + m) t| := by
    intro t ht
    rw [abs_limitG_eq_tsum t, ← (summable_abs_blockFun t).sum_add_tsum_nat_add (j₀ + 1),
      Finset.sum_range_succ]
    have hpre : ∑ k ∈ Finset.range j₀, |blockFun (k + 1) t| = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : k + 1 < j₀ + 1 := by
        rw [Finset.mem_range] at hk
        omega
      rw [blockFun_eq_zero_of_le_betaSeq (by omega) hlt hh ht, abs_zero]
    have htail : (∑' m : ℕ, |blockFun (m + (j₀ + 1) + 1) t|) =
        ∑' m : ℕ, |blockFun (j₀ + 2 + m) t| :=
      tsum_congr fun m ↦ by rw [show m + (j₀ + 1) + 1 = j₀ + 2 + m by omega]
    rw [hpre, zero_add, htail]
  have hint_tail : IntervalIntegrable (fun t : ℝ ↦ ∑' m : ℕ, |blockFun (j₀ + 2 + m) t|)
      volume 0 h := by
    have hcongr : ∀ t ∈ Set.uIoc 0 h,
        (∑' m : ℕ, |blockFun (j₀ + 2 + m) t|) = |limitG t| - |blockFun (j₀ + 1) t| := by
      intro t ht
      rw [Set.uIoc_of_le hh₀] at ht
      linarith [hpoint t (Set.Ioc_subset_Icc_self ht)]
    exact (integrable_limitG.abs.intervalIntegrable.sub
      (integrable_blockFun (j₀ + 1)).abs.intervalIntegrable).congr (fun t ht ↦ (hcongr t ht).symm)
  have hcongr_int : ∫ t in (0 : ℝ)..h, |limitG t| =
      (∫ t in (0 : ℝ)..h, |blockFun (j₀ + 1) t|) +
        ∫ t in (0 : ℝ)..h, ∑' m : ℕ, |blockFun (j₀ + 2 + m) t| := by
    rw [← intervalIntegral.integral_add (integrable_blockFun (j₀ + 1)).abs.intervalIntegrable
      hint_tail]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hh₀] at ht
    exact hpoint t ht
  have htsum_int : (∫ t in (0 : ℝ)..h, ∑' m : ℕ, |blockFun (j₀ + 2 + m) t|) =
      ∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j₀ + 2 + m) t| := by
    simp_rw [intervalIntegral.integral_of_le hh₀]
    refine (integral_tsum_of_summable_integral_norm
      (fun m ↦ (integrable_blockFun (j₀ + 2 + m)).abs.integrableOn) ?_).symm
    refine (summable_intervalIntegral_abs_blockFun (j₀ + 1) hh₀).congr fun m ↦ ?_
    rw [intervalIntegral.integral_of_le hh₀]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
  rw [hcongr_int, htsum_int]

/-! ### 3. Active-Block Estimate `(9 / 8) * cSeq j` -/

private lemma integrable_indicator_blockInterval' (j r : ℕ) :
    Integrable (Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ))) volume := by
  rw [blockInterval_def, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma setIntegral_indicator_blockInterval_Ioc_le (j r : ℕ) {h : ℝ} (hh : 0 < h) :
    centerPoint j r *
        (∫ t in Set.Ioc 0 h, Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t) ≤
      if xSeq (vSeq j) * (2 : ℝ) ^ r ≤ 3 * h then
        xSeq (vSeq j) * (2 * rhoSeq j) * ((2 : ℝ) ^ r + 1 / 2)
      else 0 := by
  rcases (blockInterval j r ∩ Set.Ioc 0 h).eq_empty_or_nonempty with hemp | ⟨t₀, ht₀_blk, ht₀_Ioc⟩
  · have hzero : ∫ t in Set.Ioc 0 h, Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hnot : t ∉ blockInterval j r := fun hmem ↦
        Set.eq_empty_iff_forall_notMem.mp hemp t ⟨hmem, ht⟩
      exact Set.indicator_of_notMem hnot _
    rw [hzero, mul_zero]
    split_ifs
    · have hx := xSeq_pos (vSeq j)
      have hrho := rhoSeq_pos j
      positivity
    · exact le_rfl
  · rw [blockInterval_def, Set.mem_Icc] at ht₀_blk
    rw [Set.mem_Ioc] at ht₀_Ioc
    have hrho_th : rhoSeq j < centerPoint j r / 3 := rhoSeq_lt_centerPoint_div_three j r
    have hcp_lt : centerPoint j r < (3 / 2 : ℝ) * h := by linarith [ht₀_blk.1, ht₀_Ioc.2]
    have hx_pos : 0 < xSeq (vSeq j) := xSeq_pos (vSeq j)
    have hxpow_le_cp : xSeq (vSeq j) * (2 : ℝ) ^ r ≤ centerPoint j r := by
      rw [centerPoint_def]
      linarith
    have hxpow_le : xSeq (vSeq j) * (2 : ℝ) ^ r ≤ 3 * h := by linarith
    simp only [hxpow_le, ↓reduceIte]
    have hint_le : ∫ t in Set.Ioc 0 h, Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t ≤
        2 * rhoSeq j := by
      calc ∫ t in Set.Ioc 0 h, Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t
          ≤ ∫ t, Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t :=
            setIntegral_le_integral (integrable_indicator_blockInterval' j r)
              (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        _ = 2 * rhoSeq j := integral_indicator_blockInterval j r
    calc centerPoint j r *
          (∫ t in Set.Ioc 0 h, Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t)
        ≤ centerPoint j r * (2 * rhoSeq j) :=
          mul_le_mul_of_nonneg_left hint_le (centerPoint_pos j r).le
      _ = xSeq (vSeq j) * (2 * rhoSeq j) * ((2 : ℝ) ^ r + 1 / 2) := by
          rw [centerPoint_def]
          ring

private lemma mul_sum_truncated_two_pow_le (R : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    x * ∑ r ∈ Finset.range R,
        (if x * (2 : ℝ) ^ r ≤ 3 * h then (2 : ℝ) ^ r + 1 / 2 else 0) ≤ 9 * h := by
  classical
  rw [← Finset.sum_filter]
  set S := (Finset.range R).filter fun r ↦ x * (2 : ℝ) ^ r ≤ 3 * h
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty, mul_zero]
    linarith
  · set m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_bound : x * (2 : ℝ) ^ m ≤ 3 * h := (Finset.mem_filter.mp hm_mem).2
    have hsub : S ⊆ Finset.range (m + 1) := fun r hr ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S r hr))
    have hsum_le : ∑ r ∈ S, ((2 : ℝ) ^ r + 1 / 2) ≤
        ∑ r ∈ Finset.range (m + 1), ((2 : ℝ) ^ r + 1 / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ by positivity
    have hsum_eq : ∑ r ∈ Finset.range (m + 1), ((2 : ℝ) ^ r + 1 / 2) =
        (2 : ℝ) ^ (m + 1) - 1 + ((m + 1 : ℕ) : ℝ) / 2 := by
      rw [Finset.sum_add_distrib, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
    have hm_pow : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.succ_le_of_lt m.lt_two_pow_self
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hgeom_le : ∑ r ∈ Finset.range (m + 1), ((2 : ℝ) ^ r + 1 / 2) ≤ 3 * (2 : ℝ) ^ m := by
      rw [hsum_eq, pow_succ]
      linarith
    calc x * ∑ r ∈ S, ((2 : ℝ) ^ r + 1 / 2)
        ≤ x * (3 * (2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left (hsum_le.trans hgeom_le) hx.le
      _ = 3 * (x * (2 : ℝ) ^ m) := by ring
      _ ≤ 3 * (3 * h) := mul_le_mul_of_nonneg_left hm_bound (by norm_num)
      _ = 9 * h := by ring

/-- Active-block average bound: for every `j ≥ 1` and `h > 0`,
`h⁻¹ * ∫ t in (0 : ℝ)..h, |blockFun j t| ≤ (9 / 8) * cSeq j`. -/
theorem inv_mul_intervalIntegral_abs_blockFun_le {j : ℕ} (hj : 1 ≤ j) {h : ℝ} (hh : 0 < h) :
    h⁻¹ * ∫ t in (0 : ℝ)..h, |blockFun j t| ≤ (9 / 8 : ℝ) * cSeq j := by
  suffices hint : ∫ t in (0 : ℝ)..h, |blockFun j t| ≤ (9 / 8 : ℝ) * cSeq j * h by
    calc h⁻¹ * ∫ t in (0 : ℝ)..h, |blockFun j t|
        ≤ h⁻¹ * ((9 / 8 : ℝ) * cSeq j * h) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hh.le)
      _ = (9 / 8 : ℝ) * cSeq j := by field_simp [hh.ne']
  rcases le_or_gt (betaSeq j) h with hβh | hhβ
  · have hc_pos : 0 < cSeq j := cSeq_pos j
    calc ∫ t in (0 : ℝ)..h, |blockFun j t|
        ≤ ∫ t, |blockFun j t| := intervalIntegral_abs_blockFun_le_integral j hh.le
      _ ≤ (3 / 16 : ℝ) * cSeq j * betaSeq j := (integral_abs_blockFun_lt_betaSeq hj).le
      _ ≤ (3 / 16 : ℝ) * cSeq j * h :=
          mul_le_mul_of_nonneg_left hβh (mul_nonneg (by norm_num) hc_pos.le)
      _ ≤ (9 / 8 : ℝ) * cSeq j * h := by nlinarith
  · rw [intervalIntegral.integral_of_le hh.le]
    simp_rw [abs_blockFun_eq j]
    rw [integral_const_mul, integral_finsetSum _ fun r _ ↦
      ((integrable_indicator_blockInterval' j r).const_mul _).integrableOn]
    have hterm : ∀ r ∈ Finset.range (RSeq j),
        (∫ t in Set.Ioc 0 h,
          centerPoint j r * Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t) ≤
          xSeq (vSeq j) * (2 * rhoSeq j) *
            (if xSeq (vSeq j) * (2 : ℝ) ^ r ≤ 3 * h then (2 : ℝ) ^ r + 1 / 2 else 0) := by
      intro r _
      rw [integral_const_mul]
      refine (setIntegral_indicator_blockInterval_Ioc_le j r hh).trans_eq ?_
      split_ifs <;> ring
    have hcA_nonneg : 0 ≤ cSeq j * (ASeq (vSeq j) : ℝ) :=
      mul_nonneg (cSeq_pos j).le (Nat.cast_nonneg _)
    have hA_ne : (ASeq (vSeq j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ASeq_pos (vSeq j)).ne'
    calc cSeq j * (ASeq (vSeq j) : ℝ) *
          ∑ r ∈ Finset.range (RSeq j),
            ∫ t in Set.Ioc 0 h,
              centerPoint j r * Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t
        ≤ cSeq j * (ASeq (vSeq j) : ℝ) *
            ∑ r ∈ Finset.range (RSeq j),
              xSeq (vSeq j) * (2 * rhoSeq j) *
                (if xSeq (vSeq j) * (2 : ℝ) ^ r ≤ 3 * h then (2 : ℝ) ^ r + 1 / 2 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hcA_nonneg
      _ = (cSeq j / 8) * (xSeq (vSeq j) * ∑ r ∈ Finset.range (RSeq j),
            (if xSeq (vSeq j) * (2 : ℝ) ^ r ≤ 3 * h then (2 : ℝ) ^ r + 1 / 2 else 0)) := by
          rw [← Finset.mul_sum, rhoSeq_def]
          field_simp [hA_ne]
          ring
      _ ≤ (cSeq j / 8) * (9 * h) :=
          mul_le_mul_of_nonneg_left
            (mul_sum_truncated_two_pow_le (RSeq j) (xSeq_pos (vSeq j)) hh)
            (div_nonneg (cSeq_pos j).le (by norm_num))
      _ = (9 / 8 : ℝ) * cSeq j * h := by ring

/-! ### 4. Tail-Block Estimate `(3 / 28) * cSeq j` and Convergence at the Origin -/

private lemma betaSeq_add_le_mul_four_inv_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    betaSeq (k + m) ≤ betaSeq k * (4 : ℝ)⁻¹ ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hstep : betaSeq (k + n + 1) ≤ betaSeq (k + n) / 4 :=
      betaSeq_succ_le_div_four (by omega : 1 ≤ k + n)
    rw [show k + (n + 1) = k + n + 1 by omega, pow_succ]
    linarith

/-- Tail-block average bound: for every `j ≥ 1` and `h > betaSeq (j + 1)`,
`h⁻¹ * ∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t| ≤ (3 / 28) * cSeq j`. -/
theorem inv_mul_tsum_intervalIntegral_abs_blockFun_le {j : ℕ} (hj : 1 ≤ j) {h : ℝ}
    (hh : betaSeq (j + 1) < h) :
    h⁻¹ * ∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t| ≤ (3 / 28 : ℝ) * cSeq j := by
  have hβ_pos : 0 < betaSeq (j + 1) := betaSeq_pos (Nat.le_succ_of_le hj)
  have hh_pos : 0 < h := hβ_pos.trans hh
  have hgeom_sum : Summable fun m : ℕ ↦
      (3 / 32 : ℝ) * cSeq j * betaSeq (j + 1) * (8 : ℝ)⁻¹ ^ m :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (8 : ℝ)⁻¹ < 1)).mul_left _
  have hterm_le : ∀ m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t| ≤
      (3 / 32 : ℝ) * cSeq j * betaSeq (j + 1) * (8 : ℝ)⁻¹ ^ m := by
    intro m
    have hc_eq : cSeq (j + 1 + m) = (2 : ℝ)⁻¹ * cSeq j * (2 : ℝ)⁻¹ ^ m := by
      rw [cSeq_def, cSeq_def, pow_add, pow_succ]
      ring
    have hβ_le : betaSeq (j + 1 + m) ≤ betaSeq (j + 1) * (4 : ℝ)⁻¹ ^ m :=
      betaSeq_add_le_mul_four_inv_pow (Nat.le_succ_of_le hj) m
    have hc_pos : 0 < cSeq (j + 1 + m) := cSeq_pos (j + 1 + m)
    calc ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t|
        ≤ ∫ t, |blockFun (j + 1 + m) t| :=
          intervalIntegral_abs_blockFun_le_integral (j + 1 + m) hh_pos.le
      _ ≤ (3 / 16 : ℝ) * cSeq (j + 1 + m) * betaSeq (j + 1 + m) :=
          (integral_abs_blockFun_lt_betaSeq (by omega : 1 ≤ j + 1 + m)).le
      _ ≤ (3 / 16 : ℝ) * cSeq (j + 1 + m) * (betaSeq (j + 1) * (4 : ℝ)⁻¹ ^ m) :=
          mul_le_mul_of_nonneg_left hβ_le (mul_nonneg (by norm_num) hc_pos.le)
      _ = (3 / 32 : ℝ) * cSeq j * betaSeq (j + 1) * ((2 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ m) := by
          rw [hc_eq]
          ring
      _ = (3 / 32 : ℝ) * cSeq j * betaSeq (j + 1) * (8 : ℝ)⁻¹ ^ m := by
          rw [← mul_pow]
          norm_num
  have htsum_le : (∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t|) ≤
      (3 / 28 : ℝ) * cSeq j * h := by
    calc (∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t|)
        ≤ ∑' m : ℕ, (3 / 32 : ℝ) * cSeq j * betaSeq (j + 1) * (8 : ℝ)⁻¹ ^ m :=
          (summable_intervalIntegral_abs_blockFun j hh_pos.le).tsum_le_tsum hterm_le hgeom_sum
      _ = (3 / 32 : ℝ) * cSeq j * betaSeq (j + 1) * ∑' m : ℕ, (8 : ℝ)⁻¹ ^ m := tsum_mul_left
      _ = (3 / 28 : ℝ) * cSeq j * betaSeq (j + 1) := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num : (8 : ℝ)⁻¹ < 1)]
          ring
      _ ≤ (3 / 28 : ℝ) * cSeq j * h :=
          mul_le_mul_of_nonneg_left hh.le (mul_nonneg (by norm_num) (cSeq_pos j).le)
  calc h⁻¹ * ∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t|
      ≤ h⁻¹ * ((3 / 28 : ℝ) * cSeq j * h) :=
        mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr hh_pos.le)
    _ = (3 / 28 : ℝ) * cSeq j := by field_simp [hh_pos.ne']

/-- Right-hand average limit `h⁻¹ * ∫ t in (0 : ℝ)..h, |limitG t| → 0` as `h → 0⁺`. -/
theorem tendsto_inv_mul_intervalIntegral_abs_limitG :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in (0 : ℝ)..h, |limitG t|) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc_tendsto : Tendsto (fun k : ℕ ↦ (69 / 56 : ℝ) * cSeq k) atTop (𝓝 0) := by
    simpa only [cSeq_def, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (69 / 56 : ℝ)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hc_tendsto.eventually (gt_mem_nhds hε))
  set J := max J₀ 1
  have hJ1 : 1 ≤ J := le_max_right J₀ 1
  filter_upwards [Ioo_mem_nhdsGT (betaSeq_pos hJ1)] with h hh
  have hh_le_one : h ≤ 1 := hh.2.le.trans (betaSeq_le_one hJ1)
  obtain ⟨j, hj1, hj_lt, hj_ge⟩ := exists_betaSeq_lt_le hh.1 hh_le_one
  have hJj : J ≤ j := le_of_betaSeq_succ_lt_of_le_betaSeq hh.2.le hj_lt
  have hnonneg : 0 ≤ h⁻¹ * ∫ t in (0 : ℝ)..h, |limitG t| :=
    mul_nonneg (inv_nonneg.mpr hh.1.le)
      (intervalIntegral.integral_nonneg hh.1.le fun _ _ ↦ abs_nonneg _)
  have hup : h⁻¹ * ∫ t in (0 : ℝ)..h, |limitG t| ≤ (69 / 56 : ℝ) * cSeq j := by
    calc h⁻¹ * ∫ t in (0 : ℝ)..h, |limitG t|
        ≤ h⁻¹ * ((∫ t in (0 : ℝ)..h, |blockFun j t|) +
            ∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t|) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral_abs_limitG_le_split hj1 hh.1.le hj_ge) (inv_nonneg.mpr hh.1.le)
      _ = h⁻¹ * (∫ t in (0 : ℝ)..h, |blockFun j t|) +
            h⁻¹ * ∑' m : ℕ, ∫ t in (0 : ℝ)..h, |blockFun (j + 1 + m) t| := mul_add _ _ _
      _ ≤ (9 / 8 : ℝ) * cSeq j + (3 / 28 : ℝ) * cSeq j :=
          add_le_add (inv_mul_intervalIntegral_abs_blockFun_le hj1 hh.1)
            (inv_mul_tsum_intervalIntegral_abs_blockFun_le hj1 hj_lt)
      _ = (69 / 56 : ℝ) * cSeq j := by ring
  have hlt_ε : (69 / 56 : ℝ) * cSeq j < ε := hJ₀ j ((le_max_left J₀ 1).trans hJj)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hup.trans_lt hlt_ε

/-! ### 5. Circle and Real Lebesgue-Point Properties of `belinskyFun` at `0` -/

/-- The origin `0 : AddCircle (2 * Real.pi)` is a circle Lebesgue point of
`Papers.arxiv_2608_30575.belinskyComplexFun`. -/
theorem isCircleLebesguePoint_belinskyComplexFun_zero :
    IsCircleLebesguePoint belinskyComplexFun 0 := by
  rw [belinskyComplexFun_def]
  refine isCircleLebesguePoint_ofReal_zero_of_even integrable_belinskyFun belinskyFun_even ?_
  refine tendsto_inv_mul_intervalIntegral_abs_limitG.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with h hh
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hh.1.le] at ht
  rw [belinskyFun_coe_of_mem_Icc_nonneg ⟨ht.1, ht.2.trans hh.2.le⟩, belinskyFun_zero, sub_zero]

/-- Symmetric interval-average convergence
`(2 * h)⁻¹ * ∫ t in (-h)..h, |belinskyFun t - belinskyFun 0| → 0` as `h → 0⁺`. -/
theorem tendsto_symm_average_belinskyFun_zero :
    Tendsto (fun h : ℝ ↦
      (2 * h)⁻¹ * ∫ t in (-h)..h, |belinskyFun (t : AddCircle (2 * Real.pi)) - belinskyFun 0|)
      (𝓝[>] 0) (𝓝 0) := by
  refine (isCircleLebesguePoint_zero_iff.mp isCircleLebesguePoint_belinskyComplexFun_zero).congr
    fun h ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [belinskyComplexFun_apply, belinskyComplexFun_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- The open-ball precise representative `Papers.arxiv_2608_30575.preciseRep volume` of the
`2π`-periodic real lift `t ↦ belinskyFun (t : AddCircle (2 * Real.pi))` at `0 : ℝ` equals `0`. -/
theorem preciseRep_belinskyFun_zero :
    preciseRep volume (fun t : ℝ ↦ belinskyFun (t : AddCircle (2 * Real.pi))) 0 =
      0 := by
  have hx : IsCircleLebesguePoint (fun y ↦ (belinskyFun y : ℂ)) 0 := by
    rw [← belinskyComplexFun_def]
    exact isCircleLebesguePoint_belinskyComplexFun_zero
  have hx₀ : ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by simp
  rw [preciseRep_lift_of_isCircleLebesguePoint integrable_belinskyFun hx hx₀, belinskyFun_zero]

/-- The origin `0 : ℝ` is a Euclidean open-ball Lebesgue point
(`Papers.arxiv_2608_30575.IsLebesguePoint`) of the `2π`-periodic real lift
`t ↦ belinskyFun (t : AddCircle (2 * Real.pi))`. -/
theorem isLebesguePoint_belinskyFun_zero :
    IsLebesguePoint volume
      (fun t : ℝ ↦ belinskyFun (t : AddCircle (2 * Real.pi))) 0 := by
  have hx : IsCircleLebesguePoint (fun y ↦ (belinskyFun y : ℂ)) 0 := by
    rw [← belinskyComplexFun_def]
    exact isCircleLebesguePoint_belinskyComplexFun_zero
  exact isLebesguePoint_lift_of_isCircleLebesguePoint integrable_belinskyFun hx (by simp)

end Papers.arxiv_2608_30575

end
