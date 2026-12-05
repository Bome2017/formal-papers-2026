module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subsequence-to-Full-Sequence Sandwich Lemma for Weak Pair Correlation

This module proves that convergence of the weak $\gamma$-pair correlation function
$R_{M_m}(\gamma, q, \delta) \to L q$ along a monotone sequence $M_m \to \infty$ satisfying
$M_{m+1} / M_m \to 1$ for every positive rational $q \in \mathbb{Q}_{>0}$ implies convergence of
$R_N(\gamma, s, \delta) \to L s$ along the full sequence $N \to \infty$ for every positive real
$s > 0$, both on `UnitAddCircle` and on `ℝ`.

## Main declarations

- `Papers.«arxiv-2607.10773».tendsto_circleWeakPairCorrFn_of_subseq`
- `Papers.«arxiv-2607.10773».tendsto_weakPairCorrFn_of_subseq`

## Source correspondence

- Section 3 (line 633) and Section 4 (lines 914–916): extending almost-sure convergence of
  $R_N(\gamma, s, \delta)$ from a dense-ratio subsequence $M_m$ ($M_{m+1} / M_m \to 1$) to the
  full limit $N \to \infty$.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2607_10773

private lemma card_offDiag_circle_mono {x : ℕ → UnitAddCircle} {γ : UnitAddCircle}
    {M N : ℕ} (hMN : M ≤ N) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ((Finset.Icc 1 M).offDiag.filter fun p ↦ ‖x p.1 - x p.2 - γ‖ ≤ r₁).card ≤
      ((Finset.Icc 1 N).offDiag.filter fun p ↦ ‖x p.1 - x p.2 - γ‖ ≤ r₂).card := by
  refine card_le_card fun p hp ↦ ?_
  simp only [mem_filter, mem_offDiag, mem_Icc] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hMN⟩, ⟨hp.1.2.1.1, hp.1.2.1.2.trans hMN⟩, hp.1.2.2⟩,
    hp.2.trans hr⟩

/-- If $M : \mathbb{N} \to \mathbb{N}$ is monotone with $M_m \to \infty$ and $M_{m+1} / M_m \to 1$,
and $R_{M_m}(\gamma, q, \delta) \to L q$ for every positive rational $q \in \mathbb{Q}_{>0}$, then
$R_N(\gamma, s, \delta) \to L s$ as $N \to \infty$ for every positive real $s > 0$. -/
theorem tendsto_circleWeakPairCorrFn_of_subseq {x : ℕ → UnitAddCircle} {γ : UnitAddCircle}
    {δ L : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hL0 : 0 ≤ L)
    {M : ℕ → ℕ} (hM_mono : Monotone M) (hM_top : Tendsto M atTop atTop)
    (hM_ratio : Tendsto (fun m : ℕ ↦ (M (m + 1) : ℝ) / (M m : ℝ)) atTop (nhds 1))
    (h_rat : ∀ q : ℚ, 0 < q →
      Tendsto (fun m : ℕ ↦ circleWeakPairCorrFn x γ (q : ℝ) δ (M m)) atTop (nhds (L * (q : ℝ)))) :
    ∀ s : ℝ, 0 < s → Tendsto (circleWeakPairCorrFn x γ s δ) atTop (nhds (L * s)) := by
  classical
  intro s hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (1 / 2) (ε / (4 * (L * s + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (show s * (1 - η / 2) < s by nlinarith)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show s < s * (1 + η / 2) by nlinarith)
  have hq₁_pos : (0 : ℚ) < q₁ := by
    exact_mod_cast (show (0 : ℝ) < (q₁ : ℝ) by nlinarith)
  have hq₂_pos : (0 : ℚ) < q₂ := by
    exact_mod_cast (show (0 : ℝ) < (q₂ : ℝ) by linarith)
  have hq₁_ratio : (q₁ : ℝ) / s < 1 := (div_lt_one hs).mpr hq₁_gt
  have hq₂_ratio : 1 < (q₂ : ℝ) / s := (one_lt_div hs).mpr hq₂_gt
  have hM_pos : ∀ᶠ m : ℕ in atTop, 1 ≤ M m := hM_top.eventually_ge_atTop 1
  have hpow_hi :
      Tendsto (fun m : ℕ ↦ ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (2 - δ)) atTop (nhds 1) := by
    simpa only [Real.one_rpow] using
      Filter.Tendsto.rpow hM_ratio (tendsto_const_nhds (x := 2 - δ)) (Or.inl one_ne_zero)
  have hpow_lo :
      Tendsto (fun m : ℕ ↦ ((M m : ℝ) / (M (m + 1) : ℝ)) ^ (2 - δ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (M m : ℝ) / (M (m + 1) : ℝ)) atTop (nhds 1) := by
      simpa only [inv_div, inv_one] using hM_ratio.inv₀ one_ne_zero
    simpa only [Real.one_rpow] using
      Filter.Tendsto.rpow hinv (tendsto_const_nhds (x := 2 - δ)) (Or.inl one_ne_zero)
  have hpow_δ :
      Tendsto (fun m : ℕ ↦ ((M (m + 1) : ℝ) / (M m : ℝ)) ^ δ) atTop (nhds 1) := by
    simpa only [Real.one_rpow] using
      Filter.Tendsto.rpow hM_ratio (tendsto_const_nhds (x := δ)) (Or.inl one_ne_zero)
  have h_ev_m : ∀ᶠ m : ℕ in atTop,
      1 ≤ M m ∧
      ((M (m + 1) : ℝ) / (M m : ℝ)) ^ δ ≤ (q₂ : ℝ) / s ∧
      (q₁ : ℝ) / s ≤ ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (-δ) ∧
      ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (2 - δ) ≤ 1 + η ∧
      1 - η ≤ ((M m : ℝ) / (M (m + 1) : ℝ)) ^ (2 - δ) ∧
      |circleWeakPairCorrFn x γ (q₁ : ℝ) δ (M m) - L * (q₁ : ℝ)| < ε / 4 ∧
      |circleWeakPairCorrFn x γ (q₂ : ℝ) δ (M (m + 1)) - L * (q₂ : ℝ)| < ε / 4 := by
    have h1 := hM_pos
    have h2 : ∀ᶠ m : ℕ in atTop, ((M (m + 1) : ℝ) / (M m : ℝ)) ^ δ ≤ (q₂ : ℝ) / s :=
      hpow_δ.eventually (Iic_mem_nhds hq₂_ratio)
    have h3 : ∀ᶠ m : ℕ in atTop, (q₁ : ℝ) / s ≤ ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (-δ) := by
      have hnegδ :
          Tendsto (fun m : ℕ ↦ ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (-δ)) atTop (nhds 1) := by
        simpa only [Real.one_rpow] using
          Filter.Tendsto.rpow hM_ratio (tendsto_const_nhds (x := -δ)) (Or.inl one_ne_zero)
      exact hnegδ.eventually (Ici_mem_nhds hq₁_ratio)
    have h4 : ∀ᶠ m : ℕ in atTop, ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (2 - δ) ≤ 1 + η :=
      hpow_hi.eventually (Iic_mem_nhds (by linarith))
    have h5 : ∀ᶠ m : ℕ in atTop, 1 - η ≤ ((M m : ℝ) / (M (m + 1) : ℝ)) ^ (2 - δ) :=
      hpow_lo.eventually (Ici_mem_nhds (by linarith))
    have h6 : ∀ᶠ m : ℕ in atTop,
        |circleWeakPairCorrFn x γ (q₁ : ℝ) δ (M m) - L * (q₁ : ℝ)| < ε / 4 := by
      have hev := eventually_atTop.mpr
        (Metric.tendsto_atTop.mp (h_rat q₁ hq₁_pos) (ε / 4) (by positivity))
      filter_upwards [hev] with m hm
      simpa only [Real.dist_eq] using hm
    have h7 : ∀ᶠ m : ℕ in atTop,
        |circleWeakPairCorrFn x γ (q₂ : ℝ) δ (M (m + 1)) - L * (q₂ : ℝ)| < ε / 4 := by
      have hshift : Tendsto (fun m : ℕ ↦ circleWeakPairCorrFn x γ (q₂ : ℝ) δ (M (m + 1)))
          atTop (nhds (L * (q₂ : ℝ))) :=
        (h_rat q₂ hq₂_pos).comp (tendsto_add_atTop_nat 1)
      have hev := eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hshift (ε / 4) (by positivity))
      filter_upwards [hev] with m hm
      simpa only [Real.dist_eq] using hm
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with m a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp h_ev_m
  refine ⟨M m₀ + 1, fun N hN ↦ ?_⟩
  have hN_gt : M m₀ < N := by omega
  let hex : ∃ k : ℕ, N < M k := (hM_top.eventually_gt_atTop N).exists
  let k_min : ℕ := Nat.find hex
  let m : ℕ := k_min - 1
  have hk_min : N < M k_min := Nat.find_spec hex
  have hk_pos : 1 ≤ k_min := by
    by_contra! h0
    have heq0 : k_min = 0 := by omega
    rw [heq0] at hk_min
    have : M 0 ≤ M m₀ := hM_mono (Nat.zero_le m₀)
    omega
  have hm_succ : m + 1 = k_min := by omega
  have hm_ge : m₀ ≤ m := by
    by_contra! hlt_m
    have hle_succ : m + 1 ≤ m₀ := by omega
    have hle_M : M (m + 1) ≤ M m₀ := hM_mono hle_succ
    rw [hm_succ] at hle_M
    linarith
  have hMN_lo : M m ≤ N := by
    by_contra! hgt_m
    have hfind_le : k_min ≤ m := Nat.find_min' hex hgt_m
    omega
  have hMN_hi : N ≤ M (m + 1) := by
    rw [hm_succ]; exact hk_min.le
  obtain ⟨hMm_pos, h_d2, h_d1, h_hi, h_lo, h_q1, h_q2⟩ := hm₀ m hm_ge
  have hMm_posR : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr hMm_pos
  have hMN_loR : (M m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN_lo
  have hMN_hiR : (N : ℝ) ≤ (M (m + 1) : ℝ) := Nat.cast_le.mpr hMN_hi
  have hN_posR : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hMm_posR hMN_loR
  have hMm1_posR : (0 : ℝ) < (M (m + 1) : ℝ) := lt_of_lt_of_le hN_posR hMN_hiR
  have hr_hi : s / (N : ℝ) ^ δ ≤ (q₂ : ℝ) / (M (m + 1) : ℝ) ^ δ := by
    have h1 : (M m : ℝ) ^ δ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow hMm_posR.le hMN_loR hδ0.le
    have h2 : s / (N : ℝ) ^ δ ≤ s / (M m : ℝ) ^ δ :=
      div_le_div_of_nonneg_left hs.le (Real.rpow_pos_of_pos hMm_posR δ) h1
    have h3 : s / (M m : ℝ) ^ δ ≤ (q₂ : ℝ) / (M (m + 1) : ℝ) ^ δ := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hMm_posR δ) (Real.rpow_pos_of_pos hMm1_posR δ)]
      have hmul :
          ((M (m + 1) : ℝ) / (M m : ℝ)) ^ δ * (M m : ℝ) ^ δ = (M (m + 1) : ℝ) ^ δ := by
        rw [← Real.mul_rpow (by positivity) hMm_posR.le, div_mul_cancel₀ _ hMm_posR.ne']
      calc s * (M (m + 1) : ℝ) ^ δ
          = s * (((M (m + 1) : ℝ) / (M m : ℝ)) ^ δ * (M m : ℝ) ^ δ) := by rw [hmul]
        _ ≤ s * (((q₂ : ℝ) / s) * (M m : ℝ) ^ δ) := by gcongr
        _ = (q₂ : ℝ) * (M m : ℝ) ^ δ := by field_simp [hs.ne']
    exact h2.trans h3
  have hR_upper : circleWeakPairCorrFn x γ s δ N ≤
      ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (2 - δ) *
        circleWeakPairCorrFn x γ (q₂ : ℝ) δ (M (m + 1)) := by
    simp only [circleWeakPairCorrFn_def]
    have hcard :
        (((Finset.Icc 1 N).offDiag.filter fun p ↦ ‖x p.1 - x p.2 - γ‖ ≤ s / (N : ℝ) ^ δ).card : ℝ) ≤
        (((Finset.Icc 1 (M (m + 1))).offDiag.filter fun p ↦
          ‖x p.1 - x p.2 - γ‖ ≤ (q₂ : ℝ) / (M (m + 1) : ℝ) ^ δ).card : ℝ) := by
      exact_mod_cast card_offDiag_circle_mono hMN_hi hr_hi
    have hden : (M m : ℝ) ^ (2 - δ) ≤ (N : ℝ) ^ (2 - δ) :=
      Real.rpow_le_rpow hMm_posR.le hMN_loR (by linarith)
    have hdiv1 :
        (((Finset.Icc 1 N).offDiag.filter fun p ↦ ‖x p.1 - x p.2 - γ‖ ≤ s / (N : ℝ) ^ δ).card : ℝ) /
          (N : ℝ) ^ (2 - δ) ≤
        (((Finset.Icc 1 (M (m + 1))).offDiag.filter fun p ↦
          ‖x p.1 - x p.2 - γ‖ ≤ (q₂ : ℝ) / (M (m + 1) : ℝ) ^ δ).card : ℝ) /
          (M m : ℝ) ^ (2 - δ) :=
      div_le_div₀ (by positivity) hcard (Real.rpow_pos_of_pos hMm_posR _) hden
    refine hdiv1.trans (le_of_eq ?_)
    have hpow_eq : ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (2 - δ) =
        (M (m + 1) : ℝ) ^ (2 - δ) / (M m : ℝ) ^ (2 - δ) :=
      Real.div_rpow hMm1_posR.le hMm_posR.le _
    rw [hpow_eq, div_mul_div_comm, mul_comm ((M (m + 1) : ℝ) ^ (2 - δ)),
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hMm1_posR _).ne']
  have hr_lo : (q₁ : ℝ) / (M m : ℝ) ^ δ ≤ s / (N : ℝ) ^ δ := by
    have h1 : (N : ℝ) ^ δ ≤ (M (m + 1) : ℝ) ^ δ := Real.rpow_le_rpow hN_posR.le hMN_hiR hδ0.le
    have h2 : s / (M (m + 1) : ℝ) ^ δ ≤ s / (N : ℝ) ^ δ :=
      div_le_div_of_nonneg_left hs.le (Real.rpow_pos_of_pos hN_posR δ) h1
    have h3 : (q₁ : ℝ) / (M m : ℝ) ^ δ ≤ s / (M (m + 1) : ℝ) ^ δ := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hMm_posR δ) (Real.rpow_pos_of_pos hMm1_posR δ)]
      have hmul : ((M (m + 1) : ℝ) / (M m : ℝ)) ^ (-δ) * (M (m + 1) : ℝ) ^ δ =
          (M m : ℝ) ^ δ := by
        rw [Real.div_rpow hMm1_posR.le hMm_posR.le, Real.rpow_neg hMm1_posR.le,
          Real.rpow_neg hMm_posR.le]
        field_simp [(Real.rpow_pos_of_pos hMm_posR δ).ne',
          (Real.rpow_pos_of_pos hMm1_posR δ).ne']
      calc (q₁ : ℝ) * (M (m + 1) : ℝ) ^ δ
          ≤ (((q₁ : ℝ) / s) * s) * (M (m + 1) : ℝ) ^ δ := by rw [div_mul_cancel₀ _ hs.ne']
        _ ≤ (((M (m + 1) : ℝ) / (M m : ℝ)) ^ (-δ) * s) * (M (m + 1) : ℝ) ^ δ := by gcongr
        _ = s * (((M (m + 1) : ℝ) / (M m : ℝ)) ^ (-δ) * (M (m + 1) : ℝ) ^ δ) := by ring
        _ = s * (M m : ℝ) ^ δ := by rw [hmul]
    exact h3.trans h2
  have hR_lower :
      ((M m : ℝ) / (M (m + 1) : ℝ)) ^ (2 - δ) * circleWeakPairCorrFn x γ (q₁ : ℝ) δ (M m) ≤
        circleWeakPairCorrFn x γ s δ N := by
    simp only [circleWeakPairCorrFn_def]
    have hcard :
        (((Finset.Icc 1 (M m)).offDiag.filter fun p ↦
          ‖x p.1 - x p.2 - γ‖ ≤ (q₁ : ℝ) / (M m : ℝ) ^ δ).card : ℝ) ≤
        (((Finset.Icc 1 N).offDiag.filter fun p ↦
          ‖x p.1 - x p.2 - γ‖ ≤ s / (N : ℝ) ^ δ).card : ℝ) := by
      exact_mod_cast card_offDiag_circle_mono hMN_lo hr_lo
    have hden : (N : ℝ) ^ (2 - δ) ≤ (M (m + 1) : ℝ) ^ (2 - δ) :=
      Real.rpow_le_rpow hN_posR.le hMN_hiR (by linarith)
    have hdiv1 :
        (((Finset.Icc 1 (M m)).offDiag.filter fun p ↦
          ‖x p.1 - x p.2 - γ‖ ≤ (q₁ : ℝ) / (M m : ℝ) ^ δ).card : ℝ) /
          (M (m + 1) : ℝ) ^ (2 - δ) ≤
        (((Finset.Icc 1 N).offDiag.filter fun p ↦
          ‖x p.1 - x p.2 - γ‖ ≤ s / (N : ℝ) ^ δ).card : ℝ) /
          (N : ℝ) ^ (2 - δ) :=
      div_le_div₀ (by positivity) hcard (Real.rpow_pos_of_pos hN_posR _) hden
    refine (le_of_eq ?_).trans hdiv1
    have hpow_eq : ((M m : ℝ) / (M (m + 1) : ℝ)) ^ (2 - δ) =
        (M m : ℝ) ^ (2 - δ) / (M (m + 1) : ℝ) ^ (2 - δ) :=
      Real.div_rpow hMm_posR.le hMm1_posR.le _
    rw [hpow_eq, div_mul_div_comm, mul_comm ((M m : ℝ) ^ (2 - δ)),
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hMm_posR _).ne']
  have hq2_val : circleWeakPairCorrFn x γ (q₂ : ℝ) δ (M (m + 1)) < L * (q₂ : ℝ) + ε / 4 := by
    linarith [(abs_lt.mp h_q2).2]
  have hq1_val : L * (q₁ : ℝ) - ε / 4 < circleWeakPairCorrFn x γ (q₁ : ℝ) δ (M m) := by
    linarith [(abs_lt.mp h_q1).1]
  have hq2_nn : 0 ≤ circleWeakPairCorrFn x γ (q₂ : ℝ) δ (M (m + 1)) :=
    circleWeakPairCorrFn_nonneg _ _ _ _ _
  have hq1_nn : 0 ≤ circleWeakPairCorrFn x γ (q₁ : ℝ) δ (M m) :=
    circleWeakPairCorrFn_nonneg _ _ _ _ _
  have hη_bound : η * (L * s + 1) ≤ ε / 4 := by
    have : η ≤ ε / (4 * (L * s + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < 4 * (L * s + 1) := by positivity
    rw [le_div_iff₀ hpos] at this
    linarith
  have hLs_nn : 0 ≤ L * s := mul_nonneg hL0 hs.le
  have hη_sq : η ^ 2 ≤ η := by
    have : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith [sq η]
  have h_up : circleWeakPairCorrFn x γ s δ N - L * s < ε := by
    have h1 : circleWeakPairCorrFn x γ s δ N ≤ (1 + η) * (L * (q₂ : ℝ) + ε / 4) :=
      hR_upper.trans (mul_le_mul h_hi hq2_val.le hq2_nn (by linarith))
    have h2 : L * (q₂ : ℝ) ≤ L * s * (1 + η / 2) := by
      have := mul_le_mul_of_nonneg_left hq₂_lt.le hL0
      linarith
    have h3 : (1 + η) * (L * (q₂ : ℝ) + ε / 4) ≤ (1 + η) * (L * s * (1 + η / 2) + ε / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : (1 + η) * (L * s * (1 + η / 2) + ε / 4) =
        L * s + (3 / 2) * η * (L * s) + (1 / 2) * (η ^ 2 * (L * s)) + (1 + η) * (ε / 4) := by
      ring
    have h5 : η ^ 2 * (L * s) ≤ η * (L * s) := mul_le_mul_of_nonneg_right hη_sq hLs_nn
    have h6 : (1 + η) * (ε / 4) ≤ (3 / 2) * (ε / 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h_dn : -ε < circleWeakPairCorrFn x γ s δ N - L * s := by
    have h1 : (1 - η) * max 0 (L * (q₁ : ℝ) - ε / 4) ≤ circleWeakPairCorrFn x γ s δ N := by
      refine (mul_le_mul h_lo ?_ (le_max_left _ _) (by linarith)).trans hR_lower
      exact max_le hq1_nn hq1_val.le
    have h2 : (1 - η) * (L * (q₁ : ℝ) - ε / 4) ≤ (1 - η) * max 0 (L * (q₁ : ℝ) - ε / 4) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    have h3 : L * s * (1 - η / 2) ≤ L * (q₁ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq₁_lt.le hL0
      linarith
    have h4 : (1 - η) * (L * s * (1 - η / 2) - ε / 4) ≤ (1 - η) * (L * (q₁ : ℝ) - ε / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : (1 - η) * (L * s * (1 - η / 2) - ε / 4) =
        L * s - (3 / 2) * η * (L * s) + (1 / 2) * (η ^ 2 * (L * s)) - (1 - η) * (ε / 4) := by
      ring
    have h6 : 0 ≤ η ^ 2 * (L * s) := mul_nonneg (sq_nonneg η) hLs_nn
    have h7 : (1 - η) * (ε / 4) ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_right (show 1 - η ≤ 1 by linarith) (show 0 ≤ ε / 4 by positivity)
      linarith
    linarith
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨h_dn, h_up⟩

/-- Real-sequence version of `tendsto_circleWeakPairCorrFn_of_subseq`. -/
theorem tendsto_weakPairCorrFn_of_subseq {x : ℕ → ℝ} {γ δ L : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hL0 : 0 ≤ L)
    {M : ℕ → ℕ} (hM_mono : Monotone M) (hM_top : Tendsto M atTop atTop)
    (hM_ratio : Tendsto (fun m : ℕ ↦ (M (m + 1) : ℝ) / (M m : ℝ)) atTop (nhds 1))
    (h_rat : ∀ q : ℚ, 0 < q →
      Tendsto (fun m : ℕ ↦ weakPairCorrFn x γ (q : ℝ) δ (M m)) atTop (nhds (L * (q : ℝ)))) :
    ∀ s : ℝ, 0 < s → Tendsto (weakPairCorrFn x γ s δ) atTop (nhds (L * s)) := by
  intro s hs
  have heq : ∀ s' : ℝ, weakPairCorrFn x γ s' δ =
      circleWeakPairCorrFn (fun n ↦ (x n : UnitAddCircle)) (γ : UnitAddCircle) s' δ :=
    fun s' ↦ funext fun N ↦ (circleWeakPairCorrFn_coe_real x γ s' δ N).symm
  rw [heq s]
  exact tendsto_circleWeakPairCorrFn_of_subseq hδ0 hδ1 hL0 hM_mono hM_top hM_ratio
    (fun q hq ↦ by simpa only [heq (q : ℝ)] using h_rat q hq) s hs

end Papers.arxiv_2607_10773
