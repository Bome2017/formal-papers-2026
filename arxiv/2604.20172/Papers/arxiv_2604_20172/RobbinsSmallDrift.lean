module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20172.RobbinsPrior

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimal Bet Characterization and Small-Drift Regret Bounds

Characterizes interior, boundary, and zero-drift hindsight-optimal bets `optimalBet` via first-
and second-order calculus of `logSingleBetWealth`, and proves the small-drift regret upper bounds
(`|S_n| < √(2 V_n)`) for the modified Robbins mixture from Appendix A of `arXiv:2604.20172v3`.

## Main declarations

* Optimal-bet characterization:
  `optimalBet_interior_bounds`, `optimalBet_interior_mul_partialDrift_nonpos`,
  `optimalBet_boundary_bounds`, `optimalBet_eq_zero_of_partialDrift_eq_zero`.
* Logarithmic upper bound on `-ln (π(t) |t|)` and small-drift regret bounds:
  `neg_log_robbinsPrior_mul_abs_le`,
  `robbinsMixture_regret_smallDrift_interior_alphaSide`,
  `robbinsMixture_regret_smallDrift_interior`,
  `robbinsMixture_regret_smallDrift_boundary_alphaSide`,
  `robbinsMixture_regret_smallDrift_boundary`.

## Source correspondence (`Bounded_CR_Appendix.tex`)

* Appendix A (`\label{lem:boundlambdastar}`, lines 165–186): `optimalBet_interior_bounds`,
  `optimalBet_interior_mul_partialDrift_nonpos`, and
  `optimalBet_eq_zero_of_partialDrift_eq_zero`.
* Appendix A (`\label{lem:boundryimpliesratiobound}`, lines 220–223):
  `optimalBet_boundary_bounds`.
* Appendix A (`\label{lem:bound_smalldrift_interior}`, lines 265–272):
  `robbinsMixture_regret_smallDrift_interior_alphaSide` and
  `robbinsMixture_regret_smallDrift_interior`.
* Appendix A (`\label{lem:bound_smalldrift_bdry}`, lines 407–413):
  `robbinsMixture_regret_smallDrift_boundary_alphaSide` and
  `robbinsMixture_regret_smallDrift_boundary`.

## Formalization notes

In `optimalBet_boundary_bounds`, the hypothesis
`0 < intrinsicVariance X m₀ n` guards against the degenerate `V_n = 0` case where `S_n = 0` and
the ratio `V_n / |S_n|` has a zero denominator.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory Real
open scoped Topology

/-! ### Optimal-bet characterization -/

private lemma one_sub_pos_on_zero_bet {X : ℕ → ℝ} {m₀ lam u : ℝ} {n i : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ j < n, X j ∈ Set.Icc (0 : ℝ) 1)
    (hint : lam ∈ betIntervalInterior m₀) (hu : u ∈ Set.Icc (min 0 lam) (max 0 lam))
    (hi : i < n) : 0 < 1 - u * (X i - m₀) := by
  have hu_int : u ∈ betIntervalInterior m₀ := by
    rw [mem_betIntervalInterior_iff] at hint ⊢
    rcases le_total 0 lam with h0l | hl0
    · rw [min_eq_left h0l, max_eq_right h0l] at hu
      exact ⟨(neg_lt_zero.mpr (one_div_pos.mpr hm0)).trans_le hu.1, hu.2.trans_lt hint.2⟩
    · rw [min_eq_right hl0, max_eq_left hl0] at hu
      exact ⟨hint.1.trans_le hu.1, hu.2.trans_lt (one_div_pos.mpr (sub_pos.mpr hm1))⟩
  exact one_sub_mul_pos_of_interior hm0 hm1 hu_int (hX i hi)

private lemma mvt_logSingleBetWealthDeriv {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hint : lam ∈ betIntervalInterior m₀) (hne : lam ≠ 0) :
    ∃ c ∈ Set.Ioo (min 0 lam) (max 0 lam),
      logSingleBetWealthDeriv X m₀ lam n + partialDrift X m₀ n =
        lam * logSingleBetWealthDeriv2 X m₀ c n := by
  let f' : ℝ → ℝ := fun t ↦ logSingleBetWealthDeriv X m₀ t n
  let f'' : ℝ → ℝ := fun t ↦ logSingleBetWealthDeriv2 X m₀ t n
  have hf0 : f' 0 = -partialDrift X m₀ n := by
    simp [f', logSingleBetWealthDeriv_def, partialDrift_def]
  have hpos_cc : ∀ u ∈ Set.Icc (min 0 lam) (max 0 lam), ∀ i < n, 0 < 1 - u * (X i - m₀) :=
    fun u hu i hi ↦ one_sub_pos_on_zero_bet hm0 hm1 hX hint hu hi
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [min_eq_right hneg.le, max_eq_left hneg.le] at hpos_cc ⊢
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' hneg
      (continuousOn_logSingleBetWealthDeriv hpos_cc)
      (fun u hu ↦ hasDerivAt_logSingleBetWealthDeriv (hpos_cc u ⟨hu.1.le, hu.2.le⟩))
    have hmul := (eq_div_iff (sub_ne_zero.mpr hneg.ne')).mp hslope
    exact ⟨c, hc, by linarith [hf0]⟩
  · rw [min_eq_left hpos.le, max_eq_right hpos.le] at hpos_cc ⊢
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' hpos
      (continuousOn_logSingleBetWealthDeriv hpos_cc)
      (fun u hu ↦ hasDerivAt_logSingleBetWealthDeriv (hpos_cc u ⟨hu.1.le, hu.2.le⟩))
    have hmul := (eq_div_iff (sub_ne_zero.mpr hpos.ne')).mp hslope
    exact ⟨c, hc, by linarith [hf0]⟩

/-- Sign and magnitude bounds for an interior hindsight-optimal bet `λ^*_n ∈ I^\circ_{m₀}` when
the cumulative centered drift `S_n` is nonzero. -/
theorem optimalBet_interior_bounds {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hint : optimalBet X m₀ n ∈ betIntervalInterior m₀) (hS : partialDrift X m₀ n ≠ 0) :
    optimalBet X m₀ n * partialDrift X m₀ n < 0 ∧
      (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) *
          (1 - alphaSide m₀ (optimalBet X m₀ n) * |optimalBet X m₀ n|) ^ 2 ≤
        |optimalBet X m₀ n| ∧
      |optimalBet X m₀ n| ≤
        (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) *
          (1 + betaSide m₀ (optimalBet X m₀ n) * |optimalBet X m₀ n|) ^ 2 ∧
      |partialDrift X m₀ n| /
          (intrinsicVariance X m₀ n +
            2 * alphaSide m₀ (optimalBet X m₀ n) * |partialDrift X m₀ n|) ≤
        |optimalBet X m₀ n| := by
  set lam := optimalBet X m₀ n
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  set αs := alphaSide m₀ lam
  set βs := betaSide m₀ lam
  have hne : lam ≠ 0 := fun h0 ↦ hS (by
    have hd := logSingleBetWealthDeriv_optimalBet_eq_zero hm0 hm1 hX hint
    change logSingleBetWealthDeriv X m₀ lam n = 0 at hd
    rw [h0, logSingleBetWealthDeriv_def] at hd
    simp only [zero_mul, sub_zero, div_one, neg_eq_zero] at hd; exact hd)
  obtain ⟨c, hc, hderiv⟩ := mvt_logSingleBetWealthDeriv hm0 hm1 hX hint hne
  have hd0 := logSingleBetWealthDeriv_optimalBet_eq_zero hm0 hm1 hX hint
  set D : ℝ := ∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - c * (X i - m₀)) ^ 2
  have hS_eq : S = -lam * D := by
    rw [logSingleBetWealthDeriv2_def] at hderiv
    change logSingleBetWealthDeriv X m₀ lam n + S = lam * (-D) at hderiv; linarith
  have hV_pos : 0 < V :=
    (intrinsicVariance_nonneg X m₀ n).lt_of_ne' fun hV0 ↦
      hS (partialDrift_eq_zero_of_intrinsicVariance_eq_zero hV0)
  have hD_pos : 0 < D := by
    obtain ⟨i₀, hi₀, hsq0⟩ := (sum_pos_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hV_pos
    have hpos_i₀ := one_sub_pos_on_zero_bet hm0 hm1 hX hint (Set.Ioo_subset_Icc_self hc)
      (mem_range.mp hi₀)
    exact (div_pos hsq0 (sq_pos_of_pos hpos_i₀)).trans_le
      (single_le_sum (f := fun i ↦ (X i - m₀) ^ 2 / (1 - c * (X i - m₀)) ^ 2)
        (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hi₀)
  have hden1 : 0 < 1 - αs * |lam| := by
    simpa [mul_comm] using sub_pos.mpr (abs_mul_alphaSide_lt_one_of_mem_interior hm0 hm1 hint)
  have hden2 : 0 < 1 + βs * |lam| := by have := betaSide_pos hm0 hm1 lam; positivity
  have hD_le : D ≤ V / (1 - αs * |lam|) ^ 2 := by
    change D ≤ intrinsicVariance X m₀ n / (1 - αs * |lam|) ^ 2
    rw [intrinsicVariance_def, sum_div]
    refine sum_le_sum fun i hi ↦ div_le_div_of_nonneg_left (sq_nonneg _)
      (sq_pos_of_pos hden1) (sq_le_sq'
        (by have := one_sub_pos_on_zero_bet hm0 hm1 hX hint (Set.Ioo_subset_Icc_self hc)
              (mem_range.mp hi); linarith)
        (one_sub_mul_bounds_between hm0 hm1 (hX i (mem_range.mp hi))
          (Set.Ioo_subset_Icc_self hc)).1)
  have hD_ge : V / (1 + βs * |lam|) ^ 2 ≤ D := by
    change intrinsicVariance X m₀ n / (1 + βs * |lam|) ^ 2 ≤ D
    rw [intrinsicVariance_def, sum_div]
    refine sum_le_sum fun i hi ↦ div_le_div_of_nonneg_left (sq_nonneg _)
      (sq_pos_of_pos (one_sub_pos_on_zero_bet hm0 hm1 hX hint (Set.Ioo_subset_Icc_self hc)
        (mem_range.mp hi)))
      (sq_le_sq'
        (by have := one_sub_pos_on_zero_bet hm0 hm1 hX hint (Set.Ioo_subset_Icc_self hc)
              (mem_range.mp hi); linarith)
        (one_sub_mul_bounds_between hm0 hm1 (hX i (mem_range.mp hi))
          (Set.Ioo_subset_Icc_self hc)).2)
  have habsS : |S| = |lam| * D := by rw [hS_eq, abs_mul, abs_neg, abs_of_pos hD_pos]
  have hlb1 : (|S| / V) * (1 - αs * |lam|) ^ 2 ≤ |lam| := by
    rw [habsS, div_mul_eq_mul_div, div_le_iff₀ hV_pos]
    have hmul := (le_div_iff₀ (sq_pos_of_pos hden1)).mp hD_le; nlinarith [abs_nonneg lam]
  have hub1 : |lam| ≤ (|S| / V) * (1 + βs * |lam|) ^ 2 := by
    rw [habsS, div_mul_eq_mul_div, le_div_iff₀ hV_pos]
    have hmul := (div_le_iff₀ (sq_pos_of_pos hden2)).mp hD_ge; nlinarith [abs_nonneg lam]
  have hlb2 : |S| / (V + 2 * αs * |S|) ≤ |lam| := by
    have hsq_ge : 1 - 2 * (αs * |lam|) ≤ (1 - αs * |lam|) ^ 2 := by
      nlinarith [sq_nonneg (αs * |lam|)]
    have h1 : |S| * (1 - 2 * αs * |lam|) ≤ |lam| * V := by
      have h2 := (div_le_iff₀ hV_pos).mp ((div_mul_eq_mul_div _ _ _).symm.trans_le hlb1)
      nlinarith [abs_nonneg S, sq_nonneg (1 - αs * |lam|)]
    have hden3 : 0 < V + 2 * αs * |S| := by have := alphaSide_pos hm0 hm1 lam; positivity
    rw [div_le_iff₀ hden3]; linarith
  exact ⟨by rw [hS_eq]; nlinarith [sq_pos_of_ne_zero hne], hlb1, hub1, hlb2⟩

private lemma optimalBet_boundary_left {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n)
    (hpos_left : ∀ i < n, 0 < 1 - (-(1 / m₀)) * (X i - m₀))
    (hmax_left : ∀ t ∈ betIntervalInterior m₀,
      singleBetWealth X m₀ t n ≤ singleBetWealth X m₀ (-(1 / m₀)) n) :
    0 < partialDrift X m₀ n ∧ intrinsicVariance X m₀ n / partialDrift X m₀ n ≤ 1 / m₀ := by
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  let f : ℝ → ℝ := fun t ↦ logSingleBetWealth X m₀ t n
  let f' : ℝ → ℝ := fun t ↦ logSingleBetWealthDeriv X m₀ t n
  let f'' : ℝ → ℝ := fun t ↦ logSingleBetWealthDeriv2 X m₀ t n
  have hm0_inv : 0 < 1 / m₀ := one_div_pos.mpr hm0
  have hm1_inv : 0 < 1 / (1 - m₀) := one_div_pos.mpr (sub_pos.mpr hm1)
  have hf_le : ∀ t ∈ betIntervalInterior m₀, f t ≤ f (-(1 / m₀)) := fun t ht ↦ by
    have ht_pos : ∀ i < n, 0 < 1 - t * (X i - m₀) :=
      fun i hi ↦ one_sub_mul_pos_of_interior hm0 hm1 ht (hX i hi)
    dsimp only [f]
    rw [logSingleBetWealth_def, logSingleBetWealth_def, ← log_singleBetWealth_eq_sum ht_pos,
      ← log_singleBetWealth_eq_sum hpos_left]
    exact log_le_log (singleBetWealth_pos_of_interior hm0 hm1 hX ht) (hmax_left t ht)
  have hderiv_nonpos : f' (-(1 / m₀)) ≤ 0 := by
    have hsl_gt := (hasDerivAt_logSingleBetWealth hpos_left).tendsto_slope.mono_left
      (nhdsWithin_mono (s := Set.Ioi (-(1 / m₀))) (-(1 / m₀)) fun _ hx ↦ ne_of_gt hx)
    refine tendsto_le_of_eventuallyLE hsl_gt tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : -(1 / m₀) < 1 / (1 - m₀))] with t ht
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf_le t ⟨ht.1, ht.2⟩))
      (sub_nonneg.mpr ht.1.le)
  have hpos_cc : ∀ u ∈ Set.Icc (-(1 / m₀)) 0, ∀ i < n, 0 < 1 - u * (X i - m₀) :=
    fun u hu i hi ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · exact hpos_left i hi
      · exact one_sub_mul_pos_of_interior hm0 hm1 ⟨hgt, hu.2.trans_lt hm1_inv⟩ (hX i hi)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' (neg_lt_zero.mpr hm0_inv)
    (continuousOn_logSingleBetWealthDeriv hpos_cc)
    (fun u hu ↦ hasDerivAt_logSingleBetWealthDeriv (hpos_cc u ⟨hu.1.le, hu.2.le⟩))
  have hD_ge : V * m₀ ^ 2 ≤ -f'' c := by
    change intrinsicVariance X m₀ n * m₀ ^ 2 ≤ _
    rw [intrinsicVariance_def, sum_mul]
    dsimp only [f'']; rw [logSingleBetWealthDeriv2_def, neg_neg]
    refine sum_le_sum fun i hi ↦ ?_
    rw [show (X i - m₀) ^ 2 * m₀ ^ 2 = (X i - m₀) ^ 2 / (1 / m₀) ^ 2 by field_simp [hm0.ne']]
    refine div_le_div_of_nonneg_left (sq_nonneg _)
      (sq_pos_of_pos (hpos_cc c ⟨hc.1.le, hc.2.le⟩ i (mem_range.mp hi)))
      (sq_le_sq' (by have := hpos_cc c ⟨hc.1.le, hc.2.le⟩ i (mem_range.mp hi); linarith) ?_)
    have hxi := hX i (mem_range.mp hi)
    have h1 : 1 - c * (X i - m₀) ≤ 1 + (1 / m₀) * (1 - m₀) := by
      nlinarith [hc.1, hc.2, hxi.1, hxi.2]
    have h2 : 1 + (1 / m₀) * (1 - m₀) = 1 / m₀ := by field_simp [hm0.ne']; ring
    linarith
  have hf0 : f' 0 = -S := by simp [f', logSingleBetWealthDeriv_def, S, partialDrift_def]
  have hfc_eq : f'' c = (-S - f' (-(1 / m₀))) * m₀ := by
    rw [hslope, hf0]; field_simp [hm0.ne']; ring
  have hS_ge : V * m₀ ≤ S := by
    have : V * m₀ ^ 2 ≤ (S + f' (-(1 / m₀))) * m₀ := by linarith
    nlinarith [sq_pos_of_pos hm0]
  have hS_pos : 0 < S := (mul_pos hV hm0).trans_le hS_ge
  refine ⟨hS_pos, ?_⟩
  rw [div_le_iff₀ hS_pos, one_div_mul_eq_div, le_div_iff₀ hm0]; linarith

/-- Sign and ratio bounds for a boundary hindsight-optimal bet `λ^*_n ∈ Bd(I_{m₀})`. -/
theorem optimalBet_boundary_bounds {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n) (hbdry : optimalBet X m₀ n ∈ betIntervalBoundary m₀) :
    optimalBet X m₀ n * partialDrift X m₀ n < 0 ∧
      intrinsicVariance X m₀ n / |partialDrift X m₀ n| ≤ |optimalBet X m₀ n| ∧
      |optimalBet X m₀ n| ≤ max (1 / m₀) (1 / (1 - m₀)) := by
  set lam := optimalBet X m₀ n
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  have hpos_lam : ∀ i < n, 0 < 1 - lam * (X i - m₀) :=
    fun i hi ↦ one_sub_optimalBet_mul_pos hm0 hm1 hX hi
  have hmax :
      ∀ t ∈ betIntervalInterior m₀, singleBetWealth X m₀ t n ≤ singleBetWealth X m₀ lam n :=
    fun t ht ↦ isMaxOn_optimalBet hm0 hm1 n (betIntervalInterior_subset_betInterval m₀ ht)
  rcases mem_betIntervalBoundary_iff.mp hbdry with hlam_eq | hlam_eq
  · obtain ⟨hS_pos, hrat⟩ := optimalBet_boundary_left hm0 hm1 hX hV
      (fun i hi ↦ hlam_eq ▸ hpos_lam i hi) (fun t ht ↦ hlam_eq ▸ hmax t ht)
    have habs_lam : |lam| = 1 / m₀ := by
      rw [hlam_eq, abs_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hm0)), neg_neg]
    exact ⟨by rw [hlam_eq]; nlinarith [one_div_pos.mpr hm0],
      by rw [abs_of_pos hS_pos, habs_lam]; exact hrat, habs_lam ▸ le_max_left _ _⟩
  · let X' : ℕ → ℝ := fun i ↦ 1 - X i
    have hV' : intrinsicVariance X' (1 - m₀) n = V := by
      change intrinsicVariance X' (1 - m₀) n = intrinsicVariance X m₀ n
      rw [intrinsicVariance_def, intrinsicVariance_def]
      exact sum_congr rfl fun i _ ↦ by dsimp only [X']; ring
    have hS' : partialDrift X' (1 - m₀) n = -S := by
      change partialDrift X' (1 - m₀) n = -partialDrift X m₀ n
      rw [partialDrift_def, partialDrift_def, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ ↦ by dsimp only [X']; ring
    have hw' : ∀ t : ℝ, singleBetWealth X' (1 - m₀) t n = singleBetWealth X m₀ (-t) n :=
      fun t ↦ by
        rw [singleBetWealth_def, singleBetWealth_def]
        exact prod_congr rfl fun i _ ↦ by dsimp only [X']; ring
    obtain ⟨hS'_pos, hrat'⟩ := optimalBet_boundary_left (sub_pos.mpr hm1) (by linarith)
      (fun i hi ↦ ⟨by linarith [(hX i hi).2], by linarith [(hX i hi).1]⟩) (hV'.symm ▸ hV)
      (fun i hi ↦ by
        convert hlam_eq ▸ hpos_lam i hi using 1; dsimp only [X']; ring)
      (fun t ht ↦ by
        rw [mem_betIntervalInterior_iff, sub_sub_cancel] at ht
        rw [hw', hw', neg_neg, ← hlam_eq]
        exact hmax (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    rw [hS'] at hS'_pos hrat'; rw [hV'] at hrat'
    have hS_neg : S < 0 := by linarith
    have habs_lam : |lam| = 1 / (1 - m₀) := by
      rw [hlam_eq, abs_of_pos (one_div_pos.mpr (sub_pos.mpr hm1))]
    exact ⟨by rw [hlam_eq]; nlinarith [one_div_pos.mpr (sub_pos.mpr hm1)],
      by rw [abs_of_neg hS_neg, habs_lam]; exact hrat', habs_lam ▸ le_max_right _ _⟩

/-- When `0 < V_n` and `S_n = 0`, the unique hindsight-optimal bet is `λ^*_n = 0`. -/
theorem optimalBet_eq_zero_of_partialDrift_eq_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n) (hS : partialDrift X m₀ n = 0) :
    optimalBet X m₀ n = 0 := by
  by_contra hne
  rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp (optimalBet_mem hm0 hm1 n) with
    hint | hbdry
  · obtain ⟨c, hc, hderiv⟩ := mvt_logSingleBetWealthDeriv hm0 hm1 hX hint hne
    have hd0 := logSingleBetWealthDeriv_optimalBet_eq_zero hm0 hm1 hX hint
    rw [hd0, hS, zero_add] at hderiv
    obtain ⟨i₀, hi₀, hsq0⟩ := (sum_pos_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hV
    have hpos_i₀ := one_sub_pos_on_zero_bet hm0 hm1 hX hint (Set.Ioo_subset_Icc_self hc)
      (mem_range.mp hi₀)
    have hD_pos : 0 < -logSingleBetWealthDeriv2 X m₀ c n := by
      simp only [logSingleBetWealthDeriv2_def, neg_neg]
      exact (div_pos hsq0 (sq_pos_of_pos hpos_i₀)).trans_le
        (single_le_sum (f := fun i ↦ (X i - m₀) ^ 2 / (1 - c * (X i - m₀)) ^ 2)
          (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hi₀)
    exact (mul_ne_zero hne hD_pos.ne') (by linarith)
  · obtain ⟨hsign, _, _⟩ := optimalBet_boundary_bounds hm0 hm1 hX hV hbdry
    rw [hS, mul_zero] at hsign; exact lt_irrefl 0 hsign

/-- Nonpositive sign `λ^*_n S_n ≤ 0` for any interior optimal bet `λ^*_n ∈ I^\circ_{m₀}`. -/
theorem optimalBet_interior_mul_partialDrift_nonpos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hint : optimalBet X m₀ n ∈ betIntervalInterior m₀) :
    optimalBet X m₀ n * partialDrift X m₀ n ≤ 0 := by
  by_cases hS : partialDrift X m₀ n = 0
  · rw [hS, mul_zero]
  · exact (optimalBet_interior_bounds hm0 hm1 hX hint hS).1.le

/-! ### Small-drift regret upper bounds (`|S_n| < √(2 V_n)`) -/

/-- Monotone upper bound on `-ln (π(t) |t|)` when `0 < u ≤ α_n |t|`. -/
theorem neg_log_robbinsPrior_mul_abs_le {m₀ t u : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hmem : t ∈ betInterval m₀) (hne : t ≠ 0) (hu : 0 < u) (hu_le : u ≤ alphaSide m₀ t * |t|) :
    -log (robbinsPrior m₀ t * |t|) ≤
      log (4 / robbinsConstant) + log (log (6.6 * exp 1 / u)) +
        2 * log (log (log (6.6 * exp 1 / u))) := by
  have hprod1 : alphaSide m₀ t * |t| ≤ 1 := by
    rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp hmem with hint | hbdry
    · rw [mul_comm]; exact (abs_mul_alphaSide_lt_one_of_mem_interior hm0 hm1 hint).le
    · rw [mul_comm]; exact (abs_mul_alphaSide_eq_one_of_mem_boundary hm0 hm1 hbdry).le
  have hprod0 : 0 < alphaSide m₀ t * |t| := mul_pos (alphaSide_pos hm0 hm1 t) (abs_pos.mpr hne)
  obtain ⟨_, hl1_t, hl2_t⟩ := six_point_six_exp_div_gt hprod0 hprod1
  obtain ⟨_, hl1_u, _⟩ := six_point_six_exp_div_gt hu (hu_le.trans hprod1)
  have hl1_le : log (6.6 * exp 1 / (alphaSide m₀ t * |t|)) ≤ log (6.6 * exp 1 / u) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hu hu_le)
  have hl2_le : log (log (6.6 * exp 1 / (alphaSide m₀ t * |t|))) ≤
      log (log (6.6 * exp 1 / u)) := log_le_log (by linarith) hl1_le
  have hden_pos : 0 < 2 * log (6.6 * exp 1 / (alphaSide m₀ t * |t|)) *
      (log (log (6.6 * exp 1 / (alphaSide m₀ t * |t|)))) ^ 2 := by positivity
  have hconst_le : log 2 - log robbinsConstant ≤ log (4 / robbinsConstant) := by
    rw [← log_div (by norm_num) robbinsConstant_pos.ne']
    exact log_le_log (div_pos (by norm_num) robbinsConstant_pos)
      (div_le_div_of_nonneg_right (by norm_num) robbinsConstant_pos.le)
  rw [robbinsPrior_mul_abs_eq hne, log_div robbinsConstant_pos.ne' hden_pos.ne',
    log_mul (by positivity) (sq_pos_of_pos hl2_t).ne',
    log_mul (by norm_num) (by linarith), log_pow, Nat.cast_ofNat]
  linarith [hconst_le, log_le_log (by linarith) hl1_le, log_le_log hl2_t hl2_le]

private lemma log_optimalWealth_le_neg_mul_drift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    log (optimalWealth X m₀ n) ≤ -optimalBet X m₀ n * partialDrift X m₀ n := by
  have hpos : ∀ i < n, 0 < 1 - optimalBet X m₀ n * (X i - m₀) :=
    fun i hi ↦ one_sub_optimalBet_mul_pos hm0 hm1 hX hi
  rw [← singleBetWealth_optimalBet_eq hm0 hm1 n, log_singleBetWealth_eq_sum hpos]
  calc ∑ i ∈ range n, log (1 - optimalBet X m₀ n * (X i - m₀))
      ≤ ∑ i ∈ range n, -(optimalBet X m₀ n * (X i - m₀)) :=
        sum_le_sum fun i hi ↦ log_one_sub_le (sub_pos.mp (hpos i (mem_range.mp hi)))
    _ = -optimalBet X m₀ n * partialDrift X m₀ n := by
        rw [partialDrift_def, mul_sum]; simp [neg_mul]

private lemma log_optimalWealth_le_smallDrift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hint : optimalBet X m₀ n ∈ betIntervalInterior m₀)
    (hS : |partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n)) :
    log (optimalWealth X m₀ n) ≤ 2 / alphaSide m₀ (optimalBet X m₀ n) ^ 2 := by
  set lam := optimalBet X m₀ n
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  set αs := alphaSide m₀ lam
  set βs := betaSide m₀ lam
  have hV_pos : 0 < V := by
    have hsq := (abs_nonneg S).trans_lt hS
    by_contra hle; have hV0 : V ≤ 0 := not_lt.mp hle
    rw [sqrt_eq_zero_of_nonpos (by linarith)] at hsq; exact lt_irrefl 0 hsq
  by_cases hS0 : S = 0
  · have hlam0 : lam = 0 := optimalBet_eq_zero_of_partialDrift_eq_zero hm0 hm1 hX hV_pos hS0
    have hα_pos : 0 < αs := alphaSide_pos hm0 hm1 lam
    calc log (optimalWealth X m₀ n) ≤ -lam * S := log_optimalWealth_le_neg_mul_drift hm0 hm1 hX
      _ = 0 := by rw [hlam0, hS0]; ring
      _ ≤ 2 / αs ^ 2 := by positivity
  · obtain ⟨hsign, _, hub, _⟩ := optimalBet_interior_bounds hm0 hm1 hX hint hS0
    have hsum1 : αs + βs = 1 := alphaSide_add_betaSide m₀ lam
    have hα_pos : 0 < αs := alphaSide_pos hm0 hm1 lam
    have hβ_pos : 0 < βs := betaSide_pos hm0 hm1 lam
    have hlam_lt : |lam| * αs < 1 := abs_mul_alphaSide_lt_one_of_mem_interior hm0 hm1 hint
    have h1_beta : 1 + βs * |lam| ≤ 1 / αs := by
      rw [le_div_iff₀ hα_pos]; have hβ : βs = 1 - αs := by linarith
      rw [hβ]; nlinarith [sub_pos.mpr (alphaSide_lt_one hm0 hm1 lam)]
    have hlam_le : |lam| ≤ |S| / (αs ^ 2 * V) := by
      have hsq_le : (1 + βs * |lam|) ^ 2 ≤ (1 / αs) ^ 2 :=
        sq_le_sq' (by nlinarith [abs_nonneg lam]) h1_beta
      have hpos_r : 0 < |S| / V := div_pos (abs_pos.mpr hS0) hV_pos
      calc |lam| ≤ (|S| / V) * (1 + βs * |lam|) ^ 2 := hub
        _ ≤ (|S| / V) * (1 / αs) ^ 2 := mul_le_mul_of_nonneg_left hsq_le hpos_r.le
        _ = |S| / (αs ^ 2 * V) := by field_simp [hV_pos.ne', hα_pos.ne']
    have hS_sq : S ^ 2 ≤ 2 * V := by
      have h := sq_sqrt (by linarith : 0 ≤ 2 * V); rw [← sq_abs S]; nlinarith [abs_nonneg S, hS]
    have hneg_prod : -lam * S = |lam| * |S| := by rw [← abs_mul, abs_of_neg hsign]; ring
    calc log (optimalWealth X m₀ n) ≤ -lam * S := log_optimalWealth_le_neg_mul_drift hm0 hm1 hX
      _ = |lam| * |S| := hneg_prod
      _ ≤ (|S| / (αs ^ 2 * V)) * |S| := mul_le_mul_of_nonneg_right hlam_le (abs_nonneg S)
      _ = S ^ 2 / (αs ^ 2 * V) := by rw [← sq_abs S]; ring
      _ ≤ (2 * V) / (αs ^ 2 * V) := div_le_div_of_nonneg_right hS_sq (by positivity)
      _ = 2 / αs ^ 2 := by field_simp [hV_pos.ne']

private lemma smallDrift_mix_lb {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hS : |partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n)) :
    -log (robbinsMixtureWealth X m₀ n) ≤
      1 + log (8 / robbinsConstant) +
        log (log (14 * exp 1 * betaHigh m₀ /
          alphaSide m₀ (optimalBet X m₀ n) * sqrt (1 + intrinsicVariance X m₀ n))) +
        2 * log (log (log (14 * exp 1 * betaHigh m₀ /
          alphaSide m₀ (optimalBet X m₀ n) * sqrt (1 + intrinsicVariance X m₀ n)))) := by
  set lam := optimalBet X m₀ n
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  set αs := alphaSide m₀ lam
  set βu := betaHigh m₀
  have hV_pos : 0 < V := by
    have hsq := (abs_nonneg S).trans_lt hS
    by_contra hle; have hV0 : V ≤ 0 := not_lt.mp hle
    rw [sqrt_eq_zero_of_nonpos (by linarith)] at hsq; exact lt_irrefl 0 hsq
  have hβu_ge : 1 / 2 ≤ βu := half_le_betaHigh m₀
  have hβu_pos : 0 < βu := betaHigh_pos hm0 hm1
  have hsq1V : 0 < sqrt (1 + V) := sqrt_pos.mpr (by linarith)
  have h1_le_sq : 1 ≤ sqrt (1 + V) := one_le_sqrt.mpr (by linarith)
  set rho : ℝ := 1 / (2 * βu * sqrt (1 + V))
  have hrho_pos : 0 < rho := by positivity
  have hrho_βu : rho * βu ≤ 1 / 2 := by
    dsimp only [rho]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hrho_le_inv : rho ≤ 1 / betaHigh m₀ := by
    dsimp only [rho, βu]; exact one_div_le_one_div_of_le hβu_pos (by nlinarith)
  have hrho_bet : rho ∈ betInterval m₀ ∧ -rho ∈ betInterval m₀ := by
    have hm0_le := one_div_le_one_div_of_le hm0 (left_le_betaHigh m₀)
    have hm1_le := one_div_le_one_div_of_le (sub_pos.mpr hm1) (one_sub_le_betaHigh m₀)
    exact ⟨⟨by linarith, hrho_le_inv.trans hm1_le⟩, ⟨by linarith, by linarith⟩⟩
  have hsign_of_ne : ∀ hSne : S ≠ 0, lam * S < 0 := fun hSne ↦ by
    rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp (optimalBet_mem hm0 hm1 n)
      with hint | hbdry
    · exact (optimalBet_interior_bounds hm0 hm1 hX hint hSne).1
    · exact (optimalBet_boundary_bounds hm0 hm1 hX hV_pos hbdry).1
  have hopp : (0 ≤ lam → S ≤ 0) ∧ (lam < 0 → 0 ≤ S) :=
    ⟨fun h0 ↦ by by_contra h; have h' : 0 < S := not_le.mp h; have := hsign_of_ne h'.ne'; nlinarith,
     fun hlt ↦ by by_contra h; have h' : S < 0 := not_le.mp h; have := hsign_of_ne h'.ne; nlinarith⟩
  let s : ℝ := if lam < 0 then -1 else 1
  let t₀ : ℝ := s * rho
  let a : ℝ := min (s * (rho / 2)) t₀
  let b : ℝ := max (s * (rho / 2)) t₀
  have hab_len : b - a = rho / 2 := by
    dsimp only [a, b, t₀, s]; split_ifs
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have ht₀_mem : t₀ ∈ betInterval m₀ := by
    dsimp only [t₀, s]; split_ifs <;> simp [hrho_bet.1, hrho_bet.2]
  have ht₀_ne : t₀ ≠ 0 := by dsimp only [t₀, s]; split_ifs <;> positivity
  have hα_t₀ : alphaSide m₀ t₀ = αs := by
    dsimp only [t₀, s, αs]; split_ifs with h
    · rw [alphaSide_of_neg (by linarith), alphaSide_of_neg h]
    · rw [alphaSide_of_nonneg (by linarith), alphaSide_of_nonneg (not_lt.mp h)]
  have habs_t₀ : |t₀| = rho := by
    dsimp only [t₀, s]; split_ifs <;> simp [abs_of_pos hrho_pos]
  have hI_sub : Set.Ioo a b ⊆ betInterval m₀ := fun t ht ↦ by
    dsimp only [a, b, t₀, s] at ht; split_ifs at ht
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at ht; norm_num at ht
      exact ⟨(mem_betInterval_iff.mp hrho_bet.2).1.trans ht.1.le,
        (ht.2.le.trans (by linarith)).trans (mem_betInterval_iff.mp hrho_bet.1).2⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht; norm_num at ht
      exact ⟨(mem_betInterval_iff.mp hrho_bet.2).1.trans (by linarith [ht.1]),
        ht.2.le.trans (mem_betInterval_iff.mp hrho_bet.1).2⟩
  have ht_props : ∀ t ∈ Set.Ioo a b,
      |t| ≤ rho ∧ -t * S ≥ 0 ∧ robbinsPrior m₀ t₀ ≤ robbinsPrior m₀ t := fun t ht ↦ by
    have hmem_t := hI_sub ht
    dsimp only [a, b, t₀, s] at ht; split_ifs at ht with h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at ht; norm_num at ht
      refine ⟨abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩,
        mul_nonneg (by linarith [ht.2]) (hopp.2 h),
        robbinsPrior_ge_of_abs_le hm0 hm1 ht₀_mem hmem_t (by linarith [ht.2])
          (by simp only [t₀, s, h, ↓reduceIte]; nlinarith [ht.2])
          (by rw [habs_t₀]; exact abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩)⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht; norm_num at ht
      refine ⟨abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩,
        mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.1]) (hopp.1 (not_lt.mp h)),
        robbinsPrior_ge_of_abs_le hm0 hm1 ht₀_mem hmem_t (by linarith [ht.1])
          (by simp only [t₀, s, h, ↓reduceIte]; nlinarith [ht.1])
          (by rw [habs_t₀]; exact abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩)⟩
  have hw_lb : ∀ t ∈ Set.Ioo a b, exp (-1) ≤ singleBetWealth X m₀ t n := fun t ht ↦ by
    obtain ⟨ht_abs, ht_S, _⟩ := ht_props t ht
    have hsub_le : ∀ i < n, |t * (X i - m₀)| ≤ 1 / 2 := fun i hi ↦ by
      have hxi := hX i hi
      have hxm : |X i - m₀| ≤ βu := abs_le.mpr
        ⟨by linarith [hxi.1, left_le_betaHigh m₀], by linarith [hxi.2, one_sub_le_betaHigh m₀]⟩
      calc |t * (X i - m₀)| = |t| * |X i - m₀| := abs_mul _ _
        _ ≤ rho * βu := mul_le_mul ht_abs hxm (abs_nonneg _) hrho_pos.le
        _ ≤ 1 / 2 := hrho_βu
    have hpos_t : ∀ i < n, 0 < 1 - t * (X i - m₀) := fun i hi ↦ by
      have := (abs_le.mp (hsub_le i hi)).2; linarith
    have hw_pos : 0 < singleBetWealth X m₀ t n := by
      rw [singleBetWealth_def]; exact prod_pos fun i hi ↦ hpos_t i (mem_range.mp hi)
    rw [← log_le_log_iff (exp_pos _) hw_pos, log_exp, log_singleBetWealth_eq_sum hpos_t]
    have hsum_ge : -t * S - t ^ 2 * V ≤ ∑ i ∈ range n, log (1 - t * (X i - m₀)) := by
      calc -t * S - t ^ 2 * V
          = ∑ i ∈ range n, (-t * (X i - m₀) - (t * (X i - m₀)) ^ 2) := by
              change -t * partialDrift X m₀ n - t ^ 2 * intrinsicVariance X m₀ n = _
              rw [partialDrift_def, intrinsicVariance_def, mul_sum, mul_sum, ← sum_sub_distrib]
              exact sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i ∈ range n, log (1 - t * (X i - m₀)) :=
              sum_le_sum fun i hi ↦ by
                have := log_one_sub_ge_sub_sq (hsub_le i (mem_range.mp hi)); linarith
    have htsq : t ^ 2 ≤ rho ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t, ht_abs]
    have hrho_V : rho ^ 2 * V ≤ 1 := by
      have h1 : rho ^ 2 * V ≤ 1 / (4 * βu ^ 2) := by
        dsimp only [rho]
        rw [div_pow, mul_pow, mul_pow, sq_sqrt (by linarith), div_mul_eq_mul_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hβu_pos]
      have h2 : 1 / (4 * βu ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have : t ^ 2 * V ≤ rho ^ 2 * V := mul_le_mul_of_nonneg_right htsq hV_pos.le
    linarith
  have hmix_lb : exp (-1) * (1 / 2) * (robbinsPrior m₀ t₀ * |t₀|) ≤
      robbinsMixtureWealth X m₀ n := by
    have hmul := mixtureWealth_ge_len_mul hm0 hm1 hX (by linarith [hrho_pos]) hI_sub fun t ht ↦
      mul_le_mul (hw_lb t ht) (ht_props t ht).2.2
        (robbinsPrior_pos_of_ne_zero hm0 hm1 ht₀_mem ht₀_ne).le
        (singleBetWealth_nonneg hm0 hm1 hX (hI_sub ht))
    rw [hab_len] at hmul
    linarith [show exp (-1) * (1 / 2) * (robbinsPrior m₀ t₀ * |t₀|) =
      rho / 2 * (exp (-1) * robbinsPrior m₀ t₀) by rw [habs_t₀]; ring]
  have hpi_t₀_pos : 0 < robbinsPrior m₀ t₀ * |t₀| :=
    mul_pos (robbinsPrior_pos_of_ne_zero hm0 hm1 ht₀_mem ht₀_ne) (abs_pos.mpr ht₀_ne)
  have hlog_mix := log_le_log (by positivity) hmix_lb
  rw [log_mul (by positivity) hpi_t₀_pos.ne', log_mul (exp_pos _).ne' (by norm_num),
    log_exp] at hlog_mix
  have hprior_bd := neg_log_robbinsPrior_mul_abs_le hm0 hm1 ht₀_mem ht₀_ne
    (mul_pos (alphaSide_pos hm0 hm1 t₀) hrho_pos) (by rw [habs_t₀])
  rw [hα_t₀] at hprior_bd
  have hα_pos : 0 < αs := alphaSide_pos hm0 hm1 lam
  have harg_le : 6.6 * exp 1 / (αs * rho) ≤ 14 * exp 1 * βu / αs * sqrt (1 + V) := by
    have heq : 6.6 * exp 1 / (αs * rho) = 13.2 * exp 1 * βu / αs * sqrt (1 + V) := by
      dsimp only [rho]; field_simp [hα_pos.ne', hβu_pos.ne', hsq1V.ne']; ring
    rw [heq]; exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [exp_pos 1]) hα_pos.le) hsq1V.le
  have h1 : αs * rho ≤ 1 := by
    rw [← hα_t₀, ← habs_t₀]
    rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp ht₀_mem with hi | hb
    · rw [mul_comm]; exact (abs_mul_alphaSide_lt_one_of_mem_interior hm0 hm1 hi).le
    · rw [mul_comm]; exact (abs_mul_alphaSide_eq_one_of_mem_boundary hm0 hm1 hb).le
  obtain ⟨hl2_le, hl3_le⟩ :=
    iterLog_mono (six_point_six_exp_div_gt (mul_pos hα_pos hrho_pos) h1).1 harg_le
  have hconst : log (4 / robbinsConstant) - log (1 / 2) = log (8 / robbinsConstant) := by
    rw [log_div (by norm_num) robbinsConstant_pos.ne', log_div one_ne_zero two_ne_zero, log_one,
      show (8 : ℝ) / robbinsConstant = 4 * 2 / robbinsConstant by norm_num,
      log_div (by norm_num) robbinsConstant_pos.ne', log_mul (by norm_num) two_ne_zero]; ring
  change -log (robbinsMixtureWealth X m₀ n) ≤ 1 + log (8 / robbinsConstant) +
    log (log (14 * exp 1 * βu / αs * sqrt (1 + V))) +
    2 * log (log (log (14 * exp 1 * βu / αs * sqrt (1 + V))))
  rw [← hconst]; linarith

/-- Small-drift regret upper bound in terms of `alphaSide` when `|S_n| < √(2 V_n)` and
`λ^*_n ∈ I^\circ_{m₀}`. -/
theorem robbinsMixture_regret_smallDrift_interior_alphaSide {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hint : optimalBet X m₀ n ∈ betIntervalInterior m₀)
    (hS : |partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n)) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      2 / alphaSide m₀ (optimalBet X m₀ n) ^ 2 + 1 + log (8 / robbinsConstant) +
        log (log (14 * exp 1 * betaHigh m₀ /
          alphaSide m₀ (optimalBet X m₀ n) * sqrt (1 + intrinsicVariance X m₀ n))) +
        2 * log (log (log (14 * exp 1 * betaHigh m₀ /
          alphaSide m₀ (optimalBet X m₀ n) * sqrt (1 + intrinsicVariance X m₀ n)))) := by
  rw [regret_def]
  linarith [log_optimalWealth_le_smallDrift hm0 hm1 hX hint hS, smallDrift_mix_lb hm0 hm1 hX hS]

/-- Small-drift regret upper bound in terms of `betaLow` when `|S_n| < √(2 V_n)` and
`λ^*_n ∈ I^\circ_{m₀}`. -/
theorem robbinsMixture_regret_smallDrift_interior {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hint : optimalBet X m₀ n ∈ betIntervalInterior m₀)
    (hS : |partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n)) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      2 / betaLow m₀ ^ 2 + 1 + log (8 / robbinsConstant) +
        log (log (14 * exp 1 * betaHigh m₀ /
          betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n))) +
        2 * log (log (log (14 * exp 1 * betaHigh m₀ /
          betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n)))) := by
  have hbl := betaLow_pos hm0 hm1
  have hle_α := betaLow_le_alphaSide m₀ (optimalBet X m₀ n)
  have hsq : 2 / alphaSide m₀ (optimalBet X m₀ n) ^ 2 ≤ 2 / betaLow m₀ ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hbl) (sq_le_sq' (by linarith) hle_α)
  have harg : 14 * exp 1 * betaHigh m₀ / alphaSide m₀ (optimalBet X m₀ n) *
      sqrt (1 + intrinsicVariance X m₀ n) ≤
      14 * exp 1 * betaHigh m₀ / betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by have := betaHigh_pos hm0 hm1; positivity) hbl hle_α)
      (sqrt_nonneg _)
  have hbase : exp 1 < 14 * exp 1 * betaHigh m₀ / alphaSide m₀ (optimalBet X m₀ n) *
      sqrt (1 + intrinsicVariance X m₀ n) := by
    have hα_lt : alphaSide m₀ (optimalBet X m₀ n) < 1 := alphaSide_lt_one hm0 hm1 _
    have hβu : 1 / 2 ≤ betaHigh m₀ := half_le_betaHigh m₀
    have hsq1 : 1 ≤ sqrt (1 + intrinsicVariance X m₀ n) :=
      one_le_sqrt.mpr (by linarith [intrinsicVariance_nonneg X m₀ n])
    have h1 : 7 * exp 1 ≤ 14 * exp 1 * betaHigh m₀ / alphaSide m₀ (optimalBet X m₀ n) := by
      rw [le_div_iff₀ (alphaSide_pos hm0 hm1 _)]; nlinarith [exp_pos 1]
    nlinarith [exp_pos 1]
  obtain ⟨hl2, hl3⟩ := iterLog_mono hbase harg
  linarith [robbinsMixture_regret_smallDrift_interior_alphaSide hm0 hm1 hX hint hS]

/-- Small-drift regret upper bound in terms of `alphaSide` when `|S_n| < √(2 V_n)` and
`λ^*_n ∈ Bd(I_{m₀})`. -/
theorem robbinsMixture_regret_smallDrift_boundary_alphaSide {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hbdry : optimalBet X m₀ n ∈ betIntervalBoundary m₀)
    (hS : |partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n)) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      -log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2)) +
        1 / alphaSide m₀ (optimalBet X m₀ n) ^ 2 := by
  set lam := optimalBet X m₀ n
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  have hV_pos : 0 < V := by
    have hsq := (abs_nonneg S).trans_lt hS
    by_contra hle; have hV0 : V ≤ 0 := not_lt.mp hle
    rw [sqrt_eq_zero_of_nonpos (by linarith)] at hsq; exact lt_irrefl 0 hsq
  have hne : lam ≠ 0 := by
    rcases mem_betIntervalBoundary_iff.mp hbdry with h | h <;> rw [h]
    · exact neg_ne_zero.mpr (one_div_pos.mpr hm0).ne'
    · exact (one_div_pos.mpr (sub_pos.mpr hm1)).ne'
  obtain ⟨hsign, hrat, _⟩ := optimalBet_boundary_bounds hm0 hm1 hX hV_pos hbdry
  have hSne : S ≠ 0 := fun hS0 ↦ by
    change lam * S < 0 at hsign; rw [hS0, mul_zero] at hsign; exact lt_irrefl 0 hsign
  have hV_le : V ≤ 2 * lam ^ 2 := by
    have h1 : V ≤ |lam| * |S| := (div_le_iff₀ (abs_pos.mpr hSne)).mp hrat
    have h2 : |S| ^ 2 ≤ 2 * V := by
      have := sq_sqrt (by linarith : 0 ≤ 2 * V); nlinarith [abs_nonneg S, hS]
    have h3 : V ^ 2 ≤ lam ^ 2 * (2 * V) :=
      (sq_le_sq' (by linarith) h1).trans
        ((by rw [mul_pow, sq_abs] : (|lam| * |S|) ^ 2 = lam ^ 2 * |S| ^ 2).trans_le
          (mul_le_mul_of_nonneg_left h2 (sq_nonneg lam)))
    nlinarith
  have hlam_sq : lam ^ 2 = 1 / alphaSide m₀ lam ^ 2 := by
    have habs : |lam| = 1 / alphaSide m₀ lam :=
      eq_one_div_of_mul_eq_one_left (abs_mul_alphaSide_eq_one_of_mem_boundary hm0 hm1 hbdry)
    rw [← sq_abs lam, habs, one_div_pow]
  have hW_le : (1 / 2) * log (optimalWealth X m₀ n) ≤ 1 / alphaSide m₀ lam ^ 2 := by
    have h1 : log (optimalWealth X m₀ n) ≤ |lam| * |S| :=
      (log_optimalWealth_le_neg_mul_drift hm0 hm1 hX).trans
        ((le_abs_self _).trans_eq (by rw [abs_mul, abs_neg]))
    have h2 : |lam| * |S| ≤ 2 * lam ^ 2 := by
      have hsq1 : |S| ^ 2 ≤ (2 * |lam|) ^ 2 := by
        have := sq_sqrt (by linarith : 0 ≤ 2 * V); nlinarith [abs_nonneg S, hS, sq_abs lam]
      have : |S| ≤ 2 * |lam| := by nlinarith [abs_nonneg S, abs_nonneg lam]
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg lam)).trans_eq
        (by rw [← sq_abs lam]; ring)
    linarith
  have hlog66 : 0 < log (6.6 * exp 1) := zero_lt_one.trans one_lt_log_six_point_six_mul_exp
  have hrc : 0 < robbinsConstant := robbinsConstant_pos
  have hlog_le : log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2)) ≤
      log (robbinsConstant / (2 * log (6.6 * exp 1) * robbinsConstant ^ 2)) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left hrc.le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg robbinsConstant)))
  have hreg1 := robbinsMixture_regret_le_half_log_optimal hm0 hm1 hX hne
  rw [robbinsPrior_mul_abs_boundary hm0 hm1 hbdry] at hreg1
  linarith

/-- Small-drift regret upper bound in terms of `betaLow` when `|S_n| < √(2 V_n)` and
`λ^*_n ∈ Bd(I_{m₀})`. -/
theorem robbinsMixture_regret_smallDrift_boundary {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hbdry : optimalBet X m₀ n ∈ betIntervalBoundary m₀)
    (hS : |partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n)) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      -log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2)) +
        1 / betaLow m₀ ^ 2 := by
  have hle := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (betaLow_pos hm0 hm1))
    (sq_le_sq' (by linarith [betaLow_pos hm0 hm1, betaLow_le_alphaSide m₀ (optimalBet X m₀ n)])
      (betaLow_le_alphaSide m₀ (optimalBet X m₀ n)))
  linarith [robbinsMixture_regret_smallDrift_boundary_alphaSide hm0 hm1 hX hbdry hS]

end Papers.arxiv_2604_20172
