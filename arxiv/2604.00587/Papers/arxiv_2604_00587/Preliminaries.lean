module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Rusu, Gabriela Ileana Sebe,
   "Hausdorff Dimension of Growth Rate Level Sets in $\theta$-expansions",
   arXiv:2604.00587 (arXiv:2604.00587v1), https://arxiv.org/abs/2604.00587v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Convergents
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Ergodic
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Jarnik
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Metric
public import Papers.arxiv_2604_00587.SparseSequence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Preliminaries on $\theta$-Expansions and the $\alpha = 0$ Level Set

This module formalizes the metric, ergodic, and fractal-geometric preliminaries for
$\theta$-expansions ($\theta \in (0, 1)$ irrational with $\theta^2 = 1 / m$ for a non-square
positive integer $m$), together with the full Hausdorff dimension result for the $\alpha = 0$
growth rate level set $E_\theta(0)$ from Andreas Rusu and Gabriela Ileana Sebe,
"Hausdorff Dimension of Growth Rate Level Sets in $\theta$-expansions" (`arXiv:2604.00587v1`).

## Main declarations

* `gaussMeasure_isProbability`, `gaussMap_measurePreserving`, `gaussMap_ergodic`: the
  $\theta$-Gauss measure $\gamma_\theta$ is a $T_\theta$-invariant probability measure on
  $\mathbb{R}$ and the system $(T_\theta, \gamma_\theta)$ is ergodic.
* `prop_basic_a`, `prop_basic_b`, `prop_basic_b_volume`, `prop_basic_c`: metric properties of
  $\theta$-expansion continuant denominators and irrational cylinder intervals (exponential
  growth of $Q_n$, two-sided $Q_n^{-2}$ bounds on cylinder diameter and Lebesgue measure, and
  two-sided multiplicative sensitivity bounds under single-digit deletion).
* `thm_jarnik_bounds`, `thm_jarnik_all`: Jarn\'ik-type two-sided Hausdorff dimension bounds for
  bounded-digit sets $X_M$ ($M > 2m + 1$) and full Hausdorff dimension $\dim_{\mathrm{H}}(X) = 1$
  for the set $X$ of all irrational numbers in $[0, \theta]$ with bounded $\theta$-digits.
* `lem_holder`: Hausdorff dimension bound
  $\dim_{\mathrm{H}}(f(F)) \le \gamma^{-1} \dim_{\mathrm{H}}(F)$ for $(c, \gamma)$-H\"older maps
  on subsets of $\mathbb{R}$.
* `allBoundedDigitsSet_subset_levelSet_zero`, `lem_alpha0`: inclusion $X \subseteq E_\theta(0)$
  and proof that $\dim_{\mathrm{H}}(E_\theta(0)) = 1$.

## Source correspondence

* `Rusu_Sebe_DCDS-S_v4.tex`:
  - Section 2.2, Definition 2.2: `gaussMeasure_isProbability`, `gaussMap_measurePreserving`,
    `gaussMap_ergodic`.
  - Proposition `\label{prop:basic}`: `prop_basic_a`, `prop_basic_b`, `prop_basic_b_volume`,
    `prop_basic_c`.
  - Theorem `\label{thm:jarnik}`: `thm_jarnik_bounds`, `thm_jarnik_all`.
  - Lemma `\label{lem:holder}`: `lem_holder`.
  - Section 3.1: `allBoundedDigitsSet_subset_levelSet_zero`, `lem_alpha0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_00587

private lemma theta_pos_of_sq_eq_inv {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) : 0 < θ := by
  have hm2 : 2 ≤ m := ThetaExpansion.two_le_of_sq_eq_inv hθ0 hθ1 hθm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr hm2
  have hθ2_lt : θ ^ 2 < 1 := hθm ▸ (div_lt_one hm_pos).mpr hm_gt1
  exact pos_of_mul_pos_left (mul_pos hθ0 (sub_pos.mpr hθ2_lt)) (sub_pos.mpr hθ2_lt).le

/-- The $\theta$-Gauss measure $\gamma_\theta$ is a probability measure on `ℝ`. -/
theorem gaussMeasure_isProbability {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    MeasureTheory.IsProbabilityMeasure (ThetaExpansion.gaussMeasure θ) :=
  ThetaExpansion.isProbabilityMeasure_gaussMeasure θ
    (theta_pos_of_sq_eq_inv hθ0 hθ1 hm0 hθm)

/-- The generalized Gauss map $T_\theta$ preserves the $\theta$-Gauss probability measure
$\gamma_\theta$. -/
theorem gaussMap_measurePreserving {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    MeasureTheory.MeasurePreserving (ThetaExpansion.gaussMap θ)
      (ThetaExpansion.gaussMeasure θ) (ThetaExpansion.gaussMeasure θ) :=
  ThetaExpansion.measurePreserving_gaussMap hθ0 hm0 hθm

/-- The dynamical system $(T_\theta, \gamma_\theta)$ is ergodic. -/
theorem gaussMap_ergodic {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    Ergodic (ThetaExpansion.gaussMap θ) (ThetaExpansion.gaussMeasure θ) :=
  ThetaExpansion.ergodic_gaussMap hθ0 hm0 hθm

/-- Exponential lower bound $Q_n(\theta; a) \ge (m + 1)^{(n - 1)/2}$ for admissible digit
sequences of length `n ≥ 1`. -/
theorem prop_basic_a {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    ((m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) ≤ ThetaExpansion.convDen θ a n :=
  ThetaExpansion.exponential_growth hθ0 hm0 hθm hn ha

/-- Two-sided $Q_n^{-2}$ diameter bounds for irrational cylinder intervals of order `n ≥ 1`. -/
theorem prop_basic_b {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    θ / ((1 + θ ^ 2) * ThetaExpansion.convDen θ a n ^ 2) ≤
        Metric.diam (ThetaExpansion.cylinder θ n a) ∧
      Metric.diam (ThetaExpansion.cylinder θ n a) ≤ θ / ThetaExpansion.convDen θ a n ^ 2 :=
  ThetaExpansion.cylinder_diam_bounds hθ0 hm0 hθm hn ha

/-- Two-sided $Q_n^{-2}$ Lebesgue measure bounds for irrational cylinder intervals of order
`n ≥ 1`. -/
theorem prop_basic_b_volume {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    θ / ((1 + θ ^ 2) * ThetaExpansion.convDen θ a n ^ 2) ≤
        MeasureTheory.volume.real (ThetaExpansion.cylinder θ n a) ∧
      MeasureTheory.volume.real (ThetaExpansion.cylinder θ n a) ≤
        θ / ThetaExpansion.convDen θ a n ^ 2 := by
  rw [ThetaExpansion.volume_real_cylinder hθ0 hm0 hθm hn ha,
    ← ThetaExpansion.diam_cylinder hθ0 hm0 hθm hn ha]
  exact ThetaExpansion.cylinder_diam_bounds hθ0 hm0 hθm hn ha

/-- Two-sided multiplicative sensitivity bounds for deleting the `k`-th digit from a
denominator continuant of order `n ≥ 1`. -/
theorem prop_basic_c {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((a k : ℝ) + (m : ℝ)) * θ / 2 ≤
        ThetaExpansion.convDen θ a n /
          ThetaExpansion.convDen θ (ThetaExpansion.omitIndex a k) (n - 1) ∧
      ThetaExpansion.convDen θ a n /
          ThetaExpansion.convDen θ (ThetaExpansion.omitIndex a k) (n - 1) ≤
        ((a k : ℝ) + (m : ℝ)) * θ := by
  have hm2 : 2 ≤ m := ThetaExpansion.two_le_of_sq_eq_inv hθ0 hθ1 hθm
  have hθ_pos : 0 < θ := theta_pos_of_sq_eq_inv hθ0 hθ1 hm0 hθm
  have hden_pos :
      0 < ThetaExpansion.convDen θ (ThetaExpansion.omitIndex a k) (n - 1) := by
    refine ThetaExpansion.convDen_pos hθ_pos fun i hi1 hin ↦ ?_
    rcases lt_or_ge i k with hik | hki
    · rw [ThetaExpansion.omitIndex_lt hik]
      exact Nat.le_trans (Nat.succ_le_of_lt hm0)
        (ha i hi1 (Nat.le_trans hin (Nat.sub_le n 1)))
    · rw [ThetaExpansion.omitIndex_ge hki]
      exact Nat.le_trans (Nat.succ_le_of_lt hm0)
        (ha (i + 1) (Nat.succ_pos i) (Nat.add_le_of_le_sub hn hin))
  have hbounds := ThetaExpansion.convDen_omit_bounds hθ_pos hm2 hθm hk1 hkn ha
  rw [Nat.cast_add] at hbounds
  exact ⟨(le_div_iff₀ hden_pos).mpr ((le_div_iff₀ hden_pos).mp hbounds.1),
    (div_le_iff₀ hden_pos).mpr ((div_le_iff₀ hden_pos).mp hbounds.2)⟩

/-- Jarn\'ik-type two-sided Hausdorff dimension bounds for the set of irrational numbers in
`[0, θ]` with $\theta$-digits uniformly bounded in `[m, M]` when `2 * m + 1 < M`. -/
theorem thm_jarnik_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m M : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) :
    ENNReal.ofReal
        (1 - 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))) ≤
      dimH (ThetaExpansion.boundedDigitsSet θ m M) ∧
    dimH (ThetaExpansion.boundedDigitsSet θ m M) ≤
      ENNReal.ofReal
        (1 - (m : ℝ) / (((M : ℝ) + 2) * Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)))) :=
  ⟨ThetaExpansion.le_dimH_boundedDigitsSet hθ0 hθ1 hm0 hθm hmM,
    ThetaExpansion.dimH_boundedDigitsSet_le hθ0 hθ1 hm0 hθm hmM⟩

/-- The set of irrational numbers in `[0, θ]` with bounded $\theta$-digits has Hausdorff
dimension `1`. -/
theorem thm_jarnik_all {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    dimH (ThetaExpansion.allBoundedDigitsSet θ m) = 1 :=
  ThetaExpansion.dimH_allBoundedDigitsSet_eq_one hθ0 hθ1 hm0 hθm

/-- Hausdorff dimension upper bound for the image of `F ⊆ ℝ` under a `(c, γ)`-H\"older map
with `0 < γ ≤ 1`. -/
theorem lem_holder {F : Set ℝ} {f : ℝ → ℝ} {c γ : ℝ} (hc : 0 < c) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hf : ∀ x ∈ F, ∀ y ∈ F, |f x - f y| ≤ c * |x - y| ^ γ) :
    dimH (f '' F) ≤ ENNReal.ofReal (1 / γ) * dimH F :=
  ThetaExpansion.dimH_image_holder_le hc hγ0 hγ1 hf

private lemma log_le_four_rpow_one_fourth {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * y ^ ((1 : ℝ) / 4) := by
  have hy4 : 0 < y ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hy _
  have hpow : (y ^ ((1 : ℝ) / 4)) ^ 4 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  have hlog : Real.log y = 4 * Real.log (y ^ ((1 : ℝ) / 4)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]
    norm_num
  rw [hlog]
  linarith [Real.log_le_sub_one_of_pos hy4]

/-- Every irrational number in `[0, θ]` with bounded $\theta$-digits belongs to the zero
growth rate level set `levelSet θ 0`. -/
theorem allBoundedDigitsSet_subset_levelSet_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm0 : 0 < m) (hm_nsq : ¬ IsSquare m) (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ThetaExpansion.allBoundedDigitsSet θ m ⊆ levelSet θ 0 := by
  intro x hx
  rw [ThetaExpansion.mem_allBoundedDigitsSet_iff] at hx
  rcases hx with ⟨hx0, hxθ, hx_irr, _, hsup_lt⟩
  obtain ⟨M, (hM : (M : ℕ∞) = ⨆ n : ℕ, ThetaExpansion.digit θ x (n + 1))⟩ :=
    WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hsup_lt)
  have hinf : ThetaExpansion.InfiniteExpansion θ x := by
    rw [ThetaExpansion.infiniteExpansion_def]
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    have hle : ThetaExpansion.digit θ x (k + 1) ≤ (M : ℕ∞) :=
      (le_iSup (fun j : ℕ ↦ ThetaExpansion.digit θ x (j + 1)) k).trans_eq hM.symm
    exact WithTop.lt_top_iff_ne_top.mp (hle.trans_lt (WithTop.coe_lt_top M))
  have hθ_pos : 0 < θ := theta_pos_of_sq_eq_inv hθ0 hθ1 hm0 hθm
  have hm2 : 2 ≤ m := ThetaExpansion.two_le_of_not_isSquare hm0 hm_nsq
  have hdig_ge_two : ∀ n : ℕ, 1 ≤ n → 2 ≤ ThetaExpansion.natDigit θ x n := fun n hn ↦
    le_trans hm2
      (ThetaExpansion.le_natDigit_of_infiniteExpansion hθ_pos hm0 hθm ⟨hx0, hxθ⟩ hinf hn)
  have hdig_le_M : ∀ n : ℕ, 1 ≤ n → ThetaExpansion.natDigit θ x n ≤ M := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    have hle : ThetaExpansion.digit θ x (k + 1) ≤ (M : ℕ∞) :=
      (le_iSup (fun j : ℕ ↦ ThetaExpansion.digit θ x (j + 1)) k).trans_eq hM.symm
    rwa [← ThetaExpansion.coe_natDigit_eq_digit hinf hn, Nat.cast_le] at hle
  have hsum_ge : ∀ n : ℕ, 2 * n ≤ sumDigits θ x n := by
    intro n
    rw [sumDigits_def]
    calc
      2 * n = ∑ _k ∈ Finset.range n, 2 := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.range n, ThetaExpansion.natDigit θ x (k + 1) :=
        Finset.sum_le_sum fun k _ ↦ hdig_ge_two (k + 1) (Nat.succ_pos k)
  have hmax_le : ∀ n : ℕ, maxDigit θ x n ≤ M := by
    intro n
    rw [maxDigit_def, Finset.sup_le_iff]
    intro k _
    exact hdig_le_M (k + 1) (Nat.succ_pos k)
  have hone_lt_log : ∀ n : ℕ, 3 ≤ n → 1 < Real.log (n : ℝ) := by
    intro n hn3
    have hexp : Real.exp 1 < (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3
      linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hden_ge : ∀ n : ℕ, max M 3 ≤ n →
      (n : ℝ) ≤ (sumDigits θ x n : ℝ) - (maxDigit θ x n : ℝ) := by
    intro n hn
    have hnM : M ≤ n := le_trans (le_max_left M 3) hn
    have hs : 2 * (n : ℝ) ≤ (sumDigits θ x n : ℝ) := by exact_mod_cast hsum_ge n
    have hm_le : (maxDigit θ x n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hmax_le n)
    have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM
    linarith
  rw [mem_levelSet_iff]
  refine ⟨⟨hx0, hxθ⟩, hx_irr, hinf, ?_⟩
  have hbound_tend :
      Filter.Tendsto (fun n : ℕ ↦ (16 * (M : ℝ)) * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹)
        Filter.atTop (nhds 0) := by
    have ht :
        Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa only [mul_zero] using ht.const_mul (16 * (M : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max M 3)] with n hn
    have hn3 : 3 ≤ n := le_trans (le_max_right M 3) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) :=
      Real.log_pos (hone_lt_log n hn3)
    have hden_pos : 0 < (sumDigits θ x n : ℝ) - (maxDigit θ x n : ℝ) :=
      lt_of_lt_of_le hn_pos (hden_ge n hn)
    rw [growthRatio_def]
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (max M 3)] with n hn
    have hn3 : 3 ≤ n := le_trans (le_max_right M 3) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (hone_lt_log n hn3)
    have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) :=
      Real.log_pos (hone_lt_log n hn3)
    have hlog_n : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) :=
      log_le_four_rpow_one_fourth hn_pos
    have hlog_log_n : Real.log (Real.log (n : ℝ)) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hlog_pos
      linarith
    have hmax_real : (maxDigit θ x n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hmax_le n)
    have hnum_le :
        (maxDigit θ x n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          16 * (M : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hrpow_mul :
          (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      calc
        (maxDigit θ x n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
          ≤ (M : ℝ) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
            gcongr
        _ = 16 * (M : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 16 * (M : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [hrpow_mul]
    have hrpow_half :
        (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hhalf_ne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
    rw [growthRatio_def]
    calc
      (maxDigit θ x n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) /
          ((sumDigits θ x n : ℝ) - (maxDigit θ x n : ℝ))
        ≤ (16 * (M : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) / (n : ℝ) :=
          div_le_div₀ (by positivity) hnum_le hn_pos (hden_ge n hn)
      _ = (16 * (M : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) /
            ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [hrpow_half]
      _ = (16 * (M : ℝ)) * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
          rw [mul_div_mul_right _ _ hhalf_ne, div_eq_mul_inv]

/-- The zero growth rate level set `levelSet θ 0` has Hausdorff dimension `1`. -/
theorem lem_alpha0 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hm_nsq : ¬ IsSquare m) (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    dimH (levelSet θ 0) = 1 :=
  le_antisymm (Dynamics.dimH_le_one _)
    ((thm_jarnik_all hθ0 hθ1 hm0 hθm).symm.trans_le
      (dimH_mono (allBoundedDigitsSet_subset_levelSet_zero hθ0 hθ1 hm0 hm_nsq hθm)))

end Papers.arxiv_2604_00587

end
