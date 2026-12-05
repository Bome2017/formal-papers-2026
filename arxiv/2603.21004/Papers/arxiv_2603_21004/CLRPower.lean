module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21004.CLRTest

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Decision-Theoretic Frontier Attainability of the CLR Test

This module formalizes Theorem 1 from Section 3 of
Moreira, Ridder, and Sharifvaghefi (`arXiv:2603.21004v1`) under standard Lean axioms, building on
the rotated randomized CLR test and finite-sample gap bounds in `CLRTest`:

1. **Constructive critical-level schedule**: `exists_clrCriticalLevel_schedule` constructs an
   explicit level schedule $\alpha(d) \in (0, 1)$ with $\alpha(d) \to 0$,
   $q_{1-\alpha(d)}(k) / d \to 0$, and
   $(\max\{0, d - q_{1-\alpha(d)}(k)\})^2 / d \to \infty$.
2. **Theorem 1**:
   `clr_power_size_gap_tendsto_one_iff_of_schedule` and
   `clr_power_size_gap_tendsto_one_of_exists_test_of_schedule` prove the schedule-parameterized
   frontier equivalence and Kraft corollary under the sharp condition
   $(\max\{0, d - q_{1-\alpha(d)}(k)\})^2 / d \to \infty$;
   `clr_power_size_gap_tendsto_one_iff` and `clr_power_size_gap_tendsto_one_of_exists_test` prove
   the existential Theorem 1 frontier equivalence and Kraft corollary without restricting $d_m$.

## Source correspondence

Corresponds to `Low_Power_arxiv.tex` Section 3, Theorem 1
(`\label{thm:power_lower_bound_clr_test}`, lines 573--592).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2603_21004

section TheoremOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma minHullTVDist_le_one [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    minHullTVDist S β₀ d ≤ 1 :=
  (minHullTVDist_le_cdf_chiSquared hS β₀ hd).trans (cdf_le_one _ _)

private lemma tendsto_atTop_of_tendsto_minHullTVDist [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {dₘ : ℕ → ℝ} (hd : ∀ m, 0 ≤ dₘ m)
    (htv : Tendsto (fun m ↦ minHullTVDist S β₀ (dₘ m)) atTop (𝓝 1)) :
    Tendsto dₘ atTop atTop := by
  rw [Filter.tendsto_atTop]; intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hcdf_lt : cdf (TauCeti.Probability.chiSquaredMeasure 1) (M / 4) < 1 := by
    rw [← show (Real.sqrt M) ^ 2 / 4 = M / 4 by rw [Real.sq_sqrt hM_pos.le],
      ProbabilityTheory.cdf_chiSquaredMeasure_one_eq_cdf_gaussianReal]
    linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (|Real.sqrt M| / 2)]
  filter_upwards [htv.eventually (Ioi_mem_nhds hcdf_lt)] with m hm
  by_contra hlt; push Not at hlt
  have hle_cdf := (minHullTVDist_le_cdf_chiSquared hS β₀ (hd m)).trans
    ((monotone_cdf (TauCeti.Probability.chiSquaredMeasure 1))
      (div_le_div_of_nonneg_right (hlt.le.trans (le_max_left B 1)) (by norm_num)))
  linarith

/-- Constructive critical-level schedule $\alpha : \mathbb{R} \to (0, 1)$ satisfying
$\alpha(d) \to 0$, $q_{1-\alpha(d)}(k) / d \to 0$, and
$(\max\{0, d - q_{1-\alpha(d)}(k)\})^2 / d \to \infty$ as $d \to \infty$. -/
theorem exists_clrCriticalLevel_schedule {k : ℝ} (hk : 0 < k) :
    ∃ α : ℝ → ℝ, (∀ d, α d ∈ Set.Ioo (0 : ℝ) 1) ∧
      Tendsto α atTop (𝓝 0) ∧
      Tendsto (fun d ↦ chiSqQuantile k (α d) / d) atTop (𝓝 0) ∧
      Tendsto (fun d ↦ (max 0 (d - chiSqQuantile k (α d))) ^ 2 / d) atTop atTop := by
  have hcdf_top : Tendsto (cdf (TauCeti.Probability.chiSquaredMeasure k)) atTop (𝓝 1) :=
    tendsto_cdf_atTop (TauCeti.Probability.chiSquaredMeasure k)
  obtain ⟨R, hR⟩ := (hcdf_top.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  let α : ℝ → ℝ := fun d ↦ 1 - cdf (TauCeti.Probability.chiSquaredMeasure k) (max R (Real.sqrt d))
  have hα : ∀ d : ℝ, α d ∈ Set.Ioo (0 : ℝ) 1 := fun d ↦ by
    have hlt1 : cdf (TauCeti.Probability.chiSquaredMeasure k) (max R (Real.sqrt d)) < 1 := by
      rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk]
      exact TauCeti.Probability.cdf_gammaMeasure_lt_one (half_pos hk) (by norm_num) _
    have hge_half :
        (1 / 2 : ℝ) ≤ cdf (TauCeti.Probability.chiSquaredMeasure k) (max R (Real.sqrt d)) :=
      hR.le.trans (monotone_cdf _ (le_max_left R _))
    exact ⟨sub_pos.mpr hlt1, by linarith⟩
  have hα0 : Tendsto α atTop (𝓝 0) := by
    have hmax_atTop : Tendsto (fun d : ℝ ↦ max R (Real.sqrt d)) atTop atTop :=
      tendsto_atTop_mono (fun d ↦ le_max_right R (Real.sqrt d)) Real.tendsto_sqrt_atTop
    have hcdf_lim :
        Tendsto (fun d : ℝ ↦ cdf (TauCeti.Probability.chiSquaredMeasure k) (max R (Real.sqrt d)))
          atTop (𝓝 1) :=
      hcdf_top.comp hmax_atTop
    have hsub : Tendsto (fun d : ℝ ↦
        1 - cdf (TauCeti.Probability.chiSquaredMeasure k) (max R (Real.sqrt d)))
        atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hcdf_lim
    rwa [sub_self] at hsub
  have hq_le : ∀ d : ℝ, chiSqQuantile k (α d) ≤ max R (Real.sqrt d) := fun d ↦ by
    rw [chiSqQuantile_def, MeasureTheory.Measure.quantile_le_iff
      (TauCeti.Probability.chiSquaredMeasure k)
      (by linarith [(hα d).2]) (by linarith [(hα d).1])]
    have hα_eq : 1 - α d = cdf (TauCeti.Probability.chiSquaredMeasure k) (max R (Real.sqrt d)) := by
      dsimp only [α]; ring
    exact hα_eq.le
  have hq_nn : ∀ d : ℝ, 0 ≤ chiSqQuantile k (α d) := fun d ↦
    chiSqQuantile_nonneg k hk.le (hα d)
  have hev_sqrt : ∀ᶠ d : ℝ in atTop, chiSqQuantile k (α d) ≤ Real.sqrt d ∧ 4 ≤ d := by
    filter_upwards [eventually_ge_atTop (max 4 (R ^ 2))] with d hd
    have hR_sqrt : R ≤ Real.sqrt d :=
      Real.le_sqrt_of_sq_le ((le_max_right 4 (R ^ 2)).trans hd)
    exact ⟨(hq_le d).trans (max_le hR_sqrt le_rfl), (le_max_left 4 (R ^ 2)).trans hd⟩
  have hq_div : Tendsto (fun d ↦ chiSqQuantile k (α d) / d) atTop (𝓝 0) := by
    have hinv : Tendsto (fun d : ℝ ↦ (Real.sqrt d)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [hev_sqrt] with d ⟨_, hd4⟩
      exact div_nonneg (hq_nn d) (by linarith)
    · filter_upwards [hev_sqrt] with d ⟨hq_d, hd4⟩
      have hd_pos : 0 < d := by linarith
      have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
      calc
        chiSqQuantile k (α d) / d ≤ Real.sqrt d / d :=
          div_le_div_of_nonneg_right hq_d hd_pos.le
        _ = Real.sqrt d / (Real.sqrt d * Real.sqrt d) := by rw [Real.mul_self_sqrt hd_pos.le]
        _ = (Real.sqrt d)⁻¹ := by
          rw [← div_div, div_self hsqrt_pos.ne', one_div]
  have hx_div : Tendsto (fun d ↦ (max 0 (d - chiSqQuantile k (α d))) ^ 2 / d) atTop atTop := by
    have hle : ∀ᶠ d : ℝ in atTop,
        d / 4 ≤ (max 0 (d - chiSqQuantile k (α d))) ^ 2 / d := by
      filter_upwards [hev_sqrt] with d ⟨hq_d, hd4⟩
      have hd_pos : 0 < d := by linarith
      have hsqrt_half : Real.sqrt d ≤ d / 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by linarith, ?_⟩
        have h4d : 0 ≤ d * (d - 4) / 4 := div_nonneg (mul_nonneg (by linarith) (by linarith))
          (by norm_num)
        linarith [show (d / 2) ^ 2 - d = d * (d - 4) / 4 by ring]
      have hx_ge : d / 2 ≤ max 0 (d - chiSqQuantile k (α d)) :=
        le_trans (by linarith) (le_max_right 0 _)
      have hsq : (d / 2) ^ 2 ≤ (max 0 (d - chiSqQuantile k (α d))) ^ 2 :=
        sq_le_sq' (by linarith) hx_ge
      have hdiv : d / 4 = (d / 2) ^ 2 / d := (eq_div_iff hd_pos.ne').mpr (by ring)
      rw [hdiv]
      exact div_le_div_of_nonneg_right hsq hd_pos.le
    have hid : Tendsto (fun d : ℝ ↦ d) atTop atTop := tendsto_id
    exact tendsto_atTop_mono' atTop hle (hid.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  exact ⟨α, hα, hα0, hq_div, hx_div⟩

private lemma clrPowerSizeGap_tendsto_one_of_schedule [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {α : ℝ → ℝ} (hα : ∀ d, 0 ≤ d → α d ∈ Set.Ioo (0 : ℝ) 1)
    (hα0 : Tendsto α atTop (𝓝 0))
    (hq : Tendsto (fun d ↦
      (max 0 (d - chiSqQuantile (Fintype.card ι) (α d))) ^ 2 / d) atTop atTop)
    {dₘ : ℕ → ℝ} (hd : ∀ m, 0 ≤ dₘ m) (hd_atTop : Tendsto dₘ atTop atTop) :
    Tendsto (fun m ↦ clrPowerSizeGap S β₀ (dₘ m) (α (dₘ m))) atTop (𝓝 1) := by
  let k : ℝ := Fintype.card ι
  have hk_pos : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  let q : ℝ → ℝ := fun d ↦ chiSqQuantile k (α d)
  let x : ℝ → ℝ := fun d ↦ max 0 (d - q d)
  have hq_sq_atTop : Tendsto (fun d ↦ (x d) ^ 2 / d) atTop atTop := hq
  have hx_atTop_d : Tendsto x atTop atTop := by
    have hle : ∀ᶠ d : ℝ in atTop, (x d) ^ 2 / d ≤ x d := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd_pos
      have hq_nn : 0 ≤ q d := chiSqQuantile_nonneg k hk_pos.le (hα d hd_pos.le)
      have hx_nn : 0 ≤ x d := le_max_left 0 _
      have hx_le : x d ≤ d := max_le hd_pos.le (sub_le_self d hq_nn)
      have hsq : (x d) ^ 2 ≤ x d * d := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hx_le hx_nn
      exact (div_le_iff₀ hd_pos).mpr hsq
    exact tendsto_atTop_mono' atTop hle hq_sq_atTop
  have hx_atTop : Tendsto (fun m ↦ x (dₘ m)) atTop atTop := hx_atTop_d.comp hd_atTop
  have hxq_atTop : Tendsto (fun m ↦ (x (dₘ m)) ^ 2 / dₘ m) atTop atTop :=
    hq_sq_atTop.comp hd_atTop
  have hexp_zero : ∀ {f : ℕ → ℝ}, Tendsto f atTop atTop →
      Tendsto (fun m ↦ Real.exp (-f m)) atTop (𝓝 0) := fun hf ↦
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hf)
  have ht_k : ∀ c : ℝ, 0 < c →
      Tendsto (fun m ↦ 2 * k * Real.exp (-x (dₘ m) / (c * k))) atTop (𝓝 0) := fun c hc ↦ by
    simp_rw [neg_div]
    simpa using tendsto_const_nhds.mul (hexp_zero (hx_atTop.atTop_div_const (by positivity)))
  have ht3 : Tendsto (fun m ↦ 2 * Real.exp (-(x (dₘ m)) ^ 2 / (128 * dₘ m))) atTop (𝓝 0) := by
    have hrew : (fun m ↦ 2 * Real.exp (-(x (dₘ m)) ^ 2 / (128 * dₘ m))) =
        fun m ↦ 2 * Real.exp (-((x (dₘ m)) ^ 2 / dₘ m / 128)) := by
      funext m
      refine congrArg (fun t ↦ 2 * Real.exp t) ?_
      rw [neg_div, div_div, show dₘ m * 128 = 128 * dₘ m from mul_comm _ _]
    rw [hrew]
    simpa using tendsto_const_nhds.mul (hexp_zero (hxq_atTop.atTop_div_const (by norm_num)))
  have hα_lim : Tendsto (fun m ↦ α (dₘ m)) atTop (𝓝 0) := hα0.comp hd_atTop
  have hlow_lim : Tendsto (fun m ↦
      1 - 2 * k * Real.exp (-x (dₘ m) / (4 * k)) - 2 * k * Real.exp (-x (dₘ m) / (8 * k)) -
        2 * Real.exp (-(x (dₘ m)) ^ 2 / (128 * dₘ m)) - α (dₘ m)) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht_k 4 (by norm_num))).sub
      (ht_k 8 (by norm_num))).sub ht3 |>.sub hα_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
    (fun m ↦ clrPowerSizeGap_ge hS β₀ (hα (dₘ m) (hd m)) (hd m)) (fun m ↦ ?_)
  rw [clrPowerSizeGap_def]
  exact (any_test_power_size_gap_le_minHullTVDist hS β₀ (hd m)
    (clrTestRotated_isRandomizedTest hS β₀ (hα (dₘ m) (hd m)))).trans
    (minHullTVDist_le_one hS β₀ (hd m))

/-- **Theorem 1 (`\label{thm:power_lower_bound_clr_test}`, schedule-parameterized)**:
Under Assumption NA, for any critical-level schedule $\alpha : \mathbb{R} \to (0, 1)$ with
$\alpha(d) \to 0$ and $(\max\{0, d - q_{1-\alpha(d)}(k)\})^2 / d \to \infty$ as $d \to \infty$,
and any separation sequence $d_m \ge 0$, the power--size gap of the CLR test converges to $1$
if and only if `minHullTVDist S β₀ (dₘ m)` converges to $1$. -/
theorem clr_power_size_gap_tendsto_one_iff_of_schedule [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {α : ℝ → ℝ} (hα : ∀ d, 0 ≤ d → α d ∈ Set.Ioo (0 : ℝ) 1)
    (hα0 : Tendsto α atTop (𝓝 0))
    (hq : Tendsto (fun d ↦
      (max 0 (d - chiSqQuantile (Fintype.card ι) (α d))) ^ 2 / d) atTop atTop)
    {dₘ : ℕ → ℝ} (hd : ∀ m, 0 ≤ dₘ m) :
    Tendsto (fun m ↦ clrPowerSizeGap S β₀ (dₘ m) (α (dₘ m))) atTop (𝓝 1) ↔
      Tendsto (fun m ↦ minHullTVDist S β₀ (dₘ m)) atTop (𝓝 1) := by
  constructor
  · intro hclr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hclr tendsto_const_nhds
      (fun m ↦ ?_) (fun m ↦ minHullTVDist_le_one hS β₀ (hd m))
    rw [clrPowerSizeGap_def]
    exact any_test_power_size_gap_le_minHullTVDist hS β₀ (hd m)
      (clrTestRotated_isRandomizedTest hS β₀ (hα (dₘ m) (hd m)))
  · intro htv
    exact clrPowerSizeGap_tendsto_one_of_schedule hS β₀ hα hα0 hq hd
      (tendsto_atTop_of_tendsto_minHullTVDist hS β₀ hd htv)

/-- Kraft corollary of Theorem 1 (`\label{thm:power_lower_bound_clr_test}`,
schedule-parameterized): under Assumption NA and any sharp critical-level schedule $\alpha$, if
any sequence of randomized tests has power--size gap converging to $1$, then the power--size gap
of the CLR test along $\alpha(d_m)$ also converges to $1$. -/
theorem clr_power_size_gap_tendsto_one_of_exists_test_of_schedule [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {α : ℝ → ℝ} (hα : ∀ d, 0 ≤ d → α d ∈ Set.Ioo (0 : ℝ) 1)
    (hα0 : Tendsto α atTop (𝓝 0))
    (hq : Tendsto (fun d ↦
      (max 0 (d - chiSqQuantile (Fintype.card ι) (α d))) ^ 2 / d) atTop atTop)
    {dₘ : ℕ → ℝ} (hd : ∀ m, 0 ≤ dₘ m)
    {ψₘ : ℕ → EuclideanSpace ℝ (Fin 2 × ι) → ℝ}
    (hψ_rand : ∀ m, ProbabilityTheory.IsRandomizedTest (ψₘ m))
    (hψ_gap : Tendsto (fun m ↦ testPowerSizeGap S β₀ (dₘ m) (ψₘ m)) atTop (𝓝 1)) :
    Tendsto (fun m ↦ clrPowerSizeGap S β₀ (dₘ m) (α (dₘ m))) atTop (𝓝 1) := by
  have htv : Tendsto (fun m ↦ minHullTVDist S β₀ (dₘ m)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hψ_gap tendsto_const_nhds
      (fun m ↦ any_test_power_size_gap_le_minHullTVDist hS β₀ (hd m) (hψ_rand m))
      (fun m ↦ minHullTVDist_le_one hS β₀ (hd m))
  exact (clr_power_size_gap_tendsto_one_iff_of_schedule hS β₀ hα hα0 hq hd).mpr htv

/-- **Theorem 1**:
Under Assumption NA, for any separation sequence $d_m \ge 0$, there exists a critical-level
sequence $\alpha_m \in (0, 1)$ for which the power--size gap of the CLR test converges to $1$ if
and only if the minimum total variation distance between $\mathcal{C}_0$ and $\mathcal{C}_1(d_m)$
converges to $1$. -/
theorem clr_power_size_gap_tendsto_one_iff [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {dₘ : ℕ → ℝ} (hd : ∀ m, 0 ≤ dₘ m) :
    (∃ αₘ : ℕ → ℝ, (∀ m, αₘ m ∈ Set.Ioo (0 : ℝ) 1) ∧
      Tendsto (fun m ↦ clrPowerSizeGap S β₀ (dₘ m) (αₘ m)) atTop (𝓝 1)) ↔
      Tendsto (fun m ↦ minHullTVDist S β₀ (dₘ m)) atTop (𝓝 1) := by
  constructor
  · rintro ⟨αₘ, hα, hclr⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hclr tendsto_const_nhds
      (fun m ↦ ?_) (fun m ↦ minHullTVDist_le_one hS β₀ (hd m))
    rw [clrPowerSizeGap_def]
    exact any_test_power_size_gap_le_minHullTVDist hS β₀ (hd m)
      (clrTestRotated_isRandomizedTest hS β₀ (hα m))
  · intro htv
    obtain ⟨α, hα, hα0, _, hq⟩ :=
      exists_clrCriticalLevel_schedule (k := (Fintype.card ι : ℝ))
        (Nat.cast_pos.mpr Fintype.card_pos)
    refine ⟨fun m ↦ α (dₘ m), fun m ↦ hα (dₘ m), ?_⟩
    exact (clr_power_size_gap_tendsto_one_iff_of_schedule hS β₀ (fun d _ ↦ hα d)
      hα0 hq hd).mpr htv

/-- Kraft corollary of Theorem 1: if any sequence of
randomized tests has power--size gap converging to $1$, then there exists a sequence of nominal
levels $\alpha_m \in (0, 1)$ with $\alpha_m \to 0$ such that the power--size gap of the CLR test
also converges to $1$. -/
theorem clr_power_size_gap_tendsto_one_of_exists_test [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {dₘ : ℕ → ℝ} (hd : ∀ m, 0 ≤ dₘ m)
    {ψₘ : ℕ → EuclideanSpace ℝ (Fin 2 × ι) → ℝ}
    (hψ_rand : ∀ m, ProbabilityTheory.IsRandomizedTest (ψₘ m))
    (hψ_gap : Tendsto (fun m ↦ testPowerSizeGap S β₀ (dₘ m) (ψₘ m)) atTop (𝓝 1)) :
    ∃ αₘ : ℕ → ℝ, (∀ m, αₘ m ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto αₘ atTop (𝓝 0) ∧
      Tendsto (fun m ↦ clrPowerSizeGap S β₀ (dₘ m) (αₘ m)) atTop (𝓝 1) := by
  have htv : Tendsto (fun m ↦ minHullTVDist S β₀ (dₘ m)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hψ_gap tendsto_const_nhds
      (fun m ↦ any_test_power_size_gap_le_minHullTVDist hS β₀ (hd m) (hψ_rand m))
      (fun m ↦ minHullTVDist_le_one hS β₀ (hd m))
  have hd_atTop : Tendsto dₘ atTop atTop :=
    tendsto_atTop_of_tendsto_minHullTVDist hS β₀ hd htv
  obtain ⟨α, hα, hα0, _, hq⟩ :=
    exists_clrCriticalLevel_schedule (k := (Fintype.card ι : ℝ))
      (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨fun m ↦ α (dₘ m), fun m ↦ hα (dₘ m), hα0.comp hd_atTop,
    clr_power_size_gap_tendsto_one_of_exists_test_of_schedule hS β₀ (fun d _ ↦ hα d)
      hα0 hq hd hψ_rand hψ_gap⟩

/-- Non-vacuity witness for the bounded (non-diverging) regime of
`clr_power_size_gap_tendsto_one_iff`: on the canonical 2-instrument identity covariance design
$S = I_4$, $\beta_0 = 0$, $d_m \equiv 1$, neither the minimum total variation distance nor the
CLR power--size gap for any critical-level sequence converges to $1$. -/
theorem clr_power_size_gap_bounded_false_witness :
    ¬ Tendsto (fun _ : ℕ ↦ minHullTVDist (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 0 1)
        atTop (𝓝 1) ∧
    ¬ ∃ αₘ : ℕ → ℝ, (∀ m, αₘ m ∈ Set.Ioo (0 : ℝ) 1) ∧
      Tendsto (fun m ↦
        clrPowerSizeGap (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 0 1 (αₘ m))
        atTop (𝓝 1) := by
  let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
  have hS : S.PosDef := Matrix.PosDef.one
  have hnot_tv : ¬ Tendsto (fun _ : ℕ ↦ minHullTVDist S 0 (1 : ℝ)) atTop (𝓝 1) := by
    intro htv
    have hle : minHullTVDist S 0 (1 : ℝ) ≤
        cdf (TauCeti.Probability.chiSquaredMeasure 1) (1 / 4) :=
      minHullTVDist_le_cdf_chiSquared hS 0 zero_le_one
    have hlt : cdf (TauCeti.Probability.chiSquaredMeasure 1) (1 / 4) < 1 := by
      rw [show (1 / 4 : ℝ) = (1 : ℝ) ^ 2 / 4 by norm_num,
        ProbabilityTheory.cdf_chiSquaredMeasure_one_eq_cdf_gaussianReal]
      linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (|(1 : ℝ)| / 2)]
    have heq : (1 : ℝ) = minHullTVDist S 0 (1 : ℝ) :=
      tendsto_nhds_unique htv tendsto_const_nhds
    linarith
  refine ⟨hnot_tv, ?_⟩
  rwa [clr_power_size_gap_tendsto_one_iff hS 0 (fun _ ↦ zero_le_one)]

/-- Non-vacuity witness for the diverging regime and Kraft corollary of
`clr_power_size_gap_tendsto_one_iff`: on the canonical 2-instrument identity covariance design
$S = I_4$, $\beta_0 = 0$, $d_m = m$, there exists a sequence of randomized tests whose
power--size gap converges to $1$. -/
theorem clr_power_size_gap_diverging_witness :
    ∃ ψₘ : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ,
      (∀ m, ProbabilityTheory.IsRandomizedTest (ψₘ m)) ∧
      Tendsto (fun m : ℕ ↦
        testPowerSizeGap (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 0 (m : ℝ) (ψₘ m))
        atTop (𝓝 1) := by
  let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
  have hS : S.PosDef := Matrix.PosDef.one
  obtain ⟨α, hα, hα0, _, hq⟩ :=
    exists_clrCriticalLevel_schedule (k := (Fintype.card (Fin 2) : ℝ))
      (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨fun m ↦ clrTestRotated S 0 (α (m : ℝ)),
    fun m ↦ clrTestRotated_isRandomizedTest hS 0 (hα (m : ℝ)), ?_⟩
  have hlim : Tendsto (fun m : ℕ ↦ clrPowerSizeGap S 0 (m : ℝ) (α (m : ℝ))) atTop (𝓝 1) :=
    clrPowerSizeGap_tendsto_one_of_schedule hS 0 (fun d _ ↦ hα d) hα0 hq
      (fun m ↦ Nat.cast_nonneg m) tendsto_natCast_atTop_atTop
  simp_rw [clrPowerSizeGap_def] at hlim
  exact hlim

end TheoremOne

end Papers.arxiv_2603_21004

end
