module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Ram, Aaditya Ramdas, "An Asymptotic
   Law of the Iterated Logarithm for $\mathrm{KL}_{\inf}$", arXiv:2602.05259,
   https://arxiv.org/abs/2602.05259v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2602_05259.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.HartmanWintner.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bounded-Support Law of the Iterated Logarithm for Empirical $\mathrm{KL}_{\inf}$

This module formalizes the upper and exact laws of the iterated logarithm for the empirical
one-sided Kullback–Leibler projection functional $\mathrm{KL}_{\inf}(\widehat{P}_t, \mu)$ of
independent and identically distributed observations supported on a compact interval $[a, b]$ with
positive variance, following `arXiv:2602.05259v1` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2602_05259.ae_hartman_wintner_empiricalMean`,
  `Papers.arxiv_2602_05259.ae_limsup_meanDeficit_sq_div_eq_one`,
  `Papers.arxiv_2602_05259.ae_limsup_mul_meanDeficit_sq_div_empiricalVar_eq_one`: 1-indexed
  empirical-mean Hartman–Wintner law and one-sided squared mean-deficit iterated-logarithm laws
  normalizing by both the population variance and the empirical variance.
* `Papers.arxiv_2602_05259.ae_eventually_klInf_le_one_add_mul_quadratic`,
  `Papers.arxiv_2602_05259.ae_eventually_klInf_ge_one_sub_mul_quadratic`: almost-sure
  $(1 \pm \varepsilon)$ local-quadratic asymptotic upper and lower bounds comparing
  $\mathrm{KL}_{\inf}(\widehat{P}_t, \mu)$ to $\Delta_t^2 / (2\widehat{\sigma}_t^2)$ on $[a, b]$.
* `Papers.arxiv_2602_05259.ae_limsup_lilRatio_le_one`,
  `Papers.arxiv_2602_05259.prob_limsup_lilRatio_le_one`,
  `Papers.arxiv_2602_05259.ae_eventually_klInf_le_one_add_mul_log_log_div`: upper law of the
  iterated logarithm for $\mathrm{KL}_{\inf}(\widehat{P}_t, \mu)$ in almost-sure, probability-one,
  and eventual $(1 + \varepsilon) \log\log t / t$ forms.
* `Papers.arxiv_2602_05259.ae_limsup_lilRatio_eq_one`,
  `Papers.arxiv_2602_05259.prob_limsup_lilRatio_eq_one`,
  `Papers.arxiv_2602_05259.ae_limsup_toReal_lilRatio_eq_one`: exact law of the iterated
  logarithm $\limsup_{t \to \infty} (t / \log\log t)\,\mathrm{KL}_{\inf}(\widehat{P}_t, \mu) = 1$
  in `ℝ≥0∞`, probability-one, and `ℝ`-valued `.toReal` forms.
* `Papers.arxiv_2602_05259.ae_limsup_lilRatio_rademacher_eq_one`,
  `Papers.arxiv_2602_05259.exists_bounded_klInf_lil_witness`: concrete Rademacher infinite-product
  instantiation on $[-1, 1]$ witnessing joint non-vacuity of all bounded-support LIL hypotheses.

## Source correspondence

* `sec:upper-law` (`colt/appendix_lil_kl_inf.tex`):
  * `thm:LIL-KLinf`: `ae_limsup_lilRatio_le_one`, `prob_limsup_lilRatio_le_one`,
    `ae_eventually_klInf_le_one_add_mul_log_log_div`.
  * `eq:KL-asymp`: `ae_eventually_klInf_le_one_add_mul_quadratic`.
* `sec:LIL-KLinf-lower` (`colt/appendix_lil_kl_inf.tex`):
  * `thm:LIL-KLinf-equality`: `ae_limsup_lilRatio_eq_one`, `prob_limsup_lilRatio_eq_one`,
    `ae_limsup_toReal_lilRatio_eq_one`.
  * `eq:Delta-LIL`: `ae_hartman_wintner_empiricalMean`, `ae_limsup_meanDeficit_sq_div_eq_one`,
    `ae_limsup_mul_meanDeficit_sq_div_empiricalVar_eq_one`.
  * `eq:KL-inf-asymp`: `ae_eventually_klInf_ge_one_sub_mul_quadratic`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05259

/-! ### Private Filter, Measure, and Asymptotic Helpers -/

section PrivateHelpers

private lemma prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s) : P s = 1 := by
  have hsc : P sᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ = P (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ P s + P sᶜ := measure_union_le s sᶜ
    _ = P s := by rw [hsc, add_zero]

private lemma eventually_log_log_nat_pos :
    ∀ᶠ t : ℕ in atTop, 0 < Real.log (Real.log (t : ℝ)) :=
  ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 0

private lemma ae_forall_mem_Icc_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, 1 ≤ i → X i ω ∈ Set.Icc a b := by
  have hall : ∀ j : ℕ, ∀ᵐ ω ∂P, X (j + 1) ω ∈ Set.Icc a b := fun j ↦ by
    rw [ae_iff]
    have hpre : {ω | X (j + 1) ω ∉ Set.Icc a b} = (X (j + 1)) ⁻¹' (Set.Icc a b)ᶜ := rfl
    have hpre1 : {ω | X 1 ω ∉ Set.Icc a b} = (X 1) ⁻¹' (Set.Icc a b)ᶜ := rfl
    rw [hpre, (hident j).measure_mem_eq isClosed_Icc.measurableSet.compl, ← hpre1]
    exact ae_iff.mp hsupp
  filter_upwards [ae_all_iff.mpr hall] with ω hω i hi
  have hsub : i - 1 + 1 = i := by omega
  simpa only [hsub] using hω (i - 1)

private lemma frequently_lt_of_liminf_lt_real {u : ℕ → ℝ} {b : ℝ}
    (hb_le : atTop.IsBoundedUnder (· ≤ ·) u) (h : liminf u atTop < b) :
    ∃ᶠ t : ℕ in atTop, u t < b := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  push Not at hnot
  exact absurd (le_liminf_of_le hb_le.isCoboundedUnder_ge hnot) (not_le_of_gt h)

private lemma frequently_gt_of_lt_limsup_real {u : ℕ → ℝ} {a : ℝ}
    (hb_ge : atTop.IsBoundedUnder (· ≥ ·) u) (h : a < limsup u atTop) :
    ∃ᶠ t : ℕ in atTop, a < u t := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  push Not at hnot
  exact absurd (limsup_le_of_le hb_ge.isCoboundedUnder_le hnot) (not_le_of_gt h)

private lemma limsup_max_zero_neg_sq_eq_one {z q : ℕ → ℝ}
    (hliminf : liminf z atTop = -1)
    (hb_le : atTop.IsBoundedUnder (· ≤ ·) z)
    (hb_ge : atTop.IsBoundedUnder (· ≥ ·) z)
    (hq_eq : ∀ᶠ t : ℕ in atTop, q t = (max 0 (-z t)) ^ 2) :
    atTop.IsBoundedUnder (· ≤ ·) q ∧
      atTop.IsBoundedUnder (· ≥ ·) q ∧
      limsup q atTop = 1 := by
  have ⟨m, hm⟩ := hb_ge
  have hm' : ∀ᶠ t : ℕ in atTop, m ≤ z t := Filter.eventually_map.mp hm
  have hq_bdd_le : atTop.IsBoundedUnder (· ≤ ·) q := by
    refine ⟨(max 0 (-m)) ^ 2, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hq_eq, hm'] with t hqt hmt
    rw [hqt]
    have hmax : max 0 (-z t) ≤ max 0 (-m) := max_le_max_left 0 (neg_le_neg hmt)
    exact pow_le_pow_left₀ (le_max_left 0 _) hmax 2
  have hq_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) q := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hq_eq] with t hqt
    rw [hqt]
    exact sq_nonneg _
  refine ⟨hq_bdd_le, hq_bdd_ge, le_antisymm ?_ ?_⟩
  · by_contra! hgt
    set L := limsup q atTop
    have h1ltL : 1 < L := hgt
    set δ := min ((L - 1) / 4) 1
    have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδL : δ ≤ (L - 1) / 4 := min_le_left _ _
    have hlt_liminf : -(1 + δ) < liminf z atTop := by linarith
    have hev_z : ∀ᶠ t : ℕ in atTop, -(1 + δ) < z t :=
      eventually_lt_of_lt_liminf hlt_liminf hb_ge
    have hev_q : ∀ᶠ t : ℕ in atTop, q t ≤ (1 + δ) ^ 2 := by
      filter_upwards [hq_eq, hev_z] with t hqt hzt
      rw [hqt]
      have hmax : max 0 (-z t) ≤ 1 + δ := max_le (by positivity) (by linarith)
      exact pow_le_pow_left₀ (le_max_left 0 _) hmax 2
    have hle := limsup_le_of_le hq_bdd_ge.isCoboundedUnder_le hev_q
    nlinarith
  · by_contra! hlt
    set L := limsup q atTop
    have hLlt1 : L < 1 := hlt
    set δ := min ((1 - L) / 3) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    have hδL : δ ≤ (1 - L) / 3 := min_le_left _ _
    have hliminf_lt : liminf z atTop < -(1 - δ) := by linarith
    have hfreq_z : ∃ᶠ t : ℕ in atTop, z t < -(1 - δ) :=
      frequently_lt_of_liminf_lt_real hb_le hliminf_lt
    have hfreq_q : ∃ᶠ t : ℕ in atTop, (1 - δ) ^ 2 ≤ q t := by
      refine (hfreq_z.and_eventually hq_eq).mono fun t ⟨hzt, hqt⟩ ↦ ?_
      rw [hqt]
      have h1mδ : 0 ≤ 1 - δ := by linarith
      have hle_max : 1 - δ ≤ max 0 (-z t) := le_trans (by linarith) (le_max_right 0 (-z t))
      exact pow_le_pow_left₀ h1mδ hle_max 2
    have hge := le_limsup_of_frequently_le hfreq_q hq_bdd_le
    nlinarith

private lemma limsup_mul_tendsto_one_eq_one {c q w : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1))
    (hq_nonneg : ∀ᶠ t : ℕ in atTop, 0 ≤ q t)
    (hw_eq : ∀ᶠ t : ℕ in atTop, w t = c t * q t)
    (hq_bdd_le : atTop.IsBoundedUnder (· ≤ ·) q)
    (hq_limsup : limsup q atTop = 1) :
    atTop.IsBoundedUnder (· ≤ ·) w ∧
      atTop.IsBoundedUnder (· ≥ ·) w ∧
      limsup w atTop = 1 := by
  have ⟨M, hM⟩ := hq_bdd_le
  have hM' : ∀ᶠ t : ℕ in atTop, q t ≤ M := Filter.eventually_map.mp hM
  have hc_lt2 : ∀ᶠ t : ℕ in atTop, c t < 2 :=
    hc.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hc_pos : ∀ᶠ t : ℕ in atTop, 0 < c t :=
    hc.eventually (lt_mem_nhds zero_lt_one)
  have hq_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) q := ⟨0, Filter.eventually_map.mpr hq_nonneg⟩
  have hw_bdd_le : atTop.IsBoundedUnder (· ≤ ·) w := by
    refine ⟨2 * max M 0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hw_eq, hq_nonneg, hM', hc_lt2] with t hwt hqt0 hqtM hct2
    rw [hwt]
    have hqM0 : q t ≤ max M 0 := hqtM.trans (le_max_left M 0)
    calc c t * q t ≤ 2 * q t := mul_le_mul_of_nonneg_right hct2.le hqt0
      _ ≤ 2 * max M 0 := mul_le_mul_of_nonneg_left hqM0 zero_le_two
  have hw_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) w := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hw_eq, hq_nonneg, hc_pos] with t hwt hqt0 hct0
    rw [hwt]
    exact mul_nonneg hct0.le hqt0
  refine ⟨hw_bdd_le, hw_bdd_ge, le_antisymm ?_ ?_⟩
  · by_contra! hgt
    set L := limsup w atTop
    set δ := min ((L - 1) / 4) 1
    have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδL : δ ≤ (L - 1) / 4 := min_le_left _ _
    have hc_le : ∀ᶠ t : ℕ in atTop, c t < 1 + δ :=
      hc.eventually (gt_mem_nhds (by linarith))
    have hq_le : ∀ᶠ t : ℕ in atTop, q t < 1 + δ :=
      eventually_lt_of_limsup_lt (by linarith) hq_bdd_le
    have hev_w : ∀ᶠ t : ℕ in atTop, w t ≤ (1 + δ) ^ 2 := by
      filter_upwards [hw_eq, hq_nonneg, hc_pos, hc_le, hq_le] with t hwt hqt0 _ hct hqt
      rw [hwt, sq]
      exact mul_le_mul hct.le hqt.le hqt0 (by positivity)
    have hle := limsup_le_of_le hw_bdd_ge.isCoboundedUnder_le hev_w
    nlinarith
  · by_contra! hlt
    set L := limsup w atTop
    set δ := min ((1 - L) / 3) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    have hδL : δ ≤ (1 - L) / 3 := min_le_left _ _
    have hc_ge : ∀ᶠ t : ℕ in atTop, 1 - δ < c t :=
      hc.eventually (lt_mem_nhds (by linarith))
    have hq_freq : ∃ᶠ t : ℕ in atTop, 1 - δ < q t :=
      frequently_gt_of_lt_limsup_real hq_bdd_ge (by linarith)
    have hfreq_w : ∃ᶠ t : ℕ in atTop, (1 - δ) ^ 2 ≤ w t := by
      refine (hq_freq.and_eventually (hw_eq.and hc_ge)).mono fun t ⟨hqt, hwt, hct⟩ ↦ ?_
      rw [hwt, sq]
      exact mul_le_mul hct.le hqt.le (by linarith) (by linarith)
    have hge := le_limsup_of_frequently_le hfreq_w hw_bdd_le
    nlinarith

private lemma tendsto_one_div_nat_add_atTop (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_inv_atTop_zero.comp htop).congr fun k ↦ (one_div ((k : ℝ) + c)).symm

end PrivateHelpers

/-! ### 1-Indexed Empirical Mean and Mean-Deficit Hartman–Wintner Laws -/

section MeanDeficitLIL

/-- Almost-sure 1-indexed Hartman–Wintner law of the iterated logarithm for the empirical mean
$\widehat{\mu}_t = t^{-1} \sum_{i=1}^t X_i$ of mutually independent and identically distributed
random variables with positive finite variance: almost surely, the normalized empirical-mean
deviations have `limsup = 1`, `liminf = -1`, and are bounded above and below in `ℝ`. -/
theorem ae_hartman_wintner_empiricalMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℕ ↦ (empiricalMean X t ω - P[X 1]) /
        Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) atTop = 1 ∧
      liminf (fun t : ℕ ↦ (empiricalMean X t ω - P[X 1]) /
        Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) atTop = -1 ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun t : ℕ ↦ (empiricalMean X t ω - P[X 1]) /
        Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun t : ℕ ↦ (empiricalMean X t ω - P[X 1]) /
        Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) := by
  have heq : ∀ ω : Ω,
      (fun t : ℕ ↦ (empiricalMean X t ω - P[X 1]) /
        Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) =
      (fun t : ℕ ↦ (((1 / (t : ℝ)) * ∑ j ∈ Finset.range t, X (j + 1) ω) - P[X 1]) /
        Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) := fun ω ↦ by
    ext t
    rw [empiricalMean_eq_sum_range, one_div_mul_eq_div]
  filter_upwards [hindep.ae_limsup_empiricalAvg_sub_div_eq_one hident hvar.ne',
    hindep.ae_liminf_empiricalAvg_sub_div_eq_neg_one hident hvar.ne',
    hindep.ae_isBoundedUnder_empiricalAvg_sub_div hident hvar.ne'] with ω hsup hinf hbdd
  rw [heq ω]
  exact ⟨hsup, hinf, hbdd.1, hbdd.2⟩

/-- One-sided squared mean-deficit law of the iterated logarithm: for 1-indexed i.i.d.
observations with positive finite variance, almost surely the sequence
$\Delta_t^2 / ((2\sigma^2 \log\log t) / t)$ is bounded above in `ℝ` and has `limsup` equal to
`1`. -/
theorem ae_limsup_meanDeficit_sq_div_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) :
    ∀ᵐ ω ∂P,
      atTop.IsBoundedUnder (· ≤ ·) (fun t : ℕ ↦
        (meanDeficit X (P[X 1]) t ω) ^ 2 /
          (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) ∧
      limsup (fun t : ℕ ↦
        (meanDeficit X (P[X 1]) t ω) ^ 2 /
          (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) atTop = 1 := by
  filter_upwards [ae_hartman_wintner_empiricalMean hindep hident hvar] with ω ⟨_, hinf, hble, hbge⟩
  set d : ℕ → ℝ := fun t ↦ 2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)
  set z : ℕ → ℝ := fun t ↦ (empiricalMean X t ω - P[X 1]) / Real.sqrt (d t)
  set q : ℕ → ℝ := fun t ↦ (meanDeficit X (P[X 1]) t ω) ^ 2 / d t
  have hq_eq : ∀ᶠ t : ℕ in atTop, q t = (max 0 (-z t)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, eventually_log_log_nat_pos] with t ht1 hll
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hd_pos : 0 < d t := by dsimp only [d]; positivity
    have hsqrt_pos : 0 < Real.sqrt (d t) := Real.sqrt_pos.mpr hd_pos
    have hmax_div : meanDeficit X (P[X 1]) t ω / Real.sqrt (d t) = max 0 (-z t) := by
      rw [meanDeficit_def]
      have hneg : (P[X 1] - empiricalMean X t ω) / Real.sqrt (d t) = -z t := by
        dsimp only [z]
        rw [← neg_sub (empiricalMean X t ω) (P[X 1]), neg_div]
      rcases le_total 0 (P[X 1] - empiricalMean X t ω) with h0 | h0
      · have hz0 : 0 ≤ -z t := hneg ▸ div_nonneg h0 hsqrt_pos.le
        rw [max_eq_right h0, max_eq_right hz0, hneg]
      · have hz0 : -z t ≤ 0 := hneg ▸ div_nonpos_of_nonpos_of_nonneg h0 hsqrt_pos.le
        rw [max_eq_left h0, max_eq_left hz0, zero_div]
    dsimp only [q]
    rw [← hmax_div, div_pow, Real.sq_sqrt hd_pos.le]
  obtain ⟨hq_le, _, hq_sup⟩ := limsup_max_zero_neg_sq_eq_one hinf hble hbge hq_eq
  exact ⟨hq_le, hq_sup⟩

/-- Self-normalized squared mean-deficit law of the iterated logarithm: replacing the population
variance $\sigma^2$ by the empirical variance $\widehat{\sigma}_t^2$, almost surely the sequence
$(t / \log\log t) \cdot (\Delta_t^2 / (2\widehat{\sigma}_t^2))$ is bounded above in `ℝ` and has
`limsup` equal to `1`. -/
theorem ae_limsup_mul_meanDeficit_sq_div_empiricalVar_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) :
    ∀ᵐ ω ∂P,
      atTop.IsBoundedUnder (· ≤ ·) (fun t : ℕ ↦
        ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
          ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))) ∧
      limsup (fun t : ℕ ↦
        ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
          ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))) atTop = 1 := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  filter_upwards [ae_limsup_meanDeficit_sq_div_eq_one hindep hident hvar,
    tendsto_empiricalVar_ae hmem hindep hident] with ω ⟨hq_le, hq_sup⟩ hvar_ae
  set q : ℕ → ℝ := fun t ↦
    (meanDeficit X (P[X 1]) t ω) ^ 2 /
      (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))
  set c : ℕ → ℝ := fun t ↦ Var[X 1; P] / empiricalVar X t ω
  set w : ℕ → ℝ := fun t ↦
    ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
      ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))
  have hc : Tendsto c atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Var[X 1; P])).div hvar_ae hvar.ne'
    rwa [div_self hvar.ne'] at h
  have hq_nonneg : ∀ᶠ t : ℕ in atTop, 0 ≤ q t := by
    filter_upwards [eventually_ge_atTop 1, eventually_log_log_nat_pos] with t ht1 hll
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    dsimp only [q]
    positivity
  have hw_eq : ∀ᶠ t : ℕ in atTop, w t = c t * q t := by
    filter_upwards [eventually_ge_atTop 1, eventually_log_log_nat_pos,
      hvar_ae.eventually (lt_mem_nhds hvar)] with t ht1 hll hvt_pos
    have ht_ne : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht1).ne'
    have hll_ne : Real.log (Real.log (t : ℝ)) ≠ 0 := hll.ne'
    have hvar_ne : Var[X 1; P] ≠ 0 := hvar.ne'
    have hvt_ne : empiricalVar X t ω ≠ 0 := hvt_pos.ne'
    dsimp only [w, c, q]
    field_simp [ht_ne, hll_ne, hvar_ne, hvt_ne]
  obtain ⟨hw_le, _, hw_sup⟩ := limsup_mul_tendsto_one_eq_one hc hq_nonneg hw_eq hq_le hq_sup
  exact ⟨hw_le, hw_sup⟩

end MeanDeficitLIL

/-! ### Local Quadratic Asymptotic Bounds on $[a, b]$ -/

section LocalQuadraticAsymptotics

/-- Almost-sure $(1 + \varepsilon)$ local-quadratic asymptotic upper bound for empirical
$\mathrm{KL}_{\inf}$ on $[a, b]$: for every $\varepsilon > 0$, almost surely for all sufficiently
large $t$, $\mathrm{KL}_{\inf}(\widehat{P}_t, \mu) \le (1 + \varepsilon) \Delta_t^2 /
(2\widehat{\sigma}_t^2)$. -/
theorem ae_eventually_klInf_le_one_add_mul_quadratic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      klInf a b (empiricalMeasure X t ω) (P[X 1]) ≤
        ENNReal.ofReal
          ((1 + ε) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))) := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  have hint : Integrable (X 1) P := hmem.integrable one_le_two
  filter_upwards [ae_forall_mem_Icc_of_identDistrib hident hsupp,
    tendsto_meanDeficit_ae hint hindep hident,
    tendsto_empiricalVar_ae hmem hindep hident] with ω hω_supp hω_def hω_var
  set rSeq : ℕ → ℝ := fun t ↦ (meanDeficit X (P[X 1]) t ω / empiricalVar X t ω) * (b - a)
  have hr_tendsto : Tendsto rSeq atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℕ ↦ meanDeficit X (P[X 1]) t ω / empiricalVar X t ω)
        atTop (𝓝 (0 / Var[X 1; P])) := hω_def.div hω_var hvar.ne'
    simpa only [zero_div, zero_mul] using hdiv.mul_const (b - a)
  have hrem_tendsto : Tendsto (fun t : ℕ ↦ 2 * rSeq t / (3 * (1 - rSeq t) ^ 3)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun t : ℕ ↦ 2 * rSeq t) atTop (𝓝 (2 * 0)) :=
      (tendsto_const_nhds (x := (2 : ℝ))).mul hr_tendsto
    have hden : Tendsto (fun t : ℕ ↦ 3 * (1 - rSeq t) ^ 3) atTop (𝓝 (3 * (1 - 0) ^ 3)) :=
      (tendsto_const_nhds (x := (3 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hr_tendsto).pow 3)
    have hden_ne : (3 * (1 - (0 : ℝ)) ^ 3 : ℝ) ≠ 0 := by norm_num
    have hdiv := hnum.div hden hden_ne
    have hz : (2 * (0 : ℝ)) / (3 * (1 - 0) ^ 3) = 0 := by norm_num
    rwa [hz] at hdiv
  filter_upwards [eventually_ge_atTop 1,
    hω_var.eventually (lt_mem_nhds hvar),
    hr_tendsto.eventually (gt_mem_nhds zero_lt_one),
    hrem_tendsto.eventually (gt_mem_nhds hε)] with t ht1 hvt_pos hrt_lt1 hrem_lt
  have hν_prob : IsProbabilityMeasure (empiricalMeasure X t ω) :=
    isProbabilityMeasure_empiricalMeasure_of_one_le X ht1 ω
  have hν_supp : empiricalMeasure X t ω (Set.Icc a b)ᶜ = 0 :=
    empiricalMeasure_compl_Icc_eq_zero fun i hi _ ↦ hω_supp i hi
  by_cases hdef0 : meanDeficit X (P[X 1]) t ω = 0
  · have hμ_le : P[X 1] ≤ ∫ x, x ∂(empiricalMeasure X t ω) := by
      rw [← empiricalMean_def]
      exact (meanDeficit_eq_zero_iff X (P[X 1]) t ω).mp hdef0
    rw [klInf_eq_zero_of_le_integral hν_supp hμ_le]
    simp
  · have hdef_pos : 0 < meanDeficit X (P[X 1]) t ω :=
      lt_of_le_of_ne (meanDeficit_nonneg X (P[X 1]) t ω) (Ne.symm hdef0)
    have hμ_lt : empiricalMean X t ω < P[X 1] :=
      (meanDeficit_pos_iff X (P[X 1]) t ω).mp hdef_pos
    have hdef_eq : meanDeficit X (P[X 1]) t ω = P[X 1] - empiricalMean X t ω :=
      meanDeficit_of_lt hμ_lt
    have hμ_lt' : ∫ x, x ∂(empiricalMeasure X t ω) < P[X 1] := by
      rwa [← empiricalMean_def]
    have hσ_pos' : 0 < ∫ x, (x - ∫ y, y ∂(empiricalMeasure X t ω)) ^ 2
        ∂(empiricalMeasure X t ω) := by
      simpa only [← empiricalMean_def, ← empiricalVar_def] using hvt_pos
    have hr_lt' : ((P[X 1] - ∫ x, x ∂(empiricalMeasure X t ω)) /
        ∫ x, (x - ∫ y, y ∂(empiricalMeasure X t ω)) ^ 2 ∂(empiricalMeasure X t ω)) *
        (b - a) < 1 := by
      simpa only [← empiricalMean_def, ← empiricalVar_def, ← hdef_eq] using hrt_lt1
    have hquad := klInf_le_quadratic_of_supp_Icc (empiricalMeasure X t ω) hν_supp
      hμ_lt' hσ_pos' hr_lt'
    dsimp only at hquad
    simp only [← empiricalMean_def, ← empiricalVar_def, ← hdef_eq] at hquad
    refine hquad.trans (ENNReal.ofReal_le_ofReal ?_)
    have hq_nonneg : 0 ≤ (meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hfac : 1 + 2 * rSeq t / (3 * (1 - rSeq t) ^ 3) ≤ 1 + ε := by linarith
    calc ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) *
          (1 + 2 * rSeq t / (3 * (1 - rSeq t) ^ 3))
        ≤ ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) * (1 + ε) :=
          mul_le_mul_of_nonneg_left hfac hq_nonneg
      _ = (1 + ε) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) :=
          mul_comm _ _

/-- Almost-sure $(1 - \varepsilon)$ local-quadratic asymptotic lower bound for empirical
$\mathrm{KL}_{\inf}$ on $[a, b]$: for every $\varepsilon > 0$, almost surely for all sufficiently
large $t$, $(1 - \varepsilon) \Delta_t^2 / (2\widehat{\sigma}_t^2) \le
\mathrm{KL}_{\inf}(\widehat{P}_t, \mu)$. -/
theorem ae_eventually_klInf_ge_one_sub_mul_quadratic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      ENNReal.ofReal
        ((1 - ε) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))) ≤
        klInf a b (empiricalMeasure X t ω) (P[X 1]) := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  have hint : Integrable (X 1) P := hmem.integrable one_le_two
  filter_upwards [ae_forall_mem_Icc_of_identDistrib hident hsupp,
    tendsto_meanDeficit_ae hint hindep hident,
    tendsto_empiricalVar_ae hmem hindep hident] with ω hω_supp hω_def hω_var
  set ΔSeq : ℕ → ℝ := fun t ↦ meanDeficit X (P[X 1]) t ω
  set σSeq : ℕ → ℝ := fun t ↦ empiricalVar X t ω
  set rSeq : ℕ → ℝ := fun t ↦ (ΔSeq t / σSeq t) * (b - a)
  have hr_tendsto : Tendsto rSeq atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℕ ↦ ΔSeq t / σSeq t) atTop (𝓝 (0 / Var[X 1; P])) :=
      hω_def.div hω_var hvar.ne'
    simpa only [zero_div, zero_mul] using hdiv.mul_const (b - a)
  set errSeq : ℕ → ℝ := fun t ↦
    ΔSeq t ^ 2 / σSeq t +
      2 * (b - a) ^ 3 * ΔSeq t / (3 * (1 - rSeq t) ^ 3 * σSeq t ^ 2)
  have herr_tendsto : Tendsto errSeq atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun t : ℕ ↦ ΔSeq t ^ 2 / σSeq t) atTop (𝓝 0) := by
      have h1 := (hω_def.pow 2).div hω_var hvar.ne'
      have hz1 : (0 : ℝ) ^ 2 / Var[X 1; P] = 0 := by simp
      rwa [hz1] at h1
    have hnum2 : Tendsto (fun t : ℕ ↦ 2 * (b - a) ^ 3 * ΔSeq t)
        atTop (𝓝 (2 * (b - a) ^ 3 * 0)) :=
      (tendsto_const_nhds (x := 2 * (b - a) ^ 3)).mul hω_def
    have hden2 : Tendsto (fun t : ℕ ↦ 3 * (1 - rSeq t) ^ 3 * σSeq t ^ 2)
        atTop (𝓝 (3 * (1 - 0) ^ 3 * Var[X 1; P] ^ 2)) :=
      ((tendsto_const_nhds (x := (3 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hr_tendsto).pow 3)).mul (hω_var.pow 2)
    have hden2_ne : (3 * (1 - (0 : ℝ)) ^ 3 * Var[X 1; P] ^ 2 : ℝ) ≠ 0 := by positivity
    have hterm2 : Tendsto (fun t : ℕ ↦ 2 * (b - a) ^ 3 * ΔSeq t /
        (3 * (1 - rSeq t) ^ 3 * σSeq t ^ 2)) atTop (𝓝 0) := by
      have h2 := hnum2.div hden2 hden2_ne
      have hz2 : (2 * (b - a) ^ 3 * (0 : ℝ)) / (3 * (1 - 0) ^ 3 * Var[X 1; P] ^ 2) = 0 := by
        simp
      rwa [hz2] at h2
    have h12 := hterm1.add hterm2
    rwa [add_zero] at h12
  filter_upwards [eventually_ge_atTop 1,
    hω_var.eventually (lt_mem_nhds hvar),
    hr_tendsto.eventually (gt_mem_nhds zero_lt_one),
    herr_tendsto.eventually (gt_mem_nhds hε)] with t ht1 hvt_pos hrt_lt1 herr_lt
  have hν_prob : IsProbabilityMeasure (empiricalMeasure X t ω) :=
    isProbabilityMeasure_empiricalMeasure_of_one_le X ht1 ω
  have hν_supp : empiricalMeasure X t ω (Set.Icc a b)ᶜ = 0 :=
    empiricalMeasure_compl_Icc_eq_zero fun i hi _ ↦ hω_supp i hi
  by_cases hdef0 : ΔSeq t = 0
  · change ENNReal.ofReal ((1 - ε) * (ΔSeq t ^ 2 / (2 * σSeq t))) ≤ _
    rw [hdef0]
    simp
  · have hdef_pos : 0 < ΔSeq t :=
      lt_of_le_of_ne (meanDeficit_nonneg X (P[X 1]) t ω) (Ne.symm hdef0)
    have hμ_lt : empiricalMean X t ω < P[X 1] :=
      (meanDeficit_pos_iff X (P[X 1]) t ω).mp hdef_pos
    have hdef_eq : ΔSeq t = P[X 1] - empiricalMean X t ω :=
      meanDeficit_of_lt hμ_lt
    have hμ_lt' : ∫ x, x ∂(empiricalMeasure X t ω) < P[X 1] := by
      rwa [← empiricalMean_def]
    have hσ_pos' : 0 < ∫ x, (x - ∫ y, y ∂(empiricalMeasure X t ω)) ^ 2
        ∂(empiricalMeasure X t ω) := by
      simpa only [← empiricalMean_def, ← empiricalVar_def] using hvt_pos
    have hr_lt' : ((P[X 1] - ∫ x, x ∂(empiricalMeasure X t ω)) /
        ∫ x, (x - ∫ y, y ∂(empiricalMeasure X t ω)) ^ 2 ∂(empiricalMeasure X t ω)) *
        (b - a) < 1 := by
      simpa only [← empiricalMean_def, ← empiricalVar_def, ← hdef_eq] using hrt_lt1
    have hquad := klInf_ge_quadratic_of_supp_Icc (empiricalMeasure X t ω) hν_supp
      hμ_lt' hσ_pos' hr_lt'
    dsimp only at hquad
    simp only [← empiricalMean_def, ← empiricalVar_def, ← hdef_eq] at hquad
    refine (ENNReal.ofReal_le_ofReal ?_).trans hquad
    have hvt_ne : σSeq t ≠ 0 := hvt_pos.ne'
    have h1mr_pos : 0 < 1 - rSeq t := sub_pos.mpr hrt_lt1
    have h1mr_ne : (1 - rSeq t) ^ 3 ≠ 0 := pow_ne_zero 3 h1mr_pos.ne'
    have hid : ΔSeq t ^ 2 / (2 * σSeq t) - ΔSeq t ^ 4 / (2 * σSeq t ^ 2) -
        (b - a) ^ 3 * ΔSeq t ^ 3 / (3 * (1 - rSeq t) ^ 3 * σSeq t ^ 3) =
        (1 - errSeq t) * (ΔSeq t ^ 2 / (2 * σSeq t)) := by
      dsimp only [errSeq]
      field_simp [hvt_ne, h1mr_ne]
      ring
    rw [hid]
    have hq_nonneg : 0 ≤ ΔSeq t ^ 2 / (2 * σSeq t) :=
      div_nonneg (sq_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hq_nonneg

end LocalQuadraticAsymptotics

/-! ### Upper Law of the Iterated Logarithm for Empirical $\mathrm{KL}_{\inf}$ -/

section UpperLIL

/-- Almost-sure eventual $(1 + \varepsilon) \log\log t / t$ upper bound for empirical
$\mathrm{KL}_{\inf}$ on $[a, b]$: for every $\varepsilon > 0$, almost surely for all sufficiently
large $t$, $\mathrm{KL}_{\inf}(\widehat{P}_t, \mu) \le
\mathrm{ofReal}((1 + \varepsilon) (\log\log t) / t)$. -/
theorem ae_eventually_klInf_le_one_add_mul_log_log_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      klInf a b (empiricalMeasure X t ω) (P[X 1]) ≤
        ENNReal.ofReal ((1 + ε) * (Real.log (Real.log (t : ℝ)) / (t : ℝ))) := by
  set δ : ℝ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 3 := min_le_left _ _
  filter_upwards [ae_eventually_klInf_le_one_add_mul_quadratic hindep hident hsupp hvar hδ_pos,
    ae_limsup_mul_meanDeficit_sq_div_empiricalVar_eq_one hindep hident hvar]
    with ω hkl_ev ⟨hw_bdd_le, hw_sup⟩
  have hw_lt : ∀ᶠ t : ℕ in atTop,
      ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
        ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) < 1 + δ :=
    eventually_lt_of_limsup_lt (by linarith) hw_bdd_le
  filter_upwards [eventually_ge_atTop 1, eventually_log_log_nat_pos, hkl_ev, hw_lt]
    with t ht1 hll hkl hwt
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  refine hkl.trans (ENNReal.ofReal_le_ofReal ?_)
  have hratio_pos : 0 < Real.log (Real.log (t : ℝ)) / (t : ℝ) := div_pos hll ht_pos
  have hq_le : (meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω) ≤
      (1 + δ) * (Real.log (Real.log (t : ℝ)) / (t : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hwt.le hratio_pos.le
    have hcancel : (Real.log (Real.log (t : ℝ)) / (t : ℝ)) *
        (((t : ℝ) / Real.log (Real.log (t : ℝ))) *
          ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))) =
        (meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω) := by
      field_simp [ht_pos.ne', hll.ne']
    rw [hcancel] at hmul
    linarith
  calc (1 + δ) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))
      ≤ (1 + δ) * ((1 + δ) * (Real.log (Real.log (t : ℝ)) / (t : ℝ))) :=
        mul_le_mul_of_nonneg_left hq_le (by positivity)
    _ = (1 + δ) ^ 2 * (Real.log (Real.log (t : ℝ)) / (t : ℝ)) := by ring
    _ ≤ (1 + ε) * (Real.log (Real.log (t : ℝ)) / (t : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hratio_pos.le

private lemma ae_forall_eventually_lilRatio_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ t : ℕ in atTop,
      lilRatio a b X (P[X 1]) t ω ≤ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := by
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      lilRatio a b X (P[X 1]) t ω ≤ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := fun k ↦ by
    have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    filter_upwards [ae_eventually_klInf_le_one_add_mul_log_log_div hindep hident hsupp hvar hε]
      with ω hω
    filter_upwards [eventually_ge_atTop 1, eventually_log_log_nat_pos, hω] with t ht1 hll hkl
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hfac_nonneg : 0 ≤ (t : ℝ) / Real.log (Real.log (t : ℝ)) := div_nonneg ht_pos.le hll.le
    rw [lilRatio_def]
    calc ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
          klInf a b (empiricalMeasure X t ω) (P[X 1])
        ≤ ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
            ENNReal.ofReal
              ((1 + 1 / ((k : ℝ) + 1)) * (Real.log (Real.log (t : ℝ)) / (t : ℝ))) := by
          gcongr
      _ = ENNReal.ofReal (((t : ℝ) / Real.log (Real.log (t : ℝ))) *
            ((1 + 1 / ((k : ℝ) + 1)) * (Real.log (Real.log (t : ℝ)) / (t : ℝ)))) := by
          rw [← ENNReal.ofReal_mul hfac_nonneg]
      _ = ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := by
          congr 1
          field_simp [ht_pos.ne', hll.ne']
  exact ae_all_iff.mpr hall

/-- Almost-sure upper law of the iterated logarithm for empirical $\mathrm{KL}_{\inf}$ on $[a, b]$:
under i.i.d. sampling supported on $[a, b]$ with positive variance, almost surely
$\limsup_{t \to \infty} (t / \log\log t)\,\mathrm{KL}_{\inf}(\widehat{P}_t, \mu) \le 1$. -/
theorem ae_limsup_lilRatio_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) :
    ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ lilRatio a b X (P[X 1]) t ω) atTop ≤ 1 := by
  filter_upwards [ae_forall_eventually_lilRatio_le hindep hident hsupp hvar] with ω hω
  have hle_k : ∀ k : ℕ, limsup (fun t : ℕ ↦ lilRatio a b X (P[X 1]) t ω) atTop ≤
      ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := fun k ↦
    limsup_le_of_le (by isBoundedDefault) (hω k)
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
    have hreal : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_nat_add_atTop 1)
      rwa [add_zero] at h
    have henn := (ENNReal.continuous_ofReal.tendsto 1).comp hreal
    rw [ENNReal.ofReal_one] at henn
    exact henn.congr fun _ ↦ rfl
  exact ge_of_tendsto' htend hle_k

/-- Probability-one upper law of the iterated logarithm for empirical $\mathrm{KL}_{\inf}$ on
$[a, b]$. -/
theorem prob_limsup_lilRatio_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) :
    P {ω | limsup (fun t : ℕ ↦ lilRatio a b X (P[X 1]) t ω) atTop ≤ 1} = 1 :=
  prob_eq_one_of_ae (ae_limsup_lilRatio_le_one hindep hident hsupp hvar)

end UpperLIL

/-! ### Exact Law of the Iterated Logarithm for Empirical $\mathrm{KL}_{\inf}$ -/

section ExactLIL

private lemma ae_forall_frequently_lilRatio_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ t : ℕ in atTop,
      ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ 2) ≤ lilRatio a b X (P[X 1]) t ω := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂P, ∃ᶠ t : ℕ in atTop,
      ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ 2) ≤ lilRatio a b X (P[X 1]) t ω := fun k ↦ by
    set ε : ℝ := 1 / ((k : ℝ) + 2)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hε_lt1 : ε < 1 := by
      dsimp only [ε]
      rw [div_lt_one (by positivity)]
      linarith
    filter_upwards [ae_eventually_klInf_ge_one_sub_mul_quadratic hindep hident hsupp hvar hε_pos,
      ae_limsup_mul_meanDeficit_sq_div_empiricalVar_eq_one hindep hident hvar,
      tendsto_empiricalVar_ae hmem hindep hident] with ω hkl_ev ⟨_, hw_sup⟩ hvar_ae
    set w : ℕ → ℝ := fun t ↦
      ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
        ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))
    have hw_nonneg : ∀ᶠ t : ℕ in atTop, 0 ≤ w t := by
      filter_upwards [eventually_ge_atTop 1, eventually_log_log_nat_pos,
        hvar_ae.eventually (lt_mem_nhds hvar)] with t ht1 hll hvt_pos
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      dsimp only [w]
      positivity
    have hw_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) w :=
      ⟨0, Filter.eventually_map.mpr hw_nonneg⟩
    have hw_freq : ∃ᶠ t : ℕ in atTop, 1 - ε < w t :=
      frequently_gt_of_lt_limsup_real hw_bdd_ge (by linarith)
    have hev := (eventually_ge_atTop 1).and (eventually_log_log_nat_pos.and hkl_ev)
    refine (hw_freq.and_eventually hev).mono fun t ⟨hwt, ht1, hll, hkl⟩ ↦ ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hfac_nonneg : 0 ≤ (t : ℝ) / Real.log (Real.log (t : ℝ)) := div_nonneg ht_pos.le hll.le
    rw [lilRatio_def]
    calc ENNReal.ofReal ((1 - ε) ^ 2)
        ≤ ENNReal.ofReal ((1 - ε) * w t) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left hwt.le (by linarith)
      _ = ENNReal.ofReal (((t : ℝ) / Real.log (Real.log (t : ℝ))) *
            ((1 - ε) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)))) := by
          dsimp only [w]
          congr 1
          ring
      _ = ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
            ENNReal.ofReal
              ((1 - ε) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))) :=
          ENNReal.ofReal_mul hfac_nonneg
      _ ≤ ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
            klInf a b (empiricalMeasure X t ω) (P[X 1]) := by
          gcongr
  exact ae_all_iff.mpr hall

/-- Almost-sure exact law of the iterated logarithm for empirical $\mathrm{KL}_{\inf}$ on $[a, b]$:
under i.i.d. sampling supported on $[a, b]$ with positive variance, almost surely
$\limsup_{t \to \infty} (t / \log\log t)\,\mathrm{KL}_{\inf}(\widehat{P}_t, \mu) = 1$. -/
theorem ae_limsup_lilRatio_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) :
    ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ lilRatio a b X (P[X 1]) t ω) atTop = 1 := by
  filter_upwards [ae_limsup_lilRatio_le_one hindep hident hsupp hvar,
    ae_forall_frequently_lilRatio_ge hindep hident hsupp hvar] with ω hle hfreq
  refine le_antisymm hle ?_
  have hge_k : ∀ k : ℕ, ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ 2) ≤
      limsup (fun t : ℕ ↦ lilRatio a b X (P[X 1]) t ω) atTop := fun k ↦
    le_limsup_of_frequently_le (hfreq k) (by isBoundedDefault)
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ 2))
      atTop (𝓝 1) := by
    have hreal : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) ^ 2) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_nat_add_atTop 2)).pow 2
      have hz : ((1 : ℝ) - 0) ^ 2 = 1 := by norm_num
      rwa [hz] at h
    have henn := (ENNReal.continuous_ofReal.tendsto 1).comp hreal
    rw [ENNReal.ofReal_one] at henn
    exact henn.congr fun _ ↦ rfl
  exact le_of_tendsto' htend hge_k

/-- Probability-one exact law of the iterated logarithm for empirical $\mathrm{KL}_{\inf}$ on
$[a, b]$. -/
theorem prob_limsup_lilRatio_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) :
    P {ω | limsup (fun t : ℕ ↦ lilRatio a b X (P[X 1]) t ω) atTop = 1} = 1 :=
  prob_eq_one_of_ae (ae_limsup_lilRatio_eq_one hindep hident hsupp hvar)

/-- Real-valued `.toReal` companion to the exact law of the iterated logarithm for empirical
$\mathrm{KL}_{\inf}$ on $[a, b]$: almost surely $\mathrm{KL}_{\inf}(\widehat{P}_t, \mu) < \infty$
eventually, the real-valued iterated-logarithm ratio is bounded above and below, and its real
`limsup` equals `1`. -/
theorem ae_limsup_toReal_lilRatio_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b)
    (hvar : 0 < Var[X 1; P]) :
    ∀ᵐ ω ∂P,
      (∀ᶠ t : ℕ in atTop, klInf a b (empiricalMeasure X t ω) (P[X 1]) < ⊤) ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun t : ℕ ↦ (lilRatio a b X (P[X 1]) t ω).toReal) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun t : ℕ ↦ (lilRatio a b X (P[X 1]) t ω).toReal) ∧
      limsup (fun t : ℕ ↦ (lilRatio a b X (P[X 1]) t ω).toReal) atTop = 1 := by
  filter_upwards [
    ae_eventually_klInf_le_one_add_mul_log_log_div hindep hident hsupp hvar zero_lt_one,
    ae_forall_eventually_lilRatio_le hindep hident hsupp hvar,
    ae_forall_frequently_lilRatio_ge hindep hident hsupp hvar] with ω hkl1 hupper hlower
  have hkl_lt_top : ∀ᶠ t : ℕ in atTop, klInf a b (empiricalMeasure X t ω) (P[X 1]) < ⊤ :=
    hkl1.mono fun t ht ↦ lt_of_le_of_lt ht ENNReal.ofReal_lt_top
  set r : ℕ → ℝ := fun t ↦ (lilRatio a b X (P[X 1]) t ω).toReal
  have hr_upper : ∀ k : ℕ, ∀ᶠ t : ℕ in atTop, r t ≤ 1 + 1 / ((k : ℝ) + 1) := fun k ↦ by
    filter_upwards [hupper k] with t ht
    have hpos : 0 ≤ 1 + (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    simpa only [r, ENNReal.toReal_ofReal hpos] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  have hb_le : atTop.IsBoundedUnder (· ≤ ·) r := by
    refine ⟨2, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hr_upper 0] with t ht
    norm_num at ht
    exact ht
  have hb_ge : atTop.IsBoundedUnder (· ≥ ·) r :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)⟩
  refine ⟨hkl_lt_top, hb_le, hb_ge, le_antisymm ?_ ?_⟩
  · have hle_k : ∀ k : ℕ, limsup r atTop ≤ 1 + 1 / ((k : ℝ) + 1) := fun k ↦
      limsup_le_of_le hb_ge.isCoboundedUnder_le (hr_upper k)
    have htend : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_nat_add_atTop 1)
      rwa [add_zero] at h
    exact ge_of_tendsto' htend hle_k
  · have hge_k : ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 2)) ^ 2 ≤ limsup r atTop := fun k ↦ by
      have hfreq_r : ∃ᶠ t : ℕ in atTop, (1 - 1 / ((k : ℝ) + 2)) ^ 2 ≤ r t := by
        refine ((hlower k).and_eventually (hupper 0)).mono fun t ⟨hlo, hhi⟩ ↦ ?_
        have hne_top : lilRatio a b X (P[X 1]) t ω ≠ ⊤ :=
          (lt_of_le_of_lt hhi ENNReal.ofReal_lt_top).ne
        have hsq_nonneg : 0 ≤ (1 - (1 : ℝ) / ((k : ℝ) + 2)) ^ 2 := sq_nonneg _
        simpa only [r, ENNReal.toReal_ofReal hsq_nonneg] using ENNReal.toReal_mono hne_top hlo
      exact le_limsup_of_frequently_le hfreq_r hb_le
    have htend : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) ^ 2) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_nat_add_atTop 2)).pow 2
      have hz : ((1 : ℝ) - 0) ^ 2 = 1 := by norm_num
      rwa [hz] at h
    exact le_of_tendsto' htend hge_k

end ExactLIL

/-! ### Concrete Intended-Domain Bounded Witness: Rademacher Process on $[-1, 1]$ -/

section RademacherWitness

private lemma rademacher_infinitePi_props :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i - 1)
    iIndepFun (fun i : ℕ ↦ X (i + 1)) P ∧
      (∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) ∧
      (∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc (-1 : ℝ) 1) ∧
      P[X 1] = 0 ∧
      Var[X 1; P] = 1 ∧
      0 < Var[X 1; P] := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i - 1)
  have hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P := fun i ↦
    Measure.identDistrib_eval_infinitePi ρ i 0
  have hmap1 : Measure.map (X 1) P = ρ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) 0
  have hsupp : ∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap1]
      with ω hω
    rcases hω with h1 | hneg1
    · simp [h1]
    · simp [hneg1]
  have hX1_meas : Measurable (X 1) := measurable_pi_apply 0
  have hmean : P[X 1] = 0 := by
    change ∫ ω, id (X 1 ω) ∂P = 0
    rw [← integral_map hX1_meas.aemeasurable measurable_id.aestronglyMeasurable, hmap1]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hvar1 : Var[X 1; P] = 1 := by
    rw [variance_eq_integral hX1_meas.aemeasurable]
    simp only [hmean, sub_zero]
    change ∫ ω, (fun x : ℝ ↦ x ^ 2) (X 1 ω) ∂P = 1
    rw [← integral_map hX1_meas.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable, hmap1]
    exact (TauCeti.Probability.integral_pow_rademacherMeasure 2).trans (by norm_num)
  have hvar : 0 < Var[X 1; P] := by
    rw [hvar1]
    exact zero_lt_one
  exact ⟨hindep, hident, hsupp, hmean, hvar1, hvar⟩

/-- On the canonical infinite product space of Rademacher distributions supported on $[-1, 1]$,
the 1-indexed coordinate process $X_i(\omega) = \omega(i - 1)$ has true mean $0$ and satisfies
$\limsup_{t \to \infty} (t / \log\log t)\,\mathrm{KL}_{\inf}(\widehat{P}_t, 0) = 1$ almost
surely. -/
theorem ae_limsup_lilRatio_rademacher_eq_one :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      limsup (fun t : ℕ ↦
        lilRatio (-1) 1 (fun i (ω' : ℕ → ℝ) ↦ ω' (i - 1)) 0 t ω) atTop = 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i - 1)
  obtain ⟨hindep, hident, hsupp, hmean, _, hvar⟩ := rademacher_infinitePi_props
  have hres := ae_limsup_lilRatio_eq_one (P := P) (X := X) (a := -1) (b := 1)
    hindep hident hsupp hvar
  rwa [hmean] at hres

/-- Non-vacuous joint satisfiability witness on the infinite Rademacher product space
$(\mathbb{N} \to \mathbb{R}, \bigotimes_{n \in \mathbb{N}} \mathrm{Rad})$ with compact support
$[-1, 1]$, zero mean, unit variance, and both the exact `limsup = 1` law and eventual
$(1 + \varepsilon) \log\log t / t$ upper envelope for empirical $\mathrm{KL}_{\inf}$. -/
theorem exists_bounded_klInf_lil_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (a b : ℝ) (_ : Nontrivial Ω),
      a < b ∧
      iIndepFun (fun i : ℕ ↦ X (i + 1)) P ∧
      (∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) ∧
      (∀ᵐ ω ∂P, X 1 ω ∈ Set.Icc a b) ∧
      P[X 1] = 0 ∧
      Var[X 1; P] = 1 ∧
      0 < Var[X 1; P] ∧
      (∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ lilRatio a b X (P[X 1]) t ω) atTop = 1) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
        klInf a b (empiricalMeasure X t ω) (P[X 1]) ≤
          ENNReal.ofReal ((1 + ε) * (Real.log (Real.log (t : ℝ)) / (t : ℝ)))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i - 1)
  obtain ⟨hindep, hident, hsupp, hmean, hvar1, hvar⟩ := rademacher_infinitePi_props
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, -1, 1, inferInstance, by norm_num,
    hindep, hident, hsupp, hmean, hvar1, hvar,
    ae_limsup_lilRatio_eq_one (P := P) (X := X) (a := -1) (b := 1) hindep hident hsupp hvar,
    fun hε ↦ ae_eventually_klInf_le_one_add_mul_log_log_div
      (P := P) (X := X) (a := -1) (b := 1) hindep hident hsupp hvar hε⟩

end RademacherWitness

end Papers.arxiv_2602_05259
