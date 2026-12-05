module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Papers.arxiv_2610_21103.HeavyTailMcDiarmid

import Mathlib.MeasureTheory.Integral.Pi

/-!
# One-Sided Heavy-Tailed Concentration for the Empirical Mean

This module formalizes Section 3.2.1 and Appendix A.2
(`lines 1645–1654`) of `arXiv:2610.21103` under standard Lean axioms, applying the one-sided
heavy-tailed McDiarmid inequality (`HeavyTailMcDiarmid`) to the empirical mean
`ProbabilityTheory.sampleMean` of independent, almost surely upper-bounded real observations with
finite one-sided `p`-th moments (`1 < p ≤ 2`):

1. **One-sided upper-gap `p`-th moments**: `upperGapMomentENN`, `upperGapMoment`,
   `avgUpperGapMomentENN`, and `avgUpperGapMoment`, together with Bochner integral agreement and
   marginal integrability when `1 < p` and the upper-gap moment is finite.
2. **Variance-monotone McDiarmid wrappers**: `probReal_sub_integral_ge_le_exp_of_variance_le` and
   `probReal_sub_integral_le_confidence_of_variance_le`, propagating any upper bound
   `mcdiarmidVarianceENN P f p ≤ V` across both `mcdiarmidVarianceENN > 0` and the degenerate
   `mcdiarmidVarianceENN = 0` regime.
3. **Empirical-mean McDiarmid variance bound**: coordinate upper-gap bound
   `coordGapENN P sampleMean k x ≤ ENNReal.ofReal ((b k - x k) / n)` and uniform variance bound
   `mcdiarmidVariance P sampleMean p ≤ n ^ (1 - p) * avgUpperGapMoment P b p`.
4. **Non-identically distributed concentration**: exponential upper-tail
   and high-probability confidence bounds for product measures and mutually independent random
   variables, plus their exact equivalence.
5. **Identically distributed specialization**: concentration of the
   empirical mean around the common population mean `∫ z, z ∂ν`.

## Main declarations

* `Papers.arxiv_2610_21103.upperGapMomentENN`, `Papers.arxiv_2610_21103.upperGapMoment`
* `Papers.arxiv_2610_21103.avgUpperGapMomentENN`, `Papers.arxiv_2610_21103.avgUpperGapMoment`
* `Papers.arxiv_2610_21103.probReal_sub_integral_ge_le_exp_of_variance_le`,
  `Papers.arxiv_2610_21103.probReal_sub_integral_le_confidence_of_variance_le`
* `Papers.arxiv_2610_21103.coordGapENN_sampleMean_le`,
  `Papers.arxiv_2610_21103.mcdiarmidVarianceENN_sampleMean_le`,
  `Papers.arxiv_2610_21103.mcdiarmidVariance_sampleMean_le`
* `Papers.arxiv_2610_21103.probReal_sampleMean_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.probReal_sampleMean_sub_integral_le_confidence`
* `Papers.arxiv_2610_21103.probReal_map_sampleMean_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.probReal_map_sampleMean_sub_integral_le_confidence`
* `Papers.arxiv_2610_21103.probReal_sampleMean_iid_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.probReal_sampleMean_iid_sub_integral_le_confidence`,
  `Papers.arxiv_2610_21103.probReal_map_sampleMean_iid_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.probReal_map_sampleMean_iid_sub_integral_le_confidence`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`):
  `\label{sec:empirical_mean}`, and the proof in
  Appendix A.2 (`lines 1645–1654`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_21103

/-! ### One-Sided Upper-Gap Moments and Marginal Integrability -/

section UpperGapMoments

/-- Extended nonnegative `p`-th moment `∫⁻ z, ENNReal.ofReal ((b - z) ^ p) ∂μ` of the upper gap
`b - z` of a real measure `μ` below a deterministic threshold `b`. -/
noncomputable def upperGapMomentENN (μ : Measure ℝ) (b p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((b - z) ^ p) ∂μ

/-- Real projection `(upperGapMomentENN μ b p).toReal` of the `p`-th upper-gap moment. -/
noncomputable def upperGapMoment (μ : Measure ℝ) (b p : ℝ) : ℝ :=
  (upperGapMomentENN μ b p).toReal

/-- Sample-averaged `ℝ≥0∞` upper-gap `p`-th moment `(∑ k, upperGapMomentENN (P k) (b k) p) / n`
across `n` coordinates with marginal laws `P k` and upper bounds `b k`. -/
noncomputable def avgUpperGapMomentENN {n : ℕ} (P : Fin n → Measure ℝ) (b : Fin n → ℝ)
    (p : ℝ) : ℝ≥0∞ :=
  (∑ k : Fin n, upperGapMomentENN (P k) (b k) p) / n

/-- Real projection `(avgUpperGapMomentENN P b p).toReal` of the sample-averaged upper-gap `p`-th
moment. -/
noncomputable def avgUpperGapMoment {n : ℕ} (P : Fin n → Measure ℝ) (b : Fin n → ℝ)
    (p : ℝ) : ℝ :=
  (avgUpperGapMomentENN P b p).toReal

/-- Definitional unfolding of `upperGapMomentENN`. -/
theorem upperGapMomentENN_def (μ : Measure ℝ) (b p : ℝ) :
    upperGapMomentENN μ b p = ∫⁻ z, ENNReal.ofReal ((b - z) ^ p) ∂μ := by rfl

/-- Definitional unfolding of `upperGapMoment`. -/
theorem upperGapMoment_def (μ : Measure ℝ) (b p : ℝ) :
    upperGapMoment μ b p = (upperGapMomentENN μ b p).toReal := by rfl

/-- Definitional unfolding of `avgUpperGapMomentENN`. -/
theorem avgUpperGapMomentENN_def {n : ℕ} (P : Fin n → Measure ℝ) (b : Fin n → ℝ) (p : ℝ) :
    avgUpperGapMomentENN P b p = (∑ k : Fin n, upperGapMomentENN (P k) (b k) p) / n := by rfl

/-- Definitional unfolding of `avgUpperGapMoment`. -/
theorem avgUpperGapMoment_def {n : ℕ} (P : Fin n → Measure ℝ) (b : Fin n → ℝ) (p : ℝ) :
    avgUpperGapMoment P b p = (avgUpperGapMomentENN P b p).toReal := by rfl

/-- Nonnegativity of `upperGapMoment`. -/
theorem upperGapMoment_nonneg (μ : Measure ℝ) (b p : ℝ) : 0 ≤ upperGapMoment μ b p :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `avgUpperGapMoment`. -/
theorem avgUpperGapMoment_nonneg {n : ℕ} (P : Fin n → Measure ℝ) (b : Fin n → ℝ) (p : ℝ) :
    0 ≤ avgUpperGapMoment P b p :=
  ENNReal.toReal_nonneg

/-- Pushforward formula for `upperGapMomentENN` along a measurable real random variable. -/
theorem upperGapMomentENN_map {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {Y : Ω → ℝ} (hY : Measurable Y) (b p : ℝ) :
    upperGapMomentENN (μ.map Y) b p = ∫⁻ ω, ENNReal.ofReal ((b - Y ω) ^ p) ∂μ := by
  rw [upperGapMomentENN_def,
    lintegral_map (f := fun z ↦ ENNReal.ofReal ((b - z) ^ p)) (by fun_prop) hY]

/-- On a nonempty constant family, `avgUpperGapMomentENN` equals the common `upperGapMomentENN`. -/
@[simp]
theorem avgUpperGapMomentENN_const {n : ℕ} [NeZero n] (ν : Measure ℝ) (b p : ℝ) :
    avgUpperGapMomentENN (fun _ : Fin n ↦ ν) (fun _ ↦ b) p = upperGapMomentENN ν b p := by
  rw [avgUpperGapMomentENN_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  exact ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

/-- On a nonempty constant family, `avgUpperGapMoment` equals the common `upperGapMoment`. -/
@[simp]
theorem avgUpperGapMoment_const {n : ℕ} [NeZero n] (ν : Measure ℝ) (b p : ℝ) :
    avgUpperGapMoment (fun _ : Fin n ↦ ν) (fun _ ↦ b) p = upperGapMoment ν b p := by
  rw [avgUpperGapMoment_def, avgUpperGapMomentENN_const, upperGapMoment_def]

/-- When `z ≤ b` holds `μ`-almost everywhere and `upperGapMomentENN μ b p < ⊤`, `(b - z) ^ p` is
`μ`-integrable. -/
theorem integrable_sub_rpow_of_upperGapMomentENN_lt_top {μ : Measure ℝ} {b p : ℝ}
    (hb : ∀ᵐ z ∂μ, z ≤ b) (hM : upperGapMomentENN μ b p < ⊤) :
    Integrable (fun z ↦ (b - z) ^ p) μ := by
  have hmeas : AEStronglyMeasurable (fun z ↦ (b - z) ^ p) μ :=
    ((measurable_const.sub measurable_id).pow_const p).aestronglyMeasurable
  have hnn : ∀ᵐ z ∂μ, 0 ≤ (b - z) ^ p :=
    hb.mono fun z hz ↦ Real.rpow_nonneg (sub_nonneg.mpr hz) p
  exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr hM⟩

/-- When `z ≤ b` holds `μ`-almost everywhere, `upperGapMoment μ b p` coincides with the Bochner
integral `∫ z, (b - z) ^ p ∂μ`. -/
theorem upperGapMoment_eq_integral {μ : Measure ℝ} {b p : ℝ} (hb : ∀ᵐ z ∂μ, z ≤ b) :
    upperGapMoment μ b p = ∫ z, (b - z) ^ p ∂μ := by
  have hmeas : AEStronglyMeasurable (fun z ↦ (b - z) ^ p) μ :=
    ((measurable_const.sub measurable_id).pow_const p).aestronglyMeasurable
  have hnn : ∀ᵐ z ∂μ, 0 ≤ (b - z) ^ p :=
    hb.mono fun z hz ↦ Real.rpow_nonneg (sub_nonneg.mpr hz) p
  rw [upperGapMoment_def, upperGapMomentENN_def, integral_eq_lintegral_of_nonneg_ae hnn hmeas]

/-- Under a probability measure `μ` with `z ≤ b` almost everywhere, `1 < p`, and
`upperGapMomentENN μ b p < ⊤`, the identity map `z ↦ z` is `μ`-integrable. -/
theorem integrable_id_of_upperGapMomentENN_lt_top {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b p : ℝ} (hb : ∀ᵐ z ∂μ, z ≤ b) (hp1 : 1 < p) (hM : upperGapMomentENN μ b p < ⊤) :
    Integrable (fun z : ℝ ↦ z) μ := by
  have hdom : Integrable (fun z ↦ 1 + (b - z) ^ p) μ :=
    (integrable_const 1).add (integrable_sub_rpow_of_upperGapMomentENN_lt_top hb hM)
  have hsub : Integrable (fun z ↦ b - z) μ := by
    refine hdom.mono' (measurable_const.sub measurable_id).aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    have hu : 0 ≤ b - z := sub_nonneg.mpr hz
    rw [Real.norm_of_nonneg hu]
    rcases le_or_gt (b - z) 1 with hu1 | hu1
    · linarith [Real.rpow_nonneg hu p]
    · have hpow : b - z ≤ (b - z) ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1.le hp1.le
      linarith
  have heq : (fun z : ℝ ↦ z) = fun z ↦ b - (b - z) := by ext z; ring
  rw [heq]
  exact (integrable_const b).sub hsub

/-- When `avgUpperGapMomentENN P b p < ⊤`, the sum of coordinate upper-gap moments is strictly
below `⊤`. -/
theorem sum_upperGapMomentENN_lt_top {n : ℕ} {P : Fin n → Measure ℝ}
    {b : Fin n → ℝ} {p : ℝ} (hM : avgUpperGapMomentENN P b p < ⊤) :
    (∑ k : Fin n, upperGapMomentENN (P k) (b k) p) < ⊤ := by
  by_contra! htop
  rw [avgUpperGapMomentENN_def, top_le_iff.mp htop, div_eq_mul_inv,
    ENNReal.top_mul (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))] at hM
  exact lt_irrefl ⊤ hM

/-- When `avgUpperGapMomentENN P b p < ⊤`, each individual coordinate upper-gap moment
`upperGapMomentENN (P k) (b k) p` is strictly below `⊤`. -/
theorem upperGapMomentENN_lt_top_of_avg {n : ℕ} {P : Fin n → Measure ℝ}
    {b : Fin n → ℝ} {p : ℝ} (hM : avgUpperGapMomentENN P b p < ⊤) (k : Fin n) :
    upperGapMomentENN (P k) (b k) p < ⊤ :=
  lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j ↦ upperGapMomentENN (P j) (b j) p)
      (fun _ _ ↦ zero_le) (Finset.mem_univ k))
    (sum_upperGapMomentENN_lt_top hM)

/-- When `avgUpperGapMomentENN P b p < ⊤`, `avgUpperGapMoment P b p` equals
`(∑ k, upperGapMoment (P k) (b k) p) / n`. -/
theorem avgUpperGapMoment_eq_sum_div {n : ℕ} {P : Fin n → Measure ℝ}
    {b : Fin n → ℝ} {p : ℝ} (hM : avgUpperGapMomentENN P b p < ⊤) :
    avgUpperGapMoment P b p = (∑ k : Fin n, upperGapMoment (P k) (b k) p) / (n : ℝ) := by
  have hfin : ∀ k ∈ (Finset.univ : Finset (Fin n)), upperGapMomentENN (P k) (b k) p ≠ ⊤ :=
    fun k _ ↦ (upperGapMomentENN_lt_top_of_avg hM k).ne
  rw [avgUpperGapMoment_def, avgUpperGapMomentENN_def,
    ENNReal.toReal_div, ENNReal.toReal_sum hfin, ENNReal.toReal_natCast]
  rfl

/-- When `avgUpperGapMomentENN P b p < ⊤` and `z ≤ b k` holds `P k`-almost everywhere for every
`k`, `avgUpperGapMoment P b p` agrees with `(n : ℝ)⁻¹ * ∑ k, ∫ z, (b k - z) ^ p ∂(P k)`. -/
theorem avgUpperGapMoment_eq_inv_mul_sum_integral {n : ℕ} {P : Fin n → Measure ℝ}
    {b : Fin n → ℝ} {p : ℝ} (hb : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k)
    (hM : avgUpperGapMomentENN P b p < ⊤) :
    avgUpperGapMoment P b p = (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k) := by
  rw [avgUpperGapMoment_eq_sum_div hM, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ upperGapMoment_eq_integral (hb k)

end UpperGapMoments

/-! ### Variance-Monotone McDiarmid Bounds -/

section VarianceMonotone

/-- **Variance-monotone one-sided heavy-tailed McDiarmid tail bound**: if
`mcdiarmidVarianceENN P f p ≤ V` with `0 < V < ⊤` and `1 < p ≤ 2`, then for every `t > 0`,
`((Measure.pi P) {x | t ≤ f x - ∫ f}).toReal ≤
  exp (-(p - 1) / p * (t ^ (p / (p - 1)) / V.toReal ^ (1 / (p - 1))))`,
covering both `0 < mcdiarmidVarianceENN P f p` and `mcdiarmidVarianceENN P f p = 0`. -/
theorem probReal_sub_integral_ge_le_exp_of_variance_le
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {V : ℝ≥0∞}
    (hV_le : mcdiarmidVarianceENN P f p ≤ V) (hV_pos : 0 < V) (hV_top : V < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi P) {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)}).toReal ≤
      Real.exp (-(p - 1) / p * (t ^ (p / (p - 1)) / V.toReal ^ (1 / (p - 1)))) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ mcdiarmidVarianceENN P f p) with h0 | hpos
  · rw [measure_sub_integral_ge_eq_zero_of_mcdiarmidVarianceENN_eq_zero hf hp1 h0.symm ht,
      ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hlt : mcdiarmidVarianceENN P f p < ⊤ := lt_of_le_of_lt hV_le hV_top
    have hV_real_pos : 0 < V.toReal := ENNReal.toReal_pos hV_pos.ne' hV_top.ne
    refine (probReal_sub_integral_ge_le_exp hf hp1 hp2 hpos hlt ht).trans ?_
    rw [Real.exp_le_exp]
    have hp0 : 0 < p := lt_trans zero_lt_one hp1
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hVf_pos : 0 < mcdiarmidVariance P f p := ENNReal.toReal_pos hpos.ne' hlt.ne
    have hV_real_le : mcdiarmidVariance P f p ≤ V.toReal := ENNReal.toReal_mono hV_top.ne hV_le
    have hpow_le : mcdiarmidVariance P f p ^ (1 / (p - 1)) ≤ V.toReal ^ (1 / (p - 1)) :=
      (Real.rpow_le_rpow_iff hVf_pos.le hV_real_pos.le (one_div_pos.mpr hp_sub)).mpr hV_real_le
    have hdiv_ge : t ^ (p / (p - 1)) / V.toReal ^ (1 / (p - 1)) ≤
        t ^ (p / (p - 1)) / mcdiarmidVariance P f p ^ (1 / (p - 1)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _)
        (Real.rpow_pos_of_pos hVf_pos _) hpow_le
    have hneg : -(p - 1) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le
    exact mul_le_mul_of_nonpos_left hdiv_ge hneg

/-- **Variance-monotone one-sided heavy-tailed McDiarmid confidence bound**: if
`mcdiarmidVarianceENN P f p ≤ V` with `V < ⊤` (`V = 0` allowed) and `1 < p ≤ 2`, then for every
`δ ∈ Set.Ioo (0 : ℝ) 1`, with probability at least `1 - δ`,
`f x - ∫ f ≤ V.toReal ^ (1 / p) * (p / (p - 1) * log (1 / δ)) ^ ((p - 1) / p)`. -/
theorem probReal_sub_integral_le_confidence_of_variance_le
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {V : ℝ≥0∞}
    (hV_le : mcdiarmidVarianceENN P f p ≤ V) (hV_top : V < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ ((Measure.pi P) {x |
      f x - ∫ y, f y ∂(Measure.pi P) ≤
        V.toReal ^ (1 / p) * (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)}).toReal := by
  have hlt : mcdiarmidVarianceENN P f p < ⊤ := lt_of_le_of_lt hV_le hV_top
  refine (probReal_sub_integral_le_confidence hf hp1 hp2 hlt hδ).trans ?_
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hlog_pos : 0 < Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hδ.1 hδ.2
  have hfac_nn : 0 ≤ (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p) :=
    Real.rpow_nonneg (mul_pos (div_pos hp0 hp_sub) hlog_pos).le _
  have hpow_le : mcdiarmidVariance P f p ^ (1 / p) ≤ V.toReal ^ (1 / p) :=
    Real.rpow_le_rpow (mcdiarmidVariance_nonneg P f p)
      (ENNReal.toReal_mono hV_top.ne hV_le) (one_div_pos.mpr hp0).le
  have hrhs_le := mul_le_mul_of_nonneg_right hpow_le hfac_nn
  exact ENNReal.toReal_mono (measure_ne_top (Measure.pi P) _)
    (measure_mono fun x (hx : f x - _ ≤ _) ↦ hx.trans hrhs_le)

end VarianceMonotone

/-! ### Expectation and McDiarmid Variance Bound for the Empirical Mean -/

section EmpiricalMeanVariance

private lemma integral_finset_sum_real {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
      clear ha_int hf ha ih
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        have hb_int := hs_int b (Finset.mem_insert_self b t)
        have ht_int := iht fun i hi ↦ hs_int i (Finset.mem_insert_of_mem hi)
        simp_rw [Finset.sum_insert hb]
        exact Integrable.add hb_int ht_int
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

/-- Expectation of `sampleMean` under a finite product probability measure `Measure.pi P` with
integrable marginals. -/
theorem integral_sampleMean_pi {n : ℕ} {P : Fin n → Measure ℝ}
    [∀ k, IsProbabilityMeasure (P k)] (hint : ∀ k, Integrable (fun z : ℝ ↦ z) (P k)) :
    ∫ x, sampleMean x ∂(Measure.pi P) = sampleMean (fun k ↦ ∫ z, z ∂(P k)) := by
  simp only [sampleMean_apply, Fintype.card_fin]
  rw [integral_div, integral_finset_sum_real Finset.univ fun k _ ↦ integrable_eval (hint k)]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ integral_eval

/-- Expectation of `sampleMean` of `n` integrable real random variables `X k`. -/
theorem integral_sampleMean_fun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hint : ∀ k, Integrable (X k) μ) :
    ∫ ω, sampleMean (fun k ↦ X k ω) ∂μ = sampleMean (fun k ↦ ∫ ω, X k ω ∂μ) := by
  simp only [sampleMean_apply, Fintype.card_fin]
  rw [integral_div, integral_finset_sum_real Finset.univ fun k _ ↦ hint k]

/-- Exact single-coordinate update increment of `ProbabilityTheory.sampleMean`. -/
theorem sampleMean_update_sub {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (z : ℝ) :
    sampleMean (Function.update x k z) - sampleMean x = (z - x k) / (n : ℝ) := by
  simp only [sampleMean_apply, Fintype.card_fin, ← sub_div]
  congr 1
  rw [Fintype.sum_eq_add_sum_compl k (Function.update x k z), Fintype.sum_eq_add_sum_compl k x,
    Function.update_self]
  have hcompl : ∑ i ∈ ({k}ᶜ : Finset (Fin n)), Function.update x k z i =
      ∑ i ∈ ({k}ᶜ : Finset (Fin n)), x i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (by simpa using hi) z x
  rw [hcompl]
  ring

/-- Pointwise coordinate upper-gap bound for `sampleMean`: if `z ≤ b k` holds `P k`-almost
everywhere, then `coordGapENN P sampleMean k x ≤ ENNReal.ofReal ((b k - x k) / n)`. -/
theorem coordGapENN_sampleMean_le {n : ℕ} {P : Fin n → Measure ℝ} {b : Fin n → ℝ}
    (k : Fin n) (hbk : ∀ᵐ z ∂(P k), z ≤ b k) (x : Fin n → ℝ) :
    coordGapENN P sampleMean k x ≤ ENNReal.ofReal ((b k - x k) / (n : ℝ)) := by
  have hae : ∀ᵐ z ∂(P k), (sampleMean (Function.update x k z) : EReal) ≤
      ((sampleMean x + (b k - x k) / (n : ℝ) : ℝ) : EReal) := by
    filter_upwards [hbk] with z hz
    rw [EReal.coe_le_coe_iff]
    have hupd := sampleMean_update_sub x k z
    have hdiv : (z - x k) / (n : ℝ) ≤ (b k - x k) / (n : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hz (x k)) (Nat.cast_nonneg n)
    linarith
  have hsup : coordEssSup P sampleMean k x ≤
      ((sampleMean x + (b k - x k) / (n : ℝ) : ℝ) : EReal) :=
    essSup_le_of_ae_le _ hae
  have hsub : coordEssSup P sampleMean k x - (sampleMean x : EReal) ≤
      (((b k - x k) / (n : ℝ) : ℝ) : EReal) := by
    calc
      coordEssSup P sampleMean k x - (sampleMean x : EReal)
          ≤ ((sampleMean x + (b k - x k) / (n : ℝ) : ℝ) : EReal) - (sampleMean x : EReal) :=
        EReal.sub_le_sub hsup le_rfl
      _ = (((b k - x k) / (n : ℝ) : ℝ) : EReal) := by
        rw [← EReal.coe_sub, add_sub_cancel_left]
  rw [coordGapENN_def, ← EReal.real_coe_toENNReal]
  exact EReal.toENNReal_le_toENNReal hsub

/-- Conditional `p`-th upper-gap moment bound for `sampleMean`: under `0 ≤ p` and `z ≤ b k`
almost everywhere under `P k`,
`condGapMomentENN P sampleMean p k x ≤ upperGapMomentENN (P k) (b k) p / (n : ℝ≥0∞) ^ p`. -/
theorem condGapMomentENN_sampleMean_le {n : ℕ} [NeZero n] {P : Fin n → Measure ℝ}
    {b : Fin n → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (k : Fin n)
    (hbk : ∀ᵐ z ∂(P k), z ≤ b k) (x : Fin n → ℝ) :
    condGapMomentENN P sampleMean p k x ≤
      upperGapMomentENN (P k) (b k) p / (n : ℝ≥0∞) ^ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hae : ∀ᵐ z ∂(P k),
      (coordGapENN P sampleMean k (Function.update x k z)) ^ p ≤
        ENNReal.ofReal ((b k - z) ^ p) / (n : ℝ≥0∞) ^ p := by
    filter_upwards [hbk] with z hz
    have hgap := coordGapENN_sampleMean_le (P := P) (b := b) k hbk (Function.update x k z)
    rw [Function.update_self] at hgap
    calc
      (coordGapENN P sampleMean k (Function.update x k z)) ^ p
          ≤ (ENNReal.ofReal ((b k - z) / (n : ℝ))) ^ p := ENNReal.rpow_le_rpow hgap hp0
      _ = (ENNReal.ofReal (b k - z) / (n : ℝ≥0∞)) ^ p := by
        rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((b k - z) ^ p) / (n : ℝ≥0∞) ^ p := by
        rw [ENNReal.div_rpow_of_nonneg _ _ hp0,
          ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hz) hp0]
  rw [condGapMomentENN_def, upperGapMomentENN_def]
  refine (lintegral_mono_ae hae).trans_eq ?_
  simp only [div_eq_mul_inv]
  exact lintegral_mul_const _ (((measurable_const.sub measurable_id).pow_const p).ennreal_ofReal)

/-- Uniform `ℝ≥0∞` McDiarmid variance bound for `sampleMean`: under `0 ≤ p` and `z ≤ b k`
almost everywhere under `P k` for each `k`,
`mcdiarmidVarianceENN P sampleMean p ≤ (∑ k, upperGapMomentENN (P k) (b k) p) / n ^ p`. -/
theorem mcdiarmidVarianceENN_sampleMean_le {n : ℕ} [NeZero n] {P : Fin n → Measure ℝ}
    {b : Fin n → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hb : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k) :
    mcdiarmidVarianceENN P sampleMean p ≤
      (∑ k : Fin n, upperGapMomentENN (P k) (b k) p) / (n : ℝ≥0∞) ^ p := by
  rw [mcdiarmidVarianceENN_def]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
  calc
    ∑ k : Fin n, condGapMomentENN P sampleMean p k x
        ≤ ∑ k : Fin n, upperGapMomentENN (P k) (b k) p / (n : ℝ≥0∞) ^ p :=
      Finset.sum_le_sum fun k _ ↦ condGapMomentENN_sampleMean_le hp0 k (hb k) x
    _ = (∑ k : Fin n, upperGapMomentENN (P k) (b k) p) / (n : ℝ≥0∞) ^ p := by
      simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Equivalent `avgUpperGapMomentENN` form of `mcdiarmidVarianceENN_sampleMean_le`:
`mcdiarmidVarianceENN P sampleMean p ≤ avgUpperGapMomentENN P b p / n ^ (p - 1)`. -/
theorem mcdiarmidVarianceENN_sampleMean_le_avg {n : ℕ} [NeZero n] {P : Fin n → Measure ℝ}
    {b : Fin n → ℝ} {p : ℝ} (hp1 : 1 < p) (hb : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k) :
    mcdiarmidVarianceENN P sampleMean p ≤
      avgUpperGapMomentENN P b p / (n : ℝ≥0∞) ^ (p - 1) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1.le
  refine (mcdiarmidVarianceENN_sampleMean_le hp0 hb).trans_eq ?_
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hpow : (n : ℝ≥0∞) ^ p = (n : ℝ≥0∞) * (n : ℝ≥0∞) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, ENNReal.rpow_add 1 (p - 1) hn0 hnt,
      ENNReal.rpow_one]
  simp only [avgUpperGapMomentENN_def, div_eq_mul_inv, hpow,
    ENNReal.mul_inv (Or.inl hn0) (Or.inl hnt), mul_assoc]

/-- Real McDiarmid variance bound for `sampleMean`: under `[NeZero n]`, `1 < p`, `z ≤ b k` a.e.,
and `avgUpperGapMomentENN P b p < ⊤`, we have `mcdiarmidVarianceENN P sampleMean p < ⊤` and
`mcdiarmidVariance P sampleMean p ≤ (n : ℝ) ^ (1 - p) * avgUpperGapMoment P b p`. -/
theorem mcdiarmidVariance_sampleMean_le {n : ℕ} [NeZero n] {P : Fin n → Measure ℝ}
    {b : Fin n → ℝ} {p : ℝ} (hp1 : 1 < p)
    (hb : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k) (hM : avgUpperGapMomentENN P b p < ⊤) :
    mcdiarmidVarianceENN P sampleMean p < ⊤ ∧
      mcdiarmidVariance P sampleMean p ≤ (n : ℝ) ^ (1 - p) * avgUpperGapMoment P b p := by
  have hle := mcdiarmidVarianceENN_sampleMean_le_avg hp1 hb
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hpow0 : (n : ℝ≥0∞) ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hn0) hnt).ne'
  have hdiv_top : avgUpperGapMomentENN P b p / (n : ℝ≥0∞) ^ (p - 1) < ⊤ :=
    ENNReal.div_lt_top hM.ne hpow0
  refine ⟨lt_of_le_of_lt hle hdiv_top, ?_⟩
  have hreal := ENNReal.toReal_mono hdiv_top.ne hle
  rw [← mcdiarmidVariance_def, ENNReal.toReal_div, ← avgUpperGapMoment_def,
    ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at hreal
  refine hreal.trans_eq ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_eq_inv_mul, ← Real.rpow_neg hn_pos.le]
  congr 2
  ring

end EmpiricalMeanVariance

/-! ### Non-i.i.d. Concentration for the Empirical Mean -/

section NonIIDConcentration

private lemma rpow_variance_bound_tail_algebra {n : ℕ} [NeZero n] {p t Mbar : ℝ}
    (hp1 : 1 < p) (hMbar : 0 < Mbar) :
    t ^ (p / (p - 1)) / (Mbar / (n : ℝ) ^ (p - 1)) ^ (1 / (p - 1)) =
      (n : ℝ) * t ^ (p / (p - 1)) / Mbar ^ (1 / (p - 1)) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_pow_pos : 0 < (n : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.div_rpow hMbar.le hn_pow_pos.le, ← Real.rpow_mul hn_pos.le,
    mul_one_div_cancel hp_sub.ne', Real.rpow_one]
  have hMpow_ne : Mbar ^ (1 / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hMbar _).ne'
  field_simp

private lemma rpow_variance_bound_conf_algebra {n : ℕ} [NeZero n] {p δ Mbar : ℝ}
    (hp1 : 1 < p) (hMbar : 0 ≤ Mbar) (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    (Mbar / (n : ℝ) ^ (p - 1)) ^ (1 / p) *
        (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p) =
      Mbar ^ (1 / p) * (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_pow_pos : 0 < (n : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hn_pos _
  have hlog_pos : 0 < Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hδ.1 hδ.2
  have hA_pos : 0 < p / (p - 1) * Real.log (1 / δ) := mul_pos (div_pos hp0 hp_sub) hlog_pos
  rw [Real.div_rpow hMbar hn_pow_pos.le, ← Real.rpow_mul hn_pos.le, mul_one_div,
    show p / (p - 1) * (Real.log (1 / δ) / (n : ℝ)) =
      (p / (p - 1) * Real.log (1 / δ)) / (n : ℝ) by ring,
    Real.div_rpow hA_pos.le hn_pos.le]
  ring

/-- **One-sided exponential upper-tail bound for the non-i.i.d. empirical mean, product-measure
form**: under `[NeZero n]`, `1 < p ≤ 2`, `z ≤ b k` almost everywhere under `P k`, and
`0 < avgUpperGapMomentENN P b p < ⊤`, for every `t > 0`,
`((Measure.pi P) {x | t ≤ sampleMean x - ∫ sampleMean}).toReal ≤
  exp (-(p - 1) / p * (n * t ^ (p / (p - 1)) / avgUpperGapMoment P b p ^ (1 / (p - 1))))`. -/
theorem probReal_sampleMean_sub_integral_ge_le_exp {n : ℕ} [NeZero n]
    {P : Fin n → Measure ℝ} [∀ k, IsProbabilityMeasure (P k)] {b : Fin n → ℝ}
    (hb : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < avgUpperGapMomentENN P b p) (hM_top : avgUpperGapMomentENN P b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi P) {x | t ≤ sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P)}).toReal ≤
      Real.exp (-(p - 1) / p *
        ((n : ℝ) * t ^ (p / (p - 1)) / avgUpperGapMoment P b p ^ (1 / (p - 1)))) := by
  let V : ℝ≥0∞ := avgUpperGapMomentENN P b p / (n : ℝ≥0∞) ^ (p - 1)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hpow_pos : 0 < (n : ℝ≥0∞) ^ (p - 1) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hn0) hnt
  have hpow_top : (n : ℝ≥0∞) ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hnt
  have hV_pos : 0 < V := ENNReal.div_pos hM_pos.ne' hpow_top
  have hV_top : V < ⊤ := ENNReal.div_lt_top hM_top.ne hpow_pos.ne'
  have hV_real : V.toReal = avgUpperGapMoment P b p / (n : ℝ) ^ (p - 1) := by
    dsimp only [V]
    rw [ENNReal.toReal_div, ← avgUpperGapMoment_def, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast]
  have hM_real_pos : 0 < avgUpperGapMoment P b p := ENNReal.toReal_pos hM_pos.ne' hM_top.ne
  refine (probReal_sub_integral_ge_le_exp_of_variance_le measurable_sampleMean_fin hp1 hp2
    (mcdiarmidVarianceENN_sampleMean_le_avg hp1 hb) hV_pos hV_top ht).trans_eq ?_
  rw [hV_real, rpow_variance_bound_tail_algebra hp1 hM_real_pos]

/-- **One-sided high-probability confidence bound for the non-i.i.d. empirical mean,
product-measure form**: under `[NeZero n]`, `1 < p ≤ 2`, `z ≤ b k` almost everywhere under `P k`,
and `avgUpperGapMomentENN P b p < ⊤` (allowing `avgUpperGapMomentENN = 0`), for every
`δ ∈ Set.Ioo (0 : ℝ) 1`, with probability at least `1 - δ`,
`sampleMean x - ∫ sampleMean ≤
  avgUpperGapMoment P b p ^ (1 / p) * (p / (p - 1) * (log (1 / δ) / n)) ^ ((p - 1) / p)`. -/
theorem probReal_sampleMean_sub_integral_le_confidence {n : ℕ} [NeZero n]
    {P : Fin n → Measure ℝ} [∀ k, IsProbabilityMeasure (P k)] {b : Fin n → ℝ}
    (hb : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_top : avgUpperGapMomentENN P b p < ⊤) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ ((Measure.pi P) {x |
      sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P) ≤
        avgUpperGapMoment P b p ^ (1 / p) *
          (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}).toReal := by
  let V : ℝ≥0∞ := avgUpperGapMomentENN P b p / (n : ℝ≥0∞) ^ (p - 1)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hpow_pos : 0 < (n : ℝ≥0∞) ^ (p - 1) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hn0) hnt
  have hV_top : V < ⊤ := ENNReal.div_lt_top hM_top.ne hpow_pos.ne'
  have hV_real : V.toReal = avgUpperGapMoment P b p / (n : ℝ) ^ (p - 1) := by
    dsimp only [V]
    rw [ENNReal.toReal_div, ← avgUpperGapMoment_def, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast]
  have hbound := probReal_sub_integral_le_confidence_of_variance_le measurable_sampleMean_fin
    hp1 hp2 (mcdiarmidVarianceENN_sampleMean_le_avg hp1 hb) hV_top hδ
  rwa [hV_real, rpow_variance_bound_conf_algebra hp1 (avgUpperGapMoment_nonneg P b p) hδ] at hbound

/-- **Equivalence between the empirical-mean exponential tail bound and confidence bound**: for any
measurable centered statistic `Z` on a probability space `(Ω, μ)`, `[NeZero n]`, `1 < p`, and
`0 < Mbar`, the empirical-mean tail bound for all `t > 0` is equivalent to the `1 - δ` confidence
bound for all `δ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem empirical_mean_tail_iff_confidence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) {n : ℕ} [NeZero n]
    {p Mbar : ℝ} (hp1 : 1 < p) (hMbar : 0 < Mbar) :
    (∀ t > 0, (μ {ω | t ≤ Z ω}).toReal ≤
        Real.exp (-(p - 1) / p * ((n : ℝ) * t ^ (p / (p - 1)) / Mbar ^ (1 / (p - 1))))) ↔
      (∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (μ {ω |
        Z ω ≤ Mbar ^ (1 / p) *
          (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}).toReal) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hV_pos : 0 < Mbar / (n : ℝ) ^ (p - 1) := div_pos hMbar (Real.rpow_pos_of_pos hn_pos _)
  have hiff := tail_bound_iff_confidence_bound (μ := μ) hZ hp1 hV_pos
  refine ⟨fun htail ↦ ?_, fun hconf ↦ ?_⟩
  · intro δ hδ
    have h1 : ∀ t > 0, (μ {ω | t ≤ Z ω}).toReal ≤
        Real.exp (-(p - 1) / p *
          (t ^ (p / (p - 1)) / (Mbar / (n : ℝ) ^ (p - 1)) ^ (1 / (p - 1)))) := fun t ht ↦ by
      rw [rpow_variance_bound_tail_algebra hp1 hMbar]
      exact htail t ht
    have h2 := hiff.mp h1 δ hδ
    rwa [rpow_variance_bound_conf_algebra hp1 hMbar.le hδ] at h2
  · intro t ht
    have h1 : ∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (μ {ω |
        Z ω ≤ (Mbar / (n : ℝ) ^ (p - 1)) ^ (1 / p) *
          (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)}).toReal := fun δ hδ ↦ by
      rw [rpow_variance_bound_conf_algebra hp1 hMbar.le hδ]
      exact hconf δ hδ
    have h2 := hiff.mpr h1 t ht
    rwa [rpow_variance_bound_tail_algebra hp1 hMbar] at h2

/-- **One-sided exponential upper-tail bound for the empirical mean of mutually independent random
variables**: for independent measurable `X : Fin n → Ω → ℝ` satisfying `X k ≤ b k` almost surely
and `0 < avgUpperGapMomentENN (fun k ↦ μ.map (X k)) b p < ⊤` (`1 < p ≤ 2`), for every `t > 0`. -/
theorem probReal_map_sampleMean_sub_integral_ge_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) {b : Fin n → ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂μ, X k ω ≤ b k) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < avgUpperGapMomentENN (fun k ↦ μ.map (X k)) b p)
    (hM_top : avgUpperGapMomentENN (fun k ↦ μ.map (X k)) b p < ⊤) {t : ℝ} (ht : 0 < t) :
    (μ {ω | t ≤ sampleMean (fun k ↦ X k ω) - ∫ ω', sampleMean (fun k ↦ X k ω') ∂μ}).toReal ≤
      Real.exp (-(p - 1) / p * ((n : ℝ) * t ^ (p / (p - 1)) /
        avgUpperGapMoment (fun k ↦ μ.map (X k)) b p ^ (1 / (p - 1)))) := by
  let P : Fin n → Measure ℝ := fun k ↦ μ.map (X k)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ ⟨by
    rw [Measure.map_apply_of_aemeasurable (hX_meas k).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hb_map : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k := fun k ↦
    (ae_map_iff (hX_meas k).aemeasurable measurableSet_Iic).mpr (hb k)
  let Xvec : Ω → (Fin n → ℝ) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi P :=
    hX_indep.map_fun_eq_pi_map fun k ↦ (hX_meas k).aemeasurable
  have hint_eq : ∫ ω', sampleMean (Xvec ω') ∂μ = ∫ y, sampleMean y ∂(Measure.pi P) := by
    rw [← hmap_eq, integral_map hXvec_meas.aemeasurable
      measurable_sampleMean_fin.aestronglyMeasurable]
  have hmeas_set : MeasurableSet
      {x : Fin n → ℝ | t ≤ sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P)} :=
    measurableSet_le measurable_const (measurable_sampleMean_fin.sub measurable_const)
  have hprob_eq : μ {ω | t ≤ sampleMean (Xvec ω) - ∫ ω', sampleMean (Xvec ω') ∂μ} =
      (Measure.pi P) {x | t ≤ sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P)} := by
    rw [hint_eq, show {ω | t ≤ sampleMean (Xvec ω) - ∫ y, sampleMean y ∂(Measure.pi P)} =
        Xvec ⁻¹' {x | t ≤ sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P)} from rfl,
      ← Measure.map_apply hXvec_meas hmeas_set, hmap_eq]
  rw [hprob_eq]
  exact probReal_sampleMean_sub_integral_ge_le_exp hb_map hp1 hp2 hM_pos hM_top ht

/-- **One-sided high-probability confidence bound for the empirical mean of mutually independent
random variables**: valid for all `avgUpperGapMomentENN (fun k ↦ μ.map (X k)) b p < ⊤` and
`δ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem probReal_map_sampleMean_sub_integral_le_confidence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) {b : Fin n → ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂μ, X k ω ≤ b k) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_top : avgUpperGapMomentENN (fun k ↦ μ.map (X k)) b p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (μ {ω |
      sampleMean (fun k ↦ X k ω) - ∫ ω', sampleMean (fun k ↦ X k ω') ∂μ ≤
        avgUpperGapMoment (fun k ↦ μ.map (X k)) b p ^ (1 / p) *
          (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}).toReal := by
  let P : Fin n → Measure ℝ := fun k ↦ μ.map (X k)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ ⟨by
    rw [Measure.map_apply_of_aemeasurable (hX_meas k).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hb_map : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k := fun k ↦
    (ae_map_iff (hX_meas k).aemeasurable measurableSet_Iic).mpr (hb k)
  let Xvec : Ω → (Fin n → ℝ) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi P :=
    hX_indep.map_fun_eq_pi_map fun k ↦ (hX_meas k).aemeasurable
  have hint_eq : ∫ ω', sampleMean (Xvec ω') ∂μ = ∫ y, sampleMean y ∂(Measure.pi P) := by
    rw [← hmap_eq, integral_map hXvec_meas.aemeasurable
      measurable_sampleMean_fin.aestronglyMeasurable]
  let tδ : ℝ := avgUpperGapMoment P b p ^ (1 / p) *
    (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)
  have hmeas_set : MeasurableSet
      {x : Fin n → ℝ | sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P) ≤ tδ} :=
    measurableSet_le (measurable_sampleMean_fin.sub measurable_const) measurable_const
  have hprob_eq : μ {ω | sampleMean (Xvec ω) - ∫ ω', sampleMean (Xvec ω') ∂μ ≤ tδ} =
      (Measure.pi P) {x | sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P) ≤ tδ} := by
    rw [hint_eq, show {ω | sampleMean (Xvec ω) - ∫ y, sampleMean y ∂(Measure.pi P) ≤ tδ} =
        Xvec ⁻¹' {x | sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P) ≤ tδ} from rfl,
      ← Measure.map_apply hXvec_meas hmeas_set, hmap_eq]
  rw [hprob_eq]
  exact probReal_sampleMean_sub_integral_le_confidence hb_map hp1 hp2 hM_top hδ

end NonIIDConcentration

/-! ### i.i.d. Specialization Around the Population Mean -/

section IIDSpecialization

/-- Under `[NeZero n]` and an integrable marginal `ν`, the expectation of `sampleMean` on
`Measure.pi (fun _ : Fin n ↦ ν)` equals the population mean `∫ z, z ∂ν`. -/
theorem integral_sampleMean_pi_const {n : ℕ} [NeZero n] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hint : Integrable (fun z : ℝ ↦ z) ν) :
    ∫ x, sampleMean x ∂(Measure.pi (fun _ : Fin n ↦ ν)) = ∫ z, z ∂ν := by
  rw [integral_sampleMean_pi fun _ ↦ hint, sampleMean_const]

/-- **i.i.d. empirical-mean exponential upper-tail bound, product-measure form**: under
`[NeZero n]`, `1 < p ≤ 2`, `z ≤ b` almost everywhere under `ν`, and
`0 < upperGapMomentENN ν b p < ⊤`, for every `t > 0`,
`((Measure.pi (fun _ : Fin n ↦ ν)) {x | t ≤ sampleMean x - ∫ z, z ∂ν}).toReal ≤
  exp (-(p - 1) / p * (n * t ^ (p / (p - 1)) / upperGapMoment ν b p ^ (1 / (p - 1))))`. -/
theorem probReal_sampleMean_iid_sub_integral_ge_le_exp {n : ℕ} [NeZero n]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi (fun _ : Fin n ↦ ν)) {x | t ≤ sampleMean x - ∫ z, z ∂ν}).toReal ≤
      Real.exp (-(p - 1) / p *
        ((n : ℝ) * t ^ (p / (p - 1)) / upperGapMoment ν b p ^ (1 / (p - 1)))) := by
  have hint := integrable_id_of_upperGapMomentENN_lt_top hb hp1 hM_top
  rw [← integral_sampleMean_pi_const (n := n) hint]
  simpa only [avgUpperGapMoment_const] using
    probReal_sampleMean_sub_integral_ge_le_exp (P := fun _ : Fin n ↦ ν) (b := fun _ ↦ b)
      (fun _ ↦ hb) hp1 hp2 (by simpa using hM_pos) (by simpa using hM_top) ht

/-- **i.i.d. empirical-mean high-probability confidence bound, product-measure form**: under
`[NeZero n]`, `1 < p ≤ 2`, `z ≤ b` almost everywhere under `ν`, and `upperGapMomentENN ν b p < ⊤`,
for every `δ ∈ Set.Ioo (0 : ℝ) 1`, with probability at least `1 - δ`,
`sampleMean x - ∫ z, z ∂ν ≤
  upperGapMoment ν b p ^ (1 / p) * (p / (p - 1) * (log (1 / δ) / n)) ^ ((p - 1) / p)`. -/
theorem probReal_sampleMean_iid_sub_integral_le_confidence {n : ℕ} [NeZero n]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hM_top : upperGapMomentENN ν b p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ ((Measure.pi (fun _ : Fin n ↦ ν)) {x |
      sampleMean x - ∫ z, z ∂ν ≤
        upperGapMoment ν b p ^ (1 / p) *
          (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}).toReal := by
  have hint := integrable_id_of_upperGapMomentENN_lt_top hb hp1 hM_top
  rw [← integral_sampleMean_pi_const (n := n) hint]
  simpa only [avgUpperGapMoment_const] using
    probReal_sampleMean_sub_integral_le_confidence (P := fun _ : Fin n ↦ ν) (b := fun _ ↦ b)
      (fun _ ↦ hb) hp1 hp2 (by simpa using hM_top) hδ

/-- **i.i.d. empirical-mean exponential upper-tail bound, random-variable form**: for mutually
independent random variables `X : Fin n → Ω → ℝ` with common law `ν` (`∀ k, μ.map (X k) = ν`),
`z ≤ b` almost everywhere under `ν`, and `0 < upperGapMomentENN ν b p < ⊤` (`1 < p ≤ 2`), for
every `t > 0`. -/
theorem probReal_map_sampleMean_iid_sub_integral_ge_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) {ν : Measure ℝ}
    (hX_ident : ∀ k, μ.map (X k) = ν) {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    (μ {ω | t ≤ sampleMean (fun k ↦ X k ω) - ∫ z, z ∂ν}).toReal ≤
      Real.exp (-(p - 1) / p *
        ((n : ℝ) * t ^ (p / (p - 1)) / upperGapMoment ν b p ^ (1 / (p - 1)))) := by
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [← hX_ident 0, Measure.map_apply_of_aemeasurable (hX_meas 0).aemeasurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let Xvec : Ω → (Fin n → ℝ) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [hX_indep.map_fun_eq_pi_map fun k ↦ (hX_meas k).aemeasurable]
    congr 1; funext k; exact hX_ident k
  have hmeas_set : MeasurableSet {x : Fin n → ℝ | t ≤ sampleMean x - ∫ z, z ∂ν} :=
    measurableSet_le measurable_const (measurable_sampleMean_fin.sub measurable_const)
  have hprob_eq : μ {ω | t ≤ sampleMean (Xvec ω) - ∫ z, z ∂ν} =
      (Measure.pi (fun _ : Fin n ↦ ν)) {x | t ≤ sampleMean x - ∫ z, z ∂ν} := by
    rw [show {ω | t ≤ sampleMean (Xvec ω) - ∫ z, z ∂ν} =
        Xvec ⁻¹' {x | t ≤ sampleMean x - ∫ z, z ∂ν} from rfl,
      ← Measure.map_apply hXvec_meas hmeas_set, hmap_eq]
  rw [hprob_eq]
  exact probReal_sampleMean_iid_sub_integral_ge_le_exp hb hp1 hp2 hM_pos hM_top ht

/-- **i.i.d. empirical-mean high-probability confidence bound, random-variable form**: valid for
all `upperGapMomentENN ν b p < ⊤` and `δ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem probReal_map_sampleMean_iid_sub_integral_le_confidence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) {ν : Measure ℝ}
    (hX_ident : ∀ k, μ.map (X k) = ν) {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hM_top : upperGapMomentENN ν b p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (μ {ω |
      sampleMean (fun k ↦ X k ω) - ∫ z, z ∂ν ≤
        upperGapMoment ν b p ^ (1 / p) *
          (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}).toReal := by
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [← hX_ident 0, Measure.map_apply_of_aemeasurable (hX_meas 0).aemeasurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let Xvec : Ω → (Fin n → ℝ) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [hX_indep.map_fun_eq_pi_map fun k ↦ (hX_meas k).aemeasurable]
    congr 1; funext k; exact hX_ident k
  let tδ : ℝ := upperGapMoment ν b p ^ (1 / p) *
    (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)
  have hmeas_set : MeasurableSet {x : Fin n → ℝ | sampleMean x - ∫ z, z ∂ν ≤ tδ} :=
    measurableSet_le (measurable_sampleMean_fin.sub measurable_const) measurable_const
  have hprob_eq : μ {ω | sampleMean (Xvec ω) - ∫ z, z ∂ν ≤ tδ} =
      (Measure.pi (fun _ : Fin n ↦ ν)) {x | sampleMean x - ∫ z, z ∂ν ≤ tδ} := by
    rw [show {ω | sampleMean (Xvec ω) - ∫ z, z ∂ν ≤ tδ} =
        Xvec ⁻¹' {x | sampleMean x - ∫ z, z ∂ν ≤ tδ} from rfl,
      ← Measure.map_apply hXvec_meas hmeas_set, hmap_eq]
  rw [hprob_eq]
  exact probReal_sampleMean_iid_sub_integral_le_confidence hb hp1 hp2 hM_top hδ

end IIDSpecialization

end Papers.arxiv_2610_21103
