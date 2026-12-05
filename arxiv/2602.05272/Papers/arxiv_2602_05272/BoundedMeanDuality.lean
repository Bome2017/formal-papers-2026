module

/- Source paper attribution (adapted work):
Title: Asymptotically optimal sequential change detection for bounded means
Authors: Ashwin Ram, Aaditya Ramdas
Source: arXiv:2602.05272 (v1), https://arxiv.org/abs/2602.05272
Copyright: Copyright (c) 2026 Ashwin Ram, Aaditya Ramdas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2602_05272.BoundedMeanKL

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Honda–Takemura Variational Duality and Dense Betting Approximation for Bounded Means

This module formalizes the one-dimensional Honda–Takemura variational representation of
`klInfBoundedMean Q m` and its dense-subset betting approximation corollaries for
`arXiv:2602.05272v1` (building on `Papers.arxiv_2602_05272.BoundedMeanKL`):

1. **Real and extended-real expected log-wealth**: `expectLogBet Q m lam` on `[0, 1)`, its
   parametric derivative `hasDerivAt_expectLogBet`, continuity `continuousOn_expectLogBet`,
   concavity `concaveOn_expectLogBet`, linear upper bound `expectLogBet_le_mul_one_div_sub_one`,
   concavity scaling `mul_expectLogBet_le`, and the extended-real functional
   `erealExpectLogBet Q m lam` on `[0, 1]` including boundary behavior at `lam = 1`.
2. **Weak duality**: `ofReal_expectLogBet_le_klDiv`, `expectLogBet_le_toReal_klDiv`,
   `expectLogBet_le_klInfBoundedMean`, and equality of the `[0, 1)` and `(0, 1)` suprema
   `sSup_expectLogBet_Ico_eq_Ioo`.
3. **Honda–Takemura strong duality**: equality between the primal composite KL infimum
   `\label{eq:bm-primal}` and the dual log-wealth supremum `\label{eq:bm-dual-raw}` over
   `(0, 1)`, `[0, 1)`, and `[0, 1]` (`klInfBoundedMean_toReal_eq_sSup_Ioo`,
   `klInfBoundedMean_toReal_eq_sSup_Ico`, `ereal_klInfBoundedMean_eq_iSup_Icc`), established via
   Darboux's theorem for interior stationary points and Fatou's lemma for boundary limits as
   `lam → 1⁻`.
4. **Dense-subset approximation**: additive and multiplicative near-optimal betting fractions
   (`exists_dense_betting_fraction`, `exists_dense_betting_fraction_of_dense`,
   `exists_mul_le_expectLogBet`, `exists_mul_le_expectLogBet_of_dense`) for any set `Λ ⊆ ℝ`
   dense in `(0, 1)`.

## Main declarations

* `Papers.arxiv_2602_05272.expectLogBet`,
  `Papers.arxiv_2602_05272.integrable_log_bettingFactor`,
  `Papers.arxiv_2602_05272.hasDerivAt_expectLogBet`,
  `Papers.arxiv_2602_05272.continuousOn_expectLogBet`,
  `Papers.arxiv_2602_05272.concaveOn_expectLogBet`,
  `Papers.arxiv_2602_05272.expectLogBet_le_mul_one_div_sub_one`,
  `Papers.arxiv_2602_05272.mul_expectLogBet_le`.
* `Papers.arxiv_2602_05272.erealExpectLogBet`,
  `Papers.arxiv_2602_05272.erealExpectLogBet_eq_coe`,
  `Papers.arxiv_2602_05272.erealExpectLogBet_one_of_measure_zero_ne_zero`,
  `Papers.arxiv_2602_05272.erealExpectLogBet_one_of_integrable`,
  `Papers.arxiv_2602_05272.erealExpectLogBet_one_of_not_integrable`.
* `Papers.arxiv_2602_05272.ofReal_expectLogBet_le_klDiv`,
  `Papers.arxiv_2602_05272.expectLogBet_le_toReal_klDiv`,
  `Papers.arxiv_2602_05272.expectLogBet_le_klInfBoundedMean`,
  `Papers.arxiv_2602_05272.sSup_expectLogBet_Ico_eq_Ioo`.
* `Papers.arxiv_2602_05272.klInfBoundedMean_toReal_eq_sSup_Ioo`,
  `Papers.arxiv_2602_05272.klInfBoundedMean_toReal_eq_sSup_Ico`,
  `Papers.arxiv_2602_05272.iSup_erealExpectLogBet_Icc_eq_coe_sSup_Ioo`,
  `Papers.arxiv_2602_05272.ereal_klInfBoundedMean_eq_iSup_Icc`.
* `Papers.arxiv_2602_05272.subset_closure_Ioo_iff_dense`,
  `Papers.arxiv_2602_05272.exists_mem_Ioo_of_subset_closure`,
  `Papers.arxiv_2602_05272.exists_dense_betting_fraction`,
  `Papers.arxiv_2602_05272.exists_dense_betting_fraction_of_dense`,
  `Papers.arxiv_2602_05272.exists_mul_le_expectLogBet`,
  `Papers.arxiv_2602_05272.exists_mul_le_expectLogBet_of_dense`.

## Source correspondence

From `arXiv:2602.05272v1` (`miscellaneous/bounded_mean.tex` and
`colt_appendix/omitted_proofs.tex`):

* `\label{lem:bm-pos-fin}`, `\label{eq:approx-max}`:
  `Papers.arxiv_2602_05272.expectLogBet`,
  `Papers.arxiv_2602_05272.erealExpectLogBet`,
  `Papers.arxiv_2602_05272.expectLogBet_le_mul_one_div_sub_one`,
  `Papers.arxiv_2602_05272.mul_expectLogBet_le`,
  `Papers.arxiv_2602_05272.ofReal_expectLogBet_le_klDiv`,
  `Papers.arxiv_2602_05272.expectLogBet_le_toReal_klDiv`,
  `Papers.arxiv_2602_05272.expectLogBet_le_klInfBoundedMean`,
  `Papers.arxiv_2602_05272.klInfBoundedMean_toReal_eq_sSup_Ioo`,
  `Papers.arxiv_2602_05272.klInfBoundedMean_toReal_eq_sSup_Ico`,
  `Papers.arxiv_2602_05272.ereal_klInfBoundedMean_eq_iSup_Icc`,
  `Papers.arxiv_2602_05272.exists_dense_betting_fraction`,
  `Papers.arxiv_2602_05272.exists_mul_le_expectLogBet_of_dense`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05272

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Real and extended-real expected log-wealth functionals -/

section VariationalKL

private lemma max_zero_sub_max_neg (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total 0 r with hr | hr
  · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
  · simp [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]

private lemma tendsto_one_div_nat_add_two :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma ae_coe_pos_of_measure_zero_eq_zero {Q : Measure (Set.Icc (0 : ℝ) 1)}
    (hQ0 : Q ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) = 0) :
    ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂Q, 0 < (x : ℝ) := by
  have hae_ne : ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂Q,
      x ≠ (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) :=
    ae_iff.mpr (by simpa [Classical.not_not] using hQ0)
  filter_upwards [hae_ne] with x hx
  exact lt_of_le_of_ne x.2.1 fun h0 ↦ hx (Subtype.ext h0.symm)

private lemma isFiniteMeasure_ofReal_smul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩

/-- Expected log-betting wealth `g(λ) = ∫ x, log L_λ(x) ∂Q` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def expectLogBet (Q : Measure (Set.Icc (0 : ℝ) 1)) (m lam : ℝ) : ℝ :=
  ∫ x, Real.log (bettingFactor m lam x) ∂Q

/-- Definitional expansion of `expectLogBet`. -/
theorem expectLogBet_def (Q : Measure (Set.Icc (0 : ℝ) 1)) (m lam : ℝ) :
    expectLogBet Q m lam = ∫ x, Real.log (bettingFactor m lam x) ∂Q := by rfl

@[simp, grind =] theorem expectLogBet_zero (Q : Measure (Set.Icc (0 : ℝ) 1)) (m : ℝ) :
    expectLogBet Q m 0 = 0 := by simp [expectLogBet_def]

/-- For `m ∈ (0, 1)` and `lam ∈ [0, 1)`, `x ↦ log (bettingFactor m lam x)` is integrable under any
finite measure `Q` on `Set.Icc (0 : ℝ) 1`. -/
theorem integrable_log_bettingFactor (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure Q]
    {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log (bettingFactor m lam x)) Q := by
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log (bettingFactor m lam x)) :=
    (continuous_bettingFactor m lam).log fun x ↦ (bettingFactor_pos hm.1 hlam x).ne'
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (max |Real.log (1 - lam)| |Real.log (1 / m)|) (Eventually.of_forall fun x ↦ ?_)
  have hmem := log_bettingFactor_mem_Icc hm hlam x
  rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hmem.1 hmem.2

private lemma bettingFactor_ge_on_ball {m lam₀ lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hlam₀ : lam₀ ∈ Set.Ico (0 : ℝ) 1)
    (hball : lam ∈ Metric.ball lam₀ (min (m / 4) ((1 - lam₀) / 2))) (x : Set.Icc (0 : ℝ) 1) :
    min ((1 - lam₀) / 2) (3 / 4) ≤ bettingFactor m lam x := by
  rw [Metric.mem_ball, Real.dist_eq] at hball
  have h1 : |lam - lam₀| < m / 4 := hball.trans_le (min_le_left _ _)
  have h2 : |lam - lam₀| < (1 - lam₀) / 2 := hball.trans_le (min_le_right _ _)
  by_cases hlam0 : 0 ≤ lam
  · exact (min_le_left _ _).trans <|
      (by linarith [(abs_lt.mp h2).2] : (1 - lam₀) / 2 ≤ 1 - lam).trans
      (one_sub_le_bettingFactor hm.1 hlam0 x)
  · push Not at hlam0
    have hlam_gt : -m / 4 < lam := by linarith [(abs_lt.mp h1).1, hlam₀.1]
    have hux : (x : ℝ) / m - 1 ≤ 1 / m := by linarith [div_le_div_of_nonneg_right x.2.2 hm.1.le]
    have hmul : -(1 / 4 : ℝ) ≤ lam * ((x : ℝ) / m - 1) := by
      calc -(1 / 4 : ℝ) = (-m / 4) * (1 / m) := by field_simp [hm.1.ne']
        _ ≤ lam * (1 / m) := mul_le_mul_of_nonneg_right hlam_gt.le (one_div_nonneg.mpr hm.1.le)
        _ ≤ lam * ((x : ℝ) / m - 1) := mul_le_mul_of_nonpos_left hux hlam0.le
    rw [bettingFactor_def]; linarith [min_le_right ((1 - lam₀) / 2) (3 / 4)]

/-- Parametric derivative of `expectLogBet Q m` at any `lam₀ ∈ [0, 1)`. -/
theorem hasDerivAt_expectLogBet (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure Q]
    {m lam₀ : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam₀ : lam₀ ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) / m - 1) / bettingFactor m lam₀ x) Q ∧
      HasDerivAt (expectLogBet Q m)
        (∫ x : Set.Icc (0 : ℝ) 1, ((x : ℝ) / m - 1) / bettingFactor m lam₀ x ∂Q) lam₀ := by
  have hm0 : 0 < m := hm.1
  let ε : ℝ := min (m / 4) ((1 - lam₀) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith [hlam₀.2])
  let c : ℝ := min ((1 - lam₀) / 2) (3 / 4)
  have hc : 0 < c := lt_min (by linarith [hlam₀.2]) (by norm_num)
  let F (lam : ℝ) (x : Set.Icc (0 : ℝ) 1) : ℝ := Real.log (bettingFactor m lam x)
  let F' (lam : ℝ) (x : Set.Icc (0 : ℝ) 1) : ℝ := ((x : ℝ) / m - 1) / bettingFactor m lam x
  have hcont_F' : Continuous (F' lam₀) :=
    Continuous.div (by fun_prop) (continuous_bettingFactor m lam₀) fun x ↦
      (bettingFactor_pos hm0 hlam₀ x).ne'
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds lam₀ hε) ?_ (integrable_log_bettingFactor Q hm hlam₀)
    hcont_F'.aestronglyMeasurable ?_ (integrable_const ((1 / m + 1) / c)) ?_
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds lam₀ hε) fun lam hlam ↦
      ((continuous_bettingFactor m lam).log fun x ↦
        (hc.trans_le (bettingFactor_ge_on_ball hm hlam₀ hlam x)).ne').aestronglyMeasurable
  · refine Eventually.of_forall fun x lam hlam ↦ ?_
    have hB : c ≤ bettingFactor m lam x := bettingFactor_ge_on_ball hm hlam₀ hlam x
    have hnum : |((x : ℝ) / m - 1)| ≤ 1 / m + 1 := abs_le.mpr
      ⟨by linarith [div_nonneg x.2.1 hm0.le, one_div_nonneg.mpr hm0.le],
        by linarith [div_le_div_of_nonneg_right x.2.2 hm0.le]⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hc.trans_le hB)]
    exact div_le_div₀ (by positivity) hnum hc hB
  · refine Eventually.of_forall fun x lam hlam ↦ ?_
    have hB : 0 < bettingFactor m lam x := hc.trans_le (bettingFactor_ge_on_ball hm hlam₀ hlam x)
    have hd : HasDerivAt (fun t : ℝ ↦ bettingFactor m t x) ((x : ℝ) / m - 1) lam := by
      simpa [bettingFactor_def] using
        ((hasDerivAt_id lam).mul_const ((x : ℝ) / m - 1)).const_add (1 : ℝ)
    exact hd.log hB.ne'

/-- `expectLogBet Q m` is continuous on `[0, 1)` for `m ∈ (0, 1)` and any finite measure `Q`. -/
theorem continuousOn_expectLogBet (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure Q]
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (expectLogBet Q m) (Set.Ico (0 : ℝ) 1) :=
  fun _ hlam ↦ (hasDerivAt_expectLogBet Q hm hlam).2.continuousAt.continuousWithinAt

/-- `expectLogBet Q m` is concave on `[0, 1)` for `m ∈ (0, 1)` and any finite measure `Q`. -/
theorem concaveOn_expectLogBet (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure Q]
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ico (0 : ℝ) 1) (expectLogBet Q m) := by
  refine ⟨convex_Ico 0 1, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • lam₁ + b • lam₂ ∈ Set.Ico (0 : ℝ) 1 := convex_Ico 0 1 hlam₁ hlam₂ ha hb hab
  simp only [expectLogBet_def, smul_eq_mul] at hcomb ⊢
  have h1 := (integrable_log_bettingFactor Q hm hlam₁).const_mul a
  have h2 := (integrable_log_bettingFactor Q hm hlam₂).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  refine integral_mono (h1.add h2) (integrable_log_bettingFactor Q hm hcomb) fun x ↦ ?_
  have hu : 0 < bettingFactor m lam₁ x := bettingFactor_pos hm.1 hlam₁ x
  have hv : 0 < bettingFactor m lam₂ x := bettingFactor_pos hm.1 hlam₂ x
  have hw_eq : bettingFactor m (a * lam₁ + b * lam₂) x =
      a * bettingFactor m lam₁ x + b * bettingFactor m lam₂ x := by
    simp only [bettingFactor_def]
    calc 1 + (a * lam₁ + b * lam₂) * ((x : ℝ) / m - 1)
        = (a + b) + (a * lam₁ + b * lam₂) * ((x : ℝ) / m - 1) := by rw [hab]
      _ = a * (1 + lam₁ * ((x : ℝ) / m - 1)) + b * (1 + lam₂ * ((x : ℝ) / m - 1)) := by ring
  have hw : 0 < bettingFactor m (a * lam₁ + b * lam₂) x := bettingFactor_pos hm.1 hcomb x
  have hlu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hw)) ha
  have hlv := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hw)) hb
  rw [Real.log_div hu.ne' hw.ne'] at hlu; rw [Real.log_div hv.ne' hw.ne'] at hlv
  have hsum : a * (bettingFactor m lam₁ x / bettingFactor m (a * lam₁ + b * lam₂) x - 1) +
      b * (bettingFactor m lam₂ x / bettingFactor m (a * lam₁ + b * lam₂) x - 1) = 0 := by
    rw [hw_eq] at hw ⊢; field_simp [hw.ne']; simp only [mul_zero]
    calc a * (bettingFactor m lam₁ x - (a * bettingFactor m lam₁ x + b * bettingFactor m lam₂ x)) +
          b * (bettingFactor m lam₂ x - (a * bettingFactor m lam₁ x + b * bettingFactor m lam₂ x))
        = (1 - (a + b)) * (a * bettingFactor m lam₁ x + b * bettingFactor m lam₂ x) := by ring
      _ = 0 := by rw [hab]; ring
  have hcoef : (a + b) * Real.log (bettingFactor m (a * lam₁ + b * lam₂) x) =
      Real.log (bettingFactor m (a * lam₁ + b * lam₂) x) := by rw [hab, one_mul]
  linarith

/-- Linear upper bound `expectLogBet Q m lam ≤ lam * (1 / m - 1)` for any probability measure `Q`,
`m ∈ (0, 1)`, and `lam ∈ [0, 1)`. -/
theorem expectLogBet_le_mul_one_div_sub_one (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) : expectLogBet Q m lam ≤ lam * (1 / m - 1) := by
  refine (integral_mono (integrable_log_bettingFactor Q hm hlam) (integrable_const _)
    fun x ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  calc Real.log (bettingFactor m lam x)
      ≤ bettingFactor m lam x - 1 := Real.log_le_sub_one_of_pos (bettingFactor_pos hm.1 hlam x)
    _ = lam * ((x : ℝ) / m - 1) := by rw [bettingFactor_def]; ring
    _ ≤ lam * (1 / m - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right x.2.2 hm.1.le]) hlam.1

/-- Concavity scaling inequality `t * expectLogBet Q m lam ≤ expectLogBet Q m (t * lam)` for
`m ∈ (0, 1)`, `t ∈ [0, 1]`, and `lam ∈ [0, 1)`. -/
theorem mul_expectLogBet_le (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure Q]
    {m t lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) : t * expectLogBet Q m lam ≤ expectLogBet Q m (t * lam) := by
  have hconc := (concaveOn_expectLogBet Q hm).2 (left_mem_Ico.mpr zero_lt_one) hlam
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa only [smul_eq_mul, expectLogBet_zero, mul_zero, zero_add] using hconc

/-- Extended-real expected log-betting wealth `E_Q[log L_λ(X_1)] ∈ [-∞, +∞]` on
`Set.Icc (0 : ℝ) 1`, assigning `-∞` whenever `L_λ(x) ≤ 0` on a set of positive `Q`-measure or
the negative part of `log L_λ` has infinite `Q`-integral. -/
noncomputable def erealExpectLogBet (Q : Measure (Set.Icc (0 : ℝ) 1)) (m lam : ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (max (Real.log (bettingFactor m lam x)) 0) ∂Q).toReal : EReal) -
    ((∫⁻ x, if bettingFactor m lam x ≤ 0 then ⊤
      else ENNReal.ofReal (max (-Real.log (bettingFactor m lam x)) 0) ∂Q) : EReal)

/-- Definitional expansion of `erealExpectLogBet`. -/
theorem erealExpectLogBet_def (Q : Measure (Set.Icc (0 : ℝ) 1)) (m lam : ℝ) :
    erealExpectLogBet Q m lam =
      ((∫⁻ x, ENNReal.ofReal (max (Real.log (bettingFactor m lam x)) 0) ∂Q).toReal : EReal) -
        ((∫⁻ x, if bettingFactor m lam x ≤ 0 then ⊤
          else ENNReal.ofReal (max (-Real.log (bettingFactor m lam x)) 0) ∂Q) : EReal) := by
  rfl

/-- On `[0, 1)`, `erealExpectLogBet Q m lam` agrees with `(expectLogBet Q m lam : EReal)`. -/
theorem erealExpectLogBet_eq_coe (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure Q]
    {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) :
    erealExpectLogBet Q m lam = (expectLogBet Q m lam : EReal) := by
  let u (x : Set.Icc (0 : ℝ) 1) : ℝ := Real.log (bettingFactor m lam x)
  have hu : Integrable u Q := integrable_log_bettingFactor Q hm hlam
  have hupos : Integrable (fun x ↦ max (u x) 0) Q := hu.pos_part
  have huneg : Integrable (fun x ↦ max (-u x) 0) Q := hu.neg.pos_part
  have hite : (fun x : Set.Icc (0 : ℝ) 1 ↦
      if bettingFactor m lam x ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (max (-u x) 0)) =
      fun x ↦ ENNReal.ofReal (max (-u x) 0) :=
    funext fun x ↦ ite_eq_right (not_le.mpr (bettingFactor_pos hm.1 hlam x))
  have hp_nn : 0 ≤ ∫ x, max (u x) 0 ∂Q := integral_nonneg fun x ↦ le_max_right (u x) (0 : ℝ)
  have hn_nn : 0 ≤ ∫ x, max (-u x) 0 ∂Q := integral_nonneg fun x ↦ le_max_right (-u x) (0 : ℝ)
  rw [erealExpectLogBet_def]
  change ((∫⁻ x, ENNReal.ofReal (max (u x) 0) ∂Q).toReal : EReal) -
    ((∫⁻ x, if bettingFactor m lam x ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (max (-u x) 0) ∂Q) : EReal) = (expectLogBet Q m lam : EReal)
  rw [hite, ← ofReal_integral_eq_lintegral_ofReal hupos (Eventually.of_forall fun x ↦
      le_max_right (u x) (0 : ℝ)),
    ← ofReal_integral_eq_lintegral_ofReal huneg (Eventually.of_forall fun x ↦
      le_max_right (-u x) (0 : ℝ)),
    ENNReal.toReal_ofReal hp_nn, EReal.coe_ennreal_ofReal, max_eq_left hn_nn, ← EReal.coe_sub]
  congr 1; rw [← integral_sub hupos huneg, expectLogBet_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ max_zero_sub_max_neg (u x))

/-- At `lam = 1`, if `Q` assigns nonzero mass to `0`, `erealExpectLogBet Q m 1 = ⊥`. -/
theorem erealExpectLogBet_one_of_measure_zero_ne_zero {Q : Measure (Set.Icc (0 : ℝ) 1)}
    {m : ℝ} (hQ0 : Q ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) ≠ 0) :
    erealExpectLogBet Q m 1 = ⊥ := by
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have htop : (∫⁻ x, if bettingFactor m 1 x ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (max (-Real.log (bettingFactor m 1 x)) 0) ∂Q) = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * Q {z0} := (ENNReal.top_mul hQ0).symm
      _ = ∫⁻ _x in {z0}, (⊤ : ℝ≥0∞) ∂Q := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in {z0}, (if bettingFactor m 1 x ≤ 0 then (⊤ : ℝ≥0∞)
            else ENNReal.ofReal (max (-Real.log (bettingFactor m 1 x)) 0)) ∂Q := by
          refine setLIntegral_mono' (measurableSet_singleton z0) fun x hx ↦ ?_
          rw [mem_singleton_iff.mp hx, bettingFactor_one_right]; simp [z0]
      _ ≤ ∫⁻ x, (if bettingFactor m 1 x ≤ 0 then (⊤ : ℝ≥0∞)
            else ENNReal.ofReal (max (-Real.log (bettingFactor m 1 x)) 0)) ∂Q :=
          setLIntegral_le_lintegral {z0} _
  rw [erealExpectLogBet_def, htop]; rfl

private lemma integrable_posPart_log_div (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure Q]
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ max (Real.log ((x : ℝ) / m)) 0) Q := by
  have hmeas : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ max (Real.log ((x : ℝ) / m)) 0) := by
    fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log (1 / m))
    (Eventually.of_forall fun x ↦ ?_)
  have hpos_m : 0 ≤ Real.log (1 / m) := Real.log_nonneg (one_le_one_div hm.1 hm.2.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ hpos_m
  by_cases hx0 : (x : ℝ) = 0
  · simpa [hx0] using hpos_m
  · exact Real.log_le_log (div_pos (lt_of_le_of_ne x.2.1 (Ne.symm hx0)) hm.1)
      (div_le_div_of_nonneg_right x.2.2 hm.1.le)

/-- At `lam = 1`, if `Q {0} = 0` and `x ↦ log (x / m)` is `Q`-integrable,
`erealExpectLogBet Q m 1` equals `((∫ x, log (x / m) ∂Q : ℝ) : EReal)`. -/
theorem erealExpectLogBet_one_of_integrable (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure Q]
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hQ0 : Q ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) = 0)
    (hint : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log ((x : ℝ) / m)) Q) :
    erealExpectLogBet Q m 1 =
      ((∫ x : Set.Icc (0 : ℝ) 1, Real.log ((x : ℝ) / m) ∂Q : ℝ) : EReal) := by
  let u (x : Set.Icc (0 : ℝ) 1) : ℝ := Real.log ((x : ℝ) / m)
  have hpos_int : Integrable (fun x ↦ max (u x) 0) Q := integrable_posPart_log_div Q hm
  have huneg : Integrable (fun x ↦ max (-u x) 0) Q := hint.neg.pos_part
  have hneg_eq : (∫⁻ x, if bettingFactor m 1 x ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (max (-Real.log (bettingFactor m 1 x)) 0) ∂Q) =
      ∫⁻ x, ENNReal.ofReal (max (-u x) 0) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_coe_pos_of_measure_zero_eq_zero hQ0] with x hx
    rw [bettingFactor_one_right, ite_eq_right (not_le.mpr (div_pos hx hm.1))]
  have hp_nn : 0 ≤ ∫ x, max (u x) 0 ∂Q := integral_nonneg fun x ↦ le_max_right (u x) (0 : ℝ)
  have hn_nn : 0 ≤ ∫ x, max (-u x) 0 ∂Q := integral_nonneg fun x ↦ le_max_right (-u x) (0 : ℝ)
  rw [erealExpectLogBet_def, hneg_eq]
  simp_rw [bettingFactor_one_right]
  change ((∫⁻ x, ENNReal.ofReal (max (u x) 0) ∂Q).toReal : EReal) -
    ((∫⁻ x, ENNReal.ofReal (max (-u x) 0) ∂Q) : EReal) = ((∫ x, u x ∂Q : ℝ) : EReal)
  rw [← ofReal_integral_eq_lintegral_ofReal hpos_int
      (Eventually.of_forall fun x ↦ le_max_right (u x) (0 : ℝ)),
    ← ofReal_integral_eq_lintegral_ofReal huneg
      (Eventually.of_forall fun x ↦ le_max_right (-u x) (0 : ℝ)),
    ENNReal.toReal_ofReal hp_nn, EReal.coe_ennreal_ofReal, max_eq_left hn_nn, ← EReal.coe_sub]
  congr 1; rw [← integral_sub hpos_int huneg]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ max_zero_sub_max_neg (u x))

/-- At `lam = 1`, if `x ↦ log (x / m)` is not `Q`-integrable, `erealExpectLogBet Q m 1 = ⊥`. -/
theorem erealExpectLogBet_one_of_not_integrable (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure Q] {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hnot : ¬ Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log ((x : ℝ) / m)) Q) :
    erealExpectLogBet Q m 1 = ⊥ := by
  by_cases hQ0 : Q ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) = 0
  · let u (x : Set.Icc (0 : ℝ) 1) : ℝ := Real.log ((x : ℝ) / m)
    have hpos_int : Integrable (fun x ↦ max (u x) 0) Q := integrable_posPart_log_div Q hm
    have hneg_eq : (∫⁻ x, if bettingFactor m 1 x ≤ 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (max (-Real.log (bettingFactor m 1 x)) 0) ∂Q) =
        ∫⁻ x, ENNReal.ofReal (max (-u x) 0) ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_coe_pos_of_measure_zero_eq_zero hQ0] with x hx
      rw [bettingFactor_one_right, ite_eq_right (not_le.mpr (div_pos hx hm.1))]
    have htop : (∫⁻ x, ENNReal.ofReal (max (-u x) 0) ∂Q) = ⊤ := by
      by_contra hne
      have hmeas_neg : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ max (-u x) 0) := by
        dsimp [u]; fun_prop
      have hneg_int : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ max (-u x) 0) Q :=
        ⟨hmeas_neg.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ le_max_right _ _)).mpr
            (lt_top_iff_ne_top.mpr hne)⟩
      exact hnot ((hpos_int.sub hneg_int).congr
        (Eventually.of_forall fun x ↦ max_zero_sub_max_neg (u x)))
    rw [erealExpectLogBet_def, hneg_eq, htop]; rfl
  · exact erealExpectLogBet_one_of_measure_zero_ne_zero hQ0

private lemma tendsto_expectLogBet_one_of_integrable (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure Q] {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hQ0 : Q ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) = 0)
    (hint : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log ((x : ℝ) / m)) Q) :
    Tendsto (fun n : ℕ ↦ expectLogBet Q m (1 - 1 / ((n : ℝ) + 2))) atTop
      (𝓝 (∫ x : Set.Icc (0 : ℝ) 1, Real.log ((x : ℝ) / m) ∂Q)) := by
  let lam_seq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hlam_mem (n : ℕ) : lam_seq n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact ⟨by linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩
  have hlam_tendsto : Tendsto lam_seq atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_one_div_nat_add_two
  have hae_pos : ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂Q, 0 < (x : ℝ) :=
    ae_coe_pos_of_measure_zero_eq_zero hQ0
  refine tendsto_integral_of_dominated_convergence
    (fun x : Set.Icc (0 : ℝ) 1 ↦ |Real.log ((x : ℝ) / m)| + Real.log (1 / m))
    (fun n ↦ (integrable_log_bettingFactor Q hm ⟨(hlam_mem n).1.le, (hlam_mem n).2⟩).1)
    (hint.abs.add (integrable_const _)) (fun n ↦ ?_) ?_
  · filter_upwards [hae_pos] with x hx
    rw [Real.norm_eq_abs]
    have hlam := hlam_mem n
    by_cases hxm : m ≤ (x : ℝ)
    · have hge1 : 1 ≤ bettingFactor m (lam_seq n) x := by
        rw [bettingFactor_def]; nlinarith [hlam.1, (one_le_div hm.1).mpr hxm]
      rw [abs_of_nonneg (Real.log_nonneg hge1)]
      linarith [(log_bettingFactor_mem_Icc hm ⟨hlam.1.le, hlam.2⟩ x).2,
        abs_nonneg (Real.log ((x : ℝ) / m))]
    · push Not at hxm
      have h1 : (x : ℝ) / m < 1 := (div_lt_one hm.1).mpr hxm
      have hle1 : bettingFactor m (lam_seq n) x ≤ 1 := by
        rw [bettingFactor_def]; nlinarith [hlam.1]
      have hge_xm : (x : ℝ) / m ≤ bettingFactor m (lam_seq n) x := by
        rw [bettingFactor_def]; nlinarith [hlam.2]
      have hlog_neg : Real.log (bettingFactor m (lam_seq n) x) ≤ 0 :=
        Real.log_nonpos (bettingFactor_pos hm.1 ⟨hlam.1.le, hlam.2⟩ x).le hle1
      have hlog_ge : Real.log ((x : ℝ) / m) ≤ Real.log (bettingFactor m (lam_seq n) x) :=
        Real.log_le_log (div_pos hx hm.1) hge_xm
      rw [abs_of_nonpos hlog_neg, abs_of_nonpos (hlog_ge.trans hlog_neg)]
      linarith [Real.log_nonneg (one_le_one_div hm.1 hm.2.le)]
  · filter_upwards [hae_pos] with x hx
    have hcont : ContinuousAt (fun t : ℝ ↦ Real.log (bettingFactor m t x)) 1 := by
      refine ContinuousAt.log (by simp only [bettingFactor_def]; fun_prop) ?_
      rw [bettingFactor_one_right]; exact (div_pos hx hm.1).ne'
    simpa only [Function.comp_def, bettingFactor_one_right] using hcont.tendsto.comp hlam_tendsto

end VariationalKL

/-! ### 2. Weak duality, Honda–Takemura strong duality, and dense approximation -/

section StrongDuality

/-- Weak duality in `ℝ≥0∞`: for `m ∈ (0, 1)`, `lam ∈ [0, 1)`, and `P ∈ preChangeBoundedMean m`,
`ENNReal.ofReal (expectLogBet Q m lam) ≤ klDiv Q P`. -/
theorem ofReal_expectLogBet_le_klDiv {Q P : Measure (Set.Icc (0 : ℝ) 1)} [IsProbabilityMeasure Q]
    {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ico (0 : ℝ) 1)
    (hP : P ∈ preChangeBoundedMean m) :
    ENNReal.ofReal (expectLogBet Q m lam) ≤ InformationTheory.klDiv Q P := by
  have hP_evar := isEVariable_bettingFactor hm ⟨hlam.1, hlam.2.le⟩ hP
  obtain ⟨hPprob, -⟩ := mem_preChangeBoundedMean_iff.mp hP
  let f (x : Set.Icc (0 : ℝ) 1) : ℝ := Real.log (bettingFactor m lam x)
  have hf_int : Integrable f Q := integrable_log_bettingFactor Q hm hlam
  have hexp_eq : (fun x ↦ Real.exp (f x)) = bettingFactor m lam :=
    funext fun x ↦ Real.exp_log (bettingFactor_pos hm.1 hlam x)
  have hexp_int : Integrable (fun x ↦ Real.exp (f x)) P :=
    hexp_eq ▸ integrable_bettingFactor P m lam
  have hsub_nonpos : ∫ x, (Real.exp (f x) - 1) ∂P ≤ 0 := by
    rw [integral_sub hexp_int (integrable_const 1)]
    simp only [hexp_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [hP_evar.integral_le_one]
  exact (ENNReal.ofReal_le_ofReal (by rw [expectLogBet_def]; linarith)).trans
    (TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hf_int hexp_int)

/-- Weak duality for finite-KL pre-change laws: for `m ∈ (0, 1)`, `lam ∈ [0, 1)`, and
`P ∈ preChangeBoundedMean m` with `klDiv Q P < ⊤`, `expectLogBet Q m lam ≤ (klDiv Q P).toReal`. -/
theorem expectLogBet_le_toReal_klDiv {Q P : Measure (Set.Icc (0 : ℝ) 1)} [IsProbabilityMeasure Q]
    {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ico (0 : ℝ) 1)
    (hP : P ∈ preChangeBoundedMean m) (hfin : InformationTheory.klDiv Q P < ⊤) :
    expectLogBet Q m lam ≤ (InformationTheory.klDiv Q P).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (ofReal_expectLogBet_le_klDiv hm hlam hP)

/-- Weak duality against `klInfBoundedMean`: for `m ∈ (0, 1)`, `Q ∈ postChangeBoundedMean m`, and
`lam ∈ [0, 1)`, `expectLogBet Q m lam ≤ (klInfBoundedMean Q m).toReal`. -/
theorem expectLogBet_le_klInfBoundedMean {Q : Measure (Set.Icc (0 : ℝ) 1)} {m lam : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) :
    expectLogBet Q m lam ≤ (klInfBoundedMean Q m).toReal := by
  have hfin := (klInfBoundedMean_lt_top hm hQ).ne
  obtain ⟨hQprob, -⟩ := mem_postChangeBoundedMean_iff.mp hQ
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
  rw [klInfBoundedMean_def, klInf_def]
  exact le_iInf₂ fun P hP ↦ ofReal_expectLogBet_le_klDiv hm hlam hP

private lemma bddAbove_expectLogBet_Ico (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove (expectLogBet Q m '' Set.Ico (0 : ℝ) 1) := by
  refine ⟨1 / m - 1, ?_⟩; rintro _ ⟨lam, hlam, rfl⟩
  exact (expectLogBet_le_mul_one_div_sub_one Q hm hlam).trans
    (mul_le_of_le_one_left (sub_nonneg.mpr (one_le_one_div hm.1 hm.2.le)) hlam.2.le)

private lemma bddAbove_expectLogBet_Ioo (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) :=
  (bddAbove_expectLogBet_Ico Q hm).mono (image_mono Ioo_subset_Ico_self)

private lemma sSup_expectLogBet_Ioo_nonneg (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ sSup (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) := by
  let lam_seq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hmem (n : ℕ) : lam_seq n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact ⟨by positivity, hdiv_lt⟩
  have hg_tend : Tendsto (fun n ↦ expectLogBet Q m (lam_seq n)) atTop (𝓝 0) := by
    have hc := (hasDerivAt_expectLogBet Q hm (left_mem_Ico.mpr zero_lt_one)).2.continuousAt.tendsto
    rw [expectLogBet_zero] at hc; exact hc.comp tendsto_one_div_nat_add_two
  exact le_of_tendsto' hg_tend fun n ↦
    le_csSup (bddAbove_expectLogBet_Ioo Q hm) ⟨lam_seq n, hmem n, rfl⟩

/-- Equality of the `[0, 1)` and `(0, 1)` suprema of `expectLogBet Q m` for any probability
measure `Q` and `m ∈ (0, 1)`. -/
theorem sSup_expectLogBet_Ico_eq_Ioo (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure Q]
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    sSup (expectLogBet Q m '' Set.Ico (0 : ℝ) 1) =
      sSup (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) := by
  apply le_antisymm
  · refine csSup_le ⟨expectLogBet Q m 0, 0, left_mem_Ico.mpr zero_lt_one, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    rcases eq_or_lt_of_le hlam.1 with rfl | hpos
    · simpa only [expectLogBet_zero] using sSup_expectLogBet_Ioo_nonneg Q hm
    · exact le_csSup (bddAbove_expectLogBet_Ioo Q hm) ⟨lam, ⟨hpos, hlam.2⟩, rfl⟩
  · exact csSup_le_csSup (bddAbove_expectLogBet_Ico Q hm)
      ⟨expectLogBet Q m (1 / 2), 1 / 2, by norm_num, rfl⟩ (image_mono Ioo_subset_Ico_self)

private lemma integrable_and_integral_inv_bettingFactor (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (bettingFactor m lam x)⁻¹) Q ∧
      ∫ x : Set.Icc (0 : ℝ) 1, (bettingFactor m lam x)⁻¹ ∂Q =
        1 - lam * ∫ x : Set.Icc (0 : ℝ) 1, ((x : ℝ) / m - 1) / bettingFactor m lam x ∂Q := by
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (bettingFactor m lam x)⁻¹) :=
    (continuous_bettingFactor m lam).inv₀ fun x ↦
      (bettingFactor_pos hm.1 ⟨hlam.1.le, hlam.2⟩ x).ne'
  have hint_inv : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (bettingFactor m lam x)⁻¹) Q :=
    Integrable.of_bound hcont.aestronglyMeasurable ((1 - lam)⁻¹) (Eventually.of_forall fun x ↦ by
      have hB := one_sub_le_bettingFactor hm.1 hlam.1.le x
      have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (h1lam.trans_le hB))]
      exact inv_anti₀ h1lam hB)
  refine ⟨hint_inv, ?_⟩
  have hident : (fun x : Set.Icc (0 : ℝ) 1 ↦ (bettingFactor m lam x)⁻¹) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ 1 - lam * (((x : ℝ) / m - 1) / bettingFactor m lam x) := by
    ext x; have hB := (bettingFactor_pos hm.1 ⟨hlam.1.le, hlam.2⟩ x).ne'
    rw [bettingFactor_def] at hB ⊢; field_simp [hB]; ring
  have hint_g' := (hasDerivAt_expectLogBet Q hm ⟨hlam.1.le, hlam.2⟩).1
  rw [hident, integral_sub (integrable_const 1) (hint_g'.const_mul lam), integral_const,
    integral_const_mul, probReal_univ, smul_eq_mul, one_mul]

/-- Primal subprobability density bound: if `p > 0` satisfies `∫ p ∂Q ≤ 1` and
`∫ p(x) * x ∂Q ≤ m`, then `(klInfBoundedMean Q m).toReal ≤ ∫ -log p ∂Q`. -/
private lemma klInfBoundedMean_toReal_le_integral_neg_log {Q : Measure (Set.Icc (0 : ℝ) 1)}
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m)
    {p : Set.Icc (0 : ℝ) 1 → ℝ} (hp_meas : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p Q) (hp_le_one : ∫ x, p x ∂Q ≤ 1)
    (hmean : ∫ x : Set.Icc (0 : ℝ) 1, p x * (x : ℝ) ∂Q ≤ m)
    (hlog : Integrable (fun x ↦ -Real.log (p x)) Q) :
    (klInfBoundedMean Q m).toReal ≤ ∫ x, -Real.log (p x) ∂Q := by
  have hQ_mem := hQ
  obtain ⟨hQprob, -⟩ := mem_postChangeBoundedMean_iff.mp hQ
  have hxp_int : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ p x * (x : ℝ)) Q :=
    hp_int.mono' (hp_meas.mul continuous_subtype_val.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp_pos x).le x.2.1)]
        exact mul_le_of_le_one_right (hp_pos x).le x.2.2)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := 1 - Real.exp (-min ε 1)
  have hδ_pos : 0 < δ :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (lt_min hε zero_lt_one)))
  have h1δ_eq : 1 - δ = Real.exp (-min ε 1) := by dsimp [δ]; ring
  have h1δ_pos : 0 < 1 - δ := h1δ_eq ▸ Real.exp_pos _
  let s_δ : ℝ := 1 - (1 - δ) * ∫ x, p x ∂Q
  have hs_δ_nn : 0 ≤ s_δ := by linarith [mul_le_mul_of_nonneg_left hp_le_one h1δ_pos.le]
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let P_δ : Measure (Set.Icc (0 : ℝ) 1) :=
    Q.withDensity (fun x ↦ ENNReal.ofReal ((1 - δ) * p x)) +
      ENNReal.ofReal s_δ • Measure.dirac z0
  have hP_δ_prob : IsProbabilityMeasure P_δ := by
    refine ⟨?_⟩
    have hp_δ_nn : 0 ≤ ∫ x, (1 - δ) * p x ∂Q :=
      integral_nonneg fun x ↦ mul_nonneg h1δ_pos.le (hp_pos x).le
    rw [add_apply, smul_apply, smul_eq_mul, measure_univ (μ := Measure.dirac z0), mul_one,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hp_int.const_mul (1 - δ))
        (Eventually.of_forall fun x ↦ mul_nonneg h1δ_pos.le (hp_pos x).le),
      ← ENNReal.ofReal_add hp_δ_nn hs_δ_nn, integral_const_mul]
    simp [s_δ]
  have hP_δ_mem : P_δ ∈ preChangeBoundedMean m := by
    refine mem_preChangeBoundedMean_iff.mpr ⟨hP_δ_prob, ?_⟩
    have hwd_fin : IsFiniteMeasure (Q.withDensity fun x ↦ ENNReal.ofReal ((1 - δ) * p x)) :=
      ⟨(Measure.le_add_right le_rfl Set.univ).trans_lt (measure_lt_top P_δ Set.univ)⟩
    have hsmul_fin := isFiniteMeasure_ofReal_smul (Measure.dirac z0) s_δ
    rw [unitMean_def, integral_add_measure (integrable_coe_unitInterval _)
      (integrable_coe_unitInterval _),
      integral_withDensity_eq_integral_toReal_smul (hp_meas.const_mul _).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_smul_measure, integral_dirac, smul_eq_mul]
    simp only [z0, mul_zero, add_zero]
    have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦
        (ENNReal.ofReal ((1 - δ) * p x)).toReal • (x : ℝ)) =
        fun x ↦ (1 - δ) * (p x * (x : ℝ)) := funext fun x ↦ by
      rw [ENNReal.toReal_ofReal (mul_nonneg h1δ_pos.le (hp_pos x).le), smul_eq_mul, mul_assoc]
    rw [heq, integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left hmean h1δ_pos.le, hm.1]
  have hneg_eq : (fun x : Set.Icc (0 : ℝ) 1 ↦ -Real.log ((1 - δ) * p x)) =
      fun x ↦ -Real.log (p x) - Real.log (1 - δ) := funext fun x ↦ by
    rw [Real.log_mul h1δ_pos.ne' (hp_pos x).ne']; ring
  have hkl : klInfBoundedMean Q m ≤ ENNReal.ofReal ((∫ x, -Real.log (p x) ∂Q) + ε) := by
    calc klInfBoundedMean Q m ≤ InformationTheory.klDiv Q P_δ := klInfBoundedMean_le_klDiv hP_δ_mem
      _ ≤ ENNReal.ofReal (∫ x, -Real.log ((1 - δ) * p x) ∂Q) :=
          klDiv_le_ofReal_integral_neg_log_of_withDensity_le (hp_meas.const_mul (1 - δ))
            (Eventually.of_forall fun x ↦ mul_pos h1δ_pos (hp_pos x))
            (hneg_eq ▸ hlog.sub (integrable_const _)) (Measure.le_add_right le_rfl)
      _ = ENNReal.ofReal ((∫ x, -Real.log (p x) ∂Q) - Real.log (1 - δ)) := by
          congr 1; rw [hneg_eq, integral_sub hlog (integrable_const _),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ENNReal.ofReal ((∫ x, -Real.log (p x) ∂Q) + ε) := ENNReal.ofReal_le_ofReal <| by
          have hlog1δ : -Real.log (1 - δ) = min ε 1 := by rw [h1δ_eq, Real.log_exp, neg_neg]
          linarith [min_le_left ε 1]
  have hr_pos : 0 < (∫ x, -Real.log (p x) ∂Q) + ε :=
    ENNReal.ofReal_pos.mp ((klInfBoundedMean_pos hQ_mem).trans_le hkl)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
  rwa [ENNReal.toReal_ofReal hr_pos.le] at htr

private lemma klInfBoundedMean_toReal_le_sSup_of_inv_le_one {Q : Measure (Set.Icc (0 : ℝ) 1)}
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m)
    (hinv_le_one : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x : Set.Icc (0 : ℝ) 1, (bettingFactor m lam x)⁻¹ ∂Q ≤ 1) :
    (klInfBoundedMean Q m).toReal ≤ sSup (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) := by
  have hQ_mem := hQ
  obtain ⟨hQprob, -⟩ := mem_postChangeBoundedMean_iff.mp hQ
  have hbdd : BddAbove (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) := bddAbove_expectLogBet_Ioo Q hm
  let lam_seq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hlam_mem (n : ℕ) : lam_seq n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact ⟨by linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hQ0 : Q ({z0} : Set (Set.Icc (0 : ℝ) 1)) = 0 := by
    have hbound_n : ∀ n : ℕ, ((n : ℝ) + 2) * Q.real {z0} ≤ 1 := fun n ↦ by
      have hlam := hlam_mem n
      have hint_n := (integrable_and_integral_inv_bettingFactor Q hm hlam).1
      calc ((n : ℝ) + 2) * Q.real {z0} = ∫ _x in {z0}, ((n : ℝ) + 2) ∂Q := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ = ∫ x in {z0}, (bettingFactor m (lam_seq n) x)⁻¹ ∂Q :=
            setIntegral_congr_fun (measurableSet_singleton z0) fun x hx ↦ by
              rw [mem_singleton_iff.mp hx, bettingFactor_eq_one_sub_add]; simp [z0, lam_seq]
        _ ≤ ∫ x, (bettingFactor m (lam_seq n) x)⁻¹ ∂Q :=
            setIntegral_le_integral hint_n (Eventually.of_forall fun x ↦
              inv_nonneg.mpr (bettingFactor_pos hm.1 ⟨hlam.1.le, hlam.2⟩ x).le)
        _ ≤ 1 := hinv_le_one (lam_seq n) hlam
    have hQr0 : Q.real {z0} = 0 := by
      by_contra hne0
      have hpos : 0 < Q.real {z0} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne0)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / Q.real {z0})
      have hn' : 1 / Q.real {z0} < (n : ℝ) + 2 := by linarith
      linarith [hbound_n n, (div_lt_iff₀ hpos).mp hn']
    exact ((ENNReal.toReal_eq_zero_iff _).mp hQr0).resolve_right (measure_ne_top Q _)
  have hae_pos : ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂Q, 0 < (x : ℝ) :=
    ae_coe_pos_of_measure_zero_eq_zero hQ0
  let p (x : Set.Icc (0 : ℝ) 1) : ℝ := if (x : ℝ) = 0 then 1 else m / (x : ℝ)
  have hp_meas : Measurable p :=
    Measurable.ite (measurableSet_eq_fun continuous_subtype_val.measurable measurable_const)
      measurable_const (measurable_const.div continuous_subtype_val.measurable)
  have hp_pos : ∀ x, 0 < p x := fun x ↦ by
    dsimp [p]; split_ifs with hx0
    · exact zero_lt_one
    · exact div_pos hm.1 (lt_of_le_of_ne x.2.1 (Ne.symm hx0))
  have hp_lint_le : (∫⁻ x, ENNReal.ofReal (p x) ∂Q) ≤ 1 := by
    have hlam_tend : Tendsto lam_seq atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_one_div_nat_add_two
    have hae_liminf : ∀ᵐ x ∂Q, ENNReal.ofReal (p x) =
        liminf (fun n ↦ ENNReal.ofReal ((bettingFactor m (lam_seq n) x)⁻¹)) atTop := by
      filter_upwards [hae_pos] with x hx
      have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal ((bettingFactor m t x)⁻¹)) 1 :=
        ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.inv₀
          (by simp only [bettingFactor_def]; fun_prop)
          (by rw [bettingFactor_one_right]; exact (div_pos hx hm.1).ne'))
      have ht := hcont.tendsto.comp hlam_tend
      rw [Function.comp_def, bettingFactor_one_right, inv_div] at ht
      rw [show p x = m / (x : ℝ) from ite_eq_right hx.ne']; exact ht.liminf_eq.symm
    calc ∫⁻ x, ENNReal.ofReal (p x) ∂Q
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal ((bettingFactor m (lam_seq n) x)⁻¹)) atTop ∂Q :=
          lintegral_congr_ae hae_liminf
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal ((bettingFactor m (lam_seq n) x)⁻¹) ∂Q) atTop :=
          lintegral_liminf_le fun n ↦ (measurable_bettingFactor m (lam_seq n)).inv.ennreal_ofReal
      _ ≤ 1 := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
          have hlam := hlam_mem n
          rw [← ofReal_integral_eq_lintegral_ofReal
            (integrable_and_integral_inv_bettingFactor Q hm hlam).1
            (Eventually.of_forall fun x ↦
              inv_nonneg.mpr (bettingFactor_pos hm.1 ⟨hlam.1.le, hlam.2⟩ x).le)]
          exact ENNReal.ofReal_le_one.mpr (hinv_le_one (lam_seq n) hlam)
  have hp_int : Integrable p Q :=
    ⟨hp_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (hp_pos x).le)).mpr
        (hp_lint_le.trans_lt ENNReal.one_lt_top)⟩
  have hp_int_le : ∫ x, p x ∂Q ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hp_lint_le
    rwa [← ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall fun x ↦ (hp_pos x).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (hp_pos x).le), ENNReal.toReal_one] at h
  have hlog_int : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log ((x : ℝ) / m)) Q := by
    have hm_log : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log ((x : ℝ) / m)) := by fun_prop
    refine (hp_int.add (integrable_const (Real.log (1 / m)))).mono' hm_log.aestronglyMeasurable ?_
    filter_upwards [hae_pos] with x hx
    rw [Real.norm_eq_abs, Pi.add_apply, show p x = m / (x : ℝ) from ite_eq_right hx.ne']
    by_cases hxm : m ≤ (x : ℝ)
    · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hm.1).mpr hxm))]
      linarith [Real.log_le_log (div_pos hx hm.1) (div_le_div_of_nonneg_right x.2.2 hm.1.le),
        div_pos hm.1 hx]
    · push Not at hxm
      rw [abs_of_nonpos (Real.log_nonpos (div_pos hx hm.1).le ((div_lt_one hm.1).mpr hxm).le),
        ← Real.log_inv, inv_div]
      linarith [Real.log_le_sub_one_of_pos (div_pos hm.1 hx),
        Real.log_nonneg (one_le_one_div hm.1 hm.2.le)]
  have hneg_ae : (fun x : Set.Icc (0 : ℝ) 1 ↦ -Real.log (p x)) =ᵐ[Q]
      fun x ↦ Real.log ((x : ℝ) / m) := by
    filter_upwards [hae_pos] with x hx
    rw [show p x = m / (x : ℝ) from ite_eq_right hx.ne', ← Real.log_inv, inv_div]
  have hmean_le : ∫ x : Set.Icc (0 : ℝ) 1, p x * (x : ℝ) ∂Q ≤ m := by
    have hpt : ∀ x : Set.Icc (0 : ℝ) 1, p x * (x : ℝ) ≤ m := fun x ↦ by
      dsimp [p]; split_ifs with hx0 <;> [rw [hx0, mul_zero]; exact (div_mul_cancel₀ m hx0).le]
      exact hm.1.le
    have hxp_int : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ p x * (x : ℝ)) Q :=
      Integrable.of_bound (hp_meas.mul continuous_subtype_val.measurable).aestronglyMeasurable m
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp_pos x).le x.2.1)]; exact hpt x)
    exact (integral_mono hxp_int (integrable_const m) hpt).trans_eq (by simp)
  exact (klInfBoundedMean_toReal_le_integral_neg_log hm hQ_mem hp_meas hp_pos hp_int hp_int_le
    hmean_le (hlog_int.congr hneg_ae.symm)).trans <| (integral_congr_ae hneg_ae).trans_le <|
      le_of_tendsto' (tendsto_expectLogBet_one_of_integrable Q hm hQ0 hlog_int) fun n ↦
        le_csSup hbdd ⟨lam_seq n, hlam_mem n, rfl⟩

/-- **Honda–Takemura variational identity on `(0, 1)`**: for `m ∈ (0, 1)` and
`Q ∈ postChangeBoundedMean m`,
`(klInfBoundedMean Q m).toReal = sSup (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1)`. -/
theorem klInfBoundedMean_toReal_eq_sSup_Ioo {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m) :
    (klInfBoundedMean Q m).toReal = sSup (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) := by
  have hQ_mem := hQ
  obtain ⟨hQprob, hQmean⟩ := mem_postChangeBoundedMean_iff.mp hQ
  apply le_antisymm
  · let g' (lam : ℝ) : ℝ :=
      ∫ x : Set.Icc (0 : ℝ) 1, ((x : ℝ) / m - 1) / bettingFactor m lam x ∂Q
    by_cases hA : ∃ lam0 ∈ Set.Ioo (0 : ℝ) 1, g' lam0 = 0
    · obtain ⟨lam0, hlam0, hg'0⟩ := hA
      let p (x : Set.Icc (0 : ℝ) 1) : ℝ := (bettingFactor m lam0 x)⁻¹
      obtain ⟨hp_int, hp_val⟩ := integrable_and_integral_inv_bettingFactor Q hm hlam0
      dsimp [g'] at hg'0; rw [hg'0, mul_zero, sub_zero] at hp_val
      have hmean : ∫ x : Set.Icc (0 : ℝ) 1, p x * (x : ℝ) ∂Q ≤ m := by
        have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ p x * (x : ℝ)) = fun x ↦
            m * p x + m * (((x : ℝ) / m - 1) / bettingFactor m lam0 x) := funext fun x ↦ by
          have hB := (bettingFactor_pos hm.1 ⟨hlam0.1.le, hlam0.2⟩ x).ne'
          dsimp [p]; field_simp [hm.1.ne', hB]; ring
        have hint_g' := (hasDerivAt_expectLogBet Q hm ⟨hlam0.1.le, hlam0.2⟩).1
        rw [heq, integral_add (hp_int.const_mul m) (hint_g'.const_mul m),
          integral_const_mul, integral_const_mul, hp_val, hg'0]; linarith
      have hneg_log : (fun x ↦ -Real.log (p x)) = fun x ↦ Real.log (bettingFactor m lam0 x) :=
        funext fun _ ↦ by simp [p]
      refine (klInfBoundedMean_toReal_le_integral_neg_log (p := p) hm hQ_mem
        (measurable_bettingFactor m lam0).inv
        (fun x ↦ inv_pos.mpr (bettingFactor_pos hm.1 ⟨hlam0.1.le, hlam0.2⟩ x))
        hp_int hp_val.le hmean
        (hneg_log ▸ integrable_log_bettingFactor Q hm ⟨hlam0.1.le, hlam0.2⟩)).trans ?_
      rw [hneg_log, ← expectLogBet_def]
      exact le_csSup (bddAbove_expectLogBet_Ioo Q hm) ⟨lam0, hlam0, rfl⟩
    · push Not at hA
      have hg'_zero : 0 < g' 0 := by
        have hdiv : (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) / m - 1) =
            fun x : Set.Icc (0 : ℝ) 1 ↦ (1 / m) * (x : ℝ) - 1 := funext fun _ ↦ by ring
        have heq : g' 0 = unitMean Q / m - 1 := by
          simp only [g', bettingFactor_zero_right, div_one]
          rw [hdiv, integral_sub ((integrable_coe_unitInterval Q).const_mul (1 / m))
            (integrable_const 1), integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
            one_mul, ← unitMean_def]; ring
        rw [heq]; exact sub_pos.mpr ((one_lt_div hm.1).mpr hQmean)
      refine klInfBoundedMean_toReal_le_sSup_of_inv_le_one hm hQ_mem fun lam hlam ↦ ?_
      have hg'_pos : 0 < g' lam := by
        by_contra hle; push Not at hle
        have hlt : g' lam < 0 := lt_of_le_of_ne hle (hA lam hlam)
        have hd : ∀ t ∈ Set.Icc 0 lam,
            HasDerivWithinAt (expectLogBet Q m) (g' t) (Set.Icc 0 lam) t :=
          fun t ht ↦ (hasDerivAt_expectLogBet Q hm ⟨ht.1, ht.2.trans_lt hlam.2⟩).2.hasDerivWithinAt
        obtain ⟨c, hc, hc0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hlam.1.le hd hg'_zero hlt
        exact hA c ⟨hc.1, hc.2.trans hlam.2⟩ hc0
      rw [(integrable_and_integral_inv_bettingFactor Q hm hlam).2]; nlinarith [hlam.1, hg'_pos]
  · refine csSup_le ⟨expectLogBet Q m (1 / 2), 1 / 2, by norm_num, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact expectLogBet_le_klInfBoundedMean hm hQ_mem ⟨hlam.1.le, hlam.2⟩

/-- **Honda–Takemura variational identity on `[0, 1)`**: for `m ∈ (0, 1)` and
`Q ∈ postChangeBoundedMean m`,
`(klInfBoundedMean Q m).toReal = sSup (expectLogBet Q m '' Set.Ico (0 : ℝ) 1)`. -/
theorem klInfBoundedMean_toReal_eq_sSup_Ico {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m) :
    (klInfBoundedMean Q m).toReal = sSup (expectLogBet Q m '' Set.Ico (0 : ℝ) 1) := by
  have hQ_mem := hQ
  obtain ⟨hQprob, -⟩ := mem_postChangeBoundedMean_iff.mp hQ
  rw [sSup_expectLogBet_Ico_eq_Ioo Q hm, klInfBoundedMean_toReal_eq_sSup_Ioo hm hQ_mem]

/-- Extended-real supremum identity over `[0, 1]` for any probability measure `Q` and
`m ∈ (0, 1)`. -/
theorem iSup_erealExpectLogBet_Icc_eq_coe_sSup_Ioo (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    (⨆ lam ∈ Set.Icc (0 : ℝ) 1, erealExpectLogBet Q m lam) =
      ((sSup (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) : ℝ) : EReal) := by
  have hbdd : BddAbove (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) := bddAbove_expectLogBet_Ioo Q hm
  apply le_antisymm
  · refine iSup₂_le fun lam hlam ↦ ?_
    rcases eq_or_lt_of_le hlam.2 with rfl | hlt1
    · by_cases hQ0 : Q ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) = 0
      · by_cases hint : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log ((x : ℝ) / m)) Q
        · rw [erealExpectLogBet_one_of_integrable Q hm hQ0 hint, EReal.coe_le_coe_iff]
          refine le_of_tendsto' (tendsto_expectLogBet_one_of_integrable Q hm hQ0 hint) fun n ↦ ?_
          have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
          exact le_csSup hbdd ⟨1 - 1 / ((n : ℝ) + 2),
            ⟨by linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩, rfl⟩
        · rw [erealExpectLogBet_one_of_not_integrable Q hm hint]; exact bot_le
      · rw [erealExpectLogBet_one_of_measure_zero_ne_zero hQ0]; exact bot_le
    · rw [erealExpectLogBet_eq_coe Q hm ⟨hlam.1, hlt1⟩, EReal.coe_le_coe_iff,
        ← sSup_expectLogBet_Ico_eq_Ioo Q hm]
      exact le_csSup (bddAbove_expectLogBet_Ico Q hm) ⟨lam, ⟨hlam.1, hlt1⟩, rfl⟩
  · have hle_M : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        (expectLogBet Q m lam : EReal) ≤ ⨆ t ∈ Set.Icc (0 : ℝ) 1, erealExpectLogBet Q m t := by
      intro lam hlam; rw [← erealExpectLogBet_eq_coe Q hm ⟨hlam.1.le, hlam.2⟩]
      exact le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) ↦ erealExpectLogBet Q m t)
        lam ⟨hlam.1.le, hlam.2.le⟩
    induction hM : (⨆ t ∈ Set.Icc (0 : ℝ) 1, erealExpectLogBet Q m t) using EReal.rec with
    | bot =>
      have hb := hle_M (1 / 2) (by norm_num); rw [hM] at hb
      exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp hb))
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      refine csSup_le ⟨expectLogBet Q m (1 / 2), 1 / 2, by norm_num, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      have hr := hle_M lam hlam; rwa [hM, EReal.coe_le_coe_iff] at hr

/-- **Honda–Takemura variational identity on `[0, 1]`**: for `m ∈ (0, 1)` and
`Q ∈ postChangeBoundedMean m`,
`((klInfBoundedMean Q m).toReal : EReal) = ⨆ lam ∈ Set.Icc (0 : ℝ) 1, erealExpectLogBet Q m lam`. -/
theorem ereal_klInfBoundedMean_eq_iSup_Icc {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m) :
    ((klInfBoundedMean Q m).toReal : EReal) =
      ⨆ lam ∈ Set.Icc (0 : ℝ) 1, erealExpectLogBet Q m lam := by
  have hQ_mem := hQ
  obtain ⟨hQprob, -⟩ := mem_postChangeBoundedMean_iff.mp hQ
  rw [iSup_erealExpectLogBet_Icc_eq_coe_sSup_Ioo Q hm,
    klInfBoundedMean_toReal_eq_sSup_Ioo hm hQ_mem]

end StrongDuality

/-! ### 3. Dense-subset betting fraction approximation -/

section DenseApproximation

/-- Equivalence between `(0, 1) ⊆ closure Λ` in `ℝ` and topological density of the pullback of `Λ`
inside `Set.Ioo (0 : ℝ) 1`. -/
theorem subset_closure_Ioo_iff_dense {Λ : Set ℝ} :
    Set.Ioo (0 : ℝ) 1 ⊆ closure Λ ↔
      Dense ((Subtype.val ⁻¹' Λ : Set (Set.Ioo (0 : ℝ) 1))) := by
  rw [dense_iff_inter_open]
  refine ⟨fun hsub U hU ⟨x, hxU⟩ ↦ ?_, fun hdense x hxIoo ↦ ?_⟩
  · obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨y, ⟨hyV, hyIoo⟩, hyΛ⟩ := mem_closure_iff.mp (hsub x.2) (V ∩ Set.Ioo (0 : ℝ) 1)
      (hVopen.inter isOpen_Ioo) ⟨hxU, x.2⟩
    exact ⟨⟨y, hyIoo⟩, hyV, hyΛ⟩
  · rw [mem_closure_iff]; intro V hV hxV
    obtain ⟨y, hyV, hyΛ⟩ := hdense (Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val)
      ⟨⟨x, hxIoo⟩, hxV⟩
    exact ⟨(y : ℝ), hyV, hyΛ⟩

/-- Every open subinterval `(a, b) ⊆ (0, 1)` meets any `Λ ⊆ ℝ` satisfying
`Set.Ioo (0 : ℝ) 1 ⊆ closure Λ`. -/
theorem exists_mem_Ioo_of_subset_closure {Λ : Set ℝ} (hΛ : Set.Ioo (0 : ℝ) 1 ⊆ closure Λ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ lam ∈ Λ, a < lam ∧ lam < b := by
  obtain ⟨lam, hlam_ab, hlamΛ⟩ := mem_closure_iff.mp
    (hΛ (show (a + b) / 2 ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩))
    (Set.Ioo a b) isOpen_Ioo ⟨by linarith, by linarith⟩
  exact ⟨lam, hlamΛ, hlam_ab.1, hlam_ab.2⟩

/-- **Dense-subset additive approximation of `klInfBoundedMean`**: when
`Set.Ioo (0 : ℝ) 1 ⊆ closure Λ`, for any `m ∈ (0, 1)`, `Q ∈ postChangeBoundedMean m`, and `η > 0`,
there exists `lam ∈ Λ ∩ Set.Ioo (0 : ℝ) 1` with
`(klInfBoundedMean Q m).toReal - η ≤ expectLogBet Q m lam`. -/
theorem exists_dense_betting_fraction {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ} {Λ : Set ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m)
    (hΛ : Set.Ioo (0 : ℝ) 1 ⊆ closure Λ) {η : ℝ} (hη : 0 < η) :
    ∃ lam ∈ Λ ∩ Set.Ioo (0 : ℝ) 1,
      (klInfBoundedMean Q m).toReal - η ≤ expectLogBet Q m lam := by
  have hQ_mem := hQ
  obtain ⟨hQprob, -⟩ := mem_postChangeBoundedMean_iff.mp hQ
  have hlt : (klInfBoundedMean Q m).toReal - η / 2 <
      sSup (expectLogBet Q m '' Set.Ioo (0 : ℝ) 1) := by
    rw [← klInfBoundedMean_toReal_eq_sSup_Ioo hm hQ_mem]; linarith
  obtain ⟨_, ⟨lam₀, hlam₀, rfl⟩, hgt⟩ :=
    (lt_csSup_iff (bddAbove_expectLogBet_Ioo Q hm)
      ⟨expectLogBet Q m (1 / 2), 1 / 2, by norm_num, rfl⟩).mp hlt
  have hcont := (hasDerivAt_expectLogBet Q hm ⟨hlam₀.1.le, hlam₀.2⟩).2.continuousAt
  have hev : {lam : ℝ | lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      (klInfBoundedMean Q m).toReal - η < expectLogBet Q m lam} ∈ 𝓝 lam₀ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hlam₀) (hcont.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨U, hU_sub, hU_open, hlam₀_U⟩ := mem_nhds_iff.mp hev
  obtain ⟨lam, hlamU, hlamΛ⟩ := mem_closure_iff.mp (hΛ hlam₀) U hU_open hlam₀_U
  exact ⟨lam, ⟨hlamΛ, (hU_sub hlamU).1⟩, (hU_sub hlamU).2.le⟩

/-- Subtype-density variant of `exists_dense_betting_fraction` when `Subtype.val ⁻¹' Λ` is dense in
`Set.Ioo (0 : ℝ) 1`. -/
theorem exists_dense_betting_fraction_of_dense {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    {Λ : Set ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m)
    (hΛ : Dense ((Subtype.val ⁻¹' Λ : Set (Set.Ioo (0 : ℝ) 1)))) {η : ℝ} (hη : 0 < η) :
    ∃ lam ∈ Λ ∩ Set.Ioo (0 : ℝ) 1,
      (klInfBoundedMean Q m).toReal - η ≤ expectLogBet Q m lam :=
  exists_dense_betting_fraction hm hQ (subset_closure_Ioo_iff_dense.mpr hΛ) hη

/-- For `m ∈ (0, 1)`, `Q ∈ postChangeBoundedMean m`, and `0 < ε`, there exists `lam ∈ (0, 1)` with
`(1 - ε) * (klInfBoundedMean Q m).toReal ≤ expectLogBet Q m lam`. -/
theorem exists_mul_le_expectLogBet {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      (1 - ε) * (klInfBoundedMean Q m).toReal ≤ expectLogBet Q m lam := by
  obtain ⟨lam, ⟨-, hlam⟩, hle⟩ := exists_dense_betting_fraction (Λ := Set.univ) hm hQ
    (by simp) (mul_pos hε (klInfBoundedMean_toReal_pos hm hQ))
  exact ⟨lam, hlam, by linarith [show (1 - ε) * (klInfBoundedMean Q m).toReal =
    (klInfBoundedMean Q m).toReal - ε * (klInfBoundedMean Q m).toReal by ring]⟩

/-- **Dense-subset multiplicative approximation of `klInfBoundedMean`**: when
`Set.Ioo (0 : ℝ) 1 ⊆ closure Λ`, for `m ∈ (0, 1)`, `Q ∈ postChangeBoundedMean m`, and `0 < ε`,
there exists `lam ∈ Λ ∩ (0, 1)` attaining `(1 - ε) * (klInfBoundedMean Q m).toReal`. -/
theorem exists_mul_le_expectLogBet_of_dense {Q : Measure (Set.Icc (0 : ℝ) 1)} {m : ℝ} {Λ : Set ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ postChangeBoundedMean m)
    (hΛ : Set.Ioo (0 : ℝ) 1 ⊆ closure Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam ∈ Λ ∩ Set.Ioo (0 : ℝ) 1,
      (1 - ε) * (klInfBoundedMean Q m).toReal ≤ expectLogBet Q m lam := by
  obtain ⟨lam, hlam, hle⟩ := exists_dense_betting_fraction hm hQ hΛ
    (mul_pos hε (klInfBoundedMean_toReal_pos hm hQ))
  exact ⟨lam, hlam, by linarith [show (1 - ε) * (klInfBoundedMean Q m).toReal =
    (klInfBoundedMean Q m).toReal - ε * (klInfBoundedMean Q m).toReal by ring]⟩

end DenseApproximation

end Papers.arxiv_2602_05272
