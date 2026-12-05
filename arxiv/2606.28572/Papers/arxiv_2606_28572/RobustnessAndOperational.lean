module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rodrigo Mendoza-Smith, "Geometric Measurements of the Axiom of Choice in Neural Proof
Embeddings", arXiv:2606.28572 (v1), https://arxiv.org/abs/2606.28572v1. Original paper copyright
(c) 2026 Rodrigo Mendoza-Smith, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.SphericalSlicedWasserstein
public import PaperLib.Statistics.GoodnessOfFit.McNemar
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2606_28572.MixtureLaw

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Distributional Optimal Transport, Controls, Operational Contingency, and Wilson/McNemar Tests

Formalizes the distributional optimal transport bounds, within-file and
within-author fixed-effects demeaning controls, $2 \times 2$
operational odds ratio, gap compression, Wilson $95\%$ score confidence intervals, exact McNemar
discordant tests, and logistic failure link
from Rodrigo Mendoza-Smith, *Geometric Measurements of the Axiom of Choice in Neural Proof
Embeddings* (`arXiv:2606.28572v1`).

## Main declarations

- `Papers.arxiv_2606_28572.sphericalSlicedWassersteinEDist_depthMixture_le`: Cramér–Wold
  metric separation and linear `p = 1` upper bound `SSW₁(Q_d, P) ≤ λ · SSW₁(R, P)` under the
  depth mixture `Q_d = (1 - λ) P + λ R`.
- `Papers.arxiv_2606_28572.withinGroupDemean_add_groupOffset`,
  `Papers.arxiv_2606_28572.fixedEffectsSlope_add_groupOffset`,
  `Papers.arxiv_2606_28572.fixedEffectsResidual_add_groupOffset`,
  `Papers.arxiv_2606_28572.fixedEffectsRSS_le_olsRSS_control`: exact invariance of
  within-file / within-author demeaning and fixed-effects slope/residuals under arbitrary
  per-group intercepts, together with RSS reduction over pooled OLS.
- `Papers.arxiv_2606_28572.contingencyOddsRatio`,
  `Papers.arxiv_2606_28572.gapCompressionRatio`,
  `Papers.arxiv_2606_28572.contingencyOddsRatio_gt_one_of_rate_gt`: exact $2 \times 2$ Fisher
  odds ratio `(a d) / (b c)` (`> 1` iff constructive solve rate exceeds classical solve rate) and
  odds-ratio gap compression factor.
- `Papers.arxiv_2606_28572.wilsonCenter`, `Papers.arxiv_2606_28572.wilsonHalfWidth`,
  `Papers.arxiv_2606_28572.wilsonLower`, `Papers.arxiv_2606_28572.wilsonUpper`,
  `Papers.arxiv_2606_28572.wilson_bounds_unit_interval`: Wilson score confidence interval with
  proofs that `0 ≤ wilsonLower ≤ k / n ≤ wilsonUpper ≤ 1` for all `0 ≤ k ≤ n`, `0 < n`, `0 ≤ z`.
- `Papers.arxiv_2606_28572.classicalPrefixMcNemarNull_eq_one`,
  `Papers.arxiv_2606_28572.logisticFailureProb`,
  `Papers.arxiv_2606_28572.logisticFailureProb_strictMono_anomaly`: exact McNemar $p = 1$ null
  for zero-discordant ablations (`Statistics.exactMcNemarPValue`), logistic regression failure
  link (`Real.sigmoid`), and concrete `251`-theorem contingency witness.

## Source correspondence

- Section 4 & Appendix C.5:
  `sphericalSlicedWassersteinEDist_depthMixture_le`,
  `sphericalSlicedWassersteinEDist_depthMixture_eq_zero_iff`.
- Section 4 & Appendix C.6:
  `withinGroupDemean_add_groupOffset`, `fixedEffectsSlope_add_groupOffset`,
  `fixedEffectsResidual_add_groupOffset`, `fixedEffectsRSS_le_olsRSS_control`.
- Section 5 & Appendix G:
  `contingencyOddsRatio`, `gapCompressionRatio`, `contingencyOddsRatio_gt_one_of_rate_gt`,
  `wilsonLower`, `wilsonUpper`, `wilson_bounds_unit_interval`, `classicalPrefixMcNemarNull_eq_one`,
  `logisticFailureProb`, `exists_operational_251_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Statistics
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2606_28572

/-! ### Distributional Optimal Transport Bounds under the Depth Mixture -/

section DistributionalOT

private lemma projectedWassersteinEDist_one_depthMixture_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure E}
    (u : Metric.sphere (0 : E) 1) :
    projectedWassersteinEDist 1 (fun x : E ↦ ⟪(u : E), x⟫_ℝ) (depthMixture lambda P R) P ≤
      ENNReal.ofReal lambda *
        projectedWassersteinEDist 1 (fun x : E ↦ ⟪(u : E), x⟫_ℝ) R P := by
  have hm : Measurable (fun x : E ↦ ⟪(u : E), x⟫_ℝ) := by fun_prop
  have hab : ENNReal.ofReal (1 - lambda) + ENNReal.ofReal lambda = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]
  have hmap_mix : (depthMixture lambda P R).map (fun x : E ↦ ⟪(u : E), x⟫_ℝ) =
      ENNReal.ofReal (1 - lambda) • (P.map fun x : E ↦ ⟪(u : E), x⟫_ℝ) +
        ENNReal.ofReal lambda • (R.map fun x : E ↦ ⟪(u : E), x⟫_ℝ) := by
    rw [depthMixture_def, binaryMixtureMeasure_def, Measure.map_add _ _ hm,
      Measure.map_smul, Measure.map_smul, sub_sub_cancel]
    · exact hm.aemeasurable
    · exact hm.aemeasurable
  rw [projectedWassersteinEDist_def, projectedWassersteinEDist_def, hmap_mix]
  have hw := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := (1 : ℝ≥0∞))
    measurable_edist hab (P.map fun x ↦ ⟪(u : E), x⟫_ℝ)
    (P.map fun x ↦ ⟪(u : E), x⟫_ℝ) (R.map fun x ↦ ⟪(u : E), x⟫_ℝ)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hw
  rw [TauCeti.wassersteinEDist_self, mul_zero, zero_add,
    TauCeti.wassersteinEDist_comm measurable_edist,
    TauCeti.wassersteinEDist_comm measurable_edist _ (P.map _)] at hw
  exact hw

/-- **Spherical sliced `1`-Wasserstein linear scaling under `depthMixture` (`tab:depth_ot`)**:
for any finite-dimensional real inner product space `E`, `\lambda ∈ [0, 1]`, and probability
distributions `P, R` on `E`, `SSW₁(Q_d, P) ≤ \lambda · SSW₁(R, P)`. Consequently, as `\lambda_d`
decays with axiom depth `d`, the distributional distance to the constructive baseline collapses
at least linearly in `\lambda_d`. -/
theorem sphericalSlicedWassersteinEDist_depthMixture_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    sphericalSlicedWassersteinEDist 1 (depthMixture lambda P R) P ≤
      ENNReal.ofReal lambda * sphericalSlicedWassersteinEDist 1 R P := by
  have : IsProbabilityMeasure (depthMixture lambda P R) :=
    isProbabilityMeasure_depthMixture h0 h1 P R
  have hunc : Measurable (Function.uncurry fun (u : Metric.sphere (0 : E) 1) (x : E) ↦
      ⟪(u : E), x⟫_ℝ) :=
    (continuous_inner.comp (continuous_subtype_val.prodMap continuous_id)).measurable
  rw [sphericalSlicedWassersteinEDist_eq_lintegral_rpow one_ne_zero ENNReal.one_ne_top,
    sphericalSlicedWassersteinEDist_eq_lintegral_rpow one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u ↦ ?_
  exact projectedWassersteinEDist_one_depthMixture_le h0 h1 u

/-- **Distributional separation characterization (`tab:ot_results`)**: for any positive
`\lambda ∈ (0, 1]` and probability laws `P, R`, `SSW₁(Q_d, P) = 0 ↔ P = R`. -/
theorem sphericalSlicedWassersteinEDist_depthMixture_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {lambda : ℝ} (h0 : 0 < lambda) (h1 : lambda ≤ 1)
    {P R : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    sphericalSlicedWassersteinEDist 1 (depthMixture lambda P R) P = 0 ↔ P = R := by
  have : IsProbabilityMeasure (depthMixture lambda P R) :=
    isProbabilityMeasure_depthMixture h0.le h1 P R
  rw [sphericalSlicedWassersteinEDist_eq_zero_iff one_ne_zero]
  constructor
  · intro heq
    by_contra hne
    obtain ⟨s, hs, hne_s⟩ : ∃ s : Set E, MeasurableSet s ∧ P s ≠ R s := by
      by_contra h
      push Not at h
      exact hne (Measure.ext fun s hs ↦ h s hs)
    have hmeq : (depthMixture lambda P R).real s = P.real s := by rw [heq]
    rw [depthMixture_real h0.le h1 P R s] at hmeq
    have hreal_eq : P.real s = R.real s := by
      have hmul : lambda * (R.real s - P.real s) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hl | hr
      · exact absurd hl h0.ne'
      · linarith
    exact hne_s ((measureReal_eq_measureReal_iff (measure_ne_top P s) (measure_ne_top R s)).mp
      hreal_eq)
  · intro hPR
    subst hPR
    ext s _
    rw [depthMixture_apply h0.le h1, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0.le,
      sub_add_cancel, ENNReal.ofReal_one, one_mul]

end DistributionalOT

/-! ### Within-File and Within-Author Fixed-Effects Controls (`app:robustness:file`) -/

section MixedModelControls

/-- Adding an arbitrary per-file or per-author constant intercept `α (file i)` leaves
`groupMean file z c` shifted by `α c` whenever the group `c` is nonempty in the sample. -/
theorem groupMean_add_groupOffset {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) (α : γ → ℝ) (z : ι → ℝ) {c : γ}
    (hc : (Finset.univ.filter fun i ↦ file i = c).Nonempty) :
    groupMean file (fun i ↦ z i + α (file i)) c = groupMean file z c + α c := by
  have hcard : ((Finset.univ.filter fun i ↦ file i = c).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hc.card_ne_zero
  rw [groupMean_apply, groupMean_apply, Finset.sum_add_distrib]
  have hα : ∑ i ∈ Finset.univ.filter (fun i ↦ file i = c), α (file i) =
      ((Finset.univ.filter fun i ↦ file i = c).card : ℝ) * α c := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ file i = c), α (file i) =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ file i = c), α c :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hα, add_div, mul_div_cancel_left₀ _ hcard]

/-- **Random-intercept absorption**: within-group demeaning `withinGroupDemean file` annihilates
any arbitrary per-file or per-author constant intercept `α (file i)` identically. -/
theorem withinGroupDemean_add_groupOffset {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) (α : γ → ℝ) (z : ι → ℝ) (i : ι) :
    withinGroupDemean file (fun k ↦ z k + α (file k)) i = withinGroupDemean file z i := by
  have hne : (Finset.univ.filter fun k ↦ file k = file i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  rw [withinGroupDemean_apply, withinGroupDemean_apply,
    groupMean_add_groupOffset file α z hne]
  ring

/-- The fixed-effects slope comparing classical indicator (or covariate) `x` against anomaly score
`y` within file/author groups is invariant under arbitrary per-file or per-author offsets
`α (file i)`. -/
theorem fixedEffectsSlope_add_groupOffset {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) (α : γ → ℝ) (x y : ι → ℝ) :
    fixedEffectsSlope file x (fun i ↦ y i + α (file i)) = fixedEffectsSlope file x y := by
  have hdem : withinGroupDemean file (fun i ↦ y i + α (file i)) = withinGroupDemean file y := by
    ext i
    exact withinGroupDemean_add_groupOffset file α y i
  rw [fixedEffectsSlope_def, fixedEffectsSlope_def, hdem]

/-- Within-file / within-author fixed-effects residuals are invariant under arbitrary per-group
offsets `α (file i)` on the response. -/
theorem fixedEffectsResidual_add_groupOffset {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) (α : γ → ℝ) (x y : ι → ℝ) (i : ι) :
    fixedEffectsResidual file x (fun k ↦ y k + α (file k)) i =
      fixedEffectsResidual file x y i := by
  have hdem : withinGroupDemean file (fun k ↦ y k + α (file k)) = withinGroupDemean file y := by
    ext k
    exact withinGroupDemean_add_groupOffset file α y k
  rw [fixedEffectsResidual_eq_olsResidual_withinGroupDemean,
    fixedEffectsResidual_eq_olsResidual_withinGroupDemean, hdem]

/-- Absorbing file or author intercepts reduces or preserves residual sum of squares relative to
pooled OLS whenever within-group predictor variation is positive. -/
theorem fixedEffectsRSS_le_olsRSS_control {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) {x : ι → ℝ} (hdx : 0 < ∑ i : ι, withinGroupDemean file x i ^ 2)
    (y : ι → ℝ) :
    fixedEffectsRSS file x y ≤ olsRSS x y :=
  fixedEffectsRSS_le_olsRSS file hdx y

end MixedModelControls

/-! ### Operational $2 \times 2$ Contingency Odds Ratio, Wilson Score CI, McNemar, and Link -/

section OperationalStatistics

/-- $2 \times 2$ contingency table odds ratio `(a * d) / (b * c)`, where `a` = constructive solved,
`b` = constructive failed, `c` = classical solved, `d` = classical failed (`16.5` for `aesop` and
`6.02` for ReProver+`aesop`). -/
noncomputable def contingencyOddsRatio (a b c d : ℝ) : ℝ :=
  (a * d) / (b * c)

/-- Unfolding lemma for `contingencyOddsRatio`. -/
lemma contingencyOddsRatio_def (a b c d : ℝ) :
    contingencyOddsRatio a b c d = (a * d) / (b * c) := rfl

/-- Gap compression factor comparing baseline odds ratio `orBase` (e.g. `aesop` alone) against
hybrid odds ratio `orHybrid` (`orBase / orHybrid`). -/
noncomputable def gapCompressionRatio (orBase orHybrid : ℝ) : ℝ :=
  orBase / orHybrid

/-- Unfolding lemma for `gapCompressionRatio`. -/
lemma gapCompressionRatio_def (orBase orHybrid : ℝ) :
    gapCompressionRatio orBase orHybrid = orBase / orHybrid := rfl

/-- Exact equivalence between constructive-vs-classical success rate ordering `a / (a + b) > c /
(c + d)` and `contingencyOddsRatio a b c d > 1` for positive counts `a, b, c, d`. -/
theorem contingencyOddsRatio_gt_one_of_rate_gt {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hrate : c / (c + d) < a / (a + b)) :
    1 < contingencyOddsRatio a b c d := by
  have hab : 0 < a + b := add_pos ha hb
  have hcd : 0 < c + d := add_pos hc hd
  have hcross : c * (a + b) < a * (c + d) := by
    rw [div_lt_div_iff₀ hcd hab] at hrate
    exact hrate
  have hbc : 0 < b * c := mul_pos hb hc
  rw [contingencyOddsRatio_def, lt_div_iff₀ hbc, one_mul]
  linarith

/-- If both proportions increase by replacing failure/success counts so `orHybrid < orBase` with
`0 < orHybrid`, then `1 < gapCompressionRatio orBase orHybrid`. -/
theorem one_lt_gapCompressionRatio {orBase orHybrid : ℝ} (hh : 0 < orHybrid)
    (hlt : orHybrid < orBase) :
    1 < gapCompressionRatio orBase orHybrid := by
  rwa [gapCompressionRatio_def, lt_div_iff₀ hh, one_mul]

/-- Wilson score confidence interval center `(p̂ + z²/(2n)) / (1 + z²/n)` (`tab:axis_prover`). -/
noncomputable def wilsonCenter (k n : ℕ) (z : ℝ) : ℝ :=
  ((k : ℝ) / (n : ℝ) + z ^ 2 / (2 * (n : ℝ))) / (1 + z ^ 2 / (n : ℝ))

/-- Wilson score confidence interval half-width
`z * √(p̂ (1 - p̂) / n + z² / (4 n²)) / (1 + z² / n)` (`tab:axis_prover`). -/
noncomputable def wilsonHalfWidth (k n : ℕ) (z : ℝ) : ℝ :=
  let p : ℝ := (k : ℝ) / (n : ℝ)
  z * Real.sqrt (p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)) / (1 + z ^ 2 / (n : ℝ))

/-- Lower endpoint of the Wilson score confidence interval (`max 0 ...` avoided since exact formula
already lies in `[0, 1]`, as proved below). -/
noncomputable def wilsonLower (k n : ℕ) (z : ℝ) : ℝ :=
  wilsonCenter k n z - wilsonHalfWidth k n z

/-- Upper endpoint of the Wilson score confidence interval. -/
noncomputable def wilsonUpper (k n : ℕ) (z : ℝ) : ℝ :=
  wilsonCenter k n z + wilsonHalfWidth k n z

lemma wilsonCenter_def (k n : ℕ) (z : ℝ) :
    wilsonCenter k n z =
      ((k : ℝ) / (n : ℝ) + z ^ 2 / (2 * (n : ℝ))) / (1 + z ^ 2 / (n : ℝ)) := rfl

lemma wilsonHalfWidth_def (k n : ℕ) (z : ℝ) :
    wilsonHalfWidth k n z =
      let p : ℝ := (k : ℝ) / (n : ℝ)
      z * Real.sqrt (p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)) /
        (1 + z ^ 2 / (n : ℝ)) := rfl

lemma wilsonLower_def (k n : ℕ) (z : ℝ) :
    wilsonLower k n z = wilsonCenter k n z - wilsonHalfWidth k n z := rfl

lemma wilsonUpper_def (k n : ℕ) (z : ℝ) :
    wilsonUpper k n z = wilsonCenter k n z + wilsonHalfWidth k n z := rfl

/-- **Unit-interval containment of Wilson score intervals**: for any success count `k ≤ n` (`0 < n`)
and quantile `0 ≤ z`, the Wilson endpoints satisfy `0 ≤ wilsonLower ≤ k/n ≤ wilsonUpper ≤ 1`
(matching `[0.0, 7.6]%`, `[5.8, 22.2]%`, `[6.9, 24.2]%` in `tab:axis_prover`). -/
theorem wilson_bounds_unit_interval {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ wilsonLower k n z ∧
      wilsonLower k n z ≤ (k : ℝ) / (n : ℝ) ∧
      (k : ℝ) / (n : ℝ) ≤ wilsonUpper k n z ∧
      wilsonUpper k n z ≤ 1 := by
  let p : ℝ := (k : ℝ) / (n : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg k) hnR.le
  have hp1 : p ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr hk)
  have hdenom : 0 < 1 + z ^ 2 / (n : ℝ) := by positivity
  have hrad_nonneg : 0 ≤ p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2) := by
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  let rad : ℝ := p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)
  have hzrad_nonneg : 0 ≤ z * Real.sqrt rad := mul_nonneg hz (Real.sqrt_nonneg _)
  have hsq_zero : (z * Real.sqrt rad) ^ 2 ≤ (p + z ^ 2 / (2 * (n : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have hdiff : (p + z ^ 2 / (2 * (n : ℝ))) ^ 2 -
        z ^ 2 * (p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)) =
        p ^ 2 * (1 + z ^ 2 / (n : ℝ)) := by
      field_simp [hnR.ne']
      ring
    nlinarith [sq_nonneg p, hdenom]
  have hzero_num : z * Real.sqrt rad ≤ p + z ^ 2 / (2 * (n : ℝ)) := by
    have hnonneg_rhs : 0 ≤ p + z ^ 2 / (2 * (n : ℝ)) := by positivity
    nlinarith [sq_abs (z * Real.sqrt rad), sq_abs (p + z ^ 2 / (2 * (n : ℝ)))]
  have hlow_nonneg : 0 ≤ wilsonLower k n z := by
    rw [wilsonLower_def, wilsonCenter_def, wilsonHalfWidth_def, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr hzero_num) hdenom.le
  have hsq_one : (z * Real.sqrt rad) ^ 2 ≤ (1 - p + z ^ 2 / (2 * (n : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have hdiff : (1 - p + z ^ 2 / (2 * (n : ℝ))) ^ 2 -
        z ^ 2 * (p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)) =
        (1 - p) ^ 2 * (1 + z ^ 2 / (n : ℝ)) := by
      field_simp [hnR.ne']
      ring
    nlinarith [sq_nonneg (1 - p), hdenom]
  have hone_num : z * Real.sqrt rad ≤ 1 - p + z ^ 2 / (2 * (n : ℝ)) := by
    have hnonneg_rhs : 0 ≤ 1 - p + z ^ 2 / (2 * (n : ℝ)) := by
      have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
    nlinarith [sq_abs (z * Real.sqrt rad), sq_abs (1 - p + z ^ 2 / (2 * (n : ℝ)))]
  have hup_le_one : wilsonUpper k n z ≤ 1 := by
    rw [wilsonUpper_def, wilsonCenter_def, wilsonHalfWidth_def, ← add_div, div_le_one hdenom]
    have hhalf : z ^ 2 / (2 * (n : ℝ)) + z ^ 2 / (2 * (n : ℝ)) = z ^ 2 / (n : ℝ) := by ring
    have h' : z * Real.sqrt rad ≤ 1 - p + z ^ 2 / (2 * (n : ℝ)) := hone_num
    change p + z ^ 2 / (2 * (n : ℝ)) + z * Real.sqrt rad ≤ 1 + z ^ 2 / (n : ℝ)
    linarith
  have hcenter_sub_p : p - wilsonCenter k n z = (p - 1 / 2) * (z ^ 2 / (n : ℝ)) /
      (1 + z ^ 2 / (n : ℝ)) := by
    rw [wilsonCenter_def]
    change p - (p + z ^ 2 / (2 * (n : ℝ))) / (1 + z ^ 2 / (n : ℝ)) =
      (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ))
    field_simp [hnR.ne', hdenom.ne']
    ring
  have hsq_half : ((p - 1 / 2) * (z ^ 2 / (n : ℝ))) ^ 2 ≤ (z * Real.sqrt rad) ^ 2 := by
    have hmul : (z * Real.sqrt rad) ^ 2 = z ^ 2 * rad := by
      rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have hdiff : z ^ 2 * rad - ((p - 1 / 2) * (z ^ 2 / (n : ℝ))) ^ 2 =
        z ^ 2 * p * (1 - p) / (n : ℝ) * (1 + z ^ 2 / (n : ℝ)) := by
      simp only [rad]
      field_simp [hnR.ne']
      ring
    have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hnonneg_prod : 0 ≤ z ^ 2 * p * (1 - p) / (n : ℝ) * (1 + z ^ 2 / (n : ℝ)) := by
      positivity
    linarith
  have hhalf_le : |(p - 1 / 2) * (z ^ 2 / (n : ℝ))| ≤ z * Real.sqrt rad := by
    have habs : |(p - 1 / 2) * (z ^ 2 / (n : ℝ))| ^ 2 ≤ (z * Real.sqrt rad) ^ 2 := by
      simpa only [sq_abs] using hsq_half
    nlinarith [sq_abs ((p - 1 / 2) * (z ^ 2 / (n : ℝ)))]
  have hlow_le_p : wilsonLower k n z ≤ p := by
    rw [wilsonLower_def, wilsonHalfWidth_def]
    have hp_eq : p = wilsonCenter k n z + (p - 1 / 2) * (z ^ 2 / (n : ℝ)) /
        (1 + z ^ 2 / (n : ℝ)) := by linarith [hcenter_sub_p]
    have hdiv : -(z * Real.sqrt rad / (1 + z ^ 2 / (n : ℝ))) ≤
        (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_of_abs_le hhalf_le) hdenom.le
    linarith
  have hp_le_up : p ≤ wilsonUpper k n z := by
    rw [wilsonUpper_def, wilsonHalfWidth_def]
    have hp_eq : p = wilsonCenter k n z + (p - 1 / 2) * (z ^ 2 / (n : ℝ)) /
        (1 + z ^ 2 / (n : ℝ)) := by linarith [hcenter_sub_p]
    have hdiv : (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ)) ≤
        z * Real.sqrt rad / (1 + z ^ 2 / (n : ℝ)) :=
      div_le_div_of_nonneg_right (le_of_abs_le hhalf_le) hdenom.le
    linarith
  exact ⟨hlow_nonneg, hlow_le_p, hp_le_up, hup_le_one⟩

/-- **Exact McNemar null (`tab:classical_ablation`)**: whenever two paired provers agree on all
theorems (`pred₁ = pred₂`), both discordant counts vanish and `Statistics.exactMcNemarPValue = 1`.
-/
theorem classicalPrefixMcNemarNull_eq_one {ι : Type*} [Fintype ι] (pred₁ pred₂ : ι → Bool)
    (heq : pred₁ = pred₂) :
    exactMcNemarPValue (discordantLeftCount pred₁ pred₂) (discordantRightCount pred₁ pred₂) =
      1 := by
  have htot := (discordantTotalCount_eq_zero_iff pred₁ pred₂).mpr heq
  rw [discordantTotalCount_def] at htot
  have hb : discordantLeftCount pred₁ pred₂ = 0 := by omega
  have hc : discordantRightCount pred₁ pred₂ = 0 := by omega
  rw [hb, hc, exactMcNemarPValue_self]

/-- **Logistic failure regression link (`sec:operational:anomaly`)**: maps intercept `β₀`,
log-length slope `β_len`, and anomaly-score slope `β_anom` via `Real.sigmoid`. -/
noncomputable def logisticFailureProb (β₀ βLen βAnom logLen anom : ℝ) : ℝ :=
  Real.sigmoid (β₀ + βLen * logLen + βAnom * anom)

/-- Unfolding lemma for `logisticFailureProb`. -/
lemma logisticFailureProb_def (β₀ βLen βAnom logLen anom : ℝ) :
    logisticFailureProb β₀ βLen βAnom logLen anom =
      Real.sigmoid (β₀ + βLen * logLen + βAnom * anom) := rfl

/-- When the anomaly-score coefficient `βAnom` is strictly positive, holding proof length fixed
makes failure probability strictly increasing in the geometric anomaly score. -/
theorem logisticFailureProb_strictMono_anomaly (β₀ βLen : ℝ) {βAnom : ℝ} (hβ : 0 < βAnom)
    (logLen : ℝ) :
    StrictMono fun anom ↦ logisticFailureProb β₀ βLen βAnom logLen anom := by
  intro a b hab
  simp only [logisticFailureProb_def]
  exact Real.sigmoid_lt (by linarith [mul_lt_mul_of_pos_left hab hβ])

end OperationalStatistics

/-! ### Non-Vacuity Witness: `251`-Theorem Contingency & Discordant Structure -/

section Witness

/-- Concrete non-vacuity witness matching the paper's `251`-theorem contingency structure
(`50` constructive theorems with `10` `aesop` solves vs `201` classical theorems with `3` `aesop`
solves), verifying Fisher odds ratio `(10 * 198) / (40 * 3) = 16.5`, exact Wilson CI bounds for
`(7, 60)` (`propext` in `tab:axis_prover`), and exact McNemar `p = 0.50` / `p = 1.00`. -/
theorem exists_operational_251_witness :
    (50 : ℕ) + 201 = 251 ∧
      contingencyOddsRatio 10 40 3 198 = 165 / 10 ∧
      gapCompressionRatio (contingencyOddsRatio 10 40 3 198)
        (contingencyOddsRatio 11 39 9 192) = 165 / 10 / (2112 / 351) ∧
      exactMcNemarPValue 2 0 = 1 / 2 ∧
      exactMcNemarPValue 1 2 = 1 ∧
      (0 ≤ wilsonLower 7 60 (196 / 100) ∧ wilsonUpper 7 60 (196 / 100) ≤ 1) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contingencyOddsRatio_def]
    norm_num
  · rw [gapCompressionRatio_def, contingencyOddsRatio_def, contingencyOddsRatio_def]
    norm_num
  · simpa using exactMcNemarPValue_zero_right (n := 2) (by decide)
  · rw [exactMcNemarPValue_eq_one_iff]
    decide
  · have hw := wilson_bounds_unit_interval (k := 7) (n := 60) (by decide) (by decide)
      (z := 196 / 100) (by norm_num)
    exact ⟨hw.1, hw.2.2.2⟩

end Witness

end Papers.arxiv_2606_28572
