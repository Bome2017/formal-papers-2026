module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.BinarySeparator
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quantile Ambiguity: VaR, Chance Constraints, and Newsvendor

This module formalizes the quantile-ambiguity lower bounds and newsvendor impossibility theorem of
`arXiv:2609.31090v3` under standard Lean axioms, built on the limiting binary separator
distributions `binaryMu` and `binaryNu` and the canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`MeasureTheory.Measure.quantile`, `ProbabilityTheory.cdf`, and
`ProbabilityTheory.newsvendorCost`).

## Main declarations

* `Papers.arxiv_2609_31090.cdf_binaryMu_of_lt_B`,
  `Papers.arxiv_2609_31090.cdf_binaryMu_B`,
  `Papers.arxiv_2609_31090.cdf_binaryNu_of_lt_one`,
  `Papers.arxiv_2609_31090.cdf_binaryNu_one`,
  `Papers.arxiv_2609_31090.quantile_binaryMu_eq`,
  `Papers.arxiv_2609_31090.quantile_binaryNu_eq`: CDF and quantile characterizations for the
  binary separator distributions.
* `Papers.arxiv_2609_31090.quantile_separation`: arbitrary multiplicative quantile separation
  between moment-equivalent nonnegative distributions.
* `Papers.arxiv_2609_31090.valueAtRisk_binaryMu_eq`,
  `Papers.arxiv_2609_31090.valueAtRisk_binaryNu_eq`,
  `Papers.arxiv_2609_31090.lowerTailCVaR_binaryMu_eq`,
  `Papers.arxiv_2609_31090.lowerTailCVaR_binaryNu_eq`,
  `Papers.arxiv_2609_31090.risk_quantile_separation`: Value-at-Risk (`Measure.quantile`) and
  lower-tail average quantile separation.
* `Papers.arxiv_2609_31090.chance_capacity_separation`: over-capacity lower bound for
  moment-based chance-feasible capacity rules.
* `Papers.arxiv_2609_31090.exists_momentBased_chanceFeasible_rule`: joint non-vacuity witness
  for `chance_capacity_separation` exhibiting a moment-based chance-feasible capacity rule via
  Markov's inequality on `binaryMu 4 3` and `binaryNu 4 3`.
* `Papers.arxiv_2609_31090.newsvendorProfit_concaveOn`,
  `Papers.arxiv_2609_31090.newsvendorProfit_sub_eq_intervalIntegral`,
  `Papers.arxiv_2609_31090.newsvendorProfit_hasDerivWithinAt_left`,
  `Papers.arxiv_2609_31090.newsvendorProfit_hasDerivWithinAt_right`,
  `Papers.arxiv_2609_31090.isMaxOn_newsvendorProfit_iff`,
  `Papers.arxiv_2609_31090.newsvendor_critical_fractile`: concavity, integral representation,
  one-sided derivatives, and critical-fractile optimality.
* `Papers.arxiv_2609_31090.newsvendor_randomization`: deterministic-mean domination for
  randomized ordering rules.
* `Papers.arxiv_2609_31090.newsvendor_optima`: unique optimal order quantities and optimal
  profits on the binary separator pair.
* `Papers.arxiv_2609_31090.newsvendor_impossibility`: arbitrary multiplicative impossibility for
  randomized ordering rules on moment-equivalent demand laws.
* `Papers.arxiv_2609_31090.exists_nontrivial_isRandomizedOrderRule`: non-degenerate witness
  exhibiting a randomized ordering rule `lam` that is not a Dirac point mass.

## Source correspondence

* `sections/quantile.tex` and
  `figures/newsvendor_incompatibility.tex` in `arXiv:2609.31090v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter
open scoped Topology ENNReal

/-! ### Quantile, VaR, LCVaR, and Chance-Capacity Separations -/

/-- The CDF of `binaryMu n B` vanishes strictly below `B`. -/
theorem cdf_binaryMu_of_lt_B {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) {x : ℝ} (hx : x < (B : ℝ)) :
    cdf (binaryMu n B) x = 0 := by
  have _ : IsProbabilityMeasure (binaryMu n B) :=
    (isNonnegDist_binaryMu hn hB).isProbabilityMeasure
  exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero
    (binaryMu n B) (binaryMu_Iio_B hn hB) hx

/-- At `B`, the CDF of `binaryMu n B` is at least `1 - 1 / (n^2 * B^2)`. -/
theorem cdf_binaryMu_B {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    1 - 1 / ((n : ℝ) ^ 2 * (B : ℝ) ^ 2) ≤ cdf (binaryMu n B) (B : ℝ) := by
  have _ : IsProbabilityMeasure (binaryMu n B) :=
    (isNonnegDist_binaryMu hn hB).isProbabilityMeasure
  have hsing := binaryMu_real_singleton hn hB 1
  rw [binaryNode_one] at hsing
  have hle : (binaryMu n B).real {(B : ℝ)} ≤ cdf (binaryMu n B) (B : ℝ) := by
    rw [cdf_eq_real]
    exact measureReal_mono (singleton_subset_iff.mpr le_rfl)
  exact ((binaryMuProb_one_ge hn hB).trans_eq hsing.symm).trans hle

/-- The left CDF of `binaryMu n B` at `B` is `0`. -/
theorem leftCdf_binaryMu_B {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    leftCdf (binaryMu n B) (B : ℝ) = 0 := by
  rw [leftCdf_apply, measureReal_def, binaryMu_Iio_B hn hB, ENNReal.toReal_zero]

/-- The CDF of `binaryNu n B` vanishes strictly below `1`. -/
theorem cdf_binaryNu_of_lt_one {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) {x : ℝ} (hx : x < 1) :
    cdf (binaryNu n B) x = 0 := by
  have _ : IsProbabilityMeasure (binaryNu n B) :=
    (isNonnegDist_binaryNu hn hB).isProbabilityMeasure
  exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero
    (binaryNu n B) (binaryNu_Iio_one hn hB) hx

/-- At `1`, the CDF of `binaryNu n B` is at least `1 - 2 / n`. -/
theorem cdf_binaryNu_one {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    1 - 2 / (n : ℝ) ≤ cdf (binaryNu n B) 1 := by
  have _ : IsProbabilityMeasure (binaryNu n B) :=
    (isNonnegDist_binaryNu hn hB).isProbabilityMeasure
  have hsing := binaryNu_real_singleton hn hB 0
  rw [binaryNode_zero] at hsing
  have hle : (binaryNu n B).real {1} ≤ cdf (binaryNu n B) 1 := by
    rw [cdf_eq_real]
    exact measureReal_mono (singleton_subset_iff.mpr le_rfl)
  exact ((binaryNuProb_zero_ge hn hB).trans_eq hsing.symm).trans hle

/-- The left CDF of `binaryNu n B` at `1` is `0`. -/
theorem leftCdf_binaryNu_one {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    leftCdf (binaryNu n B) 1 = 0 := by
  rw [leftCdf_apply, measureReal_def, binaryNu_Iio_one hn hB, ENNReal.toReal_zero]

private lemma one_sub_two_div_le_one_sub_inv_sq {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    1 - 2 / (n : ℝ) ≤ 1 - 1 / ((n : ℝ) ^ 2 * (B : ℝ) ^ 2) := by
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn
  have hB3 : (3 : ℝ) ≤ B := mod_cast hB
  have h1 : 1 / ((n : ℝ) ^ 2 * (B : ℝ) ^ 2) ≤ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) * (B : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- For `u ∈ (0, 1 - 2 / n]`, the quantile of `binaryMu n B` at `u` equals `B`. -/
theorem quantile_binaryMu_eq {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) {u : ℝ}
    (hu : u ∈ Set.Ioc 0 (1 - 2 / (n : ℝ))) :
    (binaryMu n B).quantile u = (B : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2.trans_lt (by linarith [show (0 : ℝ) < 2 / n by positivity])
  refine le_antisymm ?_ (not_lt.mp fun hlt ↦ ?_)
  · exact (Measure.quantile_le_iff (binaryMu n B) hu0 hu1).mpr
      (hu.2.trans ((one_sub_two_div_le_one_sub_inv_sq hn hB).trans (cdf_binaryMu_B hn hB)))
  · have hle := Measure.le_cdf_quantile (binaryMu n B) hu1
    rw [cdf_binaryMu_of_lt_B hn hB hlt] at hle
    linarith

/-- For `u ∈ (0, 1 - 2 / n]`, the quantile of `binaryNu n B` at `u` equals `1`. -/
theorem quantile_binaryNu_eq {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) {u : ℝ}
    (hu : u ∈ Set.Ioc 0 (1 - 2 / (n : ℝ))) :
    (binaryNu n B).quantile u = 1 := by
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2.trans_lt (by linarith [show (0 : ℝ) < 2 / n by positivity])
  refine le_antisymm ?_ (not_lt.mp fun hlt ↦ ?_)
  · exact (Measure.quantile_le_iff (binaryNu n B) hu0 hu1).mpr
      (hu.2.trans (cdf_binaryNu_one hn hB))
  · have hle := Measure.le_cdf_quantile (binaryNu n B) hu1
    rw [cdf_binaryNu_of_lt_one hn hB hlt] at hle
    linarith

/-- Quantile separation: for every `β ∈ [1 / 2, 1)` and
integer `B ≥ 3`, there exist all-moment-equivalent nonnegative distributions `μ` and `ν` with
`μ.quantile β = B` and `ν.quantile β = 1`. -/
theorem quantile_separation {β : ℝ} (hβ : β ∈ Set.Ico (1 / 2) 1) {B : ℕ} (hB : 3 ≤ B) :
    ∃ μ ν : Measure ℝ,
      IsNonnegDist μ ∧ IsNonnegDist ν ∧ MomentEquivalent μ ν ∧
        μ.quantile β = (B : ℝ) ∧ ν.quantile β = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4 : ℝ) (2 / (1 - β)))
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hn4 : (4 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by linarith
    exact mod_cast this
  have hnb : 2 / (1 - β) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hu : β ∈ Set.Ioc 0 (1 - 2 / (n : ℝ)) := by
    refine ⟨by linarith [hβ.1], ?_⟩
    have hn_pos : (0 : ℝ) < n := by linarith
    have hdiv : 2 / (n : ℝ) < 1 - β := by
      rw [div_lt_iff₀ hn_pos]
      have hdiv' := (div_lt_iff₀ h1β).mp hnb
      linarith
    linarith
  exact ⟨binaryMu n B, binaryNu n B, isNonnegDist_binaryMu hn3 hB, isNonnegDist_binaryNu hn3 hB,
    momentEquivalent_binaryMu_binaryNu hn3 hB, quantile_binaryMu_eq hn3 hB hu,
    quantile_binaryNu_eq hn3 hB hu⟩

/-- Value-at-Risk (`Measure.quantile`) of `binaryMu n B` equals `B` on `[1 / 2, 1 - 2 / n]` for
`B ≥ 3`, `n ≥ 4`. -/
theorem valueAtRisk_binaryMu_eq {B n : ℕ} (hB : 3 ≤ B) (hn : 4 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Icc (1 / 2 : ℝ) (1 - 2 / (n : ℝ))) :
    (binaryMu n B).quantile u = (B : ℝ) :=
  quantile_binaryMu_eq (by omega) hB ⟨by linarith [hu.1], hu.2⟩

/-- Value-at-Risk (`Measure.quantile`) of `binaryNu n B` equals `1` on `[1 / 2, 1 - 2 / n]` for
`B ≥ 3`, `n ≥ 4`. -/
theorem valueAtRisk_binaryNu_eq {B n : ℕ} (hB : 3 ≤ B) (hn : 4 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Icc (1 / 2 : ℝ) (1 - 2 / (n : ℝ))) :
    (binaryNu n B).quantile u = 1 :=
  quantile_binaryNu_eq (by omega) hB ⟨by linarith [hu.1], hu.2⟩

/-- Lower-tail average quantile of `binaryMu n B` equals `B` on `(0, 1 - 2 / n]` for `B ≥ 3`,
`n ≥ 4`. -/
theorem lowerTailCVaR_binaryMu_eq {B n : ℕ} (hB : 3 ≤ B) (hn : 4 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) (1 - 2 / (n : ℝ))) :
    lowerTailCVaR (binaryMu n B) u = (B : ℝ) := by
  rw [lowerTailCVaR_apply]
  have hcongr : ∫ t in Ioo 0 u, (binaryMu n B).quantile t = ∫ _ in Ioo 0 u, (B : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      quantile_binaryMu_eq (by omega) hB ⟨ht.1, ht.2.le.trans hu.2⟩
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hu.1.le, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hu.1.ne', one_mul]

/-- Lower-tail average quantile of `binaryNu n B` equals `1` on `(0, 1 - 2 / n]` for `B ≥ 3`,
`n ≥ 4`. -/
theorem lowerTailCVaR_binaryNu_eq {B n : ℕ} (hB : 3 ≤ B) (hn : 4 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) (1 - 2 / (n : ℝ))) :
    lowerTailCVaR (binaryNu n B) u = 1 := by
  rw [lowerTailCVaR_apply]
  have hcongr : ∫ t in Ioo 0 u, (binaryNu n B).quantile t = ∫ _ in Ioo 0 u, (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      quantile_binaryNu_eq (by omega) hB ⟨ht.1, ht.2.le.trans hu.2⟩
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hu.1.le, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hu.1.ne', one_mul]

/-- Risk-measure quantile separation: on `binaryMu n B`
and `binaryNu n B` (`B ≥ 3`, `n ≥ 4`), Value-at-Risk (`Measure.quantile`) separates `{B, 1}` on
`[1 / 2, 1 - 2 / n]` and lower-tail average quantile separates `{B, 1}` on `(0, 1 - 2 / n]`. -/
theorem risk_quantile_separation {B n : ℕ} (hB : 3 ≤ B) (hn : 4 ≤ n) :
    (∀ u ∈ Set.Icc (1 / 2 : ℝ) (1 - 2 / (n : ℝ)),
      (binaryMu n B).quantile u = (B : ℝ) ∧ (binaryNu n B).quantile u = 1) ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) (1 - 2 / (n : ℝ)),
      lowerTailCVaR (binaryMu n B) u = (B : ℝ) ∧ lowerTailCVaR (binaryNu n B) u = 1) :=
  ⟨fun _ hu ↦ ⟨valueAtRisk_binaryMu_eq hB hn hu, valueAtRisk_binaryNu_eq hB hn hu⟩,
   fun _ hu ↦ ⟨lowerTailCVaR_binaryMu_eq hB hn hu, lowerTailCVaR_binaryNu_eq hB hn hu⟩⟩

/-- Chance-constrained capacity separation: any moment-based
single-distribution capacity rule that is chance-feasible across the moment class of `μ` at
level `β ∈ [1 / 2, 1)` must select at least `B`, which is at least a factor `B` above the
distribution-specific minimum feasible capacity `1` of `ν`. -/
theorem chance_capacity_separation {β : ℝ} (hβ : β ∈ Set.Ico (1 / 2) 1) {B : ℕ} (hB : 3 ≤ B) :
    ∃ μ ν : Measure ℝ,
      IsNonnegDist μ ∧ IsNonnegDist ν ∧ MomentEquivalent μ ν ∧
        minFeasibleCapacity ν β = 1 ∧
        ∀ π : Measure ℝ → ℝ, IsMomentBasedSingleRule π →
          (∀ ψ ∈ momentAmbiguityClass (momentSeq μ), IsChanceFeasible ψ β (π ψ)) →
            (B : ℝ) ≤ π ν ∧ (B : ℝ) * minFeasibleCapacity ν β ≤ π ν := by
  obtain ⟨μ, ν, hμ, hν, hmom, hqμ, hqν⟩ := quantile_separation hβ hB
  have hβ0 : 0 < β := by linarith [hβ.1]
  have hcap : minFeasibleCapacity ν β = 1 := by
    rw [hν.minFeasibleCapacity_eq_quantile hβ0, hqν]
  refine ⟨μ, ν, hμ, hν, hmom, hcap, fun π hπ hfeas ↦ ?_⟩
  have hμ_mem : μ ∈ momentAmbiguityClass (momentSeq μ) :=
    mem_momentAmbiguityClass_iff.mpr ⟨hμ, (momentEquivalent_iff.mp hmom).1, rfl⟩
  have hμ_feas : IsChanceFeasible μ β (π μ) := hfeas μ hμ_mem
  have hB_le_μ : (B : ℝ) ≤ π μ := by
    rw [← hqμ, Measure.quantile_le_iff μ hβ0 hβ.2]
    exact (isChanceFeasible_iff.mp hμ_feas).2
  have hπ_eq : π μ = π ν := hπ.eq_of_momentEquivalent hmom
  have hB_le_ν : (B : ℝ) ≤ π ν := hπ_eq ▸ hB_le_μ
  refine ⟨hB_le_ν, ?_⟩
  simpa only [hcap, mul_one] using hB_le_ν

/-- Joint non-degenerate non-vacuity witness for `chance_capacity_separation`: at service level
`β = 1 / 2`, the moment-equivalent pair `(binaryMu 4 3, binaryNu 4 3)` is distinct and admits a
moment-based chance-feasible capacity rule via Markov's inequality. -/
theorem exists_momentBased_chanceFeasible_rule :
    ∃ (β : ℝ) (μ ν : Measure ℝ) (π : Measure ℝ → ℝ),
      β ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ IsNonnegDist μ ∧ IsNonnegDist ν ∧
        MomentEquivalent μ ν ∧ μ ≠ ν ∧ IsMomentBasedSingleRule π ∧
        (∀ ψ ∈ momentAmbiguityClass (momentSeq μ), IsChanceFeasible ψ β (π ψ)) := by
  let β : ℝ := 1 / 2
  let π : Measure ℝ → ℝ := fun ψ ↦ (momentSeq ψ 1 + 1) / (1 - β)
  have h4 : (3 : ℕ) ≤ 4 := by omega
  have h3 : (3 : ℕ) ≤ 3 := by omega
  have hne : binaryMu 4 3 ≠ binaryNu 4 3 := by
    intro heq
    have hu : (1 / 2 : ℝ) ∈ Set.Ioc 0 (1 - 2 / ((4 : ℕ) : ℝ)) := by norm_num
    have hqμ := quantile_binaryMu_eq h4 h3 hu
    have hqν := quantile_binaryNu_eq h4 h3 hu
    rw [heq, hqν] at hqμ
    norm_num at hqμ
  refine ⟨β, binaryMu 4 3, binaryNu 4 3, π, ⟨le_rfl, by norm_num⟩,
    isNonnegDist_binaryMu h4 h3, isNonnegDist_binaryNu h4 h3,
    momentEquivalent_binaryMu_binaryNu h4 h3, hne,
    isMomentBasedSingleRule_iff.mpr ⟨fun m ↦ (m 1 + 1) / (1 - β), fun _ ↦ rfl⟩,
    fun ψ hψ ↦ ?_⟩
  obtain ⟨hψ_nn, hψ_mom, _⟩ := mem_momentAmbiguityClass_iff.mp hψ
  have _ : IsProbabilityMeasure ψ := hψ_nn.isProbabilityMeasure
  have hint : Integrable id ψ := hψ_mom.integrable_id
  have hm1 : momentSeq ψ 1 = ∫ x, x ∂ψ := by
    simpa only [pow_one] using momentSeq_eq_integral ψ 1
  have hm1_nn : 0 ≤ momentSeq ψ 1 := hm1 ▸ integral_nonneg_of_ae hψ_nn.ae_nonneg
  have h1β : 0 < 1 - β := by norm_num [β]
  have hq_pos : 0 < π ψ := div_pos (by linarith) h1β
  have hmarkov : π ψ * ψ.real {x : ℝ | π ψ ≤ x} ≤ ∫ x, x ∂ψ :=
    mul_meas_ge_le_integral_of_nonneg hψ_nn.ae_nonneg hint (π ψ)
  have hmono : ψ.real (Ioi (π ψ)) ≤ ψ.real {x : ℝ | π ψ ≤ x} :=
    measureReal_mono Ioi_subset_Ici_self
  have hmul : π ψ * ψ.real (Ioi (π ψ)) ≤ π ψ * (1 - β) := by
    have hq1β : π ψ * (1 - β) = momentSeq ψ 1 + 1 := by
      dsimp only [π]
      exact div_mul_cancel₀ _ h1β.ne'
    nlinarith
  have htail : ψ.real (Ioi (π ψ)) ≤ 1 - β := le_of_mul_le_mul_left hmul hq_pos
  have hcompl : ψ.real (Iic (π ψ)) + ψ.real (Ioi (π ψ)) = 1 := by
    have h := measureReal_add_measureReal_compl (μ := ψ) (s := Iic (π ψ)) measurableSet_Iic
    rw [Set.compl_Iic] at h
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using h
  refine isChanceFeasible_iff.mpr ⟨hq_pos.le, ?_⟩
  rw [cdf_eq_real]
  linarith

/-! ### Newsvendor Critical-Fractile Optimality and Randomization -/

private lemma integrableOn_sub_cdf {ψ : Measure ℝ} (β a b : ℝ) :
    IntegrableOn (fun u ↦ β - cdf ψ u) (Set.Ioc a b) volume := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound
    ((measurable_const.sub (monotone_cdf ψ).measurable).aestronglyMeasurable)
    (|β| + 1) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  have h0 : 0 ≤ cdf ψ u := cdf_nonneg ψ u
  have h1 : cdf ψ u ≤ 1 := cdf_le_one ψ u
  have hle : |cdf ψ u| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
  linarith [abs_sub β (cdf ψ u)]

/-- Concavity of `newsvendorProfit ψ β` on `[0, ∞)`. -/
theorem newsvendorProfit_concaveOn {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ici 0) (newsvendorProfit ψ β) := by
  have _ : IsProbabilityMeasure ψ := hψ.isProbabilityMeasure
  have hconv := convexOn_newsvendorCost hint hβ.1 (sub_nonneg.mpr hβ.2)
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, newsvendorProfit_eq_sub_newsvendorCost hint β]
  have hpt := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hpt
  have hlin : a * (β * ∫ d, d ∂ψ) + b * (β * ∫ d, d ∂ψ) = β * ∫ d, d ∂ψ := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Interval-integral formula for newsvendor profit increments. -/
theorem newsvendorProfit_sub_eq_intervalIntegral {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) (β q₁ q₂ : ℝ) :
    newsvendorProfit ψ β q₂ - newsvendorProfit ψ β q₁ = ∫ u in q₁..q₂, (β - cdf ψ u) := by
  have _ : IsProbabilityMeasure ψ := hψ.isProbabilityMeasure
  rw [newsvendorProfit_eq_sub_newsvendorCost hint β,
    newsvendorProfit_eq_sub_newsvendorCost hint β]
  have hcost := newsvendorCost_sub_eq_intervalIntegral hint β (1 - β) q₁ q₂
  have hsimpl : (fun u : ℝ ↦ (β + (1 - β)) * cdf ψ u - β) = fun u : ℝ ↦ -(β - cdf ψ u) := by
    ext u
    ring
  rw [hsimpl, intervalIntegral.integral_neg] at hcost
  linarith

/-- Right-hand derivative `∂₊ Profit_{ψ, β}(q) = β - F_ψ(q)` at every `q ≥ 0`. -/
theorem newsvendorProfit_hasDerivWithinAt_right {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) (β : ℝ) {q : ℝ} (_hq : 0 ≤ q) :
    HasDerivWithinAt (newsvendorProfit ψ β) (β - cdf ψ q) (Set.Ici q) q := by
  have _ : IsProbabilityMeasure ψ := hψ.isProbabilityMeasure
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  have hlo : Tendsto (fun y ↦ β - cdf ψ y) (𝓝[>] q) (𝓝 (β - cdf ψ q)) := by
    have hrc : Tendsto (cdf ψ) (𝓝[>] q) (𝓝 (cdf ψ q)) :=
      ((cdf ψ).right_continuous q).mono_left (nhdsWithin_mono q Ioi_subset_Ici_self)
    exact tendsto_const_nhds.sub hrc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hqy : q < y := hy
    have hsub := newsvendorProfit_sub_eq_intervalIntegral hψ hint β q y
    rw [intervalIntegral.integral_of_le hqy.le] at hsub
    have hint_c : IntegrableOn (fun _ : ℝ ↦ β - cdf ψ y) (Set.Ioc q y) volume := by
      refine integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hint_f := integrableOn_sub_cdf (ψ := ψ) β q y
    have hmono : ∫ _ in Set.Ioc q y, (β - cdf ψ y) ≤ ∫ u in Set.Ioc q y, (β - cdf ψ u) :=
      setIntegral_mono_on hint_c hint_f measurableSet_Ioc fun u hu ↦
        sub_le_sub_left (monotone_cdf ψ hu.2) β
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_pos.mpr hqy).le, smul_eq_mul, ← hsub] at hmono
    rw [slope_def_field]
    exact (le_div_iff₀ (sub_pos.mpr hqy)).mpr (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hqy : q < y := hy
    have hsub := newsvendorProfit_sub_eq_intervalIntegral hψ hint β q y
    rw [intervalIntegral.integral_of_le hqy.le] at hsub
    have hint_c : IntegrableOn (fun _ : ℝ ↦ β - cdf ψ q) (Set.Ioc q y) volume := by
      refine integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hint_f := integrableOn_sub_cdf (ψ := ψ) β q y
    have hmono : ∫ u in Set.Ioc q y, (β - cdf ψ u) ≤ ∫ _ in Set.Ioc q y, (β - cdf ψ q) :=
      setIntegral_mono_on hint_f hint_c measurableSet_Ioc fun u hu ↦
        sub_le_sub_left (monotone_cdf ψ hu.1.le) β
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_pos.mpr hqy).le, smul_eq_mul, ← hsub] at hmono
    rw [slope_def_field]
    exact (div_le_iff₀ (sub_pos.mpr hqy)).mpr (by linarith)

/-- Left-hand derivative `∂₋ Profit_{ψ, β}(q) = β - F_ψ(q⁻)` at every `q > 0`. -/
theorem newsvendorProfit_hasDerivWithinAt_left {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) (β : ℝ) {q : ℝ} (_hq : 0 < q) :
    HasDerivWithinAt (newsvendorProfit ψ β) (β - leftCdf ψ q) (Set.Iic q) q := by
  have _ : IsProbabilityMeasure ψ := hψ.isProbabilityMeasure
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  have hleft_eq : Function.leftLim (cdf ψ) q = leftCdf ψ q := by
    rw [Measure.leftLim_cdf, leftCdf_apply]
  have hhi : Tendsto (fun y ↦ β - cdf ψ y) (𝓝[<] q) (𝓝 (β - leftCdf ψ q)) := by
    have hlc : Tendsto (cdf ψ) (𝓝[<] q) (𝓝 (leftCdf ψ q)) :=
      hleft_eq ▸ (cdf ψ).mono.tendsto_leftLim q
    exact tendsto_const_nhds.sub hlc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hyq : y < q := hy
    have hsub := newsvendorProfit_sub_eq_intervalIntegral hψ hint β y q
    rw [intervalIntegral.integral_of_le hyq.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
    have hint_c : IntegrableOn (fun _ : ℝ ↦ β - leftCdf ψ q) (Set.Ioo y q) volume := by
      refine integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hint_f : IntegrableOn (fun u ↦ β - cdf ψ u) (Set.Ioo y q) volume :=
      (integrableOn_sub_cdf (ψ := ψ) β y q).mono_set Ioo_subset_Ioc_self
    have hmono : ∫ _ in Set.Ioo y q, (β - leftCdf ψ q) ≤ ∫ u in Set.Ioo y q, (β - cdf ψ u) :=
      setIntegral_mono_on hint_c hint_f measurableSet_Ioo fun u hu ↦ by
        have hle : cdf ψ u ≤ leftCdf ψ q := hleft_eq ▸ (cdf ψ).mono.le_leftLim hu.2
        exact sub_le_sub_left hle β
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hyq).le, smul_eq_mul, ← hsub] at hmono
    rw [slope_def_field, show (newsvendorProfit ψ β y - newsvendorProfit ψ β q) / (y - q) =
        (newsvendorProfit ψ β q - newsvendorProfit ψ β y) / (q - y) by
        have hne : q - y ≠ 0 := (sub_pos.mpr hyq).ne'
        have hne' : y - q ≠ 0 := (sub_neg.mpr hyq).ne
        field_simp; ring]
    exact (le_div_iff₀ (sub_pos.mpr hyq)).mpr (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hyq : y < q := hy
    have hsub := newsvendorProfit_sub_eq_intervalIntegral hψ hint β y q
    rw [intervalIntegral.integral_of_le hyq.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
    have hint_c : IntegrableOn (fun _ : ℝ ↦ β - cdf ψ y) (Set.Ioo y q) volume := by
      refine integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hint_f : IntegrableOn (fun u ↦ β - cdf ψ u) (Set.Ioo y q) volume :=
      (integrableOn_sub_cdf (ψ := ψ) β y q).mono_set Ioo_subset_Ioc_self
    have hmono : ∫ u in Set.Ioo y q, (β - cdf ψ u) ≤ ∫ _ in Set.Ioo y q, (β - cdf ψ y) :=
      setIntegral_mono_on hint_f hint_c measurableSet_Ioo fun u hu ↦
        sub_le_sub_left (monotone_cdf ψ hu.1.le) β
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hyq).le, smul_eq_mul, ← hsub] at hmono
    rw [slope_def_field, show (newsvendorProfit ψ β y - newsvendorProfit ψ β q) / (y - q) =
        (newsvendorProfit ψ β q - newsvendorProfit ψ β y) / (q - y) by
        have hne : q - y ≠ 0 := (sub_pos.mpr hyq).ne'
        have hne' : y - q ≠ 0 := (sub_neg.mpr hyq).ne
        field_simp; ring]
    exact (div_le_iff₀ (sub_pos.mpr hyq)).mpr (by linarith)

/-- First-order critical-fractile characterization of newsvendor maximizers: `q ≥ 0` maximizes
`newsvendorProfit ψ β` over
`[0, ∞)` if and only if `F_ψ(q⁻) ≤ β ≤ F_ψ(q)`. -/
theorem isMaxOn_newsvendorProfit_iff {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) {q : ℝ}
    (hq : q ∈ Set.Ici (0 : ℝ)) :
    IsMaxOn (newsvendorProfit ψ β) (Set.Ici 0) q ↔ leftCdf ψ q ≤ β ∧ β ≤ cdf ψ q := by
  have _ : IsProbabilityMeasure ψ := hψ.isProbabilityMeasure
  constructor
  · intro hmax
    have hright : β ≤ cdf ψ q := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp
        (newsvendorProfit_hasDerivWithinAt_right hψ hint β hq)
      rw [Set.Ici_sdiff_left] at hd
      have hle : ∀ᶠ y in 𝓝[>] q, slope (newsvendorProfit ψ β) q y ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyq : q < y := hy
        have hy0 : y ∈ Set.Ici (0 : ℝ) := hq.trans hyq.le
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax hy0)) (sub_pos.mpr hyq).le
      have hnonpos : β - cdf ψ q ≤ 0 := le_of_tendsto hd hle
      linarith
    have hleft : leftCdf ψ q ≤ β := by
      rcases eq_or_lt_of_le hq with rfl | hq_pos
      · rw [hψ.leftCdf_of_nonpos le_rfl]
        exact hβ.1
      · have hd := hasDerivWithinAt_iff_tendsto_slope.mp
          (newsvendorProfit_hasDerivWithinAt_left hψ hint β hq_pos)
        rw [Set.Iic_sdiff_right] at hd
        have hge : ∀ᶠ y in 𝓝[<] q, 0 ≤ slope (newsvendorProfit ψ β) q y := by
          filter_upwards [Ioo_mem_nhdsLT hq_pos] with y hy
          have hy0 : y ∈ Set.Ici (0 : ℝ) := hy.1.le
          rw [slope_def_field]
          exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax hy0)) (sub_neg.mpr hy.2).le
        have hnonneg : 0 ≤ β - leftCdf ψ q := ge_of_tendsto hd hge
        linarith
    exact ⟨hleft, hright⟩
  · rintro ⟨hleft, hright⟩ x hx
    change newsvendorProfit ψ β x ≤ newsvendorProfit ψ β q
    rcases le_or_gt q x with hqx | hxq
    · have hsub := newsvendorProfit_sub_eq_intervalIntegral hψ hint β q x
      have hint_nonpos : ∫ u in q..x, (β - cdf ψ u) ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hqx fun u hu ↦ ?_
        have hcu : β ≤ cdf ψ u := hright.trans (monotone_cdf ψ hu.1)
        linarith
      linarith
    · have hsub := newsvendorProfit_sub_eq_intervalIntegral hψ hint β x q
      rw [intervalIntegral.integral_of_le hxq.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
      have hint_nonneg : 0 ≤ ∫ u in Set.Ioo x q, (β - cdf ψ u) := by
        refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
        have hle : cdf ψ u ≤ leftCdf ψ q := by
          rw [leftCdf_apply, ← Measure.leftLim_cdf]
          exact (cdf ψ).mono.le_leftLim hu.2
        linarith
      linarith

/-- Combined critical-fractile lemma: concavity on
`[0, ∞)`, one-sided derivatives, and characterization of maximizers. -/
theorem newsvendor_critical_fractile {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ici 0) (newsvendorProfit ψ β) ∧
    (∀ q > 0, HasDerivWithinAt (newsvendorProfit ψ β) (β - leftCdf ψ q) (Set.Iic q) q) ∧
    (∀ q ≥ 0, HasDerivWithinAt (newsvendorProfit ψ β) (β - cdf ψ q) (Set.Ici q) q) ∧
    (∀ q ∈ Set.Ici (0 : ℝ),
      IsMaxOn (newsvendorProfit ψ β) (Set.Ici 0) q ↔ leftCdf ψ q ≤ β ∧ β ≤ cdf ψ q) :=
  ⟨newsvendorProfit_concaveOn hψ hint hβ,
   fun _ hq ↦ newsvendorProfit_hasDerivWithinAt_left hψ hint β hq,
   fun _ hq ↦ newsvendorProfit_hasDerivWithinAt_right hψ hint β hq,
   fun _ hq ↦ isMaxOn_newsvendorProfit_iff hψ hint hβ hq⟩

/-- Jensen bound for randomized newsvendor ordering rules: for any randomized ordering rule
`lam`, expected profit
under `lam` is at most the deterministic profit at its mean order quantity `∫ q, q ∂lam`. -/
theorem newsvendor_randomization {ψ lam : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hlam : IsRandomizedOrderRule lam) :
    randomizedNewsvendorProfit ψ β lam ≤ newsvendorProfit ψ β (∫ q, q ∂lam) := by
  have _ : IsProbabilityMeasure ψ := hψ.isProbabilityMeasure
  obtain ⟨hlam_nn, hlam_int⟩ := isRandomizedOrderRule_iff.mp hlam
  have _ : IsProbabilityMeasure lam := hlam_nn.isProbabilityMeasure
  rw [hlam.randomizedNewsvendorProfit_eq_integral ψ β]
  have hcont : Continuous (newsvendorProfit ψ β) := by
    have heq : newsvendorProfit ψ β =
        fun q ↦ β * (∫ d, d ∂ψ) - newsvendorCost ψ β (1 - β) q := by
      ext q
      exact newsvendorProfit_eq_sub_newsvendorCost hint β
    rw [heq]
    exact continuous_const.sub (continuous_newsvendorCost hint β (1 - β))
  have hlip := lipschitzWith_newsvendorCost hint β (1 - β)
  have hg_int : Integrable (newsvendorCost ψ β (1 - β)) lam := by
    refine ((integrable_const ‖newsvendorCost ψ β (1 - β) 0‖).add
      (hlam_int.norm.const_mul (‖β‖₊ ⊔ ‖1 - β‖₊ : ℝ))).mono'
      (continuous_newsvendorCost hint β (1 - β)).aestronglyMeasurable
      (ae_of_all lam fun q ↦ ?_)
    have hdist := hlip.dist_le_mul q 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
    have htri : |newsvendorCost ψ β (1 - β) q| ≤
        |newsvendorCost ψ β (1 - β) 0| + |newsvendorCost ψ β (1 - β) q -
          newsvendorCost ψ β (1 - β) 0| := by
      simpa only [add_sub_cancel] using abs_add_le (newsvendorCost ψ β (1 - β) 0)
        (newsvendorCost ψ β (1 - β) q - newsvendorCost ψ β (1 - β) 0)
    dsimp only [Pi.add_apply, id_eq]
    simp_rw [Real.norm_eq_abs]
    push_cast at hdist ⊢
    linarith
  have hp_int : Integrable (newsvendorProfit ψ β) lam := by
    have heq : newsvendorProfit ψ β =
        fun q ↦ β * (∫ d, d ∂ψ) - newsvendorCost ψ β (1 - β) q := by
      ext q
      exact newsvendorProfit_eq_sub_newsvendorCost hint β
    rw [heq]
    exact (integrable_const _).sub hg_int
  exact (newsvendorProfit_concaveOn hψ hint hβ).le_map_integral
    hcont.continuousOn isClosed_Ici hlam_nn.ae_nonneg hlam_int hp_int

/-! ### Binary Separator Newsvendor Optima and Impossibility Theorem -/

private lemma regime_params {β ε : ℝ} (hβ : β ∈ Set.Ico (1 / 2) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {B n : ℕ} (hB : 4 / (ε * (1 - β)) ≤ (B : ℝ))
    (hn : max (2 * (B : ℝ)) (2 / (1 - β)) < (n : ℝ)) :
    3 ≤ B ∧ 3 ≤ n ∧ 4 ≤ n ∧ β < 1 - 2 / (n : ℝ) ∧ 1 < ε * (B : ℝ) ∧
      2 * (B : ℝ) < (n : ℝ) ∧ 4 ≤ ε * (B : ℝ) * (1 - β) := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1β_le : 1 - β ≤ 1 / 2 := by linarith [hβ.1]
  have heps1β_pos : 0 < ε * (1 - β) := mul_pos hε.1 h1β_pos
  have h4le : 4 ≤ ε * (B : ℝ) * (1 - β) := by
    have hmul := (div_le_iff₀ heps1β_pos).mp hB
    nlinarith
  have hepsB_ge8 : 8 ≤ ε * (B : ℝ) := by nlinarith
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hB_ge8 : (8 : ℝ) ≤ (B : ℝ) := by
    have : ε * (B : ℝ) ≤ 1 * (B : ℝ) := mul_le_mul_of_nonneg_right hε.2.le hB_nn
    linarith
  have hB3 : 3 ≤ B := by
    have : (3 : ℝ) ≤ (B : ℝ) := by linarith
    exact mod_cast this
  have h2Bn : 2 * (B : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn_gt16 : (16 : ℝ) < (n : ℝ) := by linarith
  have hn4 : 4 ≤ n := by
    have : (4 : ℝ) ≤ (n : ℝ) := by linarith
    exact mod_cast this
  have hn3 : 3 ≤ n := by omega
  have hnb : 2 / (1 - β) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hβ_lt : β < 1 - 2 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by linarith
    have hdiv : 2 / (n : ℝ) < 1 - β := by
      rw [div_lt_iff₀ hn_pos]
      have hdiv' := (div_lt_iff₀ h1β_pos).mp hnb
      linarith
    linarith
  exact ⟨hB3, hn3, hn4, hβ_lt, by linarith, h2Bn, h4le⟩

private lemma newsvendorProfit_binaryMu_eq_of_le {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (β : ℝ)
    {q : ℝ} (hq : q ≤ (B : ℝ)) :
    newsvendorProfit (binaryMu n B) β q = β * q := by
  have _ : IsProbabilityMeasure (binaryMu n B) :=
    (isNonnegDist_binaryMu hn hB).isProbabilityMeasure
  have hae : ∀ᵐ d ∂binaryMu n B, (B : ℝ) ≤ d := by
    rw [ae_iff]
    have hset : {d : ℝ | ¬ (B : ℝ) ≤ d} = Set.Iio (B : ℝ) := by
      ext d
      simp
    rw [hset]
    exact binaryMu_Iio_B hn hB
  have hmin : ∫ d, min d q ∂binaryMu n B = q := by
    calc ∫ d, min d q ∂binaryMu n B
        = ∫ _ : ℝ, q ∂binaryMu n B :=
          integral_congr_ae (hae.mono fun d hd ↦ min_eq_right (hq.trans hd))
      _ = q := by simp
  rw [newsvendorProfit_apply, hmin]
  ring

private lemma newsvendorProfit_binaryNu_eq_of_le {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (β : ℝ)
    {q : ℝ} (hq : q ≤ 1) :
    newsvendorProfit (binaryNu n B) β q = β * q := by
  have _ : IsProbabilityMeasure (binaryNu n B) :=
    (isNonnegDist_binaryNu hn hB).isProbabilityMeasure
  have hae : ∀ᵐ d ∂binaryNu n B, (1 : ℝ) ≤ d := by
    rw [ae_iff]
    have hset : {d : ℝ | ¬ (1 : ℝ) ≤ d} = Set.Iio (1 : ℝ) := by
      ext d
      simp
    rw [hset]
    exact binaryNu_Iio_one hn hB
  have hmin : ∫ d, min d q ∂binaryNu n B = q := by
    calc ∫ d, min d q ∂binaryNu n B
        = ∫ _ : ℝ, q ∂binaryNu n B :=
          integral_congr_ae (hae.mono fun d hd ↦ min_eq_right (hq.trans hd))
      _ = q := by simp
  rw [newsvendorProfit_apply, hmin]
  ring

/-- Unique optimal newsvendor order quantities and profits on the binary separator pair: under
the quantitative parameter regime, `B` uniquely
maximizes `newsvendorProfit (binaryMu n B) β` with value `β * B`, and `1` uniquely maximizes
`newsvendorProfit (binaryNu n B) β` with value `β`. -/
theorem newsvendor_optima {β ε : ℝ} (hβ : β ∈ Set.Ico (1 / 2) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {B n : ℕ} (hB : 4 / (ε * (1 - β)) ≤ (B : ℝ))
    (hn : max (2 * (B : ℝ)) (2 / (1 - β)) < (n : ℝ)) :
    (∀ q ≥ 0, IsMaxOn (newsvendorProfit (binaryMu n B) β) (Set.Ici 0) q ↔ q = (B : ℝ)) ∧
    optNewsvendorProfit (binaryMu n B) β = β * (B : ℝ) ∧
    (∀ q ≥ 0, IsMaxOn (newsvendorProfit (binaryNu n B) β) (Set.Ici 0) q ↔ q = 1) ∧
    optNewsvendorProfit (binaryNu n B) β = β := by
  obtain ⟨hB3, hn3, _, hβ_lt, _, _, _⟩ := regime_params hβ hε hB hn
  have hβ_cc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2.le⟩
  have hμ_nn := isNonnegDist_binaryMu hn3 hB3
  have hν_nn := isNonnegDist_binaryNu hn3 hB3
  have _ : IsProbabilityMeasure (binaryMu n B) := hμ_nn.isProbabilityMeasure
  have _ : IsProbabilityMeasure (binaryNu n B) := hν_nn.isProbabilityMeasure
  have hμ_int := (hasAllMoments_binaryMu hn3 hB3).integrable_id
  have hν_int := (hasAllMoments_binaryNu hn3 hB3).integrable_id
  have hcdf_μ_pos : β < cdf (binaryMu n B) (B : ℝ) :=
    lt_of_lt_of_le hβ_lt
      ((one_sub_two_div_le_one_sub_inv_sq hn3 hB3).trans (cdf_binaryMu_B hn3 hB3))
  have hcdf_ν_pos : β < cdf (binaryNu n B) 1 :=
    lt_of_lt_of_le hβ_lt (cdf_binaryNu_one hn3 hB3)
  have hmax_μ : ∀ q ≥ 0,
      IsMaxOn (newsvendorProfit (binaryMu n B) β) (Set.Ici 0) q ↔ q = (B : ℝ) := by
    intro q hq
    rw [isMaxOn_newsvendorProfit_iff hμ_nn hμ_int hβ_cc hq]
    constructor
    · rintro ⟨hl, hr⟩
      rcases lt_trichotomy q (B : ℝ) with hlt | rfl | hgt
      · have h0 : cdf (binaryMu n B) q = 0 := cdf_binaryMu_of_lt_B hn3 hB3 hlt
        linarith [hβ.1]
      · rfl
      · have hle : cdf (binaryMu n B) (B : ℝ) ≤ leftCdf (binaryMu n B) q := by
          rw [cdf_eq_real, leftCdf_apply]
          exact measureReal_mono (Iic_subset_Iio.mpr hgt)
        linarith
    · rintro rfl
      rw [leftCdf_binaryMu_B hn3 hB3]
      exact ⟨hβ_cc.1, hcdf_μ_pos.le⟩
  have hmax_ν : ∀ q ≥ 0,
      IsMaxOn (newsvendorProfit (binaryNu n B) β) (Set.Ici 0) q ↔ q = 1 := by
    intro q hq
    rw [isMaxOn_newsvendorProfit_iff hν_nn hν_int hβ_cc hq]
    constructor
    · rintro ⟨hl, hr⟩
      rcases lt_trichotomy q 1 with hlt | rfl | hgt
      · have h0 : cdf (binaryNu n B) q = 0 := cdf_binaryNu_of_lt_one hn3 hB3 hlt
        linarith [hβ.1]
      · rfl
      · have hle : cdf (binaryNu n B) 1 ≤ leftCdf (binaryNu n B) q := by
          rw [cdf_eq_real, leftCdf_apply]
          exact measureReal_mono (Iic_subset_Iio.mpr hgt)
        linarith
    · rintro rfl
      rw [leftCdf_binaryNu_one hn3 hB3]
      exact ⟨hβ_cc.1, hcdf_ν_pos.le⟩
  have hopt_μ : optNewsvendorProfit (binaryMu n B) β = β * (B : ℝ) := by
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have his := (hmax_μ (B : ℝ) hB0).mpr rfl
    have hval : newsvendorProfit (binaryMu n B) β (B : ℝ) = β * (B : ℝ) :=
      newsvendorProfit_binaryMu_eq_of_le hn3 hB3 β le_rfl
    have hgr : IsGreatest (newsvendorProfit (binaryMu n B) β '' Ici 0) (β * (B : ℝ)) := by
      refine ⟨⟨(B : ℝ), hB0, hval⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact (his hq).trans_eq hval
    rw [optNewsvendorProfit_apply, hgr.csSup_eq]
  have hopt_ν : optNewsvendorProfit (binaryNu n B) β = β := by
    have h10 : (0 : ℝ) ≤ (1 : ℝ) := zero_le_one
    have his := (hmax_ν 1 h10).mpr rfl
    have hval : newsvendorProfit (binaryNu n B) β 1 = β := by
      simpa only [mul_one] using newsvendorProfit_binaryNu_eq_of_le hn3 hB3 β le_rfl
    have hgr : IsGreatest (newsvendorProfit (binaryNu n B) β '' Ici 0) β := by
      refine ⟨⟨1, h10, hval⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact (his hq).trans_eq hval
    rw [optNewsvendorProfit_apply, hgr.csSup_eq]
  exact ⟨hmax_μ, hopt_μ, hmax_ν, hopt_ν⟩

/-- Newsvendor impossibility under moment ambiguity: under the
quantitative binary-separator regime, no randomized ordering rule can simultaneously achieve an
`ε`-fraction of the optimal deterministic profits under both `binaryMu n B` and `binaryNu n B`. -/
theorem newsvendor_impossibility {β ε : ℝ} (hβ : β ∈ Set.Ico (1 / 2) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {B n : ℕ} (hB : 4 / (ε * (1 - β)) ≤ (B : ℝ))
    (hn : max (2 * (B : ℝ)) (2 / (1 - β)) < (n : ℝ))
    {lam : Measure ℝ} (hlam : IsRandomizedOrderRule lam) :
    min (randomizedNewsvendorProfit (binaryMu n B) β lam / optNewsvendorProfit (binaryMu n B) β)
        (randomizedNewsvendorProfit (binaryNu n B) β lam / optNewsvendorProfit (binaryNu n B) β) <
      ε := by
  obtain ⟨hB3, hn3, _, hβ_lt, h1lt, h2Bn, h4le⟩ := regime_params hβ hε hB hn
  have hβ_cc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2.le⟩
  have hβ_pos : 0 < β := by linarith [hβ.1]
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    have : (3 : ℝ) ≤ (B : ℝ) := mod_cast hB3
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hμ_nn := isNonnegDist_binaryMu hn3 hB3
  have hν_nn := isNonnegDist_binaryNu hn3 hB3
  have _ : IsProbabilityMeasure (binaryMu n B) := hμ_nn.isProbabilityMeasure
  have _ : IsProbabilityMeasure (binaryNu n B) := hν_nn.isProbabilityMeasure
  have hμ_int := (hasAllMoments_binaryMu hn3 hB3).integrable_id
  have hν_int := (hasAllMoments_binaryNu hn3 hB3).integrable_id
  obtain ⟨_, hopt_μ, _, hopt_ν⟩ := newsvendor_optima hβ hε hB hn
  let qbar : ℝ := ∫ q, q ∂lam
  have hμ_rand : randomizedNewsvendorProfit (binaryMu n B) β lam ≤
      newsvendorProfit (binaryMu n B) β qbar :=
    newsvendor_randomization hμ_nn hμ_int hβ_cc hlam
  have hν_rand : randomizedNewsvendorProfit (binaryNu n B) β lam ≤
      newsvendorProfit (binaryNu n B) β qbar :=
    newsvendor_randomization hν_nn hν_int hβ_cc hlam
  rw [min_lt_iff]
  rcases lt_or_ge qbar (ε * (B : ℝ)) with hlt | hge
  · left
    have hqB : qbar ≤ (B : ℝ) := by
      have : ε * (B : ℝ) ≤ 1 * (B : ℝ) := mul_le_mul_of_nonneg_right hε.2.le hB_pos.le
      linarith
    have hval : newsvendorProfit (binaryMu n B) β qbar = β * qbar :=
      newsvendorProfit_binaryMu_eq_of_le hn3 hB3 β hqB
    rw [hopt_μ]
    calc randomizedNewsvendorProfit (binaryMu n B) β lam / (β * (B : ℝ))
        ≤ (β * qbar) / (β * (B : ℝ)) :=
          div_le_div_of_nonneg_right (hμ_rand.trans_eq hval) (mul_pos hβ_pos hB_pos).le
      _ = qbar / (B : ℝ) := mul_div_mul_left qbar (B : ℝ) hβ_pos.ne'
      _ < (ε * (B : ℝ)) / (B : ℝ) := div_lt_div_of_pos_right hlt hB_pos
      _ = ε := mul_div_cancel_right₀ ε hB_pos.ne'
  · right
    have hdecr : newsvendorProfit (binaryNu n B) β qbar ≤
        newsvendorProfit (binaryNu n B) β (ε * (B : ℝ)) := by
      have hsub := newsvendorProfit_sub_eq_intervalIntegral hν_nn hν_int β (ε * (B : ℝ)) qbar
      have hint_nonpos : ∫ u in (ε * (B : ℝ))..qbar, (β - cdf (binaryNu n B) u) ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hge fun u hu ↦ ?_
        have h1u : 1 ≤ u := h1lt.le.trans hu.1
        have hcdf : 1 - 2 / (n : ℝ) ≤ cdf (binaryNu n B) u :=
          (cdf_binaryNu_one hn3 hB3).trans (monotone_cdf (binaryNu n B) h1u)
        linarith
      linarith
    have h1val : newsvendorProfit (binaryNu n B) β 1 = β := by
      simpa only [mul_one] using newsvendorProfit_binaryNu_eq_of_le hn3 hB3 β le_rfl
    have heps_sub := newsvendorProfit_sub_eq_intervalIntegral hν_nn hν_int β 1 (ε * (B : ℝ))
    have hint_le : ∫ u in (1 : ℝ)..(ε * (B : ℝ)), (β - cdf (binaryNu n B) u) ≤
        (ε * (B : ℝ) - 1) * (β - (1 - 2 / (n : ℝ))) := by
      have hi1 : IntervalIntegrable (fun u ↦ β - cdf (binaryNu n B) u) volume 1 (ε * (B : ℝ)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h1lt.le).mpr
          (integrableOn_sub_cdf (ψ := binaryNu n B) β 1 (ε * (B : ℝ)))
      have hi2 : IntervalIntegrable (fun _ : ℝ ↦ β - (1 - 2 / (n : ℝ))) volume 1 (ε * (B : ℝ)) :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on h1lt.le hi1 hi2 fun u hu ↦ by
        have hcdf : 1 - 2 / (n : ℝ) ≤ cdf (binaryNu n B) u :=
          (cdf_binaryNu_one hn3 hB3).trans (monotone_cdf (binaryNu n B) hu.1)
        linarith
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
    have hneg_alg : β + (ε * (B : ℝ) - 1) * (β - (1 - 2 / (n : ℝ))) < 0 := by
      have h2Bn_div : 2 * (B : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr h2Bn
      have h2epsB : 2 * (ε * (B : ℝ)) / (n : ℝ) < ε := by
        calc 2 * (ε * (B : ℝ)) / (n : ℝ)
            = ε * (2 * (B : ℝ) / (n : ℝ)) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left h2Bn_div hε.1
          _ = ε := mul_one ε
      have hid : β + (ε * (B : ℝ) - 1) * (β - (1 - 2 / (n : ℝ))) =
          1 - 2 / (n : ℝ) + 2 * (ε * (B : ℝ)) / (n : ℝ) - ε * (B : ℝ) * (1 - β) := by
        ring
      rw [hid]
      have h2n_pos : 0 < 2 / (n : ℝ) := by positivity
      linarith [hε.2]
    have hν_neg : randomizedNewsvendorProfit (binaryNu n B) β lam < 0 := by
      linarith [hν_rand, hdecr, heps_sub, h1val, hint_le, hneg_alg]
    rw [hopt_ν]
    exact (div_neg_of_neg_of_pos hν_neg hβ_pos).trans hε.1

/-- Non-degenerate witness exhibiting a randomized ordering rule `lam` that is not a Dirac point
mass. -/
theorem exists_nontrivial_isRandomizedOrderRule :
    ∃ lam : Measure ℝ, IsRandomizedOrderRule lam ∧ ∀ c : ℝ, lam ≠ Measure.dirac c := by
  refine ⟨binaryNu 4 3,
    isRandomizedOrderRule_iff.mpr ⟨isNonnegDist_binaryNu (by omega) (by omega),
      (hasAllMoments_binaryNu (by omega) (by omega)).integrable_id⟩,
    fun c hc ↦ ?_⟩
  by_cases h1 : c = 1
  · have hge := binaryNuProb_two_ge (n := 4) (B := 3) (by omega) (by omega)
    have hreal := binaryNu_real_singleton (n := 4) (B := 3) (by omega) (by omega) 2
    rw [binaryNode_two, hc, measureReal_def, Measure.dirac_apply' c (measurableSet_singleton _),
      Set.indicator_of_notMem (by norm_num [h1]), ENNReal.toReal_zero] at hreal
    norm_num at hreal hge
    linarith
  · have hge := binaryNuProb_zero_ge (n := 4) (B := 3) (by omega) (by omega)
    have hreal := binaryNu_real_singleton (n := 4) (B := 3) (by omega) (by omega) 0
    rw [binaryNode_zero, hc, measureReal_def, Measure.dirac_apply' c (measurableSet_singleton _),
      Set.indicator_of_notMem (by simp [h1]), ENNReal.toReal_zero] at hreal
    norm_num at hreal hge
    linarith

end Papers.arxiv_2609_31090
