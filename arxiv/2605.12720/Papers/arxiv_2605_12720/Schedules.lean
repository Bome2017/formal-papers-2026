module

/- Source paper attribution (adapted work):
   Authors: Ashwin Ram and Aaditya Ramdas.
   Title: "Optimal sequential tests yield log-optimal e-processes", arXiv:2605.12720 (v1),
   https://arxiv.org/abs/2605.12720v1. Copyright (c) 2026 Ashwin Ram and Aaditya Ramdas.
   Source paper license: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per
   Section 5 (Disclaimer of Warranties and Limitation of Liability).
   Adaptation: This Lean 4 module is an AI-generated formalization adapted from the source
   preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_12720.Aggregation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Explicit Schedules and the Weighted Dyadic Improvement

This module formalizes the concrete schedule constructions and the weighted dyadic full-rate
construction from Section 4.1 and Appendix D of Ram and Ramdas (2026):

- **Dyadic unweighted schedule**: for `α_k = 2^{-k}`
  (`b_k = k log 2`), the unweighted count `E_t = ∑_{k=1}^∞ 1{τ_{2^{-k}} ≤ t}` is a valid
  composite e-process with zero asymptotic logarithmic growth rate `log E_t / t → 0`.
- **Power-law unweighted schedules**: for `ε > 0` and
  `α_k = c_ε k^{-(1+ε)}`, the unweighted count `B_t^{(ε)}` is a valid composite e-process with
  asymptotic logarithmic growth rate `I / (1 + ε)`.
- **Log-power unweighted schedules**: for `p > 1` and `k₀ ≥ 3`,
  `S_p = ∑_{k ≥ k₀} (k (log k)^p)^{-1} < ∞`, and `α_k = c_p / (k (log k)^p)` yields a valid
  shifted unweighted count `B_t^{(p)}` achieving full logarithmic growth rate `I`.
- **Iterated-logarithm unweighted schedule**: for `k₀ ≥ 16`,
  `S_⋆ = ∑_{k ≥ k₀} (k log k (log log k)^2)^{-1} < ∞`, and `γ_k = c_⋆ / (k log k (log log k)^2)`
  yields a valid shifted unweighted count `G_t` achieving full logarithmic growth rate `I`.
- **Weighted dyadic improvement**: keeping dyadic levels
  `α_k = 2^{-k}` while assigning weights `w_k = (6 / π^2) (2^k / k^2)` gives a valid composite
  e-process `M_t^{dy}` whose cumulative weight profile has exponent `ρ = 1`, achieving full
  asymptotic logarithmic growth rate `log M_t^{dy} / t → I`.

## Main declarations

- `Papers.arxiv_2605_12720.dyadicLevel`, `Papers.arxiv_2605_12720.dyadicLevel_isLevelSchedule`,
  `Papers.arxiv_2605_12720.dyadicCountProcess_isCompositeEProcess`,
  `Papers.arxiv_2605_12720.dyadicCountProcess_hasLogGrowthAE`
- `Papers.arxiv_2605_12720.powerLawNorm`, `Papers.arxiv_2605_12720.powerLawLevel`,
  `Papers.arxiv_2605_12720.powerLawCountProcess_isCompositeEProcess`,
  `Papers.arxiv_2605_12720.powerLawCountProcess_hasLogGrowthAE`
- `Papers.arxiv_2605_12720.logPSeriesSum`, `Papers.arxiv_2605_12720.logPLevel`,
  `Papers.arxiv_2605_12720.summable_logPTerm`,
  `Papers.arxiv_2605_12720.logPLevel_isCompositeEProcess`,
  `Papers.arxiv_2605_12720.logPLevel_hasLogGrowthAE`
- `Papers.arxiv_2605_12720.iteratedLogSeriesSum`, `Papers.arxiv_2605_12720.iteratedLogLevel`,
  `Papers.arxiv_2605_12720.summable_iteratedLogTerm`,
  `Papers.arxiv_2605_12720.iteratedLogLevel_isCompositeEProcess`,
  `Papers.arxiv_2605_12720.iteratedLogLevel_hasLogGrowthAE`
- `Papers.arxiv_2605_12720.weightedDyadicWeight`,
  `Papers.arxiv_2605_12720.weightedDyadicProcess`,
  `Papers.arxiv_2605_12720.weightedDyadicRealProcess`,
  `Papers.arxiv_2605_12720.weightedDyadicRealProcess_isCompositeEProcess`,
  `Papers.arxiv_2605_12720.weightedDyadicProfile_hasProfileExponent`,
  `Papers.arxiv_2605_12720.weightedDyadicProcess_hasLogGrowthAE`

## Source correspondence

From `neurips_2026.tex`:

- `\label{prop:dyadic-count}`: `dyadicLevel`, `dyadicCountProcess_isCompositeEProcess`,
  `dyadicCountProcess_hasLogGrowthAE`.
- `\label{prop:power-law}`: `powerLawNorm`, `powerLawLevel`,
  `powerLawCountProcess_isCompositeEProcess`, `powerLawCountProcess_hasLogGrowthAE`.
- `\label{cor:logp}`: `logPSeriesSum`, `logPLevel`, `summable_logPTerm`,
  `logPLevel_isCompositeEProcess`, `logPLevel_hasLogGrowthAE`.
- `\label{cor:gamma}`: `iteratedLogSeriesSum`, `iteratedLogLevel`, `summable_iteratedLogTerm`,
  `iteratedLogLevel_isCompositeEProcess`, `iteratedLogLevel_hasLogGrowthAE`.
- `\label{prop:weighted-dyadic}`, `\label{eq:Dy}`: `weightedDyadicWeight`,
  `weightedDyadicProcess`, `weightedDyadicRealProcess`,
  `weightedDyadicRealProcess_isCompositeEProcess`, `weightedDyadicProfile_hasProfileExponent`,
  `weightedDyadicProcess_hasLogGrowthAE`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12720

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Dyadic unweighted schedule -/

section DyadicSchedule

/-- The dyadic significance level schedule `α_k = 2^{-k}`. -/
noncomputable def dyadicLevel (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ))

lemma dyadicLevel_def : dyadicLevel = fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) := rfl

@[simp, grind =]
lemma dyadicLevel_apply (k : ℕ) : dyadicLevel k = (2 : ℝ) ^ (-(k : ℤ)) := rfl

lemma dyadicLevel_eq_inv_pow (k : ℕ) : dyadicLevel k = ((2 : ℝ) ^ k)⁻¹ := by
  rw [dyadicLevel_apply, zpow_neg, zpow_natCast]

lemma dyadicLevel_pos (k : ℕ) : 0 < dyadicLevel k := by
  rw [dyadicLevel_apply]; positivity

lemma logLevel_dyadicLevel (k : ℕ) : logLevel dyadicLevel k = (k : ℝ) * Real.log 2 := by
  rw [logLevel_eq_neg_log, dyadicLevel_apply, Real.log_zpow]
  push_cast
  ring

/-- `dyadicLevel` is a decreasing level schedule converging to `0`. -/
theorem dyadicLevel_isLevelSchedule : IsLevelSchedule dyadicLevel := by
  refine ⟨fun k hk ↦ ⟨dyadicLevel_pos k, ?_⟩, ?_, ?_⟩
  · rw [dyadicLevel_eq_inv_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
  · intro j _ k _ hjk
    rw [dyadicLevel_eq_inv_pow, dyadicLevel_eq_inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hjk)
  · have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact (tendsto_inv_atTop_zero.comp hpow).congr fun k ↦ (dyadicLevel_eq_inv_pow k).symm

/-- `dyadicLevel` together with unit weights `w_k ≡ 1` forms a subprobability weight sequence
since `∑_{k=1}^∞ 2^{-k} = 1`. -/
theorem dyadicLevel_isSubprobWeightSeq :
    IsSubprobWeightSeq dyadicLevel (fun _ ↦ 1) := by
  rw [isSubprobWeightSeq_iff_summable_tsum fun k _ ↦ (dyadicLevel_pos k).le]
  let f : ℕ → ℝ := fun k ↦ if 1 ≤ k then 1 * dyadicLevel k else 0
  have hg : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) := by
    have h12 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine h12.congr fun k ↦ ?_
    rw [one_div, inv_pow]
  have hf_sum : Summable f := by
    refine hg.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    · by_cases hk : 1 ≤ k
      · simp only [f, hk, ↓reduceIte, one_mul]; exact (dyadicLevel_pos k).le
      · simp only [f, hk, ↓reduceIte, le_rfl]
    · by_cases hk : 1 ≤ k
      · simp only [f, hk, ↓reduceIte, dyadicLevel_eq_inv_pow, one_mul, le_rfl]
      · simp only [f, hk, ↓reduceIte]; positivity
  refine ⟨fun _ _ ↦ zero_le_one, hf_sum, ?_⟩
  rw [hf_sum.tsum_eq_zero_add]
  simp only [f, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_add]
  have hshift : (fun n : ℕ ↦ 1 * dyadicLevel (n + 1)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [one_mul, dyadicLevel_eq_inv_pow, pow_succ', mul_inv, one_div]
    ring_nf
    congr 1
    rw [one_div]
  have h1le (b : ℕ) : (if 1 ≤ b + 1 then 1 * dyadicLevel (b + 1) else 0) =
      1 * dyadicLevel (b + 1) := by
    split_ifs with h
    · rfl
    · omega
  simp_rw [h1le]
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **Unweighted dyadic e-process validity**: for `α_k = 2^{-k}`,
the unweighted counting process `countRealProcess τ` is a composite e-process for `P₀`. -/
theorem dyadicCountProcess_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {τ : ℕ → Ω → WithTop ℕ}
    (hτ : IsSequentialTestFamily ℱ P₀ dyadicLevel τ) :
    IsCompositeEProcess (countRealProcess τ) ℱ P₀ :=
  countRealProcess_isCompositeEProcess hτ dyadicLevel_isSubprobWeightSeq

/-- **Unweighted dyadic zero asymptotic log-growth**: when
`τ_{2^{-k}} / (k log 2) → 1 / I` `Q`-almost surely (`0 < I`), the unweighted dyadic count process
has asymptotic logarithmic growth rate `0`. -/
theorem dyadicCountProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {τ : ℕ → Ω → WithTop ℕ} {I : ℝ} (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (fun k : ℕ ↦ (k : ℝ) * Real.log 2) I τ) :
    HasLogGrowthAE Q (countProcess τ) 0 := by
  have hAO' : HasAlmostSureRate Q (logLevel dyadicLevel) I τ := by
    have heq : logLevel dyadicLevel = fun k : ℕ ↦ (k : ℝ) * Real.log 2 := by
      ext k; exact logLevel_dyadicLevel k
    rwa [heq]
  have hdiv_top : Tendsto (fun k : ℕ ↦ logLevel dyadicLevel k / Real.log (k : ℝ)) atTop atTop := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbase0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hbase : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
      have hgt : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝[>] 0) := by
        rw [nhdsWithin, tendsto_inf]
        refine ⟨hbase0, tendsto_principal.mpr ?_⟩
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
      exact (tendsto_inv_nhdsGT_zero.comp hgt).congr fun x ↦ inv_div _ _
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) / Real.log (k : ℝ)) * Real.log 2) atTop atTop :=
      (hbase.comp tendsto_natCast_atTop_atTop).atTop_mul_const hlog2
    refine h1.congr fun k ↦ ?_
    simp only [logLevel_dyadicLevel]
    ring
  exact countProcess_hasLogGrowthAE_zero_of_tendsto_div_log_atTop
    dyadicLevel_isLevelSchedule dyadicLevel_isSubprobWeightSeq hI hAO' hdiv_top

end DyadicSchedule

/-! ### Power-law unweighted schedules -/

section PowerLawSchedule

/-- The normalizing constant `c_ε = (∑_{k=1}^∞ k^{-(1+ε)})⁻¹` for `ε > 0`. -/
noncomputable def powerLawNorm (ε : ℝ) : ℝ :=
  (∑' k : ℕ, if 1 ≤ k then (k : ℝ) ^ (-(1 + ε)) else 0)⁻¹

lemma powerLawNorm_def (ε : ℝ) :
    powerLawNorm ε = (∑' k : ℕ, if 1 ≤ k then (k : ℝ) ^ (-(1 + ε)) else 0)⁻¹ := rfl

@[simp, grind =]
lemma powerLawNorm_apply (ε : ℝ) :
    powerLawNorm ε = (∑' k : ℕ, if 1 ≤ k then (k : ℝ) ^ (-(1 + ε)) else 0)⁻¹ := rfl

/-- The power-law level schedule `α_k = c_ε k^{-(1+ε)}` for `ε > 0`. -/
noncomputable def powerLawLevel (ε : ℝ) (k : ℕ) : ℝ :=
  powerLawNorm ε * (k : ℝ) ^ (-(1 + ε))

lemma powerLawLevel_def (ε : ℝ) :
    powerLawLevel ε = fun k : ℕ ↦ powerLawNorm ε * (k : ℝ) ^ (-(1 + ε)) := rfl

@[simp, grind =]
lemma powerLawLevel_apply (ε : ℝ) (k : ℕ) :
    powerLawLevel ε k = powerLawNorm ε * (k : ℝ) ^ (-(1 + ε)) := rfl

private lemma summable_powerLawTerm {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) ^ (-(1 + ε)) else 0) := by
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine hsum.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]; positivity
    · simp [hk]
  · by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte, Real.rpow_neg (Nat.cast_nonneg k), le_rfl]
    · simp only [hk, ↓reduceIte]; positivity

private lemma powerLawNorm_pos {ε : ℝ} (hε : 0 < ε) : 0 < powerLawNorm ε := by
  rw [powerLawNorm_apply, inv_pos]
  refine (summable_powerLawTerm hε).tsum_pos (fun k ↦ ?_) 1 ?_
  · by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]; positivity
    · simp only [hk, ↓reduceIte, le_rfl]
  · simp

/-- `powerLawLevel ε` is a decreasing level schedule converging to `0` for any `ε > 0`. -/
theorem powerLawLevel_isLevelSchedule {ε : ℝ} (hε : 0 < ε) :
    IsLevelSchedule (powerLawLevel ε) := by
  have hc_pos : 0 < powerLawNorm ε := powerLawNorm_pos hε
  let s : ℕ → ℝ := fun k ↦ if 1 ≤ k then (k : ℝ) ^ (-(1 + ε)) else 0
  have hs_sum : Summable s := summable_powerLawTerm hε
  refine ⟨fun k hk ↦ ⟨mul_pos hc_pos (by positivity), ?_⟩, ?_, ?_⟩
  · have hpair : s k + s (k + 1) ≤ ∑' j : ℕ, s j := by
      have hdisj : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
      simpa [Finset.sum_pair hdisj] using
        hs_sum.sum_le_tsum ({k, k + 1} : Finset ℕ) (fun j _ ↦ by
          by_cases hj : 1 ≤ j
          · simp only [s, hj, ↓reduceIte]; positivity
          · simp only [s, hj, ↓reduceIte, le_rfl])
    have hs_next : 0 < s (k + 1) := by
      dsimp only [s]
      split_ifs with h
      · positivity
      · omega
    have hlt : (k : ℝ) ^ (-(1 + ε)) < ∑' j : ℕ, s j := by
      have : s k < ∑' j : ℕ, s j := by linarith
      simpa [s, hk] using this
    have htsum_pos : 0 < ∑' j : ℕ, s j := by
      dsimp only [s]
      simpa only [powerLawNorm_apply, inv_pos] using hc_pos
    rw [powerLawLevel_apply, powerLawNorm_apply, inv_mul_eq_div, div_lt_one htsum_pos]
    exact hlt
  · intro j hj k hk hjk
    have hj' : 1 ≤ j := hj
    rw [powerLawLevel_apply, powerLawLevel_apply]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [Real.rpow_neg (Nat.cast_nonneg j), Real.rpow_neg (Nat.cast_nonneg k)]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hjk) (by linarith))
  · have hlim0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (1 + ε))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + ε)).comp tendsto_natCast_atTop_atTop)
    have hmul : Tendsto (fun k : ℕ ↦ powerLawNorm ε * ((k : ℝ) ^ (1 + ε))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim0.const_mul (powerLawNorm ε)
    refine hmul.congr fun k ↦ ?_
    rw [powerLawLevel_apply, Real.rpow_neg (Nat.cast_nonneg k)]

/-- `powerLawLevel ε` with unit weights `w_k ≡ 1` is a subprobability weight sequence. -/
theorem powerLawLevel_isSubprobWeightSeq {ε : ℝ} (hε : 0 < ε) :
    IsSubprobWeightSeq (powerLawLevel ε) (fun _ ↦ 1) := by
  have hc_pos : 0 < powerLawNorm ε := powerLawNorm_pos hε
  rw [isSubprobWeightSeq_iff_summable_tsum (α := powerLawLevel ε)
    fun k _ ↦ mul_nonneg hc_pos.le (by positivity)]
  let s : ℕ → ℝ := fun k ↦ if 1 ≤ k then (k : ℝ) ^ (-(1 + ε)) else 0
  have hs_sum : Summable s := summable_powerLawTerm hε
  let f : ℕ → ℝ := fun k ↦ if 1 ≤ k then 1 * powerLawLevel ε k else 0
  have hf_eq : f = fun k ↦ powerLawNorm ε * s k := by
    ext k; by_cases hk : 1 ≤ k <;> simp [f, s, hk]
  have hf_sum : Summable f := by rw [hf_eq]; exact hs_sum.mul_left _
  refine ⟨fun _ _ ↦ zero_le_one, hf_sum, ?_⟩
  have htsum_ne : (∑' k : ℕ, s k) ≠ 0 := by
    rw [powerLawNorm_apply] at hc_pos
    intro h
    dsimp only [s] at h
    rw [h, inv_zero] at hc_pos
    exact lt_irrefl 0 hc_pos
  change ∑' k : ℕ, f k ≤ 1
  rw [hf_eq, tsum_mul_left, powerLawNorm_apply, inv_mul_cancel₀ htsum_ne]

/-- **Power-law e-process validity**: for `ε > 0`, the unweighted
counting process `countRealProcess τ` at levels `powerLawLevel ε` is a composite e-process. -/
theorem powerLawCountProcess_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {ε : ℝ} {τ : ℕ → Ω → WithTop ℕ}
    (hε : 0 < ε) (hτ : IsSequentialTestFamily ℱ P₀ (powerLawLevel ε) τ) :
    IsCompositeEProcess (countRealProcess τ) ℱ P₀ :=
  countRealProcess_isCompositeEProcess hτ (powerLawLevel_isSubprobWeightSeq hε)

/-- **Power-law logarithmic growth**: for `ε > 0` and `I > 0`,
if `HasAlmostSureRate Q (logLevel (powerLawLevel ε)) I τ`, then `countProcess τ` achieves
almost-sure logarithmic growth rate `I / (1 + ε)`. -/
theorem powerLawCountProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {ε I : ℝ} {τ : ℕ → Ω → WithTop ℕ} (hε : 0 < ε) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel (powerLawLevel ε)) I τ) :
    HasLogGrowthAE Q (countProcess τ) (I / (1 + ε)) := by
  have hc_pos : 0 < powerLawNorm ε := powerLawNorm_pos hε
  have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun k : ℕ ↦ logLevel (powerLawLevel ε) k / Real.log (k : ℝ))
      atTop (𝓝 (1 + ε)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 + ε) - Real.log (powerLawNorm ε) / Real.log (k : ℝ))
        atTop (𝓝 ((1 + ε) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_nat)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogk_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (Nat.one_lt_cast.mpr (by omega))).ne'
    have hlogα : logLevel (powerLawLevel ε) k =
        (1 + ε) * Real.log (k : ℝ) - Real.log (powerLawNorm ε) := by
      rw [logLevel_eq_neg_log, powerLawLevel_apply,
        Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hk_pos _).ne',
        Real.log_rpow hk_pos]
      ring
    rw [hlogα]
    field_simp [hlogk_ne]
  exact countProcess_hasLogGrowthAE_of_tendsto_div_log
    (powerLawLevel_isLevelSchedule hε) (powerLawLevel_isSubprobWeightSeq hε)
    hI (by linarith) hAO hdiv

end PowerLawSchedule

/-! ### Log-power and iterated-logarithm full-rate unweighted schedules -/

section LogPowerAndIteratedLogSchedules

/-- The normalizing sum `S_p = ∑_{k=k₀}^∞ 1 / (k (log k)^p)` for `p > 1` and `k₀ ≥ 3`. -/
noncomputable def logPSeriesSum (p : ℝ) (k₀ : ℕ) : ℝ :=
  ∑' k : ℕ, if k₀ ≤ k then (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) else 0

lemma logPSeriesSum_def (p : ℝ) (k₀ : ℕ) :
    logPSeriesSum p k₀ =
      ∑' k : ℕ, if k₀ ≤ k then (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) else 0 := rfl

@[simp, grind =]
lemma logPSeriesSum_apply (p : ℝ) (k₀ : ℕ) :
    logPSeriesSum p k₀ =
      ∑' k : ℕ, if k₀ ≤ k then (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) else 0 := rfl

/-- The log-power level schedule `α_k = c_p / (k (log k)^p)` (`k ≥ k₀`), defined via
`generalHLevel k₀ (fun j ↦ p * Real.log (Real.log j)) k`. -/
noncomputable def logPLevel (p : ℝ) (k₀ k : ℕ) : ℝ :=
  generalHLevel k₀ (fun j : ℕ ↦ p * Real.log (Real.log (j : ℝ))) k

lemma logPLevel_def (p : ℝ) (k₀ : ℕ) :
    logPLevel p k₀ = generalHLevel k₀ (fun j : ℕ ↦ p * Real.log (Real.log (j : ℝ))) := rfl

@[simp, grind =]
lemma logPLevel_apply (p : ℝ) (k₀ k : ℕ) :
    logPLevel p k₀ k = generalHLevel k₀ (fun j : ℕ ↦ p * Real.log (Real.log (j : ℝ))) k := rfl

/-- Convergence of `S_p = ∑_{k=k₀}^∞ 1 / (k (log k)^p)` for `p > 1` and `k₀ ≥ 3` via Cauchy
condensation. -/
theorem summable_logPTerm {p : ℝ} (hp : 1 < p) {k₀ : ℕ} (hk₀ : 3 ≤ k₀) :
    Summable (fun k : ℕ ↦ if k₀ ≤ k then (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) else 0) := by
  let f : ℕ → ℝ := fun n ↦
    (1 : ℝ) / (((n + 3 : ℕ) : ℝ) * (Real.log ((n + 3 : ℕ) : ℝ)) ^ p)
  have hf_nn (n : ℕ) : 0 ≤ f n := by
    dsimp only [f]
    have hlog_pos : 0 < Real.log (((n + 3 : ℕ) : ℝ)) :=
      Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    positivity
  have hf_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n _ hmn
    dsimp only [f]
    have hm_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogm_pos : 0 < Real.log (((m + 3 : ℕ) : ℝ)) :=
      Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    have hle_cast : ((m + 3 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hlog_le : Real.log (((m + 3 : ℕ) : ℝ)) ≤ Real.log (((n + 3 : ℕ) : ℝ)) :=
      Real.log_le_log hm_pos hle_cast
    exact one_div_le_one_div_of_le (mul_pos hm_pos (Real.rpow_pos_of_pos hlogm_pos _))
      (mul_le_mul hle_cast
        (Real.rpow_le_rpow hlogm_pos.le hlog_le (by linarith))
        (Real.rpow_nonneg hlogm_pos.le _) (Nat.cast_nonneg _))
  have hcond : Summable (fun m : ℕ ↦ (2 : ℝ) ^ m * f (2 ^ m)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine (summable_nat_add_iff (f := fun m : ℕ ↦ (2 : ℝ) ^ m * f (2 ^ m)) 2).mp ?_
    have hp_sum : Summable (fun m : ℕ ↦ ((Real.log 2) ^ p)⁻¹ * (((m + 2 : ℕ) : ℝ) ^ p)⁻¹) :=
      ((summable_nat_add_iff (f := fun m : ℕ ↦ ((m : ℝ) ^ p)⁻¹) 2).mpr
        (Real.summable_nat_rpow_inv.mpr hp)).mul_left _
    refine hp_sum.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (hf_nn _)) (fun m ↦ ?_)
    have hm2 : 2 ≤ m + 2 := by omega
    have h2m_ge : (2 : ℝ) ^ (m + 2) ≤ ((2 ^ (m + 2) + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (m + 2) ≤ 2 ^ (m + 2) + 3)
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
    have hlog2m_pos : 0 < Real.log ((2 : ℝ) ^ (m + 2)) := by
      rw [Real.log_pow]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hlog2
    have hlog_le : Real.log ((2 : ℝ) ^ (m + 2)) ≤ Real.log (((2 ^ (m + 2) + 3 : ℕ) : ℝ)) :=
      Real.log_le_log h2m_pos h2m_ge
    have h2m_ne : ((2 : ℝ) ^ (m + 2)) ≠ 0 := h2m_pos.ne'
    have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [f]
    calc (2 : ℝ) ^ (m + 2) * (1 / (((2 ^ (m + 2) + 3 : ℕ) : ℝ) *
            (Real.log (((2 ^ (m + 2) + 3 : ℕ) : ℝ))) ^ p))
        ≤ (2 : ℝ) ^ (m + 2) * (1 / ((2 : ℝ) ^ (m + 2) * (Real.log ((2 : ℝ) ^ (m + 2))) ^ p)) := by
            refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_)
              h2m_pos.le
            exact mul_le_mul h2m_ge (Real.rpow_le_rpow hlog2m_pos.le hlog_le (by linarith))
              (Real.rpow_nonneg hlog2m_pos.le _) (Nat.cast_nonneg _)
      _ = 1 / (((m + 2 : ℕ) : ℝ) * Real.log 2) ^ p := by
            rw [Real.log_pow]; field_simp [h2m_ne]
      _ = ((Real.log 2) ^ p)⁻¹ * (((m + 2 : ℕ) : ℝ) ^ p)⁻¹ := by
            rw [Real.mul_rpow hm_pos.le hlog2.le, one_div, mul_inv, mul_comm]
  have hf_sum : Summable f := (summable_condensed_iff_of_nonneg hf_nn hf_anti).mp hcond
  have hg_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ p)) :=
    (summable_nat_add_iff 3).mp hf_sum
  refine hg_sum.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : k₀ ≤ k
    · simp only [hk, ↓reduceIte]
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      positivity
    · simp [hk]
  · by_cases hk : k₀ ≤ k
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      by_cases hk_zero : k = 0
      · subst hk_zero; simp
      · have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
        positivity

private lemma summable_logP_generalH {p : ℝ} (hp : 1 < p) {k₀ : ℕ} (hk₀ : 3 ≤ k₀) :
    Summable (fun k : ℕ ↦
      if k₀ ≤ k then Real.exp (-(p * Real.log (Real.log (k : ℝ)))) / (k : ℝ) else 0) := by
  refine (summable_logPTerm hp hk₀).congr fun k ↦ ?_
  by_cases hk : k₀ ≤ k
  · simp only [hk, ↓reduceIte]
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    rw [Real.exp_neg, mul_comm p, Real.exp_mul, Real.exp_log hlog_pos, one_div, mul_inv,
      div_eq_mul_inv, mul_comm]
  · simp [hk]

/-- `logPSeriesSum p k₀` is strictly positive for `p > 1` and `k₀ ≥ 3`. -/
theorem logPSeriesSum_pos {p : ℝ} (hp : 1 < p) {k₀ : ℕ} (hk₀ : 3 ≤ k₀) :
    0 < logPSeriesSum p k₀ := by
  rw [logPSeriesSum_apply]
  refine (summable_logPTerm hp hk₀).tsum_pos (fun k ↦ ?_) k₀ ?_
  · by_cases hk : k₀ ≤ k
    · simp only [hk, ↓reduceIte]
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      positivity
    · simp [hk]
  · simp only [le_rfl, ↓reduceIte]
    have hlog_pos : 0 < Real.log (k₀ : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    positivity

/-- For `k ≥ k₀ ≥ 3`, `logPLevel p k₀ k = (1 / logPSeriesSum p k₀) / (k (log k)^p)`. -/
theorem logPLevel_eq_div {p : ℝ} {k₀ k : ℕ} (hk₀ : 3 ≤ k₀) (hk : k₀ ≤ k) :
    logPLevel p k₀ k = (1 / logPSeriesSum p k₀) / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) := by
  have hsum_eq :
      (∑' j : ℕ, if k₀ ≤ j then Real.exp (-(p * Real.log (Real.log (j : ℝ)))) / (j : ℝ) else 0) =
        logPSeriesSum p k₀ := by
    rw [logPSeriesSum_apply]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : k₀ ≤ j
    · simp only [hj, ↓reduceIte]
      have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      rw [Real.exp_neg, mul_comm p, Real.exp_mul, Real.exp_log hlog_pos, one_div, mul_inv,
        div_eq_mul_inv, mul_comm]
    · simp [hj]
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  rw [logPLevel_apply, generalHLevel_apply, generalHNorm_apply, hsum_eq,
    Real.exp_neg, mul_comm p, Real.exp_mul, Real.exp_log hlog_pos, one_div, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv, mul_comm ((k : ℝ)⁻¹)]

/-- **Log-power e-process validity**: for `p > 1` and `k₀ ≥ 3`, the shifted
counting process `shiftedCountRealProcess k₀ τ` at levels `logPLevel p k₀` is a composite
e-process for `P₀`. -/
theorem logPLevel_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {p : ℝ} {k₀ : ℕ} {τ : ℕ → Ω → WithTop ℕ}
    (hp : 1 < p) (hk₀ : 3 ≤ k₀)
    (hτ : ∀ k, k₀ ≤ k → IsStoppingTime ℱ (τ k))
    (hV : ∀ k, k₀ ≤ k → (⨆ P ∈ P₀, P {ω | τ k ω < ⊤}) ≤ ENNReal.ofReal (logPLevel p k₀ k)) :
    IsCompositeEProcess (shiftedCountRealProcess k₀ τ) ℱ P₀ :=
  shiftedCountRealProcess_isCompositeEProcess hk₀ (summable_logP_generalH hp hk₀) hτ hV

/-- **Log-power full-rate theorem**: for `p > 1`, `k₀ ≥ 3`, and `I > 0`, if
`HasAlmostSureRate Q (logLevel (logPLevel p k₀)) I τ`, then `shiftedCountProcess k₀ τ` achieves
the full asymptotic logarithmic growth rate `I`. -/
theorem logPLevel_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {p I : ℝ} {k₀ : ℕ} {τ : ℕ → Ω → WithTop ℕ} (hp : 1 < p) (hk₀ : 3 ≤ k₀) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel (logPLevel p k₀)) I τ) :
    HasLogGrowthAE Q (shiftedCountProcess k₀ τ) I := by
  let h : ℕ → ℝ := fun k ↦ p * Real.log (Real.log (k : ℝ))
  have hh_mono : MonotoneOn h (Set.Ici k₀) := by
    intro j hj k hk hjk
    have hj' : k₀ ≤ j := hj
    dsimp only [h]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    exact Real.log_le_log hlogj_pos (Real.log_le_log hj_pos (Nat.cast_le.mpr hjk))
  have hh_pos (k : ℕ) (hk : k₀ ≤ k) : 0 < h k := by
    have hk_gt : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    have h1 : (1 : ℝ) < Real.log (k : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1)
            (Real.exp_one_lt_d9.trans (by norm_num))
        _ ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_gt
    exact mul_pos (by linarith) (Real.log_pos h1)
  have hh_o : Tendsto (fun k : ℕ ↦ h k / Real.log (k : ℝ)) atTop (𝓝 0) := by
    have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp : Tendsto (fun k : ℕ ↦ p * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
        atTop (𝓝 (p * 0)) := (hbase.comp hlog_nat).const_mul p
    rw [mul_zero] at hcomp
    refine hcomp.congr fun k ↦ ?_
    dsimp only [h, Function.comp_apply]; ring
  exact shiftedCountProcess_hasLogGrowthAE hk₀ hh_mono hh_pos hh_o
    (summable_logP_generalH hp hk₀) hI hAO

/-- The normalizing sum `S_⋆ = ∑_{k=k₀}^∞ 1 / (k log k (log log k)^2)` for `k₀ ≥ 16`. -/
noncomputable def iteratedLogSeriesSum (k₀ : ℕ) : ℝ :=
  ∑' k : ℕ, if k₀ ≤ k then
    (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ))) ^ 2) else 0

lemma iteratedLogSeriesSum_def (k₀ : ℕ) :
    iteratedLogSeriesSum k₀ = ∑' k : ℕ, if k₀ ≤ k then
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ))) ^ 2) else 0 := rfl

@[simp, grind =]
lemma iteratedLogSeriesSum_apply (k₀ : ℕ) :
    iteratedLogSeriesSum k₀ = ∑' k : ℕ, if k₀ ≤ k then
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ))) ^ 2) else 0 := rfl

/-- The iterated-logarithm level schedule `γ_k = c_⋆ / (k log k (log log k)^2)` (`k ≥ k₀`),
defined via `generalHLevel k₀` with `h(j) = log log j + 2 log log log j`. -/
noncomputable def iteratedLogLevel (k₀ k : ℕ) : ℝ :=
  generalHLevel k₀
    (fun j : ℕ ↦ Real.log (Real.log (j : ℝ)) + 2 * Real.log (Real.log (Real.log (j : ℝ)))) k

lemma iteratedLogLevel_def (k₀ : ℕ) :
    iteratedLogLevel k₀ = generalHLevel k₀
      (fun j : ℕ ↦ Real.log (Real.log (j : ℝ)) + 2 * Real.log (Real.log (Real.log (j : ℝ)))) := rfl

@[simp, grind =]
lemma iteratedLogLevel_apply (k₀ k : ℕ) :
    iteratedLogLevel k₀ k = generalHLevel k₀
      (fun j : ℕ ↦
        Real.log (Real.log (j : ℝ)) + 2 * Real.log (Real.log (Real.log (j : ℝ)))) k := rfl

private lemma one_lt_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn_ge : (16 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 16 := Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge

/-- Convergence of `S_⋆ = ∑_{k=k₀}^∞ 1 / (k log k (log log k)^2)` for `k₀ ≥ 16` via Cauchy
condensation and comparison with `∑ 1 / (m (log m)^2)`. -/
theorem summable_iteratedLogTerm {k₀ : ℕ} (hk₀ : 16 ≤ k₀) :
    Summable (fun k : ℕ ↦ if k₀ ≤ k then
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ))) ^ 2) else 0) := by
  let f : ℕ → ℝ := fun n ↦
    (1 : ℝ) / (((n + 16 : ℕ) : ℝ) * Real.log ((n + 16 : ℕ) : ℝ) *
      (Real.log (Real.log ((n + 16 : ℕ) : ℝ))) ^ 2)
  have hf_nn (n : ℕ) : 0 ≤ f n := by
    dsimp only [f]
    have hlog1 : 0 < Real.log (((n + 16 : ℕ) : ℝ)) :=
      zero_lt_one.trans (one_lt_log_of_sixteen_le (by omega))
    have hlog2 : 0 < Real.log (Real.log (((n + 16 : ℕ) : ℝ))) :=
      Real.log_pos (one_lt_log_of_sixteen_le (by omega))
    positivity
  have hf_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n _ hmn
    dsimp only [f]
    have hm_pos : (0 : ℝ) < ((m + 16 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_cast : ((m + 16 : ℕ) : ℝ) ≤ ((n + 16 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hlogm1 : 0 < Real.log (((m + 16 : ℕ) : ℝ)) :=
      zero_lt_one.trans (one_lt_log_of_sixteen_le (by omega))
    have hlogm2 : 0 < Real.log (Real.log (((m + 16 : ℕ) : ℝ))) :=
      Real.log_pos (one_lt_log_of_sixteen_le (by omega))
    have hlog_le1 : Real.log (((m + 16 : ℕ) : ℝ)) ≤ Real.log (((n + 16 : ℕ) : ℝ)) :=
      Real.log_le_log hm_pos hle_cast
    have hlog_le2 : Real.log (Real.log (((m + 16 : ℕ) : ℝ))) ≤
        Real.log (Real.log (((n + 16 : ℕ) : ℝ))) :=
      Real.log_le_log hlogm1 hlog_le1
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (mul_le_mul hle_cast hlog_le1 hlogm1.le (Nat.cast_nonneg _))
        (pow_le_pow_left₀ hlogm2.le hlog_le2 2) (sq_nonneg _) (by positivity))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloglog2_gt : -1 < Real.log (Real.log 2) := by
    have hhalf : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        exact Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (-1 : ℝ) < -Real.log 2 := by
          have : Real.log 2 < 1 := by
            calc Real.log 2 < Real.log (Real.exp 1) :=
                  Real.log_lt_log (by norm_num)
                    ((by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
              _ = 1 := Real.log_exp 1
          linarith
      _ = Real.log ((2 : ℝ)⁻¹) := (Real.log_inv 2).symm
      _ < Real.log (Real.log 2) := Real.log_lt_log (by norm_num) (by simpa using hhalf)
  let g : ℕ → ℝ := fun m ↦ if 16 ≤ m then (1 : ℝ) / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2) else 0
  have hg_sum : Summable g := by
    simpa [g, Real.rpow_two] using
      summable_logPTerm (by norm_num : (1 : ℝ) < 2) (by omega : 3 ≤ 16)
  have hcond : Summable (fun m : ℕ ↦ (2 : ℝ) ^ m * f (2 ^ m)) := by
    refine (summable_nat_add_iff (f := fun m : ℕ ↦ (2 : ℝ) ^ m * f (2 ^ m)) 16).mp ?_
    have hscale : Summable (fun m : ℕ ↦ (4 / Real.log 2) * g (m + 16)) :=
      ((summable_nat_add_iff (f := g) 16).mpr hg_sum).mul_left _
    refine hscale.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (hf_nn _)) (fun m ↦ ?_)
    have hm16 : 16 ≤ m + 16 := by omega
    have h2m_ge : (2 : ℝ) ^ (m + 16) ≤ ((2 ^ (m + 16) + 16 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (m + 16) ≤ 2 ^ (m + 16) + 16)
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 16) := by positivity
    have hlog2m_gt1 : 1 < Real.log ((2 : ℝ) ^ (m + 16)) := by
      simpa using one_lt_log_of_sixteen_le (le_trans hm16 (Nat.le_of_lt Nat.lt_two_pow_self))
    have hlog2m_pos : 0 < Real.log ((2 : ℝ) ^ (m + 16)) := zero_lt_one.trans hlog2m_gt1
    have hloglog2m_pos : 0 < Real.log (Real.log ((2 : ℝ) ^ (m + 16))) := Real.log_pos hlog2m_gt1
    have hlog_le1 : Real.log ((2 : ℝ) ^ (m + 16)) ≤
        Real.log (((2 ^ (m + 16) + 16 : ℕ) : ℝ)) :=
      Real.log_le_log h2m_pos h2m_ge
    have hlog_le2 : Real.log (Real.log ((2 : ℝ) ^ (m + 16))) ≤
        Real.log (Real.log (((2 ^ (m + 16) + 16 : ℕ) : ℝ))) :=
      Real.log_le_log hlog2m_pos hlog_le1
    have hf_le : f (2 ^ (m + 16)) ≤ (1 : ℝ) / ((2 : ℝ) ^ (m + 16) *
        Real.log ((2 : ℝ) ^ (m + 16)) * (Real.log (Real.log ((2 : ℝ) ^ (m + 16)))) ^ 2) := by
      dsimp only [f]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (mul_le_mul h2m_ge hlog_le1 hlog2m_pos.le (Nat.cast_nonneg _))
          (pow_le_pow_left₀ hloglog2m_pos.le hlog_le2 2) (sq_nonneg _) (by positivity))
    simp only [g, hm16, ↓reduceIte, Real.log_pow] at hf_le ⊢
    have hm_pos : (0 : ℝ) < ((m + 16 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogm_gt : 2 < Real.log (((m + 16 : ℕ) : ℝ)) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ < Real.log 16 := by
            refine Real.log_lt_log (Real.exp_pos 2) ?_
            have h1 := Real.exp_one_lt_d9
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_pos 1]
        _ ≤ Real.log (((m + 16 : ℕ) : ℝ)) :=
            Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hm16)
    have hlog_prod : Real.log (((m + 16 : ℕ) : ℝ) * Real.log 2) =
        Real.log (((m + 16 : ℕ) : ℝ)) + Real.log (Real.log 2) :=
      Real.log_mul hm_pos.ne' hlog2.ne'
    have hhalf_le : Real.log (((m + 16 : ℕ) : ℝ)) / 2 ≤
        Real.log (((m + 16 : ℕ) : ℝ) * Real.log 2) := by
      rw [hlog_prod]; linarith
    have hsq_le : (Real.log (((m + 16 : ℕ) : ℝ))) ^ 2 / 4 ≤
        (Real.log (((m + 16 : ℕ) : ℝ) * Real.log 2)) ^ 2 := by
      have h1 : (Real.log (((m + 16 : ℕ) : ℝ)) / 2) ^ 2 ≤
          (Real.log (((m + 16 : ℕ) : ℝ) * Real.log 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hhalf_le 2
      linarith [show (Real.log (((m + 16 : ℕ) : ℝ)) / 2) ^ 2 =
        (Real.log (((m + 16 : ℕ) : ℝ))) ^ 2 / 4 by ring]
    have h2m_ne : ((2 : ℝ) ^ (m + 16)) ≠ 0 := by positivity
    calc (2 : ℝ) ^ (m + 16) * f (2 ^ (m + 16))
        ≤ (2 : ℝ) ^ (m + 16) * (1 / ((2 : ℝ) ^ (m + 16) *
            (((m + 16 : ℕ) : ℝ) * Real.log 2) *
            (Real.log (((m + 16 : ℕ) : ℝ) * Real.log 2)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hf_le h2m_pos.le
      _ = 1 / (((m + 16 : ℕ) : ℝ) * Real.log 2 *
            (Real.log (((m + 16 : ℕ) : ℝ) * Real.log 2)) ^ 2) := by
            field_simp [h2m_ne]
      _ ≤ 1 / (((m + 16 : ℕ) : ℝ) * Real.log 2 *
            ((Real.log (((m + 16 : ℕ) : ℝ))) ^ 2 / 4)) := by
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hsq_le (by positivity))
      _ = (4 / Real.log 2) * (1 / (((m + 16 : ℕ) : ℝ) *
            (Real.log (((m + 16 : ℕ) : ℝ))) ^ 2)) := by
            field_simp [hm_pos.ne', hlog2.ne',
              (show Real.log (((m + 16 : ℕ) : ℝ)) ≠ 0 by linarith)]
  have hf_sum : Summable f := (summable_condensed_iff_of_nonneg hf_nn hf_anti).mp hcond
  have hg_all : Summable (fun k : ℕ ↦
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ))) ^ 2)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ) * (Real.log (Real.log (k : ℝ))) ^ 2)) 16).mp hf_sum
  refine hg_all.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : k₀ ≤ k
    · simp only [hk, ↓reduceIte]
      have hlog1 : 0 < Real.log (k : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le (by omega))
      have hlog2 : 0 < Real.log (Real.log (k : ℝ)) :=
        Real.log_pos (one_lt_log_of_sixteen_le (by omega))
      positivity
    · simp [hk]
  · by_cases hk : k₀ ≤ k
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      by_cases hk_zero : k = 0
      · subst hk_zero; simp
      · have hlog1_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
        positivity

private lemma summable_iteratedLog_generalH {k₀ : ℕ} (hk₀ : 16 ≤ k₀) :
    Summable (fun k : ℕ ↦ if k₀ ≤ k then Real.exp
      (-(Real.log (Real.log (k : ℝ)) + 2 * Real.log (Real.log (Real.log (k : ℝ))))) / (k : ℝ)
      else 0) := by
  refine (summable_iteratedLogTerm hk₀).congr fun k ↦ ?_
  by_cases hk : k₀ ≤ k
  · simp only [hk, ↓reduceIte]
    have hlog1 : 0 < Real.log (k : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le (by omega))
    have hlog2 : 0 < Real.log (Real.log (k : ℝ)) :=
      Real.log_pos (one_lt_log_of_sixteen_le (by omega))
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hlog1, mul_comm (2 : ℝ), Real.exp_mul,
      Real.exp_log hlog2, Real.rpow_two, one_div, mul_inv, mul_inv, div_eq_mul_inv]
    ring
  · simp [hk]

/-- `iteratedLogSeriesSum k₀` is strictly positive for `k₀ ≥ 16`. -/
theorem iteratedLogSeriesSum_pos {k₀ : ℕ} (hk₀ : 16 ≤ k₀) :
    0 < iteratedLogSeriesSum k₀ := by
  rw [iteratedLogSeriesSum_apply]
  refine (summable_iteratedLogTerm hk₀).tsum_pos (fun k ↦ ?_) k₀ ?_
  · by_cases hk : k₀ ≤ k
    · simp only [hk, ↓reduceIte]
      have hlog1 : 0 < Real.log (k : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le (by omega))
      have hlog2 : 0 < Real.log (Real.log (k : ℝ)) :=
        Real.log_pos (one_lt_log_of_sixteen_le (by omega))
      positivity
    · simp [hk]
  · simp only [le_rfl, ↓reduceIte]
    have hlog1 : 0 < Real.log (k₀ : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le hk₀)
    have hlog2 : 0 < Real.log (Real.log (k₀ : ℝ)) := Real.log_pos (one_lt_log_of_sixteen_le hk₀)
    positivity

/-- **Iterated-logarithm e-process validity**: for `k₀ ≥ 16`, the shifted
counting process `shiftedCountRealProcess k₀ τ` at levels `iteratedLogLevel k₀` is a composite
e-process for `P₀`. -/
theorem iteratedLogLevel_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {k₀ : ℕ} {τ : ℕ → Ω → WithTop ℕ}
    (hk₀ : 16 ≤ k₀)
    (hτ : ∀ k, k₀ ≤ k → IsStoppingTime ℱ (τ k))
    (hV : ∀ k, k₀ ≤ k → (⨆ P ∈ P₀, P {ω | τ k ω < ⊤}) ≤ ENNReal.ofReal (iteratedLogLevel k₀ k)) :
    IsCompositeEProcess (shiftedCountRealProcess k₀ τ) ℱ P₀ :=
  shiftedCountRealProcess_isCompositeEProcess (by omega) (summable_iteratedLog_generalH hk₀) hτ hV

/-- **Iterated-logarithm full-rate theorem**: for `k₀ ≥ 16` and `I > 0`, if
`HasAlmostSureRate Q (logLevel (iteratedLogLevel k₀)) I τ`, then `shiftedCountProcess k₀ τ`
achieves the full asymptotic logarithmic growth rate `I`. -/
theorem iteratedLogLevel_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {I : ℝ} {k₀ : ℕ} {τ : ℕ → Ω → WithTop ℕ} (hk₀ : 16 ≤ k₀) (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (logLevel (iteratedLogLevel k₀)) I τ) :
    HasLogGrowthAE Q (shiftedCountProcess k₀ τ) I := by
  let h : ℕ → ℝ := fun k ↦
    Real.log (Real.log (k : ℝ)) + 2 * Real.log (Real.log (Real.log (k : ℝ)))
  have hlog2_gt_one (k : ℕ) (hk : 16 ≤ k) : 1 < Real.log (Real.log (k : ℝ)) := by
    have hk_ge : (16 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    have he_lt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hee_lt : Real.exp (Real.exp 1) < 16 := by
      calc Real.exp (Real.exp 1) ≤ Real.exp 2.72 := Real.exp_le_exp.mpr he_lt.le
        _ ≤ Real.exp 2.75 := Real.exp_le_exp.mpr (by norm_num)
        _ < 16 := by
            have h4 : Real.exp 11 < (16 : ℝ) ^ 4 := by
              have h1 : Real.exp 1 < 2.72 := he_lt
              have h2 : Real.exp 2 < 7.4 := by
                rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
              have h4' : Real.exp 4 < 54.8 := by
                rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 2]
              have h8 : Real.exp 8 < 3004 := by
                rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 4]
              have h3 : Real.exp 3 < 20.2 := by
                rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
                nlinarith [Real.exp_pos 1, Real.exp_pos 2]
              rw [show (11 : ℝ) = 8 + 3 by norm_num, Real.exp_add]
              nlinarith [Real.exp_pos 8, Real.exp_pos 3]
            have hpow : (Real.exp 2.75) ^ 4 = Real.exp 11 := by
              rw [← Real.exp_nat_mul]; norm_num
            have hpow_lt : (Real.exp 2.75) ^ 4 < (16 : ℝ) ^ 4 := by linarith
            by_contra hge
            push Not at hge
            have : (16 : ℝ) ^ 4 ≤ (Real.exp 2.75) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
            linarith
    have hlog1' : Real.exp 1 < Real.log (k : ℝ) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr (hee_lt.trans_le hk_ge)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.log (k : ℝ)) := Real.log_lt_log (Real.exp_pos 1) hlog1'
  have hh_mono : MonotoneOn h (Set.Ici k₀) := by
    intro j hj k hk hjk
    have hj' : k₀ ≤ j := hj
    dsimp only [h]
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogj1 : 0 < Real.log (j : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le (by omega))
    have hlogj2 : 0 < Real.log (Real.log (j : ℝ)) :=
      zero_lt_one.trans (hlog2_gt_one j (by omega))
    have hle1 : Real.log (j : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hj_pos (Nat.cast_le.mpr hjk)
    have hle2 : Real.log (Real.log (j : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
      Real.log_le_log hlogj1 hle1
    have hle3 : Real.log (Real.log (Real.log (j : ℝ))) ≤ Real.log (Real.log (Real.log (k : ℝ))) :=
      Real.log_le_log hlogj2 hle2
    linarith
  have hh_pos (k : ℕ) (hk : k₀ ≤ k) : 0 < h k := by
    have h2 : 0 < Real.log (Real.log (k : ℝ)) := zero_lt_one.trans (hlog2_gt_one k (by omega))
    have h3 : 0 < Real.log (Real.log (Real.log (k : ℝ))) :=
      Real.log_pos (hlog2_gt_one k (by omega))
    dsimp only [h]; linarith
  have hh_o : Tendsto (fun k : ℕ ↦ h k / Real.log (k : ℝ)) atTop (𝓝 0) := by
    have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog_nat
    have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have ht1 : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) atTop (𝓝 0) :=
      hbase.comp hlog_nat
    have ht2 : Tendsto (fun k : ℕ ↦
        (Real.log (Real.log (Real.log (k : ℝ))) / Real.log (Real.log (k : ℝ))) *
          (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))) atTop (𝓝 (0 * 0)) :=
      (hbase.comp hloglog_nat).mul ht1
    rw [zero_mul] at ht2
    have ht2' : Tendsto (fun k : ℕ ↦ Real.log (Real.log (Real.log (k : ℝ))) / Real.log (k : ℝ))
        atTop (𝓝 0) := by
      refine ht2.congr' ?_
      filter_upwards [eventually_ge_atTop 16] with k hk
      have hne : Real.log (Real.log (k : ℝ)) ≠ 0 :=
        (zero_lt_one.trans (hlog2_gt_one k hk)).ne'
      field_simp [hne]
    have hsum : Tendsto (fun k : ℕ ↦
        Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) +
          2 * (Real.log (Real.log (Real.log (k : ℝ))) / Real.log (k : ℝ))) atTop (𝓝 (0 + 2 * 0)) :=
      ht1.add (ht2'.const_mul 2)
    rw [mul_zero, add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    simp only [h]; ring
  exact shiftedCountProcess_hasLogGrowthAE (by omega) hh_mono hh_pos hh_o
    (summable_iteratedLog_generalH hk₀) hI hAO

end LogPowerAndIteratedLogSchedules

/-! ### Weighted dyadic improvement (Section 4.1) -/

section WeightedDyadic

/-- The weighted dyadic capital weights `w_k = (6 / π^2) (2^k / k^2)`. -/
noncomputable def weightedDyadicWeight (k : ℕ) : ℝ :=
  (6 / Real.pi ^ 2) * ((2 : ℝ) ^ k / (k : ℝ) ^ 2)

lemma weightedDyadicWeight_def :
    weightedDyadicWeight = fun k : ℕ ↦ (6 / Real.pi ^ 2) * ((2 : ℝ) ^ k / (k : ℝ) ^ 2) := rfl

@[simp, grind =]
lemma weightedDyadicWeight_apply (k : ℕ) :
    weightedDyadicWeight k = (6 / Real.pi ^ 2) * ((2 : ℝ) ^ k / (k : ℝ) ^ 2) := rfl

/-- The extended-nonnegative weighted dyadic WAIT aggregate
`M_t^{dy} = (6 / π^2) ∑_{k=1}^∞ (2^k / k^2) 1{τ_{2^{-k}} ≤ t}`. -/
noncomputable def weightedDyadicProcess {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  waitProcess weightedDyadicWeight τ t ω

lemma weightedDyadicProcess_def {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) :
    weightedDyadicProcess τ = waitProcess weightedDyadicWeight τ := rfl

@[simp, grind =]
lemma weightedDyadicProcess_apply {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    weightedDyadicProcess τ t ω = waitProcess weightedDyadicWeight τ t ω := rfl

/-- The real-valued weighted dyadic WAIT aggregate `(weightedDyadicProcess τ t ω).toReal`. -/
noncomputable def weightedDyadicRealProcess {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) : ℝ :=
  waitRealProcess weightedDyadicWeight τ t ω

lemma weightedDyadicRealProcess_def {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) :
    weightedDyadicRealProcess τ = waitRealProcess weightedDyadicWeight τ := rfl

@[simp, grind =]
lemma weightedDyadicRealProcess_apply {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    weightedDyadicRealProcess τ t ω = waitRealProcess weightedDyadicWeight τ t ω := rfl

/-- `(dyadicLevel, weightedDyadicWeight)` is a subprobability weight sequence with total budget
`∑_{k=1}^∞ w_k α_k = (6 / π^2) ∑_{k=1}^∞ 1 / k^2 = 1`. -/
theorem weightedDyadicWeight_isSubprobWeightSeq :
    IsSubprobWeightSeq dyadicLevel weightedDyadicWeight := by
  have hw_nn (k : ℕ) (_ : 1 ≤ k) : 0 ≤ weightedDyadicWeight k := by
    rw [weightedDyadicWeight_apply]; positivity
  rw [isSubprobWeightSeq_iff_summable_tsum fun k _ ↦ (dyadicLevel_pos k).le]
  let f : ℕ → ℝ := fun k ↦ if 1 ≤ k then weightedDyadicWeight k * dyadicLevel k else 0
  have hzeta := hasSum_zeta_two
  have hf_eq : f = fun k : ℕ ↦ (6 / Real.pi ^ 2) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    ext k
    cases k with
    | zero => simp [f]
    | succ n =>
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h2_ne : ((2 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
      simp only [f, hn1, ↓reduceIte, weightedDyadicWeight_apply, dyadicLevel_eq_inv_pow]
      field_simp [h2_ne]
  have hf_sum : Summable f := by
    rw [hf_eq]; exact hzeta.summable.mul_left _
  refine ⟨hw_nn, hf_sum, ?_⟩
  have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  change ∑' k : ℕ, f k ≤ 1
  rw [hf_eq, tsum_mul_left, hzeta.tsum_eq]
  field_simp [hpi_ne]
  exact le_rfl

/-- **Weighted dyadic e-process validity**: `M_t^{dy}` is a
composite e-process for `P₀`. -/
theorem weightedDyadicRealProcess_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {τ : ℕ → Ω → WithTop ℕ}
    (hτ : IsSequentialTestFamily ℱ P₀ dyadicLevel τ) :
    IsCompositeEProcess (weightedDyadicRealProcess τ) ℱ P₀ :=
  waitRealProcess_isCompositeEProcess hτ weightedDyadicWeight_isSubprobWeightSeq

private noncomputable def dyadicTerm (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k / (k : ℝ) ^ 2

private lemma dyadicTerm_ratio_le {k : ℕ} (hk : 5 ≤ k) :
    dyadicTerm (k - 1) ≤ (4 / 5 : ℝ) * dyadicTerm k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  have hden1 : 0 < ((k : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hden2 : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  dsimp only [dyadicTerm]
  rw [hk_cast, hpow, div_le_iff₀ hden1]
  have hmul : (4 / 5 : ℝ) * (2 * (2 : ℝ) ^ (k - 1) / (k : ℝ) ^ 2) * ((k : ℝ) - 1) ^ 2 =
      ((4 / 5 : ℝ) * (2 * (2 : ℝ) ^ (k - 1) * ((k : ℝ) - 1) ^ 2)) / (k : ℝ) ^ 2 := by ring
  rw [hmul, le_div_iff₀ hden2]
  have hquad : 5 * (k : ℝ) ^ 2 ≤ 8 * ((k : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)]

private lemma dyadicTerm_tail_le {n : ℕ} (hn : 5 ≤ n) :
    ∑ k ∈ Finset.Icc 5 n, dyadicTerm k ≤ 5 * dyadicTerm n := by
  have hshift : ∑ k ∈ Finset.Icc 5 n, dyadicTerm k =
      ∑ j ∈ Finset.range (n - 5 + 1), dyadicTerm (n - j) := by
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      congr 1; omega
  have hgeom_bound : ∀ j : ℕ, j ≤ n - 5 → dyadicTerm (n - j) ≤ (4 / 5 : ℝ) ^ j * dyadicTerm n := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hstep : dyadicTerm (n - (j + 1)) ≤ (4 / 5 : ℝ) * dyadicTerm (n - j) := by
        have hidx : n - (j + 1) = (n - j) - 1 := by omega
        rw [hidx]
        exact dyadicTerm_ratio_le (by omega)
      calc dyadicTerm (n - (j + 1))
          ≤ (4 / 5 : ℝ) * dyadicTerm (n - j) := hstep
        _ ≤ (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ j * dyadicTerm n) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = (4 / 5 : ℝ) ^ (j + 1) * dyadicTerm n := by rw [pow_succ']; ring
  rw [hshift]
  calc ∑ j ∈ Finset.range (n - 5 + 1), dyadicTerm (n - j)
      ≤ ∑ j ∈ Finset.range (n - 5 + 1), (4 / 5 : ℝ) ^ j * dyadicTerm n := by
        refine Finset.sum_le_sum fun j hj ↦
          hgeom_bound j (by have := Finset.mem_range.mp hj; omega)
    _ = (∑ j ∈ Finset.range (n - 5 + 1), (4 / 5 : ℝ) ^ j) * dyadicTerm n :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 5 * dyadicTerm n := by
        refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [dyadicTerm]; positivity)
        have hgs := mul_geom_sum (4 / 5 : ℝ) (n - 5 + 1)
        have hpow_nn : 0 ≤ (4 / 5 : ℝ) ^ (n - 5 + 1) := by positivity
        linarith

private lemma tendsto_dyadicTerm_atTop : Tendsto dyadicTerm atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log (dyadicTerm n) / (n : ℝ)) atTop (𝓝 (Real.log 2)) := by
    have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun n : ℕ ↦ Real.log 2 - 2 * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 (Real.log 2 - 2 * 0)) :=
      tendsto_const_nhds.sub ((hbase.comp tendsto_natCast_atTop_atTop).const_mul 2)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [dyadicTerm, Function.comp_apply]
    rw [Real.log_div (by positivity) (sq_pos_of_pos hn_pos).ne', Real.log_pow, Real.log_pow]
    field_simp [hn_pos.ne']
    ring
  have hhalf : ∀ᶠ n : ℕ in atTop, (Real.log 2 / 2) * (n : ℝ) ≤ Real.log (dyadicTerm n) := by
    filter_upwards [eventually_gt_atTop 0,
      hdiv.eventually (lt_mem_nhds (half_lt_self hlog2))] with n hn hlt
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hlt.le
  rw [tendsto_atTop]
  intro B
  have hlin : Tendsto (fun n : ℕ ↦ (Real.log 2 / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hlog2)
  filter_upwards [hhalf, hlin.eventually_ge_atTop (max B 1)] with n hn1 hn2
  have h1 : max B 1 ≤ Real.log (dyadicTerm n) := hn2.trans hn1
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hpos : 0 < dyadicTerm n := by
    dsimp only [dyadicTerm]
    exact div_pos (pow_pos h2_pos n) (sq_pos_of_pos (by
      have : 0 < Real.log (dyadicTerm n) := by linarith [le_max_right B 1]
      by_contra hn0
      have hn_eq : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn0) (Nat.cast_nonneg n)
      simp [dyadicTerm, hn_eq] at this))
  calc B ≤ max B 1 := le_max_left B 1
    _ ≤ Real.exp (max B 1) := (Real.add_one_le_exp _).trans' (by linarith)
    _ ≤ Real.exp (Real.log (dyadicTerm n)) := Real.exp_le_exp.mpr h1
    _ = dyadicTerm n := Real.exp_log hpos

private lemma dyadicTerm_partial_sum_sandwich :
    ∀ᶠ n : ℕ in atTop, dyadicTerm n ≤ ∑ k ∈ Finset.Icc 1 n, dyadicTerm k ∧
      ∑ k ∈ Finset.Icc 1 n, dyadicTerm k ≤ 6 * dyadicTerm n := by
  let C : ℝ := ∑ k ∈ Finset.Icc 1 4, dyadicTerm k
  filter_upwards [eventually_ge_atTop 5,
    tendsto_dyadicTerm_atTop.eventually_ge_atTop C] with n hn hC
  refine ⟨?_, ?_⟩
  · exact Finset.single_le_sum (fun k _ ↦ by dsimp only [dyadicTerm]; positivity)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  · have hsplit : ∑ k ∈ Finset.Icc 1 n, dyadicTerm k =
        C + ∑ k ∈ Finset.Icc 5 n, dyadicTerm k := by
      have hunion : Finset.Icc 1 n = Finset.Icc 1 4 ∪ Finset.Icc 5 n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 4) (Finset.Icc 5 n) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rw [Finset.mem_Icc] at hk1 hk2; omega
      rw [hunion, Finset.sum_union hdisj]
    linarith [dyadicTerm_tail_le hn]

/-- **Weighted dyadic profile exponent**: the cumulative weight profile
`W_{dy}(x) = ∑_{k log 2 ≤ x} (6 / π^2) (2^k / k^2)` has profile exponent `ρ = 1`. -/
theorem weightedDyadicProfile_hasProfileExponent :
    HasProfileExponent (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight) 1 := by
  rw [hasProfileExponent_iff_toReal]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst_pos : 0 < 6 / Real.pi ^ 2 := by positivity
  let n : ℝ → ℕ := fun x ↦ Nat.floor (x / Real.log 2)
  have hn_top : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hlog2)
  have hW_eq (x : ℝ) (hx : 0 ≤ x) :
      (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight x).toReal =
        (6 / Real.pi ^ 2) * ∑ k ∈ Finset.Icc 1 (n x), dyadicTerm k := by
    have hset : {k : ℕ | 1 ≤ k ∧ logLevel dyadicLevel k ≤ x} = (Finset.Icc 1 (n x) : Set ℕ) := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc, logLevel_dyadicLevel, n]
      constructor
      · rintro ⟨hk1, hle⟩
        refine ⟨hk1, Nat.le_floor ?_⟩
        exact (le_div_iff₀ hlog2).mpr (by simpa [mul_comm] using hle)
      · rintro ⟨hk1, hle⟩
        refine ⟨hk1, ?_⟩
        have h1 : (k : ℝ) ≤ x / Real.log 2 :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le (div_nonneg hx hlog2.le))
        simpa [mul_comm] using (le_div_iff₀ hlog2).mp h1
    have hfin_set : {k : ℕ | 1 ≤ k ∧ logLevel dyadicLevel k ≤ x}.Finite := by
      rw [hset]; exact (Finset.Icc 1 (n x)).finite_toSet
    have htoFinset : hfin_set.toFinset = Finset.Icc 1 (n x) :=
      Finset.coe_inj.mp (by simpa [hfin_set.coe_toFinset] using hset)
    rw [weightProfileENNReal_eq_finset_sum hfin_set, htoFinset]
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    simp only [weightedDyadicWeight_apply, dyadicTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    exact ENNReal.toReal_ofReal (mul_nonneg hconst_pos.le
      (div_nonneg (pow_nonneg h2_pos.le k) (sq_nonneg _)))
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (Real.log 2)] with x hx
    rw [hW_eq x (hlog2.le.trans hx)]
    refine mul_pos hconst_pos ?_
    have hn1 : 1 ≤ n x := Nat.le_floor (by exact_mod_cast (one_le_div hlog2).mpr hx)
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    exact Finset.sum_pos
      (fun k hk ↦ by
        dsimp only [dyadicTerm]
        exact div_pos (pow_pos h2_pos k)
          (sq_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1)))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  · have hlim_hi : Tendsto (fun x : ℝ ↦
        (Real.log (6 * (6 / Real.pi ^ 2)) + (n x : ℝ) * Real.log 2) / x) atTop (𝓝 1) := by
      have hsq : Tendsto (fun x : ℝ ↦ ((n x : ℝ) * Real.log 2) / x) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun x : ℝ ↦ 1 - Real.log 2 / x) ?_ tendsto_const_nhds ?_ ?_
        · have hsub : Tendsto (fun x : ℝ ↦ 1 - Real.log 2 / x) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
          rwa [sub_zero] at hsub
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hfl : x / Real.log 2 - 1 < (n x : ℝ) := Nat.sub_one_lt_floor _
          have hmul : x - Real.log 2 < (n x : ℝ) * Real.log 2 := by
            have := mul_lt_mul_of_pos_right hfl hlog2
            rwa [sub_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
          calc 1 - Real.log 2 / x = (x - Real.log 2) / x := by field_simp [hx.ne']
            _ ≤ ((n x : ℝ) * Real.log 2) / x := div_le_div_of_nonneg_right hmul.le hx.le
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hfl : (n x : ℝ) ≤ x / Real.log 2 := Nat.floor_le (div_nonneg hx.le hlog2.le)
          have hmul : (n x : ℝ) * Real.log 2 ≤ x := (le_div_iff₀ hlog2).mp hfl
          exact (div_le_one hx).mpr hmul
      have h1 : Tendsto (fun x : ℝ ↦
          Real.log (6 * (6 / Real.pi ^ 2)) / x + ((n x : ℝ) * Real.log 2) / x)
          atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add hsq
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have hlim_lo : Tendsto (fun x : ℝ ↦
        (Real.log (6 / Real.pi ^ 2) + ((n x : ℝ) * Real.log 2 - 2 * Real.log (n x : ℝ))) / x)
        atTop (𝓝 1) := by
      have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (n x : ℝ) / x) atTop (𝓝 0) := by
        have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hcomp : Tendsto (fun x : ℝ ↦ (Real.log (n x : ℝ) / (n x : ℝ)) * ((n x : ℝ) / x))
            atTop (𝓝 (0 * (1 / Real.log 2))) := by
          refine (hbase.comp (tendsto_natCast_atTop_atTop.comp hn_top)).mul ?_
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (g := fun x : ℝ ↦ 1 / Real.log 2 - 1 / x) ?_ tendsto_const_nhds ?_ ?_
          · have hsub : Tendsto (fun x : ℝ ↦ 1 / Real.log 2 - 1 / x)
                atTop (𝓝 (1 / Real.log 2 - 0)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
            rwa [sub_zero] at hsub
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hfl : x / Real.log 2 - 1 < (n x : ℝ) := Nat.sub_one_lt_floor _
            calc 1 / Real.log 2 - 1 / x = (x / Real.log 2 - 1) / x := by
                  field_simp [hx.ne', hlog2.ne']
              _ ≤ (n x : ℝ) / x := div_le_div_of_nonneg_right hfl.le hx.le
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hfl : (n x : ℝ) ≤ x / Real.log 2 := Nat.floor_le (div_nonneg hx.le hlog2.le)
            calc (n x : ℝ) / x ≤ (x / Real.log 2) / x := div_le_div_of_nonneg_right hfl hx.le
              _ = 1 / Real.log 2 := by field_simp [hx.ne', hlog2.ne']
        rw [zero_mul] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [hn_top.eventually_ge_atTop 1] with x hx
        have hnx_ne : ((n x : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hx).ne'
        field_simp [hnx_ne]
      have h1 : Tendsto (fun x : ℝ ↦
          (Real.log (6 / Real.pi ^ 2) + (n x : ℝ) * Real.log 2) / x -
            2 * (Real.log (n x : ℝ) / x)) atTop (𝓝 (1 - 2 * 0)) := by
        refine Tendsto.sub ?_ (hlog_ratio.const_mul 2)
        have hdiff : Tendsto (fun x : ℝ ↦
            (Real.log (6 * (6 / Real.pi ^ 2)) + (n x : ℝ) * Real.log 2) / x -
              Real.log 6 / x) atTop (𝓝 (1 - 0)) :=
          hlim_hi.sub (tendsto_const_nhds.div_atTop tendsto_id)
        rw [sub_zero] at hdiff
        refine hdiff.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.log_mul (by norm_num) hconst_pos.ne']
        field_simp [hx.ne']; ring
      rw [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hn_top.eventually_ge_atTop 1,
        hn_top.eventually dyadicTerm_partial_sum_sandwich] with x hx hnx hsand
      rw [hW_eq x hx.le]
      have hnx_pos : (0 : ℝ) < (n x : ℝ) := Nat.cast_pos.mpr hnx
      have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (n x), dyadicTerm k :=
        (by dsimp only [dyadicTerm]; positivity : 0 < dyadicTerm (n x)).trans_le hsand.1
      have hlog_ge : Real.log (6 / Real.pi ^ 2) +
          ((n x : ℝ) * Real.log 2 - 2 * Real.log (n x : ℝ)) ≤
          Real.log ((6 / Real.pi ^ 2) * ∑ k ∈ Finset.Icc 1 (n x), dyadicTerm k) := by
        rw [Real.log_mul hconst_pos.ne' hsum_pos.ne']
        have hterm_log : (n x : ℝ) * Real.log 2 - 2 * Real.log (n x : ℝ) =
            Real.log (dyadicTerm (n x)) := by
          dsimp only [dyadicTerm]
          rw [Real.log_div (by positivity) (sq_pos_of_pos hnx_pos).ne', Real.log_pow, Real.log_pow]
          ring
        linarith [Real.log_le_log (by dsimp only [dyadicTerm]; positivity) hsand.1]
      exact div_le_div_of_nonneg_right hlog_ge hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hn_top.eventually_ge_atTop 1,
        hn_top.eventually dyadicTerm_partial_sum_sandwich] with x hx hnx hsand
      rw [hW_eq x hx.le]
      have hnx_pos : (0 : ℝ) < (n x : ℝ) := Nat.cast_pos.mpr hnx
      have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (n x), dyadicTerm k :=
        (by dsimp only [dyadicTerm]; positivity : 0 < dyadicTerm (n x)).trans_le hsand.1
      have hlog_le : Real.log ((6 / Real.pi ^ 2) * ∑ k ∈ Finset.Icc 1 (n x), dyadicTerm k) ≤
          Real.log (6 * (6 / Real.pi ^ 2)) + (n x : ℝ) * Real.log 2 := by
        rw [Real.log_mul hconst_pos.ne' hsum_pos.ne', Real.log_mul (by norm_num) hconst_pos.ne']
        have h1 : Real.log (∑ k ∈ Finset.Icc 1 (n x), dyadicTerm k) ≤
            Real.log (6 * dyadicTerm (n x)) := Real.log_le_log hsum_pos hsand.2
        have h2 : Real.log (6 * dyadicTerm (n x)) =
            Real.log 6 + ((n x : ℝ) * Real.log 2 - 2 * Real.log (n x : ℝ)) := by
          dsimp only [dyadicTerm]
          rw [Real.log_mul (by norm_num) (by positivity),
            Real.log_div (by positivity) (sq_pos_of_pos hnx_pos).ne', Real.log_pow, Real.log_pow]
          ring
        have hlogn_nn : 0 ≤ Real.log (n x : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hnx)
        linarith
      exact div_le_div_of_nonneg_right hlog_le hx.le

/-- **Weighted dyadic full-rate theorem**: when
`τ_{2^{-k}} / (k log 2) → 1 / I` `Q`-almost surely (`0 < I`), the weighted dyadic aggregate
`M_t^{dy}` achieves the full asymptotic logarithmic growth rate `I`. -/
theorem weightedDyadicProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {τ : ℕ → Ω → WithTop ℕ} {I : ℝ} (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (fun k : ℕ ↦ (k : ℝ) * Real.log 2) I τ) :
    HasLogGrowthAE Q (weightedDyadicProcess τ) I := by
  have hAO' : HasAlmostSureRate Q (logLevel dyadicLevel) I τ := by
    have heq : logLevel dyadicLevel = fun k : ℕ ↦ (k : ℝ) * Real.log 2 := by
      ext k; exact logLevel_dyadicLevel k
    rwa [heq]
  have hprof := weightedDyadicProfile_hasProfileExponent
  have hprof_real := hasProfileExponent_iff_toReal.mp hprof
  have hW_top : Tendsto (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight)
      atTop (𝓝 ⊤) := by
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro B
    have hlog_top : Tendsto
        (fun x : ℝ ↦
          Real.log (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight x).toReal / x)
        atTop (𝓝 1) := by simpa using hprof_real.2
    have hhalf : ∀ᶠ x : ℝ in atTop, x / 2 ≤
        Real.log (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight x).toReal := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hlog_top.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx hlt
      have h1 := (le_div_iff₀ hx).mp hlt.le
      linarith
    filter_upwards [eventually_gt_atTop (0 : ℝ), hprof_real.1, hhalf,
      eventually_gt_atTop (2 * max (B : ℝ) 1)] with x hx hpos hlo hbig
    have hB_lt : (B : ℝ) <
        (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight x).toReal := by
      have h1 : max (B : ℝ) 1 < x / 2 := by
        have := le_max_left (B : ℝ) 1; linarith
      calc (B : ℝ) ≤ max (B : ℝ) 1 := le_max_left _ _
        _ < x / 2 := h1
        _ ≤ Real.log (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight x).toReal :=
            hlo
        _ < (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight x).toReal :=
            (Real.log_le_sub_one_of_pos hpos).trans_lt (by linarith)
    by_contra hle
    push Not at hle
    have hne_top : weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight x ≠ ⊤ :=
      (hle.trans_lt ENNReal.coe_lt_top).ne
    have hle' :
        (weightProfileENNReal (logLevel dyadicLevel) weightedDyadicWeight x).toReal ≤ (B : ℝ) :=
      (ENNReal.toReal_le_toReal hne_top ENNReal.coe_ne_top).mpr hle
    linarith
  have hres := waitProcess_hasLogGrowthAE dyadicLevel_isLevelSchedule
    weightedDyadicWeight_isSubprobWeightSeq hI hAO' hW_top hprof
  rw [one_mul] at hres
  exact hres

/-- Real-valued form of `weightedDyadicProcess_hasLogGrowthAE`. -/
theorem weightedDyadicRealProcess_hasLogGrowthAE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {τ : ℕ → Ω → WithTop ℕ} {I : ℝ} (hI : 0 < I)
    (hAO : HasAlmostSureRate Q (fun k : ℕ ↦ (k : ℝ) * Real.log 2) I τ) :
    ∀ᵐ ω ∂Q, (∀ᶠ t in atTop, 0 < weightedDyadicRealProcess τ t ω) ∧
      Tendsto (fun t : ℕ ↦ Real.log (weightedDyadicRealProcess τ t ω) / (t : ℝ))
        atTop (𝓝 I) := by
  have h := weightedDyadicProcess_hasLogGrowthAE hI hAO
  rw [hasLogGrowthAE_iff_toReal] at h
  exact h

end WeightedDyadic

end Papers.arxiv_2605_12720
