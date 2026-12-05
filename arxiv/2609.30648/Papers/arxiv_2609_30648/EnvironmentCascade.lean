module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2609_30648.Environment

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.MGFAnalytic
import Papers.arxiv_2609_30648.AppendixLimits

/-!
# Multiplicative Cascade Separation and Single-Ray Logarithmic Strong Law

This module formalizes the variance and sub-Gaussian comparison theory for non-homogeneous random
weight environments in Oraby and Telcs (`arXiv:2609.30648v1`), including the implication from
Condition A$'$ to Condition A, Hoeffding's boundedness criterion for Condition A$'$, the two-point
multiplicative cascade separating Condition A from Condition A$'$, and the single-ray logarithmic
strong law of large numbers under Condition A, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.30648».HasCondAPrime.hasCondA`: Condition A$'$ implies Condition A via
  cumulant-generating-function variance domination $\mathrm{Var}_Q(\log r_n) \le \tau_n^2$.
* `Papers.«arxiv-2609.30648».hasCondAPrime_of_ae_abs_logIncrement_le`: Hoeffding boundedness
  criterion $|\xi_n| \le b_n$ a.s. with $\sum b_n^2 / \log n < \infty$.
* `Papers.«arxiv-2609.30648».variance_log_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2609.30648».cascadeProb`, `Papers.«arxiv-2609.30648».cascadeMeasure`,
  `Papers.«arxiv-2609.30648».cascadeRatio`, `Papers.«arxiv-2609.30648».isRandomWeightEnv_cascade`,
  `Papers.«arxiv-2609.30648».hasCondA_cascade`,
  `Papers.«arxiv-2609.30648».not_hasCondAPrime_cascade`: two-point multiplicative cascade satisfying
  Condition A for all $a, b$ and $c, \varepsilon > 0$ while failing Condition A$'$ whenever
  $a \ne b$ and $0 < \varepsilon < 1$.
* `Papers.«arxiv-2609.30648».ae_tendsto_log_envWeight_sub_meanLogWeight_div_log_zero`,
  `Papers.«arxiv-2609.30648».ae_tendsto_log_envWeight_div_log`: single-ray centered and uncentered
  logarithmic strong laws of large numbers under Condition A.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2609.30648v1`):
* Section 1 (`\label{S1}`, lines 104–117): multiplicative cascade example and Remark 1.
* Section 3 (lines 269–272): single-ray logarithmic strong law under Condition A (Remark 5).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Variance bounds, Hoeffding boundedness, and two-point cascade separation -/

section CascadeSeparation

private lemma integral_eq_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) : ∫ ω, X ω ∂μ = 0 := by
  have hintX : Integrable X μ := (h.memLp 2).integrable one_le_two
  have hle : ∀ t : ℝ, t * (∫ ω, X ω ∂μ) ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) - 1 := fun t ↦ by
    have hpt : ∀ ω, t * X ω + 1 ≤ Real.exp (t * X ω) := fun ω ↦ Real.add_one_le_exp (t * X ω)
    have hint1 : Integrable (fun ω ↦ t * X ω + 1) μ := (hintX.const_mul t).add (integrable_const 1)
    have hmgf : ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := h.mgf_le t
    have hint_lhs : ∫ ω, t * X ω + 1 ∂μ = t * (∫ ω, X ω ∂μ) + 1 := by
      rw [integral_add (hintX.const_mul t) (integrable_const 1), integral_const_mul,
        integral_const, smul_eq_mul]
      simp [Measure.real]
    linarith [integral_mono hint1 (h.integrable_exp_mul t) hpt]
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp ((c : ℝ) * t ^ 2 / 2) - 1) 0 0 := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * 0 ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
    have harg : HasDerivAt (fun t : ℝ ↦ (c : ℝ) * t ^ 2 / 2)
        ((c : ℝ) * (2 * 0 ^ (2 - 1)) / 2) 0 := (hpow.const_mul (c : ℝ)).div_const 2
    simpa using harg.exp.sub_const 1
  have hslope : Tendsto (fun t : ℝ ↦ (Real.exp ((c : ℝ) * t ^ 2 / 2) - 1) / t)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hpos_lim : ∫ ω, X ω ∂μ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (hslope.mono_left (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ ht ↦ ne_of_gt ht))
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (le_div_iff₀ (Set.mem_Ioi.mp ht)).mpr (by linarith [hle t]))
  have hneg_lim : 0 ≤ ∫ ω, X ω ∂μ :=
    le_of_tendsto_of_tendsto
      (hslope.mono_left (nhdsWithin_mono 0 (s := Set.Iio 0) fun _ ht ↦ ne_of_lt ht))
      tendsto_const_nhds
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (div_le_iff_of_neg (Set.mem_Iio.mp ht)).mpr (by linarith [hle t]))
  exact le_antisymm hpos_lim hneg_lim

private lemma variance_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) : variance X μ ≤ c := by
  have hmean : ∫ ω, X ω ∂μ = 0 := integral_eq_zero_of_hasSubgaussianMGF h
  have huniv : interior (integrableExpSet X μ) = Set.univ := by
    rw [h.integrableExpSet_eq_univ, interior_univ]
  have hm0 : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by simp [huniv]
  have hd0 : deriv (cgf X μ) 0 = 0 := by rw [deriv_cgf_zero hm0, hmean, zero_div]
  have h2_zero : iteratedDeriv 2 (cgf X μ) 0 = ∫ ω, X ω ^ 2 ∂μ := by
    rw [iteratedDeriv_two_cgf hm0, hd0]; simp [mgf]
  have hcont : ContinuousAt (iteratedDeriv 2 (cgf X μ)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_cgf.iterated_deriv 2 0 hm0).continuousAt
  have hsq : ∫ ω, X ω ^ 2 ∂μ ≤ c := by
    by_contra! hgt
    rw [← h2_zero] at hgt
    obtain ⟨r, hr, hr_lt⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (lt_mem_nhds hgt))
    obtain ⟨u, hu, hcgf⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul (half_pos hr)
      hmean (by simp [huniv])
    have hcu : (c : ℝ) < iteratedDeriv 2 (cgf X μ) u :=
      hr_lt (by rw [Real.dist_0_eq_abs, abs_of_pos hu.1]; linarith [hu.2])
    have hle : iteratedDeriv 2 (cgf X μ) u * (r / 2) ^ 2 / 2 ≤ c * (r / 2) ^ 2 / 2 :=
      hcgf ▸ h.cgf_le (r / 2)
    linarith [mul_lt_mul_of_pos_right hcu (show 0 < (r / 2) ^ 2 / 2 by positivity)]
  rw [variance_eq_sub (h.memLp 2), hmean]
  simpa using hsq

/-- **Condition A$'$ implies Condition A**: sub-Gaussian log-increments with `∑ τ_n² / log n < ∞`
satisfy `Var_Q(log r_n) ≤ τ_n²` and hence `∑ Var_Q(log r_n) / (log n)² < ∞`. -/
theorem HasCondAPrime.hasCondA {Ω_w : Type*} [MeasurableSpace Ω_w]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ}
    (henv : IsRandomWeightEnv Q r) (hA' : HasCondAPrime Q r) : HasCondA Q r := by
  obtain ⟨_, c, hsum, hc⟩ := hasCondAPrime_iff_hasSubgaussianMGF.mp hA'
  rw [hasCondA_iff]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hsub : MemLp (logIncrement Q r n) 2 Q := (hc n hn).memLp 2
    exact (MeasureTheory.MemLp.add hsub (memLp_const (∫ ω', Real.log (r n ω') ∂Q))).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ by simp [logIncrement_apply])
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (fun k ↦ ?_) (hsum.mul_left (Real.log 2)⁻¹)
    have hvar : variance (fun ω ↦ Real.log (r (k + 2) ω)) Q ≤ c (k + 2) := by
      rw [← variance_logIncrement (henv.measurable (by omega : 1 ≤ k + 2)).aemeasurable]
      exact variance_le_of_hasSubgaussianMGF (hc (k + 2) (by omega))
    have hlog_ge : Real.log 2 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast (show 2 ≤ k + 2 by omega))
    have hlog_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) := hlog2.trans_le hlog_ge
    calc variance (fun ω ↦ Real.log (r (k + 2) ω)) Q / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2
        ≤ (c (k + 2) : ℝ) / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 := by gcongr
      _ ≤ (Real.log 2)⁻¹ * ((c (k + 2) : ℝ) / Real.log ((k + 2 : ℕ) : ℝ)) := by
          rw [inv_mul_eq_div, div_div, sq]; gcongr

/-- **Hoeffding boundedness criterion for Condition A$'$**: if `|ξ_n| ≤ b_n` `Q`-a.s. with
`b_n ≥ 0` and `∑_{n=2}^∞ b_n² / log n < ∞`, then `HasCondAPrime Q r` holds. -/
theorem hasCondAPrime_of_ae_abs_logIncrement_le {Ω_w : Type*} [MeasurableSpace Ω_w]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {b : ℕ → ℝ}
    (henv : IsRandomWeightEnv Q r) (hint : ∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q)
    (hb_nonneg : ∀ n ≥ 1, 0 ≤ b n) (hb : ∀ n ≥ 1, ∀ᵐ ω ∂Q, |logIncrement Q r n ω| ≤ b n)
    (hsum : Summable (fun k : ℕ ↦ (b (k + 2)) ^ 2 / Real.log ((k + 2 : ℕ) : ℝ))) :
    HasCondAPrime Q r := by
  rw [hasCondAPrime_iff_hasSubgaussianMGF]
  refine ⟨hint, fun n ↦ (Real.toNNReal (b n)) ^ 2,
    hsum.congr (fun k ↦ by rw [NNReal.coe_pow, Real.coe_toNNReal _ (hb_nonneg (k + 2) (by omega))]),
    fun n hn ↦ ?_⟩
  dsimp only
  have hIcc : ∀ᵐ ω ∂Q, logIncrement Q r n ω ∈ Set.Icc (-b n) (b n) :=
    (hb n hn).mono fun _ hω ↦ abs_le.mp hω
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (henv.measurable_logIncrement hn).aemeasurable hIcc (integral_logIncrement_eq_zero (hint n hn))
  have hpar : ((‖b n - -b n‖₊ / 2) ^ 2 : ℝ≥0) = (Real.toNNReal (b n)) ^ 2 := by
    ext
    have hbn := hb_nonneg n hn
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, Real.coe_toNNReal _ hbn]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
  rwa [← hpar]

/-- Exact log-variance identity for a two-point Bernoulli ratio taking value `ℓ` with probability
`q ∈ [0, 1]` and `m` with probability `1 - q`: `Var_Q(log X) = (log ℓ - log m)² q (1 - q)`. -/
theorem variance_log_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {X : Ω → ℝ} {ℓ m : ℝ} {q : unitInterval}
    (hX : HasLaw X (bernoulliMeasure ℓ m q) Q) :
    variance (fun ω ↦ Real.log (X ω)) Q =
      (Real.log ℓ - Real.log m) ^ 2 * (q : ℝ) * (1 - (q : ℝ)) := by
  have hid : IdentDistrib X id Q (bernoulliMeasure ℓ m q) :=
    ⟨hX.aemeasurable, measurable_id.aemeasurable, by simp [hX.map_eq]⟩
  have hveq : variance (fun ω ↦ Real.log (X ω)) Q = variance Real.log (bernoulliMeasure ℓ m q) :=
    (hid.comp Real.measurable_log).variance_eq
  rw [hveq, variance_eq_integral Real.measurable_log.aemeasurable]
  simp only [integral_bernoulliMeasure, smul_eq_mul]; ring

private lemma summable_one_div_nat_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ (1 + ε))) := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε))
  suffices hf : Summable f from (summable_nat_add_iff 2).mpr hf
  rw [← summable_condensed_iff_of_eventually_nonneg]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpow_pos : 0 < (Real.log 2) ^ (1 + ε) := Real.rpow_pos_of_pos hlog2 (1 + ε)
    have hp : Summable (fun k : ℕ ↦ (1 / (Real.log 2) ^ (1 + ε)) * (1 / (k : ℝ) ^ (1 + ε))) :=
      (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left _
    refine (summable_congr_atTop ?_).mp hp
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    dsimp only [f]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.mul_rpow hk_pos.le hlog2.le]
    field_simp [hpow_pos.ne', (Real.rpow_pos_of_pos hk_pos (1 + ε)).ne']
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hlog.le _))
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_k : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
    dsimp only [f]; gcongr; exact_mod_cast Nat.le_succ k

/-- Clamped unit-interval probability `q_n = c / (n (log n)^{1 + ε})` for `n ≥ 2` (with
`q_0 = q_1 = 1 / 2`) in the two-point multiplicative cascade. -/
noncomputable def cascadeProb (c ε : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one
    (if n < 2 then (1 / 2 : ℝ) else c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)))

/-- Definitional formula for `cascadeProb`. -/
theorem cascadeProb_def (c ε : ℝ) (n : ℕ) :
    cascadeProb c ε n = Set.projIcc 0 1 zero_le_one
      (if n < 2 then (1 / 2 : ℝ) else c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε))) := by rfl

/-- Pointwise evaluation of `cascadeProb` in `ℝ`. -/
@[simp, grind =]
theorem cascadeProb_coe (c ε : ℝ) (n : ℕ) :
    (cascadeProb c ε n : ℝ) = max 0 (min 1 (if n < 2 then (1 / 2 : ℝ)
      else c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)))) := by rfl

/-- For `c > 0` and `ε > 0`, `cascadeProb c ε n` eventually equals `c / (n (log n)^{1 + ε})` and
converges to `0`. -/
theorem eventually_cascadeProb_eq {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop,
      (cascadeProb c ε n : ℝ) = c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε))) ∧
      Tendsto (fun n : ℕ ↦ (cascadeProb c ε n : ℝ)) atTop (𝓝 0) := by
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hden_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ ((tendsto_rpow_atTop (by linarith)).comp hlog_nat)
  have hq_zero : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε))) atTop (𝓝 0) :=
    by simpa [div_eq_mul_inv] using hden_top.inv_tendsto_atTop.const_mul c
  have hev : ∀ᶠ n : ℕ in atTop,
      (cascadeProb c ε n : ℝ) = c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)) := by
    filter_upwards [eventually_ge_atTop 2, hq_zero.eventually (gt_mem_nhds zero_lt_one)]
      with n hn hlt1
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hpos : 0 ≤ c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)) :=
      div_nonneg hc.le (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hlog.le _))
    rw [cascadeProb_coe, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      min_eq_right hlt1.le, max_eq_right hpos]
  exact ⟨hev, hq_zero.congr' (hev.mono fun _ h ↦ h.symm)⟩

/-- Canonical infinite-product probability measure for the two-point multiplicative cascade with
level ratios `c₁ * n^a` (prob `cascadeProb c ε n`) and `c₂ * n^b` (otherwise). -/
noncomputable def cascadeMeasure (c ε c₁ c₂ a b : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun (n : ℕ) ↦
    bernoulliMeasure (c₁ * (n : ℝ) ^ a) (c₂ * (n : ℝ) ^ b) (cascadeProb c ε n)

/-- Definitional formula for `cascadeMeasure`. -/
theorem cascadeMeasure_def (c ε c₁ c₂ a b : ℝ) :
    cascadeMeasure c ε c₁ c₂ a b = Measure.infinitePi fun (n : ℕ) ↦
      bernoulliMeasure (c₁ * (n : ℝ) ^ a) (c₂ * (n : ℝ) ^ b) (cascadeProb c ε n) := by rfl

/-- `cascadeMeasure` is a probability measure for all parameters `c, ε, c₁, c₂, a, b`. -/
instance instIsProbabilityMeasureCascade (c ε c₁ c₂ a b : ℝ) :
    IsProbabilityMeasure (cascadeMeasure c ε c₁ c₂ a b) := by
  rw [cascadeMeasure_def]; infer_instance

/-- Coordinate ratio `r_n(ω) = ω n` on `ℕ → ℝ` for the multiplicative cascade. -/
def cascadeRatio (n : ℕ) (ω : ℕ → ℝ) : ℝ := ω n

/-- Definitional formula for `cascadeRatio`. -/
theorem cascadeRatio_def (n : ℕ) : cascadeRatio n = fun ω ↦ ω n := by rfl

/-- Pointwise evaluation of `cascadeRatio`. -/
@[simp, grind =]
theorem cascadeRatio_apply (n : ℕ) (ω : ℕ → ℝ) : cascadeRatio n ω = ω n := by rfl

/-- Marginal Bernoulli law of `cascadeRatio n` under `cascadeMeasure`. -/
theorem hasLaw_cascadeRatio (c ε c₁ c₂ a b : ℝ) (n : ℕ) :
    HasLaw (cascadeRatio n)
      (bernoulliMeasure (c₁ * (n : ℝ) ^ a) (c₂ * (n : ℝ) ^ b) (cascadeProb c ε n))
      (cascadeMeasure c ε c₁ c₂ a b) :=
  ⟨(measurable_pi_apply n).aemeasurable, by
    simpa [cascadeMeasure_def, cascadeRatio_def] using
      (measurePreserving_eval_infinitePi
        (fun (k : ℕ) ↦ bernoulliMeasure (c₁ * (k : ℝ) ^ a) (c₂ * (k : ℝ) ^ b)
          (cascadeProb c ε k)) n).map_eq⟩

/-- For `c₁ > 0` and `c₂ > 0`, `(cascadeMeasure c ε c₁ c₂ a b, cascadeRatio)` is a valid
non-homogeneous random weight environment. -/
theorem isRandomWeightEnv_cascade {c ε c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsRandomWeightEnv (cascadeMeasure c ε c₁ c₂ a b) cascadeRatio := by
  refine isRandomWeightEnv_infinitePi _ fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hℓ : 0 < c₁ * (n : ℝ) ^ a := mul_pos hc₁ (Real.rpow_pos_of_pos hn_pos a)
  have hm : 0 < c₂ * (n : ℝ) ^ b := mul_pos hc₂ (Real.rpow_pos_of_pos hn_pos b)
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext; simp]
  exact bernoulliMeasure_apply_of_notMem_of_notMem (cascadeProb c ε n) measurableSet_Iic
    (by simp [hℓ]) (by simp [hm])

private lemma tendsto_cascade_log_diff_div_log_sq {c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Tendsto (fun n : ℕ ↦
      ((Real.log (c₁ * (n : ℝ) ^ a) - Real.log (c₂ * (n : ℝ) ^ b)) / Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 ((a - b) ^ 2)) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ ↦ (Real.log c₁ - Real.log c₂) / Real.log (n : ℝ) + (a - b))
      atTop (𝓝 (a - b)) := by
    simpa [div_eq_mul_inv, zero_add] using
      (hlog_top.inv_tendsto_atTop.const_mul (Real.log c₁ - Real.log c₂)).add_const (a - b)
  refine (h0.pow 2).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  congr 1
  rw [Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos hn_pos a).ne',
    Real.log_mul hc₂.ne' (Real.rpow_pos_of_pos hn_pos b).ne',
    Real.log_rpow hn_pos, Real.log_rpow hn_pos]
  field_simp [hlog_ne]; ring

/-- **Cascade satisfies Condition A**: for all `c > 0`, `ε > 0`, `c₁ > 0`, `c₂ > 0`, and any
exponents `a, b : ℝ`, the multiplicative cascade satisfies `HasCondA`. -/
theorem hasCondA_cascade {c ε c₁ c₂ a b : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasCondA (cascadeMeasure c ε c₁ c₂ a b) cascadeRatio := by
  rw [hasCondA_iff]
  refine ⟨fun n _ ↦ ?_, ?_⟩
  · have hlaw := hasLaw_cascadeRatio c ε c₁ c₂ a b n
    let M : ℝ := max |Real.log (c₁ * (n : ℝ) ^ a)| |Real.log (c₂ * (n : ℝ) ^ b)|
    refine MemLp.of_bound ((Real.measurable_log.comp (measurable_pi_apply n)).aestronglyMeasurable)
      M ?_
    have hae_ber : ∀ᵐ x ∂bernoulliMeasure (c₁ * (n : ℝ) ^ a) (c₂ * (n : ℝ) ^ b)
        (cascadeProb c ε n), ‖Real.log x‖ ≤ M := by
      rw [ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem _
        (measurableSet_le Real.measurable_log.norm measurable_const).compl
        (by simp [M, Real.norm_eq_abs]) (by simp [M, Real.norm_eq_abs])
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable (hlaw.map_eq.symm ▸ hae_ber)
  · obtain ⟨hev, _⟩ := eventually_cascadeProb_eq hc hε
    have hu_bdd : ∀ᶠ n : ℕ in atTop,
        ((Real.log (c₁ * (n : ℝ) ^ a) - Real.log (c₂ * (n : ℝ) ^ b)) / Real.log (n : ℝ)) ^ 2 ≤
          (a - b) ^ 2 + 1 :=
      (tendsto_cascade_log_diff_div_log_sq hc₁ hc₂).eventually
        (ge_mem_nhds (by linarith : (a - b) ^ 2 < (a - b) ^ 2 + 1))
    have hdom : Summable (fun k : ℕ ↦ ((a - b) ^ 2 + 1) * c *
        (1 / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ (1 + ε)))) :=
      (summable_one_div_nat_mul_log_rpow hε).mul_left (((a - b) ^ 2 + 1) * c)
    refine Summable.of_norm_bounded_eventually_nat hdom ?_
    have hshift : ∀ᶠ k : ℕ in atTop,
        (cascadeProb c ε (k + 2) : ℝ) =
          c / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ (1 + ε)) ∧
        ((Real.log (c₁ * ((k + 2 : ℕ) : ℝ) ^ a) - Real.log (c₂ * ((k + 2 : ℕ) : ℝ) ^ b)) /
          Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 ≤ (a - b) ^ 2 + 1 :=
      (tendsto_add_atTop_nat 2).eventually (hev.and hu_bdd)
    filter_upwards [hshift] with k ⟨hqk, huk⟩
    have hvar := variance_log_of_hasLaw_bernoulliMeasure (hasLaw_cascadeRatio c ε c₁ c₂ a b (k + 2))
    have hnn : 0 ≤ variance (fun ω ↦ Real.log (cascadeRatio (k + 2) ω))
        (cascadeMeasure c ε c₁ c₂ a b) / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn, hvar]
    have hq_le1 : 1 - (cascadeProb c ε (k + 2) : ℝ) ≤ 1 :=
      sub_le_self 1 (cascadeProb c ε (k + 2)).2.1
    have hq_nn : 0 ≤ 1 - (cascadeProb c ε (k + 2) : ℝ) :=
      sub_nonneg.mpr (cascadeProb c ε (k + 2)).2.2
    have hq_pos : 0 ≤ (cascadeProb c ε (k + 2) : ℝ) := (cascadeProb c ε (k + 2)).2.1
    have hrew : (Real.log (c₁ * ((k + 2 : ℕ) : ℝ) ^ a) - Real.log (c₂ * ((k + 2 : ℕ) : ℝ) ^ b)) ^ 2
        * (cascadeProb c ε (k + 2) : ℝ) * (1 - (cascadeProb c ε (k + 2) : ℝ)) /
        (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 =
        (((Real.log (c₁ * ((k + 2 : ℕ) : ℝ) ^ a) - Real.log (c₂ * ((k + 2 : ℕ) : ℝ) ^ b)) /
          Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) *
          (cascadeProb c ε (k + 2) : ℝ) * (1 - (cascadeProb c ε (k + 2) : ℝ)) := by
      rw [div_pow]; ring
    rw [hrew]
    calc (((Real.log (c₁ * ((k + 2 : ℕ) : ℝ) ^ a) - Real.log (c₂ * ((k + 2 : ℕ) : ℝ) ^ b)) /
            Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) *
            (cascadeProb c ε (k + 2) : ℝ) * (1 - (cascadeProb c ε (k + 2) : ℝ))
        ≤ ((a - b) ^ 2 + 1) * (cascadeProb c ε (k + 2) : ℝ) * 1 := by gcongr
      _ = ((a - b) ^ 2 + 1) * c *
            (1 / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ (1 + ε))) := by
          rw [hqk]; ring

/-- **Cascade fails Condition A$'$ for `a ≠ b` and `0 < ε < 1`**: the cumulative variance
`∑_{i=1}^n Var_Q(log r_i)` grows faster than `log n`, contradicting `V_n = o(log n)`. -/
theorem not_hasCondAPrime_cascade {c ε c₁ c₂ a b : ℝ}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hab : a ≠ b) :
    ¬ HasCondAPrime (cascadeMeasure c ε c₁ c₂ a b) cascadeRatio := by
  intro hA'
  let Q := cascadeMeasure c ε c₁ c₂ a b
  have henv := isRandomWeightEnv_cascade (c := c) (ε := ε) (a := a) (b := b) hc₁ hc₂
  obtain ⟨_, τ, hsum_τ, hc_τ⟩ := hasCondAPrime_iff_hasSubgaussianMGF.mp hA'
  have hτ_zero : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, (τ i : ℝ)) / Real.log n)
      atTop (𝓝 0) := tendsto_sum_div_log_zero_of_summable_div_log hsum_τ
  let v : ℕ → ℝ := fun n ↦ variance (fun ω ↦ Real.log (cascadeRatio n ω)) Q
  have hv_le : ∀ i ≥ 1, v i ≤ (τ i : ℝ) := fun i hi ↦ by
    dsimp only [v]
    rw [← variance_logIncrement (henv.measurable hi).aemeasurable]
    exact variance_le_of_hasSubgaussianMGF (hc_τ i hi)
  obtain ⟨hev_q, hq_zero⟩ := eventually_cascadeProb_eq hc hε0
  have hcoef_pos : 0 < (a - b) ^ 2 * c * (1 - 0) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) hc) (by norm_num)
  have hcoef : Tendsto (fun n : ℕ ↦
      (((Real.log (c₁ * (n : ℝ) ^ a) - Real.log (c₂ * (n : ℝ) ^ b)) / Real.log (n : ℝ)) ^ 2) *
        c * (1 - (cascadeProb c ε n : ℝ))) atTop (𝓝 ((a - b) ^ 2 * c * (1 - 0))) :=
    ((tendsto_cascade_log_diff_div_log_sq hc₁ hc₂).mul_const c).mul
      (tendsto_const_nhds.sub hq_zero)
  have hlog_pow_top : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hnv_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * v n) atTop atTop := by
    refine (hcoef.pos_mul_atTop hcoef_pos hlog_pow_top).congr' ?_
    filter_upwards [eventually_ge_atTop 2, hev_q] with n hn hqn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    dsimp only [v]
    rw [variance_log_of_hasLaw_bernoulliMeasure (hasLaw_cascadeRatio c ε c₁ c₂ a b n), hqn]
    have hrpow : (Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ (1 + ε) =
        (Real.log (n : ℝ)) ^ (1 - ε) := by
      rw [← Real.rpow_natCast (Real.log (n : ℝ)) 2, Nat.cast_ofNat,
        ← Real.rpow_sub hlog_pos, show (2 : ℝ) - (1 + ε) = 1 - ε by ring]
    rw [div_pow]
    calc (((Real.log (c₁ * (n : ℝ) ^ a) - Real.log (c₂ * (n : ℝ) ^ b)) ^ 2 /
            (Real.log (n : ℝ)) ^ 2) * c *
            (1 - c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)))) * (Real.log (n : ℝ)) ^ (1 - ε)
        = (Real.log (c₁ * (n : ℝ) ^ a) - Real.log (c₂ * (n : ℝ) ^ b)) ^ 2 * c *
            (1 - c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε))) *
            ((Real.log (n : ℝ)) ^ (1 - ε) / (Real.log (n : ℝ)) ^ 2) := by ring
      _ = (n : ℝ) * ((Real.log (c₁ * (n : ℝ) ^ a) - Real.log (c₂ * (n : ℝ) ^ b)) ^ 2 *
            (c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε))) *
            (1 - c / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)))) := by
          rw [← hrpow]; field_simp [hn_ne, hlog_pos.ne',
            (Real.rpow_pos_of_pos hlog_pos (1 + ε)).ne']
  have hsum_top : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, v i) / Real.log n) atTop atTop :=
    EReal.tendsto_coe_nhds_top_iff.mp
      (tendsto_sum_Icc_div_log_ereal (EReal.tendsto_coe_nhds_top_iff.mpr hnv_top))
  obtain ⟨N, hN_gt1, hN_le1⟩ := ((eventually_ge_atTop 2).and
    ((hsum_top.eventually_gt_atTop 1).and (hτ_zero.eventually (gt_mem_nhds zero_lt_one)))).exists
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN_gt1)
  have hcmp : (∑ i ∈ Finset.Icc 1 N, v i) / Real.log N ≤
      (∑ i ∈ Finset.Icc 1 N, (τ i : ℝ)) / Real.log N :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i hi ↦ hv_le i (Finset.mem_Icc.mp hi).1) hlogN.le
  linarith [hN_le1.1, hN_le1.2]

end CascadeSeparation

/-! ### 2. Single-ray logarithmic strong law of large numbers -/

section SingleRayLogSLLN

private lemma tendsto_ereal_of_tendsto_add {u w : ℕ → ℝ} {g : ℝ} {α : EReal}
    (hu : Tendsto u atTop (𝓝 g))
    (hw : Tendsto (fun n : ℕ ↦ (w n : EReal)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ ((u n + w n : ℝ) : EReal)) atTop (𝓝 ((g : EReal) + α)) := by
  induction α using EReal.rec with
  | bot =>
    rw [EReal.add_bot, EReal.tendsto_coe_nhds_bot_iff]
    exact hu.add_atBot (EReal.tendsto_coe_nhds_bot_iff.mp hw)
  | coe a =>
    rw [← EReal.coe_add]
    exact EReal.tendsto_coe.mpr (hu.add (EReal.tendsto_coe.mp hw))
  | top =>
    rw [EReal.coe_add_top, EReal.tendsto_coe_nhds_top_iff]
    exact hu.add_atTop (EReal.tendsto_coe_nhds_top_iff.mp hw)

/-- **Single-ray centered logarithmic SLLN**: under `[IsProbabilityMeasure Q]`,
`IsRandomWeightEnv Q r`, and `HasCondA Q r`, `(log(w_n) - m_n) / log n → 0` `Q`-almost surely. -/
theorem ae_tendsto_log_envWeight_sub_meanLogWeight_div_log_zero
    {Ω_w : Type*} [MeasurableSpace Ω_w] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} (henv : IsRandomWeightEnv Q r) (hA : HasCondA Q r) :
    ∀ᵐ ω ∂Q,
      Tendsto (fun n : ℕ ↦ (Real.log (envWeight r n ω) - meanLogWeight Q r n) / Real.log n)
        atTop (𝓝 0) := by
  have ⟨hA1, hA2⟩ := hasCondA_iff.mp hA
  have hsum : Summable (fun k : ℕ ↦
      variance (fun ω ↦ Real.log (r (k + 2) ω)) Q / (Real.log (k + 2)) ^ 2) :=
    hA2.congr fun _ ↦ by push_cast; rfl
  filter_upwards [henv.ae_log_envWeight_sub_meanLogWeight,
    ae_tendsto_sum_Icc_sub_integral_div_log_zero_of_iIndepFun hA1 henv.iIndepFun_log hsum]
    with ω hdecomp hlim
  exact hlim.congr fun n ↦ by
    have hd := hdecomp n
    simp only [logIncrement_apply] at hd
    rw [hd]

/-- **Single-ray logarithmic growth law**: under `IsRandomWeightEnv Q r`, `HasCondA Q r`, and
`HasLogDrift Q r α`, `log(w_n) / log n → α` in `EReal` `Q`-almost surely. -/
theorem ae_tendsto_log_envWeight_div_log
    {Ω_w : Type*} [MeasurableSpace Ω_w] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} {α : EReal}
    (henv : IsRandomWeightEnv Q r) (hA : HasCondA Q r) (hdrift : HasLogDrift Q r α) :
    ∀ᵐ ω ∂Q,
      Tendsto (fun n : ℕ ↦ ((Real.log (envWeight r n ω) / Real.log n : ℝ) : EReal))
        atTop (𝓝 α) := by
  filter_upwards [ae_tendsto_log_envWeight_sub_meanLogWeight_div_log_zero henv hA] with ω hω
  have hadd := tendsto_ereal_of_tendsto_add hω hdrift.tendsto_meanLogWeight_div_log
  rw [EReal.coe_zero, zero_add] at hadd
  exact hadd.congr fun n ↦ by rw [← add_div, sub_add_cancel]

end SingleRayLogSLLN

end Papers.arxiv_2609_30648
