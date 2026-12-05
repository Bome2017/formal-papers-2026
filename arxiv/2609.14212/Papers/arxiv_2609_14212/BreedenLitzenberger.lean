module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sun, "Gaussian Normalized Coordinates
   and Risk-Neutral CDF Deformations", arXiv:2609.14212 (v1), https://arxiv.org/abs/2609.14212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Risk-Neutral Payoff Expectations, Share Measure, and Breeden–Litzenberger Derivative

This module establishes the measure-theoretic option pricing foundations used in the Bachelier and
Black implied-volatility deformation analyses of Jian Sun's preprint *Gaussian Normalized
Coordinates and Risk-Neutral CDF Deformations* (`arXiv:2609.14212v1`).

Specifically, for a measurable space `Ω`, a measure `Q : Measure Ω`, and an integrable terminal
underlying `S` (or normalized underlying `X = S_T / F`), we define undiscounted European call and
put expectations and the share measure `Q.withDensity (fun ω ↦ ENNReal.ofReal (X ω))`, prove
put-call parity and the share-measure put decomposition, and establish the Breeden–Litzenberger
right-derivative formula via dominated convergence in both strike and log-moneyness coordinates.

## Main declarations

- `callExpectation`, `putExpectation`: undiscounted European call and put payoff expectations.
- `shareMeasure`: Radon–Nikodym share measure with density `X` relative to `Q`.
- `integrable_max_sub_const`, `integrable_const_sub_max`: integrability of call and put payoffs.
- `putExpectation_sub_callExpectation`: put-call parity `P(K) - C(K) = K - ∫ ω, S ω ∂Q`.
- `isProbabilityMeasure_shareMeasure`, `shareMeasure_real_apply`: probability and set-measure
  properties of the share measure.
- `putExpectation_eq_mul_prob_sub_shareMeasure`: decomposition
  `P(K) = K * Q{X ≤ K} - shareMeasure{X ≤ K}`.
- `hasDerivWithinAt_callExpectation_Ioi`, `deriv_callExpectation_eq_prob_sub_one`,
  `one_add_deriv_callExpectation_eq_prob`: Breeden–Litzenberger right-derivative and two-sided
  derivative formulas in strike space.
- `hasDerivWithinAt_callExpectation_exp_Ioi`, `deriv_callExpectation_exp_eq_prob_sub_one`,
  `one_add_exp_neg_mul_deriv_callExpectation_exp`, `prob_log_le_eq_prob_le_exp`:
  Breeden–Litzenberger derivative formulas in log-moneyness `k = log(K / F)`.

## Source correspondence

- Section 3 (`prop:bachelier-cdf`): strike derivative identity `C'(K) = -Q(S_T > K)` and
  `Q(S_T ≤ K) = 1 + C'(K)`.
- Section 4 (`prop:black-cdfs`): share measure with density `X` relative to `Q`, log-strike
  derivative `h_Q(k) = 1 + e^{-k} c'(k)`, and normalized put decomposition
  `p(k) = E[(e^k - X)^+] = e^k h_Q(k) - h_S(k)`.
-/

@[expose] public section

namespace Papers.arxiv_2609_14212

open Filter MeasureTheory
open scoped Topology

section Definitions

/-- Undiscounted European call option payoff expectation `∫ ω, max (S ω - K) 0 ∂Q` for
terminal underlying `S` and strike `K` under measure `Q`. -/
noncomputable def callExpectation {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (S : Ω → ℝ)
    (K : ℝ) : ℝ :=
  ∫ ω, max (S ω - K) 0 ∂Q

theorem callExpectation_def {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (S : Ω → ℝ)
    (K : ℝ) :
    callExpectation Q S K = ∫ ω, max (S ω - K) 0 ∂Q :=
  rfl

/-- Undiscounted European put option payoff expectation `∫ ω, max (K - S ω) 0 ∂Q` for
terminal underlying `S` and strike `K` under measure `Q`. -/
noncomputable def putExpectation {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (S : Ω → ℝ)
    (K : ℝ) : ℝ :=
  ∫ ω, max (K - S ω) 0 ∂Q

theorem putExpectation_def {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (S : Ω → ℝ)
    (K : ℝ) :
    putExpectation Q S K = ∫ ω, max (K - S ω) 0 ∂Q :=
  rfl

/-- The share measure `Q.withDensity (fun ω ↦ ENNReal.ofReal (X ω))` obtained by tilting `Q`
by the nonnegative Radon–Nikodym derivative `X`. -/
noncomputable def shareMeasure {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X : Ω → ℝ) :
    Measure Ω :=
  Q.withDensity (fun ω ↦ ENNReal.ofReal (X ω))

theorem shareMeasure_def {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X : Ω → ℝ) :
    shareMeasure Q X = Q.withDensity (fun ω ↦ ENNReal.ofReal (X ω)) :=
  rfl

end Definitions

section IntegrabilityAndShareMeasure

private lemma integrable_max_zero {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f Q) :
    Integrable (fun ω ↦ max (f ω) 0) Q := by
  refine hf.mono ((continuous_id.max continuous_const).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (ae_of_all Q fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right (f ω) 0), Real.norm_eq_abs (f ω)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma exists_measurableSet_ae_eq_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {S : Ω → ℝ} (hS : Integrable S Q) (K : ℝ) :
    ∃ s' : Set Ω, MeasurableSet s' ∧ {ω | S ω ≤ K} =ᵐ[Q] s' := by
  have hae : AEMeasurable S Q := hS.aestronglyMeasurable.aemeasurable
  refine ⟨{ω | hae.mk S ω ≤ K}, measurableSet_le hae.measurable_mk measurable_const, ?_⟩
  filter_upwards [hae.ae_eq_mk] with ω hω
  rw [hω]

/-- Integrability of the European call payoff `(S - K)^+` under a finite measure `Q` when `S`
is `Q`-integrable. -/
theorem integrable_max_sub_const {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q) (K : ℝ) :
    Integrable (fun ω ↦ max (S ω - K) 0) Q :=
  integrable_max_zero (hS.sub (integrable_const K))

/-- Integrability of the European put payoff `(K - S)^+` under a finite measure `Q` when `S`
is `Q`-integrable. -/
theorem integrable_const_sub_max {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q) (K : ℝ) :
    Integrable (fun ω ↦ max (K - S ω) 0) Q :=
  integrable_max_zero ((integrable_const K).sub hS)

/-- The share measure `shareMeasure Q X` is a finite measure whenever `X` is `Q`-integrable. -/
theorem isFiniteMeasure_shareMeasure {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → ℝ} (hX_int : Integrable X Q) :
    IsFiniteMeasure (shareMeasure Q X) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top hX_int.hasFiniteIntegral.ne ?_)
  refine lintegral_mono fun ω ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self (X ω))

/-- On any measurable set `s`, the real measure `(shareMeasure Q X).real s` equals the
`Q`-set integral `∫ ω in s, X ω ∂Q` whenever `X ≥ 0` `Q`-a.e. and `X` is `Q`-integrable. -/
theorem shareMeasure_real_apply {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → ℝ} (hX_nonneg : ∀ᵐ ω ∂Q, 0 ≤ X ω)
    (hX_int : Integrable X Q) {s : Set Ω} (hs : MeasurableSet s) :
    (shareMeasure Q X).real s = ∫ ω in s, X ω ∂Q := by
  have hX_nonneg_s : ∀ᵐ ω ∂(Q.restrict s), 0 ≤ X ω := ae_restrict_of_ae hX_nonneg
  rw [shareMeasure_def, Measure.real, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hX_int.integrableOn hX_nonneg_s,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hX_nonneg_s)]

/-- Event probabilities of `{Real.log (X ω) ≤ k}` and `{X ω ≤ Real.exp k}` coincide under any
measure `μ` for which `0 < X ω` `μ`-almost everywhere. -/
theorem prob_log_le_eq_prob_le_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂μ, 0 < X ω) (k : ℝ) :
    μ.real {ω | Real.log (X ω) ≤ k} = μ.real {ω | X ω ≤ Real.exp k} := by
  have hae : {ω | Real.log (X ω) ≤ k} =ᵐ[μ] {ω | X ω ≤ Real.exp k} := by
    filter_upwards [hX_pos] with ω hω
    exact Real.log_le_iff_le_exp hω
  rw [Measure.real, Measure.real, measure_congr hae]

/-- Event probabilities of `{Real.log (X ω) ≤ k}` and `{X ω ≤ Real.exp k}` coincide under
`shareMeasure Q X` whenever `0 < X ω` `Q`-almost everywhere. -/
theorem shareMeasure_prob_log_le_eq_prob_le_exp {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂Q, 0 < X ω) (k : ℝ) :
    (shareMeasure Q X).real {ω | Real.log (X ω) ≤ k} =
      (shareMeasure Q X).real {ω | X ω ≤ Real.exp k} :=
  prob_log_le_eq_prob_le_exp (shareMeasure Q X)
    (withDensity_absolutelyContinuous Q _ hX_pos) k

end IntegrabilityAndShareMeasure

section ProbabilityMeasureResults

/-- Put-call parity for undiscounted European option expectations under a probability measure
`Q`: `putExpectation Q S K - callExpectation Q S K = K - ∫ ω, S ω ∂Q`. -/
theorem putExpectation_sub_callExpectation {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q) (K : ℝ) :
    putExpectation Q S K - callExpectation Q S K = K - ∫ ω, S ω ∂Q := by
  rw [putExpectation_def, callExpectation_def,
    ← integral_sub (integrable_const_sub_max hS K) (integrable_max_sub_const hS K)]
  have hpt : (fun ω ↦ max (K - S ω) 0 - max (S ω - K) 0) = fun ω ↦ K - S ω := by
    ext ω
    rcases le_total (S ω) K with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
  rw [hpt, integral_sub (integrable_const K) hS, integral_const, smul_eq_mul, Measure.real,
    measure_univ, ENNReal.toReal_one, one_mul]

/-- If `X ≥ 0` `Q`-a.e. with `∫ ω, X ω ∂Q = 1`, then `shareMeasure Q X` is a probability
measure. -/
theorem isProbabilityMeasure_shareMeasure {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → ℝ} (hX_nonneg : ∀ᵐ ω ∂Q, 0 ≤ X ω)
    (hX_int : Integrable X Q) (hX_mean : ∫ ω, X ω ∂Q = 1) :
    IsProbabilityMeasure (shareMeasure Q X) := by
  refine ⟨?_⟩
  rw [shareMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hX_int hX_nonneg, hX_mean, ENNReal.ofReal_one]

/-- Decomposition of the European put expectation in terms of the risk-neutral CDF and share
measure:
`putExpectation Q X K = K * Q.real {ω | X ω ≤ K} - (shareMeasure Q X).real {ω | X ω ≤ K}`.
-/
theorem putExpectation_eq_mul_prob_sub_shareMeasure {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX_nonneg : ∀ᵐ ω ∂Q, 0 ≤ X ω)
    (hX_int : Integrable X Q) (K : ℝ) :
    putExpectation Q X K =
      K * Q.real {ω | X ω ≤ K} - (shareMeasure Q X).real {ω | X ω ≤ K} := by
  let s : Set Ω := {ω | X ω ≤ K}
  have hind : (fun ω ↦ max (K - X ω) 0) = s.indicator (fun ω ↦ K - X ω) := by
    ext ω
    by_cases hω : X ω ≤ K
    · have hmem : ω ∈ s := hω
      rw [Set.indicator_of_mem hmem, max_eq_left (sub_nonneg.mpr hω)]
    · have hmem : ω ∉ s := hω
      rw [Set.indicator_of_notMem hmem, max_eq_right (sub_nonpos.mpr (le_of_not_ge hω))]
  obtain ⟨s', hs', hs_ae⟩ := exists_measurableSet_ae_eq_le hX_int K
  have hind_ae : s.indicator (fun ω ↦ K - X ω) =ᵐ[Q] s'.indicator (fun ω ↦ K - X ω) := by
    filter_upwards [hs_ae] with ω hω
    have hmem : ω ∈ s ↔ ω ∈ s' := hω
    by_cases h1 : ω ∈ s
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mp h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hmem.mpr h1)]
  rw [putExpectation_def, hind, integral_congr_ae hind_ae, integral_indicator hs',
    integral_sub (integrable_const K).integrableOn hX_int.integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm, ← shareMeasure_real_apply hX_nonneg hX_int hs']
  have hQ_eq : Q.real s' = Q.real s := by
    rw [Measure.real, Measure.real, measure_congr hs_ae.symm]
  have hS_eq : (shareMeasure Q X).real s' = (shareMeasure Q X).real s := by
    rw [Measure.real, Measure.real, shareMeasure_def,
      measure_congr (withDensity_absolutelyContinuous Q _ hs_ae.symm)]
  rw [hQ_eq, hS_eq]

private lemma abs_max_zero_sub_max_zero (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_zero, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    linarith [neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    linarith [le_abs_self (a - b)]
  · rw [max_eq_left ha, max_eq_left hb]

/-- **Breeden–Litzenberger right-derivative theorem**: for a probability measure `Q` and
`Q`-integrable `S`, the call expectation `K ↦ callExpectation Q S K` has right derivative
`Q.real {ω | S ω ≤ K} - 1` at every strike `K`. -/
theorem hasDerivWithinAt_callExpectation_Ioi {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q) (K : ℝ) :
    HasDerivWithinAt (callExpectation Q S) (Q.real {ω | S ω ≤ K} - 1) (Set.Ioi K) K := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIoi_diff : Set.Ioi K \ {K} = Set.Ioi K :=
    Set.sdiff_singleton_eq_self (by simp : K ∉ Set.Ioi K)
  rw [hIoi_diff]
  let g : ℝ → Ω → ℝ := fun K' ω ↦ (K' - K)⁻¹ * (max (S ω - K') 0 - max (S ω - K) 0)
  have hslope_eq : slope (callExpectation Q S) K = fun K' ↦ ∫ ω, g K' ω ∂Q := by
    ext K'
    rw [slope_def_field, callExpectation_def, callExpectation_def,
      ← integral_sub (integrable_max_sub_const hS K') (integrable_max_sub_const hS K),
      div_eq_inv_mul, ← integral_const_mul]
  rw [hslope_eq]
  let lim : Ω → ℝ := fun ω ↦ if S ω ≤ K then 0 else -1
  have hmeas : ∀ᶠ K' in 𝓝[Set.Ioi K] K, AEStronglyMeasurable (g K') Q := by
    refine Eventually.of_forall fun K' ↦ ?_
    have hcont : Continuous (fun x : ℝ ↦ (K' - K)⁻¹ * (max (x - K') 0 - max (x - K) 0)) :=
      continuous_const.mul
        (((continuous_id.sub continuous_const).max continuous_const).sub
          ((continuous_id.sub continuous_const).max continuous_const))
    exact hcont.comp_aestronglyMeasurable hS.aestronglyMeasurable
  have hbound : ∀ᶠ K' in 𝓝[Set.Ioi K] K, ∀ᵐ ω ∂Q, ‖g K' ω‖ ≤ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with K' hK'
    refine ae_of_all Q fun ω ↦ ?_
    have hpos : 0 < K' - K := sub_pos.mpr hK'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc
      (K' - K)⁻¹ * |max (S ω - K') 0 - max (S ω - K) 0|
          ≤ (K' - K)⁻¹ * |(S ω - K') - (S ω - K)| :=
        mul_le_mul_of_nonneg_left (abs_max_zero_sub_max_zero _ _) (inv_pos.mpr hpos).le
      _ = (K' - K)⁻¹ * (K' - K) := by
        have hsub : (S ω - K') - (S ω - K) = -(K' - K) := by ring
        rw [hsub, abs_neg, abs_of_pos hpos]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hlim : ∀ᵐ ω ∂Q, Tendsto (fun K' ↦ g K' ω) (𝓝[Set.Ioi K] K) (𝓝 (lim ω)) := by
    refine ae_of_all Q fun ω ↦ ?_
    by_cases hω : S ω ≤ K
    · have hzero : ∀ᶠ K' in 𝓝[Set.Ioi K] K, g K' ω = 0 := by
        filter_upwards [self_mem_nhdsWithin] with K' hK'
        have hle1 : S ω - K' ≤ 0 := sub_nonpos.mpr (le_trans hω (le_of_lt hK'))
        have hle2 : S ω - K ≤ 0 := sub_nonpos.mpr hω
        simp [g, max_eq_right hle1, max_eq_right hle2]
      have hlim_val : lim ω = 0 := by simp [lim, hω]
      rw [hlim_val]
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hzero)
    · have hgt : K < S ω := lt_of_not_ge hω
      have hnhds : Set.Ioo K (S ω) ∈ 𝓝[Set.Ioi K] K :=
        inter_mem_nhdsWithin (Set.Ioi K) (Iio_mem_nhds hgt)
      have hneg_one : ∀ᶠ K' in 𝓝[Set.Ioi K] K, g K' ω = -1 := by
        filter_upwards [hnhds] with K' hK'
        have h1 : 0 ≤ S ω - K' := sub_nonneg.mpr (le_of_lt hK'.2)
        have h2 : 0 ≤ S ω - K := sub_nonneg.mpr (le_of_lt hgt)
        have hne : K' - K ≠ 0 := (sub_pos.mpr hK'.1).ne'
        simp only [g, max_eq_left h1, max_eq_left h2]
        have hsub : (S ω - K') - (S ω - K) = -(K' - K) := by ring
        rw [hsub, mul_neg, inv_mul_cancel₀ hne]
      have hlim_val : lim ω = -1 := by simp [lim, hω]
      rw [hlim_val]
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hneg_one)
  have hint_eq : ∫ ω, lim ω ∂Q = Q.real {ω | S ω ≤ K} - 1 := by
    obtain ⟨s', hs', hs_ae⟩ := exists_measurableSet_ae_eq_le hS K
    have hlim_ae : lim =ᵐ[Q] fun ω ↦ s'.indicator (1 : Ω → ℝ) ω - 1 := by
      filter_upwards [hs_ae] with ω hω
      change (if S ω ≤ K then (0 : ℝ) else -1) = s'.indicator (1 : Ω → ℝ) ω - 1
      have hmem : S ω ≤ K ↔ ω ∈ s' := hω
      by_cases h1 : S ω ≤ K
      · have h2 : ω ∈ s' := hmem.mp h1
        simp [h1, h2]
      · have h2 : ω ∉ s' := fun h ↦ h1 (hmem.mpr h)
        simp [h1, h2]
    have h1 : Integrable (s'.indicator (1 : Ω → ℝ)) Q :=
      (integrable_const (1 : ℝ)).indicator hs'
    rw [integral_congr_ae hlim_ae, integral_sub h1 (integrable_const (1 : ℝ)),
      integral_indicator_one hs', integral_const, smul_eq_mul, Measure.real, Measure.real,
      Measure.real, measure_univ, ENNReal.toReal_one, mul_one, measure_congr hs_ae]
  rw [← hint_eq]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas hbound
    (integrable_const (1 : ℝ)) hlim

/-- If `K ↦ callExpectation Q S K` is differentiable at `K`, its derivative equals
`Q.real {ω | S ω ≤ K} - 1`. -/
theorem deriv_callExpectation_eq_prob_sub_one {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q) (K : ℝ)
    (hdiff : DifferentiableAt ℝ (callExpectation Q S) K) :
    deriv (callExpectation Q S) K = Q.real {ω | S ω ≤ K} - 1 :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi K)
    hdiff.hasDerivAt.hasDerivWithinAt (hasDerivWithinAt_callExpectation_Ioi hS K)

/-- Risk-neutral CDF recovery from the strike derivative of the call expectation:
`1 + deriv (callExpectation Q S) K = Q.real {ω | S ω ≤ K}` at any differentiability point `K`. -/
theorem one_add_deriv_callExpectation_eq_prob {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q) (K : ℝ)
    (hdiff : DifferentiableAt ℝ (callExpectation Q S) K) :
    1 + deriv (callExpectation Q S) K = Q.real {ω | S ω ≤ K} := by
  rw [deriv_callExpectation_eq_prob_sub_one hS K hdiff, add_sub_cancel]

/-- **Breeden–Litzenberger right-derivative theorem in log-moneyness**: for a probability measure
`Q`, `Q`-integrable `X` with `0 < X ω` `Q`-a.e., the log-strike call expectation
`u ↦ callExpectation Q X (Real.exp u)` has right derivative
`Real.exp k * (Q.real {ω | Real.log (X ω) ≤ k} - 1)` at `k`. -/
theorem hasDerivWithinAt_callExpectation_exp_Ioi {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂Q, 0 < X ω)
    (hX_int : Integrable X Q) (k : ℝ) :
    HasDerivWithinAt (fun u ↦ callExpectation Q X (Real.exp u))
      (Real.exp k * (Q.real {ω | Real.log (X ω) ≤ k} - 1)) (Set.Ioi k) k := by
  have hf : HasDerivWithinAt (callExpectation Q X)
      (Q.real {ω | X ω ≤ Real.exp k} - 1) (Set.Ioi (Real.exp k)) (Real.exp k) :=
    hasDerivWithinAt_callExpectation_Ioi hX_int (Real.exp k)
  have hg : HasDerivWithinAt Real.exp (Real.exp k) (Set.Ioi k) k :=
    (Real.hasDerivAt_exp k).hasDerivWithinAt
  have hmaps : Set.MapsTo Real.exp (Set.Ioi k) (Set.Ioi (Real.exp k)) :=
    fun _ hu ↦ Real.exp_lt_exp.mpr hu
  have hcomp : HasDerivWithinAt (fun u ↦ callExpectation Q X (Real.exp u))
      ((Q.real {ω | X ω ≤ Real.exp k} - 1) * Real.exp k) (Set.Ioi k) k :=
    hf.comp k hg hmaps
  rwa [mul_comm, ← prob_log_le_eq_prob_le_exp Q hX_pos k] at hcomp

/-- Log-strike Breeden–Litzenberger derivative identity: at any differentiability point `k` of
`u ↦ callExpectation Q X (Real.exp u)`, the scaled derivative equals
`Q.real {ω | Real.log (X ω) ≤ k} - 1`. -/
theorem deriv_callExpectation_exp_eq_prob_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂Q, 0 < X ω)
    (hX_int : Integrable X Q) (k : ℝ)
    (hdiff : DifferentiableAt ℝ (fun u ↦ callExpectation Q X (Real.exp u)) k) :
    Real.exp (-k) * deriv (fun u ↦ callExpectation Q X (Real.exp u)) k =
      Q.real {ω | Real.log (X ω) ≤ k} - 1 := by
  have hderiv : deriv (fun u ↦ callExpectation Q X (Real.exp u)) k =
      Real.exp k * (Q.real {ω | Real.log (X ω) ≤ k} - 1) :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi k)
      hdiff.hasDerivAt.hasDerivWithinAt
      (hasDerivWithinAt_callExpectation_exp_Ioi hX_pos hX_int k)
  rw [hderiv, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Log-strike risk-neutral CDF recovery: at any differentiability point `k` of
`u ↦ callExpectation Q X (Real.exp u)`, `1 + Real.exp (-k) * deriv ...` equals
`Q.real {ω | Real.log (X ω) ≤ k}`. -/
theorem one_add_exp_neg_mul_deriv_callExpectation_exp {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂Q, 0 < X ω)
    (hX_int : Integrable X Q) (k : ℝ)
    (hdiff : DifferentiableAt ℝ (fun u ↦ callExpectation Q X (Real.exp u)) k) :
    1 + Real.exp (-k) * deriv (fun u ↦ callExpectation Q X (Real.exp u)) k =
      Q.real {ω | Real.log (X ω) ≤ k} := by
  rw [deriv_callExpectation_exp_eq_prob_sub_one hX_pos hX_int k hdiff, add_sub_cancel]

/-- Normalized European put decomposition in log-moneyness `k`:
`putExpectation Q X (Real.exp k)` equals
`Real.exp k * Q.real {ω | Real.log (X ω) ≤ k} - (shareMeasure Q X).real {ω | Real.log (X ω) ≤ k}`.
-/
theorem putExpectation_exp_eq_mul_prob_sub_shareMeasure {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂Q, 0 < X ω)
    (hX_int : Integrable X Q) (k : ℝ) :
    putExpectation Q X (Real.exp k) =
      Real.exp k * Q.real {ω | Real.log (X ω) ≤ k} -
        (shareMeasure Q X).real {ω | Real.log (X ω) ≤ k} := by
  have hX_nonneg : ∀ᵐ ω ∂Q, 0 ≤ X ω := hX_pos.mono fun _ h ↦ h.le
  rw [putExpectation_eq_mul_prob_sub_shareMeasure hX_nonneg hX_int (Real.exp k),
    prob_log_le_eq_prob_le_exp Q hX_pos k,
    shareMeasure_prob_log_le_eq_prob_le_exp Q hX_pos k]

end ProbabilityMeasureResults

end Papers.arxiv_2609_14212

end
