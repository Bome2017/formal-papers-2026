module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.FlowErgodicOpt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Papers.arxiv_2608_02933.Nonautonomous
public import Papers.arxiv_2608_02933.ScalarOneSided

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Response Diagnostics, Ergodic Response Intervals, and Periodic Nonautonomous Benchmark

Quantitative comparison of local cocycle response diagnostics $R_1, R_2$ across uniquely ergodic and
non-uniquely ergodic forcing bases (`arXiv:2608.02933v1`), together with a phase-dependent periodic
invariant-graph benchmark over `Real.Angle` instantiating all hypotheses of the nonautonomous
sampling theorem under standard Lean axioms:

1. **Cocycle response diagnostics and exponential tracking asymptotics**: `responseR1`,
   `responseR2`, exponential tracking error `2 * C * Real.exp (-lam * t)` toward
   `aTilde (θ t ω) - a (θ t ω)`, and reverse-triangle integral decay `2 * C / (lam * T)`.
2. **Unique ergodicity, non-uniquely ergodic response intervals, and generic-point limits**:
   attainment of `Dynamics.ergodicMin` and `Dynamics.ergodicMax` on `Dynamics.flowInvariantProbSet`,
   non-vacuous `liminf`–`limsup` bounds `ergodicMin ≤ liminf R_2 ≤ limsup R_2 ≤ ergodicMax` with
   explicit boundedness/coboundedness, pointwise and uniform limits under unique ergodicity, and the
   `IsGenericPoint` limit via `Dynamics.empiricalProbMeasure`.
3. **Intended-domain periodic invariant-graph witness over `Real.Angle`**: non-constant invariant
   graph `periodicInvariantGraph α ω = 1 + α * Real.Angle.sin ω` for `periodicForcedField α` over
   `periodicBaseFlow`, gauge-shift trajectory equivalence with `sharpScalarField`, phase-dependent
   fiber basin `Ioi (α * Real.Angle.sin ω)`, exact nonautonomous intensity `1 / 2`, and
   instantiation of `naSampledIntensity_bounds` and `tendsto_naSampledIntensity_div` (`α = 1 / 10`).

## Main declarations

* `Papers.«arxiv-2608.02933».responseR1`, `Papers.«arxiv-2608.02933».responseR2`,
  `Papers.«arxiv-2608.02933».norm_responseR1_sub_le`,
  `Papers.«arxiv-2608.02933».abs_responseR2_sub_le`
* `Papers.«arxiv-2608.02933».exists_mem_flowInvariantProbSet_eq_ergodicExtrema`,
  `Papers.«arxiv-2608.02933».responseR2_ergodic_interval_bounds`,
  `Papers.«arxiv-2608.02933».tendsto_responseR2_of_uniqueErgodic`,
  `Papers.«arxiv-2608.02933».uniform_tendsto_responseR2_of_uniqueErgodic`,
  `Papers.«arxiv-2608.02933».IsGenericPoint`,
  `Papers.«arxiv-2608.02933».tendsto_responseR2_of_isGenericPoint`
* `Papers.«arxiv-2608.02933».periodicBaseFlow`, `Papers.«arxiv-2608.02933».periodicForcedField`,
  `Papers.«arxiv-2608.02933».periodicInvariantGraph`,
  `Papers.«arxiv-2608.02933».isUniformlyAttractingGraph_periodicInvariantGraph`,
  `Papers.«arxiv-2608.02933».naIntensity_periodicForcedField`,
  `Papers.«arxiv-2608.02933».periodicForcedField_one_tenth_sampling_witness`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933v1`):
  `\label{eq:first-graph-exponential-tracking}`, `\label{eq:second-graph-exponential-tracking}`,
  `\label{prop:response-asymptotics}`, `\label{eq:R1-graph-asymptotic}`,
  `\label{prop:response-invariant-measure-interval}`, `\label{eq:R2-generic-measure-limit}`,
  `\label{thm:nonautonomous-sampling}`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Cocycle Response Diagnostics and Exponential Tracking Asymptotics -/

section ResponseAsymptotics
variable {Ω E : Type*} [NormedAddCommGroup E]

/-- Instantaneous fiber response diagnostic $R_1(t; \omega, x_0) =
\widetilde{\varphi}(t, \omega, x_0) - \varphi(t, \omega, x_0)$. -/
def responseR1 (φ φTilde : ℝ → Ω → E → E) (t : ℝ) (ω : Ω) (x₀ : E) : E :=
  φTilde t ω x₀ - φ t ω x₀

/-- Defining equality for `responseR1`. -/
theorem responseR1_def (φ φTilde : ℝ → Ω → E → E) (t : ℝ) (ω : Ω) (x₀ : E) :
    responseR1 φ φTilde t ω x₀ = φTilde t ω x₀ - φ t ω x₀ := rfl

/-- Time-averaged response amplitude diagnostic
$R_2(T; \omega, x_0) = \frac{1}{T} \int_0^T \|R_1(t; \omega, x_0)\|\,dt$. -/
def responseR2 (φ φTilde : ℝ → Ω → E → E) (T : ℝ) (ω : Ω) (x₀ : E) : ℝ :=
  (1 / T) * ∫ t in 0..T, ‖responseR1 φ φTilde t ω x₀‖

/-- Defining equality for `responseR2`. -/
theorem responseR2_def (φ φTilde : ℝ → Ω → E → E) (T : ℝ) (ω : Ω) (x₀ : E) :
    responseR2 φ φTilde T ω x₀ = (1 / T) * ∫ t in 0..T, ‖responseR1 φ φTilde t ω x₀‖ := rfl

/-- Nonnegativity of `responseR2` for `T ≥ 0`. -/
theorem responseR2_nonneg (φ φTilde : ℝ → Ω → E → E) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) (x₀ : E) :
    0 ≤ responseR2 φ φTilde T ω x₀ :=
  mul_nonneg (one_div_nonneg.mpr hT) (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)

/-- **Instantaneous response asymptotic bound**: under exponential tracking of `a` and `aTilde`,
`R_1(t; ω, x₀)` tracks `aTilde (θ t ω) - a (θ t ω)` within `2 * C * Real.exp (-lam * t)`. -/
theorem norm_responseR1_sub_le {φ φTilde : ℝ → Ω → E → E} {θ : ℝ → Ω → Ω} {a aTilde : Ω → E}
    {ω : Ω} {x₀ : E} {C lam : ℝ} (hφ : ∀ t ≥ 0, ‖φ t ω x₀ - a (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hφTilde : ∀ t ≥ 0, ‖φTilde t ω x₀ - aTilde (θ t ω)‖ ≤ C * Real.exp (-lam * t)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖responseR1 φ φTilde t ω x₀ - (aTilde (θ t ω) - a (θ t ω))‖ ≤ 2 * C * Real.exp (-lam * t) := by
  rw [show responseR1 φ φTilde t ω x₀ - (aTilde (θ t ω) - a (θ t ω)) =
    (φTilde t ω x₀ - aTilde (θ t ω)) - (φ t ω x₀ - a (θ t ω)) by rw [responseR1_def]; abel]
  exact (norm_sub_le _ _).trans (by linarith [hφ t ht, hφTilde t ht])

/-- Pointwise reverse-triangle norm bound for `‖R_1(t)‖ - ‖aTilde(θ_t ω) - a(θ_t ω)‖`. -/
theorem abs_norm_responseR1_sub_norm_le {φ φTilde : ℝ → Ω → E → E} {θ : ℝ → Ω → Ω}
    {a aTilde : Ω → E} {ω : Ω} {x₀ : E} {C lam : ℝ}
    (hφ : ∀ t ≥ 0, ‖φ t ω x₀ - a (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hφTilde : ∀ t ≥ 0, ‖φTilde t ω x₀ - aTilde (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    {t : ℝ} (ht : 0 ≤ t) :
    |‖responseR1 φ φTilde t ω x₀‖ - ‖aTilde (θ t ω) - a (θ t ω)‖| ≤
      2 * C * Real.exp (-lam * t) :=
  (abs_norm_sub_norm_le _ _).trans (norm_responseR1_sub_le hφ hφTilde ht)

/-- **Time-averaged response asymptotic bound**: for `0 ≤ C`, `0 < lam`, and `0 < T`,
`|responseR2 φ φTilde T ω x₀ - (1 / T) * ∫ t in 0..T, ‖aTilde (θ t ω) - a (θ t ω)‖| ≤
2 * C / (lam * T)`. -/
theorem abs_responseR2_sub_le {φ φTilde : ℝ → Ω → E → E} {θ : ℝ → Ω → Ω} {a aTilde : Ω → E}
    {ω : Ω} {x₀ : E} {C lam T : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hT : 0 < T)
    (hφ : ∀ t ≥ 0, ‖φ t ω x₀ - a (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hφTilde : ∀ t ≥ 0, ‖φTilde t ω x₀ - aTilde (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hi_R1 : IntervalIntegrable (fun t ↦ ‖responseR1 φ φTilde t ω x₀‖) volume 0 T)
    (hi_q : IntervalIntegrable (fun t ↦ ‖aTilde (θ t ω) - a (θ t ω)‖) volume 0 T) :
    |responseR2 φ φTilde T ω x₀ - (1 / T) * ∫ t in 0..T, ‖aTilde (θ t ω) - a (θ t ω)‖| ≤
      2 * C / (lam * T) := by
  rw [responseR2_def, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hT),
    ← intervalIntegral.integral_sub hi_R1 hi_q]
  have hi_exp : IntervalIntegrable (fun t ↦ 2 * C * Real.exp (-lam * t)) volume 0 T :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  have hnorm_le : |∫ t in 0..T, (‖responseR1 φ φTilde t ω x₀‖ - ‖aTilde (θ t ω) - a (θ t ω)‖)| ≤
      ∫ t in 0..T, 2 * C * Real.exp (-lam * t) := by
    rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_of_norm_le hT.le
      (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact abs_norm_responseR1_sub_norm_le hφ hφTilde ht.1.le) hi_exp
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ -(2 * C / lam) * Real.exp (-lam * s))
      (2 * C * Real.exp (-lam * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact (h1.exp.const_mul (-(2 * C / lam))).congr_deriv (by field_simp [hlam.ne'])
  have hint_exp : (∫ t in 0..T, 2 * C * Real.exp (-lam * t)) ≤ 2 * C / lam := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_exp, mul_zero, Real.exp_zero, mul_one]
    have hpos : 0 ≤ (2 * C / lam) * Real.exp (-lam * T) := by positivity
    linarith
  calc (1 / T) * |∫ t in 0..T, (‖responseR1 φ φTilde t ω x₀‖ - ‖aTilde (θ t ω) - a (θ t ω)‖)|
      ≤ (1 / T) * (2 * C / lam) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans hint_exp) (by positivity)
    _ = 2 * C / (lam * T) := by field_simp [hT.ne', hlam.ne']

/-- Convenience form of `abs_responseR2_sub_le` under time-continuity. -/
theorem abs_responseR2_sub_le_of_continuous {φ φTilde : ℝ → Ω → E → E} {θ : ℝ → Ω → Ω}
    {a aTilde : Ω → E} {ω : Ω} {x₀ : E} {C lam T : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hT : 0 < T)
    (hφ : ∀ t ≥ 0, ‖φ t ω x₀ - a (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hφTilde : ∀ t ≥ 0, ‖φTilde t ω x₀ - aTilde (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hc_R1 : Continuous (fun t ↦ responseR1 φ φTilde t ω x₀))
    (hc_q : Continuous (fun t ↦ aTilde (θ t ω) - a (θ t ω))) :
    |responseR2 φ φTilde T ω x₀ - (1 / T) * ∫ t in 0..T, ‖aTilde (θ t ω) - a (θ t ω)‖| ≤
      2 * C / (lam * T) :=
  abs_responseR2_sub_le hC hlam hT hφ hφTilde (hc_R1.norm.intervalIntegrable 0 T)
    (hc_q.norm.intervalIntegrable 0 T)

end ResponseAsymptotics

/-! ## 2. Ergodic Response Interval, Unique Ergodicity, and Generic-Point Limits -/

section ErgodicResponseInterval
variable {Ω E : Type*} [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [NormedAddCommGroup E]

/-- **Attainment of minimal and maximal asymptotic graph responses**: on a nonempty compact metric
base `Ω` with continuous additive flow `θ`, `Dynamics.ergodicMin θ Set.univ q` and
`Dynamics.ergodicMax θ Set.univ q` are attained by invariant probability measures in
`Dynamics.flowInvariantProbSet θ` and satisfy `ergodicMin ≤ ergodicMax`. -/
theorem exists_mem_flowInvariantProbSet_eq_ergodicExtrema {θ : ℝ → Ω → Ω}
    (hθ_cont : Continuous (Function.uncurry θ)) (hθ_add : ∀ s t ω, θ (s + t) ω = θ s (θ t ω))
    {q : Ω → ℝ} (hq : Continuous q) :
    (∃ νMin ∈ Dynamics.flowInvariantProbSet θ,
        ∫ ω, q ω ∂(νMin : Measure Ω) = Dynamics.ergodicMin θ Set.univ q) ∧
      (∃ νMax ∈ Dynamics.flowInvariantProbSet θ,
        ∫ ω, q ω ∂(νMax : Measure Ω) = Dynamics.ergodicMax θ Set.univ q) ∧
      Dynamics.ergodicMin θ Set.univ q ≤ Dynamics.ergodicMax θ Set.univ q := by
  obtain ⟨νMin, hMin_mem, hMin_eq⟩ := Dynamics.exists_mem_flowInvariantProbOn_eq_ergodicMin
    hθ_cont hθ_add isCompact_univ univ_nonempty (fun _ _ _ _ ↦ mem_univ _) hq
  obtain ⟨νMax, hMax_mem, hMax_eq⟩ := Dynamics.exists_mem_flowInvariantProbOn_eq_ergodicMax
    hθ_cont hθ_add isCompact_univ univ_nonempty (fun _ _ _ _ ↦ mem_univ _) hq
  have hle : Dynamics.ergodicMin θ Set.univ q ≤ Dynamics.ergodicMax θ Set.univ q := by
    rw [← hMin_eq]
    exact Dynamics.le_ergodicMax (fun t ↦ hθ_cont.comp (continuous_const.prodMk continuous_id))
      isCompact_univ hq hMin_mem
  rw [Dynamics.flowInvariantProbOn_univ] at hMin_mem hMax_mem
  exact ⟨⟨νMin, hMin_mem, hMin_eq⟩, ⟨νMax, hMax_mem, hMax_eq⟩, hle⟩

/-- **Response interval for a non-uniquely ergodic base**: under exponential tracking of continuous
maps `a, aTilde : Ω → E` (`q ω := ‖aTilde ω - a ω‖`), `T ↦ responseR2 φ φTilde T ω x₀` is bounded
and cobounded along `atTop` (avoiding conditional-lattice junk values) and satisfies
`ergodicMin θ Set.univ q ≤ liminf R_2 ≤ limsup R_2 ≤ ergodicMax θ Set.univ q`. -/
theorem responseR2_ergodic_interval_bounds {θ : ℝ → Ω → Ω}
    (hθ_cont : Continuous (Function.uncurry θ)) (hθ_add : ∀ s t ω, θ (s + t) ω = θ s (θ t ω))
    {φ φTilde : ℝ → Ω → E → E} {a aTilde : Ω → E} (ha : Continuous a) (haTilde : Continuous aTilde)
    {ω : Ω} {x₀ : E} {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hφ : ∀ t ≥ 0, ‖φ t ω x₀ - a (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hφTilde : ∀ t ≥ 0, ‖φTilde t ω x₀ - aTilde (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hi_R1 : ∀ T > 0, IntervalIntegrable (fun t ↦ ‖responseR1 φ φTilde t ω x₀‖) volume 0 T) :
    let q : Ω → ℝ := fun ω' ↦ ‖aTilde ω' - a ω'‖
    let u : ℝ → ℝ := fun T ↦ responseR2 φ φTilde T ω x₀
    IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u ∧
      IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u ∧
      Dynamics.ergodicMin θ Set.univ q ≤ Filter.liminf u atTop ∧
      Filter.liminf u atTop ≤ Filter.limsup u atTop ∧
      Filter.limsup u atTop ≤ Dynamics.ergodicMax θ Set.univ q := by
  intro q u
  have hq : Continuous q := (haTilde.sub ha).norm
  have hlo_env : ∀ T ≥ (1 : ℝ),
      Dynamics.minBirkhoffAvg θ Set.univ q T / T - 2 * C / (lam * T) ≤ u T ∧
        u T ≤ Dynamics.maxBirkhoffAvg θ Set.univ q T / T + 2 * C / (lam * T) := fun T hT1 ↦ by
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hq_orb : Continuous (fun t : ℝ ↦ q (θ t ω)) :=
      hq.comp (hθ_cont.comp (continuous_id.prodMk continuous_const))
    have habs := abs_responseR2_sub_le hC hlam hT hφ hφTilde (hi_R1 T hT)
      (hq_orb.intervalIntegrable 0 T)
    have hcont_I := Dynamics.continuous_flowBirkhoffIntegral hθ_cont hq T
    have hmin_le : Dynamics.minBirkhoffAvg θ Set.univ q T / T ≤
        (1 / T) * ∫ t in 0..T, q (θ t ω) := by
      rw [one_div_mul_eq_div, ← Dynamics.flowBirkhoffIntegral_def]
      exact div_le_div_of_nonneg_right
        (csInf_le (isCompact_univ.image hcont_I).bddBelow ⟨ω, trivial, rfl⟩) hT.le
    have hmax_ge : (1 / T) * ∫ t in 0..T, q (θ t ω) ≤
        Dynamics.maxBirkhoffAvg θ Set.univ q T / T := by
      rw [one_div_mul_eq_div, ← Dynamics.flowBirkhoffIntegral_def]
      exact div_le_div_of_nonneg_right
        (le_csSup (isCompact_univ.image hcont_I).bddAbove ⟨ω, trivial, rfl⟩) hT.le
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  have hdecay : Tendsto (fun T : ℝ ↦ 2 * C / (lam * T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id.const_mul_atTop hlam)
  have ht_min : Tendsto (fun T ↦ Dynamics.minBirkhoffAvg θ Set.univ q T / T - 2 * C / (lam * T))
      atTop (𝓝 (Dynamics.ergodicMin θ Set.univ q)) := by
    simpa using (Dynamics.tendsto_minBirkhoffAvg_div_ergodicMin hθ_cont hθ_add isCompact_univ
      univ_nonempty (fun _ _ _ _ ↦ mem_univ _) hq).sub hdecay
  have ht_max : Tendsto (fun T ↦ Dynamics.maxBirkhoffAvg θ Set.univ q T / T + 2 * C / (lam * T))
      atTop (𝓝 (Dynamics.ergodicMax θ Set.univ q)) := by
    simpa using (Dynamics.tendsto_maxBirkhoffAvg_div_ergodicMax hθ_cont hθ_add isCompact_univ
      univ_nonempty (fun _ _ _ _ ↦ mem_univ _) hq).add hdecay
  obtain ⟨B_hi, hB_hi⟩ := eventually_atTop.mp
    (ht_max.eventually (gt_mem_nhds (lt_add_one (Dynamics.ergodicMax θ Set.univ q))))
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u := ⟨Dynamics.ergodicMax θ Set.univ q + 1, by
    rw [eventually_map]; filter_upwards [eventually_ge_atTop (max 1 B_hi)] with T hT
    exact ((hlo_env T ((le_max_left 1 B_hi).trans hT)).2).trans
      (hB_hi T ((le_max_right 1 B_hi).trans hT)).le⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, by
    rw [eventually_map]; filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact responseR2_nonneg φ φTilde hT ω x₀⟩
  have hliminf_ge : Dynamics.ergodicMin θ Set.univ q ≤ Filter.liminf u atTop := by
    rw [← ht_min.liminf_eq]
    refine Filter.liminf_le_liminf ?_ ht_min.isBoundedUnder_ge hbdd_le.isCobounded_ge
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using (hlo_env T hT).1
  have hlimsup_le : Filter.limsup u atTop ≤ Dynamics.ergodicMax θ Set.univ q := by
    rw [← ht_max.limsup_eq]
    refine Filter.limsup_le_limsup ?_ hbdd_ge.isCobounded_le ht_max.isBoundedUnder_le
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using (hlo_env T hT).2
  exact ⟨hbdd_le, hbdd_ge.isCobounded_le, hbdd_ge, hbdd_le.isCobounded_ge, hliminf_ge,
    Filter.liminf_le_limsup hbdd_le hbdd_ge, hlimsup_le⟩

/-- **Pointwise asymptotic response under unique ergodicity**: when
`Dynamics.flowInvariantProbSet θ = {ν}`, `responseR2 φ φTilde T ω x₀` converges as `T → ∞` to
`∫ ω', ‖aTilde ω' - a ω'‖ ∂(ν : Measure Ω)`. -/
theorem tendsto_responseR2_of_uniqueErgodic {θ : ℝ → Ω → Ω}
    (hθ_cont : Continuous (Function.uncurry θ)) (hθ_add : ∀ s t ω, θ (s + t) ω = θ s (θ t ω))
    {ν : ProbabilityMeasure Ω} (huniq : Dynamics.flowInvariantProbSet θ = {ν})
    {φ φTilde : ℝ → Ω → E → E} {a aTilde : Ω → E} (ha : Continuous a) (haTilde : Continuous aTilde)
    {ω : Ω} {x₀ : E} {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hφ : ∀ t ≥ 0, ‖φ t ω x₀ - a (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hφTilde : ∀ t ≥ 0, ‖φTilde t ω x₀ - aTilde (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hi_R1 : ∀ T > 0, IntervalIntegrable (fun t ↦ ‖responseR1 φ φTilde t ω x₀‖) volume 0 T) :
    Tendsto (fun T ↦ responseR2 φ φTilde T ω x₀) atTop
      (𝓝 (∫ ω', ‖aTilde ω' - a ω'‖ ∂(ν : Measure Ω))) := by
  obtain ⟨hbdd_le, _, hbdd_ge, _, hlo, _, hhi⟩ :=
    responseR2_ergodic_interval_bounds hθ_cont hθ_add ha haTilde hC hlam hφ hφTilde hi_R1
  have hmin_eq : Dynamics.ergodicMin θ Set.univ (fun ω' ↦ ‖aTilde ω' - a ω'‖) =
      ∫ ω', ‖aTilde ω' - a ω'‖ ∂(ν : Measure Ω) := by
    rw [Dynamics.ergodicMin_def, Dynamics.flowInvariantProbOn_univ, huniq, image_singleton,
      csInf_singleton]
  have hmax_eq : Dynamics.ergodicMax θ Set.univ (fun ω' ↦ ‖aTilde ω' - a ω'‖) =
      ∫ ω', ‖aTilde ω' - a ω'‖ ∂(ν : Measure Ω) := by
    rw [Dynamics.ergodicMax_def, Dynamics.flowInvariantProbOn_univ, huniq, image_singleton,
      csSup_singleton]
  rw [hmin_eq] at hlo; rw [hmax_eq] at hhi
  exact tendsto_of_liminf_eq_limsup (le_antisymm
    ((Filter.liminf_le_limsup hbdd_le hbdd_ge).trans hhi) hlo) (le_antisymm hhi
      (hlo.trans (Filter.liminf_le_limsup hbdd_le hbdd_ge))) hbdd_le hbdd_ge

/-- **Uniform asymptotic response under unique ergodicity**: if `(ω, x₀) ∈ S` satisfies uniform
exponential tracking with constants `(C, lam)`, then `responseR2 φ φTilde T p.1 p.2` converges to
`∫ ω', ‖aTilde ω' - a ω'‖ ∂(ν : Measure Ω)` uniformly over all `p ∈ S` as `T → ∞`. -/
theorem uniform_tendsto_responseR2_of_uniqueErgodic {θ : ℝ → Ω → Ω}
    (hθ_cont : Continuous (Function.uncurry θ)) (hθ_add : ∀ s t ω, θ (s + t) ω = θ s (θ t ω))
    {ν : ProbabilityMeasure Ω} (huniq : Dynamics.flowInvariantProbSet θ = {ν})
    {φ φTilde : ℝ → Ω → E → E} {a aTilde : Ω → E} (ha : Continuous a) (haTilde : Continuous aTilde)
    {S : Set (Ω × E)} {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hφ : ∀ p ∈ S, ∀ t ≥ 0, ‖φ t p.1 p.2 - a (θ t p.1)‖ ≤ C * Real.exp (-lam * t))
    (hφTilde : ∀ p ∈ S, ∀ t ≥ 0, ‖φTilde t p.1 p.2 - aTilde (θ t p.1)‖ ≤ C * Real.exp (-lam * t))
    (hi_R1 : ∀ p ∈ S, ∀ T > 0,
      IntervalIntegrable (fun t ↦ ‖responseR1 φ φTilde t p.1 p.2‖) volume 0 T) :
    ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ p ∈ S,
      |responseR2 φ φTilde T p.1 p.2 - ∫ ω', ‖aTilde ω' - a ω'‖ ∂(ν : Measure Ω)| < ε := by
  let q : Ω → ℝ := fun ω' ↦ ‖aTilde ω' - a ω'‖
  have hq : Continuous q := (haTilde.sub ha).norm
  have hmin_eq : Dynamics.ergodicMin θ Set.univ q = ∫ ω', q ω' ∂(ν : Measure Ω) := by
    rw [Dynamics.ergodicMin_def, Dynamics.flowInvariantProbOn_univ, huniq, image_singleton,
      csInf_singleton]
  have hmax_eq : Dynamics.ergodicMax θ Set.univ q = ∫ ω', q ω' ∂(ν : Measure Ω) := by
    rw [Dynamics.ergodicMax_def, Dynamics.flowInvariantProbOn_univ, huniq, image_singleton,
      csSup_singleton]
  have ht_min := hmin_eq ▸ Dynamics.tendsto_minBirkhoffAvg_div_ergodicMin hθ_cont hθ_add
    isCompact_univ univ_nonempty (fun _ _ _ _ ↦ mem_univ _) hq
  have ht_max := hmax_eq ▸ Dynamics.tendsto_maxBirkhoffAvg_div_ergodicMax hθ_cont hθ_add
    isCompact_univ univ_nonempty (fun _ _ _ _ ↦ mem_univ _) hq
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp ht_min (ε / 2) (half_pos hε)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp ht_max (ε / 2) (half_pos hε)
  let T₃ : ℝ := (4 * C + 1) / (lam * ε)
  let T₀ : ℝ := max 1 (max (max T₁ T₂) T₃)
  refine ⟨T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T hT p hp ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  have hq_orb : Continuous (fun t : ℝ ↦ q (θ t p.1)) :=
    hq.comp (hθ_cont.comp (continuous_id.prodMk continuous_const))
  have habs := abs_responseR2_sub_le hC hlam hT_pos (hφ p hp) (hφTilde p hp) (hi_R1 p hp T hT_pos)
    (hq_orb.intervalIntegrable 0 T)
  have herr_lt : 2 * C / (lam * T) < ε / 2 := by
    have hT₃ : T₃ ≤ T := ((le_max_right _ _).trans (le_max_right 1 _)).trans hT
    have hmul : 4 * C + 1 ≤ T * (lam * ε) := (div_le_iff₀ (mul_pos hlam hε)).mp hT₃
    have heq_mul : T * (lam * ε) = ε * (lam * T) := by ring
    rw [div_lt_div_iff₀ (mul_pos hlam hT_pos) two_pos]
    linarith
  have hcont_I := Dynamics.continuous_flowBirkhoffIntegral hθ_cont hq T
  have hlo : Dynamics.minBirkhoffAvg θ Set.univ q T / T ≤ (1 / T) * ∫ t in 0..T, q (θ t p.1) := by
    rw [one_div_mul_eq_div, ← Dynamics.flowBirkhoffIntegral_def]
    exact div_le_div_of_nonneg_right
      (csInf_le (isCompact_univ.image hcont_I).bddBelow ⟨p.1, trivial, rfl⟩) hT_pos.le
  have hhi : (1 / T) * ∫ t in 0..T, q (θ t p.1) ≤ Dynamics.maxBirkhoffAvg θ Set.univ q T / T := by
    rw [one_div_mul_eq_div, ← Dynamics.flowBirkhoffIntegral_def]
    exact div_le_div_of_nonneg_right
      (le_csSup (isCompact_univ.image hcont_I).bddAbove ⟨p.1, trivial, rfl⟩) hT_pos.le
  have hd1 := hT₁ T
    ((((le_max_left T₁ T₂).trans (le_max_left _ _)).trans (le_max_right 1 _)).trans hT)
  have hd2 := hT₂ T
    ((((le_max_right T₁ T₂).trans (le_max_left _ _)).trans (le_max_right 1 _)).trans hT)
  rw [Real.dist_eq] at hd1 hd2
  have hq_eq : (∫ t in 0..T, ‖aTilde (θ t p.1) - a (θ t p.1)‖) = ∫ t in 0..T, q (θ t p.1) := rfl
  rw [hq_eq, abs_le] at habs
  change |responseR2 φ φTilde T p.1 p.2 - ∫ ω', q ω' ∂(ν : Measure Ω)| < ε
  rw [abs_lt]
  exact ⟨by linarith [(abs_lt.mp hd1).1], by linarith [(abs_lt.mp hd2).2]⟩

end ErgodicResponseInterval

section GenericPointResponse

/-- A base phase `ω : Ω` is **generic** for `ν : ProbabilityMeasure Ω` along `θ` if the empirical
orbital probability measures `Dynamics.empiricalProbMeasure θ ω T.1 T.2` converge weakly to `ν` as
`T → ∞`. -/
def IsGenericPoint {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (θ : ℝ → Ω → Ω) (ω : Ω) (ν : ProbabilityMeasure Ω) : Prop :=
  Tendsto (fun T : {T : ℝ // 0 < T} ↦ Dynamics.empiricalProbMeasure θ ω T.1 T.2) atTop (𝓝 ν)

/-- Defining equality for `IsGenericPoint`. -/
theorem isGenericPoint_def {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (θ : ℝ → Ω → Ω) (ω : Ω) (ν : ProbabilityMeasure Ω) :
    IsGenericPoint θ ω ν =
      Tendsto (fun T : {T : ℝ // 0 < T} ↦ Dynamics.empiricalProbMeasure θ ω T.1 T.2) atTop (𝓝 ν) :=
  rfl

/-- Every generic-point limit measure `ν` is automatically `θ`-invariant. -/
theorem IsGenericPoint.mem_flowInvariantProbSet {Ω : Type*} [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [MeasurableSpace Ω] [BorelSpace Ω] {θ : ℝ → Ω → Ω}
    (hθ_add : ∀ s t y, θ (s + t) y = θ s (θ t y)) (hcont_x : ∀ t : ℝ, Continuous (θ t))
    (hcont_t : ∀ y : Ω, Continuous (fun t : ℝ ↦ θ t y)) {ω : Ω} {ν : ProbabilityMeasure Ω}
    (hgen : IsGenericPoint θ ω ν) : ν ∈ Dynamics.flowInvariantProbSet θ := by
  rw [← Dynamics.flowInvariantProbOn_univ]
  let idx : ℕ → {T : ℝ // 0 < T} := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
  have hidx : Tendsto idx atTop atTop := Filter.tendsto_atTop.mpr fun M ↦
    Filter.eventually_atTop.mpr ⟨⌈M.1⌉₊, fun n hn ↦ (Nat.le_ceil M.1).trans
      ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))⟩
  have hseq : Tendsto (fun n : ℕ ↦ Dynamics.empiricalProbMeasure θ ω (idx n).1 (idx n).2)
      atTop (𝓝 ν) := (hgen.comp hidx).congr fun _ ↦ rfl
  exact Dynamics.mem_flowInvariantProbOn_of_mapClusterPt_empiricalProbMeasure hθ_add hcont_x
    hcont_t isClosed_univ (fun _ _ _ _ ↦ mem_univ _) (fun _ ↦ mem_univ ω) (fun n ↦ (idx n).2)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) hseq.mapClusterPt

/-- **Integral characterization of `IsGenericPoint`**: for orbit-continuous `t ↦ θ t ω`, weak
convergence of `Dynamics.empiricalProbMeasure` to `ν` holds if and only if every bounded continuous
observable `f : Ω →ᵇ ℝ` has Birkhoff time average converging to `∫ ω', f ω' ∂ν`. -/
theorem isGenericPoint_iff_forall_bcf_tendsto {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {θ : ℝ → Ω → Ω} {ω : Ω} (hcont : Continuous (fun t : ℝ ↦ θ t ω))
    {ν : ProbabilityMeasure Ω} :
    IsGenericPoint θ ω ν ↔ ∀ f : Ω →ᵇ ℝ,
      Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in 0..T, f (θ t ω)) atTop
        (𝓝 (∫ ω', f ω' ∂(ν : Measure Ω))) := by
  rw [isGenericPoint_def, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun f ↦ ?_
  have heq : ∀ T : {T : ℝ // 0 < T},
      (∫ ω', f ω' ∂(Dynamics.empiricalProbMeasure θ ω T.1 T.2 : Measure Ω)) =
        (1 / T.1) * ∫ t in 0..T.1, f (θ t ω) := fun T ↦ by
    rw [Dynamics.integral_empiricalProbMeasure T.2 hcont.measurable.aemeasurable
      f.continuous.aestronglyMeasurable, Dynamics.flowBirkhoffIntegral_def]
  simp_rw [heq]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (Filter.tendsto_atTop.mpr fun M ↦
    Filter.eventually_atTop.mpr ⟨⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1)⟩,
      fun T hT ↦ (le_max_left M 1).trans hT⟩)⟩
  rw [Filter.tendsto_iff_forall_eventually_mem] at h ⊢
  intro s hs
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (h s hs)
  exact Filter.eventually_atTop.mpr ⟨T₀.1, fun t ht ↦ hT₀ ⟨t, T₀.2.trans_le ht⟩ ht⟩

/-- **Generic-point asymptotic response limit**: on a compact metric space `Ω`, if `ω` is generic
for `ν : ProbabilityMeasure Ω`, then `responseR2 φ φTilde T ω x₀ → ∫ ω', ‖aTilde ω' - a ω'‖ ∂ν`. -/
theorem tendsto_responseR2_of_isGenericPoint {Ω E : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup E] {θ : ℝ → Ω → Ω}
    {ω : Ω} (hcont_orb : Continuous (fun t : ℝ ↦ θ t ω)) {ν : ProbabilityMeasure Ω}
    (hgen : IsGenericPoint θ ω ν) {φ φTilde : ℝ → Ω → E → E} {a aTilde : Ω → E}
    (ha : Continuous a) (haTilde : Continuous aTilde) {x₀ : E} {C lam : ℝ} (hC : 0 ≤ C)
    (hlam : 0 < lam) (hφ : ∀ t ≥ 0, ‖φ t ω x₀ - a (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hφTilde : ∀ t ≥ 0, ‖φTilde t ω x₀ - aTilde (θ t ω)‖ ≤ C * Real.exp (-lam * t))
    (hi_R1 : ∀ T > 0, IntervalIntegrable (fun t ↦ ‖responseR1 φ φTilde t ω x₀‖) volume 0 T) :
    Tendsto (fun T ↦ responseR2 φ φTilde T ω x₀) atTop
      (𝓝 (∫ ω', ‖aTilde ω' - a ω'‖ ∂(ν : Measure Ω))) := by
  let q_bcf : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun ω' ↦ ‖aTilde ω' - a ω'‖, (haTilde.sub ha).norm⟩
  have hq_lim := (isGenericPoint_iff_forall_bcf_tendsto hcont_orb).mp hgen q_bcf
  have hdecay : Tendsto (fun T : ℝ ↦ 2 * C / (lam * T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id.const_mul_atTop hlam)
  have hdiff_lim : Tendsto
      (fun T ↦ responseR2 φ φTilde T ω x₀ - (1 / T) * ∫ t in 0..T, q_bcf (θ t ω)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs]
    exact abs_responseR2_sub_le hC hlam hT hφ hφTilde (hi_R1 T hT)
      ((q_bcf.continuous.comp hcont_orb).intervalIntegrable 0 T)
  simpa [q_bcf] using hdiff_lim.add hq_lim

end GenericPointResponse

/-! ## 3. Intended-Domain Periodic Invariant-Graph Witness over `Real.Angle` -/

section PeriodicAngleWitness

private lemma isCompact_univ_realAngle : IsCompact (univ : Set Real.Angle) := by
  have hu : (univ : Set Real.Angle) = Real.Angle.coe '' Icc 0 (2 * Real.pi) := by
    ext ω; refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    induction ω using Real.Angle.induction_on with | h θ =>
    have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 θ; rw [zero_add] at hm
    exact ⟨toIcoMod Real.two_pi_pos 0 θ, Ico_subset_Icc_self hm, Real.Angle.coe_toIcoMod θ 0⟩
  rw [hu]; exact isCompact_Icc.image Real.Angle.continuous_coe

local instance instCompactSpaceRealAngle : CompactSpace Real.Angle := ⟨isCompact_univ_realAngle⟩

/-- Invertible continuous rotation flow `periodicBaseFlow t ω = ω + (t : Real.Angle)` on
`Real.Angle` (`AddCircle (2 * Real.pi)`). -/
def periodicBaseFlow : Flow ℝ Real.Angle where
  toFun t ω := ω + (t : Real.Angle)
  cont' := continuous_snd.add (Real.Angle.continuous_coe.comp continuous_fst)
  map_add' t s ω := by
    change ω + ((t + s : ℝ) : Real.Angle) = (ω + (s : Real.Angle)) + (t : Real.Angle)
    rw [Real.Angle.coe_add, add_assoc, add_comm (t : Real.Angle)]
  map_zero' ω := by change ω + ((0 : ℝ) : Real.Angle) = ω; simp

/-- Pointwise evaluation of `periodicBaseFlow`. -/
@[simp] theorem periodicBaseFlow_apply (t : ℝ) (ω : Real.Angle) :
    periodicBaseFlow t ω = ω + (t : Real.Angle) := rfl

@[simp] private lemma periodicBaseFlow_toFun (t : ℝ) (ω : Real.Angle) :
    periodicBaseFlow.toFun t ω = ω + (t : Real.Angle) := rfl

/-- Periodically forced piecewise-smooth scalar vector field over `Real.Angle`:
`periodicForcedField α ω x = sharpScalarField (x - α * Real.Angle.sin ω) + α * Real.Angle.cos ω`. -/
def periodicForcedField (α : ℝ) (ω : Real.Angle) (x : ℝ) : ℝ :=
  sharpScalarField (x - α * Real.Angle.sin ω) + α * Real.Angle.cos ω

/-- Defining equality for `periodicForcedField`. -/
theorem periodicForcedField_def (α : ℝ) (ω : Real.Angle) (x : ℝ) :
    periodicForcedField α ω x =
      sharpScalarField (x - α * Real.Angle.sin ω) + α * Real.Angle.cos ω := rfl

/-- Phase-dependent periodic invariant graph `periodicInvariantGraph α ω = 1 + α * Real.Angle.sin ω`
over `Real.Angle`. -/
def periodicInvariantGraph (α : ℝ) (ω : Real.Angle) : ℝ := 1 + α * Real.Angle.sin ω

/-- Defining equality for `periodicInvariantGraph`. -/
theorem periodicInvariantGraph_def (α : ℝ) (ω : Real.Angle) :
    periodicInvariantGraph α ω = 1 + α * Real.Angle.sin ω := rfl

/-- For `α ≠ 0`, `periodicInvariantGraph α` is genuinely non-constant on `Real.Angle`. -/
theorem periodicInvariantGraph_nonconstant {α : ℝ} (hα : α ≠ 0) :
    periodicInvariantGraph α (0 : Real.Angle) ≠
      periodicInvariantGraph α ((Real.pi / 2 : ℝ) : Real.Angle) := by
  rw [periodicInvariantGraph_def, periodicInvariantGraph_def, Real.Angle.sin_zero,
    Real.Angle.sin_coe, Real.sin_pi_div_two, mul_zero, add_zero, mul_one]
  exact fun heq ↦ hα (by linarith)

/-- Joint continuity of `Function.uncurry (periodicForcedField α)` on `Real.Angle × ℝ`. -/
theorem continuous_uncurry_periodicForcedField (α : ℝ) :
    Continuous (Function.uncurry (periodicForcedField α)) :=
  (lipschitzWith_sharpScalarField.continuous.comp (continuous_snd.sub
    (continuous_const.mul (Real.Angle.continuous_sin.comp continuous_fst)))).add
      (continuous_const.mul (Real.Angle.continuous_cos.comp continuous_fst))

/-- Uniform fiberwise `1`-Lipschitz property of `periodicForcedField α ω` on `Real.Angle`. -/
theorem lipschitzWith_periodicForcedField (α : ℝ) (ω : Real.Angle) :
    LipschitzWith 1 (periodicForcedField α ω) := LipschitzWith.of_dist_le_mul fun x y ↦ by
  simp only [periodicForcedField_def, NNReal.coe_one, one_mul, Real.dist_eq,
    add_sub_add_right_eq_sub]
  simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
    lipschitzWith_sharpScalarField.dist_le_mul (x - α * Real.Angle.sin ω) (y - α * Real.Angle.sin ω)

private lemma integral_cos_periodicBaseFlow (α : ℝ) (ω : Real.Angle) (s : ℝ) :
    (∫ τ in 0..s, α * Real.Angle.cos (periodicBaseFlow τ ω)) =
      α * Real.Angle.sin (periodicBaseFlow s ω) - α * Real.Angle.sin ω := by
  induction ω using Real.Angle.induction_on with | h θ₀ =>
  have hcos : ∀ τ : ℝ, α * Real.Angle.cos (periodicBaseFlow τ (θ₀ : Real.Angle)) =
      α * Real.cos (θ₀ + τ) := fun τ ↦ by
    rw [periodicBaseFlow_apply, ← Real.Angle.coe_add, Real.Angle.cos_coe]
  simp_rw [hcos]
  have hd : ∀ τ ∈ uIcc 0 s,
      HasDerivAt (fun r : ℝ ↦ α * Real.sin (θ₀ + r)) (α * Real.cos (θ₀ + τ)) τ := fun τ _ ↦ by
    simpa using (((hasDerivAt_id τ).const_add θ₀).sin).const_mul α
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.add continuous_id))).intervalIntegrable 0 s),
    periodicBaseFlow_apply, ← Real.Angle.coe_add, Real.Angle.sin_coe, Real.Angle.sin_coe, add_zero]

/-- **Exact gauge-shift equivalence for controlled trajectories**: `γ` is a controlled fiber
trajectory of `periodicForcedField α` above `ω` with control `u` if and only if
`s ↦ γ s - α * Real.Angle.sin (periodicBaseFlow s ω)` is an autonomous controlled trajectory of
`sharpScalarField` starting at `x₀ - α * Real.Angle.sin ω` with the same control `u`. -/
theorem isNAControlledTrajectoryOn_periodicForcedField_iff (α : ℝ) {u : ℝ → ℝ} {t : ℝ}
    (hu : IntegrableOn u (Icc 0 t)) (ω : Real.Angle) (x₀ : ℝ) (γ : ℝ → ℝ) :
    IsNAControlledTrajectoryOn periodicBaseFlow (periodicForcedField α) u ω x₀ t γ ↔
      IsControlledTrajectoryOn sharpScalarField u (x₀ - α * Real.Angle.sin ω) t
        (fun s ↦ γ s - α * Real.Angle.sin (periodicBaseFlow s ω)) := by
  have hsin_c : Continuous (fun s : ℝ ↦ α * Real.Angle.sin (periodicBaseFlow s ω)) :=
    continuous_const.mul (Real.Angle.continuous_sin.comp
      (periodicBaseFlow.continuous continuous_id continuous_const))
  have hcos_c : Continuous (fun s : ℝ ↦ α * Real.Angle.cos (periodicBaseFlow s ω)) :=
    continuous_const.mul (Real.Angle.continuous_cos.comp
      (periodicBaseFlow.continuous continuous_id continuous_const))
  have hrew_of : ∀ (hc : ContinuousOn (fun τ ↦ γ τ - α * Real.Angle.sin (periodicBaseFlow τ ω))
      (Icc 0 t)) {s : ℝ}, s ∈ Icc 0 t →
      (∫ τ in 0..s, (periodicForcedField α (periodicBaseFlow τ ω) (γ τ) + u τ)) =
        (∫ τ in 0..s, (sharpScalarField (γ τ - α * Real.Angle.sin (periodicBaseFlow τ ω)) + u τ)) +
          (α * Real.Angle.sin (periodicBaseFlow s ω) - α * Real.Angle.sin ω) := fun hc {s} hs ↦ by
    have hi_u : IntervalIntegrable u volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hu.mono_set (Icc_subset_Icc_right hs.2))
    have hi_f : IntervalIntegrable
        (fun τ ↦ sharpScalarField (γ τ - α * Real.Angle.sin (periodicBaseFlow τ ω)) + u τ)
        volume 0 s :=
      ((lipschitzWith_sharpScalarField.continuous.comp_continuousOn
        (hc.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1).add hi_u
    calc (∫ τ in 0..s, (periodicForcedField α (periodicBaseFlow τ ω) (γ τ) + u τ))
        = ∫ τ in 0..s, ((sharpScalarField (γ τ - α * Real.Angle.sin (periodicBaseFlow τ ω)) +
            u τ) + α * Real.Angle.cos (periodicBaseFlow τ ω)) :=
          intervalIntegral.integral_congr fun τ _ ↦ by rw [periodicForcedField_def]; ring
      _ = _ := by rw [intervalIntegral.integral_add hi_f (hcos_c.intervalIntegrable 0 s),
          integral_cos_periodicBaseFlow]
  refine ⟨fun ⟨ht, hc, heq⟩ ↦ ⟨ht, hc.sub hsin_c.continuousOn, fun s hs ↦
      by linarith [heq s hs, hrew_of (hc.sub hsin_c.continuousOn) hs]⟩,
    fun ⟨ht, hc, heq⟩ ↦ ⟨ht, (hc.add hsin_c.continuousOn).congr (fun s _ ↦ by simp), fun s hs ↦
      by linarith [heq s hs, hrew_of hc hs]⟩⟩

/-- Explicit cocycle formula for `periodicForcedField α` (`t ≥ 0`):
`naFlow t ω x = forwardFlow sharpScalarField t (x - α * Real.Angle.sin ω) +
α * Real.Angle.sin (periodicBaseFlow t ω)`. -/
theorem naFlow_periodicForcedField_eq (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Real.Angle) (x : ℝ) :
    naFlow periodicBaseFlow (periodicForcedField α) (continuous_uncurry_periodicForcedField α)
      (lipschitzWith_periodicForcedField α) t ω x =
      forwardFlow sharpScalarField t (x - α * Real.Angle.sin ω) +
        α * Real.Angle.sin (periodicBaseFlow t ω) := by
  let γ : ℝ → ℝ := fun s ↦ forwardFlow sharpScalarField s (x - α * Real.Angle.sin ω) +
    α * Real.Angle.sin (periodicBaseFlow s ω)
  have hsol_aut : IsControlledTrajectoryOn sharpScalarField 0 (x - α * Real.Angle.sin ω) t
      (fun s ↦ forwardFlow sharpScalarField s (x - α * Real.Angle.sin ω)) :=
    ⟨ht, (continuousOn_forwardFlow_time isForwardComplete_sharpScalarField _).mono
      Icc_subset_Ici_self, fun s hs ↦ by
        simpa using forwardFlow_eq_add_intervalIntegral
          lipschitzWith_sharpScalarField.locallyLipschitz isForwardComplete_sharpScalarField hs.1 _⟩
  have hγ_eq : (fun s ↦ γ s - α * Real.Angle.sin (periodicBaseFlow s ω)) =
      fun s ↦ forwardFlow sharpScalarField s (x - α * Real.Angle.sin ω) :=
    funext fun s ↦ add_sub_cancel_right _ _
  have hsol_na : IsNAControlledTrajectoryOn periodicBaseFlow (periodicForcedField α) 0 ω x t γ :=
    (isNAControlledTrajectoryOn_periodicForcedField_iff α integrableOn_zero ω x γ).mpr
      (hγ_eq.symm ▸ hsol_aut)
  exact (naFlow_eq_naControlledTrajectory_zero periodicBaseFlow _ _ _ ht ω x ⟨ht, le_rfl⟩).trans
    (eq_naControlledTrajectory periodicBaseFlow _ _ _ ht integrableOn_zero hsol_na
      ⟨ht, le_rfl⟩).symm

/-- `periodicInvariantGraph α` is an invariant graph of `periodicForcedField α`. -/
theorem isInvariantGraph_periodicInvariantGraph (α : ℝ) :
    IsInvariantGraph periodicBaseFlow (periodicForcedField α)
      (continuous_uncurry_periodicForcedField α) (lipschitzWith_periodicForcedField α)
      (periodicInvariantGraph α) :=
  ⟨continuous_const.add (continuous_const.mul Real.Angle.continuous_sin), fun t ht ω ↦ by
    rw [naFlow_periodicForcedField_eq α ht, periodicInvariantGraph_def, periodicInvariantGraph_def,
      add_sub_cancel_right, forwardFlow_eq_self_of_apply_eq_zero
        lipschitzWith_sharpScalarField.locallyLipschitz sharpScalarField_one t]⟩

/-- `periodicInvariantGraph α` is a uniformly attracting invariant graph of `periodicForcedField α`.
-/
theorem isUniformlyAttractingGraph_periodicInvariantGraph (α : ℝ) :
    IsUniformlyAttractingGraph periodicBaseFlow (periodicForcedField α)
      (continuous_uncurry_periodicForcedField α) (lipschitzWith_periodicForcedField α)
      (periodicInvariantGraph α) := by
  let U : Set (Real.Angle × ℝ) := { p | p.2 - α * Real.Angle.sin p.1 ∈ Ioo (1 / 2) (3 / 2) }
  have hUo : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.sub (continuous_const.mul (Real.Angle.continuous_sin.comp continuous_fst)))
  refine ⟨isInvariantGraph_periodicInvariantGraph α, U, hUo, fun p hp ↦ ?_, fun ε hε ↦ ?_⟩
  · change p.2 - α * Real.Angle.sin p.1 ∈ Ioo (1 / 2) (3 / 2)
    rw [mem_invariantGraphSet_iff.mp hp, periodicInvariantGraph_def, add_sub_cancel_right]
    exact ⟨by norm_num, by norm_num⟩
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).congr fun _ ↦ rfl
    have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp.const_mul (1 / 2 : ℝ)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max T 0, le_max_right _ _, fun t ht p hp ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    rw [naFlow_periodicForcedField_eq α ht0, periodicInvariantGraph_def,
      add_sub_add_right_eq_sub, forwardFlow_sharpScalarField_eq ht0,
      sharpScalarFlow_of_ge_half ht0 hp.1.le, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have habs : |p.2 - α * Real.Angle.sin p.1 - 1| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact (mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)).trans_lt
      (hT t ((le_max_left T 0).trans ht))

/-- Exact fiber basin `fiberBasin = {p | α * Real.Angle.sin p.1 < p.2}` for `periodicForcedField α`.
-/
theorem fiberBasin_periodicForcedField (α : ℝ) :
    fiberBasin periodicBaseFlow (periodicForcedField α)
      (continuous_uncurry_periodicForcedField α) (lipschitzWith_periodicForcedField α)
      (periodicInvariantGraph α) = { p | α * Real.Angle.sin p.1 < p.2 } := by
  ext ⟨ω, x⟩
  have hmem : (x - α * Real.Angle.sin ω ∈ basin sharpScalarField {1}) ↔
      α * Real.Angle.sin ω < x := by rw [basin_sharpScalarField, mem_Ioi, sub_pos]
  rw [mem_fiberBasin_iff]
  change Tendsto _ atTop (𝓝 0) ↔ α * Real.Angle.sin ω < x
  rw [← hmem, mem_basin_iff]
  refine ⟨fun h ↦ h.congr' ?_, fun h ↦ h.congr' ?_⟩ <;>
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [naFlow_periodicForcedField_eq α ht, periodicInvariantGraph_def,
      add_sub_add_right_eq_sub, infDist_singleton, dist_eq_norm]

/-- Exact phase-dependent fiber basin section `fiberBasinAt ω = Ioi (α * Real.Angle.sin ω)`. -/
theorem fiberBasinAt_periodicForcedField (α : ℝ) (ω : Real.Angle) :
    fiberBasinAt periodicBaseFlow (periodicForcedField α)
      (continuous_uncurry_periodicForcedField α) (lipschitzWith_periodicForcedField α)
      (periodicInvariantGraph α) ω = Ioi (α * Real.Angle.sin ω) := by
  ext x; rw [mem_fiberBasinAt_iff, fiberBasin_periodicForcedField]; rfl

/-- Exact extended-real nonautonomous intensity
`naIntensityENNReal = ENNReal.ofReal (1 / 2)` for `periodicForcedField α`. -/
theorem naIntensityENNReal_periodicForcedField (α : ℝ) :
    naIntensityENNReal periodicBaseFlow (periodicForcedField α)
      (continuous_uncurry_periodicForcedField α) (lipschitzWith_periodicForcedField α)
      (periodicInvariantGraph α) = ENNReal.ofReal (1 / 2) := by
  let Φ : Real.Angle × ℝ ≃ₜ Real.Angle × ℝ :=
    { toFun := fun p ↦ (p.1, p.2 + α * Real.Angle.sin p.1)
      invFun := fun p ↦ (p.1, p.2 - α * Real.Angle.sin p.1)
      left_inv := fun ⟨ω, y⟩ ↦ by simp
      right_inv := fun ⟨ω, x⟩ ↦ by simp
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.add (continuous_const.mul (Real.Angle.continuous_sin.comp continuous_fst)))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub
        (continuous_const.mul (Real.Angle.continuous_sin.comp continuous_fst))) }
  have hΦ_apply : ∀ ω : Real.Angle, ∀ y : ℝ, Φ (ω, y) = (ω, y + α * Real.Angle.sin ω) :=
    fun _ _ ↦ rfl
  have hbasin_img : Φ '' (univ ×ˢ basin sharpScalarField {1}) =
      fiberBasin periodicBaseFlow (periodicForcedField α)
        (continuous_uncurry_periodicForcedField α) (lipschitzWith_periodicForcedField α)
        (periodicInvariantGraph α) := by
    rw [basin_sharpScalarField, fiberBasin_periodicForcedField]; ext ⟨ω, x⟩
    refine ⟨fun ⟨⟨ω', y⟩, hy, hpair⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [hΦ_apply] at hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      change α * Real.Angle.sin ω' < y + α * Real.Angle.sin ω'
      have hy0 : 0 < y := hy.2; linarith
    · change α * Real.Angle.sin ω < x at hx
      exact ⟨(ω, x - α * Real.Angle.sin ω), ⟨trivial, sub_pos.mpr hx⟩,
        by rw [hΦ_apply, sub_add_cancel]⟩
  have hreach_img : ∀ r : ℝ, naReachableSet periodicBaseFlow (periodicForcedField α) r
      (invariantGraphSet (periodicInvariantGraph α)) =
      Φ '' (univ ×ˢ reachableSet sharpScalarField r {1}) := fun r ↦ by
    ext ⟨ω, x⟩; refine ⟨fun h ↦ ?_, fun ⟨⟨ω', y⟩, ⟨_, hy⟩, hpair⟩ ↦ ?_⟩
    · obtain ⟨t, ht, ⟨ω₀, x₀⟩, hp, u, hu, γ, hγ, hq⟩ := mem_naReachableSet_iff.mp h
      rw [mem_invariantGraphSet_iff, periodicInvariantGraph_def] at hp; dsimp at hp hq; subst hp
      have hη := (isNAControlledTrajectoryOn_periodicForcedField_iff α
        (integrableOn_of_mem_admissibleControls hu) ω₀ _ γ).mp hγ
      rw [add_sub_cancel_right] at hη; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      refine ⟨(periodicBaseFlow t ω₀, γ t - α * Real.Angle.sin (periodicBaseFlow t ω₀)),
        ⟨trivial, mem_reachableSet_iff.mpr ⟨t, ht, 1, rfl, u, hu, _, hη, rfl⟩⟩, ?_⟩
      rw [hΦ_apply, sub_add_cancel, periodicBaseFlow_toFun]
    · rw [hΦ_apply] at hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨t, ht, x₁, hx₁, u, hu, η, hη, hy_eq⟩ := mem_reachableSet_iff.mp hy
      rw [mem_singleton_iff] at hx₁; subst hx₁
      let ω₀ : Real.Angle := periodicBaseFlow (-t) ω'
      have hθ : periodicBaseFlow t ω₀ = ω' := by
        rw [← periodicBaseFlow.map_add, add_neg_cancel, periodicBaseFlow.map_zero_apply]
      let γ : ℝ → ℝ := fun s ↦ η s + α * Real.Angle.sin (periodicBaseFlow s ω₀)
      have hγ : IsNAControlledTrajectoryOn periodicBaseFlow (periodicForcedField α) u ω₀
          (periodicInvariantGraph α ω₀) t γ := by
        rw [isNAControlledTrajectoryOn_periodicForcedField_iff α
          (integrableOn_of_mem_admissibleControls hu)]
        dsimp only [γ]; rw [periodicInvariantGraph_def, add_sub_cancel_right]
        simpa only [add_sub_cancel_right] using hη
      exact mem_naReachableSet_iff.mpr ⟨t, ht, (ω₀, periodicInvariantGraph α ω₀), rfl, u, hu, γ,
        hγ, Prod.ext hθ.symm (by dsimp only [γ]; rw [hy_eq, hθ])⟩
  rw [← continuousIntensityENNReal_sharpScalarField, naIntensityENNReal_def,
    continuousIntensityENNReal_def]
  congr 1; ext z; refine exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← hbasin_img, hreach_img r, ← Φ.image_closure, closure_prod_eq, closure_univ]
  refine ⟨fun ⟨K, hK, hsub⟩ ↦ ?_, fun ⟨K₀, hK₀, hsub₀⟩ ↦ ?_⟩
  · let L : Set (Real.Angle × ℝ) := Φ.symm '' K
    have hLint : L ⊆ univ ×ˢ interior (basin sharpScalarField {1}) := by
      rintro _ ⟨q, hqK, rfl⟩
      have hmem := hK.subset_interior hqK
      rw [← Φ.image_interior, interior_prod_eq, interior_univ] at hmem
      obtain ⟨r_pt, hr_pt, hΦr⟩ := hmem
      exact (by rw [← hΦr, Φ.symm_apply_apply] : Φ.symm q = r_pt) ▸ hr_pt
    refine ⟨Prod.snd '' L, ⟨(hK.isCompact.image Φ.symm.continuous).image continuous_snd,
        fun y ⟨p, hpL, hy⟩ ↦ hy ▸ (hLint hpL).2⟩,
      fun y hy ↦ ⟨((0 : Real.Angle), y), ⟨Φ ((0 : Real.Angle), y), hsub ⟨((0 : Real.Angle), y),
        ⟨trivial, hy⟩, rfl⟩, Φ.symm_apply_apply _⟩, rfl⟩⟩
  · refine ⟨Φ '' (univ ×ˢ K₀), ⟨(isCompact_univ.prod hK₀.isCompact).image Φ.continuous, ?_⟩,
      image_mono (prod_mono Subset.rfl hsub₀)⟩
    rw [← Φ.image_interior, interior_prod_eq, interior_univ]
    exact image_mono (prod_mono Subset.rfl hK₀.subset_interior)

/-- Exact nonautonomous intensity `naIntensity = 1 / 2` for `periodicForcedField α` (`α : ℝ`). -/
theorem naIntensity_periodicForcedField (α : ℝ) :
    naIntensity periodicBaseFlow (periodicForcedField α)
      (continuous_uncurry_periodicForcedField α) (lipschitzWith_periodicForcedField α)
      (periodicInvariantGraph α) = 1 / 2 := by
  rw [naIntensity_def, naIntensityENNReal_periodicForcedField α,
    ENNReal.toReal_ofReal (by norm_num)]

/-- **Joint intended-domain non-vacuity witness** for `naSampledIntensity_bounds` and
`tendsto_naSampledIntensity_div` at `α = 1 / 10` over `Real.Angle`. -/
theorem periodicForcedField_one_tenth_sampling_witness :
    let α : ℝ := 1 / 10
    let f := periodicForcedField α
    let hc := continuous_uncurry_periodicForcedField α
    let hL := lipschitzWith_periodicForcedField α
    let a := periodicInvariantGraph α
    a (0 : Real.Angle) ≠ a ((Real.pi / 2 : ℝ) : Real.Angle) ∧
      IsUniformlyAttractingGraph periodicBaseFlow f hc hL a ∧
      (∀ ω, fiberBasinAt periodicBaseFlow f hc hL a ω = Ioi (α * Real.Angle.sin ω)) ∧
      naIntensity periodicBaseFlow f hc hL a = 1 / 2 ∧
      (∀ h > 0, (1 / 2) / (1 + h) ≤ naSampledIntensity periodicBaseFlow f hc hL h a / h ∧
        naSampledIntensity periodicBaseFlow f hc hL h a / h ≤
          (1 / 2) * ((Real.exp h - 1) / h)) ∧
      Tendsto (fun h ↦ naSampledIntensity periodicBaseFlow f hc hL h a / h)
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hfin : naIntensityENNReal periodicBaseFlow (periodicForcedField (1 / 10))
      (continuous_uncurry_periodicForcedField (1 / 10))
      (lipschitzWith_periodicForcedField (1 / 10)) (periodicInvariantGraph (1 / 10)) < ⊤ := by
    rw [naIntensityENNReal_periodicForcedField]; exact ENNReal.ofReal_lt_top
  have hinv := isInvariantGraph_periodicInvariantGraph (1 / 10)
  refine ⟨periodicInvariantGraph_nonconstant (by norm_num),
    isUniformlyAttractingGraph_periodicInvariantGraph (1 / 10),
    fiberBasinAt_periodicForcedField (1 / 10), naIntensity_periodicForcedField (1 / 10),
    fun h hh ↦ ?_, by simpa only [naIntensity_periodicForcedField] using
      tendsto_naSampledIntensity_div hinv hfin⟩
  obtain ⟨hlo, hhi⟩ := div_naSampledIntensity_bounds_of_pos
    (by norm_num : (0 : ℝ) < (1 : ℝ≥0)) hinv hfin hh
  rw [naIntensity_periodicForcedField (1 / 10), NNReal.coe_one, one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

end PeriodicAngleWitness

end Papers.arxiv_2608_02933
