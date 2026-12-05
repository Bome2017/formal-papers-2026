module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Vyacheslav Kungurtsev,
   "Multistage Stochastic Programming for Rare Event Risk Mitigation in Power Systems
   Management", arXiv:2603.04734 (v2), https://arxiv.org/abs/2603.04734v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.Reward.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regenerative Stationary Probability, Fleming-Viot Particle System, and Rare-Change Sampling

This module formalizes Section 3 (Fleming-Viot particle system and regenerative stationary
probability characterization) and Section 4.1 (absorption set, rare-event interval partition,
and rare-change sampling law) of Mastropietro and Kungurtsev (`arXiv:2603.04734v2`), with
standard Lean axioms.

## Main declarations

1. **Regenerative stationary probability characterization**:
   - `occupationTime`, `cycleOccupation`: cumulative and single-cycle occupation times of a
     continuous-time process in a target set `C`.
   - `completedRenewalReward_le_occupationTime`, `occupationTime_le_inclusiveRenewalReward`:
     pathwise sandwich bounds along nonexplosive trajectories.
   - `ae_tendsto_occupationTime_div`, `tendsto_integral_occupationTime_div`: almost-sure and
     expected long-run occupation limits via renewal-reward theory.
   - `stationaryProb_eq_expectedCycleOccupation_div`,
     `stationaryProb_eq_expectedCycleOccupation_div_of_stationary_marginal`: regenerative ratio
     characterization of the stationary probability `p(C)`.
2. **Asynchronous discrete-time Fleming-Viot particle system**:
   - `fvSingleProposalKernel`, `fvRestartAtKernel`, `fvSingleStepKernel`, `fvStepKernel`:
     asynchronous single-particle evolution selecting one particle uniformly at random, evolving
     it under `K`, and restarting it uniformly from surviving particles if it enters `A`.
   - `ae_notMem_fvRestartAtKernel`, `fvSingleStepKernel_surviving_ae`,
     `fvStepKernel_surviving_ae`, `prob_all_surviving_eq_one_fvStepKernel`,
     `fvSingleStepKernel_apply_of_all_surviving`: survival invariance, unit survival probability,
     and explicit survival-plus-restart transition decomposition.
3. **Rare-event partition and sampling law**:
   - `absorptionSetExp`, `rareSetExp`, `deltaLog`: experimental absorption and rare-event sets and
     log-10 grid spacing.
   - `paperLiteralSubInterval`, `paperLiteralSubInterval_eq_empty`,
     `disjoint_paperLiteralSubInterval`, `iUnion_paperLiteralSubInterval_eq`,
     `neg_four_notMem_iUnion_paperLiteral`, `correctedSubInterval_eq_swapped_paperLiteral`:
     formalization of the literal sub-interval formula in Section 4.1 Step 2 (`main_withbib.tex`
     lines 338--340), showing its finite bins are empty and its union collapses to `(-∞, -9)`
     due to reversed endpoints.
   - `correctedSubInterval`, `correctedSubInterval_pairwiseDisjoint`,
     `iUnion_correctedSubInterval_eq`: corrected disjoint partition of `(-∞, -3)`.
   - `subIntervalLaw`, `tailExponentialLaw`, `rareChangeLaw`: conditional uniform and shifted
     exponential branch laws and the normalized rare-change mixture probability measure supported
     inside `(-∞, -3)`.
4. **Non-vacuity witnesses**:
   - `witness_occupationTime_stationaryProb`, `witness_fvStepKernel_surviving`,
     `witness_rareChangeLaw_uniform`: concrete inhabited instances of all main constructions.

## Source correspondence

In `main_withbib.tex` (`arXiv:2603.04734v2`):

- `\label{sec:methods_fv}`, `\label{equ:proba_stationary}` (Eq. (5), lines 229--232), Section 3
  (line 259), and Fig. 1(b) (line 282): `occupationTime`, `cycleOccupation`,
  `ae_tendsto_occupationTime_div`, `tendsto_integral_occupationTime_div`,
  `stationaryProb_eq_expectedCycleOccupation_div`, `fvSingleProposalKernel`, `fvRestartAtKernel`,
  `fvSingleStepKernel`, `fvStepKernel`.
- `\label{sec:scenario_generation}` (steps 1--3, including Step 2 at lines 338--340):
  `absorptionSetExp`, `rareSetExp`, `deltaLog`, `paperLiteralSubInterval`, `correctedSubInterval`,
  `subIntervalLaw`, `tailExponentialLaw`, `rareChangeLaw`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_04734

/-! ### Section 1: Regenerative stationary probability characterization -/

section RegenerativeOccupation

variable {Ω E : Type*}

/-- Cumulative occupation time of a continuous-time process `ζ` in a target set `C` over the
horizon `[0, t]`. -/
def occupationTime (ζ : ℝ≥0 → Ω → E) (C : Set E) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)

/-- Definitional equation for `occupationTime`. -/
theorem occupationTime_def (ζ : ℝ≥0 → Ω → E) (C : Set E) (t : ℝ≥0) (ω : Ω) :
    occupationTime ζ C t ω =
      ∫ s in (0 : ℝ)..(t : ℝ), C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω) := by
  rfl

/-- Occupation time of `ζ` in `C` during the `k`-th regenerative cycle
`[arrival T k ω, arrival T (k + 1) ω]`. -/
def cycleOccupation (ζ : ℝ≥0 → Ω → E) (C : Set E) (T : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  ∫ s in (TauCeti.Probability.arrival T k ω : ℝ)..(TauCeti.Probability.arrival T (k + 1) ω : ℝ),
    C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)

/-- Definitional equation for `cycleOccupation`. -/
theorem cycleOccupation_def (ζ : ℝ≥0 → Ω → E) (C : Set E) (T : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) :
    cycleOccupation ζ C T k ω =
      ∫ s in (TauCeti.Probability.arrival T k ω : ℝ)..
          (TauCeti.Probability.arrival T (k + 1) ω : ℝ),
        C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω) := by
  rfl

/-- The zeroth cycle occupation time coincides with `occupationTime` up to the first renewal
epoch `T 0 ω`. -/
@[simp, grind =]
theorem cycleOccupation_zero (ζ : ℝ≥0 → Ω → E) (C : Set E) (T : ℕ → Ω → ℝ≥0) (ω : Ω) :
    cycleOccupation ζ C T 0 ω = occupationTime ζ C (T 0 ω) ω := by
  simp [cycleOccupation_def, occupationTime_def, TauCeti.Probability.arrival_succ]

/-- Cumulative occupation time is always nonnegative. -/
theorem occupationTime_nonneg (ζ : ℝ≥0 → Ω → E) (C : Set E) (t : ℝ≥0) (ω : Ω) :
    0 ≤ occupationTime ζ C t ω :=
  intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Each cycle occupation time is nonnegative. -/
theorem cycleOccupation_nonneg (ζ : ℝ≥0 → Ω → E) (C : Set E) (T : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) :
    0 ≤ cycleOccupation ζ C T k ω := by
  refine intervalIntegral.integral_nonneg ?_ fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  exact_mod_cast TauCeti.Probability.monotone_arrival T ω (Nat.le_succ k)

/-- Cumulative occupation time over `[0, t]` never exceeds `t`. -/
theorem occupationTime_le (ζ : ℝ≥0 → Ω → E) (C : Set E) (t : ℝ≥0) (ω : Ω)
    (hint : IntervalIntegrable
      (fun s ↦ C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)) volume 0 (t : ℝ)) :
    occupationTime ζ C t ω ≤ (t : ℝ) := by
  have hle := intervalIntegral.integral_mono_on t.coe_nonneg hint intervalIntegrable_const
    fun s _ ↦ Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
  simpa [occupationTime_def] using hle

/-- Each cycle occupation time over `[arrival T k ω, arrival T (k + 1) ω]` is bounded by the
cycle waiting time `T k ω`. -/
theorem cycleOccupation_le (ζ : ℝ≥0 → Ω → E) (C : Set E) (T : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω)
    (hint : IntervalIntegrable
      (fun s ↦ C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)) volume
        (TauCeti.Probability.arrival T k ω : ℝ)
        (TauCeti.Probability.arrival T (k + 1) ω : ℝ)) :
    cycleOccupation ζ C T k ω ≤ (T k ω : ℝ) := by
  have hle_arr : (TauCeti.Probability.arrival T k ω : ℝ) ≤
      (TauCeti.Probability.arrival T (k + 1) ω : ℝ) := by
    exact_mod_cast TauCeti.Probability.monotone_arrival T ω (Nat.le_succ k)
  have hle := intervalIntegral.integral_mono_on hle_arr hint intervalIntegrable_const
    fun s _ ↦ Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
  simpa [cycleOccupation_def, TauCeti.Probability.arrival_succ] using hle

private lemma sum_cycleOccupation_eq (ζ : ℝ≥0 → Ω → E) (C : Set E) (T : ℕ → Ω → ℝ≥0)
    (ω : Ω)
    (hint : ∀ u : ℝ≥0, IntervalIntegrable
      (fun s ↦ C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)) volume 0 (u : ℝ))
    (n : ℕ) :
    ∑ k ∈ Finset.range n, cycleOccupation ζ C T k ω =
      occupationTime ζ C (TauCeti.Probability.arrival T n ω) ω := by
  induction n with
  | zero => simp [occupationTime_def]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, occupationTime_def, cycleOccupation_def, occupationTime_def]
    have h0n : (0 : ℝ) ≤ (TauCeti.Probability.arrival T n ω : ℝ) := NNReal.coe_nonneg _
    have hn1 : (TauCeti.Probability.arrival T n ω : ℝ) ≤
        (TauCeti.Probability.arrival T (n + 1) ω : ℝ) := by
      exact_mod_cast TauCeti.Probability.monotone_arrival T ω (Nat.le_succ n)
    have h01 := hint (TauCeti.Probability.arrival T (n + 1) ω)
    exact intervalIntegral.integral_add_adjacent_intervals
      (h01.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le h0n hn1)))
      (h01.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le h0n hn1)))

/-- On a nonexplosive path, `completedRenewalReward` of cycle occupations is at most
`occupationTime`. -/
theorem completedRenewalReward_le_occupationTime (ζ : ℝ≥0 → Ω → E) (C : Set E)
    (T : ℕ → Ω → ℝ≥0) {ω : Ω} (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop)
    (hint : ∀ u : ℝ≥0, IntervalIntegrable
      (fun s ↦ C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)) volume 0 (u : ℝ))
    (t : ℝ≥0) :
    TauCeti.Probability.completedRenewalReward T (cycleOccupation ζ C T) t ω ≤
      occupationTime ζ C t ω := by
  rw [TauCeti.Probability.completedRenewalReward_def, sum_cycleOccupation_eq ζ C T ω hint,
    occupationTime_def, occupationTime_def]
  have hle : (TauCeti.Probability.arrival T (TauCeti.Probability.renewalCountNat T t ω) ω : ℝ) ≤
      (t : ℝ) := by
    exact_mod_cast TauCeti.Probability.arrival_renewalCountNat_le hω t
  have h0n : (0 : ℝ) ≤
      (TauCeti.Probability.arrival T (TauCeti.Probability.renewalCountNat T t ω) ω : ℝ) :=
    NNReal.coe_nonneg _
  have ht := hint t
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (ht.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le h0n hle)))
    (ht.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le h0n hle)))
  have hrem : 0 ≤ ∫ s in
      (TauCeti.Probability.arrival T (TauCeti.Probability.renewalCountNat T t ω) ω : ℝ)..(t : ℝ),
      C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω) :=
    intervalIntegral.integral_nonneg hle fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  linarith

/-- On a nonexplosive path, `occupationTime` is at most `inclusiveRenewalReward` of cycle
occupations. -/
theorem occupationTime_le_inclusiveRenewalReward (ζ : ℝ≥0 → Ω → E) (C : Set E)
    (T : ℕ → Ω → ℝ≥0) {ω : Ω} (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop)
    (hint : ∀ u : ℝ≥0, IntervalIntegrable
      (fun s ↦ C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)) volume 0 (u : ℝ))
    (t : ℝ≥0) :
    occupationTime ζ C t ω ≤
      TauCeti.Probability.inclusiveRenewalReward T (cycleOccupation ζ C T) t ω := by
  rw [TauCeti.Probability.inclusiveRenewalReward_def, sum_cycleOccupation_eq ζ C T ω hint,
    occupationTime_def, occupationTime_def]
  have hlt : (t : ℝ) ≤
      (TauCeti.Probability.arrival T (TauCeti.Probability.renewalCountNat T t ω + 1) ω : ℝ) := by
    exact_mod_cast (TauCeti.Probability.lt_arrival_renewalCountNat_succ hω t).le
  have h0t : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg _
  have harr := hint
    (TauCeti.Probability.arrival T (TauCeti.Probability.renewalCountNat T t ω + 1) ω)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (harr.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le h0t hlt)))
    (harr.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le h0t hlt)))
  have hrem : 0 ≤ ∫ s in (t : ℝ)..
      (TauCeti.Probability.arrival T (TauCeti.Probability.renewalCountNat T t ω + 1) ω : ℝ),
      C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω) :=
    intervalIntegral.integral_nonneg hlt fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  linarith

private lemma intervalIntegrable_indicator_of_measurable [MeasurableSpace E] {f : ℝ → E}
    (hf : Measurable f) {C : Set E} (hC : MeasurableSet C) (u : ℝ) :
    IntervalIntegrable (fun s ↦ C.indicator (fun _ ↦ (1 : ℝ)) (f s)) volume 0 u := by
  have hm : Measurable fun s ↦ C.indicator (fun _ ↦ (1 : ℝ)) (f s) :=
    (measurable_const.indicator hC).comp hf
  have hfin : volume (Set.uIcc 0 u) < ⊤ := by
    rw [Set.uIcc, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  refine (IntegrableOn.of_bound hfin hm.aestronglyMeasurable 1
    (ae_of_all _ fun s ↦ ?_)).intervalIntegrable
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _

/-- When `ζ` is jointly measurable and `C` is measurable, `s ↦ 1_{ζ_s ∈ C}` is interval
integrable on `[0, u]` for every sample path `ω` and horizon `u : ℝ≥0`. -/
theorem intervalIntegrable_occupation_indicator [MeasurableSpace Ω] [MeasurableSpace E]
    {ζ : ℝ≥0 → Ω → E} (hζ : Measurable (Function.uncurry ζ)) {C : Set E} (hC : MeasurableSet C)
    (ω : Ω) (u : ℝ≥0) :
    IntervalIntegrable
      (fun s ↦ C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)) volume 0 (u : ℝ) :=
  intervalIntegrable_indicator_of_measurable
    (hζ.comp (measurable_real_toNNReal.prodMk measurable_const)) hC (u : ℝ)

/-- Joint measurability of `ζ` and measurability of `C` ensure `occupationTime ζ C t` is
measurable. -/
@[fun_prop]
theorem measurable_occupationTime [MeasurableSpace Ω] [MeasurableSpace E]
    {ζ : ℝ≥0 → Ω → E} (hζ : Measurable (Function.uncurry ζ)) {C : Set E} (hC : MeasurableSet C)
    (t : ℝ≥0) : Measurable (occupationTime ζ C t) := by
  have hg : StronglyMeasurable fun p : ℝ × Ω ↦
      C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal p.1) p.2) := by
    refine ((measurable_const.indicator hC).comp ?_).stronglyMeasurable
    exact hζ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hsm : StronglyMeasurable fun ω ↦
      ∫ s in Set.Ioc 0 (t : ℝ), C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω) :=
    hg.integral_prod_left' (μ := volume.restrict (Set.Ioc 0 (t : ℝ)))
  have heq : occupationTime ζ C t = fun ω ↦
      ∫ s in Set.Ioc 0 (t : ℝ), C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω) := by
    ext ω
    rw [occupationTime_def, intervalIntegral.integral_of_le t.coe_nonneg]
  rw [heq]
  exact hsm.measurable

/-- Joint measurability of `ζ`, measurability of `C`, and measurability of `T` ensure
`cycleOccupation ζ C T k` is measurable. -/
@[fun_prop]
theorem measurable_cycleOccupation [MeasurableSpace Ω] [MeasurableSpace E]
    {ζ : ℝ≥0 → Ω → E} (hζ : Measurable (Function.uncurry ζ)) {C : Set E} (hC : MeasurableSet C)
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n)) (k : ℕ) :
    Measurable (cycleOccupation ζ C T k) := by
  have ha0 := TauCeti.Probability.measurable_arrival hT k
  have ha1 := TauCeti.Probability.measurable_arrival hT (k + 1)
  let F : ℝ × Ω → ℝ := fun p ↦
    if (TauCeti.Probability.arrival T k p.2 : ℝ) < p.1 ∧
        p.1 ≤ (TauCeti.Probability.arrival T (k + 1) p.2 : ℝ) then
      C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal p.1) p.2)
    else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt (measurable_coe_nnreal_real.comp (ha0.comp measurable_snd))
        measurable_fst).inter (measurableSet_le measurable_fst
          (measurable_coe_nnreal_real.comp (ha1.comp measurable_snd)))
    · exact (measurable_const.indicator hC).comp
        (hζ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hsm : StronglyMeasurable fun ω ↦ ∫ s, F (s, ω) ∂volume :=
    hF_meas.stronglyMeasurable.integral_prod_left' (μ := volume)
  have heq : cycleOccupation ζ C T k = fun ω ↦ ∫ s, F (s, ω) ∂volume := by
    ext ω
    have hle : (TauCeti.Probability.arrival T k ω : ℝ) ≤
        (TauCeti.Probability.arrival T (k + 1) ω : ℝ) := by
      exact_mod_cast TauCeti.Probability.monotone_arrival T ω (Nat.le_succ k)
    rw [cycleOccupation_def, intervalIntegral.integral_of_le hle,
      ← integral_indicator measurableSet_Ioc]
    congr 1 with s
    simp [F, Set.indicator, Set.mem_Ioc]
  rw [heq]
  exact hsm.measurable

/-- Each cycle occupation is integrable whenever `T 0` is integrable and `cycleOccupation ζ C T 0`
is a.e. measurable. -/
theorem integrable_cycleOccupation [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ζ : ℝ≥0 → Ω → E} (hζ : Measurable (Function.uncurry ζ))
    {C : Set E} (hC : MeasurableSet C) {T : ℕ → Ω → ℝ≥0}
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hm : AEStronglyMeasurable (cycleOccupation ζ C T 0) P) :
    Integrable (cycleOccupation ζ C T 0) P := by
  refine hintT.mono' hm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (cycleOccupation_nonneg ζ C T 0 ω)]
  have hint0 := intervalIntegrable_occupation_indicator hζ hC ω (T 0 ω)
  simpa [TauCeti.Probability.arrival_zero, TauCeti.Probability.arrival_succ] using
    cycleOccupation_le ζ C T 0 ω (by simpa [TauCeti.Probability.arrival_zero,
      TauCeti.Probability.arrival_succ] using hint0)

/-- **Almost-Sure Long-Run Occupation Limit**: for pairwise i.i.d. integrable regenerative cycle
durations `T` and pairwise i.i.d. cycle occupations, almost surely
`occupationTime ζ C t ω / t → 𝔼[cycleOccupation ζ C T 0] / 𝔼[T 0]`. -/
theorem ae_tendsto_occupationTime_div [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℝ≥0 → Ω → E} (hζ : Measurable (Function.uncurry ζ)) {C : Set E} (hC : MeasurableSet C)
    {T : ℕ → Ω → ℝ≥0}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦
      IndepFun (cycleOccupation ζ C T i) (cycleOccupation ζ C T j) P)
    (hidR : ∀ n, IdentDistrib (cycleOccupation ζ C T n) (cycleOccupation ζ C T 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ occupationTime ζ C t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, cycleOccupation ζ C T 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have hintR : Integrable (cycleOccupation ζ C T 0) P :=
    integrable_cycleOccupation hζ hC hintT (hidR 0).aemeasurable_fst.aestronglyMeasurable
  have hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      TauCeti.Probability.completedRenewalReward T (cycleOccupation ζ C T) t ω ≤
          occupationTime ζ C t ω ∧
        occupationTime ζ C t ω ≤
          TauCeti.Probability.inclusiveRenewalReward T (cycleOccupation ζ C T) t ω := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_pairwise
      hindepT hidT hzero] with ω hω t
    have hint_ω := intervalIntegrable_occupation_indicator hζ hC ω
    exact ⟨completedRenewalReward_le_occupationTime ζ C T hω hint_ω t,
      occupationTime_le_inclusiveRenewalReward ζ C T hω hint_ω t⟩
  exact TauCeti.Probability.ae_tendsto_sandwiched_renewalReward_div hindepT hidT hzero hintT
    hindepR hidR hintR hW

/-- **Expected Long-Run Occupation Limit**: for mutually independent identically distributed
regenerative cycles `(T k, cycleOccupation ζ C T k)` with `P {T 0 = 0} < 1` and integrable `T 0`,
`(∫ ω, occupationTime ζ C t ω ∂P) / t → 𝔼[cycleOccupation ζ C T 0] / 𝔼[T 0]`. -/
theorem tendsto_integral_occupationTime_div [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ζ : ℝ≥0 → Ω → E} (hζ : Measurable (Function.uncurry ζ))
    {C : Set E} (hC : MeasurableSet C) {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, cycleOccupation ζ C T k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (cycleOccupation ζ C T n) (cycleOccupation ζ C T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, occupationTime ζ C t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, cycleOccupation ζ C T 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  have hR := measurable_cycleOccupation hζ hC hT
  have hintR : Integrable (cycleOccupation ζ C T 0) P :=
    integrable_cycleOccupation hζ hC hintT (hR 0).aestronglyMeasurable
  have hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P :=
    fun _ _ hij ↦ (hindep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst).indepFun hij
  have hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      TauCeti.Probability.completedRenewalReward T (cycleOccupation ζ C T) t ω ≤
          occupationTime ζ C t ω ∧
        occupationTime ζ C t ω ≤
          TauCeti.Probability.inclusiveRenewalReward T (cycleOccupation ζ C T) t ω := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_pairwise
      hindepT hidT hzero] with ω hω t
    have hint_ω := intervalIntegrable_occupation_indicator hζ hC ω
    exact ⟨completedRenewalReward_le_occupationTime ζ C T hω hint_ω t,
      occupationTime_le_inclusiveRenewalReward ζ C T hω hint_ω t⟩
  exact TauCeti.Probability.tendsto_integral_sandwiched_renewalReward_div hT hR hindep hidT hidR
    hzero hintT hintR (fun k ω ↦ cycleOccupation_nonneg ζ C T k ω)
    (fun t ↦ (measurable_occupationTime hζ hC t).aestronglyMeasurable) hW

/-- **Regenerative Stationary Probability Identity**: if the expected occupation fraction
`(∫ ω, occupationTime ζ C t ω ∂P) / t` converges to `pC`, then `pC` equals the regenerative
ratio `𝔼[cycleOccupation ζ C T 0] / 𝔼[T 0]`. -/
theorem stationaryProb_eq_expectedCycleOccupation_div [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ζ : ℝ≥0 → Ω → E} (hζ : Measurable (Function.uncurry ζ))
    {C : Set E} (hC : MeasurableSet C) {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, cycleOccupation ζ C T k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (cycleOccupation ζ C T n) (cycleOccupation ζ C T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {pC : ℝ}
    (hstat : Tendsto (fun t : ℝ≥0 ↦ (∫ ω, occupationTime ζ C t ω ∂P) / (t : ℝ)) atTop (𝓝 pC)) :
    pC = (∫ ω, cycleOccupation ζ C T 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P) :=
  tendsto_nhds_unique hstat (tendsto_integral_occupationTime_div hζ hC hT hindep hidT hidR hzero
    hintT)

/-- Under a stationary marginal `P.real {ω | ζ t ω ∈ C} = pC`, the expected occupation time
over `[0, t]` equals `t * pC`. -/
theorem integral_occupationTime_eq_of_stationary_marginal [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ζ : ℝ≥0 → Ω → E}
    (hζ : Measurable (Function.uncurry ζ)) {C : Set E} (hC : MeasurableSet C) {pC : ℝ}
    (hmarg : ∀ t : ℝ≥0, P.real {ω | ζ t ω ∈ C} = pC) (t : ℝ≥0) :
    ∫ ω, occupationTime ζ C t ω ∂P = (t : ℝ) * pC := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 (t : ℝ))
  have hμI_fin : IsFiniteMeasure μI := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let g : ℝ → Ω → ℝ := fun s ω ↦ C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal s) ω)
  have hg_meas : Measurable (Function.uncurry g) :=
    (measurable_const.indicator hC).comp
      (hζ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hg_int : Integrable (Function.uncurry g) (μI.prod P) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    change ‖C.indicator (fun _ ↦ (1 : ℝ)) (ζ (Real.toNNReal p.1) p.2)‖ ≤ 1
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
  have hswap := MeasureTheory.integral_integral_swap hg_int
  have hinner (s : ℝ) : ∫ ω, g s ω ∂P = pC := by
    have hset : MeasurableSet {ω | ζ (Real.toNNReal s) ω ∈ C} :=
      (hζ.comp (measurable_const.prodMk measurable_id)) hC
    have h1 : (fun ω ↦ g s ω) = ({ω | ζ (Real.toNNReal s) ω ∈ C}).indicator 1 :=
      rfl
    rw [h1, integral_indicator_one hset, hmarg (Real.toNNReal s)]
  have hleft : (∫ ω, occupationTime ζ C t ω ∂P) = ∫ ω, (∫ s, g s ω ∂μI) ∂P := by
    congr 1 with ω
    rw [occupationTime_def, intervalIntegral.integral_of_le t.coe_nonneg]
  rw [hleft, ← hswap]
  simp_rw [hinner, integral_const, smul_eq_mul]
  congr 1
  simp [μI, Measure.real_def, Real.volume_Ioc]

/-- Regenerative stationary probability identity under an explicit stationary marginal
`P.real {ω | ζ t ω ∈ C} = pC`. -/
theorem stationaryProb_eq_expectedCycleOccupation_div_of_stationary_marginal
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    {ζ : ℝ≥0 → Ω → E} (hζ : Measurable (Function.uncurry ζ)) {C : Set E} (hC : MeasurableSet C)
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, cycleOccupation ζ C T k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (cycleOccupation ζ C T n) (cycleOccupation ζ C T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {pC : ℝ} (hmarg : ∀ t : ℝ≥0, P.real {ω | ζ t ω ∈ C} = pC) :
    pC = (∫ ω, cycleOccupation ζ C T 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P) := by
  have := hindep.isProbabilityMeasure
  refine stationaryProb_eq_expectedCycleOccupation_div hζ hC hT hindep hidT hidR hzero hintT ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  have htpos : (t : ℝ) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  rw [integral_occupationTime_eq_of_stationary_marginal hζ hC hmarg t, mul_div_cancel_left₀ _ htpos]

end RegenerativeOccupation

/-! ### Section 2: Discrete-time Fleming-Viot particle system -/

section FlemingViotSystem

private lemma measurable_update_pair {E : Type*} [MeasurableSpace E] {N : ℕ}
    (i : Fin (N + 1)) :
    Measurable fun p : (Fin (N + 1) → E) × E ↦ Function.update p.1 i p.2 := by
  rw [measurable_pi_iff]; intro k
  by_cases hk : k = i
  · subst hk; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne hk]; exact (measurable_pi_apply k).comp measurable_fst

private lemma measurable_update_right {E : Type*} [MeasurableSpace E] {N : ℕ}
    (x : Fin (N + 1) → E) (i : Fin (N + 1)) : Measurable (Function.update x i) :=
  (measurable_update_pair i).comp (measurable_const.prodMk measurable_id)

/-- Single-particle proposal kernel for particle `i : Fin (N + 1)`: evolves only coordinate `i`
according to `K (x i)` and leaves all remaining coordinates unchanged. -/
def fvSingleProposalKernel {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsSFiniteKernel K] (N : ℕ) (i : Fin (N + 1)) :
    Kernel (Fin (N + 1) → E) (Fin (N + 1) → E) where
  toFun x := (K (x i)).map (Function.update x i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hmap : (fun x : Fin (N + 1) → E ↦ (K (x i)).map (Function.update x i) B) =
        fun x ↦ ∫⁻ y, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update x i y)
          ∂K.comap (fun z ↦ z i) (measurable_pi_apply i) x := by
      ext x
      rw [Measure.map_apply (measurable_update_right x i) hB, Kernel.comap_apply]
      have hind : (fun y : E ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update x i y)) =
          (Function.update x i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
      rw [hind, lintegral_indicator_const ((measurable_update_right x i) hB), one_mul]
    rw [hmap]
    exact Measurable.lintegral_kernel_prod_right'
      ((measurable_const.indicator hB).comp (measurable_update_pair i))

/-- Evaluation formula for `fvSingleProposalKernel`. -/
theorem fvSingleProposalKernel_apply {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsSFiniteKernel K] (N : ℕ) (i : Fin (N + 1)) (x : Fin (N + 1) → E) :
    fvSingleProposalKernel K N i x = (K (x i)).map (Function.update x i) := by
  rfl

scoped instance isMarkovKernel_fvSingleProposalKernel {E : Type*} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] (N : ℕ) (i : Fin (N + 1)) :
    IsMarkovKernel (fvSingleProposalKernel K N i) :=
  ⟨fun x ↦ by rw [fvSingleProposalKernel_apply]; infer_instance⟩

/-- Event in `(Fin (N + 1) → E)` where the set of particles outside `A` is exactly `S`. -/
def survEvent {E : Type*} (A : Set E) {N : ℕ} (S : Finset (Fin (N + 1))) :
    Set (Fin (N + 1) → E) :=
  {y | (∀ i ∈ S, y i ∉ A) ∧ (∀ i ∉ S, y i ∈ A)}

/-- Measurability of `survEvent A S` when `A` is measurable. -/
theorem measurableSet_survEvent {E : Type*} [MeasurableSpace E] {A : Set E}
    (hA : MeasurableSet A) {N : ℕ} (S : Finset (Fin (N + 1))) :
    MeasurableSet (survEvent A S) := by
  have h1 : MeasurableSet {y : Fin (N + 1) → E | ∀ i ∈ S, y i ∉ A} := by
    rw [show {y : Fin (N + 1) → E | ∀ i ∈ S, y i ∉ A} =
        ⋂ i ∈ S, (Function.eval i) ⁻¹' Aᶜ by ext y; simp]
    exact Finset.measurableSet_biInter S fun i _ ↦ (measurable_pi_apply i) hA.compl
  have h2 : MeasurableSet {y : Fin (N + 1) → E | ∀ i ∉ S, y i ∈ A} := by
    rw [show {y : Fin (N + 1) → E | ∀ i ∉ S, y i ∈ A} =
        ⋂ i, ⋂ (_ : i ∉ S), (Function.eval i) ⁻¹' A by ext y; simp]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (measurable_pi_apply i) hA
  exact h1.inter h2

private lemma mem_survEvent_iff {E : Type*} {A : Set E} {N : ℕ}
    [DecidablePred (· ∈ A)] (y : Fin (N + 1) → E) (S : Finset (Fin (N + 1))) :
    y ∈ survEvent A S ↔ S = Finset.univ.filter (fun i ↦ y i ∉ A) := by
  constructor
  · intro hy; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ hy.1 i hi, fun hnot ↦ by_contra fun hi ↦ hnot (hy.2 i hi)⟩
  · rintro rfl
    exact ⟨fun i hi ↦ (Finset.mem_filter.1 hi).2,
      fun i hi ↦ by_contra fun hnot ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hnot⟩)⟩

/-- Finset of indices of surviving particles (`y i ∉ A`). -/
noncomputable def survFinset {E : Type*} (A : Set E) {N : ℕ}
    (y : Fin (N + 1) → E) : Finset (Fin (N + 1)) := by
  classical
  exact Finset.univ.filter (fun i ↦ y i ∉ A)

private lemma mem_survEvent_survFinset {E : Type*} (A : Set E) {N : ℕ}
    (y : Fin (N + 1) → E) : y ∈ survEvent A (survFinset A y) := by
  classical
  exact (mem_survEvent_iff y (survFinset A y)).2 rfl

private lemma survFinset_eq_of_mem_survEvent {E : Type*} {A : Set E} {N : ℕ}
    {y : Fin (N + 1) → E} {S : Finset (Fin (N + 1))} (hy : y ∈ survEvent A S) :
    survFinset A y = S := by
  classical
  exact ((mem_survEvent_iff y S).1 hy).symm

private def fvRestartAtBranchMeasure {E : Type*} [MeasurableSpace E] {N : ℕ}
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (z : Fin (N + 1) → E) :
    Measure (Fin (N + 1) → E) :=
  (ProbabilityTheory.uniformOn (S : Set (Fin (N + 1)))).map (fun j ↦ Function.update z i (z j))

private lemma fvRestartAtBranchMeasure_apply {E : Type*} [MeasurableSpace E] {N : ℕ}
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (z : Fin (N + 1) → E)
    {B : Set (Fin (N + 1) → E)} (hB : MeasurableSet B) :
    fvRestartAtBranchMeasure S i z B =
      ∑ j ∈ S, ((S.card : ℝ≥0∞))⁻¹ *
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update z i (z j)) := by
  classical
  rw [fvRestartAtBranchMeasure, Measure.map_apply (measurable_of_countable _) hB,
    show (fun j ↦ Function.update z i (z j)) ⁻¹' B =
      (Finset.univ.filter (fun j ↦ Function.update z i (z j) ∈ B) : Set (Fin (N + 1))) by
      ext j; simp,
    ProbabilityTheory.uniformOn_apply_finset, div_eq_mul_inv, mul_comm,
    show S ∩ Finset.univ.filter (fun j ↦ Function.update z i (z j) ∈ B) =
      S.filter (fun j ↦ Function.update z i (z j) ∈ B) by ext j; simp,
    Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : Function.update z i (z j) ∈ B <;> simp [hj]

private lemma measurable_update_self_coord {E : Type*} [MeasurableSpace E] {N : ℕ}
    (i j : Fin (N + 1)) :
    Measurable fun z : Fin (N + 1) → E ↦ Function.update z i (z j) :=
  (measurable_update_pair i).comp (measurable_id.prodMk (measurable_pi_apply j))

private def fvRestartAtToFun {E : Type*} [MeasurableSpace E] (A : Set E) {N : ℕ}
    (i : Fin (N + 1)) (z : Fin (N + 1) → E) : Measure (Fin (N + 1) → E) := by
  classical
  exact if z i ∈ A then
    if (survFinset A z).Nonempty then fvRestartAtBranchMeasure (survFinset A z) i z
    else Measure.dirac z
  else Measure.dirac z

/-- Single-particle Fleming-Viot restart kernel for particle `i`: if `z i ∉ A`, keeps `z`;
if `z i ∈ A` and `S := survFinset A z` is nonempty, restarts particle `i` uniformly at random
from `{z j | j ∈ S}`; if `S = ∅`, keeps `z`. -/
def fvRestartAtKernel {E : Type*} [MeasurableSpace E] (A : Set E) (hA : MeasurableSet A)
    (N : ℕ) (i : Fin (N + 1)) : Kernel (Fin (N + 1) → E) (Fin (N + 1) → E) where
  toFun := fvRestartAtToFun A i
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    let idK : Kernel (Fin (N + 1) → E) (Fin (N + 1) → E) := Kernel.id
    have hsum : (fun z : Fin (N + 1) → E ↦ fvRestartAtToFun A i z B) =
        fun z ↦ ∑ S : Finset (Fin (N + 1)), (survEvent A S).indicator
          (fun w ↦ if i ∉ S ∧ S.Nonempty then fvRestartAtBranchMeasure S i w B else idK w B)
          z := by
      ext z; let S₀ := survFinset A z; symm
      rw [Finset.sum_eq_single S₀]
      · have hz : z ∈ survEvent A S₀ := mem_survEvent_survFinset A z
        rw [Set.indicator_of_mem hz]; dsimp only [fvRestartAtToFun, S₀]
        by_cases hi : i ∈ survFinset A z
        · have hnotA : z i ∉ A := hz.1 i hi
          simp [hi, hnotA, idK, Kernel.id_apply]
        · have hmemA : z i ∈ A := hz.2 i hi
          by_cases hS : (survFinset A z).Nonempty <;> simp [hi, hmemA, hS, idK, Kernel.id_apply]
      · intro S _ hne
        rw [Set.indicator_of_notMem fun hz ↦ hne (survFinset_eq_of_mem_survEvent hz).symm]
      · intro hnot; exact absurd (Finset.mem_univ S₀) hnot
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun S _ ↦ Measurable.indicator ?_
      (measurableSet_survEvent hA S)
    by_cases hcond : i ∉ S ∧ S.Nonempty
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, fvRestartAtBranchMeasure_apply S i _ hB]
      exact Finset.measurable_sum S fun j _ ↦ Measurable.const_mul
        ((measurable_const.indicator hB).comp (measurable_update_self_coord i j)) _
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      exact idK.measurable_coe hB

/-- When particle `i` survives (`z i ∉ A`), `fvRestartAtKernel` keeps `z` unchanged. -/
theorem fvRestartAtKernel_of_notMem {E : Type*} [MeasurableSpace E] {A : Set E}
    (hA : MeasurableSet A) (N : ℕ) (i : Fin (N + 1)) {z : Fin (N + 1) → E} (hz : z i ∉ A) :
    fvRestartAtKernel A hA N i z = Measure.dirac z := by
  classical
  change fvRestartAtToFun A i z = Measure.dirac z
  simp [fvRestartAtToFun, hz]

/-- When particle `i` is absorbed (`z i ∈ A`) and at least one survivor exists,
`fvRestartAtKernel` restarts particle `i` uniformly at random from `survFinset A z`. -/
theorem fvRestartAtKernel_of_mem {E : Type*} [MeasurableSpace E] {A : Set E}
    (hA : MeasurableSet A) (N : ℕ) (i : Fin (N + 1)) {z : Fin (N + 1) → E} (hz : z i ∈ A)
    (hS : (survFinset A z).Nonempty) :
    fvRestartAtKernel A hA N i z =
      (ProbabilityTheory.uniformOn (survFinset A z : Set (Fin (N + 1)))).map
        (fun j ↦ Function.update z i (z j)) := by
  classical
  change fvRestartAtToFun A i z = _
  simp [fvRestartAtToFun, fvRestartAtBranchMeasure, hz, hS]

scoped instance isMarkovKernel_fvRestartAtKernel {E : Type*} [MeasurableSpace E]
    (A : Set E) (hA : MeasurableSet A) (N : ℕ) (i : Fin (N + 1)) :
    IsMarkovKernel (fvRestartAtKernel A hA N i) := by
  classical
  refine ⟨fun z ↦ ?_⟩
  change IsProbabilityMeasure (fvRestartAtToFun A i z)
  dsimp only [fvRestartAtToFun, fvRestartAtBranchMeasure]
  split_ifs with hz hS
  · have : IsProbabilityMeasure
        (ProbabilityTheory.uniformOn (survFinset A z : Set (Fin (N + 1)))) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (survFinset A z).finite_toSet hS
    infer_instance
  all_goals infer_instance

private lemma measurableSet_all_surviving {E : Type*} [MeasurableSpace E] {A : Set E}
    (hA : MeasurableSet A) (N : ℕ) :
    MeasurableSet {z : Fin (N + 1) → E | ∀ k, z k ∉ A} := by
  convert MeasurableSet.univ_pi (fun (_ : Fin (N + 1)) ↦ hA.compl) using 1
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_compl_iff]

/-- **Survival invariance of single-particle restart**: if all particles other than `i` lie outside
`A` and at least one particle lies outside `A`, then every particle after restarting `i` lies
outside `A` almost surely. -/
theorem ae_notMem_fvRestartAtKernel {E : Type*} [MeasurableSpace E] {A : Set E}
    (hA : MeasurableSet A) (N : ℕ) (i : Fin (N + 1)) {z : Fin (N + 1) → E}
    (hz : ∀ j ≠ i, z j ∉ A) (hsurv : ∃ j, z j ∉ A) :
    ∀ᵐ w ∂fvRestartAtKernel A hA N i z, ∀ k, w k ∉ A := by
  classical
  have hm := measurableSet_all_surviving hA N
  have hcompl : {w : Fin (N + 1) → E | ¬ ∀ k, w k ∉ A} =
      ({w : Fin (N + 1) → E | ∀ k, w k ∉ A})ᶜ := rfl
  by_cases hzi : z i ∈ A
  · obtain ⟨j₀, hj₀⟩ := hsurv
    have hS : (survFinset A z).Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀⟩⟩
    rw [ae_iff, hcompl, fvRestartAtKernel_of_mem hA N i hzi hS,
      Measure.map_apply (measurable_of_countable _) hm.compl]
    refine measure_mono_null (t := ((survFinset A z : Set (Fin (N + 1)))ᶜ)) ?_ ?_
    · intro j hj hmem
      refine hj fun k ↦ ?_
      by_cases hk : k = i
      · subst hk; simpa [Function.update_self] using (Finset.mem_filter.1 hmem).2
      · simpa [Function.update_of_ne hk] using hz k hk
    · rw [ProbabilityTheory.uniformOn,
        ProbabilityTheory.cond_apply (Finset.finite_toSet _).measurableSet]
      simp
  · rw [ae_iff, hcompl, fvRestartAtKernel_of_notMem hA N i hzi, Measure.dirac_apply' _ hm.compl,
      Set.indicator_of_notMem]
    intro hnot; refine hnot fun k ↦ ?_
    by_cases hk : k = i
    · subst hk; exact hzi
    · exact hz k hk

/-- One-step transition kernel when particle `i : Fin (N + 1)` is selected to evolve via `K` and
restarted uniformly from surviving particles if it hits `A`. -/
def fvSingleStepKernel {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]
    (A : Set E) (hA : MeasurableSet A) (N : ℕ) (i : Fin (N + 1)) :
    Kernel (Fin (N + 1) → E) (Fin (N + 1) → E) :=
  (fvRestartAtKernel A hA N i) ∘ₖ (fvSingleProposalKernel K N i)

/-- Definitional equation for `fvSingleStepKernel`. -/
theorem fvSingleStepKernel_def {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]
    (A : Set E) (hA : MeasurableSet A) (N : ℕ) (i : Fin (N + 1)) :
    fvSingleStepKernel K A hA N i =
      (fvRestartAtKernel A hA N i) ∘ₖ (fvSingleProposalKernel K N i) := by
  rfl

scoped instance isMarkovKernel_fvSingleStepKernel {E : Type*} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] (A : Set E) (hA : MeasurableSet A)
    (N : ℕ) (i : Fin (N + 1)) :
    IsMarkovKernel (fvSingleStepKernel K A hA N i) := by
  rw [fvSingleStepKernel_def]; infer_instance

/-- One-step transition kernel of the asynchronous discrete-time Fleming-Viot `(N + 1)`-particle
system (`main_withbib.tex` Section 3 line 259, Fig. 1(b) line 282): selects a particle
`i : Fin (N + 1)` uniformly at random, evolves only particle `i` under `K`, and restarts it
uniformly from the surviving particles if it enters `A`. -/
def fvStepKernel {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]
    (A : Set E) (hA : MeasurableSet A) (N : ℕ) :
    Kernel (Fin (N + 1) → E) (Fin (N + 1) → E) where
  toFun x :=
    Measure.sum fun i : Fin (N + 1) ↦
      ((N + 1 : ℝ≥0∞))⁻¹ • fvSingleStepKernel K A hA N i x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hsum : (fun x : Fin (N + 1) → E ↦
        (Measure.sum fun i : Fin (N + 1) ↦
          ((N + 1 : ℝ≥0∞))⁻¹ • fvSingleStepKernel K A hA N i x) B) =
        fun x ↦ ∑ i : Fin (N + 1),
          ((N + 1 : ℝ≥0∞))⁻¹ * fvSingleStepKernel K A hA N i x B := by
      ext x; rw [Measure.sum_apply _ hB, tsum_fintype]; simp only [smul_apply, smul_eq_mul]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.const_mul ((fvSingleStepKernel K A hA N i).measurable_coe hB) _

/-- Evaluation formula for `fvStepKernel`. -/
theorem fvStepKernel_apply {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]
    (A : Set E) (hA : MeasurableSet A) (N : ℕ) (x : Fin (N + 1) → E) :
    fvStepKernel K A hA N x =
      Measure.sum fun i : Fin (N + 1) ↦
        ((N + 1 : ℝ≥0∞))⁻¹ • fvSingleStepKernel K A hA N i x := by
  rfl

scoped instance isMarkovKernel_fvStepKernel {E : Type*} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] (A : Set E) (hA : MeasurableSet A) (N : ℕ) :
    IsMarkovKernel (fvStepKernel K A hA N) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [fvStepKernel_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  rw [show ((N + 1 : ℕ) : ℝ≥0∞) = (N + 1 : ℝ≥0∞) by norm_cast]
  exact ENNReal.mul_inv_cancel (by positivity)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, ENNReal.one_ne_top⟩)

private lemma exists_ne_fin {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    ∃ j : Fin (N + 1), j ≠ i := by
  by_cases hi : i.1 = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have hval : (1 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ by have hval : (0 : ℕ) = i.1 := congrArg Fin.val h; omega⟩

/-- **Survival invariance for `fvSingleStepKernel`**: with at least two particles (`1 ≤ N`), if
every particle starts outside `A`, then after evolving and possibly restarting particle `i`, every
particle lies outside `A` almost surely. -/
theorem fvSingleStepKernel_surviving_ae {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsMarkovKernel K] {A : Set E} (hA : MeasurableSet A) (N : ℕ) (i : Fin (N + 1))
    (hN : 1 ≤ N) {x : Fin (N + 1) → E} (hx : ∀ j, x j ∉ A) :
    ∀ᵐ z ∂fvSingleStepKernel K A hA N i x, ∀ k, z k ∉ A := by
  have hm_other : MeasurableSet {y : Fin (N + 1) → E | ∀ j ≠ i, y j ∉ A} := by
    rw [show {y : Fin (N + 1) → E | ∀ j ≠ i, y j ∉ A} =
        ⋂ j, ⋂ (_ : j ≠ i), (Function.eval j) ⁻¹' Aᶜ by ext y; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (measurable_pi_apply j) hA.compl
  have hcompl : {y : Fin (N + 1) → E | ¬ ∀ j ≠ i, y j ∉ A} =
      ({y : Fin (N + 1) → E | ∀ j ≠ i, y j ∉ A})ᶜ := rfl
  have hprop : ∀ᵐ y ∂fvSingleProposalKernel K N i x, ∀ j ≠ i, y j ∉ A := by
    rw [ae_iff, hcompl, fvSingleProposalKernel_apply,
      Measure.map_apply (measurable_update_right x i) hm_other.compl]
    have hempty : Function.update x i ⁻¹' {y : Fin (N + 1) → E | ∀ j ≠ i, y j ∉ A}ᶜ = ∅ := by
      ext w; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
        not_not, Set.mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, hmem⟩; rw [Function.update_of_ne hj] at hmem; exact hx j hmem
    rw [hempty, measure_empty]
  rw [fvSingleStepKernel_def]
  refine Kernel.ae_comp_of_ae_ae (measurableSet_all_surviving hA N) ?_
  filter_upwards [hprop] with y hy
  obtain ⟨j₀, hj₀⟩ := exists_ne_fin hN i
  exact ae_notMem_fvRestartAtKernel hA N i hy ⟨j₀, hy j₀ hj₀⟩

/-- **Survival invariance for `fvStepKernel`**: with at least two particles (`1 ≤ N`), if every
particle starts outside `A`, then after one asynchronous Fleming-Viot step every particle lies
outside `A` almost surely. -/
theorem fvStepKernel_surviving_ae {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsMarkovKernel K] {A : Set E} (hA : MeasurableSet A) (N : ℕ) (hN : 1 ≤ N)
    {x : Fin (N + 1) → E} (hx : ∀ j, x j ∉ A) :
    ∀ᵐ z ∂fvStepKernel K A hA N x, ∀ k, z k ∉ A := by
  have hcompl : {z : Fin (N + 1) → E | ¬ ∀ k, z k ∉ A} =
      ({z : Fin (N + 1) → E | ∀ k, z k ∉ A})ᶜ := rfl
  rw [ae_iff, hcompl, fvStepKernel_apply,
    Measure.sum_apply _ (measurableSet_all_surviving hA N).compl, tsum_fintype]
  simp only [smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := ae_iff.1 (fvSingleStepKernel_surviving_ae K hA N i hN hx)
  rw [hcompl] at hi; simp [hi]

/-- With at least two particles (`1 ≤ N`), if every particle starts outside `A`, then the
all-surviving event after one asynchronous Fleming-Viot step has probability `1`. -/
theorem prob_all_surviving_eq_one_fvStepKernel {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsMarkovKernel K] {A : Set E} (hA : MeasurableSet A) (N : ℕ) (hN : 1 ≤ N)
    {x : Fin (N + 1) → E} (hx : ∀ j, x j ∉ A) :
    fvStepKernel K A hA N x {z | ∀ k, z k ∉ A} = 1 := by
  have hcompl : fvStepKernel K A hA N x ({z : Fin (N + 1) → E | ∀ k, z k ∉ A})ᶜ = 0 :=
    ae_iff.1 (fvStepKernel_surviving_ae K hA N hN hx)
  rw [← compl_compl {z : Fin (N + 1) → E | ∀ k, z k ∉ A},
    measure_compl (measurableSet_all_surviving hA N).compl (measure_ne_top _ _), hcompl,
    measure_univ, tsub_zero]

/-- Explicit survival-plus-restart decomposition for `fvSingleStepKernel` when all initial
particles lie outside `A`: particle `i` either survives in `Aᶜ` (staying at its new value) or hits
`A` and restarts uniformly among the `N` remaining particles `Finset.univ.erase i`. -/
theorem fvSingleStepKernel_apply_of_all_surviving {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsMarkovKernel K] {A : Set E} (hA : MeasurableSet A) (N : ℕ) (i : Fin (N + 1))
    (hN : 1 ≤ N) {x : Fin (N + 1) → E} (hx : ∀ j, x j ∉ A)
    {B : Set (Fin (N + 1) → E)} (hB : MeasurableSet B) :
    fvSingleStepKernel K A hA N i x B =
      K (x i) {y | y ∉ A ∧ Function.update x i y ∈ B} +
        K (x i) A * ((N : ℝ≥0∞))⁻¹ *
          ∑ j ∈ Finset.univ.erase i,
            B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update x i (x j)) := by
  classical
  rw [fvSingleStepKernel_def, Kernel.comp_apply' _ _ _ hB, fvSingleProposalKernel_apply,
    lintegral_map ((fvRestartAtKernel A hA N i).measurable_coe hB) (measurable_update_right x i)]
  let c : ℝ≥0∞ := ((N : ℝ≥0∞))⁻¹ *
    ∑ j ∈ Finset.univ.erase i, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update x i (x j))
  have hpt : ∀ y : E,
      fvRestartAtKernel A hA N i (Function.update x i y) B =
        ({y : E | y ∉ A ∧ Function.update x i y ∈ B}).indicator (fun _ ↦ (1 : ℝ≥0∞)) y +
          A.indicator (fun _ ↦ c) y := by
    intro y
    by_cases hy : y ∈ A
    · have hsurv_eq : survFinset A (Function.update x i y) = Finset.univ.erase i := by
        ext j; simp only [survFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_eq]
        by_cases hj : j = i
        · subst hj; simp [hy]
        · simp [hj, hx j]
      have hcard : (Finset.univ.erase i : Finset (Fin (N + 1))).card = N := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
      have hS : (survFinset A (Function.update x i y)).Nonempty := by
        rw [hsurv_eq]; exact Finset.card_pos.1 (by rw [hcard]; omega)
      rw [fvRestartAtKernel_of_mem hA N i (by simpa using hy) hS, hsurv_eq]
      change fvRestartAtBranchMeasure (Finset.univ.erase i) i (Function.update x i y) B = _
      have hsum_eq : (∑ j ∈ Finset.univ.erase i, ((N : ℝ≥0∞))⁻¹ *
            B.indicator (fun _ ↦ (1 : ℝ≥0∞))
              (Function.update (Function.update x i y) i (Function.update x i y j))) = c := by
        dsimp only [c]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.1 hj).1, Function.update_idem]
      rw [fvRestartAtBranchMeasure_apply _ _ _ hB, hcard, hsum_eq,
        Set.indicator_of_notMem (s := {y : E | y ∉ A ∧ Function.update x i y ∈ B})
          (fun h ↦ h.1 hy),
        zero_add, Set.indicator_of_mem hy]
    · rw [fvRestartAtKernel_of_notMem hA N i (by simpa using hy), Measure.dirac_apply' _ hB,
        Set.indicator_of_notMem hy, add_zero]
      by_cases hupd : Function.update x i y ∈ B <;> simp [hy, hupd]
  simp_rw [hpt]
  have hm1 : MeasurableSet {y : E | y ∉ A ∧ Function.update x i y ∈ B} :=
    hA.compl.inter ((measurable_update_right x i) hB)
  rw [lintegral_add_left (measurable_const.indicator hm1),
    lintegral_indicator_const hm1, one_mul, lintegral_indicator_const hA, mul_comm c, mul_assoc]

end FlemingViotSystem

/-! ### Section 3: Rare-event partition and sampling law -/

section RareEventPartition

/-- Absorption set `[-2, +∞)` used in the experimental setup. -/
def absorptionSetExp : Set ℝ := Set.Ici (-2)

/-- Definitional equation for `absorptionSetExp`. -/
theorem absorptionSetExp_def : absorptionSetExp = Set.Ici (-2 : ℝ) := by rfl

/-- Target rare-event set `(-∞, -3)` used in the experimental setup. -/
def rareSetExp : Set ℝ := Set.Iio (-3)

/-- Definitional equation for `rareSetExp`. -/
theorem rareSetExp_def : rareSetExp = Set.Iio (-3 : ℝ) := by rfl

/-- Measurability of `absorptionSetExp`. -/
@[simp]
theorem measurableSet_absorptionSetExp : MeasurableSet absorptionSetExp :=
  measurableSet_Ici

/-- Measurability of `rareSetExp`. -/
@[simp]
theorem measurableSet_rareSetExp : MeasurableSet rareSetExp :=
  measurableSet_Iio

/-- The absorption set `[-2, +∞)` and the rare-event set `(-∞, -3)` are disjoint. -/
theorem disjoint_absorptionSetExp_rareSetExp : Disjoint absorptionSetExp rareSetExp := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  simp only [absorptionSetExp, Set.mem_Ici] at hx1
  simp only [rareSetExp, Set.mem_Iio] at hx2; linarith

/-- Log-10 grid spacing `Δ = (log₁₀ 9 - log₁₀ 3) / 5`. -/
def deltaLog : ℝ := (Real.logb 10 9 - Real.logb 10 3) / 5

/-- Definitional equation for `deltaLog`. -/
theorem deltaLog_def : deltaLog = (Real.logb 10 9 - Real.logb 10 3) / 5 := by rfl

/-- `log₁₀ 9 - log₁₀ 3 = log₁₀ 3`. -/
theorem logb_ten_nine_sub_logb_ten_three :
    Real.logb 10 9 - Real.logb 10 3 = Real.logb 10 3 := by
  have h9 : (9 : ℝ) = 3 * 3 := by norm_num
  rw [h9, Real.logb_mul (by norm_num) (by norm_num)]
  ring

/-- Simplified expression `deltaLog = log₁₀ 3 / 5`. -/
theorem deltaLog_eq : deltaLog = Real.logb 10 3 / 5 := by
  rw [deltaLog_def, logb_ten_nine_sub_logb_ten_three]

/-- `deltaLog` is strictly positive. -/
theorem deltaLog_pos : 0 < deltaLog := by
  rw [deltaLog_eq]
  exact div_pos (Real.logb_pos (b := 10) (x := 3) (by norm_num) (by norm_num)) (by norm_num)

/-- Five steps of size `deltaLog` in log-10 scale multiply by `3`: `10 ^ (5 * deltaLog) = 3`. -/
theorem ten_rpow_five_mul_deltaLog : (10 : ℝ) ^ (5 * deltaLog) = 3 := by
  rw [deltaLog_eq, mul_div_cancel₀ _ (by norm_num)]
  exact Real.rpow_logb (b := 10) (x := 3) (by norm_num) (by norm_num) (by norm_num)

/-- Literal sub-interval formula written in Section 4.1 Step 2 of `main_withbib.tex` (v2,
lines 338--340): `[-9 * 10^{-(5-k)Δ}, -9 * 10^{-(4-k)Δ})` for `0 ≤ k < 5` and `(-∞, -9)` for
`k = 5`. -/
def paperLiteralSubInterval (k : Fin 6) : Set ℝ :=
  if k.1 < 5 then
    Set.Ico (-9 * (10 : ℝ) ^ (-((5 - k.1 : ℕ) : ℝ) * deltaLog))
      (-9 * (10 : ℝ) ^ (-((4 - k.1 : ℕ) : ℝ) * deltaLog))
  else
    Set.Iio (-9)

/-- Definitional equation for `paperLiteralSubInterval`. -/
theorem paperLiteralSubInterval_def (k : Fin 6) :
    paperLiteralSubInterval k =
      if k.1 < 5 then
        Set.Ico (-9 * (10 : ℝ) ^ (-((5 - k.1 : ℕ) : ℝ) * deltaLog))
          (-9 * (10 : ℝ) ^ (-((4 - k.1 : ℕ) : ℝ) * deltaLog))
      else
        Set.Iio (-9) := by
  rfl

/-- Under the literal v2 formula (`C_k = [-9 * 10^{-(5-k)Δ}, -9 * 10^{-(4-k)Δ})`), every finite
bin `k < 5` is empty because its lower endpoint strictly exceeds its upper endpoint. -/
theorem paperLiteralSubInterval_eq_empty {k : Fin 6} (hk : k.1 < 5) :
    paperLiteralSubInterval k = ∅ := by
  simp only [paperLiteralSubInterval, hk, ↓reduceIte]
  refine Set.Ico_eq_empty_of_le ?_
  have hcast : ((4 - k.1 : ℕ) : ℝ) < ((5 - k.1 : ℕ) : ℝ) := Nat.cast_lt.2 (by omega)
  have hrpow : (10 : ℝ) ^ (-((5 - k.1 : ℕ) : ℝ) * deltaLog) <
      (10 : ℝ) ^ (-((4 - k.1 : ℕ) : ℝ) * deltaLog) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith [deltaLog_pos])
  linarith

/-- The `6` sub-intervals defined by `paperLiteralSubInterval` are pairwise disjoint (vacuously
when at least one index is `< 5`). -/
theorem disjoint_paperLiteralSubInterval :
    Pairwise fun i j ↦ Disjoint (paperLiteralSubInterval i) (paperLiteralSubInterval j) := by
  intro i j hij
  by_cases hi : i.1 < 5
  · rw [paperLiteralSubInterval_eq_empty hi]; exact empty_disjoint _
  · have hj : j.1 < 5 := by have := Fin.val_ne_of_ne hij; omega
    rw [paperLiteralSubInterval_eq_empty hj]; exact disjoint_bot_right

/-- Under the literal v2 formula, the union of all `6` sub-intervals collapses to the tail bin
`(-∞, -9)`, leaving `[-9, -3)` uncovered. -/
theorem iUnion_paperLiteralSubInterval_eq :
    (⋃ k : Fin 6, paperLiteralSubInterval k) = Set.Iio (-9) := by
  ext x
  simp only [Set.mem_iUnion]
  refine ⟨?_, fun hx ↦ ⟨5, by
    have h5 : ¬ (5 : Fin 6).1 < 5 := by decide
    simpa [paperLiteralSubInterval, h5] using hx⟩⟩
  rintro ⟨k, hk⟩
  by_cases hk5 : k.1 < 5
  · rw [paperLiteralSubInterval_eq_empty hk5] at hk; exact False.elim hk
  · simpa [paperLiteralSubInterval, hk5] using hk

/-- `-4` belongs to the target rare-event set `(-∞, -3)`. -/
theorem neg_four_mem_rareSetExp : (-4 : ℝ) ∈ rareSetExp := by
  simp only [rareSetExp, Set.mem_Iio]; norm_num

/-- Under the literal v2 formula, `-4` is omitted from the union of all `6` sub-intervals. -/
theorem neg_four_notMem_iUnion_paperLiteral :
    (-4 : ℝ) ∉ ⋃ k : Fin 6, paperLiteralSubInterval k := by
  rw [iUnion_paperLiteralSubInterval_eq]; simp only [Set.mem_Iio]; norm_num

/-- Corrected sub-interval partition of `(-∞, -3)` with prefactor `-3` on the five logarithmic
bins partitioning `[-9, -3)` and tail bin `(-∞, -9)`. -/
def correctedSubInterval (k : Fin 6) : Set ℝ :=
  if k.1 < 5 then
    Set.Ico (-3 * (10 : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) * deltaLog))
      (-3 * (10 : ℝ) ^ ((k.1 : ℝ) * deltaLog))
  else
    Set.Iio (-9)

/-- Definitional equation for `correctedSubInterval`. -/
theorem correctedSubInterval_def (k : Fin 6) :
    correctedSubInterval k =
      if k.1 < 5 then
        Set.Ico (-3 * (10 : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) * deltaLog))
          (-3 * (10 : ℝ) ^ ((k.1 : ℝ) * deltaLog))
      else
        Set.Iio (-9) := by
  rfl

/-- For `k < 5`, `correctedSubInterval k` coincides with the endpoint-swapped version of the v2
literal formula `C_k` (replacing `-9 * 10^{-(5-k)Δ}` and `-9 * 10^{-(4-k)Δ}` in reversed order),
since `9 = 3 * 10^{5Δ}`. -/
theorem correctedSubInterval_eq_swapped_paperLiteral {k : Fin 6} (hk : k.1 < 5) :
    correctedSubInterval k =
      Set.Ico (-9 * (10 : ℝ) ^ (-((4 - k.1 : ℕ) : ℝ) * deltaLog))
        (-9 * (10 : ℝ) ^ (-((5 - k.1 : ℕ) : ℝ) * deltaLog)) := by
  simp only [correctedSubInterval, hk, ↓reduceIte]
  have h9 : (-9 : ℝ) = -3 * (10 : ℝ) ^ (5 * deltaLog) := by
    rw [ten_rpow_five_mul_deltaLog]; norm_num
  have hstep : ∀ {m n : ℕ}, m ≤ 5 → 5 - m = n →
      -9 * (10 : ℝ) ^ (-((m : ℕ) : ℝ) * deltaLog) = -3 * (10 : ℝ) ^ ((n : ℝ) * deltaLog) := by
    intro m n hm hmn
    rw [h9, mul_assoc, ← Real.rpow_add (by norm_num)]
    have hreal : (5 : ℝ) - (m : ℝ) = (n : ℝ) := by
      have hnat : ((5 : ℕ) : ℝ) - (m : ℝ) = (n : ℝ) := by rw [← Nat.cast_sub hm, hmn]
      simpa using hnat
    congr 2
    calc 5 * deltaLog + -((m : ℕ) : ℝ) * deltaLog = ((5 : ℝ) - (m : ℝ)) * deltaLog := by ring
      _ = (n : ℝ) * deltaLog := by rw [hreal]
  rw [hstep (by omega) (by omega : 5 - (4 - k.1) = k.1 + 1),
    hstep (by omega) (by omega : 5 - (5 - k.1) = k.1)]

private def gridEndpoint (n : ℕ) : ℝ := -3 * (10 : ℝ) ^ ((n : ℝ) * deltaLog)

private lemma gridEndpoint_zero : gridEndpoint 0 = -3 := by simp [gridEndpoint]

private lemma gridEndpoint_five : gridEndpoint 5 = -9 := by
  simp [gridEndpoint, ten_rpow_five_mul_deltaLog]; norm_num

private lemma gridEndpoint_strictAnti : StrictAnti gridEndpoint := by
  intro m n hmn
  simp only [gridEndpoint]
  have hrpow : (10 : ℝ) ^ ((m : ℝ) * deltaLog) < (10 : ℝ) ^ ((n : ℝ) * deltaLog) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hmn) deltaLog_pos)
  linarith

private lemma correctedSubInterval_lt_five {k : Fin 6} (hk : k.1 < 5) :
    correctedSubInterval k = Set.Ico (gridEndpoint (k.1 + 1)) (gridEndpoint k.1) := by
  simp [correctedSubInterval, hk, gridEndpoint]

/-- The corrected `6` sub-intervals are pairwise disjoint. -/
theorem correctedSubInterval_pairwiseDisjoint :
    Pairwise fun i j ↦ Disjoint (correctedSubInterval i) (correctedSubInterval j) := by
  intro i j hij
  wlog hlt : i.1 < j.1
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne hij.symm))).symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [correctedSubInterval_lt_five (lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.2))] at hxi
  by_cases hj5 : j.1 < 5
  · rw [correctedSubInterval_lt_five hj5] at hxj
    linarith [hxi.1, hxj.2, gridEndpoint_strictAnti.antitone hlt]
  · simp only [correctedSubInterval, hj5, ↓reduceIte, Set.mem_Iio] at hxj
    have hle := gridEndpoint_strictAnti.antitone (by omega : i.1 + 1 ≤ 5)
    rw [gridEndpoint_five] at hle
    linarith [hxi.1]

/-- The union of the corrected `6` sub-intervals equals `rareSetExp = (-∞, -3)`. -/
theorem iUnion_correctedSubInterval_eq :
    (⋃ k : Fin 6, correctedSubInterval k) = rareSetExp := by
  classical
  ext x
  simp only [Set.mem_iUnion, rareSetExp, Set.mem_Iio]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hk5 : k.1 < 5
    · rw [correctedSubInterval_lt_five hk5] at hk
      have hle := gridEndpoint_strictAnti.antitone (Nat.zero_le k.1)
      rw [gridEndpoint_zero] at hle
      exact lt_of_lt_of_le hk.2 hle
    · simp only [correctedSubInterval, hk5, ↓reduceIte, Set.mem_Iio] at hk; linarith
  · intro hx
    by_cases hx9 : x < -9
    · exact ⟨5, by simp [correctedSubInterval, hx9]⟩
    · have hex : ∃ n, n < 5 ∧ gridEndpoint (n + 1) ≤ x :=
        ⟨4, by omega, by rw [gridEndpoint_five]; linarith⟩
      let m := Nat.find hex
      have hm := Nat.find_spec hex
      have hm_ub : x < gridEndpoint m := by
        cases hmeq : Nat.find hex with
        | zero => rw [show m = 0 from hmeq, gridEndpoint_zero]; exact hx
        | succ m' =>
          rw [show m = m' + 1 from hmeq]
          by_contra hnot
          exact Nat.find_min hex (by rw [hmeq]; exact Nat.lt_succ_self m') ⟨by omega, not_lt.1 hnot⟩
      refine ⟨⟨m, by omega⟩, ?_⟩
      rw [correctedSubInterval_lt_five hm.1]
      exact ⟨hm.2, hm_ub⟩

/-- Lower endpoint of the `k`-th logarithmic bin (`k : Fin 5`) in the corrected partition. -/
def subIntervalLower (k : Fin 5) : ℝ :=
  -3 * (10 : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) * deltaLog)

/-- Upper endpoint of the `k`-th logarithmic bin (`k : Fin 5`) in the corrected partition. -/
def subIntervalUpper (k : Fin 5) : ℝ :=
  -3 * (10 : ℝ) ^ ((k.1 : ℝ) * deltaLog)

/-- Length `δ_k` of the `k`-th logarithmic bin (`k : Fin 5`). -/
def subIntervalLen (k : Fin 5) : ℝ :=
  subIntervalUpper k - subIntervalLower k

private lemma correctedSubInterval_fin5 (k : Fin 5) :
    correctedSubInterval ⟨k.1, by omega⟩ = Set.Ico (subIntervalLower k) (subIntervalUpper k) := by
  simp [correctedSubInterval, k.2, subIntervalLower, subIntervalUpper]

/-- Every logarithmic bin has strictly positive length `0 < subIntervalLen k`. -/
theorem subIntervalLen_pos (k : Fin 5) : 0 < subIntervalLen k :=
  sub_pos.2 (gridEndpoint_strictAnti (Nat.lt_succ_self k.1))

/-- Continuous uniform probability law on the `k`-th corrected sub-interval (`k : Fin 5`). -/
def subIntervalLaw (k : Fin 5) : Measure ℝ :=
  volume[|correctedSubInterval ⟨k.1, by omega⟩]

/-- Definitional equation for `subIntervalLaw`. -/
theorem subIntervalLaw_def (k : Fin 5) :
    subIntervalLaw k = volume[|correctedSubInterval ⟨k.1, by omega⟩] := by
  rfl

/-- `subIntervalLaw k` is the continuous uniform distribution on `correctedSubInterval k`. -/
theorem isUniform_subIntervalLaw (k : Fin 5) :
    MeasureTheory.pdf.IsUniform id (correctedSubInterval ⟨k.1, by omega⟩)
      (subIntervalLaw k) volume :=
  MeasureTheory.pdf.IsUniform.cond

scoped instance isProbabilityMeasure_subIntervalLaw (k : Fin 5) :
    IsProbabilityMeasure (subIntervalLaw k) := by
  rw [subIntervalLaw_def, correctedSubInterval_fin5]
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Ico, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact subIntervalLen_pos k
  · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

/-- The uniform law on `correctedSubInterval k` equals the pushforward of the uniform law on
`(0, δ_k)` under `r ↦ y_k - r`, where `y_k = subIntervalUpper k` and `δ_k = subIntervalLen k`. -/
theorem subIntervalLaw_eq_map_Ioo (k : Fin 5) :
    subIntervalLaw k =
      (volume[|Set.Ioo 0 (subIntervalLen k)]).map (fun r ↦ subIntervalUpper k - r) := by
  let φ : ℝ → ℝ := fun r ↦ subIntervalUpper k - r
  have hφ_meas : Measurable φ := measurable_const.sub measurable_id
  have hφ_mp : MeasurePreserving φ volume volume := by
    rw [show φ = (fun x ↦ subIntervalUpper k + x) ∘ Neg.neg by ext r; simp [φ, sub_eq_add_neg]]
    exact (⟨measurable_const_add _, map_add_left_eq_self volume (subIntervalUpper k)⟩ :
      MeasurePreserving _ volume volume).comp ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  have hpre : φ ⁻¹' (Set.Ico (subIntervalLower k) (subIntervalUpper k)) =
      Set.Ioc 0 (subIntervalLen k) := by
    ext r; simp only [φ, Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc, subIntervalLen]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h2], by linarith [h1]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [h2], by linarith [h1]⟩⟩
  have hvol_eq : volume (Set.Ioo 0 (subIntervalLen k)) =
      volume (Set.Ico (subIntervalLower k) (subIntervalUpper k)) := by
    rw [Real.volume_Ioo, Real.volume_Ico, sub_zero, subIntervalLen]
  ext s hs
  rw [Measure.map_apply hφ_meas hs, subIntervalLaw_def, correctedSubInterval_fin5,
    ProbabilityTheory.cond_apply measurableSet_Ioo,
    ProbabilityTheory.cond_apply measurableSet_Ico, hvol_eq]
  congr 1
  rw [measure_congr (Ioo_ae_eq_Ioc.inter (EventuallyEqSet.rfl : φ ⁻¹' s =ᵐ[volume] φ ⁻¹' s)),
    ← hpre, ← Set.preimage_inter,
    ← hφ_mp.measure_preimage (measurableSet_Ico.inter hs).nullMeasurableSet]

/-- Shifted exponential branch law `-9 - r` with `r ~ Exp(1)` for the tail interval
`(-∞, -9)`. -/
def tailExponentialLaw : Measure ℝ :=
  (ProbabilityTheory.expMeasure 1).map (fun r ↦ -9 - r)

/-- Definitional equation for `tailExponentialLaw`. -/
theorem tailExponentialLaw_def :
    tailExponentialLaw = (ProbabilityTheory.expMeasure 1).map (fun r ↦ -9 - r) := by
  rfl

scoped instance isProbabilityMeasure_tailExponentialLaw :
    IsProbabilityMeasure tailExponentialLaw := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [tailExponentialLaw_def]
  infer_instance

/-- Conditional law on the `k`-th sub-interval (`k : Fin 6`) of the rare-event partition. -/
def rareBranchMeasure (k : Fin 6) : Measure ℝ :=
  if h : k.1 < 5 then subIntervalLaw ⟨k.1, h⟩ else tailExponentialLaw

scoped instance isProbabilityMeasure_rareBranchMeasure (k : Fin 6) :
    IsProbabilityMeasure (rareBranchMeasure k) := by
  unfold rareBranchMeasure
  split_ifs <;> infer_instance

/-- Each conditional branch measure `rareBranchMeasure k` assigns zero mass to the complement of
`correctedSubInterval k`. -/
theorem rareBranchMeasure_compl_subInterval (k : Fin 6) :
    rareBranchMeasure k ((correctedSubInterval k)ᶜ) = 0 := by
  by_cases hk : k.1 < 5
  · simp only [rareBranchMeasure, hk, ↓reduceDIte, subIntervalLaw_def]
    have hsub : correctedSubInterval ⟨k.1, by omega⟩ = correctedSubInterval k := rfl
    rw [hsub, ProbabilityTheory.cond_apply
      (by rw [correctedSubInterval_lt_five hk]; exact measurableSet_Ico)]
    simp
  · have hk_eq : k = 5 := by ext; omega
    subst hk_eq
    have h5 : ¬ (5 : Fin 6).1 < 5 := by decide
    have hbranch : rareBranchMeasure 5 = (ProbabilityTheory.expMeasure 1).map (fun r ↦ -9 - r) := by
      simp [rareBranchMeasure, tailExponentialLaw_def]
    have hm_sub : Measurable fun r : ℝ ↦ -9 - r := measurable_const.sub measurable_id
    rw [hbranch, Measure.map_apply hm_sub
      (by simp only [correctedSubInterval, h5, ↓reduceIte]; exact measurableSet_Iio.compl),
      show (fun r : ℝ ↦ -9 - r) ⁻¹' (correctedSubInterval 5)ᶜ = Set.Iic (0 : ℝ) by
        ext r; simp only [correctedSubInterval, h5, ↓reduceIte, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_Iio, not_lt, Set.mem_Iic]
        exact ⟨fun hr ↦ by linarith, fun hr ↦ by linarith⟩]
    have hcdf := ProbabilityTheory.cdf_expMeasure_eq zero_lt_one 0
    simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self] at hcdf
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, ENNReal.toReal_eq_zero_iff] at hcdf
    exact hcdf.resolve_right (measure_ne_top _ _)

/-- Each conditional branch measure `rareBranchMeasure k` assigns zero mass outside
`rareSetExp = (-∞, -3)`. -/
theorem rareBranchMeasure_compl_rareSetExp (k : Fin 6) :
    rareBranchMeasure k (rareSetExpᶜ) = 0 :=
  measure_mono_null (Set.compl_subset_compl.2 (by
    rw [← iUnion_correctedSubInterval_eq]; exact Set.subset_iUnion correctedSubInterval k))
    (rareBranchMeasure_compl_subInterval k)

/-- Rare-change sampling mixture distribution given estimated interval probabilities
`pHat : Fin 6 → ℝ`. -/
def rareChangeLaw (pHat : Fin 6 → ℝ) : Measure ℝ :=
  Measure.sum fun k : Fin 6 ↦ ENNReal.ofReal (pHat k / ∑ j : Fin 6, pHat j) • rareBranchMeasure k

/-- Definitional equation for `rareChangeLaw`. -/
theorem rareChangeLaw_def (pHat : Fin 6 → ℝ) :
    rareChangeLaw pHat =
      Measure.sum fun k : Fin 6 ↦
        ENNReal.ofReal (pHat k / ∑ j : Fin 6, pHat j) • rareBranchMeasure k := by rfl

/-- For nonnegative weights `pHat` with strictly positive total mass, `rareChangeLaw pHat` is a
probability measure. -/
theorem isProbabilityMeasure_rareChangeLaw (pHat : Fin 6 → ℝ) (hp_nonneg : ∀ k, 0 ≤ pHat k)
    (hp_pos : 0 < ∑ k, pHat k) : IsProbabilityMeasure (rareChangeLaw pHat) := by
  refine ⟨?_⟩
  rw [rareChangeLaw_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg (hp_nonneg k) hp_pos.le),
    ← Finset.sum_div, div_self hp_pos.ne', ENNReal.ofReal_one]

/-- `rareChangeLaw pHat` is supported strictly inside `rareSetExp = (-∞, -3)`. -/
theorem rareChangeLaw_compl_rareSetExp (pHat : Fin 6 → ℝ) :
    rareChangeLaw pHat (rareSetExpᶜ) = 0 := by
  rw [rareChangeLaw_def, Measure.sum_apply _ measurableSet_rareSetExp.compl, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, rareBranchMeasure_compl_rareSetExp,
    mul_zero, Finset.sum_const_zero]

end RareEventPartition

/-! ### Section 4: Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Fair Bernoulli probability measure on `Bool` used as a concrete regenerative witness. -/
def fvWitnessMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

scoped instance isProbabilityMeasure_fvWitnessMeasure :
    IsProbabilityMeasure fvWitnessMeasure :=
  ⟨by simp [fvWitnessMeasure, ← two_mul, ENNReal.mul_inv_cancel]⟩

/-- Stationary two-state alternating process with period `2` on `(Bool, fvWitnessMeasure)`. -/
def witnessProcess (t : ℝ≥0) (ω : Bool) : Bool :=
  if ⌊(t : ℝ)⌋₊ % 2 = 0 then ω else !ω

private lemma measurable_witnessProcess :
    Measurable (Function.uncurry witnessProcess) :=
  Measurable.ite (((measurable_of_countable (fun n : ℕ ↦ n % 2)).comp
    (measurable_coe_nnreal_real.comp measurable_fst).nat_floor) (measurableSet_singleton 0))
    measurable_snd (measurable_from_top.comp measurable_snd)

private lemma witness_marginal (t : ℝ≥0) :
    fvWitnessMeasure.real {ω | witnessProcess t ω ∈ ({true} : Set Bool)} = 1 / 2 := by
  have hset : {ω : Bool | witnessProcess t ω ∈ ({true} : Set Bool)} =
      {decide (⌊(t : ℝ)⌋₊ % 2 = 0)} := by
    ext ω; unfold witnessProcess; split_ifs with h <;> cases ω <;> simp [h]
  rw [hset, Measure.real_def, fvWitnessMeasure]
  cases decide (⌊(t : ℝ)⌋₊ % 2 = 0) <;> simp [ENNReal.toReal_inv]

private lemma witness_unit_interval_integral (m : ℕ) (ω : Bool) :
    ∫ s in (m : ℝ)..((m : ℝ) + 1),
      ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) (witnessProcess (Real.toNNReal s) ω) =
      if (if m % 2 = 0 then ω else !ω) = true then 1 else 0 := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn
      (fun s ↦ ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) (witnessProcess (Real.toNNReal s) ω))
      (fun _ ↦ if (if m % 2 = 0 then ω else !ω) = true then (1 : ℝ) else 0)
      (Set.Ioo (m : ℝ) ((m : ℝ) + 1)) := by
    intro s hs
    have hsnn : 0 ≤ s := le_trans (Nat.cast_nonneg m) hs.1.le
    have hfl : ⌊s⌋₊ = m :=
      (Nat.floor_eq_iff hsnn).2 ⟨hs.1.le, by simpa [Nat.cast_add, Nat.cast_one] using hs.2⟩
    simp only [witnessProcess, Real.coe_toNNReal s hsnn, hfl, Set.indicator, Set.mem_singleton_iff]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Real.volume_real_Ioo,
    show ((m : ℝ) + 1 - m) = 1 by ring]
  simp

private lemma witness_cycleOccupation (k : ℕ) (ω : Bool) :
    cycleOccupation witnessProcess ({true} : Set Bool) (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) k ω =
      1 := by
  have h2k : (TauCeti.Probability.arrival (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) k ω : ℝ) =
      (2 * k : ℝ) := by simp [TauCeti.Probability.arrival_def]; ring
  have h2k1 : (TauCeti.Probability.arrival (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) (k + 1) ω : ℝ) =
      (2 * k + 2 : ℝ) := by simp [TauCeti.Probability.arrival_def]; ring
  rw [cycleOccupation_def, h2k, h2k1]
  have hint_full : IntervalIntegrable
      (fun s ↦ ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ))
        (witnessProcess (Real.toNNReal s) ω)) volume (2 * k : ℝ) (2 * k + 2 : ℝ) :=
    (intervalIntegrable_indicator_of_measurable
      (measurable_witnessProcess.comp (measurable_real_toNNReal.prodMk measurable_const))
      (measurableSet_singleton true) (2 * k + 2 : ℝ)).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith))
        (Set.mem_uIcc_of_le (by positivity) le_rfl))
  have h1 := witness_unit_interval_integral (2 * k) ω
  have h2 := witness_unit_interval_integral (2 * k + 1) ω
  have hmod1 : (2 * k) % 2 = 0 := by omega
  have hmod2 : (2 * k + 1) % 2 = 1 := by omega
  simp only [hmod1, hmod2, ↓reduceIte, show (1 : ℕ) = 0 ↔ False by decide] at h1 h2
  push_cast at h1 h2
  have hb : (2 * k + 1 : ℝ) ∈ Set.uIcc (2 * k : ℝ) (2 * k + 2 : ℝ) :=
    Set.mem_uIcc_of_le (by linarith) (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (b := (2 * k + 1 : ℝ))
    (hint_full.mono_set (Set.uIcc_subset_uIcc_left hb))
    (hint_full.mono_set (Set.uIcc_subset_uIcc_right hb))
  have h2' : ∫ s in (2 * k + 1 : ℝ)..(2 * k + 2 : ℝ),
      ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) (witnessProcess (Real.toNNReal s) ω) =
      if (!ω) = true then 1 else 0 := by
    simpa only [add_assoc, one_add_one_eq_two] using h2
  rw [← hsplit, h1, h2']
  cases ω <;> simp

private lemma iIndepFun_const_witness {β : Type*} [MeasurableSpace β] (c : β) :
    iIndepFun (fun (_ : ℕ) (_ : Bool) ↦ c) fvWitnessMeasure := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s _
  by_cases hmem : ∀ i ∈ S, c ∈ s i
  · have hpre : ∀ i ∈ S, (fun _ : Bool ↦ c) ⁻¹' (s i) = Set.univ := fun i hi ↦ by
      ext ω; simp [hmem i hi]
    rw [show (⋂ i ∈ S, (fun _ : Bool ↦ c) ⁻¹' (s i)) = Set.univ by ext ω; simpa using hmem,
      measure_univ, Finset.prod_eq_one fun i hi ↦ by rw [hpre i hi, measure_univ]]
  · push Not at hmem
    obtain ⟨i₀, hi₀, hc⟩ := hmem
    have hpre0 : (fun _ : Bool ↦ c) ⁻¹' (s i₀) = ∅ := by ext ω; simp [hc]
    have hlhs : (⋂ i ∈ S, (fun _ : Bool ↦ c) ⁻¹' (s i)) = ∅ :=
      Set.subset_empty_iff.1 ((Set.biInter_subset_of_mem hi₀).trans hpre0.subset)
    rw [hlhs, measure_empty, eq_comm, Finset.prod_eq_zero hi₀ (by rw [hpre0, measure_empty])]

/-- Non-vacuity witness for the regenerative stationary probability identity on a nontrivial
two-state stationary process with constant cycle length `2` and stationary probability `1 / 2`. -/
theorem witness_occupationTime_stationaryProb :
    (1 / 2 : ℝ) =
      (∫ ω, cycleOccupation witnessProcess ({true} : Set Bool)
          (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) 0 ω ∂fvWitnessMeasure) /
        (∫ _ω, ((2 : ℝ≥0) : ℝ) ∂fvWitnessMeasure) := by
  have hindep : iIndepFun (fun k ω ↦
      ((2 : ℝ≥0), cycleOccupation witnessProcess ({true} : Set Bool)
        (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) k ω)) fvWitnessMeasure := by
    simp_rw [show ∀ k ω, ((2 : ℝ≥0), cycleOccupation witnessProcess ({true} : Set Bool)
        (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) k ω) = ((2 : ℝ≥0), (1 : ℝ)) from
      fun k ω ↦ by rw [witness_cycleOccupation k ω]]
    exact iIndepFun_const_witness _
  have hidR : ∀ n : ℕ, IdentDistrib
      (cycleOccupation witnessProcess ({true} : Set Bool) (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) n)
      (cycleOccupation witnessProcess ({true} : Set Bool) (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) 0)
      fvWitnessMeasure fvWitnessMeasure := fun n ↦ by
    rw [show cycleOccupation witnessProcess ({true} : Set Bool)
        (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) n =
      cycleOccupation witnessProcess ({true} : Set Bool) (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ≥0)) 0 by
      ext ω; rw [witness_cycleOccupation n ω, witness_cycleOccupation 0 ω]]
    exact IdentDistrib.refl (measurable_cycleOccupation measurable_witnessProcess
      (measurableSet_singleton true) (fun _ ↦ measurable_const) 0).aemeasurable
  exact stationaryProb_eq_expectedCycleOccupation_div_of_stationary_marginal
    measurable_witnessProcess (measurableSet_singleton true) (fun _ ↦ measurable_const)
    hindep (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable) hidR
    (by simp [show (2 : ℝ≥0) ≠ 0 by norm_num]) (integrable_const _) witness_marginal

/-- Two-point proposal measure on `ℝ` placing equal mass `1 / 2` on `-1 ∈ absorptionSetExp`
(triggering absorption and restart) and `-5 ∉ absorptionSetExp` (surviving). -/
def fvWitnessProposalMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-5 : ℝ)

/-- Definitional equation for `fvWitnessProposalMeasure`. -/
theorem fvWitnessProposalMeasure_def :
    fvWitnessProposalMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-5 : ℝ) := by
  rfl

scoped instance isProbabilityMeasure_fvWitnessProposalMeasure :
    IsProbabilityMeasure fvWitnessProposalMeasure :=
  ⟨by simp [fvWitnessProposalMeasure, ← two_mul, ENNReal.mul_inv_cancel]⟩

/-- Non-vacuity witness for the asynchronous discrete-time Fleming-Viot particle system with `2`
particles (`N = 1`), starting configuration `x = fun _ ↦ -4`, absorption set
`absorptionSetExp = [-2, +∞)`, and two-point proposal law `1/2 δ_{-1} + 1/2 δ_{-5}`: all particles
survive a.s., the all-surviving event has probability `1`, and nontrivial restart puts strictly
positive probability on returning to `x`. -/
theorem witness_fvStepKernel_surviving :
    let K := Kernel.const ℝ fvWitnessProposalMeasure
    let x : Fin 2 → ℝ := fun _ ↦ (-4 : ℝ)
    (∀ᵐ z ∂fvStepKernel K absorptionSetExp measurableSet_absorptionSetExp 1 x,
      ∀ i, z i ∉ absorptionSetExp) ∧
      fvStepKernel K absorptionSetExp measurableSet_absorptionSetExp 1 x
        {z | ∀ i, z i ∉ absorptionSetExp} = 1 ∧
      0 < fvStepKernel K absorptionSetExp measurableSet_absorptionSetExp 1 x {x} := by
  let K := Kernel.const ℝ fvWitnessProposalMeasure
  let x : Fin 2 → ℝ := fun _ ↦ (-4 : ℝ)
  have hx : ∀ j : Fin 2, x j ∉ absorptionSetExp := fun j ↦ by
    simp only [x, absorptionSetExp, Set.mem_Ici]; norm_num
  refine ⟨fvStepKernel_surviving_ae K measurableSet_absorptionSetExp 1 le_rfl hx,
    prob_all_surviving_eq_one_fvStepKernel K measurableSet_absorptionSetExp 1 le_rfl hx, ?_⟩
  have hsingle0 :
      fvSingleStepKernel K absorptionSetExp measurableSet_absorptionSetExp 1 0 x {x} = 1 / 2 := by
    rw [fvSingleStepKernel_apply_of_all_surviving K measurableSet_absorptionSetExp 1 0 le_rfl hx
      (measurableSet_singleton x)]
    have hK_surv :
        K (x 0) {y | y ∉ absorptionSetExp ∧ Function.update x 0 y ∈ ({x} : Set _)} = 0 := by
      refine measure_mono_null (t := ({-1, -5} : Set ℝ)ᶜ) (fun y hy ↦ ?_) (by
        rw [show K (x 0) = fvWitnessProposalMeasure from rfl, fvWitnessProposalMeasure_def]; simp)
      rintro (rfl | rfl)
      · exact hy.1 (by simp [absorptionSetExp])
      · have h0 := congrFun hy.2 0; simp only [x, Function.update_self] at h0; norm_num at h0
    have hK_abs : K (x 0) absorptionSetExp = 1 / 2 := by
      have h1 : (-1 : ℝ) ∈ absorptionSetExp := by simp [absorptionSetExp]
      have h5 : (-5 : ℝ) ∉ absorptionSetExp := by simp [absorptionSetExp]; norm_num
      simp [K, fvWitnessProposalMeasure, h1, h5]
    have hupd : Function.update x 0 (x 1) = x := by ext j; fin_cases j <;> simp [x]
    rw [hK_surv, zero_add, hK_abs, show Finset.univ.erase (0 : Fin 2) = {1} by decide]
    simp [hupd]
  rw [fvStepKernel_apply, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Nat.cast_one]
  have hterm0 : ((1 + 1 : ℝ≥0∞))⁻¹ * (1 / 2 : ℝ≥0∞) ≤
      ∑ i : Fin 2, ((1 + 1 : ℝ≥0∞))⁻¹ *
        fvSingleStepKernel K absorptionSetExp measurableSet_absorptionSetExp 1 i x {x} :=
    le_trans (by rw [hsingle0])
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin 2)))
  exact lt_of_lt_of_le (by norm_num) hterm0

/-- Non-vacuity witness for the rare-change sampling law with uniform interval weights on
`Fin 6`. -/
theorem witness_rareChangeLaw_uniform :
    IsProbabilityMeasure (rareChangeLaw (fun _ : Fin 6 ↦ (1 : ℝ))) ∧
      rareChangeLaw (fun _ : Fin 6 ↦ (1 : ℝ)) (rareSetExpᶜ) = 0 :=
  ⟨isProbabilityMeasure_rareChangeLaw _ (fun _ ↦ zero_le_one) (by norm_num),
    rareChangeLaw_compl_rareSetExp _⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_04734
