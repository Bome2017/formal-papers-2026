module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.RegenerativeKac
public import Papers.arxiv_2607_12369.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Genuine-Carrier Counterexamples for Orlicz Scales and Regenerative DKW Tail Constants

Constructs concrete counterexamples on canonical probability, Markov-kernel, and empirical-process
carriers under standard Lean axioms, documenting the first two statement adjustments recorded in
`Papers/arxiv_2607_12369/README.md` for `arXiv:2607.12369v1` (with multi-change-point consistency
and mixed-integer optimization counterexamples in
`Papers/arxiv_2607_12369/CounterexamplesConsistency.lean`):

1. **Orlicz `ψ₁` norm without `- 1` and initial hitting-time `min` scale** (`preprint.tex:176,
   361–368, 1547`): `counterexample_orlicz_without_sub_one_empty`,
   `counterexample_regenCycle_orlicz_without_sub_one_empty`, and
   `counterexample_min_rho_o_unbounded_initial`.
2. **Single-constant impossibility in the regenerative and i.i.d. DKW tail bounds**
   (`preprint.tex:382, 393`, `\eqref{eq:talagrandscaled-conc}`):
   `counterexample_single_constant_dkw` and `counterexample_single_constant_dkw_iid`.

## Main declarations

- `intervalUniform`, `isProbabilityMeasure_intervalUniform`, `intervalUniform_Icc_unit`,
  `intervalUniform_Icc_of_subset`, `cdf_intervalUniform`, `continuous_cdf_intervalUniform`,
  `integral_halfIntervalInd_intervalUniform`: continuous uniform probability measures on `[a, b]`
  and their exact CDF and half-interval expectation formulas.
- `counterexample_orlicz_without_sub_one_empty`,
  `counterexample_regenCycle_orlicz_without_sub_one_empty`, `delayedEntryKernel`,
  `instIsMarkovKernelDelayedEntryKernel`, `counterexample_min_rho_o_unbounded_initial`: Orlicz `ψ₁`
  modular-set emptiness without `- 1` and unbounded initial hitting-time `ψ₁` norm at fixed
  post-regeneration `min` scale.
- `unitUniformMeasure`, `instIsProbabilityMeasureUnitUniform`, `counterexample_single_constant_dkw`,
  `counterexample_single_constant_dkw_iid`: lazy-redraw Markov chain and i.i.d. uniform sequence on
  `[0, 1]` refuting a single-constant prefactor/exponent pair in `\eqref{eq:talagrandscaled-conc}`.

## Source correspondence

- `preprint.tex` (`arXiv:2607.12369v1`):
  - Section 2 & Section 4.1 (`lines 176, 361–368, 1547`, `\eqref{def_rho_o}`):
    `counterexample_orlicz_without_sub_one_empty`,
    `counterexample_regenCycle_orlicz_without_sub_one_empty`,
    `counterexample_min_rho_o_unbounded_initial`.
  - Section 4.1 (`\label{prop:talagrand-scaled}`,
    `\eqref{eq:talagrandscaled-conc}`): `counterexample_single_constant_dkw`,
    `counterexample_single_constant_dkw_iid`.

## Formalization notes

Provides the compiling counterexamples for the Orlicz `ψ₁` / `ρ_o` scale and regenerative DKW
single-constant statement adjustments in `Papers/arxiv_2607_12369/README.md` (`arXiv:2607.12369v1`);
see `Papers/arxiv_2607_12369/CounterexamplesConsistency.lean` for the remaining consistency and
optimization counterexamples.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Shared Interval-Uniform Measures and Markov Trajectory Helpers -/

section SharedHelpers

/-- Continuous uniform measure `(b - a)⁻¹ • volume.restrict (Set.Icc a b)` on `[a, b] ⊆ ℝ`. -/
def intervalUniform (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b - a)⁻¹) • volume.restrict (Set.Icc a b)

lemma intervalUniform_def (a b : ℝ) :
    intervalUniform a b = ENNReal.ofReal ((b - a)⁻¹) • volume.restrict (Set.Icc a b) :=
  rfl

/-- For `a < b`, `intervalUniform a b` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_intervalUniform {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (intervalUniform a b) := by
  refine ⟨?_⟩
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [intervalUniform_def, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one]

/-- When `0 ≤ a < b ≤ 1`, `intervalUniform a b` assigns mass `1` to `Set.Icc 0 1`. -/
theorem intervalUniform_Icc_unit {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    intervalUniform a b (Set.Icc (0 : ℝ) 1) = 1 := by
  have hprob := isProbabilityMeasure_intervalUniform hab
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha hb
  rw [intervalUniform_def, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub]
  simpa [intervalUniform_def, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] using
    hprob.measure_univ

/-- Exact mass of a subinterval `Set.Icc c d ⊆ Set.Icc a b` under `intervalUniform a b`. -/
theorem intervalUniform_Icc_of_subset {a b c d : ℝ} (hab : a < b)
    (hsub : Set.Icc c d ⊆ Set.Icc a b) :
    intervalUniform a b (Set.Icc c d) = ENNReal.ofReal ((d - c) / (b - a)) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [intervalUniform_def, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_self_of_subset_left hsub, Real.volume_Icc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div]

/-- Closed-form piecewise-linear cumulative distribution function of `intervalUniform a b`. -/
theorem cdf_intervalUniform {a b : ℝ} (hab : a < b) (u : ℝ) :
    cdf (intervalUniform a b) u = min 1 (max 0 ((u - a) / (b - a))) := by
  have _ : IsProbabilityMeasure (intervalUniform a b) := isProbabilityMeasure_intervalUniform hab
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [cdf_eq_real, measureReal_def, intervalUniform_def, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge u a with hua | hau
  · have hemp : Set.Iic u ∩ Set.Icc a b = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    have hneg : (u - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    rw [hemp, measure_empty, mul_zero, ENNReal.toReal_zero, max_eq_left hneg, min_eq_right]
    norm_num
  · rcases le_or_gt u b with hub | hbu
    · have heq : Set.Iic u ∩ Set.Icc a b = Set.Icc a u := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hub⟩⟩
      have h0 : 0 ≤ (u - a) / (b - a) := div_nonneg (by linarith) hpos.le
      have h1 : (u - a) / (b - a) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      rw [heq, Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div,
        ENNReal.toReal_ofReal h0, max_eq_right h0, min_eq_right h1]
    · have heq : Set.Iic u ∩ Set.Icc a b = Set.Icc a b :=
        Set.inter_eq_self_of_subset_right fun x hx ↦ hx.2.trans hbu.le
      have h1 : 1 ≤ (u - a) / (b - a) := (one_le_div hpos).mpr (by linarith)
      rw [heq, Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, ENNReal.toReal_one,
        max_eq_right (zero_le_one.trans h1), min_eq_left h1]

/-- For `a < b`, the cumulative distribution function `cdf (intervalUniform a b)` is continuous. -/
theorem continuous_cdf_intervalUniform {a b : ℝ} (hab : a < b) :
    Continuous (cdf (intervalUniform a b)) := by
  have hfn : (cdf (intervalUniform a b) : ℝ → ℝ) =
      fun u ↦ min 1 (max 0 ((u - a) / (b - a))) :=
    funext (cdf_intervalUniform hab)
  rw [hfn]
  exact continuous_const.min
    (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

/-- Expectation of `halfIntervalInd t` under `intervalUniform a b` agrees with its CDF at `t`. -/
theorem integral_halfIntervalInd_intervalUniform {a b : ℝ} (hab : a < b) (t : ℝ) :
    ∫ y, halfIntervalInd t y ∂intervalUniform a b = cdf (intervalUniform a b) t := by
  have _ : IsProbabilityMeasure (intervalUniform a b) := isProbabilityMeasure_intervalUniform hab
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [halfIntervalInd_def, integral_indicator_one measurableSet_Iio, cdf_intervalUniform hab,
    measureReal_def, intervalUniform_def, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iio]
  rcases le_or_gt t a with hta | hat
  · have hemp : Set.Iio t ∩ Set.Icc a b = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    have hneg : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    rw [hemp, measure_empty, mul_zero, ENNReal.toReal_zero, max_eq_left hneg, min_eq_right]
    norm_num
  · rcases le_or_gt t b with htb | hbt
    · have heq : Set.Iio t ∩ Set.Icc a b = Set.Ico a t := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans htb⟩⟩
      have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith) hpos.le
      have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      rw [heq, Real.volume_Ico, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div,
        ENNReal.toReal_ofReal h0, max_eq_right h0, min_eq_right h1]
    · have heq : Set.Iio t ∩ Set.Icc a b = Set.Icc a b :=
        Set.inter_eq_self_of_subset_right fun x hx ↦ lt_of_le_of_lt hx.2 hbt
      have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div hpos).mpr (by linarith)
      rw [heq, Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, ENNReal.toReal_one,
        max_eq_right (zero_le_one.trans h1), min_eq_left h1]

private lemma one_sub_mul_le_pow_of_le_one {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ (m + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
    push_cast
    nlinarith

private lemma measurableSet_forall_mem_piLE {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) (k : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) k] {ω : ℕ → α | ∀ i ≤ k, ω i ∈ S} := by
  have heq : {ω : ℕ → α | ∀ i ≤ k, ω i ∈ S} =
      ⋂ j : Fin (k + 1), (fun ω : ℕ → α ↦ ω j.1) ⁻¹' S := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h j ↦ h j.1 (Nat.lt_succ_iff.mp j.2),
      fun h i hi ↦ h ⟨i, Nat.lt_succ_iff.mpr hi⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ Filtration.mono _ (Nat.lt_succ_iff.mp j.2) _
    (hS.preimage (Filtration.adapted_piLE (X := fun _ : ℕ ↦ α) j.1))

private lemma regenCycleReal_of_splitRegenTime_eq_nat {S : Type*} {ω : ℕ → S × Bool} {m : ℕ}
    (hm : splitRegenTime ω = (m : WithTop ℕ)) :
    regenCycleReal ω = (m : ℝ) := by
  rw [regenCycleReal_def, hm]
  change (ENat.toENNReal (m : ℕ∞)).toReal = (m : ℝ)
  rw [ENat.toENNReal_coe, ENNReal.toReal_natCast]

private lemma measurable_regenCycleReal {S : Type*} [MeasurableSpace S] :
    Measurable (regenCycleReal (E := S)) := by
  change Measurable fun ω : ℕ → S × Bool ↦ (ENat.toENNReal (splitRegenTime ω)).toReal
  exact ENNReal.measurable_toReal.comp ((measurable_of_countable _).comp measurable_splitRegenTime)

private lemma markovChainLaw_forall_mem_ge {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ] {S : Set α}
    (hS : MeasurableSet S) {q : ℝ} (hq : ∀ x ∈ S, ENNReal.ofReal q ≤ κ x S) (k : ℕ) :
    ν S * (ENNReal.ofReal q) ^ k ≤ markovChainLaw ν κ {ω | ∀ i ≤ k, ω i ∈ S} := by
  induction k with
  | zero =>
    have heq : {ω : ℕ → α | ∀ i ≤ 0, ω i ∈ S} = (fun ω : ℕ → α ↦ ω 0) ⁻¹' S := by
      ext ω; simp
    rw [pow_zero, mul_one, heq, ← Measure.map_apply (measurable_pi_apply 0) hS,
      markovChainLaw_map_eval_zero]
  | succ k ih =>
    have heq : {ω : ℕ → α | ∀ i ≤ k + 1, ω i ∈ S} =
        {ω : ℕ → α | ∀ i ≤ k, ω i ∈ S} ∩ (fun ω : ℕ → α ↦ ω (k + 1)) ⁻¹' S := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (k + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ i hi ↦ by rcases Nat.of_le_succ hi with hik | rfl; exacts [h1 i hik, h2]⟩
    have hB := measurableSet_forall_mem_piLE hS k
    have hBM : MeasurableSet {ω : ℕ → α | ∀ i ≤ k, ω i ∈ S} := Filtration.le _ k _ hB
    rw [heq, Measure.markovChainLaw_inter_preimage_eval_succ ν κ k hB hS]
    calc ν S * (ENNReal.ofReal q) ^ (k + 1)
        = (ν S * (ENNReal.ofReal q) ^ k) * ENNReal.ofReal q := by rw [pow_succ, mul_assoc]
      _ ≤ markovChainLaw ν κ {ω | ∀ i ≤ k, ω i ∈ S} * ENNReal.ofReal q :=
          mul_le_mul_left ih _
      _ = ∫⁻ _ in {ω | ∀ i ≤ k, ω i ∈ S}, ENNReal.ofReal q ∂markovChainLaw ν κ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in {ω | ∀ i ≤ k, ω i ∈ S}, κ (ω k) S ∂markovChainLaw ν κ :=
          setLIntegral_mono' hBM fun ω hω ↦ hq (ω k) (hω k le_rfl)

private lemma markovChainLaw_forall_mem_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ] {S : Set α}
    (hS : MeasurableSet S) {q : ℝ} (hq : ∀ x ∈ S, κ x S ≤ ENNReal.ofReal q) (k : ℕ) :
    markovChainLaw ν κ {ω | ∀ i ≤ k, ω i ∈ S} ≤ ν S * (ENNReal.ofReal q) ^ k := by
  induction k with
  | zero =>
    have heq : {ω : ℕ → α | ∀ i ≤ 0, ω i ∈ S} = (fun ω : ℕ → α ↦ ω 0) ⁻¹' S := by
      ext ω; simp
    rw [pow_zero, mul_one, heq, ← Measure.map_apply (measurable_pi_apply 0) hS,
      markovChainLaw_map_eval_zero]
  | succ k ih =>
    have heq : {ω : ℕ → α | ∀ i ≤ k + 1, ω i ∈ S} =
        {ω : ℕ → α | ∀ i ≤ k, ω i ∈ S} ∩ (fun ω : ℕ → α ↦ ω (k + 1)) ⁻¹' S := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (k + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ i hi ↦ by rcases Nat.of_le_succ hi with hik | rfl; exacts [h1 i hik, h2]⟩
    have hB := measurableSet_forall_mem_piLE hS k
    have hBM : MeasurableSet {ω : ℕ → α | ∀ i ≤ k, ω i ∈ S} := Filtration.le _ k _ hB
    rw [heq, Measure.markovChainLaw_inter_preimage_eval_succ ν κ k hB hS]
    calc ∫⁻ ω in {ω | ∀ i ≤ k, ω i ∈ S}, κ (ω k) S ∂markovChainLaw ν κ
        ≤ ∫⁻ _ in {ω | ∀ i ≤ k, ω i ∈ S}, ENNReal.ofReal q ∂markovChainLaw ν κ :=
          setLIntegral_mono' hBM fun ω hω ↦ hq (ω k) (hω k le_rfl)
      _ = markovChainLaw ν κ {ω | ∀ i ≤ k, ω i ∈ S} * ENNReal.ofReal q := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ (ν S * (ENNReal.ofReal q) ^ k) * ENNReal.ofReal q := mul_le_mul_left ih _
      _ = ν S * (ENNReal.ofReal q) ^ (k + 1) := by rw [pow_succ, mul_assoc]

private lemma splitRegenTime_ne_top_ae_of_geom {S : Type*} [MeasurableSpace S]
    {P : Measure (ℕ → S × Bool)} [IsProbabilityMeasure P] {r : ℝ} (hr1 : r < 1)
    (hgeom : ∀ k : ℕ, P {ω | ∀ i ≤ k, (ω i).2 = false} ≤ (ENNReal.ofReal r) ^ k) :
    P {ω | splitRegenTime ω ≠ ⊤} = 1 := by
  have hsub (k : ℕ) : {ω : ℕ → S × Bool | splitRegenTime ω = ⊤} ⊆
      {ω | ∀ i ≤ k, (ω i).2 = false} := by
    intro ω htop i _
    by_contra hnf
    have ht : (ω i).2 = true := Bool.eq_true_of_not_eq_false hnf
    have hle : hittingAfter (fun n (w : ℕ → S × Bool) ↦ (w n).2) {true} 0 ω ≤ i :=
      hittingAfter_le_iff.mpr ⟨i, ⟨Nat.zero_le i, le_rfl⟩, ht⟩
    rw [Set.mem_ofPred_eq, splitRegenTime_def] at htop
    exact (WithTop.add_ne_top.mpr ⟨ne_top_of_le_ne_top WithTop.coe_ne_top hle,
      WithTop.one_ne_top⟩) htop
  have hzero : P {ω | splitRegenTime ω = ⊤} = 0 := by
    refine le_antisymm ?_ zero_le
    exact ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hr1))
      fun k ↦ (measure_mono (μ := P) (hsub k)).trans (hgeom k)
  have hm : MeasurableSet {ω : ℕ → S × Bool | splitRegenTime ω = ⊤} :=
    (measurableSet_singleton ⊤).preimage measurable_splitRegenTime
  exact (prob_compl_eq_one_iff hm).mpr hzero

private lemma integrable_exp_regenCycleReal_of_geom {S : Type*} [MeasurableSpace S]
    {P : Measure (ℕ → S × Bool)} [IsProbabilityMeasure P] {r lam : ℝ}
    (hlam : 0 < lam) (hprod : Real.exp lam * r < 1)
    (hgeom : ∀ k : ℕ, P {ω | ∀ i ≤ k, (ω i).2 = false} ≤ (ENNReal.ofReal r) ^ k) :
    Integrable (fun ω ↦ Real.exp (lam * regenCycleReal ω)) P := by
  have hm_regen : Measurable (regenCycleReal (E := S)) := measurable_regenCycleReal
  refine ⟨(Real.continuous_exp.measurable.comp
    (measurable_const.mul hm_regen)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  have hS_m (m : ℕ) : MeasurableSet {ω : ℕ → S × Bool | ∀ i ≤ m, (ω i).2 = false} :=
    Filtration.le _ m _ (measurableSet_forall_mem_piLE
      ((measurableSet_singleton false).preimage measurable_snd) m)
  let term : ℕ → (ℕ → S × Bool) → ℝ≥0∞ := fun m ↦
    {ω | ∀ i ≤ m, (ω i).2 = false}.indicator
      (fun _ ↦ ENNReal.ofReal (Real.exp (lam * ((m + 2 : ℕ) : ℝ))))
  have hpt (ω : ℕ → S × Bool) :
      ENNReal.ofReal (Real.exp (lam * regenCycleReal ω)) ≤
        ENNReal.ofReal (Real.exp lam) + ∑' m : ℕ, term m ω := by
    cases h_eq : hittingAfter (fun n (w : ℕ → S × Bool) ↦ (w n).2) {true} 0 ω
        using WithTop.recTopCoe with
    | top =>
      have hexp : Real.exp 0 ≤ Real.exp lam := Real.exp_le_exp.mpr hlam.le
      have htop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := rfl
      rw [regenCycleReal_def, splitRegenTime_def, h_eq]
      simp only [WithTop.top_add, htop, ENNReal.toReal_top, mul_zero]
      exact (ENNReal.ofReal_le_ofReal hexp).trans le_self_add
    | coe d =>
      cases d with
      | zero =>
        have h1 : splitRegenTime ω = ((1 : ℕ) : WithTop ℕ) := by
          rw [splitRegenTime_def, h_eq]; rfl
        rw [regenCycleReal_of_splitRegenTime_eq_nat h1, Nat.cast_one, mul_one]
        exact le_self_add
      | succ m =>
        have hmem : ω ∈ {w : ℕ → S × Bool | ∀ i ≤ m, (w i).2 = false} := by
          intro i hi
          by_contra hnf
          have ht : (ω i).2 = true := Bool.eq_true_of_not_eq_false hnf
          have hle : hittingAfter (fun n (w : ℕ → S × Bool) ↦ (w n).2) {true} 0 ω ≤
              (i : WithTop ℕ) :=
            hittingAfter_le_iff.mpr ⟨i, ⟨Nat.zero_le i, le_rfl⟩, ht⟩
          rw [h_eq] at hle
          exact not_lt_of_ge hle (WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hi))
        have hm2 : splitRegenTime ω = ((m + 2 : ℕ) : WithTop ℕ) := by
          rw [splitRegenTime_def, h_eq]; rfl
        rw [regenCycleReal_of_splitRegenTime_eq_nat hm2]
        refine le_trans ?_ le_add_self
        have hterm : term m ω = ENNReal.ofReal (Real.exp (lam * ((m + 2 : ℕ) : ℝ))) :=
          Set.indicator_of_mem hmem _
        rw [← hterm]
        exact le_tsum (fun n ↦ term n ω) m
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun m ↦ (measurable_const.indicator (hS_m m)).aemeasurable]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
  have hterm_le (m : ℕ) :
      ∫⁻ ω, term m ω ∂P ≤
        ENNReal.ofReal (Real.exp (2 * lam)) * (ENNReal.ofReal (Real.exp lam * r)) ^ m := by
    rw [lintegral_indicator (hS_m m), setLIntegral_const]
    refine (mul_le_mul_right (hgeom m) _).trans ?_
    have hexp_eq : Real.exp (lam * ((m + 2 : ℕ) : ℝ)) =
        Real.exp (2 * lam) * (Real.exp lam) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hexp_eq, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_pow (Real.exp_nonneg _), ← mul_pow,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine lt_of_le_of_lt (tsum_le_tsum hterm_le) ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hprod))

private lemma bddAbove_halfIntervalDiscrepancy_range {n : ℕ} (hn : 1 ≤ n) (Y : ℕ → ℝ)
    (π : Measure ℝ) [IsProbabilityMeasure π] :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
      |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, halfIntervalInd (t : ℝ) (Y i)) -
        ∫ y, halfIntervalInd (t : ℝ) y ∂π|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, halfIntervalInd (t : ℝ) (Y i)| ≤ 1 := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, halfIntervalInd (t : ℝ) (Y i) :=
      Finset.sum_nonneg fun i _ ↦ by rw [halfIntervalInd_apply]; split_ifs <;> norm_num
    have hsum_le : ∑ i ∈ Finset.range n, halfIntervalInd (t : ℝ) (Y i) ≤ (n : ℝ) := by
      calc ∑ i ∈ Finset.range n, halfIntervalInd (t : ℝ) (Y i)
          ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by rw [halfIntervalInd_apply]; split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nonneg)]
    exact (inv_mul_le_iff₀ hn_pos).mpr (by linarith)
  have h2 : |∫ y, halfIntervalInd (t : ℝ) y ∂π| ≤ 1 := by
    rw [halfIntervalInd_def, integral_indicator_one measurableSet_Iio,
      abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  exact (abs_sub _ _).trans (by linarith)

end SharedHelpers

/-! ### 1. Counterexample E1: Orlicz `ψ₁` Norm Without `- 1` and Delayed Initial Regeneration -/

section CounterexampleE1

/-- **Counterexample E1a** (`preprint.tex:176, 361–368`): on any probability space `(Ω, P)`, for
every random variable `ρ : Ω → ℝ` satisfying `1 ≤ ρ` almost surely, the unshifted modular set
`{λ > 0 : E[exp(ρ / λ)] ≤ 1}` (omitting `- 1` in `ψ₁(u) = exp(|u|) - 1`) is empty. -/
theorem counterexample_orlicz_without_sub_one_empty {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : Ω → ℝ} (hρ : ∀ᵐ ω ∂P, 1 ≤ ρ ω) :
    {lam : ℝ | 0 < lam ∧ Integrable (fun ω ↦ Real.exp (ρ ω / lam)) P ∧
      ∫ ω, Real.exp (ρ ω / lam) ∂P ≤ 1} = ∅ := by
  ext lam
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hlam, hint, hle⟩
  have hae : ∀ᵐ ω ∂P, Real.exp (1 / lam) ≤ Real.exp (ρ ω / lam) :=
    hρ.mono fun ω hω ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hω hlam.le)
  have hlow : Real.exp (1 / lam) ≤ ∫ ω, Real.exp (ρ ω / lam) ∂P := by
    calc Real.exp (1 / lam)
        = ∫ _ : Ω, Real.exp (1 / lam) ∂P := by simp
      _ ≤ ∫ ω, Real.exp (ρ ω / lam) ∂P := integral_mono_ae (integrable_const _) hint hae
  have hgt : 1 < Real.exp (1 / lam) := Real.one_lt_exp_iff.mpr (div_pos zero_lt_one hlam)
  linarith

/-- **Counterexample E1b** (`preprint.tex:365–368`): under `IsRegenerativeExpMoment`,
`splitAtomLaw` satisfies `1 ≤ regenCycleReal` almost surely, so the literal modular set
`{λ > 0 : E_A[exp(ρ_A(2) / λ)] ≤ 1}` in `preprint.tex:366` is empty for every regenerating Markov
chain. -/
theorem counterexample_regenCycle_orlicz_without_sub_one_empty {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C} {δ : ℝ}
    {hδ1 : δ ≤ 1} {Ψ : Measure E} {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam₀ : ℝ}
    (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam₀) :
    {lam : ℝ | 0 < lam ∧
      Integrable (fun ω ↦ Real.exp (regenCycleReal ω / lam)) (splitAtomLaw κ hC δ hδ1 Ψ hmin) ∧
      ∫ ω, Real.exp (regenCycleReal ω / lam) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin ≤ 1} = ∅ := by
  have _ : IsProbabilityMeasure Ψ := hmin.isProbabilityMeasure
  have _ : IsMarkovKernel (nummelinSplitKernel κ hC δ Ψ hmin) :=
    isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  have _ : IsProbabilityMeasure (nummelinLiftMeasure Ψ hC δ) :=
    isProbabilityMeasure_nummelinLiftMeasure Ψ hC hmin.eps_nonneg hδ1
  have _ : IsProbabilityMeasure (splitAtomLaw κ hC δ hδ1 Ψ hmin) := by
    change IsProbabilityMeasure
      (markovChainLaw (nummelinLiftMeasure Ψ hC δ) (nummelinSplitKernel κ hC δ Ψ hmin))
    infer_instance
  have hfin : ∀ᵐ ω ∂splitAtomLaw κ hC δ hδ1 Ψ hmin, splitRegenTime ω ≠ ⊤ := by
    simp only [ae_iff, Classical.not_not]
    have hm : MeasurableSet {ω : ℕ → E × Bool | splitRegenTime ω = ⊤} :=
      (measurableSet_singleton ⊤).preimage measurable_splitRegenTime
    exact (prob_compl_eq_one_iff hm).mp hreg.2.2.1
  refine counterexample_orlicz_without_sub_one_empty _ (hfin.mono fun ω hω ↦ ?_)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
  have hm1 : 1 ≤ m := by
    have hm' := hm
    rw [splitRegenTime_def] at hm'
    cases h_eq : hittingAfter (fun n (w : ℕ → E × Bool) ↦ (w n).2) {true} 0 ω
        using WithTop.recTopCoe with
    | top => rw [h_eq] at hm'; simp at hm'
    | coe d =>
      rw [h_eq, ← WithTop.coe_one, ← WithTop.coe_add] at hm'
      have hd : m = d + 1 := WithTop.coe_inj.mp hm'
      omega
  rw [regenCycleReal_of_splitRegenTime_eq_nat hm.symm]
  exact_mod_cast hm1

/-- Transition kernel on `ℝ` redrawing from `Uniform[0, 1/2]` on `Set.Icc 0 (1 / 2)` and applying
`resetMixtureKernel (max 0 (min 1 p)) (Uniform[0, 1/2])` outside `Set.Icc 0 (1 / 2)`. -/
def delayedEntryKernel (p : ℝ) : Kernel ℝ ℝ where
  toFun x := by
    classical
    exact if x ∈ Set.Icc (0 : ℝ) (1 / 2) then intervalUniform 0 (1 / 2)
      else resetMixtureKernel (max 0 (min 1 p)) (intervalUniform 0 (1 / 2)) x
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun x : ℝ ↦ (if x ∈ Set.Icc (0 : ℝ) (1 / 2) then intervalUniform 0 (1 / 2)
          else resetMixtureKernel (max 0 (min 1 p)) (intervalUniform 0 (1 / 2)) x) B) =
        fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) (1 / 2) then intervalUniform 0 (1 / 2) B
          else resetMixtureKernel (max 0 (min 1 p)) (intervalUniform 0 (1 / 2)) x B := by
      funext x; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite measurableSet_Icc measurable_const
      ((resetMixtureKernel (max 0 (min 1 p)) (intervalUniform 0 (1 / 2))).measurable_coe hB)

lemma delayedEntryKernel_def (p : ℝ) (x : ℝ) [Decidable (x ∈ Set.Icc (0 : ℝ) (1 / 2))] :
    delayedEntryKernel p x =
      if x ∈ Set.Icc (0 : ℝ) (1 / 2) then intervalUniform 0 (1 / 2)
      else resetMixtureKernel (max 0 (min 1 p)) (intervalUniform 0 (1 / 2)) x := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 2) <;> simp [delayedEntryKernel]

private lemma delayedEntryKernel_apply_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : ℝ)
    [Decidable (x ∈ Set.Icc (0 : ℝ) (1 / 2))] :
    delayedEntryKernel p x =
      if x ∈ Set.Icc (0 : ℝ) (1 / 2) then intervalUniform 0 (1 / 2)
      else resetMixtureKernel p (intervalUniform 0 (1 / 2)) x := by
  rw [delayedEntryKernel_def, min_eq_right hp.2, max_eq_right hp.1]

/-- `delayedEntryKernel p` is a Markov kernel for every parameter `p : ℝ`. -/
instance instIsMarkovKernelDelayedEntryKernel (p : ℝ) :
    IsMarkovKernel (delayedEntryKernel p) := by
  classical
  have _ : IsProbabilityMeasure (intervalUniform 0 (1 / 2)) :=
    isProbabilityMeasure_intervalUniform (by norm_num)
  have hq0 : 0 ≤ max 0 (min 1 p) := le_max_left 0 _
  have hq1 : max 0 (min 1 p) ≤ 1 := max_le zero_le_one (min_le_left 1 p)
  have hmk := isMarkovKernel_resetMixtureKernel hq0 hq1 (intervalUniform 0 (1 / 2))
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [delayedEntryKernel_def]
  split_ifs
  · exact measure_univ
  · exact (hmk.isProbabilityMeasure x).measure_univ

private lemma invariant_delayedEntryKernel (p : ℝ) :
    (delayedEntryKernel p).Invariant (intervalUniform 0 (1 / 2)) := by
  classical
  have _ : IsProbabilityMeasure (intervalUniform 0 (1 / 2)) :=
    isProbabilityMeasure_intervalUniform (by norm_num)
  ext B hB
  rw [Measure.bind_apply hB (delayedEntryKernel p).aemeasurable]
  have hae : ∀ᵐ x ∂intervalUniform 0 (1 / 2),
      delayedEntryKernel p x B = intervalUniform 0 (1 / 2) B := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ delayedEntryKernel p x B = intervalUniform 0 (1 / 2) B} ⊆
        (Set.Icc (0 : ℝ) (1 / 2))ᶜ := by
      intro x hx hxC
      exact hx (by rw [delayedEntryKernel_def, ite_eq_left_iff.mpr fun h ↦ (h hxC).elim])
    refine measure_mono_null hsub ?_
    simp [intervalUniform_def, Measure.restrict_apply measurableSet_Icc.compl]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- **Counterexample E1c** (`preprint.tex:361, 1547`): for every `R : ℝ` and sample size `n ≥ 1`,
there exist `p ∈ (0, 1)`, a stationary continuous `[0, 1]`-supported probability measure `Ψ`, an
initial continuous `[0, 1]`-supported probability measure `μ₀`, and a 1-step small-set
minorization witness `hmin` for `delayedEntryKernel p` on `C = [0, 1/2]` with `δ = 1` such that
`IsRegenerativeExpMoment` holds with `regenKappaLambda = 2 * exp 1` and post-regeneration Orlicz
norm `(log 2)⁻¹` (so `min(‖ρ₁‖_{ψ₁}, ‖τ‖_{ψ₁}) = (log 2)⁻¹` stays bounded), while the initial
hitting-time norm satisfies `R < ‖ρ₁‖_{ψ₁}` and the empirical discrepancy started from `μ₀`
satisfies `P_{μ₀}(Z_n > 1 / 2) > 1 / 2`. -/
theorem counterexample_min_rho_o_unbounded_initial (R : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (p : ℝ) (Ψ μ₀ : Measure ℝ)
      (hmin : IsSmallSetDoeblinMinorized (delayedEntryKernel p) (Set.Icc 0 (1 / 2)) 1 Ψ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ IsMarkovKernel (delayedEntryKernel p) ∧
      IsProbabilityMeasure Ψ ∧ Continuous (cdf Ψ) ∧ Ψ (Set.Icc (0 : ℝ) 1) = 1 ∧
      IsProbabilityMeasure μ₀ ∧ Continuous (cdf μ₀) ∧ μ₀ (Set.Icc (0 : ℝ) 1) = 1 ∧
      (delayedEntryKernel p).Invariant Ψ ∧
      IsRegenerativeExpMoment (delayedEntryKernel p) measurableSet_Icc 1 le_rfl Ψ hmin 1 ∧
      regenKappaLambda (delayedEntryKernel p) measurableSet_Icc 1 le_rfl Ψ hmin 1 =
        2 * Real.exp 1 ∧
      min (psiOrliczNorm 1 regenCycleReal
          (splitInitLaw (delayedEntryKernel p) measurableSet_Icc 1 le_rfl Ψ hmin μ₀))
        (psiOrliczNorm 1 regenCycleReal
          (splitAtomLaw (delayedEntryKernel p) measurableSet_Icc 1 le_rfl Ψ hmin)) =
        (Real.log 2)⁻¹ ∧
      R < psiOrliczNorm 1 regenCycleReal
        (splitInitLaw (delayedEntryKernel p) measurableSet_Icc 1 le_rfl Ψ hmin μ₀) ∧
      1 / 2 < (markovChainLaw μ₀ (delayedEntryKernel p)).real
        {y | 1 / 2 < halfIntervalDiscrepancy n y Ψ} := by
  classical
  let k : ℕ := max n (Nat.ceil (2 * R))
  let p : ℝ := (2 * ((k + 2 : ℕ) : ℝ))⁻¹
  let Ψ : Measure ℝ := intervalUniform 0 (1 / 2)
  let μ₀ : Measure ℝ := intervalUniform (3 / 4) 1
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt1 : p < 1 := by
    have hk : (4 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp_lt1.le⟩
  have _ : IsProbabilityMeasure Ψ := isProbabilityMeasure_intervalUniform (by norm_num)
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_intervalUniform (by norm_num)
  let C : Set ℝ := Set.Icc 0 (1 / 2)
  let D : Set ℝ := Set.Icc (3 / 4) 1
  have hC : MeasurableSet C := measurableSet_Icc
  have hD : MeasurableSet D := measurableSet_Icc
  have hCD_disj : Disjoint C D := by rw [Set.disjoint_left]; rintro x ⟨_, hx1⟩ ⟨hx2, _⟩; linarith
  have hΨC : Ψ C = 1 := by
    dsimp only [Ψ, C]
    rw [intervalUniform_Icc_of_subset (by norm_num : (0 : ℝ) < 1 / 2) Subset.rfl]; norm_num
  have hμ₀D : μ₀ D = 1 := by
    dsimp only [μ₀, D]
    rw [intervalUniform_Icc_of_subset (by norm_num : (3 / 4 : ℝ) < 1) Subset.rfl]; norm_num
  have hmin : IsSmallSetDoeblinMinorized (delayedEntryKernel p) C 1 Ψ := by
    refine isSmallSetDoeblinMinorized_iff.mpr ⟨zero_le_one, inferInstance, fun x hx B _ ↦ ?_⟩
    rw [delayedEntryKernel_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ENNReal.ofReal_one,
      one_mul]
  have hacc : IsAccessibleSmallSetMinorized (delayedEntryKernel p) 1 C 1 Ψ := by
    refine isAccessibleSmallSetMinorized_iff.mpr
      ⟨zero_lt_one, zero_lt_one, hC, by simpa only [pow_one] using hmin, fun x ↦ ⟨1, ?_⟩⟩
    rw [one_mul, pow_one, delayedEntryKernel_apply_of_mem_Icc hp_Icc]
    by_cases hx : x ∈ C
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, hΨC]; exact zero_lt_one
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, resetMixtureKernel_apply', hΨC, mul_one]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp_pos) le_add_self
  let Ksplit := nummelinSplitKernel (delayedEntryKernel p) hC 1 Ψ hmin
  have _ : IsMarkovKernel Ksplit :=
    isMarkovKernel_nummelinSplitKernel (delayedEntryKernel p) hC hmin le_rfl
  have _ : IsProbabilityMeasure (nummelinLiftMeasure Ψ hC 1) :=
    isProbabilityMeasure_nummelinLiftMeasure Ψ hC zero_le_one le_rfl
  have _ : IsProbabilityMeasure (nummelinLiftMeasure μ₀ hC 1) :=
    isProbabilityMeasure_nummelinLiftMeasure μ₀ hC zero_le_one le_rfl
  let Patom := splitAtomLaw (delayedEntryKernel p) hC 1 le_rfl Ψ hmin
  let Pinit := splitInitLaw (delayedEntryKernel p) hC 1 le_rfl Ψ hmin μ₀
  have _ : IsProbabilityMeasure Patom := by
    change IsProbabilityMeasure (markovChainLaw (nummelinLiftMeasure Ψ hC 1) Ksplit); infer_instance
  have _ : IsProbabilityMeasure Pinit := by
    change IsProbabilityMeasure (markovChainLaw (nummelinLiftMeasure μ₀ hC 1) Ksplit)
    infer_instance
  -- Under `Patom`, `(ω 0).2 = true` a.s., so `regenCycleReal = 1` a.s.
  have hatom_true : Patom {ω | (ω 0).2 = true} = 1 := by
    have heq : {ω : ℕ → ℝ × Bool | (ω 0).2 = true} =
        (fun ω : ℕ → ℝ × Bool ↦ ω 0) ⁻¹' (Set.univ ×ˢ ({true} : Set Bool)) := by ext ω; simp
    have hm_atom : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) :=
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod (measurableSet_singleton true)
    rw [heq, show Patom = markovChainLaw (nummelinLiftMeasure Ψ hC 1) Ksplit from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hm_atom,
      markovChainLaw_map_eval_zero, nummelinLiftMeasure_atom, ENNReal.ofReal_one, hΨC, mul_one]
  have hatom_ae1 : regenCycleReal =ᵐ[Patom] fun _ ↦ (1 : ℝ) := by
    have hm0 : MeasurableSet {ω : ℕ → ℝ × Bool | (ω 0).2 = true} :=
      ((measurableSet_singleton true).preimage measurable_snd).preimage (measurable_pi_apply 0)
    have hae : ∀ᵐ ω ∂Patom, (ω 0).2 = true := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff hm0).mpr hatom_true
    refine hae.mono fun ω hω ↦ ?_
    have hhit : hittingAfter (fun m (w : ℕ → ℝ × Bool) ↦ (w m).2) {true} 0 ω = 0 :=
      le_antisymm (hittingAfter_le_iff.mpr ⟨0, ⟨le_rfl, le_rfl⟩, hω⟩) bot_le
    have h1 : splitRegenTime ω = ((1 : ℕ) : WithTop ℕ) := by
      rw [splitRegenTime_def, hhit, zero_add]; rfl
    simpa using regenCycleReal_of_splitRegenTime_eq_nat h1
  have hatom_fin : Patom {ω | splitRegenTime ω ≠ ⊤} = 1 := by
    refine le_antisymm (prob_le_one) (hatom_true.symm.trans_le (measure_mono fun ω hω ↦ ?_))
    have hhit : hittingAfter (fun m (w : ℕ → ℝ × Bool) ↦ (w m).2) {true} 0 ω = 0 :=
      le_antisymm (hittingAfter_le_iff.mpr ⟨0, ⟨le_rfl, le_rfl⟩, hω⟩) bot_le
    rw [Set.mem_ofPred_eq, splitRegenTime_def, hhit, zero_add]; exact WithTop.one_ne_top
  have hae_exp : (fun ω ↦ Real.exp (1 * regenCycleReal ω)) =ᵐ[Patom] fun _ ↦ Real.exp 1 :=
    hatom_ae1.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, mul_one]
  have hatom_int : Integrable (fun ω ↦ Real.exp (1 * regenCycleReal ω)) Patom :=
    (integrable_const (Real.exp 1)).congr hae_exp.symm
  have hatom_kappa : regenKappaLambda (delayedEntryKernel p) hC 1 le_rfl Ψ hmin 1 =
      2 * Real.exp 1 := by
    rw [regenKappaLambda_def, div_one, integral_congr_ae hae_exp, integral_const, probReal_univ,
      one_smul]
  have hreg : IsRegenerativeExpMoment (delayedEntryKernel p) hC 1 le_rfl Ψ hmin 1 := by
    refine ⟨hacc, zero_lt_one, hatom_fin, hatom_int, ?_⟩
    rw [hatom_kappa]; linarith [Real.add_one_le_exp 1]
  have hatom_norm : psiOrliczNorm 1 regenCycleReal Patom = (Real.log 2)⁻¹ :=
    (psiOrliczNorm_congr_ae hatom_ae1).trans (psiOrliczNorm_one_const_one Patom).1
  -- Under `Pinit`, every state enters `univ ×ˢ {true}` with mass `≥ p`, giving `MemOrliczPsi`
  have hKsplit_false_le (z : ℝ × Bool) :
      Ksplit z (Set.univ ×ˢ ({false} : Set Bool)) ≤ ENNReal.ofReal (1 - p) := by
    have hcomp : Set.univ ×ˢ ({false} : Set Bool) =
        (Set.univ ×ˢ ({true} : Set Bool) : Set (ℝ × Bool))ᶜ := by
      ext ⟨x, b⟩; cases b <;> simp
    have hm_t : MeasurableSet (Set.univ ×ˢ ({true} : Set Bool) : Set (ℝ × Bool)) :=
      MeasurableSet.univ.prod (measurableSet_singleton true)
    have hprob_z : IsProbabilityMeasure (Ksplit z) := inferInstance
    have htrue_ge : ENNReal.ofReal p ≤ Ksplit z (Set.univ ×ˢ ({true} : Set Bool)) := by
      rcases z with ⟨x, b⟩
      cases b with
      | true =>
        change ENNReal.ofReal p ≤
          nummelinSplitKernel (delayedEntryKernel p) hC 1 Ψ hmin (x, true) _
        rw [nummelinSplitKernel_apply_true, nummelinLiftMeasure_atom, ENNReal.ofReal_one, hΨC,
          mul_one]
        exact ENNReal.ofReal_le_one.mpr hp_lt1.le
      | false =>
        change ENNReal.ofReal p ≤
          nummelinSplitKernel (delayedEntryKernel p) hC 1 Ψ hmin (x, false) _
        rw [nummelinSplitKernel_apply_false, nummelinLiftMeasure_atom, ENNReal.ofReal_one,
          one_mul]
        by_cases hx : x ∈ C
        · rw [nummelinResidualKernel_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
            ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (1 : ℝ) h).elim, hΨC]
          exact ENNReal.ofReal_le_one.mpr hp_lt1.le
        · rw [nummelinResidualKernel_apply_of_notMem _ hC hmin hx,
            delayedEntryKernel_apply_of_mem_Icc hp_Icc,
            ite_eq_right_iff.mpr fun h ↦ (hx h).elim, resetMixtureKernel_apply', hΨC, mul_one]
          exact le_add_self
    rw [hcomp, prob_compl_eq_one_sub hm_t]
    calc 1 - Ksplit z (Set.univ ×ˢ ({true} : Set Bool))
        ≤ 1 - ENNReal.ofReal p := tsub_le_tsub_left htrue_ge 1
      _ = ENNReal.ofReal (1 - p) := by
          rw [ENNReal.ofReal_sub 1 hp_pos.le, ENNReal.ofReal_one]
  have hgeom_init (m : ℕ) :
      Pinit {ω | ∀ i ≤ m, (ω i).2 = false} ≤ (ENNReal.ofReal (1 - p)) ^ m := by
    have heq : {ω : ℕ → ℝ × Bool | ∀ i ≤ m, (ω i).2 = false} =
        {ω | ∀ i ≤ m, ω i ∈ (Set.univ ×ˢ ({false} : Set Bool))} := by
      ext ω; simp
    rw [heq]
    refine (markovChainLaw_forall_mem_le (nummelinLiftMeasure μ₀ hC 1) Ksplit
      (MeasurableSet.univ.prod (measurableSet_singleton false))
      (fun z _ ↦ hKsplit_false_le z) m).trans ?_
    exact (mul_le_mul_left prob_le_one _).trans_eq (one_mul _)
  have hinit_fin : Pinit {ω | splitRegenTime ω ≠ ⊤} = 1 :=
    splitRegenTime_ne_top_ae_of_geom (by linarith : 1 - p < 1) hgeom_init
  have hmem_init : MemOrliczPsi 1 regenCycleReal Pinit := by
    have hm_regen : Measurable (regenCycleReal (E := ℝ)) := measurable_regenCycleReal
    rw [memOrliczPsi_one_iff_exists_integrable_rpow_abs hm_regen.aestronglyMeasurable]
    let lam : ℝ := p / 2
    have hlam_pos : 0 < lam := half_pos hp_pos
    have hprod : Real.exp lam * (1 - p) < 1 := by
      have hexp_le : (1 - lam) * Real.exp lam ≤ 1 := by
        have h1 := Real.add_one_le_exp (-lam)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg lam)
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
        linarith
      calc Real.exp lam * (1 - p)
          < Real.exp lam * (1 - lam) :=
            mul_lt_mul_of_pos_left (by dsimp [lam]; linarith) (Real.exp_pos lam)
        _ = (1 - lam) * Real.exp lam := mul_comm _ _
        _ ≤ 1 := hexp_le
    refine ⟨Real.exp lam, Real.one_lt_exp_iff.mpr hlam_pos, ?_⟩
    have hint := integrable_exp_regenCycleReal_of_geom hlam_pos hprod hgeom_init
    refine hint.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hnn : 0 ≤ regenCycleReal ω := by rw [regenCycleReal_def]; exact ENNReal.toReal_nonneg
    rw [abs_of_nonneg hnn, Real.rpow_def_of_pos (Real.exp_pos lam), Real.log_exp]
  -- Lower bound on `Pinit` staying in `D ×ˢ {false}` for `k + 1` steps
  have hlift_D : nummelinLiftMeasure μ₀ hC 1 (D ×ˢ ({false} : Set Bool)) = 1 := by
    have hmDF : MeasurableSet (D ×ˢ ({false} : Set Bool)) :=
      hD.prod (measurableSet_singleton false)
    rw [nummelinLiftMeasure_def, Measure.bind_apply hmDF (nummelinCoinKernel hC 1).aemeasurable]
    have hae : ∀ᵐ x ∂μ₀, nummelinCoinKernel hC 1 x (D ×ˢ ({false} : Set Bool)) = 1 := by
      have hDcompl : μ₀ Dᶜ = 0 := by
        rw [prob_compl_eq_one_sub hD, hμ₀D, tsub_self]
      refine (ae_iff.mpr hDcompl).mono fun x hxD ↦ ?_
      have hxC : x ∉ C := Set.disjoint_left.mp hCD_disj.symm hxD
      have hmem_DF : (x, false) ∈ D ×ˢ ({false} : Set Bool) := ⟨hxD, Set.mem_singleton false⟩
      rw [nummelinCoinKernel_apply_of_notMem hC 1 hxC, Measure.dirac_apply_of_mem hmem_DF]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hKsplit_DF (z : ℝ × Bool) (hz : z ∈ D ×ˢ ({false} : Set Bool)) :
      ENNReal.ofReal (1 - p) ≤ Ksplit z (D ×ˢ ({false} : Set Bool)) := by
    rcases z with ⟨x, b⟩
    have hxD : x ∈ D := hz.1
    have hb : b = false := Set.mem_singleton_iff.mp hz.2
    subst hb
    have hxC : x ∉ C := Set.disjoint_left.mp hCD_disj.symm hxD
    have hmDF : MeasurableSet (D ×ˢ ({false} : Set Bool)) :=
      hD.prod (measurableSet_singleton false)
    have hmem_DF : (x, false) ∈ D ×ˢ ({false} : Set Bool) := ⟨hxD, Set.mem_singleton false⟩
    change ENNReal.ofReal (1 - p) ≤
      nummelinSplitKernel (delayedEntryKernel p) hC 1 Ψ hmin (x, false) _
    rw [nummelinSplitKernel_apply_false, nummelinResidualKernel_apply_of_notMem _ hC hmin hxC,
      delayedEntryKernel_apply_of_mem_Icc hp_Icc, ite_eq_right_iff.mpr fun h ↦ (hxC h).elim,
      nummelinLiftMeasure_def, Measure.bind_apply hmDF (nummelinCoinKernel hC 1).aemeasurable,
      resetMixtureKernel_apply, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ ((nummelinCoinKernel hC 1).measurable_coe hmDF),
      nummelinCoinKernel_apply_of_notMem hC 1 hxC, Measure.dirac_apply_of_mem hmem_DF,
      smul_eq_mul, mul_one]
    exact le_self_add
  have hbern : (1 / 2 : ℝ) < (1 - p) ^ (k + 1) := by
    have h1 : 1 - ((k + 1 : ℕ) : ℝ) * p ≤ (1 - p) ^ (k + 1) :=
      one_sub_mul_le_pow_of_le_one hp_lt1.le (k + 1)
    have hprod_lt : ((k + 1 : ℕ) : ℝ) * p < 1 / 2 := by
      dsimp [p]
      rw [mul_inv_lt_iff₀ (by positivity)]
      push_cast; linarith
    linarith
  have hstay_ge : ENNReal.ofReal (1 / 2) <
      Pinit {ω | ∀ i ≤ k, ω i ∈ D ×ˢ ({false} : Set Bool)} := by
    have hge := markovChainLaw_forall_mem_ge (nummelinLiftMeasure μ₀ hC 1) Ksplit
      (hD.prod (measurableSet_singleton false)) hKsplit_DF k
    rw [hlift_D, one_mul, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - p)] at hge
    have hpow_ge : (1 - p) ^ (k + 1) ≤ (1 - p) ^ k :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ k)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hbern.trans_le hpow_ge) |>.trans_le
      hge
  -- Lower bound on `∫ |regenCycleReal| ∂Pinit` and `psiOrliczNorm`
  have hm_regen : Measurable (regenCycleReal (E := ℝ)) := measurable_regenCycleReal
  have hR_lt_norm : R < psiOrliczNorm 1 regenCycleReal Pinit := by
    have hint_regen : Integrable regenCycleReal Pinit :=
      hmem_init.integrable zero_lt_one hm_regen.aestronglyMeasurable
    have hle_psi := integral_abs_le_psiOrliczNorm_one hm_regen.aestronglyMeasurable hmem_init
    let E : Set (ℕ → ℝ × Bool) :=
      {ω | ∀ i ≤ k, ω i ∈ D ×ˢ ({false} : Set Bool)} ∩ {ω | splitRegenTime ω ≠ ⊤}
    have hE_m : MeasurableSet E :=
      (Filtration.le _ k _ (measurableSet_forall_mem_piLE
        (hD.prod (measurableSet_singleton false)) k)).inter
        ((measurableSet_singleton ⊤).preimage measurable_splitRegenTime).compl
    have hPE : 1 / 2 < Pinit.real E := by
      have htop0 : Pinit {ω | splitRegenTime ω = ⊤} = 0 :=
        (prob_compl_eq_one_iff ((measurableSet_singleton ⊤).preimage
          measurable_splitRegenTime)).mp hinit_fin
      have heq_meas : Pinit E = Pinit {ω | ∀ i ≤ k, ω i ∈ D ×ˢ ({false} : Set Bool)} := by
        refine le_antisymm (measure_mono Set.inter_subset_left) ?_
        calc Pinit {ω | ∀ i ≤ k, ω i ∈ D ×ˢ ({false} : Set Bool)}
            ≤ Pinit (E ∪ {ω | splitRegenTime ω = ⊤}) := measure_mono fun ω hω ↦ by
                by_cases hfin : splitRegenTime ω = ⊤
                · exact Or.inr hfin
                · exact Or.inl ⟨hω, hfin⟩
          _ ≤ Pinit E + Pinit {ω | splitRegenTime ω = ⊤} := measure_union_le _ _
          _ = Pinit E := by rw [htop0, add_zero]
      rw [measureReal_def, heq_meas]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top _ _)).mp hstay_ge
    have hpt_E (ω : ℕ → ℝ × Bool) (hω : ω ∈ E) : ((k + 2 : ℕ) : ℝ) ≤ |regenCycleReal ω| := by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω.2
      have hm_ge : k + 2 ≤ m := by
        by_contra hlt; push Not at hlt
        have hm' := hm
        rw [splitRegenTime_def] at hm'
        cases hhit : hittingAfter (fun r (w : ℕ → ℝ × Bool) ↦ (w r).2) {true} 0 ω
            using WithTop.recTopCoe with
        | top => simp [hhit] at hm'
        | coe d =>
          rw [hhit, ← WithTop.coe_one, ← WithTop.coe_add] at hm'
          have hd_eq : m = d + 1 := WithTop.coe_inj.mp hm'
          have hd_le : d ≤ k := by omega
          have htrue : (ω d).2 = true := by
            have hne : hittingAfter (fun r (w : ℕ → ℝ × Bool) ↦ (w r).2) {true} 0 ω ≠ ⊤ := by
              rw [hhit]; exact WithTop.coe_ne_top
            have hmem := hittingAfter_mem_set_of_ne_top hne
            have hu : (hittingAfter (fun r (w : ℕ → ℝ × Bool) ↦ (w r).2) {true} 0 ω).untopA =
                d := by rw [hhit]; rfl
            exact Set.mem_singleton_iff.mp (hu ▸ hmem)
          have hfalse : (ω d).2 = false := Set.mem_singleton_iff.mp (hω.1 d hd_le).2
          rw [htrue] at hfalse; exact Bool.noConfusion hfalse
      rw [regenCycleReal_of_splitRegenTime_eq_nat hm.symm, abs_of_nonneg (Nat.cast_nonneg m)]
      exact_mod_cast hm_ge
    have hint_low : ((k + 2 : ℕ) : ℝ) * Pinit.real E ≤ ∫ ω, |regenCycleReal ω| ∂Pinit := by
      calc ((k + 2 : ℕ) : ℝ) * Pinit.real E
          = ∫ ω, E.indicator (fun _ ↦ ((k + 2 : ℕ) : ℝ)) ω ∂Pinit := by
            rw [integral_indicator_const _ hE_m, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, |regenCycleReal ω| ∂Pinit := by
            refine integral_mono ((integrable_const _).indicator hE_m) hint_regen.norm fun ω ↦ ?_
            by_cases hω : ω ∈ E
            · rw [Set.indicator_of_mem hω]; exact hpt_E ω hω
            · rw [Set.indicator_of_notMem hω]; exact abs_nonneg _
    have hkR : 2 * R ≤ (k : ℝ) := by
      have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
      exact hceil.trans (by exact_mod_cast le_max_right n (Nat.ceil (2 * R)))
    have hk2 : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    have hstrict := mul_lt_mul_of_pos_left hPE (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))
    linarith
  -- Also `min(‖ρ₁‖_{ψ₁}, ‖τ‖_{ψ₁}) = (log 2)⁻¹` since `‖ρ₁‖_{ψ₁} ≥ (log 2)⁻¹`
  have hinit_ge_atom : (Real.log 2)⁻¹ ≤ psiOrliczNorm 1 regenCycleReal Pinit := by
    have hfin_ae : ∀ᵐ ω ∂Pinit, splitRegenTime ω ≠ ⊤ := by
      simp only [ae_iff, Classical.not_not]
      exact (prob_compl_eq_one_iff
        ((measurableSet_singleton ⊤).preimage measurable_splitRegenTime)).mp hinit_fin
    have h1_le : ∀ᵐ ω ∂Pinit, |(1 : ℝ)| ≤ |regenCycleReal ω| := hfin_ae.mono fun ω hω ↦ by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      have hm1 : 1 ≤ m := by
        have hm' := hm
        rw [splitRegenTime_def] at hm'
        cases hhit : hittingAfter (fun r (w : ℕ → ℝ × Bool) ↦ (w r).2) {true} 0 ω
            using WithTop.recTopCoe with
        | top => simp [hhit] at hm'
        | coe d =>
          rw [hhit, ← WithTop.coe_one, ← WithTop.coe_add] at hm'
          have := WithTop.coe_inj.mp hm'; omega
      rw [abs_one, regenCycleReal_of_splitRegenTime_eq_nat hm.symm,
        abs_of_nonneg (Nat.cast_nonneg m)]
      exact_mod_cast hm1
    calc (Real.log 2)⁻¹
        = psiOrliczNorm 1 (fun _ ↦ (1 : ℝ)) Pinit := (psiOrliczNorm_one_const_one Pinit).1.symm
      _ ≤ psiOrliczNorm 1 regenCycleReal Pinit :=
          psiOrliczNorm_mono_ae zero_lt_one hmem_init h1_le
  -- Discrepancy lower bound `P_{μ₀}(Z_n > 1/2) > 1/2`
  have hZ_large : 1 / 2 < (markovChainLaw μ₀ (delayedEntryKernel p)).real
      {y | 1 / 2 < halfIntervalDiscrepancy n y Ψ} := by
    have hsub : {y : ℕ → ℝ | ∀ i ≤ k, y i ∈ D} ⊆
        {y | 1 / 2 < halfIntervalDiscrepancy n y Ψ} := by
      intro y hy; rw [Set.mem_ofPred_eq, halfIntervalDiscrepancy_def]
      have hnk : n ≤ k := le_max_left n (Nat.ceil (2 * R))
      let t₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
      have hsum0 : ∑ i ∈ Finset.range n, halfIntervalInd (t₀ : ℝ) (y i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_le : i ≤ k := (Finset.mem_range.mp hi).le.trans (by omega)
        have hyD : 3 / 4 ≤ y i := (hy i hi_le).1
        rw [halfIntervalInd_apply, ite_eq_right_iff.mpr]
        intro hlt; dsimp [t₀] at hlt; linarith
      have hintΨ : ∫ x, halfIntervalInd (t₀ : ℝ) x ∂Ψ = 1 := by
        rw [integral_halfIntervalInd_intervalUniform (by norm_num),
          cdf_intervalUniform (by norm_num)]; norm_num [t₀]
      have hval : |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, halfIntervalInd (t₀ : ℝ) (y i)) -
          ∫ x, halfIntervalInd (t₀ : ℝ) x ∂Ψ| = 1 := by
        rw [hsum0, mul_zero, hintΨ, zero_sub, abs_neg, abs_one]
      calc (1 / 2 : ℝ) < 1 := by norm_num
        _ = |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, halfIntervalInd (t₀ : ℝ) (y i)) -
              ∫ x, halfIntervalInd (t₀ : ℝ) x ∂Ψ| := hval.symm
        _ ≤ _ := le_ciSup (bddAbove_halfIntervalDiscrepancy_range hn y Ψ) t₀
    have hD_step (x : ℝ) (hx : x ∈ D) : ENNReal.ofReal (1 - p) ≤ delayedEntryKernel p x D := by
      have hxC : x ∉ C := Set.disjoint_left.mp hCD_disj.symm hx
      rw [delayedEntryKernel_apply_of_mem_Icc hp_Icc, ite_eq_right_iff.mpr fun h ↦ (hxC h).elim,
        resetMixtureKernel_apply', Measure.dirac_apply_of_mem hx, mul_one]; exact le_self_add
    have hge := markovChainLaw_forall_mem_ge μ₀ (delayedEntryKernel p) hD hD_step k
    rw [hμ₀D, one_mul, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - p)] at hge
    have hpow_ge : (1 - p) ^ (k + 1) ≤ (1 - p) ^ k :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ k)
    have hlt_meas : ENNReal.ofReal (1 / 2) <
        markovChainLaw μ₀ (delayedEntryKernel p) {y | 1 / 2 < halfIntervalDiscrepancy n y Ψ} :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hbern.trans_le hpow_ge) |>.trans_le
        (hge.trans (measure_mono hsub))
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top _ _)).mp hlt_meas
  refine ⟨p, Ψ, μ₀, hmin, ⟨hp_pos, hp_lt1⟩, inferInstance, inferInstance,
    continuous_cdf_intervalUniform (by norm_num),
    intervalUniform_Icc_unit le_rfl (by norm_num) (by norm_num),
    inferInstance, continuous_cdf_intervalUniform (by norm_num),
    intervalUniform_Icc_unit (by norm_num) (by norm_num) le_rfl,
    invariant_delayedEntryKernel p, hreg, hatom_kappa, ?_, hR_lt_norm, hZ_large⟩
  rw [hatom_norm, min_eq_right hinit_ge_atom]

end CounterexampleE1

/-! ### 2. Counterexample E2: Single-Constant Impossibility in Regenerative and i.i.d. DKW Bounds -/

section CounterexampleE2

/-- Canonical continuous uniform probability measure `volume.restrict (Set.Icc 0 1)` on `[0, 1]`. -/
def unitUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

lemma unitUniformMeasure_def :
    unitUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

private lemma unitUniformMeasure_eq_intervalUniform :
    unitUniformMeasure = intervalUniform 0 1 := by
  rw [unitUniformMeasure_def, intervalUniform_def]
  norm_num

/-- `unitUniformMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniformMeasure := by
  rw [unitUniformMeasure_eq_intervalUniform]
  exact isProbabilityMeasure_intervalUniform zero_lt_one

/-- **Counterexample E2** (`preprint.tex:382`, `\eqref{eq:talagrandscaled-conc}`): for the
stationary regenerating lazy-redraw Markov chain `κ = resetMixtureKernel (1 / 1000000)
unitUniformMeasure` on `[0, 1]` (satisfying `IsMarkovKernel`, `κ.Invariant unitUniformMeasure`,
continuous `[0, 1]`-supported stationary CDF, global Doeblin minorization, and
`IsRegenerativeExpMoment`), there does not exist a single constant `c : ℝ` serving simultaneously
as prefactor and exponential rate in
`P(Z_n > t) ≤ c * exp(-c * n * t^2 / log n)` across all `n ≥ 2` and `t > 0`. -/
theorem counterexample_single_constant_dkw :
    let ε : ℝ := 1 / 1000000
    let κ : Kernel ℝ ℝ := resetMixtureKernel ε unitUniformMeasure
    have _ : IsMarkovKernel κ :=
      isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) unitUniformMeasure
    let hmin : IsSmallSetDoeblinMinorized κ Set.univ ε unitUniformMeasure :=
      isSmallSetDoeblinMinorized_resetMixtureKernel (by norm_num) Set.univ unitUniformMeasure
    κ.Invariant unitUniformMeasure ∧
    Continuous (cdf unitUniformMeasure) ∧
    unitUniformMeasure (Set.Icc (0 : ℝ) 1) = 1 ∧
    IsRegenerativeExpMoment κ MeasurableSet.univ ε (by norm_num) unitUniformMeasure hmin (ε / 2) ∧
    ¬ ∃ c : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 < t →
      (markovChainLaw unitUniformMeasure κ).real
        {ω | t < halfIntervalDiscrepancy n ω unitUniformMeasure} ≤
        c * Real.exp (-c * (n : ℝ) * t ^ 2 / Real.log (n : ℝ)) := by
  dsimp only
  set ε : ℝ := 1 / 1000000
  set κ : Kernel ℝ ℝ := resetMixtureKernel ε unitUniformMeasure
  have hε0 : 0 ≤ ε := by norm_num [ε]
  have hε_pos : 0 < ε := by norm_num [ε]
  have hε1 : ε ≤ 1 := by norm_num [ε]
  let _ : IsMarkovKernel κ := isMarkovKernel_resetMixtureKernel hε0 hε1 unitUniformMeasure
  let hmin : IsSmallSetDoeblinMinorized κ Set.univ ε unitUniformMeasure :=
    isSmallSetDoeblinMinorized_resetMixtureKernel hε0 Set.univ unitUniformMeasure
  have hinv : κ.Invariant unitUniformMeasure :=
    invariant_resetMixtureKernel hε0 hε1 unitUniformMeasure
  have hcont : Continuous (cdf unitUniformMeasure) := by
    rw [unitUniformMeasure_eq_intervalUniform]
    exact continuous_cdf_intervalUniform zero_lt_one
  have hsupp : unitUniformMeasure (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [unitUniformMeasure_eq_intervalUniform]
    exact intervalUniform_Icc_unit le_rfl zero_lt_one le_rfl
  -- Verify `IsRegenerativeExpMoment` for `κ` at `lam = ε / 2`
  have hacc : IsAccessibleSmallSetMinorized κ 1 Set.univ ε unitUniformMeasure :=
    isAccessibleSmallSetMinorized_iff.mpr
      ⟨zero_lt_one, hε_pos, MeasurableSet.univ, by simpa only [pow_one] using hmin,
        fun x ↦ ⟨1, by simp⟩⟩
  let Ksplit := nummelinSplitKernel κ MeasurableSet.univ ε unitUniformMeasure hmin
  have _ : IsMarkovKernel Ksplit :=
    isMarkovKernel_nummelinSplitKernel κ MeasurableSet.univ hmin hε1
  have _ : IsProbabilityMeasure (nummelinLiftMeasure unitUniformMeasure MeasurableSet.univ ε) :=
    isProbabilityMeasure_nummelinLiftMeasure unitUniformMeasure MeasurableSet.univ hε0 hε1
  let Patom := splitAtomLaw κ MeasurableSet.univ ε hε1 unitUniformMeasure hmin
  have _ : IsProbabilityMeasure Patom := by
    change IsProbabilityMeasure
      (markovChainLaw (nummelinLiftMeasure unitUniformMeasure MeasurableSet.univ ε) Ksplit)
    infer_instance
  have hKsplit_false (z : ℝ × Bool) :
      Ksplit z (Set.univ ×ˢ ({false} : Set Bool)) ≤ ENNReal.ofReal (1 - ε) := by
    have hcomp : Set.univ ×ˢ ({false} : Set Bool) =
        (Set.univ ×ˢ ({true} : Set Bool) : Set (ℝ × Bool))ᶜ := by
      ext ⟨x, b⟩; cases b <;> simp
    have hm_t : MeasurableSet (Set.univ ×ˢ ({true} : Set Bool) : Set (ℝ × Bool)) :=
      MeasurableSet.univ.prod (measurableSet_singleton true)
    have hstep_mk := isMarkovKernel_nummelinStepKernel κ MeasurableSet.univ hmin
    have _ : IsProbabilityMeasure
        (nummelinStepKernel κ MeasurableSet.univ ε unitUniformMeasure hmin z) :=
      hstep_mk.isProbabilityMeasure z
    have htrue_eq : Ksplit z (Set.univ ×ˢ ({true} : Set Bool)) = ENNReal.ofReal ε := by
      change (nummelinCoinKernel MeasurableSet.univ ε ∘ₘ
        nummelinStepKernel κ MeasurableSet.univ ε unitUniformMeasure hmin z) _ = _
      rw [← nummelinLiftMeasure_def, nummelinLiftMeasure_atom, measure_univ, mul_one]
    rw [hcomp, prob_compl_eq_one_sub hm_t, htrue_eq, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hε0]
  have hgeom_atom (m : ℕ) :
      Patom {ω | ∀ i ≤ m, (ω i).2 = false} ≤ (ENNReal.ofReal (1 - ε)) ^ m := by
    have heq : {ω : ℕ → ℝ × Bool | ∀ i ≤ m, (ω i).2 = false} =
        {ω | ∀ i ≤ m, ω i ∈ (Set.univ ×ˢ ({false} : Set Bool))} := by
      ext ω; simp
    rw [heq]
    exact (markovChainLaw_forall_mem_le _ Ksplit
      (MeasurableSet.univ.prod (measurableSet_singleton false))
      (fun z _ ↦ hKsplit_false z) m).trans
      ((mul_le_mul_left prob_le_one _).trans_eq (one_mul _))
  have hatom_fin : Patom {ω | splitRegenTime ω ≠ ⊤} = 1 :=
    splitRegenTime_ne_top_ae_of_geom (by norm_num [ε]) hgeom_atom
  have hprod_atom : Real.exp (ε / 2) * (1 - ε) < 1 := by
    have hexp_le : (1 - ε / 2) * Real.exp (ε / 2) ≤ 1 := by
      have h1 := Real.add_one_le_exp (-(ε / 2))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (ε / 2))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    calc Real.exp (ε / 2) * (1 - ε)
        < Real.exp (ε / 2) * (1 - ε / 2) :=
          mul_lt_mul_of_pos_left (by norm_num [ε]) (Real.exp_pos _)
      _ = (1 - ε / 2) * Real.exp (ε / 2) := mul_comm _ _
      _ ≤ 1 := hexp_le
  have hatom_int : Integrable (fun ω ↦ Real.exp ((ε / 2) * regenCycleReal ω)) Patom :=
    integrable_exp_regenCycleReal_of_geom (by norm_num [ε]) hprod_atom hgeom_atom
  have hreg :
      IsRegenerativeExpMoment κ MeasurableSet.univ ε hε1 unitUniformMeasure hmin (ε / 2) := by
    refine ⟨hacc, by norm_num [ε], hatom_fin, hatom_int, ?_⟩
    rw [regenKappaLambda_def]
    have h1_le : ∀ᵐ ω ∂Patom, (1 : ℝ) ≤ Real.exp ((ε / 2) * regenCycleReal ω) :=
      ae_of_all _ fun _ ↦ Real.one_le_exp (mul_nonneg (by norm_num [ε]) ENNReal.toReal_nonneg)
    have hint_ge1 : 1 ≤ ∫ ω, Real.exp ((ε / 2) * regenCycleReal ω) ∂Patom := by
      calc (1 : ℝ) = ∫ _ : ℕ → ℝ × Bool, (1 : ℝ) ∂Patom := by simp
        _ ≤ ∫ ω, Real.exp ((ε / 2) * regenCycleReal ω) ∂Patom :=
          integral_mono_ae (integrable_const 1) hatom_int h1_le
    rw [lt_div_iff₀ (by norm_num [ε])]
    linarith [show ε = 1 / 1000000 from rfl]
  refine ⟨hinv, hcont, hsupp, hreg, ?_⟩
  -- Impossibility of a single constant `c` across `(n = 2, t = 1/8)` and `(n = 200, t = 1/3)`
  rintro ⟨c, hc⟩
  -- Step A: `n = 2, t = 1/8` forces `1 < c`
  have hZ2_univ : {ω : ℕ → ℝ | (1 / 8 : ℝ) < halfIntervalDiscrepancy 2 ω unitUniformMeasure} =
      Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [halfIntervalDiscrepancy_def]
    let t₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
    have hint0 : ∫ y, halfIntervalInd (t₀ : ℝ) y ∂unitUniformMeasure = 1 / 4 := by
      rw [unitUniformMeasure_eq_intervalUniform,
        integral_halfIntervalInd_intervalUniform zero_lt_one, cdf_intervalUniform zero_lt_one]
      norm_num [t₀]
    have hlow : (1 / 8 : ℝ) < |(2 : ℝ)⁻¹ *
        (∑ i ∈ Finset.range 2, halfIntervalInd (t₀ : ℝ) (ω i)) -
        ∫ y, halfIntervalInd (t₀ : ℝ) y ∂unitUniformMeasure| := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, hint0, halfIntervalInd_apply,
        halfIntervalInd_apply]
      split_ifs <;> norm_num
    exact hlow.trans_le
      (le_ciSup (bddAbove_halfIntervalDiscrepancy_range (by norm_num) ω unitUniformMeasure) t₀)
  have hc2 := hc 2 le_rfl (1 / 8) (by norm_num)
  rw [hZ2_univ, probReal_univ] at hc2
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle
      (Real.exp_nonneg (-c * (2 : ℝ) * (1 / 8) ^ 2 / Real.log (2 : ℝ)))]
  have hexp_lt1 : Real.exp (-c * (2 : ℝ) * (1 / 8) ^ 2 / Real.log (2 : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (Real.log_pos one_lt_two))
  have hc_gt1 : 1 < c := by nlinarith [mul_lt_mul_of_pos_left hexp_lt1 hc_pos]
  -- Step B: `n = 200, t = 1/3` gives `P > 1/4` while `c * exp(...) ≤ 1/4`
  let S' : Set ℝ := Set.Icc 0 (3 / 10)
  have hμS' : unitUniformMeasure S' = ENNReal.ofReal (3 / 10) := by
    dsimp only [S']
    rw [unitUniformMeasure_eq_intervalUniform,
      intervalUniform_Icc_of_subset zero_lt_one (Set.Icc_subset_Icc le_rfl (by norm_num))]
    norm_num
  have hκS' (x : ℝ) (hx : x ∈ S') : ENNReal.ofReal (1 - ε) ≤ κ x S' := by
    rw [resetMixtureKernel_apply', Measure.dirac_apply_of_mem hx, mul_one]; exact le_self_add
  have hsub200' : {ω : ℕ → ℝ | ∀ i ≤ 199, ω i ∈ S'} ⊆
      {ω | (1 / 3 : ℝ) < halfIntervalDiscrepancy 200 ω unitUniformMeasure} := by
    intro ω hω; rw [Set.mem_ofPred_eq, halfIntervalDiscrepancy_def]
    let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
    have hsum1 : ∑ i ∈ Finset.range 200, halfIntervalInd (t₁ : ℝ) (ω i) = 200 := by
      calc ∑ i ∈ Finset.range 200, halfIntervalInd (t₁ : ℝ) (ω i)
          = ∑ _i ∈ Finset.range 200, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
              have hle : ω i ≤ 3 / 10 := (hω i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2
              rw [halfIntervalInd_apply, ite_eq_left_iff.mpr]
              intro hnot; exact (hnot (by dsimp [t₁]; linarith)).elim
        _ = 200 := by simp
    have hint1 : ∫ y, halfIntervalInd (t₁ : ℝ) y ∂unitUniformMeasure = 1 / 3 := by
      rw [unitUniformMeasure_eq_intervalUniform,
        integral_halfIntervalInd_intervalUniform zero_lt_one, cdf_intervalUniform zero_lt_one]
      norm_num [t₁]
    have hlow : (1 / 3 : ℝ) < |(200 : ℝ)⁻¹ *
        (∑ i ∈ Finset.range 200, halfIntervalInd (t₁ : ℝ) (ω i)) -
        ∫ y, halfIntervalInd (t₁ : ℝ) y ∂unitUniformMeasure| := by rw [hsum1, hint1]; norm_num
    exact hlow.trans_le
      (le_ciSup (bddAbove_halfIntervalDiscrepancy_range (by norm_num) ω unitUniformMeasure) t₁)
  have hP200_gt : 1 / 4 < (markovChainLaw unitUniformMeasure κ).real
      {ω | (1 / 3 : ℝ) < halfIntervalDiscrepancy 200 ω unitUniformMeasure} := by
    have hge := markovChainLaw_forall_mem_ge unitUniformMeasure κ measurableSet_Icc hκS' 199
    rw [hμS', ← ENNReal.ofReal_pow (by norm_num [ε]), ← ENNReal.ofReal_mul (by norm_num)] at hge
    have hnum : (1 / 4 : ℝ) < (3 / 10) * (1 - ε) ^ 199 := by
      have hbern199 := one_sub_mul_le_pow_of_le_one hε1 199
      have : (1 / 4 : ℝ) < (3 / 10) * (1 - 199 * ε) := by norm_num [ε]
      linarith
    have hlt_m := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnum |>.trans_le
      (hge.trans (measure_mono hsub200'))
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top _ _)).mp hlt_m
  -- Upper bound on `c * exp(-c * 200 * (1/3)^2 / log 200)` for `c > 1`
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlog200_lt8 : Real.log (200 : ℝ) < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (200 : ℝ) < 2 ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ zero_le_two he2 8
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have hrate_gt : 5 / 2 < (200 : ℝ) * (1 / 3 : ℝ) ^ 2 / Real.log (200 : ℝ) := by
    rw [lt_div_iff₀ (Real.log_pos (by norm_num))]; linarith
  have hrhs_le : c * Real.exp (-c * (200 : ℝ) * (1 / 3 : ℝ) ^ 2 / Real.log (200 : ℝ)) ≤ 1 / 4 := by
    have hexp_arg : -c * (200 : ℝ) * (1 / 3 : ℝ) ^ 2 / Real.log (200 : ℝ) < -(5 / 2) * c := by
      have hmul := mul_lt_mul_of_pos_left hrate_gt hc_pos
      have heq : -c * (200 : ℝ) * (1 / 3 : ℝ) ^ 2 / Real.log (200 : ℝ) =
          -(c * ((200 : ℝ) * (1 / 3 : ℝ) ^ 2 / Real.log (200 : ℝ))) := by ring
      linarith
    have hc_le_exp : c ≤ Real.exp (c - 1) := by linarith [Real.add_one_le_exp (c - 1)]
    calc c * Real.exp (-c * (200 : ℝ) * (1 / 3 : ℝ) ^ 2 / Real.log (200 : ℝ))
        ≤ Real.exp (c - 1) * Real.exp (-(5 / 2) * c) :=
          mul_le_mul hc_le_exp (Real.exp_le_exp.mpr hexp_arg.le) (Real.exp_nonneg _)
            (Real.exp_nonneg _)
      _ = Real.exp ((c - 1) + (-(5 / 2) * c)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 1 / 4 := by
          have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two he2 2
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [one_div]; exact inv_anti₀ (by norm_num) hexp2
  linarith [hc 200 (by norm_num) (1 / 3) (by norm_num)]

/-- **Counterexample E2b** (`preprint.tex:393`, `\eqref{eq:talagrandscaled-conc}`): for an i.i.d.
sequence drawn from `unitUniformMeasure` (`Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure`),
there does not exist a single universal constant `c : ℝ` serving simultaneously as prefactor and
exponential rate in `P(Z_n > t) ≤ c * exp(-c * n * t^2 / log n)` across all `n ≥ 2` and `t > 0`. -/
theorem counterexample_single_constant_dkw_iid :
    ¬ ∃ c : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 < t →
      (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).real
        {ω | t < halfIntervalDiscrepancy n ω unitUniformMeasure} ≤
        c * Real.exp (-c * (n : ℝ) * t ^ 2 / Real.log (n : ℝ)) := by
  rintro ⟨c, hc⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure
  let I₁ : Set ℝ := Set.Icc (99 / 1000) (401 / 1000)
  let I₂ : Set ℝ := Set.Icc (599 / 1000) (901 / 1000)
  let R : Set (ℝ × ℝ) := I₁ ×ˢ I₂ ∪ I₂ ×ˢ I₁
  let B : Set (ℕ → ℝ) := (fun ω : ℕ → ℝ ↦ (ω 0, ω 1)) ⁻¹' R
  have hpt (ω : ℕ → ℝ) (hle : halfIntervalDiscrepancy 2 ω unitUniformMeasure ≤ 2 / 5)
      (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
      |(2 : ℝ)⁻¹ * ((if ω 0 < u then (1 : ℝ) else 0) + (if ω 1 < u then 1 else 0)) - u| ≤
        2 / 5 := by
    rw [halfIntervalDiscrepancy_def] at hle
    let tu : Set.Icc (0 : ℝ) 1 := ⟨u, hu0, hu1⟩
    have h1 := (le_ciSup
      (bddAbove_halfIntervalDiscrepancy_range (by norm_num) ω unitUniformMeasure) tu).trans hle
    rw [Finset.sum_range_succ, Finset.sum_range_one, halfIntervalInd_apply, halfIntervalInd_apply,
      unitUniformMeasure_eq_intervalUniform, integral_halfIntervalInd_intervalUniform zero_lt_one,
      cdf_intervalUniform zero_lt_one] at h1
    simpa [tu, max_eq_right hu0, min_eq_right hu1] using h1
  have hsub : Bᶜ ⊆ {ω : ℕ → ℝ | (2 / 5 : ℝ) < halfIntervalDiscrepancy 2 ω unitUniformMeasure} := by
    intro ω hω; rw [Set.mem_ofPred_eq]; by_contra hle; push Not at hle; apply hω
    have h1 := hpt ω hle (99 / 1000) (by norm_num) (by norm_num)
    have h2 := hpt ω hle (401 / 1000) (by norm_num) (by norm_num)
    have h3 := hpt ω hle (599 / 1000) (by norm_num) (by norm_num)
    have h4 := hpt ω hle (901 / 1000) (by norm_num) (by norm_num)
    have hx0 : 99 / 1000 ≤ ω 0 := by
      by_contra h; rw [ite_eq_left (not_le.mp h)] at h1; split_ifs at h1 <;> norm_num at h1
    have hy0 : 99 / 1000 ≤ ω 1 := by
      by_contra h; rw [ite_eq_right (not_lt.mpr hx0), ite_eq_left (not_le.mp h)] at h1
      norm_num at h1
    have hx1 : ω 0 < 901 / 1000 := by
      by_contra h; rw [ite_eq_right h] at h4; split_ifs at h4 <;> norm_num at h4
    have hy1 : ω 1 < 901 / 1000 := by
      by_contra h; rw [ite_eq_left hx1, ite_eq_right h] at h4; norm_num at h4
    by_cases hx : ω 0 < 401 / 1000
    · have hy_ge : 599 / 1000 ≤ ω 1 := by
        by_contra h; rw [ite_eq_left (by linarith), ite_eq_left (not_le.mp h)] at h3; norm_num at h3
      exact Or.inl ⟨⟨hx0, hx.le⟩, ⟨hy_ge, hy1.le⟩⟩
    · have hy_lt : ω 1 < 401 / 1000 := by
        by_contra h; rw [ite_eq_right hx, ite_eq_right h] at h2; norm_num at h2
      have hx_ge : 599 / 1000 ≤ ω 0 := by
        by_contra h; rw [ite_eq_left (not_le.mp h), ite_eq_left (by linarith)] at h3; norm_num at h3
      exact Or.inr ⟨⟨hx_ge, hx1.le⟩, ⟨hy0, hy_lt.le⟩⟩
  have hR_m : MeasurableSet R :=
    (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)
  have hpair_m : Measurable (fun ω : ℕ → ℝ ↦ (ω 0, ω 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hPB : P B ≤ ENNReal.ofReal (19 / 100) := by
    have hμI₁ : unitUniformMeasure I₁ = ENNReal.ofReal (302 / 1000) := by
      dsimp only [I₁]; rw [unitUniformMeasure_eq_intervalUniform, intervalUniform_Icc_of_subset
        zero_lt_one (Set.Icc_subset_Icc (by norm_num) (by norm_num))]; norm_num
    have hμI₂ : unitUniformMeasure I₂ = ENNReal.ofReal (302 / 1000) := by
      dsimp only [I₂]; rw [unitUniformMeasure_eq_intervalUniform, intervalUniform_Icc_of_subset
        zero_lt_one (Set.Icc_subset_Icc (by norm_num) (by norm_num))]; norm_num
    have hmap : P B = (unitUniformMeasure.prod unitUniformMeasure) R := by
      dsimp only [P, B]
      rw [← Measure.map_apply hpair_m hR_m,
        Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ unitUniformMeasure) (by decide)]
    rw [hmap]
    refine (measure_union_le (I₁ ×ˢ I₂) (I₂ ×ˢ I₁)).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod, hμI₁, hμI₂, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hP_ge : (81 / 100 : ℝ) ≤ P.real
      {ω | (2 / 5 : ℝ) < halfIntervalDiscrepancy 2 ω unitUniformMeasure} := by
    have hcompl : ENNReal.ofReal (81 / 100) ≤ P Bᶜ := by
      rw [prob_compl_eq_one_sub (hR_m.preimage hpair_m),
        show (81 / 100 : ℝ) = 1 - 19 / 100 by norm_num, ENNReal.ofReal_sub 1 (by norm_num),
        ENNReal.ofReal_one]
      exact tsub_le_tsub_left hPB 1
    simpa [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 81 / 100)] using
      ENNReal.toReal_mono (measure_ne_top P _) (hcompl.trans (measure_mono hsub))
  have hc2 := hP_ge.trans (hc 2 le_rfl (2 / 5) (by norm_num))
  push_cast at hc2
  let a : ℝ := (8 / 25) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [show -c * 2 * (2 / 5 : ℝ) ^ 2 / Real.log 2 = -(a * c) by dsimp [a]; ring] at hc2
  have hbound : (8 / 25 : ℝ) * Real.exp 1 * (c * Real.exp (-(a * c))) ≤ Real.log 2 := by
    have h1 : a * c ≤ Real.exp (a * c - 1) := by linarith [Real.add_one_le_exp (a * c - 1)]
    have h2 : a * c * Real.exp (-(a * c)) * Real.exp 1 ≤ 1 := by
      calc a * c * Real.exp (-(a * c)) * Real.exp 1
          ≤ Real.exp (a * c - 1) * Real.exp (-(a * c)) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = Real.exp ((a * c - 1) + -(a * c) + 1) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = 1 := by ring_nf; exact Real.exp_zero
    calc (8 / 25 : ℝ) * Real.exp 1 * (c * Real.exp (-(a * c)))
        = Real.log 2 * (a * c * Real.exp (-(a * c)) * Real.exp 1) := by
          rw [show (8 / 25 : ℝ) = a * Real.log 2 from (div_mul_cancel₀ _ hlog2.ne').symm]; ring
      _ ≤ Real.log 2 * 1 := mul_le_mul_of_nonneg_left h2 hlog2.le
      _ = Real.log 2 := mul_one _
  nlinarith [Real.log_two_lt_d9, Real.exp_one_gt_d9, Real.exp_pos (1 : ℝ)]

end CounterexampleE2

end Papers.arxiv_2607_12369
