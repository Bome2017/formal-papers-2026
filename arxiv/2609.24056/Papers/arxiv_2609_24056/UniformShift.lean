module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24056.UniformClock
public import TauCeti.Probability.Renewal.Restart.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Discrete and Continuous-Time Shifts for Uniform Marked Poisson Clocks

This module establishes the discrete strong Markov property and continuous-time renewal Markov
shift for the rate-`|V|` uniform marked Poisson sample space `UnifSample V`:

* `shiftUnif`: discrete index shift `(fun k ↦ u (n + k))`, its measurability, measure
  preservation under `unifClockMeasure V`, independence from the prefix `Fin n → ℝ × V`, and the
  discrete strong Markov property (`measurePreserving_shiftUnif_stopped` and
  `indepFun_stopped_shiftUnif`) at any discrete stopping index `τ : UnifSample V → ℕ`.
* `unifShiftAtTime` and `unifTruncateAtTime`: continuous-time renewal restart and past
  truncation on `UnifSample V`, together with pathwise arrival, count, mark-list, and ring-list
  identities.
* `measurePreserving_unifShiftAtTime` and `indepFun_unifTruncate_shift`: exact stationarity and
  past-future independence of the marked Poisson process at any deterministic time `t : ℝ≥0`.

## Main declarations

* `Papers.«arxiv-2609.24056».shiftUnif`,
  `Papers.«arxiv-2609.24056».measurePreserving_shiftUnif`,
  `Papers.«arxiv-2609.24056».indepFun_prefix_shiftUnif`
* `Papers.«arxiv-2609.24056».measurePreserving_shiftUnif_stopped`,
  `Papers.«arxiv-2609.24056».indepFun_stopped_shiftUnif`,
  `Papers.«arxiv-2609.24056».indepFun_stoppingIndex_shiftUnif`
* `Papers.«arxiv-2609.24056».unifShiftAtTime`,
  `Papers.«arxiv-2609.24056».unifTruncateAtTime`,
  `Papers.«arxiv-2609.24056».unifCount_unifShiftAtTime`,
  `Papers.«arxiv-2609.24056».unifMarkList_add_eq`
* `Papers.«arxiv-2609.24056».measurePreserving_unifShiftAtTime`,
  `Papers.«arxiv-2609.24056».indepFun_unifTruncate_shift`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- Markov and strong Markov restart properties of the Poisson clock process used in
  `lemma:delayed_seed_identity` (L171–182), `sec:hitting_time_tail_estimates` (L256–276), and
  `lemma:mean_spacings` (L398–421).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_24056

/-! ### Discrete index shift and stopped strong Markov property -/

section DiscreteShift

/-- Discrete index shift of a uniform marked sample `u` by `n` steps. -/
def shiftUnif {V : Type*} (n : ℕ) (u : UnifSample V) : UnifSample V :=
  fun k ↦ u (n + k)

/-- Definitional expansion of `shiftUnif`. -/
theorem shiftUnif_def {V : Type*} (n : ℕ) (u : UnifSample V) :
    shiftUnif n u = fun k ↦ u (n + k) := by
  rfl

/-- Pointwise evaluation of `shiftUnif`. -/
@[simp, grind =]
theorem shiftUnif_apply {V : Type*} (n : ℕ) (u : UnifSample V) (k : ℕ) :
    shiftUnif n u k = u (n + k) := by
  rfl

/-- Shifting by zero steps is the identity. -/
@[simp]
theorem shiftUnif_zero {V : Type*} (u : UnifSample V) :
    shiftUnif 0 u = u := by
  funext k
  simp [shiftUnif_apply]

/-- Composing discrete index shifts adds the shift offsets. -/
@[simp]
theorem shiftUnif_add {V : Type*} (m n : ℕ) (u : UnifSample V) :
    shiftUnif m (shiftUnif n u) = shiftUnif (n + m) u := by
  funext k
  simp [shiftUnif_apply, Nat.add_assoc]

/-- Measurability of `shiftUnif n`. -/
theorem measurable_shiftUnif {V : Type*} [MeasurableSpace V] (n : ℕ) :
    Measurable (shiftUnif (V := V) n) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + k)

/-- Under `unifClockMeasure V`, `shiftUnif n` is measure-preserving. -/
theorem measurePreserving_shiftUnif (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    (n : ℕ) :
    MeasurePreserving (shiftUnif (V := V) n) (unifClockMeasure V) (unifClockMeasure V) where
  measurable := measurable_shiftUnif n
  map_eq := by
    let _ := isProbabilityMeasure_unifStepMeasure V (r := (Fintype.card V : ℝ))
      (Nat.cast_pos.mpr Fintype.card_pos)
    rw [unifClockMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (add_right_injective n)

/-- Under `unifClockMeasure V`, the `n`-step prefix `i ↦ u i.1` is independent of the shifted
tail `shiftUnif n u`. -/
theorem indepFun_prefix_shiftUnif (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    (n : ℕ) :
    IndepFun (fun (u : UnifSample V) (i : Fin n) ↦ u i.1) (shiftUnif (V := V) n)
      (unifClockMeasure V) := by
  let _ := isProbabilityMeasure_unifStepMeasure V (r := (Fintype.card V : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos)
  have hindep : iIndepFun (fun (k : ℕ) (u : UnifSample V) ↦ u k) (unifClockMeasure V) := by
    rw [unifClockMeasure_def]
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hblocks := hindep.indepFun_set (Set.Iio n) (Set.Ici n) (Set.Iio_disjoint_Ici le_rfl)
    fun k ↦ measurable_pi_apply k
  have h1 : Measurable fun (z : Set.Iio n → ℝ × V) (i : Fin n) ↦ z ⟨i.1, i.2⟩ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio n)
  have h2 : Measurable fun (z : Set.Ici n → ℝ × V) (k : ℕ) ↦
      z ⟨n + k, Nat.le_add_right n k⟩ :=
    measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (⟨n + k, Nat.le_add_right n k⟩ : Set.Ici n)
  exact hblocks.comp h1 h2

/-- A discrete stopping index `τ : UnifSample V → ℕ` whose level sets `{τ = n}` depend only on
the first `n` coordinates is measurable. -/
theorem measurable_stoppingIndex {V : Type*} [MeasurableSpace V] {τ : UnifSample V → ℕ}
    (hτ : ∀ n : ℕ, ∃ B : Set (Fin n → ℝ × V), MeasurableSet B ∧
      {u | τ u = n} = (fun u (i : Fin n) ↦ u i.1) ⁻¹' B) :
    Measurable τ := by
  intro S _
  have hpre : τ ⁻¹' S = ⋃ n ∈ S, {u | τ u = n} := by
    ext u
    simp [Set.mem_iUnion]
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable S) fun n _ ↦ ?_
  obtain ⟨B, hB, heq⟩ := hτ n
  rw [heq]
  exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hB

/-- Any function `f` that agrees with a measurable function of the `n`-step prefix on `{τ = n}`
is measurable whenever `τ` is measurable. -/
theorem measurable_of_stoppedPrefix {V β : Type*} [MeasurableSpace V] [MeasurableSpace β]
    {τ : UnifSample V → ℕ} (hτ_meas : Measurable τ) {f : UnifSample V → β}
    (hf : ∀ n : ℕ, ∃ g : (Fin n → ℝ × V) → β, Measurable g ∧
      ∀ u, τ u = n → f u = g (fun i ↦ u i.1)) :
    Measurable f := by
  intro C hC
  have hpre : f ⁻¹' C = ⋃ n : ℕ, ({u | τ u = n} ∩ f ⁻¹' C) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hu ↦ ⟨τ u, rfl, hu⟩, fun ⟨_, _, hu⟩ ↦ hu⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ ?_
  obtain ⟨g, hg, hfg⟩ := hf n
  have hslice : {u | τ u = n} ∩ f ⁻¹' C =
      {u | τ u = n} ∩ (fun u (i : Fin n) ↦ u i.1) ⁻¹' (g ⁻¹' C) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨hn, hfc⟩ ↦ ⟨hn, by rwa [← hfg u hn]⟩, fun ⟨hn, hgc⟩ ↦ ⟨hn, by rwa [hfg u hn]⟩⟩
  rw [hslice]
  exact (hτ_meas (measurableSet_singleton n)).inter
    ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (hg hC))

/-- Measurability of the stopped discrete shift `u ↦ shiftUnif (τ u) u`. -/
theorem measurable_shiftUnif_stopped {V : Type*} [MeasurableSpace V] {τ : UnifSample V → ℕ}
    (hτ_meas : Measurable τ) :
    Measurable fun u ↦ shiftUnif (τ u) u := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  simp_rw [shiftUnif_apply]
  exact (measurable_id : Measurable fun (u : UnifSample V) m ↦ u m).eval_index
    (hτ_meas.add_const k)

private theorem map_shiftUnif_stopped {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    {τ : UnifSample V → ℕ}
    (hτ : ∀ n : ℕ, ∃ B : Set (Fin n → ℝ × V), MeasurableSet B ∧
      {u | τ u = n} = (fun u (i : Fin n) ↦ u i.1) ⁻¹' B) :
    (unifClockMeasure V).map (fun u ↦ shiftUnif (τ u) u) = unifClockMeasure V := by
  have hτ_meas : Measurable τ := measurable_stoppingIndex hτ
  have hs_meas : Measurable fun u ↦ shiftUnif (τ u) u := measurable_shiftUnif_stopped hτ_meas
  ext C hC
  rw [Measure.map_apply hs_meas hC]
  have hpart : (fun u ↦ shiftUnif (τ u) u) ⁻¹' C =
      ⋃ n : ℕ, ({u | τ u = n} ∩ shiftUnif n ⁻¹' C) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hu ↦ ⟨τ u, rfl, hu⟩, fun ⟨n, hn, hu⟩ ↦ by rwa [hn]⟩
  rw [hpart, measure_iUnion]
  · have hterm : ∀ n : ℕ, unifClockMeasure V ({u | τ u = n} ∩ shiftUnif n ⁻¹' C) =
        unifClockMeasure V {u | τ u = n} * unifClockMeasure V C := fun n ↦ by
      obtain ⟨Bn, hBn, hτn⟩ := hτ n
      have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp
        (indepFun_prefix_shiftUnif V n)) Bn C hBn hC
      rw [← hτn] at hind
      rw [hind, ← Measure.map_apply (measurable_shiftUnif n) hC,
        (measurePreserving_shiftUnif V n).map_eq]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    have hsum1 : ∑' n : ℕ, unifClockMeasure V {u | τ u = n} = 1 := by
      rw [← measure_iUnion]
      · have huniv : (⋃ n : ℕ, {u : UnifSample V | τ u = n}) = Set.univ := by
          ext u
          exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨τ u, rfl⟩⟩
        rw [huniv, measure_univ]
      · intro i j hij
        exact Set.disjoint_left.mpr fun u hi hj ↦ hij (hi.symm.trans hj)
      · intro n
        exact hτ_meas (measurableSet_singleton n)
    rw [hsum1, one_mul]
  · intro i j hij
    exact Set.disjoint_left.mpr fun u hi hj ↦ hij (hi.1.symm.trans hj.1)
  · intro n
    exact (hτ_meas (measurableSet_singleton n)).inter ((measurable_shiftUnif n) hC)

/-- **Discrete strong Markov stationarity**: at any discrete stopping index `τ`, the stopped
shift `u ↦ shiftUnif (τ u) u` preserves `unifClockMeasure V`. -/
theorem measurePreserving_shiftUnif_stopped (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] {τ : UnifSample V → ℕ}
    (hτ : ∀ n : ℕ, ∃ B : Set (Fin n → ℝ × V), MeasurableSet B ∧
      {u | τ u = n} = (fun u (i : Fin n) ↦ u i.1) ⁻¹' B) :
    MeasurePreserving (fun u ↦ shiftUnif (τ u) u) (unifClockMeasure V) (unifClockMeasure V) :=
  ⟨measurable_shiftUnif_stopped (measurable_stoppingIndex hτ), map_shiftUnif_stopped hτ⟩

/-- **Discrete strong Markov independence**: at any discrete stopping index `τ`, any stopped
prefix functional `f` is independent of the post-`τ` shifted sequence `shiftUnif (τ u) u` under
`unifClockMeasure V`. -/
theorem indepFun_stopped_shiftUnif (V : Type*) {β : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSpace β] {τ : UnifSample V → ℕ}
    (hτ : ∀ n : ℕ, ∃ B : Set (Fin n → ℝ × V), MeasurableSet B ∧
      {u | τ u = n} = (fun u (i : Fin n) ↦ u i.1) ⁻¹' B)
    {f : UnifSample V → β}
    (hf : ∀ n : ℕ, ∃ g : (Fin n → ℝ × V) → β, Measurable g ∧
      ∀ u, τ u = n → f u = g (fun i ↦ u i.1)) :
    IndepFun f (fun u ↦ shiftUnif (τ u) u) (unifClockMeasure V) := by
  have hτ_meas : Measurable τ := measurable_stoppingIndex hτ
  have hf_meas : Measurable f := measurable_of_stoppedPrefix hτ_meas hf
  have hs_meas : Measurable fun u ↦ shiftUnif (τ u) u := measurable_shiftUnif_stopped hτ_meas
  have hmp_stopped := map_shiftUnif_stopped hτ
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A C hA hC
  have hpart : f ⁻¹' A ∩ (fun u ↦ shiftUnif (τ u) u) ⁻¹' C =
      ⋃ n : ℕ, ({u | τ u = n} ∩ f ⁻¹' A) ∩ shiftUnif n ⁻¹' C := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, hc⟩ ↦ ⟨τ u, ⟨rfl, ha⟩, hc⟩, fun ⟨n, ⟨hn, ha⟩, hc⟩ ↦ ⟨ha, by rwa [hn]⟩⟩
  rw [hpart, measure_iUnion]
  · have hterm : ∀ n : ℕ, unifClockMeasure V (({u | τ u = n} ∩ f ⁻¹' A) ∩ shiftUnif n ⁻¹' C) =
        unifClockMeasure V ({u | τ u = n} ∩ f ⁻¹' A) *
          unifClockMeasure V ((fun u ↦ shiftUnif (τ u) u) ⁻¹' C) := fun n ↦ by
      obtain ⟨Bn, hBn, hτn⟩ := hτ n
      obtain ⟨gn, hgn, hfg⟩ := hf n
      have hslice : {u | τ u = n} ∩ f ⁻¹' A =
          (fun u (i : Fin n) ↦ u i.1) ⁻¹' (Bn ∩ gn ⁻¹' A) := by
        ext u
        have hmem_τ : u ∈ {u | τ u = n} ↔ (fun i : Fin n ↦ u i.1) ∈ Bn := by
          change u ∈ {u | τ u = n} ↔ u ∈ (fun u (i : Fin n) ↦ u i.1) ⁻¹' Bn
          rw [← hτn]
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        rw [← hmem_τ]
        exact ⟨fun ⟨hn, hfa⟩ ↦ ⟨hn, by rwa [← hfg u hn]⟩,
          fun ⟨hn, hga⟩ ↦ ⟨hn, by rwa [hfg u hn]⟩⟩
      rw [hslice]
      have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp
        (indepFun_prefix_shiftUnif V n)) (Bn ∩ gn ⁻¹' A) C (hBn.inter (hgn hA)) hC
      rw [hind, ← Measure.map_apply (measurable_shiftUnif n) hC,
        (measurePreserving_shiftUnif V n).map_eq, ← Measure.map_apply hs_meas hC, hmp_stopped]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    have hsumA : ∑' n : ℕ, unifClockMeasure V ({u | τ u = n} ∩ f ⁻¹' A) =
        unifClockMeasure V (f ⁻¹' A) := by
      rw [← measure_iUnion]
      · congr 1
        ext u
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun ⟨_, _, ha⟩ ↦ ha, fun ha ↦ ⟨τ u, rfl, ha⟩⟩
      · intro i j hij
        exact Set.disjoint_left.mpr fun u hi hj ↦ hij (hi.1.symm.trans hj.1)
      · intro n
        exact (hτ_meas (measurableSet_singleton n)).inter (hf_meas hA)
    rw [hsumA]
  · intro i j hij
    exact Set.disjoint_left.mpr fun u hi hj ↦ hij (hi.1.1.symm.trans hj.1.1)
  · intro n
    exact ((hτ_meas (measurableSet_singleton n)).inter (hf_meas hA)).inter
      ((measurable_shiftUnif n) hC)

/-- A discrete stopping index `τ` is independent of the post-`τ` shifted sequence
`u ↦ shiftUnif (τ u) u`. -/
theorem indepFun_stoppingIndex_shiftUnif (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    {τ : UnifSample V → ℕ}
    (hτ : ∀ n : ℕ, ∃ B : Set (Fin n → ℝ × V), MeasurableSet B ∧
      {u | τ u = n} = (fun u (i : Fin n) ↦ u i.1) ⁻¹' B) :
    IndepFun τ (fun u ↦ shiftUnif (τ u) u) (unifClockMeasure V) :=
  indepFun_stopped_shiftUnif V hτ fun n ↦ ⟨fun _ ↦ n, measurable_const, fun _ hn ↦ hn⟩

end DiscreteShift

/-! ### Continuous-time renewal shift and past truncation -/

section ContinuousShift

/-- Continuous-time renewal shift of a marked uniform sample `u` at deterministic time `t`. -/
noncomputable def unifShiftAtTime {V : Type*} (t : ℝ≥0) (u : UnifSample V) : UnifSample V :=
  fun k ↦ ((renewalRestart unifWaitNN t k u : ℝ), (u (unifCount t u + k)).2)

/-- Definitional expansion of `unifShiftAtTime`. -/
theorem unifShiftAtTime_def {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    unifShiftAtTime t u =
      fun k ↦ ((renewalRestart unifWaitNN t k u : ℝ), (u (unifCount t u + k)).2) := by
  rfl

/-- Pointwise evaluation of `unifShiftAtTime`. -/
@[simp, grind =]
theorem unifShiftAtTime_apply {V : Type*} (t : ℝ≥0) (u : UnifSample V) (k : ℕ) :
    unifShiftAtTime t u k =
      ((renewalRestart unifWaitNN t k u : ℝ), (u (unifCount t u + k)).2) := by
  rfl

/-- Past truncation of a marked uniform sample `u` at deterministic time `t`, retaining all rings
in `[0, t]` and pushing subsequent inter-arrivals strictly beyond `t`. -/
noncomputable def unifTruncateAtTime {V : Type*} [Nonempty V] (t : ℝ≥0) (u : UnifSample V) :
    UnifSample V :=
  fun k ↦ if k < unifCount t u then (max (u k).1 0, (u k).2)
    else ((t : ℝ) + 1, Classical.arbitrary V)

/-- Definitional expansion of `unifTruncateAtTime`. -/
theorem unifTruncateAtTime_def {V : Type*} [Nonempty V] (t : ℝ≥0) (u : UnifSample V) :
    unifTruncateAtTime t u = fun k ↦ if k < unifCount t u then (max (u k).1 0, (u k).2)
      else ((t : ℝ) + 1, Classical.arbitrary V) := by
  rfl

/-- Pointwise evaluation of `unifTruncateAtTime`. -/
@[simp, grind =]
theorem unifTruncateAtTime_apply {V : Type*} [Nonempty V] (t : ℝ≥0) (u : UnifSample V) (k : ℕ) :
    unifTruncateAtTime t u k = if k < unifCount t u then (max (u k).1 0, (u k).2)
      else ((t : ℝ) + 1, Classical.arbitrary V) := by
  rfl

/-- Measurability of `unifShiftAtTime t`. -/
theorem measurable_unifShiftAtTime {V : Type*} [MeasurableSpace V] (t : ℝ≥0) :
    Measurable (unifShiftAtTime (V := V) t) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have h1 : Measurable fun u : UnifSample V ↦ (renewalRestart unifWaitNN t k u : ℝ) :=
    (measurable_renewalRestart measurable_unifWaitNN t k).coe_nnreal_real
  have hms : Measurable fun (u : UnifSample V) m ↦ (u m).2 :=
    measurable_pi_iff.mpr fun m ↦ measurable_snd.comp (measurable_pi_apply m)
  have h2 : Measurable fun u : UnifSample V ↦ (u (unifCount t u + k)).2 :=
    hms.eval_index ((measurable_unifCount t).add_const k)
  exact h1.prodMk h2

/-- Measurability of `unifTruncateAtTime t`. -/
theorem measurable_unifTruncateAtTime {V : Type*} [Nonempty V] [MeasurableSpace V] (t : ℝ≥0) :
    Measurable (unifTruncateAtTime (V := V) t) :=
  measurable_pi_iff.mpr fun k ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_unifCount t))
      (((measurable_fst.comp (measurable_pi_apply k)).max measurable_const).prodMk
        (measurable_snd.comp (measurable_pi_apply k)))
      measurable_const

/-- The `k`-th `ℝ≥0` inter-arrival time of `unifShiftAtTime t u` equals
`renewalRestart unifWaitNN t k u`. -/
theorem unifWaitNN_unifShiftAtTime {V : Type*} (t : ℝ≥0) (k : ℕ) (u : UnifSample V) :
    unifWaitNN k (unifShiftAtTime t u) = renewalRestart unifWaitNN t k u := by
  simp [unifWaitNN_apply, unifShiftAtTime_apply]

/-- Arrival times of `unifShiftAtTime t u` shift the future arrival times of `u` by `t`. -/
theorem arrival_unifShiftAtTime {V : Type*} {t : ℝ≥0} {u : UnifSample V}
    (ht : Tendsto (fun n ↦ arrival unifWaitNN n u) atTop atTop) (n : ℕ) :
    t + arrival unifWaitNN (n + 1) (unifShiftAtTime t u) =
      arrival unifWaitNN (unifCount t u + n + 1) u := by
  have harr : arrival unifWaitNN (n + 1) (unifShiftAtTime t u) =
      arrival (renewalRestart unifWaitNN t) (n + 1) u := by
    simp [arrival_def]
  rw [harr, unifCount_def]
  exact add_arrival_renewalRestart ht t n

/-- Counting arrivals of `unifShiftAtTime t u` up to `s` counts arrivals of `u` in `(t, t + s]`.
-/
theorem unifCount_unifShiftAtTime {V : Type*} {t s : ℝ≥0} {u : UnifSample V}
    (ht : Tendsto (fun n ↦ arrival unifWaitNN n u) atTop atTop) :
    unifCount s (unifShiftAtTime t u) = unifCount (t + s) u - unifCount t u := by
  have hcomp : unifCount s (unifShiftAtTime t u) =
      renewalCountNat (fun k w ↦ unifWaitNN k (unifShiftAtTime t w)) s u := by
    rw [unifCount_def]
    exact (renewalCountNat_comp (T := unifWaitNN) (unifShiftAtTime t) s u).symm
  have hfun : (fun k (w : UnifSample V) ↦ unifWaitNN k (unifShiftAtTime t w)) =
      renewalRestart (unifWaitNN (V := V)) t := by
    funext k w
    exact unifWaitNN_unifShiftAtTime t k w
  rw [hcomp, hfun, unifCount_def, unifCount_def]
  exact renewalCountNat_renewalRestart ht t s

/-- Chronological mark lists split additively across `t` and `t + s` via `unifShiftAtTime`. -/
theorem unifMarkList_add_eq {V : Type*} {t s : ℝ≥0} {u : UnifSample V}
    (ht : Tendsto (fun n ↦ arrival unifWaitNN n u) atTop atTop) :
    unifMarkList (t + s) u = unifMarkList t u ++ unifMarkList s (unifShiftAtTime t u) := by
  have hmono : unifCount t u ≤ unifCount (t + s) u := by
    rw [unifCount_def, unifCount_def]
    exact monotone_renewalCountNat unifWaitNN u le_self_add
  have hlen : (unifMarkList (t + s) u).length =
      (unifMarkList t u ++ unifMarkList s (unifShiftAtTime t u)).length := by
    simp [List.length_append, length_unifMarkList, unifCount_unifShiftAtTime ht]
    omega
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  have hi_ts : i < unifCount (t + s) u := by simpa [length_unifMarkList] using hi1
  rw [getElem_unifMarkList _ _ _ hi1]
  by_cases hi_t : i < unifCount t u
  · have hi_left : i < (unifMarkList t u).length := by simpa [length_unifMarkList] using hi_t
    rw [List.getElem_append_left hi_left, getElem_unifMarkList _ _ _ hi_left]
  · have hi_left : (unifMarkList t u).length ≤ i := by
      simpa [length_unifMarkList] using Nat.le_of_not_lt hi_t
    have hi_sub : i - (unifMarkList t u).length <
        (unifMarkList s (unifShiftAtTime t u)).length := by
      simp only [length_unifMarkList, unifCount_unifShiftAtTime ht]
      omega
    rw [List.getElem_append_right hi_left, getElem_unifMarkList _ _ _ hi_sub]
    simp only [length_unifMarkList, unifShiftAtTime_apply]
    congr 2
    omega

/-- At time `0`, `unifShiftAtTime 0 u = u` whenever the initial wait is strictly positive and all
inter-arrival times are nonnegative. -/
theorem unifShiftAtTime_zero {V : Type*} {u : UnifSample V} (h0 : 0 < (u 0).1)
    (hpos : ∀ k : ℕ, 0 ≤ (u k).1) :
    unifShiftAtTime 0 u = u := by
  have hcnt : unifCount 0 u = 0 := by
    rw [unifCount_def]
    by_cases ht : Tendsto (fun n ↦ arrival unifWaitNN n u) atTop atTop
    · refine (renewalCountNat_eq_iff ht).2 ⟨by simp, ?_⟩
      simpa [arrival_def, unifWaitNN_apply] using Real.toNNReal_pos.mpr h0
    · exact renewalCountNat_eq_zero_of_not_tendsto unifWaitNN ht 0
  funext k
  simp only [unifShiftAtTime_apply, hcnt, zero_add]
  cases k with
  | zero =>
    have hex : renewalExcess unifWaitNN 0 u = unifWaitNN 0 u := by
      simp only [renewalExcess_def, ← unifCount_def, hcnt, zero_add]
      simp [arrival_def]
    rw [renewalRestart_zero, hex, unifWaitNN_apply, Real.coe_toNNReal _ (hpos 0)]
  | succ k =>
    rw [renewalRestart_succ, ← unifCount_def, hcnt, zero_add, unifWaitNN_apply,
      Real.coe_toNNReal _ (hpos (k + 1))]

/-- Semigroup property for `unifShiftAtTime` on nonexplosive samples. -/
theorem unifShiftAtTime_add {V : Type*} {u : UnifSample V}
    (ht : Tendsto (fun n ↦ arrival unifWaitNN n u) atTop atTop) (t r : ℝ≥0) :
    unifShiftAtTime r (unifShiftAtTime t u) = unifShiftAtTime (t + r) u := by
  let u₁ := unifShiftAtTime t u
  have ht1 : Tendsto (fun n ↦ arrival unifWaitNN n u₁) atTop atTop := by
    simpa [arrival_def, unifWaitNN_unifShiftAtTime, u₁] using tendsto_arrival_renewalRestart ht t
  have hcnt_sum : unifCount t u + unifCount r u₁ = unifCount (t + r) u := by
    have hmono : unifCount t u ≤ unifCount (t + r) u := by
      rw [unifCount_def, unifCount_def]
      exact monotone_renewalCountNat unifWaitNN u le_self_add
    rw [unifCount_unifShiftAtTime ht]
    omega
  have hrestart_eq : ∀ k : ℕ,
      renewalRestart unifWaitNN r k u₁ = renewalRestart unifWaitNN (t + r) k u := fun k ↦ by
    cases k with
    | zero =>
      rw [renewalRestart_zero, renewalRestart_zero]
      have h1 : t + (r + renewalExcess unifWaitNN r u₁) =
          t + arrival unifWaitNN (unifCount r u₁ + 1) u₁ := by
        rw [unifCount_def, add_renewalExcess ht1 r]
      have h2 : t + arrival unifWaitNN (unifCount r u₁ + 1) u₁ =
          arrival unifWaitNN (unifCount t u + unifCount r u₁ + 1) u :=
        arrival_unifShiftAtTime ht (unifCount r u₁)
      have h3 : arrival unifWaitNN (unifCount t u + unifCount r u₁ + 1) u =
          t + r + renewalExcess unifWaitNN (t + r) u := by
        rw [hcnt_sum, unifCount_def, ← add_renewalExcess ht (t + r)]
      have hsum : (t + r) + renewalExcess unifWaitNN r u₁ =
          (t + r) + renewalExcess unifWaitNN (t + r) u := by
        rw [add_assoc, h1, h2, h3]
      exact add_left_cancel hsum
    | succ k =>
      rw [renewalRestart_succ, renewalRestart_succ, unifWaitNN_unifShiftAtTime,
        renewalRestart_succ]
      simp only [← unifCount_def, ← hcnt_sum, Nat.add_assoc, u₁]
  funext k
  simp only [unifShiftAtTime_apply, hrestart_eq k, ← hcnt_sum, Nat.add_assoc, u₁]

private theorem toNNReal_max_zero (x : ℝ) : Real.toNNReal (max x 0) = Real.toNNReal x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx), Real.toNNReal_zero,
      Real.toNNReal_of_nonpos (le_of_not_ge hx)]

private theorem unifWaitNN_unifTruncateAtTime_of_lt {V : Type*} [Nonempty V] (t : ℝ≥0)
    (u : UnifSample V) {k : ℕ} (hk : k < unifCount t u) :
    unifWaitNN k (unifTruncateAtTime t u) = unifWaitNN k u := by
  simp [unifWaitNN_apply, unifTruncateAtTime_apply, hk, toNNReal_max_zero]

private theorem unifWaitNN_unifTruncateAtTime_of_ge {V : Type*} [Nonempty V] (t : ℝ≥0)
    (u : UnifSample V) {k : ℕ} (hk : unifCount t u ≤ k) :
    unifWaitNN k (unifTruncateAtTime t u) = t + 1 := by
  simp only [unifWaitNN_apply, unifTruncateAtTime_apply, not_lt.mpr hk, ↓reduceIte]
  exact_mod_cast Real.toNNReal_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)

private theorem tendsto_arrival_unifTruncateAtTime {V : Type*} [Nonempty V] (t : ℝ≥0)
    (u : UnifSample V) :
    Tendsto (fun n ↦ arrival unifWaitNN n (unifTruncateAtTime t u)) atTop atTop := by
  refine tendsto_arrival_atTop_of_frequently_le (a := t + 1) (by positivity) ?_
  refine Filter.frequently_atTop.mpr fun N ↦ ⟨max N (unifCount t u), le_max_left _ _, ?_⟩
  rw [unifWaitNN_unifTruncateAtTime_of_ge t u (le_max_right _ _)]

private theorem arrival_unifTruncateAtTime_of_le {V : Type*} [Nonempty V] (t : ℝ≥0)
    (u : UnifSample V) {k : ℕ} (hk : k ≤ unifCount t u) :
    arrival unifWaitNN k (unifTruncateAtTime t u) = arrival unifWaitNN k u := by
  simp only [arrival_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact unifWaitNN_unifTruncateAtTime_of_lt t u ((Finset.mem_range.mp hj).trans_le hk)

private theorem lt_arrival_unifTruncateAtTime_of_ge {V : Type*} [Nonempty V] (t : ℝ≥0)
    (u : UnifSample V) {k : ℕ} (hk : unifCount t u ≤ k) :
    t < arrival unifWaitNN (k + 1) (unifTruncateAtTime t u) := by
  have h1 : t + 1 ≤ arrival unifWaitNN (k + 1) (unifTruncateAtTime t u) := by
    rw [arrival_succ, unifWaitNN_unifTruncateAtTime_of_ge t u hk]
    exact le_add_of_nonneg_left (by simp)
  exact lt_of_lt_of_le (lt_add_one t) h1

/-- Truncation at `t` preserves `unifCount s` for every `s ≤ t`. -/
theorem unifCount_unifTruncateAtTime_of_le {V : Type*} [Nonempty V] {s t : ℝ≥0} (hst : s ≤ t)
    (u : UnifSample V) :
    unifCount s (unifTruncateAtTime t u) = unifCount s u := by
  have ht' := tendsto_arrival_unifTruncateAtTime t u
  rw [unifCount_def, renewalCountNat_eq_iff ht']
  by_cases ht : Tendsto (fun n ↦ arrival unifWaitNN n u) atTop atTop
  · have hmono : unifCount s u ≤ unifCount t u := by
      rw [unifCount_def, unifCount_def]
      exact monotone_renewalCountNat unifWaitNN u hst
    have hbounds := (renewalCountNat_eq_iff ht).1 (unifCount_def s u).symm
    refine ⟨?_, ?_⟩
    · rw [arrival_unifTruncateAtTime_of_le t u hmono]
      exact hbounds.1
    · by_cases hlt : unifCount s u + 1 ≤ unifCount t u
      · rw [arrival_unifTruncateAtTime_of_le t u hlt]
        exact hbounds.2
      · have hge : unifCount t u ≤ unifCount s u := by omega
        exact hst.trans_lt (lt_arrival_unifTruncateAtTime_of_ge t u hge)
  · have hcs : unifCount s u = 0 := by
      rw [unifCount_def]
      exact renewalCountNat_eq_zero_of_not_tendsto unifWaitNN ht s
    have hct : unifCount t u = 0 := by
      rw [unifCount_def]
      exact renewalCountNat_eq_zero_of_not_tendsto unifWaitNN ht t
    rw [hcs, arrival_zero]
    exact ⟨by simp, hst.trans_lt (lt_arrival_unifTruncateAtTime_of_ge t u (le_of_eq hct))⟩

/-- Truncation at `t` preserves `unifMarkList s` for every `s ≤ t`. -/
theorem unifMarkList_unifTruncateAtTime_of_le {V : Type*} [Nonempty V] {s t : ℝ≥0} (hst : s ≤ t)
    (u : UnifSample V) :
    unifMarkList s (unifTruncateAtTime t u) = unifMarkList s u := by
  have hmono : unifCount s u ≤ unifCount t u := by
    rw [unifCount_def, unifCount_def]
    exact monotone_renewalCountNat unifWaitNN u hst
  rw [unifMarkList_def, unifMarkList_def]
  refine List.ext_getElem (by simp [unifCount_unifTruncateAtTime_of_le hst]) fun i hi1 hi2 ↦ ?_
  have hi_s : i < unifCount s u := by
    simpa [unifCount_unifTruncateAtTime_of_le hst] using hi1
  have hi_t : i < unifCount t u := hi_s.trans_le hmono
  simp [unifCount_unifTruncateAtTime_of_le hst, unifTruncateAtTime_apply, hi_t]

/-- Truncation at `t` preserves `unifRings s` for every `s ≤ t`. -/
theorem unifRings_unifTruncateAtTime_of_le {V : Type*} [Nonempty V] {s t : ℝ≥0} (hst : s ≤ t)
    (u : UnifSample V) :
    unifRings s (unifTruncateAtTime t u) = unifRings s u := by
  have hmono : unifCount s u ≤ unifCount t u := by
    rw [unifCount_def, unifCount_def]
    exact monotone_renewalCountNat unifWaitNN u hst
  rw [unifRings_def, unifRings_def]
  refine List.ext_getElem (by simp [unifCount_unifTruncateAtTime_of_le hst]) fun i hi1 hi2 ↦ ?_
  have hi_s : i < unifCount s u := by
    simpa [unifCount_unifTruncateAtTime_of_le hst] using hi1
  have hi_t : i < unifCount t u := hi_s.trans_le hmono
  have hi1_t : i + 1 ≤ unifCount t u := Nat.succ_le_of_lt hi_t
  simp only [List.getElem_ofFn, arrival_unifTruncateAtTime_of_le t u hi1_t,
    unifTruncateAtTime_apply, hi_t, ↓reduceIte]

/-! ### Measure preservation and past-future independence at deterministic times -/

private lemma map_swap23_prod {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure γ) (ν₁ : Measure β) (ν₂ : Measure δ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun z : (α × γ) × (β × δ) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  let swap23 : (α × γ) × (β × δ) → (α × β) × (γ × δ) :=
    fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))
  have hswap : Measurable swap23 :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
  rw [Measure.map_apply hswap (MeasurableSet.prod hU hV),
    Measure.prod_apply (hswap (MeasurableSet.prod hU hV))]
  have hsec : ∀ x : α × γ,
      (ν₁.prod ν₂) (Prod.mk x ⁻¹' (swap23 ⁻¹' (U ×ˢ V))) =
        ν₁ (Prod.mk x.1 ⁻¹' U) * ν₂ (Prod.mk x.2 ⁻¹' V) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' (swap23 ⁻¹' (U ×ˢ V)) =
        (Prod.mk x.1 ⁻¹' U) ×ˢ (Prod.mk x.2 ⁻¹' V) := by
      ext y
      simp [swap23]
    rw [hpre, Measure.prod_prod]
  simp_rw [hsec]
  have hm : Measurable fun x : α × γ ↦ ν₁ (Prod.mk x.1 ⁻¹' U) * ν₂ (Prod.mk x.2 ⁻¹' V) :=
    ((measurable_measure_prodMk_left hU).comp measurable_fst).mul
      ((measurable_measure_prodMk_left hV).comp measurable_snd)
  rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
  have hinner : ∀ a : α, ∫⁻ c : γ, ν₁ (Prod.mk a ⁻¹' U) * ν₂ (Prod.mk c ⁻¹' V) ∂μ₂ =
      ν₁ (Prod.mk a ⁻¹' U) * (μ₂.prod ν₂) V := fun a ↦ by
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hV), ← Measure.prod_apply hV]
  simp_rw [hinner, lintegral_mul_const _ (measurable_measure_prodMk_left hU),
    ← Measure.prod_apply hU]

private lemma restrict_prod_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : Set α) :
    (μ.restrict S).prod ν = (μ.prod ν).restrict (S ×ˢ Set.univ) := by
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.prod hA hB), Set.prod_inter_prod, Set.inter_univ,
    Measure.prod_prod, Measure.restrict_apply hA]

private noncomputable def prodWaitNN (k : ℕ) (ts : ℕ → ℝ) : ℝ≥0 :=
  Real.toNNReal (ts k)

private lemma measurable_prodWaitNN (k : ℕ) : Measurable (prodWaitNN k) :=
  (measurable_pi_apply k).real_toNNReal

private noncomputable def prodCnt (t : ℝ≥0) (ts : ℕ → ℝ) : ℕ :=
  renewalCountNat prodWaitNN t ts

private lemma measurable_prodCnt (t : ℝ≥0) : Measurable (prodCnt t) :=
  measurable_renewalCountNat measurable_prodWaitNN t

private noncomputable def prodJoinT (p : ℝ × (ℕ → ℝ≥0)) : ℕ → ℝ
  | 0 => p.1
  | k + 1 => (p.2 k : ℝ)

private lemma measurable_prodJoinT : Measurable prodJoinT :=
  measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | zero => exact measurable_fst
    | succ k => exact ((measurable_pi_apply k).comp measurable_snd).coe_nnreal_real

private noncomputable def prodExcessTail (t : ℝ≥0) (ts : ℕ → ℝ) : ℝ × (ℕ → ℝ≥0) :=
  ((renewalExcess prodWaitNN t ts : ℝ), renewalUnusedTail prodWaitNN t ts)

private lemma measurable_prodExcessTail (t : ℝ≥0) : Measurable (prodExcessTail t) :=
  (measurable_renewalExcess measurable_prodWaitNN t).coe_nnreal_real.prodMk
    (measurable_renewalUnusedTail measurable_prodWaitNN t)

private lemma prodCnt_unifToProdEquiv {V : Type*} [MeasurableSpace V] (t : ℝ≥0)
    (p : (ℕ → ℝ) × (ℕ → V)) :
    unifCount t ((unifToProdEquiv V).symm p) = prodCnt t p.1 := by
  rcases p with ⟨ts, ms⟩
  have hw : ∀ k, unifWaitNN k ((unifToProdEquiv V).symm (ts, ms)) = prodWaitNN k ts := fun k ↦ by
    simp [unifWaitNN_apply, unifToProdEquiv_symm_apply, prodWaitNN]
  have harr : ∀ n, arrival unifWaitNN n ((unifToProdEquiv V).symm (ts, ms)) =
      arrival prodWaitNN n ts := fun n ↦ by
    simp only [arrival_def, hw]
  have hfun : (fun n ↦ arrival unifWaitNN n ((unifToProdEquiv V).symm (ts, ms))) =
      fun n ↦ arrival prodWaitNN n ts := funext harr
  rw [unifCount_def]
  dsimp only [prodCnt]
  rw [renewalCountNat_def, renewalCountNat_def, renewalCount_def, renewalCount_def]
  simp only [harr]
  rw [hfun]

private lemma iIndepFun_prodWaitNN {V : Type*} [Fintype V] [Nonempty V] :
    iIndepFun prodWaitNN (unifTimeMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure (Fintype.card V : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr Fintype.card_pos)
  rw [unifTimeMeasure_def]
  exact iIndepFun_infinitePi fun _ ↦ measurable_real_toNNReal

private lemma hasLaw_prodWaitNN_expMeasure {V : Type*} [Fintype V] [Nonempty V] (k : ℕ) :
    HasLaw (fun ts : ℕ → ℝ ↦ ((prodWaitNN k ts : ℝ≥0) : ℝ))
      (expMeasure ((Fintype.card V : ℝ≥0) : ℝ)) (unifTimeMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure (Fintype.card V : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr Fintype.card_pos)
  let _ := isProbabilityMeasure_unifTimeMeasure V
  have hm : Measurable fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ) :=
    measurable_real_toNNReal.coe_nnreal_real
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure (Fintype.card V : ℝ)]
      id := by
    filter_upwards [ae_pos_expMeasure (Fintype.card V : ℝ)] with x hx
    exact Real.coe_toNNReal x hx.le
  refine ⟨(measurable_prodWaitNN k).coe_nnreal_real.aemeasurable, ?_⟩
  change (unifTimeMeasure V).map
      ((fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) ∘ fun ts : ℕ → ℝ ↦ ts k) =
    expMeasure ((Fintype.card V : ℝ≥0) : ℝ)
  rw [← Measure.map_map hm (measurable_pi_apply k), unifTimeMeasure_def,
    Measure.infinitePi_map_eval, Measure.map_congr hae, Measure.map_id, NNReal.coe_natCast]

private lemma ae_pos_unifTimeMeasure {V : Type*} [Fintype V] [Nonempty V] :
    ∀ᵐ ts ∂(unifTimeMeasure V), ∀ k : ℕ, 0 < ts k := by
  let _ : IsProbabilityMeasure (expMeasure (Fintype.card V : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr Fintype.card_pos)
  refine ae_all_iff.mpr fun k ↦ ?_
  have hmap : (unifTimeMeasure V).map (fun ts : ℕ → ℝ ↦ ts k) =
      expMeasure (Fintype.card V : ℝ) := by
    rw [unifTimeMeasure_def, Measure.infinitePi_map_eval]
  have hpos := ae_pos_expMeasure (Fintype.card V : ℝ)
  rw [← hmap] at hpos
  exact ae_of_ae_map (measurable_pi_apply k).aemeasurable hpos

private lemma map_prod_slice_factorization (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] (t : ℝ≥0) (n : ℕ) {Dn : Set ((Fin n → ℝ≥0) × (Fin n → V))}
    (hDn : MeasurableSet Dn) {C : Set ((ℕ → ℝ) × (ℕ → V))} (hC : MeasurableSet C) :
    let xPast : (ℕ → ℝ) × (ℕ → V) → (Fin n → ℝ≥0) × (Fin n → V) := fun p ↦
      (fun i ↦ prodWaitNN i.1 p.1, fun i ↦ p.2 i.1)
    let xFut : (ℕ → ℝ) × (ℕ → V) → (ℕ → ℝ) × (ℕ → V) := fun p ↦
      (prodJoinT (prodExcessTail t p.1), fun k ↦ p.2 (n + k))
    ((unifTimeMeasure V).prod (unifMarkMeasure V))
        (xPast ⁻¹' Dn ∩ {p | prodCnt t p.1 = n} ∩ xFut ⁻¹' C) =
      ((unifTimeMeasure V).prod (unifMarkMeasure V)) (xPast ⁻¹' Dn ∩ {p | prodCnt t p.1 = n}) *
        ((unifTimeMeasure V).prod (unifMarkMeasure V)) C := by
  intro xPast xFut
  let _ := isProbabilityMeasure_unifTimeMeasure V
  let _ : IsProbabilityMeasure (expMeasure ((Fintype.card V : ℝ≥0) : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr (by exact_mod_cast Fintype.card_pos))
  have hT₀ : ∀ k, Measurable (prodWaitNN k) := measurable_prodWaitNN
  have hindep_T₀ : iIndepFun prodWaitNN (unifTimeMeasure V) := iIndepFun_prodWaitNN
  have hlaw_T₀ : ∀ k, HasLaw (fun ts ↦ (prodWaitNN k ts : ℝ))
      (expMeasure ((Fintype.card V : ℝ≥0) : ℝ)) (unifTimeMeasure V) :=
    hasLaw_prodWaitNN_expMeasure
  have hcnt : Measurable (prodCnt t) := measurable_prodCnt t
  have hexcessTail : Measurable (prodExcessTail t) := measurable_prodExcessTail t
  have hjoinT : Measurable prodJoinT := measurable_prodJoinT
  let timePref : (ℕ → ℝ) → (Fin n → ℝ≥0) := fun ts i ↦ prodWaitNN i.1 ts
  have htimePref : Measurable timePref := measurable_pi_iff.mpr fun i ↦ hT₀ i.1
  let L : Measure (ℝ × (ℕ → ℝ≥0)) :=
    (expMeasure (Fintype.card V : ℝ≥0)).prod
      (Measure.infinitePi fun _ : ℕ ↦ (unifTimeMeasure V).map (prodWaitNN 0))
  have hlaw_join :=
    @map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
      (ℕ → ℝ) _ (unifTimeMeasure V) prodWaitNN (Fintype.card V : ℝ≥0) hT₀ hindep_T₀ hlaw_T₀
  have hmap_excess : (unifTimeMeasure V).map (prodExcessTail t) = L := by
    ext D hD
    rw [Measure.map_apply hexcessTail hD]
    have hpart : prodExcessTail t ⁻¹' D =
        ⋃ m : ℕ, (prodExcessTail t ⁻¹' D ∩ {ts | prodCnt t ts = m}) := by
      ext ts
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨prodCnt t ts, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [hpart, measure_iUnion]
    · have hterm : ∀ m : ℕ,
          unifTimeMeasure V (prodExcessTail t ⁻¹' D ∩ {ts | prodCnt t ts = m}) =
            unifTimeMeasure V {ts | prodCnt t ts = m} * L D := fun m ↦ by
        have hs := hlaw_join m MeasurableSet.univ t
        have hset : {ts : ℕ → ℝ |
            (fun i : Fin m ↦ prodWaitNN i ts) ∈ (Set.univ : Set (Fin m → ℝ≥0)) ∧
            renewalCountNat prodWaitNN t ts = m} = {ts | prodCnt t ts = m} := by
          ext ts; simp [prodCnt]
        rw [hset] at hs
        have h1 := congrArg (fun ν : Measure (ℝ × (ℕ → ℝ≥0)) ↦ ν D) hs
        change ((unifTimeMeasure V).restrict {ts | prodCnt t ts = m}).map (prodExcessTail t) D =
            (unifTimeMeasure V {ts | prodCnt t ts = m} • L) D at h1
        rw [Measure.map_apply hexcessTail hD, Measure.restrict_apply (hexcessTail hD),
          smul_apply, smul_eq_mul] at h1
        exact h1
      simp_rw [hterm, ENNReal.tsum_mul_right]
      have hsum1 : ∑' m : ℕ, unifTimeMeasure V {ts | prodCnt t ts = m} = 1 := by
        rw [← measure_iUnion]
        · have huniv : (⋃ m : ℕ, {ts : ℕ → ℝ | prodCnt t ts = m}) = Set.univ := by
            ext ts; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨prodCnt t ts, rfl⟩⟩
          rw [huniv, measure_univ]
        · intro i j hij
          exact Set.disjoint_left.mpr fun ts hi hj ↦ hij (hi.symm.trans hj)
        · intro m; exact hcnt (measurableSet_singleton m)
      rw [hsum1, one_mul]
    · intro i j hij
      exact Set.disjoint_left.mpr fun ts hi hj ↦ hij (hi.2.symm.trans hj.2)
    · intro m; exact (hexcessTail hD).inter (hcnt (measurableSet_singleton m))
  have hL_map : L.map prodJoinT = unifTimeMeasure V := by
    have hid := @identDistrib_renewalRestart_of_expMeasure (ℕ → ℝ) _ (unifTimeMeasure V)
      prodWaitNN (Fintype.card V : ℝ≥0) hT₀ hindep_T₀ hlaw_T₀ t
    have hcoe : Measurable fun (f : ℕ → ℝ≥0) (k : ℕ) ↦ (f k : ℝ) :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).coe_nnreal_real
    have hcomp := hid.comp hcoe
    have hae : (fun ts k ↦ (prodWaitNN k ts : ℝ)) =ᵐ[unifTimeMeasure V] id := by
      filter_upwards [ae_pos_unifTimeMeasure] with ts hts
      funext k
      exact Real.coe_toNNReal (ts k) (hts k).le
    have hmap_id : (unifTimeMeasure V).map (fun ts k ↦ (prodWaitNN k ts : ℝ)) =
        unifTimeMeasure V := by
      rw [Measure.map_congr hae, Measure.map_id]
    have hmap_shift :
        (unifTimeMeasure V).map (fun ts k ↦ (renewalRestart prodWaitNN t k ts : ℝ)) =
        unifTimeMeasure V :=
      hcomp.map_eq.trans hmap_id
    have hshift_eq : prodJoinT ∘ prodExcessTail t =
        fun ts k ↦ (renewalRestart prodWaitNN t k ts : ℝ) := by
      funext ts k
      cases k with
      | zero => simp [prodJoinT, prodExcessTail, renewalRestart_zero]
      | succ k => simp [prodJoinT, prodExcessTail, renewalRestart_succ, renewalUnusedTail_apply,
          Nat.add_right_comm]
    rw [← hmap_excess, Measure.map_map hjoinT hexcessTail, hshift_eq, hmap_shift]
  let μTn := (unifTimeMeasure V).restrict {ts | prodCnt t ts = n}
  let ΦT : (ℕ → ℝ) → (Fin n → ℝ≥0) × (ℕ → ℝ) :=
    fun ts ↦ (timePref ts, prodJoinT (prodExcessTail t ts))
  have hΦT : Measurable ΦT := htimePref.prodMk (hjoinT.comp hexcessTail)
  have hμTn_map : μTn.map ΦT = (μTn.map timePref).prod (unifTimeMeasure V) := by
    refine (Measure.prod_eq fun B C₁ hB hC₁ ↦ ?_).symm
    rw [Measure.map_apply hΦT (MeasurableSet.prod hB hC₁), Measure.map_apply htimePref hB]
    have hs := hlaw_join n hB t
    have h1 := congrArg (fun ν : Measure (ℝ × (ℕ → ℝ≥0)) ↦ ν (prodJoinT ⁻¹' C₁)) hs
    have hleft : ((unifTimeMeasure V).restrict {ts | timePref ts ∈ B ∧ prodCnt t ts = n}).map
          (prodExcessTail t) (prodJoinT ⁻¹' C₁) =
        μTn (ΦT ⁻¹' (B ×ˢ C₁)) := by
      rw [Measure.map_apply hexcessTail (hjoinT hC₁),
        Measure.restrict_apply (hexcessTail (hjoinT hC₁)),
        Measure.restrict_apply (hΦT (MeasurableSet.prod hB hC₁))]
      congr 1
      ext ts
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, ΦT,
        timePref]
      tauto
    have hright : (unifTimeMeasure V {ts | timePref ts ∈ B ∧ prodCnt t ts = n} • L)
          (prodJoinT ⁻¹' C₁) =
        μTn (timePref ⁻¹' B) * unifTimeMeasure V C₁ := by
      rw [smul_apply, smul_eq_mul, ← Measure.map_apply hjoinT hC₁, hL_map,
        Measure.restrict_apply (htimePref hB)]
      rfl
    rw [← hleft, ← hright]
    exact h1
  let markPref : (ℕ → V) → (Fin n → V) := fun ms i ↦ ms i.1
  let markShift : (ℕ → V) → (ℕ → V) := fun ms k ↦ ms (n + k)
  have hmarkPref : Measurable markPref := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmarkShift : Measurable markShift :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + k)
  have hmark_indep : IndepFun markPref markShift (unifMarkMeasure V) := by
    have hindep : iIndepFun (fun (k : ℕ) (ms : ℕ → V) ↦ ms k) (unifMarkMeasure V) := by
      rw [unifMarkMeasure_def]
      exact iIndepFun_infinitePi fun _ ↦ measurable_id
    have hblocks := hindep.indepFun_set (Set.Iio n) (Set.Ici n) (Set.Iio_disjoint_Ici le_rfl)
      fun k ↦ measurable_pi_apply k
    have h1 : Measurable fun (z : Set.Iio n → V) (i : Fin n) ↦ z ⟨i.1, i.2⟩ :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio n)
    have h2 : Measurable fun (z : Set.Ici n → V) (k : ℕ) ↦ z ⟨n + k, Nat.le_add_right n k⟩ :=
      measurable_pi_iff.mpr fun k ↦
        measurable_pi_apply (⟨n + k, Nat.le_add_right n k⟩ : Set.Ici n)
    exact hblocks.comp h1 h2
  have hmark_mp : (unifMarkMeasure V).map markShift = unifMarkMeasure V := by
    rw [unifMarkMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (add_right_injective n)
  let ΦM : (ℕ → V) → (Fin n → V) × (ℕ → V) := fun ms ↦ (markPref ms, markShift ms)
  have hΦM : Measurable ΦM := hmarkPref.prodMk hmarkShift
  have hμM_map : (unifMarkMeasure V).map ΦM =
      ((unifMarkMeasure V).map markPref).prod (unifMarkMeasure V) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmarkPref.aemeasurable hmarkShift.aemeasurable).mp
      hmark_indep, hmark_mp]
  let ρn := μTn.prod (unifMarkMeasure V)
  have hρn_eq : ρn = ((unifTimeMeasure V).prod (unifMarkMeasure V)).restrict
      {p : (ℕ → ℝ) × (ℕ → V) | prodCnt t p.1 = n} := by
    have hset : {ts : ℕ → ℝ | prodCnt t ts = n} ×ˢ (Set.univ : Set (ℕ → V)) =
        {p : (ℕ → ℝ) × (ℕ → V) | prodCnt t p.1 = n} := by
      ext ⟨ts, ms⟩; simp
    rw [← hset]
    exact restrict_prod_univ (unifTimeMeasure V) (unifMarkMeasure V)
      {ts : ℕ → ℝ | prodCnt t ts = n}
  have hmp_prod : MeasurePreserving (Prod.map ΦT ΦM) ρn
      (((μTn.map timePref).prod (unifTimeMeasure V)).prod
        (((unifMarkMeasure V).map markPref).prod (unifMarkMeasure V))) :=
    (⟨hΦT, hμTn_map⟩ : MeasurePreserving ΦT μTn _).prod
      (⟨hΦM, hμM_map⟩ : MeasurePreserving ΦM (unifMarkMeasure V) _)
  let swap23 : ((Fin n → ℝ≥0) × (ℕ → ℝ)) × ((Fin n → V) × (ℕ → V)) →
      ((Fin n → ℝ≥0) × (Fin n → V)) × ((ℕ → ℝ) × (ℕ → V)) :=
    fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))
  have hswap23 : MeasurePreserving swap23
      (((μTn.map timePref).prod (unifTimeMeasure V)).prod
        (((unifMarkMeasure V).map markPref).prod (unifMarkMeasure V)))
      (((μTn.map timePref).prod ((unifMarkMeasure V).map markPref)).prod
        ((unifTimeMeasure V).prod (unifMarkMeasure V))) :=
    ⟨((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)),
      map_swap23_prod _ _ _ _⟩
  have hjoint := hswap23.comp hmp_prod
  have hcomp_eq : swap23 ∘ Prod.map ΦT ΦM = fun p ↦ (xPast p, xFut p) := by
    funext ⟨ts, ms⟩
    rfl
  have hxPast_meas : Measurable xPast :=
    (htimePref.comp measurable_fst).prodMk (hmarkPref.comp measurable_snd)
  have hxFut_meas : Measurable xFut :=
    ((hjoinT.comp hexcessTail).comp measurable_fst).prodMk (hmarkShift.comp measurable_snd)
  have hxPast_map :
      ρn.map xPast = (μTn.map timePref).prod ((unifMarkMeasure V).map markPref) := by
    change ρn.map (Prod.map timePref markPref) = _
    exact ((⟨htimePref, rfl⟩ : MeasurePreserving timePref μTn _).prod
      (⟨hmarkPref, rfl⟩ : MeasurePreserving markPref (unifMarkMeasure V) _)).map_eq
  have hprod_meas := congrArg (fun ν ↦ ν (Dn ×ˢ C)) hjoint.map_eq
  rw [hcomp_eq, Measure.map_apply (hxPast_meas.prodMk hxFut_meas) (MeasurableSet.prod hDn hC),
    Measure.prod_prod, ← hxPast_map, Measure.map_apply hxPast_meas hDn, hρn_eq,
    Measure.restrict_apply ((hxPast_meas.prodMk hxFut_meas) (MeasurableSet.prod hDn hC)),
    Measure.restrict_apply (hxPast_meas hDn)] at hprod_meas
  have hset_eq : (fun p ↦ (xPast p, xFut p)) ⁻¹' (Dn ×ˢ C) ∩ {p | prodCnt t p.1 = n} =
      xPast ⁻¹' Dn ∩ {p | prodCnt t p.1 = n} ∩ xFut ⁻¹' C := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
    tauto
  rw [hset_eq] at hprod_meas
  exact hprod_meas

private lemma unifShiftAtTime_conj {V : Type*} [MeasurableSpace V] (t : ℝ≥0)
    (p : (ℕ → ℝ) × (ℕ → V)) :
    unifToProdEquiv V (unifShiftAtTime t ((unifToProdEquiv V).symm p)) =
      (fun k ↦ (renewalRestart prodWaitNN t k p.1 : ℝ), fun k ↦ p.2 (prodCnt t p.1 + k)) := by
  rcases p with ⟨ts, ms⟩
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp only [unifToProdEquiv_apply, unifTimes_apply, unifShiftAtTime_apply]
    congr 1
    cases k with
    | zero =>
      simp [renewalRestart_zero, renewalExcess_def, ← unifCount_def, prodCnt_unifToProdEquiv,
        arrival_def, unifWaitNN_apply, prodWaitNN, prodCnt]
    | succ k =>
      simp [renewalRestart_succ, ← unifCount_def, prodCnt_unifToProdEquiv, unifWaitNN_apply,
        prodWaitNN, prodCnt]
  · simp [unifMarks_apply, unifShiftAtTime_apply, prodCnt_unifToProdEquiv]

private lemma map_unifShiftAtTime {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    (t : ℝ≥0) :
    (unifClockMeasure V).map (unifShiftAtTime (V := V) t) = unifClockMeasure V := by
  let _ := isProbabilityMeasure_unifTimeMeasure V
  let e := unifToProdEquiv V
  let prodShift : (ℕ → ℝ) × (ℕ → V) → (ℕ → ℝ) × (ℕ → V) := fun p ↦
    (fun k ↦ (renewalRestart prodWaitNN t k p.1 : ℝ), fun k ↦ p.2 (prodCnt t p.1 + k))
  have hconj : ⇑e ∘ unifShiftAtTime t ∘ ⇑e.symm = prodShift :=
    funext (unifShiftAtTime_conj t)
  have hprodShift_meas : Measurable prodShift := by
    rw [← hconj]
    exact e.measurable.comp ((measurable_unifShiftAtTime t).comp e.symm.measurable)
  have hcnt : Measurable (prodCnt t) := measurable_prodCnt t
  have hprodShift_mp : ((unifTimeMeasure V).prod (unifMarkMeasure V)).map prodShift =
      (unifTimeMeasure V).prod (unifMarkMeasure V) := by
    ext C hC
    rw [Measure.map_apply hprodShift_meas hC]
    have hpart : prodShift ⁻¹' C = ⋃ n : ℕ, (prodShift ⁻¹' C ∩ {p | prodCnt t p.1 = n}) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hp ↦ ⟨prodCnt t p.1, hp, rfl⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
    rw [hpart, measure_iUnion]
    · have hterm : ∀ n : ℕ, ((unifTimeMeasure V).prod (unifMarkMeasure V))
            (prodShift ⁻¹' C ∩ {p | prodCnt t p.1 = n}) =
          ((unifTimeMeasure V).prod (unifMarkMeasure V)) {p | prodCnt t p.1 = n} *
            ((unifTimeMeasure V).prod (unifMarkMeasure V)) C := fun n ↦ by
        let xPast : (ℕ → ℝ) × (ℕ → V) → (Fin n → ℝ≥0) × (Fin n → V) := fun p ↦
          (fun i ↦ prodWaitNN i.1 p.1, fun i ↦ p.2 i.1)
        let xFut : (ℕ → ℝ) × (ℕ → V) → (ℕ → ℝ) × (ℕ → V) := fun p ↦
          (prodJoinT (prodExcessTail t p.1), fun k ↦ p.2 (n + k))
        have hslice := map_prod_slice_factorization V t n MeasurableSet.univ hC
        have hset1 : prodShift ⁻¹' C ∩ {p | prodCnt t p.1 = n} =
            xPast ⁻¹' Set.univ ∩ {p | prodCnt t p.1 = n} ∩ xFut ⁻¹' C := by
          ext ⟨ts, ms⟩
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.preimage_univ,
            Set.univ_inter]
          refine ⟨fun ⟨hc, hn⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hc⟩ ↦ ⟨?_, hn⟩⟩
          · convert hc using 1
            refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
            · cases k with
              | zero => simp [xFut, prodJoinT, prodExcessTail, prodShift, renewalRestart_zero]
              | succ k => simp [xFut, prodJoinT, prodExcessTail, prodShift, renewalRestart_succ,
                  renewalUnusedTail_apply, Nat.add_right_comm]
            · simp [xFut, prodShift, hn]
          · convert hc using 1
            refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
            · cases k with
              | zero => simp [xFut, prodJoinT, prodExcessTail, prodShift, renewalRestart_zero]
              | succ k => simp [xFut, prodJoinT, prodExcessTail, prodShift, renewalRestart_succ,
                  renewalUnusedTail_apply, Nat.add_right_comm]
            · simp [xFut, prodShift, hn]
        rw [hset1]
        simpa using hslice
      simp_rw [hterm, ENNReal.tsum_mul_right]
      have hsum1 : ∑' n : ℕ, ((unifTimeMeasure V).prod (unifMarkMeasure V))
          {p | prodCnt t p.1 = n} = 1 := by
        rw [← measure_iUnion]
        · have huniv : (⋃ n : ℕ, {p : (ℕ → ℝ) × (ℕ → V) | prodCnt t p.1 = n}) = Set.univ := by
            ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨prodCnt t p.1, rfl⟩⟩
          rw [huniv, measure_univ]
        · intro i j hij
          exact Set.disjoint_left.mpr fun p hi hj ↦ hij (hi.symm.trans hj)
        · intro n; exact (hcnt.comp measurable_fst) (measurableSet_singleton n)
      rw [hsum1, one_mul]
    · intro i j hij
      exact Set.disjoint_left.mpr fun p hi hj ↦ hij (hi.2.symm.trans hj.2)
    · intro n
      exact (hprodShift_meas hC).inter ((hcnt.comp measurable_fst) (measurableSet_singleton n))
  have hcomp_symm : unifShiftAtTime t ∘ ⇑e.symm = ⇑e.symm ∘ prodShift := by
    funext p
    have h1 := congrArg (fun f ↦ e.symm (f p)) hconj
    simpa [Function.comp_apply] using h1
  calc (unifClockMeasure V).map (unifShiftAtTime t)
      = (((unifTimeMeasure V).prod (unifMarkMeasure V)).map ⇑e.symm).map
          (unifShiftAtTime t) := by
        rw [(measurePreserving_prodToUnif V).map_eq]
    _ = ((unifTimeMeasure V).prod (unifMarkMeasure V)).map (unifShiftAtTime t ∘ ⇑e.symm) :=
        Measure.map_map (measurable_unifShiftAtTime t) e.symm.measurable
    _ = ((unifTimeMeasure V).prod (unifMarkMeasure V)).map (⇑e.symm ∘ prodShift) := by
        rw [hcomp_symm]
    _ = (((unifTimeMeasure V).prod (unifMarkMeasure V)).map prodShift).map ⇑e.symm :=
        (Measure.map_map e.symm.measurable hprodShift_meas).symm
    _ = ((unifTimeMeasure V).prod (unifMarkMeasure V)).map ⇑e.symm := by rw [hprodShift_mp]
    _ = unifClockMeasure V := (measurePreserving_prodToUnif V).map_eq

/-- **Continuous-time renewal shift stationarity**: `unifShiftAtTime t` preserves
`unifClockMeasure V`. -/
theorem measurePreserving_unifShiftAtTime (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] (t : ℝ≥0) :
    MeasurePreserving (unifShiftAtTime (V := V) t) (unifClockMeasure V) (unifClockMeasure V) :=
  ⟨measurable_unifShiftAtTime t, map_unifShiftAtTime t⟩

/-- **Past-future independence**: under `unifClockMeasure V`, the truncated past
`unifTruncateAtTime t` is independent of the restarted future `unifShiftAtTime t`. -/
theorem indepFun_unifTruncate_shift (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    (t : ℝ≥0) :
    IndepFun (unifTruncateAtTime (V := V) t) (unifShiftAtTime (V := V) t)
      (unifClockMeasure V) := by
  let _ := isProbabilityMeasure_unifTimeMeasure V
  let e := unifToProdEquiv V
  have hcnt : Measurable (prodCnt t) := measurable_prodCnt t
  have hcnt_eq : ∀ p : (ℕ → ℝ) × (ℕ → V), unifCount t (e.symm p) = prodCnt t p.1 :=
    prodCnt_unifToProdEquiv t
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  let trProd : (ℕ → ℝ) × (ℕ → V) → UnifSample V := fun p ↦ unifTruncateAtTime t (e.symm p)
  let shProd : (ℕ → ℝ) × (ℕ → V) → (ℕ → ℝ) × (ℕ → V) := fun p ↦
    e (unifShiftAtTime t (e.symm p))
  have htrProd : Measurable trProd := (measurable_unifTruncateAtTime t).comp e.symm.measurable
  have hshProd : Measurable shProd :=
    e.measurable.comp ((measurable_unifShiftAtTime t).comp e.symm.measurable)
  let C : Set ((ℕ → ℝ) × (ℕ → V)) := e.symm ⁻¹' B
  have hC : MeasurableSet C := e.symm.measurable hB
  have hsh_pre : shProd ⁻¹' C = (unifShiftAtTime t ∘ ⇑e.symm) ⁻¹' B := by
    ext p
    simp [shProd, C, e.symm_apply_apply]
  have hLHS : unifClockMeasure V (unifTruncateAtTime t ⁻¹' A ∩ unifShiftAtTime t ⁻¹' B) =
      ((unifTimeMeasure V).prod (unifMarkMeasure V)) (trProd ⁻¹' A ∩ shProd ⁻¹' C) := by
    rw [← (measurePreserving_prodToUnif V).map_eq, Measure.map_apply e.symm.measurable
      (((measurable_unifTruncateAtTime t) hA).inter ((measurable_unifShiftAtTime t) hB)),
      Set.preimage_inter, hsh_pre]
    rfl
  have hpart : trProd ⁻¹' A ∩ shProd ⁻¹' C =
      ⋃ n : ℕ, (trProd ⁻¹' A ∩ {p | prodCnt t p.1 = n} ∩ shProd ⁻¹' C) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, hc⟩ ↦ ⟨prodCnt t p.1, ⟨ha, rfl⟩, hc⟩, fun ⟨_, ⟨ha, _⟩, hc⟩ ↦ ⟨ha, hc⟩⟩
  rw [hLHS, hpart, measure_iUnion]
  · have hterm : ∀ n : ℕ, ((unifTimeMeasure V).prod (unifMarkMeasure V))
          (trProd ⁻¹' A ∩ {p | prodCnt t p.1 = n} ∩ shProd ⁻¹' C) =
        ((unifTimeMeasure V).prod (unifMarkMeasure V)) (trProd ⁻¹' A ∩ {p | prodCnt t p.1 = n}) *
          ((unifTimeMeasure V).prod (unifMarkMeasure V)) C := fun n ↦ by
      let padPair : (Fin n → ℝ≥0) × (Fin n → V) → UnifSample V := fun ⟨v, w⟩ k ↦
        if hk : k < n then ((v ⟨k, hk⟩ : ℝ), w ⟨k, hk⟩) else ((t : ℝ) + 1, Classical.arbitrary V)
      have hpadPair : Measurable padPair := measurable_pi_iff.mpr fun k ↦ by
        by_cases hk : k < n
        · simp only [padPair, hk, ↓reduceDIte]
          exact ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp
            measurable_fst).coe_nnreal_real.prodMk
            ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_snd)
        · simp only [padPair, hk, ↓reduceDIte]
          exact measurable_const
      let Dn : Set ((Fin n → ℝ≥0) × (Fin n → V)) := padPair ⁻¹' A
      have hDn : MeasurableSet Dn := hpadPair hA
      let xPast : (ℕ → ℝ) × (ℕ → V) → (Fin n → ℝ≥0) × (Fin n → V) := fun p ↦
        (fun i ↦ prodWaitNN i.1 p.1, fun i ↦ p.2 i.1)
      let xFut : (ℕ → ℝ) × (ℕ → V) → (ℕ → ℝ) × (ℕ → V) := fun p ↦
        (prodJoinT (prodExcessTail t p.1), fun k ↦ p.2 (n + k))
      have hsliceA : trProd ⁻¹' A ∩ {p | prodCnt t p.1 = n} =
          xPast ⁻¹' Dn ∩ {p | prodCnt t p.1 = n} := by
        ext ⟨ts, ms⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Dn]
        refine ⟨fun ⟨ha, hn⟩ ↦ ⟨?_, hn⟩, fun ⟨ha, hn⟩ ↦ ⟨?_, hn⟩⟩
        · convert ha using 1
          funext k
          by_cases hk : k < n
          · simp [padPair, trProd, unifTruncateAtTime_apply, hcnt_eq, hn, hk,
              xPast, prodWaitNN, Real.coe_toNNReal', e]
          · simp [padPair, trProd, unifTruncateAtTime_apply, hcnt_eq, hn, hk]
        · convert ha using 1
          funext k
          by_cases hk : k < n
          · simp [padPair, trProd, unifTruncateAtTime_apply, hcnt_eq, hn, hk,
              xPast, prodWaitNN, Real.coe_toNNReal', e]
          · simp [padPair, trProd, unifTruncateAtTime_apply, hcnt_eq, hn, hk]
      have hsliceC : trProd ⁻¹' A ∩ {p | prodCnt t p.1 = n} ∩ shProd ⁻¹' C =
          xPast ⁻¹' Dn ∩ {p | prodCnt t p.1 = n} ∩ xFut ⁻¹' C := by
        ext ⟨ts, ms⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        have hmemA : (ts, ms) ∈ trProd ⁻¹' A ∩ {p | prodCnt t p.1 = n} ↔
            (ts, ms) ∈ xPast ⁻¹' Dn ∩ {p | prodCnt t p.1 = n} := by
          rw [hsliceA]
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq] at hmemA
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hmemA.mp h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hmemA.mpr h1, ?_⟩⟩
        · convert h2 using 1
          rw [show shProd (ts, ms) = e (unifShiftAtTime t (e.symm (ts, ms))) from rfl,
            unifShiftAtTime_conj]
          refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
          · cases k with
            | zero => simp [xFut, prodJoinT, prodExcessTail, renewalRestart_zero]
            | succ k => simp [xFut, prodJoinT, prodExcessTail, renewalRestart_succ,
                renewalUnusedTail_apply, Nat.add_right_comm]
          · simp [xFut, h1.2]
        · convert h2 using 1
          rw [show shProd (ts, ms) = e (unifShiftAtTime t (e.symm (ts, ms))) from rfl,
            unifShiftAtTime_conj]
          refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
          · cases k with
            | zero => simp [xFut, prodJoinT, prodExcessTail, renewalRestart_zero]
            | succ k => simp [xFut, prodJoinT, prodExcessTail, renewalRestart_succ,
                renewalUnusedTail_apply, Nat.add_right_comm]
          · simp [xFut, h1.2]
      rw [hsliceC, map_prod_slice_factorization V t n hDn hC, ← hsliceA]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    have hsumA : ∑' n : ℕ, ((unifTimeMeasure V).prod (unifMarkMeasure V))
        (trProd ⁻¹' A ∩ {p | prodCnt t p.1 = n}) =
        ((unifTimeMeasure V).prod (unifMarkMeasure V)) (trProd ⁻¹' A) := by
      rw [← measure_iUnion]
      · congr 1
        ext p
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨prodCnt t p.1, ha, rfl⟩⟩
      · intro i j hij
        exact Set.disjoint_left.mpr fun p hi hj ↦ hij (hi.2.symm.trans hj.2)
      · intro n
        exact (htrProd hA).inter ((hcnt.comp measurable_fst) (measurableSet_singleton n))
    have hA_eq : ((unifTimeMeasure V).prod (unifMarkMeasure V)) (trProd ⁻¹' A) =
        unifClockMeasure V (unifTruncateAtTime t ⁻¹' A) := by
      rw [← (measurePreserving_prodToUnif V).map_eq,
        Measure.map_apply e.symm.measurable ((measurable_unifTruncateAtTime t) hA)]
      rfl
    have hB_eq : ((unifTimeMeasure V).prod (unifMarkMeasure V)) C =
        unifClockMeasure V (unifShiftAtTime t ⁻¹' B) := by
      rw [← Measure.map_apply (measurable_unifShiftAtTime t) hB, map_unifShiftAtTime t,
        ← (measurePreserving_prodToUnif V).map_eq, Measure.map_apply e.symm.measurable hB]
    rw [hsumA, hA_eq, hB_eq]
  · intro i j hij
    exact Set.disjoint_left.mpr fun p hi hj ↦ hij (hi.1.2.symm.trans hj.1.2)
  · intro n
    exact ((htrProd hA).inter ((hcnt.comp measurable_fst) (measurableSet_singleton n))).inter
      (hshProd hC)

end ContinuousShift

end Papers.arxiv_2609_24056
