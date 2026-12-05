module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Molinari, Brian Block, Stephanie
   Stockar, Simona Sacone, "A PDE-Based Model of Runner Flow in Mass Participation Events",
   arXiv:2610.35206, https://arxiv.org/abs/2610.35206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Empirical Race Timing, Segment Speeds, Diffusivity, and Time-Varying Convection

Formalization under standard Lean axioms of the empirical race-data analysis, base-model
parameter definitions, validation metrics, and time-varying convection velocity from Sections 3–5
of Molinari, Block, Stockar, and Sacone, *A PDE-Based Model of Runner Flow in Mass Participation
Events* (`arXiv:2610.35206`):

1. **Runner timing tables, empirical flow, and empirical density**: `RunnerTimingTable`,
   `IsAdmissibleTimingTable`, `crossingCount`, `intervalCount`, `preStartCount`, `finishedCount`,
   `empiricalFlow`, `empiricalDensity`, monotonicity in the time window, nonnegativity, and exact
   runner partition conservation across pre-start, checkpoint intervals, and finish.
2. **Segment speeds and parametric diffusivity**: `runnerSegmentSpeed`, `meanSegmentSpeed`,
   positivity of speeds on strictly ordered checkpoints, flux-balance diffusivity recovery
   `diffusivityFromFlux`, and the hyperbolic-tangent diffusivity `tanhDiffusivity` with $C^\infty$
   regularity, explicit derivative, strict monotonicity, open-interval bounds, positivity, and
   limits at $\pm\infty$.
3. **Checkpoint error metrics and mean arrival times**: `checkpointRMSE` bridged to
   `ProbabilityTheory.sampleRMSE` and `Statistics.sampleMSE` (including minimizer equivalence and
   nonempty zero characterization), `meanDataTime`, `meanModelTime` with convex-hull bounds, and
   `percentTimeDiff` sign characterizations.
4. **Time-varying mean speed and cohort separation**: `timeWindowGroup` and `timeVaryingSpeed`
   with the exact bin-decomposition pooled-mean identity, runner-sorting permutation invariance
   (`permRunners`, `timeVaryingSpeed_permRunners`, `exists_perm_monotone_arrivalTime`), cohort
   monotonicity ("hitting the wall"), and strict over- and underestimation bounds of
   `meanSegmentSpeed` relative to extreme cohorts.
5. **Columbus-style six-checkpoint multi-runner witness**: concrete six-checkpoint
   (`0, 7, 15, 21.1, 32.2, 42.195` km) four-runner instantiation of `RunnerTimingTable` verifying
   admissibility, positive empirical flow and density, strict hour-0 / pooled / hour-2 cohort
   separation, and concrete `checkpointRMSE`, `meanDataTime`, `meanModelTime`, `percentTimeDiff`,
   and `tanhDiffusivity` evaluations.

## Main declarations

- `RunnerTimingTable`, `IsAdmissibleTimingTable`, `crossingCount`, `intervalCount`,
  `preStartCount`, `finishedCount`, `empiricalFlow`, `empiricalDensity`,
  `runner_partition_conservation`: timing-table carrier, empirical flow/density, and conservation.
- `runnerSegmentSpeed`, `meanSegmentSpeed`, `runnerSegmentSpeed_pos`, `meanSegmentSpeed_pos`:
  individual and pooled checkpoint-segment speeds.
- `diffusivityFromFlux`, `diffusivityFromFlux_eq_iff`, `tanhDiffusivity`,
  `contDiff_tanhDiffusivity`, `hasDerivAt_tanhDiffusivity`, `strictMono_tanhDiffusivity`,
  `tanhDiffusivity_mem_Ioo`, `tanhDiffusivity_pos`, `tendsto_tanhDiffusivity_atTop`,
  `tendsto_tanhDiffusivity_atBot`: flux-inversion diffusivity and smooth $\tanh$ diffusivity.
- `checkpointRMSE`, `checkpointRMSE_sq_eq_sampleMSE`,
  `isMinOn_checkpointRMSE_iff_isMinOn_sampleMSE`, `checkpointRMSE_eq_zero_iff`, `meanDataTime`,
  `meanModelTime`, `meanModelTime_mem_Icc`, `percentTimeDiff`, `percentTimeDiff_pos_iff`,
  `percentTimeDiff_neg_iff`: validation error metrics and checkpoint mean times.
- `timeWindowGroup`, `timeVaryingSpeed`, `sum_card_mul_timeVaryingSpeed`,
  `timeVaryingSpeed_lt_of_bin_faster`, `timeVaryingSpeed_lt_of_arrival_faster`,
  `exists_bin_speed_straddling_meanSegmentSpeed`, `inf'_lt_meanSegmentSpeed_lt_sup'`,
  `permRunners`, `isAdmissibleTimingTable_permRunners`, `timeVaryingSpeed_permRunners`,
  `exists_perm_monotone_arrivalTime`: time-windowed mean speed, pooled decomposition, sorting
  invariance, and cohort separation.
- `columbusSampleTable`, `columbusSampleTable_admissible`,
  `columbusSampleTable_empiricalFlow_pos`, `columbusSampleTable_empiricalDensity_pos`,
  `columbusSampleTable_cohort_separation`, `columbusSampleTable_metric_evaluations`:
  Columbus-style six-checkpoint benchmark witness.

## Source correspondence

From `root.tex`:

- `\label{sec:data}` (Eq. (19)): `RunnerTimingTable`, `IsAdmissibleTimingTable`, `crossingCount`,
  `intervalCount`, `preStartCount`, `finishedCount`, `empiricalFlow`, `empiricalDensity`,
  `runner_partition_conservation`.
- `\label{sec:spacemeanspeed}` (Eqs. (20)–(27), Table 1): `runnerSegmentSpeed`,
  `meanSegmentSpeed`, `diffusivityFromFlux`, `tanhDiffusivity`, `checkpointRMSE`, `meanDataTime`,
  `meanModelTime`, `percentTimeDiff`.
- `\label{sec:timemeanspeed}` (Table 2): `timeWindowGroup`, `timeVaryingSpeed`,
  `sum_card_mul_timeVaryingSpeed`, `timeVaryingSpeed_lt_of_bin_faster`,
  `timeVaryingSpeed_lt_of_arrival_faster`, `exists_bin_speed_straddling_meanSegmentSpeed`,
  `inf'_lt_meanSegmentSpeed_lt_sup'`, `permRunners`, `timeVaryingSpeed_permRunners`,
  `exists_perm_monotone_arrivalTime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35206

open scoped ContDiff
open PaperLib

/-! ### Section 3: Race Timing Tables, Empirical Flow, and Empirical Density -/

section DataAnalysis

/-- Empirical race checkpoint timing table storing course distances and per-runner arrival
times at every checkpoint. -/
structure RunnerTimingTable where
  /-- Number of runners in the dataset. -/
  numRunners : ℕ
  /-- Number of checkpoints along the course (including start and finish). -/
  numCheckpoints : ℕ
  /-- Cumulative distance (in km) of each checkpoint along the course. -/
  checkpointDist : Fin numCheckpoints → ℝ
  /-- Arrival time (in hr) of each runner at each checkpoint. -/
  arrivalTime : Fin numRunners → Fin numCheckpoints → ℝ

/-- Admissibility predicate for a race timing table: at least one runner, at least two
checkpoints, strictly increasing checkpoint distances, strictly increasing arrival times for
every runner, and nonnegative arrival times. -/
def IsAdmissibleTimingTable (tbl : RunnerTimingTable) : Prop :=
  0 < tbl.numRunners ∧ 2 ≤ tbl.numCheckpoints ∧ StrictMono tbl.checkpointDist ∧
    (∀ r, StrictMono (tbl.arrivalTime r)) ∧ (∀ r i, 0 ≤ tbl.arrivalTime r i)

lemma isAdmissibleTimingTable_def (tbl : RunnerTimingTable) :
    IsAdmissibleTimingTable tbl ↔
      0 < tbl.numRunners ∧ 2 ≤ tbl.numCheckpoints ∧ StrictMono tbl.checkpointDist ∧
        (∀ r, StrictMono (tbl.arrivalTime r)) ∧ (∀ r i, 0 ≤ tbl.arrivalTime r i) :=
  Iff.rfl

@[simp, grind =]
lemma isAdmissibleTimingTable_iff (tbl : RunnerTimingTable) :
    IsAdmissibleTimingTable tbl ↔
      0 < tbl.numRunners ∧ 2 ≤ tbl.numCheckpoints ∧ StrictMono tbl.checkpointDist ∧
        (∀ r, StrictMono (tbl.arrivalTime r)) ∧ (∀ r i, 0 ≤ tbl.arrivalTime r i) :=
  Iff.rfl

/-- Number of runners crossing checkpoint `i` during the closed time interval `[t, t + dt]`. -/
noncomputable def crossingCount (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints)
    (t dt : ℝ) : ℕ :=
  (Finset.univ.filter fun r ↦ t ≤ tbl.arrivalTime r i ∧ tbl.arrivalTime r i ≤ t + dt).card

lemma crossingCount_def (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (t dt : ℝ) :
    crossingCount tbl i t dt =
      (Finset.univ.filter fun r ↦
        t ≤ tbl.arrivalTime r i ∧ tbl.arrivalTime r i ≤ t + dt).card :=
  rfl

@[simp, grind =]
lemma crossingCount_apply (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (t dt : ℝ) :
    crossingCount tbl i t dt =
      (Finset.univ.filter fun r ↦
        t ≤ tbl.arrivalTime r i ∧ tbl.arrivalTime r i ≤ t + dt).card :=
  rfl

/-- Number of runners located in the half-open checkpoint interval between checkpoint `i` and
checkpoint `i + 1` at time `t`. -/
noncomputable def intervalCount (tbl : RunnerTimingTable) (i : Fin (tbl.numCheckpoints - 1))
    (t : ℝ) : ℕ :=
  (Finset.univ.filter fun r ↦
    tbl.arrivalTime r ⟨i.1, by omega⟩ ≤ t ∧
      t < tbl.arrivalTime r ⟨i.1 + 1, by omega⟩).card

lemma intervalCount_def (tbl : RunnerTimingTable) (i : Fin (tbl.numCheckpoints - 1)) (t : ℝ) :
    intervalCount tbl i t =
      (Finset.univ.filter fun r ↦
        tbl.arrivalTime r ⟨i.1, by omega⟩ ≤ t ∧
          t < tbl.arrivalTime r ⟨i.1 + 1, by omega⟩).card :=
  rfl

@[simp, grind =]
lemma intervalCount_apply (tbl : RunnerTimingTable) (i : Fin (tbl.numCheckpoints - 1)) (t : ℝ) :
    intervalCount tbl i t =
      (Finset.univ.filter fun r ↦
        tbl.arrivalTime r ⟨i.1, by omega⟩ ≤ t ∧
          t < tbl.arrivalTime r ⟨i.1 + 1, by omega⟩).card :=
  rfl

/-- Number of runners who have not yet reached the first checkpoint (`0`) at time `t`
(totalized to `0` if `tbl.numCheckpoints = 0`). -/
noncomputable def preStartCount (tbl : RunnerTimingTable) (t : ℝ) : ℕ :=
  if h : 0 < tbl.numCheckpoints then
    (Finset.univ.filter fun r ↦ t < tbl.arrivalTime r ⟨0, h⟩).card
  else 0

lemma preStartCount_def (tbl : RunnerTimingTable) (t : ℝ) :
    preStartCount tbl t =
      if h : 0 < tbl.numCheckpoints then
        (Finset.univ.filter fun r ↦ t < tbl.arrivalTime r ⟨0, h⟩).card
      else 0 :=
  rfl

lemma preStartCount_apply_of_pos {tbl : RunnerTimingTable} (h : 0 < tbl.numCheckpoints) (t : ℝ) :
    preStartCount tbl t = (Finset.univ.filter fun r ↦ t < tbl.arrivalTime r ⟨0, h⟩).card := by
  rw [preStartCount_def]
  split_ifs
  rfl

/-- Number of runners who have arrived at or passed the final checkpoint at time `t`
(totalized to `0` if `tbl.numCheckpoints = 0`). -/
noncomputable def finishedCount (tbl : RunnerTimingTable) (t : ℝ) : ℕ :=
  if h : 0 < tbl.numCheckpoints then
    (Finset.univ.filter fun r ↦
      tbl.arrivalTime r ⟨tbl.numCheckpoints - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ≤ t).card
  else 0

lemma finishedCount_def (tbl : RunnerTimingTable) (t : ℝ) :
    finishedCount tbl t =
      if h : 0 < tbl.numCheckpoints then
        (Finset.univ.filter fun r ↦
          tbl.arrivalTime r ⟨tbl.numCheckpoints - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ≤ t).card
      else 0 :=
  rfl

lemma finishedCount_apply_of_pos {tbl : RunnerTimingTable} (h : 0 < tbl.numCheckpoints) (t : ℝ) :
    finishedCount tbl t =
      (Finset.univ.filter fun r ↦
        tbl.arrivalTime r ⟨tbl.numCheckpoints - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ≤ t).card := by
  rw [finishedCount_def]
  split_ifs
  rfl

/-- Empirical runner flow $N(x, t; \Delta t) / \Delta t$ at checkpoint `i` over `[t, t + dt]`. -/
noncomputable def empiricalFlow (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints)
    (t dt : ℝ) : ℝ :=
  (crossingCount tbl i t dt : ℝ) / dt

lemma empiricalFlow_def (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (t dt : ℝ) :
    empiricalFlow tbl i t dt = (crossingCount tbl i t dt : ℝ) / dt :=
  rfl

@[simp, grind =]
lemma empiricalFlow_apply (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (t dt : ℝ) :
    empiricalFlow tbl i t dt = (crossingCount tbl i t dt : ℝ) / dt :=
  rfl

/-- Empirical runner density $N(x, t; \Delta x) / \Delta x$ on checkpoint segment `(i, i + 1)`
at time `t`. -/
noncomputable def empiricalDensity (tbl : RunnerTimingTable) (i : Fin (tbl.numCheckpoints - 1))
    (t : ℝ) : ℝ :=
  (intervalCount tbl i t : ℝ) /
    (tbl.checkpointDist ⟨i.1 + 1, by omega⟩ - tbl.checkpointDist ⟨i.1, by omega⟩)

lemma empiricalDensity_def (tbl : RunnerTimingTable) (i : Fin (tbl.numCheckpoints - 1)) (t : ℝ) :
    empiricalDensity tbl i t =
      (intervalCount tbl i t : ℝ) /
        (tbl.checkpointDist ⟨i.1 + 1, by omega⟩ - tbl.checkpointDist ⟨i.1, by omega⟩) :=
  rfl

@[simp, grind =]
lemma empiricalDensity_apply (tbl : RunnerTimingTable) (i : Fin (tbl.numCheckpoints - 1))
    (t : ℝ) :
    empiricalDensity tbl i t =
      (intervalCount tbl i t : ℝ) /
        (tbl.checkpointDist ⟨i.1 + 1, by omega⟩ - tbl.checkpointDist ⟨i.1, by omega⟩) :=
  rfl

/-- Increasing the time window length `dt` monotonically increases `crossingCount`. -/
theorem crossingCount_mono_dt (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (t : ℝ)
    {dt₁ dt₂ : ℝ} (hdt : dt₁ ≤ dt₂) :
    crossingCount tbl i t dt₁ ≤ crossingCount tbl i t dt₂ := by
  simp only [crossingCount_apply]
  refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact ⟨hr.1, hr.2.trans (add_le_add_right hdt t)⟩

/-- `crossingCount` never exceeds the total number of runners. -/
theorem crossingCount_le_numRunners (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints)
    (t dt : ℝ) :
    crossingCount tbl i t dt ≤ tbl.numRunners := by
  rw [crossingCount_apply]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `intervalCount` never exceeds the total number of runners. -/
theorem intervalCount_le_numRunners (tbl : RunnerTimingTable) (i : Fin (tbl.numCheckpoints - 1))
    (t : ℝ) :
    intervalCount tbl i t ≤ tbl.numRunners := by
  rw [intervalCount_apply]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- For positive time steps `0 < dt`, `empiricalFlow` is nonnegative. -/
theorem empiricalFlow_nonneg (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (t : ℝ)
    {dt : ℝ} (hdt : 0 < dt) :
    0 ≤ empiricalFlow tbl i t dt :=
  div_nonneg (Nat.cast_nonneg _) hdt.le

/-- For `0 < dt`, `empiricalFlow` is strictly positive iff `crossingCount` is positive. -/
theorem empiricalFlow_pos_iff (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (t : ℝ)
    {dt : ℝ} (hdt : 0 < dt) :
    0 < empiricalFlow tbl i t dt ↔ 0 < crossingCount tbl i t dt := by
  rw [empiricalFlow_apply, div_pos_iff_of_pos_right hdt, Nat.cast_pos]

/-- On an admissible timing table, consecutive checkpoint distances have positive spacing. -/
theorem checkpointDist_succ_sub_pos {tbl : RunnerTimingTable}
    (htbl : IsAdmissibleTimingTable tbl) (i : Fin (tbl.numCheckpoints - 1)) :
    0 < tbl.checkpointDist ⟨i.1 + 1, by omega⟩ - tbl.checkpointDist ⟨i.1, by omega⟩ := by
  refine sub_pos.mpr (htbl.2.2.1 ?_)
  change (⟨i.1, by omega⟩ : Fin tbl.numCheckpoints) < ⟨i.1 + 1, by omega⟩
  simp [Fin.lt_def]

/-- On an admissible timing table, `empiricalDensity` is nonnegative. -/
theorem empiricalDensity_nonneg {tbl : RunnerTimingTable} (htbl : IsAdmissibleTimingTable tbl)
    (i : Fin (tbl.numCheckpoints - 1)) (t : ℝ) :
    0 ≤ empiricalDensity tbl i t :=
  div_nonneg (Nat.cast_nonneg _) (checkpointDist_succ_sub_pos htbl i).le

/-- On an admissible timing table, `empiricalDensity` is strictly positive iff `intervalCount`
is positive. -/
theorem empiricalDensity_pos_iff {tbl : RunnerTimingTable} (htbl : IsAdmissibleTimingTable tbl)
    (i : Fin (tbl.numCheckpoints - 1)) (t : ℝ) :
    0 < empiricalDensity tbl i t ↔ 0 < intervalCount tbl i t := by
  rw [empiricalDensity_apply, div_pos_iff_of_pos_right (checkpointDist_succ_sub_pos htbl i),
    Nat.cast_pos]

/-- Exact runner partition conservation: on any admissible timing table and at any time `t`,
the runners not yet at checkpoint `0`, the runners inside the checkpoint intervals `(i, i + 1)`,
and the runners at or past the finish checkpoint partition all `tbl.numRunners` runners. -/
theorem runner_partition_conservation {tbl : RunnerTimingTable}
    (htbl : IsAdmissibleTimingTable tbl) (t : ℝ) :
    preStartCount tbl t +
        (∑ i : Fin (tbl.numCheckpoints - 1), intervalCount tbl i t) +
      finishedCount tbl t = tbl.numRunners := by
  have hcp : 2 ≤ tbl.numCheckpoints := htbl.2.1
  have hpos : 0 < tbl.numCheckpoints := by omega
  have harr : ∀ r, StrictMono (tbl.arrivalTime r) := htbl.2.2.2.1
  let sPre : Finset (Fin tbl.numRunners) :=
    Finset.univ.filter fun r ↦ t < tbl.arrivalTime r ⟨0, hpos⟩
  let sInt : Fin (tbl.numCheckpoints - 1) → Finset (Fin tbl.numRunners) := fun i ↦
    Finset.univ.filter fun r ↦
      tbl.arrivalTime r ⟨i.1, by omega⟩ ≤ t ∧ t < tbl.arrivalTime r ⟨i.1 + 1, by omega⟩
  let sFin : Finset (Fin tbl.numRunners) :=
    Finset.univ.filter fun r ↦
      tbl.arrivalTime r ⟨tbl.numCheckpoints - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ ≤ t
  have hpw : (Set.univ : Set (Fin (tbl.numCheckpoints - 1))).PairwiseDisjoint sInt := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro r hri hrj
    simp only [sInt, Finset.mem_filter, Finset.mem_univ, true_and] at hri hrj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : (⟨i.1 + 1, by omega⟩ : Fin tbl.numCheckpoints) ≤ ⟨j.1, by omega⟩ := by
        change i.1 + 1 ≤ j.1
        exact Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
      have hmono := (harr r).monotone hle
      linarith [hri.2, hrj.1]
    · have hle : (⟨j.1 + 1, by omega⟩ : Fin tbl.numCheckpoints) ≤ ⟨i.1, by omega⟩ := by
        change j.1 + 1 ≤ i.1
        exact Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
      have hmono := (harr r).monotone hle
      linarith [hrj.2, hri.1]
  have hd_pre_int : Disjoint sPre (Finset.univ.biUnion sInt) := by
    rw [Finset.disjoint_left]
    intro r hrPre hrInt
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sInt, Finset.mem_filter] at hrInt
    simp only [sPre, Finset.mem_filter, Finset.mem_univ, true_and] at hrPre
    rcases hrInt with ⟨i, hri, _⟩
    have hle : (⟨0, hpos⟩ : Fin tbl.numCheckpoints) ≤ ⟨i.1, by omega⟩ := by
      change 0 ≤ i.1
      omega
    linarith [(harr r).monotone hle]
  have hd_pre_fin : Disjoint sPre sFin := by
    rw [Finset.disjoint_left]
    intro r hrPre hrFin
    simp only [sPre, Finset.mem_filter, Finset.mem_univ, true_and] at hrPre
    simp only [sFin, Finset.mem_filter, Finset.mem_univ, true_and] at hrFin
    have hle : (⟨0, hpos⟩ : Fin tbl.numCheckpoints) ≤
        ⟨tbl.numCheckpoints - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by
      change 0 ≤ tbl.numCheckpoints - 1
      omega
    linarith [(harr r).monotone hle]
  have hd_int_fin : Disjoint (Finset.univ.biUnion sInt) sFin := by
    rw [Finset.disjoint_left]
    intro r hrInt hrFin
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sInt, Finset.mem_filter] at hrInt
    simp only [sFin, Finset.mem_filter, Finset.mem_univ, true_and] at hrFin
    rcases hrInt with ⟨i, _, hri⟩
    have hle : (⟨i.1 + 1, by omega⟩ : Fin tbl.numCheckpoints) ≤
        ⟨tbl.numCheckpoints - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by
      change i.1 + 1 ≤ tbl.numCheckpoints - 1
      omega
    linarith [(harr r).monotone hle]
  have hcov : sPre ∪ Finset.univ.biUnion sInt ∪ sFin = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h0 : t < tbl.arrivalTime r ⟨0, hpos⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h0⟩))
    · by_cases hlast :
          tbl.arrivalTime r ⟨tbl.numCheckpoints - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ ≤ t
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlast⟩)
      · refine Or.inl (Or.inr (Finset.mem_biUnion.mpr ?_))
        let lateSet : Finset (Fin tbl.numCheckpoints) :=
          Finset.univ.filter fun k ↦ t < tbl.arrivalTime r k
        have hlate : lateSet.Nonempty := by
          refine ⟨⟨tbl.numCheckpoints - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlast⟩
        let k0 : Fin tbl.numCheckpoints := lateSet.min' hlate
        have hk0_mem : k0 ∈ lateSet := Finset.min'_mem lateSet hlate
        have hk0_lt : t < tbl.arrivalTime r k0 := (Finset.mem_filter.mp hk0_mem).2
        have hk0_ne : k0.1 ≠ 0 := by
          intro hz
          have hk0_eq : k0 = ⟨0, hpos⟩ := Fin.ext hz
          rw [hk0_eq] at hk0_lt
          exact h0 hk0_lt
        let i : Fin (tbl.numCheckpoints - 1) := ⟨k0.1 - 1, by omega⟩
        refine ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_, ?_⟩⟩
        · by_contra hgt
          have hlt_prev : t < tbl.arrivalTime r ⟨i.1, by omega⟩ := lt_of_not_ge hgt
          have hmem_prev : (⟨i.1, by omega⟩ : Fin tbl.numCheckpoints) ∈ lateSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_prev⟩
          have hk0_le := Finset.min'_le lateSet ⟨i.1, by omega⟩ hmem_prev
          change k0.1 ≤ k0.1 - 1 at hk0_le
          omega
        · have heq : (⟨i.1 + 1, by omega⟩ : Fin tbl.numCheckpoints) = k0 := by
            ext
            change k0.1 - 1 + 1 = k0.1
            omega
          rw [heq]
          exact hk0_lt
  have hcard : sPre.card + (Finset.univ.biUnion sInt).card + sFin.card = tbl.numRunners := by
    rw [← Finset.card_union_of_disjoint hd_pre_int,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_pre_fin, hd_int_fin⟩),
      hcov, Finset.card_univ, Fintype.card_fin]
  have hbi : (Finset.univ.biUnion sInt).card =
      ∑ i : Fin (tbl.numCheckpoints - 1), intervalCount tbl i t := by
    rw [Finset.card_biUnion (fun i hi j hj hij ↦ hpw (Set.mem_univ i) (Set.mem_univ j) hij)]
    rfl
  rw [preStartCount_apply_of_pos hpos, finishedCount_apply_of_pos hpos]
  simpa only [sPre, sFin, hbi] using hcard

/-- The sum of runners across all checkpoint intervals at time `t` never exceeds
`tbl.numRunners`. -/
theorem sum_intervalCount_le {tbl : RunnerTimingTable} (htbl : IsAdmissibleTimingTable tbl)
    (t : ℝ) :
    ∑ i : Fin (tbl.numCheckpoints - 1), intervalCount tbl i t ≤ tbl.numRunners := by
  have hcons := runner_partition_conservation htbl t
  omega

end DataAnalysis

/-! ### Section 4: Segment Speeds, Flux-Balance Diffusivity, and Error Metrics -/

section BaseModel

/-- Individual runner segment speed $(d_j - d_i) / (t_{r,j} - t_{r,i})$ between checkpoints
`i` and `j`. -/
noncomputable def runnerSegmentSpeed (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints)
    (r : Fin tbl.numRunners) : ℝ :=
  (tbl.checkpointDist j - tbl.checkpointDist i) / (tbl.arrivalTime r j - tbl.arrivalTime r i)

lemma runnerSegmentSpeed_def (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints)
    (r : Fin tbl.numRunners) :
    runnerSegmentSpeed tbl i j r =
      (tbl.checkpointDist j - tbl.checkpointDist i) /
        (tbl.arrivalTime r j - tbl.arrivalTime r i) :=
  rfl

@[simp, grind =]
lemma runnerSegmentSpeed_apply (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints)
    (r : Fin tbl.numRunners) :
    runnerSegmentSpeed tbl i j r =
      (tbl.checkpointDist j - tbl.checkpointDist i) /
        (tbl.arrivalTime r j - tbl.arrivalTime r i) :=
  rfl

/-- Spatially averaged segment speed $v(x)$ across all runners between checkpoints `i` and `j`. -/
noncomputable def meanSegmentSpeed (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints) :
    ℝ :=
  (∑ r : Fin tbl.numRunners, runnerSegmentSpeed tbl i j r) / (tbl.numRunners : ℝ)

lemma meanSegmentSpeed_def (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints) :
    meanSegmentSpeed tbl i j =
      (∑ r : Fin tbl.numRunners, runnerSegmentSpeed tbl i j r) / (tbl.numRunners : ℝ) :=
  rfl

@[simp, grind =]
lemma meanSegmentSpeed_apply (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints) :
    meanSegmentSpeed tbl i j =
      (∑ r : Fin tbl.numRunners, runnerSegmentSpeed tbl i j r) / (tbl.numRunners : ℝ) :=
  rfl

/-- On an admissible table with `i < j`, every runner's segment speed is strictly positive. -/
theorem runnerSegmentSpeed_pos {tbl : RunnerTimingTable} (htbl : IsAdmissibleTimingTable tbl)
    {i j : Fin tbl.numCheckpoints} (hij : i < j) (r : Fin tbl.numRunners) :
    0 < runnerSegmentSpeed tbl i j r := by
  rw [runnerSegmentSpeed_apply]
  exact div_pos (sub_pos.mpr (htbl.2.2.1 hij)) (sub_pos.mpr (htbl.2.2.2.1 r hij))

/-- On an admissible table with `i < j`, the pooled mean segment speed is strictly positive. -/
theorem meanSegmentSpeed_pos {tbl : RunnerTimingTable} (htbl : IsAdmissibleTimingTable tbl)
    {i j : Fin tbl.numCheckpoints} (hij : i < j) :
    0 < meanSegmentSpeed tbl i j := by
  rw [meanSegmentSpeed_apply]
  have hnr : 0 < tbl.numRunners := htbl.1
  have : Nonempty (Fin tbl.numRunners) := Fin.pos_iff_nonempty.mp hnr
  refine div_pos ?_ (Nat.cast_pos.mpr hnr)
  exact Finset.sum_pos (fun r _ ↦ runnerSegmentSpeed_pos htbl hij r) Finset.univ_nonempty

/-- Diffusivity value $D(x) = (v \rho - J) / \rho_x$ recovered from the convection--diffusion
flux relation $J = -D \rho_x + v \rho$. -/
noncomputable def diffusivityFromFlux (v_val ρ_val J_val ρ_x : ℝ) : ℝ :=
  (v_val * ρ_val - J_val) / ρ_x

lemma diffusivityFromFlux_def (v_val ρ_val J_val ρ_x : ℝ) :
    diffusivityFromFlux v_val ρ_val J_val ρ_x = (v_val * ρ_val - J_val) / ρ_x :=
  rfl

@[simp, grind =]
lemma diffusivityFromFlux_apply (v_val ρ_val J_val ρ_x : ℝ) :
    diffusivityFromFlux v_val ρ_val J_val ρ_x = (v_val * ρ_val - J_val) / ρ_x :=
  rfl

/-- Equivalence between the convection--diffusion flux relation $J = -D \rho_x + v \rho$ and
the diffusivity inversion formula whenever the spatial density gradient `ρ_x` is nonzero. -/
theorem diffusivityFromFlux_eq_iff {v_val ρ_val J_val ρ_x D : ℝ} (hρx : ρ_x ≠ 0) :
    J_val = -D * ρ_x + v_val * ρ_val ↔ D = diffusivityFromFlux v_val ρ_val J_val ρ_x := by
  rw [diffusivityFromFlux_apply, eq_div_iff hρx]
  constructor <;> intro h <;> linarith

/-- Parametric hyperbolic-tangent diffusivity profile
$D(x) = p_1 + p_2 \tanh(p_3 (x - p_4))$. -/
noncomputable def tanhDiffusivity (p₁ p₂ p₃ p₄ x : ℝ) : ℝ :=
  p₁ + p₂ * Real.tanh (p₃ * (x - p₄))

lemma tanhDiffusivity_def (p₁ p₂ p₃ p₄ x : ℝ) :
    tanhDiffusivity p₁ p₂ p₃ p₄ x = p₁ + p₂ * Real.tanh (p₃ * (x - p₄)) :=
  rfl

@[simp, grind =]
lemma tanhDiffusivity_apply (p₁ p₂ p₃ p₄ x : ℝ) :
    tanhDiffusivity p₁ p₂ p₃ p₄ x = p₁ + p₂ * Real.tanh (p₃ * (x - p₄)) :=
  rfl

/-- `tanhDiffusivity` is $C^\infty$ smooth everywhere on $\mathbb{R}$. -/
theorem contDiff_tanhDiffusivity (p₁ p₂ p₃ p₄ : ℝ) :
    ContDiff ℝ ∞ (tanhDiffusivity p₁ p₂ p₃ p₄) := by
  change ContDiff ℝ ∞ fun x ↦ p₁ + p₂ * Real.tanh (p₃ * (x - p₄))
  have haff : ContDiff ℝ ∞ fun x : ℝ ↦ p₃ * (x - p₄) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have htanh : ContDiff ℝ ∞ fun x : ℝ ↦ Real.tanh (p₃ * (x - p₄)) :=
    Real.contDiff_tanh.comp haff
  exact contDiff_const.add (contDiff_const.mul htanh)

/-- Explicit derivative of `tanhDiffusivity` at every `x : ℝ`. -/
theorem hasDerivAt_tanhDiffusivity (p₁ p₂ p₃ p₄ x : ℝ) :
    HasDerivAt (tanhDiffusivity p₁ p₂ p₃ p₄)
      (p₂ * p₃ / Real.cosh (p₃ * (x - p₄)) ^ 2) x := by
  have haff : HasDerivAt (fun y : ℝ ↦ p₃ * (y - p₄)) p₃ x := by
    have h1 := ((hasDerivAt_id' x).sub_const p₄).const_mul p₃
    simpa only [mul_one] using h1
  have htanh : HasDerivAt (fun y : ℝ ↦ Real.tanh (p₃ * (y - p₄)))
      ((1 / Real.cosh (p₃ * (x - p₄)) ^ 2) * p₃) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_tanh (p₃ * (x - p₄))).comp x haff
  have hfull : HasDerivAt (fun y : ℝ ↦ p₁ + p₂ * Real.tanh (p₃ * (y - p₄)))
      (p₂ * ((1 / Real.cosh (p₃ * (x - p₄)) ^ 2) * p₃)) x :=
    (htanh.const_mul p₂).const_add p₁
  change HasDerivAt (fun y : ℝ ↦ p₁ + p₂ * Real.tanh (p₃ * (y - p₄))) _ x
  convert hfull using 1
  ring

/-- When `0 < p₂` and `0 < p₃`, `tanhDiffusivity` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_tanhDiffusivity {p₂ p₃ : ℝ} (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (p₁ p₄ : ℝ) :
    StrictMono (tanhDiffusivity p₁ p₂ p₃ p₄) := by
  intro x y hxy
  simp only [tanhDiffusivity_apply]
  refine add_lt_add_right ?_ p₁
  refine mul_lt_mul_of_pos_left ?_ hp₂
  exact Real.tanh_strictMono (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy p₄) hp₃)

/-- For `0 < p₂`, `tanhDiffusivity` takes values strictly inside `(p₁ - p₂, p₁ + p₂)`. -/
theorem tanhDiffusivity_mem_Ioo {p₂ : ℝ} (hp₂ : 0 < p₂) (p₁ p₃ p₄ x : ℝ) :
    tanhDiffusivity p₁ p₂ p₃ p₄ x ∈ Set.Ioo (p₁ - p₂) (p₁ + p₂) := by
  simp only [tanhDiffusivity_apply, Set.mem_Ioo]
  have hlo : -1 < Real.tanh (p₃ * (x - p₄)) := Real.neg_one_lt_tanh _
  have hhi : Real.tanh (p₃ * (x - p₄)) < 1 := Real.tanh_lt_one _
  constructor
  · linarith [mul_lt_mul_of_pos_left hlo hp₂]
  · linarith [mul_lt_mul_of_pos_left hhi hp₂]

/-- Whenever `0 < p₁` and `|p₂| ≤ p₁`, `tanhDiffusivity` is strictly positive everywhere. -/
theorem tanhDiffusivity_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : |p₂| ≤ p₁) (p₃ p₄ x : ℝ) :
    0 < tanhDiffusivity p₁ p₂ p₃ p₄ x := by
  rw [tanhDiffusivity_apply]
  by_cases hp2z : p₂ = 0
  · simp [hp2z, hp₁]
  · have habs_pos : 0 < |p₂| := abs_pos.mpr hp2z
    have ht : |Real.tanh (p₃ * (x - p₄))| < 1 := Real.abs_tanh_lt_one _
    have hmul : |p₂ * Real.tanh (p₃ * (x - p₄))| < p₁ := by
      rw [abs_mul]
      exact (mul_lt_of_lt_one_right habs_pos ht).trans_le hp₂
    linarith [(abs_lt.mp hmul).1]

/-- For `0 < p₃`, `tanhDiffusivity` converges to `p₁ + p₂` as `x → +∞`. -/
theorem tendsto_tanhDiffusivity_atTop {p₃ : ℝ} (hp₃ : 0 < p₃) (p₁ p₂ p₄ : ℝ) :
    Filter.Tendsto (tanhDiffusivity p₁ p₂ p₃ p₄) Filter.atTop (nhds (p₁ + p₂)) := by
  change Filter.Tendsto (fun x : ℝ ↦ p₁ + p₂ * Real.tanh (p₃ * (x - p₄)))
    Filter.atTop (nhds (p₁ + p₂))
  have hlin : Filter.Tendsto (fun x : ℝ ↦ p₃ * (x - p₄)) Filter.atTop Filter.atTop := by
    have hsub : Filter.Tendsto (fun x : ℝ ↦ x - p₄) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-p₄) Filter.tendsto_id
    exact hsub.const_mul_atTop hp₃
  have hlim : Filter.Tendsto (fun x : ℝ ↦ p₁ + p₂ * Real.tanh (p₃ * (x - p₄)))
      Filter.atTop (nhds (p₁ + p₂ * 1)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.tendsto_tanh_atTop.comp hlin))
  simpa only [mul_one] using hlim

/-- For `0 < p₃`, `tanhDiffusivity` converges to `p₁ - p₂` as `x → -∞`. -/
theorem tendsto_tanhDiffusivity_atBot {p₃ : ℝ} (hp₃ : 0 < p₃) (p₁ p₂ p₄ : ℝ) :
    Filter.Tendsto (tanhDiffusivity p₁ p₂ p₃ p₄) Filter.atBot (nhds (p₁ - p₂)) := by
  change Filter.Tendsto (fun x : ℝ ↦ p₁ + p₂ * Real.tanh (p₃ * (x - p₄)))
    Filter.atBot (nhds (p₁ - p₂))
  have hlin : Filter.Tendsto (fun x : ℝ ↦ p₃ * (x - p₄)) Filter.atBot Filter.atBot := by
    have hsub : Filter.Tendsto (fun x : ℝ ↦ x - p₄) Filter.atBot Filter.atBot :=
      Filter.tendsto_atBot_add_const_right Filter.atBot (-p₄) Filter.tendsto_id
    exact Filter.Tendsto.const_mul_atBot hp₃ hsub
  have hlim : Filter.Tendsto (fun x : ℝ ↦ p₁ + p₂ * Real.tanh (p₃ * (x - p₄)))
      Filter.atBot (nhds (p₁ + p₂ * (-1))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.tendsto_tanh_atBot.comp hlin))
  simpa only [mul_neg_one, ← sub_eq_add_neg] using hlim

/-- Root mean square error at a checkpoint across `K` time steps between empirical flow `J`
and modeled flow `Jhat`. -/
noncomputable def checkpointRMSE {K : ℕ} (J Jhat : Fin K → ℝ) : ℝ :=
  Statistics.sampleRMSE Finset.univ fun k ↦ J k - Jhat k

lemma checkpointRMSE_def {K : ℕ} (J Jhat : Fin K → ℝ) :
    checkpointRMSE J Jhat = Statistics.sampleRMSE Finset.univ fun k ↦ J k - Jhat k :=
  rfl

@[simp, grind =]
lemma checkpointRMSE_apply {K : ℕ} (J Jhat : Fin K → ℝ) :
    checkpointRMSE J Jhat = Statistics.sampleRMSE Finset.univ fun k ↦ J k - Jhat k :=
  rfl

/-- `checkpointRMSE` is always nonnegative. -/
theorem checkpointRMSE_nonneg {K : ℕ} (J Jhat : Fin K → ℝ) :
    0 ≤ checkpointRMSE J Jhat :=
  Statistics.sampleRMSE_nonneg _ _

/-- Exact quadratic bridge: `checkpointRMSE J Jhat ^ 2` equals `Statistics.sampleMSE`. -/
theorem checkpointRMSE_sq_eq_sampleMSE {K : ℕ} (J Jhat : Fin K → ℝ) :
    checkpointRMSE J Jhat ^ 2 = Statistics.sampleMSE Finset.univ J Jhat := by
  rw [checkpointRMSE_apply, ← Statistics.sampleMSE_eq_sampleRMSE_sq]

/-- Minimizing `checkpointRMSE` over any feasible parameter set `S` is equivalent to minimizing
`Statistics.sampleMSE` over `S`. -/
theorem isMinOn_checkpointRMSE_iff_isMinOn_sampleMSE {K : ℕ} {α : Type*}
    (Jhat : α → Fin K → ℝ) (J : Fin K → ℝ) (S : Set α) (θ₀ : α) :
    IsMinOn (fun θ ↦ checkpointRMSE J (Jhat θ)) S θ₀ ↔
      IsMinOn (fun θ ↦ Statistics.sampleMSE Finset.univ (Jhat θ) J) S θ₀ := by
  have hsymm : (fun θ ↦ checkpointRMSE J (Jhat θ)) =
      fun θ ↦ Statistics.sampleRMSE Finset.univ fun k ↦ Jhat θ k - J k := by
    ext θ
    have hsq : checkpointRMSE J (Jhat θ) ^ 2 =
        Statistics.sampleRMSE Finset.univ (fun k ↦ Jhat θ k - J k) ^ 2 := by
      rw [checkpointRMSE_sq_eq_sampleMSE, Statistics.sampleMSE_symm,
        Statistics.sampleMSE_eq_sampleRMSE_sq]
    exact (sq_eq_sq₀ (checkpointRMSE_nonneg _ _)
      (Statistics.sampleRMSE_nonneg _ _)).mp hsq
  rw [hsymm]
  exact Statistics.isMinOn_sampleRMSE_iff_isMinOn_sampleMSE Finset.univ Jhat J S θ₀

/-- For `0 < K`, `checkpointRMSE J Jhat = 0` iff `J` and `Jhat` agree identically. -/
theorem checkpointRMSE_eq_zero_iff {K : ℕ} (hK : 0 < K) (J Jhat : Fin K → ℝ) :
    checkpointRMSE J Jhat = 0 ↔ J = Jhat := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  constructor
  · intro h
    have hsq : Statistics.sampleMSE Finset.univ J Jhat = 0 := by
      rw [← checkpointRMSE_sq_eq_sampleMSE, h, zero_pow two_ne_zero]
    have hall := (Statistics.sampleMSE_eq_zero_iff Finset.univ_nonempty J Jhat).mp hsq
    exact funext fun k ↦ hall k (Finset.mem_univ k)
  · rintro rfl
    have hsq : checkpointRMSE J J ^ 2 = 0 := by
      rw [checkpointRMSE_sq_eq_sampleMSE, Statistics.sampleMSE_self]
    exact sq_eq_zero_iff.mp hsq

/-- Arithmetic mean arrival time across `N` runners at a checkpoint. -/
noncomputable def meanDataTime {N : ℕ} (t : Fin N → ℝ) : ℝ :=
  (∑ r : Fin N, t r) / (N : ℝ)

lemma meanDataTime_def {N : ℕ} (t : Fin N → ℝ) :
    meanDataTime t = (∑ r : Fin N, t r) / (N : ℝ) :=
  rfl

@[simp, grind =]
lemma meanDataTime_apply {N : ℕ} (t : Fin N → ℝ) :
    meanDataTime t = (∑ r : Fin N, t r) / (N : ℝ) :=
  rfl

/-- For `0 < N`, `meanDataTime` lies in any closed interval containing all runner times. -/
theorem meanDataTime_mem_Icc {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ} {a b : ℝ}
    (ht : ∀ r, t r ∈ Set.Icc a b) :
    meanDataTime t ∈ Set.Icc a b := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [meanDataTime_apply, Set.mem_Icc, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
  have hlo : a * (N : ℝ) ≤ ∑ r : Fin N, t r := by
    calc
      a * (N : ℝ) = ∑ _r : Fin N, a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ r : Fin N, t r := Finset.sum_le_sum fun r _ ↦ (ht r).1
  have hhi : ∑ r : Fin N, t r ≤ b * (N : ℝ) := by
    calc
      ∑ r : Fin N, t r ≤ ∑ _r : Fin N, b :=
        Finset.sum_le_sum fun r _ ↦ (ht r).2
      _ = b * (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact ⟨hlo, hhi⟩

/-- Flow-weighted mean checkpoint arrival time $\sum_k J_k t_k / \sum_k J_k$ produced by the
PDE model. -/
noncomputable def meanModelTime {K : ℕ} (J t : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, J k * t k) / (∑ k : Fin K, J k)

lemma meanModelTime_def {K : ℕ} (J t : Fin K → ℝ) :
    meanModelTime J t = (∑ k : Fin K, J k * t k) / (∑ k : Fin K, J k) :=
  rfl

@[simp, grind =]
lemma meanModelTime_apply {K : ℕ} (J t : Fin K → ℝ) :
    meanModelTime J t = (∑ k : Fin K, J k * t k) / (∑ k : Fin K, J k) :=
  rfl

/-- Convex-hull bound: for nonnegative weights `J` with strictly positive total flow,
`meanModelTime J t` lies in `[a, b]` whenever every `t k ∈ [a, b]`. -/
theorem meanModelTime_mem_Icc {K : ℕ} {J t : Fin K → ℝ} (hJ : ∀ k, 0 ≤ J k)
    (hJsum : 0 < ∑ k : Fin K, J k) {a b : ℝ} (ht : ∀ k, t k ∈ Set.Icc a b) :
    meanModelTime J t ∈ Set.Icc a b := by
  rw [meanModelTime_apply, Set.mem_Icc, le_div_iff₀ hJsum, div_le_iff₀ hJsum]
  have hlo : a * ∑ k : Fin K, J k ≤ ∑ k : Fin K, J k * t k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ht k).1 (hJ k)
  have hhi : ∑ k : Fin K, J k * t k ≤ b * ∑ k : Fin K, J k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm b (J k)]
    exact mul_le_mul_of_nonneg_left (ht k).2 (hJ k)
  exact ⟨hlo, hhi⟩

/-- Percentage difference $((t_{\mathrm{real}} - t_{\mathrm{model}}) / t_{\mathrm{real}}) \cdot
100$ between empirical and modeled mean checkpoint times. -/
noncomputable def percentTimeDiff (realTime modelTime : ℝ) : ℝ :=
  ((realTime - modelTime) / realTime) * 100

lemma percentTimeDiff_def (realTime modelTime : ℝ) :
    percentTimeDiff realTime modelTime = ((realTime - modelTime) / realTime) * 100 :=
  rfl

@[simp, grind =]
lemma percentTimeDiff_apply (realTime modelTime : ℝ) :
    percentTimeDiff realTime modelTime = ((realTime - modelTime) / realTime) * 100 :=
  rfl

/-- For `0 < realTime`, `percentTimeDiff` is positive iff the model underestimates the mean
arrival time (`modelTime < realTime`). -/
theorem percentTimeDiff_pos_iff {realTime modelTime : ℝ} (hr : 0 < realTime) :
    0 < percentTimeDiff realTime modelTime ↔ modelTime < realTime := by
  rw [percentTimeDiff_apply, mul_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 100),
    div_pos_iff_of_pos_right hr, sub_pos]

/-- For `0 < realTime`, `percentTimeDiff` is negative iff the model overestimates the mean
arrival time (`realTime < modelTime`). -/
theorem percentTimeDiff_neg_iff {realTime modelTime : ℝ} (hr : 0 < realTime) :
    percentTimeDiff realTime modelTime < 0 ↔ realTime < modelTime := by
  rw [percentTimeDiff_apply]
  constructor
  · intro hlt
    have hdiv : (realTime - modelTime) / realTime < 0 := by linarith
    rcases div_neg_iff.mp hdiv with ⟨_, hneg⟩ | ⟨hsub, _⟩
    · linarith
    · exact sub_neg.mp hsub
  · intro hlt
    have hdiv : (realTime - modelTime) / realTime < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hr
    linarith

/-- For `0 < realTime`, `percentTimeDiff` vanishes iff `modelTime = realTime`. -/
theorem percentTimeDiff_eq_zero_iff {realTime modelTime : ℝ} (hr : 0 < realTime) :
    percentTimeDiff realTime modelTime = 0 ↔ modelTime = realTime := by
  rw [percentTimeDiff_apply, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left hr.ne', sub_eq_zero, eq_comm]

end BaseModel

/-! ### Section 5: Time-Varying Mean Speed and Cohort Separation -/

section TimeVaryingSpeed

/-- Cohort of runners whose arrival time at checkpoint `i` lies in the `b`-th half-open
time window `[b * dt, (b + 1) * dt)`. -/
noncomputable def timeWindowGroup (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints)
    (dt : ℝ) (b : ℤ) : Finset (Fin tbl.numRunners) :=
  Finset.univ.filter fun r ↦
    (b : ℝ) * dt ≤ tbl.arrivalTime r i ∧ tbl.arrivalTime r i < ((b : ℝ) + 1) * dt

lemma timeWindowGroup_def (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (dt : ℝ)
    (b : ℤ) :
    timeWindowGroup tbl i dt b =
      Finset.univ.filter fun r ↦
        (b : ℝ) * dt ≤ tbl.arrivalTime r i ∧ tbl.arrivalTime r i < ((b : ℝ) + 1) * dt :=
  rfl

@[simp, grind =]
lemma timeWindowGroup_apply (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (dt : ℝ)
    (b : ℤ) :
    timeWindowGroup tbl i dt b =
      Finset.univ.filter fun r ↦
        (b : ℝ) * dt ≤ tbl.arrivalTime r i ∧ tbl.arrivalTime r i < ((b : ℝ) + 1) * dt :=
  rfl

/-- Time-varying segment mean speed $v(x, t)$ computed over the runners arriving at checkpoint
`i` within the `b`-th time window of width `dt` (totalized to `0` on empty cohorts). -/
noncomputable def timeVaryingSpeed (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints)
    (dt : ℝ) (b : ℤ) : ℝ :=
  if (timeWindowGroup tbl i dt b).Nonempty then
    (∑ r ∈ timeWindowGroup tbl i dt b, runnerSegmentSpeed tbl i j r) /
      ((timeWindowGroup tbl i dt b).card : ℝ)
  else 0

lemma timeVaryingSpeed_def (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints) (dt : ℝ)
    (b : ℤ) :
    timeVaryingSpeed tbl i j dt b =
      if (timeWindowGroup tbl i dt b).Nonempty then
        (∑ r ∈ timeWindowGroup tbl i dt b, runnerSegmentSpeed tbl i j r) /
          ((timeWindowGroup tbl i dt b).card : ℝ)
      else 0 :=
  rfl

/-- Evaluation of `timeVaryingSpeed` on a nonempty time-window cohort. -/
theorem timeVaryingSpeed_apply_nonempty {tbl : RunnerTimingTable}
    {i j : Fin tbl.numCheckpoints} {dt : ℝ} {b : ℤ}
    (hne : (timeWindowGroup tbl i dt b).Nonempty) :
    timeVaryingSpeed tbl i j dt b =
      (∑ r ∈ timeWindowGroup tbl i dt b, runnerSegmentSpeed tbl i j r) /
        ((timeWindowGroup tbl i dt b).card : ℝ) := by
  rw [timeVaryingSpeed_def]
  split_ifs
  rfl

/-- Evaluation of `timeVaryingSpeed` on an empty time-window cohort. -/
theorem timeVaryingSpeed_apply_empty {tbl : RunnerTimingTable}
    {i j : Fin tbl.numCheckpoints} {dt : ℝ} {b : ℤ}
    (hempty : ¬ (timeWindowGroup tbl i dt b).Nonempty) :
    timeVaryingSpeed tbl i j dt b = 0 := by
  rw [timeVaryingSpeed_def]
  split_ifs
  rfl

/-- Nonempty cohorts within a finite bin collection `B : Finset ℤ`. -/
noncomputable def nonemptyBins (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints)
    (dt : ℝ) (B : Finset ℤ) : Finset ℤ :=
  B.filter fun b ↦ (timeWindowGroup tbl i dt b).Nonempty

lemma nonemptyBins_def (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) (dt : ℝ)
    (B : Finset ℤ) :
    nonemptyBins tbl i dt B = B.filter fun b ↦ (timeWindowGroup tbl i dt b).Nonempty :=
  rfl

/-- For `0 < dt`, distinct integer time windows `[b * dt, (b + 1) * dt)` yield pairwise
disjoint runner cohorts. -/
theorem timeWindowGroup_pairwiseDisjoint (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints)
    {dt : ℝ} (hdt : 0 < dt) (B : Set ℤ) :
    B.PairwiseDisjoint (timeWindowGroup tbl i dt) := by
  intro b₁ _ b₂ _ hb
  rw [Function.onFun, Finset.disjoint_left]
  intro r hr₁ hr₂
  simp only [timeWindowGroup_apply, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
  rcases lt_or_gt_of_ne hb with hlt | hlt
  · have hle : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hmul : ((b₁ : ℝ) + 1) * dt ≤ (b₂ : ℝ) * dt := mul_le_mul_of_nonneg_right hle hdt.le
    linarith [hr₁.2, hr₂.1]
  · have hle : (b₂ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hmul : ((b₂ : ℝ) + 1) * dt ≤ (b₁ : ℝ) * dt := mul_le_mul_of_nonneg_right hle hdt.le
    linarith [hr₂.2, hr₁.1]

/-- For `0 < dt`, any bin collection `B` covering all runners partitions `tbl.numRunners` across
time-window cohorts. -/
theorem sum_card_timeWindowGroup (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints)
    {dt : ℝ} (hdt : 0 < dt) {B : Finset ℤ}
    (hcov : ∀ r, ∃ b ∈ B, r ∈ timeWindowGroup tbl i dt b) :
    ∑ b ∈ B, (timeWindowGroup tbl i dt b).card = tbl.numRunners := by
  have huniv : B.biUnion (timeWindowGroup tbl i dt) = Finset.univ := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact hcov r
  have hpw := timeWindowGroup_pairwiseDisjoint tbl i hdt (B : Set ℤ)
  rw [← Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne ↦ hpw hb₁ hb₂ hne), huniv,
    Finset.card_univ, Fintype.card_fin]

private lemma card_mul_timeVaryingSpeed (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints)
    (dt : ℝ) (b : ℤ) :
    ((timeWindowGroup tbl i dt b).card : ℝ) * timeVaryingSpeed tbl i j dt b =
      ∑ r ∈ timeWindowGroup tbl i dt b, runnerSegmentSpeed tbl i j r := by
  by_cases hne : (timeWindowGroup tbl i dt b).Nonempty
  · rw [timeVaryingSpeed_apply_nonempty hne, mul_div_cancel₀]
    exact (Nat.cast_pos.mpr hne.card_pos).ne'
  · rw [timeVaryingSpeed_apply_empty hne, mul_zero,
      Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

/-- Exact bin-decomposition / pooled mean identity: for `0 < dt` and any bin set `B` covering
all runners, the cohort-size-weighted sum of `timeVaryingSpeed` equals `(tbl.numRunners : ℝ) *
meanSegmentSpeed tbl i j`. -/
theorem sum_card_mul_timeVaryingSpeed (tbl : RunnerTimingTable) (i j : Fin tbl.numCheckpoints)
    {dt : ℝ} (hdt : 0 < dt) {B : Finset ℤ}
    (hcov : ∀ r, ∃ b ∈ B, r ∈ timeWindowGroup tbl i dt b) :
    ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * timeVaryingSpeed tbl i j dt b =
      (tbl.numRunners : ℝ) * meanSegmentSpeed tbl i j := by
  have huniv : B.biUnion (timeWindowGroup tbl i dt) = Finset.univ := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact hcov r
  have hpw := timeWindowGroup_pairwiseDisjoint tbl i hdt (B : Set ℤ)
  have hsum :
      ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * timeVaryingSpeed tbl i j dt b =
        ∑ r : Fin tbl.numRunners, runnerSegmentSpeed tbl i j r := by
    calc
      ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * timeVaryingSpeed tbl i j dt b
        = ∑ b ∈ B, ∑ r ∈ timeWindowGroup tbl i dt b, runnerSegmentSpeed tbl i j r := by
          refine Finset.sum_congr rfl fun b _ ↦ card_mul_timeVaryingSpeed tbl i j dt b
      _ = ∑ r ∈ B.biUnion (timeWindowGroup tbl i dt), runnerSegmentSpeed tbl i j r := by
          rw [← Finset.sum_biUnion (fun b₁ hb₁ b₂ hb₂ hne ↦ hpw hb₁ hb₂ hne)]
      _ = ∑ r : Fin tbl.numRunners, runnerSegmentSpeed tbl i j r := by rw [huniv]
  rw [hsum, meanSegmentSpeed_apply]
  by_cases hnr : tbl.numRunners = 0
  · simp [hnr]
  · rw [mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr hnr

/-- Cohort monotonicity ("hitting the wall") across two nonempty bins: if every runner in bin
`b₁` is strictly faster on segment `(i, j)` than every runner in bin `b₂`, then `b₂` has
strictly smaller time-varying mean speed than `b₁`. -/
theorem timeVaryingSpeed_lt_of_bin_faster (tbl : RunnerTimingTable)
    (i j : Fin tbl.numCheckpoints) (dt : ℝ) {b₁ b₂ : ℤ}
    (hne₁ : (timeWindowGroup tbl i dt b₁).Nonempty)
    (hne₂ : (timeWindowGroup tbl i dt b₂).Nonempty)
    (hfaster : ∀ r₁ ∈ timeWindowGroup tbl i dt b₁, ∀ r₂ ∈ timeWindowGroup tbl i dt b₂,
      runnerSegmentSpeed tbl i j r₂ < runnerSegmentSpeed tbl i j r₁) :
    timeVaryingSpeed tbl i j dt b₂ < timeVaryingSpeed tbl i j dt b₁ := by
  rcases hne₁ with ⟨r₁₀, hr₁₀⟩
  rcases hne₂ with ⟨r₂₀, hr₂₀⟩
  have hne₁' : (timeWindowGroup tbl i dt b₁).Nonempty := ⟨r₁₀, hr₁₀⟩
  have hne₂' : (timeWindowGroup tbl i dt b₂).Nonempty := ⟨r₂₀, hr₂₀⟩
  let m₁ : ℝ := (timeWindowGroup tbl i dt b₁).inf' hne₁' (runnerSegmentSpeed tbl i j)
  let M₂ : ℝ := (timeWindowGroup tbl i dt b₂).sup' hne₂' (runnerSegmentSpeed tbl i j)
  obtain ⟨r₁min, hr₁min, hm₁_eq⟩ :=
    Finset.exists_mem_eq_inf' hne₁' (runnerSegmentSpeed tbl i j)
  obtain ⟨r₂max, hr₂max, hM₂_eq⟩ :=
    Finset.exists_mem_eq_sup' hne₂' (runnerSegmentSpeed tbl i j)
  have hgap : M₂ < m₁ := by
    change (timeWindowGroup tbl i dt b₂).sup' hne₂' (runnerSegmentSpeed tbl i j) <
        (timeWindowGroup tbl i dt b₁).inf' hne₁' (runnerSegmentSpeed tbl i j)
    rw [hM₂_eq, hm₁_eq]
    exact hfaster r₁min hr₁min r₂max hr₂max
  have hc₁ : (0 : ℝ) < ((timeWindowGroup tbl i dt b₁).card : ℝ) :=
    Nat.cast_pos.mpr hne₁'.card_pos
  have hc₂ : (0 : ℝ) < ((timeWindowGroup tbl i dt b₂).card : ℝ) :=
    Nat.cast_pos.mpr hne₂'.card_pos
  have hlow₁ : m₁ ≤ timeVaryingSpeed tbl i j dt b₁ := by
    rw [timeVaryingSpeed_apply_nonempty hne₁', le_div_iff₀ hc₁]
    calc
      m₁ * ((timeWindowGroup tbl i dt b₁).card : ℝ)
        = ∑ _r ∈ timeWindowGroup tbl i dt b₁, m₁ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ timeWindowGroup tbl i dt b₁, runnerSegmentSpeed tbl i j r :=
          Finset.sum_le_sum fun r hr ↦ Finset.inf'_le _ hr
  have hupp₂ : timeVaryingSpeed tbl i j dt b₂ ≤ M₂ := by
    rw [timeVaryingSpeed_apply_nonempty hne₂', div_le_iff₀ hc₂]
    calc
      ∑ r ∈ timeWindowGroup tbl i dt b₂, runnerSegmentSpeed tbl i j r
        ≤ ∑ _r ∈ timeWindowGroup tbl i dt b₂, M₂ :=
          Finset.sum_le_sum fun r hr ↦ Finset.le_sup' _ hr
      _ = M₂ * ((timeWindowGroup tbl i dt b₂).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hupp₂.trans_lt (hgap.trans_le hlow₁)

/-- Cohort monotonicity ("hitting the wall") derived from earlier arrival time at checkpoint `i`:
for `0 < dt` and `b₁ < b₂`, if earlier arrivals at `i` strictly imply higher speeds on `(i, j)`,
then bin `b₂` has strictly smaller time-varying mean speed than bin `b₁`. -/
theorem timeVaryingSpeed_lt_of_arrival_faster (tbl : RunnerTimingTable)
    (i j : Fin tbl.numCheckpoints) {dt : ℝ} (hdt : 0 < dt) {b₁ b₂ : ℤ} (hb : b₁ < b₂)
    (hne₁ : (timeWindowGroup tbl i dt b₁).Nonempty)
    (hne₂ : (timeWindowGroup tbl i dt b₂).Nonempty)
    (hanti : ∀ r₁ r₂, tbl.arrivalTime r₁ i < tbl.arrivalTime r₂ i →
      runnerSegmentSpeed tbl i j r₂ < runnerSegmentSpeed tbl i j r₁) :
    timeVaryingSpeed tbl i j dt b₂ < timeVaryingSpeed tbl i j dt b₁ := by
  refine timeVaryingSpeed_lt_of_bin_faster tbl i j dt hne₁ hne₂ fun r₁ hr₁ r₂ hr₂ ↦ ?_
  simp only [timeWindowGroup_apply, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
  have hle : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hb
  have hmul : ((b₁ : ℝ) + 1) * dt ≤ (b₂ : ℝ) * dt := mul_le_mul_of_nonneg_right hle hdt.le
  exact hanti r₁ r₂ (hr₁.2.trans_le (hmul.trans hr₂.1))

/-- Pooled underestimation of lead cohorts: if a covering bin collection `B` contains a maximum
nonempty cohort `bmax` and a strictly slower nonempty cohort `b₀`, then `meanSegmentSpeed` is
strictly less than the speed of `bmax`. -/
theorem meanSegmentSpeed_lt_max_binSpeed (tbl : RunnerTimingTable)
    (i j : Fin tbl.numCheckpoints) {dt : ℝ} (hdt : 0 < dt) {B : Finset ℤ}
    (hcov : ∀ r, ∃ b ∈ B, r ∈ timeWindowGroup tbl i dt b)
    {bmax b₀ : ℤ} (hb₀ : b₀ ∈ B)
    (hne_max : (timeWindowGroup tbl i dt bmax).Nonempty)
    (hne₀ : (timeWindowGroup tbl i dt b₀).Nonempty)
    (hmax : ∀ b ∈ B, (timeWindowGroup tbl i dt b).Nonempty →
      timeVaryingSpeed tbl i j dt b ≤ timeVaryingSpeed tbl i j dt bmax)
    (hstrict : timeVaryingSpeed tbl i j dt b₀ < timeVaryingSpeed tbl i j dt bmax) :
    meanSegmentSpeed tbl i j < timeVaryingSpeed tbl i j dt bmax := by
  have hnr : 0 < tbl.numRunners := by
    rcases hne_max with ⟨r, _⟩
    exact Fin.pos r
  have hnr_pos : (0 : ℝ) < (tbl.numRunners : ℝ) := Nat.cast_pos.mpr hnr
  have hdecomp := sum_card_mul_timeVaryingSpeed tbl i j hdt hcov
  have hcards := sum_card_timeWindowGroup tbl i hdt hcov
  let vmax := timeVaryingSpeed tbl i j dt bmax
  have hsum_lt :
      ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * timeVaryingSpeed tbl i j dt b <
        ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * vmax := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro b hb
      by_cases hne : (timeWindowGroup tbl i dt b).Nonempty
      · exact mul_le_mul_of_nonneg_left (hmax b hb hne) (Nat.cast_nonneg _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero,
          zero_mul, zero_mul]
    · refine ⟨b₀, hb₀, mul_lt_mul_of_pos_left hstrict (Nat.cast_pos.mpr hne₀.card_pos)⟩
  have hrhs : ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * vmax =
      (tbl.numRunners : ℝ) * vmax := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hcards]
  rw [hdecomp, hrhs] at hsum_lt
  exact lt_of_mul_lt_mul_left hsum_lt hnr_pos.le

/-- Pooled overestimation of trailing cohorts: if a covering bin collection `B` contains a minimum
nonempty cohort `bmin` and a strictly faster nonempty cohort `b₀`, then `meanSegmentSpeed` is
strictly greater than the speed of `bmin`. -/
theorem min_binSpeed_lt_meanSegmentSpeed (tbl : RunnerTimingTable)
    (i j : Fin tbl.numCheckpoints) {dt : ℝ} (hdt : 0 < dt) {B : Finset ℤ}
    (hcov : ∀ r, ∃ b ∈ B, r ∈ timeWindowGroup tbl i dt b)
    {bmin b₀ : ℤ} (hb₀ : b₀ ∈ B)
    (hne_min : (timeWindowGroup tbl i dt bmin).Nonempty)
    (hne₀ : (timeWindowGroup tbl i dt b₀).Nonempty)
    (hmin : ∀ b ∈ B, (timeWindowGroup tbl i dt b).Nonempty →
      timeVaryingSpeed tbl i j dt bmin ≤ timeVaryingSpeed tbl i j dt b)
    (hstrict : timeVaryingSpeed tbl i j dt bmin < timeVaryingSpeed tbl i j dt b₀) :
    timeVaryingSpeed tbl i j dt bmin < meanSegmentSpeed tbl i j := by
  have hnr : 0 < tbl.numRunners := by
    rcases hne_min with ⟨r, _⟩
    exact Fin.pos r
  have hnr_pos : (0 : ℝ) < (tbl.numRunners : ℝ) := Nat.cast_pos.mpr hnr
  have hdecomp := sum_card_mul_timeVaryingSpeed tbl i j hdt hcov
  have hcards := sum_card_timeWindowGroup tbl i hdt hcov
  let vmin := timeVaryingSpeed tbl i j dt bmin
  have hsum_lt :
      ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * vmin <
        ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * timeVaryingSpeed tbl i j dt b := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro b hb
      by_cases hne : (timeWindowGroup tbl i dt b).Nonempty
      · exact mul_le_mul_of_nonneg_left (hmin b hb hne) (Nat.cast_nonneg _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero,
          zero_mul, zero_mul]
    · refine ⟨b₀, hb₀, mul_lt_mul_of_pos_left hstrict (Nat.cast_pos.mpr hne₀.card_pos)⟩
  have hlhs : ∑ b ∈ B, ((timeWindowGroup tbl i dt b).card : ℝ) * vmin =
      (tbl.numRunners : ℝ) * vmin := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hcards]
  rw [hlhs, hdecomp] at hsum_lt
  exact lt_of_mul_lt_mul_left hsum_lt hnr_pos.le

/-- Whenever a covering bin collection `B` contains two nonempty cohorts with distinct speeds,
there exist nonempty extreme cohorts straddling `meanSegmentSpeed` strictly. -/
theorem exists_bin_speed_straddling_meanSegmentSpeed (tbl : RunnerTimingTable)
    (i j : Fin tbl.numCheckpoints) {dt : ℝ} (hdt : 0 < dt) {B : Finset ℤ}
    (hcov : ∀ r, ∃ b ∈ B, r ∈ timeWindowGroup tbl i dt b)
    {b₁ b₂ : ℤ} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hne₁ : (timeWindowGroup tbl i dt b₁).Nonempty)
    (hne₂ : (timeWindowGroup tbl i dt b₂).Nonempty)
    (hne_speed : timeVaryingSpeed tbl i j dt b₁ ≠ timeVaryingSpeed tbl i j dt b₂) :
    ∃ bmin ∈ B, ∃ bmax ∈ B,
      (timeWindowGroup tbl i dt bmin).Nonempty ∧
      (timeWindowGroup tbl i dt bmax).Nonempty ∧
      timeVaryingSpeed tbl i j dt bmin < meanSegmentSpeed tbl i j ∧
      meanSegmentSpeed tbl i j < timeVaryingSpeed tbl i j dt bmax := by
  let Bne := nonemptyBins tbl i dt B
  have hBne : Bne.Nonempty := ⟨b₁, Finset.mem_filter.mpr ⟨hb₁, hne₁⟩⟩
  obtain ⟨bmin, hbmin_ne, hbmin_eq⟩ :=
    Finset.exists_mem_eq_inf' hBne (timeVaryingSpeed tbl i j dt)
  obtain ⟨bmax, hbmax_ne, hbmax_eq⟩ :=
    Finset.exists_mem_eq_sup' hBne (timeVaryingSpeed tbl i j dt)
  have hbmin_mem : bmin ∈ B := (Finset.mem_filter.mp hbmin_ne).1
  have hne_min : (timeWindowGroup tbl i dt bmin).Nonempty := (Finset.mem_filter.mp hbmin_ne).2
  have hbmax_mem : bmax ∈ B := (Finset.mem_filter.mp hbmax_ne).1
  have hne_max : (timeWindowGroup tbl i dt bmax).Nonempty := (Finset.mem_filter.mp hbmax_ne).2
  have hmin_le : ∀ b ∈ B, (timeWindowGroup tbl i dt b).Nonempty →
      timeVaryingSpeed tbl i j dt bmin ≤ timeVaryingSpeed tbl i j dt b := by
    intro b hb hneb
    rw [← hbmin_eq]
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hb, hneb⟩)
  have hle_max : ∀ b ∈ B, (timeWindowGroup tbl i dt b).Nonempty →
      timeVaryingSpeed tbl i j dt b ≤ timeVaryingSpeed tbl i j dt bmax := by
    intro b hb hneb
    rw [← hbmax_eq]
    exact Finset.le_sup' _ (Finset.mem_filter.mpr ⟨hb, hneb⟩)
  have hlt_min : ∃ b₀ ∈ B, (timeWindowGroup tbl i dt b₀).Nonempty ∧
      timeVaryingSpeed tbl i j dt bmin < timeVaryingSpeed tbl i j dt b₀ := by
    by_cases heq1 : timeVaryingSpeed tbl i j dt bmin = timeVaryingSpeed tbl i j dt b₁
    · refine ⟨b₂, hb₂, hne₂, lt_of_le_of_ne (hmin_le b₂ hb₂ hne₂) ?_⟩
      rwa [heq1]
    · exact ⟨b₁, hb₁, hne₁, lt_of_le_of_ne (hmin_le b₁ hb₁ hne₁) heq1⟩
  have hlt_max : ∃ b₀ ∈ B, (timeWindowGroup tbl i dt b₀).Nonempty ∧
      timeVaryingSpeed tbl i j dt b₀ < timeVaryingSpeed tbl i j dt bmax := by
    by_cases heq1 : timeVaryingSpeed tbl i j dt b₁ = timeVaryingSpeed tbl i j dt bmax
    · refine ⟨b₂, hb₂, hne₂, lt_of_le_of_ne (hle_max b₂ hb₂ hne₂) ?_⟩
      rw [← heq1]
      exact hne_speed.symm
    · exact ⟨b₁, hb₁, hne₁, lt_of_le_of_ne (hle_max b₁ hb₁ hne₁) heq1⟩
  rcases hlt_min with ⟨b₀min, hb₀min, hne₀min, hstrict_min⟩
  rcases hlt_max with ⟨b₀max, hb₀max, hne₀max, hstrict_max⟩
  exact ⟨bmin, hbmin_mem, bmax, hbmax_mem, hne_min, hne_max,
    min_binSpeed_lt_meanSegmentSpeed tbl i j hdt hcov hb₀min hne_min hne₀min
      hmin_le hstrict_min,
    meanSegmentSpeed_lt_max_binSpeed tbl i j hdt hcov hb₀max hne_max hne₀max
      hle_max hstrict_max⟩

/-- Whenever a covering bin collection `B` contains two nonempty cohorts with distinct speeds,
`meanSegmentSpeed` lies strictly between `inf'` and `sup'` over `nonemptyBins tbl i dt B`. -/
theorem inf'_lt_meanSegmentSpeed_lt_sup' (tbl : RunnerTimingTable)
    (i j : Fin tbl.numCheckpoints) {dt : ℝ} (hdt : 0 < dt) {B : Finset ℤ}
    (hcov : ∀ r, ∃ b ∈ B, r ∈ timeWindowGroup tbl i dt b)
    {b₁ b₂ : ℤ} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hne₁ : (timeWindowGroup tbl i dt b₁).Nonempty)
    (hne₂ : (timeWindowGroup tbl i dt b₂).Nonempty)
    (hne_speed : timeVaryingSpeed tbl i j dt b₁ ≠ timeVaryingSpeed tbl i j dt b₂)
    (hBne : (nonemptyBins tbl i dt B).Nonempty :=
      ⟨b₁, Finset.mem_filter.mpr ⟨hb₁, hne₁⟩⟩) :
    (nonemptyBins tbl i dt B).inf' hBne (timeVaryingSpeed tbl i j dt) <
        meanSegmentSpeed tbl i j ∧
      meanSegmentSpeed tbl i j <
        (nonemptyBins tbl i dt B).sup' hBne (timeVaryingSpeed tbl i j dt) := by
  obtain ⟨bmin, hbmin, bmax, hbmax, hne_min, hne_max, hlt_lo, hlt_hi⟩ :=
    exists_bin_speed_straddling_meanSegmentSpeed tbl i j hdt hcov hb₁ hb₂ hne₁ hne₂ hne_speed
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt
      (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hbmin, hne_min⟩)) hlt_lo
  · exact lt_of_lt_of_le hlt_hi
      (Finset.le_sup' _ (Finset.mem_filter.mpr ⟨hbmax, hne_max⟩))

/-- Reorder the runners in a `RunnerTimingTable` by a permutation `σ : Equiv.Perm`. -/
def permRunners (tbl : RunnerTimingTable) (σ : Equiv.Perm (Fin tbl.numRunners)) :
    RunnerTimingTable where
  numRunners := tbl.numRunners
  numCheckpoints := tbl.numCheckpoints
  checkpointDist := tbl.checkpointDist
  arrivalTime r i := tbl.arrivalTime (σ r) i

lemma permRunners_def (tbl : RunnerTimingTable) (σ : Equiv.Perm (Fin tbl.numRunners)) :
    permRunners tbl σ =
      ⟨tbl.numRunners, tbl.numCheckpoints, tbl.checkpointDist,
        fun r i ↦ tbl.arrivalTime (σ r) i⟩ :=
  rfl

/-- Runner permutations preserve table admissibility. -/
theorem isAdmissibleTimingTable_permRunners {tbl : RunnerTimingTable}
    (htbl : IsAdmissibleTimingTable tbl) (σ : Equiv.Perm (Fin tbl.numRunners)) :
    IsAdmissibleTimingTable (permRunners tbl σ) :=
  ⟨htbl.1, htbl.2.1, htbl.2.2.1, fun r ↦ htbl.2.2.2.1 (σ r), fun r i ↦ htbl.2.2.2.2 (σ r) i⟩

/-- Reordering runners preserves `timeVaryingSpeed` identically across every time window. -/
theorem timeVaryingSpeed_permRunners (tbl : RunnerTimingTable)
    (σ : Equiv.Perm (Fin tbl.numRunners)) (i j : Fin tbl.numCheckpoints) (dt : ℝ) (b : ℤ) :
    timeVaryingSpeed (permRunners tbl σ) i j dt b = timeVaryingSpeed tbl i j dt b := by
  let g := timeWindowGroup tbl i dt b
  let g' := timeWindowGroup (permRunners tbl σ) i dt b
  have hmem : ∀ r : Fin tbl.numRunners, r ∈ g' ↔ σ r ∈ g := fun r ↦ by
    simp only [g, g', timeWindowGroup]
    exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩,
      fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩
  have hcard : g'.card = g.card := by
    refine Finset.card_bij (fun r _ ↦ σ r) (fun r hr ↦ (hmem r).mp hr)
      (fun r₁ _ r₂ _ h ↦ σ.injective h) ?_
    intro s hs; exact ⟨σ.symm s, (hmem (σ.symm s)).mpr (by simpa using hs), by simp⟩
  have hLdef : timeVaryingSpeed (permRunners tbl σ) i j dt b =
      if g'.Nonempty then (∑ r ∈ g', runnerSegmentSpeed (permRunners tbl σ) i j r) / (g'.card : ℝ)
      else 0 := rfl
  rw [hLdef, timeVaryingSpeed_def tbl]
  by_cases hne : g.Nonempty
  · have hne' : g'.Nonempty := by
      rcases hne with ⟨s, hs⟩
      exact ⟨σ.symm s, (hmem (σ.symm s)).mpr (by simpa using hs)⟩
    have hsum :
        (∑ r ∈ g', runnerSegmentSpeed (permRunners tbl σ) i j r) =
          ∑ s ∈ g, runnerSegmentSpeed tbl i j s := by
      refine Finset.sum_bij (fun r _ ↦ σ r) (fun r hr ↦ (hmem r).mp hr)
        (fun r₁ _ r₂ _ h ↦ σ.injective h) ?_ (fun r _ ↦ rfl)
      intro s hs; exact ⟨σ.symm s, (hmem (σ.symm s)).mpr (by simpa using hs), by simp⟩
    split_ifs
    rw [hsum, hcard]
  · have hne' : ¬ g'.Nonempty := by rintro ⟨r, hr⟩; exact hne ⟨σ r, (hmem r).mp hr⟩
    split_ifs
    rfl

/-- For any checkpoint `i`, there exists a runner-sorting permutation `σ` making arrival times at
`i` monotone nondecreasing without altering `timeVaryingSpeed`. -/
theorem exists_perm_monotone_arrivalTime (tbl : RunnerTimingTable) (i : Fin tbl.numCheckpoints) :
    ∃ σ : Equiv.Perm (Fin tbl.numRunners),
      Monotone (fun r ↦ (permRunners tbl σ).arrivalTime r i) ∧
        ∀ j dt b, timeVaryingSpeed (permRunners tbl σ) i j dt b =
          timeVaryingSpeed tbl i j dt b := by
  let σ : Equiv.Perm (Fin tbl.numRunners) := Tuple.sort (fun r ↦ tbl.arrivalTime r i)
  exact ⟨σ, Tuple.monotone_sort (fun r ↦ tbl.arrivalTime r i),
    fun j dt b ↦ timeVaryingSpeed_permRunners tbl σ i j dt b⟩

end TimeVaryingSpeed

/-! ### Concrete Columbus-Style 6-Point Multi-Runner Witness -/

section ColumbusWitness

/-- Six-checkpoint course distances matching the 2023 Columbus Marathon checkpoints
(`0, 7, 15, 21.1, 32.2, 42.195` km). -/
noncomputable def columbusCheckpoints : Fin 6 → ℝ :=
  ![0, 7, 15, 21.1, 32.2, 42.195]

/-- Four-runner arrival times (in hr) across the six Columbus checkpoints, spanning fast wave-1
runners (reaching 15 km in hour 0) and slower wave-2 runners (reaching 15 km in hour 2 and
slowing down on the back half). -/
noncomputable def columbusArrivals : Fin 4 → Fin 6 → ℝ :=
  ![ ![0, 0.4, 0.9, 1.3, 2.0, 2.6],
     ![0.05, 0.45, 0.95, 1.4, 2.15, 2.85],
     ![0.1, 1.0, 2.2, 3.2, 5.2, 6.9],
     ![0.15, 1.1, 2.4, 3.5, 5.6, 7.6] ]

/-- Concrete Columbus-style six-checkpoint four-runner timing table. -/
noncomputable def columbusSampleTable : RunnerTimingTable where
  numRunners := 4
  numCheckpoints := 6
  checkpointDist := columbusCheckpoints
  arrivalTime := columbusArrivals

private lemma columbus_arrival_nonneg (r : Fin 4) (i : Fin 6) :
    0 ≤ columbusArrivals r i := by
  fin_cases r <;> fin_cases i <;> norm_num [columbusArrivals]

/-- The concrete Columbus-style six-checkpoint timing table is admissible. -/
theorem columbusSampleTable_admissible : IsAdmissibleTimingTable columbusSampleTable := by
  refine ⟨by norm_num [columbusSampleTable], by norm_num [columbusSampleTable], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [columbusSampleTable, columbusCheckpoints] <;> norm_num
  · intro r i j hij
    fin_cases r <;> fin_cases i <;> fin_cases j <;>
      simp_all [columbusSampleTable, columbusArrivals] <;> norm_num
  · exact columbus_arrival_nonneg

/-- At the 15 km checkpoint (`i = 2`), the crossing flow over `[0.5, 1.5]` (`dt = 1` hr) is
strictly positive (`2` runners/hr). -/
theorem columbusSampleTable_empiricalFlow_pos :
    empiricalFlow columbusSampleTable ⟨2, by norm_num [columbusSampleTable]⟩ 0.5 1 = 2 ∧
      0 < empiricalFlow columbusSampleTable ⟨2, by norm_num [columbusSampleTable]⟩ 0.5 1 := by
  let c2 : Fin columbusSampleTable.numCheckpoints := ⟨2, by norm_num [columbusSampleTable]⟩
  let r0 : Fin columbusSampleTable.numRunners := ⟨0, by norm_num [columbusSampleTable]⟩
  let r1 : Fin columbusSampleTable.numRunners := ⟨1, by norm_num [columbusSampleTable]⟩
  have hfilt :
      (Finset.univ.filter fun r : Fin columbusSampleTable.numRunners ↦
        (0.5 : ℝ) ≤ columbusSampleTable.arrivalTime r c2 ∧
          columbusSampleTable.arrivalTime r c2 ≤ 0.5 + 1) = {r0, r1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases r with ⟨rn, hrn⟩
    have hrn4 : rn < 4 := hrn
    interval_cases rn
    · simp only [c2, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [c2, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [c2, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [c2, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
  have hne : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r1] at this
  have hval : empiricalFlow columbusSampleTable c2 0.5 1 = 2 := by
    change ((Finset.univ.filter fun r : Fin columbusSampleTable.numRunners ↦
        (0.5 : ℝ) ≤ columbusSampleTable.arrivalTime r c2 ∧
          columbusSampleTable.arrivalTime r c2 ≤ 0.5 + 1).card : ℝ) / 1 = 2
    rw [hfilt, Finset.card_pair hne]
    norm_num
  exact ⟨hval, by linarith⟩

/-- Between 7 km and 15 km (`i = 1`), the empirical runner density at `t = 0.8` hr is strictly
positive (`1 / 4` runners/km). -/
theorem columbusSampleTable_empiricalDensity_pos :
    empiricalDensity columbusSampleTable ⟨1, by norm_num [columbusSampleTable]⟩ 0.8 = 1 / 4 ∧
      0 < empiricalDensity columbusSampleTable ⟨1, by norm_num [columbusSampleTable]⟩ 0.8 := by
  let c1 : Fin (columbusSampleTable.numCheckpoints - 1) := ⟨1, by norm_num [columbusSampleTable]⟩
  let r0 : Fin columbusSampleTable.numRunners := ⟨0, by norm_num [columbusSampleTable]⟩
  let r1 : Fin columbusSampleTable.numRunners := ⟨1, by norm_num [columbusSampleTable]⟩
  have hfilt :
      (Finset.univ.filter fun r : Fin columbusSampleTable.numRunners ↦
        columbusSampleTable.arrivalTime r ⟨c1.1, by omega⟩ ≤ (0.8 : ℝ) ∧
          (0.8 : ℝ) < columbusSampleTable.arrivalTime r ⟨c1.1 + 1, by omega⟩) = {r0, r1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases r with ⟨rn, hrn⟩
    have hrn4 : rn < 4 := hrn
    interval_cases rn
    · simp only [c1, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [c1, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [c1, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [c1, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
  have hne : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r1] at this
  have hval : empiricalDensity columbusSampleTable c1 0.8 = 1 / 4 := by
    change ((Finset.univ.filter fun r : Fin columbusSampleTable.numRunners ↦
        columbusSampleTable.arrivalTime r ⟨c1.1, by omega⟩ ≤ (0.8 : ℝ) ∧
          (0.8 : ℝ) < columbusSampleTable.arrivalTime r ⟨c1.1 + 1, by omega⟩).card : ℝ) /
      (columbusSampleTable.checkpointDist ⟨c1.1 + 1, by omega⟩ -
        columbusSampleTable.checkpointDist ⟨c1.1, by omega⟩) = 1 / 4
    rw [hfilt, Finset.card_pair hne]
    simp only [c1, columbusSampleTable, columbusCheckpoints]
    norm_num
  exact ⟨hval, by linarith⟩

/-- Strict cohort separation on the 15 km to 21.1 km segment (`i = 2, j = 3`, `dt = 1` hr):
hour-0 runners strictly exceed the pooled mean speed, which strictly exceeds hour-2 runners. -/
theorem columbusSampleTable_cohort_separation :
    timeVaryingSpeed columbusSampleTable
        ⟨2, by norm_num [columbusSampleTable]⟩
        ⟨3, by norm_num [columbusSampleTable]⟩ 1 2 <
      meanSegmentSpeed columbusSampleTable
        ⟨2, by norm_num [columbusSampleTable]⟩
        ⟨3, by norm_num [columbusSampleTable]⟩ ∧
      meanSegmentSpeed columbusSampleTable
          ⟨2, by norm_num [columbusSampleTable]⟩
          ⟨3, by norm_num [columbusSampleTable]⟩ <
        timeVaryingSpeed columbusSampleTable
          ⟨2, by norm_num [columbusSampleTable]⟩
          ⟨3, by norm_num [columbusSampleTable]⟩ 1 0 := by
  let i : Fin columbusSampleTable.numCheckpoints := ⟨2, by norm_num [columbusSampleTable]⟩
  let j : Fin columbusSampleTable.numCheckpoints := ⟨3, by norm_num [columbusSampleTable]⟩
  let r0 : Fin columbusSampleTable.numRunners := ⟨0, by norm_num [columbusSampleTable]⟩
  let r1 : Fin columbusSampleTable.numRunners := ⟨1, by norm_num [columbusSampleTable]⟩
  let r2 : Fin columbusSampleTable.numRunners := ⟨2, by norm_num [columbusSampleTable]⟩
  let r3 : Fin columbusSampleTable.numRunners := ⟨3, by norm_num [columbusSampleTable]⟩
  have hr01 : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r1] at this
  have hr23 : r2 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r2, r3] at this
  have hg0 : timeWindowGroup columbusSampleTable i 1 0 = {r0, r1} := by
    ext r
    simp only [timeWindowGroup_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rcases r with ⟨rn, hrn⟩
    have hrn4 : rn < 4 := hrn
    interval_cases rn
    · simp only [i, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [i, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [i, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [i, r0, r1, columbusSampleTable, columbusArrivals]; norm_num
  have hg2 : timeWindowGroup columbusSampleTable i 1 2 = {r2, r3} := by
    ext r
    simp only [timeWindowGroup_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rcases r with ⟨rn, hrn⟩
    have hrn4 : rn < 4 := hrn
    interval_cases rn
    · simp only [i, r2, r3, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [i, r2, r3, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [i, r2, r3, columbusSampleTable, columbusArrivals]; norm_num
    · simp only [i, r2, r3, columbusSampleTable, columbusArrivals]; norm_num
  have hne0 : (timeWindowGroup columbusSampleTable i 1 0).Nonempty := by
    rw [hg0]; exact ⟨r0, by simp⟩
  have hne2 : (timeWindowGroup columbusSampleTable i 1 2).Nonempty := by
    rw [hg2]; exact ⟨r2, by simp⟩
  have hv0 : timeVaryingSpeed columbusSampleTable i j 1 0 = (15.25 + 122 / 9) / 2 := by
    rw [timeVaryingSpeed_apply_nonempty hne0, hg0, Finset.sum_pair hr01, Finset.card_pair hr01]
    simp only [runnerSegmentSpeed_apply, i, j, r0, r1, columbusSampleTable, columbusCheckpoints,
      columbusArrivals]
    norm_num
  have hv2 : timeVaryingSpeed columbusSampleTable i j 1 2 = (6.1 + 61 / 11) / 2 := by
    rw [timeVaryingSpeed_apply_nonempty hne2, hg2, Finset.sum_pair hr23, Finset.card_pair hr23]
    simp only [runnerSegmentSpeed_apply, i, j, r2, r3, columbusSampleTable, columbusCheckpoints,
      columbusArrivals]
    norm_num
  have hcov : ∀ r, ∃ b ∈ ({0, 2} : Finset ℤ), r ∈ timeWindowGroup columbusSampleTable i 1 b := by
    intro r
    rcases r with ⟨rn, hrn⟩
    have hrn4 : rn < 4 := hrn
    interval_cases rn
    · exact ⟨0, by simp, by rw [hg0]; exact Finset.mem_insert_self _ _⟩
    · exact ⟨0, by simp, by rw [hg0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact ⟨2, by simp, by rw [hg2]; exact Finset.mem_insert_self _ _⟩
    · exact ⟨2, by simp, by rw [hg2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hne_sp :
      timeVaryingSpeed columbusSampleTable i j 1 0 ≠
        timeVaryingSpeed columbusSampleTable i j 1 2 := by
    rw [hv0, hv2]; norm_num
  obtain ⟨bmin, hbmin, bmax, hbmax, _hne_min, _hne_max, hlo, hhi⟩ :=
    exists_bin_speed_straddling_meanSegmentSpeed columbusSampleTable i j one_pos hcov
      (by simp : (0 : ℤ) ∈ ({0, 2} : Finset ℤ)) (by simp : (2 : ℤ) ∈ ({0, 2} : Finset ℤ))
      hne0 hne2 hne_sp
  have hmin_eq : bmin = 2 := by
    rcases Finset.mem_insert.mp hbmin with rfl | hbmin'
    · exfalso
      have hlt := lt_trans hlo hhi
      rcases Finset.mem_insert.mp hbmax with rfl | hbmax'
      · exact (lt_irrefl _ hlt)
      · rw [Finset.mem_singleton.mp hbmax', hv0, hv2] at hlt
        norm_num at hlt
    · exact Finset.mem_singleton.mp hbmin'
  have hmax_eq : bmax = 0 := by
    rcases Finset.mem_insert.mp hbmax with rfl | hbmax'
    · rfl
    · exfalso
      rw [hmin_eq, hv2] at hlo
      rw [Finset.mem_singleton.mp hbmax', hv2] at hhi
      exact lt_irrefl _ (lt_trans hlo hhi)
  rw [hmin_eq] at hlo
  rw [hmax_eq] at hhi
  exact ⟨hlo, hhi⟩

/-- Concrete evaluations of `meanDataTime`, `checkpointRMSE`, `meanModelTime`,
`percentTimeDiff`, and `tanhDiffusivity` on Columbus-scale test profiles. -/
theorem columbusSampleTable_metric_evaluations :
    meanDataTime (fun r ↦ columbusSampleTable.arrivalTime r
        ⟨2, by norm_num [columbusSampleTable]⟩) = 129 / 80 ∧
      checkpointRMSE ![10, 11, 8] ![10, 12, 8] <
        checkpointRMSE ![10, 11, 8] ![11, 9, 8] ∧
      meanModelTime ![1, 2, 1] ![0.5, 1.5, 2.5] = 3 / 2 ∧
      0 < percentTimeDiff
        (meanDataTime (fun r ↦ columbusSampleTable.arrivalTime r
          ⟨2, by norm_num [columbusSampleTable]⟩))
        (meanModelTime ![1, 2, 1] ![0.5, 1.5, 2.5]) ∧
      percentTimeDiff
        (meanDataTime (fun r ↦ columbusSampleTable.arrivalTime r
          ⟨2, by norm_num [columbusSampleTable]⟩))
        (meanModelTime ![1, 2, 1] ![0.75, 1.75, 2.75]) < 0 ∧
      (∀ x, 0 < tanhDiffusivity 0.5 0.4 0.2 20 x) := by
  have hmean_data :
      meanDataTime (fun r ↦ columbusSampleTable.arrivalTime r
        ⟨2, by norm_num [columbusSampleTable]⟩) = 129 / 80 := by
    rw [meanDataTime_apply]
    have hsum :
        (∑ r : Fin columbusSampleTable.numRunners,
          columbusSampleTable.arrivalTime r ⟨2, by norm_num [columbusSampleTable]⟩) =
            0.9 + 0.95 + 2.2 + 2.4 := by
      change ∑ r : Fin 4, columbusArrivals r 2 = 0.9 + 0.95 + 2.2 + 2.4
      rw [Fin.sum_univ_four]
      norm_num [columbusArrivals]
    rw [hsum]
    norm_num [columbusSampleTable]
  have hrmse :
      checkpointRMSE ![10, 11, 8] ![10, 12, 8] <
        checkpointRMSE ![10, 11, 8] ![11, 9, 8] := by
    have hsq :
        checkpointRMSE ![10, 11, 8] ![10, 12, 8] ^ 2 <
          checkpointRMSE ![10, 11, 8] ![11, 9, 8] ^ 2 := by
      rw [checkpointRMSE_sq_eq_sampleMSE, checkpointRMSE_sq_eq_sampleMSE,
        Statistics.sampleMSE_apply, Statistics.sampleMSE_apply,
        Fin.sum_univ_three, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (checkpointRMSE_nonneg _ _) hsq
  have hmean_model₁ : meanModelTime ![1, 2, 1] ![0.5, 1.5, 2.5] = 3 / 2 := by
    rw [meanModelTime_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  have hmean_model₂ : meanModelTime ![1, 2, 1] ![0.75, 1.75, 2.75] = 7 / 4 := by
    rw [meanModelTime_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  have hpct_pos :
      0 < percentTimeDiff
        (meanDataTime (fun r ↦ columbusSampleTable.arrivalTime r
          ⟨2, by norm_num [columbusSampleTable]⟩))
        (meanModelTime ![1, 2, 1] ![0.5, 1.5, 2.5]) := by
    rw [hmean_data, hmean_model₁, percentTimeDiff_pos_iff (by norm_num)]
    norm_num
  have hpct_neg :
      percentTimeDiff
        (meanDataTime (fun r ↦ columbusSampleTable.arrivalTime r
          ⟨2, by norm_num [columbusSampleTable]⟩))
        (meanModelTime ![1, 2, 1] ![0.75, 1.75, 2.75]) < 0 := by
    rw [hmean_data, hmean_model₂, percentTimeDiff_neg_iff (by norm_num)]
    norm_num
  have htanh_pos : ∀ x, 0 < tanhDiffusivity 0.5 0.4 0.2 20 x :=
    fun x ↦ tanhDiffusivity_pos (by norm_num) (by norm_num) 0.2 20 x
  exact ⟨hmean_data, hrmse, hmean_model₁, hpct_pos, hpct_neg, htanh_pos⟩

end ColumbusWitness

end Papers.arxiv_2610_35206
