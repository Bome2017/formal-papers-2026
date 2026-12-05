module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, "Thread Scaling of
   Hexaly on the TDVRPTW across Two Model Encodings. An Experimental Report: Binding Choice,
   Slice-Count Choice, and Two Thread Ladders", arXiv:2608.10079 (v3),
   https://arxiv.org/abs/2608.10079. Original paper copyright (c) 2026 Florian Rascoussier,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2608_10079.RoutingModel
public import Papers.arxiv_2608_10079.ScoringMetrics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Process-Tree CPU Occupancy, Panel Pooling Laws, and Benchmark Scaling Audit

This module formalizes under standard Lean axioms the CPU accounting laws, two-stage panel
pooling and washout dispersion algebra, machine-checked quantitative audit of the experimental
thread ladders and slice-count study, and an end-to-end joint TDVRPTW non-vacuity witness for
Florian Rascoussier, *"Thread Scaling of Hexaly on the TDVRPTW across Two Model Encodings. An
Experimental Report: Binding Choice, Slice-Count Choice, and Two Thread Ladders"*,
`arXiv:2608.10079v3`:

1. **Process-tree CPU occupancy, GIL serialization, co-tenancy mixture, and setup-time penalty**:
   worker activity integrals over `[0, W]`, allocation envelope `[0, ξ]`, single-lock / Global
   Interpreter Lock mutual-exclusion ceiling `cpuOverWall ≤ 1` at arbitrary requested thread width
   `ξ` together with its positive-measure concurrency converse, host-batch co-tenancy mixture
   bounds instantiated on the `89 + 11` two-thread run split versus isolated reruns, and general
   trajectory setup-delay degradation of `anytimeScore`.
2. **Two-stage panel pooling, leave-one-out outlier cancellation, and washout dispersion**:
   Fubini equivalence of two-stage instance-equal pooling and flat cell means, exact leave-one-out
   algebraic decomposition with threshold criteria for 9-of-10 gain cancellation and single-outlier
   sign reversal, and exact washout (`ϱ = 1`) mixture mean and Bessel variance decomposition showing
   strictly positive dispersion even at zero intrinsic valid-seed variance.
3. **Machine-checked audit of published benchmark tables**: exact rational representations of the
   10-instance thread-ladder tables (Tier 1 external-function and Tier 2 time-sliced at `ψ = 96`),
   6-instance slice-count tables (`ψ ∈ {5, 24, 96}`), and head-to-head comparisons, verifying
   pooling consistency, the 9-of-10 non-`Lera-RC1` monotone descent on Tier 1, zero washouts and
   strict dominance of `ψ = 96`, strict Tier-2 monotone scaling across all thread levels and all
   10 instances, `[4, 4, 1, 1, 0]` exact-encoding win counts (`10` of `50`), crossover between
   `ξ = 1` and `ξ = 2`, and `Lera-RC1` removal sign reversal at `ξ = 1`.
4. **End-to-end intended-domain joint non-vacuity witness**: a well-formed two-client strict-FIFO
   `TDVRPTWInstance` built from continuous two-zone speed-law integration, paired with checker
   feasibility, positive reference duration, nontrivial anytime trajectory in `(-1, 1)`, and
   strictly positive 10-seed `unbiasedSampleStd`.

## Main declarations

* `Papers.«arxiv-2608.10079».totalCpuTime`, `Papers.«arxiv-2608.10079».cpuOverWall`,
  `Papers.«arxiv-2608.10079».cpuOverWall_mem_Icc`,
  `Papers.«arxiv-2608.10079».cpuOverWall_le_one_of_serialized`,
  `Papers.«arxiv-2608.10079».volume_concurrent_pos_of_one_lt_cpuOverWall`: process-tree CPU/wall
  accounting, `[0, ξ]` envelope, GIL serialization ceiling, and concurrent execution converse.
* `Papers.«arxiv-2608.10079».sampleMean_mem_Icc_of_partition`,
  `Papers.«arxiv-2608.10079».tier1_twoThread_batch_mixture_audit`: host-batch co-tenancy mixture
  law and the `89 + 11` two-thread audit.
* `Papers.«arxiv-2608.10079».shiftTrajectory`,
  `Papers.«arxiv-2608.10079».anytimeScore_le_shiftTrajectory`,
  `Papers.«arxiv-2608.10079».anytimeScore_lt_shiftTrajectory`,
  `Papers.«arxiv-2608.10079».anytimeScore_singleton_setup_penalty`: setup-delay charge on
  `anytimeScore`.
* `Papers.«arxiv-2608.10079».instanceMean`, `Papers.«arxiv-2608.10079».pooledMean`,
  `Papers.«arxiv-2608.10079».pooledSeedStd`, `Papers.«arxiv-2608.10079».signedPctChange`,
  `Papers.«arxiv-2608.10079».pooledMean_eq_flat_sampleMean`,
  `Papers.«arxiv-2608.10079».card_mul_sampleMean_sub_eq_outlier_add_erase`,
  `Papers.«arxiv-2608.10079».outlier_cancels_unanimous_gains_iff`,
  `Papers.«arxiv-2608.10079».outlier_sign_reversal_iff`: two-stage pooling and leave-one-out
  outlier cancellation and sign-reversal laws.
* `Papers.«arxiv-2608.10079».washoutMixtureSampleMean`,
  `Papers.«arxiv-2608.10079».washoutMixtureUnbiasedVar`,
  `Papers.«arxiv-2608.10079».washoutMixtureUnbiasedStd_eq_of_const_valid`: washout (`ϱ = 1`)
  mixture mean and Bessel variance dominance.
* `Papers.«arxiv-2608.10079».tier1_pooled_and_outlier_audit`,
  `Papers.«arxiv-2608.10079».slice_study_audit`,
  `Papers.«arxiv-2608.10079».tier2_scaling_audit`,
  `Papers.«arxiv-2608.10079».headToHead_audit`: machine-checked audit of all benchmark scaling and
  comparison claims.
* `Papers.«arxiv-2608.10079».exists_joint_tdvrptw_scaling_witness`: end-to-end intended-domain
  joint TDVRPTW non-vacuity theorem.

## Source correspondence

* `\label{sec:grid}` (line 222), `\label{sec:tier1-setup}` (line 258), `\label{sec:tier1-cpu}`
  (lines 263–265), `\label{fig:tier1-cpu}`, `\label{fig:tier2-cpu}`: GNU time CPU/wall accounting,
  Python GIL serialization vs C++ concurrency, and `ξ = 2` host-batch co-tenancy dip.
* `\label{sec:headtohead}` (line 620), `\label{sec:conclusion}` (line 665): in-budget setup-time
  delay on `anytimeScore`.
* `\label{sec:metrics}` (line 227), `\label{sec:tier1-quality}` (line 304),
  `\label{sec:slices-feasibility}` (lines 405, 426, 447), `\label{sec:headtohead}` (line 618):
  two-stage instance-equal pooling, `Lera-RC1` outlier cancellation and sign reversal, and washout
  dispersion dominance.
* `\label{tab:pooled}` through `\label{tab:headtohead-pooled}` (Sections 3–5): quantitative
  consistency and scaling audit of Tier 1, the slice-count study, Tier 2, and head-to-head tables.
-/

@[expose] public section

namespace Papers.arxiv_2608_10079

/-! ### 1. Process-Tree CPU Occupancy, GIL Serialization, Batch Mixture, and Setup Penalty -/

/-- Total process-tree CPU time accumulated by `ξ` worker threads over wall-clock horizon `[0, W]`,
modeled as the sum of worker activity integrals `∑ w, ∫ t in 0..W, active w t`. -/
noncomputable def totalCpuTime (W : ℝ) {ξ : ℕ} (active : Fin ξ → ℝ → ℝ) : ℝ :=
  ∑ w : Fin ξ, ∫ t in (0 : ℝ)..W, active w t

/-- Unfolding equation for `totalCpuTime`. -/
theorem totalCpuTime_def (W : ℝ) {ξ : ℕ} (active : Fin ξ → ℝ → ℝ) :
    totalCpuTime W active = ∑ w : Fin ξ, ∫ t in (0 : ℝ)..W, active w t := rfl

/-- Pointwise evaluation of `totalCpuTime`. -/
@[simp]
theorem totalCpuTime_apply (W : ℝ) {ξ : ℕ} (active : Fin ξ → ℝ → ℝ) :
    totalCpuTime W active = ∑ w : Fin ξ, ∫ t in (0 : ℝ)..W, active w t := rfl

/-- Measured process-tree CPU per wall-clock second `totalCpuTime W active / W` over `[0, W]`. -/
noncomputable def cpuOverWall (W : ℝ) {ξ : ℕ} (active : Fin ξ → ℝ → ℝ) : ℝ :=
  totalCpuTime W active / W

/-- Unfolding equation for `cpuOverWall`. -/
theorem cpuOverWall_def (W : ℝ) {ξ : ℕ} (active : Fin ξ → ℝ → ℝ) :
    cpuOverWall W active = totalCpuTime W active / W := rfl

/-- Pointwise evaluation of `cpuOverWall`. -/
@[simp]
theorem cpuOverWall_apply (W : ℝ) {ξ : ℕ} (active : Fin ξ → ℝ → ℝ) :
    cpuOverWall W active = totalCpuTime W active / W := rfl

private theorem intervalIntegrable_and_integral_sum {ι : Type*} (s : Finset ι) (a b : ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have h₀ := hf i₀ (Finset.mem_insert_self i₀ s)
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hi₀]
    exact ⟨h₀.add hs.1, by rw [intervalIntegral.integral_add h₀ hs.1, hs.2]⟩

/-- Allocation envelope for `cpuOverWall`: when `0 < W` and each of the `ξ` workers has integrable
activity in `[0, 1]` on `[0, W]`, `cpuOverWall W active` lies in `[0, ξ]`. -/
theorem cpuOverWall_mem_Icc {W : ℝ} {ξ : ℕ} {active : Fin ξ → ℝ → ℝ} (hW : 0 < W)
    (hint : ∀ w, IntervalIntegrable (active w) MeasureTheory.volume 0 W)
    (hbnd : ∀ w t, t ∈ Set.Icc 0 W → 0 ≤ active w t ∧ active w t ≤ 1) :
    cpuOverWall W active ∈ Set.Icc 0 (ξ : ℝ) := by
  have hlo : ∀ w : Fin ξ, 0 ≤ ∫ t in (0 : ℝ)..W, active w t := fun w ↦ by
    simpa using intervalIntegral.integral_mono_on hW.le intervalIntegrable_const (hint w)
      fun t ht ↦ (hbnd w t ht).1
  have hhi : ∀ w : Fin ξ, (∫ t in (0 : ℝ)..W, active w t) ≤ W := fun w ↦ by
    simpa [intervalIntegral.integral_const] using
      intervalIntegral.integral_mono_on hW.le (hint w) intervalIntegrable_const
        fun t ht ↦ (hbnd w t ht).2
  rw [cpuOverWall_def, totalCpuTime_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun w _ ↦ hlo w) hW.le, (div_le_iff₀ hW).mpr ?_⟩
  calc
    (∑ w : Fin ξ, ∫ t in (0 : ℝ)..W, active w t) ≤ ∑ _w : Fin ξ, W :=
      Finset.sum_le_sum fun w _ ↦ hhi w
    _ = (ξ : ℝ) * W := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Full-occupancy diagonal: if every worker `w : Fin ξ` has `active w t = 1` across `[0, W]`
(`0 < W`), then `cpuOverWall W active = ξ`. -/
theorem cpuOverWall_eq_threads_of_full_occupancy {W : ℝ} {ξ : ℕ} {active : Fin ξ → ℝ → ℝ}
    (hW : 0 < W) (hfull : ∀ w t, t ∈ Set.Icc 0 W → active w t = 1) :
    cpuOverWall W active = (ξ : ℝ) := by
  have hterm : ∀ w : Fin ξ, (∫ t in (0 : ℝ)..W, active w t) = W := fun w ↦ by
    have heq := intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume)
      (f := active w) (g := fun _ ↦ (1 : ℝ)) hW.le fun t ht ↦ hfull w t ⟨ht.1.le, ht.2.le⟩
    simpa [intervalIntegral.integral_const] using heq
  rw [cpuOverWall_def, totalCpuTime_def]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_right₀ (ξ : ℝ) hW.ne'

/-- GIL / single-lock mutual-exclusion ceiling: if `ξ` workers share a lock so that
`∑ w, active w t ≤ 1` at every `t ∈ [0, W]`, then `cpuOverWall W active ≤ 1` for every requested
thread count `ξ : ℕ` (even when `ξ = 16`). -/
theorem cpuOverWall_le_one_of_serialized {W : ℝ} {ξ : ℕ} {active : Fin ξ → ℝ → ℝ} (hW : 0 < W)
    (hint : ∀ w, IntervalIntegrable (active w) MeasureTheory.volume 0 W)
    (hlock : ∀ t ∈ Set.Icc 0 W, (∑ w : Fin ξ, active w t) ≤ 1) :
    cpuOverWall W active ≤ 1 := by
  obtain ⟨hsum_int, hswap⟩ :=
    intervalIntegrable_and_integral_sum Finset.univ 0 W active fun w _ ↦ hint w
  have hle : (∫ t in (0 : ℝ)..W, ∑ w : Fin ξ, active w t) ≤ W := by
    simpa [intervalIntegral.integral_const] using
      intervalIntegral.integral_mono_on hW.le hsum_int intervalIntegrable_const hlock
  rw [cpuOverWall_def, totalCpuTime_def, ← hswap, div_le_one hW]
  exact hle

/-- Pointwise concurrency witness from CPU accounting: if `1 < cpuOverWall W active` (`0 < W`),
there exists an instant `t ∈ [0, W]` at which `1 < ∑ w, active w t`. -/
theorem exists_concurrent_instant_of_one_lt_cpuOverWall {W : ℝ} {ξ : ℕ} {active : Fin ξ → ℝ → ℝ}
    (hW : 0 < W) (hint : ∀ w, IntervalIntegrable (active w) MeasureTheory.volume 0 W)
    (hgt : 1 < cpuOverWall W active) :
    ∃ t ∈ Set.Icc 0 W, 1 < ∑ w : Fin ξ, active w t := by
  by_contra hnot
  push Not at hnot
  exact (not_le_of_gt hgt) (cpuOverWall_le_one_of_serialized hW hint hnot)

/-- Positive-measure concurrency witness from CPU accounting: whenever `1 < cpuOverWall W active`
(`0 < W`), the set of instants in `[0, W]` with `1 < ∑ w, active w t` has strictly positive
Lebesgue measure. -/
theorem volume_concurrent_pos_of_one_lt_cpuOverWall {W : ℝ} {ξ : ℕ} {active : Fin ξ → ℝ → ℝ}
    (hW : 0 < W) (hint : ∀ w, IntervalIntegrable (active w) MeasureTheory.volume 0 W)
    (hgt : 1 < cpuOverWall W active) :
    0 < MeasureTheory.volume {t ∈ Set.Icc 0 W | 1 < ∑ w : Fin ξ, active w t} := by
  by_contra hzero
  have hvol0 : MeasureTheory.volume {t ∈ Set.Icc 0 W | 1 < ∑ w : Fin ξ, active w t} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hzero)
  obtain ⟨hsum_int, hswap⟩ :=
    intervalIntegrable_and_integral_sum Finset.univ 0 W active fun w _ ↦ hint w
  have hae_all : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.Icc 0 W → (∑ w : Fin ξ, active w t) ≤ 1 := by
    have hsub : {t | ¬ (t ∈ Set.Icc 0 W → (∑ w : Fin ξ, active w t) ≤ 1)} ⊆
        {t ∈ Set.Icc 0 W | 1 < ∑ w : Fin ξ, active w t} := by
      intro t ht
      push Not at ht
      exact ⟨ht.1, ht.2⟩
    exact MeasureTheory.ae_iff.mpr (MeasureTheory.measure_mono_null hsub hvol0)
  have hae : (fun t ↦ ∑ w : Fin ξ, active w t) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 W)]
      fun _ ↦ (1 : ℝ) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr hae_all
  have hle : (∫ t in (0 : ℝ)..W, ∑ w : Fin ξ, active w t) ≤ W := by
    simpa [intervalIntegral.integral_const] using
      intervalIntegral.integral_mono_ae_restrict hW.le hsum_int intervalIntegrable_const hae
  rw [cpuOverWall_def, totalCpuTime_def, ← hswap, one_lt_div hW] at hgt
  linarith

/-- Concrete C++ external-function CPU/wall vector `![1.00, 1.85, 3.84, 7.77, 15.75]` across
`ξ ∈ {1, 2, 4, 8, 16}` confirming `1 < cpuOverWall` at every multi-thread width `j ≥ 1`. -/
def tier1CpuOverWall : Fin 5 → ℝ := ![1.00, 1.85, 3.84, 7.77, 15.75]

/-- Concrete Tier-2 time-sliced CPU/wall vector `![1.00, 1.99, 3.82, 7.68, 15.69]` across
`ξ ∈ {1, 2, 4, 8, 16}`. -/
def tier2CpuOverWall : Fin 5 → ℝ := ![1.00, 1.99, 3.82, 7.68, 15.69]

/-- Nominal requested thread widths `![1, 2, 4, 8, 16]` of the five-step thread ladder. -/
def threadLadder : Fin 5 → ℕ := ![1, 2, 4, 8, 16]

/-- At every multi-threaded step `j ≠ 0` (`ξ ∈ {2, 4, 8, 16}`), both reported C++ ladders strictly
exceed the single-core GIL serialization ceiling `1`, while remaining within `[0, ξ]`. -/
theorem cpp_ladders_exceed_gil_ceiling (j : Fin 5) (hj : j ≠ 0) :
    1 < tier1CpuOverWall j ∧ tier1CpuOverWall j ≤ (threadLadder j : ℝ) ∧
      1 < tier2CpuOverWall j ∧ tier2CpuOverWall j ≤ (threadLadder j : ℝ) := by
  fin_cases j
  · exact (hj rfl).elim
  all_goals norm_num [tier1CpuOverWall, tier2CpuOverWall, threadLadder]

/-- Host-batch co-tenancy mixture law: if a finite run set `ι` is partitioned by `s : Finset ι` into
`m = (Finset.univ \ s).card` unthrottled runs in `[aLo, aHi]` and `k = s.card` throttled runs in
`[bLo, bHi]` (`0 < Fintype.card ι`), then `ProbabilityTheory.sampleMean x` lies in
`[(m * aLo + k * bLo) / N, (m * aHi + k * bHi) / N]`. -/
theorem sampleMean_mem_Icc_of_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) (s : Finset ι) {x : ι → ℝ} {aLo aHi bLo bHi : ℝ}
    (hunthr : ∀ i ∉ s, x i ∈ Set.Icc aLo aHi) (hthr : ∀ i ∈ s, x i ∈ Set.Icc bLo bHi) :
    let m : ℝ := ((Finset.univ \ s).card : ℝ)
    let k : ℝ := (s.card : ℝ)
    let N : ℝ := (Fintype.card ι : ℝ)
    ProbabilityTheory.sampleMean x ∈
      Set.Icc ((m * aLo + k * bLo) / N) ((m * aHi + k * bHi) / N) := by
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hN
  have hsplit : (∑ i : ι, x i) = (∑ i ∈ Finset.univ \ s, x i) + ∑ i ∈ s, x i :=
    (Finset.sum_sdiff (Finset.subset_univ s)).symm
  have hlo1 : ((Finset.univ \ s).card : ℝ) * aLo ≤ ∑ i ∈ Finset.univ \ s, x i := by
    calc
      ((Finset.univ \ s).card : ℝ) * aLo = ∑ _i ∈ Finset.univ \ s, aLo := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ \ s, x i :=
        Finset.sum_le_sum fun i hi ↦ (hunthr i (Finset.mem_sdiff.mp hi).2).1
  have hhi1 : (∑ i ∈ Finset.univ \ s, x i) ≤ ((Finset.univ \ s).card : ℝ) * aHi := by
    calc
      (∑ i ∈ Finset.univ \ s, x i) ≤ ∑ _i ∈ Finset.univ \ s, aHi :=
        Finset.sum_le_sum fun i hi ↦ (hunthr i (Finset.mem_sdiff.mp hi).2).2
      _ = ((Finset.univ \ s).card : ℝ) * aHi := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlo2 : (s.card : ℝ) * bLo ≤ ∑ i ∈ s, x i := by
    calc
      (s.card : ℝ) * bLo = ∑ _i ∈ s, bLo := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, x i := Finset.sum_le_sum fun i hi ↦ (hthr i hi).1
  have hhi2 : (∑ i ∈ s, x i) ≤ (s.card : ℝ) * bHi := by
    calc
      (∑ i ∈ s, x i) ≤ ∑ _i ∈ s, bHi := Finset.sum_le_sum fun i hi ↦ (hthr i hi).2
      _ = (s.card : ℝ) * bHi := by rw [Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw [ProbabilityTheory.sampleMean_apply, hsplit]
  exact ⟨div_le_div_of_nonneg_right (add_le_add hlo1 hlo2) hNpos.le,
    div_le_div_of_nonneg_right (add_le_add hhi1 hhi2) hNpos.le⟩

/-- Quantitative audit of the `ξ = 2` host-batch co-tenancy dip (`89` runs averaging `1.90` and
`11` flagged batch runs in `[1.21, 1.50]` out of `100` runs) versus isolated single-host reruns in
`[1.999, 2.000]`: the `89 + 11` mixture interval is `[1.8241, 1.8560]` (containing the reported
`1.85`), while a 100-run grid of isolated reruns lies in `[1.999, 2.000]`. -/
theorem tier1_twoThread_batch_mixture_audit
    {s : Finset (Fin 100)} (hs : s.card = 11) {x xIso : Fin 100 → ℝ}
    (hunthrMean : (∑ i ∈ Finset.univ \ s, x i) / 89 = (190 / 100 : ℝ))
    (hthr : ∀ i ∈ s, x i ∈ Set.Icc (121 / 100 : ℝ) (150 / 100 : ℝ))
    (hiso : ∀ i : Fin 100, xIso i ∈ Set.Icc (1999 / 1000 : ℝ) 2) :
    ProbabilityTheory.sampleMean x ∈ Set.Icc (18241 / 10000 : ℝ) (18560 / 10000 : ℝ) ∧
      tier1CpuOverWall 1 ∈ Set.Icc (18241 / 10000 : ℝ) (18560 / 10000 : ℝ) ∧
      ProbabilityTheory.sampleMean xIso ∈ Set.Icc (1999 / 1000 : ℝ) 2 := by
  have hsum_unthr : ∑ i ∈ Finset.univ \ s, x i = 89 * (190 / 100 : ℝ) := by
    linarith [(div_eq_iff (by norm_num : (89 : ℝ) ≠ 0)).mp hunthrMean]
  have hsplit : (∑ i : Fin 100, x i) = (∑ i ∈ Finset.univ \ s, x i) + ∑ i ∈ s, x i :=
    (Finset.sum_sdiff (Finset.subset_univ s)).symm
  have hlo2 : (11 : ℝ) * (121 / 100 : ℝ) ≤ ∑ i ∈ s, x i := by
    have h := Finset.sum_le_sum fun i hi ↦ (hthr i hi).1
    simpa [Finset.sum_const, hs, nsmul_eq_mul] using h
  have hhi2 : (∑ i ∈ s, x i) ≤ (11 : ℝ) * (150 / 100 : ℝ) := by
    have h := Finset.sum_le_sum fun i hi ↦ (hthr i hi).2
    simpa [Finset.sum_const, hs, nsmul_eq_mul] using h
  have hx_mem :
      ProbabilityTheory.sampleMean x ∈ Set.Icc (18241 / 10000 : ℝ) (18560 / 10000 : ℝ) := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, hsplit, hsum_unthr]
    exact ⟨by linarith, by linarith⟩
  have hrep : tier1CpuOverWall 1 ∈ Set.Icc (18241 / 10000 : ℝ) (18560 / 10000 : ℝ) := by
    norm_num [tier1CpuOverWall]
  have hiso_mem : ProbabilityTheory.sampleMean xIso ∈ Set.Icc (1999 / 1000 : ℝ) 2 := by
    have hm := sampleMean_mem_Icc_of_partition (ι := Fin 100) (by decide) Finset.univ
      (aLo := 0) (aHi := 0) (bLo := 1999 / 1000) (bHi := 2)
      (fun i hi ↦ (hi (Finset.mem_univ i)).elim) (fun i _ ↦ hiso i)
    simpa using hm
  exact ⟨hx_mem, hrep, hiso_mem⟩

/-- Forward wall-clock shift of an incumbent trajectory by in-budget model-construction delay `δ`:
each sample's timestamp `s.timestamp` becomes `s.timestamp + δ`. -/
def shiftTrajectory (δ : ℝ) (traj : List IncumbentSample) : List IncumbentSample :=
  traj.map fun s ↦ ⟨s.timestamp + δ, s.duration, s.accepted⟩

/-- Unfolding equation for `shiftTrajectory`. -/
theorem shiftTrajectory_def (δ : ℝ) (traj : List IncumbentSample) :
    shiftTrajectory δ traj = traj.map fun s ↦ ⟨s.timestamp + δ, s.duration, s.accepted⟩ := rfl

/-- Shifting an empty trajectory yields the empty trajectory. -/
@[simp, grind =]
theorem shiftTrajectory_nil (δ : ℝ) : shiftTrajectory δ [] = [] := rfl

/-- Shifting a cons trajectory shifts the head timestamp and recurses on the tail. -/
@[simp, grind =]
theorem shiftTrajectory_cons (δ : ℝ) (s : IncumbentSample) (traj : List IncumbentSample) :
    shiftTrajectory δ (s :: traj) =
      ⟨s.timestamp + δ, s.duration, s.accepted⟩ :: shiftTrajectory δ traj := rfl

/-- Exact time-translation identity for `instantSqueezedGap`: delaying every sample by `δ` shifts
the instantaneous squeezed-gap envelope from `t` to `t - δ`. -/
theorem instantSqueezedGap_shiftTrajectory (δ : ℝ) (traj : List IncumbentSample) (zRef t : ℝ) :
    instantSqueezedGap (shiftTrajectory δ traj) zRef t =
      instantSqueezedGap traj zRef (t - δ) := by
  have hacc : acceptedDurationsUpTo (shiftTrajectory δ traj) t =
      acceptedDurationsUpTo traj (t - δ) := by
    induction traj with
    | nil => simp
    | cons s rest ih =>
      have hcond : (s.timestamp + δ ≤ t) ↔ (s.timestamp ≤ t - δ) := by
        constructor <;> intro h <;> linarith
      simp only [shiftTrajectory_cons, acceptedDurationsUpTo_def, List.filter_cons] at ih ⊢
      cases s.accepted
      · simp [ih]
      · simp only [Bool.true_and, decide_eq_true_eq, hcond]
        split_ifs <;> simp [ih]
  rw [instantSqueezedGap_def, instantSqueezedGap_def, bestAcceptedDurationAt_def,
    bestAcceptedDurationAt_def, hacc]

/-- Exact setup-delay identity for `anytimeScore`: when `0 ≤ δ` and every accepted sample in
`traj` has nonnegative timestamp (`0 ≤ s.timestamp`), charging setup overhead `δ` inside wall-clock
budget `Γ` increases `anytimeScore` by `(1 / Γ) * ∫ u in (Γ - δ)..Γ, (1 - f(u))`. -/
theorem anytimeScore_shiftTrajectory_sub {traj : List IncumbentSample} {δ zRef Γ : ℝ}
    (hδ₀ : 0 ≤ δ) (hzRef : 0 < zRef)
    (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration)
    (ht₀ : ∀ s ∈ traj, s.accepted = true → 0 ≤ s.timestamp) :
    anytimeScore (shiftTrajectory δ traj) zRef Γ - anytimeScore traj zRef Γ =
      (1 / Γ) * ∫ u in (Γ - δ)..Γ, (1 - instantSqueezedGap traj zRef u) := by
  have hpos_shift : ∀ s ∈ shiftTrajectory δ traj, s.accepted = true → 0 < s.duration := by
    intro s hs hacc
    rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    exact hpos s₀ hs₀ hacc
  have hint_shift1 := intervalIntegrable_instantSqueezedGap hzRef hpos_shift 0 δ
  have hint_shift2 := intervalIntegrable_instantSqueezedGap hzRef hpos_shift δ Γ
  have hsplit_shift := (intervalIntegral.integral_add_adjacent_intervals hint_shift1
    hint_shift2).symm
  have hpre : (∫ t in (0 : ℝ)..δ, instantSqueezedGap (shiftTrajectory δ traj) zRef t) = δ := by
    have heq : Set.EqOn (instantSqueezedGap (shiftTrajectory δ traj) zRef) (fun _ ↦ (1 : ℝ))
        (Set.Ioo 0 δ) := by
      intro t ht
      rw [instantSqueezedGap_shiftTrajectory, instantSqueezedGap_def]
      have hnone : bestAcceptedDurationAt traj (t - δ) = none :=
        (bestAcceptedDurationAt_eq_none_iff traj (t - δ)).mpr fun s hs hacc ↦ by
          linarith [ht.2, ht₀ s hs hacc]
      simp [hnone]
    rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) hδ₀ heq]
    simp [intervalIntegral.integral_const]
  have hpost :
      (∫ t in δ..Γ, instantSqueezedGap (shiftTrajectory δ traj) zRef t) =
        ∫ u in (0 : ℝ)..(Γ - δ), instantSqueezedGap traj zRef u := by
    simp_rw [instantSqueezedGap_shiftTrajectory]
    simpa [sub_self] using
      intervalIntegral.integral_comp_sub_right (fun u ↦ instantSqueezedGap traj zRef u) δ (a := δ)
        (b := Γ)
  have hint_u1 := intervalIntegrable_instantSqueezedGap hzRef hpos 0 (Γ - δ)
  have hint_u2 := intervalIntegrable_instantSqueezedGap hzRef hpos (Γ - δ) Γ
  have hsplit_orig := (intervalIntegral.integral_add_adjacent_intervals hint_u1 hint_u2).symm
  have htail_sub :
      δ - (∫ u in (Γ - δ)..Γ, instantSqueezedGap traj zRef u) =
        ∫ u in (Γ - δ)..Γ, (1 - instantSqueezedGap traj zRef u) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) hint_u2]
    simp [intervalIntegral.integral_const]
  rw [anytimeScore_def, anytimeScore_def, hsplit_shift, hpre, hpost, hsplit_orig, ← mul_sub,
    show δ + (∫ u in (0 : ℝ)..(Γ - δ), instantSqueezedGap traj zRef u) -
        ((∫ u in (0 : ℝ)..(Γ - δ), instantSqueezedGap traj zRef u) +
          ∫ u in (Γ - δ)..Γ, instantSqueezedGap traj zRef u) =
      δ - ∫ u in (Γ - δ)..Γ, instantSqueezedGap traj zRef u by ring,
    htail_sub]

/-- Monotone degradation of `anytimeScore` under setup-time delay: for `0 ≤ δ` and `0 < Γ`,
charging in-run setup overhead `δ` never improves (and can only worsen) `anytimeScore`. -/
theorem anytimeScore_le_shiftTrajectory {traj : List IncumbentSample} {δ zRef Γ : ℝ}
    (hΓ : 0 < Γ) (hδ₀ : 0 ≤ δ) (hzRef : 0 < zRef)
    (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration)
    (ht₀ : ∀ s ∈ traj, s.accepted = true → 0 ≤ s.timestamp) :
    anytimeScore traj zRef Γ ≤ anytimeScore (shiftTrajectory δ traj) zRef Γ := by
  have hsub := anytimeScore_shiftTrajectory_sub (Γ := Γ) hδ₀ hzRef hpos ht₀
  have hΓδ : Γ - δ ≤ Γ := by linarith
  have hint := (intervalIntegrable_const (c := (1 : ℝ))).sub
    (intervalIntegrable_instantSqueezedGap hzRef hpos (Γ - δ) Γ)
  have hnonneg : 0 ≤ ∫ u in (Γ - δ)..Γ, (1 - instantSqueezedGap traj zRef u) := by
    simpa using intervalIntegral.integral_mono_on hΓδ intervalIntegrable_const hint fun u _ ↦
      sub_nonneg.mpr (instantSqueezedGap_mem_Ioc hzRef hpos u).2
  linarith [mul_nonneg (one_div_nonneg.mpr hΓ.le) hnonneg]

/-- Strict degradation of `anytimeScore` under positive setup delay `0 < δ`: whenever `traj`
records at least one checker-accepted route strictly before `Γ - δ` (so the shifted arrival
`s.timestamp + δ < Γ` remains strictly inside the budget `0 < Γ`), `anytimeScore` strictly
worsens. -/
theorem anytimeScore_lt_shiftTrajectory {traj : List IncumbentSample} {δ zRef Γ : ℝ}
    (hΓ : 0 < Γ) (hδ₀ : 0 < δ) (hzRef : 0 < zRef)
    (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration)
    (ht₀ : ∀ s ∈ traj, s.accepted = true → 0 ≤ s.timestamp)
    (hex : ∃ s ∈ traj, s.accepted = true ∧ s.timestamp + δ < Γ) :
    anytimeScore traj zRef Γ < anytimeScore (shiftTrajectory δ traj) zRef Γ := by
  rcases hex with ⟨s, hs, hacc, hlt⟩
  have hsub := anytimeScore_shiftTrajectory_sub (Γ := Γ) hδ₀.le hzRef hpos ht₀
  let u₀ := max (Γ - δ) s.timestamp
  have hu₀_lo : Γ - δ ≤ u₀ := le_max_left _ _
  have hu₀_hi : u₀ < Γ := max_lt (by linarith) (by linarith)
  have hint1 := (intervalIntegrable_const (c := (1 : ℝ))).sub
    (intervalIntegrable_instantSqueezedGap hzRef hpos (Γ - δ) u₀)
  have hint2 := (intervalIntegrable_const (c := (1 : ℝ))).sub
    (intervalIntegrable_instantSqueezedGap hzRef hpos u₀ Γ)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have h1_nonneg : 0 ≤ ∫ u in (Γ - δ)..u₀, (1 - instantSqueezedGap traj zRef u) := by
    simpa using intervalIntegral.integral_mono_on hu₀_lo intervalIntegrable_const hint1 fun u _ ↦
      sub_nonneg.mpr (instantSqueezedGap_mem_Ioc hzRef hpos u).2
  have hgap_pos : 0 < 1 - squeezedGap s.duration zRef :=
    sub_pos.mpr (squeezedGap_lt_one (hpos s hs hacc) hzRef)
  have h2_ge :
      (Γ - u₀) * (1 - squeezedGap s.duration zRef) ≤
        ∫ u in u₀..Γ, (1 - instantSqueezedGap traj zRef u) := by
    have hpt : ∀ u ∈ Set.Icc u₀ Γ,
        1 - squeezedGap s.duration zRef ≤ 1 - instantSqueezedGap traj zRef u := by
      intro u hu
      have hts : s.timestamp ≤ u := (le_max_right (Γ - δ) s.timestamp).trans hu.1
      cases hb : bestAcceptedDurationAt traj u with
      | none =>
        exact False.elim ((not_lt_of_ge hts)
          ((bestAcceptedDurationAt_eq_none_iff traj u).mp hb s hs hacc))
      | some z =>
        rcases (bestAcceptedDurationAt_eq_some_iff traj u z).mp hb with
          ⟨⟨s', hs', ⟨hacc', _⟩, rfl⟩, hmin⟩
        simp only [instantSqueezedGap_def, hb, finalSqueezedGap_some]
        linarith [(squeezedGap_le_squeezedGap_iff (hpos s' hs' hacc') (hpos s hs hacc) hzRef).mpr
          (hmin s hs hacc hts)]
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hu₀_hi.le intervalIntegrable_const hint2 hpt
  have hint_pos : 0 < ∫ u in (Γ - δ)..Γ, (1 - instantSqueezedGap traj zRef u) := by
    rw [hsplit]
    linarith [mul_pos (sub_pos.mpr hu₀_hi) hgap_pos]
  linarith [mul_pos (one_div_pos.mpr hΓ) hint_pos]

/-- Exact closed-form setup-time charge for a single accepted incumbent found after search time
`tSearch ≥ 0` (`δ + tSearch ≤ Γ`, `0 < δ`, `0 < z`, `0 < zRef`, `0 < Γ`): delaying search start by
`δ` increases `anytimeScore` by `(δ / Γ) * (1 - squeezedGap z zRef) > 0`. -/
theorem anytimeScore_singleton_setup_penalty {δ tSearch z zRef Γ : ℝ}
    (hΓ : 0 < Γ) (hδ : 0 < δ) (htS : 0 ≤ tSearch) (hsum : δ + tSearch ≤ Γ)
    (hz : 0 < z) (hzRef : 0 < zRef) :
    anytimeScore [⟨δ + tSearch, z, true⟩] zRef Γ - anytimeScore [⟨tSearch, z, true⟩] zRef Γ =
        (δ / Γ) * (1 - squeezedGap z zRef) ∧
      0 < anytimeScore [⟨δ + tSearch, z, true⟩] zRef Γ -
        anytimeScore [⟨tSearch, z, true⟩] zRef Γ := by
  have heq :
      anytimeScore [⟨δ + tSearch, z, true⟩] zRef Γ - anytimeScore [⟨tSearch, z, true⟩] zRef Γ =
        (δ / Γ) * (1 - squeezedGap z zRef) := by
    rw [anytimeScore_singleton (by linarith) hsum, anytimeScore_singleton htS (by linarith)]
    field_simp [hΓ.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_pos (div_pos hδ hΓ) (sub_pos.mpr (squeezedGap_lt_one hz hzRef))

/-! ### 2. Two-Stage Panel Pooling, Leave-One-Out Outlier Algebra, and Washout Dispersion -/

/-- Per-instance sample mean across seeds `ιS` for cell matrix `M : ιI → ιS → ℝ`. -/
noncomputable def instanceMean {ιI ιS : Type*} [Fintype ιS] (M : ιI → ιS → ℝ) (i : ιI) : ℝ :=
  ProbabilityTheory.sampleMean (M i)

/-- Unfolding equation for `instanceMean`. -/
theorem instanceMean_def {ιI ιS : Type*} [Fintype ιS] (M : ιI → ιS → ℝ) (i : ιI) :
    instanceMean M i = ProbabilityTheory.sampleMean (M i) := rfl

/-- Pointwise evaluation of `instanceMean`. -/
@[simp]
theorem instanceMean_apply {ιI ιS : Type*} [Fintype ιS] (M : ιI → ιS → ℝ) (i : ιI) :
    instanceMean M i = ProbabilityTheory.sampleMean (M i) := rfl

/-- Two-stage instance-equal pooled mean across instances `ιI` of per-instance seed means. -/
noncomputable def pooledMean {ιI ιS : Type*} [Fintype ιI] [Fintype ιS] (M : ιI → ιS → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean (instanceMean M)

/-- Unfolding equation for `pooledMean`. -/
theorem pooledMean_def {ιI ιS : Type*} [Fintype ιI] [Fintype ιS] (M : ιI → ιS → ℝ) :
    pooledMean M = ProbabilityTheory.sampleMean (instanceMean M) := rfl

/-- Pointwise evaluation of `pooledMean`. -/
@[simp]
theorem pooledMean_apply {ιI ιS : Type*} [Fintype ιI] [Fintype ιS] (M : ιI → ιS → ℝ) :
    pooledMean M = ProbabilityTheory.sampleMean (instanceMean M) := rfl

/-- Instance-equal pooled Bessel seed standard deviation across instances `ιI`. -/
noncomputable def pooledSeedStd {ιI ιS : Type*} [Fintype ιI] [Fintype ιS] (M : ιI → ιS → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean (fun i ↦ unbiasedSampleStd (M i))

/-- Unfolding equation for `pooledSeedStd`. -/
theorem pooledSeedStd_def {ιI ιS : Type*} [Fintype ιI] [Fintype ιS] (M : ιI → ιS → ℝ) :
    pooledSeedStd M = ProbabilityTheory.sampleMean (fun i ↦ unbiasedSampleStd (M i)) := rfl

/-- Pointwise evaluation of `pooledSeedStd`. -/
@[simp]
theorem pooledSeedStd_apply {ιI ιS : Type*} [Fintype ιI] [Fintype ιS] (M : ιI → ιS → ℝ) :
    pooledSeedStd M = ProbabilityTheory.sampleMean (fun i ↦ unbiasedSampleStd (M i)) := rfl

/-- Signed percentage change `((target - base) / base) * 100` from `base` to `target`. -/
noncomputable def signedPctChange (base target : ℝ) : ℝ :=
  ((target - base) / base) * 100

/-- Unfolding equation for `signedPctChange`. -/
theorem signedPctChange_def (base target : ℝ) :
    signedPctChange base target = ((target - base) / base) * 100 := rfl

/-- Pointwise evaluation of `signedPctChange`. -/
@[simp, grind =]
theorem signedPctChange_apply (base target : ℝ) :
    signedPctChange base target = ((target - base) / base) * 100 := rfl

/-- Leave-one-out panel mean over `Finset.univ.erase i₀`, removing distinguished instance `i₀`. -/
noncomputable def leaveOneOutMean {ιI : Type*} [Fintype ιI] [DecidableEq ιI] (i₀ : ιI)
    (x : ιI → ℝ) : ℝ :=
  ProbabilityTheory.finsetSampleMean (Finset.univ.erase i₀) x

/-- Unfolding equation for `leaveOneOutMean`. -/
theorem leaveOneOutMean_def {ιI : Type*} [Fintype ιI] [DecidableEq ιI] (i₀ : ιI) (x : ιI → ℝ) :
    leaveOneOutMean i₀ x = ProbabilityTheory.finsetSampleMean (Finset.univ.erase i₀) x := rfl

/-- Pointwise evaluation of `leaveOneOutMean`. -/
@[simp]
theorem leaveOneOutMean_apply {ιI : Type*} [Fintype ιI] [DecidableEq ιI] (i₀ : ιI) (x : ιI → ℝ) :
    leaveOneOutMean i₀ x = ProbabilityTheory.finsetSampleMean (Finset.univ.erase i₀) x := rfl

/-- Fubini equivalence of two-stage instance-equal pooling and flat `(instance, seed)` cell mean:
`pooledMean M` coincides identically with `ProbabilityTheory.sampleMean` on `ιI × ιS`. -/
theorem pooledMean_eq_flat_sampleMean {ιI ιS : Type*} [Fintype ιI] [Fintype ιS]
    (M : ιI → ιS → ℝ) :
    pooledMean M = ProbabilityTheory.sampleMean (fun p : ιI × ιS ↦ M p.1 p.2) := by
  rw [pooledMean_def, ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.card_prod, Nat.cast_mul]
  simp_rw [instanceMean_def, ProbabilityTheory.sampleMean_apply, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card ιS : ℝ) (Fintype.card ιI : ℝ), Fintype.sum_prod_type]

/-- Exact leave-one-out decomposition of panel mean differences around a distinguished hard
instance `i₀ : ιI`:
`|ιI| * (sampleMean y - sampleMean x) = (y i₀ - x i₀) + ∑ i ∈ univ.erase i₀, (y i - x i)`. -/
theorem card_mul_sampleMean_sub_eq_outlier_add_erase {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (i₀ : ιI) (x y : ιI → ℝ) :
    (Fintype.card ιI : ℝ) * (ProbabilityTheory.sampleMean y - ProbabilityTheory.sampleMean x) =
      (y i₀ - x i₀) + ∑ i ∈ Finset.univ.erase i₀, (y i - x i) := by
  have hpos : (0 : ℝ) < (Fintype.card ιI : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  rw [ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleMean_apply, ← sub_div,
    mul_div_cancel₀ _ hpos.ne', ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ y i - x i) (Finset.mem_univ i₀)]

/-- Exact threshold criterion for a single degrading outlier `i₀` to cancel or outweigh the summed
gains `∑ i ∈ univ.erase i₀, (x i - y i)` across the rest of the panel. -/
theorem outlier_cancels_unanimous_gains_iff {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (i₀ : ιI) (x y : ιI → ℝ) :
    (ProbabilityTheory.sampleMean x ≤ ProbabilityTheory.sampleMean y ↔
        ∑ i ∈ Finset.univ.erase i₀, (x i - y i) ≤ y i₀ - x i₀) ∧
      (ProbabilityTheory.sampleMean x < ProbabilityTheory.sampleMean y ↔
        ∑ i ∈ Finset.univ.erase i₀, (x i - y i) < y i₀ - x i₀) := by
  have hpos : (0 : ℝ) < (Fintype.card ιI : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  have hid := card_mul_sampleMean_sub_eq_outlier_add_erase i₀ x y
  have hneg : (∑ i ∈ Finset.univ.erase i₀, (y i - x i)) =
      -∑ i ∈ Finset.univ.erase i₀, (x i - y i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hneg] at hid
  constructor
  · refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · linarith [mul_nonneg hpos.le (sub_nonneg.mpr hle)]
    · by_contra hlt
      push Not at hlt
      linarith [mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)]
  · refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · linarith [mul_pos hpos (sub_pos.mpr hlt)]
    · by_contra hle
      push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hle)]

/-- Whenever `1 < Fintype.card ιI` and every non-outlier instance `i ≠ i₀` strictly improves
(`y i < x i`), the leave-one-out mean strictly improves (`leaveOneOutMean i₀ y <
leaveOneOutMean i₀ x`), yet the full-panel mean stagnates or degrades iff the single outlier loss
`y i₀ - x i₀` is at least `∑ i ∈ univ.erase i₀, (x i - y i)`. -/
theorem unanimous_non_outlier_gains_with_pooled_cancellation {ιI : Type*} [Fintype ιI]
    [DecidableEq ιI] (hcard : 1 < Fintype.card ιI) (i₀ : ιI) {x y : ιI → ℝ}
    (himpr : ∀ i ≠ i₀, y i < x i) :
    leaveOneOutMean i₀ y < leaveOneOutMean i₀ x ∧
      (ProbabilityTheory.sampleMean x ≤ ProbabilityTheory.sampleMean y ↔
        ∑ i ∈ Finset.univ.erase i₀, (x i - y i) ≤ y i₀ - x i₀) := by
  have herase_card : ((Finset.univ : Finset ιI).erase i₀).card = Fintype.card ιI - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  have herase_pos : 0 < ((Finset.univ.erase i₀).card : ℝ) := by
    rw [herase_card]
    exact Nat.cast_pos.mpr (by omega)
  have herase_ne : (Finset.univ.erase i₀).Nonempty :=
    Finset.card_pos.mp (by rw [herase_card]; omega)
  have hsum_lt : (∑ i ∈ Finset.univ.erase i₀, y i) < ∑ i ∈ Finset.univ.erase i₀, x i :=
    Finset.sum_lt_sum_of_nonempty herase_ne fun i hi ↦ himpr i (Finset.ne_of_mem_erase hi)
  refine ⟨?_, (outlier_cancels_unanimous_gains_iff i₀ x y).1⟩
  rw [leaveOneOutMean_def, leaveOneOutMean_def, ProbabilityTheory.finsetSampleMean_apply,
    ProbabilityTheory.finsetSampleMean_apply]
  exact div_lt_div_of_pos_right hsum_lt herase_pos

/-- Exact leave-one-out sign-reversal characterization (`1 < Fintype.card ιI`): `x` strictly beats
`y` on the full panel (`sampleMean x < sampleMean y`) while `y` strictly beats `x` once `i₀` is
removed (`leaveOneOutMean i₀ y < leaveOneOutMean i₀ x`) if and only if
`0 < ∑ i ∈ univ.erase i₀, (x i - y i) < y i₀ - x i₀`. -/
theorem outlier_sign_reversal_iff {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (hcard : 1 < Fintype.card ιI) (i₀ : ιI) (x y : ιI → ℝ) :
    (ProbabilityTheory.sampleMean x < ProbabilityTheory.sampleMean y ∧
        leaveOneOutMean i₀ y < leaveOneOutMean i₀ x) ↔
      (0 < ∑ i ∈ Finset.univ.erase i₀, (x i - y i) ∧
        ∑ i ∈ Finset.univ.erase i₀, (x i - y i) < y i₀ - x i₀) := by
  have herase_card : ((Finset.univ : Finset ιI).erase i₀).card = Fintype.card ιI - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  have herase_pos : 0 < ((Finset.univ.erase i₀).card : ℝ) := by
    rw [herase_card]
    exact Nat.cast_pos.mpr (by omega)
  have hloo_iff : leaveOneOutMean i₀ y < leaveOneOutMean i₀ x ↔
      0 < ∑ i ∈ Finset.univ.erase i₀, (x i - y i) := by
    rw [leaveOneOutMean_def, leaveOneOutMean_def, ProbabilityTheory.finsetSampleMean_apply,
      ProbabilityTheory.finsetSampleMean_apply, div_lt_div_iff_of_pos_right herase_pos,
      Finset.sum_sub_distrib, sub_pos]
  rw [(outlier_cancels_unanimous_gains_iff i₀ x y).2, hloo_iff, and_comm]

/-- Closed-form washout mixture mean `(k + (S - k) * μOk) / S` for `k` washouts (`ϱ = 1`) out of
`S` seeds and valid-seed mean `μOk`. -/
noncomputable def washoutMixtureSampleMean (S k μOk : ℝ) : ℝ :=
  (k + (S - k) * μOk) / S

/-- Unfolding equation for `washoutMixtureSampleMean`. -/
theorem washoutMixtureSampleMean_def (S k μOk : ℝ) :
    washoutMixtureSampleMean S k μOk = (k + (S - k) * μOk) / S := rfl

/-- Pointwise evaluation of `washoutMixtureSampleMean`. -/
@[simp, grind =]
theorem washoutMixtureSampleMean_apply (S k μOk : ℝ) :
    washoutMixtureSampleMean S k μOk = (k + (S - k) * μOk) / S := rfl

/-- Closed-form Bessel sample variance `(ssOk + (k * (S - k) / S) * (1 - μOk) ^ 2) / (S - 1)` of a
seed cell with `k` washouts (`ϱ = 1`), valid-seed mean `μOk`, and valid-seed residual sum of
squares `ssOk`. -/
noncomputable def washoutMixtureUnbiasedVar (S k μOk ssOk : ℝ) : ℝ :=
  (ssOk + (k * (S - k) / S) * (1 - μOk) ^ 2) / (S - 1)

/-- Unfolding equation for `washoutMixtureUnbiasedVar`. -/
theorem washoutMixtureUnbiasedVar_def (S k μOk ssOk : ℝ) :
    washoutMixtureUnbiasedVar S k μOk ssOk =
      (ssOk + (k * (S - k) / S) * (1 - μOk) ^ 2) / (S - 1) := rfl

/-- Pointwise evaluation of `washoutMixtureUnbiasedVar`. -/
@[simp, grind =]
theorem washoutMixtureUnbiasedVar_apply (S k μOk ssOk : ℝ) :
    washoutMixtureUnbiasedVar S k μOk ssOk =
      (ssOk + (k * (S - k) / S) * (1 - μOk) ^ 2) / (S - 1) := rfl

/-- Exact washout (`ϱ = 1`) mixture mean law: if `W : Finset ιS` (`0 < Fintype.card ιS`) indexes
washout seeds with `r s = 1` for `s ∈ W` and the valid seeds `V = Finset.univ \ W` satisfy
`∑ s ∈ V, r s = V.card * μOk`, then `sampleMean r = washoutMixtureSampleMean S k μOk =
μOk + (k / S) * (1 - μOk)`. -/
theorem sampleMean_eq_washout_mixture {ιS : Type*} [Fintype ιS] [DecidableEq ιS]
    (hS : 0 < Fintype.card ιS) (W : Finset ιS) {r : ιS → ℝ} {μOk : ℝ}
    (hwash : ∀ s ∈ W, r s = 1)
    (hvalidSum : ∑ s ∈ Finset.univ \ W, r s = ((Finset.univ \ W).card : ℝ) * μOk) :
    let S : ℝ := (Fintype.card ιS : ℝ)
    let k : ℝ := (W.card : ℝ)
    ProbabilityTheory.sampleMean r = washoutMixtureSampleMean S k μOk ∧
      ProbabilityTheory.sampleMean r = μOk + (k / S) * (1 - μOk) := by
  have hS_pos : (0 : ℝ) < (Fintype.card ιS : ℝ) := Nat.cast_pos.mpr hS
  have hle : W.card ≤ Fintype.card ιS := by
    simpa using Finset.card_le_card (Finset.subset_univ W)
  have hv_card : ((Finset.univ \ W).card : ℝ) = (Fintype.card ιS : ℝ) - (W.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Nat.cast_sub hle]
  have hsplit : (∑ s : ιS, r s) = (∑ s ∈ Finset.univ \ W, r s) + ∑ s ∈ W, r s :=
    (Finset.sum_sdiff (Finset.subset_univ W)).symm
  have hw_sum : (∑ s ∈ W, r s) = (W.card : ℝ) := by
    rw [Finset.sum_congr rfl fun s hs ↦ hwash s hs]
    simp
  have h1 : ProbabilityTheory.sampleMean r =
      washoutMixtureSampleMean (Fintype.card ιS : ℝ) (W.card : ℝ) μOk := by
    rw [ProbabilityTheory.sampleMean_apply, hsplit, hvalidSum, hv_card, hw_sum,
      washoutMixtureSampleMean_def]
    ring
  dsimp only
  refine ⟨h1, ?_⟩
  rw [h1, washoutMixtureSampleMean_def]
  field_simp [hS_pos.ne']
  ring

/-- Exact Bessel variance decomposition under washouts (`1 < Fintype.card ιS`): decomposing
`unbiasedSampleVar r` into the intrinsic valid-seed sum of squares
`ssOk = ∑ s ∈ univ \ W, (r s - μOk) ^ 2` plus the between-group Bernoulli washout term
`(k * (S - k) / S) * (1 - μOk) ^ 2`, all divided by `S - 1`. -/
theorem unbiasedSampleVar_eq_washout_decomp {ιS : Type*} [Fintype ιS] [DecidableEq ιS]
    (hS : 1 < Fintype.card ιS) (W : Finset ιS) {r : ιS → ℝ} {μOk : ℝ}
    (hwash : ∀ s ∈ W, r s = 1)
    (hvalidSum : ∑ s ∈ Finset.univ \ W, r s = ((Finset.univ \ W).card : ℝ) * μOk) :
    let S : ℝ := (Fintype.card ιS : ℝ)
    let k : ℝ := (W.card : ℝ)
    let ssOk : ℝ := ∑ s ∈ Finset.univ \ W, (r s - μOk) ^ 2
    unbiasedSampleVar r = washoutMixtureUnbiasedVar S k μOk ssOk := by
  have hS_pos : (0 : ℝ) < (Fintype.card ιS : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean := (sampleMean_eq_washout_mixture (by omega) W hwash hvalidSum).2
  have hpa := ProbabilityTheory.sum_sq_sub_const_eq_sampleSumSqDev_add r μOk
  have hsplit : (∑ s : ιS, (r s - μOk) ^ 2) =
      (∑ s ∈ Finset.univ \ W, (r s - μOk) ^ 2) + ∑ s ∈ W, (r s - μOk) ^ 2 :=
    (Finset.sum_sdiff (Finset.subset_univ W)).symm
  have hw_sq : (∑ s ∈ W, (r s - μOk) ^ 2) = (W.card : ℝ) * (1 - μOk) ^ 2 := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hwash s hs]]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hssq : ProbabilityTheory.sampleSumSqDev r =
      (∑ s ∈ Finset.univ \ W, (r s - μOk) ^ 2) +
        ((W.card : ℝ) * ((Fintype.card ιS : ℝ) - (W.card : ℝ)) / (Fintype.card ιS : ℝ)) *
          (1 - μOk) ^ 2 := by
    have hdiff : ProbabilityTheory.sampleMean r - μOk =
        ((W.card : ℝ) / (Fintype.card ιS : ℝ)) * (1 - μOk) := by linarith
    rw [hsplit, hw_sq, hdiff] at hpa
    have halg : (W.card : ℝ) * (1 - μOk) ^ 2 -
        (Fintype.card ιS : ℝ) * (((W.card : ℝ) / (Fintype.card ιS : ℝ)) * (1 - μOk)) ^ 2 =
        ((W.card : ℝ) * ((Fintype.card ιS : ℝ) - (W.card : ℝ)) / (Fintype.card ιS : ℝ)) *
          (1 - μOk) ^ 2 := by
      field_simp [hS_pos.ne']
    linarith
  dsimp only
  rw [unbiasedSampleVar_def, hssq, washoutMixtureUnbiasedVar_def]

/-- Washout dispersion dominance at zero intrinsic variability: even when every valid seed `s ∉ W`
achieves the exact same gap `μOk < 1` (`ssOk = 0`), any partial washout `0 < W.card < |ιS|` forces
`unbiasedSampleStd r = √((k * (S - k)) / (S * (S - 1))) * (1 - μOk) > 0`. -/
theorem washoutMixtureUnbiasedStd_eq_of_const_valid {ιS : Type*} [Fintype ιS]
    {W : Finset ιS} (hk_pos : 0 < W.card) (hk_lt : W.card < Fintype.card ιS) {r : ιS → ℝ}
    {μOk : ℝ} (hμ : μOk < 1) (hwash : ∀ s ∈ W, r s = 1) (hconst : ∀ s ∉ W, r s = μOk) :
    let S : ℝ := (Fintype.card ιS : ℝ)
    let k : ℝ := (W.card : ℝ)
    unbiasedSampleStd r = √(k * (S - k) / (S * (S - 1))) * (1 - μOk) ∧
      0 < unbiasedSampleStd r := by
  classical
  have hcard : 1 < Fintype.card ιS := by omega
  have hvalidSum : ∑ s ∈ Finset.univ \ W, r s = ((Finset.univ \ W).card : ℝ) * μOk := by
    rw [Finset.sum_congr rfl fun s hs ↦ hconst s (Finset.mem_sdiff.mp hs).2]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hss0 : (∑ s ∈ Finset.univ \ W, (r s - μOk) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [hconst s (Finset.mem_sdiff.mp hs).2, sub_self, zero_pow (by decide)]
  have hvar := unbiasedSampleVar_eq_washout_decomp hcard W hwash hvalidSum
  dsimp only at hvar ⊢
  rw [hss0] at hvar
  have hkR : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hk_pos
  have hSk : 0 < (Fintype.card ιS : ℝ) - (W.card : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk_lt)
  have hS_gt1 : (1 : ℝ) < (Fintype.card ιS : ℝ) := Nat.one_lt_cast.mpr hcard
  have hS_pos : (0 : ℝ) < (Fintype.card ιS : ℝ) := by linarith
  have hS1_pos : 0 < (Fintype.card ιS : ℝ) - 1 := by linarith
  have h1μ : 0 < 1 - μOk := sub_pos.mpr hμ
  have hvar_eq :
      unbiasedSampleVar r =
        ((W.card : ℝ) * ((Fintype.card ιS : ℝ) - (W.card : ℝ)) /
            ((Fintype.card ιS : ℝ) * ((Fintype.card ιS : ℝ) - 1))) *
          (1 - μOk) ^ 2 := by
    rw [hvar, washoutMixtureUnbiasedVar_def, zero_add, div_mul_eq_mul_div, div_div,
      mul_div_right_comm]
  have hstd_eq :
      unbiasedSampleStd r =
        √((W.card : ℝ) * ((Fintype.card ιS : ℝ) - (W.card : ℝ)) /
            ((Fintype.card ιS : ℝ) * ((Fintype.card ιS : ℝ) - 1))) *
          (1 - μOk) := by
    rw [unbiasedSampleStd_def, hvar_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq h1μ.le]
  refine ⟨hstd_eq, ?_⟩
  rw [hstd_eq]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) h1μ

/-! ### 3. Machine-Checked Audit of Benchmark Tables and Quantitative Claims -/

/-- Distinguished panel index `7 : Fin 10` corresponding to the 1000-customer tight-window instance
`Lera-RC1` in the 10-instance thread-ladder panel (`R109, RC103, Rifki-27, Rifki-12, Vu-A5, Vu-A4,
Lera-C2, Lera-RC1, SF, Tokyo`). -/
def leraRC1Idx : Fin 10 := 7

/-- Customer counts `![50, 100, 50, 60, 59, 99, 200, 1000, 100, 1000]` of the 10-instance panel. -/
def panelCustomerCount : Fin 10 → ℕ := ![50, 100, 50, 60, 59, 99, 200, 1000, 100, 1000]

/-- Slice counts `![5, 24, 96]` evaluated in the 6-instance time-discretization study. -/
def sliceStudyCounts : Fin 3 → ℕ := ![5, 24, 96]

/-- Reported Tier-1 pooled final squeezed gap row across `ξ ∈ {1, 2, 4, 8, 16}`. -/
def tier1ReportedPooledGap : Fin 5 → ℝ := ![0.0273, 0.0275, 0.0260, 0.0257, 0.0271]

/-- Reported Tier-1 pooled anytime score row across `ξ ∈ {1, 2, 4, 8, 16}`. -/
def tier1ReportedPooledAnytime : Fin 5 → ℝ := ![0.0389, 0.0391, 0.0372, 0.0368, 0.0386]

/-- Reported Tier-1 pooled seed standard deviation row across `ξ ∈ {1, 2, 4, 8, 16}`. -/
def tier1ReportedPooledStd : Fin 5 → ℝ := ![0.0042, 0.0036, 0.0033, 0.0029, 0.0032]

/-- Exact 4-decimal Tier-1 per-instance mean final squeezed gap matrix (`Fin 10 → Fin 5 → ℝ`). -/
def tier1FinalGap : Fin 10 → Fin 5 → ℝ :=
  ![![0.0203, 0.0187, 0.0141, 0.0130, 0.0124],
    ![0.0420, 0.0412, 0.0372, 0.0370, 0.0361],
    ![0.0062, 0.0059, 0.0062, 0.0049, 0.0049],
    ![0.0126, 0.0116, 0.0099, 0.0104, 0.0094],
    ![0.0066, 0.0059, 0.0053, 0.0042, 0.0042],
    ![0.0134, 0.0122, 0.0113, 0.0096, 0.0106],
    ![0.0328, 0.0324, 0.0316, 0.0313, 0.0315],
    ![0.1185, 0.1269, 0.1260, 0.1291, 0.1440],
    ![0.0049, 0.0048, 0.0033, 0.0027, 0.0035],
    ![0.0158, 0.0157, 0.0151, 0.0148, 0.0150]]

/-- Exact 4-decimal Tier-1 per-instance mean anytime score matrix (`Fin 10 → Fin 5 → ℝ`). -/
def tier1Anytime : Fin 10 → Fin 5 → ℝ :=
  ![![0.0258, 0.0250, 0.0202, 0.0180, 0.0181],
    ![0.0578, 0.0550, 0.0482, 0.0456, 0.0464],
    ![0.0106, 0.0100, 0.0096, 0.0080, 0.0071],
    ![0.0162, 0.0149, 0.0131, 0.0133, 0.0124],
    ![0.0116, 0.0094, 0.0077, 0.0066, 0.0069],
    ![0.0163, 0.0151, 0.0142, 0.0131, 0.0129],
    ![0.0381, 0.0375, 0.0369, 0.0363, 0.0371],
    ![0.1631, 0.1746, 0.1761, 0.1824, 0.2006],
    ![0.0080, 0.0069, 0.0054, 0.0053, 0.0052],
    ![0.0416, 0.0424, 0.0403, 0.0393, 0.0395]]

/-- Exact 4-decimal Tier-1 per-instance seed standard deviation matrix (`Fin 10 → Fin 5 → ℝ`). -/
def tier1SeedStd : Fin 10 → Fin 5 → ℝ :=
  ![![0.0053, 0.0049, 0.0054, 0.0045, 0.0036],
    ![0.0097, 0.0066, 0.0068, 0.0047, 0.0047],
    ![0.0022, 0.0020, 0.0021, 0.0015, 0.0017],
    ![0.0040, 0.0037, 0.0028, 0.0030, 0.0024],
    ![0.0032, 0.0018, 0.0020, 0.0020, 0.0021],
    ![0.0040, 0.0026, 0.0027, 0.0016, 0.0010],
    ![0.0051, 0.0046, 0.0044, 0.0020, 0.0020],
    ![0.0057, 0.0065, 0.0046, 0.0082, 0.0115],
    ![0.0019, 0.0019, 0.0010, 0.0008, 0.0012],
    ![0.0009, 0.0011, 0.0011, 0.0008, 0.0016]]

/-- Exact 4-decimal slice-study final squeezed gap matrix (`Fin 6 → Fin 3 → ℝ`) across
`RC103, RC207, Rifki-27, Vu-A4, Lera-RC1, Tokyo` and `ψ ∈ {5, 24, 96}`. -/
def sliceStudyFinalGap : Fin 6 → Fin 3 → ℝ :=
  ![![0.2424, 0.1324, 0.0374],
    ![0.0533, 0.0515, 0.0439],
    ![0.0100, 0.0124, 0.0095],
    ![0.0158, 0.0098, 0.0108],
    ![1.0000, 0.9362, 0.1273],
    ![0.0165, 0.0136, 0.0144]]

/-- Washout seed counts (`ϱ = 1`) out of 10 seeds in each cell of the 6-instance slice study. -/
def sliceStudyWashoutCount : Fin 6 → Fin 3 → ℕ :=
  ![![2, 1, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![10, 9, 0],
    ![0, 0, 0]]

/-- Reported pooled final squeezed gap row `![0.2230, 0.1927, 0.0405]` of the slice study. -/
def sliceStudyReportedPooledGap : Fin 3 → ℝ := ![0.2230, 0.1927, 0.0405]

/-- The 4-instance subset `{1, 2, 3, 5}` (`RC207, Rifki-27, Vu-A4, Tokyo`) of the slice study
where all 10 seeds succeed at every slice count `ψ ∈ {5, 24, 96}`. -/
def sliceFeasibleFourSet : Finset (Fin 6) := {1, 2, 3, 5}

/-- Reported Tier-2 (`ψ = 96`) pooled final squeezed gap row across `ξ ∈ {1, 2, 4, 8, 16}`. -/
def tier2ReportedPooledGap : Fin 5 → ℝ := ![0.0275, 0.0261, 0.0237, 0.0230, 0.0211]

/-- Reported Tier-2 (`ψ = 96`) pooled anytime score row across `ξ ∈ {1, 2, 4, 8, 16}`. -/
def tier2ReportedPooledAnytime : Fin 5 → ℝ := ![0.0462, 0.0441, 0.0413, 0.0373, 0.0345]

/-- Reported Tier-2 (`ψ = 96`) pooled seed standard deviation row across `ξ ∈ {1, 2, 4, 8, 16}`. -/
def tier2ReportedPooledStd : Fin 5 → ℝ := ![0.0056, 0.0038, 0.0032, 0.0034, 0.0031]

/-- Exact 4-decimal Tier-2 (`ψ = 96`) per-instance mean final squeezed gap matrix. -/
def tier2FinalGap : Fin 10 → Fin 5 → ℝ :=
  ![![0.0162, 0.0135, 0.0103, 0.0083, 0.0076],
    ![0.0370, 0.0328, 0.0308, 0.0303, 0.0271],
    ![0.0092, 0.0080, 0.0058, 0.0056, 0.0036],
    ![0.0137, 0.0137, 0.0101, 0.0088, 0.0073],
    ![0.0045, 0.0033, 0.0024, 0.0016, 0.0013],
    ![0.0108, 0.0100, 0.0081, 0.0075, 0.0066],
    ![0.0351, 0.0346, 0.0297, 0.0291, 0.0267],
    ![0.1289, 0.1281, 0.1232, 0.1234, 0.1163],
    ![0.0047, 0.0034, 0.0028, 0.0022, 0.0016],
    ![0.0146, 0.0140, 0.0134, 0.0132, 0.0125]]

/-- Exact 4-decimal Tier-2 (`ψ = 96`) per-instance mean anytime score matrix. -/
def tier2Anytime : Fin 10 → Fin 5 → ℝ :=
  ![![0.0204, 0.0182, 0.0150, 0.0129, 0.0111],
    ![0.0488, 0.0440, 0.0410, 0.0390, 0.0358],
    ![0.0116, 0.0101, 0.0081, 0.0075, 0.0058],
    ![0.0172, 0.0173, 0.0133, 0.0119, 0.0105],
    ![0.0108, 0.0082, 0.0065, 0.0041, 0.0032],
    ![0.0160, 0.0147, 0.0134, 0.0121, 0.0093],
    ![0.0443, 0.0413, 0.0378, 0.0370, 0.0340],
    ![0.2247, 0.2154, 0.2096, 0.1826, 0.1740],
    ![0.0093, 0.0083, 0.0076, 0.0064, 0.0045],
    ![0.0590, 0.0634, 0.0607, 0.0597, 0.0565]]

/-- Exact 4-decimal Tier-2 (`ψ = 96`) per-instance seed standard deviation matrix. -/
def tier2SeedStd : Fin 10 → Fin 5 → ℝ :=
  ![![0.0050, 0.0042, 0.0023, 0.0019, 0.0023],
    ![0.0072, 0.0050, 0.0019, 0.0025, 0.0037],
    ![0.0023, 0.0026, 0.0019, 0.0019, 0.0014],
    ![0.0019, 0.0024, 0.0037, 0.0024, 0.0017],
    ![0.0019, 0.0019, 0.0013, 0.0009, 0.0009],
    ![0.0037, 0.0023, 0.0020, 0.0019, 0.0026],
    ![0.0076, 0.0061, 0.0029, 0.0032, 0.0040],
    ![0.0227, 0.0122, 0.0141, 0.0176, 0.0127],
    ![0.0024, 0.0004, 0.0010, 0.0010, 0.0005],
    ![0.0012, 0.0011, 0.0009, 0.0007, 0.0008]]

/-- Column mean `ProbabilityTheory.sampleMean (fun i ↦ M i j)` of a panel matrix at column `j`. -/
noncomputable def colMean {ιI ιC : Type*} [Fintype ιI] (M : ιI → ιC → ℝ) (j : ιC) : ℝ :=
  ProbabilityTheory.sampleMean (fun i ↦ M i j)

/-- Unfolding equation for `colMean`. -/
theorem colMean_def {ιI ιC : Type*} [Fintype ιI] (M : ιI → ιC → ℝ) (j : ιC) :
    colMean M j = ProbabilityTheory.sampleMean (fun i ↦ M i j) := rfl

/-- Pointwise evaluation of `colMean`. -/
@[simp]
theorem colMean_apply {ιI ιC : Type*} [Fintype ιI] (M : ιI → ιC → ℝ) (j : ιC) :
    colMean M j = ProbabilityTheory.sampleMean (fun i ↦ M i j) := rfl

/-- Number of panel instances at thread index `j` where Tier-1 (`exact`) achieves a strictly lower
mean final squeezed gap than Tier-2 (`sliced`). -/
noncomputable def exactWinCountAt (j : Fin 5) : ℕ :=
  (@Finset.filter (Fin 10) (fun i ↦ tier1FinalGap i j < tier2FinalGap i j)
    (fun _ ↦ Classical.dec _) Finset.univ).card

/-- Unfolding equation for `exactWinCountAt`. -/
theorem exactWinCountAt_def (j : Fin 5) :
    exactWinCountAt j =
      (@Finset.filter (Fin 10) (fun i ↦ tier1FinalGap i j < tier2FinalGap i j)
        (fun _ ↦ Classical.dec _) Finset.univ).card := rfl

private theorem sum_fin10 (f : Fin 10 → ℝ) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  rfl

private theorem sum_fin6 (f : Fin 6 → ℝ) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  rfl

private theorem sum_erase_leraRC1 (f : Fin 10 → ℝ) :
    (∑ i ∈ Finset.univ.erase leraRC1Idx, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 8 + f 9 := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ leraRC1Idx)
  rw [sum_fin10] at h
  dsimp [leraRC1Idx] at h ⊢
  linarith

private theorem colMean_tier1FinalGap_eq (j : Fin 5) :
    colMean tier1FinalGap j =
      (![0.02731, 0.02753, 0.02600, 0.02570, 0.02716] : Fin 5 → ℝ) j := by
  fin_cases j <;>
    simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin10] <;>
    norm_num [tier1FinalGap]

private theorem colMean_tier2FinalGap_eq (j : Fin 5) :
    colMean tier2FinalGap j =
      (![0.02747, 0.02614, 0.02366, 0.02300, 0.02106] : Fin 5 → ℝ) j := by
  fin_cases j <;>
    simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin10] <;>
    norm_num [tier2FinalGap]

private theorem colMean_tier2Anytime_eq (j : Fin 5) :
    colMean tier2Anytime j =
      (![0.04621, 0.04409, 0.04130, 0.03732, 0.03447] : Fin 5 → ℝ) j := by
  fin_cases j <;>
    simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin10] <;>
    norm_num [tier2Anytime]

private theorem leaveOneOut_tier1FinalGap_eq (j : Fin 5) :
    leaveOneOutMean leraRC1Idx (fun i ↦ tier1FinalGap i j) =
      (![0.1546 / 9, 0.1484 / 9, 0.1340 / 9, 0.1279 / 9, 0.1276 / 9] : Fin 5 → ℝ) j := by
  have hcard : ((Finset.univ : Finset (Fin 10)).erase leraRC1Idx).card = 9 := by decide
  fin_cases j <;>
    simp only [leaveOneOutMean_def, ProbabilityTheory.finsetSampleMean_apply, hcard,
      sum_erase_leraRC1] <;>
    norm_num [tier1FinalGap]

/-- Machine-checked audit of Tier 1 (external-function encoding under C++ binding):
1. Column means of `tier1FinalGap`, `tier1Anytime`, and `tier1SeedStd` match the reported pooled
   vectors `tier1ReportedPooledGap`, `tier1ReportedPooledAnytime`, and `tier1ReportedPooledStd`
   within `< 10⁻⁴` 4-decimal rounding tolerance, with shallow pooled minimum at `ξ = 8` (`j = 3`)
   and dispersion drops around `-30.7%` (`ξ = 1 → 8`) and `-24.3%` (`ξ = 1 → 16`).
2. All 9 instances `i ≠ leraRC1Idx` strictly improve at `ξ = 16` (`j = 4`) over `ξ = 1` (`j = 0`)
   on both final gap and anytime score, while `Lera-RC1` degrades by `+21.5%` on final gap and
   `+23.0%` on anytime score.
3. Removing `Lera-RC1` reveals a strict monotone descent across all 5 thread levels
   `1 → 2 → 4 → 8 → 16` totaling `-17.46%` (`-17.5%` rounded). -/
theorem tier1_pooled_and_outlier_audit :
    (∀ j : Fin 5, |colMean tier1FinalGap j - tier1ReportedPooledGap j| < 1e-4 ∧
      |colMean tier1Anytime j - tier1ReportedPooledAnytime j| < 1e-4 ∧
      |colMean tier1SeedStd j - tier1ReportedPooledStd j| < 1e-4) ∧
    (∀ j : Fin 5, j ≠ 3 →
      tier1ReportedPooledGap 3 < tier1ReportedPooledGap j ∧
        tier1ReportedPooledAnytime 3 < tier1ReportedPooledAnytime j) ∧
    signedPctChange (colMean tier1SeedStd 0) (colMean tier1SeedStd 3) ∈ Set.Ioo (-31) (-30.5) ∧
    signedPctChange (colMean tier1SeedStd 0) (colMean tier1SeedStd 4) ∈ Set.Ioo (-24.5) (-24.0) ∧
    (∀ i : Fin 10, i ≠ leraRC1Idx →
      tier1FinalGap i 4 < tier1FinalGap i 0 ∧ tier1Anytime i 4 < tier1Anytime i 0) ∧
    signedPctChange (tier1FinalGap leraRC1Idx 0) (tier1FinalGap leraRC1Idx 4) ∈
      Set.Ioo 21.4 21.6 ∧
    signedPctChange (tier1Anytime leraRC1Idx 0) (tier1Anytime leraRC1Idx 4) ∈
      Set.Ioo 22.9 23.1 ∧
    StrictAnti (fun j : Fin 5 ↦ leaveOneOutMean leraRC1Idx (fun i ↦ tier1FinalGap i j)) ∧
    signedPctChange (leaveOneOutMean leraRC1Idx (fun i ↦ tier1FinalGap i 0))
      (leaveOneOutMean leraRC1Idx (fun i ↦ tier1FinalGap i 4)) ∈ Set.Ioo (-17.5) (-17.4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin10] <;>
      norm_num [tier1FinalGap, tier1Anytime, tier1SeedStd, tier1ReportedPooledGap,
        tier1ReportedPooledAnytime, tier1ReportedPooledStd]
  · intro j hj
    fin_cases j
    · norm_num [tier1ReportedPooledGap, tier1ReportedPooledAnytime]
    · norm_num [tier1ReportedPooledGap, tier1ReportedPooledAnytime]
    · norm_num [tier1ReportedPooledGap, tier1ReportedPooledAnytime]
    · exact (hj rfl).elim
    · norm_num [tier1ReportedPooledGap, tier1ReportedPooledAnytime]
  · simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin10,
      signedPctChange_apply]
    norm_num [tier1SeedStd]
  · simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin10,
      signedPctChange_apply]
    norm_num [tier1SeedStd]
  · intro i hi
    fin_cases i
    · norm_num [tier1FinalGap, tier1Anytime]
    · norm_num [tier1FinalGap, tier1Anytime]
    · norm_num [tier1FinalGap, tier1Anytime]
    · norm_num [tier1FinalGap, tier1Anytime]
    · norm_num [tier1FinalGap, tier1Anytime]
    · norm_num [tier1FinalGap, tier1Anytime]
    · norm_num [tier1FinalGap, tier1Anytime]
    · exact (hi rfl).elim
    · norm_num [tier1FinalGap, tier1Anytime]
    · norm_num [tier1FinalGap, tier1Anytime]
  · norm_num [leraRC1Idx, tier1FinalGap, signedPctChange_apply]
  · norm_num [leraRC1Idx, tier1Anytime, signedPctChange_apply]
  · intro j₁ j₂ hj
    dsimp only
    rw [leaveOneOut_tier1FinalGap_eq j₁, leaveOneOut_tier1FinalGap_eq j₂]
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢ <;> norm_num
  · rw [leaveOneOut_tier1FinalGap_eq 0, leaveOneOut_tier1FinalGap_eq 4]
    norm_num [signedPctChange_apply]

/-- Machine-checked audit of the 6-instance slice-count study (`ψ ∈ {5, 24, 96}`):
1. Column means of `sliceStudyFinalGap` match `sliceStudyReportedPooledGap`
   (`[0.2230, 0.1927, 0.0405]`) within `< 10⁻⁴`.
2. Total washout counts across the 60 runs per slice count equal `![12, 10, 0]`, with `0` washouts
   at `ψ = 96`.
3. `ψ = 96` (`k = 2`) strictly beats both `ψ = 5` and `ψ = 24` on the full 6-instance panel AND on
   the 4-feasible-instance pool `sliceFeasibleFourSet` (`0.01965 < 0.021825 < 0.0239`), where the
   `ψ = 5 → 96` margin (`0.00425`) is more than `40×` smaller than the washout-dominated full-panel
   margin (`0.18245`).
4. On `Lera-RC1` at `ψ = 24` (`9/10` washouts at `1`), the single valid seed has gap `0.362`
   (`washoutMixtureSampleMean 10 9 0.362 = 0.9362`) and washout-induced Bessel variance
   `(0.638 ^ 2) / 10 > 0`. -/
theorem slice_study_audit :
    (∀ k : Fin 3, |colMean sliceStudyFinalGap k - sliceStudyReportedPooledGap k| < 1e-4) ∧
    (∑ i : Fin 6, sliceStudyWashoutCount i 0 = 12 ∧
      ∑ i : Fin 6, sliceStudyWashoutCount i 1 = 10 ∧
      ∑ i : Fin 6, sliceStudyWashoutCount i 2 = 0) ∧
    StrictAnti (colMean sliceStudyFinalGap) ∧
    StrictAnti (fun k : Fin 3 ↦
      ProbabilityTheory.finsetSampleMean sliceFeasibleFourSet (fun i ↦ sliceStudyFinalGap i k)) ∧
    40 * (ProbabilityTheory.finsetSampleMean sliceFeasibleFourSet (fun i ↦ sliceStudyFinalGap i 0) -
        ProbabilityTheory.finsetSampleMean sliceFeasibleFourSet (fun i ↦ sliceStudyFinalGap i 2)) <
      colMean sliceStudyFinalGap 0 - colMean sliceStudyFinalGap 2 ∧
    washoutMixtureSampleMean 10 9 0.362 = sliceStudyFinalGap 4 1 ∧
    washoutMixtureUnbiasedVar 10 9 0.362 0 = (0.638 ^ 2) / 10 := by
  have hfour_sum : ∀ f : Fin 6 → ℝ,
      (∑ i ∈ sliceFeasibleFourSet, f i) = f 1 + f 2 + f 3 + f 5 := by
    intro f
    simp only [sliceFeasibleFourSet]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hfour_card : sliceFeasibleFourSet.card = 4 := by decide
  refine ⟨?_, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;>
      simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin6] <;>
      norm_num [sliceStudyFinalGap, sliceStudyReportedPooledGap]
  · intro k₁ k₂ hk
    fin_cases k₁ <;> fin_cases k₂ <;> simp at hk ⊢ <;>
      simp only [sum_fin6] <;>
      norm_num [sliceStudyFinalGap]
  · intro k₁ k₂ hk
    fin_cases k₁ <;> fin_cases k₂ <;> simp at hk ⊢ <;>
      simp only [hfour_card, hfour_sum] <;>
      norm_num [sliceStudyFinalGap]
  · simp only [ProbabilityTheory.finsetSampleMean_apply, hfour_card, hfour_sum, colMean_def,
      ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin6]
    norm_num [sliceStudyFinalGap]
  · rw [washoutMixtureSampleMean_def]
    norm_num [sliceStudyFinalGap]
  · rw [washoutMixtureUnbiasedVar_def]
    norm_num

/-- Machine-checked audit of Tier 2 (time-sliced encoding at `ψ = 96`):
1. Column means of `tier2FinalGap`, `tier2Anytime`, and `tier2SeedStd` match
   `tier2ReportedPooledGap`, `tier2ReportedPooledAnytime`, and `tier2ReportedPooledStd` within
   `< 10⁻⁴`.
2. Both `colMean tier2FinalGap` (`0.02747 > 0.02614 > 0.02366 > 0.02300 > 0.02106`, `-23.33%` drop)
   and `colMean tier2Anytime` (`0.04621 > 0.04409 > 0.04130 > 0.03732 > 0.03447`) decrease
   strictly monotonically across all 5 thread levels, as do `tier2ReportedPooledGap` and
   `tier2ReportedPooledAnytime`.
3. Every single one of the 10 panel instances strictly improves at `ξ = 16` (`j = 4`) compared to
   `ξ = 1` (`j = 0`) simultaneously on final gap, anytime score, AND seed standard deviation, with
   pooled seed standard deviation falling by `-45.26%` (close to half). -/
theorem tier2_scaling_audit :
    (∀ j : Fin 5, |colMean tier2FinalGap j - tier2ReportedPooledGap j| < 1e-4 ∧
      |colMean tier2Anytime j - tier2ReportedPooledAnytime j| < 1e-4 ∧
      |colMean tier2SeedStd j - tier2ReportedPooledStd j| < 1e-4) ∧
    StrictAnti (colMean tier2FinalGap) ∧
    StrictAnti tier2ReportedPooledGap ∧
    StrictAnti (colMean tier2Anytime) ∧
    StrictAnti tier2ReportedPooledAnytime ∧
    signedPctChange (colMean tier2FinalGap 0) (colMean tier2FinalGap 4) ∈
      Set.Ioo (-23.5) (-23.2) ∧
    signedPctChange (colMean tier2SeedStd 0) (colMean tier2SeedStd 4) ∈
      Set.Ioo (-45.5) (-45.0) ∧
    (∀ i : Fin 10, tier2FinalGap i 4 < tier2FinalGap i 0 ∧
      tier2Anytime i 4 < tier2Anytime i 0 ∧
      tier2SeedStd i 4 < tier2SeedStd i 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin10] <;>
      norm_num [tier2FinalGap, tier2Anytime, tier2SeedStd, tier2ReportedPooledGap,
        tier2ReportedPooledAnytime, tier2ReportedPooledStd]
  · intro j₁ j₂ hj
    rw [colMean_tier2FinalGap_eq j₁, colMean_tier2FinalGap_eq j₂]
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢ <;> norm_num
  · intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂ <;> simp [tier2ReportedPooledGap] at hj ⊢ <;> norm_num
  · intro j₁ j₂ hj
    rw [colMean_tier2Anytime_eq j₁, colMean_tier2Anytime_eq j₂]
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢ <;> norm_num
  · intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂ <;> simp [tier2ReportedPooledAnytime] at hj ⊢ <;> norm_num
  · rw [colMean_tier2FinalGap_eq 0, colMean_tier2FinalGap_eq 4]
    norm_num [signedPctChange_apply]
  · simp only [colMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin10,
      signedPctChange_apply]
    norm_num [tier2SeedStd]
  · intro i
    fin_cases i <;> norm_num [tier2FinalGap, tier2Anytime, tier2SeedStd]

private theorem exactWinCountAt_eq_of_set (j : Fin 5) (s : Finset (Fin 10))
    (hs : ∀ i : Fin 10, i ∈ s ↔ tier1FinalGap i j < tier2FinalGap i j) :
    exactWinCountAt j = s.card := by
  rw [exactWinCountAt_def]
  congr 1
  ext i
  simp [hs i]

/-- Machine-checked head-to-head audit of Tier 1 (`exact`) versus Tier 2 (`sliced` at `ψ = 96`):
1. Exact-encoding win counts across `ξ ∈ {1, 2, 4, 8, 16}` are `![4, 4, 1, 1, 0]`, summing to `10`
   out of the `50` `(instance, thread)` pairs and `0` of `10` at `ξ = 16`.
2. Pooled ordering crosses strictly between `ξ = 1` (`0.02731 < 0.02747`, `+0.59%` / `+0.6%`) and
   `ξ = 2` (`0.02614 < 0.02753`, `-5.05%` / `-5.0%`), with the relative sliced advantage widening
   strictly monotonically across all 5 thread levels to `-22.46%` (`-22.4%` rounded) at `ξ = 16`.
3. Single-outlier sign reversal at `ξ = 1`: although `exact` leads `sliced` on the full 10-instance
   panel (`colMean tier1FinalGap 0 < colMean tier2FinalGap 0`), removing `Lera-RC1` reverses the
   sign and places `sliced` ahead by `-5.69%` (`5.7%` rounded) across the remaining 9 instances. -/
theorem headToHead_audit :
    (∀ j : Fin 5, exactWinCountAt j = (![4, 4, 1, 1, 0] : Fin 5 → ℕ) j) ∧
    (∑ j : Fin 5, exactWinCountAt j) = 10 ∧
    exactWinCountAt 4 = 0 ∧
    colMean tier1FinalGap 0 < colMean tier2FinalGap 0 ∧
    colMean tier2FinalGap 1 < colMean tier1FinalGap 1 ∧
    StrictAnti (fun j : Fin 5 ↦ signedPctChange (colMean tier1FinalGap j)
      (colMean tier2FinalGap j)) ∧
    signedPctChange (colMean tier1FinalGap 0) (colMean tier2FinalGap 0) ∈ Set.Ioo 0.5 0.7 ∧
    signedPctChange (colMean tier1FinalGap 1) (colMean tier2FinalGap 1) ∈ Set.Ioo (-5.1) (-4.9) ∧
    signedPctChange (colMean tier1FinalGap 4) (colMean tier2FinalGap 4) ∈
      Set.Ioo (-22.5) (-22.3) ∧
    leaveOneOutMean leraRC1Idx (fun i ↦ tier2FinalGap i 0) <
      leaveOneOutMean leraRC1Idx (fun i ↦ tier1FinalGap i 0) ∧
    signedPctChange (leaveOneOutMean leraRC1Idx (fun i ↦ tier1FinalGap i 0))
      (leaveOneOutMean leraRC1Idx (fun i ↦ tier2FinalGap i 0)) ∈ Set.Ioo (-5.8) (-5.6) := by
  have hw0 : exactWinCountAt 0 = ({2, 3, 6, 7} : Finset (Fin 10)).card :=
    exactWinCountAt_eq_of_set 0 {2, 3, 6, 7} fun i ↦ by
      fin_cases i <;> norm_num [tier1FinalGap, tier2FinalGap]
  have hw1 : exactWinCountAt 1 = ({2, 3, 6, 7} : Finset (Fin 10)).card :=
    exactWinCountAt_eq_of_set 1 {2, 3, 6, 7} fun i ↦ by
      fin_cases i <;> norm_num [tier1FinalGap, tier2FinalGap]
  have hw2 : exactWinCountAt 2 = ({3} : Finset (Fin 10)).card :=
    exactWinCountAt_eq_of_set 2 {3} fun i ↦ by
      fin_cases i <;> norm_num [tier1FinalGap, tier2FinalGap]
  have hw3 : exactWinCountAt 3 = ({2} : Finset (Fin 10)).card :=
    exactWinCountAt_eq_of_set 3 {2} fun i ↦ by
      fin_cases i <;> norm_num [tier1FinalGap, tier2FinalGap]
  have hw4 : exactWinCountAt 4 = (∅ : Finset (Fin 10)).card :=
    exactWinCountAt_eq_of_set 4 ∅ fun i ↦ by
      fin_cases i <;> norm_num [tier1FinalGap, tier2FinalGap]
  have hwins : ∀ j : Fin 5, exactWinCountAt j = (![4, 4, 1, 1, 0] : Fin 5 → ℕ) j := by
    intro j
    fin_cases j
    · dsimp; rw [hw0]; decide
    · dsimp; rw [hw1]; decide
    · dsimp; rw [hw2]; decide
    · dsimp; rw [hw3]; decide
    · dsimp; rw [hw4]; decide
  have hsum : (∑ j : Fin 5, exactWinCountAt j) = 10 := by
    rw [Finset.sum_congr rfl fun j _ ↦ hwins j]
    decide
  have hcard_erase : ((Finset.univ : Finset (Fin 10)).erase leraRC1Idx).card = 9 := by decide
  refine ⟨hwins, hsum, hwins 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [colMean_tier1FinalGap_eq 0, colMean_tier2FinalGap_eq 0]; norm_num
  · rw [colMean_tier2FinalGap_eq 1, colMean_tier1FinalGap_eq 1]; norm_num
  · intro j₁ j₂ hj
    dsimp only
    rw [colMean_tier1FinalGap_eq j₁, colMean_tier2FinalGap_eq j₁,
      colMean_tier1FinalGap_eq j₂, colMean_tier2FinalGap_eq j₂]
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢ <;> norm_num
  · rw [colMean_tier1FinalGap_eq 0, colMean_tier2FinalGap_eq 0]; norm_num
  · rw [colMean_tier1FinalGap_eq 1, colMean_tier2FinalGap_eq 1]; norm_num
  · rw [colMean_tier1FinalGap_eq 4, colMean_tier2FinalGap_eq 4]; norm_num
  · simp only [leaveOneOutMean_def, ProbabilityTheory.finsetSampleMean_apply, hcard_erase,
      sum_erase_leraRC1]
    norm_num [tier1FinalGap, tier2FinalGap]
  · simp only [leaveOneOutMean_def, ProbabilityTheory.finsetSampleMean_apply, hcard_erase,
      sum_erase_leraRC1, signedPctChange_apply]
    norm_num [tier1FinalGap, tier2FinalGap]

/-! ### 4. End-to-End Intended-Domain Joint Non-Vacuity Witness -/

/-- Concrete two-client (`n = 2`, `fleetBound = 2`) TDVRPTW instance on `[0, 20]` whose arc arrival
maps are given by Ichoua--Gendreau--Potvin continuous speed-law integration
`speedIntegralArrival (twoZoneSpeed 1 2 10) 2` (congested speed `1` before `τ = 10`, free-flow
speed `2` from `τ = 10` onward, arc distance `2`). -/
noncomputable def jointBenchmarkInstance : TDVRPTWInstance 2 where
  arrival _ _ := speedIntegralArrival (twoZoneSpeed 1 2 10) 2
  windowEarly _ := 0
  windowLate _ := 20
  serviceTime _ := 0
  demand _ := 1
  capacity := 2
  horizonStart := 0
  horizonEnd := 20
  fleetBound := 2

private theorem jointArrival_ge_add_one (s : ℝ) :
    s + 1 ≤ speedIntegralArrival (twoZoneSpeed 1 2 10) 2 s := by
  rw [speedIntegralArrival_twoZoneSpeed (by norm_num) (by norm_num) 10 (by norm_num) s,
    twoZoneArrivalFormula_def]
  split_ifs <;> linarith

private theorem jointArrival_of_ten_le {s : ℝ} (hs : 10 ≤ s) :
    speedIntegralArrival (twoZoneSpeed 1 2 10) 2 s = s + 1 := by
  rw [speedIntegralArrival_twoZoneSpeed (by norm_num) (by norm_num) 10 (by norm_num) s,
    twoZoneArrivalFormula_def]
  rw [ite_eq_right (by linarith), ite_eq_left hs]
  ring

private theorem jointBenchmark_wf : IsWellFormedTDVRPTW jointBenchmarkInstance := by
  rw [isWellFormedTDVRPTW_iff]
  refine ⟨by norm_num [jointBenchmarkInstance], fun _ ↦ by norm_num [jointBenchmarkInstance],
    fun _ ↦ by norm_num [jointBenchmarkInstance], fun _ ↦ by norm_num [jointBenchmarkInstance],
    by norm_num [jointBenchmarkInstance], fun _ _ t ↦ ?_⟩
  dsimp [jointBenchmarkInstance]
  linarith [jointArrival_ge_add_one t]

private theorem jointBenchmark_feas10_pair :
    IsCheckerFeasibleRouteAt jointBenchmarkInstance [0, 1] 10 ∧
      routeDuration jointBenchmarkInstance [0, 1] 10 = 3 := by
  have h10 : speedIntegralArrival (twoZoneSpeed 1 2 10) 2 10 = 11 := by
    linarith [jointArrival_of_ten_le (le_refl 10)]
  have h11 : speedIntegralArrival (twoZoneSpeed 1 2 10) 2 11 = 12 := by
    linarith [jointArrival_of_ten_le (by norm_num : (10 : ℝ) ≤ 11)]
  have h12 : speedIntegralArrival (twoZoneSpeed 1 2 10) 2 12 = 13 := by
    linarith [jointArrival_of_ten_le (by norm_num : (10 : ℝ) ≤ 12)]
  refine ⟨isCheckerFeasibleRouteAt_iff.mpr
    ⟨by norm_num [isCapacityRespected_def, jointBenchmarkInstance],
      Or.inr ⟨by norm_num [isDepotDepartureInDomain_def, jointBenchmarkInstance],
        by simp only [routeLateness_pair, jointBenchmarkInstance, h10]; norm_num [h11, h12]⟩⟩,
    by simp only [routeDuration_pair, jointBenchmarkInstance, h10]; norm_num [h11, h12]⟩

private theorem jointBenchmark_feas10_singleton (i : Fin 2) :
    IsCheckerFeasibleRouteAt jointBenchmarkInstance [i] 10 ∧
      routeDuration jointBenchmarkInstance [i] 10 = 2 := by
  have h10 : speedIntegralArrival (twoZoneSpeed 1 2 10) 2 10 = 11 := by
    linarith [jointArrival_of_ten_le (le_refl 10)]
  have h11 : speedIntegralArrival (twoZoneSpeed 1 2 10) 2 11 = 12 := by
    linarith [jointArrival_of_ten_le (by norm_num : (10 : ℝ) ≤ 11)]
  refine ⟨isCheckerFeasibleRouteAt_iff.mpr
    ⟨by norm_num [isCapacityRespected_def, jointBenchmarkInstance],
      Or.inr ⟨by norm_num [isDepotDepartureInDomain_def, jointBenchmarkInstance],
        by simp only [routeLateness_singleton, jointBenchmarkInstance, h10]; norm_num [h11]⟩⟩,
    by simp only [routeDuration_singleton, jointBenchmarkInstance, h10]; norm_num [h11]⟩

private theorem jointBenchmark_checkerDuration_pair :
    checkerRouteDuration jointBenchmarkInstance [0, 1] = 3 := by
  obtain ⟨hfeas10, hdur10⟩ := jointBenchmark_feas10_pair
  apply le_antisymm
  · linarith [checkerRouteDuration_le_of_feasibleAt jointBenchmark_wf hfeas10]
  · rw [checkerRouteDuration_def, ite_eq_right (List.cons_ne_nil _ _)]
    refine le_csInf ⟨routeDuration jointBenchmarkInstance [0, 1] 10, ⟨10, hfeas10, rfl⟩⟩ ?_
    rintro y ⟨t, _, rfl⟩
    simp only [routeDuration_pair, jointBenchmarkInstance]
    let arr₁ := speedIntegralArrival (twoZoneSpeed 1 2 10) 2 t
    let dep₁ := max arr₁ 0 + 0
    let arr₂ := speedIntegralArrival (twoZoneSpeed 1 2 10) 2 dep₁
    let dep₂ := max arr₂ 0 + 0
    have h1 : t + 1 ≤ arr₁ := jointArrival_ge_add_one t
    have h1' : arr₁ ≤ dep₁ := by dsimp [dep₁]; linarith [le_max_left arr₁ 0]
    have h2 : dep₁ + 1 ≤ arr₂ := jointArrival_ge_add_one dep₁
    have h2' : arr₂ ≤ dep₂ := by dsimp [dep₂]; linarith [le_max_left arr₂ 0]
    have h3 : dep₂ + 1 ≤ speedIntegralArrival (twoZoneSpeed 1 2 10) 2 dep₂ :=
      jointArrival_ge_add_one dep₂
    change 3 ≤ speedIntegralArrival (twoZoneSpeed 1 2 10) 2 dep₂ - t
    linarith

private theorem jointBenchmark_checkerDuration_singleton (i : Fin 2) :
    checkerRouteDuration jointBenchmarkInstance [i] = 2 := by
  obtain ⟨hfeas10, hdur10⟩ := jointBenchmark_feas10_singleton i
  apply le_antisymm
  · linarith [checkerRouteDuration_le_of_feasibleAt jointBenchmark_wf hfeas10]
  · rw [checkerRouteDuration_def, ite_eq_right (List.cons_ne_nil _ _)]
    refine le_csInf ⟨routeDuration jointBenchmarkInstance [i] 10, ⟨10, hfeas10, rfl⟩⟩ ?_
    rintro y ⟨t, _, rfl⟩
    simp only [routeDuration_singleton, jointBenchmarkInstance]
    let arr := speedIntegralArrival (twoZoneSpeed 1 2 10) 2 t
    let dep := max arr 0 + 0
    have h1 : t + 1 ≤ arr := jointArrival_ge_add_one t
    have h1' : arr ≤ dep := by dsimp [dep]; linarith [le_max_left arr 0]
    have h2 : dep + 1 ≤ speedIntegralArrival (twoZoneSpeed 1 2 10) 2 dep :=
      jointArrival_ge_add_one dep
    change 2 ≤ speedIntegralArrival (twoZoneSpeed 1 2 10) 2 dep - t
    linarith

/-- End-to-end intended-domain joint non-vacuity theorem: there exist a multi-client (`n = 2`)
well-formed `TDVRPTWInstance` whose arcs are continuous strict-FIFO two-zone speed-law integrals
with exact piecewise-linear representation on `[horizonStart, horizonEnd]`, two checker-feasible
schedules `routes₁, routes₂` of distinct positive checker durations, a positive reference duration
`zRef > 0`, a checker-accepted trajectory `traj` inside budget `Γ > 0`, and a 10-seed squeezed-gap
outcome vector `seedGaps : Fin 10 → ℝ` realized by `routes₁` and `routes₂` such that simultaneously
`squeezedGap (checkerScheduleDuration inst routes₁) zRef ∈ (-1, 1)`,
`anytimeScore traj zRef Γ ∈ (-1, 1)`, and `0 < unbiasedSampleStd seedGaps`. -/
theorem exists_joint_tdvrptw_scaling_witness :
    ∃ (inst : TDVRPTWInstance 2) (routes₁ routes₂ : List (List (Fin 2))) (zRef Γ : ℝ)
      (traj : List IncumbentSample) (seedGaps : Fin 10 → ℝ),
      IsWellFormedTDVRPTW inst ∧
      (∀ u v, IsStrictFIFOArrival (inst.arrival u v) ∧ Continuous (inst.arrival u v)) ∧
      (∀ u v, ∀ t ∈ Set.Icc inst.horizonStart inst.horizonEnd,
        inst.arrival u v t =
          pwlMinEval (twoZoneKnotsX 1 10 2 inst.horizonStart inst.horizonEnd)
            (twoZoneKnotsY 1 2 10 2 inst.horizonStart inst.horizonEnd) t) ∧
      IsCheckerFeasibleSchedule inst routes₁ ∧
      IsCheckerFeasibleSchedule inst routes₂ ∧
      0 < checkerScheduleDuration inst routes₁ ∧
      0 < zRef ∧ 0 < Γ ∧
      (∀ s ∈ traj, s.accepted = true ∧ 0 ≤ s.timestamp ∧ s.timestamp < Γ ∧
        (s.duration = checkerScheduleDuration inst routes₁ ∨
          s.duration = checkerScheduleDuration inst routes₂)) ∧
      squeezedGap (checkerScheduleDuration inst routes₁) zRef ∈ Set.Ioo (-1) 1 ∧
      anytimeScore traj zRef Γ ∈ Set.Ioo (-1) 1 ∧
      (∀ sd : Fin 10, seedGaps sd = squeezedGap (checkerScheduleDuration inst routes₁) zRef ∨
        seedGaps sd = squeezedGap (checkerScheduleDuration inst routes₂) zRef) ∧
      0 < unbiasedSampleStd seedGaps := by
  let inst := jointBenchmarkInstance
  let routes₁ : List (List (Fin 2)) := [[0, 1]]
  let routes₂ : List (List (Fin 2)) := [[0], [1]]
  let zRef : ℝ := 7 / 2
  let Γ : ℝ := 60
  let z₁ := checkerScheduleDuration inst routes₁
  let z₂ := checkerScheduleDuration inst routes₂
  let traj : List IncumbentSample := [⟨10, z₂, true⟩, ⟨20, z₁, true⟩]
  let seedGaps : Fin 10 → ℝ := fun sd ↦
    if sd.val < 5 then squeezedGap z₁ zRef else squeezedGap z₂ zRef
  have hz₁ : z₁ = 3 := by simp [z₁, inst, routes₁, jointBenchmark_checkerDuration_pair]
  have hz₂ : z₂ = 4 := by
    simp [z₂, inst, routes₂, jointBenchmark_checkerDuration_singleton]
    norm_num
  have hv : IsBoundedPositiveSpeed (twoZoneSpeed 1 2 10) :=
    isBoundedPositiveSpeed_twoZoneSpeed (by norm_num) (by norm_num) 10
  have hcont_arc : Continuous (speedIntegralArrival (twoZoneSpeed 1 2 10) 2) := by
    rcases isBoundedPositiveSpeed_iff.mp hv with ⟨hmeas, ⟨vmin, hvmin_pos, hvmin⟩, ⟨vmax, hvmax⟩⟩
    exact (lipschitzWith_speedIntegralArrival hmeas hvmin_pos hvmin hvmax (by norm_num)).continuous
  have harc : ∀ u v, IsStrictFIFOArrival (inst.arrival u v) ∧ Continuous (inst.arrival u v) :=
    fun _ _ ↦ ⟨isStrictFIFOArrival_speedIntegralArrival hv (by norm_num), hcont_arc⟩
  have hpwl : ∀ u v, ∀ t ∈ Set.Icc inst.horizonStart inst.horizonEnd,
      inst.arrival u v t =
        pwlMinEval (twoZoneKnotsX 1 10 2 inst.horizonStart inst.horizonEnd)
          (twoZoneKnotsY 1 2 10 2 inst.horizonStart inst.horizonEnd) t :=
    fun _ _ _ ht ↦ speedIntegralArrival_twoZoneSpeed_eq_pwlMinEval (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [inst, jointBenchmarkInstance])
      (by norm_num [inst, jointBenchmarkInstance]) ht
  have hfeas₁ : IsCheckerFeasibleSchedule inst routes₁ := by
    rw [isCheckerFeasibleSchedule_iff]
    refine ⟨by decide, ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩, fun c hc ↦ ?_⟩
    simp only [routes₁, List.mem_singleton] at hc
    subst hc
    exact ⟨10, jointBenchmark_feas10_pair.1⟩
  have hfeas₂ : IsCheckerFeasibleSchedule inst routes₂ := by
    rw [isCheckerFeasibleSchedule_iff]
    refine ⟨by decide, ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩, fun c hc ↦ ?_⟩
    simp only [routes₂, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨10, (jointBenchmark_feas10_singleton _).1⟩
  have hpos_traj : ∀ s ∈ traj, s.accepted = true → 0 < s.duration := by
    intro s hs _
    simp only [traj, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> linarith
  have hany_Ioc := anytimeScore_mem_Ioc (zRef := zRef) (deadline := Γ) (by norm_num [Γ])
    (by norm_num [zRef]) hpos_traj
  have hany_lt1 := anytimeScore_lt_one_of_exists_accepted_before (zRef := zRef) (deadline := Γ)
    (by norm_num [Γ]) (by norm_num [zRef]) hpos_traj
    ⟨⟨10, z₂, true⟩, by simp [traj], rfl, by norm_num [Γ]⟩
  have hstd_pos : 0 < unbiasedSampleStd seedGaps := by
    rw [unbiasedSampleStd_pos_iff (by decide)]
    refine ⟨0, 5, ?_⟩
    simp only [seedGaps, hz₁, hz₂, squeezedGap_apply]
    norm_num [zRef]
  refine ⟨inst, routes₁, routes₂, zRef, Γ, traj, seedGaps, jointBenchmark_wf, harc, hpwl, hfeas₁,
    hfeas₂, by linarith, by norm_num [zRef], by norm_num [Γ], ?_, ?_, ⟨hany_Ioc.1, hany_lt1⟩, ?_,
    hstd_pos⟩
  · intro s hs
    simp only [traj, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨rfl, by norm_num, by norm_num [Γ], Or.inr rfl⟩
    · exact ⟨rfl, by norm_num, by norm_num [Γ], Or.inl rfl⟩
  · exact squeezedGap_mem_Ioo (by linarith) (by norm_num [zRef])
  · intro sd
    dsimp [seedGaps]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

end Papers.arxiv_2608_10079
