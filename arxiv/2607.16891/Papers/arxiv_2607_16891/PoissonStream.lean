module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Aswin Chandrasekaran,
  "Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance with
  Relocating, Clock-Constrained Resources",
  arXiv:2607.16891 (v1), https://arxiv.org/abs/2607.16891v1.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2607_16891/README.md.
-/

public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import Papers.arxiv_2607_16891.ArrivalConcentration
public import Papers.arxiv_2607_16891.OccupancyTracking

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Canonical Poisson Jump-Time Arrival Stream

This module bridges the continuous-time independent unit-rate Poisson family
`IsIndepUnitPoissonFamily μ Y` to the discrete chronologically-ordered `ArrivalStream` of
`OccupancyTracking.lean` for Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for
Real-Time Truckload Bid Acceptance with Relocating, Clock-Constrained Resources"*
(`arXiv:2607.16891v1`), using standard Lean axioms only.

## Main declarations

* `IsSimpleLaneFamily`, `ae_isSimpleLaneFamily`: almost-sure pathwise simplicity of the
  time-changed independent Poisson arrival counts `laneCount net K Y l` (unit jumps, no jumps at
  integer hour boundaries `1, ..., T`, and no simultaneous jumps across distinct lanes).
* `laneJumpTime`, `measurable_laneJumpTime`, `poissonArrivalStream`: canonical jump-time
  construction producing a strictly ordered `ArrivalStream` coupled pathwise to `laneCount`.
* `poissonArrivalStream_length_eq_of_simple`, `poissonArrivalStream_jump_bij_of_simple`,
  `streamLaneArrivals_poissonArrivalStream_of_simple`,
  `ae_streamLaneArrivals_poissonArrivalStream`, `poissonArrivalStream_reward_eq`,
  `cellCard_poissonArrivalStream_of_simple`: exact coupling between `poissonArrivalStream`,
  `laneCount`, and `cellArrivalCount`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Part 1: Almost-Sure Simplicity of Independent Time-Changed Poisson Families -/

section SimpleLaneFamily

variable {M L : Type*} {T : ℕ} {Ω : Type*}

/-- Pathwise simplicity of the time-changed lane counting processes `laneCount net K Y` on
`[0, T]`: each lane starts at `0`, is monotone, right-constant, `ℕ`-valued on `[0, T]`, has jumps
of size at most `1` on `(0, T]`, has no jump at any integer hour boundary `1, ..., T`, and
distinct lanes never jump simultaneously. -/
def IsSimpleLaneFamily (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (ω : Ω) :
    Prop :=
  (∀ l : L, laneCount net K Y l 0 ω = 0) ∧
  (∀ l : L, MonotoneOn (fun t ↦ laneCount net K Y l t ω) (Set.Icc (0 : ℝ) (T : ℝ))) ∧
  (∀ l : L, ∀ t ∈ Set.Ico (0 : ℝ) (T : ℝ), ∃ δ > 0,
    ∀ s ∈ Set.Ico t (min (T : ℝ) (t + δ)),
      laneCount net K Y l s ω = laneCount net K Y l t ω) ∧
  (∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∃ n : ℕ, laneCount net K Y l t ω = (n : ℝ)) ∧
  (∀ l : L, ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
    ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
      laneCount net K Y l t ω - laneCount net K Y l s ω ≤ 1) ∧
  (∀ l : L, ∀ n : ℕ, 1 ≤ n → n ≤ T → ∃ δ > 0,
    ∀ s ∈ Set.Ico (max 0 ((n : ℝ) - δ)) (n : ℝ),
      laneCount net K Y l (n : ℝ) ω = laneCount net K Y l s ω) ∧
  (∀ l₁ l₂ : L, l₁ ≠ l₂ → ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
    ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
      laneCount net K Y l₁ t ω = laneCount net K Y l₁ s ω ∨
      laneCount net K Y l₂ t ω = laneCount net K Y l₂ s ω)

theorem isSimpleLaneFamily_iff (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (ω : Ω) :
    IsSimpleLaneFamily net K Y ω ↔
      (∀ l : L, laneCount net K Y l 0 ω = 0) ∧
      (∀ l : L, MonotoneOn (fun t ↦ laneCount net K Y l t ω) (Set.Icc (0 : ℝ) (T : ℝ))) ∧
      (∀ l : L, ∀ t ∈ Set.Ico (0 : ℝ) (T : ℝ), ∃ δ > 0,
        ∀ s ∈ Set.Ico t (min (T : ℝ) (t + δ)),
          laneCount net K Y l s ω = laneCount net K Y l t ω) ∧
      (∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∃ n : ℕ, laneCount net K Y l t ω = (n : ℝ)) ∧
      (∀ l : L, ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
        ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
          laneCount net K Y l t ω - laneCount net K Y l s ω ≤ 1) ∧
      (∀ l : L, ∀ n : ℕ, 1 ≤ n → n ≤ T → ∃ δ > 0,
        ∀ s ∈ Set.Ico (max 0 ((n : ℝ) - δ)) (n : ℝ),
          laneCount net K Y l (n : ℝ) ω = laneCount net K Y l s ω) ∧
      (∀ l₁ l₂ : L, l₁ ≠ l₂ → ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
        ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
          laneCount net K Y l₁ t ω = laneCount net K Y l₁ s ω ∨
          laneCount net K Y l₂ t ω = laneCount net K Y l₂ s ω) := by
  exact Iff.rfl

private lemma ramp_sub_bounds {a b c : ℝ} (hab : a ≤ b) :
    0 ≤ max (0 : ℝ) (min 1 (b - c)) - max (0 : ℝ) (min 1 (a - c)) ∧
      max (0 : ℝ) (min 1 (b - c)) - max (0 : ℝ) (min 1 (a - c)) ≤ b - a := by
  have h1 : max (0 : ℝ) (min 1 (a - c)) ≤ max (0 : ℝ) (min 1 (b - c)) :=
    max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have h2 : min (1 : ℝ) (b - c) ≤ min (1 : ℝ) (a - c) + (b - a) := by
    rcases le_total (1 : ℝ) (a - c) with h | h
    · rw [min_eq_left h]; linarith [min_le_left (1 : ℝ) (b - c)]
    · rw [min_eq_right h]; linarith [min_le_right (1 : ℝ) (b - c)]
  have h3 : max (0 : ℝ) (min 1 (b - c)) ≤ max (0 : ℝ) (min 1 (a - c)) + (b - a) :=
    max_le (by linarith [le_max_left (0 : ℝ) (min 1 (a - c))])
      (by linarith [le_max_right (0 : ℝ) (min 1 (a - c))])
  exact ⟨by linarith, by linarith⟩

private lemma fluidCumArrival_sub_le (net : FluidNetworkData M L T) (l : L)
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) {a b : ℝ} (hab : a ≤ b) :
    fluidCumArrival net l b - fluidCumArrival net l a ≤
      (∑ h : Fin T, net.arrivalRate l h) * (b - a) := by
  rw [fluidCumArrival_def, fluidCumArrival_def, fluidCumDispatch_def, fluidCumDispatch_def,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  have hr := ramp_sub_bounds (c := (h.val : ℝ)) hab
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hr.2 (hnn h)

private lemma continuous_fluidCumArrival (net : FluidNetworkData M L T) (l : L) :
    Continuous (fluidCumArrival net l) := by
  rw [show fluidCumArrival net l = fun t ↦
      ∑ h : Fin T, net.arrivalRate l h * max 0 (min 1 (t - (h.val : ℝ))) by
    ext t; rw [fluidCumArrival_def, fluidCumDispatch_def]]
  fun_prop

private lemma laneCount_zero_eq [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l)) (ω : Ω) :
    laneCount net K Y l 0 ω = 0 := by
  rw [laneCount_apply, fluidCumArrival_zero, mul_zero]
  exact hY.zero_of_nonpos ω le_rfl

private lemma laneCount_mono [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) (ω : Ω) :
    Monotone (fun t ↦ laneCount net K Y l t ω) := by
  intro s t hst
  dsimp only
  rw [laneCount_apply, laneCount_apply]
  have hs0 : 0 ≤ (K : ℝ) * fluidCumArrival net l s :=
    mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnn s)
  have ht0 : 0 ≤ (K : ℝ) * fluidCumArrival net l t :=
    mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnn t)
  exact hY.monotoneOn ω hs0 ht0
    (mul_le_mul_of_nonneg_left (fluidCumArrival_mono net l hnn hst) (Nat.cast_nonneg K))

private lemma laneCount_right_const [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) {ω : Ω}
    (hnat : ∀ t : ℝ, ∃ n : ℕ, Y l t ω = (n : ℝ)) (t : ℝ) :
    ∃ δ > 0, ∀ s ∈ Set.Ico t (t + δ), laneCount net K Y l s ω = laneCount net K Y l t ω := by
  let g : ℝ → ℝ := fun s ↦ (K : ℝ) * fluidCumArrival net l s
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦
    mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnn s)
  have hg_mono : Monotone g := fun a b hab ↦
    mul_le_mul_of_nonneg_left (fluidCumArrival_mono net l hnn hab) (Nat.cast_nonneg K)
  have hg_cont : Continuous g := continuous_const.mul (continuous_fluidCumArrival net l)
  let u0 : ℝ≥0 := ⟨g t, hg_nn t⟩
  have hrc := (hY.isCadlag ω).isRightContinuous u0
  have hball := Metric.mem_nhdsWithin_iff.mp
    (hrc (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨η, hη, hη_ball⟩ := hball
  have hcont_t := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := t)) η hη
  obtain ⟨δ, hδ, hδ_ball⟩ := hcont_t
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hgs_ge : g t ≤ g s := hg_mono hs.1
  have hgs_lt : g s < g t + η := by
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hgdist := hδ_ball hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgs_ge)] at hgdist
    linarith
  rcases eq_or_lt_of_le hgs_ge with hEq | hlt
  · rw [laneCount_apply, laneCount_apply]
    change Y l (g s) ω = Y l (g t) ω
    rw [hEq]
  · let u : ℝ≥0 := ⟨g s, hg_nn s⟩
    have hu_gt : u0 < u := hlt
    have hu_dist : dist u u0 < η := by
      rw [NNReal.dist_eq]
      change |g s - g t| < η
      rw [abs_of_nonneg (sub_nonneg.mpr hgs_ge)]
      linarith
    have hYdist : dist (Y l (g s) ω) (Y l (g t) ω) < 1 / 2 := hη_ball ⟨hu_dist, hu_gt⟩
    obtain ⟨n₁, hn₁⟩ := hnat (g s)
    obtain ⟨n₂, hn₂⟩ := hnat (g t)
    rw [laneCount_apply, laneCount_apply]
    change Y l (g s) ω = Y l (g t) ω
    rw [hn₁, hn₂] at hYdist ⊢
    rw [Real.dist_eq] at hYdist
    have hdiff : |(n₁ : ℝ) - (n₂ : ℝ)| < 1 / 2 := hYdist
    have hEqN : n₁ = n₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast h1
        rw [abs_of_neg (by linarith)] at hdiff
        linarith
      · have hle : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast h2
        rw [abs_of_pos (by linarith)] at hdiff
        linarith
    rw [hEqN]

private lemma measurable_laneCount [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) (t : ℝ) :
    Measurable (laneCount net K Y l t) := by
  rw [laneCount_def]
  exact hY.isLevyProcess.measurable_eval
    (mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnn t))

private lemma hasLaw_laneCount_sub [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) {a b : ℝ} (hab : a ≤ b) :
    HasLaw (fun ω ↦ laneCount net K Y l b ω - laneCount net K Y l a ω)
      ((poissonMeasure
        ((K : ℝ) * (fluidCumArrival net l b - fluidCumArrival net l a)).toNNReal).map
        (Nat.cast : ℕ → ℝ)) μ := by
  let s : ℝ := (K : ℝ) * fluidCumArrival net l a
  let t : ℝ := (K : ℝ) * fluidCumArrival net l b
  have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnn a)
  have hst : s ≤ t :=
    mul_le_mul_of_nonneg_left (fluidCumArrival_mono net l hnn hab) (Nat.cast_nonneg K)
  have hts : t - s = (K : ℝ) * (fluidCumArrival net l b - fluidCumArrival net l a) := by
    dsimp [s, t]; ring
  have hEq : (fun ω ↦ laneCount net K Y l b ω - laneCount net K Y l a ω) =
      (fun ω ↦ Y l t ω - Y l s ω) := by
    ext ω; rw [laneCount_apply, laneCount_apply]
  have hmeas : Measurable (fun ω ↦ Y l t ω - Y l s ω) :=
    (hY.isLevyProcess.measurable_eval (le_trans hs hst)).sub (hY.isLevyProcess.measurable_eval hs)
  rw [hEq]
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [hY.isLevyProcess.map_sub_eq hs hst, ← hts]
  exact (hY.hasLaw (sub_nonneg.mpr hst)).map_eq

private lemma measureReal_ge_two_le_of_hasLaw_poisson [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v) (hXm : Measurable X)
    (hlaw : HasLaw X ((poissonMeasure v.toNNReal).map (Nat.cast : ℕ → ℝ)) μ)
    (hnat : ∀ᵐ ω ∂μ, ∃ n : ℕ, X ω = (n : ℝ)) :
    μ.real {ω | 2 ≤ X ω} ≤ v ^ 2 / 2 := by
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h1 : (Measure.map X μ) Set.univ = 1 := by
      rw [hlaw.map_eq]; exact measure_univ
    rw [Measure.map_apply hXm MeasurableSet.univ, Set.preimage_univ] at h1
    exact h1
  have hLp2 : MemLp X 2 μ := hlaw.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)
  have hint1 : Integrable X μ := hLp2.integrable one_le_two
  have hint2 : Integrable (fun ω ↦ X ω ^ 2) μ := hLp2.integrable_sq
  have hint_diff : Integrable (fun ω ↦ X ω ^ 2 - X ω) μ := hint2.sub hint1
  have hS_meas : MeasurableSet {ω | 2 ≤ X ω} := measurableSet_Ici.preimage hXm
  have hint_ind : Integrable ({ω | 2 ≤ X ω}.indicator (fun _ ↦ (2 : ℝ))) μ :=
    (integrable_const (2 : ℝ)).indicator hS_meas
  have hle_ae : ({ω | 2 ≤ X ω}.indicator (fun _ ↦ (2 : ℝ))) ≤ᵐ[μ] fun ω ↦ X ω ^ 2 - X ω := by
    filter_upwards [hnat] with ω ⟨n, hn⟩
    by_cases h2 : 2 ≤ X ω
    · rw [Set.indicator_of_mem h2, hn]
      rw [hn] at h2
      have hsq : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      nlinarith
    · rw [Set.indicator_of_notMem h2, hn]
      rw [hn] at h2
      have hn1 : n ≤ 1 := by
        have : (n : ℝ) < 2 := lt_of_not_ge h2
        have : n < 2 := by exact_mod_cast this
        omega
      interval_cases n <;> norm_num
  have hint_le := MeasureTheory.integral_mono_ae hint_ind hint_diff hle_ae
  have hLHS : ∫ ω, {ω | 2 ≤ X ω}.indicator (fun _ ↦ (2 : ℝ)) ω ∂μ = 2 * μ.real {ω | 2 ≤ X ω} := by
    rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.integral_const, smul_eq_mul,
      Measure.real_def, Measure.restrict_apply_univ, mul_comm]
    rfl
  have hEX : ∫ ω, X ω ∂μ = v := by
    rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw,
      Real.coe_toNNReal v hv]
  have hEX2 : ∫ ω, X ω ^ 2 ∂μ = v ^ 2 + v := by
    have hcomp : (fun ω ↦ X ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X := rfl
    rw [hcomp, hlaw.integral_comp (by fun_prop),
      TauCeti.Probability.integral_sq_map_cast_poissonMeasure, Real.coe_toNNReal v hv]
  have hRHS : ∫ ω, (X ω ^ 2 - X ω) ∂μ = v ^ 2 := by
    rw [MeasureTheory.integral_sub hint2 hint1, hEX2, hEX]
    ring
  linarith

private lemma exists_dyadic_Ioc {T : ℕ} (hT : 0 < T) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) (T : ℝ)) :
    ∃ j : Fin (2 ^ m),
      (j.val : ℝ) * ((T : ℝ) / (2 ^ m : ℝ)) < t ∧
      t ≤ ((j.val + 1 : ℕ) : ℝ) * ((T : ℝ) / (2 ^ m : ℝ)) := by
  set step : ℝ := (T : ℝ) / (2 ^ m : ℝ)
  have hstep : 0 < step := div_pos (Nat.cast_pos.mpr hT) (by positivity)
  have hpos : 0 < t / step := div_pos ht.1 hstep
  have hle : t / step ≤ (2 ^ m : ℝ) := by
    rw [div_le_iff₀ hstep]
    have hmul : (2 ^ m : ℝ) * step = (T : ℝ) := by
      dsimp [step]; field_simp
    linarith [ht.2]
  set k : ℕ := Nat.ceil (t / step)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr hpos
  have hk_le : k ≤ 2 ^ m := Nat.ceil_le.mpr (by exact_mod_cast hle)
  refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
  · have hlt : ((k - 1 : ℕ) : ℝ) < t / step := by
      by_contra hnot
      push Not at hnot
      have hkle : k ≤ k - 1 := Nat.ceil_le.mpr hnot
      omega
    exact (lt_div_iff₀ hstep).mp hlt
  · have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
    rw [hsucc]
    exact (div_le_iff₀ hstep).mp (Nat.le_ceil (t / step))

private lemma measure_eq_zero_of_le_pow_half [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} {C : ℝ}
    (hbound : ∀ m : ℕ, μ.real S ≤ C / (2 ^ m : ℝ)) :
    μ S = 0 := by
  have hle0 : μ.real S ≤ 0 := by
    have htend : Tendsto (fun m : ℕ ↦ C / (2 ^ m : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : (fun m : ℕ ↦ C / (2 ^ m : ℝ)) = fun m : ℕ ↦ C * (1 / 2 : ℝ) ^ m := by
        ext m; rw [one_div_pow, div_eq_mul_inv, one_div]
      rw [h2]
      simpa using h1.const_mul C
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  have hreal0 : μ.real S = 0 := le_antisymm hle0 MeasureTheory.measureReal_nonneg
  rw [Measure.real_def] at hreal0
  exact (ENNReal.toReal_eq_zero_iff (μ S)).mp hreal0 |>.resolve_right (measure_ne_top μ S)

private lemma ae_no_jump_ge_two [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
      ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
        laneCount net K Y l t ω - laneCount net K Y l s ω ≤ 1 := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact Filter.Eventually.of_forall fun ω t ht ↦ by
      simp only [Nat.cast_zero, Set.mem_Ioc] at ht; linarith
  · let C : ℝ := (K : ℝ) * (∑ h : Fin T, net.arrivalRate l h) * (T : ℝ)
    have hC0 : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg K) (Finset.sum_nonneg fun h _ ↦ hnn h))
        (Nat.cast_nonneg T)
    let bad : Set Ω := {ω | ¬ ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
      ∀ s ∈ Set.Ico (max 0 (t - δ)) t, laneCount net K Y l t ω - laneCount net K Y l s ω ≤ 1}
    let natEv : Set Ω := {ω | ∀ t : ℝ, ∃ n : ℕ, Y l t ω = (n : ℝ)}
    have hnat_ae : ∀ᵐ ω ∂μ, ω ∈ natEv := hY.ae_natCast_range
    let step (m : ℕ) : ℝ := (T : ℝ) / (2 ^ m : ℝ)
    let E (m : ℕ) : Set Ω := ⋃ j : Fin (2 ^ m),
      {ω | 2 ≤ laneCount net K Y l (((j.val + 1 : ℕ) : ℝ) * step m) ω -
        laneCount net K Y l ((j.val : ℝ) * step m) ω}
    have hsub : bad ∩ natEv ⊆ ⋂ m : ℕ, E m := by
      intro ω ⟨hbad, hnat⟩
      rw [Set.mem_iInter]
      intro m
      dsimp [bad] at hbad
      push Not at hbad
      obtain ⟨t, ht, hno⟩ := hbad
      obtain ⟨j, hleft, hright⟩ := exists_dyadic_Ioc hT m ht
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      set a : ℝ := (j.val : ℝ) * step m
      set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * step m
      obtain ⟨s, hs, hgt⟩ := hno (t - a) (sub_pos.mpr hleft)
      have ha_le_s : a ≤ s := by linarith [le_max_right (0 : ℝ) (t - (t - a)), hs.1]
      have hmono := laneCount_mono net K Y l hY hnn ω
      have h1 : laneCount net K Y l a ω ≤ laneCount net K Y l s ω := hmono ha_le_s
      have h2 : laneCount net K Y l t ω ≤ laneCount net K Y l b ω := hmono hright
      obtain ⟨nt, hnt⟩ := hnat ((K : ℝ) * fluidCumArrival net l t)
      obtain ⟨ns, hns⟩ := hnat ((K : ℝ) * fluidCumArrival net l s)
      have hgt' : (1 : ℝ) < (nt : ℝ) - (ns : ℝ) := by
        rw [laneCount_apply, laneCount_apply, hnt, hns] at hgt
        exact hgt
      have hge2 : (2 : ℝ) ≤ (nt : ℝ) - (ns : ℝ) := by
        have hlt_nat : ns + 1 < nt := by
          have : (ns : ℝ) + 1 < (nt : ℝ) := by linarith
          exact_mod_cast this
        have : (ns : ℝ) + 2 ≤ (nt : ℝ) := by exact_mod_cast (show ns + 2 ≤ nt by omega)
        linarith
      change 2 ≤ laneCount net K Y l b ω - laneCount net K Y l a ω
      rw [laneCount_apply, laneCount_apply] at h1 h2 ⊢
      linarith
    have hzero : μ (bad ∩ natEv) = 0 := by
      refine measure_eq_zero_of_le_pow_half (C := C ^ 2 / 2) fun m ↦ ?_
      have hmono_m : μ.real (bad ∩ natEv) ≤ μ.real (E m) :=
        MeasureTheory.measureReal_mono (hsub.trans (Set.iInter_subset E m))
      have hunion : μ.real (E m) ≤ ∑ j : Fin (2 ^ m),
          μ.real {ω | 2 ≤ laneCount net K Y l (((j.val + 1 : ℕ) : ℝ) * step m) ω -
            laneCount net K Y l ((j.val : ℝ) * step m) ω} :=
        MeasureTheory.measureReal_iUnion_fintype_le _
      have hterm : ∀ j : Fin (2 ^ m),
          μ.real {ω | 2 ≤ laneCount net K Y l (((j.val + 1 : ℕ) : ℝ) * step m) ω -
            laneCount net K Y l ((j.val : ℝ) * step m) ω} ≤
            (C / (2 ^ m : ℝ)) ^ 2 / 2 := by
        intro j
        set a : ℝ := (j.val : ℝ) * step m
        set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * step m
        have hab : a ≤ b := by
          dsimp [a, b]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
          exact_mod_cast Nat.le_succ j.val
        set v : ℝ := (K : ℝ) * (fluidCumArrival net l b - fluidCumArrival net l a)
        have hv0 : 0 ≤ v := mul_nonneg (Nat.cast_nonneg K)
          (sub_nonneg.mpr (fluidCumArrival_mono net l hnn hab))
        have hv_le : v ≤ C / (2 ^ m : ℝ) := by
          have hba : b - a = step m := by dsimp [a, b]; push_cast; ring
          have hsub_le := fluidCumArrival_sub_le net l hnn hab
          rw [hba] at hsub_le
          calc
            v ≤ (K : ℝ) * ((∑ h : Fin T, net.arrivalRate l h) * step m) :=
              mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg K)
            _ = C / (2 ^ m : ℝ) := by dsimp [C, step]; ring
        have hnat_diff : ∀ᵐ ω ∂μ, ∃ n : ℕ,
            laneCount net K Y l b ω - laneCount net K Y l a ω = (n : ℝ) := by
          filter_upwards [hnat_ae] with ω hω
          obtain ⟨nb, hnb⟩ := hω ((K : ℝ) * fluidCumArrival net l b)
          obtain ⟨na, hna⟩ := hω ((K : ℝ) * fluidCumArrival net l a)
          have hle_ab : laneCount net K Y l a ω ≤ laneCount net K Y l b ω :=
            laneCount_mono net K Y l hY hnn ω hab
          rw [laneCount_apply, laneCount_apply, hnb, hna] at hle_ab ⊢
          have hna_le : na ≤ nb := by exact_mod_cast hle_ab
          refine ⟨nb - na, ?_⟩
          rw [Nat.cast_sub hna_le]
        have hmeas_diff :
            Measurable (fun ω ↦ laneCount net K Y l b ω - laneCount net K Y l a ω) :=
          (measurable_laneCount net K Y l hY hnn b).sub (measurable_laneCount net K Y l hY hnn a)
        have hbd := measureReal_ge_two_le_of_hasLaw_poisson hv0 hmeas_diff
          (hasLaw_laneCount_sub net K Y l hY hnn hab) hnat_diff
        have hsq : v ^ 2 ≤ (C / (2 ^ m : ℝ)) ^ 2 := by nlinarith
        linarith
      calc
        μ.real (bad ∩ natEv) ≤ μ.real (E m) := hmono_m
        _ ≤ ∑ j : Fin (2 ^ m), μ.real {ω | 2 ≤
              laneCount net K Y l (((j.val + 1 : ℕ) : ℝ) * step m) ω -
              laneCount net K Y l ((j.val : ℝ) * step m) ω} := hunion
        _ ≤ ∑ _j : Fin (2 ^ m), (C / (2 ^ m : ℝ)) ^ 2 / 2 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (C ^ 2 / 2) / (2 ^ m : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
            have hpow : (2 ^ m : ℝ) ≠ 0 := by positivity
            field_simp [hpow]
    have hbad_ae : ∀ᵐ ω ∂μ, ω ∉ bad ∩ natEv := by
      rw [ae_iff]
      simpa using hzero
    filter_upwards [hbad_ae, hnat_ae] with ω hnot hnat
    by_contra h
    exact hnot ⟨h, hnat⟩

private lemma ae_no_jump_at_nat [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∃ δ > 0, ∀ s ∈ Set.Ico (max 0 ((n : ℝ) - δ)) (n : ℝ),
      laneCount net K Y l (n : ℝ) ω = laneCount net K Y l s ω := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  let C : ℝ := (K : ℝ) * (∑ h : Fin T, net.arrivalRate l h)
  let bad : Set Ω := {ω | ¬ ∃ δ > 0, ∀ s ∈ Set.Ico (max 0 ((n : ℝ) - δ)) (n : ℝ),
    laneCount net K Y l (n : ℝ) ω = laneCount net K Y l s ω}
  let natEv : Set Ω := {ω | ∀ t : ℝ, ∃ k : ℕ, Y l t ω = (k : ℝ)}
  have hnat_ae : ∀ᵐ ω ∂μ, ω ∈ natEv := hY.ae_natCast_range
  have hzero : μ (bad ∩ natEv) = 0 := by
    refine measure_eq_zero_of_le_pow_half (C := C) fun m ↦ ?_
    set a : ℝ := (n : ℝ) - 1 / (2 ^ m : ℝ)
    have ha_le : a ≤ (n : ℝ) := by
      dsimp [a]; linarith [show (0 : ℝ) < 1 / (2 ^ m : ℝ) by positivity]
    have hsub : bad ∩ natEv ⊆
        {ω | 1 ≤ laneCount net K Y l (n : ℝ) ω - laneCount net K Y l a ω} := by
      intro ω ⟨hbad, hnat⟩
      dsimp [bad] at hbad
      push Not at hbad
      obtain ⟨s, hs, hne⟩ := hbad (1 / (2 ^ m : ℝ)) (by positivity)
      have ha_le_s : a ≤ s := le_trans (le_max_right _ _) hs.1
      have hs_lt : s < (n : ℝ) := hs.2
      have hmono := laneCount_mono net K Y l hY hnn ω
      have hle_sn : laneCount net K Y l s ω ≤ laneCount net K Y l (n : ℝ) ω := hmono hs_lt.le
      have hlt_sn : laneCount net K Y l s ω < laneCount net K Y l (n : ℝ) ω :=
        lt_of_le_of_ne hle_sn (Ne.symm hne)
      obtain ⟨k₁, hk₁⟩ := hnat ((K : ℝ) * fluidCumArrival net l (n : ℝ))
      obtain ⟨k₂, hk₂⟩ := hnat ((K : ℝ) * fluidCumArrival net l s)
      rw [laneCount_apply, laneCount_apply, hk₁, hk₂] at hlt_sn
      have hk_lt : k₂ < k₁ := by exact_mod_cast hlt_sn
      have hge1 : (1 : ℝ) ≤ (k₁ : ℝ) - (k₂ : ℝ) := by
        have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hk_lt
        linarith
      have hle_as : laneCount net K Y l a ω ≤ laneCount net K Y l s ω := hmono ha_le_s
      change 1 ≤ laneCount net K Y l (n : ℝ) ω - laneCount net K Y l a ω
      rw [laneCount_apply, laneCount_apply] at hle_as ⊢
      linarith
    set Δ : Ω → ℝ := fun ω ↦ laneCount net K Y l (n : ℝ) ω - laneCount net K Y l a ω
    set v : ℝ := (K : ℝ) * (fluidCumArrival net l (n : ℝ) - fluidCumArrival net l a)
    have hv0 : 0 ≤ v := mul_nonneg (Nat.cast_nonneg K)
      (sub_nonneg.mpr (fluidCumArrival_mono net l hnn ha_le))
    have hlaw := hasLaw_laneCount_sub net K Y l hY hnn ha_le
    have hΔm : Measurable Δ :=
      (measurable_laneCount net K Y l hY hnn (n : ℝ)).sub
        (measurable_laneCount net K Y l hY hnn a)
    have hS_meas : MeasurableSet {ω | 1 ≤ Δ ω} := measurableSet_Ici.preimage hΔm
    have hintΔ : Integrable Δ μ :=
      (hlaw.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)).integrable
        one_le_two
    have hint_ind : Integrable ({ω | 1 ≤ Δ ω}.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hle_pt : ∀ ω, {ω | 1 ≤ Δ ω}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Δ ω := by
      intro ω
      by_cases h1 : 1 ≤ Δ ω
      · rw [Set.indicator_of_mem h1]; exact h1
      · rw [Set.indicator_of_notMem h1]
        exact sub_nonneg.mpr (laneCount_mono net K Y l hY hnn ω ha_le)
    have hmarkov : μ.real {ω | 1 ≤ Δ ω} ≤ v := by
      have hLHS : ∫ ω, {ω | 1 ≤ Δ ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real {ω | 1 ≤ Δ ω} := by
        rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.integral_const, smul_eq_mul,
          mul_one, Measure.real_def, Measure.restrict_apply_univ]
        rfl
      have hRHS : ∫ ω, Δ ω ∂μ = v := by
        rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw,
          Real.coe_toNNReal v hv0]
      linarith [MeasureTheory.integral_mono hint_ind hintΔ hle_pt]
    have hv_le : v ≤ C / (2 ^ m : ℝ) := by
      have hna : (n : ℝ) - a = 1 / (2 ^ m : ℝ) := by dsimp [a]; ring
      have hsub_le := fluidCumArrival_sub_le net l hnn ha_le
      rw [hna] at hsub_le
      calc
        v ≤ (K : ℝ) * ((∑ h : Fin T, net.arrivalRate l h) * (1 / (2 ^ m : ℝ))) :=
          mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg K)
        _ = C / (2 ^ m : ℝ) := by dsimp [C]; ring
    exact le_trans (MeasureTheory.measureReal_mono hsub) (le_trans hmarkov hv_le)
  have hbad_ae : ∀ᵐ ω ∂μ, ω ∉ bad ∩ natEv := by
    rw [ae_iff]; simpa using hzero
  filter_upwards [hbad_ae, hnat_ae] with ω hnot hnat
  by_contra h
  exact hnot ⟨h, hnat⟩

private lemma ae_no_simul_jump [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (hY : ProbabilityTheory.IsIndepUnitPoissonFamily μ Y)
    (hnn : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    {l₁ l₂ : L} (hne : l₁ ≠ l₂) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
      ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
        laneCount net K Y l₁ t ω = laneCount net K Y l₁ s ω ∨
        laneCount net K Y l₂ t ω = laneCount net K Y l₂ s ω := by
  have hind := (ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY).1
  have hY1 : ProbabilityTheory.IsUnitPoissonProcess μ (Y l₁) :=
    (ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY).2 l₁
  have hY2 : ProbabilityTheory.IsUnitPoissonProcess μ (Y l₂) :=
    (ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY).2 l₂
  have : IsProbabilityMeasure μ := hY1.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact Filter.Eventually.of_forall fun ω t ht ↦ by
      simp only [Nat.cast_zero, Set.mem_Ioc] at ht; linarith
  · let C₁ : ℝ := (K : ℝ) * (∑ h : Fin T, net.arrivalRate l₁ h) * (T : ℝ)
    let C₂ : ℝ := (K : ℝ) * (∑ h : Fin T, net.arrivalRate l₂ h) * (T : ℝ)
    have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg K)
      (Finset.sum_nonneg fun h _ ↦ hnn l₁ h)) (Nat.cast_nonneg T)
    let bad : Set Ω := {ω | ¬ ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
      ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
        laneCount net K Y l₁ t ω = laneCount net K Y l₁ s ω ∨
        laneCount net K Y l₂ t ω = laneCount net K Y l₂ s ω}
    let natEv : Set Ω := {ω | (∀ t : ℝ, ∃ n : ℕ, Y l₁ t ω = (n : ℝ)) ∧
      (∀ t : ℝ, ∃ n : ℕ, Y l₂ t ω = (n : ℝ))}
    have hnat_ae : ∀ᵐ ω ∂μ, ω ∈ natEv :=
      hY1.ae_natCast_range.and hY2.ae_natCast_range
    let step (m : ℕ) : ℝ := (T : ℝ) / (2 ^ m : ℝ)
    let E (m : ℕ) : Set Ω := ⋃ j : Fin (2 ^ m),
      {ω | 1 ≤ laneCount net K Y l₁ (((j.val + 1 : ℕ) : ℝ) * step m) ω -
          laneCount net K Y l₁ ((j.val : ℝ) * step m) ω ∧
        1 ≤ laneCount net K Y l₂ (((j.val + 1 : ℕ) : ℝ) * step m) ω -
          laneCount net K Y l₂ ((j.val : ℝ) * step m) ω}
    have hsub : bad ∩ natEv ⊆ ⋂ m : ℕ, E m := by
      intro ω ⟨hbad, hnat1, hnat2⟩
      rw [Set.mem_iInter]
      intro m
      dsimp [bad] at hbad
      push Not at hbad
      obtain ⟨t, ht, hno⟩ := hbad
      obtain ⟨j, hleft, hright⟩ := exists_dyadic_Ioc hT m ht
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      set a : ℝ := (j.val : ℝ) * step m
      set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * step m
      obtain ⟨s, hs, hne1, hne2⟩ := hno (t - a) (sub_pos.mpr hleft)
      have ha_le_s : a ≤ s := by linarith [le_max_right (0 : ℝ) (t - (t - a)), hs.1]
      have hge1 : ∀ (l : L), ProbabilityTheory.IsUnitPoissonProcess μ (Y l) →
          (∀ h, 0 ≤ net.arrivalRate l h) →
          (∀ u, ∃ k : ℕ, Y l u ω = (k : ℝ)) →
          laneCount net K Y l t ω ≠ laneCount net K Y l s ω →
          1 ≤ laneCount net K Y l b ω - laneCount net K Y l a ω := by
        intro l hYl hnnl hnatl hnel
        have hmono := laneCount_mono net K Y l hYl hnnl ω
        have hlt : laneCount net K Y l s ω < laneCount net K Y l t ω :=
          lt_of_le_of_ne (hmono hs.2.le) (Ne.symm hnel)
        obtain ⟨k₁, hk₁⟩ := hnatl ((K : ℝ) * fluidCumArrival net l t)
        obtain ⟨k₂, hk₂⟩ := hnatl ((K : ℝ) * fluidCumArrival net l s)
        rw [laneCount_apply, laneCount_apply, hk₁, hk₂] at hlt
        have hk_lt : k₂ < k₁ := by exact_mod_cast hlt
        have hdiff : (1 : ℝ) ≤ (k₁ : ℝ) - (k₂ : ℝ) := by
          have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hk_lt
          linarith
        have h1 : laneCount net K Y l a ω ≤ laneCount net K Y l s ω := hmono ha_le_s
        have h2 : laneCount net K Y l t ω ≤ laneCount net K Y l b ω := hmono hright
        rw [laneCount_apply, laneCount_apply] at h1 h2 ⊢
        linarith
      exact ⟨hge1 l₁ hY1 (hnn l₁) hnat1 hne1, hge1 l₂ hY2 (hnn l₂) hnat2 hne2⟩
    have hzero : μ (bad ∩ natEv) = 0 := by
      refine measure_eq_zero_of_le_pow_half (C := C₁ * C₂) fun m ↦ ?_
      have hmono_m : μ.real (bad ∩ natEv) ≤ μ.real (E m) :=
        MeasureTheory.measureReal_mono (hsub.trans (Set.iInter_subset E m))
      have hunion : μ.real (E m) ≤ ∑ j : Fin (2 ^ m),
          μ.real {ω | 1 ≤ laneCount net K Y l₁ (((j.val + 1 : ℕ) : ℝ) * step m) ω -
              laneCount net K Y l₁ ((j.val : ℝ) * step m) ω ∧
            1 ≤ laneCount net K Y l₂ (((j.val + 1 : ℕ) : ℝ) * step m) ω -
              laneCount net K Y l₂ ((j.val : ℝ) * step m) ω} :=
        MeasureTheory.measureReal_iUnion_fintype_le _
      have hterm : ∀ j : Fin (2 ^ m),
          μ.real {ω | 1 ≤ laneCount net K Y l₁ (((j.val + 1 : ℕ) : ℝ) * step m) ω -
              laneCount net K Y l₁ ((j.val : ℝ) * step m) ω ∧
            1 ≤ laneCount net K Y l₂ (((j.val + 1 : ℕ) : ℝ) * step m) ω -
              laneCount net K Y l₂ ((j.val : ℝ) * step m) ω} ≤
            (C₁ / (2 ^ m : ℝ)) * (C₂ / (2 ^ m : ℝ)) := by
        intro j
        set a : ℝ := (j.val : ℝ) * step m
        set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * step m
        have hab : a ≤ b := by
          dsimp [a, b]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
          exact_mod_cast Nat.le_succ j.val
        set Δ₁ : Ω → ℝ := fun ω ↦ laneCount net K Y l₁ b ω - laneCount net K Y l₁ a ω
        set Δ₂ : Ω → ℝ := fun ω ↦ laneCount net K Y l₂ b ω - laneCount net K Y l₂ a ω
        set v₁ : ℝ := (K : ℝ) * (fluidCumArrival net l₁ b - fluidCumArrival net l₁ a)
        set v₂ : ℝ := (K : ℝ) * (fluidCumArrival net l₂ b - fluidCumArrival net l₂ a)
        have hv₁0 : 0 ≤ v₁ := mul_nonneg (Nat.cast_nonneg K)
          (sub_nonneg.mpr (fluidCumArrival_mono net l₁ (hnn l₁) hab))
        have hv₂0 : 0 ≤ v₂ := mul_nonneg (Nat.cast_nonneg K)
          (sub_nonneg.mpr (fluidCumArrival_mono net l₂ (hnn l₂) hab))
        have hlaw₁ := hasLaw_laneCount_sub net K Y l₁ hY1 (hnn l₁) hab
        have hlaw₂ := hasLaw_laneCount_sub net K Y l₂ hY2 (hnn l₂) hab
        have hind12 : IndepFun (fun ω (t : ℝ) ↦ Y l₁ t ω) (fun ω (t : ℝ) ↦ Y l₂ t ω) μ :=
          hind.indepFun hne
        have hindΔ : IndepFun Δ₁ Δ₂ μ := by
          let f₁ : (ℝ → ℝ) → ℝ := fun g ↦
            g ((K : ℝ) * fluidCumArrival net l₁ b) - g ((K : ℝ) * fluidCumArrival net l₁ a)
          let f₂ : (ℝ → ℝ) → ℝ := fun g ↦
            g ((K : ℝ) * fluidCumArrival net l₂ b) - g ((K : ℝ) * fluidCumArrival net l₂ a)
          have hf₁ : Measurable f₁ := (measurable_pi_apply _).sub (measurable_pi_apply _)
          have hf₂ : Measurable f₂ := (measurable_pi_apply _).sub (measurable_pi_apply _)
          have hcomp1 : Δ₁ = f₁ ∘ (fun ω (t : ℝ) ↦ Y l₁ t ω) := by
            ext ω; dsimp [Δ₁, f₁]; rw [laneCount_apply, laneCount_apply]
          have hcomp2 : Δ₂ = f₂ ∘ (fun ω (t : ℝ) ↦ Y l₂ t ω) := by
            ext ω; dsimp [Δ₂, f₂]; rw [laneCount_apply, laneCount_apply]
          rw [hcomp1, hcomp2]
          exact hind12.comp hf₁ hf₂
        have hint₁ : Integrable Δ₁ μ :=
          (hlaw₁.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)).integrable
            one_le_two
        have hint₂ : Integrable Δ₂ μ :=
          (hlaw₂.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)).integrable
            one_le_two
        have hint_prod : Integrable (fun ω ↦ Δ₁ ω * Δ₂ ω) μ :=
          hindΔ.integrable_mul hint₁ hint₂
        have hΔ₁m : Measurable Δ₁ :=
          (measurable_laneCount net K Y l₁ hY1 (hnn l₁) b).sub
            (measurable_laneCount net K Y l₁ hY1 (hnn l₁) a)
        have hΔ₂m : Measurable Δ₂ :=
          (measurable_laneCount net K Y l₂ hY2 (hnn l₂) b).sub
            (measurable_laneCount net K Y l₂ hY2 (hnn l₂) a)
        have hS_meas : MeasurableSet {ω | 1 ≤ Δ₁ ω ∧ 1 ≤ Δ₂ ω} :=
          (measurableSet_Ici.preimage hΔ₁m).inter (measurableSet_Ici.preimage hΔ₂m)
        have hint_ind : Integrable ({ω | 1 ≤ Δ₁ ω ∧ 1 ≤ Δ₂ ω}.indicator (fun _ ↦ (1 : ℝ))) μ :=
          (integrable_const (1 : ℝ)).indicator hS_meas
        have hle_pt : ∀ ω, {ω | 1 ≤ Δ₁ ω ∧ 1 ≤ Δ₂ ω}.indicator (fun _ ↦ (1 : ℝ)) ω ≤
            Δ₁ ω * Δ₂ ω := by
          intro ω
          have h1nn : 0 ≤ Δ₁ ω := sub_nonneg.mpr (laneCount_mono net K Y l₁ hY1 (hnn l₁) ω hab)
          have h2nn : 0 ≤ Δ₂ ω := sub_nonneg.mpr (laneCount_mono net K Y l₂ hY2 (hnn l₂) ω hab)
          by_cases h12 : 1 ≤ Δ₁ ω ∧ 1 ≤ Δ₂ ω
          · rw [Set.indicator_of_mem h12]; nlinarith
          · rw [Set.indicator_of_notMem h12]; exact mul_nonneg h1nn h2nn
        have hLHS : ∫ ω, {ω | 1 ≤ Δ₁ ω ∧ 1 ≤ Δ₂ ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
            μ.real {ω | 1 ≤ Δ₁ ω ∧ 1 ≤ Δ₂ ω} := by
          rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.integral_const, smul_eq_mul,
            mul_one, Measure.real_def, Measure.restrict_apply_univ]
          rfl
        have hRHS : ∫ ω, Δ₁ ω * Δ₂ ω ∂μ = v₁ * v₂ := by
          have hmul := hindΔ.integral_mul_eq_mul_integral hint₁.aestronglyMeasurable
            hint₂.aestronglyMeasurable
          simp only [Pi.mul_apply] at hmul
          rw [hmul,
            TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw₁,
            TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw₂,
            Real.coe_toNNReal v₁ hv₁0, Real.coe_toNNReal v₂ hv₂0]
        have hv₁_le : v₁ ≤ C₁ / (2 ^ m : ℝ) := by
          have hba : b - a = step m := by dsimp [a, b]; push_cast; ring
          have hsub_le := fluidCumArrival_sub_le net l₁ (hnn l₁) hab
          rw [hba] at hsub_le
          calc
            v₁ ≤ (K : ℝ) * ((∑ h : Fin T, net.arrivalRate l₁ h) * step m) :=
              mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg K)
            _ = C₁ / (2 ^ m : ℝ) := by dsimp [C₁, step]; ring
        have hv₂_le : v₂ ≤ C₂ / (2 ^ m : ℝ) := by
          have hba : b - a = step m := by dsimp [a, b]; push_cast; ring
          have hsub_le := fluidCumArrival_sub_le net l₂ (hnn l₂) hab
          rw [hba] at hsub_le
          calc
            v₂ ≤ (K : ℝ) * ((∑ h : Fin T, net.arrivalRate l₂ h) * step m) :=
              mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg K)
            _ = C₂ / (2 ^ m : ℝ) := by dsimp [C₂, step]; ring
        have hmarkov : μ.real {ω | 1 ≤ Δ₁ ω ∧ 1 ≤ Δ₂ ω} ≤ v₁ * v₂ := by
          linarith [MeasureTheory.integral_mono hint_ind hint_prod hle_pt]
        exact le_trans hmarkov (mul_le_mul hv₁_le hv₂_le hv₂0 (div_nonneg hC₁ (by positivity)))
      calc
        μ.real (bad ∩ natEv) ≤ μ.real (E m) := hmono_m
        _ ≤ ∑ j : Fin (2 ^ m), μ.real {ω | 1 ≤
              laneCount net K Y l₁ (((j.val + 1 : ℕ) : ℝ) * step m) ω -
              laneCount net K Y l₁ ((j.val : ℝ) * step m) ω ∧
            1 ≤ laneCount net K Y l₂ (((j.val + 1 : ℕ) : ℝ) * step m) ω -
              laneCount net K Y l₂ ((j.val : ℝ) * step m) ω} := hunion
        _ ≤ ∑ _j : Fin (2 ^ m), (C₁ / (2 ^ m : ℝ)) * (C₂ / (2 ^ m : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (C₁ * C₂) / (2 ^ m : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
            have hpow : (2 ^ m : ℝ) ≠ 0 := by positivity
            field_simp [hpow]
    have hbad_ae : ∀ᵐ ω ∂μ, ω ∉ bad ∩ natEv := by
      rw [ae_iff]; simpa using hzero
    filter_upwards [hbad_ae, hnat_ae] with ω hnot hnat
    by_contra h
    exact hnot ⟨h, hnat⟩

/-- Almost surely, every independent time-changed unit-rate Poisson lane family is simple on
`[0, T]`: zero at `0`, monotone, right-constant, `ℕ`-valued, unit-jump, jump-free at every
integer hour boundary `1, ..., T`, and with no simultaneous jumps across distinct lanes. -/
theorem ae_isSimpleLaneFamily [Finite L] [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (hY : ProbabilityTheory.IsIndepUnitPoissonFamily μ Y)
    (hnn : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    ∀ᵐ ω ∂μ, IsSimpleLaneFamily net K Y ω := by
  have hY' : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l) :=
    (ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY).2
  have hnat : ∀ᵐ ω ∂μ, ∀ l : L, ∀ t : ℝ, ∃ n : ℕ, Y l t ω = (n : ℝ) :=
    ae_all_iff.mpr fun l ↦ (hY' l).ae_natCast_range
  have hjump1 : ∀ᵐ ω ∂μ, ∀ l : L, ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
      ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
        laneCount net K Y l t ω - laneCount net K Y l s ω ≤ 1 :=
    ae_all_iff.mpr fun l ↦ ae_no_jump_ge_two net K Y l (hY' l) (hnn l)
  have hint : ∀ᵐ ω ∂μ, ∀ l : L, ∀ n : Fin T, ∃ δ > 0,
      ∀ s ∈ Set.Ico (max 0 (((n.val + 1 : ℕ) : ℝ) - δ)) ((n.val + 1 : ℕ) : ℝ),
        laneCount net K Y l ((n.val + 1 : ℕ) : ℝ) ω = laneCount net K Y l s ω :=
    ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun n ↦
      ae_no_jump_at_nat net K Y l (hY' l) (hnn l) (n.val + 1)
  have hsimul : ∀ᵐ ω ∂μ, ∀ p : L × L, p.1 ≠ p.2 → ∀ t ∈ Set.Ioc (0 : ℝ) (T : ℝ), ∃ δ > 0,
      ∀ s ∈ Set.Ico (max 0 (t - δ)) t,
        laneCount net K Y p.1 t ω = laneCount net K Y p.1 s ω ∨
        laneCount net K Y p.2 t ω = laneCount net K Y p.2 s ω :=
    ae_all_iff.mpr fun p ↦ by
      by_cases hne : p.1 ≠ p.2
      · filter_upwards [ae_no_simul_jump net K Y hY hnn hne] with ω hω _
        exact hω
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hne
  filter_upwards [hnat, hjump1, hint, hsimul] with ω hnatω hjump1ω hintω hsimulω
  refine ⟨fun l ↦ laneCount_zero_eq net K Y l (hY' l) ω,
    fun l ↦ (laneCount_mono net K Y l (hY' l) (hnn l) ω).monotoneOn _,
    fun l t _ ↦ ?_,
    fun l t _ ↦ by simpa [laneCount_apply] using hnatω l ((K : ℝ) * fluidCumArrival net l t),
    hjump1ω,
    fun l n hn1 hnT ↦ ?_,
    fun l₁ l₂ hne ↦ hsimulω (l₁, l₂) hne⟩
  · obtain ⟨δ, hδ, hconst⟩ := laneCount_right_const net K Y l (hY' l) (hnn l) (hnatω l) t
    exact ⟨δ, hδ, fun s hs ↦ hconst s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩⟩
  · have hlt : n - 1 < T := by omega
    have hEq : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    simpa [hEq] using hintω l ⟨n - 1, hlt⟩

end SimpleLaneFamily

/-! ### Part 2: Canonical Jump-Time `ArrivalStream` Construction -/

section PoissonArrivalStream

variable {M L : Type*} {T : ℕ} {Ω : Type*}

/-- The `(k + 1)`-th jump time (`0`-indexed `k : ℕ`) of `laneCount net K Y l` on `[0, T]`,
defaulting to `T` when fewer than `k + 1` arrivals occur on `[0, T]`. -/
def laneJumpTime (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (l : L) (k : ℕ) (ω : Ω) : ℝ :=
  if ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l (T : ℝ) ω then
    sInf {t ∈ Set.Icc (0 : ℝ) (T : ℝ) | ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l t ω}
  else
    (T : ℝ)

theorem laneJumpTime_def (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (l : L) (k : ℕ) :
    laneJumpTime net K Y l k = fun ω ↦
      if ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l (T : ℝ) ω then
        sInf {t ∈ Set.Icc (0 : ℝ) (T : ℝ) | ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l t ω}
      else
        (T : ℝ) := by
  rfl

@[simp]
theorem laneJumpTime_apply (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (l : L) (k : ℕ) (ω : Ω) :
    laneJumpTime net K Y l k ω =
      if ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l (T : ℝ) ω then
        sInf {t ∈ Set.Icc (0 : ℝ) (T : ℝ) | ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l t ω}
      else
        (T : ℝ) := by
  rfl

private lemma laneJumpTime_mem_Icc (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (l : L) (k : ℕ) (ω : Ω) :
    laneJumpTime net K Y l k ω ∈ Set.Icc (0 : ℝ) (T : ℝ) := by
  rw [laneJumpTime_apply]
  split_ifs with hT
  · set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (T : ℝ) | ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l t ω}
    have hT_mem : (T : ℝ) ∈ S := ⟨⟨Nat.cast_nonneg T, le_rfl⟩, hT⟩
    refine ⟨le_csInf ⟨(T : ℝ), hT_mem⟩ fun t ht ↦ ht.1.1, csInf_le ⟨0, fun t ht ↦ ht.1.1⟩ hT_mem⟩
  · exact ⟨Nat.cast_nonneg T, le_rfl⟩

private lemma laneCount_right_continuous [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) (ω : Ω) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Ico t (t + δ),
      laneCount net K Y l s ω < laneCount net K Y l t ω + ε := by
  let g : ℝ → ℝ := fun s ↦ (K : ℝ) * fluidCumArrival net l s
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦
    mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnn s)
  have hg_mono : Monotone g := fun a b hab ↦
    mul_le_mul_of_nonneg_left (fluidCumArrival_mono net l hnn hab) (Nat.cast_nonneg K)
  have hg_cont : Continuous g := continuous_const.mul (continuous_fluidCumArrival net l)
  let u0 : ℝ≥0 := ⟨g t, hg_nn t⟩
  have hrc := (hY.isCadlag ω).isRightContinuous u0
  have hball := Metric.mem_nhdsWithin_iff.mp (hrc (Metric.ball_mem_nhds _ hε))
  obtain ⟨η, hη, hη_ball⟩ := hball
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := t)) η hη
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hgs_ge : g t ≤ g s := hg_mono hs.1
  rcases eq_or_lt_of_le hgs_ge with hEq | hlt
  · rw [laneCount_apply, laneCount_apply]
    change Y l (g s) ω < Y l (g t) ω + ε
    rw [hEq]; linarith
  · have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    have hgdist := hδ_ball hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgs_ge)] at hgdist
    let u : ℝ≥0 := ⟨g s, hg_nn s⟩
    have hu_dist : dist u u0 < η := by
      rw [NNReal.dist_eq]; change |g s - g t| < η
      rw [abs_of_nonneg (sub_nonneg.mpr hgs_ge)]; linarith
    have hYdist : dist (Y l (g s) ω) (Y l (g t) ω) < ε := hη_ball ⟨hu_dist, hlt⟩
    rw [Real.dist_eq] at hYdist
    rw [laneCount_apply, laneCount_apply]
    change Y l (g s) ω < Y l (g t) ω + ε
    linarith [(abs_lt.mp hYdist).2]

private lemma laneJumpTime_le_iff_of_rc (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (l : L) (k : ℕ) (ω : Ω)
    (hmono : MonotoneOn (fun t ↦ laneCount net K Y l t ω) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hrc : ∀ t ∈ Set.Ico (0 : ℝ) (T : ℝ), ∀ ε > 0, ∃ δ > 0,
      ∀ s ∈ Set.Ico t (min (T : ℝ) (t + δ)),
        laneCount net K Y l s ω < laneCount net K Y l t ω + ε)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ))
    (hT : ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l (T : ℝ) ω) :
    laneJumpTime net K Y l k ω ≤ s ↔ ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l s ω := by
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (T : ℝ) | ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l t ω}
  have hT_mem : (T : ℝ) ∈ S := ⟨⟨Nat.cast_nonneg T, le_rfl⟩, hT⟩
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  have hτ_eq : laneJumpTime net K Y l k ω = sInf S := by
    simp only [laneJumpTime_apply, hT, ↓reduceIte, S]
  rw [hτ_eq]
  constructor
  · intro hle
    set τ : ℝ := sInf S
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨le_csInf ⟨(T : ℝ), hT_mem⟩ fun t ht ↦ ht.1.1, csInf_le hbdd hT_mem⟩
    have hτ_ge : ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l τ ω := by
      rcases eq_or_lt_of_le hτ_mem.2 with hEq | hlt
      · rw [hEq]; exact hT
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ, hδ_lt⟩ := hrc τ ⟨hτ_mem.1, hlt⟩ ε hε
        have hmin_pos : 0 < min ((T : ℝ) - τ) δ := lt_min (sub_pos.mpr hlt) hδ
        obtain ⟨u, huS, hu_lt⟩ := Real.lt_sInf_add_pos ⟨(T : ℝ), hT_mem⟩ hmin_pos
        have hτ_le_u : τ ≤ u := csInf_le hbdd huS
        have hu_lt_min : u < min (T : ℝ) (τ + δ) :=
          lt_min (by linarith [min_le_left ((T : ℝ) - τ) δ])
            (by linarith [min_le_right ((T : ℝ) - τ) δ])
        exact le_trans huS.2 (hδ_lt u ⟨hτ_le_u, hu_lt_min⟩).le
    exact le_trans hτ_ge (hmono hτ_mem hs hle)
  · intro hge
    exact csInf_le hbdd ⟨hs, hge⟩

/-- Each jump time `laneJumpTime net K Y l k` is measurable whenever `Y l` is a unit-rate Poisson
process and lane arrival rates are nonnegative. -/
theorem measurable_laneJumpTime [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L) (k : ℕ)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnn : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    Measurable (laneJumpTime net K Y l k) := by
  refine measurable_of_Iic fun s ↦ ?_
  by_cases hs0 : s < 0
  · have hemp : laneJumpTime net K Y l k ⁻¹' Set.Iic s = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hs0 (laneJumpTime_mem_Icc net K Y l k ω).1
    rw [hemp]; exact MeasurableSet.empty
  · by_cases hsT : (T : ℝ) ≤ s
    · have huniv : laneJumpTime net K Y l k ⁻¹' Set.Iic s = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact le_trans (laneJumpTime_mem_Icc net K Y l k ω).2 hsT
      rw [huniv]; exact MeasurableSet.univ
    · have hs_mem : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨le_of_not_gt hs0, le_of_not_ge hsT⟩
      have hs_lt : s < (T : ℝ) := lt_of_not_ge hsT
      have hEq : laneJumpTime net K Y l k ⁻¹' Set.Iic s =
          {ω | ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l s ω} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
        by_cases hT : ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l (T : ℝ) ω
        · exact laneJumpTime_le_iff_of_rc net K Y l k ω
            ((laneCount_mono net K Y l hY hnn ω).monotoneOn _)
            (fun t _ ε hε ↦ by
              obtain ⟨δ, hδ, hlt⟩ := laneCount_right_continuous net K Y l hY hnn ω t hε
              exact ⟨δ, hδ, fun u hu ↦ hlt u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩⟩)
            hs_mem hT
        · simp only [laneJumpTime_apply, hT, ↓reduceIte]
          constructor
          · intro hle; linarith
          · intro hge
            have hleT := laneCount_mono net K Y l hY hnn ω hs_lt.le
            exact absurd (le_trans hge hleT) hT
      rw [hEq]
      exact measurableSet_Ici.preimage (measurable_laneCount net K Y l hY hnn s)

private lemma laneCount_horizon_nat_eq {net : FluidNetworkData M L T} {K : ℕ}
    {Y : L → ℝ → Ω → ℝ} {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω) (l : L) :
    (Nat.floor (laneCount net K Y l (T : ℝ) ω) : ℝ) = laneCount net K Y l (T : ℝ) ω := by
  obtain ⟨m, hm⟩ := hsimple.2.2.2.1 l (T : ℝ) ⟨Nat.cast_nonneg T, le_rfl⟩
  rw [hm, Nat.floor_natCast]

private lemma laneJumpTime_le_iff_of_simple {net : FluidNetworkData M L T} {K : ℕ}
    {Y : L → ℝ → Ω → ℝ} {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω)
    (l : L) {k : ℕ} (hk : k < Nat.floor (laneCount net K Y l (T : ℝ) ω))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    laneJumpTime net K Y l k ω ≤ s ↔ ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l s ω := by
  have hT : ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l (T : ℝ) ω := by
    rw [← laneCount_horizon_nat_eq hsimple l]
    exact_mod_cast hk
  refine laneJumpTime_le_iff_of_rc net K Y l k ω (hsimple.2.1 l) ?_ hs hT
  intro t ht ε hε
  obtain ⟨δ, hδ, hconst⟩ := hsimple.2.2.1 l t ht
  exact ⟨δ, hδ, fun u hu ↦ by rw [hconst u hu]; linarith⟩

private lemma laneJumpTime_props_of_simple {net : FluidNetworkData M L T} {K : ℕ}
    {Y : L → ℝ → Ω → ℝ} {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω)
    (l : L) {k : ℕ} (hk : k < Nat.floor (laneCount net K Y l (T : ℝ) ω)) :
    let τ := laneJumpTime net K Y l k ω
    0 < τ ∧ τ < (T : ℝ) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ T → τ ≠ (m : ℝ)) ∧
    laneCount net K Y l τ ω = ((k + 1 : ℕ) : ℝ) ∧
    (∀ s ∈ Set.Ico (0 : ℝ) τ, laneCount net K Y l s ω ≤ (k : ℝ)) := by
  dsimp only
  set τ : ℝ := laneJumpTime net K Y l k ω
  have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) (T : ℝ) := laneJumpTime_mem_Icc net K Y l k ω
  have hτ_ge : ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l τ ω :=
    (laneJumpTime_le_iff_of_simple hsimple l hk hτ_Icc).mp le_rfl
  have hτ_pos : 0 < τ := by
    rcases eq_or_lt_of_le hτ_Icc.1 with h0 | hpos
    · rw [← h0, hsimple.1 l] at hτ_ge
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    · exact hpos
  have hleft_le : ∀ s ∈ Set.Ico (0 : ℝ) τ, laneCount net K Y l s ω ≤ (k : ℝ) := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, le_trans hs.2.le hτ_Icc.2⟩
    have hnot : ¬ ((k + 1 : ℕ) : ℝ) ≤ laneCount net K Y l s ω := fun hle ↦
      not_le_of_gt hs.2 ((laneJumpTime_le_iff_of_simple hsimple l hk hs_Icc).mpr hle)
    obtain ⟨m, hm⟩ := hsimple.2.2.2.1 l s hs_Icc
    rw [hm] at hnot ⊢
    have hlt : m < k + 1 := by exact_mod_cast lt_of_not_ge hnot
    exact_mod_cast Nat.lt_succ_iff.mp hlt
  have hnot_int : ∀ m : ℕ, 1 ≤ m → m ≤ T → τ ≠ (m : ℝ) := by
    intro m hm1 hmT hEq
    obtain ⟨δ, hδ, hconst⟩ := hsimple.2.2.2.2.2.1 l m hm1 hmT
    set s : ℝ := max 0 ((m : ℝ) - δ / 2)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hs_mem : s ∈ Set.Ico (max 0 ((m : ℝ) - δ)) (m : ℝ) :=
      ⟨max_le_max_left 0 (by linarith), max_lt hm_pos (by linarith)⟩
    have hs_eq : laneCount net K Y l (m : ℝ) ω = laneCount net K Y l s ω := hconst s hs_mem
    have hs_lt_τ : s ∈ Set.Ico (0 : ℝ) τ := ⟨le_max_left _ _, by rw [hEq]; exact hs_mem.2⟩
    have hle_k := hleft_le s hs_lt_τ
    rw [hEq, hs_eq] at hτ_ge
    push_cast at hτ_ge
    linarith
  have hτ_lt_T : τ < (T : ℝ) := by
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · have hle0 : τ ≤ 0 := by simpa using hτ_Icc.2
      linarith
    · exact lt_of_le_of_ne hτ_Icc.2 (hnot_int T hTpos le_rfl)
  have hτ_eq : laneCount net K Y l τ ω = ((k + 1 : ℕ) : ℝ) := by
    obtain ⟨δ, hδ, hjump⟩ := hsimple.2.2.2.2.1 l τ ⟨hτ_pos, hτ_Icc.2⟩
    set s : ℝ := max 0 (τ - δ / 2)
    have hs_mem : s ∈ Set.Ico (max 0 (τ - δ)) τ :=
      ⟨max_le_max_left 0 (by linarith), max_lt hτ_pos (by linarith)⟩
    have hdiff := hjump s hs_mem
    have hle_k := hleft_le s ⟨le_max_left _ _, hs_mem.2⟩
    have hle_succ : laneCount net K Y l τ ω ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact le_antisymm hle_succ hτ_ge
  exact ⟨hτ_pos, hτ_lt_T, hnot_int, hτ_eq, hleft_le⟩

private lemma laneJumpTime_strictMono_of_simple {net : FluidNetworkData M L T} {K : ℕ}
    {Y : L → ℝ → Ω → ℝ} {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω) (l : L)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < k₂) (hk₂ : k₂ < Nat.floor (laneCount net K Y l (T : ℝ) ω)) :
    laneJumpTime net K Y l k₁ ω < laneJumpTime net K Y l k₂ ω := by
  have hp1 := laneJumpTime_props_of_simple hsimple l (lt_trans hk₁ hk₂)
  have hp2 := laneJumpTime_props_of_simple hsimple l hk₂
  have hτ2_Icc : laneJumpTime net K Y l k₂ ω ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    laneJumpTime_mem_Icc net K Y l k₂ ω
  have hle : laneJumpTime net K Y l k₁ ω ≤ laneJumpTime net K Y l k₂ ω := by
    rw [laneJumpTime_le_iff_of_simple hsimple l (lt_trans hk₁ hk₂) hτ2_Icc, hp2.2.2.2.1]
    exact_mod_cast Nat.succ_le_succ hk₁.le
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  have h1 := hp1.2.2.2.1
  rw [hEq, hp2.2.2.2.1] at h1
  have : k₂ + 1 = k₁ + 1 := by exact_mod_cast h1
  omega

private lemma laneJumpTime_ne_of_ne_lane_of_simple {net : FluidNetworkData M L T} {K : ℕ}
    {Y : L → ℝ → Ω → ℝ} {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω)
    {l₁ l₂ : L} (hne : l₁ ≠ l₂) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < Nat.floor (laneCount net K Y l₁ (T : ℝ) ω))
    (hk₂ : k₂ < Nat.floor (laneCount net K Y l₂ (T : ℝ) ω)) :
    laneJumpTime net K Y l₁ k₁ ω ≠ laneJumpTime net K Y l₂ k₂ ω := by
  intro hEq
  have hp1 := laneJumpTime_props_of_simple hsimple l₁ hk₁
  have hp2 := laneJumpTime_props_of_simple hsimple l₂ hk₂
  set t : ℝ := laneJumpTime net K Y l₁ k₁ ω
  obtain ⟨δ, hδ, hno⟩ := hsimple.2.2.2.2.2.2 l₁ l₂ hne t ⟨hp1.1, hp1.2.1.le⟩
  set s : ℝ := max 0 (t - δ / 2)
  have hs_mem : s ∈ Set.Ico (max 0 (t - δ)) t :=
    ⟨max_le_max_left 0 (by linarith), max_lt hp1.1 (by linarith)⟩
  rcases hno s hs_mem with h1 | h2
  · have hle1 := hp1.2.2.2.2 s ⟨le_max_left _ _, hs_mem.2⟩
    have hval1 := hp1.2.2.2.1
    push_cast at hval1; linarith
  · have hle2 := hp2.2.2.2.2 s ⟨le_max_left _ _, hEq ▸ hs_mem.2⟩
    have hval2 := hp2.2.2.2.1
    rw [← hEq] at hval2
    push_cast at hval2; linarith

private lemma card_laneJumpTime_le_eq_of_simple {net : FluidNetworkData M L T} {K : ℕ}
    {Y : L → ℝ → Ω → ℝ} {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω)
    (l : L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    ((Finset.univ.filter fun k : Fin (Nat.floor (laneCount net K Y l (T : ℝ) ω)) ↦
      laneJumpTime net K Y l k.val ω ≤ t).card : ℝ) = laneCount net K Y l t ω := by
  obtain ⟨m, hm⟩ := hsimple.2.2.2.1 l t ht
  set n : ℕ := Nat.floor (laneCount net K Y l (T : ℝ) ω)
  have hm_le : m ≤ n := by
    have hle := hsimple.2.1 l ht ⟨Nat.cast_nonneg T, le_rfl⟩ ht.2
    dsimp only at hle
    rw [hm, ← laneCount_horizon_nat_eq hsimple l] at hle
    exact_mod_cast hle
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ laneJumpTime net K Y l k.val ω ≤ t) =
      Finset.univ.filter fun k : Fin n ↦ k.val < m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [laneJumpTime_le_iff_of_simple hsimple l k.isLt ht, hm]
    constructor
    · intro h; have : k.val + 1 ≤ m := by exact_mod_cast h
      omega
    · intro h; exact_mod_cast (show k.val + 1 ≤ m by omega)
  rw [hfilt, hm]
  have hcard : (Finset.univ.filter fun k : Fin n ↦ k.val < m).card = m := by
    have hbij : (Finset.univ.filter fun k : Fin n ↦ k.val < m).card =
        (Finset.univ : Finset (Fin m)).card :=
      Finset.card_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    rw [hbij]; simp
  exact_mod_cast hcard

/-- The trivial empty arrival stream with `N = 0` arrivals. -/
def emptyArrivalStream : ArrivalStream M L T 0 where
  time := Fin.elim0
  strictMono_time := fun i ↦ Fin.elim0 i
  time_mem := fun i ↦ Fin.elim0 i
  lane := Fin.elim0
  hour := Fin.elim0
  hour_le_time := fun i ↦ Fin.elim0 i
  time_lt_hour_succ := fun i ↦ Fin.elim0 i
  reward := Fin.elim0

private lemma laneJumpTime_injective_of_simple {net : FluidNetworkData M L T} {K : ℕ}
    {Y : L → ℝ → Ω → ℝ} {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω) :
    Function.Injective (fun p : Σ l : L, Fin (Nat.floor (laneCount net K Y l (T : ℝ) ω)) ↦
      laneJumpTime net K Y p.1 p.2.val ω) := by
  intro p q hEq
  by_cases hl : p.1 = q.1
  · rcases p with ⟨lp, kp⟩; rcases q with ⟨lq, kq⟩
    dsimp only at hl; subst hl
    have hk : kp.val = kq.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact absurd hEq (ne_of_lt (laneJumpTime_strictMono_of_simple hsimple lp h1 kq.isLt))
      · exact absurd hEq.symm (ne_of_lt (laneJumpTime_strictMono_of_simple hsimple lp h2 kp.isLt))
    exact congrArg (Sigma.mk lp) (Fin.ext hk)
  · exact absurd hEq (laneJumpTime_ne_of_ne_lane_of_simple hsimple hl p.2.isLt q.2.isLt)

/-- Canonical sorted-jump bijection `Fin N ≃ Σ l : L, Fin (n l)` on a simple lane family,
together with strict monotonicity of the induced jump times. -/
private def simpleJumpEquiv [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (ω : Ω)
    (hsimple : IsSimpleLaneFamily net K Y ω) :
    Fin (∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω)) ≃
      Σ l : L, Fin (Nat.floor (laneCount net K Y l (T : ℝ) ω)) := by
  classical
  let n : L → ℕ := fun l ↦ Nat.floor (laneCount net K Y l (T : ℝ) ω)
  let τ : (Σ l : L, Fin (n l)) → ℝ := fun p ↦ laneJumpTime net K Y p.1 p.2.val ω
  have hτ_inj : Function.Injective τ := laneJumpTime_injective_of_simple hsimple
  let S : Finset ℝ := Finset.univ.image τ
  have hcard : S.card = ∑ l : L, n l := by
    rw [Finset.card_image_of_injective _ hτ_inj, Finset.card_univ, Fintype.card_sigma]
    simp
  let eτ : (Σ l : L, Fin (n l)) ≃ S :=
    Equiv.ofBijective (fun p ↦ ⟨τ p, Finset.mem_image_of_mem τ (Finset.mem_univ p)⟩)
      ⟨fun p q h ↦ hτ_inj (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ by rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩⟩
  exact (S.orderIsoOfFin hcard).toEquiv.trans eτ.symm

private lemma simpleJumpEquiv_strictMono [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (ω : Ω)
    (hsimple : IsSimpleLaneFamily net K Y ω) :
    StrictMono fun i ↦
      laneJumpTime net K Y (simpleJumpEquiv net K Y ω hsimple i).1
        (simpleJumpEquiv net K Y ω hsimple i).2.val ω := by
  classical
  let n : L → ℕ := fun l ↦ Nat.floor (laneCount net K Y l (T : ℝ) ω)
  let τ : (Σ l : L, Fin (n l)) → ℝ := fun p ↦ laneJumpTime net K Y p.1 p.2.val ω
  have hτ_inj : Function.Injective τ := laneJumpTime_injective_of_simple hsimple
  let S : Finset ℝ := Finset.univ.image τ
  have hcard : S.card = ∑ l : L, n l := by
    rw [Finset.card_image_of_injective _ hτ_inj, Finset.card_univ, Fintype.card_sigma]; simp
  let eτ : (Σ l : L, Fin (n l)) ≃ S :=
    Equiv.ofBijective (fun p ↦ ⟨τ p, Finset.mem_image_of_mem τ (Finset.mem_univ p)⟩)
      ⟨fun p q h ↦ hτ_inj (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ by rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩⟩
  intro i j hij
  have hval : ∀ k : Fin (∑ l : L, n l),
      τ (simpleJumpEquiv net K Y ω hsimple k) = (S.orderIsoOfFin hcard k).val := fun k ↦
    congrArg Subtype.val (eτ.apply_symm_apply (S.orderIsoOfFin hcard k))
  change τ (simpleJumpEquiv net K Y ω hsimple i) < τ (simpleJumpEquiv net K Y ω hsimple j)
  rw [hval i, hval j]
  exact (S.orderIsoOfFin hcard).strictMono hij

private def simpleArrivalStream [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) (ω : Ω) (hsimple : IsSimpleLaneFamily net K Y ω) :
    ArrivalStream M L T (∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω)) :=
  let e := simpleJumpEquiv net K Y ω hsimple
  let timeFn : Fin (∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω)) → ℝ :=
    fun i ↦ laneJumpTime net K Y (e i).1 (e i).2.val ω
  let hourFn : Fin (∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω)) → Fin T := fun i ↦
    ⟨Nat.floor (timeFn i), by
      have hp := laneJumpTime_props_of_simple hsimple (e i).1 (e i).2.isLt
      exact (Nat.floor_lt hp.1.le).mpr hp.2.1⟩
  { time := timeFn
    strictMono_time := simpleJumpEquiv_strictMono net K Y ω hsimple
    time_mem := fun i ↦ by
      have hp := laneJumpTime_props_of_simple hsimple (e i).1 (e i).2.isLt
      exact ⟨hp.1.le, hp.2.1⟩
    lane := fun i ↦ (e i).1
    hour := hourFn
    hour_le_time := fun i ↦ by
      have hp := laneJumpTime_props_of_simple hsimple (e i).1 (e i).2.isLt
      exact Nat.floor_le hp.1.le
    time_lt_hour_succ := fun i ↦ Nat.lt_floor_add_one (timeFn i)
    reward := fun i ↦ cellReward (e i).1 (hourFn i) }

private lemma simpleArrivalStream_lane [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) (ω : Ω) (hsimple : IsSimpleLaneFamily net K Y ω)
    (i : Fin (∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω))) :
    (simpleArrivalStream net K Y cellReward ω hsimple).lane i =
      (simpleJumpEquiv net K Y ω hsimple i).1 :=
  rfl

private lemma simpleArrivalStream_time [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) (ω : Ω) (hsimple : IsSimpleLaneFamily net K Y ω)
    (i : Fin (∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω))) :
    (simpleArrivalStream net K Y cellReward ω hsimple).time i =
      laneJumpTime net K Y (simpleJumpEquiv net K Y ω hsimple i).1
        (simpleJumpEquiv net K Y ω hsimple i).2.val ω :=
  rfl

/-- Canonical jump-time `ArrivalStream` built from the simple-path jump timestamps of
`laneCount net K Y`, returning the empty stream `⟨0, emptyArrivalStream⟩` outside
`IsSimpleLaneFamily net K Y`. -/
def poissonArrivalStream [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) (ω : Ω) : Σ N : ℕ, ArrivalStream M L T N := by
  classical
  exact if hsimple : IsSimpleLaneFamily net K Y ω then
    ⟨∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω),
      simpleArrivalStream net K Y cellReward ω hsimple⟩
  else
    ⟨0, emptyArrivalStream⟩

private lemma poissonArrivalStream_eq_of_simple [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω) :
    poissonArrivalStream net K Y cellReward ω =
      ⟨∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω),
        simpleArrivalStream net K Y cellReward ω hsimple⟩ := by
  classical
  simp only [poissonArrivalStream, hsimple, ↓reduceDIte]

/-- On `IsSimpleLaneFamily net K Y ω`, the total number of arrivals in `poissonArrivalStream`
equals `∑ l, ⌊laneCount net K Y l T ω⌋₊`. -/
theorem poissonArrivalStream_length_eq_of_simple [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω) :
    (poissonArrivalStream net K Y cellReward ω).1 =
      ∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω) := by
  rw [poissonArrivalStream_eq_of_simple net K Y cellReward hsimple]

/-- On `IsSimpleLaneFamily net K Y ω`, there is a bijection between the arrival indices of
`poissonArrivalStream` and the per-lane jump indices `Σ l : L, Fin ⌊laneCount net K Y l T ω⌋₊`
preserving lane and jump timestamp. -/
theorem poissonArrivalStream_jump_bij_of_simple [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω) :
    ∃ e : Fin (poissonArrivalStream net K Y cellReward ω).1 ≃
        Σ l : L, Fin (Nat.floor (laneCount net K Y l (T : ℝ) ω)),
      ∀ i, (poissonArrivalStream net K Y cellReward ω).2.lane i = (e i).1 ∧
        (poissonArrivalStream net K Y cellReward ω).2.time i =
          laneJumpTime net K Y (e i).1 (e i).2.val ω := by
  generalize hps : poissonArrivalStream net K Y cellReward ω = ps
  rw [poissonArrivalStream_eq_of_simple net K Y cellReward hsimple] at hps
  subst hps
  exact ⟨simpleJumpEquiv net K Y ω hsimple, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Every arrival in `poissonArrivalStream` carries the deterministic cell reward
`cellReward (stream.lane i) (stream.hour i)`. -/
theorem poissonArrivalStream_reward_eq [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) (ω : Ω)
    (i : Fin (poissonArrivalStream net K Y cellReward ω).1) :
    (poissonArrivalStream net K Y cellReward ω).2.reward i =
      cellReward ((poissonArrivalStream net K Y cellReward ω).2.lane i)
        ((poissonArrivalStream net K Y cellReward ω).2.hour i) := by
  by_cases hsimple : IsSimpleLaneFamily net K Y ω
  · generalize hps : poissonArrivalStream net K Y cellReward ω = ps at i ⊢
    rw [poissonArrivalStream_eq_of_simple net K Y cellReward hsimple] at hps
    subst hps
    rfl
  · generalize hps : poissonArrivalStream net K Y cellReward ω = ps at i ⊢
    have hneq : poissonArrivalStream net K Y cellReward ω = ⟨0, emptyArrivalStream⟩ := by
      classical
      simp only [poissonArrivalStream, hsimple, ↓reduceDIte]
    rw [hneq] at hps
    subst hps
    exact Fin.elim0 i

/-- On `IsSimpleLaneFamily net K Y ω`, the counting process of `poissonArrivalStream` agrees
identically with `laneCount net K Y` on `[0, T]` across all lanes. -/
theorem streamLaneArrivals_poissonArrivalStream_of_simple [Fintype L] [DecidableEq L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω)
    (l : L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    streamLaneArrivals (poissonArrivalStream net K Y cellReward ω).2 l t =
      laneCount net K Y l t ω := by
  classical
  rw [poissonArrivalStream_eq_of_simple net K Y cellReward hsimple, streamLaneArrivals_def]
  set n : L → ℕ := fun l' ↦ Nat.floor (laneCount net K Y l' (T : ℝ) ω)
  let e := simpleJumpEquiv net K Y ω hsimple
  have hcard :
      (Finset.univ.filter fun k : Fin (n l) ↦ laneJumpTime net K Y l k.val ω ≤ t).card =
      (Finset.univ.filter fun i : Fin (∑ l' : L, n l') ↦
        (simpleArrivalStream net K Y cellReward ω hsimple).lane i = l ∧
        (simpleArrivalStream net K Y cellReward ω hsimple).time i ≤ t).card := by
    refine Finset.card_bij (fun k _ ↦ e.symm ⟨l, k⟩) (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ hEq ↦ ?_) (fun i hi ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [simpleArrivalStream_lane]; exact congrArg Sigma.fst (e.apply_symm_apply ⟨l, k⟩)
      · rw [simpleArrivalStream_time]
        change laneJumpTime net K Y (e (e.symm ⟨l, k⟩)).1 (e (e.symm ⟨l, k⟩)).2.val ω ≤ t
        rw [e.apply_symm_apply]
        exact (Finset.mem_filter.mp hk).2
    · have hsig : (⟨l, k₁⟩ : Σ l' : L, Fin (n l')) = ⟨l, k₂⟩ := e.symm.injective hEq
      exact eq_of_heq (Sigma.mk.inj hsig).2
    · rcases Finset.mem_filter.mp hi with ⟨_, hl, hle⟩
      rw [simpleArrivalStream_lane] at hl
      rw [simpleArrivalStream_time] at hle
      change (e i).1 = l at hl
      change laneJumpTime net K Y (e i).1 (e i).2.val ω ≤ t at hle
      cases hpi : e i with
      | mk lp kp =>
        rw [hpi] at hl hle
        dsimp only at hl hle
        subst hl
        refine ⟨kp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, ?_⟩
        exact e.injective (by rw [e.apply_symm_apply, hpi])
  change ((Finset.univ.filter fun i : Fin (∑ l' : L, n l') ↦
      (simpleArrivalStream net K Y cellReward ω hsimple).lane i = l ∧
      (simpleArrivalStream net K Y cellReward ω hsimple).time i ≤ t).card : ℝ) =
    laneCount net K Y l t ω
  rw [← hcard]
  exact card_laneJumpTime_le_eq_of_simple hsimple l ht

/-- Almost surely, the counting process of `poissonArrivalStream` agrees identically with
`laneCount net K Y` for every lane `l` and every time `t ∈ [0, T]`. -/
theorem ae_streamLaneArrivals_poissonArrivalStream [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ)
    (hY : ProbabilityTheory.IsIndepUnitPoissonFamily μ Y)
    (hnn : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    ∀ᵐ ω ∂μ, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (poissonArrivalStream net K Y cellReward ω).2 l t =
        laneCount net K Y l t ω := by
  filter_upwards [ae_isSimpleLaneFamily net K Y hY hnn] with ω hsimple l t ht
  exact streamLaneArrivals_poissonArrivalStream_of_simple net K Y cellReward hsimple l ht

/-- On `IsSimpleLaneFamily net K Y ω`, the number of arrivals in `poissonArrivalStream` falling
in cell `(l, h)` equals `cellArrivalCount net K Y l h ω`. -/
theorem cellCard_poissonArrivalStream_of_simple [Fintype L] [DecidableEq L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω)
    (l : L) (h : Fin T) :
    ((Finset.univ.filter fun i : Fin (poissonArrivalStream net K Y cellReward ω).1 ↦
        (poissonArrivalStream net K Y cellReward ω).2.lane i = l ∧
        (poissonArrivalStream net K Y cellReward ω).2.hour i = h).card : ℝ) =
      cellArrivalCount net K Y l h ω := by
  classical
  have hstream := poissonArrivalStream_eq_of_simple net K Y cellReward hsimple
  set s := simpleArrivalStream net K Y cellReward ω hsimple
  set A := Finset.univ.filter fun i ↦ s.lane i = l ∧ s.time i ≤ (h.val : ℝ)
  set B := Finset.univ.filter fun i ↦ s.lane i = l ∧ s.hour i = h
  set C := Finset.univ.filter fun i ↦ s.lane i = l ∧ s.time i ≤ ((h.val + 1 : ℕ) : ℝ)
  have hno_int : ∀ i, s.time i ≠ ((h.val + 1 : ℕ) : ℝ) ∧ (h.val : ℝ) ≠ s.time i := by
    intro i
    have hp := laneJumpTime_props_of_simple hsimple
      (simpleJumpEquiv net K Y ω hsimple i).1 (simpleJumpEquiv net K Y ω hsimple i).2.isLt
    refine ⟨hp.2.2.1 (h.val + 1) (Nat.succ_pos _) h.isLt, ?_⟩
    rcases Nat.eq_zero_or_pos h.val with h0 | hpos
    · rw [h0, Nat.cast_zero]; exact ne_of_lt hp.1
    · exact (hp.2.2.1 h.val hpos h.isLt.le).symm
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hle := (Finset.mem_filter.mp hiA).2.2
    have hhr := (arrivalStream_hour_eq_iff s i h).mp (Finset.mem_filter.mp hiB).2.2
    exact (hno_int i).2 (le_antisymm hhr.1 hle)
  have hunion : A ∪ B = C := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C,
      arrivalStream_hour_eq_iff]
    constructor
    · rintro (⟨hl, hle⟩ | ⟨hl, _, hlt⟩)
      · exact ⟨hl, le_trans hle (by push_cast; linarith)⟩
      · exact ⟨hl, by push_cast; exact hlt.le⟩
    · rintro ⟨hl, hle⟩
      by_cases hlt : s.time i ≤ (h.val : ℝ)
      · exact Or.inl ⟨hl, hlt⟩
      · refine Or.inr ⟨hl, le_of_not_ge hlt, ?_⟩
        have hlt1 : s.time i < ((h.val + 1 : ℕ) : ℝ) := lt_of_le_of_ne hle (hno_int i).1
        simpa using hlt1
  have hcard : (B.card : ℝ) = (C.card : ℝ) - (A.card : ℝ) := by
    have hsum : (A.card : ℝ) + (B.card : ℝ) = (C.card : ℝ) := by
      exact_mod_cast
        (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    linarith
  have hC : (C.card : ℝ) = laneCount net K Y l ((h.val + 1 : ℕ) : ℝ) ω := by
    have hmem : ((h.val + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast h.isLt⟩
    have := streamLaneArrivals_poissonArrivalStream_of_simple net K Y cellReward hsimple l hmem
    rw [hstream, streamLaneArrivals_def] at this
    exact this
  have hA : (A.card : ℝ) = laneCount net K Y l (h.val : ℝ) ω := by
    have hmem : (h.val : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast h.isLt.le⟩
    have := streamLaneArrivals_poissonArrivalStream_of_simple net K Y cellReward hsimple l hmem
    rw [hstream, streamLaneArrivals_def] at this
    exact this
  rw [hstream, cellArrivalCount_apply]
  change (B.card : ℝ) = _
  rw [hcard, hC, hA]

end PoissonArrivalStream

end Papers.arxiv_2607_16891

end
