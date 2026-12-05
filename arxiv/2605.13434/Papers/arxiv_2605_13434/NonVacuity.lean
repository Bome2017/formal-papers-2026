module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mahran, Artavazd Maranjyan, Peter
   Richtárik, "Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System
   Heterogeneity", arXiv:2605.13434 (v1), https://arxiv.org/abs/2605.13434. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2605_13434.Convergence
public import Papers.arxiv_2605_13434.HeterogeneityAndBaselines

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Homogeneous Computation Coincidence, Objective Inconsistency, and Joint Non-Vacuity

This module formalizes two complementary parts of Mahran–Maranjyan–Richtárik
(`arXiv:2605.13434v1`):

1. **Homogeneous computation times & linear-independence characterization** (Sections 5 & 8.2):
   when all workers share the same computation time `τ_i = c > 0`, `Rescaled ASGD`, `Vanilla ASGD`,
   and `Delay-Adaptive ASGD` coincide (`uniformTimes_coincidence`); conversely, under linearly
   independent local objectives, `freqWeightedObj` (`Vanilla ASGD`) and `delayAdaptiveWeights`
   (`Delay-Adaptive ASGD`) coincide with `uniformObj` if and only if all `τ_i` are equal
   (`freqWeightedObj_eq_uniformObj_iff_of_linearIndependent`,
   `delayAdaptiveObj_eq_uniformObj_iff_of_linearIndependent`).
2. **Concrete 2D joint stochastic witness**: non-degenerate instantiation on
   `EuclideanSpace ℝ (Fin 2)` with heterogeneous times `τ = ![1, 2]`, heterogeneous smoothness
   constants `L₀ = 1 ≠ 2 = L₁`, strict global/local smoothness separations
   `L = 3/2 < 2 = L_max` and `L̃ = 4/3 < 2 = L_max`, genuinely noisy Rademacher stochastic
   gradients (`σ = 1 > 0`) under `ProbabilityTheory.bernoulliHomMeasure ℕ (1 / 2)`, strictly
   positive heterogeneity parameters (`ζ = 3, ρ = 3`), and strictly positive optimality gaps,
   simultaneously satisfying every hypothesis of Theorems 1–3 and Corollaries 1–2.

## Main declarations

* `Papers.arxiv_2605_13434.uniformTimes_coincidence`: coincidence of `Rescaled ASGD`,
  `Vanilla ASGD`, and `Delay-Adaptive ASGD` when `∀ i, τ i = c > 0`.
* `Papers.arxiv_2605_13434.freqWeightedObj_eq_uniformObj_iff_of_linearIndependent`:
  objective-consistency equivalence for `Vanilla ASGD` under linearly independent `{F_i}`.
* `Papers.arxiv_2605_13434.delayAdaptiveObj_eq_uniformObj_iff_of_linearIndependent`:
  objective-consistency equivalence for `Delay-Adaptive ASGD` under linearly independent `{F_i}`.
* `Papers.arxiv_2605_13434.witness_convergence_hypotheses_satisfied`,
  `Papers.arxiv_2605_13434.witness_time_complexity_hypotheses_satisfied`: joint non-vacuity
  witnesses for `rasgd_convergence_bound`, `vasgd_convergence_bound`, `weighted_convergence_bound`,
  `rasgd_time_complexity`, and `vasgd_time_complexity`.

## Source correspondence

Compiled source `arxiv_asgd.tex` (`arXiv:2605.13434v1`):

* Section 5, L589–632: objective inconsistency for `Vanilla ASGD`.
* Section 8.2, L1636–1642: coincidence of `Delay-Adaptive`,
  `Rescaled`, and `Vanilla ASGD` under uniform `τ_i = τ_A` and necessity under linear independence.

## Formalization Notes

Notice `delayAdaptiveObj_eq_uniformObj_iff_of_linearIndependent` holds without relying on the
erroneous constant-delay claim `\label{eq:delta-i}` (L1643–1654); see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2605_13434

/-! ### Homogeneous Computation Times and Linear-Independence Characterization -/

section HomogeneousAndLinearIndependence

/-- Equal positive computation times `∀ i, τ i = c` satisfy `IsHarmonicPeriods`. -/
theorem uniformTimes_isHarmonicPeriods {n : ℕ} {τ : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hτ : ∀ i, τ i = c) : IsHarmonicPeriods τ := by
  rw [isHarmonicPeriods_iff]
  refine ⟨fun i ↦ by rw [hτ i]; exact hc, fun i j ↦ Or.inl ⟨1, Nat.one_pos, ?_⟩⟩
  rw [hτ i, hτ j, Nat.cast_one, one_mul]

/-- Summary of means, counts, and frequency weights when all worker times equal `c > 0`. -/
theorem uniformTimes_means {n : ℕ} [NeZero n] {τ : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hτ : ∀ i, τ i = c) :
    maxTime τ = c ∧ minTime τ = c ∧ arithMeanTime τ = c ∧ harmonicMeanTime τ = c ∧
      delayAdaptiveMeanTime τ = c ∧ (∀ i, workerCount τ i = 1) ∧ cycleLen τ = n ∧
      ∀ i, freqWeights τ i = (n : ℝ)⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmax : maxTime τ = c := by
    rw [maxTime_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hτ i).le) ?_
    rw [← hτ 0]
    exact Finset.le_sup' τ (Finset.mem_univ (0 : Fin n))
  have hmin : minTime τ = c := by
    rw [minTime_def]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ (hτ i).ge)
    rw [← hτ 0]
    exact Finset.inf'_le τ (Finset.mem_univ (0 : Fin n))
  have hA : arithMeanTime τ = c := by
    rw [arithMeanTime_def]
    simp_rw [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hH : harmonicMeanTime τ = c := by
    rw [harmonicMeanTime_def]
    simp_rw [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hc.ne']
  have hDA : delayAdaptiveMeanTime τ = c := delayAdaptiveMeanTime_eq_of_const hc hτ
  have hwc : ∀ i, workerCount τ i = 1 := fun i ↦ by
    rw [workerCount_def, hmax, hτ i, div_self hc.ne', Nat.floor_one]
  have hK : cycleLen τ = n := by
    rw [cycleLen_def]
    simp [hwc]
  have hw : ∀ i, freqWeights τ i = (n : ℝ)⁻¹ := fun i ↦ by
    rw [freqWeights_apply]
    simp_rw [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hc.ne']
  exact ⟨hmax, hmin, hA, hH, hDA, hwc, hK, hw⟩

private lemma uniformTimes_stepsizes {n : ℕ} [NeZero n] {τ : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hτ : ∀ i, τ i = c) {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched)
    (γ : ℝ) :
    let hτ' := uniformTimes_isHarmonicPeriods hc hτ
    let hK := cycleLen_pos hτ'
    rescaledStepsize τ γ = vanillaStepsize (cycleLen τ) (γ * c) ∧
      (∀ k : Fin (cycleLen τ), steadyDelay hK sched k = n - 1) ∧
      (∀ i : Fin n,
        delayAdaptiveGamma hK sched γ i = vanillaStepsize (cycleLen τ) γ i ∧
          delayAdaptiveGamma hK sched γ i = rescaledStepsize τ (γ / c) i) := by
  intro hτ' hK
  obtain ⟨hmax, _, _, hH, _, hwc, hK_eq, _⟩ := uniformTimes_means hc hτ
  have hsteps : rescaledStepsize τ γ = vanillaStepsize (cycleLen τ) (γ * c) := by
    ext i
    rw [rescaledStepsize_apply, vanillaStepsize_apply, hτ i, hH, hmax, hK_eq]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [hn_ne, hc.ne']
  have hcard1 : ∀ i : Fin n, (Finset.univ.filter fun k : Fin (cycleLen τ) ↦ sched k = i).card =
      1 := fun i ↦ (isCyclicSchedule_iff.mp hsched i).trans (hwc i)
  have hinj : Function.Injective sched := by
    intro k₁ k₂ heq
    have hle : (Finset.univ.filter fun k : Fin (cycleLen τ) ↦ sched k = sched k₁).card ≤ 1 :=
      (hcard1 (sched k₁)).le
    exact Finset.card_le_one.mp hle _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
  have hdel : ∀ k : Fin (cycleLen τ), steadyDelay hK sched k = n - 1 := by
    intro k
    have hsum := sum_one_add_steadyDelay_eq_cycleLen hτ' hsched (sched k)
    have hfilt : (Finset.univ.filter fun k' : Fin (cycleLen τ) ↦ sched k' = sched k) = {k} := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
    rw [hfilt, Finset.sum_singleton] at hsum
    have hnat : 1 + steadyDelay hK sched k = cycleLen τ := by exact_mod_cast hsum
    have hn_eq : 1 + steadyDelay hK sched k = n := hnat.trans hK_eq
    omega
  have hDA : ∀ i : Fin n,
      delayAdaptiveGamma hK sched γ i = vanillaStepsize (cycleLen τ) γ i ∧
        delayAdaptiveGamma hK sched γ i = rescaledStepsize τ (γ / c) i := by
    intro i
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (hcard1 i)
    have hmem : ∀ k, sched k = i ↔ k = k₀ := fun k ↦ by
      simpa using (Finset.ext_iff.mp hk₀ k : _)
    have hda_eq : delayAdaptiveGamma hK sched γ i = γ / (n : ℝ) := by
      rw [delayAdaptiveGamma_def]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hother : ∑ k ∈ Finset.univ.erase k₀,
          (if sched k = i then γ / (1 + (steadyDelay hK sched k : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [(hmem k).not.mpr (Finset.mem_erase.mp hk).1]
      rw [hother, add_zero]
      simp only [(hmem k₀).mpr rfl, ↓reduceIte, hdel k₀]
      have hn_pos : 1 ≤ n := NeZero.pos n
      rw [show (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) by
        rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hn_pos]]
    have hvan : vanillaStepsize (cycleLen τ) γ i = γ / (n : ℝ) := by
      rw [vanillaStepsize_apply, hK_eq]
    have hres : rescaledStepsize τ (γ / c) i = γ / (n : ℝ) := by
      rw [rescaledStepsize_apply, hτ i, hH, hmax]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      field_simp [hn_ne, hc.ne']
    exact ⟨hda_eq.trans hvan.symm, hda_eq.trans hres.symm⟩
  exact ⟨hsteps, hdel, hDA⟩

/-- Under homogeneous computation times `∀ i, τ i = c > 0`, `Rescaled ASGD`, `Vanilla ASGD`, and
`Delay-Adaptive ASGD` share the same stepsizes, constant steady-state delay `n - 1`, and equal-
weighted global objective `uniformObj n F_loc`. -/
theorem uniformTimes_coincidence {n : ℕ} [NeZero n] {τ : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hτ : ∀ i, τ i = c) {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched)
    (γ : ℝ) :
    let hτ' := uniformTimes_isHarmonicPeriods hc hτ
    let hK := cycleLen_pos hτ'
    (∀ {E : Type*} (F_loc : Fin n → E → ℝ), freqWeightedObj τ F_loc = uniformObj n F_loc) ∧
      rescaledStepsize τ γ = vanillaStepsize (cycleLen τ) (γ * c) ∧
      (∀ k : Fin (cycleLen τ), steadyDelay hK sched k = n - 1) ∧
      (∀ i : Fin n,
        delayAdaptiveGamma hK sched γ i = vanillaStepsize (cycleLen τ) γ i ∧
          delayAdaptiveGamma hK sched γ i = rescaledStepsize τ (γ / c) i) := by
  intro hτ' hK
  obtain ⟨_, _, _, _, _, _, _, hw⟩ := uniformTimes_means hc hτ
  obtain ⟨hsteps, hdel, hDA⟩ := uniformTimes_stepsizes hc hτ hsched γ
  refine ⟨fun {E} F_loc ↦ ?_, hsteps, hdel, hDA⟩
  rw [freqWeightedObj_def, uniformObj_def]
  congr 1
  exact funext hw

/-- When local objectives `{F_i}` are linearly independent over `ℝ`, a weighted objective equals
`uniformObj n F_loc` if and only if all weights equal `1 / n`. -/
theorem weightedObj_eq_uniformObj_iff_of_linearIndependent {n : ℕ} {E : Type*} {w : Fin n → ℝ}
    {F_loc : Fin n → E → ℝ} (hlin : LinearIndependent ℝ F_loc) :
    weightedObj w F_loc = uniformObj n F_loc ↔ ∀ i : Fin n, w i = (n : ℝ)⁻¹ := by
  have heq_sum : ∀ u : Fin n → ℝ, weightedObj u F_loc = ∑ i : Fin n, u i • F_loc i := fun u ↦ by
    ext x
    simp [weightedObj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [uniformObj_def, heq_sum w, heq_sum (fun _ ↦ (n : ℝ)⁻¹)]
  exact ⟨fun h ↦ Fintype.linearIndependent_iffₛ.mp hlin _ _ h, fun h ↦ by simp [h]⟩

/-- When local objectives `{F_i}` are linearly independent over `ℝ`, Vanilla ASGD's target
`freqWeightedObj τ F_loc` equals `uniformObj n F_loc` if and only if all workers have the same
computation time. -/
theorem freqWeightedObj_eq_uniformObj_iff_of_linearIndependent {n : ℕ} [NeZero n] {E : Type*}
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) {F_loc : Fin n → E → ℝ}
    (hlin : LinearIndependent ℝ F_loc) :
    freqWeightedObj τ F_loc = uniformObj n F_loc ↔ ∀ i j : Fin n, τ i = τ j := by
  rw [freqWeightedObj_def, weightedObj_eq_uniformObj_iff_of_linearIndependent hlin]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum_pos : 0 < ∑ j : Fin n, (τ j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hτ j)) Finset.univ_nonempty
  constructor
  · intro hw i j
    have hi := hw i
    have hj := hw j
    rw [freqWeights_apply, div_eq_iff hsum_pos.ne'] at hi hj
    exact inv_injective (hi.trans hj.symm)
  · intro heq i
    have h0 : ∀ j : Fin n, τ j = τ 0 := fun j ↦ heq j 0
    have hτi : τ i = τ 0 := heq i 0
    rw [freqWeights_apply, hτi]
    have hsum_eq : ∑ j : Fin n, (τ j)⁻¹ = (n : ℝ) * (τ 0)⁻¹ := by
      simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq]
    field_simp [hn_ne, (hτ 0).ne']

/-- Normalized cycle-aggregate weights `ŵ_i = Γ_i / ∑_j Γ_j` targeted by Delay-Adaptive ASGD. -/
def delayAdaptiveWeights {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (i : Fin n) : ℝ :=
  delayAdaptiveGamma hK sched 1 i / ∑ j : Fin n, delayAdaptiveGamma hK sched 1 j

/-- Defining equation for `delayAdaptiveWeights`. -/
theorem delayAdaptiveWeights_def {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (i : Fin n) :
    delayAdaptiveWeights hK sched i =
      delayAdaptiveGamma hK sched 1 i / ∑ j : Fin n, delayAdaptiveGamma hK sched 1 j := by rfl

/-- Total unit-stepsize `delayAdaptiveGamma` sum across workers is strictly positive under
`IsHarmonicPeriods` and `IsCyclicSchedule`. -/
theorem sum_delayAdaptiveGamma_pos {n : ℕ} [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched) :
    0 < ∑ j : Fin n, delayAdaptiveGamma (cycleLen_pos hτ) sched 1 j := by
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  have hge := delayAdaptiveGamma_ge hτ hsched zero_le_one j
  have hnum : 0 < 1 * maxTime τ * harmonicMeanTime τ / ((n : ℝ) * τ j ^ 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hmax := maxTime_pos hpos
    have hH := harmonicMeanTime_pos hpos
    have hj := hpos j
    positivity
  exact hnum.trans_le hge

/-- `delayAdaptiveWeights` are nonnegative under `IsHarmonicPeriods` and `IsCyclicSchedule`. -/
theorem delayAdaptiveWeights_nonneg {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (i : Fin n) :
    0 ≤ delayAdaptiveWeights (cycleLen_pos hτ) sched i := by
  rw [delayAdaptiveWeights_def]
  refine div_nonneg ?_ (sum_delayAdaptiveGamma_pos hτ hsched).le
  rw [delayAdaptiveGamma_def]
  exact Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> positivity

/-- `delayAdaptiveWeights` sum to `1` under `IsHarmonicPeriods` and `IsCyclicSchedule`. -/
theorem sum_delayAdaptiveWeights_eq_one {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) :
    ∑ i : Fin n, delayAdaptiveWeights (cycleLen_pos hτ) sched i = 1 := by
  simp_rw [delayAdaptiveWeights_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_delayAdaptiveGamma_pos hτ hsched).ne'

/-- Under `IsHarmonicPeriods` and `IsCyclicSchedule`, Delay-Adaptive ASGD assigns equal aggregate
stepsizes to all workers if and only if all computation times are equal. -/
theorem delayAdaptiveGamma_all_eq_iff {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) :
    (∀ i j : Fin n,
      delayAdaptiveGamma (cycleLen_pos hτ) sched 1 i =
        delayAdaptiveGamma (cycleLen_pos hτ) sched 1 j) ↔
      ∀ i j : Fin n, τ i = τ j := by
  let hK := cycleLen_pos hτ
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hK_pos : (0 : ℝ) < (cycleLen τ : ℝ) := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  constructor
  · intro heq i j
    obtain ⟨i_max, hi_max⟩ := exists_eq_maxTime τ
    have hwc_max : workerCount τ i_max = 1 := by
      have hmul := (workerCount_mul_time_eq_maxTime hτ i_max).1
      rw [hi_max] at hmul
      have h1 : (workerCount τ i_max : ℝ) = 1 := by
        nlinarith [maxTime_pos hpos]
      exact_mod_cast h1
    have hcard_max : (Finset.univ.filter fun k ↦ sched k = i_max).card = 1 :=
      (isCyclicSchedule_iff.mp hsched i_max).trans hwc_max
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard_max
    have hmem : ∀ k, sched k = i_max ↔ k = k₀ := fun k ↦ by
      simpa using (Finset.ext_iff.mp hk₀ k : _)
    have hsum_max := sum_one_add_steadyDelay_eq_cycleLen hτ hsched i_max
    rw [hk₀, Finset.sum_singleton] at hsum_max
    have hga_max : delayAdaptiveGamma hK sched 1 i_max = (cycleLen τ : ℝ)⁻¹ := by
      rw [delayAdaptiveGamma_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hother : ∑ k ∈ Finset.univ.erase k₀,
          (if sched k = i_max then (1 : ℝ) / (1 + (steadyDelay hK sched k : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [(hmem k).not.mpr (Finset.mem_erase.mp hk).1]
      rw [hother, add_zero]
      simp only [(hmem k₀).mpr rfl, ↓reduceIte, hsum_max, one_div]
    have hwc_eq_1 : ∀ m : Fin n, τ m = maxTime τ := fun m ↦ by
      have hge := delayAdaptiveGamma_ge hτ hsched zero_le_one m
      have hda_eq : delayAdaptiveGamma hK sched 1 m = (cycleLen τ : ℝ)⁻¹ :=
        (heq m i_max).trans hga_max
      have hleft : (workerCount τ m : ℝ) ^ 2 / (cycleLen τ : ℝ) =
          1 * maxTime τ * harmonicMeanTime τ / ((n : ℝ) * τ m ^ 2) := by
        rw [workerCount_cast_eq_div hτ m, cycleLen_eq_mul_div_harmonicMeanTime hτ]
        field_simp [hn_pos.ne', (maxTime_pos hpos).ne', (harmonicMeanTime_pos hpos).ne',
          (hpos m).ne']
      rw [← hleft, hda_eq] at hge
      have hsq_le : (workerCount τ m : ℝ) ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hge hK_pos.le
        simpa [div_mul_cancel₀ _ hK_pos.ne', inv_mul_cancel₀ hK_pos.ne'] using this
      have hge1 : 1 ≤ workerCount τ m := workerCount_pos hτ m
      have hwc1 : workerCount τ m = 1 := by nlinarith [(show (workerCount τ m : ℕ) ^ 2 ≤ 1 by
        exact_mod_cast hsq_le)]
      have hmul := (workerCount_mul_time_eq_maxTime hτ m).1
      rw [hwc1, Nat.cast_one, one_mul] at hmul
      exact hmul
    exact (hwc_eq_1 i).trans (hwc_eq_1 j).symm
  · intro heq i j
    have hτ' : ∀ m, τ m = τ 0 := fun m ↦ heq m 0
    have hc := (uniformTimes_stepsizes (hpos 0) hτ' hsched 1).2.2
    rw [(hc i).1, (hc j).1, vanillaStepsize_apply, vanillaStepsize_apply]

/-- When local objectives `{F_i}` are linearly independent over `ℝ`, Delay-Adaptive ASGD's
target `weightedObj (delayAdaptiveWeights hK sched) F_loc` equals `uniformObj n F_loc` if and only
if all workers have equal computation times (Section 8.2). -/
theorem delayAdaptiveObj_eq_uniformObj_iff_of_linearIndependent {n : ℕ} [NeZero n] {E : Type*}
    {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) {F_loc : Fin n → E → ℝ}
    (hlin : LinearIndependent ℝ F_loc) :
    weightedObj (delayAdaptiveWeights (cycleLen_pos hτ) sched) F_loc = uniformObj n F_loc ↔
      ∀ i j : Fin n, τ i = τ j := by
  let hK := cycleLen_pos hτ
  rw [weightedObj_eq_uniformObj_iff_of_linearIndependent hlin,
    ← delayAdaptiveGamma_all_eq_iff hτ hsched]
  have hsum_pos := sum_delayAdaptiveGamma_pos hτ hsched
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · intro hw i j
    have hi := hw i
    have hj := hw j
    rw [delayAdaptiveWeights_def, div_eq_iff hsum_pos.ne'] at hi hj
    exact hi.trans hj.symm
  · intro heq i
    have h0 : ∀ j : Fin n, delayAdaptiveGamma hK sched 1 j =
        delayAdaptiveGamma hK sched 1 i := fun j ↦ heq j i
    rw [delayAdaptiveWeights_def]
    simp_rw [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos_i : 0 < delayAdaptiveGamma hK sched 1 i := by
      have hge := delayAdaptiveGamma_ge hτ hsched zero_le_one i
      have hpos := (isHarmonicPeriods_iff.mp hτ).1
      have hmax := maxTime_pos hpos
      have hH := harmonicMeanTime_pos hpos
      have hi := hpos i
      have hpos_rhs : 0 < 1 * maxTime τ * harmonicMeanTime τ / ((n : ℝ) * τ i ^ 2) := by
        positivity
      exact hpos_rhs.trans_le hge
    field_simp [hn_ne, hpos_i.ne']

end HomogeneousAndLinearIndependence

/-! ### Concrete 2D Joint Stochastic Witness (Non-Vacuity of Theorems 1–3 & Corollaries 1–2) -/

section JointStochasticWitness

private lemma hasGradientAt_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v x : E) :
    HasGradientAt (fun y : E ↦ ⟪v, y⟫) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (InnerProductSpace.toDual ℝ E) v = innerSL ℝ v := by ext y; simp
  rw [heq]
  exact (innerSL ℝ v).hasFDerivAt

private lemma quadLinear_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a c : ℝ) (v x : E) :
    gradient (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) x = a • x + v := by
  have h1 := TauCeti.hasGradientAt_mul_norm_sq_add a c x
  have h2 := hasGradientAt_inner_left v x
  have hfn : (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) =
      (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + c) + fun y : E ↦ ⟪v, y⟫ := by
    ext y; simp only [Pi.add_apply]; ring
  rw [hfn, TauCeti.gradient_add h1.differentiableAt h2.differentiableAt, h1.gradient, h2.gradient]

private lemma quadLinear_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (v : E) :
    TauCeti.HasLipschitzGrad a (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c)
      (gradient (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨ha, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := (TauCeti.hasGradientAt_mul_norm_sq_add a c x).differentiableAt
    have h2 := (hasGradientAt_inner_left v x).differentiableAt
    have hfn : (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) =
        fun y : E ↦ (a / 2 * ‖y‖ ^ 2 + c) + ⟪v, y⟫ := by ext z; ring
    have hd : DifferentiableAt ℝ (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) x := by
      rw [hfn]; exact h1.add h2
    have hgrad := hd.hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hgrad
    have heq : (InnerProductSpace.toDual ℝ E)
        (gradient (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) x) =
        innerSL ℝ (gradient (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) x) := by
      ext z; simp
    rwa [heq] at hgrad
  · rw [quadLinear_gradient, quadLinear_gradient]
    have hsub : (a • x + v) - (a • y + v) = a • (x - y) := by
      rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ha]

private lemma quadLinear_isMinimalSmoothness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {a : ℝ} (ha : 0 ≤ a) (c : ℝ)
    (v : E) :
    IsMinimalSmoothness a (fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) := by
  rw [isMinimalSmoothness_iff]
  refine ⟨quadLinear_hasLipschitzGrad ha c v, fun L' hL' ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  have hlip := hL'.lipschitz z 0
  rw [quadLinear_gradient, quadLinear_gradient, smul_zero, zero_add, sub_zero] at hlip
  have hsub : (a • z + v) - v = a • z := add_sub_cancel_right _ _
  rw [hsub, norm_smul, Real.norm_of_nonneg ha] at hlip
  exact le_of_mul_le_mul_right hlip (norm_pos_iff.mpr hz)

private lemma quadLinear_bddBelow_and_sInf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : ℝ} (ha : 0 < a) (c : ℝ) (v : E) :
    BddBelow (Set.range fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) ∧
      sInf (Set.range fun y : E ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c) =
        c - ‖v‖ ^ 2 / (2 * a) := by
  let f : E → ℝ := fun y ↦ a / 2 * ‖y‖ ^ 2 + ⟪v, y⟫ + c
  have hsq : ∀ y : E, f y = a / 2 * ‖y + a⁻¹ • v‖ ^ 2 + (c - ‖v‖ ^ 2 / (2 * a)) := fun y ↦ by
    dsimp [f]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      inner_smul_right, real_inner_comm]
    field_simp [ha.ne']
    ring
  have hge : ∀ y : E, c - ‖v‖ ^ 2 / (2 * a) ≤ f y := fun y ↦ by
    rw [hsq y]
    have hnn : 0 ≤ a / 2 * ‖y + a⁻¹ • v‖ ^ 2 := by positivity
    linarith
  have hbdd : BddBelow (Set.range f) := ⟨c - ‖v‖ ^ 2 / (2 * a), fun _ ⟨y, hy⟩ ↦ hy ▸ hge y⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · have hmin := csInf_le hbdd ⟨-(a⁻¹ • v), rfl⟩
    have hat : f (-(a⁻¹ • v)) = c - ‖v‖ ^ 2 / (2 * a) := by
      rw [hsq, neg_add_cancel, norm_zero, sq, mul_zero, mul_zero, zero_add]
    exact hat ▸ hmin
  · exact le_csInf ⟨f 0, 0, rfl⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ hge y

/-- Concrete 2D local objectives `F₀(x) = 1/2 ‖x‖^2 - x₀`, `F₁(x) = ‖x‖^2 + x₀` on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessObj : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫,
    fun x ↦ ‖x‖ ^ 2 + ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫]

/-- Symmetric Bernoulli/Rademacher stochastic gradient oracle on `EuclideanSpace ℝ (Fin 2)` with
orthogonal noise along coordinate `1`. -/
def witnessOracle : Fin 2 → EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
  fun i x b ↦
    gradient (witnessObj i) x + (if b then (1 : ℝ) else -1) • EuclideanSpace.single 1 (1 : ℝ)

/-- Fair coin measure `Bernoulli(1/2)` on `Bool`. -/
def witnessD : Fin 2 → Measure Bool :=
  fun _ ↦ ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩

/-- Product measure `bernoulliHomMeasure ℕ (1/2)` on `ℕ → Bool`. -/
def witnessMeas : Measure (ℕ → Bool) :=
  ProbabilityTheory.bernoulliHomMeasure ℕ ⟨(1 / 2 : ℝ), by norm_num⟩

/-- Coordinate process `ξ_t(ω) = ω_t` for the concrete joint stochastic witness. -/
def witnessSample (t : ℕ) (ω : ℕ → Bool) : Bool := ω t

private lemma witnessObj_zero_eq :
    witnessObj 0 = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℝ) / 2 * ‖y‖ ^ 2 + ⟪-EuclideanSpace.single (0 : Fin 2) (1 : ℝ), y⟫ + 0 := by
  ext y; simp [witnessObj, inner_neg_left]; ring

private lemma witnessObj_one_eq :
    witnessObj 1 = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (2 : ℝ) / 2 * ‖y‖ ^ 2 + ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), y⟫ + 0 := by
  ext y; simp [witnessObj]

/-- Closed-form gradients for `witnessObj 0` and `witnessObj 1`. -/
theorem witnessObj_gradients (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (witnessObj 0) x = x - EuclideanSpace.single 0 (1 : ℝ) ∧
      gradient (witnessObj 1) x = (2 : ℝ) • x + EuclideanSpace.single 0 (1 : ℝ) := by
  rw [witnessObj_zero_eq, witnessObj_one_eq, quadLinear_gradient, quadLinear_gradient]
  refine ⟨?_, rfl⟩
  rw [one_smul, ← sub_eq_add_neg]

/-- Local smoothness constants `L₀ = 1 ≠ 2 = L₁` and `maxSmooth ![1, 2] = 2`. -/
theorem witness_local_smoothness :
    TauCeti.HasLipschitzGrad 1 (witnessObj 0) (gradient (witnessObj 0)) ∧
      TauCeti.HasLipschitzGrad 2 (witnessObj 1) (gradient (witnessObj 1)) ∧
      maxSmooth (![1, 2] : Fin 2 → ℝ) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [witnessObj_zero_eq]; exact quadLinear_hasLipschitzGrad zero_le_one 0 _
  · rw [witnessObj_one_eq]; exact quadLinear_hasLipschitzGrad (by norm_num) 0 _
  · rw [maxSmooth_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (![1, 2] : Fin 2 → ℝ) (Finset.mem_univ 1))
    revert i; rw [Fin.forall_fin_two]; norm_num

private lemma witness_uniformObj_eq :
    uniformObj 2 witnessObj = fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((3 / 2 : ℝ) / 2) * ‖y‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫ + 0 := by
  ext y
  rw [uniformObj_apply, Fin.sum_univ_two, witnessObj_zero_eq, witnessObj_one_eq]
  simp only [inner_neg_left, inner_zero_left, add_zero]
  ring

private lemma witness_freqWeightedObj_eq :
    freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj = fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((4 / 3 : ℝ) / 2) * ‖y‖ ^ 2 +
        ⟪(-1 / 3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), y⟫ + 0 := by
  ext y
  rw [freqWeightedObj_apply, Fin.sum_univ_two, freqWeights_apply, freqWeights_apply,
    Fin.sum_univ_two, witnessObj_zero_eq, witnessObj_one_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inner_neg_left,
    inner_smul_left, starRingEnd_apply, star_trivial, add_zero]
  norm_num; ring

private lemma norm_single_zero_one :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp

private lemma norm_single_one_one :
    ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp

/-- Exact minimal smoothness (`3/2 < 2` and `4/3 < 2`), boundedness below, and strictly positive
initial optimality gaps at `x₀ = e₀` for both `uniformObj 2 witnessObj` and
`freqWeightedObj ![1, 2] witnessObj`. -/
theorem witness_global_properties :
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    IsMinimalSmoothness (3 / 2) (uniformObj 2 witnessObj) ∧
      BddBelow (Set.range (uniformObj 2 witnessObj)) ∧
      optimalityGap (uniformObj 2 witnessObj) e₀ = 3 / 4 ∧
      IsMinimalSmoothness (4 / 3) (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) ∧
      BddBelow (Set.range (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj)) ∧
      optimalityGap (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) e₀ = 3 / 8 := by
  intro e₀
  have h1 := quadLinear_isMinimalSmoothness (E := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) ≤
    3 / 2) 0 (0 : EuclideanSpace ℝ (Fin 2))
  have h2 := quadLinear_bddBelow_and_sInf (E := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) <
    3 / 2) 0 (0 : EuclideanSpace ℝ (Fin 2))
  have h3 := quadLinear_isMinimalSmoothness (E := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) ≤
    4 / 3) 0 ((-1 / 3 : ℝ) • e₀)
  have h4 := quadLinear_bddBelow_and_sInf (E := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) <
    4 / 3) 0 ((-1 / 3 : ℝ) • e₀)
  rw [← witness_uniformObj_eq] at h1 h2
  rw [← witness_freqWeightedObj_eq] at h3 h4
  have he₀_norm : ‖e₀‖ = 1 := norm_single_zero_one
  have hu_at : uniformObj 2 witnessObj e₀ = 3 / 4 := by
    rw [witness_uniformObj_eq]; dsimp only
    rw [he₀_norm, inner_zero_left]
    norm_num
  have hf_at : freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj e₀ = 1 / 3 := by
    rw [witness_freqWeightedObj_eq]; dsimp only
    rw [show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e₀ from rfl, inner_smul_left,
      real_inner_self_eq_norm_sq, he₀_norm]
    simp only [starRingEnd_apply, star_trivial]
    norm_num
  have hgap_u : optimalityGap (uniformObj 2 witnessObj) e₀ = 3 / 4 := by
    rw [optimalityGap_def, h2.2, hu_at, norm_zero]; norm_num
  have hgap_f : optimalityGap (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) e₀ = 3 / 8 := by
    rw [optimalityGap_def, h4.2, hf_at, norm_smul, he₀_norm]; norm_num
  exact ⟨h1, h2.1, hgap_u, h3, h4.1, hgap_f⟩

/-- Joint `BoundedHeterogeneity` for `witnessObj` with respect to both `uniformObj 2 witnessObj`
and `freqWeightedObj ![1, 2] witnessObj` (`ζ = 3 > 0`, `ρ = 3 > 0`). -/
theorem witness_boundedHeterogeneity :
    BoundedHeterogeneity witnessObj (uniformObj 2 witnessObj) 3 3 ∧
      BoundedHeterogeneity witnessObj (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) 3 3 := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_one
  have hgrad_u : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (uniformObj 2 witnessObj) x = (3 / 2 : ℝ) • x := fun x ↦ by
    rw [witness_uniformObj_eq, quadLinear_gradient, add_zero]
  have hgrad_f : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) x =
        (4 / 3 : ℝ) • x + (-1 / 3 : ℝ) • e₀ := fun x ↦ by
    rw [witness_freqWeightedObj_eq, quadLinear_gradient]
  have hsq_le : ∀ (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
      ‖a • u + b • v‖ ^ 2 ≤ 2 * a ^ 2 * ‖u‖ ^ 2 + 2 * b ^ 2 * ‖v‖ ^ 2 := fun a b u v ↦ by
    have htri : ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
    have h2 : (‖a • u‖ + ‖b • v‖) ^ 2 ≤ 2 * ‖a • u‖ ^ 2 + 2 * ‖b • v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a • u‖ - ‖b • v‖)]
    have hp := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h2
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs] at hp
    linarith
  rw [boundedHeterogeneity_iff, boundedHeterogeneity_iff]
  refine ⟨⟨by norm_num, by norm_num, fun i x ↦ ?_⟩, ⟨by norm_num, by norm_num, fun i x ↦ ?_⟩⟩
  · obtain ⟨hg0, hg1⟩ := witnessObj_gradients x
    have hxu : x = (2 / 3 : ℝ) • gradient (uniformObj 2 witnessObj) x := by
      rw [hgrad_u, smul_smul]; norm_num
    revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [hg0, sub_eq_add_neg]; conv_lhs => rw [hxu]
      rw [show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e₀ from rfl, ← neg_one_smul ℝ e₀]
      have hb := hsq_le (2 / 3) (-1) (gradient (uniformObj 2 witnessObj) x) e₀
      rw [he₀, one_pow, mul_one] at hb
      linarith [sq_nonneg ‖gradient (uniformObj 2 witnessObj) x‖]
    · rw [hg1]; conv_lhs => rw [hxu]
      rw [smul_smul, show (2 : ℝ) * (2 / 3) = 4 / 3 by norm_num,
        show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e₀ from rfl, ← one_smul ℝ e₀]
      have hb := hsq_le (4 / 3) 1 (gradient (uniformObj 2 witnessObj) x) e₀
      rw [he₀, one_pow, mul_one] at hb
      linarith [sq_nonneg ‖gradient (uniformObj 2 witnessObj) x‖]
  · obtain ⟨hg0, hg1⟩ := witnessObj_gradients x
    have hxf : x = (3 / 4 : ℝ) • gradient (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) x +
        (1 / 4 : ℝ) • e₀ := by
      rw [hgrad_f, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      norm_num
    revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [hg0, sub_eq_add_neg]; conv_lhs => rw [hxf]
      rw [add_assoc, show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e₀ from rfl,
        ← neg_one_smul ℝ e₀, ← add_smul]
      have hb := hsq_le (3 / 4) (1 / 4 + -1)
        (gradient (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) x) e₀
      rw [he₀, one_pow, mul_one] at hb
      linarith [sq_nonneg ‖gradient (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) x‖]
    · rw [hg1]; conv_lhs => rw [hxf]
      rw [smul_add, smul_smul, smul_smul, add_assoc,
        show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e₀ from rfl]
      nth_rw 2 [← one_smul ℝ e₀]
      rw [← add_smul]
      have hb := hsq_le ((2 : ℝ) * (3 / 4)) ((2 : ℝ) * (1 / 4) + 1)
        (gradient (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) x) e₀
      rw [he₀, one_pow, mul_one] at hb
      linarith [sq_nonneg ‖gradient (freqWeightedObj (![1, 2] : Fin 2 → ℝ) witnessObj) x‖]

/-- Stochastic oracle, product measure, independence, measurability, unbiasedness, and unit
variance (`σ = 1 > 0`) for the 2D joint witness. -/
theorem witness_stochastic_assumptions :
    IsProbabilityMeasure witnessMeas ∧ (∀ t : ℕ, Measurable (witnessSample t)) ∧
      iIndepFun witnessSample witnessMeas ∧
      (∀ t : ℕ, witnessMeas.map (witnessSample t) =
        witnessD (periodicWorker (cycleLen_pos isHarmonicPeriods_one_two)
          (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) t)) ∧
      (∀ i : Fin 2,
        Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ witnessOracle i p.1 p.2)) ∧
      UnbiasedStochGrad witnessObj witnessOracle witnessD ∧
      BoundedGradVariance witnessObj witnessOracle witnessD 1 := by
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num⟩
  have hp : (p : ℝ) = 1 / 2 := rfl
  have he₁ : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := norm_single_one_one
  have hprob : IsProbabilityMeasure witnessMeas := by
    rw [witnessMeas]; infer_instance
  have hmeas_samp : ∀ t : ℕ, Measurable (witnessSample t) := fun t ↦ measurable_pi_apply t
  have hindep : iIndepFun witnessSample witnessMeas := by
    rw [witnessMeas, ProbabilityTheory.bernoulliHomMeasure_def]
    exact ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure (fun _ : ℕ ↦ p)
  have hlaw : ∀ t : ℕ, witnessMeas.map (witnessSample t) =
      witnessD (periodicWorker (cycleLen_pos isHarmonicPeriods_one_two)
        (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) t) := fun t ↦ by
    rw [witnessMeas, ProbabilityTheory.bernoulliHomMeasure_def, witnessD]
    exact ProbabilityTheory.map_eval_bernoulliProdMeasure (fun _ : ℕ ↦ p) t
  have hmeas_or : ∀ i : Fin 2,
      Measurable (fun q : EuclideanSpace ℝ (Fin 2) × Bool ↦ witnessOracle i q.1 q.2) := fun i ↦ by
    have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ gradient (witnessObj i) x) := by
      have hfun : (fun x ↦ gradient (witnessObj i) x) =
          if i = 0 then fun x ↦ x - EuclideanSpace.single 0 (1 : ℝ)
          else fun x ↦ (2 : ℝ) • x + EuclideanSpace.single 0 (1 : ℝ) := by
        funext x
        split_ifs with hi
        · subst hi; exact (witnessObj_gradients x).1
        · have hi1 : i = 1 := by fin_cases i <;> simp_all
          subst hi1; exact (witnessObj_gradients x).2
      rw [hfun]
      split_ifs
      · exact continuous_id.sub continuous_const
      · exact (continuous_id.const_smul (2 : ℝ)).add continuous_const
    let f_b : Bool → EuclideanSpace ℝ (Fin 2) :=
      fun b ↦ (if b then (1 : ℝ) else -1) • EuclideanSpace.single 1 (1 : ℝ)
    have hmeas_b : Measurable f_b := measurable_of_countable f_b
    exact (hcont_g.measurable.comp measurable_fst).add (hmeas_b.comp measurable_snd)
  have hunb : UnbiasedStochGrad witnessObj witnessOracle witnessD := by
    rw [unbiasedStochGrad_iff]
    intro i x
    refine ⟨ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _, ?_⟩
    rw [witnessD, ProbabilityTheory.integral_bernoulliMeasure, hp]
    simp only [witnessOracle, ↓reduceIte, Bool.false_eq_true]
    rw [smul_add, smul_add, smul_smul, smul_smul, ← add_add_add_comm, ← add_smul, ← add_smul]
    norm_num
  refine ⟨hprob, hmeas_samp, hindep, hlaw, hmeas_or, hunb, ?_⟩
  rw [boundedGradVariance_iff]
  refine ⟨zero_le_one, fun i x ↦ ⟨?_, ?_⟩⟩
  · have hb : ∀ b : Bool, ‖witnessOracle i x b - gradient (witnessObj i) x‖ ≤ 1 := fun b ↦ by
      simp only [witnessOracle, add_sub_cancel_left, norm_smul, he₁, mul_one]
      cases b <;> norm_num
    have : IsFiniteMeasure (witnessD i) := by rw [witnessD]; infer_instance
    exact MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ hb)
  · rw [witnessD, ProbabilityTheory.integral_bernoulliMeasure, hp]
    simp only [witnessOracle, add_sub_cancel_left, ↓reduceIte, Bool.false_eq_true, norm_smul,
      he₁, mul_one]
    norm_num

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `τ = ![1, 2]`,
`L_loc = ![1, 2]`, `L = 3/2 < 2`, `L̃ = 4/3 < 2`, `σ = 1 > 0`, `ζ = 3 > 0`, `ρ = 3 > 0`,
`γ = 1/100`, `M = 1`, and `x₀ = EuclideanSpace.single 0 1`, jointly instantiating Theorems 1–3
under genuine data, system, smoothness, and stochastic noise heterogeneity. -/
theorem witness_convergence_hypotheses_satisfied :
    let τ : Fin 2 → ℝ := ![1, 2]
    let L_loc : Fin 2 → ℝ := ![1, 2]
    let sched := canonicalSchedule τ
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let γ : ℝ := 1 / 100
    let M : ℕ := 1
    let σ : ℝ := 1
    let L : ℝ := 3 / 2
    let L_tilde : ℝ := 4 / 3
    let ζ : ℝ := 3
    let ρ : ℝ := 3
    IsHarmonicPeriods τ ∧
      IsCyclicSchedule τ sched ∧
      (0 : ℝ) < σ ∧ (0 : ℝ) < ζ ∧ (0 : ℝ) < ρ ∧
      L < maxSmooth L_loc ∧ L_tilde < maxSmooth L_loc ∧ L ≠ L_tilde ∧
      0 < optimalityGap (uniformObj 2 witnessObj) x₀ ∧
      0 < optimalityGap (freqWeightedObj τ witnessObj) x₀ ∧
      (∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
        (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
            ∫ ω, ‖gradient (uniformObj 2 witnessObj) (cycleIterate
              (cycleLen_pos isHarmonicPeriods_one_two) sched (rescaledStepsize τ γ)
              (stochGradSeq (cycleLen_pos isHarmonicPeriods_one_two) sched witnessOracle
                witnessSample ω) x₀ m)‖ ^ 2 ∂witnessMeas ≤
          c₀ * (optimalityGap (uniformObj 2 witnessObj) x₀ /
              (γ * harmonicMeanTime τ * (M : ℝ))) +
            c₁ * (γ * arithMeanTime τ * L * σ ^ 2 / (cycleLen τ : ℝ)) +
            c₂ * γ ^ 2 * arithMeanTime τ ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2)) ∧
      (∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
        (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
            ∫ ω, ‖gradient (freqWeightedObj τ witnessObj) (cycleIterate
              (cycleLen_pos isHarmonicPeriods_one_two) sched (vanillaStepsize (cycleLen τ) γ)
              (stochGradSeq (cycleLen_pos isHarmonicPeriods_one_two) sched witnessOracle
                witnessSample ω) x₀ m)‖ ^ 2 ∂witnessMeas ≤
          c₀ * (optimalityGap (freqWeightedObj τ witnessObj) x₀ / (γ * (M : ℝ))) +
            c₁ * (γ * L_tilde * σ ^ 2 / (cycleLen τ : ℝ)) +
            c₂ * γ ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2)) ∧
      (∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
        (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
            ∫ ω, ‖gradient (weightedObj (fun _ ↦ (2 : ℝ)⁻¹) witnessObj) (cycleIterate
              (cycleLen_pos isHarmonicPeriods_one_two) sched (rescaledStepsize τ γ)
              (stochGradSeq (cycleLen_pos isHarmonicPeriods_one_two) sched witnessOracle
                witnessSample ω) x₀ m)‖ ^ 2 ∂witnessMeas ≤
          c₀ * (optimalityGap (weightedObj (fun _ ↦ (2 : ℝ)⁻¹) witnessObj) x₀ /
              (cycleStepsize (rescaledStepsize τ γ) sched * (M : ℝ))) +
            c₁ * (sumSqStepsize (rescaledStepsize τ γ) sched /
              cycleStepsize (rescaledStepsize τ γ) sched) * L * σ ^ 2 +
            c₂ * (sumSqStepsize (rescaledStepsize τ γ) sched /
              cycleStepsize (rescaledStepsize τ γ) sched) ^ 2 *
              (cycleLen τ : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * (σ ^ 2 + ζ ^ 2)) := by
  intro τ L_loc sched x₀ γ M σ L L_tilde ζ ρ
  have hτ : IsHarmonicPeriods τ := isHarmonicPeriods_one_two
  have hsched : IsCyclicSchedule τ sched := isCyclicSchedule_canonicalSchedule τ
  obtain ⟨hs0, hs1, hLmax⟩ := witness_local_smoothness
  have hsmooth : ∀ i : Fin 2,
      TauCeti.HasLipschitzGrad (L_loc i) (witnessObj i) (gradient (witnessObj i)) := fun i ↦ by
    revert i; rw [Fin.forall_fin_two]; exact ⟨hs0, hs1⟩
  obtain ⟨hFu, hbddu, hgapu, hFf, hbddf, hgapf⟩ := witness_global_properties
  obtain ⟨hHetu, hHetf⟩ := witness_boundedHeterogeneity
  obtain ⟨hprob, hmeas_s, hindep, hlaw, hmeas_o, hunb, hvar⟩ := witness_stochastic_assumptions
  have : IsProbabilityMeasure witnessMeas := hprob
  have hlaw' : ∀ t : ℕ, witnessMeas.map (witnessSample t) =
      witnessD (periodicWorker (cycleLen_pos hτ) sched t) := fun t ↦ by
    rw [witnessD]
    exact (hlaw t).trans rfl
  have hH : harmonicMeanTime τ = 4 / 3 := harmonicMeanTime_one_two
  have hmax : maxTime τ = 2 := by
    rw [maxTime_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' τ (Finset.mem_univ 1))
    fin_cases i <;> norm_num [τ]
  have hK : cycleLen τ = 3 := cycleLen_one_two
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hM : 1 ≤ M := le_rfl
  have hγ_r : γ ≤ min (1 / (6 * L * harmonicMeanTime τ))
      (1 / (5 * maxSmooth L_loc * ρ * maxTime τ)) := by
    rw [hLmax, hH, hmax]; norm_num [γ, L, ρ]
  have hγ_v : γ ≤ min (1 / (6 * L_tilde)) (1 / (5 * maxSmooth L_loc * ρ)) := by
    rw [hLmax]; norm_num [γ, L_tilde, ρ]
  have hw_nn : ∀ _i : Fin 2, (0 : ℝ) ≤ (2 : ℝ)⁻¹ := fun _ ↦ by norm_num
  have hw_sum : ∑ _i : Fin 2, (2 : ℝ)⁻¹ = 1 := by norm_num
  have hγ_rep : ∀ i : Fin 2,
      rescaledStepsize τ γ i = (γ * harmonicMeanTime τ / maxTime τ) * (2 : ℝ)⁻¹ * τ i :=
    fun i ↦ by rw [rescaledStepsize_apply]; ring
  have hγ_max_pos : 0 < maxStepsize (rescaledStepsize τ γ) := by
    rw [maxStepsize_rescaled hτ hγ_pos.le, hmax, hK]; norm_num [γ]
  have hγ_max_le : maxStepsize (rescaledStepsize τ γ) ≤
      1 / (5 * (cycleLen τ : ℝ) * maxSmooth L_loc * ρ) := by
    rw [maxStepsize_rescaled hτ hγ_pos.le, hmax, hK, hLmax]; norm_num [γ, ρ]
  have hα_pos : 0 < cycleStepsize (rescaledStepsize τ γ) sched := by
    rw [cycleStepsize_rescaled hτ hsched, hH]; norm_num [γ]
  have hα_le : cycleStepsize (rescaledStepsize τ γ) sched ≤ 1 / (6 * L) := by
    rw [cycleStepsize_rescaled hτ hsched, hH]; norm_num [γ, L]
  have hw_eq : weightedObj (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) witnessObj =
      uniformObj 2 witnessObj := by
    rw [uniformObj_def]; norm_num
  have hFw : IsMinimalSmoothness L (weightedObj (fun _ ↦ (2 : ℝ)⁻¹) witnessObj) := by
    rw [hw_eq]; exact hFu
  have hbddw : BddBelow (Set.range (weightedObj (fun _ ↦ (2 : ℝ)⁻¹) witnessObj)) := by
    rw [hw_eq]; exact hbddu
  have hHetw : BoundedHeterogeneity witnessObj (weightedObj (fun _ ↦ (2 : ℝ)⁻¹) witnessObj)
      ζ ρ := by
    rw [hw_eq]; exact hHetu
  refine ⟨hτ, hsched, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLmax]; norm_num [L]
  · rw [hLmax]; norm_num [L_tilde]
  · norm_num [L, L_tilde]
  · rw [hgapu]; norm_num
  · rw [hgapf]; norm_num
  · exact rasgd_convergence_bound hτ hsched witnessObj L_loc witnessOracle witnessD x₀
      witnessSample hmeas_s hindep hlaw' hmeas_o hunb hvar hFu hsmooth hbddu hHetu hγ_pos hγ_r hM
  · exact vasgd_convergence_bound hτ hsched witnessObj L_loc witnessOracle witnessD x₀
      witnessSample hmeas_s hindep hlaw' hmeas_o hunb hvar hFf hsmooth hbddf hHetf hγ_pos hγ_v hM
  · exact weighted_convergence_bound hτ hsched hw_nn hw_sum hγ_rep witnessObj L_loc
      witnessOracle witnessD x₀ witnessSample hmeas_s hindep hlaw' hmeas_o hunb hvar hFw hsmooth
      hbddw hHetw hγ_max_pos hγ_max_le hα_pos hα_le hM

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` instantiating Corollaries 1 and 2
(`rasgd_time_complexity` and `vasgd_time_complexity`) under the same heterogeneous 2D setup. -/
theorem witness_time_complexity_hypotheses_satisfied :
    let τ : Fin 2 → ℝ := ![1, 2]
    let L_loc : Fin 2 → ℝ := ![1, 2]
    let sched := canonicalSchedule τ
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let σ : ℝ := 1
    let L : ℝ := 3 / 2
    let L_tilde : ℝ := 4 / 3
    let ζ : ℝ := 3
    let ρ : ℝ := 3
    let Δ_u := optimalityGap (uniformObj 2 witnessObj) x₀
    let Δ_f := optimalityGap (freqWeightedObj τ witnessObj) x₀
    (∃ (γ : ℝ → ℝ) (M : ℝ → ℕ),
      (∀ ε > 0, 0 < γ ε ∧ 6 * L * harmonicMeanTime τ * γ ε ≤ 1 ∧
        5 * maxSmooth L_loc * ρ * maxTime τ * γ ε ≤ 1 ∧
        1 ≤ M ε ∧
        (M ε : ℝ)⁻¹ * ∑ m ∈ Finset.range (M ε),
            ∫ ω, ‖gradient (uniformObj 2 witnessObj) (cycleIterate
              (cycleLen_pos isHarmonicPeriods_one_two) sched (rescaledStepsize τ (γ ε))
              (stochGradSeq (cycleLen_pos isHarmonicPeriods_one_two) sched witnessOracle
                witnessSample ω) x₀ m)‖ ^ 2 ∂witnessMeas ≤ ε) ∧
      ((fun ε ↦ (M ε : ℝ) * maxTime τ) =O[𝓝[>] (0 : ℝ)] fun ε ↦
        (Δ_u * L * σ ^ 2 / ((2 : ℝ) * ε ^ 2)) * arithMeanTime τ +
        (Δ_u * maxSmooth L_loc * Real.sqrt (σ ^ 2 + ζ ^ 2) / (ε ^ (3 / 2 : ℝ))) *
          (maxTime τ / harmonicMeanTime τ) * arithMeanTime τ +
        (Δ_u * maxSmooth L_loc * ρ / ε) * (maxTime τ / harmonicMeanTime τ) * maxTime τ +
        (Δ_u * L / ε) * maxTime τ)) ∧
    (∃ (γ : ℝ → ℝ) (M : ℝ → ℕ),
      (∀ ε > 0, 0 < γ ε ∧ 6 * L_tilde * γ ε ≤ 1 ∧ 5 * maxSmooth L_loc * ρ * γ ε ≤ 1 ∧
        1 ≤ M ε ∧
        (M ε : ℝ)⁻¹ * ∑ m ∈ Finset.range (M ε),
            ∫ ω, ‖gradient (freqWeightedObj τ witnessObj) (cycleIterate
              (cycleLen_pos isHarmonicPeriods_one_two) sched
              (vanillaStepsize (cycleLen τ) (γ ε))
              (stochGradSeq (cycleLen_pos isHarmonicPeriods_one_two) sched witnessOracle
                witnessSample ω) x₀ m)‖ ^ 2 ∂witnessMeas ≤ ε) ∧
      ((fun ε ↦ (M ε : ℝ) * maxTime τ) =O[𝓝[>] (0 : ℝ)] fun ε ↦
        (Δ_f * L_tilde * σ ^ 2 / ((2 : ℝ) * ε ^ 2)) * harmonicMeanTime τ +
        (Δ_f * maxSmooth L_loc * Real.sqrt (σ ^ 2 + ζ ^ 2) / (ε ^ (3 / 2 : ℝ))) *
          maxTime τ +
        (Δ_f * maxSmooth L_loc * ρ / ε) * maxTime τ +
        (Δ_f * L_tilde / ε) * maxTime τ)) := by
  intro τ L_loc sched x₀ σ L L_tilde ζ ρ Δ_u Δ_f
  have hτ : IsHarmonicPeriods τ := isHarmonicPeriods_one_two
  have hsched : IsCyclicSchedule τ sched := isCyclicSchedule_canonicalSchedule τ
  obtain ⟨hs0, hs1, _⟩ := witness_local_smoothness
  have hsmooth : ∀ i : Fin 2,
      TauCeti.HasLipschitzGrad (L_loc i) (witnessObj i) (gradient (witnessObj i)) := fun i ↦ by
    revert i; rw [Fin.forall_fin_two]; exact ⟨hs0, hs1⟩
  obtain ⟨hFu, hbddu, hgapu, hFf, hbddf, hgapf⟩ := witness_global_properties
  obtain ⟨hHetu, hHetf⟩ := witness_boundedHeterogeneity
  obtain ⟨hprob, hmeas_s, hindep, hlaw, hmeas_o, hunb, hvar⟩ := witness_stochastic_assumptions
  have : IsProbabilityMeasure witnessMeas := hprob
  have hlaw' : ∀ t : ℕ, witnessMeas.map (witnessSample t) =
      witnessD (periodicWorker (cycleLen_pos hτ) sched t) := fun t ↦ by
    rw [witnessD]; exact (hlaw t).trans rfl
  have hΔu_pos : 0 < optimalityGap (uniformObj 2 witnessObj) x₀ := by rw [hgapu]; norm_num
  have hΔf_pos : 0 < optimalityGap (freqWeightedObj τ witnessObj) x₀ := by rw [hgapf]; norm_num
  obtain ⟨γ₁, M₁, h1, hO1⟩ := rasgd_time_complexity hτ hsched witnessObj L_loc witnessOracle
    witnessD x₀ witnessSample hmeas_s hindep hlaw' hmeas_o hunb hvar hFu hsmooth hbddu hHetu
    hΔu_pos
  obtain ⟨γ₂, M₂, h2, hO2⟩ := vasgd_time_complexity hτ hsched witnessObj L_loc witnessOracle
    witnessD x₀ witnessSample hmeas_s hindep hlaw' hmeas_o hunb hvar hFf hsmooth hbddf hHetf
    hΔf_pos
  refine ⟨⟨γ₁, M₁, fun ε hε ↦ ?_, hO1⟩, ⟨γ₂, M₂, fun ε hε ↦ ?_, hO2⟩⟩
  · obtain ⟨a, b, c, _, d, e⟩ := h1 ε hε; exact ⟨a, b, c, d, e⟩
  · obtain ⟨a, b, c, _, d, e⟩ := h2 ε hε; exact ⟨a, b, c, d, e⟩

end JointStochasticWitness

end Papers.arxiv_2605_13434

end
