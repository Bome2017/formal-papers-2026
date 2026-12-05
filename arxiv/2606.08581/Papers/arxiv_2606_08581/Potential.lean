module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import Papers.arxiv_2606_08581.Geometry
public import Papers.arxiv_2606_08581.LowerBound

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lyapunov Potential, Global Bounds, and Hole-Coordinate Accounting

Formalizes the Lyapunov potential `G(η)` from Section 4 of *The Pile Process
on a Cycle*, its global `O(n^3)` upper and lower bounds, the single-step decomposition
`ΔG(e) = Δ_high(e) + Δ_0(e)`, and the hole-coordinate accounting inequality:

* `levelAlpha` and `levelWeight`: level increments `α_H = 64 (n / H)^2` and cumulative weights
  `c_H = ∑_{k=H+1}^n α_k` satisfying `c_n = 0`, `c_{H-1} - c_H = α_H` (`2 ≤ H ≤ n`), and
  `c_1 < 64 n^2` (`n ≥ 1`).
* `potentialG`, `deltaHigh`, `deltaZero`, `expectedDeltaG`: the Lyapunov potential
  `G(η) = ∑_{H=2}^n I_H(η) + ∑_{H=1}^n c_H M_H(η) + I_0(η) - 128 n^2 M_0(η)`, its single-step
  decomposition `potentialG_step_sub_eq`, and its one-step kernel expectation
  `integral_potentialG_step_sub`.
* `potentialG_ge` and `potentialG_le_of_isValidPileState`: global bounds
  `-128 n^3 ≤ G(η) ≤ 81 n^3` (`\label{thm:upper}`, lines 465–479).
* `deltaZero_weighted_sum_ge`: hole-coordinate accounting (`\label{lem:drift}`, lines 394–438)
  showing that the weighted sum of `Δ_0` over all transition atoms is at least `(1 / 2)` times the
  total weight of height-one free vertices when `1 < M_0(η)`.

## Main declarations

* `Papers.arxiv_2606_08581.levelAlpha`, `Papers.arxiv_2606_08581.levelWeight`: level increment
  `α_H` and cumulative level weight `c_H`.
* `Papers.arxiv_2606_08581.potentialG`, `Papers.arxiv_2606_08581.deltaHigh`,
  `Papers.arxiv_2606_08581.deltaZero`, `Papers.arxiv_2606_08581.expectedDeltaG`: Lyapunov
  potential `G`, single-step high/hole increments, and one-step expected drift.
* `Papers.arxiv_2606_08581.potentialG_ge`,
  `Papers.arxiv_2606_08581.potentialG_le_of_isValidPileState`: global bounds `-128 n^3 ≤ G(η)`
  and `G(η) ≤ 81 n^3`.
* `Papers.arxiv_2606_08581.potentialG_step_sub_eq`,
  `Papers.arxiv_2606_08581.integral_potentialG_step_sub`: exact single-step and expected drift
  decompositions.
* `Papers.arxiv_2606_08581.deltaZero_nonneg_of_two_le`,
  `Papers.arxiv_2606_08581.deltaZero_weighted_sum_ge`: hole-coordinate nonnegativity on high
  sources and weighted lower bound when `1 < M_0(η)`.

## Source correspondence

* `\label{sec:upper}`, `\label{lem:drift}` (lines 394–438), and `\label{thm:upper}` (lines
  465–479) in `Pile2.tex` (`arXiv:2606.08581`).

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Multiset ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_08581

section LevelWeights

/-- Level increment `α_H = 64 (n / H)^2` for `H ≥ 2`. -/
noncomputable def levelAlpha (n H : ℕ) : ℝ :=
  64 * ((n : ℝ) / (H : ℝ)) ^ 2

/-- Definitional unfolding of `levelAlpha`. -/
theorem levelAlpha_def (n H : ℕ) :
    levelAlpha n H = 64 * ((n : ℝ) / (H : ℝ)) ^ 2 := by
  dsimp only [levelAlpha]

/-- `0 ≤ levelAlpha n H` for all `n` and `H`. -/
theorem levelAlpha_nonneg (n H : ℕ) : 0 ≤ levelAlpha n H := by
  dsimp only [levelAlpha]
  positivity

/-- Cumulative level weight `c_H = ∑_{k = H + 1}^n α_k` (`c_n = 0`). -/
noncomputable def levelWeight (n H : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (H + 1) n, levelAlpha n k

/-- Definitional unfolding of `levelWeight`. -/
theorem levelWeight_def (n H : ℕ) :
    levelWeight n H = ∑ k ∈ Finset.Icc (H + 1) n, levelAlpha n k := by
  dsimp only [levelWeight]

/-- `0 ≤ levelWeight n H` for all `n` and `H`. -/
theorem levelWeight_nonneg (n H : ℕ) : 0 ≤ levelWeight n H :=
  Finset.sum_nonneg fun k _ ↦ levelAlpha_nonneg n k

/-- `c_n = 0`. -/
@[simp]
theorem levelWeight_self (n : ℕ) : levelWeight n n = 0 := by
  simp [levelWeight]

/-- `c_H = 0` whenever `n ≤ H`. -/
theorem levelWeight_eq_zero_of_le {n H : ℕ} (h : n ≤ H) : levelWeight n H = 0 := by
  have hemp : Finset.Icc (H + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
  simp [levelWeight, hemp]

/-- Recurrence `c_{H - 1} - c_H = α_H` for `2 ≤ H ≤ n`. -/
theorem levelWeight_sub_succ {n H : ℕ} (hH : 2 ≤ H) (hHn : H ≤ n) :
    levelWeight n (H - 1) - levelWeight n H = levelAlpha n H := by
  have hsub_eq : H - 1 + 1 = H := by omega
  have hins : Finset.Icc H n = insert H (Finset.Icc (H + 1) n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : H ∉ Finset.Icc (H + 1) n := by
    simp only [Finset.mem_Icc]
    omega
  dsimp only [levelWeight]
  rw [hsub_eq, hins, Finset.sum_insert hnot]
  ring

private lemma sum_inv_sq_le_sub (m : ℕ) :
    ∑ k ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => norm_num
  | succ r ihr =>
    have hins' : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot' : r + 2 ∉ Finset.Icc 2 (r + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins', Finset.sum_insert hnot']
    have hpos1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
    have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hstep : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 ≤
        1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
      rw [hcast, div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsucc_eq : ((r + 1 + 1 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) := rfl
    rw [hsucc_eq]
    linarith

private lemma sum_inv_sq_le_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
  rcases n with _ | m
  · simp
  · have h := sum_inv_sq_le_sub m
    have hnn : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Strict bound `c_1 < 64 n^2` for all `n ≥ 1`. -/
theorem levelWeight_one_lt {n : ℕ} (hn : 0 < n) :
    levelWeight n 1 < 64 * (n : ℝ) ^ 2 := by
  have hfactor : levelWeight n 1 =
      (64 * (n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) ^ 2 := by
    dsimp only [levelWeight, levelAlpha]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfactor]
  have hpos : (0 : ℝ) < 64 * (n : ℝ) ^ 2 := by positivity
  rcases Nat.eq_or_lt_of_le hn with rfl | h2
  · simp
  · have hins : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n ∉ Finset.Icc 2 (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hlt_one : ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) ^ 2 < 1 := by
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      have hstep_n : (1 : ℝ) / (n : ℝ) ^ 2 ≤
          1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        rw [hcast, div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hsub_precise :
          ∑ k ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤
            1 - 1 / ((n - 1 : ℕ) : ℝ) := by
        have heq : n - 1 = (n - 2) + 1 := by omega
        rw [heq]
        exact sum_inv_sq_le_sub (n - 2)
      rw [hins, Finset.sum_insert hnot]
      have hlast : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      linarith
    nlinarith

/-- Non-strict bound `levelWeight n H ≤ 64 n^2` for all `n` and `1 ≤ H`. -/
theorem levelWeight_le_sq {n H : ℕ} (hH : 1 ≤ H) :
    levelWeight n H ≤ 64 * (n : ℝ) ^ 2 := by
  have hle : levelWeight n H ≤ levelWeight n 1 := by
    dsimp only [levelWeight]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ levelAlpha_nonneg n k)
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [levelWeight]
  · exact le_trans hle (le_of_lt (levelWeight_one_lt hn))

end LevelWeights

section PotentialDefinition

/-- Lyapunov potential
`G(η) = ∑_{H=2}^n I_H(η) + ∑_{H=1}^n c_H M_H(η) + I_0(η) - 128 n^2 M_0(η)`. -/
noncomputable def potentialG (n : ℕ) (η : Fin n → ℕ) : ℝ :=
  (∑ H ∈ Finset.Icc 2 n, levelMomentInertia H η) +
    (∑ H ∈ Finset.Icc 1 n, levelWeight n H * (levelCount H η : ℝ)) +
    holeMomentInertia η - 128 * (n : ℝ) ^ 2 * (holeCount η : ℝ)

/-- Definitional unfolding of `potentialG`. -/
theorem potentialG_def (n : ℕ) (η : Fin n → ℕ) :
    potentialG n η =
      (∑ H ∈ Finset.Icc 2 n, levelMomentInertia H η) +
        (∑ H ∈ Finset.Icc 1 n, levelWeight n H * (levelCount H η : ℝ)) +
        holeMomentInertia η - 128 * (n : ℝ) ^ 2 * (holeCount η : ℝ) := by
  dsimp only [potentialG]

/-- High-level potential increment
`Δ_high(x, y) = ∑_{H=2}^n (I_H(η') - I_H(η)) + ∑_{H=1}^n c_H (M_H(η') - M_H(η))`
for `η' = stepConfig η x y`. -/
noncomputable def deltaHigh (n : ℕ) (η : Fin n → ℕ) (x y : Fin n) : ℝ :=
  (∑ H ∈ Finset.Icc 2 n,
      (levelMomentInertia H (stepConfig η x y) - levelMomentInertia H η)) +
    ∑ H ∈ Finset.Icc 1 n,
      levelWeight n H * ((levelCount H (stepConfig η x y) : ℝ) - (levelCount H η : ℝ))

/-- Definitional unfolding of `deltaHigh`. -/
theorem deltaHigh_def (n : ℕ) (η : Fin n → ℕ) (x y : Fin n) :
    deltaHigh n η x y =
      (∑ H ∈ Finset.Icc 2 n,
          (levelMomentInertia H (stepConfig η x y) - levelMomentInertia H η)) +
        ∑ H ∈ Finset.Icc 1 n,
          levelWeight n H * ((levelCount H (stepConfig η x y) : ℝ) - (levelCount H η : ℝ)) := by
  dsimp only [deltaHigh]

/-- Hole-coordinate potential increment
`Δ_0(x, y) = (I_0(η') - I_0(η)) - 128 n^2 (M_0(η') - M_0(η))` for `η' = stepConfig η x y`. -/
noncomputable def deltaZero (n : ℕ) (η : Fin n → ℕ) (x y : Fin n) : ℝ :=
  (holeMomentInertia (stepConfig η x y) - holeMomentInertia η) -
    128 * (n : ℝ) ^ 2 * ((holeCount (stepConfig η x y) : ℝ) - (holeCount η : ℝ))

/-- Definitional unfolding of `deltaZero`. -/
theorem deltaZero_def (n : ℕ) (η : Fin n → ℕ) (x y : Fin n) :
    deltaZero n η x y =
      (holeMomentInertia (stepConfig η x y) - holeMomentInertia η) -
        128 * (n : ℝ) ^ 2 * ((holeCount (stepConfig η x y) : ℝ) - (holeCount η : ℝ)) := by
  dsimp only [deltaZero]

/-- Exact single-step potential change decomposition `G(η') - G(η) = Δ_high(x, y) + Δ_0(x, y)`. -/
theorem potentialG_step_sub_eq (n : ℕ) (η : Fin n → ℕ) (x y : Fin n) :
    potentialG n (stepConfig η x y) - potentialG n η =
      deltaHigh n η x y + deltaZero n η x y := by
  dsimp only [potentialG, deltaHigh, deltaZero]
  have h1 :
      (∑ H ∈ Finset.Icc 2 n, levelMomentInertia H (stepConfig η x y)) -
        ∑ H ∈ Finset.Icc 2 n, levelMomentInertia H η =
      ∑ H ∈ Finset.Icc 2 n,
        (levelMomentInertia H (stepConfig η x y) - levelMomentInertia H η) :=
    (Finset.sum_sub_distrib _ _).symm
  have h2 :
      (∑ H ∈ Finset.Icc 1 n, levelWeight n H * (levelCount H (stepConfig η x y) : ℝ)) -
        ∑ H ∈ Finset.Icc 1 n, levelWeight n H * (levelCount H η : ℝ) =
      ∑ H ∈ Finset.Icc 1 n,
        levelWeight n H * ((levelCount H (stepConfig η x y) : ℝ) - (levelCount H η : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    ring
  linarith

/-- One-step expected change `𝔼[G(η') - G(η) | η]` under `cyclePileKernel n`. -/
noncomputable def expectedDeltaG (n : ℕ) (η : Fin n → ℕ) : ℝ :=
  if (freeVertices (SimpleGraph.cycleGraph n) η).Nonempty then
    (1 / (freeMass (SimpleGraph.cycleGraph n) η : ℝ)) *
      ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
        ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
          ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
            (potentialG n (stepConfig η x y) - potentialG n η)
  else 0

/-- Definitional unfolding of `expectedDeltaG`. -/
theorem expectedDeltaG_def (n : ℕ) (η : Fin n → ℕ) :
    expectedDeltaG n η =
      if (freeVertices (SimpleGraph.cycleGraph n) η).Nonempty then
        (1 / (freeMass (SimpleGraph.cycleGraph n) η : ℝ)) *
          ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
            ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
              ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
                (potentialG n (stepConfig η x y) - potentialG n η)
      else 0 := by
  dsimp only [expectedDeltaG]

private lemma integrableOn_finset_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Finset α) (f : α → ℝ) :
    IntegrableOn f (S : Set α) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact IntegrableOn.union integrableOn_singleton ih

private lemma setIntegral_finset_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Finset α) (f : α → ℝ) :
    ∫ a in (S : Set α), f a ∂μ = ∑ a ∈ S, μ.real {a} * f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hdisj : Disjoint ({x} : Set α) (s : Set α) :=
      Set.disjoint_singleton_left.mpr (Finset.mem_coe.not.mpr hx)
    rw [Finset.coe_insert, Set.insert_eq,
      setIntegral_union hdisj s.measurableSet integrableOn_singleton
        (integrableOn_finset_of_finite μ s f),
      Finset.sum_insert hx, ih, integral_singleton, smul_eq_mul]

private lemma integral_pmf_toMeasure_of_finite_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (S : Finset α) (hsupp : ∀ a ∉ S, p a = 0)
    (f : α → ℝ) :
    ∫ a, f a ∂p.toMeasure = ∑ a ∈ S, (p a).toReal * f a := by
  have hzero : p.toMeasure (S : Set α)ᶜ = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ (S.measurableSet.compl), Set.disjoint_left]
    intro a ha hmem
    rw [PMF.mem_support_iff] at ha
    exact ha (hsupp a (Finset.mem_coe.not.mp hmem))
  have hae : (S : Set α) =ᵐ[p.toMeasure] Set.univ := ae_eq_univ.mpr hzero
  rw [← setIntegral_univ, ← setIntegral_congr_set hae, setIntegral_finset_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

/-- Evaluation of the Bochner integral
`∫ η', potentialG n η' ∂(cyclePileKernel n η) - potentialG n η` as `expectedDeltaG n η`. -/
theorem integral_potentialG_step_sub (n : ℕ) (η : Fin n → ℕ) :
    (∫ η', potentialG n η' ∂(cyclePileKernel n η)) - potentialG n η = expectedDeltaG n η := by
  let Gc := SimpleGraph.cycleGraph n
  let S : Finset (Fin n → ℕ) := (pileStepWeight_support_finite Gc η).toFinset
  have hsupp : ∀ η' ∉ S, pilePMF Gc η η' = 0 := by
    intro η' hnot
    have hw : pileStepWeight Gc η η' = 0 := by
      by_contra hne
      exact hnot ((pileStepWeight_support_finite Gc η).mem_toFinset.mpr hne)
    simp [pilePMF_apply, hw]
  have hint_g : ∫ η', potentialG n η' ∂(cyclePileKernel n η) =
      ∑ η' ∈ S, (pilePMF Gc η η').toReal * potentialG n η' := by
    rw [cyclePileKernel_def, pileKernel_def, Kernel.ofPMF_apply]
    exact integral_pmf_toMeasure_of_finite_support (pilePMF Gc η) S hsupp (potentialG n)
  have hint_one : ∑ η' ∈ S, (pilePMF Gc η η').toReal = 1 := by
    have h1 := integral_pmf_toMeasure_of_finite_support (pilePMF Gc η) S hsupp (fun _ ↦ (1 : ℝ))
    rw [cyclePileKernel_def, pileKernel_def, Kernel.ofPMF_apply] at *
    have hprob : IsProbabilityMeasure (pilePMF Gc η).toMeasure :=
      PMF.toMeasure.isProbabilityMeasure _
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  rw [hint_g]
  have hsub_sum :
      (∑ η' ∈ S, (pilePMF Gc η η').toReal * potentialG n η') - potentialG n η =
        ∑ η' ∈ S, (pilePMF Gc η η').toReal * (potentialG n η' - potentialG n η) := by
    calc (∑ η' ∈ S, (pilePMF Gc η η').toReal * potentialG n η') - potentialG n η
        = (∑ η' ∈ S, (pilePMF Gc η η').toReal * potentialG n η') -
            (∑ η' ∈ S, (pilePMF Gc η η').toReal) * potentialG n η := by rw [hint_one, one_mul]
      _ = ∑ η' ∈ S, ((pilePMF Gc η η').toReal * potentialG n η' -
            (pilePMF Gc η η').toReal * potentialG n η) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      _ = ∑ η' ∈ S, (pilePMF Gc η η').toReal * (potentialG n η' - potentialG n η) := by
          refine Finset.sum_congr rfl fun η' _ ↦ ?_
          ring
  rw [hsub_sum, expectedDeltaG_def]
  by_cases hne : (freeVertices Gc η).Nonempty
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hne)]
    have hterm_eq : ∀ η' ∈ S,
        (pilePMF Gc η η').toReal * (potentialG n η' - potentialG n η) =
          (1 / (freeMass Gc η : ℝ)) *
            ∑ x ∈ freeVertices Gc η, ∑ y ∈ minNeighbors Gc η x,
              if stepConfig η x y = η' then
                ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) *
                  (potentialG n (stepConfig η x y) - potentialG n η)
              else 0 := by
      intro η' _
      rw [pilePMF_apply, ENNReal.coe_toReal, NNReal.coe_div,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hne), NNReal.coe_natCast,
        pileStepWeight_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hne),
        NNReal.coe_sum, div_eq_inv_mul, one_div,
        mul_comm ((freeMass Gc η : ℝ)⁻¹), mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [NNReal.coe_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hstep
      · subst hstep
        simp only [NNReal.coe_div, NNReal.coe_natCast]
        ring
      · simp
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((1 / (freeMass Gc η : ℝ)) * ·) (Finset.sum_congr rfl fun x hx ↦ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hmemS : stepConfig η x y ∈ S := by
      rw [Set.Finite.mem_toFinset, Function.mem_support, pileStepWeight_def,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hne)]
      intro hzero
      have hx_zero :
          (∑ y' ∈ minNeighbors Gc η x,
            if stepConfig η x y' = stepConfig η x y then
              (η x : ℝ≥0) / ((minNeighbors Gc η x).card : ℝ≥0)
            else 0) = 0 :=
        Finset.sum_eq_zero_iff.mp hzero x hx
      have hy_zero := Finset.sum_eq_zero_iff.mp hx_zero y hy
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hy_zero
      have hxpos : (η x : ℝ≥0) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pos_of_mem_freeVertices Gc hx).ne'
      have hcard : ((minNeighbors Gc η x).card : ℝ≥0) ≠ 0 :=
        Nat.cast_ne_zero.mpr (minNeighbors_nonempty_of_mem_freeVertices Gc hx).card_pos.ne'
      exact div_ne_zero hxpos hcard hy_zero
    rw [Finset.sum_eq_single (stepConfig η x y)]
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    · intro η' _ hne'
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h.symm)
    · intro hnot
      exact False.elim (hnot hmemS)
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    refine Finset.sum_eq_zero fun η' _ ↦ ?_
    by_cases heq : η' = η
    · subst heq; simp
    · rw [pilePMF_eq_pure_of_not_nonempty Gc hne, PMF.pure_apply]
      split_ifs
      simp

end PotentialDefinition

section GlobalBounds

/-- Global lower bound `-128 n^3 ≤ G(η)` for any configuration `η : Fin n → ℕ`. -/
theorem potentialG_ge {n : ℕ} (η : Fin n → ℕ) :
    -(128 * (n : ℝ) ^ 3) ≤ potentialG n η := by
  dsimp only [potentialG]
  have h1 : 0 ≤ ∑ H ∈ Finset.Icc 2 n, levelMomentInertia H η :=
    Finset.sum_nonneg fun H _ ↦ levelMomentInertia_nonneg H η
  have h2 : 0 ≤ ∑ H ∈ Finset.Icc 1 n, levelWeight n H * (levelCount H η : ℝ) :=
    Finset.sum_nonneg fun H _ ↦ mul_nonneg (levelWeight_nonneg n H) (Nat.cast_nonneg _)
  have h3 : 0 ≤ holeMomentInertia η := holeMomentInertia_nonneg η
  have hhole_le : (holeCount η : ℝ) ≤ (n : ℝ) := by
    have hc : holeCount η ≤ n := by
      rw [holeCount_def]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    exact Nat.cast_le.mpr hc
  have h4 : 128 * (n : ℝ) ^ 2 * (holeCount η : ℝ) ≤ 128 * (n : ℝ) ^ 3 := by
    calc 128 * (n : ℝ) ^ 2 * (holeCount η : ℝ)
        ≤ 128 * (n : ℝ) ^ 2 * (n : ℝ) := by nlinarith
      _ = 128 * (n : ℝ) ^ 3 := by ring
  linarith

/-- Global upper bound `G(η) ≤ 81 n^3` for any `IsValidPileState n η` (`Pile2.tex`, lines 465–479).
-/
theorem potentialG_le_of_isValidPileState {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) :
    potentialG n η ≤ 81 * (n : ℝ) ^ 3 := by
  have hmass : totalParticles η = n := ((isValidPileState_def n η).mp hvalid).1
  dsimp only [potentialG]
  have hsum_I : ∑ H ∈ Finset.Icc 2 n, levelMomentInertia H η ≤ 16 * (n : ℝ) ^ 3 := by
    have hpt : ∀ H ∈ Finset.Icc 2 n,
        levelMomentInertia H η ≤ 4 * (n : ℝ) ^ 3 * ((1 : ℝ) / (H : ℝ) ^ 2) := by
      intro H hHmem
      have hH2 : 2 ≤ H := (Finset.mem_Icc.mp hHmem).1
      have hI := levelMomentInertia_le_of_isValidPileState hvalid hH2
      have hM_nat : H * levelCount H η ≤ n := by
        calc H * levelCount H η
            = ∑ _v ∈ levelSet H η, H := by
              rw [levelCount_def, Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ levelSet H η, η v :=
              Finset.sum_le_sum fun v hv ↦ mem_levelSet.mp hv
          _ ≤ ∑ v : Fin n, η v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = n := hmass
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have hH_ge : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
      have hM_real : (levelCount H η : ℝ) ≤ (n : ℝ) / (H : ℝ) := by
        rw [le_div_iff₀ hH_pos]
        have hcast : ((H * levelCount H η : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hM_nat
        rw [Nat.cast_mul] at hcast
        linarith
      calc levelMomentInertia H η
          ≤ (levelCount H η : ℝ) * (2 * (n : ℝ) / (H : ℝ)) ^ 2 := hI
        _ ≤ ((n : ℝ) / (H : ℝ)) * (2 * (n : ℝ) / (H : ℝ)) ^ 2 := by
            nlinarith [sq_nonneg (2 * (n : ℝ) / (H : ℝ))]
        _ = 4 * (n : ℝ) ^ 3 * ((1 : ℝ) / (H : ℝ) ^ 3) := by ring
        _ ≤ 4 * (n : ℝ) ^ 3 * ((1 : ℝ) / (H : ℝ) ^ 2) := by
            have hcub : (1 : ℝ) / (H : ℝ) ^ 3 ≤ (1 : ℝ) / (H : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
              nlinarith
            exact mul_le_mul_of_nonneg_left hcub (by positivity)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    calc ∑ H ∈ Finset.Icc 2 n, levelMomentInertia H η
        ≤ ∑ H ∈ Finset.Icc 2 n, 4 * (n : ℝ) ^ 3 * ((1 : ℝ) / (H : ℝ) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 4 * (n : ℝ) ^ 3 * ∑ H ∈ Finset.Icc 2 n, (1 : ℝ) / (H : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * (n : ℝ) ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_one n) (by positivity)
      _ ≤ 16 * (n : ℝ) ^ 3 := by linarith
  have hsum_c :
      ∑ H ∈ Finset.Icc 1 n, levelWeight n H * (levelCount H η : ℝ) ≤ 64 * (n : ℝ) ^ 3 := by
    have hv_le : ∀ v : Fin n, η v ≤ n := fun v ↦ by
      have h1 : η v ≤ ∑ u : Fin n, η u :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      exact le_trans h1 hmass.le
    have hsum_M : ∑ H ∈ Finset.Icc 1 n, (levelCount H η : ℝ) = (n : ℝ) := by
      have hnat := sum_levelCount_eq_totalParticles hv_le
      rw [hmass] at hnat
      exact_mod_cast hnat
    calc ∑ H ∈ Finset.Icc 1 n, levelWeight n H * (levelCount H η : ℝ)
        ≤ ∑ H ∈ Finset.Icc 1 n, (64 * (n : ℝ) ^ 2) * (levelCount H η : ℝ) := by
          refine Finset.sum_le_sum fun H hHmem ↦ ?_
          have hH1 : 1 ≤ H := (Finset.mem_Icc.mp hHmem).1
          exact mul_le_mul_of_nonneg_right (levelWeight_le_sq hH1) (Nat.cast_nonneg _)
      _ = (64 * (n : ℝ) ^ 2) * ∑ H ∈ Finset.Icc 1 n, (levelCount H η : ℝ) := by
          rw [← Finset.mul_sum]
      _ = 64 * (n : ℝ) ^ 3 := by rw [hsum_M]; ring
  have hI0 : holeMomentInertia η ≤ (n : ℝ) ^ 3 := holeMomentInertia_le_cube η
  have hM0 : 0 ≤ 128 * (n : ℝ) ^ 2 * (holeCount η : ℝ) := by positivity
  linarith

end GlobalBounds


end Papers.arxiv_2606_08581
