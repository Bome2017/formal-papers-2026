module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31363.MpaAnalyticSets

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reassignment Operator and Finite-Time Termination of Exact MPA

Formalization of Appendix C.1 (Definition `def:reassignment_operator`, Lemma `lem:mpa_operators`,
Theorem `thm:mpa_finite`, Remark `rem:mpa_caveats`) and Section 4 Theorem
`thm:mpa_finite_termination_informal` of *Brenier Meets Adversarial Training: Optimal Transport
Geometry for Robust Learning* (`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`,
`PaperLib`, `DroFoundations`, and `MpaAnalyticSets` under standard Lean axioms.

## Main declarations and source correspondence

- `\label{def:reassignment_operator}`: `reassignmentIndex`, `reassignmentOp`,
  `IsSampleAssignmentStationary`.
- `\label{lem:assign_stat_implies_cm}` (sample-list bridge):
  `isCyclicallyMonotonePairs_of_isSampleAssignmentStationary`,
  `isCyclicallyMonotoneOn_of_isSampleAssignmentStationary`,
  `mongeGap_empirical_eq_zero_of_isSampleAssignmentStationary`.
- `\label{lem:mpa_operators}`: `jointAscentLimit_mem_jointStationarySet`,
  `isSampleAssignmentStationary_reassignmentOp`, `ascentLimit_eq_self_of_mem_stationarySet`,
  `jointAscentLimit_idempotent`, `reassignmentOp_idempotent`,
  `exists_lt_perSampleObj_jointAscentIter_of_ne`,
  `exists_lt_perSampleObj_jointAscentLimit_of_ne`,
  `exists_lt_perSampleObj_reassignmentOp_of_ne`.
- `\label{thm:mpa_finite}`, `\label{thm:mpa_finite_termination_informal}`:
  `mpaIter`, `mpaOutput`, `exactMpaIter`, `mpa_finite_termination`,
  `mpa_finite_termination_informal`.
- `\label{rem:mpa_caveats}`: `mpa_caveats_ascentLimit_not_assignmentStationary`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Gradient NNReal

namespace Papers.arxiv_2609_31363

/-! ### 1. Reassignment Operator and Sample Assignment-Stationarity -/

section ReassignmentOperator

variable {B : ℕ} {E : Type*}

/-- Finset of indices `j : Fin B` maximizing `perSampleObj f_loss lam (zhat i) (z j)`. -/
def reassignmentMaximizers [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) (i : Fin B) : Finset (Fin B) :=
  @Finset.filter (Fin B)
    (fun j ↦ perSampleObj f_loss lam (zhat i) (z j) =
      Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun k ↦ perSampleObj f_loss lam (zhat i) (z k)))
    (Classical.decPred _) Finset.univ

/-- `reassignmentMaximizers` is always nonempty. -/
theorem reassignmentMaximizers_nonempty [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) (i : Fin B) :
    (reassignmentMaximizers f_loss lam zhat z i).Nonempty := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩
    (fun k ↦ perSampleObj f_loss lam (zhat i) (z k))
  exact ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀.symm⟩⟩

/-- Self-favoring tie-breaking maximizer index for sample `i`: if `i` already maximizes
`perSampleObj f_loss lam (zhat i)`
over `{z j | j : Fin B}`, returns `i`; otherwise returns the least maximizing index `j : Fin B`.
-/
def reassignmentIndex [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ) (zhat z : Fin B → E)
    (i : Fin B) : Fin B :=
  @ite (Fin B) (∀ j : Fin B, perSampleObj f_loss lam (zhat i) (z j) ≤
      perSampleObj f_loss lam (zhat i) (z i)) (Classical.propDecidable _)
    i
    ((reassignmentMaximizers f_loss lam zhat z i).min'
      (reassignmentMaximizers_nonempty f_loss lam zhat z i))

/-- Self-favoring branch of `reassignmentIndex`. -/
theorem reassignmentIndex_eq_self [NormedAddCommGroup E] {f_loss : E → ℝ} {lam : ℝ}
    {zhat z : Fin B → E} {i : Fin B}
    (hi : ∀ j : Fin B, perSampleObj f_loss lam (zhat i) (z j) ≤
      perSampleObj f_loss lam (zhat i) (z i)) :
    reassignmentIndex f_loss lam zhat z i = i := by
  unfold reassignmentIndex
  split_ifs
  rfl

/-- Maximizing property of `reassignmentIndex`: `z (reassignmentIndex ... i)` maximizes
`perSampleObj f_loss lam (zhat i)` over `{z j | j : Fin B}`. -/
theorem perSampleObj_le_reassignmentIndex [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) (i j : Fin B) :
    perSampleObj f_loss lam (zhat i) (z j) ≤
      perSampleObj f_loss lam (zhat i) (z (reassignmentIndex f_loss lam zhat z i)) := by
  unfold reassignmentIndex
  split_ifs with hi
  · exact hi j
  · have hmem := (Finset.mem_filter.1
      (Finset.min'_mem _ (reassignmentMaximizers_nonempty f_loss lam zhat z i))).2
    rw [hmem]
    exact Finset.le_sup' (fun k : Fin B ↦ perSampleObj f_loss lam (zhat i) (z k))
      (Finset.mem_univ j)

/-- Least-index tie-breaking property of `reassignmentIndex` when `i` is not already optimal. -/
theorem reassignmentIndex_le_of_eq_max [NormedAddCommGroup E] {f_loss : E → ℝ} {lam : ℝ}
    {zhat z : Fin B → E} {i k : Fin B}
    (hnot : ¬ ∀ j : Fin B, perSampleObj f_loss lam (zhat i) (z j) ≤
      perSampleObj f_loss lam (zhat i) (z i))
    (hk : ∀ j : Fin B, perSampleObj f_loss lam (zhat i) (z j) ≤
      perSampleObj f_loss lam (zhat i) (z k)) :
    reassignmentIndex f_loss lam zhat z i ≤ k := by
  unfold reassignmentIndex
  split_ifs
  refine Finset.min'_le (reassignmentMaximizers f_loss lam zhat z i) k ?_
  rw [reassignmentMaximizers, Finset.mem_filter]
  refine ⟨Finset.mem_univ k, le_antisymm ?_ ?_⟩
  · exact Finset.le_sup' (fun m : Fin B ↦ perSampleObj f_loss lam (zhat i) (z m))
      (Finset.mem_univ k)
  · exact Finset.sup'_le _ _ fun m _ ↦ hk m

/-- Reassignment operator `R(z)_i = z_{σ(i)}`. -/
def reassignmentOp [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ) (zhat z : Fin B → E) :
    Fin B → E :=
  fun i ↦ z (reassignmentIndex f_loss lam zhat z i)

/-- Definitional unfolding of `reassignmentOp`. -/
theorem reassignmentOp_def [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) :
    reassignmentOp f_loss lam zhat z = fun i ↦ z (reassignmentIndex f_loss lam zhat z i) := rfl

/-- Coordinate evaluation of `reassignmentOp`. -/
@[simp, grind =]
theorem reassignmentOp_apply [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) (i : Fin B) :
    reassignmentOp f_loss lam zhat z i = z (reassignmentIndex f_loss lam zhat z i) := rfl

/-- Sample-list assignment-stationarity: for all
`i, j : Fin B`, `perSampleObj f_loss lam (zhat i) (z j) ≤ perSampleObj f_loss lam (zhat i) (z i)`.
-/
def IsSampleAssignmentStationary [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) : Prop :=
  ∀ i j : Fin B, perSampleObj f_loss lam (zhat i) (z j) ≤
    perSampleObj f_loss lam (zhat i) (z i)

/-- Definitional unfolding of `IsSampleAssignmentStationary`. -/
theorem isSampleAssignmentStationary_def [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) :
    IsSampleAssignmentStationary f_loss lam zhat z =
      (∀ i j : Fin B, perSampleObj f_loss lam (zhat i) (z j) ≤
        perSampleObj f_loss lam (zhat i) (z i)) := rfl

/-- Simplification characterization of `IsSampleAssignmentStationary`. -/
@[simp, grind =]
theorem isSampleAssignmentStationary_iff [NormedAddCommGroup E] {f_loss : E → ℝ} {lam : ℝ}
    {zhat z : Fin B → E} :
    IsSampleAssignmentStationary f_loss lam zhat z ↔
      ∀ i j : Fin B, perSampleObj f_loss lam (zhat i) (z j) ≤
        perSampleObj f_loss lam (zhat i) (z i) := Iff.rfl

/-- Sample-list assignment-stationarity implies quadratic cyclical monotonicity of the paired
sample set `{(zhat i, z i) | i : Fin B}`. -/
theorem isCyclicallyMonotonePairs_of_isSampleAssignmentStationary [NormedAddCommGroup E]
    {f_loss : E → ℝ} {lam : ℝ} (hlam : 0 < lam) {zhat z : Fin B → E}
    (hstat : IsSampleAssignmentStationary f_loss lam zhat z) :
    IsCyclicallyMonotonePairs { p : E × E | ∃ i : Fin B, p = (zhat i, z i) } := by
  intro k zhat' z' hz' σ
  choose idx hidx using hz'
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
    hstat (idx a) (idx (σ a))
  have hzhat_eq : ∀ a : Fin k, zhat' a = zhat (idx a) := fun a ↦
    congrArg Prod.fst (hidx a)
  have hz_eq : ∀ a : Fin k, z' a = z (idx a) := fun a ↦
    congrArg Prod.snd (hidx a)
  simp only [perSampleObj_def, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [Equiv.sum_comp (σ : Fin k ≃ Fin k) fun a ↦ f_loss (z (idx a))] at hsum
  have hmul : lam * ∑ a : Fin k, ‖zhat' a - z' a‖ ^ 2 ≤
      lam * ∑ a : Fin k, ‖zhat' a - z' (σ a)‖ ^ 2 := by
    have hr1 : ∑ a : Fin k, ‖zhat' a - z' a‖ ^ 2 =
        ∑ a : Fin k, ‖z (idx a) - zhat (idx a)‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hzhat_eq a, hz_eq a, norm_sub_rev]
    have hr2 : ∑ a : Fin k, ‖zhat' a - z' (σ a)‖ ^ 2 =
        ∑ a : Fin k, ‖z (idx (σ a)) - zhat (idx a)‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hzhat_eq a, hz_eq (σ a), norm_sub_rev]
    rw [hr1, hr2]
    linarith
  exact le_of_mul_le_mul_left hmul hlam

/-- Map-level form of `\label{lem:assign_stat_implies_cm}`: if `T ∘ zhat` is
assignment-stationary on `zhat`, then `T` is cyclically monotone on `Set.range zhat`. -/
theorem isCyclicallyMonotoneOn_of_isSampleAssignmentStationary [NormedAddCommGroup E]
    {f_loss : E → ℝ} {lam : ℝ} (hlam : 0 < lam) {zhat : Fin B → E} {T : E → E}
    (hstat : IsSampleAssignmentStationary f_loss lam zhat (T ∘ zhat)) :
    IsCyclicallyMonotoneOn T (Set.range zhat) := by
  refine (isCyclicallyMonotonePairs_of_isSampleAssignmentStationary hlam hstat).mono ?_
  rintro ⟨x, y⟩ ⟨⟨i, hi⟩, hy⟩
  dsimp only at hi hy
  exact ⟨i, Prod.ext hi.symm (by simp only [Function.comp_apply, hi, hy])⟩

/-- Empirical Monge gap vanishes when `T ∘ zhat` is assignment-stationary. -/
theorem mongeGap_empirical_eq_zero_of_isSampleAssignmentStationary [NeZero B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f_loss : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (zhat : Fin B → E) {T : E → E} (hT : Measurable T)
    (hstat : IsSampleAssignmentStationary f_loss lam zhat (T ∘ zhat)) :
    mongeGap (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E) T = 0 :=
  (mongeGap_empirical_eq_zero_iff zhat hT).2
    (isCyclicallyMonotoneOn_of_isSampleAssignmentStationary hlam hstat)

end ReassignmentOperator

/-! ### 2. Properties of the Ascent and Reassignment Operators (`lem:mpa_operators`) -/

section OperatorProperties

variable {B : ℕ} {E : Type*}

/-- Every sample objective value after `reassignmentOp` dominates all candidate values in `z`. -/
theorem perSampleObj_le_reassignmentOp_any [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) (i j : Fin B) :
    perSampleObj f_loss lam (zhat i) (z j) ≤
      perSampleObj f_loss lam (zhat i) (reassignmentOp f_loss lam zhat z i) :=
  perSampleObj_le_reassignmentIndex f_loss lam zhat z i j

/-- Stationarity of `reassignmentOp` (`\label{lem:mpa_operators}` (i)). -/
theorem isSampleAssignmentStationary_reassignmentOp [NormedAddCommGroup E] (f_loss : E → ℝ)
    (lam : ℝ) (zhat z : Fin B → E) :
    IsSampleAssignmentStationary f_loss lam zhat (reassignmentOp f_loss lam zhat z) := by
  intro i j
  exact perSampleObj_le_reassignmentIndex f_loss lam zhat z i
    (reassignmentIndex f_loss lam zhat z j)

/-- Fixed-point property of `reassignmentOp` under `IsSampleAssignmentStationary`. -/
theorem reassignmentOp_eq_self_of_isSampleAssignmentStationary [NormedAddCommGroup E]
    {f_loss : E → ℝ} {lam : ℝ} {zhat z : Fin B → E}
    (hstat : IsSampleAssignmentStationary f_loss lam zhat z) :
    reassignmentOp f_loss lam zhat z = z := by
  ext i
  rw [reassignmentOp_apply, reassignmentIndex_eq_self (hstat i)]

/-- Idempotence of `reassignmentOp` (`\label{lem:mpa_operators}` (ii)). -/
theorem reassignmentOp_idempotent [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) :
    reassignmentOp f_loss lam zhat (reassignmentOp f_loss lam zhat z) =
      reassignmentOp f_loss lam zhat z :=
  reassignmentOp_eq_self_of_isSampleAssignmentStationary
    (isSampleAssignmentStationary_reassignmentOp f_loss lam zhat z)

/-- Coordinatewise monotonicity of `reassignmentOp` (`\label{lem:mpa_operators}` (iii)). -/
theorem perSampleObj_le_reassignmentOp [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) (i : Fin B) :
    perSampleObj f_loss lam (zhat i) (z i) ≤
      perSampleObj f_loss lam (zhat i) (reassignmentOp f_loss lam zhat z i) :=
  perSampleObj_le_reassignmentIndex f_loss lam zhat z i i

/-- Strict coordinatewise improvement of `reassignmentOp` whenever coordinate `i` changes. -/
theorem perSampleObj_lt_reassignmentOp_of_apply_ne [NormedAddCommGroup E] {f_loss : E → ℝ}
    {lam : ℝ} {zhat z : Fin B → E} {i : Fin B}
    (hne : reassignmentOp f_loss lam zhat z i ≠ z i) :
    perSampleObj f_loss lam (zhat i) (z i) <
      perSampleObj f_loss lam (zhat i) (reassignmentOp f_loss lam zhat z i) := by
  by_contra hle
  push Not at hle
  have hi : ∀ j : Fin B, perSampleObj f_loss lam (zhat i) (z j) ≤
      perSampleObj f_loss lam (zhat i) (z i) := fun j ↦
    (perSampleObj_le_reassignmentOp_any f_loss lam zhat z i j).trans hle
  exact hne (by rw [reassignmentOp_apply, reassignmentIndex_eq_self hi])

/-- Strict monotonicity of `reassignmentOp` when `reassignmentOp f_loss lam zhat z ≠ z`
(`\label{lem:mpa_operators}` (iii)). -/
theorem exists_lt_perSampleObj_reassignmentOp_of_ne [NormedAddCommGroup E] {f_loss : E → ℝ}
    {lam : ℝ} {zhat z : Fin B → E} (hne : reassignmentOp f_loss lam zhat z ≠ z) :
    ∃ i : Fin B, perSampleObj f_loss lam (zhat i) (z i) <
      perSampleObj f_loss lam (zhat i) (reassignmentOp f_loss lam zhat z i) := by
  have hi : ∃ i : Fin B, reassignmentOp f_loss lam zhat z i ≠ z i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hi
  exact ⟨i, perSampleObj_lt_reassignmentOp_of_apply_ne hi⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Stationarity of `jointAscentLimit` (`\label{lem:mpa_operators}` (i)). -/
theorem jointAscentLimit_mem_jointStationarySet [FiniteDimensional ℝ E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat z : Fin B → E) :
    jointAscentLimit f_loss lam η zhat z ∈ jointStationarySet f_loss lam zhat := fun i ↦
  ascentLimit_mem_stationarySet hf_lip hf_smooth hf_an hlam hη_pos hη_lt (zhat i) (z i)

/-- A stationary point is fixed by `ascentStep`. -/
theorem ascentStep_eq_self_of_mem_stationarySet {f_loss : E → ℝ} {lam : ℝ} (η : ℝ)
    {zhat z : E} (hz : z ∈ stationarySet f_loss lam zhat) :
    ascentStep f_loss lam η zhat z = z := by
  rw [ascentStep_def, mem_stationarySet_iff.1 hz, smul_zero, add_zero]

/-- A stationary point is fixed by `ascentIter t`. -/
theorem ascentIter_eq_self_of_mem_stationarySet {f_loss : E → ℝ} {lam : ℝ} (η : ℝ)
    (t : ℕ) {zhat z : E} (hz : z ∈ stationarySet f_loss lam zhat) :
    ascentIter f_loss lam η zhat t z = z := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ascentIter_succ, ih, ascentStep_eq_self_of_mem_stationarySet η hz]

/-- A stationary point is fixed by `ascentLimit`. -/
theorem ascentLimit_eq_self_of_mem_stationarySet {f_loss : E → ℝ} {lam : ℝ} (η : ℝ)
    {zhat z : E} (hz : z ∈ stationarySet f_loss lam zhat) :
    ascentLimit f_loss lam η zhat z = z := by
  have heq : (fun t : ℕ ↦ ascentIter f_loss lam η zhat t z) = fun _ ↦ z :=
    funext fun t ↦ ascentIter_eq_self_of_mem_stationarySet η t hz
  rw [ascentLimit_def, heq]
  exact tendsto_const_nhds.limUnder_eq

/-- Any point in `jointStationarySet` is fixed by `jointAscentLimit`. -/
theorem jointAscentLimit_eq_self_of_mem_jointStationarySet {f_loss : E → ℝ} {lam : ℝ} (η : ℝ)
    {zhat z : Fin B → E} (hz : z ∈ jointStationarySet f_loss lam zhat) :
    jointAscentLimit f_loss lam η zhat z = z :=
  funext fun i ↦ ascentLimit_eq_self_of_mem_stationarySet η (hz i)

/-- Idempotence of `jointAscentLimit` (`\label{lem:mpa_operators}` (ii)). -/
theorem jointAscentLimit_idempotent [FiniteDimensional ℝ E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat z : Fin B → E) :
    jointAscentLimit f_loss lam η zhat (jointAscentLimit f_loss lam η zhat z) =
      jointAscentLimit f_loss lam η zhat z :=
  jointAscentLimit_eq_self_of_mem_jointStationarySet η
    (jointAscentLimit_mem_jointStationarySet hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat z)

/-- Monotonicity of `ascentIter` along `perSampleObj` without analyticity assumptions. -/
theorem perSampleObj_le_ascentIter {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam)) (t : ℕ) (zhat z : E) :
    perSampleObj f_loss lam zhat z ≤
      perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z) :=
  perSampleObj_ascentIter_monotone hf_smooth hf_diff hlam hη_pos hη_le zhat z (Nat.zero_le t)

/-- Strict improvement of `ascentIter` when `ascentIter f_loss lam η zhat t z ≠ z` and
`0 < η < 2 / (L_zz + 2 * lam)`. -/
theorem perSampleObj_lt_ascentIter_of_ne {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {t : ℕ} {zhat z : E}
    (hne : ascentIter f_loss lam η zhat t z ≠ z) :
    perSampleObj f_loss lam zhat z <
      perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z) := by
  have hL_pos : 0 < (L_zz : ℝ) + 2 * lam := by
    by_contra hle
    push Not at hle
    have hL0 : (L_zz : ℝ) + 2 * lam = 0 := le_antisymm hle (by positivity)
    rw [hL0, div_zero] at hη_lt
    linarith
  have hmul : η * ((L_zz : ℝ) + 2 * lam) < 2 := (lt_div_iff₀ hL_pos).1 hη_lt
  have hα_pos : 0 < 1 / η - ((L_zz : ℝ) + 2 * lam) / 2 := by
    rw [sub_pos, div_lt_div_iff₀ two_pos hη_pos]
    linarith
  have hstep_ne : ∃ s < t, ascentIter f_loss lam η zhat (s + 1) z ≠
      ascentIter f_loss lam η zhat s z := by
    by_contra hall
    push Not at hall
    have hfix : ∀ s ≤ t, ascentIter f_loss lam η zhat s z = z := fun s hs ↦ by
      induction s with
      | zero => rfl
      | succ s ih =>
        exact (hall s hs).trans (ih (Nat.le_of_succ_le hs))
    exact hne (hfix t le_rfl)
  obtain ⟨s, hs_lt, hs_ne⟩ := hstep_ne
  have hmono := perSampleObj_ascentIter_monotone hf_smooth hf_diff hlam hη_pos hη_lt.le zhat z
  have hdesc := (perSampleObj_ascentStep_ge hf_smooth hf_diff hlam hη_pos zhat
    (ascentIter f_loss lam η zhat s z)).1
  have hpos_step : 0 < (1 / η - ((L_zz : ℝ) + 2 * lam) / 2) *
      ‖ascentIter f_loss lam η zhat (s + 1) z - ascentIter f_loss lam η zhat s z‖ ^ 2 :=
    mul_pos hα_pos (sq_pos_iff.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hs_ne)))
  have hstrict : perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat s z) <
      perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat (s + 1) z) := by
    rw [← ascentIter_succ] at hdesc
    linarith
  exact (hmono (Nat.zero_le s)).trans_lt (hstrict.trans_le (hmono hs_lt))

/-- Coordinatewise monotonicity of `jointAscentIter` (`\label{lem:mpa_operators}` (iii)). -/
theorem perSampleObj_le_jointAscentIter {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam)) (t : ℕ) (zhat z : Fin B → E) (i : Fin B) :
    perSampleObj f_loss lam (zhat i) (z i) ≤
      perSampleObj f_loss lam (zhat i) (jointAscentIter f_loss lam η zhat t z i) :=
  perSampleObj_le_ascentIter hf_smooth hf_diff hlam hη_pos hη_le t (zhat i) (z i)

/-- Strict monotonicity of `jointAscentIter` when `jointAscentIter ... t z ≠ z`
(`\label{lem:mpa_operators}` (iii)). -/
theorem exists_lt_perSampleObj_jointAscentIter_of_ne {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {t : ℕ} {zhat z : Fin B → E}
    (hne : jointAscentIter f_loss lam η zhat t z ≠ z) :
    ∃ i : Fin B, perSampleObj f_loss lam (zhat i) (z i) <
      perSampleObj f_loss lam (zhat i) (jointAscentIter f_loss lam η zhat t z i) := by
  have hi : ∃ i : Fin B, ascentIter f_loss lam η (zhat i) t (z i) ≠ z i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hi
  exact ⟨i, perSampleObj_lt_ascentIter_of_ne hf_smooth hf_diff hlam hη_pos hη_lt hi⟩

/-- Monotonicity of `ascentLimit` along `perSampleObj`. -/
theorem perSampleObj_le_ascentLimit [FiniteDimensional ℝ E] {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_an : AnalyticOnNhd ℝ f_loss Set.univ) {lam η : ℝ} (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat z : E) :
    perSampleObj f_loss lam zhat z ≤
      perSampleObj f_loss lam zhat (ascentLimit f_loss lam η zhat z) := by
  have hf_diff : Differentiable ℝ f_loss := fun x ↦ (hf_an x (mem_univ x)).differentiableAt
  have hF_cont : Continuous (perSampleObj f_loss lam zhat) :=
    continuousOn_univ.1 (analyticOnNhd_perSampleObj lam zhat hf_an).continuousOn
  have hlim := ascentIter_tendsto_ascentLimit hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat z
  have hF_lim : Tendsto
      (fun t : ℕ ↦ perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z))
      atTop (𝓝 (perSampleObj f_loss lam zhat (ascentLimit f_loss lam η zhat z))) :=
    hF_cont.continuousAt.tendsto.comp hlim
  exact ge_of_tendsto hF_lim (Eventually.of_forall fun t ↦
    perSampleObj_le_ascentIter hf_smooth hf_diff hlam.le hη_pos hη_lt.le t zhat z)

/-- Strict improvement of `ascentLimit` when `ascentLimit f_loss lam η zhat z ≠ z`. -/
theorem perSampleObj_lt_ascentLimit_of_ne [FiniteDimensional ℝ E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat z : E}
    (hne : ascentLimit f_loss lam η zhat z ≠ z) :
    perSampleObj f_loss lam zhat z <
      perSampleObj f_loss lam zhat (ascentLimit f_loss lam η zhat z) := by
  have hf_diff : Differentiable ℝ f_loss := fun x ↦ (hf_an x (mem_univ x)).differentiableAt
  have hF_cont : Continuous (perSampleObj f_loss lam zhat) :=
    continuousOn_univ.1 (analyticOnNhd_perSampleObj lam zhat hf_an).continuousOn
  have hstep_ne : ascentStep f_loss lam η zhat z ≠ z := by
    intro hfix
    have hstat : z ∈ stationarySet f_loss lam zhat := by
      have hsm : η • gradient (perSampleObj f_loss lam zhat) z = 0 := by
        simpa [ascentStep_def] using hfix
      exact mem_stationarySet_iff.2 ((smul_eq_zero.1 hsm).resolve_left hη_pos.ne')
    exact hne (ascentLimit_eq_self_of_mem_stationarySet η hstat)
  have h1 : perSampleObj f_loss lam zhat z <
      perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat 1 z) :=
    perSampleObj_lt_ascentIter_of_ne hf_smooth hf_diff hlam.le hη_pos hη_lt hstep_ne
  have hlim := ascentIter_tendsto_ascentLimit hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat z
  have hF_lim : Tendsto
      (fun t : ℕ ↦ perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z))
      atTop (𝓝 (perSampleObj f_loss lam zhat (ascentLimit f_loss lam η zhat z))) :=
    hF_cont.continuousAt.tendsto.comp hlim
  have hge : perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat 1 z) ≤
      perSampleObj f_loss lam zhat (ascentLimit f_loss lam η zhat z) :=
    ge_of_tendsto hF_lim (Filter.eventually_atTop.2 ⟨1, fun t ht ↦
      perSampleObj_ascentIter_monotone hf_smooth hf_diff hlam.le hη_pos hη_lt.le zhat z ht⟩)
  exact h1.trans_le hge

/-- Coordinatewise monotonicity of `jointAscentLimit` (`\label{lem:mpa_operators}` (iii)). -/
theorem perSampleObj_le_jointAscentLimit [FiniteDimensional ℝ E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat z : Fin B → E) (i : Fin B) :
    perSampleObj f_loss lam (zhat i) (z i) ≤
      perSampleObj f_loss lam (zhat i) (jointAscentLimit f_loss lam η zhat z i) :=
  perSampleObj_le_ascentLimit hf_lip hf_smooth hf_an hlam hη_pos hη_lt (zhat i) (z i)

/-- Strict monotonicity of `jointAscentLimit` when `jointAscentLimit ... z ≠ z`
(`\label{lem:mpa_operators}` (iii)). -/
theorem exists_lt_perSampleObj_jointAscentLimit_of_ne [FiniteDimensional ℝ E]
    {f_loss : E → ℝ} {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat z : Fin B → E}
    (hne : jointAscentLimit f_loss lam η zhat z ≠ z) :
    ∃ i : Fin B, perSampleObj f_loss lam (zhat i) (z i) <
      perSampleObj f_loss lam (zhat i) (jointAscentLimit f_loss lam η zhat z i) := by
  have hi : ∃ i : Fin B, ascentLimit f_loss lam η (zhat i) (z i) ≠ z i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hi
  exact ⟨i, perSampleObj_lt_ascentLimit_of_ne hf_lip hf_smooth hf_an hlam hη_pos hη_lt hi⟩

end OperatorProperties

/-! ### 3. Finite-Round and Exact MPA Finite Termination (`thm:mpa_finite`) -/

section MpaTermination

variable {B : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Finite-step MPA round iterates: `Z^(0) = zhat` and `Z^(r+1) = A^K(R(Z^(r)))`. -/
def mpaIter (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (K : ℕ) : ℕ → Fin B → E
  | 0 => zhat
  | r + 1 =>
    jointAscentIter f_loss lam η zhat K (reassignmentOp f_loss lam zhat
      (mpaIter f_loss lam η zhat K r))

/-- Final output `R(Z^(R))` of `R`-round finite-step MPA. -/
def mpaOutput (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (K R : ℕ) : Fin B → E :=
  reassignmentOp f_loss lam zhat (mpaIter f_loss lam η zhat K R)

/-- `mpaOutput` is always sample assignment-stationary. -/
theorem isSampleAssignmentStationary_mpaOutput (f_loss : E → ℝ) (lam η : ℝ)
    (zhat : Fin B → E) (K R : ℕ) :
    IsSampleAssignmentStationary f_loss lam zhat (mpaOutput f_loss lam η zhat K R) :=
  isSampleAssignmentStationary_reassignmentOp f_loss lam zhat _

/-- Every coordinate of `mpaOutput` dominates `perSampleObj f_loss lam (zhat i) (zhat j)` for
every empirical sample `zhat j`, requiring only smoothness and differentiability. -/
theorem perSampleObj_le_mpaOutput_any {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam)) (zhat : Fin B → E) (K R : ℕ) (i j : Fin B) :
    perSampleObj f_loss lam (zhat i) (zhat j) ≤
      perSampleObj f_loss lam (zhat i) (mpaOutput f_loss lam η zhat K R i) := by
  induction R with
  | zero => exact perSampleObj_le_reassignmentOp_any f_loss lam zhat zhat i j
  | succ R ih =>
    have h1 := ih
    have h2 : perSampleObj f_loss lam (zhat i) (mpaOutput f_loss lam η zhat K R i) ≤
        perSampleObj f_loss lam (zhat i) (mpaIter f_loss lam η zhat K (R + 1) i) :=
      perSampleObj_le_jointAscentIter hf_smooth hf_diff hlam hη_pos hη_le K zhat
        (mpaOutput f_loss lam η zhat K R) i
    have h3 : perSampleObj f_loss lam (zhat i) (mpaIter f_loss lam η zhat K (R + 1) i) ≤
        perSampleObj f_loss lam (zhat i) (mpaOutput f_loss lam η zhat K (R + 1) i) :=
      perSampleObj_le_reassignmentOp f_loss lam zhat _ i
    exact h1.trans (h2.trans h3)

/-- Exact MPA round iterates (`K = ∞`): `Z^(0) = zhat` and `Z^(r+1) = A^∞(R(Z^(r)))`. -/
def exactMpaIter (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) : ℕ → Fin B → E
  | 0 => zhat
  | r + 1 => jointAscentLimit f_loss lam η zhat
      (reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat r))

/-- Zero-round evaluation of `exactMpaIter`. -/
@[simp] theorem exactMpaIter_zero (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) :
    exactMpaIter f_loss lam η zhat 0 = zhat := rfl

/-- Successor-round evaluation of `exactMpaIter`. -/
@[simp] theorem exactMpaIter_succ (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (r : ℕ) :
    exactMpaIter f_loss lam η zhat (r + 1) =
      jointAscentLimit f_loss lam η zhat
        (reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat r)) := rfl

/-- Every positive-round exact MPA iterate belongs to `jointStationarySet`. -/
theorem exactMpaIter_mem_jointStationarySet [FiniteDimensional ℝ E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat : Fin B → E) {r : ℕ} (hr : 1 ≤ r) :
    exactMpaIter f_loss lam η zhat r ∈ jointStationarySet f_loss lam zhat := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact jointAscentLimit_mem_jointStationarySet hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat _

/-- Every positive-round exact MPA iterate dominates `perSampleObj f_loss lam (zhat i) (zhat j)`
for all `i, j : Fin B`. -/
theorem perSampleObj_le_exactMpaIter_any [FiniteDimensional ℝ E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat : Fin B → E) {r : ℕ} (hr : 1 ≤ r)
    (i j : Fin B) :
    perSampleObj f_loss lam (zhat i) (zhat j) ≤
      perSampleObj f_loss lam (zhat i) (exactMpaIter f_loss lam η zhat r i) := by
  induction r, hr using Nat.le_induction with
  | base =>
    exact (perSampleObj_le_reassignmentOp_any f_loss lam zhat zhat i j).trans
      (perSampleObj_le_jointAscentLimit hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat _ i)
  | succ r hr ih =>
    have h1 := perSampleObj_le_reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat r) i
    have h2 := perSampleObj_le_jointAscentLimit hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat
      (reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat r)) i
    exact ih.trans (h1.trans h2)

/-- Theorem: under smoothness, real analyticity, `0 < lam`, and
`0 < η < 2 / (L_zz + 2 * lam)`, the exact MPA iterates stabilize after at most
`1 + ∑ i : Fin B, (|f_i(M_i)| - 1)` rounds, and the terminal iterate is both stationary and
sample assignment-stationary. -/
theorem mpa_finite_termination [FiniteDimensional ℝ E] {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_an : AnalyticOnNhd ℝ f_loss Set.univ) {lam η : ℝ} (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat : Fin B → E) :
    ∃ R : ℕ, 1 ≤ R ∧
      R ≤ 1 + ∑ i : Fin B,
        ((finite_criticalValues_stationarySet hf_lip hf_an hlam (zhat i)).toFinset.card - 1) ∧
      (∀ r ≥ R, exactMpaIter f_loss lam η zhat r = exactMpaIter f_loss lam η zhat R) ∧
      exactMpaIter f_loss lam η zhat R ∈ jointStationarySet f_loss lam zhat ∧
      IsSampleAssignmentStationary f_loss lam zhat (exactMpaIter f_loss lam η zhat R) := by
  classical
  let zseq := exactMpaIter f_loss lam η zhat
  let S : Fin B → Finset ℝ := fun i ↦
    (finite_criticalValues_stationarySet hf_lip hf_an hlam (zhat i)).toFinset
  let Φ : ℕ → ℕ := fun r ↦ ∑ i : Fin B,
    ((S i).filter (fun v ↦ perSampleObj f_loss lam (zhat i) (zseq r i) < v)).card
  have hmem_S : ∀ r ≥ 1, ∀ i : Fin B,
      perSampleObj f_loss lam (zhat i) (zseq r i) ∈ S i := fun r hr i ↦
    (Set.Finite.mem_toFinset _).2 ⟨zseq r i,
      exactMpaIter_mem_jointStationarySet hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat hr i,
      rfl⟩
  have hΦ_init : Φ 1 ≤ ∑ i : Fin B, ((S i).card - 1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hssub : (S i).filter (fun v ↦ perSampleObj f_loss lam (zhat i) (zseq 1 i) < v) ⊂ S i :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq ↦ by
        have hm := hmem_S 1 le_rfl i
        rw [← heq, Finset.mem_filter] at hm
        exact lt_irrefl _ hm.2⟩
    exact Nat.le_sub_one_of_lt (Finset.card_lt_card hssub)
  have hmono_round : ∀ r : ℕ, ∀ i : Fin B,
      perSampleObj f_loss lam (zhat i) (zseq r i) ≤
        perSampleObj f_loss lam (zhat i) (zseq (r + 1) i) := fun r i ↦
    (perSampleObj_le_reassignmentOp f_loss lam zhat (zseq r) i).trans
      (perSampleObj_le_jointAscentLimit hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat _ i)
  have hstrict_round : ∀ r ≥ 1, zseq (r + 1) ≠ zseq r → ∃ i : Fin B,
      perSampleObj f_loss lam (zhat i) (zseq r i) <
        perSampleObj f_loss lam (zhat i) (zseq (r + 1) i) := by
    intro r hr hne
    by_cases hR : reassignmentOp f_loss lam zhat (zseq r) = zseq r
    · have hstat : zseq r ∈ jointStationarySet f_loss lam zhat :=
        exactMpaIter_mem_jointStationarySet hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat hr
      have hfix : zseq (r + 1) = zseq r := by
        rw [show zseq (r + 1) = jointAscentLimit f_loss lam η zhat
          (reassignmentOp f_loss lam zhat (zseq r)) from rfl, hR,
          jointAscentLimit_eq_self_of_mem_jointStationarySet η hstat]
      exact absurd hfix hne
    · obtain ⟨i, hi⟩ := exists_lt_perSampleObj_reassignmentOp_of_ne hR
      exact ⟨i, hi.trans_le
        (perSampleObj_le_jointAscentLimit hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat _ i)⟩
  have hΦ_drop : ∀ r ≥ 1, zseq (r + 1) ≠ zseq r → Φ (r + 1) < Φ r := by
    intro r hr hne
    obtain ⟨i₀, hi₀⟩ := hstrict_round r hr hne
    have hle : ∀ i ∈ Finset.univ,
        ((S i).filter (fun v ↦ perSampleObj f_loss lam (zhat i) (zseq (r + 1) i) < v)).card ≤
          ((S i).filter (fun v ↦ perSampleObj f_loss lam (zhat i) (zseq r i) < v)).card :=
      fun i _ ↦ Finset.card_le_card fun v hv ↦ by
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, (hmono_round r i).trans_lt hv.2⟩
    have hlt :
        ((S i₀).filter (fun v ↦ perSampleObj f_loss lam (zhat i₀) (zseq (r + 1) i₀) < v)).card <
          ((S i₀).filter (fun v ↦ perSampleObj f_loss lam (zhat i₀) (zseq r i₀) < v)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun v hv ↦ by
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, (hmono_round r i₀).trans_lt hv.2⟩, fun heq ↦ by
        have hm := hmem_S (r + 1) (Nat.le_succ_of_le hr) i₀
        have hmem1 : perSampleObj f_loss lam (zhat i₀) (zseq (r + 1) i₀) ∈
            (S i₀).filter (fun v ↦ perSampleObj f_loss lam (zhat i₀) (zseq r i₀) < v) :=
          Finset.mem_filter.2 ⟨hm, hi₀⟩
        rw [← heq, Finset.mem_filter] at hmem1
        exact lt_irrefl _ hmem1.2⟩)
    exact Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩
  have hdesc : ∀ k : ℕ, ∀ r ≥ 1, Φ r ≤ k →
      ∃ R : ℕ, r ≤ R ∧ R ≤ r + k ∧ zseq (R + 1) = zseq R := by
    intro k
    induction k with
    | zero =>
      intro r hr hk
      refine ⟨r, le_rfl, by omega, ?_⟩
      by_contra hne
      have := hΦ_drop r hr hne
      omega
    | succ k ih =>
      intro r hr hk
      by_cases hstop : zseq (r + 1) = zseq r
      · exact ⟨r, le_rfl, by omega, hstop⟩
      · have hdrop := hΦ_drop r hr hstop
        obtain ⟨R, hrR, hRb, hfix⟩ := ih (r + 1) (Nat.le_succ_of_le hr) (by omega)
        exact ⟨R, Nat.le_of_succ_le hrR, by omega, hfix⟩
  obtain ⟨R, h1R, hRb, hfix⟩ := hdesc (∑ i : Fin B, ((S i).card - 1)) 1 le_rfl hΦ_init
  have hconst : ∀ r ≥ R, zseq r = zseq R := fun r hr ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    clear hr
    induction d with
    | zero => rfl
    | succ d ih =>
      change exactMpaIter f_loss lam η zhat (R + d + 1) = zseq R
      rw [exactMpaIter_succ, show exactMpaIter f_loss lam η zhat (R + d) = zseq R from ih]
      exact hfix
  have hR_stat : zseq R ∈ jointStationarySet f_loss lam zhat :=
    exactMpaIter_mem_jointStationarySet hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat h1R
  have hR_assign : IsSampleAssignmentStationary f_loss lam zhat (zseq R) := by
    by_contra hnot
    have hR_ne : reassignmentOp f_loss lam zhat (zseq R) ≠ zseq R := fun h ↦
      hnot (h ▸ isSampleAssignmentStationary_reassignmentOp f_loss lam zhat (zseq R))
    obtain ⟨i, hi⟩ := exists_lt_perSampleObj_reassignmentOp_of_ne hR_ne
    have hlt : perSampleObj f_loss lam (zhat i) (zseq R i) <
        perSampleObj f_loss lam (zhat i) (zseq (R + 1) i) :=
      hi.trans_le
        (perSampleObj_le_jointAscentLimit hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat _ i)
    rw [hfix] at hlt
    exact lt_irrefl _ hlt
  exact ⟨R, h1R, by omega, hconst, hR_stat, hR_assign⟩

/-- Informal finite-termination theorem:
for `K = ∞`, the exact MPA iterates cease to change after finitely many rounds, landing in
both `jointStationarySet` and `IsSampleAssignmentStationary`. -/
theorem mpa_finite_termination_informal [FiniteDimensional ℝ E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat : Fin B → E) :
    ∃ R : ℕ, 1 ≤ R ∧
      (∀ r ≥ R, exactMpaIter f_loss lam η zhat r = exactMpaIter f_loss lam η zhat R) ∧
      exactMpaIter f_loss lam η zhat R ∈ jointStationarySet f_loss lam zhat ∧
      IsSampleAssignmentStationary f_loss lam zhat (exactMpaIter f_loss lam η zhat R) := by
  obtain ⟨R, h1R, _, hconst, hstat, hassign⟩ :=
    mpa_finite_termination hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat
  exact ⟨R, h1R, hconst, hstat, hassign⟩

end MpaTermination

/-! ### 4. Counterexample Showing `A^∞` Need Not Preserve Assignment-Stationarity -/

section MpaCaveats

private lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)

private lemma lipschitzWith_const_mul {c : ℝ} {K M : ℝ≥0} {f : ℝ → ℝ}
    (hc : 0 ≤ c) (hM : (M : ℝ) = c * K) (hf : LipschitzWith K f) :
    LipschitzWith M (fun x ↦ c * f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc, hM, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x y) hc

private lemma lipschitzWith_add_fn {K₁ K₂ K : ℝ≥0} {f g : ℝ → ℝ}
    (hK : (K : ℝ) = K₁ + K₂) (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g) :
    LipschitzWith K (fun x ↦ f x + g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  calc dist (f x + g x) (f y + g y)
    _ ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
    _ ≤ (K₁ : ℝ) * dist x y + K₂ * dist x y :=
        add_le_add (hf.dist_le_mul x y) (hg.dist_le_mul x y)
    _ = (K : ℝ) * dist x y := by rw [hK]; ring

private lemma lipschitzWith_sub_const (a : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ x - a) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]

private def caveatPsi (u : ℝ) : ℝ := (1 + u ^ 2)⁻¹

private lemma caveatPsi_analytic : AnalyticOnNhd ℝ caveatPsi Set.univ :=
  (analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).inv fun x _ ↦ (one_add_sq_pos x).ne'

private lemma hasDerivAt_caveatPsi (u : ℝ) :
    HasDerivAt caveatPsi (-2 * u / (1 + u ^ 2) ^ 2) u :=
  (((hasDerivAt_pow 2 u).const_add 1).inv (one_add_sq_pos u).ne').congr_deriv (by norm_num)

private lemma caveatPsi_lipschitz : LipschitzWith 1 caveatPsi := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hasDerivAt_caveatPsi u).differentiableAt)
    fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
    (hasDerivAt_caveatPsi u).deriv, abs_div, abs_of_pos (pow_pos (one_add_sq_pos u) 2)]
  refine (div_le_one (pow_pos (one_add_sq_pos u) 2)).2 ?_
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]

private lemma hasDerivAt_deriv_caveatPsi (u : ℝ) :
    HasDerivAt (deriv caveatPsi) ((6 * u ^ 2 - 2) / (1 + u ^ 2) ^ 3) u := by
  have heq : deriv caveatPsi = fun x : ℝ ↦ -2 * x / (1 + x ^ 2) ^ 2 :=
    funext fun x ↦ (hasDerivAt_caveatPsi x).deriv
  rw [heq]
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) u :=
    ((hasDerivAt_id u).const_mul (-2 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (4 * u * (1 + u ^ 2)) u :=
    (((hasDerivAt_pow 2 u).const_add 1).pow 2).congr_deriv (by norm_num; ring)
  exact (hnum.div hden (pow_pos (one_add_sq_pos u) 2).ne').congr_deriv
    (by field_simp [(one_add_sq_pos u).ne']; ring)

private lemma deriv_caveatPsi_lipschitz : LipschitzWith 6 (deriv caveatPsi) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_deriv_caveatPsi u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs,
    (hasDerivAt_deriv_caveatPsi u).deriv, abs_div, abs_of_pos (pow_pos (one_add_sq_pos u) 3)]
  refine (div_le_iff₀ (pow_pos (one_add_sq_pos u) 3)).2 ?_
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]

private def caveatLoss (x : ℝ) : ℝ := 2 * caveatPsi x + 50 * caveatPsi (x - 10)

private lemma caveatLoss_analytic : AnalyticOnNhd ℝ caveatLoss Set.univ :=
  (analyticOnNhd_const.mul caveatPsi_analytic).add
    (analyticOnNhd_const.mul (caveatPsi_analytic.comp
      (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)))

private lemma hasDerivAt_caveatLoss (x : ℝ) :
    HasDerivAt caveatLoss (2 * (-2 * x / (1 + x ^ 2) ^ 2) +
      50 * (-2 * (x - 10) / (1 + (x - 10) ^ 2) ^ 2)) x := by
  have h1 := (hasDerivAt_caveatPsi x).const_mul 2
  have hc := ((hasDerivAt_caveatPsi (x - 10)).comp x
    ((hasDerivAt_id x).sub_const 10)).const_mul 50
  exact ((h1.add hc).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [caveatLoss])

private lemma caveatLoss_lipschitz : LipschitzWith 52 caveatLoss := by
  have h1 : LipschitzWith 2 (fun x : ℝ ↦ 2 * caveatPsi x) :=
    lipschitzWith_const_mul (by norm_num) (by norm_num) caveatPsi_lipschitz
  have h2 : LipschitzWith 50 (fun x : ℝ ↦ 50 * caveatPsi (x - 10)) :=
    lipschitzWith_const_mul (by norm_num) (by norm_num)
      (caveatPsi_lipschitz.comp (lipschitzWith_sub_const 10))
  have heq : (fun x : ℝ ↦ 2 * caveatPsi x + 50 * caveatPsi (x - 10)) = caveatLoss := by
    ext x; simp [caveatLoss]
  rw [← heq]
  exact lipschitzWith_add_fn (by norm_num) h1 h2

private lemma caveatLoss_smooth : IsGradientLipschitz caveatLoss 312 := by
  have hgrad : gradient caveatLoss = fun x : ℝ ↦ 2 * deriv caveatPsi x +
      50 * deriv caveatPsi (x - 10) := by
    ext x
    rw [gradient_eq_deriv', (hasDerivAt_caveatLoss x).deriv,
      (hasDerivAt_caveatPsi x).deriv, (hasDerivAt_caveatPsi (x - 10)).deriv]
  rw [isGradientLipschitz_iff, hgrad]
  have h1 : LipschitzWith 12 (fun x : ℝ ↦ 2 * deriv caveatPsi x) :=
    lipschitzWith_const_mul (by norm_num) (by norm_num) deriv_caveatPsi_lipschitz
  have h2 : LipschitzWith 300 (fun x : ℝ ↦ 50 * deriv caveatPsi (x - 10)) :=
    lipschitzWith_const_mul (by norm_num) (by norm_num)
      (deriv_caveatPsi_lipschitz.comp (lipschitzWith_sub_const 10))
  exact lipschitzWith_add_fn (by norm_num) h1 h2

private lemma deriv_perSample_caveatLoss_10 (y : ℝ) :
    gradient (perSampleObj caveatLoss (1 / 10 : ℝ) 10) y =
      -4 * y / (1 + y ^ 2) ^ 2 +
        100 * (10 - y) / (1 + (10 - y) ^ 2) ^ 2 + (10 - y) / 5 := by
  rw [gradient_perSampleObj (1 / 10 : ℝ) 10 (hasDerivAt_caveatLoss y).differentiableAt,
    gradient_eq_deriv', (hasDerivAt_caveatLoss y).deriv, smul_eq_mul]
  have hsq : (y - 10) ^ 2 = (10 - y) ^ 2 := by ring
  rw [hsq]
  ring

private lemma deriv_perSample_caveatLoss_10_pos {y : ℝ} (hy3 : 3 ≤ y) (hy9 : y ≤ 9) :
    0 < gradient (perSampleObj caveatLoss (1 / 10 : ℝ) 10) y := by
  rw [deriv_perSample_caveatLoss_10]
  have h1 : 4 * y / (1 + y ^ 2) ^ 2 ≤ 36 / 100 := by
    have hsq : (9 : ℝ) ≤ y ^ 2 := by nlinarith
    have hden : (100 : ℝ) ≤ (1 + y ^ 2) ^ 2 := by nlinarith
    exact div_le_div₀ (by linarith) (by linarith) (by norm_num) hden
  have hneg : -(36 / 100 : ℝ) ≤ -4 * y / (1 + y ^ 2) ^ 2 := by
    rw [show -4 * y / (1 + y ^ 2) ^ 2 = -(4 * y / (1 + y ^ 2) ^ 2) by ring]
    linarith [h1]
  by_cases hy8 : y ≤ 8
  · have h2 : 0 ≤ 100 * (10 - y) / (1 + (10 - y) ^ 2) ^ 2 :=
      div_nonneg (by linarith) (pow_pos (one_add_sq_pos _) 2).le
    have h3 : (2 / 5 : ℝ) ≤ (10 - y) / 5 := by linarith
    linarith
  · push Not at hy8
    have hu1 : 1 ≤ 10 - y := by linarith
    have hu2 : 10 - y ≤ 2 := by linarith
    have h2 : (4 : ℝ) ≤ 100 * (10 - y) / (1 + (10 - y) ^ 2) ^ 2 := by
      have hsq : (10 - y) ^ 2 ≤ 4 := by nlinarith
      have hden : (1 + (10 - y) ^ 2) ^ 2 ≤ 25 := by nlinarith
      calc (4 : ℝ) = 100 * 1 / 25 := by norm_num
        _ ≤ 100 * (10 - y) / (1 + (10 - y) ^ 2) ^ 2 :=
            div_le_div₀ (by linarith) (by linarith) (pow_pos (one_add_sq_pos _) 2) hden
    have h3 : 0 ≤ (10 - y) / 5 := by linarith
    linarith

private lemma deriv_perSample_caveatLoss_10_neg {y : ℝ} (hy10 : 10 ≤ y) :
    gradient (perSampleObj caveatLoss (1 / 10 : ℝ) 10) y < 0 := by
  rw [deriv_perSample_caveatLoss_10]
  have h1 : -4 * y / (1 + y ^ 2) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (pow_pos (one_add_sq_pos _) 2)
  have h2 : 100 * (10 - y) / (1 + (10 - y) ^ 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_pos (one_add_sq_pos _) 2).le
  have h3 : (10 - y) / 5 ≤ 0 := by linarith
  linarith

/-- Remark: there exist a Lipschitz, gradient-Lipschitz, globally
real-analytic loss `f_loss : ℝ → ℝ`, penalty `lam > 0`, valid step size
`0 < η < 2 / (L_zz + 2 * lam)`, empirical batch `zhat : Fin 2 → ℝ`, and iterate `z : Fin 2 → ℝ`
such that `z' := reassignmentOp f_loss lam zhat z` is assignment-stationary, yet
`z'' := jointAscentLimit f_loss lam η zhat z'` lies in `jointStationarySet` and fails
`IsSampleAssignmentStationary` (while `reassignmentOp f_loss lam zhat z''` restores it). -/
theorem mpa_caveats_ascentLimit_not_assignmentStationary :
    ∃ (f_loss : ℝ → ℝ) (L_z L_zz : ℝ≥0) (lam η : ℝ) (zhat z : Fin 2 → ℝ),
      LipschitzWith L_z f_loss ∧ IsGradientLipschitz f_loss L_zz ∧
      AnalyticOnNhd ℝ f_loss Set.univ ∧ 0 < lam ∧ 0 < η ∧ η < 2 / ((L_zz : ℝ) + 2 * lam) ∧
      (let z' := reassignmentOp f_loss lam zhat z
       let z'' := jointAscentLimit f_loss lam η zhat z'
       IsSampleAssignmentStationary f_loss lam zhat z' ∧
       z'' ∈ jointStationarySet f_loss lam zhat ∧
       ¬ IsSampleAssignmentStationary f_loss lam zhat z'' ∧
       IsSampleAssignmentStationary f_loss lam zhat (reassignmentOp f_loss lam zhat z'')) := by
  let lam : ℝ := 1 / 10
  let η : ℝ := 1 / 200
  let zhat : Fin 2 → ℝ := ![-5000 / 10201, 10]
  let z : Fin 2 → ℝ := ![5, 0]
  refine ⟨caveatLoss, 52, 312, lam, η, zhat, z, caveatLoss_lipschitz, caveatLoss_smooth,
    caveatLoss_analytic, by norm_num [lam], by norm_num [η], by norm_num [lam, η], ?_⟩
  dsimp only
  let z' := reassignmentOp caveatLoss lam zhat z
  let z'' := jointAscentLimit caveatLoss lam η zhat z'
  have hfin : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by fin_cases j <;> simp
  have hz'0 : z' 0 = 0 := by
    have h01 : perSampleObj caveatLoss lam (zhat 0) (z 0) <
        perSampleObj caveatLoss lam (zhat 0) (z 1) := by
      norm_num [perSampleObj_def, caveatLoss, caveatPsi, lam, zhat, z]
    have hge := perSampleObj_le_reassignmentIndex caveatLoss lam zhat z 0 1
    rcases hfin (reassignmentIndex caveatLoss lam zhat z 0) with hj | hj
    · rw [hj] at hge; exact absurd hge (not_le_of_gt h01)
    · rw [show z' 0 = z (reassignmentIndex caveatLoss lam zhat z 0) from rfl, hj]
      rfl
  have hz'1 : z' 1 = 5 := by
    have h10 : perSampleObj caveatLoss lam (zhat 1) (z 1) <
        perSampleObj caveatLoss lam (zhat 1) (z 0) := by
      norm_num [perSampleObj_def, caveatLoss, caveatPsi, lam, zhat, z]
    have hge := perSampleObj_le_reassignmentIndex caveatLoss lam zhat z 1 0
    rcases hfin (reassignmentIndex caveatLoss lam zhat z 1) with hj | hj
    · rw [show z' 1 = z (reassignmentIndex caveatLoss lam zhat z 1) from rfl, hj]
      rfl
    · rw [hj] at hge; exact absurd hge (not_le_of_gt h10)
  have hz''0 : z'' 0 = 0 := by
    have hstat0 : (0 : ℝ) ∈ stationarySet caveatLoss lam (zhat 0) := by
      rw [mem_stationarySet_iff,
        gradient_perSampleObj lam (zhat 0) (hasDerivAt_caveatLoss 0).differentiableAt,
        gradient_eq_deriv', (hasDerivAt_caveatLoss 0).deriv, smul_eq_mul]
      norm_num [lam, zhat]
    simpa [z'', hz'0] using ascentLimit_eq_self_of_mem_stationarySet η hstat0
  have hz''_stat : z'' ∈ jointStationarySet caveatLoss lam zhat :=
    jointAscentLimit_mem_jointStationarySet caveatLoss_lipschitz caveatLoss_smooth
      caveatLoss_analytic (by norm_num [lam]) (by norm_num [η]) (by norm_num [lam, η]) zhat z'
  have hz''1_val : perSampleObj caveatLoss lam 10 5 ≤ perSampleObj caveatLoss lam 10 (z'' 1) := by
    have h := perSampleObj_le_ascentLimit caveatLoss_lipschitz caveatLoss_smooth
      caveatLoss_analytic (lam := lam) (η := η) (by norm_num [lam]) (by norm_num [η])
      (by norm_num [lam, η]) (zhat 1) (z' 1)
    simpa [z'', hz'1, zhat] using h
  have hz''1_stat : gradient (perSampleObj caveatLoss (1 / 10 : ℝ) 10) (z'' 1) = 0 := by
    have h := mem_stationarySet_iff.1 (hz''_stat 1)
    simpa [zhat, lam] using h
  have hz''1_gt9 : 9 < z'' 1 := by
    by_contra hle9
    push Not at hle9
    by_cases hle3 : z'' 1 ≤ 3
    · have hpsi1 : caveatPsi (z'' 1) ≤ 1 := by
        rw [caveatPsi]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (z'' 1)])
      have hpsi2 : caveatPsi (z'' 1 - 10) ≤ 1 / 50 := by
        rw [caveatPsi, inv_le_iff_one_le_mul₀ (one_add_sq_pos _)]
        nlinarith
      have hobj5 : perSampleObj caveatLoss lam 10 5 = -1 / 2 := by
        norm_num [perSampleObj_def, caveatLoss, caveatPsi, lam]
      have hobj_le : perSampleObj caveatLoss lam 10 (z'' 1) ≤ -19 / 10 := by
        rw [perSampleObj_def, caveatLoss, Real.norm_eq_abs, sq_abs]
        have hsq : (49 : ℝ) ≤ (z'' 1 - 10) ^ 2 := by nlinarith
        have hlam_eq : lam = 1 / 10 := rfl
        rw [hlam_eq]
        nlinarith
      linarith
    · push Not at hle3
      have hpos := deriv_perSample_caveatLoss_10_pos hle3.le hle9
      linarith
  have hz''1_lt10 : z'' 1 < 10 := by
    by_contra hge10
    push Not at hge10
    have hneg := deriv_perSample_caveatLoss_10_neg hge10
    linarith
  have hnot_assign : ¬ IsSampleAssignmentStationary caveatLoss lam zhat z'' := by
    intro hstat
    have h01 := hstat 0 1
    have h0_le : perSampleObj caveatLoss lam (zhat 0) (z'' 0) ≤ 3 := by
      rw [hz''0, perSampleObj_def, caveatLoss]
      have h1 : caveatPsi (0 - 10) ≤ 1 / 100 := by
        rw [caveatPsi, inv_le_iff_one_le_mul₀ (one_add_sq_pos _)]; norm_num
      have h0 : caveatPsi 0 = 1 := by norm_num [caveatPsi]
      rw [h0]
      have hsub : 2 * 1 + 50 * caveatPsi (0 - 10) - lam * ‖0 - zhat 0‖ ^ 2 ≤
          2 * 1 + 50 * (1 / 100) - 0 :=
        sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by norm_num)))
          (mul_nonneg (by norm_num [lam]) (sq_nonneg _))
      exact hsub.trans (by norm_num)
    have h1_gt : 3 < perSampleObj caveatLoss lam (zhat 0) (z'' 1) := by
      rw [perSampleObj_def, caveatLoss]
      have hpsi_pos : 0 < 2 * caveatPsi (z'' 1) :=
        mul_pos two_pos (inv_pos.2 (one_add_sq_pos _))
      have hpsi2 : 25 < 50 * caveatPsi (z'' 1 - 10) := by
        rw [caveatPsi]
        have hlt : 1 + (z'' 1 - 10) ^ 2 < 2 := by nlinarith
        have hinv : (1 / 2 : ℝ) < (1 + (z'' 1 - 10) ^ 2)⁻¹ :=
          (one_div (1 + (z'' 1 - 10) ^ 2) ▸ one_div_lt_one_div_of_lt (one_add_sq_pos _) hlt)
        linarith
      refine lt_of_lt_of_le (by norm_num : (3 : ℝ) < 25 - 121 / 10) (le_of_lt ?_)
      refine sub_lt_sub (hpsi2.trans (lt_add_of_pos_left _ hpsi_pos)) ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hz0 : zhat 0 = -5000 / 10201 := rfl
      have hbd : (z'' 1 - zhat 0) ^ 2 < 121 := by rw [hz0]; nlinarith
      have hlam_eq : lam = 1 / 10 := rfl
      rw [hlam_eq]
      nlinarith
    linarith
  exact ⟨isSampleAssignmentStationary_reassignmentOp caveatLoss lam zhat z, hz''_stat,
    hnot_assign, isSampleAssignmentStationary_reassignmentOp caveatLoss lam zhat z''⟩

end MpaCaveats

end Papers.arxiv_2609_31363

end
