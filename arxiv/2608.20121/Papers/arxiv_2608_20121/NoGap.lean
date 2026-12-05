module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20121.Duality

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Barrier-Certificate Probability Bounds and Zero-Gap Tightness for Hitting Probability

This module formalizes (in Lean with standard axioms) the probabilistic barrier-certificate
bound and the zero-gap tightness theorem of `sn-article.tex`:
- the first-hitting stopping time `firstHittingTime` of the unsafe set `K` along `trajectory`,
  its attainment on compact intervals when `K` is closed (`trajectory_firstHittingTime_mem`), and
  its Borel measurability (`measurable_firstHittingTime`);
- attainment of the finite-horizon hitting probability by a feasible stopping-time tuple in the
  infinite-dimensional measure program (`feasible_of_hitsSet`,
  `worstCaseHittingProb_le_measureProgramOpt`,
  `measureProgramSet_nonempty_iff_worstCaseHittingSet_nonempty`);
- monotonicity of feasible functional test functions along admissible trajectories and the
  resulting probabilistic barrier-certificate upper bound on the finite-horizon hitting
  probability (`antitoneOn_eval_trajectory_of_lieDeriv_nonpos`,
  `hittingProb_le_functionalProgram`, `worstCaseHittingProb_le_functionalProgramOpt`);
- backward-flow Liouville transport (`measureProgram_le_hittingProb`) and the resulting zero-gap
  equality (`measureProgramOptEReal_eq_worstCaseHittingProbEReal`,
  `measureProgramOpt_eq_worstCaseHittingProb`, and
  `functionalProgramOpt_eq_worstCaseHittingProb`).

## Main declarations

- `Papers.arxiv_2608_20121.firstHittingTime`,
  `Papers.arxiv_2608_20121.trajectory_firstHittingTime_mem`,
  `Papers.arxiv_2608_20121.measurable_firstHittingTime`: first-hitting stopping time,
  entry-point attainment, and Borel measurability.
- `Papers.arxiv_2608_20121.feasible_of_hitsSet`,
  `Papers.arxiv_2608_20121.worstCaseHittingProb_le_measureProgramOpt`,
  `Papers.arxiv_2608_20121.measureProgramSet_nonempty_iff_worstCaseHittingSet_nonempty`:
  measure-program relaxation of the finite-horizon hitting probability.
- `Papers.arxiv_2608_20121.antitoneOn_eval_trajectory_of_lieDeriv_nonpos`,
  `Papers.arxiv_2608_20121.hitsSet_indicator_le_functional_rhs`,
  `Papers.arxiv_2608_20121.hittingProb_le_functionalProgram`,
  `Papers.arxiv_2608_20121.worstCaseHittingProb_le_functionalProgramOpt`: probabilistic
  barrier-certificate upper bound.
- `Papers.arxiv_2608_20121.measureProgram_le_hittingProb`,
  `Papers.arxiv_2608_20121.measureProgramOptEReal_eq_worstCaseHittingProbEReal`,
  `Papers.arxiv_2608_20121.measureProgramOpt_eq_worstCaseHittingProb`,
  `Papers.arxiv_2608_20121.functionalProgramOpt_eq_worstCaseHittingProb`: zero-gap tightness
  for the finite-horizon hitting probability.

## Source correspondence

- `sn-article.tex`: `\label{theorem:no_gap}`,
  `\label{sec:functional_program}`.

## Formalization Notes

- In `\label{theorem:no_gap}` of `arXiv:2608.20121v1`, the tightness identity `P* = 𝔓*` holds
  for the finite-horizon trajectory hitting probability `worstCaseHittingProb` (where each
  initial state `x₀` stops at its own state-dependent first-hitting time `firstHittingTime`),
  rather than the single-time supremum `worstCaseFixedTimeProb` of `\label{prob:main}` where a
  single deterministic time `τ ∈ [0, T]` is shared across the entire initial distribution `μ₀`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. First-Hitting Stopping Time -/

/-- First-hitting time of the unsafe set `K` along `trajectory T X f x₀` over `[0, T]`,
defaulting to `T` when the trajectory never enters `K` on `[0, T]`. -/
def firstHittingTime {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) : ℝ :=
  @ite _ (hitsSet T X K f x₀) (Classical.propDecidable _)
    (sInf {t ∈ Icc 0 T | trajectory T X f x₀ t ∈ K}) T

/-- Defining equality for `firstHittingTime`. -/
theorem firstHittingTime_def {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    firstHittingTime T X K f x₀ =
      @ite _ (hitsSet T X K f x₀) (Classical.propDecidable _)
        (sInf {t ∈ Icc 0 T | trajectory T X f x₀ t ∈ K}) T := by
  rfl

/-- Pointwise evaluation formula for `firstHittingTime`. -/
@[simp, grind =]
theorem firstHittingTime_apply {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    firstHittingTime T X K f x₀ =
      @ite _ (hitsSet T X K f x₀) (Classical.propDecidable _)
        (sInf {t ∈ Icc 0 T | trajectory T X f x₀ t ∈ K}) T := by
  rfl

/-- Formula for `firstHittingTime` when the trajectory enters `K` on `[0, T]`. -/
@[grind =]
theorem firstHittingTime_of_hitsSet {n : ℕ} {T : ℝ} {X K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {x₀ : StateSpace n} (h : hitsSet T X K f x₀) :
    firstHittingTime T X K f x₀ = sInf {t ∈ Icc 0 T | trajectory T X f x₀ t ∈ K} := by
  classical
  rw [firstHittingTime_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Formula for `firstHittingTime` when the trajectory never enters `K` on `[0, T]`. -/
@[grind =]
theorem firstHittingTime_of_not_hitsSet {n : ℕ} {T : ℝ} {X K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {x₀ : StateSpace n} (h : ¬hitsSet T X K f x₀) :
    firstHittingTime T X K f x₀ = T := by
  classical
  rw [firstHittingTime_def, ite_eq_right_iff.mpr fun hhit ↦ absurd hhit h]

/-- For `0 ≤ T`, the first-hitting time always lies in `[0, T]`. -/
theorem firstHittingTime_mem_Icc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    firstHittingTime T X K f x₀ ∈ Icc 0 T := by
  by_cases h : hitsSet T X K f x₀
  · rw [firstHittingTime_of_hitsSet h]
    obtain ⟨t₀, ht₀, ht₀K⟩ := (hitsSet_iff T X K f x₀).mp h
    have hbdd : BddBelow {t ∈ Icc 0 T | trajectory T X f x₀ t ∈ K} := ⟨0, fun _ ht ↦ ht.1.1⟩
    exact ⟨le_csInf ⟨t₀, ht₀, ht₀K⟩ fun _ ht ↦ ht.1.1,
      (csInf_le hbdd ⟨ht₀, ht₀K⟩).trans ht₀.2⟩
  · rw [firstHittingTime_of_not_hitsSet h]
    exact ⟨hT, le_rfl⟩

/-- Any time `t ∈ [0, T]` at which `trajectory T X f x₀ t ∈ K` upper-bounds `firstHittingTime`. -/
theorem firstHittingTime_le_of_mem {n : ℕ} {T t : ℝ} {X K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {x₀ : StateSpace n}
    (ht : t ∈ Icc 0 T) (hmem : trajectory T X f x₀ t ∈ K) :
    firstHittingTime T X K f x₀ ≤ t := by
  have h : hitsSet T X K f x₀ := (hitsSet_iff T X K f x₀).mpr ⟨t, ht, hmem⟩
  rw [firstHittingTime_of_hitsSet h]
  exact csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ ⟨ht, hmem⟩

/-- When `K` is closed and `hitsSet T X K f x₀` holds, the trajectory lies in `K` at
`firstHittingTime T X K f x₀`. -/
theorem trajectory_firstHittingTime_mem {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X K : Set (StateSpace n)} (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K) {x₀ : StateSpace n} (h : hitsSet T X K f x₀) :
    trajectory T X f x₀ (firstHittingTime T X K f x₀) ∈ K := by
  rw [firstHittingTime_of_hitsSet h]
  let S : Set ℝ := {t ∈ Icc 0 T | trajectory T X f x₀ t ∈ K}
  have hcont : ContinuousOn (trajectory T X f x₀) (Icc 0 T) :=
    (continuousOn_trajectory hT hX hf).comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, mem_univ x₀⟩
  have hS_eq : S = Icc 0 T ∩ (trajectory T X f x₀) ⁻¹' K := rfl
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ ht ↦ ht.1
  obtain ⟨t₀, ht₀, ht₀K⟩ := (hitsSet_iff T X K f x₀).mp h
  exact (hS_cpt.sInf_mem ⟨t₀, ht₀, ht₀K⟩).2

/-- When `K` is closed, `trajectory T X f x₀ (firstHittingTime T X K f x₀) ∈ K` is equivalent to
`hitsSet T X K f x₀`. -/
theorem trajectory_firstHittingTime_mem_iff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X K : Set (StateSpace n)} (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K) {x₀ : StateSpace n} :
    trajectory T X f x₀ (firstHittingTime T X K f x₀) ∈ K ↔ hitsSet T X K f x₀ :=
  ⟨fun hmem ↦ (hitsSet_iff T X K f x₀).mpr
    ⟨firstHittingTime T X K f x₀, firstHittingTime_mem_Icc hT X K f x₀, hmem⟩,
    trajectory_firstHittingTime_mem hT hX hf hK⟩

private lemma isClosed_setOf_hitsUpTo {n : ℕ} {T s : ℝ} (hT : 0 ≤ T) (hsT : s ≤ T)
    {X K : Set (StateSpace n)} (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K) :
    IsClosed {x₀ | ∃ t ∈ Icc 0 s, trajectory T X f x₀ t ∈ K} := by
  have : CompactSpace (Icc (0 : ℝ) s) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : Icc (0 : ℝ) s × StateSpace n → StateSpace n := fun p ↦ trajectory T X f p.2 p.1.1
  have hg : Continuous g := (continuousOn_trajectory hT hX hf).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun p ↦ ⟨⟨p.1.2.1, p.1.2.2.trans hsT⟩, mem_univ _⟩
  have himg : {x₀ | ∃ t ∈ Icc 0 s, trajectory T X f x₀ t ∈ K} = Prod.snd '' (g ⁻¹' K) := by
    ext x₀
    simp [g]
  rw [himg]
  exact isClosedMap_snd_of_compactSpace _ (hK.preimage hg)

/-- When `K` is closed, the first-hitting time `firstHittingTime T X K f` is Borel measurable. -/
theorem measurable_firstHittingTime {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X K : Set (StateSpace n)} (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K) :
    Measurable (firstHittingTime T X K f) := by
  refine measurable_of_Iic fun s ↦ ?_
  by_cases hsT : T ≤ s
  · have heq : firstHittingTime T X K f ⁻¹' Iic s = Set.univ :=
      eq_univ_of_forall fun x₀ ↦ (firstHittingTime_mem_Icc hT X K f x₀).2.trans hsT
    rw [heq]
    exact MeasurableSet.univ
  · push Not at hsT
    by_cases hs0 : s < 0
    · have heq : firstHittingTime T X K f ⁻¹' Iic s = ∅ :=
        eq_empty_of_forall_notMem fun x₀ hx₀ ↦
          not_lt_of_ge ((firstHittingTime_mem_Icc hT X K f x₀).1.trans hx₀) hs0
      rw [heq]
      exact MeasurableSet.empty
    · push Not at hs0
      have heq : firstHittingTime T X K f ⁻¹' Iic s =
          {x₀ | ∃ t ∈ Icc 0 s, trajectory T X f x₀ t ∈ K} := by
        ext x₀
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
        constructor
        · intro hle
          have hhit : hitsSet T X K f x₀ := by
            by_contra hnhit
            rw [firstHittingTime_of_not_hitsSet hnhit] at hle
            linarith
          exact ⟨firstHittingTime T X K f x₀,
            ⟨(firstHittingTime_mem_Icc hT X K f x₀).1, hle⟩,
            trajectory_firstHittingTime_mem hT hX hf hK hhit⟩
        · rintro ⟨t, ht, hmem⟩
          exact (firstHittingTime_le_of_mem ⟨ht.1, ht.2.trans hsT.le⟩ hmem).trans ht.2
      rw [heq]
      exact (isClosed_setOf_hitsUpTo hT hsT.le hX hf hK).measurableSet

/-! ### 2. Measure-Program Attainment of Hitting Probability -/

/-- Stopping at `firstHittingTime` embeds any feasible initial measure `μ₀` into a feasible tuple
of the measure program whose objective equals `μ₀.real {x₀ | hitsSet T X K f x₀}`. -/
theorem feasible_of_hitsSet {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hK : IsClosed K) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} (hμ₀ : IsFeasibleInitMeasure X₀ A b μ₀) :
    IsMeasureProgramFeasible T X X₀ K f A b μ₀
      (occupationMeasureStop T (firstHittingTime T X K f) X f μ₀)
      (terminalMeasureStop T (firstHittingTime T X K f) X f μ₀)
      ((projX (terminalMeasureStop T (firstHittingTime T X K f) X f μ₀)).restrict K) ∧
      ((projX (terminalMeasureStop T (firstHittingTime T X K f) X f μ₀)).restrict K).real
        Set.univ = μ₀.real {x₀ | hitsSet T X K f x₀} := by
  let τ : StateSpace n → ℝ := firstHittingTime T X K f
  have hμ₀_supp : SupportedOn X₀ μ₀ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hμ₀ |>.1
  have hτ_meas : Measurable τ := measurable_firstHittingTime hT hX hf hK
  have hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T := fun x₀ _ ↦ firstHittingTime_mem_Icc hT X K f x₀
  have hterm_supp : SupportedOn (Icc 0 T ×ˢ X) (terminalMeasureStop T τ X f μ₀) :=
    supportedOn_terminalMeasureStop hT hX hf hinv hμ₀_supp hτ_meas hτ_mem
  have : IsFiniteMeasure (terminalMeasureStop T τ X f μ₀) := hterm_supp.isFiniteMeasure
  refine ⟨(isMeasureProgramFeasible_iff T X X₀ K f A b μ₀ _ _ _).mpr
    ⟨hμ₀, supportedOn_occupationMeasureStop hT hX hf hinv hμ₀_supp hτ_meas, hterm_supp,
      supportedOn_restrict hK.measurableSet,
      (isWeakLiouville_iff T X f μ₀ _ _).mpr fun _ hv ↦
        liouville_weak_stop_of_contDiff hT hX hf hinv hμ₀_supp hτ_meas hτ_mem hv,
      Measure.restrict_le_self⟩, ?_⟩
  rw [measureReal_restrict_apply_univ, projX_real_apply _ hK.measurableSet,
    terminalMeasureStop_univ_prod hμ₀_supp hτ_meas hτ_mem hK.measurableSet]
  congr 1
  ext x₀
  exact trajectory_firstHittingTime_mem_iff hT hX hf hK

/-- Every achievable finite-horizon hitting probability belongs to `measureProgramSet`. -/
theorem worstCaseHittingSet_subset_measureProgramSet {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} :
    worstCaseHittingSet T X X₀ K f A b ⊆ measureProgramSet T X X₀ K f A b := by
  intro p hp
  obtain ⟨μ₀, hμ₀, rfl⟩ := mem_worstCaseHittingSet_iff.mp hp
  obtain ⟨hfeas, hobj⟩ := feasible_of_hitsSet hT hX hf hinv hK hμ₀
  exact mem_measureProgramSet_iff.mpr ⟨μ₀, _, _, _, hfeas, hobj.symm⟩

/-- The measure program upper-bounds the worst-case finite-horizon hitting probability. -/
theorem worstCaseHittingProb_le_measureProgramOpt {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProb T X X₀ K f A b ≤ measureProgramOpt T X X₀ K f A b := by
  rw [worstCaseHittingProb_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (measureProgramOpt_nonneg T X X₀ K f A b)
  rw [measureProgramOpt_def]
  exact le_csSup (measureProgramSet_bddAbove T X X₀ K f A b)
    (worstCaseHittingSet_subset_measureProgramSet hT hX hf hinv hK hp)

/-- The `EReal`-valued measure program upper-bounds the `EReal`-valued worst-case hitting
probability. -/
theorem worstCaseHittingProbEReal_le_measureProgramOptEReal {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProbEReal T X X₀ K f A b ≤ measureProgramOptEReal T X X₀ K f A b := by
  rw [worstCaseHittingProbEReal_def, measureProgramOptEReal_def]
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact le_sSup ⟨p, worstCaseHittingSet_subset_measureProgramSet hT hX hf hinv hK hp, rfl⟩

/-- Under forward invariance and closedness of `K`, feasibility of the measure program is
equivalent to feasibility of the initial moment constraints (`worstCaseHittingSet.Nonempty`). -/
theorem measureProgramSet_nonempty_iff_worstCaseHittingSet_nonempty {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} :
    (measureProgramSet T X X₀ K f A b).Nonempty ↔
      (worstCaseHittingSet T X X₀ K f A b).Nonempty := by
  constructor
  · rintro ⟨_, hp⟩
    obtain ⟨μ₀, _, _, _, hfeas, _⟩ := mem_measureProgramSet_iff.mp hp
    have hμ₀ := (isMeasureProgramFeasible_iff T X X₀ K f A b μ₀ _ _ _).mp hfeas |>.1
    exact ⟨μ₀.real {x₀ | hitsSet T X K f x₀},
      mem_worstCaseHittingSet_iff.mpr ⟨μ₀, hμ₀, rfl⟩⟩
  · exact Set.Nonempty.mono (worstCaseHittingSet_subset_measureProgramSet hT hX hf hinv hK)

/-! ### 3. Barrier-Certificate Upper Bound on Hitting Probability -/

private lemma subset_of_isInvariantOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    (hinv : IsInvariantOn T X X₀ f) : X₀ ⊆ X := by
  intro x₀ hx₀
  obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv x₀ hx₀
  obtain ⟨_, h0, hmem, _⟩ := (isTrajectoryOn_iff T X f x₀ γ).mp hγ
  exact h0 ▸ hmem 0 ⟨le_rfl, hT⟩

/-- If `ω` is `C^1` and has nonpositive Lie derivative on `[0, T] × X`, then `ω` is nonincreasing
along every trajectory starting in `X₀`. -/
theorem antitoneOn_eval_trajectory_of_lieDeriv_nonpos {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {x₀ : StateSpace n} (hx₀ : x₀ ∈ X₀) {ω : ℝ × StateSpace n → ℝ} (hω : ContDiff ℝ 1 ω)
    (hlie : ∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) :
    AntitoneOn (fun t ↦ ω (t, trajectory T X f x₀ t)) (Icc 0 T) := by
  have hderiv : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ω (s, trajectory T X f x₀ s))
        (lieDeriv f ω t (trajectory T X f x₀ t)) t :=
    fun t ht ↦ hasDerivAt_comp_trajectory_of_invariant hT hX hf hinv hx₀ ht
      isOpen_univ (subset_univ _) hω.contDiffOn
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have htIcc : t ∈ Icc 0 T := interior_subset ht
  rw [(hderiv t htIcc).deriv]
  exact hlie (t, trajectory T X f x₀ t) ⟨htIcc, trajectory_mem_of_mem hT hX hf hinv hx₀ htIcc⟩

/-- Pointwise indicator bound from a feasible barrier certificate `(ω, γ, ν)` at any `x₀ ∈ X₀`. -/
theorem hitsSet_indicator_le_functional_rhs {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {A : Finset (Fin n →₀ ℕ)} {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hfunc : IsFunctionalProgramFeasible T X X₀ K f A ω γ ν)
    {x₀ : StateSpace n} (hx₀ : x₀ ∈ X₀) :
    {x₀ | hitsSet T X K f x₀}.indicator (fun _ ↦ (1 : ℝ)) x₀ ≤
      -ν - ∑ α ∈ A, γ α * spaceMonomial α x₀ := by
  obtain ⟨hω_cd, hω_K, hω_X, hω_lie, hω_init⟩ :=
    (isFunctionalProgramFeasible_iff T X X₀ K f A ω γ ν).mp hfunc
  have hinit_le : ω (0, x₀) ≤ -ν - ∑ α ∈ A, γ α * spaceMonomial α x₀ := by
    linarith [hω_init x₀ hx₀]
  by_cases hhit : x₀ ∈ {x₀ | hitsSet T X K f x₀}
  · rw [indicator_of_mem hhit]
    obtain ⟨t, ht, htK⟩ := (hitsSet_iff T X K f x₀).mp hhit
    have hant := antitoneOn_eval_trajectory_of_lieDeriv_nonpos hT hX hf hinv hx₀ hω_cd hω_lie
    have hstep : ω (t, trajectory T X f x₀ t) ≤ ω (0, x₀) := by
      simpa [trajectory_init] using hant ⟨le_rfl, hT⟩ ht ht.1
    exact (hω_K (t, trajectory T X f x₀ t) ⟨ht, htK⟩).trans (hstep.trans hinit_le)
  · rw [indicator_of_notMem hhit]
    have hx₀X : x₀ ∈ X := subset_of_isInvariantOn hT hinv hx₀
    exact (hω_X (0, x₀) ⟨⟨le_rfl, hT⟩, hx₀X⟩).trans hinit_le

/-- Every feasible barrier certificate `(ω, γ, ν)` of the functional program upper-bounds the
hitting probability under any feasible initial measure `μ₀`. -/
theorem hittingProb_le_functionalProgram {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} (hμ₀ : IsFeasibleInitMeasure X₀ A b μ₀)
    {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hfunc : IsFunctionalProgramFeasible T X X₀ K f A ω γ ν) :
    μ₀.real {x₀ | hitsSet T X K f x₀} ≤ functionalObj A b γ ν := by
  obtain ⟨hμ₀_supp, _, hμ₀_mom⟩ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hμ₀
  have : IsFiniteMeasure μ₀ := hμ₀_supp.isFiniteMeasure
  have hH : MeasurableSet {x₀ | hitsSet T X K f x₀} := measurableSet_setOf_hitsSet hT hX hf hK
  have hμ₀_X : SupportedOn X μ₀ := hμ₀_supp.mono (subset_of_isInvariantOn hT hinv)
  let rhs : StateSpace n → ℝ := fun x₀ ↦ -ν - ∑ α ∈ A, γ α * spaceMonomial α x₀
  have hterm_int : ∀ α ∈ A, Integrable (fun x₀ ↦ γ α * spaceMonomial α x₀) μ₀ := fun α _ ↦
    hμ₀_X.integrable_of_continuousOn hX
      (continuous_const.mul (continuous_spaceMonomial α)).continuousOn
  have hrhs_int : Integrable rhs μ₀ :=
    (integrable_const (-ν)).sub (integrable_finsetSum A hterm_int)
  have hrhs_eq : ∫ x₀, rhs x₀ ∂μ₀ = functionalObj A b γ ν := by
    simp only [rhs, integral_sub (integrable_const (-ν)) (integrable_finsetSum A hterm_int),
      integral_const, smul_eq_mul, hμ₀.measureReal_univ, one_mul,
      integral_finsetSum A hterm_int, integral_const_mul, functionalObj_apply]
    rw [Finset.sum_congr rfl fun α hα ↦ by rw [hμ₀_mom α hα]]
  calc μ₀.real {x₀ | hitsSet T X K f x₀}
      = ∫ x₀, {x₀ | hitsSet T X K f x₀}.indicator (fun _ ↦ (1 : ℝ)) x₀ ∂μ₀ := by
          rw [integral_indicator_const _ hH, smul_eq_mul, mul_one]
    _ ≤ ∫ x₀, rhs x₀ ∂μ₀ := by
          refine integral_mono_ae ((integrable_indicator_iff hH).mpr integrableOn_const)
            hrhs_int ?_
          filter_upwards [ae_iff.mpr hμ₀_supp.compl_eq_zero] with x₀ hx₀
          exact hitsSet_indicator_le_functional_rhs hT hX hf hinv hfunc hx₀
    _ = functionalObj A b γ ν := hrhs_eq

/-- When feasible, the worst-case hitting probability is bounded above by the optimal value of
the functional program. -/
theorem worstCaseHittingProb_le_functionalProgramOpt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (worstCaseHittingSet T X X₀ K f A b).Nonempty) :
    worstCaseHittingProb T X X₀ K f A b ≤ functionalProgramOpt T X X₀ K f A b := by
  rw [functionalProgramOpt_def]
  refine le_csInf (functionalProgramSet_nonempty T X X₀ K f A b) ?_
  intro c hc
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := mem_functionalProgramSet_iff.mp hc
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨μ₀₀, hμ₀₀, rfl⟩ := mem_worstCaseHittingSet_iff.mp hp₀
  rw [worstCaseHittingProb_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (measureReal_nonneg.trans (hittingProb_le_functionalProgram hT hX hf hinv hK hμ₀₀ hfunc))
  obtain ⟨μ₀, hμ₀, rfl⟩ := mem_worstCaseHittingSet_iff.mp hp
  exact hittingProb_le_functionalProgram hT hX hf hinv hK hμ₀ hfunc

/-- Unconditional barrier-certificate upper bound in `EReal` on the worst-case hitting
probability. -/
theorem worstCaseHittingProbEReal_le_functionalProgramOptEReal {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProbEReal T X X₀ K f A b ≤ functionalProgramOptEReal T X X₀ K f A b := by
  rw [worstCaseHittingProbEReal_def, functionalProgramOptEReal_def]
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨μ₀, hμ₀, rfl⟩ := mem_worstCaseHittingSet_iff.mp hp
  refine le_sInf ?_
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := mem_functionalProgramSet_iff.mp hc
  exact EReal.coe_le_coe_iff.mpr (hittingProb_le_functionalProgram hT hX hf hinv hK hμ₀ hfunc)

/-! ### 4. Backward-Flow Transport and Zero-Gap Tightness -/

private lemma continuous_iteratedFDeriv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E} (hG : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G)) (k : ℕ) :
    Continuous (fun q : ℝ × E ↦ iteratedFDeriv ℝ k (G q.1) q.2) := by
  have heq : (fun q : ℝ × E ↦ iteratedFDeriv ℝ k (G q.1) q.2) =
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ ℝ E)) ∘
        iteratedFDeriv ℝ k (Function.uncurry G) := by
    ext1 q
    have hfun : G q.1 = (fun z : ℝ × E ↦ Function.uncurry G ((q.1, 0) + z)) ∘
        ContinuousLinearMap.inr ℝ ℝ E := by
      ext y
      simp [Function.uncurry]
    have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E ↦ Function.uncurry G ((q.1, 0) + z)) :=
      hG.comp (contDiff_const.add contDiff_id)
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hshift q.2 (by simp),
      iteratedFDeriv_comp_add_left]
    simp [ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  rw [heq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
    (hG.continuous_iteratedFDeriv (by simp))

private lemma exists_fderiv_slice_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E} (hG : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G))
    (hcpt : HasCompactSupport (Function.uncurry G)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ p, ‖fderiv ℝ (G σ) p‖ ≤ M := by
  obtain ⟨C, hC⟩ := (hcpt.fderiv ℝ).exists_bound_of_continuous (hG.continuous_fderiv (by simp))
  have hinr : ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
  refine ⟨max C 0, le_max_right _ _, fun σ p ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry G) (σ, p) :=
    hG.differentiable (by simp) (σ, p)
  have hfderiv : fderiv ℝ (G σ) p =
      (fderiv ℝ (Function.uncurry G) (σ, p)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hdiff.hasFDerivAt.comp p (hasFDerivAt_prodMk_right σ p)).fderiv
  rw [hfderiv]
  calc ‖(fderiv ℝ (Function.uncurry G) (σ, p)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
      ≤ ‖fderiv ℝ (Function.uncurry G) (σ, p)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * 1 := mul_le_mul (hC (σ, p)) hinr (norm_nonneg _) ((norm_nonneg _).trans (hC (σ, p)))
    _ ≤ max C 0 := by rw [mul_one]; exact le_max_left _ _

private lemma exists_smooth_backwardFlow {n : ℕ} {T δ : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} {f F : ℝ → StateSpace n → StateSpace n}
    (hExt : HasCutoffExtension T X f δ F) :
    ∃ β : ℝ × StateSpace n → StateSpace n,
      ContDiff ℝ (⊤ : ℕ∞) β ∧
      ∀ t ∈ Icc (-δ / 2) (T + δ / 2), ∀ x : StateSpace n,
        β (t, x) = ODE.nonautFlow F (-δ) (T + δ) t x 0 := by
  have hδ : 0 < δ := (hasCutoffExtension_iff T X f δ F).mp hExt |>.1
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := hExt.contDiff_uncurry
  have hF_cpt : HasCompactSupport (Function.uncurry F) :=
    (hasCutoffExtension_iff T X f δ F).mp hExt |>.2.2.2.1
  obtain ⟨k, hk_cd, hk_id, hk_zero, _⟩ :=
    TauCeti.exists_contDiff_cutoff_id (r := T + δ / 2) (R := T + δ) (by positivity) (by linarith)
  obtain ⟨ρ, hρ_cd, _, hρ_one, hρ_cpt, _⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let G : ℝ → (ℝ × StateSpace n) → (ℝ × StateSpace n) :=
    fun σ p ↦ (0, -(ρ σ * k p.1) • F ((1 - σ) * k p.1) p.2)
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G) := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (ℝ × StateSpace n) ↦
        ((1 - q.1) * k q.2.1, q.2.2)) :=
      (((contDiff_const.sub contDiff_fst).mul
        (hk_cd.comp (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd))
    have hcoef : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (ℝ × StateSpace n) ↦ -(ρ q.1 * k q.2.1)) :=
      ((hρ_cd.comp contDiff_fst).mul (hk_cd.comp (contDiff_fst.comp contDiff_snd))).neg
    exact contDiff_const.prodMk (hcoef.smul (hF_cd.comp harg))
  have hG_cpt : HasCompactSupport (Function.uncurry G) := by
    let KG : Set (ℝ × (ℝ × StateSpace n)) :=
      tsupport ρ ×ˢ (Metric.closedBall (0 : ℝ) (T + δ) ×ˢ
        (Prod.snd '' tsupport (Function.uncurry F)))
    have hKG : IsCompact KG :=
      hρ_cpt.isCompact.prod ((isCompact_closedBall (0 : ℝ) (T + δ)).prod
        (hF_cpt.isCompact.image continuous_snd))
    refine HasCompactSupport.intro hKG fun ⟨σ, t, x⟩ hnot ↦ ?_
    by_cases hσ : σ ∈ tsupport ρ
    · by_cases ht : t ∈ Metric.closedBall (0 : ℝ) (T + δ)
      · have hx : x ∉ Prod.snd '' tsupport (Function.uncurry F) :=
          fun hx ↦ hnot ⟨hσ, ht, hx⟩
        have hF0 : F ((1 - σ) * k t) x = 0 :=
          image_eq_zero_of_notMem_tsupport (f := Function.uncurry F)
            (x := ((1 - σ) * k t, x)) fun hmem ↦ hx ⟨_, hmem, rfl⟩
        simp [Function.uncurry, G, hF0]
      · have ht' : T + δ ≤ |t| := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
          exact ht.le
        simp [Function.uncurry, G, hk_zero t ht']
    · simp [Function.uncurry, G, image_eq_zero_of_notMem_tsupport hσ]
  obtain ⟨MG, _, hMG_deriv⟩ := exists_fderiv_slice_bound hG_cd hG_cpt
  have hG_lip : ∀ σ : ℝ, ∀ p q, ‖G σ p - G σ q‖ ≤ MG * ‖p - q‖ := fun σ p q ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z)
      (fun z _ ↦ hMG_deriv σ z) (mem_univ q) (mem_univ p)
  have hflow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × StateSpace n ↦ ODE.nonautFlow G 0 1 0 p 1) :=
    ODE.contDiff_infty_nonautFlow ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (fun σ _ ↦ hG_cd.comp (contDiff_const.prodMk contDiff_id))
      (fun m ↦ (continuous_iteratedFDeriv_slice hG_cd m).continuousOn)
      (fun σ _ p ↦ hMG_deriv σ p)
  refine ⟨fun p ↦ (ODE.nonautFlow G 0 1 0 p 1).2, contDiff_snd.comp hflow_cd, ?_⟩
  intro t ht x
  have hkt : k t = t := hk_id t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨KF, _, hF_lip⟩ := hExt.exists_lipschitz_bound
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (-δ) (T + δ) ×ˢ Set.univ) :=
    hExt.continuous_uncurry.continuousOn
  have ht_ab : t ∈ Icc (-δ) (T + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlin_mem : ∀ σ ∈ Icc (0 : ℝ) 1, (1 - σ) * t ∈ Ioo (-δ) (T + δ) := fun σ hσ ↦ by
    have h1 : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2
    have h2 : 1 - σ ≤ 1 := sub_le_self 1 hσ.1
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  let Γ : ℝ → ℝ × StateSpace n :=
    fun σ ↦ (t, ODE.nonautFlow F (-δ) (T + δ) t x ((1 - σ) * t))
  have hΓ_cont : ContinuousOn Γ (Icc 0 1) :=
    continuousOn_const.prodMk ((ODE.continuousOn_nonautFlow ht_ab hF_cont
      (fun τ _ ↦ hF_lip τ) x).comp
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
      fun σ hσ ↦ Ioo_subset_Icc_self (hlin_mem σ hσ))
  have hΓ_init : Γ 0 = (t, x) := by
    simp [Γ, ODE.nonautFlow_init F ht_ab x]
  have hΓ_deriv : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivAt Γ (G σ (Γ σ)) σ := fun σ hσ ↦ by
    have hσ_Icc : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ
    have hρ1 : ρ σ = 1 := interior_subset (hρ_one hσ_Icc)
    have hlin_d : HasDerivAt (fun s : ℝ ↦ (1 - s) * t) (-t) σ := by
      simpa using ((hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_id σ)).mul_const t
    have hflow_d := ODE.hasDerivAt_nonautFlow ht_ab hF_cont (fun τ _ ↦ hF_lip τ) x
      (hlin_mem σ hσ_Icc)
    have hsnd_d : HasDerivAt (fun s : ℝ ↦ (Γ s).2)
        ((-t) • F ((1 - σ) * t) (Γ σ).2) σ :=
      hflow_d.scomp σ hlin_d
    simpa [G, Γ, hρ1, hkt] using (hasDerivAt_const σ t).prodMk hsnd_d
  have hEq := ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, zero_le_one⟩
    hG_cd.continuous.continuousOn (fun σ _ ↦ hG_lip σ) hΓ_cont hΓ_init hΓ_deriv
    ⟨zero_le_one, le_rfl⟩
  simpa [Γ] using (congrArg Prod.snd hEq).symm

private lemma lieDeriv_comp_backwardFlow_eq_zero {n : ℕ} {T δ : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} {f F : ℝ → StateSpace n → StateSpace n}
    (hExt : HasCutoffExtension T X f δ F)
    {β : ℝ × StateSpace n → StateSpace n} (hβ_cd : ContDiff ℝ (⊤ : ℕ∞) β)
    (hβ_eq : ∀ t ∈ Icc (-δ / 2) (T + δ / 2), ∀ x : StateSpace n,
      β (t, x) = ODE.nonautFlow F (-δ) (T + δ) t x 0)
    {φ : StateSpace n → ℝ} (hφ : ContDiff ℝ 1 φ)
    {t : ℝ} {x : StateSpace n} (ht : t ∈ Icc 0 T) (hx : x ∈ X) :
    lieDeriv f (φ ∘ β) t x = 0 := by
  have hδ : 0 < δ := (hasCutoffExtension_iff T X f δ F).mp hExt |>.1
  obtain ⟨KF, _, hF_lip⟩ := hExt.exists_lipschitz_bound
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (-δ) (T + δ) ×ˢ Set.univ) :=
    hExt.continuous_uncurry.continuousOn
  have ht_ab : t ∈ Icc (-δ) (T + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht_oo : t ∈ Ioo (-δ) (T + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0_ab : (0 : ℝ) ∈ Icc (-δ) (T + δ) := ⟨by linarith, by linarith⟩
  let η : ℝ → StateSpace n := ODE.nonautFlow F (-δ) (T + δ) t x
  have hη_init : η t = x := ODE.nonautFlow_init F ht_ab x
  have hη_deriv : HasDerivAt η (f t (η t)) t := by
    have hd := ODE.hasDerivAt_nonautFlow ht_ab hF_cont (fun τ _ ↦ hF_lip τ) x ht_oo
    have hEq := hExt.eqOn_prod (t, x) ⟨ht_ab, hx⟩
    simpa [η, hη_init, hEq] using hd
  have hv_cd : ContDiff ℝ 1 (φ ∘ β) := hφ.comp (hβ_cd.of_le (by simp))
  have hd1 : HasDerivAt (fun s ↦ (φ ∘ β) (s, η s)) (lieDeriv f (φ ∘ β) t (η t)) t :=
    hasDerivAt_comp_trajectory hη_deriv (hv_cd.differentiable one_ne_zero (t, η t))
  have hev : (fun s ↦ (φ ∘ β) (s, η s)) =ᶠ[𝓝 t]
      fun _ ↦ φ (ODE.nonautFlow F (-δ) (T + δ) t x 0) := by
    filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -δ / 2 < t)
      (by linarith [ht.2] : t < T + δ / 2)] with s hs
    have hs_half : s ∈ Icc (-δ / 2) (T + δ / 2) := Ioo_subset_Icc_self hs
    have hs_ab : s ∈ Icc (-δ) (T + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [Function.comp_apply, hβ_eq s hs_half (η s), η]
    rw [ODE.nonautFlow_comp ht_ab hs_ab h0_ab hF_cont (fun τ _ ↦ hF_lip τ) x]
  have hd0 : HasDerivAt (fun s ↦ (φ ∘ β) (s, η s)) 0 t :=
    (hasDerivAt_const t _).congr_of_eventuallyEq hev
  rw [hη_init] at hd1
  exact hd1.unique hd0

private lemma integral_indicator_backwardFlow_eq {n : ℕ} {T δ : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} {f F : ℝ → StateSpace n → StateSpace n}
    (hExt : HasCutoffExtension T X f δ F)
    {β : ℝ × StateSpace n → StateSpace n} (hβ_cd : ContDiff ℝ (⊤ : ℕ∞) β)
    (hβ_eq : ∀ t ∈ Icc (-δ / 2) (T + δ / 2), ∀ x : StateSpace n,
      β (t, x) = ODE.nonautFlow F (-δ) (T + δ) t x 0)
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ_T]
    (hμ : SupportedOn (Icc 0 T ×ˢ X) μ)
    (hliouv : IsWeakLiouville T X f μ₀ μ μ_T)
    {C : Set (StateSpace n)} (hC : IsCompact C) :
    ∫ z, C.indicator (fun _ ↦ (1 : ℝ)) (β z) ∂μ_T =
      ∫ x, C.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ := by
  have hδ : 0 < δ := (hasCutoffExtension_iff T X f δ F).mp hExt |>.1
  have hβ0 : ∀ x : StateSpace n, β (0, x) = x := fun x ↦ by
    rw [hβ_eq 0 ⟨by linarith, by linarith⟩ x]
    exact ODE.nonautFlow_init F ⟨by linarith, by linarith⟩ x
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  have hex : ∀ m : ℕ, ∃ φ : StateSpace n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ range φ ⊆ Icc 0 1 ∧ C ⊆ interior (φ ⁻¹' {1}) ∧
      tsupport φ ⊆ Metric.thickening (1 / ((m : ℝ) + 1)) C := fun m ↦ by
    obtain ⟨φ, hφ_cd, hφ_rng, hφ_one, _, hφ_ts⟩ :=
      hC.exists_contDiff_cutoff Metric.isOpen_thickening
        (Metric.self_subset_thickening (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) C)
    exact ⟨φ, hφ_cd, hφ_rng, hφ_one, hφ_ts⟩
  choose φ hφ_cd hφ_rng hφ_one hφ_ts using hex
  have hφ_bound : ∀ m y, ‖φ m y‖ ≤ 1 := fun m y ↦ by
    have hr := hφ_rng m (mem_range_self y)
    rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  have hφ_lim : ∀ y, Tendsto (fun m ↦ φ m y) atTop
      (𝓝 (C.indicator (fun _ ↦ (1 : ℝ)) y)) := fun y ↦ by
    by_cases hy : y ∈ C
    · have h1 : ∀ m, φ m y = 1 := fun m ↦ interior_subset (hφ_one m hy)
      simp [hy, h1]
    · have hd : 0 < Metric.infDist y C := (hC.isClosed.notMem_iff_infDist_pos hCne).mp hy
      have hmul : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * Metric.infDist y C) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hd
      have hev : ∀ᶠ m in atTop, φ m y = 0 := by
        filter_upwards [hmul.eventually_gt_atTop 1] with m hm
        refine image_eq_zero_of_notMem_tsupport fun hts ↦ ?_
        have hth := Metric.mem_thickening_iff_infDist_lt hCne |>.mp (hφ_ts m hts)
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hth
        linarith
      simpa [hy] using tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
  have h_eq : ∀ m : ℕ, ∫ z, φ m (β z) ∂μ_T = ∫ x, φ m x ∂μ₀ := fun m ↦ by
    have hv_cd : ContDiff ℝ 1 (φ m ∘ β) :=
      ((hφ_cd m).of_le (by simp)).comp (hβ_cd.of_le (by simp))
    have hL := (isWeakLiouville_iff T X f μ₀ μ μ_T).mp hliouv (φ m ∘ β) hv_cd
    have hocc0 : ∫ z, lieDeriv f (φ m ∘ β) z.1 z.2 ∂μ = 0 := by
      have hae : (fun z : ℝ × StateSpace n ↦ lieDeriv f (φ m ∘ β) z.1 z.2) =ᵐ[μ]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_iff.mpr hμ.compl_eq_zero] with z hz
        exact lieDeriv_comp_backwardFlow_eq_zero hT hExt hβ_cd hβ_eq
          ((hφ_cd m).of_le (by simp)) hz.1 hz.2
      simp [integral_congr_ae hae]
    simp only [Function.comp_apply, hβ0, hocc0, sub_eq_zero] at hL
    exact hL
  have htend_T : Tendsto (fun m ↦ ∫ z, φ m (β z) ∂μ_T) atTop
      (𝓝 (∫ z, C.indicator (fun _ ↦ (1 : ℝ)) (β z) ∂μ_T)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ ((hφ_cd m).continuous.comp hβ_cd.continuous).measurable.aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ Eventually.of_forall fun z ↦ hφ_bound m (β z))
      (Eventually.of_forall fun z ↦ hφ_lim (β z))
  have htend_0 : Tendsto (fun m ↦ ∫ x, φ m x ∂μ₀) atTop
      (𝓝 (∫ x, C.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hφ_cd m).continuous.measurable.aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ Eventually.of_forall fun x ↦ hφ_bound m x)
      (Eventually.of_forall hφ_lim)
  exact tendsto_nhds_unique htend_T (htend_0.congr fun m ↦ (h_eq m).symm)

/-- For any feasible tuple `(μ₀, μ, μ_T, μ_a)` of the measure program, the auxiliary mass
`μ_a.real Set.univ` never exceeds the hitting probability `μ₀.real {x₀ | hitsSet T X K f x₀}`. -/
theorem measureProgram_le_hittingProb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsClosed K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)}
    (hfeas : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    μ_a.real Set.univ ≤ μ₀.real {x₀ | hitsSet T X K f x₀} := by
  obtain ⟨hμ₀, hμ, hμ_T, hμ_a, hliouv, hdom⟩ :=
    (isMeasureProgramFeasible_iff T X X₀ K f A b μ₀ μ μ_T μ_a).mp hfeas
  obtain ⟨hμ₀_supp, _, _⟩ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hμ₀
  have : IsFiniteMeasure μ₀ := hμ₀_supp.isFiniteMeasure
  have : IsFiniteMeasure μ_T := hμ_T.isFiniteMeasure
  have : IsFiniteMeasure μ_a := hμ_a.isFiniteMeasure
  obtain ⟨δ, F, hExt⟩ := exists_cutoffExtension hT hX hf
  have hδ : 0 < δ := (hasCutoffExtension_iff T X f δ F).mp hExt |>.1
  obtain ⟨β, hβ_cd, hβ_eq⟩ := exists_smooth_backwardFlow hT hExt
  have hβ_meas : Measurable β := hβ_cd.continuous.measurable
  have hX₀_int : ∫ z, X₀.indicator (fun _ ↦ (1 : ℝ)) (β z) ∂μ_T = 1 := by
    rw [integral_indicator_backwardFlow_eq hT hExt hβ_cd hβ_eq hμ hliouv hX₀,
      integral_indicator_const _ hX₀.isClosed.measurableSet, smul_eq_mul, mul_one,
      hμ₀_supp.measureReal_self, hfeas.measureReal_init]
  have hβ_in_X₀ : ∀ᵐ z ∂μ_T, β z ∈ X₀ := by
    have hind_meas : MeasurableSet (β ⁻¹' X₀) := hX₀.isClosed.measurableSet.preimage hβ_meas
    have hind_int : Integrable (fun z ↦ X₀.indicator (fun _ ↦ (1 : ℝ)) (β z)) μ_T :=
      ((integrable_indicator_iff hind_meas).mpr integrableOn_const)
    have hzero : ∫ z, (1 - X₀.indicator (fun _ ↦ (1 : ℝ)) (β z)) ∂μ_T = 0 := by
      rw [integral_sub (integrable_const 1) hind_int, integral_const, smul_eq_mul, mul_one,
        hfeas.measureReal_terminal, hX₀_int, sub_self]
    have hnonneg : ∀ z, 0 ≤ 1 - X₀.indicator (fun _ ↦ (1 : ℝ)) (β z) := fun z ↦ by
      by_cases hz : β z ∈ X₀ <;> simp [hz]
    have hae0 := (integral_eq_zero_iff_of_nonneg hnonneg
      ((integrable_const 1).sub hind_int)).mp hzero
    filter_upwards [hae0] with z hz
    by_contra hnot
    simp [hnot] at hz
  let H : Set (StateSpace n) := {x₀ | hitsSet T X K f x₀}
  have hH_closed : IsClosed H := isClosed_setOf_hitsSet hT hX hf hK
  let S : Set (StateSpace n) := X₀ ∩ H
  have hS_cpt : IsCompact S := hX₀.inter_right hH_closed
  obtain ⟨KF, _, hF_lip⟩ := hExt.exists_lipschitz_bound
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (-δ) (T + δ) ×ˢ Set.univ) :=
    hExt.continuous_uncurry.continuousOn
  have h0_ab : (0 : ℝ) ∈ Icc (-δ) (T + δ) := ⟨by linarith, by linarith⟩
  have hpt : ∀ᵐ z ∂μ_T, ((Set.univ : Set ℝ) ×ˢ K).indicator (fun _ ↦ (1 : ℝ)) z ≤
      S.indicator (fun _ ↦ (1 : ℝ)) (β z) := by
    filter_upwards [ae_iff.mpr hμ_T.compl_eq_zero, hβ_in_X₀] with ⟨t, x⟩ ⟨ht, _⟩ hx₀
    by_cases hxK : (t, x) ∈ (Set.univ : Set ℝ) ×ˢ K
    · rw [indicator_of_mem hxK]
      obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv (β (t, x)) hx₀
      have ht_half : t ∈ Icc (-δ / 2) (T + δ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_ab : t ∈ Icc (-δ) (T + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htraj : trajectory T X f (β (t, x)) t = x := by
        rw [trajectory_eq_of_hasCutoffExtension hT hX hf hExt hγ ht, hβ_eq t ht_half x]
        exact ODE.nonautFlow_inv ht_ab h0_ab hF_cont (fun τ _ ↦ hF_lip τ) x
      have hmemK : trajectory T X f (β (t, x)) t ∈ K := by
        rw [htraj]
        exact hxK.2
      have hmemS : β (t, x) ∈ S :=
        ⟨hx₀, (hitsSet_iff T X K f (β (t, x))).mpr ⟨t, ht, hmemK⟩⟩
      rw [indicator_of_mem hmemS]
    · rw [indicator_of_notMem hxK]
      by_cases hm : β (t, x) ∈ S <;> simp [hm]
  have hK_meas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ K) :=
    MeasurableSet.univ.prod hK.measurableSet
  have hS_pre : MeasurableSet (β ⁻¹' S) := hS_cpt.isClosed.measurableSet.preimage hβ_meas
  calc μ_a.real Set.univ
      = μ_a.real K := hμ_a.measureReal_self.symm
    _ ≤ (projX μ_T).real K :=
        ENNReal.toReal_mono (measure_ne_top (projX μ_T) K) (hdom K)
    _ = μ_T.real ((Set.univ : Set ℝ) ×ˢ K) := projX_real_apply μ_T hK.measurableSet
    _ = ∫ z, ((Set.univ : Set ℝ) ×ˢ K).indicator (fun _ ↦ (1 : ℝ)) z ∂μ_T := by
        rw [integral_indicator_const _ hK_meas, smul_eq_mul, mul_one]
    _ ≤ ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) (β z) ∂μ_T :=
        integral_mono_ae ((integrable_indicator_iff hK_meas).mpr integrableOn_const)
          ((integrable_indicator_iff hS_pre).mpr integrableOn_const) hpt
    _ = ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ :=
        integral_indicator_backwardFlow_eq hT hExt hβ_cd hβ_eq hμ hliouv hS_cpt
    _ = ∫ x, H.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr hμ₀_supp.compl_eq_zero] with x hx
        by_cases hxH : x ∈ H <;> simp [S, hx, hxH]
    _ = μ₀.real H := by
        rw [integral_indicator_const _ hH_closed.measurableSet, smul_eq_mul, mul_one]

/-- The real-valued optimum of the measure program never exceeds the worst-case hitting
probability. -/
theorem measureProgramOpt_le_worstCaseHittingProb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsClosed K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOpt T X X₀ K f A b ≤ worstCaseHittingProb T X X₀ K f A b := by
  rw [measureProgramOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (worstCaseHittingProb_nonneg T X X₀ K f A b)
  obtain ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩ := mem_measureProgramSet_iff.mp hp
  have hμ₀ := (isMeasureProgramFeasible_iff T X X₀ K f A b μ₀ μ μ_T μ_a).mp hfeas |>.1
  have hle := measureProgram_le_hittingProb hT hX hX₀ hK hf hinv hfeas
  rw [worstCaseHittingProb_def]
  exact hle.trans (le_csSup (worstCaseHittingSet_bddAbove T X X₀ K f A b)
    (mem_worstCaseHittingSet_iff.mpr ⟨μ₀, hμ₀, rfl⟩))

/-- The `EReal`-valued optimum of the measure program never exceeds the `EReal`-valued worst-case
hitting probability. -/
theorem measureProgramOptEReal_le_worstCaseHittingProbEReal {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsClosed K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOptEReal T X X₀ K f A b ≤ worstCaseHittingProbEReal T X X₀ K f A b := by
  rw [measureProgramOptEReal_def, worstCaseHittingProbEReal_def]
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩ := mem_measureProgramSet_iff.mp hp
  have hμ₀ := (isMeasureProgramFeasible_iff T X X₀ K f A b μ₀ μ μ_T μ_a).mp hfeas |>.1
  exact le_trans (EReal.coe_le_coe_iff.mpr
      (measureProgram_le_hittingProb hT hX hX₀ hK hf hinv hfeas))
    (le_sSup ⟨μ₀.real {x₀ | hitsSet T X K f x₀},
      mem_worstCaseHittingSet_iff.mpr ⟨μ₀, hμ₀, rfl⟩, rfl⟩)

/-- Unconditional zero-gap tightness in `EReal`: the infinite-dimensional measure program
coincides with the worst-case finite-horizon hitting probability. -/
theorem measureProgramOptEReal_eq_worstCaseHittingProbEReal {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOptEReal T X X₀ K f A b = worstCaseHittingProbEReal T X X₀ K f A b :=
  le_antisymm
    (measureProgramOptEReal_le_worstCaseHittingProbEReal hT hX hX₀ hK.isClosed hf hinv A b)
    (worstCaseHittingProbEReal_le_measureProgramOptEReal hT hX hf hinv hK.isClosed A b)

/-- Zero-gap tightness in `ℝ`: when the measure program is feasible, its optimal value coincides
with the worst-case finite-horizon hitting probability. -/
theorem measureProgramOpt_eq_worstCaseHittingProb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    measureProgramOpt T X X₀ K f A b = worstCaseHittingProb T X X₀ K f A b := by
  have h := measureProgramOptEReal_eq_worstCaseHittingProbEReal hT hX hX₀ hK hf hinv A b
  have hne_hit := (measureProgramSet_nonempty_iff_worstCaseHittingSet_nonempty hT hX hf hinv
    hK.isClosed).mp hne
  rw [measureProgramOptEReal_eq_coe hne, worstCaseHittingProbEReal_eq_coe hne_hit] at h
  exact EReal.coe_injective h

/-- Unconditional zero-gap equality in `EReal` between the dual functional barrier program and
the worst-case finite-horizon hitting probability. -/
theorem functionalProgramOptEReal_eq_worstCaseHittingProbEReal {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K)
    (hKX : K ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    functionalProgramOptEReal T X X₀ K f A b = worstCaseHittingProbEReal T X X₀ K f A b :=
  (measureProgramOptEReal_eq_functionalProgramOptEReal hT hX hX₀
    (subset_of_isInvariantOn hT hinv) hK hKX hf A b).symm.trans
    (measureProgramOptEReal_eq_worstCaseHittingProbEReal hT hX hX₀ hK hf hinv A b)

/-- Zero-gap equality in `ℝ` between the dual functional barrier program and the worst-case
finite-horizon hitting probability when the measure program is feasible. -/
theorem functionalProgramOpt_eq_worstCaseHittingProb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K)
    (hKX : K ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    functionalProgramOpt T X X₀ K f A b = worstCaseHittingProb T X X₀ K f A b :=
  (measureProgramOpt_eq_functionalProgramOpt hT hX hX₀
    (subset_of_isInvariantOn hT hinv) hK hKX hf hne).symm.trans
    (measureProgramOpt_eq_worstCaseHittingProb hT hX hX₀ hK hf hinv hne)

end

end Papers.arxiv_2608_20121
