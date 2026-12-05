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

public import Papers.arxiv_2608_20121.Ambiguity
public import Papers.arxiv_2608_20121.TimeVaryingDuality

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Zero-Gap Tightness for Time-Dependent Unsafe Regions

This module formalizes (in Lean with standard Lean axioms) first-hitting measurability,
probabilistic barrier-certificate upper bounds, backward-flow Liouville transport, and zero-gap
tightness for time-dependent unsafe sets `K_xt` (`\label{theorem:no_gap}`, `\label{ex:3}` Case 3)
in `sn-article.tex`:
- closedness and measurability of the time-varying hitting set and `timeVaryingFirstHittingTime`
  (`isClosed_setOf_timeVaryingHitsSet`, `measurableSet_setOf_timeVaryingHitsSet`,
  `timeVaryingFirstHittingTime_mem_Icc`, `trajectory_timeVaryingFirstHittingTime_mem_iff`,
  `measurable_timeVaryingFirstHittingTime`);
- stopping-time embedding into the time-varying measure program (`feasible_of_timeVaryingHitsSet`,
  `timeVaryingHittingSet_subset_timeVaryingMeasureSet`,
  `timeVaryingMeasureSet_nonempty_iff_timeVaryingHittingSet_nonempty`);
- barrier-certificate upper bounds via `antitoneOn_eval_trajectory_of_lieDeriv_nonpos`
  (`timeVaryingHitsSet_indicator_le_functional_rhs`,
  `timeVaryingHittingProb_le_functionalProgram`,
  `timeVaryingWorstCaseHittingProb_le_timeVaryingFunctionalOpt`);
- backward-flow Liouville transport (`timeVaryingMeasure_le_hittingProb`) and zero-gap equality
  for the measure and functional programs
  (`timeVaryingMeasureOpt_eq_timeVaryingWorstCaseHittingProb`,
  `timeVaryingMeasureOptEReal_eq_timeVaryingWorstCaseHittingProbEReal`,
  `timeVaryingFunctionalOpt_eq_timeVaryingWorstCaseHittingProb`,
  `timeVaryingFunctionalOptEReal_eq_timeVaryingWorstCaseHittingProbEReal`).

## Main declarations

- `Papers.arxiv_2608_20121.timeVaryingWorstCaseHittingProbEReal`: `EReal`-valued optimal value.
- `Papers.arxiv_2608_20121.feasible_of_timeVaryingHitsSet`,
  `Papers.arxiv_2608_20121.timeVaryingMeasureSet_nonempty_iff_timeVaryingHittingSet_nonempty`:
  stopping-time attainment and feasibility equivalence.
- `Papers.arxiv_2608_20121.timeVaryingHitsSet_indicator_le_functional_rhs`,
  `Papers.arxiv_2608_20121.timeVaryingHittingProb_le_functionalProgram`,
  `Papers.arxiv_2608_20121.timeVaryingWorstCaseHittingProb_le_timeVaryingFunctionalOpt`:
  time-varying barrier-certificate upper bounds.
- `Papers.arxiv_2608_20121.timeVaryingMeasure_le_hittingProb`,
  `Papers.arxiv_2608_20121.timeVaryingMeasureOpt_le_timeVaryingWorstCaseHittingProb`,
  `Papers.arxiv_2608_20121.timeVaryingMeasureOpt_eq_timeVaryingWorstCaseHittingProb`,
  `Papers.arxiv_2608_20121.timeVaryingMeasureOptEReal_eq_timeVaryingWorstCaseHittingProbEReal`,
  `Papers.arxiv_2608_20121.timeVaryingFunctionalOpt_eq_timeVaryingWorstCaseHittingProb`,
  `Papers.arxiv_2608_20121.timeVaryingFunctionalOptEReal_eq_timeVaryingWorstCaseHittingProbEReal`:
  backward-flow transport and zero-gap tightness.

## Source correspondence

- `sn-article.tex`: `\label{theorem:no_gap}`, `\label{ex:3}`
  Case 3.

## Formalization Notes

- For time-dependent unsafe sets `K_xt`, zero-gap tightness holds for any closed `K_xt` under the
  domination constraint `μ_a ≤ μ_T` on `[0, T] × X` against the state-dependent stopping-time
  hitting probability (`timeVaryingHitsSet`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Hitting-Probability Bounds and First-Hitting Measurability -/

/-- Every achievable time-varying hitting probability lies in `[0, 1]`. -/
theorem timeVaryingHittingSet_subset_Icc {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingHittingSet T X X₀ K_xt f A b ⊆ Icc 0 1 := by
  rintro p hp; obtain ⟨μ₀, hμ₀, rfl⟩ := mem_timeVaryingHittingSet_iff.mp hp
  have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `timeVaryingHittingSet` is bounded above by `1`. -/
theorem timeVaryingHittingSet_bddAbove {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    BddAbove (timeVaryingHittingSet T X X₀ K_xt f A b) :=
  ⟨1, fun _ hp ↦ (timeVaryingHittingSet_subset_Icc T X X₀ K_xt f A b hp).2⟩

/-- `timeVaryingWorstCaseHittingProb` is nonnegative. -/
theorem timeVaryingWorstCaseHittingProb_nonneg {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b := by
  rw [timeVaryingWorstCaseHittingProb_def]
  exact Real.sSup_nonneg fun _ hp ↦ (timeVaryingHittingSet_subset_Icc T X X₀ K_xt f A b hp).1

/-- The `EReal`-valued worst-case hitting probability for a time-dependent unsafe set `K_xt`. -/
def timeVaryingWorstCaseHittingProbEReal {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : EReal :=
  sSup ((fun p : ℝ ↦ (p : EReal)) '' timeVaryingHittingSet T X X₀ K_xt f A b)

/-- Defining equality for `timeVaryingWorstCaseHittingProbEReal`. -/
theorem timeVaryingWorstCaseHittingProbEReal_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingWorstCaseHittingProbEReal T X X₀ K_xt f A b =
      sSup ((fun p : ℝ ↦ (p : EReal)) '' timeVaryingHittingSet T X X₀ K_xt f A b) := by
  rfl

private lemma isClosed_setOf_timeVaryingHitsUpTo {n : ℕ} {T s : ℝ} (hT : 0 ≤ T) (hsT : s ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K_xt) :
    IsClosed {x₀ | ∃ t ∈ Icc 0 s, (t, trajectory T X f x₀ t) ∈ K_xt} := by
  have : CompactSpace (Icc (0 : ℝ) s) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : Icc (0 : ℝ) s × StateSpace n → ℝ × StateSpace n :=
    fun p ↦ (p.1.1, trajectory T X f p.2 p.1.1)
  have hg : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuousOn_trajectory hT hX hf).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨⟨p.1.2.1, p.1.2.2.trans hsT⟩, mem_univ _⟩)
  rw [show {x₀ | ∃ t ∈ Icc 0 s, (t, trajectory T X f x₀ t) ∈ K_xt} = Prod.snd '' (g ⁻¹' K_xt)
    from by ext x₀; simp [g]]
  exact isClosedMap_snd_of_compactSpace _ (hK.preimage hg)

/-- When `K_xt` is closed, `{x₀ | timeVaryingHitsSet T X K_xt f x₀}` is closed. -/
theorem isClosed_setOf_timeVaryingHitsSet {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K_xt) :
    IsClosed {x₀ | timeVaryingHitsSet T X K_xt f x₀} := by
  simpa only [timeVaryingHitsSet_iff] using
    isClosed_setOf_timeVaryingHitsUpTo hT le_rfl hX hf hK

/-- When `K_xt` is closed, `{x₀ | timeVaryingHitsSet T X K_xt f x₀}` is Borel measurable. -/
theorem measurableSet_setOf_timeVaryingHitsSet {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K_xt) :
    MeasurableSet {x₀ | timeVaryingHitsSet T X K_xt f x₀} :=
  (isClosed_setOf_timeVaryingHitsSet hT hX hf hK).measurableSet

/-- For `0 ≤ T`, `timeVaryingFirstHittingTime` always lies in `[0, T]`. -/
theorem timeVaryingFirstHittingTime_mem_Icc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    timeVaryingFirstHittingTime T X K_xt f x₀ ∈ Icc 0 T := by
  classical
  rw [timeVaryingFirstHittingTime_def]
  split_ifs with h
  · obtain ⟨t₀, ht₀, ht₀K⟩ := (timeVaryingHitsSet_iff T X K_xt f x₀).mp h
    have hbdd : BddBelow {t ∈ Icc 0 T | (t, trajectory T X f x₀ t) ∈ K_xt} :=
      ⟨0, fun _ ht ↦ ht.1.1⟩
    exact ⟨le_csInf ⟨t₀, ht₀, ht₀K⟩ fun _ ht ↦ ht.1.1, (csInf_le hbdd ⟨ht₀, ht₀K⟩).trans ht₀.2⟩
  · exact ⟨hT, le_rfl⟩

/-- When `K_xt` is closed, entering `K_xt` at `timeVaryingFirstHittingTime` is equivalent to
`timeVaryingHitsSet`. -/
theorem trajectory_timeVaryingFirstHittingTime_mem_iff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K_xt) {x₀ : StateSpace n} :
    (timeVaryingFirstHittingTime T X K_xt f x₀,
      trajectory T X f x₀ (timeVaryingFirstHittingTime T X K_xt f x₀)) ∈ K_xt ↔
      timeVaryingHitsSet T X K_xt f x₀ := by
  classical
  refine ⟨fun hm ↦ (timeVaryingHitsSet_iff T X K_xt f x₀).mpr
    ⟨_, timeVaryingFirstHittingTime_mem_Icc hT X K_xt f x₀, hm⟩, fun h ↦ ?_⟩
  rw [timeVaryingFirstHittingTime_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  let S : Set ℝ := {t ∈ Icc 0 T | (t, trajectory T X f x₀ t) ∈ K_xt}
  have hcont : ContinuousOn (fun t : ℝ ↦ (t, trajectory T X f x₀ t)) (Icc 0 T) :=
    continuousOn_id.prodMk ((continuousOn_trajectory hT hX hf).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, mem_univ x₀⟩)
  have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc hK) fun _ ht ↦ ht.1
  obtain ⟨t₀, ht₀, ht₀K⟩ := (timeVaryingHitsSet_iff T X K_xt f x₀).mp h
  exact (hS_cpt.sInf_mem ⟨t₀, ht₀, ht₀K⟩).2

/-- When `K_xt` is closed, `timeVaryingFirstHittingTime` is Borel measurable. -/
theorem measurable_timeVaryingFirstHittingTime {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K_xt) :
    Measurable (timeVaryingFirstHittingTime T X K_xt f) := by
  classical
  refine measurable_of_Iic fun s ↦ ?_
  by_cases hsT : T ≤ s
  · have heq : timeVaryingFirstHittingTime T X K_xt f ⁻¹' Iic s = Set.univ :=
      eq_univ_of_forall fun x₀ ↦ (timeVaryingFirstHittingTime_mem_Icc hT X K_xt f x₀).2.trans hsT
    rw [heq]; exact MeasurableSet.univ
  · push Not at hsT
    by_cases hs0 : s < 0
    · have heq : timeVaryingFirstHittingTime T X K_xt f ⁻¹' Iic s = ∅ :=
        eq_empty_of_forall_notMem fun x₀ hx₀ ↦
          not_lt_of_ge ((timeVaryingFirstHittingTime_mem_Icc hT X K_xt f x₀).1.trans hx₀) hs0
      rw [heq]; exact MeasurableSet.empty
    · push Not at hs0
      have heq : timeVaryingFirstHittingTime T X K_xt f ⁻¹' Iic s =
          {x₀ | ∃ t ∈ Icc 0 s, (t, trajectory T X f x₀ t) ∈ K_xt} := by
        ext x₀; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]; constructor
        · intro hle
          have hhit : timeVaryingHitsSet T X K_xt f x₀ := by
            by_contra hnhit
            rw [timeVaryingFirstHittingTime_def,
              ite_eq_right_iff.mpr fun hh ↦ absurd hh hnhit] at hle; linarith
          exact ⟨timeVaryingFirstHittingTime T X K_xt f x₀,
            ⟨(timeVaryingFirstHittingTime_mem_Icc hT X K_xt f x₀).1, hle⟩,
            (trajectory_timeVaryingFirstHittingTime_mem_iff hT hX hf hK).mpr hhit⟩
        · rintro ⟨t, ht, hmem⟩
          have hhit : timeVaryingHitsSet T X K_xt f x₀ :=
            (timeVaryingHitsSet_iff T X K_xt f x₀).mpr ⟨t, ⟨ht.1, ht.2.trans hsT.le⟩, hmem⟩
          have hbdd : BddBelow {u ∈ Icc 0 T | (u, trajectory T X f x₀ u) ∈ K_xt} :=
            ⟨0, fun _ hu ↦ hu.1.1⟩
          rw [timeVaryingFirstHittingTime_def, ite_eq_left_iff.mpr fun hn ↦ absurd hhit hn]
          exact (csInf_le hbdd ⟨⟨ht.1, ht.2.trans hsT.le⟩, hmem⟩).trans ht.2
      rw [heq]; exact (isClosed_setOf_timeVaryingHitsUpTo hT hsT.le hX hf hK).measurableSet

/-! ### 2. Measure-Program Attainment of Time-Varying Hitting Probability -/

/-- Stopping at `timeVaryingFirstHittingTime` embeds any feasible initial measure `μ₀` into a
feasible tuple of the time-varying measure program with objective
`μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀}`. -/
theorem feasible_of_timeVaryingHitsSet {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K_xt)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} (hμ₀ : IsFeasibleInitMeasure X₀ A b μ₀) :
    IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀
      (occupationMeasureStop T (timeVaryingFirstHittingTime T X K_xt f) X f μ₀)
      (terminalMeasureStop T (timeVaryingFirstHittingTime T X K_xt f) X f μ₀)
      ((terminalMeasureStop T (timeVaryingFirstHittingTime T X K_xt f) X f μ₀).restrict K_xt) ∧
      ((terminalMeasureStop T (timeVaryingFirstHittingTime T X K_xt f) X f μ₀).restrict K_xt).real
        Set.univ = μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀} := by
  let τ : StateSpace n → ℝ := timeVaryingFirstHittingTime T X K_xt f
  have hμ₀_supp : SupportedOn X₀ μ₀ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hμ₀ |>.1
  have hτ_meas : Measurable τ := measurable_timeVaryingFirstHittingTime hT hX hf hK
  have hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T :=
    fun x₀ _ ↦ timeVaryingFirstHittingTime_mem_Icc hT X K_xt f x₀
  have hterm_supp : SupportedOn (Icc 0 T ×ˢ X) (terminalMeasureStop T τ X f μ₀) :=
    supportedOn_terminalMeasureStop hT hX hf hinv hμ₀_supp hτ_meas hτ_mem
  have : IsFiniteMeasure (terminalMeasureStop T τ X f μ₀) := hterm_supp.isFiniteMeasure
  refine ⟨(isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀ _ _ _).mpr
    ⟨hμ₀, supportedOn_occupationMeasureStop hT hX hf hinv hμ₀_supp hτ_meas, hterm_supp,
      supportedOn_restrict hK.measurableSet,
      (isWeakLiouville_iff T X f μ₀ _ _).mpr fun _ hv ↦
        liouville_weak_stop_of_contDiff hT hX hf hinv hμ₀_supp hτ_meas hτ_mem hv,
      Measure.restrict_le_self⟩, ?_⟩
  have hae : AEMeasurable (fun x₀ ↦ (τ x₀, trajectory T X f x₀ (τ x₀))) μ₀ := by
    refine ⟨fun x₀ ↦ (τ x₀, trajectory T X f x₀ (Set.projIcc 0 T hT (τ x₀))),
      (continuous_fst.prodMk (continuous_trajectory_clamped hT hX hf)).measurable.comp
        (hτ_meas.prodMk measurable_id), ?_⟩
    filter_upwards [ae_iff.mpr hμ₀_supp.compl_eq_zero] with x₀ hx₀
    simp [Set.projIcc_of_mem hT (hτ_mem x₀ hx₀)]
  rw [measureReal_restrict_apply_univ, terminalMeasureStop_def,
    map_measureReal_apply_of_aemeasurable hae hK.measurableSet]
  congr 1; ext x₀; exact trajectory_timeVaryingFirstHittingTime_mem_iff hT hX hf hK

/-- Every achievable time-varying hitting probability belongs to `timeVaryingMeasureSet`. -/
theorem timeVaryingHittingSet_subset_timeVaryingMeasureSet {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K_xt)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} :
    timeVaryingHittingSet T X X₀ K_xt f A b ⊆ timeVaryingMeasureSet T X X₀ K_xt f A b := by
  intro p hp; obtain ⟨μ₀, hμ₀, rfl⟩ := mem_timeVaryingHittingSet_iff.mp hp
  obtain ⟨hfeas, hobj⟩ := feasible_of_timeVaryingHitsSet hT hX hf hinv hK hμ₀
  exact mem_timeVaryingMeasureSet_iff.mpr ⟨μ₀, _, _, _, hfeas, hobj.symm⟩

/-- For closed `K_xt`, `timeVaryingMeasureOpt` upper-bounds `timeVaryingWorstCaseHittingProb`. -/
theorem timeVaryingWorstCaseHittingProb_le_timeVaryingMeasureOpt_of_isClosed {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K_xt)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b ≤
      timeVaryingMeasureOpt T X X₀ K_xt f A b := by
  rw [timeVaryingWorstCaseHittingProb_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (timeVaryingMeasureOpt_nonneg T X X₀ K_xt f A b)
  rw [timeVaryingMeasureOpt_def]
  exact le_csSup (timeVaryingMeasureSet_bddAbove T X X₀ K_xt f A b)
    (timeVaryingHittingSet_subset_timeVaryingMeasureSet hT hX hf hinv hK hp)

/-- The `EReal`-valued time-varying measure program upper-bounds
`timeVaryingWorstCaseHittingProbEReal`. -/
theorem timeVaryingWorstCaseHittingProbEReal_le_timeVaryingMeasureOptEReal {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)} (hX : IsCompact X)
    {K_xt : Set (ℝ × StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K_xt)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingWorstCaseHittingProbEReal T X X₀ K_xt f A b ≤
      timeVaryingMeasureOptEReal T X X₀ K_xt f A b := by
  rw [timeVaryingWorstCaseHittingProbEReal_def, timeVaryingMeasureOptEReal_def]
  refine sSup_le ?_; rintro _ ⟨p, hp, rfl⟩
  exact le_sSup ⟨p, timeVaryingHittingSet_subset_timeVaryingMeasureSet hT hX hf hinv hK hp, rfl⟩

/-- Feasibility of the time-varying measure program is equivalent to nonemptiness of
`timeVaryingHittingSet`. -/
theorem timeVaryingMeasureSet_nonempty_iff_timeVaryingHittingSet_nonempty {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)} (hX : IsCompact X)
    {K_xt : Set (ℝ × StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K_xt)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} :
    (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty ↔
      (timeVaryingHittingSet T X X₀ K_xt f A b).Nonempty := by
  constructor
  · rintro ⟨_, hp⟩; obtain ⟨μ₀, _, _, _, hfeas, _⟩ := mem_timeVaryingMeasureSet_iff.mp hp
    have hμ₀ := (isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀ _ _ _).mp hfeas |>.1
    exact ⟨μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀},
      mem_timeVaryingHittingSet_iff.mpr ⟨μ₀, hμ₀, rfl⟩⟩
  · exact Set.Nonempty.mono (timeVaryingHittingSet_subset_timeVaryingMeasureSet hT hX hf hinv hK)

/-! ### 3. Barrier-Certificate Upper Bound on Time-Varying Hitting Probability -/

private lemma subset_of_isInvariantOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    (hinv : IsInvariantOn T X X₀ f) : X₀ ⊆ X := fun x₀ hx₀ ↦ by
  obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv x₀ hx₀
  obtain ⟨_, h0, hmem, _⟩ := (isTrajectoryOn_iff T X f x₀ γ).mp hγ
  exact h0 ▸ hmem 0 ⟨le_rfl, hT⟩

/-- Pointwise indicator bound from a feasible time-varying barrier certificate `(ω, γ, ν)`. -/
theorem timeVaryingHitsSet_indicator_le_functional_rhs {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {A : Finset (Fin n →₀ ℕ)} {ω : ℝ × StateSpace n → ℝ}
    {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hfunc : IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A ω γ ν)
    {x₀ : StateSpace n} (hx₀ : x₀ ∈ X₀) :
    {x₀ | timeVaryingHitsSet T X K_xt f x₀}.indicator (fun _ ↦ (1 : ℝ)) x₀ ≤
      -ν - ∑ α ∈ A, γ α * spaceMonomial α x₀ := by
  obtain ⟨hω_cd, hω_K, hω_X, hω_lie, hω_init⟩ :=
    (isTimeVaryingFunctionalFeasible_iff T X X₀ K_xt f A ω γ ν).mp hfunc
  have hinit_le : ω (0, x₀) ≤ -ν - ∑ α ∈ A, γ α * spaceMonomial α x₀ := by
    linarith [hω_init x₀ hx₀]
  by_cases hhit : x₀ ∈ {x₀ | timeVaryingHitsSet T X K_xt f x₀}
  · rw [indicator_of_mem hhit]
    obtain ⟨t, ht, htK⟩ := (timeVaryingHitsSet_iff T X K_xt f x₀).mp hhit
    have hant := antitoneOn_eval_trajectory_of_lieDeriv_nonpos hT hX hf hinv hx₀ hω_cd hω_lie
    have hstep : ω (t, trajectory T X f x₀ t) ≤ ω (0, x₀) := by
      simpa [trajectory_init] using hant ⟨le_rfl, hT⟩ ht ht.1
    exact (hω_K (t, trajectory T X f x₀ t) htK).trans (hstep.trans hinit_le)
  · rw [indicator_of_notMem hhit]
    exact (hω_X (0, x₀) ⟨⟨le_rfl, hT⟩, subset_of_isInvariantOn hT hinv hx₀⟩).trans hinit_le

/-- Every feasible time-varying barrier certificate `(ω, γ, ν)` upper-bounds the hitting
probability under any feasible initial measure `μ₀`. -/
theorem timeVaryingHittingProb_le_functionalProgram {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K_xt) {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {μ₀ : Measure (StateSpace n)} (hμ₀ : IsFeasibleInitMeasure X₀ A b μ₀)
    {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hfunc : IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A ω γ ν) :
    μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀} ≤ functionalObj A b γ ν := by
  obtain ⟨hμ₀_supp, _, hμ₀_mom⟩ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hμ₀
  have : IsFiniteMeasure μ₀ := hμ₀_supp.isFiniteMeasure
  have hH : MeasurableSet {x₀ | timeVaryingHitsSet T X K_xt f x₀} :=
    measurableSet_setOf_timeVaryingHitsSet hT hX hf hK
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
  calc μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀}
      = ∫ x₀, {x₀ | timeVaryingHitsSet T X K_xt f x₀}.indicator (fun _ ↦ (1 : ℝ)) x₀ ∂μ₀ := by
          rw [integral_indicator_const _ hH, smul_eq_mul, mul_one]
    _ ≤ ∫ x₀, rhs x₀ ∂μ₀ := by
          refine integral_mono_ae ((integrable_indicator_iff hH).mpr integrableOn_const)
            hrhs_int ?_
          filter_upwards [ae_iff.mpr hμ₀_supp.compl_eq_zero] with x₀ hx₀
          exact timeVaryingHitsSet_indicator_le_functional_rhs hT hX hf hinv hfunc hx₀
    _ = functionalObj A b γ ν := hrhs_eq

/-- Conic scaling shows `timeVaryingFunctionalOpt` is unconditionally nonnegative. -/
theorem timeVaryingFunctionalOpt_nonneg {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ timeVaryingFunctionalOpt T X X₀ K_xt f A b := by
  rw [timeVaryingFunctionalOpt_def]
  by_cases hbdd : BddBelow (timeVaryingFunctionalSet T X X₀ K_xt f A b)
  · refine le_csInf (timeVaryingFunctionalSet_nonempty T X X₀ K_xt f A b) fun c hc ↦ ?_
    obtain ⟨ω, γ, ν, hfunc, rfl⟩ := mem_timeVaryingFunctionalSet_iff.mp hc
    by_contra hneg; push Not at hneg; obtain ⟨m, hm⟩ := hbdd
    let r : ℝ := max 1 ((min m 0 - 1) / functionalObj A b γ ν)
    have hr1 : 1 ≤ r := le_max_left _ _; have hr0 : 0 ≤ r := zero_le_one.trans hr1
    obtain ⟨hω_cd, hω_K, hω_X, hω_lie, hω_init⟩ :=
      (isTimeVaryingFunctionalFeasible_iff T X X₀ K_xt f A ω γ ν).mp hfunc
    have hscale : IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A
        (fun z ↦ r * ω z) (fun α ↦ r * γ α) (r * ν) := by
      refine (isTimeVaryingFunctionalFeasible_iff T X X₀ K_xt f A _ _ _).mpr
        ⟨contDiff_const.mul hω_cd, fun z hz ↦ one_le_mul_of_one_le_of_one_le hr1 (hω_K z hz),
          fun z hz ↦ mul_nonneg hr0 (hω_X z hz), fun z hz ↦ ?_, fun x hx ↦ ?_⟩
      · rw [show (fun z ↦ r * ω z) = r • ω from rfl, lieDeriv_smul]
        exact mul_nonpos_of_nonneg_of_nonpos hr0 (hω_lie z hz)
      · have heq : -(r * ω (0, x)) - r * ν - ∑ α ∈ A, (r * γ α) * spaceMonomial α x =
            r * (-ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; ring
        rw [heq]; exact mul_nonneg hr0 (hω_init x hx)
    have hobj : functionalObj A b (fun α ↦ r * γ α) (r * ν) = r * functionalObj A b γ ν := by
      simp only [functionalObj_apply]
      rw [show ∑ α ∈ A, r * γ α * b α = r * ∑ α ∈ A, γ α * b α from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
    have hm_le : m ≤ r * functionalObj A b γ ν :=
      hm (mem_timeVaryingFunctionalSet_iff.mpr ⟨_, _, _, hscale, hobj.symm⟩)
    have hr_ge : (min m 0 - 1) / functionalObj A b γ ν ≤ r := le_max_right _ _
    have hmul : r * functionalObj A b γ ν ≤ min m 0 - 1 := by
      have h := mul_le_mul_of_nonpos_right hr_ge hneg.le; rwa [div_mul_cancel₀ _ hneg.ne] at h
    linarith [min_le_left m 0]
  · rw [Real.sInf_of_not_bddBelow hbdd]

/-- Unconditional barrier-certificate upper bound on the time-varying hitting probability. -/
theorem timeVaryingWorstCaseHittingProb_le_timeVaryingFunctionalOpt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : IsClosed K_xt)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b ≤
      timeVaryingFunctionalOpt T X X₀ K_xt f A b := by
  by_cases hne : (timeVaryingHittingSet T X X₀ K_xt f A b).Nonempty
  · rw [timeVaryingFunctionalOpt_def]
    refine le_csInf (timeVaryingFunctionalSet_nonempty T X X₀ K_xt f A b) fun c hc ↦ ?_
    obtain ⟨ω, γ, ν, hfunc, rfl⟩ := mem_timeVaryingFunctionalSet_iff.mp hc
    obtain ⟨p₀, hp₀⟩ := hne; obtain ⟨μ₀₀, hμ₀₀, rfl⟩ := mem_timeVaryingHittingSet_iff.mp hp₀
    rw [timeVaryingWorstCaseHittingProb_def]
    refine Real.sSup_le (fun p hp ↦ ?_) (measureReal_nonneg.trans
      (timeVaryingHittingProb_le_functionalProgram hT hX hf hinv hK hμ₀₀ hfunc))
    obtain ⟨μ₀, hμ₀, rfl⟩ := mem_timeVaryingHittingSet_iff.mp hp
    exact timeVaryingHittingProb_le_functionalProgram hT hX hf hinv hK hμ₀ hfunc
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [timeVaryingWorstCaseHittingProb_def, hne, Real.sSup_empty]
    exact timeVaryingFunctionalOpt_nonneg T X X₀ K_xt f A b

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
        ContinuousLinearMap.inr ℝ ℝ E := by ext y; simp [Function.uncurry]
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
  have hfderiv : fderiv ℝ (G σ) p =
      (fderiv ℝ (Function.uncurry G) (σ, p)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    ((hG.differentiable (by simp) (σ, p)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_right σ p)).fderiv
  rw [hfderiv]
  calc ‖(fderiv ℝ (Function.uncurry G) (σ, p)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
      ≤ ‖fderiv ℝ (Function.uncurry G) (σ, p)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * 1 := mul_le_mul (hC (σ, p)) hinr (norm_nonneg _) ((norm_nonneg _).trans (hC (σ, p)))
    _ ≤ max C 0 := by rw [mul_one]; exact le_max_left _ _

private lemma exists_smooth_backwardFlow {n : ℕ} {T δ : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} {f F : ℝ → StateSpace n → StateSpace n}
    (hExt : HasCutoffExtension T X f δ F) :
    ∃ β : ℝ × StateSpace n → StateSpace n, ContDiff ℝ (⊤ : ℕ∞) β ∧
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
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G) :=
    contDiff_const.prodMk (((((hρ_cd.comp contDiff_fst).mul
      (hk_cd.comp (contDiff_fst.comp contDiff_snd))).neg).smul
      (hF_cd.comp (((contDiff_const.sub contDiff_fst).mul
        (hk_cd.comp (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))))
  have hG_cpt : HasCompactSupport (Function.uncurry G) := by
    let KG : Set (ℝ × (ℝ × StateSpace n)) :=
      tsupport ρ ×ˢ (Metric.closedBall (0 : ℝ) (T + δ) ×ˢ
        (Prod.snd '' tsupport (Function.uncurry F)))
    refine HasCompactSupport.intro (hρ_cpt.isCompact.prod
      ((isCompact_closedBall (0 : ℝ) (T + δ)).prod
        (hF_cpt.isCompact.image continuous_snd))) fun ⟨σ, t, x⟩ hnot ↦ ?_
    by_cases hσ : σ ∈ tsupport ρ
    · by_cases ht : t ∈ Metric.closedBall (0 : ℝ) (T + δ)
      · have hx : x ∉ Prod.snd '' tsupport (Function.uncurry F) := fun hx ↦ hnot ⟨hσ, ht, hx⟩
        have hF0 : F ((1 - σ) * k t) x = 0 := image_eq_zero_of_notMem_tsupport
          (f := Function.uncurry F) (x := ((1 - σ) * k t, x)) fun hm ↦ hx ⟨_, hm, rfl⟩
        simp [Function.uncurry, G, hF0]
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
        simp [Function.uncurry, G, hk_zero t ht.le]
    · simp [Function.uncurry, G, image_eq_zero_of_notMem_tsupport hσ]
  obtain ⟨MG, _, hMG_deriv⟩ := exists_fderiv_slice_bound hG_cd hG_cpt
  have hG_lip : ∀ σ : ℝ, ∀ p q, ‖G σ p - G σ q‖ ≤ MG * ‖p - q‖ := fun σ p q ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z)
      (fun z _ ↦ hMG_deriv σ z) (mem_univ q) (mem_univ p)
  have hflow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × StateSpace n ↦ ODE.nonautFlow G 0 1 0 p 1) :=
    ODE.contDiff_infty_nonautFlow ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (fun σ _ ↦ hG_cd.comp (contDiff_const.prodMk contDiff_id))
      (fun m ↦ (continuous_iteratedFDeriv_slice hG_cd m).continuousOn) (fun σ _ p ↦ hMG_deriv σ p)
  refine ⟨fun p ↦ (ODE.nonautFlow G 0 1 0 p 1).2, contDiff_snd.comp hflow_cd, fun t ht x ↦ ?_⟩
  have hkt : k t = t := hk_id t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨KF, _, hF_lip⟩ := hExt.exists_lipschitz_bound
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (-δ) (T + δ) ×ˢ Set.univ) :=
    hExt.continuous_uncurry.continuousOn
  have ht_ab : t ∈ Icc (-δ) (T + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlin_mem : ∀ σ ∈ Icc (0 : ℝ) 1, (1 - σ) * t ∈ Ioo (-δ) (T + δ) := fun σ hσ ↦ by
    have h1 : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2; have h2 : 1 - σ ≤ 1 := sub_le_self 1 hσ.1
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  let Γ : ℝ → ℝ × StateSpace n :=
    fun σ ↦ (t, ODE.nonautFlow F (-δ) (T + δ) t x ((1 - σ) * t))
  have hΓ_cont : ContinuousOn Γ (Icc 0 1) := continuousOn_const.prodMk
    ((ODE.continuousOn_nonautFlow ht_ab hF_cont (fun τ _ ↦ hF_lip τ) x).comp
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
      fun σ hσ ↦ Ioo_subset_Icc_self (hlin_mem σ hσ))
  have hΓ_deriv : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivAt Γ (G σ (Γ σ)) σ := fun σ hσ ↦ by
    have hσ_Icc := Ioo_subset_Icc_self hσ
    have hρ1 : ρ σ = 1 := interior_subset (hρ_one hσ_Icc)
    have hlin_d : HasDerivAt (fun s : ℝ ↦ (1 - s) * t) (-t) σ := by
      simpa using ((hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_id σ)).mul_const t
    have hflow_d := ODE.hasDerivAt_nonautFlow ht_ab hF_cont (fun τ _ ↦ hF_lip τ) x
      (hlin_mem σ hσ_Icc)
    simpa [G, Γ, hρ1, hkt] using (hasDerivAt_const σ t).prodMk (hflow_d.scomp σ hlin_d)
  have hΓ_init : Γ 0 = (t, x) := by simp [Γ, ODE.nonautFlow_init F ht_ab x]
  have hEq := ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, zero_le_one⟩
    hG_cd.continuous.continuousOn (fun σ _ ↦ hG_lip σ) hΓ_cont hΓ_init hΓ_deriv
    ⟨zero_le_one, le_rfl⟩
  simpa [Γ] using (congrArg Prod.snd hEq).symm

private lemma lieDeriv_comp_backwardFlow_eq_zero {n : ℕ} {T δ : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} {f F : ℝ → StateSpace n → StateSpace n}
    (hExt : HasCutoffExtension T X f δ F) {β : ℝ × StateSpace n → StateSpace n}
    (hβ_cd : ContDiff ℝ (⊤ : ℕ∞) β)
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
    simpa [η, hη_init, hExt.eqOn_prod (t, x) ⟨ht_ab, hx⟩] using hd
  have hd1 : HasDerivAt (fun s ↦ (φ ∘ β) (s, η s)) (lieDeriv f (φ ∘ β) t (η t)) t :=
    hasDerivAt_comp_trajectory hη_deriv
      ((hφ.comp (hβ_cd.of_le (by simp))).differentiable one_ne_zero (t, η t))
  have hev : (fun s ↦ (φ ∘ β) (s, η s)) =ᶠ[𝓝 t]
      fun _ ↦ φ (ODE.nonautFlow F (-δ) (T + δ) t x 0) := by
    filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -δ / 2 < t)
      (by linarith [ht.2] : t < T + δ / 2)] with s hs
    simp only [Function.comp_apply, hβ_eq s (Ioo_subset_Icc_self hs) (η s), η]
    rw [ODE.nonautFlow_comp ht_ab ⟨by linarith [hs.1], by linarith [hs.2]⟩
      h0_ab hF_cont (fun τ _ ↦ hF_lip τ) x]
  rw [hη_init] at hd1
  exact hd1.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hev)

private lemma integral_indicator_backwardFlow_eq {n : ℕ} {T δ : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} {f F : ℝ → StateSpace n → StateSpace n}
    (hExt : HasCutoffExtension T X f δ F) {β : ℝ × StateSpace n → StateSpace n}
    (hβ_cd : ContDiff ℝ (⊤ : ℕ∞) β)
    (hβ_eq : ∀ t ∈ Icc (-δ / 2) (T + δ / 2), ∀ x : StateSpace n,
      β (t, x) = ODE.nonautFlow F (-δ) (T + δ) t x 0)
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ_T]
    (hμ : SupportedOn (Icc 0 T ×ˢ X) μ) (hliouv : IsWeakLiouville T X f μ₀ μ μ_T)
    {C : Set (StateSpace n)} (hC : IsCompact C) :
    ∫ z, C.indicator (fun _ ↦ (1 : ℝ)) (β z) ∂μ_T =
      ∫ x, C.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ := by
  have hδ : 0 < δ := (hasCutoffExtension_iff T X f δ F).mp hExt |>.1
  have hβ0 : ∀ x : StateSpace n, β (0, x) = x := fun x ↦ by
    rw [hβ_eq 0 ⟨by linarith, by linarith⟩ x]
    exact ODE.nonautFlow_init F ⟨by linarith, by linarith⟩ x
  rcases C.eq_empty_or_nonempty with rfl | hCne; · simp
  have hex : ∀ m : ℕ, ∃ φ : StateSpace n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ range φ ⊆ Icc 0 1 ∧
      C ⊆ interior (φ ⁻¹' {1}) ∧ tsupport φ ⊆ Metric.thickening (1 / ((m : ℝ) + 1)) C :=
    fun m ↦ by
      obtain ⟨φ, hφ_cd, hφ_rng, hφ_one, _, hφ_ts⟩ := hC.exists_contDiff_cutoff
        Metric.isOpen_thickening
        (Metric.self_subset_thickening (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) C)
      exact ⟨φ, hφ_cd, hφ_rng, hφ_one, hφ_ts⟩
  choose φ hφ_cd hφ_rng hφ_one hφ_ts using hex
  have hφ_bound : ∀ m y, ‖φ m y‖ ≤ 1 := fun m y ↦ by
    have hr := hφ_rng m (mem_range_self y); rw [Real.norm_eq_abs, abs_of_nonneg hr.1]; exact hr.2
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
        linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hth]
      simpa [hy] using tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
  have h_eq : ∀ m : ℕ, ∫ z, φ m (β z) ∂μ_T = ∫ x, φ m x ∂μ₀ := fun m ↦ by
    have hL := (isWeakLiouville_iff T X f μ₀ μ μ_T).mp hliouv (φ m ∘ β)
      (((hφ_cd m).of_le (by simp)).comp (hβ_cd.of_le (by simp)))
    have hocc0 : ∫ z, lieDeriv f (φ m ∘ β) z.1 z.2 ∂μ = 0 := by
      have hae : (fun z : ℝ × StateSpace n ↦ lieDeriv f (φ m ∘ β) z.1 z.2) =ᵐ[μ]
          fun _ ↦ 0 := by
        filter_upwards [ae_iff.mpr hμ.compl_eq_zero] with z hz
        exact lieDeriv_comp_backwardFlow_eq_zero hT hExt hβ_cd hβ_eq
          ((hφ_cd m).of_le (by simp)) hz.1 hz.2
      simp [integral_congr_ae hae]
    simp only [Function.comp_apply, hβ0, hocc0, sub_eq_zero] at hL; exact hL
  exact tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ ((hφ_cd m).continuous.comp hβ_cd.continuous).measurable.aestronglyMeasurable)
      (integrable_const 1) (fun m ↦ Eventually.of_forall fun z ↦ hφ_bound m (β z))
      (Eventually.of_forall fun z ↦ hφ_lim (β z)))
    ((tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hφ_cd m).continuous.measurable.aestronglyMeasurable) (integrable_const 1)
      (fun m ↦ Eventually.of_forall fun x ↦ hφ_bound m x) (Eventually.of_forall hφ_lim)).congr
      fun m ↦ (h_eq m).symm)

/-- For any feasible tuple `(μ₀, μ, μ_T, μ_a)` of the time-varying measure program with closed
`K_xt`, the auxiliary mass `μ_a.real Set.univ` never exceeds the hitting probability
`μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀}`. -/
theorem timeVaryingMeasure_le_hittingProb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    {K_xt : Set (ℝ × StateSpace n)} (hK : IsClosed K_xt)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T μ_a : Measure (ℝ × StateSpace n)}
    (hfeas : IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a) :
    μ_a.real Set.univ ≤ μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀} := by
  obtain ⟨hμ₀, hμ, hμ_T, hμ_a, hliouv, hdom⟩ :=
    (isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀ μ μ_T μ_a).mp hfeas
  obtain ⟨hμ₀_supp, _, _⟩ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hμ₀
  have : IsFiniteMeasure μ₀ := hμ₀_supp.isFiniteMeasure
  have : IsFiniteMeasure μ_T := hμ_T.isFiniteMeasure
  have : IsFiniteMeasure μ_a := hμ_a.isFiniteMeasure
  have hμT_univ : μ_T.real Set.univ = 1 := by
    have h1 := (isWeakLiouville_iff T X f μ₀ μ μ_T).mp hliouv (fun _ ↦ 1) contDiff_const
    simp only [lieDeriv_const, integral_zero, integral_const, smul_eq_mul, mul_one,
      hμ₀.measureReal_univ, sub_eq_zero] at h1; exact h1
  let K' : Set (ℝ × StateSpace n) := K_xt ∩ (Icc 0 T ×ˢ X)
  have hK'_closed : IsClosed K' := hK.inter (isClosed_Icc.prod hX.isClosed)
  have hμa_K' : SupportedOn K' μ_a := ⟨inferInstance, le_antisymm (calc
    μ_a K'ᶜ ≤ μ_a K_xtᶜ + μ_a (Icc 0 T ×ˢ X)ᶜ :=
      (compl_inter K_xt (Icc 0 T ×ˢ X)) ▸ measure_union_le _ _
    _ ≤ 0 + μ_T (Icc 0 T ×ˢ X)ᶜ := add_le_add hμ_a.compl_eq_zero.le (hdom _)
    _ = 0 := by rw [hμ_T.compl_eq_zero, add_zero]) zero_le⟩
  obtain ⟨δ, F, hExt⟩ := exists_cutoffExtension hT hX hf
  have hδ : 0 < δ := (hasCutoffExtension_iff T X f δ F).mp hExt |>.1
  obtain ⟨β, hβ_cd, hβ_eq⟩ := exists_smooth_backwardFlow hT hExt
  have hβ_meas : Measurable β := hβ_cd.continuous.measurable
  have hX₀_int : ∫ z, X₀.indicator (fun _ ↦ (1 : ℝ)) (β z) ∂μ_T = 1 := by
    rw [integral_indicator_backwardFlow_eq hT hExt hβ_cd hβ_eq hμ hliouv hX₀,
      integral_indicator_const _ hX₀.isClosed.measurableSet, smul_eq_mul, mul_one,
      hμ₀_supp.measureReal_self, hμ₀.measureReal_univ]
  have hβ_in_X₀ : ∀ᵐ z ∂μ_T, β z ∈ X₀ := by
    have hind_int : Integrable (fun z ↦ X₀.indicator (fun _ ↦ (1 : ℝ)) (β z)) μ_T :=
      (integrable_indicator_iff (hX₀.isClosed.measurableSet.preimage hβ_meas)).mpr
        integrableOn_const
    have hzero : ∫ z, (1 - X₀.indicator (fun _ ↦ (1 : ℝ)) (β z)) ∂μ_T = 0 := by
      rw [integral_sub (integrable_const 1) hind_int, integral_const, smul_eq_mul, mul_one,
        hμT_univ, hX₀_int, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z ↦ by
      by_cases hz : β z ∈ X₀ <;> simp [hz]) ((integrable_const 1).sub hind_int)).mp hzero]
      with z hz; by_contra hnot; simp [hnot] at hz
  let H : Set (StateSpace n) := {x₀ | timeVaryingHitsSet T X K_xt f x₀}
  have hH_closed : IsClosed H := isClosed_setOf_timeVaryingHitsSet hT hX hf hK
  let S : Set (StateSpace n) := X₀ ∩ H
  have hS_cpt : IsCompact S := hX₀.inter_right hH_closed
  obtain ⟨KF, _, hF_lip⟩ := hExt.exists_lipschitz_bound
  have hpt : ∀ᵐ z ∂μ_T, K'.indicator (fun _ ↦ (1 : ℝ)) z ≤
      S.indicator (fun _ ↦ (1 : ℝ)) (β z) := by
    filter_upwards [ae_iff.mpr hμ_T.compl_eq_zero, hβ_in_X₀] with ⟨t, x⟩ ⟨ht, _⟩ hx₀
    by_cases hxK : (t, x) ∈ K'
    · rw [indicator_of_mem hxK]
      obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv (β (t, x)) hx₀
      have htraj : trajectory T X f (β (t, x)) t = x := by
        rw [trajectory_eq_of_hasCutoffExtension hT hX hf hExt hγ ht,
          hβ_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x]
        exact ODE.nonautFlow_inv ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith, by linarith⟩ hExt.continuous_uncurry.continuousOn
          (fun τ _ ↦ hF_lip τ) x
      have hmemK : (t, trajectory T X f (β (t, x)) t) ∈ K_xt := by rw [htraj]; exact hxK.1
      rw [indicator_of_mem (⟨hx₀, (timeVaryingHitsSet_iff T X K_xt f (β (t, x))).mpr
        ⟨t, ht, hmemK⟩⟩ : β (t, x) ∈ S)]
    · rw [indicator_of_notMem hxK]; by_cases hm : β (t, x) ∈ S <;> simp [hm]
  have hS_pre : MeasurableSet (β ⁻¹' S) := hS_cpt.isClosed.measurableSet.preimage hβ_meas
  calc μ_a.real Set.univ
      = μ_a.real K' := hμa_K'.measureReal_self.symm
    _ ≤ μ_T.real K' := ENNReal.toReal_mono (measure_ne_top μ_T K') (hdom K')
    _ = ∫ z, K'.indicator (fun _ ↦ (1 : ℝ)) z ∂μ_T := by
        rw [integral_indicator_const _ hK'_closed.measurableSet, smul_eq_mul, mul_one]
    _ ≤ ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) (β z) ∂μ_T :=
        integral_mono_ae ((integrable_indicator_iff hK'_closed.measurableSet).mpr
          integrableOn_const) ((integrable_indicator_iff hS_pre).mpr integrableOn_const) hpt
    _ = ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ :=
        integral_indicator_backwardFlow_eq hT hExt hβ_cd hβ_eq hμ hliouv hS_cpt
    _ = ∫ x, H.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr hμ₀_supp.compl_eq_zero] with x hx
        by_cases hxH : x ∈ H <;> simp [S, hx, hxH]
    _ = μ₀.real H := by
        rw [integral_indicator_const _ hH_closed.measurableSet, smul_eq_mul, mul_one]

/-- The real-valued optimum of the time-varying measure program never exceeds the time-varying
worst-case hitting probability. -/
theorem timeVaryingMeasureOpt_le_timeVaryingWorstCaseHittingProb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    {K_xt : Set (ℝ × StateSpace n)} (hK : IsClosed K_xt)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOpt T X X₀ K_xt f A b ≤
      timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b := by
  rw [timeVaryingMeasureOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (timeVaryingWorstCaseHittingProb_nonneg T X X₀ K_xt f A b)
  obtain ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩ := mem_timeVaryingMeasureSet_iff.mp hp
  have hμ₀ := (isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀ μ μ_T μ_a).mp hfeas |>.1
  rw [timeVaryingWorstCaseHittingProb_def]
  exact (timeVaryingMeasure_le_hittingProb hT hX hX₀ hK hf hinv hfeas).trans
    (le_csSup (timeVaryingHittingSet_bddAbove T X X₀ K_xt f A b)
      (mem_timeVaryingHittingSet_iff.mpr ⟨μ₀, hμ₀, rfl⟩))

/-- The `EReal`-valued optimum of the time-varying measure program never exceeds
`timeVaryingWorstCaseHittingProbEReal`. -/
theorem timeVaryingMeasureOptEReal_le_timeVaryingWorstCaseHittingProbEReal {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    {K_xt : Set (ℝ × StateSpace n)} (hK : IsClosed K_xt)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOptEReal T X X₀ K_xt f A b ≤
      timeVaryingWorstCaseHittingProbEReal T X X₀ K_xt f A b := by
  rw [timeVaryingMeasureOptEReal_def, timeVaryingWorstCaseHittingProbEReal_def]
  refine sSup_le ?_; rintro _ ⟨p, hp, rfl⟩
  obtain ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩ := mem_timeVaryingMeasureSet_iff.mp hp
  have hμ₀ := (isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀ μ μ_T μ_a).mp hfeas |>.1
  exact le_trans (EReal.coe_le_coe_iff.mpr
      (timeVaryingMeasure_le_hittingProb hT hX hX₀ hK hf hinv hfeas))
    (le_sSup ⟨μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀},
      mem_timeVaryingHittingSet_iff.mpr ⟨μ₀, hμ₀, rfl⟩, rfl⟩)

/-- Unconditional zero-gap tightness in `EReal` for any closed time-dependent unsafe set
`K_xt`. -/
theorem timeVaryingMeasureOptEReal_eq_timeVaryingWorstCaseHittingProbEReal {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    {K_xt : Set (ℝ × StateSpace n)} (hK : IsClosed K_xt)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOptEReal T X X₀ K_xt f A b =
      timeVaryingWorstCaseHittingProbEReal T X X₀ K_xt f A b :=
  le_antisymm
    (timeVaryingMeasureOptEReal_le_timeVaryingWorstCaseHittingProbEReal hT hX hX₀ hK hf hinv A b)
    (timeVaryingWorstCaseHittingProbEReal_le_timeVaryingMeasureOptEReal hT hX hf hinv hK A b)

/-- Unconditional zero-gap tightness in `ℝ` for any closed (in particular, compact)
time-dependent unsafe set `K_xt`. -/
theorem timeVaryingMeasureOpt_eq_timeVaryingWorstCaseHittingProb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    {K_xt : Set (ℝ × StateSpace n)} (hK : IsClosed K_xt)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOpt T X X₀ K_xt f A b =
      timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b :=
  le_antisymm
    (timeVaryingMeasureOpt_le_timeVaryingWorstCaseHittingProb hT hX hX₀ hK hf hinv A b)
    (timeVaryingWorstCaseHittingProb_le_timeVaryingMeasureOpt_of_isClosed hT hX hf hinv hK A b)

/-- Unconditional zero-gap tightness in `EReal` linking the time-varying dual functional program
and the worst-case hitting probability for compact `K_xt ⊆ [0, T] × X`. -/
theorem timeVaryingFunctionalOptEReal_eq_timeVaryingWorstCaseHittingProbEReal {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    {K_xt : Set (ℝ × StateSpace n)} (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingFunctionalOptEReal T X X₀ K_xt f A b =
      timeVaryingWorstCaseHittingProbEReal T X X₀ K_xt f A b :=
  (timeVaryingMeasureOptEReal_eq_timeVaryingFunctionalOptEReal hT hX hX₀
    (subset_of_isInvariantOn hT hinv) hK hKTX hf A b).symm.trans
    (timeVaryingMeasureOptEReal_eq_timeVaryingWorstCaseHittingProbEReal hT hX hX₀ hK.isClosed hf
      hinv A b)

/-- Zero-gap tightness in `ℝ` linking the time-varying dual functional program and the worst-case
hitting probability (`\label{theorem:no_gap}`, `\label{ex:3}` Case 3) when feasible. -/
theorem timeVaryingFunctionalOpt_eq_timeVaryingWorstCaseHittingProb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    {K_xt : Set (ℝ × StateSpace n)} (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    timeVaryingFunctionalOpt T X X₀ K_xt f A b =
      timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b :=
  (timeVaryingMeasureOpt_eq_timeVaryingFunctionalOpt hT hX hX₀
    (subset_of_isInvariantOn hT hinv) hK hKTX hf hne).symm.trans
    (timeVaryingMeasureOpt_eq_timeVaryingWorstCaseHittingProb hT hX hX₀ hK.isClosed hf hinv A b)

end

end Papers.arxiv_2608_20121
