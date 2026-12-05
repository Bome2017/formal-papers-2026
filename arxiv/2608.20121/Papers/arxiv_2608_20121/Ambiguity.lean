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

public import Papers.arxiv_2608_20121.NoGap

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

/-!
# Box Moment Ambiguity Sets and Time-Dependent Unsafe Regions

This module formalizes (in Lean with standard axioms) box moment ambiguity sets and
time-dependent unsafe regions
(`\label{ex:3}` Case 3) of `sn-article.tex`:
- box moment ambiguity `IsAmbiguityInitMeasure`, worst-case hitting and fixed-time probabilities
  (`ambiguityWorstCaseHittingProb`, `ambiguityWorstCaseFixedTimeProb`), and the ambiguity measure
  program (`IsAmbiguityMeasureFeasible`, `ambiguityMeasureOpt`);
- the convex piecewise-linear dual objective `ambiguityFunctionalObj`, its epigraph linearization
  `ambiguityEpigraphObj`, equivalence of their optimal values
  (`ambiguityFunctionalOpt_eq_ambiguityEpigraphOpt`), zero-gap tightness under moment ambiguity
  (`ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt`,
  `ambiguityMeasureOpt_eq_ambiguityFunctionalOpt`), and box monotonicity
  (`ambiguityWorstCaseHittingProb_mono_box`, `ambiguityFunctionalOpt_mono_box`);
- time-dependent unsafe regions `K_xt ⊆ [0, T] × X` (`timeVaryingHitsSet`,
  `timeVaryingWorstCaseHittingProb`, `IsTimeVaryingMeasureFeasible`, `timeVaryingMeasureOpt`,
  `IsTimeVaryingFunctionalFeasible`, `timeVaryingFunctionalOpt`), first-hitting relaxation
  (`timeVaryingWorstCaseHittingProb_le_timeVaryingMeasureOpt`), weak duality
  (`timeVaryingMeasure_le_timeVaryingFunctional`,
  `timeVaryingMeasureOpt_le_timeVaryingFunctionalOpt`), and exact reduction to the static
  formulation when `K_xt = [0, T] × K` (`timeVarying_eq_static_of_prod`).

## Main declarations

- `Papers.arxiv_2608_20121.IsAmbiguityInitMeasure`,
  `Papers.arxiv_2608_20121.ambiguityWorstCaseHittingProb`,
  `Papers.arxiv_2608_20121.IsAmbiguityMeasureFeasible`,
  `Papers.arxiv_2608_20121.ambiguityMeasureOpt`.
- `Papers.arxiv_2608_20121.ambiguityFunctionalObj`,
  `Papers.arxiv_2608_20121.ambiguityEpigraphObj`,
  `Papers.arxiv_2608_20121.ambiguityFunctionalOpt_eq_ambiguityEpigraphOpt`,
  `Papers.arxiv_2608_20121.ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt`,
  `Papers.arxiv_2608_20121.ambiguityMeasureOpt_eq_ambiguityFunctionalOpt`,
  `Papers.arxiv_2608_20121.ambiguityWorstCaseHittingProb_mono_box`,
  `Papers.arxiv_2608_20121.ambiguityFunctionalOpt_mono_box`.
- `Papers.arxiv_2608_20121.timeVaryingHitsSet`,
  `Papers.arxiv_2608_20121.timeVaryingWorstCaseHittingProb`,
  `Papers.arxiv_2608_20121.IsTimeVaryingMeasureFeasible`,
  `Papers.arxiv_2608_20121.timeVaryingMeasureOpt`,
  `Papers.arxiv_2608_20121.timeVaryingFunctionalOpt`,
  `Papers.arxiv_2608_20121.timeVarying_eq_static_of_prod`.

## Source correspondence

- `sn-article.tex`: `\label{sec:ambiguity}`, `\label{ex:3}` Case 3.

## Formalization Notes

- In display `(36a)` (`\label{eq:additional_cons}` block, line 883 of `arXiv:2608.20121v1`),
  factoring `-1/2` out of the first sum omitted the `1/2` factor on `(b_hi - b_lo) t_α` compared
  with the exact minimax reformulation on line 876 (`ambiguityFunctionalObj`). We formalize the
  exact epigraph objective in `ambiguityEpigraphObj` and the literal display expression in
  `ambiguityEpigraphObjPaper`, proving their strict discrepancy when `b_lo α < b_hi α` and
  `γ α ≠ 0` (`ambiguityEpigraphObj_lt_paper`) and an optimal-value counterexample
  (`ambiguityEpigraphPaperOpt_gt_ambiguityWorstCaseHittingProb`).
- For time-dependent unsafe sets `K_xt ⊆ [0, T] × X` (`\label{ex:3}` Case 3, line 1225), the
  domination constraint is `μ_a ≤ μ_T` on `[0, T] × X` rather than `projX μ_T`, paired in the dual
  functional program with `1 ≤ ω` on `K_xt`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Box Moment Ambiguity Sets and Primal Formulations -/

/-- A probability measure `μ₀` supported on `X₀` with moments indexed by `A` in `[b_lo, b_hi]`. -/
def IsAmbiguityInitMeasure {n : ℕ} (X₀ : Set (StateSpace n)) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n)) : Prop :=
  SupportedOn X₀ μ₀ ∧ μ₀ Set.univ = 1 ∧
    ∀ α ∈ A, b_lo α ≤ ∫ x, spaceMonomial α x ∂μ₀ ∧ ∫ x, spaceMonomial α x ∂μ₀ ≤ b_hi α
/-- Defining equality for `IsAmbiguityInitMeasure`. -/
theorem isAmbiguityInitMeasure_def {n : ℕ} (X₀ : Set (StateSpace n)) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n)) :
    IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ = (SupportedOn X₀ μ₀ ∧ μ₀ Set.univ = 1 ∧
      ∀ α ∈ A, b_lo α ≤ ∫ x, spaceMonomial α x ∂μ₀ ∧ ∫ x, spaceMonomial α x ∂μ₀ ≤ b_hi α) := by
  rfl
/-- Characterization of `IsAmbiguityInitMeasure`. -/
@[simp, grind =] theorem isAmbiguityInitMeasure_iff {n : ℕ} (X₀ : Set (StateSpace n))
    (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n)) :
    IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ↔ SupportedOn X₀ μ₀ ∧ μ₀ Set.univ = 1 ∧
      ∀ α ∈ A, b_lo α ≤ ∫ x, spaceMonomial α x ∂μ₀ ∧ ∫ x, spaceMonomial α x ∂μ₀ ≤ b_hi α := by
  rfl

/-- Every feasible initial measure in a box moment ambiguity set is a probability measure. -/
theorem IsAmbiguityInitMeasure.isProbabilityMeasure {n : ℕ} {X₀ : Set (StateSpace n)}
    {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} {μ₀ : Measure (StateSpace n)}
    (h : IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀) : IsProbabilityMeasure μ₀ := by exact ⟨h.2.1⟩

/-- `IsAmbiguityInitMeasure` iff `IsFeasibleInitMeasure` holds for some `b ∈ [b_lo, b_hi]`. -/
theorem isAmbiguityInitMeasure_iff_exists_b {n : ℕ} (X₀ : Set (StateSpace n))
    (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n)) :
    IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ↔
      ∃ b, (∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α) ∧ IsFeasibleInitMeasure X₀ A b μ₀ := by
  refine ⟨fun ⟨hsupp, huniv, hbox⟩ ↦ ⟨fun α ↦ ∫ x, spaceMonomial α x ∂μ₀, hbox,
    (isFeasibleInitMeasure_iff X₀ A _ μ₀).mpr ⟨hsupp, huniv, fun _ _ ↦ rfl⟩⟩, ?_⟩
  rintro ⟨b, hb, hfeas⟩
  obtain ⟨hsupp, huniv, hmom⟩ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hfeas
  exact ⟨hsupp, huniv, fun α hα ↦ by rw [hmom α hα]; exact hb α hα⟩

/-- Achievable finite-horizon hitting probabilities under box moment ambiguity. -/
def ambiguityHittingSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {p | ∃ μ₀, IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ∧ p = μ₀.real {x₀ | hitsSet T X K f x₀}}
/-- Defining equality for `ambiguityHittingSet`. -/
theorem ambiguityHittingSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityHittingSet T X X₀ K f A b_lo b_hi = {p | ∃ μ₀,
      IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ∧ p = μ₀.real {x₀ | hitsSet T X K f x₀}} := by rfl
/-- Membership characterization for `ambiguityHittingSet`. -/
@[simp, grind =] theorem mem_ambiguityHittingSet_iff {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ ambiguityHittingSet T X X₀ K f A b_lo b_hi ↔
      ∃ μ₀, IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ∧
        p = μ₀.real {x₀ | hitsSet T X K f x₀} := by rfl

/-- Worst-case finite-horizon hitting probability under box moment ambiguity. -/
def ambiguityWorstCaseHittingProb {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : ℝ := sSup (ambiguityHittingSet T X X₀ K f A b_lo b_hi)
/-- Defining equality for `ambiguityWorstCaseHittingProb`. -/
theorem ambiguityWorstCaseHittingProb_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi =
      sSup (ambiguityHittingSet T X X₀ K f A b_lo b_hi) := by rfl

/-- Achievable fixed-time unsafe probabilities under box moment ambiguity. -/
def ambiguityFixedTimeSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {p | ∃ μ₀ τ, IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ∧ τ ∈ Icc 0 T ∧
    p = μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K}}
/-- Defining equality for `ambiguityFixedTimeSet`. -/
theorem ambiguityFixedTimeSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityFixedTimeSet T X X₀ K f A b_lo b_hi = {p | ∃ μ₀ τ,
      IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ∧ τ ∈ Icc 0 T ∧
        p = μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K}} := by rfl
/-- Membership characterization for `ambiguityFixedTimeSet`. -/
@[simp, grind =] theorem mem_ambiguityFixedTimeSet_iff {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ ambiguityFixedTimeSet T X X₀ K f A b_lo b_hi ↔ ∃ μ₀ τ,
      IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ∧ τ ∈ Icc 0 T ∧
        p = μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K} := by rfl

/-- Worst-case fixed-time unsafe probability under box moment ambiguity. -/
def ambiguityWorstCaseFixedTimeProb {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : ℝ := sSup (ambiguityFixedTimeSet T X X₀ K f A b_lo b_hi)
/-- Defining equality for `ambiguityWorstCaseFixedTimeProb`. -/
theorem ambiguityWorstCaseFixedTimeProb_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityWorstCaseFixedTimeProb T X X₀ K f A b_lo b_hi =
      sSup (ambiguityFixedTimeSet T X X₀ K f A b_lo b_hi) := by rfl

/-- Feasibility for the measure program with moment vector `b` varying in `[b_lo, b_hi]`. -/
def IsAmbiguityMeasureFeasible {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ)
    (μ₀ : Measure (StateSpace n)) (μ μ_T : Measure (ℝ × StateSpace n))
    (μ_a : Measure (StateSpace n)) : Prop :=
  ∃ b, (∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α) ∧
    IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a
/-- Defining equality for `IsAmbiguityMeasureFeasible`. -/
theorem isAmbiguityMeasureFeasible_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ)
    (μ₀ : Measure (StateSpace n)) (μ μ_T : Measure (ℝ × StateSpace n))
    (μ_a : Measure (StateSpace n)) :
    IsAmbiguityMeasureFeasible T X X₀ K f A b_lo b_hi μ₀ μ μ_T μ_a =
      (∃ b, (∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α) ∧
        IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) := by rfl
/-- Characterization of `IsAmbiguityMeasureFeasible`. -/
@[simp, grind =] theorem isAmbiguityMeasureFeasible_iff {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) (μ_a : Measure (StateSpace n)) :
    IsAmbiguityMeasureFeasible T X X₀ K f A b_lo b_hi μ₀ μ μ_T μ_a ↔
      ∃ b, (∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α) ∧
        IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a := by rfl

/-- Direct characterization of `IsAmbiguityMeasureFeasible` via `IsAmbiguityInitMeasure`. -/
theorem isAmbiguityMeasureFeasible_iff_init {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ)
    (μ₀ : Measure (StateSpace n)) (μ μ_T : Measure (ℝ × StateSpace n))
    (μ_a : Measure (StateSpace n)) :
    IsAmbiguityMeasureFeasible T X X₀ K f A b_lo b_hi μ₀ μ μ_T μ_a ↔
      IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K μ_a ∧
        IsWeakLiouville T X f μ₀ μ μ_T ∧ μ_a ≤ projX μ_T := by
  rw [isAmbiguityMeasureFeasible_iff, isAmbiguityInitMeasure_iff_exists_b]
  exact ⟨fun ⟨b, hb, hm⟩ ↦ ⟨⟨b, hb, hm.1⟩, hm.2⟩, fun ⟨⟨b, hb, hμ₀⟩, hr⟩ ↦ ⟨b, hb, hμ₀, hr⟩⟩

/-- Set of achievable objective values `μ_a.real Set.univ` in the ambiguity measure program. -/
def ambiguityMeasureSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {p | ∃ μ₀ μ μ_T μ_a,
    IsAmbiguityMeasureFeasible T X X₀ K f A b_lo b_hi μ₀ μ μ_T μ_a ∧ p = μ_a.real Set.univ}
/-- Defining equality for `ambiguityMeasureSet`. -/
theorem ambiguityMeasureSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityMeasureSet T X X₀ K f A b_lo b_hi = {p | ∃ μ₀ μ μ_T μ_a,
      IsAmbiguityMeasureFeasible T X X₀ K f A b_lo b_hi μ₀ μ μ_T μ_a ∧
        p = μ_a.real Set.univ} := by rfl
/-- Membership characterization for `ambiguityMeasureSet`. -/
@[simp, grind =] theorem mem_ambiguityMeasureSet_iff {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ ambiguityMeasureSet T X X₀ K f A b_lo b_hi ↔ ∃ μ₀ μ μ_T μ_a,
      IsAmbiguityMeasureFeasible T X X₀ K f A b_lo b_hi μ₀ μ μ_T μ_a ∧
        p = μ_a.real Set.univ := by rfl

/-- Optimal value of the infinite-dimensional measure program under box moment ambiguity. -/
def ambiguityMeasureOpt {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : ℝ := sSup (ambiguityMeasureSet T X X₀ K f A b_lo b_hi)
/-- Defining equality for `ambiguityMeasureOpt`. -/
theorem ambiguityMeasureOpt_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityMeasureOpt T X X₀ K f A b_lo b_hi =
      sSup (ambiguityMeasureSet T X X₀ K f A b_lo b_hi) := by rfl

/-- Every achievable hitting probability under box moment ambiguity lies in `[0, 1]`. -/
theorem ambiguityHittingSet_subset_Icc {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityHittingSet T X X₀ K f A b_lo b_hi ⊆ Icc 0 1 := by
  rintro p ⟨μ₀, hμ₀, rfl⟩
  have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `ambiguityHittingSet` is bounded above by `1`. -/
theorem ambiguityHittingSet_bddAbove {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    BddAbove (ambiguityHittingSet T X X₀ K f A b_lo b_hi) := by
  exact ⟨1, fun _ hp ↦ (ambiguityHittingSet_subset_Icc T X X₀ K f A b_lo b_hi hp).2⟩

/-- The worst-case hitting probability under box moment ambiguity is nonnegative. -/
theorem ambiguityWorstCaseHittingProb_nonneg {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi := by
  exact Real.sSup_nonneg fun _ hp ↦ (ambiguityHittingSet_subset_Icc T X X₀ K f A b_lo b_hi hp).1

/-- The fixed-time worst-case probability never exceeds the hitting probability. -/
theorem ambiguityWorstCaseFixedTimeProb_le_ambiguityWorstCaseHittingProb {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityWorstCaseFixedTimeProb T X X₀ K f A b_lo b_hi ≤
      ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi := by
  rw [ambiguityWorstCaseFixedTimeProb_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (ambiguityWorstCaseHittingProb_nonneg T X X₀ K f A b_lo b_hi)
  obtain ⟨μ₀, τ, hμ₀, hτ, rfl⟩ := hp
  have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
  have hle : μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K} ≤ μ₀.real {x₀ | hitsSet T X K f x₀} :=
    measureReal_mono fun _ hx₀ ↦ (hitsSet_iff T X K f _).mpr ⟨τ, hτ, hx₀⟩
  exact hle.trans (le_csSup (ambiguityHittingSet_bddAbove T X X₀ K f A b_lo b_hi) ⟨μ₀, hμ₀, rfl⟩)

/-- Every achievable objective value of the ambiguity measure program lies in `[0, 1]`. -/
theorem ambiguityMeasureSet_subset_Icc {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityMeasureSet T X X₀ K f A b_lo b_hi ⊆ Icc 0 1 := by
  rintro p ⟨μ₀, μ, μ_T, μ_a, ⟨b, _, hfeas⟩, rfl⟩
  exact measureProgramSet_subset_Icc T X X₀ K f A b ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩

/-- `ambiguityMeasureSet` is bounded above by `1`. -/
theorem ambiguityMeasureSet_bddAbove {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    BddAbove (ambiguityMeasureSet T X X₀ K f A b_lo b_hi) := by
  exact ⟨1, fun _ hp ↦ (ambiguityMeasureSet_subset_Icc T X X₀ K f A b_lo b_hi hp).2⟩

/-- The optimal value of the ambiguity measure program is nonnegative. -/
theorem ambiguityMeasureOpt_nonneg {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ ambiguityMeasureOpt T X X₀ K f A b_lo b_hi := by
  exact Real.sSup_nonneg fun _ hp ↦ (ambiguityMeasureSet_subset_Icc T X X₀ K f A b_lo b_hi hp).1

/-! ### 2. Dual Functional and Epigraph Reformulations -/

/-- Exact piecewise-linear dual objective under box ambiguity. -/
def ambiguityFunctionalObj {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : ℝ :=
  -ν - ∑ α ∈ A, ((b_hi α + b_lo α) / 2) * γ α + ∑ α ∈ A, ((b_hi α - b_lo α) / 2) * |γ α|
/-- Defining equality for `ambiguityFunctionalObj`. -/
theorem ambiguityFunctionalObj_def {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityFunctionalObj A b_lo b_hi γ ν = -ν - ∑ α ∈ A, ((b_hi α + b_lo α) / 2) * γ α +
      ∑ α ∈ A, ((b_hi α - b_lo α) / 2) * |γ α| := by rfl
/-- Pointwise evaluation formula for `ambiguityFunctionalObj`. -/
@[simp, grind =] theorem ambiguityFunctionalObj_apply {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityFunctionalObj A b_lo b_hi γ ν = -ν - ∑ α ∈ A, ((b_hi α + b_lo α) / 2) * γ α +
      ∑ α ∈ A, ((b_hi α - b_lo α) / 2) * |γ α| := by rfl

/-- Exact epigraph dual objective with `t_α ≥ |γ_α|`. -/
def ambiguityEpigraphObj {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : ℝ :=
  -ν - ∑ α ∈ A, (((b_hi α + b_lo α) / 2) * γ α - ((b_hi α - b_lo α) / 2) * t α)
/-- Defining equality for `ambiguityEpigraphObj`. -/
theorem ambiguityEpigraphObj_def {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityEpigraphObj A b_lo b_hi γ t ν =
      -ν - ∑ α ∈ A, (((b_hi α + b_lo α) / 2) * γ α - ((b_hi α - b_lo α) / 2) * t α) := by rfl
/-- Pointwise evaluation formula for `ambiguityEpigraphObj`. -/
@[simp, grind =] theorem ambiguityEpigraphObj_apply {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityEpigraphObj A b_lo b_hi γ t ν =
      -ν - ∑ α ∈ A, (((b_hi α + b_lo α) / 2) * γ α - ((b_hi α - b_lo α) / 2) * t α) := by rfl

/-- Literal display expression from `(36a)` (`\label{eq:additional_cons}` block, line 883), which
omits the `1/2` factor on `(b_hi α - b_lo α) * t α`. -/
def ambiguityEpigraphObjPaper {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : ℝ :=
  -ν - (1 / 2) * ∑ α ∈ A, (b_hi α + b_lo α) * γ α + ∑ α ∈ A, (b_hi α - b_lo α) * t α
/-- Defining equality for `ambiguityEpigraphObjPaper`. -/
theorem ambiguityEpigraphObjPaper_def {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityEpigraphObjPaper A b_lo b_hi γ t ν =
      -ν - (1 / 2) * ∑ α ∈ A, (b_hi α + b_lo α) * γ α + ∑ α ∈ A, (b_hi α - b_lo α) * t α := by rfl
/-- Pointwise evaluation formula for `ambiguityEpigraphObjPaper`. -/
@[simp, grind =] theorem ambiguityEpigraphObjPaper_apply {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityEpigraphObjPaper A b_lo b_hi γ t ν =
      -ν - (1 / 2) * ∑ α ∈ A, (b_hi α + b_lo α) * γ α + ∑ α ∈ A, (b_hi α - b_lo α) * t α := by rfl

/-- For every moment vector `b` in `[b_lo, b_hi]`, `functionalObj` never exceeds
`ambiguityFunctionalObj`. -/
theorem functionalObj_le_ambiguityFunctionalObj {n : ℕ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi b : (Fin n →₀ ℕ) → ℝ} (hb : ∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    functionalObj A b γ ν ≤ ambiguityFunctionalObj A b_lo b_hi γ ν := by
  rw [functionalObj_apply, ambiguityFunctionalObj_apply]
  have hsum : ∑ α ∈ A, -γ α * b α ≤
      ∑ α ∈ A, (-((b_hi α + b_lo α) / 2) * γ α + ((b_hi α - b_lo α) / 2) * |γ α|) := by
    refine Finset.sum_le_sum fun α hα ↦ ?_
    obtain ⟨hlo, hhi⟩ := hb α hα
    by_cases hγ : 0 ≤ γ α
    · rw [abs_of_nonneg hγ]; nlinarith
    · rw [abs_of_neg (not_le.mp hγ)]; nlinarith
  simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hsum; linarith

/-- Whenever `b_lo ≤ b_hi` on `A`, there exists `b` in `[b_lo, b_hi]` attaining
`functionalObj A b γ ν = ambiguityFunctionalObj A b_lo b_hi γ ν`. -/
theorem exists_b_functionalObj_eq_ambiguityFunctionalObj {n : ℕ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} (hb : ∀ α ∈ A, b_lo α ≤ b_hi α)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ∃ b, (∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α) ∧
      functionalObj A b γ ν = ambiguityFunctionalObj A b_lo b_hi γ ν := by
  refine ⟨fun α ↦ if 0 ≤ γ α then b_lo α else b_hi α, fun α hα ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact ⟨le_rfl, hb α hα⟩
    · exact ⟨hb α hα, le_rfl⟩
  · rw [functionalObj_apply, ambiguityFunctionalObj_apply]
    have hsum : ∑ α ∈ A, γ α * (if 0 ≤ γ α then b_lo α else b_hi α) =
        ∑ α ∈ A, (((b_hi α + b_lo α) / 2) * γ α - ((b_hi α - b_lo α) / 2) * |γ α|) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs with hγ
      · rw [abs_of_nonneg hγ]; ring
      · rw [abs_of_neg (not_le.mp hγ)]; ring
    rw [hsum, Finset.sum_sub_distrib]; ring

/-- At `t α = |γ α|`, `ambiguityEpigraphObj` equals `ambiguityFunctionalObj`. -/
theorem ambiguityEpigraphObj_abs {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityEpigraphObj A b_lo b_hi γ (fun α ↦ |γ α|) ν =
      ambiguityFunctionalObj A b_lo b_hi γ ν := by
  rw [ambiguityEpigraphObj_apply, ambiguityFunctionalObj_apply, Finset.sum_sub_distrib]; ring

/-- Under `γ α ≤ t α` and `-γ α ≤ t α` with `b_lo ≤ b_hi` on `A`, `ambiguityFunctionalObj` is
bounded above by `ambiguityEpigraphObj`. -/
theorem ambiguityFunctionalObj_le_ambiguityEpigraphObj {n : ℕ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ} (hb : ∀ α ∈ A, b_lo α ≤ b_hi α)
    (ht : ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α) (ν : ℝ) :
    ambiguityFunctionalObj A b_lo b_hi γ ν ≤ ambiguityEpigraphObj A b_lo b_hi γ t ν := by
  rw [ambiguityFunctionalObj_apply, ambiguityEpigraphObj_apply, Finset.sum_sub_distrib]
  have hle : ∑ α ∈ A, ((b_hi α - b_lo α) / 2) * |γ α| ≤
      ∑ α ∈ A, ((b_hi α - b_lo α) / 2) * t α := Finset.sum_le_sum fun α hα ↦
    mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(ht α hα).2], (ht α hα).1⟩)
      (by linarith [hb α hα])
  linarith

/-- Exact difference between the literal display `(36a)` objective `ambiguityEpigraphObjPaper` and
`ambiguityEpigraphObj`. -/
theorem ambiguityEpigraphObjPaper_sub_ambiguityEpigraphObj {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityEpigraphObjPaper A b_lo b_hi γ t ν - ambiguityEpigraphObj A b_lo b_hi γ t ν =
      ∑ α ∈ A, ((b_hi α - b_lo α) / 2) * t α := by
  rw [ambiguityEpigraphObjPaper_apply, ambiguityEpigraphObj_apply, Finset.sum_sub_distrib]
  have h1 : ∑ α ∈ A, (b_hi α + b_lo α) / 2 * γ α =
      1 / 2 * ∑ α ∈ A, (b_hi α + b_lo α) * γ α := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ α ∈ A, (b_hi α - b_lo α) * t α - ∑ α ∈ A, (b_hi α - b_lo α) / 2 * t α =
      ∑ α ∈ A, (b_hi α - b_lo α) / 2 * t α := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Discrepancy lemma for display `(36a)`: whenever `b_lo ≤ b_hi` and `t ≥ |γ|` on `A` and some
`α₀ ∈ A` has strict width `b_lo α₀ < b_hi α₀` and `γ α₀ ≠ 0`, `ambiguityEpigraphObjPaper` strictly
overestimates `ambiguityEpigraphObj`. -/
theorem ambiguityEpigraphObj_lt_paper {n : ℕ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi γ t : (Fin n →₀ ℕ) → ℝ} (hb : ∀ α ∈ A, b_lo α ≤ b_hi α)
    (ht : ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α) (hstrict : ∃ α ∈ A, b_lo α < b_hi α ∧ γ α ≠ 0)
    (ν : ℝ) :
    ambiguityEpigraphObj A b_lo b_hi γ t ν < ambiguityEpigraphObjPaper A b_lo b_hi γ t ν := by
  obtain ⟨α₀, hα₀, hlt_b, hγ₀⟩ := hstrict
  have hpos : 0 < ∑ α ∈ A, ((b_hi α - b_lo α) / 2) * t α := by
    refine Finset.sum_pos' (fun α hα ↦ mul_nonneg (by linarith [hb α hα])
      ((abs_nonneg (γ α)).trans (abs_le.mpr ⟨by linarith [(ht α hα).2], (ht α hα).1⟩)))
      ⟨α₀, hα₀, mul_pos (by linarith) ((abs_pos.mpr hγ₀).trans_le
        (abs_le.mpr ⟨by linarith [(ht α₀ hα₀).2], (ht α₀ hα₀).1⟩))⟩
  linarith [ambiguityEpigraphObjPaper_sub_ambiguityEpigraphObj A b_lo b_hi γ t ν]

/-- Set of achievable dual objective values using `ambiguityFunctionalObj`. -/
def ambiguityFunctionalSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {c | ∃ ω γ ν, IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧
    c = ambiguityFunctionalObj A b_lo b_hi γ ν}
/-- Defining equality for `ambiguityFunctionalSet`. -/
theorem ambiguityFunctionalSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityFunctionalSet T X X₀ K f A b_lo b_hi = {c | ∃ ω γ ν,
      IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧
        c = ambiguityFunctionalObj A b_lo b_hi γ ν} := by rfl
/-- Membership characterization for `ambiguityFunctionalSet`. -/
@[simp, grind =] theorem mem_ambiguityFunctionalSet_iff {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} {c : ℝ} :
    c ∈ ambiguityFunctionalSet T X X₀ K f A b_lo b_hi ↔ ∃ ω γ ν,
      IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧
        c = ambiguityFunctionalObj A b_lo b_hi γ ν := by rfl

/-- Real-valued infimum of the ambiguity functional program. -/
def ambiguityFunctionalOpt {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : ℝ := sInf (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi)
/-- Defining equality for `ambiguityFunctionalOpt`. -/
theorem ambiguityFunctionalOpt_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi =
      sInf (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi) := by rfl

/-- Feasibility for the epigraph-linearized dual program. -/
def IsAmbiguityEpigraphFeasible {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (ω : ℝ × StateSpace n → ℝ) (γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : Prop :=
  IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧ ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α
/-- Defining equality for `IsAmbiguityEpigraphFeasible`. -/
theorem isAmbiguityEpigraphFeasible_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (ω : ℝ × StateSpace n → ℝ) (γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsAmbiguityEpigraphFeasible T X X₀ K f A ω γ t ν =
      (IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧ ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α) := by rfl
/-- Characterization of `IsAmbiguityEpigraphFeasible`. -/
@[simp, grind =] theorem isAmbiguityEpigraphFeasible_iff {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ) (γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsAmbiguityEpigraphFeasible T X X₀ K f A ω γ t ν ↔
      IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧ ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α := by rfl

/-- Set of achievable objective values in the epigraph-linearized ambiguity program. -/
def ambiguityEpigraphSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {c | ∃ ω γ t ν, IsAmbiguityEpigraphFeasible T X X₀ K f A ω γ t ν ∧
    c = ambiguityEpigraphObj A b_lo b_hi γ t ν}
/-- Defining equality for `ambiguityEpigraphSet`. -/
theorem ambiguityEpigraphSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityEpigraphSet T X X₀ K f A b_lo b_hi = {c | ∃ ω γ t ν,
      IsAmbiguityEpigraphFeasible T X X₀ K f A ω γ t ν ∧
        c = ambiguityEpigraphObj A b_lo b_hi γ t ν} := by rfl
/-- Membership characterization for `ambiguityEpigraphSet`. -/
@[simp, grind =] theorem mem_ambiguityEpigraphSet_iff {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} {c : ℝ} :
    c ∈ ambiguityEpigraphSet T X X₀ K f A b_lo b_hi ↔ ∃ ω γ t ν,
      IsAmbiguityEpigraphFeasible T X X₀ K f A ω γ t ν ∧
        c = ambiguityEpigraphObj A b_lo b_hi γ t ν := by rfl

/-- Real-valued infimum of the epigraph-linearized ambiguity functional program. -/
def ambiguityEpigraphOpt {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) : ℝ := sInf (ambiguityEpigraphSet T X X₀ K f A b_lo b_hi)
/-- Defining equality for `ambiguityEpigraphOpt`. -/
theorem ambiguityEpigraphOpt_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityEpigraphOpt T X X₀ K f A b_lo b_hi =
      sInf (ambiguityEpigraphSet T X X₀ K f A b_lo b_hi) := by rfl

/-- `1` is always achievable in `ambiguityFunctionalSet` via `(ω, γ, ν) = (1, 0, -1)`. -/
theorem one_mem_ambiguityFunctionalSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    (1 : ℝ) ∈ ambiguityFunctionalSet T X X₀ K f A b_lo b_hi := by
  exact ⟨fun _ ↦ 1, 0, -1, ⟨contDiff_const, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, by simp⟩

/-- `ambiguityFunctionalSet` is always nonempty. -/
theorem ambiguityFunctionalSet_nonempty {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi).Nonempty := by
  exact ⟨1, one_mem_ambiguityFunctionalSet T X X₀ K f A b_lo b_hi⟩

/-- `ambiguityFunctionalSet` is always a subset of `ambiguityEpigraphSet` (setting `t = |γ|`). -/
theorem ambiguityFunctionalSet_subset_ambiguityEpigraphSet {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityFunctionalSet T X X₀ K f A b_lo b_hi ⊆
      ambiguityEpigraphSet T X X₀ K f A b_lo b_hi := by
  rintro c ⟨ω, γ, ν, hfunc, rfl⟩
  exact ⟨ω, γ, fun α ↦ |γ α|, ν, ⟨hfunc, fun α _ ↦ ⟨le_abs_self _, neg_le_abs _⟩⟩,
    (ambiguityEpigraphObj_abs A b_lo b_hi γ ν).symm⟩

/-- `ambiguityEpigraphSet` is always nonempty. -/
theorem ambiguityEpigraphSet_nonempty {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    (ambiguityEpigraphSet T X X₀ K f A b_lo b_hi).Nonempty := by
  exact (ambiguityFunctionalSet_nonempty T X X₀ K f A b_lo b_hi).mono
    (ambiguityFunctionalSet_subset_ambiguityEpigraphSet T X X₀ K f A b_lo b_hi)

/-- Exact equivalence of the `|γ|` functional formulation and the epigraph `t` reformulation
whenever `b_lo ≤ b_hi` on `A`. -/
theorem ambiguityFunctionalOpt_eq_ambiguityEpigraphOpt {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} (hb : ∀ α ∈ A, b_lo α ≤ b_hi α) :
    ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi =
      ambiguityEpigraphOpt T X X₀ K f A b_lo b_hi := by
  rw [ambiguityFunctionalOpt_def, ambiguityEpigraphOpt_def]
  have hsub := ambiguityFunctionalSet_subset_ambiguityEpigraphSet T X X₀ K f A b_lo b_hi
  have hbdd_iff : BddBelow (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi) ↔
      BddBelow (ambiguityEpigraphSet T X X₀ K f A b_lo b_hi) := by
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun h ↦ h.mono hsub⟩
    rintro c ⟨ω, γ, t, ν, ⟨hfunc, ht⟩, rfl⟩
    exact (hm ⟨ω, γ, ν, hfunc, rfl⟩).trans
      (ambiguityFunctionalObj_le_ambiguityEpigraphObj hb ht ν)
  by_cases hbdd : BddBelow (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi)
  · refine le_antisymm ?_ (csInf_le_csInf (hbdd_iff.mp hbdd)
      (ambiguityFunctionalSet_nonempty T X X₀ K f A b_lo b_hi) hsub)
    refine le_csInf (ambiguityEpigraphSet_nonempty T X X₀ K f A b_lo b_hi) ?_
    rintro c ⟨ω, γ, t, ν, ⟨hfunc, ht⟩, rfl⟩
    exact (csInf_le hbdd ⟨ω, γ, ν, hfunc, rfl⟩).trans
      (ambiguityFunctionalObj_le_ambiguityEpigraphObj hb ht ν)
  · have hbdd' : ¬BddBelow (ambiguityEpigraphSet T X X₀ K f A b_lo b_hi) :=
      fun h ↦ hbdd (hbdd_iff.mpr h)
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hbdd']

/-- Optimal-value counterexample for display `(36a)`: on `StateSpace 1` at `T = 0` with `f = 0`,
`X = X₀ = {x | x 0 ∈ [-1, 1]}`, `K = {x | x 0 ∈ [1/2, 1]}`, `A = {Finsupp.single 0 1}`, and
`[b_lo, b_hi] = [-1/2, 0]`, the worst-case hitting probability is at most `2 / 3`, whereas every
feasible epigraph tuple `(ω, γ, t, ν)` gives `ambiguityEpigraphObjPaper ≥ 5 / 6 > 2 / 3`. -/
theorem ambiguityEpigraphPaperOpt_gt_ambiguityWorstCaseHittingProb :
    let X : Set (StateSpace 1) := {x | x 0 ∈ Icc (-1 : ℝ) 1}
    let K : Set (StateSpace 1) := {x | x 0 ∈ Icc (1 / 2 : ℝ) 1}
    let α₀ : Fin 1 →₀ ℕ := Finsupp.single 0 1
    let A : Finset (Fin 1 →₀ ℕ) := {α₀}
    let b_lo : (Fin 1 →₀ ℕ) → ℝ := fun _ ↦ -1 / 2
    let b_hi : (Fin 1 →₀ ℕ) → ℝ := fun _ ↦ 0
    ambiguityWorstCaseHittingProb 0 X X K 0 A b_lo b_hi ≤ 2 / 3 ∧
      ∀ ω γ t ν, IsAmbiguityEpigraphFeasible 0 X X K 0 A ω γ t ν →
        5 / 6 ≤ ambiguityEpigraphObjPaper A b_lo b_hi γ t ν := by
  intro X K α₀ A b_lo b_hi
  have hX_cpt : IsCompact X := by
    have heq : X = (EuclideanSpace.equiv (Fin 1) ℝ) ⁻¹'
        (Set.pi Set.univ fun _ ↦ Icc (-1 : ℝ) 1) := by
      ext x; simp only [X, mem_preimage, Set.mem_univ_pi, Fin.forall_fin_one]; rfl
    rw [heq]; exact (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmon : ∀ x : StateSpace 1, spaceMonomial α₀ x = x 0 :=
    fun x ↦ by simp [spaceMonomial_def, α₀]
  refine ⟨?_, fun ω γ t ν hfeas ↦ ?_⟩
  · rw [ambiguityWorstCaseHittingProb_def]
    refine Real.sSup_le (fun p hp ↦ ?_) (by norm_num)
    obtain ⟨μ₀, ⟨hsupp, huniv, hbox⟩, rfl⟩ := hp
    have : IsProbabilityMeasure μ₀ := ⟨huniv⟩
    have huniv_r : μ₀.real Set.univ = 1 := by simp [Measure.real, huniv]
    have hH_sub : {x₀ | hitsSet 0 X K 0 x₀} ⊆ K := fun x₀ hx₀ ↦ by
      obtain ⟨τ, hτ, hmem⟩ := (hitsSet_iff 0 X K 0 x₀).mp hx₀
      rwa [le_antisymm hτ.2 hτ.1, trajectory_init] at hmem
    have hK_meas : MeasurableSet K :=
      isClosed_Icc.measurableSet.preimage (EuclideanSpace.proj 0).continuous.measurable
    have hint_x : Integrable (fun x : StateSpace 1 ↦ x 0) μ₀ :=
      hsupp.integrable_of_continuousOn hX_cpt (EuclideanSpace.proj 0).continuous.continuousOn
    have hpt : ∀ᵐ x ∂μ₀, K.indicator (fun _ ↦ (3 / 2 : ℝ)) x ≤ x 0 + 1 := by
      filter_upwards [ae_iff.mpr hsupp.compl_eq_zero] with x hx
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]; linarith [hxK.1]
      · rw [indicator_of_notMem hxK]; linarith [hx.1]
    have hint_le : ∫ x, K.indicator (fun _ ↦ (3 / 2 : ℝ)) x ∂μ₀ ≤ ∫ x, (x 0 + 1) ∂μ₀ :=
      integral_mono_ae ((integrable_indicator_iff hK_meas).mpr integrableOn_const)
        (hint_x.add (integrable_const 1)) hpt
    rw [integral_indicator_const _ hK_meas, smul_eq_mul,
      integral_add hint_x (integrable_const 1), integral_const, smul_eq_mul,
      huniv_r, one_mul] at hint_le
    have hmom_hi : ∫ x, x 0 ∂μ₀ ≤ 0 := by
      simpa [hmon, b_hi] using (hbox α₀ (Finset.mem_singleton_self α₀)).2
    exact (measureReal_mono hH_sub).trans (by linarith)
  · obtain ⟨⟨_, hωK, hωX, _, hω0⟩, ht⟩ := hfeas
    let xL : StateSpace 1 := !₂[-1]; let xR : StateSpace 1 := !₂[1 / 2]
    have hxL : xL ∈ X := by simp [X, xL]
    have hxR_X : xR ∈ X := by simp [X, xR]; norm_num
    have hxR_K : xR ∈ K := by simp [K, xR]; norm_num
    have h0L := hωX (0, xL) ⟨⟨le_rfl, le_rfl⟩, hxL⟩
    have h1R := hωK (0, xR) ⟨⟨le_rfl, le_rfl⟩, hxR_K⟩
    have hiL := hω0 xL hxL; have hiR := hω0 xR hxR_X
    simp only [A, Finset.sum_singleton, hmon, xL, xR, Matrix.cons_val_zero] at hiL hiR
    have ht0 := ht α₀ (Finset.mem_singleton_self α₀)
    simp only [ambiguityEpigraphObjPaper_apply, A, Finset.sum_singleton, b_lo, b_hi]
    by_cases hγ : γ α₀ ≤ -2 / 3 <;> linarith [ht0.1, ht0.2]

/-! ### 3. Zero-Gap Tightness and Box Monotonicity under Moment Ambiguity -/

/-- Under forward invariance and compactness, the worst-case hitting probability under box moment
ambiguity equals the optimal value of the ambiguity measure program. -/
theorem ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsClosed K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi =
      ambiguityMeasureOpt T X X₀ K f A b_lo b_hi := by
  refine le_antisymm ?_ ?_
  · rw [ambiguityWorstCaseHittingProb_def]
    refine Real.sSup_le (fun p hp ↦ ?_) (ambiguityMeasureOpt_nonneg T X X₀ K f A b_lo b_hi)
    obtain ⟨μ₀, hμ₀, rfl⟩ := hp
    obtain ⟨b, hb, hμ₀_b⟩ := (isAmbiguityInitMeasure_iff_exists_b X₀ A b_lo b_hi μ₀).mp hμ₀
    obtain ⟨hfeas, hobj⟩ := feasible_of_hitsSet hT hX hf hinv hK hμ₀_b
    exact le_csSup (ambiguityMeasureSet_bddAbove T X X₀ K f A b_lo b_hi)
      ⟨μ₀, _, _, _, ⟨b, hb, hfeas⟩, hobj.symm⟩
  · rw [ambiguityMeasureOpt_def]
    refine Real.sSup_le (fun p hp ↦ ?_)
      (ambiguityWorstCaseHittingProb_nonneg T X X₀ K f A b_lo b_hi)
    obtain ⟨μ₀, μ, μ_T, μ_a, ⟨b, hb, hfeas⟩, rfl⟩ := hp
    have hμ₀ : IsAmbiguityInitMeasure X₀ A b_lo b_hi μ₀ :=
      (isAmbiguityInitMeasure_iff_exists_b X₀ A b_lo b_hi μ₀).mpr
        ⟨b, hb, (isMeasureProgramFeasible_iff T X X₀ K f A b μ₀ μ μ_T μ_a).mp hfeas |>.1⟩
    exact (measureProgram_le_hittingProb hT hX hX₀ hK hf hinv hfeas).trans
      (le_csSup (ambiguityHittingSet_bddAbove T X X₀ K f A b_lo b_hi) ⟨μ₀, hμ₀, rfl⟩)

/-- Weak duality under box moment ambiguity between any feasible measure tuple and any feasible
dual barrier certificate. -/
theorem ambiguityMeasure_le_ambiguityFunctional {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)}
    (hmeas : IsAmbiguityMeasureFeasible T X X₀ K f A b_lo b_hi μ₀ μ μ_T μ_a)
    {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hfunc : IsFunctionalProgramFeasible T X X₀ K f A ω γ ν) :
    μ_a.real Set.univ ≤ ambiguityFunctionalObj A b_lo b_hi γ ν := by
  obtain ⟨b, hb, hmeas_b⟩ := hmeas
  exact (measureProgram_le_functionalProgram hX hX₀X hf hmeas_b hfunc).trans
    (functionalObj_le_ambiguityFunctionalObj hb γ ν)

private lemma lieDeriv_finset_sum {n : ℕ} {ι : Type*} (I : Finset ι)
    (f : ℝ → StateSpace n → StateSpace n) (θ : ι → ℝ) (ω : ι → ℝ × StateSpace n → ℝ)
    (hω : ∀ i ∈ I, ContDiff ℝ 1 (ω i)) (z : ℝ × StateSpace n) :
    lieDeriv f (fun y ↦ ∑ i ∈ I, θ i * ω i y) z.1 z.2 =
      ∑ i ∈ I, θ i * lieDeriv f (ω i) z.1 z.2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    have hj_cd : ContDiff ℝ 1 (fun y ↦ θ j * ω j y) :=
      contDiff_const.mul (hω j (Finset.mem_insert_self j J))
    have hJ_cd : ContDiff ℝ 1 (fun y ↦ ∑ i ∈ J, θ i * ω i y) :=
      ContDiff.sum fun i hi ↦ contDiff_const.mul (hω i (Finset.mem_insert_of_mem hi))
    have hfn : (fun y ↦ ∑ i ∈ insert j J, θ i * ω i y) =
        (fun y ↦ θ j * ω j y) + (fun y ↦ ∑ i ∈ J, θ i * ω i y) := by
      ext y; simp [Finset.sum_insert hj]
    rw [hfn, lieDeriv_add f (hj_cd.differentiable one_ne_zero z)
      (hJ_cd.differentiable one_ne_zero z), Finset.sum_insert hj,
      ih (fun i hi ↦ hω i (Finset.mem_insert_of_mem hi)),
      show (fun y ↦ θ j * ω j y) = θ j • ω j from rfl, lieDeriv_smul]

private lemma isFunctionalProgramFeasible_convex_comb {n : ℕ} {ι : Type*} (I : Finset ι)
    {T : ℝ} {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {θ : ι → ℝ} (hθ_nn : ∀ i ∈ I, 0 ≤ θ i) (hθ_sum : ∑ i ∈ I, θ i = 1)
    {ω : ι → ℝ × StateSpace n → ℝ} {γ : ι → (Fin n →₀ ℕ) → ℝ} {ν : ι → ℝ}
    (hfeas : ∀ i ∈ I, IsFunctionalProgramFeasible T X X₀ K f A (ω i) (γ i) (ν i)) :
    IsFunctionalProgramFeasible T X X₀ K f A (fun z ↦ ∑ i ∈ I, θ i * ω i z)
      (fun α ↦ ∑ i ∈ I, θ i * γ i α) (∑ i ∈ I, θ i * ν i) := by
  refine ⟨ContDiff.sum fun i hi ↦ contDiff_const.mul (hfeas i hi).1, ?_,
    fun z hz ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (hθ_nn i hi) ((hfeas i hi).2.2.1 z hz),
    ?_, ?_⟩
  · intro z hz
    calc (1 : ℝ) = ∑ i ∈ I, θ i * 1 := by simp [hθ_sum]
      _ ≤ ∑ i ∈ I, θ i * ω i z := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left ((hfeas i hi).2.1 z hz) (hθ_nn i hi)
  · intro z hz
    rw [lieDeriv_finset_sum I f θ ω (fun i hi ↦ (hfeas i hi).1) z]
    exact Finset.sum_nonpos fun i hi ↦
      mul_nonpos_of_nonneg_of_nonpos (hθ_nn i hi) ((hfeas i hi).2.2.2.1 z hz)
  · intro x hx
    have heq : -(∑ i ∈ I, θ i * ω i (0, x)) - (∑ i ∈ I, θ i * ν i) -
        ∑ α ∈ A, (∑ i ∈ I, θ i * γ i α) * spaceMonomial α x =
        ∑ i ∈ I, θ i * (-ω i (0, x) - ν i - ∑ α ∈ A, γ i α * spaceMonomial α x) := by
      simp_rw [Finset.sum_mul, mul_sub, Finset.mul_sum]; rw [Finset.sum_comm (s := A) (t := I)]
      simp only [Finset.sum_sub_distrib, mul_assoc, mul_neg, Finset.sum_neg_distrib]
    rw [heq]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hθ_nn i hi) ((hfeas i hi).2.2.2.2 x hx)

private lemma exists_uniform_functional_lt_of_pointwise {n : ℕ} {T M : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ} (hb : ∀ α ∈ A, b_lo α ≤ b_hi α)
    (hpt : ∀ w : A → ℝ, (∀ α : A, b_lo α.1 ≤ w α ∧ w α ≤ b_hi α.1) →
      ∃ ω γ ν, IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧ -ν - ∑ α : A, γ α.1 * w α < M) :
    ∃ ω γ ν, IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧
      ambiguityFunctionalObj A b_lo b_hi γ ν < M := by
  classical
  let B : Set (A → ℝ) := Set.pi Set.univ fun α : A ↦ Icc (b_lo α.1) (b_hi α.1)
  have hB_ne : B.Nonempty := ⟨fun α ↦ b_lo α.1, fun α _ ↦ ⟨le_rfl, hb α.1 α.2⟩⟩
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_conv : Convex ℝ B := convex_pi fun _ _ ↦ convex_Icc _ _
  let g (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) (w : A → ℝ) : ℝ := -ν - ∑ α : A, γ α.1 * w α - M
  have hg_cont : ∀ γ ν, Continuous (g γ ν) := fun γ ν ↦
    (continuous_const.sub (continuous_finsetSum _ fun α _ ↦
      continuous_const.mul (continuous_apply α))).sub continuous_const
  have hex : ∀ x : B, ∃ ω γ ν, IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧
      g γ ν x.1 < 0 := fun ⟨w, hw⟩ ↦ by
    obtain ⟨ω, γ, ν, hfeas, hlt⟩ := hpt w (fun α ↦ hw α (mem_univ α))
    exact ⟨ω, γ, ν, hfeas, sub_neg.mpr hlt⟩
  choose ω_x γ_x ν_x hfeas_x hlt_x using hex
  obtain ⟨I, hcover⟩ := hB_cpt.elim_finite_subcover (fun x : B ↦ {w | g (γ_x x) (ν_x x) w < 0})
    (fun x ↦ isOpen_lt (hg_cont _ _) continuous_const)
    fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, hlt_x ⟨w, hw⟩⟩
  let Φ : (A → ℝ) → (I → ℝ) := fun w i ↦ g (γ_x i.1) (ν_x i.1) w
  have hKB_cpt : IsCompact (Φ '' B) := hB_cpt.image (continuous_pi fun _ ↦ hg_cont _ _)
  have hKB_conv : Convex ℝ (Φ '' B) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, hB_conv hw₁ hw₂ ha hb hab, ?_⟩
    ext i; simp only [Φ, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ α : A, γ_x i.1 α.1 * (a * w₁ α + b * w₂ α) =
        a * ∑ α : A, γ_x i.1 α.1 * w₁ α + b * ∑ α : A, γ_x i.1 α.1 * w₂ α := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;>
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb_eq : b = 1 - a := by linarith
    rw [hsum, hb_eq]; ring
  let P_I : Set (I → ℝ) := {v | ∀ i : I, 0 ≤ v i}
  have hPI_closed : IsClosed P_I := by
    rw [show P_I = ⋂ i : I, (fun v : I → ℝ ↦ v i) ⁻¹' Ici 0 from by ext; simp [P_I]]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
  have hPI_conv : Convex ℝ P_I := fun u hu v hv a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
  have hdisj : Disjoint (Φ '' B) P_I := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hv
    have hwU := hcover hw; simp only [mem_iUnion] at hwU
    obtain ⟨x, hxI, hwx⟩ := hwU; exact not_lt_of_ge (hv ⟨x, hxI⟩) hwx
  obtain ⟨L, u, v, hL_K, huv, hL_P⟩ :=
    geometric_hahn_banach_compact_closed hKB_conv hKB_cpt hPI_conv hPI_closed hdisj
  have hv_neg : v < 0 := by simpa using hL_P 0 (fun _ ↦ le_rfl)
  have hu_neg : u < 0 := huv.trans hv_neg
  let c (i : I) : ℝ := L (Pi.single i 1)
  have hc_nn : ∀ i : I, 0 ≤ c i := fun i ↦ by
    by_contra hneg; push Not at hneg
    let t : ℝ := (v - 1) / c i
    have ht_nn : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hneg.le
    have hmem : t • Pi.single i (1 : ℝ) ∈ P_I := fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hij : j = i
      · subst hij; simp [ht_nn]
      · simp [hij]
    have hlt := hL_P _ hmem
    rw [map_smul, smul_eq_mul, show L (Pi.single i 1) = c i from rfl,
      div_mul_cancel₀ (v - 1) hneg.ne] at hlt; linarith
  have hL_decomp : ∀ y : I → ℝ, L y = ∑ i : I, c i * y i := fun y ↦ by
    have hy : y = ∑ i : I, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨w₀, hw₀⟩ := hB_ne
  have hw₀_neg : ∑ i : I, c i * Φ w₀ i < u := by rw [← hL_decomp]; exact hL_K _ ⟨w₀, hw₀, rfl⟩
  have hS_pos : 0 < ∑ i : I, c i := by
    rcases (Finset.sum_nonneg fun i _ ↦ hc_nn i).eq_or_lt with h0 | hpos
    · have hc0 : ∀ i : I, c i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc_nn j).mp h0.symm i (Finset.mem_univ i)
      simp [hc0] at hw₀_neg; linarith
    · exact hpos
  let S : ℝ := ∑ i : I, c i; let θ (i : I) : ℝ := c i / S
  have hθ_nn : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ θ i := fun i _ ↦ div_nonneg (hc_nn i) hS_pos.le
  have hθ_sum : ∑ i : I, θ i = 1 := by simp only [θ, ← Finset.sum_div]; exact div_self hS_pos.ne'
  let ω_bar : ℝ × StateSpace n → ℝ := fun z ↦ ∑ i : I, θ i * ω_x i.1 z
  let γ_bar : (Fin n →₀ ℕ) → ℝ := fun α ↦ ∑ i : I, θ i * γ_x i.1 α
  let ν_bar : ℝ := ∑ i : I, θ i * ν_x i.1
  refine ⟨ω_bar, γ_bar, ν_bar, isFunctionalProgramFeasible_convex_comb Finset.univ hθ_nn hθ_sum
    (fun i _ ↦ hfeas_x i.1), ?_⟩
  obtain ⟨b_star, hb_star, h_obj_eq⟩ :=
    exists_b_functionalObj_eq_ambiguityFunctionalObj hb γ_bar ν_bar
  rw [← h_obj_eq, functionalObj_apply]
  let w_star : A → ℝ := fun α ↦ b_star α.1
  have hw_star : w_star ∈ B := fun α _ ↦ hb_star α.1 α.2
  rw [show ∑ α ∈ A, γ_bar α * b_star α = ∑ α : A, γ_bar α.1 * w_star α from
    by rw [← Finset.sum_attach A]; rfl]
  have hcomb : -ν_bar - ∑ α : A, γ_bar α.1 * w_star α - M =
      (∑ i : I, c i * Φ w_star i) / S := by
    have h1 : -ν_bar - ∑ α : A, γ_bar α.1 * w_star α - M = ∑ i : I, θ i * Φ w_star i := by
      have hM : M = ∑ i : I, θ i * M := by rw [← Finset.sum_mul, hθ_sum, one_mul]
      conv_lhs => rw [hM]
      dsimp only [ν_bar, γ_bar, Φ, g]; simp_rw [Finset.sum_mul, mul_sub, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp only [Finset.sum_sub_distrib, mul_assoc, mul_neg, Finset.sum_neg_distrib]
    rw [h1, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [θ, div_mul_eq_mul_div]
  have hlt_u : ∑ i : I, c i * Φ w_star i < u := by
    rw [← hL_decomp]; exact hL_K (Φ w_star) ⟨w_star, hw_star, rfl⟩
  linarith [div_neg_of_neg_of_pos (hlt_u.trans hu_neg) hS_pos]

/-- Strong duality under box moment ambiguity: when the ambiguity measure program is feasible, its
optimal value coincides with the infimum of the ambiguity functional program. -/
theorem ambiguityMeasureOpt_eq_ambiguityFunctionalOpt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X)
    (hK : IsCompact K) (hKX : K ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    ambiguityMeasureOpt T X X₀ K f A b_lo b_hi =
      ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi := by
  obtain ⟨p₀, μ₀₀, μ₀_occ, μ₀_T, μ₀_a, hmeas₀, rfl⟩ := hne
  obtain ⟨b₀, hb₀, _⟩ := (isAmbiguityMeasureFeasible_iff T X X₀ K f A b_lo b_hi
    μ₀₀ μ₀_occ μ₀_T μ₀_a).mp hmeas₀
  have hb : ∀ α ∈ A, b_lo α ≤ b_hi α := fun α hα ↦ (hb₀ α hα).1.trans (hb₀ α hα).2
  have hbdd : BddBelow (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi) :=
    ⟨μ₀_a.real Set.univ, fun _ ⟨_, _, _, hfunc, hceq⟩ ↦
      hceq ▸ ambiguityMeasure_le_ambiguityFunctional hX hX₀X hf hmeas₀ hfunc⟩
  refine le_antisymm ?_ ?_
  · rw [ambiguityFunctionalOpt_def]
    refine le_csInf (ambiguityFunctionalSet_nonempty T X X₀ K f A b_lo b_hi) ?_
    rintro c ⟨ω, γ, ν, hfunc, rfl⟩; rw [ambiguityMeasureOpt_def]
    refine Real.sSup_le (fun p hp ↦ ?_)
      (measureReal_nonneg.trans (ambiguityMeasure_le_ambiguityFunctional hX hX₀X hf hmeas₀ hfunc))
    obtain ⟨_, _, _, _, hmeas, rfl⟩ := hp
    exact ambiguityMeasure_le_ambiguityFunctional hX hX₀X hf hmeas hfunc
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let M : ℝ := ambiguityMeasureOpt T X X₀ K f A b_lo b_hi + ε
    have hpt : ∀ w : A → ℝ, (∀ α : A, b_lo α.1 ≤ w α ∧ w α ≤ b_hi α.1) →
        ∃ ω γ ν, IsFunctionalProgramFeasible T X X₀ K f A ω γ ν ∧
          -ν - ∑ α : A, γ α.1 * w α < M := by
      classical
      intro w hw
      let b : (Fin n →₀ ℕ) → ℝ := fun β ↦ if h : β ∈ A then w ⟨β, h⟩ else 0
      have hb_box : ∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α := fun α hα ↦ by
        simpa [b, hα] using hw ⟨α, hα⟩
      have hsum_eq : ∀ γ : (Fin n →₀ ℕ) → ℝ, ∑ α ∈ A, γ α * b α = ∑ α : A, γ α.1 * w α := by
        intro γ; rw [← Finset.sum_attach A]; exact Finset.sum_congr rfl fun α _ ↦ by simp [b, α.2]
      by_cases hne_b : (measureProgramSet T X X₀ K f A b).Nonempty
      · have hle_opt : measureProgramOpt T X X₀ K f A b ≤
            ambiguityMeasureOpt T X X₀ K f A b_lo b_hi := by
          rw [measureProgramOpt_def]
          refine Real.sSup_le (fun p hp ↦ ?_)
            (ambiguityMeasureOpt_nonneg T X X₀ K f A b_lo b_hi)
          obtain ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩ := hp
          exact le_csSup (ambiguityMeasureSet_bddAbove T X X₀ K f A b_lo b_hi)
            ⟨μ₀, μ, μ_T, μ_a, ⟨b, hb_box, hfeas⟩, rfl⟩
        obtain ⟨c, ⟨ω, γ, ν, hfunc, rfl⟩, hlt⟩ := strongDuality_feasible_approx hT hX hX₀ hX₀X
          hK hKX hf hne_b (α := M) (by dsimp [M]; linarith)
        rw [functionalObj_apply, hsum_eq γ] at hlt; exact ⟨ω, γ, ν, hfunc, hlt⟩
      · obtain ⟨c, ⟨ω, γ, ν, hfunc, rfl⟩, hlt⟩ :=
          strongDuality_infeasible_unbounded hT hX hX₀ hX₀X hK hKX hf hne_b M
        rw [functionalObj_apply, hsum_eq γ] at hlt; exact ⟨ω, γ, ν, hfunc, hlt⟩
    obtain ⟨ω, γ, ν, hfunc, hlt⟩ := exists_uniform_functional_lt_of_pointwise hb hpt
    exact (csInf_le hbdd ⟨ω, γ, ν, hfunc, rfl⟩).trans_lt hlt

/-- Monotonicity of `ambiguityWorstCaseHittingProb` under box expansion
`[b_lo, b_hi] ⊆ [b_lo', b_hi']`. -/
theorem ambiguityWorstCaseHittingProb_mono_box {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    {b_lo b_hi b_lo' b_hi' : (Fin n →₀ ℕ) → ℝ}
    (hbox : ∀ α ∈ A, b_lo' α ≤ b_lo α ∧ b_hi α ≤ b_hi' α) :
    ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi ≤
      ambiguityWorstCaseHittingProb T X X₀ K f A b_lo' b_hi' := by
  rw [ambiguityWorstCaseHittingProb_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (ambiguityWorstCaseHittingProb_nonneg T X X₀ K f A b_lo' b_hi')
  obtain ⟨μ₀, ⟨hsupp, huniv, hm⟩, rfl⟩ := hp
  exact le_csSup (ambiguityHittingSet_bddAbove T X X₀ K f A b_lo' b_hi')
    ⟨μ₀, ⟨hsupp, huniv, fun α hα ↦ ⟨(hbox α hα).1.trans (hm α hα).1,
      (hm α hα).2.trans (hbox α hα).2⟩⟩, rfl⟩

/-- Pointwise monotonicity of `ambiguityFunctionalObj` under box expansion. -/
theorem ambiguityFunctionalObj_mono_box {n : ℕ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi b_lo' b_hi' : (Fin n →₀ ℕ) → ℝ}
    (hbox : ∀ α ∈ A, b_lo' α ≤ b_lo α ∧ b_hi α ≤ b_hi' α) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    ambiguityFunctionalObj A b_lo b_hi γ ν ≤ ambiguityFunctionalObj A b_lo' b_hi' γ ν := by
  have hdiff : ambiguityFunctionalObj A b_lo' b_hi' γ ν - ambiguityFunctionalObj A b_lo b_hi γ ν =
      ∑ α ∈ A, (((b_hi' α - b_hi α) / 2) * (|γ α| - γ α) +
        ((b_lo α - b_lo' α) / 2) * (|γ α| + γ α)) := by
    simp only [ambiguityFunctionalObj_apply, Finset.sum_add_distrib]
    have h1 : ∑ α ∈ A, (b_hi' α - b_hi α) / 2 * (|γ α| - γ α) +
        ∑ α ∈ A, (b_lo α - b_lo' α) / 2 * (|γ α| + γ α) =
        ∑ α ∈ A, (((b_hi' α - b_lo' α) / 2 * |γ α| - (b_hi α - b_lo α) / 2 * |γ α|) -
          ((b_hi' α + b_lo' α) / 2 * γ α - (b_hi α + b_lo α) / 2 * γ α)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  have hnn : 0 ≤ ∑ α ∈ A, (((b_hi' α - b_hi α) / 2) * (|γ α| - γ α) +
      ((b_lo α - b_lo' α) / 2) * (|γ α| + γ α)) := Finset.sum_nonneg fun α hα ↦
    add_nonneg (mul_nonneg (by linarith [(hbox α hα).2]) (sub_nonneg.mpr (le_abs_self _)))
      (mul_nonneg (by linarith [(hbox α hα).1]) (by linarith [neg_le_abs (γ α)]))
  linarith

/-- Conic scaling shows `ambiguityFunctionalOpt` is unconditionally nonnegative. -/
theorem ambiguityFunctionalOpt_nonneg {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b_lo b_hi : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi := by
  rw [ambiguityFunctionalOpt_def]
  by_cases hbdd : BddBelow (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi)
  · refine le_csInf (ambiguityFunctionalSet_nonempty T X X₀ K f A b_lo b_hi) ?_
    rintro c ⟨ω, γ, ν, hfunc, rfl⟩
    by_contra hneg; push Not at hneg
    obtain ⟨m, hm⟩ := hbdd
    let r : ℝ := max 1 ((min m 0 - 1) / ambiguityFunctionalObj A b_lo b_hi γ ν)
    have hr1 : 1 ≤ r := le_max_left _ _; have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hscale : IsFunctionalProgramFeasible T X X₀ K f A (fun z ↦ r * ω z)
        (fun α ↦ r * γ α) (r * ν) := by
      refine ⟨contDiff_const.mul hfunc.1,
        fun z hz ↦ one_le_mul_of_one_le_of_one_le hr1 (hfunc.2.1 z hz),
        fun z hz ↦ mul_nonneg hr0 (hfunc.2.2.1 z hz), ?_, ?_⟩
      · intro z hz; rw [show (fun z ↦ r * ω z) = r • ω from rfl, lieDeriv_smul]
        exact mul_nonpos_of_nonneg_of_nonpos hr0 (hfunc.2.2.2.1 z hz)
      · intro x hx
        have heq : -(r * ω (0, x)) - r * ν - ∑ α ∈ A, (r * γ α) * spaceMonomial α x =
            r * (-ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; ring
        rw [heq]; exact mul_nonneg hr0 (hfunc.2.2.2.2 x hx)
    have hobj : ambiguityFunctionalObj A b_lo b_hi (fun α ↦ r * γ α) (r * ν) =
        r * ambiguityFunctionalObj A b_lo b_hi γ ν := by
      simp only [ambiguityFunctionalObj_apply]
      have h1 : ∑ α ∈ A, (b_hi α + b_lo α) / 2 * (r * γ α) =
          r * ∑ α ∈ A, (b_hi α + b_lo α) / 2 * γ α := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∑ α ∈ A, (b_hi α - b_lo α) / 2 * |r * γ α| =
          r * ∑ α ∈ A, (b_hi α - b_lo α) / 2 * |γ α| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [abs_mul, abs_of_nonneg hr0]; ring
      rw [h1, h2]; ring
    have hm_le : m ≤ r * ambiguityFunctionalObj A b_lo b_hi γ ν := hm ⟨_, _, _, hscale, hobj.symm⟩
    have hr_ge : (min m 0 - 1) / ambiguityFunctionalObj A b_lo b_hi γ ν ≤ r := le_max_right _ _
    have hmul : r * ambiguityFunctionalObj A b_lo b_hi γ ν ≤ min m 0 - 1 := by
      have h := mul_le_mul_of_nonpos_right hr_ge hneg.le; rwa [div_mul_cancel₀ _ hneg.ne] at h
    linarith [min_le_left m 0]
  · rw [Real.sInf_of_not_bddBelow hbdd]

/-- Monotonicity of `ambiguityFunctionalOpt` under interval box expansion. -/
theorem ambiguityFunctionalOpt_mono_box {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    {b_lo b_hi b_lo' b_hi' : (Fin n →₀ ℕ) → ℝ}
    (hbox : ∀ α ∈ A, b_lo' α ≤ b_lo α ∧ b_hi α ≤ b_hi' α) :
    ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi ≤
      ambiguityFunctionalOpt T X X₀ K f A b_lo' b_hi' := by
  by_cases hbdd : BddBelow (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi)
  · rw [ambiguityFunctionalOpt_def, ambiguityFunctionalOpt_def]
    refine le_csInf (ambiguityFunctionalSet_nonempty T X X₀ K f A b_lo' b_hi') ?_
    rintro c ⟨ω, γ, ν, hfunc, rfl⟩
    exact (csInf_le hbdd ⟨ω, γ, ν, hfunc, rfl⟩).trans (ambiguityFunctionalObj_mono_box hbox γ ν)
  · rw [ambiguityFunctionalOpt_def, Real.sInf_of_not_bddBelow hbdd]
    exact ambiguityFunctionalOpt_nonneg T X X₀ K f A b_lo' b_hi'

/-! ### 4. Time-Dependent Unsafe Regions (`\label{ex:3}` Case 3) -/

/-- Predicate stating that `(t, trajectory T X f x₀ t)` enters `K_xt` at some `t ∈ [0, T]`. -/
def timeVaryingHitsSet {n : ℕ} (T : ℝ) (X : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) : Prop :=
  ∃ t ∈ Icc 0 T, (t, trajectory T X f x₀ t) ∈ K_xt
/-- Defining equality for `timeVaryingHitsSet`. -/
theorem timeVaryingHitsSet_def {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    timeVaryingHitsSet T X K_xt f x₀ =
      (∃ t ∈ Icc 0 T, (t, trajectory T X f x₀ t) ∈ K_xt) := by rfl
/-- Characterization of `timeVaryingHitsSet`. -/
@[simp, grind =] theorem timeVaryingHitsSet_iff {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    timeVaryingHitsSet T X K_xt f x₀ ↔
      ∃ t ∈ Icc 0 T, (t, trajectory T X f x₀ t) ∈ K_xt := by rfl

/-- For a cylinder `K_xt = [0, T] × K`, `timeVaryingHitsSet` coincides with `hitsSet`. -/
theorem timeVaryingHitsSet_prod_iff {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    timeVaryingHitsSet T X (Icc 0 T ×ˢ K) f x₀ ↔ hitsSet T X K f x₀ := by
  simp only [timeVaryingHitsSet_iff, hitsSet_iff, mem_prod]
  exact ⟨fun ⟨t, ht, _, htK⟩ ↦ ⟨t, ht, htK⟩, fun ⟨t, ht, htK⟩ ↦ ⟨t, ht, ht, htK⟩⟩

/-- Achievable hitting probabilities for a time-dependent unsafe region `K_xt`. -/
def timeVaryingHittingSet {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {p | ∃ μ₀, IsFeasibleInitMeasure X₀ A b μ₀ ∧
    p = μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀}}
/-- Defining equality for `timeVaryingHittingSet`. -/
theorem timeVaryingHittingSet_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingHittingSet T X X₀ K_xt f A b = {p | ∃ μ₀, IsFeasibleInitMeasure X₀ A b μ₀ ∧
      p = μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀}} := by rfl
/-- Membership characterization for `timeVaryingHittingSet`. -/
@[simp, grind =] theorem mem_timeVaryingHittingSet_iff {n : ℕ} {T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ timeVaryingHittingSet T X X₀ K_xt f A b ↔ ∃ μ₀, IsFeasibleInitMeasure X₀ A b μ₀ ∧
      p = μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀} := by rfl

/-- Worst-case finite-horizon hitting probability for a time-dependent unsafe region `K_xt`. -/
def timeVaryingWorstCaseHittingProb {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : ℝ :=
  sSup (timeVaryingHittingSet T X X₀ K_xt f A b)
/-- Defining equality for `timeVaryingWorstCaseHittingProb`. -/
theorem timeVaryingWorstCaseHittingProb_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b =
      sSup (timeVaryingHittingSet T X X₀ K_xt f A b) := by rfl

/-- Feasibility for the time-varying measure program (`\label{ex:3}` Case 3: `μ_a ≤ μ_T`). -/
def IsTimeVaryingMeasureFeasible {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n))
    (μ μ_T μ_a : Measure (ℝ × StateSpace n)) : Prop :=
  IsFeasibleInitMeasure X₀ A b μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧
    SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K_xt μ_a ∧
    IsWeakLiouville T X f μ₀ μ μ_T ∧ μ_a ≤ μ_T
/-- Defining equality for `IsTimeVaryingMeasureFeasible`. -/
theorem isTimeVaryingMeasureFeasible_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n))
    (μ μ_T μ_a : Measure (ℝ × StateSpace n)) :
    IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a =
      (IsFeasibleInitMeasure X₀ A b μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K_xt μ_a ∧
        IsWeakLiouville T X f μ₀ μ μ_T ∧ μ_a ≤ μ_T) := by rfl
/-- Characterization of `IsTimeVaryingMeasureFeasible`. -/
@[simp, grind =] theorem isTimeVaryingMeasureFeasible_iff {n : ℕ} (T : ℝ)
    (X X₀ : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)
    (μ₀ : Measure (StateSpace n)) (μ μ_T μ_a : Measure (ℝ × StateSpace n)) :
    IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a ↔
      IsFeasibleInitMeasure X₀ A b μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K_xt μ_a ∧
        IsWeakLiouville T X f μ₀ μ μ_T ∧ μ_a ≤ μ_T := by rfl

/-- Achievable objective values `μ_a.real Set.univ` in the time-varying measure program. -/
def timeVaryingMeasureSet {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {p | ∃ μ₀ μ μ_T μ_a,
    IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a ∧ p = μ_a.real Set.univ}
/-- Defining equality for `timeVaryingMeasureSet`. -/
theorem timeVaryingMeasureSet_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureSet T X X₀ K_xt f A b = {p | ∃ μ₀ μ μ_T μ_a,
      IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a ∧
        p = μ_a.real Set.univ} := by rfl
/-- Membership characterization for `timeVaryingMeasureSet`. -/
@[simp, grind =] theorem mem_timeVaryingMeasureSet_iff {n : ℕ} {T : ℝ} {X X₀ : Set (StateSpace n)}
    {K_xt : Set (ℝ × StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ timeVaryingMeasureSet T X X₀ K_xt f A b ↔ ∃ μ₀ μ μ_T μ_a,
      IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a ∧
        p = μ_a.real Set.univ := by rfl

/-- Real-valued optimum of the time-varying measure program. -/
def timeVaryingMeasureOpt {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : ℝ :=
  sSup (timeVaryingMeasureSet T X X₀ K_xt f A b)
/-- Defining equality for `timeVaryingMeasureOpt`. -/
theorem timeVaryingMeasureOpt_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOpt T X X₀ K_xt f A b = sSup (timeVaryingMeasureSet T X X₀ K_xt f A b) := by
  rfl

/-- Every feasible tuple in the time-varying measure program satisfies `μ_a.real Set.univ ≤ 1`. -/
theorem IsTimeVaryingMeasureFeasible.measureReal_aux_le_one {n : ℕ} {T : ℝ}
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T μ_a : Measure (ℝ × StateSpace n)}
    (h : IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a) :
    μ_a.real Set.univ ≤ 1 := by
  have : IsFiniteMeasure μ_T := h.2.2.1.isFiniteMeasure
  have hT1 : μ_T.real Set.univ = 1 := by
    have h1 := h.2.2.2.2.1 (fun _ ↦ 1) contDiff_const
    simp only [lieDeriv_const, integral_zero, integral_const, smul_eq_mul, mul_one,
      h.1.measureReal_univ, sub_eq_zero] at h1; exact h1
  exact (ENNReal.toReal_mono (measure_ne_top μ_T Set.univ) (h.2.2.2.2.2 Set.univ)).trans_eq hT1

/-- Every achievable objective value of `timeVaryingMeasureSet` lies in `[0, 1]`. -/
theorem timeVaryingMeasureSet_subset_Icc {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureSet T X X₀ K_xt f A b ⊆ Icc 0 1 := by
  rintro p ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩; exact ⟨measureReal_nonneg, hfeas.measureReal_aux_le_one⟩

/-- `timeVaryingMeasureSet` is bounded above by `1`. -/
theorem timeVaryingMeasureSet_bddAbove {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    BddAbove (timeVaryingMeasureSet T X X₀ K_xt f A b) := by
  exact ⟨1, fun _ hp ↦ (timeVaryingMeasureSet_subset_Icc T X X₀ K_xt f A b hp).2⟩

/-- `timeVaryingMeasureOpt` is nonnegative. -/
theorem timeVaryingMeasureOpt_nonneg {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ timeVaryingMeasureOpt T X X₀ K_xt f A b := by
  exact Real.sSup_nonneg fun _ hp ↦ (timeVaryingMeasureSet_subset_Icc T X X₀ K_xt f A b hp).1

/-- First-hitting time of a time-dependent unsafe set `K_xt` on `[0, T]`, defaulting to `T`. -/
def timeVaryingFirstHittingTime {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (x₀ : StateSpace n) : ℝ :=
  @ite _ (timeVaryingHitsSet T X K_xt f x₀) (Classical.propDecidable _)
    (sInf {t ∈ Icc 0 T | (t, trajectory T X f x₀ t) ∈ K_xt}) T
/-- Defining equality for `timeVaryingFirstHittingTime`. -/
theorem timeVaryingFirstHittingTime_def {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    timeVaryingFirstHittingTime T X K_xt f x₀ =
      @ite _ (timeVaryingHitsSet T X K_xt f x₀) (Classical.propDecidable _)
        (sInf {t ∈ Icc 0 T | (t, trajectory T X f x₀ t) ∈ K_xt}) T := by rfl
/-- Pointwise evaluation formula for `timeVaryingFirstHittingTime`. -/
@[simp, grind =] theorem timeVaryingFirstHittingTime_apply {n : ℕ} (T : ℝ)
    (X : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    timeVaryingFirstHittingTime T X K_xt f x₀ =
      @ite _ (timeVaryingHitsSet T X K_xt f x₀) (Classical.propDecidable _)
        (sInf {t ∈ Icc 0 T | (t, trajectory T X f x₀ t) ∈ K_xt}) T := by rfl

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

private lemma timeVaryingFirstHittingTime_mem_Icc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    timeVaryingFirstHittingTime T X K_xt f x₀ ∈ Icc 0 T := by
  classical
  rw [timeVaryingFirstHittingTime_def]; split_ifs with h
  · obtain ⟨t₀, ht₀, ht₀K⟩ := h
    have hbdd : BddBelow {t ∈ Icc 0 T | (t, trajectory T X f x₀ t) ∈ K_xt} :=
      ⟨0, fun _ ht ↦ ht.1.1⟩
    exact ⟨le_csInf ⟨t₀, ht₀, ht₀K⟩ fun _ ht ↦ ht.1.1, (csInf_le hbdd ⟨ht₀, ht₀K⟩).trans ht₀.2⟩
  · exact ⟨hT, le_rfl⟩

private lemma trajectory_timeVaryingFirstHittingTime_mem_iff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hK : IsClosed K_xt) {x₀ : StateSpace n} :
    (timeVaryingFirstHittingTime T X K_xt f x₀,
      trajectory T X f x₀ (timeVaryingFirstHittingTime T X K_xt f x₀)) ∈ K_xt ↔
      timeVaryingHitsSet T X K_xt f x₀ := by
  classical
  refine ⟨fun hm ↦ ⟨_, timeVaryingFirstHittingTime_mem_Icc hT X K_xt f x₀, hm⟩, fun h ↦ ?_⟩
  rw [timeVaryingFirstHittingTime_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  let S : Set ℝ := {t ∈ Icc 0 T | (t, trajectory T X f x₀ t) ∈ K_xt}
  have hcont : ContinuousOn (fun t : ℝ ↦ (t, trajectory T X f x₀ t)) (Icc 0 T) :=
    continuousOn_id.prodMk ((continuousOn_trajectory hT hX hf).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, mem_univ x₀⟩)
  have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc hK) fun _ ht ↦ ht.1
  obtain ⟨t₀, ht₀, ht₀K⟩ := h
  exact (hS_cpt.sInf_mem ⟨t₀, ht₀, ht₀K⟩).2

private lemma measurable_timeVaryingFirstHittingTime {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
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
          have hhit : timeVaryingHitsSet T X K_xt f x₀ := ⟨t, ⟨ht.1, ht.2.trans hsT.le⟩, hmem⟩
          have hbdd : BddBelow {u ∈ Icc 0 T | (u, trajectory T X f x₀ u) ∈ K_xt} :=
            ⟨0, fun _ hu ↦ hu.1.1⟩
          rw [timeVaryingFirstHittingTime_def, ite_eq_left_iff.mpr fun hn ↦ absurd hhit hn]
          exact (csInf_le hbdd ⟨⟨ht.1, ht.2.trans hsT.le⟩, hmem⟩).trans ht.2
      rw [heq]; exact (isClosed_setOf_timeVaryingHitsUpTo hT hsT.le hX hf hK).measurableSet

/-- For compact `K_xt`, `timeVaryingMeasureOpt` upper-bounds `timeVaryingWorstCaseHittingProb`. -/
theorem timeVaryingWorstCaseHittingProb_le_timeVaryingMeasureOpt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {K_xt : Set (ℝ × StateSpace n)}
    (hK : IsCompact K_xt) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b ≤
      timeVaryingMeasureOpt T X X₀ K_xt f A b := by
  rw [timeVaryingWorstCaseHittingProb_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (timeVaryingMeasureOpt_nonneg T X X₀ K_xt f A b)
  obtain ⟨μ₀, hμ₀, rfl⟩ := hp
  let τ : StateSpace n → ℝ := timeVaryingFirstHittingTime T X K_xt f
  have hτ_meas : Measurable τ := measurable_timeVaryingFirstHittingTime hT hX hf hK.isClosed
  have hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T :=
    fun x₀ _ ↦ timeVaryingFirstHittingTime_mem_Icc hT X K_xt f x₀
  have hterm_supp := supportedOn_terminalMeasureStop hT hX hf hinv hμ₀.1 hτ_meas hτ_mem
  have : IsFiniteMeasure (terminalMeasureStop T τ X f μ₀) := hterm_supp.isFiniteMeasure
  have hfeas : IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀
      (occupationMeasureStop T τ X f μ₀) (terminalMeasureStop T τ X f μ₀)
      ((terminalMeasureStop T τ X f μ₀).restrict K_xt) :=
    ⟨hμ₀, supportedOn_occupationMeasureStop hT hX hf hinv hμ₀.1 hτ_meas, hterm_supp,
      supportedOn_restrict hK.isClosed.measurableSet, fun _ hv ↦
        liouville_weak_stop_of_contDiff hT hX hf hinv hμ₀.1 hτ_meas hτ_mem hv,
      Measure.restrict_le_self⟩
  have hae : AEMeasurable (fun x₀ ↦ (τ x₀, trajectory T X f x₀ (τ x₀))) μ₀ := by
    refine ⟨fun x₀ ↦ (τ x₀, trajectory T X f x₀ (Set.projIcc 0 T hT (τ x₀))),
      (continuous_fst.prodMk (continuous_trajectory_clamped hT hX hf)).measurable.comp
        (hτ_meas.prodMk measurable_id), ?_⟩
    filter_upwards [ae_iff.mpr hμ₀.1.compl_eq_zero] with x₀ hx₀
    simp [Set.projIcc_of_mem hT (hτ_mem x₀ hx₀)]
  have hobj : ((terminalMeasureStop T τ X f μ₀).restrict K_xt).real Set.univ =
      μ₀.real {x₀ | timeVaryingHitsSet T X K_xt f x₀} := by
    rw [measureReal_restrict_apply_univ, terminalMeasureStop_def,
      map_measureReal_apply_of_aemeasurable hae hK.isClosed.measurableSet]
    congr 1; ext x₀; exact trajectory_timeVaryingFirstHittingTime_mem_iff hT hX hf hK.isClosed
  exact le_csSup (timeVaryingMeasureSet_bddAbove T X X₀ K_xt f A b)
    ⟨μ₀, _, _, _, hfeas, hobj.symm⟩

/-- Global `C^1` feasibility for the time-varying functional program (`1 ≤ ω` on `K_xt`). -/
def IsTimeVaryingFunctionalFeasible {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : Prop :=
  ContDiff ℝ 1 ω ∧ (∀ z ∈ K_xt, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
    (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
    (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x)
/-- Defining equality for `IsTimeVaryingFunctionalFeasible`. -/
theorem isTimeVaryingFunctionalFeasible_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (ω : ℝ × StateSpace n → ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A ω γ ν =
      (ContDiff ℝ 1 ω ∧ (∀ z ∈ K_xt, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
        (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
        (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x)) := by rfl
/-- Characterization of `IsTimeVaryingFunctionalFeasible`. -/
@[simp, grind =] theorem isTimeVaryingFunctionalFeasible_iff {n : ℕ} (T : ℝ)
    (X X₀ : Set (StateSpace n)) (K_xt : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (ω : ℝ × StateSpace n → ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A ω γ ν ↔
      ContDiff ℝ 1 ω ∧ (∀ z ∈ K_xt, 1 ≤ ω z) ∧ (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ ω z) ∧
        (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0) ∧
        (∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x) := by rfl

/-- Achievable objective values in the time-varying functional program. -/
def timeVaryingFunctionalSet {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {c | ∃ ω γ ν, IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A ω γ ν ∧ c = functionalObj A b γ ν}
/-- Defining equality for `timeVaryingFunctionalSet`. -/
theorem timeVaryingFunctionalSet_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingFunctionalSet T X X₀ K_xt f A b = {c | ∃ ω γ ν,
      IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A ω γ ν ∧ c = functionalObj A b γ ν} := by rfl
/-- Membership characterization for `timeVaryingFunctionalSet`. -/
@[simp, grind =] theorem mem_timeVaryingFunctionalSet_iff {n : ℕ} {T : ℝ}
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {c : ℝ} :
    c ∈ timeVaryingFunctionalSet T X X₀ K_xt f A b ↔ ∃ ω γ ν,
      IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A ω γ ν ∧ c = functionalObj A b γ ν := by rfl

/-- Real-valued infimum of the time-varying dual functional program. -/
def timeVaryingFunctionalOpt {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) : ℝ :=
  sInf (timeVaryingFunctionalSet T X X₀ K_xt f A b)
/-- Defining equality for `timeVaryingFunctionalOpt`. -/
theorem timeVaryingFunctionalOpt_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingFunctionalOpt T X X₀ K_xt f A b =
      sInf (timeVaryingFunctionalSet T X X₀ K_xt f A b) := by rfl

/-- `timeVaryingFunctionalSet` is always nonempty (`1` is achieved by `(1, 0, -1)`). -/
theorem timeVaryingFunctionalSet_nonempty {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (K_xt : Set (ℝ × StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    (timeVaryingFunctionalSet T X X₀ K_xt f A b).Nonempty := by
  exact ⟨1, fun _ ↦ 1, 0, -1, ⟨contDiff_const, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, by simp⟩

/-- Weak duality for time-dependent unsafe sets between feasible primal and dual tuples. -/
theorem timeVaryingMeasure_le_timeVaryingFunctional {n : ℕ} {T : ℝ}
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T μ_a : Measure (ℝ × StateSpace n)}
    (hmeas : IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a)
    {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hfunc : IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A ω γ ν) :
    μ_a.real Set.univ ≤ functionalObj A b γ ν := by
  have : IsFiniteMeasure μ₀ := hmeas.1.1.isFiniteMeasure
  have : IsFiniteMeasure μ := hmeas.2.1.isFiniteMeasure
  have : IsFiniteMeasure μ_T := hmeas.2.2.1.isFiniteMeasure
  have : IsFiniteMeasure μ_a := hmeas.2.2.2.1.isFiniteMeasure
  let UK : Set (ℝ × StateSpace n) := {z | 1 ≤ ω z}
  have hUK_meas : MeasurableSet UK := (isClosed_Ici.preimage hfunc.1.continuous).measurableSet
  have hμa_UK : SupportedOn UK μ_a := hmeas.2.2.2.1.mono hfunc.2.1
  have hω_int_T : Integrable ω μ_T :=
    hmeas.2.2.1.integrable_of_continuousOn (isCompact_Icc.prod hX) hfunc.1.continuous.continuousOn
  have h_term : μ_a.real Set.univ ≤ ∫ z, ω z ∂μ_T := calc
    μ_a.real Set.univ = μ_a.real UK := hμa_UK.measureReal_self.symm
    _ ≤ μ_T.real UK := ENNReal.toReal_mono (measure_ne_top μ_T UK) (hmeas.2.2.2.2.2 UK)
    _ = ∫ z, UK.indicator (fun _ ↦ (1 : ℝ)) z ∂μ_T := by
        rw [integral_indicator_const _ hUK_meas, smul_eq_mul, mul_one]
    _ ≤ ∫ z, ω z ∂μ_T := by
        refine integral_mono_ae ((integrable_indicator_iff hUK_meas).mpr integrableOn_const)
          hω_int_T ?_
        filter_upwards [ae_iff.mpr hmeas.2.2.1.compl_eq_zero] with z hz
        by_cases hmem : z ∈ UK
        · simp only [indicator_of_mem hmem]; exact hmem
        · simp only [indicator_of_notMem hmem]; exact hfunc.2.2.1 z hz
  obtain ⟨Uf, hUf_open, hUf_sub, hfUf⟩ := hf
  have hlie_int : Integrable (fun z ↦ lieDeriv f ω z.1 z.2) μ :=
    hmeas.2.1.integrable_of_continuousOn (isCompact_Icc.prod hX)
      ((continuousOn_lieDeriv hUf_open hfunc.1.contDiffOn Subset.rfl hfUf.continuousOn).mono
        hUf_sub)
  have h_occ : ∫ z, lieDeriv f ω z.1 z.2 ∂μ ≤ 0 := calc
    ∫ z, lieDeriv f ω z.1 z.2 ∂μ ≤ ∫ _z, (0 : ℝ) ∂μ := by
        refine integral_mono_ae hlie_int (integrable_const 0) ?_
        filter_upwards [ae_iff.mpr hmeas.2.1.compl_eq_zero] with z hz; exact hfunc.2.2.2.1 z hz
    _ = 0 := by simp
  have hμ₀_X : SupportedOn X μ₀ := hmeas.1.1.mono hX₀X
  have hω0_int : Integrable (fun x ↦ ω (0, x)) μ₀ := hμ₀_X.integrable_of_continuousOn hX
    (hfunc.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  let rhs : StateSpace n → ℝ := fun x ↦ -ν - ∑ α ∈ A, γ α * spaceMonomial α x
  have hterm_int : ∀ α ∈ A, Integrable (fun x ↦ γ α * spaceMonomial α x) μ₀ := fun α _ ↦
    hμ₀_X.integrable_of_continuousOn hX
      (continuous_const.mul (continuous_spaceMonomial α)).continuousOn
  have hrhs_int : Integrable rhs μ₀ :=
    (integrable_const (-ν)).sub (integrable_finsetSum A hterm_int)
  have hrhs_eq : ∫ x, rhs x ∂μ₀ = functionalObj A b γ ν := by
    simp only [rhs, integral_sub (integrable_const (-ν)) (integrable_finsetSum A hterm_int),
      integral_const, smul_eq_mul, hmeas.1.measureReal_univ, one_mul,
      integral_finsetSum A hterm_int, integral_const_mul, functionalObj_apply]
    rw [Finset.sum_congr rfl fun α hα ↦ by rw [hmeas.1.2.2 α hα]]
  have h_init : ∫ x, ω (0, x) ∂μ₀ ≤ functionalObj A b γ ν := by
    rw [← hrhs_eq]; refine integral_mono_ae hω0_int hrhs_int ?_
    filter_upwards [ae_iff.mpr hmeas.1.1.compl_eq_zero] with x hx; linarith [hfunc.2.2.2.2 x hx]
  linarith [hmeas.2.2.2.2.1 ω hfunc.1]

/-- Optimal-value weak duality for time-varying unsafe sets when `timeVaryingMeasureSet ≠ ∅`. -/
theorem timeVaryingMeasureOpt_le_timeVaryingFunctionalOpt {n : ℕ} {T : ℝ}
    {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    timeVaryingMeasureOpt T X X₀ K_xt f A b ≤ timeVaryingFunctionalOpt T X X₀ K_xt f A b := by
  rw [timeVaryingFunctionalOpt_def]
  refine le_csInf (timeVaryingFunctionalSet_nonempty T X X₀ K_xt f A b) ?_
  rintro c ⟨ω, γ, ν, hfunc, rfl⟩
  obtain ⟨p₀, μ₀₀, μ₀_occ, μ₀_T, μ₀_a, hmeas₀, rfl⟩ := hne
  rw [timeVaryingMeasureOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (measureReal_nonneg.trans
    (timeVaryingMeasure_le_timeVaryingFunctional hX hX₀X hf hmeas₀ hfunc))
  obtain ⟨_, _, _, _, hmeas, rfl⟩ := hp
  exact timeVaryingMeasure_le_timeVaryingFunctional hX hX₀X hf hmeas hfunc

/-- When `K_xt = Icc 0 T ×ˢ K` with `K` measurable, the time-varying hitting probability and
measure optimum coincide with `worstCaseHittingProb` and `measureProgramOpt`. -/
theorem timeVarying_eq_static_of_prod {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    {K : Set (StateSpace n)} (hK : MeasurableSet K) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingWorstCaseHittingProb T X X₀ (Icc 0 T ×ˢ K) f A b =
        worstCaseHittingProb T X X₀ K f A b ∧
      timeVaryingMeasureOpt T X X₀ (Icc 0 T ×ˢ K) f A b =
        measureProgramOpt T X X₀ K f A b := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [timeVaryingWorstCaseHittingProb_def, worstCaseHittingProb_def]
    congr 1; ext p; simp [timeVaryingHittingSet_def, worstCaseHittingSet_def]
  · rw [timeVaryingMeasureOpt_def]
    refine Real.sSup_le (fun p hp ↦ ?_) (measureProgramOpt_nonneg T X X₀ K f A b)
    obtain ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩ := hp
    have : IsFiniteMeasure μ_a := hfeas.2.2.2.1.isFiniteMeasure
    have hproj_K : SupportedOn K (projX μ_a) := by
      rw [projX_def]
      exact supportedOn_map hfeas.2.2.2.1 measurable_snd.aemeasurable hK fun _ ↦ And.right
    have hdom : projX μ_a ≤ projX μ_T := by
      rw [projX_def, projX_def]; exact Measure.map_mono hfeas.2.2.2.2.2 measurable_snd
    exact le_csSup (measureProgramSet_bddAbove T X X₀ K f A b) ⟨μ₀, μ, μ_T, projX μ_a,
      ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hproj_K, hfeas.2.2.2.2.1, hdom⟩,
      (projX_real_univ μ_a).symm⟩
  · rw [measureProgramOpt_def]
    refine Real.sSup_le (fun p hp ↦ ?_)
      (timeVaryingMeasureOpt_nonneg T X X₀ (Icc 0 T ×ˢ K) f A b)
    obtain ⟨μ₀, μ, μ_T, μ_a, hmeas, rfl⟩ := hp
    have : IsFiniteMeasure μ_T := hmeas.2.2.1.isFiniteMeasure
    let μ_a_xt : Measure (ℝ × StateSpace n) := μ_T.restrict (Icc 0 T ×ˢ K)
    have hfeas_xt : IsTimeVaryingMeasureFeasible T X X₀ (Icc 0 T ×ˢ K) f A b μ₀ μ μ_T μ_a_xt :=
      ⟨hmeas.1, hmeas.2.1, hmeas.2.2.1, supportedOn_restrict (measurableSet_Icc.prod hK),
        hmeas.2.2.2.2.1, Measure.restrict_le_self⟩
    have hμT_eq : μ_T (Set.univ ×ˢ K) = μ_T (Icc 0 T ×ˢ K) := by
      refine le_antisymm ?_ (measure_mono (prod_mono (subset_univ _) Subset.rfl))
      have hsub : Set.univ ×ˢ K ⊆ Icc 0 T ×ˢ K ∪ (Icc 0 T ×ˢ X)ᶜ := fun ⟨t, _⟩ ⟨_, hxK⟩ ↦
        if ht : t ∈ Icc 0 T then Or.inl ⟨ht, hxK⟩ else Or.inr fun h ↦ ht h.1
      calc μ_T (Set.univ ×ˢ K) ≤ μ_T (Icc 0 T ×ˢ K ∪ (Icc 0 T ×ˢ X)ᶜ) := measure_mono hsub
        _ ≤ μ_T (Icc 0 T ×ˢ K) + μ_T ((Icc 0 T ×ˢ X)ᶜ) := measure_union_le _ _
        _ = μ_T (Icc 0 T ×ˢ K) := by rw [hmeas.2.2.1.compl_eq_zero, add_zero]
    have hle_mass : μ_a.real Set.univ ≤ μ_a_xt.real Set.univ := calc
      μ_a.real Set.univ = μ_a.real K := hmeas.2.2.2.1.measureReal_self.symm
      _ ≤ (projX μ_T).real K :=
        ENNReal.toReal_mono (measure_ne_top (projX μ_T) K) (hmeas.2.2.2.2.2 K)
      _ = μ_T.real (Set.univ ×ˢ K) := projX_real_apply μ_T hK
      _ = μ_T.real (Icc 0 T ×ˢ K) := by simp [Measure.real, hμT_eq]
      _ = μ_a_xt.real Set.univ := (measureReal_restrict_apply_univ (Icc 0 T ×ˢ K)).symm
    exact hle_mass.trans (le_csSup (timeVaryingMeasureSet_bddAbove T X X₀ (Icc 0 T ×ˢ K) f A b)
      ⟨μ₀, μ, μ_T, μ_a_xt, hfeas_xt, rfl⟩)

end

end Papers.arxiv_2608_20121
