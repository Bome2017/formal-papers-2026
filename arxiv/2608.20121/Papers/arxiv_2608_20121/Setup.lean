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

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Problem Setup, Trajectories, and Worst-Case Safety Problems

This module formalizes (in Lean with standard axioms) the foundational problem setup of
`sn-article.tex`:
- state space `StateSpace n` and multivariate spatial monomials `spaceMonomial`;
- measure support predicates `SupportedOn` and basic closure properties;
- vector field smoothness `IsSmoothOn`, admissible ODE trajectories `IsTrajectoryOn`,
  forward invariance `IsInvariantOn`, compactly supported smooth cutoff extensions
  `HasCutoffExtension`, and the canonical ODE trajectory map `trajectory` built via
  `ODE.nonautFlow`;
- feasible initial probability distributions `IsFeasibleInitMeasure`, the fixed-time
  worst-case probability optimization problem,
  and the finite-horizon hitting probability problem together with basic bounds and closedness
  of the hitting set.

## Main declarations

- `Papers.arxiv_2608_20121.StateSpace`, `Papers.arxiv_2608_20121.spaceMonomial`:
  Euclidean state space `ℝ^n` and monomials `x^α`.
- `Papers.arxiv_2608_20121.SupportedOn`: finite measures assigning zero outer measure to `Sᶜ`.
- `Papers.arxiv_2608_20121.IsSmoothOn`, `Papers.arxiv_2608_20121.IsTrajectoryOn`,
  `Papers.arxiv_2608_20121.IsInvariantOn`, `Papers.arxiv_2608_20121.HasCutoffExtension`,
  `Papers.arxiv_2608_20121.trajectory`: nonautonomous ODE solutions and regularity.
- `Papers.arxiv_2608_20121.IsFeasibleInitMeasure`,
  `Papers.arxiv_2608_20121.worstCaseFixedTimeProb`,
  `Papers.arxiv_2608_20121.worstCaseHittingProb`: moment-constrained worst-case fixed-time
  and hitting probability values (in `ℝ` and `EReal`).

## Source correspondence

- `sn-article.tex`: `\label{sec:problem_setup}`, `\label{ass:compactness}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. State Space and Spatial Monomials -/

/-- The `n`-dimensional Euclidean state space `ℝ^n`. -/
abbrev StateSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The spatial monomial `x^α = ∏ i, (x i) ^ (α i)` on `StateSpace n`. -/
def spaceMonomial {n : ℕ} (α : Fin n →₀ ℕ) (x : StateSpace n) : ℝ :=
  ∏ i : Fin n, (x i) ^ (α i)

/-- Defining equality for `spaceMonomial`. -/
theorem spaceMonomial_def {n : ℕ} (α : Fin n →₀ ℕ) (x : StateSpace n) :
    spaceMonomial α x = ∏ i : Fin n, (x i) ^ (α i) := rfl

/-- Evaluation formula for `spaceMonomial`. -/
@[grind =]
theorem spaceMonomial_apply {n : ℕ} (α : Fin n →₀ ℕ) (x : StateSpace n) :
    spaceMonomial α x = ∏ i : Fin n, (x i) ^ (α i) := rfl

/-- The zero multi-index yields the constant monomial `1`. -/
@[simp]
theorem spaceMonomial_zero {n : ℕ} (x : StateSpace n) :
    spaceMonomial (0 : Fin n →₀ ℕ) x = 1 := by
  simp [spaceMonomial]

/-- Spatial monomials are continuous on `StateSpace n`. -/
theorem continuous_spaceMonomial {n : ℕ} (α : Fin n →₀ ℕ) :
    Continuous (spaceMonomial (n := n) α) := by
  unfold spaceMonomial
  fun_prop

/-- Spatial monomials are Borel measurable on `StateSpace n`. -/
theorem measurable_spaceMonomial {n : ℕ} (α : Fin n →₀ ℕ) :
    Measurable (spaceMonomial (n := n) α) :=
  (continuous_spaceMonomial α).measurable

/-- Agreement of `spaceMonomial α x` with evaluating `MvPolynomial.monomial α 1` at `x.ofLp`. -/
theorem spaceMonomial_eq_mvPolynomial_eval {n : ℕ} (α : Fin n →₀ ℕ) (x : StateSpace n) :
    MvPolynomial.eval x.ofLp (MvPolynomial.monomial α (1 : ℝ)) = spaceMonomial α x := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  rw [Finset.prod_subset (Finset.subset_univ α.support)]
  · rfl
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-! ### 2. Measure Support -/

/-- A measure `μ` is supported on `S` if it is finite and assigns zero measure to `Sᶜ`. -/
def SupportedOn {E : Type*} [MeasurableSpace E] (S : Set E) (μ : Measure E) : Prop :=
  IsFiniteMeasure μ ∧ μ Sᶜ = 0

/-- Defining equality for `SupportedOn`. -/
theorem supportedOn_def {E : Type*} [MeasurableSpace E] (S : Set E) (μ : Measure E) :
    SupportedOn S μ = (IsFiniteMeasure μ ∧ μ Sᶜ = 0) := rfl

/-- Characterization of `SupportedOn`. -/
@[simp, grind =]
theorem supportedOn_iff {E : Type*} [MeasurableSpace E] (S : Set E) (μ : Measure E) :
    SupportedOn S μ ↔ IsFiniteMeasure μ ∧ μ Sᶜ = 0 := Iff.rfl

/-- A measure supported on `S` is a finite measure. -/
theorem SupportedOn.isFiniteMeasure {E : Type*} [MeasurableSpace E] {S : Set E} {μ : Measure E}
    (h : SupportedOn S μ) : IsFiniteMeasure μ := h.1

/-- A measure supported on `S` vanishes on `Sᶜ`. -/
theorem SupportedOn.compl_eq_zero {E : Type*} [MeasurableSpace E] {S : Set E} {μ : Measure E}
    (h : SupportedOn S μ) : μ Sᶜ = 0 := h.2

/-- Support of a measure is monotone under set inclusion. -/
theorem SupportedOn.mono {E : Type*} [MeasurableSpace E] {S T : Set E} {μ : Measure E}
    (hST : S ⊆ T) (h : SupportedOn S μ) : SupportedOn T μ :=
  ⟨h.1, measure_mono_null (compl_subset_compl.mpr hST) h.2⟩

/-- Any superset of the support carries the full mass of the measure. -/
theorem SupportedOn.measure_eq_of_subset {E : Type*} [MeasurableSpace E] {S T : Set E}
    {μ : Measure E} (hST : S ⊆ T) (h : SupportedOn S μ) : μ T = μ Set.univ := by
  refine le_antisymm (measure_mono (subset_univ T)) ?_
  have hcompl : μ Tᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hST) h.2
  calc μ Set.univ = μ (T ∪ Tᶜ) := by rw [union_compl_self]
    _ ≤ μ T + μ Tᶜ := measure_union_le T Tᶜ
    _ = μ T := by rw [hcompl, add_zero]

/-- The support set itself carries the full mass of the measure. -/
theorem SupportedOn.measure_self {E : Type*} [MeasurableSpace E] {S : Set E} {μ : Measure E}
    (h : SupportedOn S μ) : μ S = μ Set.univ :=
  h.measure_eq_of_subset Subset.rfl

/-- Any superset of the support carries the full real-valued mass of the measure. -/
theorem SupportedOn.measureReal_eq_univ_of_subset {E : Type*} [MeasurableSpace E] {S T : Set E}
    {μ : Measure E} (hST : S ⊆ T) (h : SupportedOn S μ) : μ.real T = μ.real Set.univ := by
  simp [Measure.real, h.measure_eq_of_subset hST]

/-- The support set itself carries the full real-valued mass of the measure. -/
theorem SupportedOn.measureReal_self {E : Type*} [MeasurableSpace E] {S : Set E} {μ : Measure E}
    (h : SupportedOn S μ) : μ.real S = μ.real Set.univ :=
  h.measureReal_eq_univ_of_subset Subset.rfl

/-- A Dirac measure at `x ∈ S` is supported on `S`. -/
theorem supportedOn_dirac {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {S : Set E} {x : E} (hx : x ∈ S) : SupportedOn S (Measure.dirac x) := by
  refine ⟨isFiniteMeasure_dirac, ?_⟩
  rw [Measure.dirac_apply x Sᶜ]
  simp [hx]

/-- Restricting a finite measure to a measurable set `S` yields a measure supported on `S`. -/
theorem supportedOn_restrict {E : Type*} [MeasurableSpace E] {S : Set E} {μ : Measure E}
    [IsFiniteMeasure μ] (hS : MeasurableSet S) : SupportedOn S (μ.restrict S) :=
  ⟨inferInstance, by rw [Measure.restrict_apply' hS, compl_inter_self, measure_empty]⟩

/-- The product of measures supported on `S` and `T` is supported on `S ×ˢ T`. -/
theorem supportedOn_prod {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {S : Set E} {T : Set F} {μ : Measure E} {ν : Measure F}
    (hμ : SupportedOn S μ) (hν : SupportedOn T ν) : SupportedOn (S ×ˢ T) (μ.prod ν) := by
  have : IsFiniteMeasure μ := hμ.1
  have : IsFiniteMeasure ν := hν.1
  refine ⟨inferInstance, ?_⟩
  have hcompl : (S ×ˢ T)ᶜ = Sᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Tᶜ := by
    ext ⟨x, y⟩
    simp only [mem_compl_iff, mem_prod, mem_union, mem_univ, and_true, true_and]
    tauto
  rw [hcompl, ← nonpos_iff_eq_zero]
  calc (μ.prod ν) (Sᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Tᶜ)
      ≤ (μ.prod ν) (Sᶜ ×ˢ Set.univ) + (μ.prod ν) (Set.univ ×ˢ Tᶜ) := measure_union_le _ _
    _ = μ Sᶜ * ν Set.univ + μ Set.univ * ν Tᶜ := by simp [Measure.prod_prod]
    _ = 0 := by simp [hμ.2, hν.2]

/-- The pushforward of a measure supported on `S` along a map sending `S` into a measurable set
`T` is supported on `T`. -/
theorem supportedOn_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {S : Set E} {T : Set F} {μ : Measure E} {f : E → F}
    (hμ : SupportedOn S μ) (hf : AEMeasurable f μ) (hT : MeasurableSet T)
    (hST : MapsTo f S T) : SupportedOn T (μ.map f) := by
  have : IsFiniteMeasure μ := hμ.1
  refine ⟨inferInstance, ?_⟩
  rw [Measure.map_apply_of_aemeasurable hf hT.compl]
  have hsub : f ⁻¹' Tᶜ ⊆ Sᶜ := fun _ hx hmem ↦ hx (hST hmem)
  exact measure_mono_null hsub hμ.2

/-- Sums of measures supported on `S` remain supported on `S`. -/
theorem SupportedOn.add {E : Type*} [MeasurableSpace E] {S : Set E} {μ ν : Measure E}
    (hμ : SupportedOn S μ) (hν : SupportedOn S ν) : SupportedOn S (μ + ν) := by
  have : IsFiniteMeasure μ := hμ.1
  have : IsFiniteMeasure ν := hν.1
  exact ⟨inferInstance, by simp [hμ.2, hν.2]⟩

/-- Nonnegative scalar multiples of measures supported on `S` remain supported on `S`. -/
theorem SupportedOn.smul {E : Type*} [MeasurableSpace E] {S : Set E} {μ : Measure E}
    (c : ℝ≥0) (hμ : SupportedOn S μ) : SupportedOn S (c • μ) := by
  have : IsFiniteMeasure μ := hμ.1
  exact ⟨inferInstance, by simp [hμ.2]⟩

/-! ### 3. Smooth Vector Fields, Trajectories, Cutoff Extensions, and Flow -/

/-- A time-dependent vector field `f` is smooth on `S ⊆ ℝ × StateSpace n` if it is `C^∞` on an
open neighborhood of `S`. -/
def IsSmoothOn {n : ℕ} (S : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) : Prop :=
  ∃ U : Set (ℝ × StateSpace n), IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ ∞ (Function.uncurry f) U

/-- Defining equality for `IsSmoothOn`. -/
theorem isSmoothOn_def {n : ℕ} (S : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) :
    IsSmoothOn S f =
      (∃ U : Set (ℝ × StateSpace n), IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ ∞ (Function.uncurry f) U) :=
  rfl

/-- Characterization of `IsSmoothOn`. -/
@[simp, grind =]
theorem isSmoothOn_iff {n : ℕ} (S : Set (ℝ × StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) :
    IsSmoothOn S f ↔
      ∃ U : Set (ℝ × StateSpace n), IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ ∞ (Function.uncurry f) U :=
  Iff.rfl

/-- Smoothness on a set passes to subsets. -/
theorem IsSmoothOn.mono {n : ℕ} {S T : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hST : S ⊆ T) (hf : IsSmoothOn T f) :
    IsSmoothOn S f :=
  let ⟨U, hU, hTU, hfU⟩ := hf
  ⟨U, hU, hST.trans hTU, hfU⟩

/-- A smooth vector field on `S` satisfies `ContDiffOn ℝ ∞` on `S`. -/
theorem IsSmoothOn.contDiffOn {n : ℕ} {S : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn S f) :
    ContDiffOn ℝ ∞ (Function.uncurry f) S :=
  let ⟨_, _, hSU, hfU⟩ := hf
  hfU.mono hSU

/-- A smooth vector field on `S` is continuous on `S`. -/
theorem IsSmoothOn.continuousOn {n : ℕ} {S : Set (ℝ × StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn S f) :
    ContinuousOn (Function.uncurry f) S :=
  hf.contDiffOn.continuousOn

/-- An admissible trajectory on `[0, T]` inside `X` starting at `x₀` for `f`. -/
def IsTrajectoryOn {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) (γ : ℝ → StateSpace n) : Prop :=
  ContinuousOn γ (Icc 0 T) ∧ γ 0 = x₀ ∧ (∀ t ∈ Icc 0 T, γ t ∈ X) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f t (γ t)) (Icc 0 T) t

/-- Defining equality for `IsTrajectoryOn`. -/
theorem isTrajectoryOn_def {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) (γ : ℝ → StateSpace n) :
    IsTrajectoryOn T X f x₀ γ =
      (ContinuousOn γ (Icc 0 T) ∧ γ 0 = x₀ ∧ (∀ t ∈ Icc 0 T, γ t ∈ X) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f t (γ t)) (Icc 0 T) t) :=
  rfl

/-- Characterization of `IsTrajectoryOn`. -/
@[simp, grind =]
theorem isTrajectoryOn_iff {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) (γ : ℝ → StateSpace n) :
    IsTrajectoryOn T X f x₀ γ ↔
      ContinuousOn γ (Icc 0 T) ∧ γ 0 = x₀ ∧ (∀ t ∈ Icc 0 T, γ t ∈ X) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f t (γ t)) (Icc 0 T) t :=
  Iff.rfl

/-- Enlarging the state constraint preserves admissible trajectories. -/
theorem IsTrajectoryOn.mono {n : ℕ} {T : ℝ} {X Y : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {x₀ : StateSpace n} {γ : ℝ → StateSpace n}
    (hXY : X ⊆ Y) (hγ : IsTrajectoryOn T X f x₀ γ) : IsTrajectoryOn T Y f x₀ γ :=
  ⟨hγ.1, hγ.2.1, fun t ht ↦ hXY (hγ.2.2.1 t ht), hγ.2.2.2⟩

/-- `X` is invariant on `[0, T]` from `X₀` if every `x₀ ∈ X₀` admits a trajectory in `X`. -/
def IsInvariantOn {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) : Prop :=
  ∀ x₀ ∈ X₀, ∃ γ : ℝ → StateSpace n, IsTrajectoryOn T X f x₀ γ

/-- Defining equality for `IsInvariantOn`. -/
theorem isInvariantOn_def {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) :
    IsInvariantOn T X X₀ f = (∀ x₀ ∈ X₀, ∃ γ : ℝ → StateSpace n, IsTrajectoryOn T X f x₀ γ) :=
  rfl

/-- Characterization of `IsInvariantOn`. -/
@[simp, grind =]
theorem isInvariantOn_iff {n : ℕ} (T : ℝ) (X X₀ : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) :
    IsInvariantOn T X X₀ f ↔ ∀ x₀ ∈ X₀, ∃ γ : ℝ → StateSpace n, IsTrajectoryOn T X f x₀ γ :=
  Iff.rfl

/-- Forward invariance is monotone in `X` and antitone in `X₀`. -/
theorem IsInvariantOn.mono {n : ℕ} {T : ℝ} {X X' X₀ X₀' : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hX : X ⊆ X') (hX₀ : X₀' ⊆ X₀)
    (h : IsInvariantOn T X X₀ f) : IsInvariantOn T X' X₀' f :=
  fun x₀ hx₀ ↦ let ⟨γ, hγ⟩ := h x₀ (hX₀ hx₀); ⟨γ, hγ.mono hX⟩

/-- A smooth compactly supported global extension `F` agreeing with `f` on an open neighborhood
of `[-δ, T + δ] × X`. -/
def HasCutoffExtension {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (δ : ℝ) (F : ℝ → StateSpace n → StateSpace n) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ ∞ (Function.uncurry F) ∧ HasCompactSupport (Function.uncurry F) ∧
    ∃ V : Set (ℝ × StateSpace n),
      IsOpen V ∧ Icc (-δ) (T + δ) ×ˢ X ⊆ V ∧ ∀ p ∈ V, F p.1 p.2 = f p.1 p.2

/-- Defining equality for `HasCutoffExtension`. -/
theorem hasCutoffExtension_def {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (δ : ℝ) (F : ℝ → StateSpace n → StateSpace n) :
    HasCutoffExtension T X f δ F =
      (0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ ∞ (Function.uncurry F) ∧
        HasCompactSupport (Function.uncurry F) ∧
        ∃ V : Set (ℝ × StateSpace n),
          IsOpen V ∧ Icc (-δ) (T + δ) ×ˢ X ⊆ V ∧ ∀ p ∈ V, F p.1 p.2 = f p.1 p.2) :=
  rfl

/-- Characterization of `HasCutoffExtension`. -/
@[simp, grind =]
theorem hasCutoffExtension_iff {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (δ : ℝ) (F : ℝ → StateSpace n → StateSpace n) :
    HasCutoffExtension T X f δ F ↔
      0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ ∞ (Function.uncurry F) ∧ HasCompactSupport (Function.uncurry F) ∧
        ∃ V : Set (ℝ × StateSpace n),
          IsOpen V ∧ Icc (-δ) (T + δ) ×ˢ X ⊆ V ∧ ∀ p ∈ V, F p.1 p.2 = f p.1 p.2 :=
  Iff.rfl

/-- Any smooth vector field on `[0, T] × X` (with `X` compact) admits a smooth compactly
supported cutoff extension matching `f` on an open neighborhood of `[-δ, T + δ] × X`. -/
theorem exists_cutoffExtension {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) :
    ∃ δ F, HasCutoffExtension T X f δ F := by
  obtain ⟨U, hU, hSU, hfU⟩ := hf
  obtain ⟨ε, hε, hthick⟩ := (isCompact_Icc.prod hX).exists_thickening_subset_open hU hSU
  set δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hsubU : Icc (-δ) (T + δ) ×ˢ X ⊆ U := by
    intro ⟨t, x⟩ ⟨ht, hx⟩
    refine hthick (Metric.mem_thickening_iff.mpr ⟨(↑(Set.projIcc 0 T hT t), x),
      ⟨(Set.projIcc 0 T hT t).2, hx⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have hdist : |t - ↑(Set.projIcc 0 T hT t)| ≤ δ := by
      rcases le_total t 0 with ht0 | ht0
      · rw [Set.projIcc_of_le_left hT ht0]
        dsimp
        rw [sub_zero, abs_of_nonpos ht0]
        linarith [ht.1]
      · rcases le_total t T with htT | htT
        · rw [Set.projIcc_of_mem hT ⟨ht0, htT⟩]
          dsimp
          rw [sub_self, abs_zero]
          exact hδ_pos.le
        · rw [Set.projIcc_of_right_le hT htT]
          dsimp
          rw [abs_of_nonneg (sub_nonneg.mpr htT)]
          linarith [ht.2]
    exact hdist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  obtain ⟨ψ, hψ_smooth, _, hψ_one, hψ_cpt, hψ_ts⟩ :=
    (isCompact_Icc.prod hX).exists_contDiff_cutoff hU hsubU
  let F : ℝ → StateSpace n → StateSpace n := fun t x ↦ ψ (t, x) • f t x
  refine ⟨δ, F, hδ_pos, hδ_le, ?_, ?_, interior (ψ ⁻¹' {1}), isOpen_interior, hψ_one, ?_⟩
  · change ContDiff ℝ ∞ fun p : ℝ × StateSpace n ↦ ψ p • Function.uncurry f p
    exact hfU.contDiff_smul_of_tsupport_subset hU hψ_smooth.contDiffOn hψ_ts
  · change HasCompactSupport fun p : ℝ × StateSpace n ↦ ψ p • Function.uncurry f p
    exact hψ_cpt.smul_right
  · intro p hp
    have hp1 : ψ p = 1 := interior_subset hp
    simp [F, hp1]

private lemma norm_inr_le_one (n : ℕ) :
    ‖ContinuousLinearMap.inr ℝ ℝ (StateSpace n)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp [Prod.norm_def]

private lemma iteratedFDeriv_prodMk_right {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × E → F}
    (hg : ContDiff ℝ ∞ g) (k : ℕ) (τ : ℝ) (x : E) :
    iteratedFDeriv ℝ k (fun y ↦ g (τ, y)) x =
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ ℝ E) (iteratedFDeriv ℝ k g (τ, x)) := by
  induction k generalizing x with
  | zero =>
    ext v
    simp [ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  | succ k ih =>
    ext v
    have hfun : (fun z : E ↦ iteratedFDeriv ℝ k (fun y ↦ g (τ, y)) z) =
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ ℝ E)) ∘
          (iteratedFDeriv ℝ k g ∘ fun z : E ↦ (τ, z)) := by
      ext z w
      exact congrArg (fun M ↦ M w) (ih z)
    have hdiff_g : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) (τ, x) :=
      (hg.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k) :
        Differentiable ℝ (iteratedFDeriv ℝ k g)) (τ, x)
    have hderiv : fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ k (fun y ↦ g (τ, y)) z) x =
        ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ ℝ E)).comp
          (fderiv ℝ (iteratedFDeriv ℝ k g) (τ, x))).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      rw [hfun]
      exact ((ContinuousLinearMap.hasFDerivAt _).comp (τ, x) hdiff_g.hasFDerivAt |>.comp x
        (hasFDerivAt_prodMk_right τ x)).fderiv
    rw [iteratedFDeriv_succ_apply_left, hderiv]
    simp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousLinearMap.comp_apply]
    rfl

/-- A cutoff extension is globally smooth in the joint variable. -/
theorem HasCutoffExtension.contDiff_uncurry {n : ℕ} {T δ : ℝ} {X : Set (StateSpace n)}
    {f F : ℝ → StateSpace n → StateSpace n} (hExt : HasCutoffExtension T X f δ F) :
    ContDiff ℝ ∞ (Function.uncurry F) :=
  hExt.2.2.1

/-- A cutoff extension is jointly continuous. -/
theorem HasCutoffExtension.continuous_uncurry {n : ℕ} {T δ : ℝ} {X : Set (StateSpace n)}
    {f F : ℝ → StateSpace n → StateSpace n} (hExt : HasCutoffExtension T X f δ F) :
    Continuous (Function.uncurry F) :=
  hExt.contDiff_uncurry.continuous

/-- A cutoff extension is globally smooth in space at every fixed time `τ`. -/
theorem HasCutoffExtension.contDiff_at {n : ℕ} {T δ : ℝ} {X : Set (StateSpace n)}
    {f F : ℝ → StateSpace n → StateSpace n} (hExt : HasCutoffExtension T X f δ F) (τ : ℝ) :
    ContDiff ℝ ∞ (F τ) :=
  hExt.contDiff_uncurry.comp (contDiff_const.prodMk contDiff_id)

/-- A cutoff extension has uniformly bounded spatial derivative `‖fderiv ℝ (F τ) x‖ ≤ K`. -/
theorem HasCutoffExtension.exists_norm_fderiv_le {n : ℕ} {T δ : ℝ} {X : Set (StateSpace n)}
    {f F : ℝ → StateSpace n → StateSpace n} (hExt : HasCutoffExtension T X f δ F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ x, ‖fderiv ℝ (F τ) x‖ ≤ K := by
  have hsmooth := hExt.contDiff_uncurry
  have hcpt := hExt.2.2.2.1
  obtain ⟨C, hC⟩ := (hcpt.fderiv ℝ).exists_bound_of_continuous (hsmooth.continuous_fderiv (by simp))
  refine ⟨max C 0, le_max_right _ _, fun τ x ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry F) (τ, x) :=
    hsmooth.differentiable (by simp) (τ, x)
  have hfderiv : fderiv ℝ (F τ) x =
      (fderiv ℝ (Function.uncurry F) (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ (StateSpace n)) :=
    (hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right τ x)).fderiv
  rw [hfderiv]
  calc ‖(fderiv ℝ (Function.uncurry F) (τ, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (StateSpace n))‖
      ≤ ‖fderiv ℝ (Function.uncurry F) (τ, x)‖ *
          ‖ContinuousLinearMap.inr ℝ ℝ (StateSpace n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * 1 := mul_le_mul (hC (τ, x)) (norm_inr_le_one n) (norm_nonneg _)
        ((norm_nonneg _).trans (hC (τ, x)))
    _ ≤ max C 0 := by rw [mul_one]; exact le_max_left _ _

/-- A cutoff extension is globally Lipschitz in space uniformly in time. -/
theorem HasCutoffExtension.exists_lipschitz_bound {n : ℕ} {T δ : ℝ} {X : Set (StateSpace n)}
    {f F : ℝ → StateSpace n → StateSpace n} (hExt : HasCutoffExtension T X f δ F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK, hderiv⟩ := hExt.exists_norm_fderiv_le
  refine ⟨K, hK, fun τ x y ↦ ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hExt.contDiff_at τ).differentiable (by simp) z)
    (fun z _ ↦ hderiv τ z) (mem_univ y) (mem_univ x)

/-- Iterated spatial derivatives of a cutoff extension are jointly continuous in `(τ, x)`. -/
theorem HasCutoffExtension.continuous_iteratedFDeriv {n : ℕ} {T δ : ℝ} {X : Set (StateSpace n)}
    {f F : ℝ → StateSpace n → StateSpace n} (hExt : HasCutoffExtension T X f δ F) (k : ℕ) :
    Continuous (fun p : ℝ × StateSpace n ↦ iteratedFDeriv ℝ k (F p.1) p.2) := by
  have hfun : (fun p : ℝ × StateSpace n ↦ iteratedFDeriv ℝ k (F p.1) p.2) =
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ ℝ (StateSpace n))) ∘
        iteratedFDeriv ℝ k (Function.uncurry F) := by
    ext1 p
    exact iteratedFDeriv_prodMk_right hExt.contDiff_uncurry k p.1 p.2
  rw [hfun]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
    (hExt.contDiff_uncurry.continuous_iteratedFDeriv (by simp))

/-- A cutoff extension agrees with `f` on `[-δ, T + δ] × X`. -/
theorem HasCutoffExtension.eqOn_prod {n : ℕ} {T δ : ℝ} {X : Set (StateSpace n)}
    {f F : ℝ → StateSpace n → StateSpace n} (hExt : HasCutoffExtension T X f δ F) :
    ∀ p ∈ Icc (-δ) (T + δ) ×ˢ X, F p.1 p.2 = f p.1 p.2 :=
  let ⟨_, _, hsub, hEq⟩ := hExt.2.2.2.2
  fun p hp ↦ hEq p (hsub hp)

/-- Canonical nonautonomous ODE trajectory for `f` on `[0, T]` with state set `X` starting at
`x₀`, built from a smooth compactly supported cutoff extension and `ODE.nonautFlow`. Defaults to
`fun _ ↦ x₀` when the smoothness/compactness hypotheses fail. -/
def trajectory {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) (t : ℝ) : StateSpace n :=
  @dite _ (0 ≤ T ∧ IsCompact X ∧ IsSmoothOn (Icc 0 T ×ˢ X) f) (Classical.propDecidable _)
    (fun h ↦
      let hex := exists_cutoffExtension h.1 h.2.1 h.2.2
      ODE.nonautFlow (Classical.choose (Classical.choose_spec hex))
        (-(Classical.choose hex)) (T + Classical.choose hex) 0 x₀ t)
    (fun _ ↦ x₀)

/-- Defining equality for `trajectory`. -/
theorem trajectory_def {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) (t : ℝ) :
    trajectory T X f x₀ t =
      @dite _ (0 ≤ T ∧ IsCompact X ∧ IsSmoothOn (Icc 0 T ×ˢ X) f) (Classical.propDecidable _)
        (fun h ↦
          let hex := exists_cutoffExtension h.1 h.2.1 h.2.2
          ODE.nonautFlow (Classical.choose (Classical.choose_spec hex))
            (-(Classical.choose hex)) (T + Classical.choose hex) 0 x₀ t)
        (fun _ ↦ x₀) := rfl

/-- Initial value of `trajectory` at `t = 0`. -/
@[simp]
theorem trajectory_init {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    trajectory T X f x₀ 0 = x₀ := by
  rw [trajectory_def]
  by_cases h : 0 ≤ T ∧ IsCompact X ∧ IsSmoothOn (Icc 0 T ×ˢ X) f
  · rw [dite_eq_left h]
    have hExt :=
      Classical.choose_spec (Classical.choose_spec (exists_cutoffExtension h.1 h.2.1 h.2.2))
    exact ODE.nonautFlow_init _ ⟨by linarith [hExt.1], by linarith [h.1, hExt.1]⟩ x₀
  · rw [dite_eq_right h]

/-- Any admissible trajectory `γ` in `X` matches `ODE.nonautFlow` of any cutoff extension. -/
theorem eq_nonautFlow_of_hasCutoffExtension {n : ℕ} {T δ' : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} {f F' : ℝ → StateSpace n → StateSpace n}
    {x₀ : StateSpace n} {γ : ℝ → StateSpace n}
    (hExt : HasCutoffExtension T X f δ' F') (hγ : IsTrajectoryOn T X f x₀ γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ t = ODE.nonautFlow F' (-δ') (T + δ') 0 x₀ t := by
  obtain ⟨K, _, hF'_lip⟩ := hExt.exists_lipschitz_bound
  have hF'_cont : ContinuousOn (Function.uncurry F') (Icc (-δ') (T + δ') ×ˢ Set.univ) :=
    hExt.continuous_uncurry.continuousOn
  have hδ' : 0 < δ' := hExt.1
  have h0_mem : (0 : ℝ) ∈ Icc (-δ') (T + δ') := ⟨by linarith, by linarith⟩
  have hsub : Icc 0 T ⊆ Icc (-δ') (T + δ') := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hη_eq : ODE.nonautFlow F' (-δ') (T + δ') 0 x₀ t = ODE.nonautFlow F' 0 T 0 x₀ t := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT⟩
      (hF'_cont.mono (prod_mono_left hsub)) (fun τ _ ↦ hF'_lip τ)
      ((ODE.continuousOn_nonautFlow h0_mem hF'_cont (fun τ _ ↦ hF'_lip τ) x₀).mono hsub)
      (ODE.nonautFlow_init F' h0_mem x₀) (fun s hs ↦ ?_) ht
    exact ODE.hasDerivAt_nonautFlow h0_mem hF'_cont (fun τ _ ↦ hF'_lip τ) x₀
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hγ_eq : γ t = ODE.nonautFlow F' 0 T 0 x₀ t := by
    refine ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hT⟩
      (hF'_cont.mono (prod_mono_left hsub)) (fun τ _ ↦ hF'_lip τ) hγ.1 hγ.2.1 (fun s hs ↦ ?_) ht
    have hEq : F' s (γ s) = f s (γ s) :=
      hExt.eqOn_prod (s, γ s) ⟨hsub hs, hγ.2.2.1 s hs⟩
    rw [hEq]
    exact hγ.2.2.2 s hs
  exact hγ_eq.trans hη_eq.symm

private def chosenDelta {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) : ℝ :=
  Classical.choose (exists_cutoffExtension hT hX hf)

private def chosenField {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) : ℝ → StateSpace n → StateSpace n :=
  Classical.choose (Classical.choose_spec (exists_cutoffExtension hT hX hf))

private lemma hasCutoffExtension_chosen {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) :
    HasCutoffExtension T X f (chosenDelta hT hX hf) (chosenField hT hX hf) :=
  Classical.choose_spec (Classical.choose_spec (exists_cutoffExtension hT hX hf))

private lemma trajectory_eq_chosen {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (x₀ : StateSpace n) :
    trajectory T X f x₀ =
      ODE.nonautFlow (chosenField hT hX hf) (-(chosenDelta hT hX hf))
        (T + chosenDelta hT hX hf) 0 x₀ := by
  ext t
  rw [trajectory_def, dite_eq_left ⟨hT, hX, hf⟩]
  rfl

/-- When an admissible trajectory `γ` exists, `trajectory` coincides with `ODE.nonautFlow` of
any cutoff extension on `[0, T]`. -/
theorem trajectory_eq_of_hasCutoffExtension {n : ℕ} {T δ' : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X)
    {f F' : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {x₀ : StateSpace n} {γ : ℝ → StateSpace n}
    (hExt : HasCutoffExtension T X f δ' F') (hγ : IsTrajectoryOn T X f x₀ γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    trajectory T X f x₀ t = ODE.nonautFlow F' (-δ') (T + δ') 0 x₀ t := by
  rw [trajectory_eq_chosen hT hX hf x₀]
  rw [← eq_nonautFlow_of_hasCutoffExtension hT (hasCutoffExtension_chosen hT hX hf) hγ ht]
  exact eq_nonautFlow_of_hasCutoffExtension hT hExt hγ ht

/-- `trajectory` coincides with any admissible trajectory `γ` on `[0, T]`. -/
theorem trajectory_eq_of_isTrajectoryOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {x₀ : StateSpace n} {γ : ℝ → StateSpace n} (hγ : IsTrajectoryOn T X f x₀ γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    trajectory T X f x₀ t = γ t := by
  rw [trajectory_eq_chosen hT hX hf x₀]
  exact (eq_nonautFlow_of_hasCutoffExtension hT (hasCutoffExtension_chosen hT hX hf) hγ ht).symm

/-- If an admissible trajectory exists from `x₀`, then `trajectory T X f x₀` is an admissible
trajectory on `[0, T]` inside `X`. -/
theorem isTrajectoryOn_trajectory {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {x₀ : StateSpace n} (hex : ∃ γ, IsTrajectoryOn T X f x₀ γ) :
    IsTrajectoryOn T X f x₀ (trajectory T X f x₀) := by
  obtain ⟨γ, hγ⟩ := hex
  have hEq : EqOn (trajectory T X f x₀) γ (Icc 0 T) := fun t ht ↦
    trajectory_eq_of_isTrajectoryOn hT hX hf hγ ht
  refine ⟨hγ.1.congr hEq, trajectory_init T X f x₀, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hEq ht]
    exact hγ.2.2.1 t ht
  · have hderiv := hγ.2.2.2 t ht
    rw [← hEq ht] at hderiv
    exact hderiv.congr (fun s hs ↦ hEq hs) (hEq ht)

/-- Under forward invariance, every trajectory starting in `X₀` remains in `X` on `[0, T]`. -/
theorem trajectory_mem_of_mem {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {x₀ : StateSpace n} (hx₀ : x₀ ∈ X₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    trajectory T X f x₀ t ∈ X :=
  (isTrajectoryOn_trajectory hT hX hf (hinv x₀ hx₀)).2.2.1 t ht

/-- Two-sided derivative of `trajectory` at any `t ∈ [0, T]` where the trajectory lies in `X`. -/
theorem hasDerivAt_trajectory {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {x₀ : StateSpace n} {t : ℝ} (ht : t ∈ Icc 0 T) (hmem : trajectory T X f x₀ t ∈ X) :
    HasDerivAt (trajectory T X f x₀) (f t (trajectory T X f x₀ t)) t := by
  have hExt := hasCutoffExtension_chosen hT hX hf
  obtain ⟨K, _, hF_lip⟩ := hExt.exists_lipschitz_bound
  have hF_cont : ContinuousOn (Function.uncurry (chosenField hT hX hf))
      (Icc (-(chosenDelta hT hX hf)) (T + chosenDelta hT hX hf) ×ˢ Set.univ) :=
    hExt.continuous_uncurry.continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (-(chosenDelta hT hX hf)) (T + chosenDelta hT hX hf) :=
    ⟨by linarith [hExt.1], by linarith [hExt.1]⟩
  have ht_mem : t ∈ Ioo (-(chosenDelta hT hX hf)) (T + chosenDelta hT hX hf) :=
    ⟨by linarith [hExt.1, ht.1], by linarith [hExt.1, ht.2]⟩
  have hd := ODE.hasDerivAt_nonautFlow h0_mem hF_cont (fun τ _ ↦ hF_lip τ) x₀ ht_mem
  have hEq := hExt.eqOn_prod (t, trajectory T X f x₀ t) ⟨Ioo_subset_Icc_self ht_mem, hmem⟩
  rw [trajectory_eq_chosen hT hX hf x₀] at hEq ⊢
  simpa only [hEq] using hd

/-- Two-sided derivative of `trajectory` at any `t ∈ [0, T]` under forward invariance. -/
theorem hasDerivAt_trajectory_of_invariant {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {x₀ : StateSpace n} (hx₀ : x₀ ∈ X₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (trajectory T X f x₀) (f t (trajectory T X f x₀ t)) t :=
  hasDerivAt_trajectory hT hX hf ht (trajectory_mem_of_mem hT hX hf hinv hx₀ ht)

/-- Joint continuity of `(t, x₀) ↦ trajectory T X f x₀ t` on `[0, T] × ℝ^n`. -/
theorem continuousOn_trajectory {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) :
    ContinuousOn (fun p : ℝ × StateSpace n ↦ trajectory T X f p.2 p.1) (Icc 0 T ×ˢ Set.univ) := by
  have hExt := hasCutoffExtension_chosen hT hX hf
  obtain ⟨K, hK, hF_lip⟩ := hExt.exists_lipschitz_bound
  have hF_cont : ContinuousOn (Function.uncurry (chosenField hT hX hf))
      (Icc (-(chosenDelta hT hX hf)) (T + chosenDelta hT hX hf) ×ˢ Set.univ) :=
    hExt.continuous_uncurry.continuousOn
  have h0 : (0 : ℝ) ∈ Icc (-(chosenDelta hT hX hf)) (T + chosenDelta hT hX hf) :=
    ⟨by linarith [hExt.1], by linarith [hExt.1]⟩
  have hsub : Icc 0 T ⊆ Icc (-(chosenDelta hT hX hf)) (T + chosenDelta hT hX hf) := fun t ht ↦
    ⟨by linarith [hExt.1, ht.1], by linarith [hExt.1, ht.2]⟩
  have hfun : (fun p : ℝ × StateSpace n ↦ trajectory T X f p.2 p.1) =
      fun p ↦ ODE.nonautFlow (chosenField hT hX hf) (-(chosenDelta hT hX hf))
        (T + chosenDelta hT hX hf) 0 p.2 p.1 := by
    funext p
    exact congrFun (trajectory_eq_chosen hT hX hf p.2) p.1
  rw [hfun, Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩ ε hε
  set C : ℝ := Real.exp (K * (T + chosenDelta hT hX hf))
  have hC : 0 < C := Real.exp_pos _
  obtain ⟨η₁, hη₁, hcont_t⟩ := Metric.continuousOn_iff.mp
    (ODE.continuousOn_nonautFlow h0 hF_cont (fun τ _ ↦ hF_lip τ) x₀) t₀ (hsub ht₀)
    (ε / 2) (half_pos hε)
  refine ⟨min η₁ (ε / (2 * C)), lt_min hη₁ (div_pos hε (by positivity)), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have ht_sub : t ∈ Icc (-(chosenDelta hT hX hf)) (T + chosenDelta hT hX hf) := hsub ht
  have h1 : dist (ODE.nonautFlow (chosenField hT hX hf) (-(chosenDelta hT hX hf))
        (T + chosenDelta hT hX hf) 0 x t)
      (ODE.nonautFlow (chosenField hT hX hf) (-(chosenDelta hT hX hf))
        (T + chosenDelta hT hX hf) 0 x₀ t) < ε / 2 := by
    have hgr := ODE.dist_nonautFlow_self_le h0 ht_sub hF_cont (fun τ _ ↦ hF_lip τ) x x₀
    have hexp_le : Real.exp (K * |t - 0|) ≤ C := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK)
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans (by linarith [hExt.1])
    calc dist _ _ ≤ dist x x₀ * Real.exp (K * |t - 0|) := hgr
      _ ≤ dist x x₀ * C := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < (ε / (2 * C)) * C :=
          mul_lt_mul_of_pos_right (hdist.2.trans_le (min_le_right _ _)) hC
      _ = ε / 2 := by field_simp
  have h2 : dist (ODE.nonautFlow (chosenField hT hX hf) (-(chosenDelta hT hX hf))
        (T + chosenDelta hT hX hf) 0 x₀ t)
      (ODE.nonautFlow (chosenField hT hX hf) (-(chosenDelta hT hX hf))
        (T + chosenDelta hT hX hf) 0 x₀ t₀) < ε / 2 :=
    hcont_t t ht_sub (hdist.1.trans_le (min_le_left _ _))
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Continuity of `x₀ ↦ trajectory T X f x₀ t` for any fixed `t ∈ [0, T]`. -/
theorem continuous_trajectory_at {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun x₀ ↦ trajectory T X f x₀ t) :=
  (continuousOn_trajectory hT hX hf).comp_continuous (continuous_const.prodMk continuous_id)
    fun x₀ ↦ ⟨ht, mem_univ x₀⟩

/-- Joint continuity of `(t, x₀) ↦ trajectory T X f x₀ (projIcc 0 T hT t)` on `ℝ × ℝ^n`. -/
theorem continuous_trajectory_clamped {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) :
    Continuous (fun p : ℝ × StateSpace n ↦ trajectory T X f p.2 (Set.projIcc 0 T hT p.1)) :=
  (continuousOn_trajectory hT hX hf).comp_continuous
    ((continuous_subtype_val.comp ((continuous_projIcc (h := hT)).comp continuous_fst)).prodMk
      continuous_snd)
    fun p ↦ ⟨(Set.projIcc 0 T hT p.1).2, mem_univ p.2⟩

/-- Measurability of `x₀ ↦ trajectory T X f x₀ t` for any fixed `t ∈ [0, T]`. -/
theorem measurable_trajectory_at {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (fun x₀ ↦ trajectory T X f x₀ t) :=
  (continuous_trajectory_at hT hX hf ht).measurable

/-- Joint measurability of `(t, x₀) ↦ trajectory T X f x₀ (projIcc 0 T hT t)` on `ℝ × ℝ^n`. -/
theorem measurable_trajectory_clamped {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) :
    Measurable (fun p : ℝ × StateSpace n ↦ trajectory T X f p.2 (Set.projIcc 0 T hT p.1)) :=
  (continuous_trajectory_clamped hT hX hf).measurable

/-- Smoothness (`C^∞`) of the flow map `x₀ ↦ trajectory T X f x₀ t` for fixed `t ∈ [0, T]`. -/
theorem contDiff_trajectory_at {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (fun x₀ ↦ trajectory T X f x₀ t) := by
  have hExt := hasCutoffExtension_chosen hT hX hf
  obtain ⟨K, _, hderiv⟩ := hExt.exists_norm_fderiv_le
  have hfun : (fun x₀ ↦ trajectory T X f x₀ t) =
      fun x₀ ↦ ODE.nonautFlow (chosenField hT hX hf) (-(chosenDelta hT hX hf))
        (T + chosenDelta hT hX hf) 0 x₀ t := by
    funext x₀
    exact congrFun (trajectory_eq_chosen hT hX hf x₀) t
  rw [hfun]
  exact ODE.contDiff_infty_nonautFlow ⟨by linarith [hExt.1], by linarith [hExt.1]⟩
    ⟨by linarith [hExt.1, ht.1], by linarith [hExt.1, ht.2]⟩
    (fun τ _ ↦ hExt.contDiff_at τ)
    (fun k ↦ (hExt.continuous_iteratedFDeriv k).continuousOn)
    (fun τ _ y ↦ hderiv τ y)

/-! ### 4. Feasible Initial Measures and Worst-Case Safety Problems -/

/-- A measure `μ₀` is a feasible initial distribution if it is supported on `X₀`, has total mass
`1`, and matches the prescribed moments `b α` for all `α ∈ A`. -/
def IsFeasibleInitMeasure {n : ℕ} (X₀ : Set (StateSpace n)) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n)) : Prop :=
  SupportedOn X₀ μ₀ ∧ μ₀ Set.univ = 1 ∧ ∀ α ∈ A, ∫ x, spaceMonomial α x ∂μ₀ = b α

/-- Defining equality for `IsFeasibleInitMeasure`. -/
theorem isFeasibleInitMeasure_def {n : ℕ} (X₀ : Set (StateSpace n)) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n)) :
    IsFeasibleInitMeasure X₀ A b μ₀ =
      (SupportedOn X₀ μ₀ ∧ μ₀ Set.univ = 1 ∧ ∀ α ∈ A, ∫ x, spaceMonomial α x ∂μ₀ = b α) :=
  rfl

/-- Characterization of `IsFeasibleInitMeasure`. -/
@[simp, grind =]
theorem isFeasibleInitMeasure_iff {n : ℕ} (X₀ : Set (StateSpace n)) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n)) :
    IsFeasibleInitMeasure X₀ A b μ₀ ↔
      SupportedOn X₀ μ₀ ∧ μ₀ Set.univ = 1 ∧ ∀ α ∈ A, ∫ x, spaceMonomial α x ∂μ₀ = b α :=
  Iff.rfl

/-- Every feasible initial measure is a probability measure. -/
theorem IsFeasibleInitMeasure.isProbabilityMeasure {n : ℕ} {X₀ : Set (StateSpace n)}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} {μ₀ : Measure (StateSpace n)}
    (h : IsFeasibleInitMeasure X₀ A b μ₀) : IsProbabilityMeasure μ₀ :=
  ⟨h.2.1⟩

/-- Every feasible initial measure assigns real-valued mass `1` to `Set.univ`. -/
theorem IsFeasibleInitMeasure.measureReal_univ {n : ℕ} {X₀ : Set (StateSpace n)}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} {μ₀ : Measure (StateSpace n)}
    (h : IsFeasibleInitMeasure X₀ A b μ₀) : μ₀.real Set.univ = 1 := by
  simp [Measure.real, h.2.1]

/-- The set of achievable fixed-time unsafe probabilities `μ₀ {x₀ | trajectory ... x₀ τ ∈ K}`
over feasible initial measures `μ₀` and times `τ ∈ [0, T]`. -/
def worstCaseFixedTimeSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {p | ∃ μ₀ τ, IsFeasibleInitMeasure X₀ A b μ₀ ∧ τ ∈ Icc 0 T ∧
    p = μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K}}

/-- Defining equality for `worstCaseFixedTimeSet`. -/
theorem worstCaseFixedTimeSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeSet T X X₀ K f A b =
      {p | ∃ μ₀ τ, IsFeasibleInitMeasure X₀ A b μ₀ ∧ τ ∈ Icc 0 T ∧
        p = μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K}} :=
  rfl

/-- Membership characterization for `worstCaseFixedTimeSet`. -/
@[simp, grind =]
theorem mem_worstCaseFixedTimeSet_iff {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ worstCaseFixedTimeSet T X X₀ K f A b ↔
      ∃ μ₀ τ, IsFeasibleInitMeasure X₀ A b μ₀ ∧ τ ∈ Icc 0 T ∧
        p = μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K} :=
  Iff.rfl

/-- The real-valued worst-case fixed-time unsafe probability. -/
def worstCaseFixedTimeProb {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : ℝ :=
  sSup (worstCaseFixedTimeSet T X X₀ K f A b)

/-- Defining equality for `worstCaseFixedTimeProb`. -/
theorem worstCaseFixedTimeProb_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProb T X X₀ K f A b = sSup (worstCaseFixedTimeSet T X X₀ K f A b) :=
  rfl

/-- The `EReal`-valued worst-case fixed-time unsafe probability (taking `⊥` when infeasible). -/
def worstCaseFixedTimeProbEReal {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : EReal :=
  sSup ((fun p : ℝ ↦ (p : EReal)) '' worstCaseFixedTimeSet T X X₀ K f A b)

/-- Defining equality for `worstCaseFixedTimeProbEReal`. -/
theorem worstCaseFixedTimeProbEReal_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProbEReal T X X₀ K f A b =
      sSup ((fun p : ℝ ↦ (p : EReal)) '' worstCaseFixedTimeSet T X X₀ K f A b) :=
  rfl

/-- Predicate stating that the trajectory starting at `x₀` enters `K` at some time in `[0, T]`. -/
def hitsSet {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) : Prop :=
  ∃ t ∈ Icc 0 T, trajectory T X f x₀ t ∈ K

/-- Defining equality for `hitsSet`. -/
theorem hitsSet_def {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    hitsSet T X K f x₀ = (∃ t ∈ Icc 0 T, trajectory T X f x₀ t ∈ K) :=
  rfl

/-- Characterization of `hitsSet`. -/
@[simp, grind =]
theorem hitsSet_iff {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    hitsSet T X K f x₀ ↔ ∃ t ∈ Icc 0 T, trajectory T X f x₀ t ∈ K :=
  Iff.rfl

/-- The set of achievable finite-horizon hitting probabilities `μ₀ {x₀ | hitsSet T X K f x₀}`
over feasible initial measures `μ₀`. -/
def worstCaseHittingSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {p | ∃ μ₀, IsFeasibleInitMeasure X₀ A b μ₀ ∧ p = μ₀.real {x₀ | hitsSet T X K f x₀}}

/-- Defining equality for `worstCaseHittingSet`. -/
theorem worstCaseHittingSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingSet T X X₀ K f A b =
      {p | ∃ μ₀, IsFeasibleInitMeasure X₀ A b μ₀ ∧ p = μ₀.real {x₀ | hitsSet T X K f x₀}} :=
  rfl

/-- Membership characterization for `worstCaseHittingSet`. -/
@[simp, grind =]
theorem mem_worstCaseHittingSet_iff {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ worstCaseHittingSet T X X₀ K f A b ↔
      ∃ μ₀, IsFeasibleInitMeasure X₀ A b μ₀ ∧ p = μ₀.real {x₀ | hitsSet T X K f x₀} :=
  Iff.rfl

/-- The real-valued worst-case finite-horizon hitting probability. -/
def worstCaseHittingProb {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : ℝ :=
  sSup (worstCaseHittingSet T X X₀ K f A b)

/-- Defining equality for `worstCaseHittingProb`. -/
theorem worstCaseHittingProb_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProb T X X₀ K f A b = sSup (worstCaseHittingSet T X X₀ K f A b) :=
  rfl

/-- The `EReal`-valued worst-case finite-horizon hitting probability (`⊥` when infeasible). -/
def worstCaseHittingProbEReal {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : EReal :=
  sSup ((fun p : ℝ ↦ (p : EReal)) '' worstCaseHittingSet T X X₀ K f A b)

/-- Defining equality for `worstCaseHittingProbEReal`. -/
theorem worstCaseHittingProbEReal_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProbEReal T X X₀ K f A b =
      sSup ((fun p : ℝ ↦ (p : EReal)) '' worstCaseHittingSet T X X₀ K f A b) :=
  rfl

/-- Every feasible fixed-time unsafe probability lies in `[0, 1]`. -/
theorem worstCaseFixedTimeSet_subset_Icc {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeSet T X X₀ K f A b ⊆ Icc 0 1 := by
  rintro p ⟨μ₀, τ, hμ₀, _, rfl⟩
  have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `worstCaseFixedTimeSet` is bounded above by `1`. -/
theorem worstCaseFixedTimeSet_bddAbove {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    BddAbove (worstCaseFixedTimeSet T X X₀ K f A b) :=
  ⟨1, fun _ hp ↦ (worstCaseFixedTimeSet_subset_Icc T X X₀ K f A b hp).2⟩

/-- Every feasible hitting probability lies in `[0, 1]`. -/
theorem worstCaseHittingSet_subset_Icc {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingSet T X X₀ K f A b ⊆ Icc 0 1 := by
  rintro p ⟨μ₀, hμ₀, rfl⟩
  have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `worstCaseHittingSet` is bounded above by `1`. -/
theorem worstCaseHittingSet_bddAbove {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    BddAbove (worstCaseHittingSet T X X₀ K f A b) :=
  ⟨1, fun _ hp ↦ (worstCaseHittingSet_subset_Icc T X X₀ K f A b hp).2⟩

/-- The worst-case fixed-time unsafe probability is nonnegative. -/
theorem worstCaseFixedTimeProb_nonneg {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ worstCaseFixedTimeProb T X X₀ K f A b :=
  Real.sSup_nonneg fun _ hp ↦ (worstCaseFixedTimeSet_subset_Icc T X X₀ K f A b hp).1

/-- The worst-case fixed-time unsafe probability is at most `1`. -/
theorem worstCaseFixedTimeProb_le_one {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProb T X X₀ K f A b ≤ 1 :=
  Real.sSup_le (fun _ hp ↦ (worstCaseFixedTimeSet_subset_Icc T X X₀ K f A b hp).2) zero_le_one

/-- The worst-case hitting probability is nonnegative. -/
theorem worstCaseHittingProb_nonneg {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ worstCaseHittingProb T X X₀ K f A b :=
  Real.sSup_nonneg fun _ hp ↦ (worstCaseHittingSet_subset_Icc T X X₀ K f A b hp).1

/-- The worst-case hitting probability is at most `1`. -/
theorem worstCaseHittingProb_le_one {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProb T X X₀ K f A b ≤ 1 :=
  Real.sSup_le (fun _ hp ↦ (worstCaseHittingSet_subset_Icc T X X₀ K f A b hp).2) zero_le_one

/-- The fixed-time worst-case unsafe probability never exceeds the hitting probability. -/
theorem worstCaseFixedTimeProb_le_worstCaseHittingProb {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProb T X X₀ K f A b ≤ worstCaseHittingProb T X X₀ K f A b := by
  refine Real.sSup_le (fun p hp ↦ ?_) (worstCaseHittingProb_nonneg T X X₀ K f A b)
  obtain ⟨μ₀, τ, hμ₀, hτ, rfl⟩ := hp
  have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
  have hsub : {x₀ | trajectory T X f x₀ τ ∈ K} ⊆ {x₀ | hitsSet T X K f x₀} :=
    fun _ hx₀ ↦ ⟨τ, hτ, hx₀⟩
  have hle : μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K} ≤
      μ₀.real {x₀ | hitsSet T X K f x₀} :=
    measureReal_mono hsub
  have hmem : μ₀.real {x₀ | hitsSet T X K f x₀} ∈ worstCaseHittingSet T X X₀ K f A b :=
    ⟨μ₀, hμ₀, rfl⟩
  exact hle.trans (le_csSup (worstCaseHittingSet_bddAbove T X X₀ K f A b) hmem)

/-- The `EReal`-valued worst-case fixed-time unsafe probability is at most `1`. -/
theorem worstCaseFixedTimeProbEReal_le_one {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProbEReal T X X₀ K f A b ≤ 1 := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (worstCaseFixedTimeSet_subset_Icc T X X₀ K f A b hp).2

/-- The `EReal`-valued worst-case hitting probability is at most `1`. -/
theorem worstCaseHittingProbEReal_le_one {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProbEReal T X X₀ K f A b ≤ 1 := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (worstCaseHittingSet_subset_Icc T X X₀ K f A b hp).2

/-- The `EReal`-valued fixed-time worst-case probability is at most the hitting probability. -/
theorem worstCaseFixedTimeProbEReal_le_worstCaseHittingProbEReal {n : ℕ} (T : ℝ)
    (X X₀ K : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProbEReal T X X₀ K f A b ≤ worstCaseHittingProbEReal T X X₀ K f A b := by
  refine sSup_le ?_
  rintro _ ⟨p, ⟨μ₀, τ, hμ₀, hτ, rfl⟩, rfl⟩
  have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
  have hsub : {x₀ | trajectory T X f x₀ τ ∈ K} ⊆ {x₀ | hitsSet T X K f x₀} :=
    fun _ hx₀ ↦ ⟨τ, hτ, hx₀⟩
  refine le_trans (EReal.coe_le_coe_iff.mpr (measureReal_mono hsub)) ?_
  exact le_sSup ⟨μ₀.real {x₀ | hitsSet T X K f x₀}, ⟨μ₀, hμ₀, rfl⟩, rfl⟩

/-- When feasible, `worstCaseFixedTimeProbEReal` equals the coercion of `worstCaseFixedTimeProb`. -/
theorem worstCaseFixedTimeProbEReal_eq_coe {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (worstCaseFixedTimeSet T X X₀ K f A b).Nonempty) :
    worstCaseFixedTimeProbEReal T X X₀ K f A b =
      (worstCaseFixedTimeProb T X X₀ K f A b : EReal) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨p, hp, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (le_csSup (worstCaseFixedTimeSet_bddAbove T X X₀ K f A b) hp)
  · obtain ⟨p₀, hp₀⟩ := hne
    have hbot : worstCaseFixedTimeProbEReal T X X₀ K f A b ≠ ⊥ := by
      have hle : (p₀ : EReal) ≤ worstCaseFixedTimeProbEReal T X X₀ K f A b :=
        le_sSup ⟨p₀, hp₀, rfl⟩
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot p₀) hle
    have htop : worstCaseFixedTimeProbEReal T X X₀ K f A b ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 1) (worstCaseFixedTimeProbEReal_le_one T X X₀ K f A b)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine csSup_le ⟨p₀, hp₀⟩ fun p hp ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact le_sSup ⟨p, hp, rfl⟩

/-- When feasible, `worstCaseHittingProbEReal` equals the coercion of `worstCaseHittingProb`. -/
theorem worstCaseHittingProbEReal_eq_coe {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (worstCaseHittingSet T X X₀ K f A b).Nonempty) :
    worstCaseHittingProbEReal T X X₀ K f A b =
      (worstCaseHittingProb T X X₀ K f A b : EReal) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨p, hp, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (le_csSup (worstCaseHittingSet_bddAbove T X X₀ K f A b) hp)
  · obtain ⟨p₀, hp₀⟩ := hne
    have hbot : worstCaseHittingProbEReal T X X₀ K f A b ≠ ⊥ := by
      have hle : (p₀ : EReal) ≤ worstCaseHittingProbEReal T X X₀ K f A b :=
        le_sSup ⟨p₀, hp₀, rfl⟩
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot p₀) hle
    have htop : worstCaseHittingProbEReal T X X₀ K f A b ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 1) (worstCaseHittingProbEReal_le_one T X X₀ K f A b)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine csSup_le ⟨p₀, hp₀⟩ fun p hp ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact le_sSup ⟨p, hp, rfl⟩

/-- If `K` is closed, then the finite-horizon hitting set `{x₀ | hitsSet T X K f x₀}` is closed. -/
theorem isClosed_setOf_hitsSet {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {K : Set (StateSpace n)} (hK : IsClosed K) :
    IsClosed {x₀ | hitsSet T X K f x₀} := by
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : Icc (0 : ℝ) T × StateSpace n → StateSpace n :=
    fun p ↦ trajectory T X f p.2 p.1.1
  have hg : Continuous g := (continuousOn_trajectory hT hX hf).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun p ↦ ⟨p.1.2, mem_univ _⟩
  have himg : {x₀ | hitsSet T X K f x₀} = Prod.snd '' (g ⁻¹' K) := by
    ext x₀
    simp [hitsSet, g]
  rw [himg]
  exact isClosedMap_snd_of_compactSpace _ (hK.preimage hg)

/-- If `K` is closed, then `{x₀ | hitsSet T X K f x₀}` is Borel measurable. -/
theorem measurableSet_setOf_hitsSet {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {K : Set (StateSpace n)} (hK : IsClosed K) :
    MeasurableSet {x₀ | hitsSet T X K f x₀} :=
  (isClosed_setOf_hitsSet hT hX hf hK).measurableSet

end

end Papers.arxiv_2608_20121
