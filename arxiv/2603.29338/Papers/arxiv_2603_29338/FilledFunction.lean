module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, "One-parameter Filled Function Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2603.29338, https://arxiv.org/abs/2603.29338. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_29338.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Parameter Multi-Objective Filled Function and Condition (F1)

This module formalizes the Section 3 setup and Theorem 3.2 of Bikram Adhikary and
Md Abu Talhamainuddin Ansary, *"One-parameter Filled Function Method for Non-convex Multi-objective
Optimization Problems"* (`arXiv:2603.29338`, `3rd_paper_OMAS.tex`, lines 272–538):

- **Standing assumptions**: finite decomposition of local weak efficient solutions into disjoint
  local weak Pareto fronts (`HasFiniteLocalWeakParetoFronts`, `\label{assumption_lpf}`) and
  interior containment of global efficient solutions (`GlobalEfficientInInterior`,
  `\label{assumption4}`).
- **Basin sets and Definition 3.1**: the non-improving interior region `upperBasin`
  ($\mathrm{U}_1$), the strictly improving interior region `strictImproveRegion` ($\mathrm{U}_2$),
  the all-non-improving subregion `dominatedBasin` ($\mathrm{U}_1^+$), the multi-objective filled
  function predicate `IsMultiobjectiveFilledFunction` (`\label{def_moff}`, conditions (F1)–(F3)),
  and the front separation parameter `IsFrontSeparation` (`\label{eq2.2}`).
- **One-parameter construction and $C^1$ regularity**: the piecewise scalar transform
  `filledTransform` ($\varphi_\nu$, `\label{eq_sub}`), its continuous derivative
  `filledTransformDeriv`, the one-parameter multi-objective filled function `filledFunc`
  ($\mathcal{F}_{y^\dagger,\mu}$, `\label{eq_filled}`), and its exact $C^1$ and gradient formulas
  across all three objective comparison regimes.
- **Condition (F1) and global remark**: `filledFunc_satisfies_F1` (`\label{theorem_f1}`), showing
  that for every $\mu > 0$, a local weak efficient solution $y^\dagger$ of $(\mathrm{MOP})$ is a
  local weak efficient solution of $-\mathcal{F}_{y^\dagger,\mu}$ over $\Omega$, together with
  `filledFunc_global_weaklyEfficient_of_isWeaklyEfficient` and
  `filledFunc_global_efficient_of_isWeaklyEfficient` (Remark 3.2).

## Main declarations

- `HasFiniteLocalWeakParetoFronts`, `HasFiniteLocalWeakParetoFronts.image_eq_iUnion`,
  `GlobalEfficientInInterior`.
- `upperBasin`, `strictImproveRegion`, `dominatedBasin`, `disjoint_upperBasin_strictImproveRegion`,
  `upperBasin_union_strictImproveRegion`.
- `IsMultiobjectiveFilledFunction`, `IsFrontSeparation`, `IsFrontSeparation.lt_sub_of_lt`.
- `filledTransform`, `filledTransformDeriv`, `hasDerivAt_filledTransform`,
  `contDiff_one_filledTransform`.
- `filledFunc`, `contDiff_one_filledFunc_component`, `hasGradientAt_filledFunc_component`,
  `gradient_filledFunc_component`, `inner_gradient_filledFunc_component`.
- `filledFunc_satisfies_F1_of_isLocallyWeaklyEfficient`, `filledFunc_satisfies_F1`,
  `filledFunc_global_weaklyEfficient_of_isWeaklyEfficient`,
  `filledFunc_global_efficient_of_isWeaklyEfficient`.

## Source correspondence

Anchored to `3rd_paper_OMAS.tex`, Section 3 (`\label{OMFFM}`,
lines 272–538):

- Lines 275–285 (`\label{assumption_lpf}`): `HasFiniteLocalWeakParetoFronts`,
  `HasFiniteLocalWeakParetoFronts.image_eq_iUnion`.
- Lines 287–291 (`\label{assumption4}`): `GlobalEfficientInInterior`.
- Lines 317–329 (`\label{def_moff}`): `upperBasin`, `strictImproveRegion`,
  `IsMultiobjectiveFilledFunction`.
- Lines 330–342 (`\label{eq2.2}`): `IsFrontSeparation`, `IsFrontSeparation.lt_sub_of_lt`.
- Lines 375–383 (`\label{eq_sub}`): `filledTransform`, `filledTransformDeriv`,
  `hasDerivAt_filledTransform`, `contDiff_one_filledTransform`.
- Lines 385–396 (`\label{eq_filled}`): `filledFunc`, `contDiff_one_filledFunc_component`,
  `hasGradientAt_filledFunc_component`, `gradient_filledFunc_component`.
- Lines 512–531 (`\label{theorem_f1}`): `filledFunc_satisfies_F1_of_isLocallyWeaklyEfficient`,
  `filledFunc_satisfies_F1`, `filledFunc_lt_zero_of_ge`.
- Lines 534–538 (Remark 3.2): `filledFunc_global_weaklyEfficient_of_isWeaklyEfficient`,
  `filledFunc_global_efficient_of_isWeaklyEfficient`.
-/

public section

namespace Papers.arxiv_2603_29338

open Filter Function Multiobjective Topology
open scoped RealInnerProductSpace

/-! ### Standing assumptions and basin regions -/

section AssumptionsAndBasins

/-- Standing finite-front assumption: all local weak efficient solutions of `(Ω, Φ)` decompose as a
finite union of pairwise disjoint subsets `P : Fin K → Set U` contained in `Ω`. -/
def HasFiniteLocalWeakParetoFronts {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (K : ℕ) (P : Fin K → Set U) : Prop :=
  (∀ k, P k ⊆ Ω) ∧ Pairwise (Disjoint on P) ∧
    {y | IsLocallyWeaklyEfficient Ω Φ y} = ⋃ k, P k

/-- Definitional equality for `HasFiniteLocalWeakParetoFronts`. -/
theorem hasFiniteLocalWeakParetoFronts_def {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (K : ℕ) (P : Fin K → Set U) :
    HasFiniteLocalWeakParetoFronts Ω Φ K P =
      ((∀ k, P k ⊆ Ω) ∧ Pairwise (Disjoint on P) ∧
        {y | IsLocallyWeaklyEfficient Ω Φ y} = ⋃ k, P k) := by
  rfl

/-- Logical characterization of `HasFiniteLocalWeakParetoFronts`. -/
@[simp, grind =]
theorem hasFiniteLocalWeakParetoFronts_iff {U : Type*} [TopologicalSpace U] {m : ℕ} {Ω : Set U}
    {Φ : U → Fin m → ℝ} {K : ℕ} {P : Fin K → Set U} :
    HasFiniteLocalWeakParetoFronts Ω Φ K P ↔
      (∀ k, P k ⊆ Ω) ∧ Pairwise (Disjoint on P) ∧
        {y | IsLocallyWeaklyEfficient Ω Φ y} = ⋃ k, P k := by
  rfl

/-- Image decomposition of the local weak Pareto front under `HasFiniteLocalWeakParetoFronts`. -/
theorem HasFiniteLocalWeakParetoFronts.image_eq_iUnion {U : Type*} [TopologicalSpace U] {m : ℕ}
    {Ω : Set U} {Φ : U → Fin m → ℝ} {K : ℕ} {P : Fin K → Set U}
    (hP : HasFiniteLocalWeakParetoFronts Ω Φ K P) :
    Φ '' {y | IsLocallyWeaklyEfficient Ω Φ y} = ⋃ k, Φ '' P k := by
  rw [hP.2.2, Set.image_iUnion]

/-- Every local weak efficient solution belongs to a unique front `P k` under
`HasFiniteLocalWeakParetoFronts`. -/
theorem HasFiniteLocalWeakParetoFronts.existsUnique_front {U : Type*} [TopologicalSpace U] {m : ℕ}
    {Ω : Set U} {Φ : U → Fin m → ℝ} {K : ℕ} {P : Fin K → Set U}
    (hP : HasFiniteLocalWeakParetoFronts Ω Φ K P) {y : U}
    (hy : IsLocallyWeaklyEfficient Ω Φ y) : ∃! k : Fin K, y ∈ P k := by
  have hmem : y ∈ ⋃ k, P k := hP.2.2 ▸ hy
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hP.2.1 hne) hj hk

/-- Standing interior-efficiency assumption: every global efficient solution of `(Ω, Φ)` lies in
`interior Ω`. -/
def GlobalEfficientInInterior {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) : Prop :=
  paretoSet Ω Φ ⊆ interior Ω

/-- Definitional equality for `GlobalEfficientInInterior`. -/
theorem globalEfficientInInterior_def {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) :
    GlobalEfficientInInterior Ω Φ = (paretoSet Ω Φ ⊆ interior Ω) := by
  rfl

/-- Logical characterization of `GlobalEfficientInInterior`. -/
@[simp, grind =]
theorem globalEfficientInInterior_iff {U : Type*} [TopologicalSpace U] {m : ℕ} {Ω : Set U}
    {Φ : U → Fin m → ℝ} :
    GlobalEfficientInInterior Ω Φ ↔ paretoSet Ω Φ ⊆ interior Ω := by
  rfl

/-- Interior membership of any global efficient solution under `GlobalEfficientInInterior`. -/
theorem GlobalEfficientInInterior.mem_interior {U : Type*} [TopologicalSpace U] {m : ℕ} {Ω : Set U}
    {Φ : U → Fin m → ℝ} (h : GlobalEfficientInInterior Ω Φ) {y : U} (hy : IsEfficient Ω Φ y) :
    y ∈ interior Ω := by
  exact h (mem_paretoSet_iff.mpr hy)

/-- The non-improving interior region
`U₁ = {y ∈ interior Ω | y ≠ yStar ∧ ∃ j, Φ yStar j ≤ Φ y j}` around `yStar`. -/
def upperBasin {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U) (Φ : U → Fin m → ℝ)
    (yStar : U) : Set U :=
  {y ∈ interior Ω | y ≠ yStar ∧ ∃ j, Φ yStar j ≤ Φ y j}

/-- Definitional equality for `upperBasin`. -/
theorem upperBasin_def {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U) (Φ : U → Fin m → ℝ)
    (yStar : U) :
    upperBasin Ω Φ yStar = {y ∈ interior Ω | y ≠ yStar ∧ ∃ j, Φ yStar j ≤ Φ y j} := by
  rfl

/-- Membership characterization for `upperBasin`. -/
@[simp, grind =]
theorem mem_upperBasin_iff {U : Type*} [TopologicalSpace U] {m : ℕ} {Ω : Set U} {Φ : U → Fin m → ℝ}
    {yStar y : U} :
    y ∈ upperBasin Ω Φ yStar ↔ y ∈ interior Ω ∧ y ≠ yStar ∧ ∃ j, Φ yStar j ≤ Φ y j := by
  rfl

/-- `upperBasin Ω Φ yStar` is contained in `interior Ω`. -/
theorem upperBasin_subset_interior {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (yStar : U) :
    upperBasin Ω Φ yStar ⊆ interior Ω := by
  exact fun _ hy ↦ hy.1

/-- `upperBasin Ω Φ yStar` is contained in `Ω`. -/
theorem upperBasin_subset {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U) (Φ : U → Fin m → ℝ)
    (yStar : U) :
    upperBasin Ω Φ yStar ⊆ Ω :=
  (upperBasin_subset_interior Ω Φ yStar).trans interior_subset

/-- The strictly improving interior region
`U₂ = {y ∈ interior Ω | ∀ j, Φ y j < Φ yStar j}` relative to `yStar`. -/
def strictImproveRegion {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U) (Φ : U → Fin m → ℝ)
    (yStar : U) : Set U :=
  {y ∈ interior Ω | ∀ j, Φ y j < Φ yStar j}

/-- Definitional equality for `strictImproveRegion`. -/
theorem strictImproveRegion_def {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (yStar : U) :
    strictImproveRegion Ω Φ yStar = {y ∈ interior Ω | ∀ j, Φ y j < Φ yStar j} := by
  rfl

/-- Membership characterization for `strictImproveRegion`. -/
@[simp, grind =]
theorem mem_strictImproveRegion_iff {U : Type*} [TopologicalSpace U] {m : ℕ} {Ω : Set U}
    {Φ : U → Fin m → ℝ} {yStar y : U} :
    y ∈ strictImproveRegion Ω Φ yStar ↔ y ∈ interior Ω ∧ ∀ j, Φ y j < Φ yStar j := by
  rfl

/-- `strictImproveRegion Ω Φ yStar` is contained in `interior Ω`. -/
theorem strictImproveRegion_subset_interior {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (yStar : U) :
    strictImproveRegion Ω Φ yStar ⊆ interior Ω := by
  exact fun _ hy ↦ hy.1

/-- `strictImproveRegion Ω Φ yStar` is contained in `Ω`. -/
theorem strictImproveRegion_subset {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (yStar : U) :
    strictImproveRegion Ω Φ yStar ⊆ Ω :=
  (strictImproveRegion_subset_interior Ω Φ yStar).trans interior_subset

/-- For `0 < m`, `yStar` does not belong to `strictImproveRegion Ω Φ yStar`. -/
theorem not_mem_strictImproveRegion_self {U : Type*} [TopologicalSpace U] {m : ℕ} (hm : 0 < m)
    (Ω : Set U) (Φ : U → Fin m → ℝ) (yStar : U) :
    yStar ∉ strictImproveRegion Ω Φ yStar := by
  exact fun h ↦ lt_irrefl _ (h.2 ⟨0, hm⟩)

/-- `upperBasin Ω Φ yStar` and `strictImproveRegion Ω Φ yStar` are disjoint. -/
theorem disjoint_upperBasin_strictImproveRegion {U : Type*} [TopologicalSpace U] {m : ℕ}
    (Ω : Set U) (Φ : U → Fin m → ℝ) (yStar : U) :
    Disjoint (upperBasin Ω Φ yStar) (strictImproveRegion Ω Φ yStar) := by
  refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
  obtain ⟨_, _, j, hj⟩ := hy1
  exact not_lt_of_ge hj (hy2.2 j)

/-- For `0 < m`, `upperBasin` and `strictImproveRegion` partition `interior Ω \ {yStar}`. -/
theorem upperBasin_union_strictImproveRegion {U : Type*} [TopologicalSpace U] {m : ℕ} (hm : 0 < m)
    (Ω : Set U) (Φ : U → Fin m → ℝ) (yStar : U) :
    upperBasin Ω Φ yStar ∪ strictImproveRegion Ω Φ yStar = interior Ω \ {yStar} := by
  ext y
  constructor
  · rintro (⟨hyInt, hne, _⟩ | ⟨hyInt, hlt⟩)
    · exact ⟨hyInt, hne⟩
    · refine ⟨hyInt, fun heq ↦ ?_⟩
      subst heq
      exact lt_irrefl _ (hlt ⟨0, hm⟩)
  · rintro ⟨hyInt, hne⟩
    by_cases h : ∀ j, Φ y j < Φ yStar j
    · exact Or.inr ⟨hyInt, h⟩
    · push Not at h
      exact Or.inl ⟨hyInt, hne, h⟩

/-- The all-non-improving interior region
`U₁⁺ = {y ∈ interior Ω | y ≠ yStar ∧ ∀ j, Φ yStar j ≤ Φ y j}` where no objective improves upon
`yStar`. -/
def dominatedBasin {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U) (Φ : U → Fin m → ℝ)
    (yStar : U) : Set U :=
  {y ∈ interior Ω | y ≠ yStar ∧ ∀ j, Φ yStar j ≤ Φ y j}

/-- Definitional equality for `dominatedBasin`. -/
theorem dominatedBasin_def {U : Type*} [TopologicalSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (yStar : U) :
    dominatedBasin Ω Φ yStar = {y ∈ interior Ω | y ≠ yStar ∧ ∀ j, Φ yStar j ≤ Φ y j} := by
  rfl

/-- Membership characterization for `dominatedBasin`. -/
@[simp, grind =]
theorem mem_dominatedBasin_iff {U : Type*} [TopologicalSpace U] {m : ℕ} {Ω : Set U}
    {Φ : U → Fin m → ℝ} {yStar y : U} :
    y ∈ dominatedBasin Ω Φ yStar ↔ y ∈ interior Ω ∧ y ≠ yStar ∧ ∀ j, Φ yStar j ≤ Φ y j := by
  rfl

/-- For `0 < m`, `dominatedBasin Ω Φ yStar` is contained in `upperBasin Ω Φ yStar`. -/
theorem dominatedBasin_subset_upperBasin {U : Type*} [TopologicalSpace U] {m : ℕ} (hm : 0 < m)
    (Ω : Set U) (Φ : U → Fin m → ℝ) (yStar : U) :
    dominatedBasin Ω Φ yStar ⊆ upperBasin Ω Φ yStar := by
  exact fun _ ⟨hyInt, hne, hall⟩ ↦ ⟨hyInt, hne, ⟨0, hm⟩, hall ⟨0, hm⟩⟩

end AssumptionsAndBasins

/-! ### Multi-objective filled function definition and front separation -/

section DefinitionAndSeparation

/-- `F` is a multi-objective filled function of `Φ` at `yStar ∈ P a` over `Ω` with respect to the
local weak Pareto front decomposition `P : Fin K → Set E` if it satisfies conditions (F1)–(F3):
1. `yStar` is locally weakly efficient for `-F` over `Ω`;
2. `F` has no interior Pareto-critical points in `upperBasin Ω Φ yStar`;
3. near every `yStar2 ∈ P b ∩ strictImproveRegion Ω Φ yStar` on another front `b ≠ a`, there is an
   open ball `Metric.ball yStar2 ε ⊆ Ω` on which `Φ` strictly improves on `Φ yStar` and inside
   which `F` admits a local weak efficient solution. -/
def IsMultiobjectiveFilledFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m K : ℕ}
    (Ω : Set E) (Φ : E → Fin m → ℝ) (P : Fin K → Set E) (a : Fin K) (yStar : E)
    (F : E → Fin m → ℝ) : Prop :=
  IsLocallyWeaklyEfficient Ω (fun y j ↦ -F y j) yStar ∧
    (∀ y ∈ upperBasin Ω Φ yStar, ¬ IsInteriorCriticalPoint Ω F y) ∧
    ∀ b : Fin K, b ≠ a → ∀ yStar2 ∈ P b ∩ strictImproveRegion Ω Φ yStar,
      ∃ ε > 0, Metric.ball yStar2 ε ⊆ Ω ∧
        (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j) ∧
        ∃ y' ∈ Metric.ball yStar2 ε, IsLocallyWeaklyEfficient Ω F y'

/-- Definitional equality for `IsMultiobjectiveFilledFunction`. -/
theorem isMultiobjectiveFilledFunction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m K : ℕ} (Ω : Set E) (Φ : E → Fin m → ℝ) (P : Fin K → Set E) (a : Fin K) (yStar : E)
    (F : E → Fin m → ℝ) :
    IsMultiobjectiveFilledFunction Ω Φ P a yStar F =
      (IsLocallyWeaklyEfficient Ω (fun y j ↦ -F y j) yStar ∧
        (∀ y ∈ upperBasin Ω Φ yStar, ¬ IsInteriorCriticalPoint Ω F y) ∧
        ∀ b : Fin K, b ≠ a → ∀ yStar2 ∈ P b ∩ strictImproveRegion Ω Φ yStar,
          ∃ ε > 0, Metric.ball yStar2 ε ⊆ Ω ∧
            (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j) ∧
            ∃ y' ∈ Metric.ball yStar2 ε, IsLocallyWeaklyEfficient Ω F y') := by
  rfl

/-- Logical characterization of `IsMultiobjectiveFilledFunction`. -/
@[simp, grind =]
theorem isMultiobjectiveFilledFunction_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m K : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {P : Fin K → Set E} {a : Fin K} {yStar : E}
    {F : E → Fin m → ℝ} :
    IsMultiobjectiveFilledFunction Ω Φ P a yStar F ↔
      IsLocallyWeaklyEfficient Ω (fun y j ↦ -F y j) yStar ∧
        (∀ y ∈ upperBasin Ω Φ yStar, ¬ IsInteriorCriticalPoint Ω F y) ∧
        ∀ b : Fin K, b ≠ a → ∀ yStar2 ∈ P b ∩ strictImproveRegion Ω Φ yStar,
          ∃ ε > 0, Metric.ball yStar2 ε ⊆ Ω ∧
            (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j) ∧
            ∃ y' ∈ Metric.ball yStar2 ε, IsLocallyWeaklyEfficient Ω F y' := by
  rfl

/-- Condition (F1) projection of `IsMultiobjectiveFilledFunction`. -/
theorem IsMultiobjectiveFilledFunction.cond_F1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m K : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {P : Fin K → Set E} {a : Fin K} {yStar : E}
    {F : E → Fin m → ℝ} (h : IsMultiobjectiveFilledFunction Ω Φ P a yStar F) :
    IsLocallyWeaklyEfficient Ω (fun y j ↦ -F y j) yStar := by
  exact h.1

/-- Condition (F2) projection of `IsMultiobjectiveFilledFunction`. -/
theorem IsMultiobjectiveFilledFunction.cond_F2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m K : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {P : Fin K → Set E} {a : Fin K} {yStar : E}
    {F : E → Fin m → ℝ} (h : IsMultiobjectiveFilledFunction Ω Φ P a yStar F) :
    ∀ y ∈ upperBasin Ω Φ yStar, ¬ IsInteriorCriticalPoint Ω F y := by
  exact h.2.1

/-- Condition (F3) projection of `IsMultiobjectiveFilledFunction`. -/
theorem IsMultiobjectiveFilledFunction.cond_F3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m K : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {P : Fin K → Set E} {a : Fin K} {yStar : E}
    {F : E → Fin m → ℝ} (h : IsMultiobjectiveFilledFunction Ω Φ P a yStar F) :
    ∀ b : Fin K, b ≠ a → ∀ yStar2 ∈ P b ∩ strictImproveRegion Ω Φ yStar,
      ∃ ε > 0, Metric.ball yStar2 ε ⊆ Ω ∧
        (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j) ∧
        ∃ y' ∈ Metric.ball yStar2 ε, IsLocallyWeaklyEfficient Ω F y' := by
  exact h.2.2

/-- A positive threshold `τ > 0` separates distinct local weak Pareto fronts `P : Fin K → Set U`
coordinatewise under `Φ` if `τ < |Φ y₁ j - Φ y₂ j|` for all `a ≠ b`, `y₁ ∈ P a`, `y₂ ∈ P b`,
and `j : Fin m`. -/
def IsFrontSeparation {U : Type*} {m K : ℕ} (Φ : U → Fin m → ℝ) (P : Fin K → Set U) (τ : ℝ) :
    Prop :=
  0 < τ ∧ ∀ a b : Fin K, a ≠ b → ∀ y₁ ∈ P a, ∀ y₂ ∈ P b, ∀ j, τ < |Φ y₁ j - Φ y₂ j|

/-- Definitional equality for `IsFrontSeparation`. -/
theorem isFrontSeparation_def {U : Type*} {m K : ℕ} (Φ : U → Fin m → ℝ) (P : Fin K → Set U)
    (τ : ℝ) :
    IsFrontSeparation Φ P τ =
      (0 < τ ∧ ∀ a b : Fin K, a ≠ b → ∀ y₁ ∈ P a, ∀ y₂ ∈ P b, ∀ j, τ < |Φ y₁ j - Φ y₂ j|) := by
  rfl

/-- Logical characterization of `IsFrontSeparation`. -/
@[simp, grind =]
theorem isFrontSeparation_iff {U : Type*} {m K : ℕ} {Φ : U → Fin m → ℝ} {P : Fin K → Set U}
    {τ : ℝ} :
    IsFrontSeparation Φ P τ ↔
      0 < τ ∧ ∀ a b : Fin K, a ≠ b → ∀ y₁ ∈ P a, ∀ y₂ ∈ P b, ∀ j, τ < |Φ y₁ j - Φ y₂ j| := by
  rfl

/-- Under front separation `IsFrontSeparation Φ P τ`, any strict coordinate decrease
`Φ y₂ j < Φ y₁ j` between points on distinct fronts `P a` and `P b` upgrades automatically to
`Φ y₂ j < Φ y₁ j - τ`. -/
theorem IsFrontSeparation.lt_sub_of_lt {U : Type*} {m K : ℕ} {Φ : U → Fin m → ℝ}
    {P : Fin K → Set U} {τ : ℝ} (hτ : IsFrontSeparation Φ P τ) {a b : Fin K} (hab : a ≠ b)
    {y₁ y₂ : U} (hy₁ : y₁ ∈ P a) (hy₂ : y₂ ∈ P b) {j : Fin m} (hlt : Φ y₂ j < Φ y₁ j) :
    Φ y₂ j < Φ y₁ j - τ := by
  have hsep := hτ.2 a b hab y₁ hy₁ y₂ hy₂ j
  rw [abs_of_pos (sub_pos.mpr hlt)] at hsep
  linarith

end DefinitionAndSeparation

/-! ### Scalar transform `φ_ν` and its `C^1` regularity -/

section ScalarTransform

/-- Piecewise scalar transform `φ_ν(t) = -ν t^3` for `t ≥ 0` and `-(1 / ν) t^2` for `t < 0`. -/
noncomputable def filledTransform (ν t : ℝ) : ℝ :=
  if 0 ≤ t then -ν * t ^ 3 else -(1 / ν) * t ^ 2

/-- Derivative `φ_ν'(t) = -3 ν t^2` for `t ≥ 0` and `-(2 / ν) t` for `t < 0`. -/
noncomputable def filledTransformDeriv (ν t : ℝ) : ℝ :=
  if 0 ≤ t then -3 * ν * t ^ 2 else -(2 / ν) * t

/-- Definitional equality for `filledTransform`. -/
theorem filledTransform_def (ν t : ℝ) :
    filledTransform ν t = if 0 ≤ t then -ν * t ^ 3 else -(1 / ν) * t ^ 2 := by
  rfl

/-- Definitional equality for `filledTransformDeriv`. -/
theorem filledTransformDeriv_def (ν t : ℝ) :
    filledTransformDeriv ν t = if 0 ≤ t then -3 * ν * t ^ 2 else -(2 / ν) * t := by
  rfl

/-- Value of `filledTransform` for `0 ≤ t`. -/
theorem filledTransform_of_nonneg (ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    filledTransform ν t = -ν * t ^ 3 := by
  simp [filledTransform_def, ht]

/-- Value of `filledTransform` for `t < 0`. -/
theorem filledTransform_of_neg (ν : ℝ) {t : ℝ} (ht : t < 0) :
    filledTransform ν t = -(1 / ν) * t ^ 2 := by
  simp [filledTransform_def, not_le.mpr ht]

/-- `filledTransform ν 0 = 0`. -/
@[simp]
theorem filledTransform_zero (ν : ℝ) : filledTransform ν 0 = 0 := by
  simp [filledTransform_def]

/-- Value of `filledTransformDeriv` for `0 ≤ t`. -/
theorem filledTransformDeriv_of_nonneg (ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    filledTransformDeriv ν t = -3 * ν * t ^ 2 := by
  simp [filledTransformDeriv_def, ht]

/-- Value of `filledTransformDeriv` for `t < 0`. -/
theorem filledTransformDeriv_of_neg (ν : ℝ) {t : ℝ} (ht : t < 0) :
    filledTransformDeriv ν t = -(2 / ν) * t := by
  simp [filledTransformDeriv_def, not_le.mpr ht]

/-- `filledTransformDeriv ν 0 = 0`. -/
@[simp]
theorem filledTransformDeriv_zero (ν : ℝ) : filledTransformDeriv ν 0 = 0 := by
  simp [filledTransformDeriv_def]

/-- For `0 < ν`, `filledTransform ν t ≤ 0` for all `t : ℝ`. -/
theorem filledTransform_nonpos {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    filledTransform ν t ≤ 0 := by
  by_cases ht : 0 ≤ t
  · rw [filledTransform_of_nonneg ν ht]
    have hpow : 0 ≤ t ^ 3 := pow_nonneg ht 3
    nlinarith
  · push Not at ht
    rw [filledTransform_of_neg ν ht]
    have hinv : 0 < 1 / ν := one_div_pos.mpr hν
    nlinarith [sq_nonneg t]

/-- `filledTransform ν` has derivative `filledTransformDeriv ν t` at every real `t`. -/
theorem hasDerivAt_filledTransform (ν t : ℝ) :
    HasDerivAt (filledTransform ν) (filledTransformDeriv ν t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : filledTransform ν =ᶠ[𝓝 t] fun x : ℝ ↦ -(1 / ν) * x ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact filledTransform_of_neg ν hx
    have hd : HasDerivAt (fun x : ℝ ↦ -(1 / ν) * x ^ 2) (-(2 / ν) * t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      convert h1.const_mul (-(1 / ν)) using 1
      ring
    rw [filledTransformDeriv_of_neg ν ht]
    exact hd.congr_of_eventuallyEq hEq
  · rw [filledTransformDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : ∀ᶠ s : ℝ in 𝓝[≠] 0,
        ‖s⁻¹ • (filledTransform ν (0 + s) - filledTransform ν 0)‖ ≤
          (|ν| + |1 / ν|) * |s| := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with s hs hs0
      have hs0 : s ≠ 0 := hs0
      have habs : |s| ≤ 1 := by
        rw [abs_le]
        exact ⟨hs.1.le, hs.2.le⟩
      simp only [zero_add, filledTransform_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      by_cases hpos : 0 ≤ s
      · rw [filledTransform_of_nonneg ν hpos]
        have hcalc : s⁻¹ * (-ν * s ^ 3) = -ν * s ^ 2 := by
          field_simp [hs0]
        rw [hcalc, abs_mul, abs_neg, abs_pow]
        have hsq : |s| ^ 2 ≤ |s| := by nlinarith [abs_nonneg s]
        nlinarith [abs_nonneg ν, abs_nonneg (1 / ν), abs_nonneg s]
      · push Not at hpos
        rw [filledTransform_of_neg ν hpos]
        have hcalc : s⁻¹ * (-(1 / ν) * s ^ 2) = -(1 / ν) * s := by
          field_simp [hs0]
        rw [hcalc, abs_mul, abs_neg]
        nlinarith [abs_nonneg ν, abs_nonneg (1 / ν), abs_nonneg s]
    have hlim : Tendsto (fun s : ℝ ↦ (|ν| + |1 / ν|) * |s|) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ (|ν| + |1 / ν|) * |s|) (𝓝 0) (𝓝 ((|ν| + |1 / ν|) * |0|)) :=
        (continuous_const.mul continuous_abs).continuousAt.tendsto
      simp only [abs_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' hnorm hlim
  · have hEq : filledTransform ν =ᶠ[𝓝 t] fun x : ℝ ↦ -ν * x ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact filledTransform_of_nonneg ν hx.le
    have hd : HasDerivAt (fun x : ℝ ↦ -ν * x ^ 3) (-3 * ν * t ^ 2) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3) ((3 : ℝ) * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
      convert h1.const_mul (-ν) using 1
      ring
    rw [filledTransformDeriv_of_nonneg ν ht.le]
    exact hd.congr_of_eventuallyEq hEq

/-- Explicit derivative of `filledTransform ν`. -/
theorem deriv_filledTransform (ν t : ℝ) :
    deriv (filledTransform ν) t = filledTransformDeriv ν t :=
  (hasDerivAt_filledTransform ν t).deriv

/-- `filledTransformDeriv ν` is continuous on `ℝ`. -/
theorem continuous_filledTransformDeriv (ν : ℝ) : Continuous (filledTransformDeriv ν) := by
  have hdef : filledTransformDeriv ν =
      fun t ↦ if t ∈ Set.Ici (0 : ℝ) then -3 * ν * t ^ 2 else -(2 / ν) * t := by
    ext t
    simp [filledTransformDeriv_def]
  rw [hdef]
  refine Continuous.if ?_ (by fun_prop) (by fun_prop)
  intro t ht
  have ht0 : t = 0 := by
    have hmem : t ∈ frontier (Set.Ici (0 : ℝ)) := ht
    simpa [frontier_Ici] using hmem
  subst ht0
  ring

/-- `filledTransform ν` is continuously differentiable (`C^1`) on `ℝ`. -/
theorem contDiff_one_filledTransform (ν : ℝ) : ContDiff ℝ 1 (filledTransform ν) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_filledTransform ν t).differentiableAt, ?_⟩
  have hfun : deriv (filledTransform ν) = filledTransformDeriv ν :=
    funext (deriv_filledTransform ν)
  rw [hfun]
  exact continuous_filledTransformDeriv ν

/-- `filledTransform ν` is continuous on `ℝ`. -/
theorem continuous_filledTransform (ν : ℝ) : Continuous (filledTransform ν) :=
  (contDiff_one_filledTransform ν).continuous

end ScalarTransform

/-! ### One-parameter multi-objective filled function `F_{y^†, μ}` -/

section FilledFunc

/-- One-parameter multi-objective filled function at `yStar` with parameter `μ`:
`filledFunc Φ yStar μ y j = -‖y - yStar‖^2 + filledTransform μ (Φ y j - Φ yStar j)`. -/
noncomputable def filledFunc {E : Type*} [NormedAddCommGroup E] {m : ℕ} (Φ : E → Fin m → ℝ)
    (yStar : E) (μ : ℝ) (y : E) (j : Fin m) : ℝ :=
  -‖y - yStar‖ ^ 2 + filledTransform μ (Φ y j - Φ yStar j)

/-- Definitional equality for `filledFunc`. -/
theorem filledFunc_def {E : Type*} [NormedAddCommGroup E] {m : ℕ} (Φ : E → Fin m → ℝ) (yStar : E)
    (μ : ℝ) :
    filledFunc Φ yStar μ =
      fun y j ↦ -‖y - yStar‖ ^ 2 + filledTransform μ (Φ y j - Φ yStar j) := by
  rfl

/-- Pointwise evaluation formula for `filledFunc`. -/
theorem filledFunc_apply {E : Type*} [NormedAddCommGroup E] {m : ℕ} (Φ : E → Fin m → ℝ)
    (yStar : E) (μ : ℝ) (y : E) (j : Fin m) :
    filledFunc Φ yStar μ y j = -‖y - yStar‖ ^ 2 + filledTransform μ (Φ y j - Φ yStar j) := by
  rfl

/-- At the base point `yStar`, every component of `filledFunc` vanishes. -/
@[simp]
theorem filledFunc_self {E : Type*} [NormedAddCommGroup E] {m : ℕ} (Φ : E → Fin m → ℝ) (yStar : E)
    (μ : ℝ) (j : Fin m) :
    filledFunc Φ yStar μ yStar j = 0 := by
  simp [filledFunc_apply]

/-- Evaluation of `filledFunc` when `Φ yStar j ≤ Φ y j`. -/
theorem filledFunc_eq_of_ge {E : Type*} [NormedAddCommGroup E] {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar y : E} {μ : ℝ} {j : Fin m} (h : Φ yStar j ≤ Φ y j) :
    filledFunc Φ yStar μ y j = -‖y - yStar‖ ^ 2 - μ * (Φ y j - Φ yStar j) ^ 3 := by
  rw [filledFunc_apply, filledTransform_of_nonneg μ (sub_nonneg.mpr h)]
  ring

/-- Evaluation of `filledFunc` when `Φ y j = Φ yStar j`. -/
theorem filledFunc_eq_of_eq {E : Type*} [NormedAddCommGroup E] {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar y : E} {μ : ℝ} {j : Fin m} (h : Φ y j = Φ yStar j) :
    filledFunc Φ yStar μ y j = -‖y - yStar‖ ^ 2 := by
  rw [filledFunc_apply, h, sub_self, filledTransform_zero, add_zero]

/-- Evaluation of `filledFunc` when `Φ y j < Φ yStar j`. -/
theorem filledFunc_eq_of_lt {E : Type*} [NormedAddCommGroup E] {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar y : E} {μ : ℝ} {j : Fin m} (h : Φ y j < Φ yStar j) :
    filledFunc Φ yStar μ y j = -‖y - yStar‖ ^ 2 - (1 / μ) * (Φ y j - Φ yStar j) ^ 2 := by
  rw [filledFunc_apply, filledTransform_of_neg μ (sub_neg.mpr h)]
  ring

/-- If `0 < μ`, `y ≠ yStar`, and `Φ yStar j ≤ Φ y j`, then `filledFunc Φ yStar μ y j < 0`. -/
theorem filledFunc_lt_zero_of_ge {E : Type*} [NormedAddCommGroup E] {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar y : E} {μ : ℝ} {j : Fin m} (hμ : 0 < μ) (hne : y ≠ yStar) (h : Φ yStar j ≤ Φ y j) :
    filledFunc Φ yStar μ y j < 0 := by
  rw [filledFunc_eq_of_ge h]
  have hnorm : 0 < ‖y - yStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq : 0 < ‖y - yStar‖ ^ 2 := sq_pos_of_pos hnorm
  have hcube : 0 ≤ (Φ y j - Φ yStar j) ^ 3 := pow_nonneg (sub_nonneg.mpr h) 3
  nlinarith

/-- Continuity of each component of `filledFunc` when the corresponding component of `Φ` is
continuous. -/
theorem continuous_filledFunc_component {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    {Φ : E → Fin m → ℝ} {j : Fin m} (hΦ : Continuous (fun y ↦ Φ y j)) (yStar : E) (μ : ℝ) :
    Continuous (fun y ↦ filledFunc Φ yStar μ y j) := by
  have hfun : (fun y ↦ filledFunc Φ yStar μ y j) =
      fun y ↦ -‖y - yStar‖ ^ 2 + filledTransform μ (Φ y j - Φ yStar j) :=
    funext fun y ↦ filledFunc_apply Φ yStar μ y j
  rw [hfun]
  exact (((continuous_id.sub continuous_const).norm.pow 2).neg).add
    ((continuous_filledTransform μ).comp (hΦ.sub continuous_const))

/-- Each component of `filledFunc` is continuously differentiable (`C^1`) on any real inner product
space whenever the corresponding objective component `y ↦ Φ y j` is `C^1`. -/
theorem contDiff_one_filledFunc_component {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {Φ : E → Fin m → ℝ} {j : Fin m}
    (hΦ : ContDiff ℝ 1 (fun y ↦ Φ y j)) (yStar : E) (μ : ℝ) :
    ContDiff ℝ 1 (fun y ↦ filledFunc Φ yStar μ y j) := by
  have hfun : (fun y ↦ filledFunc Φ yStar μ y j) =
      fun y ↦ -‖y - yStar‖ ^ 2 + filledTransform μ (Φ y j - Φ yStar j) :=
    funext fun y ↦ filledFunc_apply Φ yStar μ y j
  rw [hfun]
  have hnorm : ContDiff ℝ 1 (fun y : E ↦ -‖y - yStar‖ ^ 2) :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top).neg
  have hcomp : ContDiff ℝ 1 (fun y : E ↦ filledTransform μ (Φ y j - Φ yStar j)) :=
    (contDiff_one_filledTransform μ).comp (hΦ.sub contDiff_const)
  exact hnorm.add hcomp

/-- Gradient of `y ↦ -‖y - yStar‖^2` on a real Hilbert space. -/
private lemma hasGradientAt_neg_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (yStar y : E) :
    HasGradientAt (fun z : E ↦ -‖z - yStar‖ ^ 2) ((-2 : ℝ) • (y - yStar)) y := by
  have hfd : HasFDerivAt (fun z : E ↦ ‖z - yStar‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - yStar)) y := by
    simpa [two_smul] using ((hasFDerivAt_id y).sub_const yStar).norm_sq
  have hfd_neg : HasFDerivAt (fun z : E ↦ -‖z - yStar‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ (y - yStar)) y := by
    simpa [neg_smul] using hfd.fun_neg
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  have hdual : InnerProductSpace.toDual ℝ E ((-2 : ℝ) • (y - yStar)) =
      (-2 : ℝ) • innerSL ℝ (y - yStar) := by
    ext v
    simp
  rwa [hdual]

/-- Exact Fréchet gradient of `y ↦ filledFunc Φ yStar μ y j` at any point of differentiability of
`Φ · j` on a real Hilbert space. -/
theorem hasGradientAt_filledFunc_component {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {Φ : E → Fin m → ℝ} {yStar y : E}
    {μ : ℝ} {j : Fin m} (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) y) :
    HasGradientAt (fun z ↦ filledFunc Φ yStar μ z j)
      ((-2 : ℝ) • (y - yStar) +
        filledTransformDeriv μ (Φ y j - Φ yStar j) • gradient (fun z ↦ Φ z j) y) y := by
  have hfun : (fun z ↦ filledFunc Φ yStar μ z j) =
      fun z ↦ -‖z - yStar‖ ^ 2 + filledTransform μ (Φ z j - Φ yStar j) :=
    funext fun z ↦ filledFunc_apply Φ yStar μ z j
  rw [hfun]
  have h1 : HasFDerivAt (fun z : E ↦ -‖z - yStar‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((-2 : ℝ) • (y - yStar))) y :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_neg_norm_sq_sub yStar y)
  have hsub : HasFDerivAt (fun z ↦ Φ z j - Φ yStar j)
      (InnerProductSpace.toDual ℝ E (gradient (fun z ↦ Φ z j) y)) y := by
    simpa using (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).sub_const (Φ yStar j)
  have hcomp_fd : HasFDerivAt (fun z ↦ filledTransform μ (Φ z j - Φ yStar j))
      (filledTransformDeriv μ (Φ y j - Φ yStar j) •
        InnerProductSpace.toDual ℝ E (gradient (fun z ↦ Φ z j) y)) y := by
    simpa only [Function.comp_def] using
      (hasDerivAt_filledTransform μ (Φ y j - Φ yStar j)).comp_hasFDerivAt y hsub
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  simpa only [map_smul] using h1.fun_add hcomp_fd

/-- Closed-form gradient formula for `filledFunc Φ yStar μ · j`. -/
theorem gradient_filledFunc_component {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {Φ : E → Fin m → ℝ} {yStar y : E}
    {μ : ℝ} {j : Fin m} (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) y) :
    gradient (fun z ↦ filledFunc Φ yStar μ z j) y =
      (-2 : ℝ) • (y - yStar) +
        filledTransformDeriv μ (Φ y j - Φ yStar j) • gradient (fun z ↦ Φ z j) y :=
  (hasGradientAt_filledFunc_component hdiff).gradient

/-- Gradient of `filledFunc` in Case I (`Φ y j = Φ yStar j`). -/
theorem gradient_filledFunc_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {Φ : E → Fin m → ℝ} {yStar y : E} {μ : ℝ} {j : Fin m}
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) y) (heq : Φ y j = Φ yStar j) :
    gradient (fun z ↦ filledFunc Φ yStar μ z j) y = (-2 : ℝ) • (y - yStar) := by
  rw [gradient_filledFunc_component hdiff, heq, sub_self, filledTransformDeriv_zero, zero_smul,
    add_zero]

/-- Gradient of `filledFunc` in Case II (`Φ yStar j < Φ y j`). -/
theorem gradient_filledFunc_of_gt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {Φ : E → Fin m → ℝ} {yStar y : E} {μ : ℝ} {j : Fin m}
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) y) (hgt : Φ yStar j < Φ y j) :
    gradient (fun z ↦ filledFunc Φ yStar μ z j) y =
      (-2 : ℝ) • (y - yStar) +
        (-3 * μ * (Φ y j - Φ yStar j) ^ 2) • gradient (fun z ↦ Φ z j) y := by
  rw [gradient_filledFunc_component hdiff, filledTransformDeriv_of_nonneg μ (sub_nonneg.mpr hgt.le)]

/-- Gradient of `filledFunc` in Case III (`Φ y j < Φ yStar j`). -/
theorem gradient_filledFunc_of_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {Φ : E → Fin m → ℝ} {yStar y : E} {μ : ℝ} {j : Fin m}
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) y) (hlt : Φ y j < Φ yStar j) :
    gradient (fun z ↦ filledFunc Φ yStar μ z j) y =
      (-2 : ℝ) • (y - yStar) +
        (-(2 / μ) * (Φ y j - Φ yStar j)) • gradient (fun z ↦ Φ z j) y := by
  rw [gradient_filledFunc_component hdiff, filledTransformDeriv_of_neg μ (sub_neg.mpr hlt)]

/-- Directional derivative formula `⟪s, ∇ F_{j, yStar, μ}(y)⟫` on a real Hilbert space. -/
theorem inner_gradient_filledFunc_component {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {Φ : E → Fin m → ℝ} {yStar y s : E}
    {μ : ℝ} {j : Fin m} (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) y) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) y⟫ =
      -2 * ⟪s, y - yStar⟫ +
        filledTransformDeriv μ (Φ y j - Φ yStar j) * ⟪s, gradient (fun z ↦ Φ z j) y⟫ := by
  rw [gradient_filledFunc_component hdiff, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]

end FilledFunc

/-! ### Condition (F1): Theorem 3.2 and Remark 3.2 -/

section ConditionF1

/-- General form of condition (F1): if `yStar` is a local weak efficient solution of `(Ω, Φ)` and
`0 < μ`, then `yStar` is a local weak efficient solution of `-filledFunc Φ yStar μ` over `Ω`. -/
theorem filledFunc_satisfies_F1_of_isLocallyWeaklyEfficient {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {yStar : E} {μ : ℝ} (hμ : 0 < μ)
    (hloc : IsLocallyWeaklyEfficient Ω Φ yStar) :
    IsLocallyWeaklyEfficient Ω (fun y j ↦ -filledFunc Φ yStar μ y j) yStar := by
  obtain ⟨hyMem, r, hr, hball⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr ⟨hyMem, r, hr, ?_⟩
  refine isWeaklyEfficient_iff_exists_le.mpr
    ⟨⟨hyMem, Metric.mem_ball_self hr⟩, fun y hy ↦ ?_⟩
  obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 y hy
  refine ⟨j, ?_⟩
  by_cases heq : y = yStar
  · subst heq; exact le_rfl
  · have hlt := filledFunc_lt_zero_of_ge hμ heq hj
    simp only [filledFunc_self, neg_zero]
    linarith

/-- **Condition (F1) (interior formulation)**: if `yStar ∈ interior Ω` is a local weak efficient
solution of `(Ω, Φ)` and `0 < μ`, then there exists `ε > 0` with `Metric.ball yStar ε ⊆ Ω` such
that for every `y ∈ Metric.ball yStar ε` with `y ≠ yStar`, some component satisfies
`filledFunc Φ yStar μ y j < 0 = filledFunc Φ yStar μ yStar j`; in particular `yStar` is a local
weak efficient solution of `-filledFunc Φ yStar μ` over `Ω`. -/
theorem filledFunc_satisfies_F1 {E : Type*} [NormedAddCommGroup E] {m : ℕ} {Ω : Set E}
    {Φ : E → Fin m → ℝ} {yStar : E} {μ : ℝ} (hμ : 0 < μ) (hyInt : yStar ∈ interior Ω)
    (hloc : IsLocallyWeaklyEfficient Ω Φ yStar) :
    (∃ ε > 0, Metric.ball yStar ε ⊆ Ω ∧
      ∀ y ∈ Metric.ball yStar ε, y ≠ yStar →
        ∃ j, filledFunc Φ yStar μ y j < filledFunc Φ yStar μ yStar j) ∧
      IsLocallyWeaklyEfficient Ω (fun y j ↦ -filledFunc Φ yStar μ y j) yStar := by
  obtain ⟨hyMem, r₁, hr₁, hball₁⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyInt)
  refine ⟨⟨min r₁ r₂, lt_min hr₁ hr₂,
    (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hsub₂, fun y hy hne ↦ ?_⟩,
    filledFunc_satisfies_F1_of_isLocallyWeaklyEfficient hμ hloc⟩
  have hy_mem : y ∈ Ω ∩ Metric.ball yStar r₁ :=
    ⟨hsub₂ (Metric.ball_subset_ball (min_le_right r₁ r₂) hy),
      Metric.ball_subset_ball (min_le_left r₁ r₂) hy⟩
  obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball₁).2 y hy_mem
  exact ⟨j, by simpa only [filledFunc_self] using filledFunc_lt_zero_of_ge hμ hne hj⟩

/-- Global weak-efficiency counterpart of condition (F1): if `yStar` is a global weak efficient
solution of `(Ω, Φ)` and `0 < μ`, then every `y ∈ Ω \ {yStar}` has some component with
`filledFunc Φ yStar μ y j < 0`, so `yStar` is a global weak efficient solution of
`-filledFunc Φ yStar μ` over `Ω`. -/
theorem filledFunc_global_weaklyEfficient_of_isWeaklyEfficient {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {yStar : E} {μ : ℝ} (hμ : 0 < μ)
    (hweak : IsWeaklyEfficient Ω Φ yStar) :
    (∀ y ∈ Ω, y ≠ yStar → ∃ j, filledFunc Φ yStar μ y j < 0) ∧
      IsWeaklyEfficient Ω (fun y j ↦ -filledFunc Φ yStar μ y j) yStar := by
  have hstrict : ∀ y ∈ Ω, y ≠ yStar → ∃ j, filledFunc Φ yStar μ y j < 0 := fun y hy hne ↦ by
    obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hweak).2 y hy
    exact ⟨j, filledFunc_lt_zero_of_ge hμ hne hj⟩
  refine ⟨hstrict, isWeaklyEfficient_iff_exists_le.mpr ⟨hweak.mem, fun y hy ↦ ?_⟩⟩
  by_cases heq : y = yStar
  · subst heq
    obtain ⟨j, _⟩ := (isWeaklyEfficient_iff_exists_le.mp hweak).2 y hy
    exact ⟨j, le_rfl⟩
  · obtain ⟨j, hj⟩ := hstrict y hy heq
    refine ⟨j, ?_⟩
    simp only [filledFunc_self, neg_zero]
    linarith

/-- Stronger global efficiency property for condition (F1): if `yStar` is a global weak efficient
solution of `(Ω, Φ)` and `0 < μ`, then `yStar` is globally Pareto efficient for
`-filledFunc Φ yStar μ` over `Ω`. -/
theorem filledFunc_global_efficient_of_isWeaklyEfficient {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {yStar : E} {μ : ℝ} (hμ : 0 < μ)
    (hweak : IsWeaklyEfficient Ω Φ yStar) :
    IsEfficient Ω (fun y j ↦ -filledFunc Φ yStar μ y j) yStar := by
  refine isEfficient_iff_eq_of_le.mpr ⟨hweak.mem, fun y hy hle ↦ ?_⟩
  by_cases heq : y = yStar
  · subst heq; rfl
  · exfalso
    obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hweak).2 y hy
    have hlt := filledFunc_lt_zero_of_ge hμ heq hj
    have hlej : -filledFunc Φ yStar μ y j ≤ -filledFunc Φ yStar μ yStar j := hle j
    simp only [filledFunc_self, neg_zero] at hlej
    linarith

end ConditionF1

end Papers.arxiv_2603_29338
