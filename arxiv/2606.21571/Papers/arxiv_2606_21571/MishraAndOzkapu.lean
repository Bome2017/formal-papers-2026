module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 12", arXiv:2606.21571 (v1), https://arxiv.org/abs/2606.21571.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_21571.Preliminaries
public import PaperLib.Combinatorics.DigitalTopology.CycleRotation
public import PaperLib.Topology.BMetricSpace.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Critiques of Mishra et al. and Özkapu–Acar (Sections 3 and 4.1–4.2)

Formalization of Section 3 (`[MishraEtal]`, Figure `MishraEtalThm.png`) and Subsections 4.1–4.2
(`[OzEtal]`) of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital Topology, 12*,
`arXiv:2606.21571v1` (`main-06-19-26.tex`, lines 477–708), reusing
canonical `SimpleGraph.cycleGraph`, `SimpleGraph.cycleRotate`,
`SimpleGraph.Connected.metricSpace`, `BMetric.IsBMetric`, `BMetric.IsComplete`, and
`Combinatorics.Grid.intInterval`.

## Main declarations

- **Section 3 — `[MishraEtal]` assertion, denominator diagnostics, and Example 3.1**:
  - `Papers.«arxiv-2606.21571».mishraDenom`,
    `Papers.«arxiv-2606.21571».mishraSideSum`,
    `Papers.«arxiv-2606.21571».mishraContractionRhs`,
    `Papers.«arxiv-2606.21571».MishraEtalAssertion`,
    `Papers.«arxiv-2606.21571».MishraEtalDefinedAssertion`,
    `Papers.«arxiv-2606.21571».mishra_lhs_zero_and_ineq_holds`,
    `Papers.«arxiv-2606.21571».mishra_denom_and_sideSum_eq_zero_of_isCoincidencePt`.
  - `Papers.«arxiv-2606.21571».connected_cycleGraph_of_four_le`,
    `Papers.«arxiv-2606.21571».cycleRotate_one_surjective`,
    `Papers.«arxiv-2606.21571».cycleRotate_two_surjective`,
    `Papers.«arxiv-2606.21571».not_exists_isCoincidencePt_cycleRotate`,
    `Papers.«arxiv-2606.21571».cycleRotate_denom_pos`,
    `Papers.«arxiv-2606.21571».cycleRotate_sideSum_pos`,
    `Papers.«arxiv-2606.21571».not_mishraEtalDefinedAssertion`,
    `Papers.«arxiv-2606.21571».not_mishraEtalAssertion`,
    `Papers.«arxiv-2606.21571».unitSquareSet`,
    `Papers.«arxiv-2606.21571».connected_cuAdj_unitSquareSet`,
    `Papers.«arxiv-2606.21571».unitSquareIsoCycleGraphFour`.
- **Subsections 4.1–4.2 — Rational type contractions, `nonStdPos`, alternating orbits, and
  Example 1 (`[OzEtal]`)**:
  - `Papers.«arxiv-2606.21571».IsRationalTypeContraction`,
    `Papers.«arxiv-2606.21571».OzEtalAssertion4`,
    `Papers.«arxiv-2606.21571».nonStdEmbed`, `Papers.«arxiv-2606.21571».nonStdMetricSpace`,
    `Papers.«arxiv-2606.21571».nonStdMetricSpace_dist_eq_cases`,
    `Papers.«arxiv-2606.21571».tendsto_nonStdSeq_zero`,
    `Papers.«arxiv-2606.21571».nonStdPos`, `Papers.«arxiv-2606.21571».nonStdPosMetricSpace`,
    `Papers.«arxiv-2606.21571».not_completeSpace_nonStdPos`.
  - `Papers.«arxiv-2606.21571».IsAlternatingOrbit`,
    `Papers.«arxiv-2606.21571».rationalContractionRhs`,
    `Papers.«arxiv-2606.21571».rationalContractionRhs_alternatingOrbit_even_odd`,
    `Papers.«arxiv-2606.21571».dist_alternatingOrbit_odd_step_le`,
    `Papers.«arxiv-2606.21571».ozErratumInterval`, `Papers.«arxiv-2606.21571».ozErratumS`,
    `Papers.«arxiv-2606.21571».ozErratumT`,
    `Papers.«arxiv-2606.21571».connected_cuAdj_ozErratumInterval`,
    `Papers.«arxiv-2606.21571».isDigitalContinuous_ozErratumS`,
    `Papers.«arxiv-2606.21571».commute_ozErratumS_ozErratumT`,
    `Papers.«arxiv-2606.21571».isRationalTypeContraction_ozErratum`,
    `Papers.«arxiv-2606.21571».not_exists_commonFixedPt_ozErratum`,
    `Papers.«arxiv-2606.21571».not_oddStartBdd_ozErratum`.
  - `Papers.«arxiv-2606.21571».ozExampleS`, `Papers.«arxiv-2606.21571».ozExampleT`,
    `Papers.«arxiv-2606.21571».ozExampleS_zero_notMem_range_intCast`,
    `Papers.«arxiv-2606.21571».ozExampleT_zero_notMem_range_intCast`,
    `Papers.«arxiv-2606.21571».ozExampleT_one_notMem_range_intCast`.

## Source correspondence

- Section 3 (lines 477–557, `MishraEtalThm.png`, Example 3.1): `mishraDenom`,
  `mishraSideSum`, `mishraContractionRhs`, `MishraEtalAssertion`, `MishraEtalDefinedAssertion`,
  `mishra_lhs_zero_and_ineq_holds`, `mishra_denom_and_sideSum_eq_zero_of_isCoincidencePt`,
  `connected_cycleGraph_of_four_le`, `not_exists_isCoincidencePt_cycleRotate`,
  `cycleRotate_denom_pos`, `cycleRotate_sideSum_pos`, `not_mishraEtalDefinedAssertion`,
  `not_mishraEtalAssertion`, `unitSquareSet`, `connected_cuAdj_unitSquareSet`,
  `unitSquareIsoCycleGraphFour`.
- Subsection 4.1 (lines 563–697, `\label{rational}`, `\label{OzEtal4}`, `\label{nonStdMetric}`,
  `\label{nonStdRem}`, `\label{unsimplifiable}`, `\label{oddStartBdd}`):
  `IsRationalTypeContraction`, `OzEtalAssertion4`, `nonStdMetricSpace`, `tendsto_nonStdSeq_zero`,
  `not_completeSpace_nonStdPos`, `IsAlternatingOrbit`, `rationalContractionRhs`,
  `rationalContractionRhs_alternatingOrbit_even_odd`, `dist_alternatingOrbit_odd_step_le`,
  `ozErratumInterval`, `ozErratumS`, `ozErratumT`, `isRationalTypeContraction_ozErratum`,
  `not_oddStartBdd_ozErratum`.
- Subsection 4.2 (lines 699–707, Example 1 of `[OzEtal]`): `ozExampleS`, `ozExampleT`,
  `ozExampleS_zero_notMem_range_intCast`, `ozExampleT_zero_notMem_range_intCast`,
  `ozExampleT_one_notMem_range_intCast`.
-/

public section

namespace Papers.arxiv_2606_21571

open Finset Filter
open scoped Topology

/-! ### 1. Section 3: Critique of `[MishraEtal]` (`MishraEtalThm.png`) and Example 3.1 -/

section MishraCounterexample

/-- Denominator `b(g x, f y) + b(g y, f x)` appearing in inequality `(i)` of `MishraEtalThm.png`.
-/
@[expose] def mishraDenom {X Y : Type*} (b : X → X → ℝ) (f g : Y → X) (x y : Y) : ℝ :=
  b (g x) (f y) + b (g y) (f x)

theorem mishraDenom_def {X Y : Type*} (b : X → X → ℝ) (f g : Y → X) (x y : Y) :
    mishraDenom b f g x y = b (g x) (f y) + b (g y) (f x) := rfl

/-- Explicit nonzero sum `b(g x, f x) + b(g y, f y) + b(g y, f x)` stated alongside inequality
`(i)` in `MishraEtalThm.png`. -/
@[expose] def mishraSideSum {X Y : Type*} (b : X → X → ℝ) (f g : Y → X) (x y : Y) : ℝ :=
  b (g x) (f x) + b (g y) (f y) + b (g y) (f x)

theorem mishraSideSum_def {X Y : Type*} (b : X → X → ℝ) (f g : Y → X) (x y : Y) :
    mishraSideSum b f g x y = b (g x) (f x) + b (g y) (f y) + b (g y) (f x) := rfl

/-- Right-hand side of inequality `(i)` in `MishraEtalThm.png`. -/
@[expose] noncomputable def mishraContractionRhs {X Y : Type*} (b : X → X → ℝ) (f g : Y → X)
    (β μ : ℝ) (x y : Y) : ℝ :=
  β * b (g x) (g y) +
    μ * ((b (g x) (f x) * b (g x) (f y) + b (g y) (f y) * b (g y) (f x)) /
      mishraDenom b f g x y)

theorem mishraContractionRhs_def {X Y : Type*} (b : X → X → ℝ) (f g : Y → X)
    (β μ : ℝ) (x y : Y) :
    mishraContractionRhs b f g β μ x y =
      β * b (g x) (g y) +
        μ * ((b (g x) (f x) * b (g x) (f y) + b (g y) (f y) * b (g y) (f x)) /
          mishraDenom b f g x y) := rfl

/-- Literal statement of the assertion reproduced in `MishraEtalThm.png`. -/
@[expose] def MishraEtalAssertion.{u, v} : Prop :=
  ∀ (X : Type u) (Y : Type v) [Nonempty Y] (k : ℝ) (b : X → X → ℝ),
    1 ≤ k → BMetric.IsBMetric k b → BMetric.IsComplete b →
    ∀ (f g : Y → X) (β μ : ℝ), 0 ≤ β → 0 ≤ μ → k * (β + μ) < 1 →
      (∀ x y : Y, mishraSideSum b f g x y ≠ 0 ∧
        b (f x) (f x) ≤ mishraContractionRhs b f g β μ x y) →
      Set.range f ⊆ Set.range g →
      (BMetric.IsComplete (fun u v : Set.range f ↦ b u.1 v.1) ∨
        BMetric.IsComplete (fun u v : Set.range g ↦ b u.1 v.1)) →
      ∃ x : Y, Function.IsCoincidencePt f g x

theorem mishraEtalAssertion_def.{u, v} : MishraEtalAssertion.{u, v} =
    (∀ (X : Type u) (Y : Type v) [Nonempty Y] (k : ℝ) (b : X → X → ℝ),
      1 ≤ k → BMetric.IsBMetric k b → BMetric.IsComplete b →
      ∀ (f g : Y → X) (β μ : ℝ), 0 ≤ β → 0 ≤ μ → k * (β + μ) < 1 →
        (∀ x y : Y, mishraSideSum b f g x y ≠ 0 ∧
          b (f x) (f x) ≤ mishraContractionRhs b f g β μ x y) →
        Set.range f ⊆ Set.range g →
        (BMetric.IsComplete (fun u v : Set.range f ↦ b u.1 v.1) ∨
          BMetric.IsComplete (fun u v : Set.range g ↦ b u.1 v.1)) →
        ∃ x : Y, Function.IsCoincidencePt f g x) := rfl

/-- Weakened "when defined" statement of `MishraEtalThm.png` (lines 525–529): inequality `(i)` is
assumed whenever `mishraDenom b f g x y ≠ 0` and `mishraSideSum b f g x y ≠ 0`. -/
@[expose] def MishraEtalDefinedAssertion.{u, v} : Prop :=
  ∀ (X : Type u) (Y : Type v) [Nonempty Y] (k : ℝ) (b : X → X → ℝ),
    1 ≤ k → BMetric.IsBMetric k b → BMetric.IsComplete b →
    ∀ (f g : Y → X) (β μ : ℝ), 0 ≤ β → 0 ≤ μ → k * (β + μ) < 1 →
      (∀ x y : Y, mishraDenom b f g x y ≠ 0 → mishraSideSum b f g x y ≠ 0 →
        b (f x) (f x) ≤ mishraContractionRhs b f g β μ x y) →
      Set.range f ⊆ Set.range g →
      (BMetric.IsComplete (fun u v : Set.range f ↦ b u.1 v.1) ∨
        BMetric.IsComplete (fun u v : Set.range g ↦ b u.1 v.1)) →
      ∃ x : Y, Function.IsCoincidencePt f g x

theorem mishraEtalDefinedAssertion_def.{u, v} : MishraEtalDefinedAssertion.{u, v} =
    (∀ (X : Type u) (Y : Type v) [Nonempty Y] (k : ℝ) (b : X → X → ℝ),
      1 ≤ k → BMetric.IsBMetric k b → BMetric.IsComplete b →
      ∀ (f g : Y → X) (β μ : ℝ), 0 ≤ β → 0 ≤ μ → k * (β + μ) < 1 →
        (∀ x y : Y, mishraDenom b f g x y ≠ 0 → mishraSideSum b f g x y ≠ 0 →
          b (f x) (f x) ≤ mishraContractionRhs b f g β μ x y) →
        Set.range f ⊆ Set.range g →
        (BMetric.IsComplete (fun u v : Set.range f ↦ b u.1 v.1) ∨
          BMetric.IsComplete (fun u v : Set.range g ↦ b u.1 v.1)) →
        ∃ x : Y, Function.IsCoincidencePt f g x) := rfl

/-- First bullet of Section 3 (lines 496–499): `b(fx, fx) = 0 ≤ mishraContractionRhs` whenever `b`
is a `b`-metric and `β, μ ≥ 0`. -/
theorem mishra_lhs_zero_and_ineq_holds {X Y : Type*} {k : ℝ} {b : X → X → ℝ}
    (hb : BMetric.IsBMetric k b) (f g : Y → X) {β μ : ℝ} (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (x y : Y) :
    b (f x) (f x) = 0 ∧ b (f x) (f x) ≤ mishraContractionRhs b f g β μ x y := by
  refine ⟨hb.self (f x), ?_⟩
  rw [hb.self (f x), mishraContractionRhs]
  have hden : 0 ≤ mishraDenom b f g x y := add_nonneg (hb.nonneg _ _) (hb.nonneg _ _)
  have hnum : 0 ≤ b (g x) (f x) * b (g x) (f y) + b (g y) (f y) * b (g y) (f x) :=
    add_nonneg (mul_nonneg (hb.nonneg _ _) (hb.nonneg _ _))
      (mul_nonneg (hb.nonneg _ _) (hb.nonneg _ _))
  exact add_nonneg (mul_nonneg hβ (hb.nonneg _ _)) (mul_nonneg hμ (div_nonneg hnum hden))

/-- Second bullet of Section 3 (lines 500–513): at a coincidence point `x₀`, evaluating at
`x = y = x₀` makes both `mishraDenom` and `mishraSideSum` zero. -/
theorem mishra_denom_and_sideSum_eq_zero_of_isCoincidencePt {X Y : Type*} {k : ℝ} {b : X → X → ℝ}
    (hb : BMetric.IsBMetric k b) {f g : Y → X} {x₀ : Y} (hx₀ : Function.IsCoincidencePt f g x₀) :
    mishraDenom b f g x₀ x₀ = 0 ∧ mishraSideSum b f g x₀ x₀ = 0 := by
  have heq : g x₀ = f x₀ := hx₀.eq.symm
  simp only [mishraDenom, mishraSideSum, heq, hb.self, add_zero, and_self]

/-- Every `SimpleGraph.cycleGraph n` with `4 ≤ n` is connected. -/
theorem connected_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  cases n with
  | zero => omega
  | succ m => exact SimpleGraph.connected_cycleGraph_add_one

/-- `SimpleGraph.cycleRotate n 1` is surjective on `Fin n`. -/
theorem cycleRotate_one_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (SimpleGraph.cycleRotate n 1 : Fin n → Fin n) := fun y ↦
  ⟨y - 1, by simp [SimpleGraph.cycleRotate_apply]⟩

/-- `SimpleGraph.cycleRotate n 2` is surjective on `Fin n`. -/
theorem cycleRotate_two_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (SimpleGraph.cycleRotate n 2 : Fin n → Fin n) := fun y ↦
  ⟨y - 2, by simp [SimpleGraph.cycleRotate_apply]⟩

/-- For `n ≥ 4`, `cycleRotate n 1` (`x_i ↦ x_{i+1}`) and `cycleRotate n 2` (`x_i ↦ x_{i+2}`)
have no coincidence point (Example 3.1). -/
theorem not_exists_isCoincidencePt_cycleRotate {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ¬ ∃ i : Fin n,
      Function.IsCoincidencePt (SimpleGraph.cycleRotate n 1) (SimpleGraph.cycleRotate n 2) i := by
  rintro ⟨i, hcoinc⟩
  simp only [Function.isCoincidencePt_iff, SimpleGraph.cycleRotate_apply] at hcoinc
  have h12 : (1 : Fin n) = (2 : Fin n) := add_left_cancel hcoinc
  have hval := congrArg Fin.val h12
  simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)] at hval

/-- Exact equivalence `g x_i = f x_j ↔ j = i + 1` in Example 3.1 (`n ≥ 4`). -/
theorem cycleRotate_two_eq_one_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i j : Fin n) :
    SimpleGraph.cycleRotate n 2 i = SimpleGraph.cycleRotate n 1 j ↔ j = i + 1 := by
  simp only [SimpleGraph.cycleRotate_apply]
  have h2 : (2 : Fin n) = 1 + 1 := by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n)]
  constructor <;> intro h
  · rw [h2, ← add_assoc] at h
    exact (add_right_cancel h).symm
  · subst h
    rw [add_assoc, ← h2]

/-- Strict positivity of `mishraDenom` everywhere in Example 3.1 (`n ≥ 4`) under the canonical
shortest-path metric `(connected_cycleGraph_of_four_le hn).metricSpace`. -/
theorem cycleRotate_denom_pos {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i j : Fin n) :
    0 < mishraDenom (fun u v : Fin n ↦ @Dist.dist (Fin n)
        (connected_cycleGraph_of_four_le hn).metricSpace.toDist u v)
      (SimpleGraph.cycleRotate n 1) (SimpleGraph.cycleRotate n 2) i j := by
  simp only [mishraDenom]
  by_cases h1 : SimpleGraph.cycleRotate n 2 i = SimpleGraph.cycleRotate n 1 j
  · have hj : j = i + 1 := (cycleRotate_two_eq_one_iff hn i j).mp h1
    have h2 : SimpleGraph.cycleRotate n 2 j ≠ SimpleGraph.cycleRotate n 1 i := by
      rw [hj, SimpleGraph.cycleRotate_apply, SimpleGraph.cycleRotate_apply]
      intro heq
      have heq' : (i + 1) + 2 = (i + 1) + 0 := by simpa only [add_zero] using heq
      have h20 : (2 : Fin n) = 0 := add_left_cancel heq'
      have hval : (2 : Fin n).val = (0 : Fin n).val := congrArg Fin.val h20
      simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
    have hpos : 0 < @Dist.dist (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toDist
        (SimpleGraph.cycleRotate n 2 j) (SimpleGraph.cycleRotate n 1 i) :=
      (@dist_pos (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace
        (SimpleGraph.cycleRotate n 2 j) (SimpleGraph.cycleRotate n 1 i)).mpr h2
    have hnn : 0 ≤ @Dist.dist (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toDist
        (SimpleGraph.cycleRotate n 2 i) (SimpleGraph.cycleRotate n 1 j) :=
      @dist_nonneg (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toPseudoMetricSpace
        (SimpleGraph.cycleRotate n 2 i) (SimpleGraph.cycleRotate n 1 j)
    exact add_pos_of_nonneg_of_pos hnn hpos
  · have hpos : 0 < @Dist.dist (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toDist
        (SimpleGraph.cycleRotate n 2 i) (SimpleGraph.cycleRotate n 1 j) :=
      (@dist_pos (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace
        (SimpleGraph.cycleRotate n 2 i) (SimpleGraph.cycleRotate n 1 j)).mpr h1
    have hnn : 0 ≤ @Dist.dist (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toDist
        (SimpleGraph.cycleRotate n 2 j) (SimpleGraph.cycleRotate n 1 i) :=
      @dist_nonneg (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toPseudoMetricSpace
        (SimpleGraph.cycleRotate n 2 j) (SimpleGraph.cycleRotate n 1 i)
    exact add_pos_of_pos_of_nonneg hpos hnn

/-- Strict positivity of `mishraSideSum` everywhere in Example 3.1 (`n ≥ 4`). -/
theorem cycleRotate_sideSum_pos {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i j : Fin n) :
    0 < mishraSideSum (fun u v : Fin n ↦ @Dist.dist (Fin n)
        (connected_cycleGraph_of_four_le hn).metricSpace.toDist u v)
      (SimpleGraph.cycleRotate n 1) (SimpleGraph.cycleRotate n 2) i j := by
  simp only [mishraSideSum]
  have hne : SimpleGraph.cycleRotate n 2 i ≠ SimpleGraph.cycleRotate n 1 i := fun h ↦
    not_exists_isCoincidencePt_cycleRotate hn ⟨i, Function.isCoincidencePt_iff.mpr h.symm⟩
  have hpos : 0 < @Dist.dist (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toDist
      (SimpleGraph.cycleRotate n 2 i) (SimpleGraph.cycleRotate n 1 i) :=
    (@dist_pos (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace
      (SimpleGraph.cycleRotate n 2 i) (SimpleGraph.cycleRotate n 1 i)).mpr hne
  have hnn1 : 0 ≤ @Dist.dist (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toDist
      (SimpleGraph.cycleRotate n 2 j) (SimpleGraph.cycleRotate n 1 j) :=
    @dist_nonneg (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toPseudoMetricSpace
      (SimpleGraph.cycleRotate n 2 j) (SimpleGraph.cycleRotate n 1 j)
  have hnn2 : 0 ≤ @Dist.dist (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toDist
      (SimpleGraph.cycleRotate n 2 j) (SimpleGraph.cycleRotate n 1 i) :=
    @dist_nonneg (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toPseudoMetricSpace
      (SimpleGraph.cycleRotate n 2 j) (SimpleGraph.cycleRotate n 1 i)
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hpos hnn1) hnn2

private lemma isComplete_cycleShortestPath_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    BMetric.IsComplete (fun u v : Fin n ↦
      @Dist.dist (Fin n) (connected_cycleGraph_of_four_le hn).metricSpace.toDist u v) :=
  (@BMetric.isComplete_dist_iff (Fin n)
    (connected_cycleGraph_of_four_le hn).metricSpace).mpr
    (@completeSpace_of_isUniformlyDiscreteSpace (Fin n)
      (connected_cycleGraph_of_four_le hn).metricSpace
      (@isUniformlyDiscreteSpace_of_finite (Fin n)
        (connected_cycleGraph_of_four_le hn).metricSpace _))

private lemma isComplete_range_of_surjective {X Y : Type*} {b : X → X → ℝ}
    (hb : BMetric.IsComplete b) {f : Y → X} (hf : Function.Surjective f) :
    BMetric.IsComplete (fun u v : Set.range f ↦ b u.1 v.1) := by
  rw [BMetric.isComplete_iff]
  intro u hu
  obtain ⟨l, hl⟩ := hb (fun n ↦ (u n).1) hu
  obtain ⟨y, rfl⟩ := hf l
  exact ⟨⟨f y, y, rfl⟩, hl⟩

/-- Refutation of the weakened "when defined" assertion `MishraEtalDefinedAssertion`, witnessed by
Example 3.1 (`Fin 4`, `SimpleGraph.cycleGraph 4`, `cycleRotate 4 1`, `cycleRotate 4 2`). -/
theorem not_mishraEtalDefinedAssertion.{u, v} : ¬ MishraEtalDefinedAssertion.{u, v} := by
  intro h
  have hn : 4 ≤ 4 := le_rfl
  let M0 : MetricSpace (Fin 4) := (connected_cycleGraph_of_four_le hn).metricSpace
  let M : MetricSpace (ULift.{u} (Fin 4)) :=
    MetricSpace.induced ULift.down ULift.down_injective M0
  let b : ULift.{u} (Fin 4) → ULift.{u} (Fin 4) → ℝ :=
    @Dist.dist (ULift.{u} (Fin 4)) M.toDist
  have hb : BMetric.IsBMetric 1 b := @BMetric.isBMetric_dist (ULift.{u} (Fin 4)) M
  have : Finite (ULift.{u} (Fin 4)) := Finite.of_injective ULift.down ULift.down_injective
  have hcomp : BMetric.IsComplete b :=
    @BMetric.isComplete_dist_iff (ULift.{u} (Fin 4)) M |>.mpr
      (@completeSpace_of_isUniformlyDiscreteSpace (ULift.{u} (Fin 4)) M
        (@isUniformlyDiscreteSpace_of_finite (ULift.{u} (Fin 4)) M _))
  let f : ULift.{v} (Fin 4) → ULift.{u} (Fin 4) :=
    fun i ↦ ⟨SimpleGraph.cycleRotate 4 1 i.down⟩
  let g : ULift.{v} (Fin 4) → ULift.{u} (Fin 4) :=
    fun i ↦ ⟨SimpleGraph.cycleRotate 4 2 i.down⟩
  have hg_surj : Function.Surjective g := fun y ↦
    let ⟨x, hx⟩ := cycleRotate_two_surjective 4 y.down
    ⟨⟨x⟩, congrArg ULift.up hx⟩
  have hrange : Set.range f ⊆ Set.range g := fun y _ ↦ hg_surj y
  have hcomp_g : BMetric.IsComplete (fun p q : Set.range g ↦ b p.1 q.1) :=
    isComplete_range_of_surjective hcomp hg_surj
  obtain ⟨x, hx⟩ := h (ULift.{u} (Fin 4)) (ULift.{v} (Fin 4)) 1 b le_rfl hb hcomp f g
    (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun i j _ _ ↦ (mishra_lhs_zero_and_ineq_holds hb f g (by norm_num) (by norm_num) i j).2)
    hrange (Or.inr hcomp_g)
  exact not_exists_isCoincidencePt_cycleRotate hn
    ⟨x.down, Function.isCoincidencePt_iff.mpr (congrArg ULift.down hx.eq)⟩

/-- Refutation of the literal assertion `MishraEtalAssertion` from `MishraEtalThm.png`, witnessed
by Example 3.1 (`Fin 4`, `SimpleGraph.cycleGraph 4`, `cycleRotate 4 1`, `cycleRotate 4 2`). -/
theorem not_mishraEtalAssertion.{u, v} : ¬ MishraEtalAssertion.{u, v} := by
  intro h
  have hn : 4 ≤ 4 := le_rfl
  let M0 : MetricSpace (Fin 4) := (connected_cycleGraph_of_four_le hn).metricSpace
  let M : MetricSpace (ULift.{u} (Fin 4)) :=
    MetricSpace.induced ULift.down ULift.down_injective M0
  let b : ULift.{u} (Fin 4) → ULift.{u} (Fin 4) → ℝ :=
    @Dist.dist (ULift.{u} (Fin 4)) M.toDist
  have hb : BMetric.IsBMetric 1 b := @BMetric.isBMetric_dist (ULift.{u} (Fin 4)) M
  have : Finite (ULift.{u} (Fin 4)) := Finite.of_injective ULift.down ULift.down_injective
  have hcomp : BMetric.IsComplete b :=
    @BMetric.isComplete_dist_iff (ULift.{u} (Fin 4)) M |>.mpr
      (@completeSpace_of_isUniformlyDiscreteSpace (ULift.{u} (Fin 4)) M
        (@isUniformlyDiscreteSpace_of_finite (ULift.{u} (Fin 4)) M _))
  let f : ULift.{v} (Fin 4) → ULift.{u} (Fin 4) :=
    fun i ↦ ⟨SimpleGraph.cycleRotate 4 1 i.down⟩
  let g : ULift.{v} (Fin 4) → ULift.{u} (Fin 4) :=
    fun i ↦ ⟨SimpleGraph.cycleRotate 4 2 i.down⟩
  have hg_surj : Function.Surjective g := fun y ↦
    let ⟨x, hx⟩ := cycleRotate_two_surjective 4 y.down
    ⟨⟨x⟩, congrArg ULift.up hx⟩
  have hrange : Set.range f ⊆ Set.range g := fun y _ ↦ hg_surj y
  have hcomp_g : BMetric.IsComplete (fun p q : Set.range g ↦ b p.1 q.1) :=
    isComplete_range_of_surjective hcomp hg_surj
  obtain ⟨x, hx⟩ := h (ULift.{u} (Fin 4)) (ULift.{v} (Fin 4)) 1 b le_rfl hb hcomp f g
    (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun i j ↦ ⟨(cycleRotate_sideSum_pos hn i.down j.down).ne',
      (mishra_lhs_zero_and_ineq_holds hb f g (by norm_num) (by norm_num) i j).2⟩)
    hrange (Or.inr hcomp_g)
  exact not_exists_isCoincidencePt_cycleRotate hn
    ⟨x.down, Function.isCoincidencePt_iff.mpr (congrArg ULift.down hx.eq)⟩

/-- Concrete 4-point $c_1$-connected simple closed curve `{(0,0), (1,0), (1,1), (0,1)} ⊆ ℤ²`. -/
@[expose] def unitSquareSet : Set (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![1, 1], ![0, 1]}

theorem unitSquareSet_def : unitSquareSet = {![0, 0], ![1, 0], ![1, 1], ![0, 1]} := rfl

private lemma unitSquare_cases (u : unitSquareSet) :
    u = ⟨![0, 0], Or.inl rfl⟩ ∨ u = ⟨![1, 0], Or.inr (Or.inl rfl)⟩ ∨
      u = ⟨![1, 1], Or.inr (Or.inr (Or.inl rfl))⟩ ∨
      u = ⟨![0, 1], Or.inr (Or.inr (Or.inr rfl))⟩ := by
  rcases u with ⟨_, rfl | rfl | rfl | rfl⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]

/-- Explicit digital isomorphism between `(cuAdjGraph 2 1).induce unitSquareSet` and
`SimpleGraph.cycleGraph 4`. -/
def unitSquareIsoCycleGraphFour :
    ((Combinatorics.Grid.cuAdjGraph 2 1).induce unitSquareSet) ≃g SimpleGraph.cycleGraph 4 where
  toEquiv :=
    { toFun := fun u ↦
        if u.1 = ![0, 0] then 0
        else if u.1 = ![1, 0] then 1
        else if u.1 = ![1, 1] then 2
        else 3
      invFun := fun i ↦ match i with
        | ⟨0, _⟩ => ⟨![0, 0], Or.inl rfl⟩
        | ⟨1, _⟩ => ⟨![1, 0], Or.inr (Or.inl rfl)⟩
        | ⟨2, _⟩ => ⟨![1, 1], Or.inr (Or.inr (Or.inl rfl))⟩
        | ⟨3, _⟩ => ⟨![0, 1], Or.inr (Or.inr (Or.inr rfl))⟩
      left_inv := fun u ↦ by
        rcases unitSquare_cases u with rfl | rfl | rfl | rfl <;> decide
      right_inv := fun i ↦ by
        fin_cases i <;> decide }
  map_rel_iff' := by
    intro u v
    rcases unitSquare_cases u with rfl | rfl | rfl | rfl <;>
      rcases unitSquare_cases v with rfl | rfl | rfl | rfl <;>
      · dsimp only [Equiv.coe_fn_mk]
        rw [SimpleGraph.induce_adj, SimpleGraph.cycleGraph_adj, cuAdj_one_adj_iff_sum_abs,
          Fin.sum_univ_two]
        decide

/-- `unitSquareSet` is $c_1$-connected in `ℤ²`. -/
theorem connected_cuAdj_unitSquareSet :
    ((Combinatorics.Grid.cuAdjGraph 2 1).induce unitSquareSet).Connected :=
  unitSquareIsoCycleGraphFour.connected_iff.mpr (connected_cycleGraph_of_four_le le_rfl)

end MishraCounterexample

/-! ### 2. Subsections 4.1–4.2: `[OzEtal]` Assertion 4, `nonStdPos`, and Erratum #3 -/

section OzEtalCritique

/-- Right-hand side of the rational contraction inequality `(\ref{OzEtal4.1ineq})`. -/
@[expose] noncomputable def rationalContractionRhs {X : Type*} [PseudoMetricSpace X]
    (S T : X → X) (α β γ θ φ : ℝ) (c y : X) : ℝ :=
  α * dist c y +
  β * (dist c (S c) * dist y (T y) / dist c y) +
  γ * (dist y (T c) * dist c (T y) / dist c y) +
  θ * (dist c (S c) * dist y (T y) / (dist c (T y) + dist c y + dist y (T c))) +
  φ * (dist y (T y) * dist c (T y) / (dist c (S y) + dist y (T y)))

theorem rationalContractionRhs_def {X : Type*} [PseudoMetricSpace X]
    (S T : X → X) (α β γ θ φ : ℝ) (c y : X) :
    rationalContractionRhs S T α β γ θ φ c y =
      α * dist c y +
      β * (dist c (S c) * dist y (T y) / dist c y) +
      γ * (dist y (T c) * dist c (T y) / dist c y) +
      θ * (dist c (S c) * dist y (T y) / (dist c (T y) + dist c y + dist y (T c))) +
      φ * (dist y (T y) * dist c (T y) / (dist c (S y) + dist y (T y))) := rfl

/-- Rational type contraction pair `(S, T)` from Definition 4.1 (`\label{rational}`). -/
@[expose] def IsRationalTypeContraction {X : Type*} [PseudoMetricSpace X] (S T : X → X) : Prop :=
  ∃ α β γ θ φ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < θ ∧ 0 < φ ∧ α + β + γ + θ + φ < 1 ∧
    ∀ c y : X, c ≠ y → dist (S c) (T y) ≤ rationalContractionRhs S T α β γ θ φ c y

theorem isRationalTypeContraction_def {X : Type*} [PseudoMetricSpace X] (S T : X → X) :
    IsRationalTypeContraction S T =
      (∃ α β γ θ φ : ℝ,
        0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < θ ∧ 0 < φ ∧ α + β + γ + θ + φ < 1 ∧
        ∀ c y : X, c ≠ y → dist (S c) (T y) ≤ rationalContractionRhs S T α β γ θ φ c y) := rfl

/-- Unproven Assertion 4.2 (`\label{OzEtal4}`) of `[OzEtal]` stated as a `Prop`. -/
@[expose] def OzEtalAssertion4 : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → ∀ (S T : X → X),
      Set.range T ⊆ Set.range S →
      (κ.induce X).IsDigitalContinuous (κ.induce X) S →
      @IsRationalTypeContraction X d.toPseudoMetricSpace S T →
      Function.Commute S T →
      ∃! x : X, Function.IsFixedPt S x ∧ Function.IsFixedPt T x

theorem ozEtalAssertion4_def : OzEtalAssertion4 =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → ∀ (S T : X → X),
        Set.range T ⊆ Set.range S →
        (κ.induce X).IsDigitalContinuous (κ.induce X) S →
        @IsRationalTypeContraction X d.toPseudoMetricSpace S T →
        Function.Commute S T →
        ∃! x : X, Function.IsFixedPt S x ∧ Function.IsFixedPt T x) := rfl

/-- Embedding `0 ↦ 0` and `n ↦ 1 / n` (`n > 0`) of `ℕ` into `ℝ` realizing Example 4.3
(`\label{nonStdMetric}`). -/
@[expose] noncomputable def nonStdEmbed (x : ℕ) : ℝ := if x = 0 then 0 else (x : ℝ)⁻¹

theorem nonStdEmbed_def (x : ℕ) : nonStdEmbed x = if x = 0 then 0 else (x : ℝ)⁻¹ := rfl

/-- Injectivity of `nonStdEmbed : ℕ → ℝ`. -/
theorem nonStdEmbed_injective : Function.Injective nonStdEmbed := by
  intro x y hxy
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · exact hx.trans hy.symm
  · exfalso
    have hy_pos : (0 : ℝ) < (y : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy))
    simp only [nonStdEmbed, hx, hy, ↓reduceIte] at hxy; linarith
  · exfalso
    have hx_pos : (0 : ℝ) < (x : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx))
    simp only [nonStdEmbed, hx, hy, ↓reduceIte] at hxy; linarith
  · simp only [nonStdEmbed, hx, hy, ↓reduceIte] at hxy
    exact Nat.cast_injective (inv_injective hxy)

/-- Non-standard metric on `X = ℕ ∪ {0}` from Example 4.3 (`\label{nonStdMetric}`). -/
@[instance_reducible, expose]
noncomputable def nonStdMetricSpace : MetricSpace ℕ :=
  MetricSpace.induced nonStdEmbed nonStdEmbed_injective inferInstance

theorem nonStdMetricSpace_def :
    nonStdMetricSpace = MetricSpace.induced nonStdEmbed nonStdEmbed_injective inferInstance := rfl

/-- Piecewise formula of Example 4.3 (`\label{nonStdMetric}`) for `nonStdMetricSpace`. -/
theorem nonStdMetricSpace_dist_eq_cases (x y : ℕ) :
    @Dist.dist ℕ nonStdMetricSpace.toDist x y =
      if x = 0 ∧ y = 0 then 0
      else if x ≠ 0 ∧ y = 0 then (x : ℝ)⁻¹
      else if x = 0 ∧ y ≠ 0 then (y : ℝ)⁻¹
      else |(x : ℝ)⁻¹ - (y : ℝ)⁻¹| := by
  change |nonStdEmbed x - nonStdEmbed y| = _
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · simp [nonStdEmbed, hx, hy]
  · simp [nonStdEmbed, hx, hy, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) y))]
  · simp [nonStdEmbed, hx, hy, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) x))]
  · simp [nonStdEmbed, hx, hy]

/-- In `nonStdMetricSpace`, `d(n + 1, 0) → 0` as `n → ∞` (Example 4.3). -/
theorem tendsto_nonStdSeq_zero :
    @Tendsto ℕ ℕ (fun n ↦ n + 1) atTop
      (@nhds ℕ nonStdMetricSpace.toUniformSpace.toTopologicalSpace 0) := by
  have htend_iff :
      @Tendsto ℕ ℕ (fun n ↦ n + 1) atTop
        (@nhds ℕ nonStdMetricSpace.toUniformSpace.toTopologicalSpace 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, @Dist.dist ℕ nonStdMetricSpace.toDist (n + 1) 0 < ε :=
    @Metric.tendsto_nhds ℕ ℕ nonStdMetricSpace.toPseudoMetricSpace atTop (fun n ↦ n + 1) 0
  rw [htend_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  change |nonStdEmbed (n + 1) - nonStdEmbed 0| < ε
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcast : ε⁻¹ < (n + 1 : ℕ) := by
    have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast; linarith
  simp only [nonStdEmbed, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
    abs_of_pos (inv_pos.mpr hn_pos)]
  exact (inv_lt_comm₀ hn_pos hε).mpr hcast

/-- Positive natural numbers `X \ {0}` in Remark 4.4 (`\label{nonStdRem}`). -/
abbrev nonStdPos : Type := {x : ℕ // x ≠ 0}

/-- Induced metric on `nonStdPos` from `nonStdMetricSpace`. -/
@[instance_reducible, expose]
noncomputable def nonStdPosMetricSpace : MetricSpace nonStdPos :=
  MetricSpace.induced (Subtype.val : nonStdPos → ℕ) Subtype.val_injective nonStdMetricSpace

private lemma nonStdPos_dist_eq (a b : nonStdPos) :
    @Dist.dist nonStdPos nonStdPosMetricSpace.toDist a b = |(a.1 : ℝ)⁻¹ - (b.1 : ℝ)⁻¹| := by
  change |nonStdEmbed a.1 - nonStdEmbed b.1| = _
  simp [nonStdEmbed, a.2, b.2]

/-- Remark 4.4 (`\label{nonStdRem}`): `(X \ {0}, d)` is NOT a complete metric space. -/
theorem not_completeSpace_nonStdPos :
    ¬ @CompleteSpace nonStdPos nonStdPosMetricSpace.toUniformSpace := by
  intro hcomp
  let u : ℕ → nonStdPos := fun n ↦ ⟨n + 1, Nat.succ_ne_zero n⟩
  have hu_cauchy : @CauchySeq nonStdPos ℕ nonStdPosMetricSpace.toUniformSpace _ u := by
    rw [@Metric.cauchySeq_iff nonStdPos ℕ nonStdPosMetricSpace.toPseudoMetricSpace _ _ u]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [nonStdPos_dist_eq]
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hε2 : 0 < ε / 2 := half_pos hε
    have hm_cast : (ε / 2)⁻¹ < (m + 1 : ℕ) := by
      have h1 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have h2 : (ε / 2)⁻¹ = 2 / ε := inv_div ε 2
      push_cast; linarith
    have hn_cast : (ε / 2)⁻¹ < (n + 1 : ℕ) := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2 : (ε / 2)⁻¹ = 2 / ε := inv_div ε 2
      push_cast; linarith
    have hm_lt : ((m + 1 : ℕ) : ℝ)⁻¹ < ε / 2 := (inv_lt_comm₀ hm_pos hε2).mpr hm_cast
    have hn_lt : ((n + 1 : ℕ) : ℝ)⁻¹ < ε / 2 := (inv_lt_comm₀ hn_pos hε2).mpr hn_cast
    have habs : |((m + 1 : ℕ) : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹| ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ + ((n + 1 : ℕ) : ℝ)⁻¹ :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_pos (inv_pos.mpr hm_pos), abs_of_pos (inv_pos.mpr hn_pos)])
    linarith
  obtain ⟨lim, hlim⟩ :=
    @CompleteSpace.complete nonStdPos nonStdPosMetricSpace.toUniformSpace hcomp
      (Filter.map u atTop) hu_cauchy
  have hlim_metric :=
    (@Metric.tendsto_atTop nonStdPos ℕ nonStdPosMetricSpace.toPseudoMetricSpace _ _ u lim).mp hlim
  have hlim_nat_pos : (0 : ℝ) < (lim.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero lim.2)
  have hlim_pos : (0 : ℝ) < (lim.1 : ℝ)⁻¹ := inv_pos.mpr hlim_nat_pos
  obtain ⟨N, hN⟩ := hlim_metric ((lim.1 : ℝ)⁻¹ / 2) (half_pos hlim_pos)
  let n : ℕ := max N (2 * lim.1)
  have hn_dist := hN n (le_max_left N (2 * lim.1))
  rw [nonStdPos_dist_eq] at hn_dist
  have h2lim_lt : (2 * lim.1 : ℝ) < (n + 1 : ℕ) := by
    have h1 : 2 * lim.1 ≤ n := le_max_right N (2 * lim.1)
    have h2 : (2 * lim.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    push_cast; linarith
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hinv_lt : ((n + 1 : ℕ) : ℝ)⁻¹ < (lim.1 : ℝ)⁻¹ / 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ < (2 * (lim.1 : ℝ))⁻¹ :=
      (inv_lt_inv₀ hn_pos (by linarith)).mpr h2lim_lt
    have h2 : (2 * (lim.1 : ℝ))⁻¹ = (lim.1 : ℝ)⁻¹ / 2 := by ring
    linarith
  have habs_eq : |((n + 1 : ℕ) : ℝ)⁻¹ - (lim.1 : ℝ)⁻¹| =
      (lim.1 : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

/-- Alternating orbit relation `c_{2j+1} = S c_{2j}` and `c_{2j+2} = T c_{2j+1}` from
equation `(\ref{S-onEven,T-onOdd})`. -/
@[expose] def IsAlternatingOrbit {X : Type*} (S T : X → X) (c : ℕ → X) : Prop :=
  ∀ j : ℕ, c (2 * j + 1) = S (c (2 * j)) ∧ c (2 * j + 2) = T (c (2 * j + 1))

theorem isAlternatingOrbit_def {X : Type*} (S T : X → X) (c : ℕ → X) :
    IsAlternatingOrbit S T c =
      (∀ j : ℕ, c (2 * j + 1) = S (c (2 * j)) ∧ c (2 * j + 2) = T (c (2 * j + 1))) := rfl

/-- Remark 4.5 (`\label{unsimplifiable}`): evaluating `rationalContractionRhs` at
`(c_{2j+2}, c_{2j+1})` reduces `S c_{2j+2} = c_{2j+3}` and `T c_{2j+1} = c_{2j+2}`, while
leaving `T c_{2j+2}` (in the `γ` and `θ` terms) and `S c_{2j+1}` (in the `φ` term) unreduced. -/
theorem rationalContractionRhs_alternatingOrbit_even_odd {X : Type*} [PseudoMetricSpace X]
    {S T : X → X} {c : ℕ → X} (horb : IsAlternatingOrbit S T c)
    (α β γ θ φ : ℝ) (j : ℕ) :
    rationalContractionRhs S T α β γ θ φ (c (2 * j + 2)) (c (2 * j + 1)) =
      α * dist (c (2 * j + 2)) (c (2 * j + 1)) +
      β * (dist (c (2 * j + 2)) (c (2 * j + 3)) * dist (c (2 * j + 1)) (c (2 * j + 2)) /
        dist (c (2 * j + 2)) (c (2 * j + 1))) +
      γ * (dist (c (2 * j + 1)) (T (c (2 * j + 2))) * dist (c (2 * j + 2)) (c (2 * j + 2)) /
        dist (c (2 * j + 2)) (c (2 * j + 1))) +
      θ * (dist (c (2 * j + 2)) (c (2 * j + 3)) * dist (c (2 * j + 1)) (c (2 * j + 2)) /
        (dist (c (2 * j + 2)) (c (2 * j + 2)) + dist (c (2 * j + 2)) (c (2 * j + 1)) +
          dist (c (2 * j + 1)) (T (c (2 * j + 2))))) +
      φ * (dist (c (2 * j + 1)) (c (2 * j + 2)) * dist (c (2 * j + 2)) (c (2 * j + 2)) /
        (dist (c (2 * j + 2)) (S (c (2 * j + 1))) + dist (c (2 * j + 1)) (c (2 * j + 2)))) := by
  have h1 : S (c (2 * j + 2)) = c (2 * j + 3) := by
    have h := (horb (j + 1)).1
    have hidx : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [hidx] at h
    exact h.symm
  have h2 : T (c (2 * j + 1)) = c (2 * j + 2) := (horb j).2.symm
  simp only [rationalContractionRhs, h1, h2]

/-- Valid odd-step bound (`\label{oddStartBdd}` repaired) when the `γ, θ, φ` terms vanish:
`d(c_{2j+1}, c_{2j+2}) ≤ (α / (1 - β)) d(c_{2j}, c_{2j+1})`. -/
theorem dist_alternatingOrbit_odd_step_le {X : Type*} [MetricSpace X]
    {S T : X → X} {c : ℕ → X} (horb : IsAlternatingOrbit S T c)
    {α β : ℝ} (hβ1 : β < 1)
    (hineq : ∀ x y : X, x ≠ y →
      dist (S x) (T y) ≤ α * dist x y + β * (dist x (S x) * dist y (T y) / dist x y))
    {j : ℕ} (hne : c (2 * j) ≠ c (2 * j + 1)) :
    dist (c (2 * j + 1)) (c (2 * j + 2)) ≤ (α / (1 - β)) * dist (c (2 * j)) (c (2 * j + 1)) := by
  have h1 : S (c (2 * j)) = c (2 * j + 1) := (horb j).1.symm
  have h2 : T (c (2 * j + 1)) = c (2 * j + 2) := (horb j).2.symm
  have hstep := hineq (c (2 * j)) (c (2 * j + 1)) hne
  rw [h1, h2] at hstep
  have hd_pos : 0 < dist (c (2 * j)) (c (2 * j + 1)) := dist_pos.mpr hne
  rw [mul_div_cancel_left₀ _ hd_pos.ne'] at hstep
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
  linarith

/-- Digital interval `[0, 3]_ℤ ⊆ ℤ¹` witnessing the failure of `(\ref{oddStartBdd})` under the
full rational contraction `IsRationalTypeContraction` (Erratum #3). -/
@[expose] def ozErratumInterval : Set (Fin 1 → ℤ) := Combinatorics.Grid.intInterval 0 3

theorem ozErratumInterval_def : ozErratumInterval = Combinatorics.Grid.intInterval 0 3 := rfl

@[simp, grind =] theorem mem_ozErratumInterval {x : Fin 1 → ℤ} :
    x ∈ ozErratumInterval ↔ 0 ≤ x 0 ∧ x 0 ≤ 3 :=
  Combinatorics.Grid.mem_intInterval

theorem ozErratumInterval_nonempty : ozErratumInterval.Nonempty :=
  Combinatorics.Grid.intInterval_nonempty_iff.mpr (by norm_num)

theorem connected_cuAdj_ozErratumInterval :
    ((Combinatorics.Grid.cuAdjGraph 1 1).induce ozErratumInterval).Connected :=
  SimpleGraph.intIntervalDigitalImage_connected 0 3 (by norm_num)

/-- Self-map `ozErratumS : [0, 3]_ℤ → [0, 3]_ℤ` sending `0, 1 ↦ 1` and `2, 3 ↦ 2`. -/
@[expose] def ozErratumS (x : ozErratumInterval) : ozErratumInterval :=
  if x.1 0 ≤ 1 then ⟨![1], by simp⟩ else ⟨![2], by simp⟩

theorem ozErratumS_def (x : ozErratumInterval) :
    ozErratumS x = if x.1 0 ≤ 1 then ⟨![1], by simp⟩ else ⟨![2], by simp⟩ := rfl

/-- Self-map `ozErratumT : [0, 3]_ℤ → [0, 3]_ℤ` sending `0, 1 ↦ 2` and `2, 3 ↦ 1`. -/
@[expose] def ozErratumT (x : ozErratumInterval) : ozErratumInterval :=
  if x.1 0 ≤ 1 then ⟨![2], by simp⟩ else ⟨![1], by simp⟩

theorem ozErratumT_def (x : ozErratumInterval) :
    ozErratumT x = if x.1 0 ≤ 1 then ⟨![2], by simp⟩ else ⟨![1], by simp⟩ := rfl

private lemma ozErratum_cases (u : ozErratumInterval) :
    u = ⟨![0], by simp⟩ ∨
    u = ⟨![1], by simp⟩ ∨
    u = ⟨![2], by simp⟩ ∨
    u = ⟨![3], by simp⟩ := by
  rcases u with ⟨v, hv⟩
  have hv' : 0 ≤ v 0 ∧ v 0 ≤ 3 := mem_ozErratumInterval.mp hv
  have hv_eq : v = ![0] ∨ v = ![1] ∨ v = ![2] ∨ v = ![3] := by
    have hv0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 ∨ v 0 = 3 := by omega
    rcases hv0 with h | h | h | h
    · exact .inl (by ext i; rw [Fin.eq_zero i]; simp [h])
    · exact .inr (.inl (by ext i; rw [Fin.eq_zero i]; simp [h]))
    · exact .inr (.inr (.inl (by ext i; rw [Fin.eq_zero i]; simp [h])))
    · exact .inr (.inr (.inr (by ext i; rw [Fin.eq_zero i]; simp [h])))
  rcases hv_eq with rfl | rfl | rfl | rfl
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]

private lemma ozErratum_dist_eq (a b : ozErratumInterval) :
    @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist a b =
      |(a.1 0 : ℝ) - (b.1 0 : ℝ)| := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

/-- `ozErratumS` is `c₁`-continuous on `ozErratumInterval`. -/
theorem isDigitalContinuous_ozErratumS :
    ((Combinatorics.Grid.cuAdjGraph 1 1).induce ozErratumInterval).IsDigitalContinuous
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce ozErratumInterval) ozErratumS := by
  rw [isDigitalContinuous_induce_iff_adjOrEq]
  intro x y _
  rw [cuAdjGraph_adjOrEq_iff]
  rcases ozErratum_cases x with rfl | rfl | rfl | rfl <;>
    rcases ozErratum_cases y with rfl | rfl | rfl | rfl <;>
    simp only [ozErratumS] <;> decide

/-- `ozErratumT` is `c₁`-continuous on `ozErratumInterval`. -/
theorem isDigitalContinuous_ozErratumT :
    ((Combinatorics.Grid.cuAdjGraph 1 1).induce ozErratumInterval).IsDigitalContinuous
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce ozErratumInterval) ozErratumT := by
  rw [isDigitalContinuous_induce_iff_adjOrEq]
  intro x y _
  rw [cuAdjGraph_adjOrEq_iff]
  rcases ozErratum_cases x with rfl | rfl | rfl | rfl <;>
    rcases ozErratum_cases y with rfl | rfl | rfl | rfl <;>
    simp only [ozErratumT] <;> decide

/-- `ozErratumS` and `ozErratumT` commute on `ozErratumInterval`. -/
theorem commute_ozErratumS_ozErratumT : Function.Commute ozErratumS ozErratumT := fun x ↦ by
  rcases ozErratum_cases x with rfl | rfl | rfl | rfl <;> decide

/-- `Set.range ozErratumT ⊆ Set.range ozErratumS` on `ozErratumInterval`. -/
theorem range_ozErratumT_subset_range_ozErratumS :
    Set.range ozErratumT ⊆ Set.range ozErratumS := by
  rintro _ ⟨x, rfl⟩
  rcases ozErratum_cases x with rfl | rfl | rfl | rfl
  · exact ⟨⟨![2], by simp⟩, by decide⟩
  · exact ⟨⟨![2], by simp⟩, by decide⟩
  · exact ⟨⟨![0], by simp⟩, by decide⟩
  · exact ⟨⟨![0], by simp⟩, by decide⟩

/-- `(ozErratumS, ozErratumT)` has no common fixed point on `ozErratumInterval`. -/
theorem not_exists_commonFixedPt_ozErratum :
    ¬ ∃ x : ozErratumInterval,
      Function.IsFixedPt ozErratumS x ∧ Function.IsFixedPt ozErratumT x := by
  rintro ⟨x, hSx, hTx⟩
  rcases ozErratum_cases x with rfl | rfl | rfl | rfl
  · exact absurd (congrArg (fun u : ozErratumInterval ↦ u.1 0) hSx.eq) (by decide)
  · exact absurd (congrArg (fun u : ozErratumInterval ↦ u.1 0) hTx.eq) (by decide)
  · exact absurd (congrArg (fun u : ozErratumInterval ↦ u.1 0) hTx.eq) (by decide)
  · exact absurd (congrArg (fun u : ozErratumInterval ↦ u.1 0) hSx.eq) (by decide)

/-- All denominators in `rationalContractionRhs` are strictly positive for `c ≠ y` on
`(ozErratumInterval, euclideanMetricSpace)`. -/
theorem ozErratum_denoms_pos (c y : ozErratumInterval) (hcy : c ≠ y) :
    0 < @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist c y ∧
    0 < @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
        c (ozErratumT y) +
      @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist c y +
      @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
        y (ozErratumT c) ∧
    0 < @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
        c (ozErratumS y) +
      @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
        y (ozErratumT y) := by
  have hc0 : c.1 0 ≠ y.1 0 := fun heq ↦
    hcy (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i, heq]))
  have h1 : 0 < |(c.1 0 : ℝ) - (y.1 0 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Int.cast_injective.ne hc0))
  have hyT : y.1 0 ≠ (ozErratumT y).1 0 := by
    rcases ozErratum_cases y with rfl | rfl | rfl | rfl <;> simp [ozErratumT]
  have hyTpos : 0 < |(y.1 0 : ℝ) - ((ozErratumT y).1 0 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Int.cast_injective.ne hyT))
  simp only [ozErratum_dist_eq]
  refine ⟨h1, ?_, ?_⟩
  · linarith [abs_nonneg ((c.1 0 : ℝ) - ((ozErratumT y).1 0 : ℝ)),
      abs_nonneg ((y.1 0 : ℝ) - ((ozErratumT c).1 0 : ℝ))]
  · linarith [abs_nonneg ((c.1 0 : ℝ) - ((ozErratumS y).1 0 : ℝ))]

/-- `(ozErratumS, ozErratumT)` satisfies `IsRationalTypeContraction` on
`(ozErratumInterval, euclideanMetricSpace)` with
`(α, β, γ, θ, φ) = (1/10, 1/20, 7/10, 1/20, 1/20)`. -/
theorem isRationalTypeContraction_ozErratum :
    @IsRationalTypeContraction ozErratumInterval
      (euclideanMetricSpace ozErratumInterval).toPseudoMetricSpace ozErratumS ozErratumT := by
  refine ⟨1 / 10, 1 / 20, 7 / 10, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun c y hne ↦ ?_⟩
  rcases ozErratum_cases c with rfl | rfl | rfl | rfl <;>
    rcases ozErratum_cases y with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | (simp only [rationalContractionRhs, ozErratum_dist_eq, ozErratumS, ozErratumT,
        Matrix.cons_val_zero]; norm_num)

private def ozErratumOrbit : ℕ → ozErratumInterval
  | 0 => ⟨![0], by simp⟩
  | n + 1 => if n % 2 = 0 then ozErratumS (ozErratumOrbit n) else ozErratumT (ozErratumOrbit n)

/-- Counterexample to `(\ref{oddStartBdd})` (lines 667–673) for the full
`IsRationalTypeContraction` condition: starting at `c₀ = ![0]`, `d(c₁, c₂) = 1 = d(c₀, c₁)` for
all `λ < 1`. -/
theorem not_oddStartBdd_ozErratum :
    ∃ c : ℕ → ozErratumInterval,
      IsAlternatingOrbit ozErratumS ozErratumT c ∧
      ∀ lam : ℝ, lam < 1 →
        ¬ (@Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
            (c 1) (c 2) ≤
            lam * @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
              (c 0) (c 1)) := by
  refine ⟨ozErratumOrbit, fun j ↦ ⟨?_, ?_⟩, fun lam hlam hle ↦ ?_⟩
  · simp [ozErratumOrbit]
  · simp [ozErratumOrbit]
  · have hd01 : @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
        (ozErratumOrbit 0) (ozErratumOrbit 1) = 1 := by
      rw [ozErratum_dist_eq, show (ozErratumOrbit 0).1 0 = 0 from rfl,
        show (ozErratumOrbit 1).1 0 = 1 from rfl]
      norm_num
    have hd12 : @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
        (ozErratumOrbit 1) (ozErratumOrbit 2) = 1 := by
      rw [ozErratum_dist_eq, show (ozErratumOrbit 1).1 0 = 1 from rfl,
        show (ozErratumOrbit 2).1 0 = 2 from rfl]
      norm_num
    rw [hd01, hd12, mul_one] at hle
    linarith

end OzEtalCritique

/-! ### 3. Subsection 4.2: Non-Integrality of `[OzEtal]` Example 1 -/

section OzExampleOne

/-- First rational polynomial `S(c) = (2/3) c^2 + 1/3` from Example 1 of `[OzEtal]`. -/
@[expose] noncomputable def ozExampleS (c : ℝ) : ℝ := (2 / 3) * c ^ 2 + 1 / 3

theorem ozExampleS_def (c : ℝ) : ozExampleS c = (2 / 3) * c ^ 2 + 1 / 3 := rfl

/-- Second rational polynomial `T(c) = (2/5) c^2 + 1/5` from Example 1 of `[OzEtal]`. -/
@[expose] noncomputable def ozExampleT (c : ℝ) : ℝ := (2 / 5) * c ^ 2 + 1 / 5

theorem ozExampleT_def (c : ℝ) : ozExampleT c = (2 / 5) * c ^ 2 + 1 / 5 := rfl

/-- `ozExampleS 0 = 1/3` is not an integer (`[OzEtal]` Example 1 critique). -/
theorem ozExampleS_zero_notMem_range_intCast :
    ozExampleS 0 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨k, hk⟩
  simp only [ozExampleS, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hk
  have hmul : (k : ℝ) * 3 = 1 := by linarith
  have hk_int : k * 3 = 1 := by exact_mod_cast hmul
  omega

/-- `ozExampleT 0 = 1/5` is not an integer (`[OzEtal]` Example 1 critique). -/
theorem ozExampleT_zero_notMem_range_intCast :
    ozExampleT 0 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨k, hk⟩
  simp only [ozExampleT, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hk
  have hmul : (k : ℝ) * 5 = 1 := by linarith
  have hk_int : k * 5 = 1 := by exact_mod_cast hmul
  omega

/-- `ozExampleT 1 = 3/5` is not an integer (`[OzEtal]` Example 1 critique). -/
theorem ozExampleT_one_notMem_range_intCast :
    ozExampleT 1 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨k, hk⟩
  simp only [ozExampleT, one_pow, mul_one] at hk
  have hmul : (k : ℝ) * 5 = 3 := by linarith
  have hk_int : k * 5 = 3 := by exact_mod_cast hmul
  omega

end OzExampleOne

end Papers.arxiv_2606_21571
