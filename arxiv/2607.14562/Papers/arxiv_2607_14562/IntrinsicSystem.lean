module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bourama Toni, "Beyond Archimedean
   Intelligence: Toward an Intrinsic p-Adic Theory of Learning", arXiv:2607.14562,
   https://arxiv.org/abs/2607.14562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Intrinsic Non-Archimedean Learning Systems and Ultrametric Information Spaces

Formalizes the general axiomatic framework of ultrametric information spaces and intrinsic
$p$-adic learning systems:

1. **Ultrametric information balls and hierarchical locality**: `PadicLearning.InformationBall`
   models admissible closed balls $B_{p^{-k}}(x)$ indexed by center $x$ and valuation depth
   $k \in \mathbb{Z}$, establishing nonemptiness, clopenness in ultrametric spaces for $p > 0$,
   refinement monotonicity in depth for $p \ge 1$, nesting/disjointness trichotomy, and
   `PadicLearning.IsSmallestCommonBall` with uniqueness and realization by closed balls of radius
   $d(x, y)$.
2. **Intrinsic $p$-adic learning systems and trajectories**:
   `PadicLearning.IntrinsicLearningSystem` packages a complete ultrametric Borel space
   $(\mathbb{X}, d)$, its family $\mathcal{B}$ of positive-radius closed information balls, an
   initial probability measure $\mu \in \mathcal{P}(\mathbb{X})$, and a parametrized evolution
   operator $\mathcal{L}_\Theta : \mathcal{P}(\mathbb{X}) \to \mathcal{P}(\mathbb{X})$, together
   with discrete-time learning trajectories `PadicLearning.learningTrajectory`, learning relative to
   an information criterion `PadicLearning.LearnsRelativeTo`, isometry-invariant intrinsic
   functionals `PadicLearning.IsIntrinsicFunctional`, and the general finite ball-partition
   invariance criterion `PadicLearning.isIntrinsicFunctional_of_ballPartition`.
3. **Non-Archimedean closure and intertwining**: `PadicLearning.observationPushforward` models
   external observation/representation maps $\Phi_* \mu$ as measure pushforwards, with functorial
   composition, trajectory evaluation, and intertwining theorems
   (`PadicLearning.learningTrajectory_map_of_comm`, `PadicLearning.learnsRelativeTo_iff_of_comm`).

## Main declarations

- `PadicLearning.InformationBall`, `PadicLearning.InformationBall.rad`,
  `PadicLearning.InformationBall.toSet`, `PadicLearning.InformationBall.mem_toSet_iff`,
  `PadicLearning.InformationBall.toSet_nonempty`, `PadicLearning.InformationBall.isClopen_toSet`,
  `PadicLearning.InformationBall.refines`, `PadicLearning.InformationBall.refines_of_mem_of_le`,
  `PadicLearning.InformationBall.refines_or_disjoint`
- `PadicLearning.IsSmallestCommonBall`, `PadicLearning.IsSmallestCommonBall.eq`,
  `PadicLearning.isSmallestCommonBall_closedBall_dist`
- `PadicLearning.IntrinsicLearningSystem`, `PadicLearning.learningTrajectory`,
  `PadicLearning.learningTrajectory_zero`, `PadicLearning.learningTrajectory_succ`,
  `PadicLearning.learningTrajectory_add`
- `PadicLearning.LearnsRelativeTo`, `PadicLearning.learnsRelativeTo_iff`
- `PadicLearning.IsIntrinsicFunctional`, `PadicLearning.isIntrinsicFunctional_const`,
  `PadicLearning.isIntrinsicFunctional_add`, `PadicLearning.isIntrinsicFunctional_smul`,
  `PadicLearning.isIntrinsicFunctional_comp_real`,
  `PadicLearning.isIntrinsicFunctional_of_ballPartition`,
  `PadicLearning.isIntrinsicFunctional_of_ballPartition_preimage`
- `PadicLearning.observationPushforward`, `PadicLearning.observationPushforward_comp`,
  `PadicLearning.observationPushforward_learningTrajectory`,
  `PadicLearning.learningTrajectory_map_of_comm`, `PadicLearning.learnsRelativeTo_iff_of_comm`

## Source correspondence

- `main.tex` (Section 4, "Ultrametric Information Spaces",
  Definition 4.1, Remark, and Axioms 4.1–4.6):
  - Definition 4.1 (Information depth) & Axiom 4.1 (Ultrametric state):
    `PadicLearning.InformationBall`, `PadicLearning.InformationBall.rad`,
    `PadicLearning.InformationBall.toSet`, `PadicLearning.InformationBall.isClopen_toSet`.
  - Axiom 4.2 (Hierarchical locality): `PadicLearning.IsSmallestCommonBall`,
    `PadicLearning.IsSmallestCommonBall.eq`, `PadicLearning.isSmallestCommonBall_closedBall_dist`.
  - Axiom 4.3 (Refinement) & Remark: `PadicLearning.InformationBall.refines`,
    `PadicLearning.InformationBall.refines_of_mem_of_le`,
    `PadicLearning.InformationBall.refines_or_disjoint`.
  - Axiom 4.4 (Measure redistribution): `PadicLearning.IntrinsicLearningSystem`,
    `PadicLearning.learningTrajectory`.
  - Axiom 4.6 (Non-Archimedean closure): `PadicLearning.observationPushforward`,
    `PadicLearning.observationPushforward_comp`,
    `PadicLearning.observationPushforward_learningTrajectory`,
    `PadicLearning.learningTrajectory_map_of_comm`, `PadicLearning.learnsRelativeTo_iff_of_comm`.
- `main.tex` (Section 6, "Intrinsic Learning: A Definition",
  Definition 6.1 and following definitions):
  - Definition 6.1 (Intrinsic $p$-adic learning system): `PadicLearning.IntrinsicLearningSystem`.
  - Learning trajectory: `PadicLearning.learningTrajectory`,
    `PadicLearning.learningTrajectory_zero`, `PadicLearning.learningTrajectory_succ`,
    `PadicLearning.learningTrajectory_add`.
  - Learning relative to an information criterion: `PadicLearning.LearnsRelativeTo`,
    `PadicLearning.learnsRelativeTo_iff`.
  - Intrinsic information functionals: `PadicLearning.IsIntrinsicFunctional`,
    `PadicLearning.isIntrinsicFunctional_of_ballPartition`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PadicLearning

section InformationBall

/-- An admissible closed information ball in a pseudometric space `X`, specified by its center
`center : X` and integer valuation depth `depth : ℤ`, representing the closed ball of radius
`(p : ℝ) ^ (-depth)`. -/
@[ext]
structure InformationBall (X : Type*) [PseudoMetricSpace X] (p : ℕ) where
  /-- Center point of the information ball. -/
  center : X
  /-- Valuation depth `k` corresponding to radius `(p : ℝ) ^ (-k)`. -/
  depth : ℤ

namespace InformationBall

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {p : ℕ}

/-- Radius `(p : ℝ) ^ (-B.depth)` of an information ball `B`. -/
noncomputable def rad (B : InformationBall X p) : ℝ := (p : ℝ) ^ (-B.depth)

/-- Unfolding equation for `InformationBall.rad`. -/
theorem rad_def (B : InformationBall X p) : B.rad = (p : ℝ) ^ (-B.depth) := rfl

/-- Underlying subset of `X` cut out by an information ball `B`, namely the closed ball of center
`B.center` and radius `(p : ℝ) ^ (-B.depth)`. -/
noncomputable def toSet (B : InformationBall X p) : Set X :=
  Metric.closedBall B.center ((p : ℝ) ^ (-B.depth))

/-- Unfolding equation for `InformationBall.toSet`. -/
theorem toSet_def (B : InformationBall X p) :
    B.toSet = Metric.closedBall B.center ((p : ℝ) ^ (-B.depth)) := rfl

/-- Characterization of `InformationBall.toSet` in terms of `InformationBall.rad`. -/
theorem toSet_eq_closedBall_rad (B : InformationBall X p) :
    B.toSet = Metric.closedBall B.center B.rad := rfl

/-- Membership characterization for an information ball `B`. -/
@[simp, grind =]
theorem mem_toSet_iff (B : InformationBall X p) (x : X) :
    x ∈ B.toSet ↔ dist x B.center ≤ (p : ℝ) ^ (-B.depth) :=
  Metric.mem_closedBall

/-- Every information ball has nonnegative radius for all `p : ℕ`. -/
theorem rad_nonneg (B : InformationBall X p) : 0 ≤ B.rad :=
  zpow_nonneg (Nat.cast_nonneg p) (-B.depth)

/-- An information ball has strictly positive radius whenever `0 < p`. -/
theorem rad_pos (hp : 0 < p) (B : InformationBall X p) : 0 < B.rad :=
  zpow_pos (Nat.cast_pos.mpr hp) (-B.depth)

/-- Increasing depth does not increase radius when `1 ≤ p`. -/
theorem rad_le_rad_of_depth_le (hp : 1 ≤ p) {B' B : InformationBall X p}
    (hdepth : B.depth ≤ B'.depth) : B'.rad ≤ B.rad :=
  zpow_le_zpow_right₀ (by exact_mod_cast hp) (neg_le_neg hdepth)

/-- The center of an information ball belongs to its underlying set for all `p : ℕ`. -/
theorem center_mem_toSet (B : InformationBall X p) : B.center ∈ B.toSet :=
  (mem_toSet_iff B B.center).mpr (by rw [dist_self]; exact B.rad_nonneg)

/-- Every information ball has nonempty underlying set for all `p : ℕ`. -/
theorem toSet_nonempty (B : InformationBall X p) : B.toSet.Nonempty :=
  ⟨B.center, B.center_mem_toSet⟩

/-- The underlying set of an information ball is closed. -/
theorem isClosed_toSet (B : InformationBall X p) : IsClosed B.toSet :=
  Metric.isClosed_closedBall

/-- The underlying set of an information ball is measurable in any space where open sets are
measurable. -/
theorem measurableSet_toSet [MeasurableSpace X] [OpensMeasurableSpace X]
    (B : InformationBall X p) : MeasurableSet B.toSet :=
  B.isClosed_toSet.measurableSet

/-- Refinement relation between information balls: `B'` refines `B` when `B'.toSet ⊆ B.toSet`. -/
def refines (B' B : InformationBall X p) : Prop :=
  B'.toSet ⊆ B.toSet

/-- Unfolding equation for `InformationBall.refines`. -/
theorem refines_def (B' B : InformationBall X p) :
    B'.refines B = (B'.toSet ⊆ B.toSet) := rfl

/-- Equivalence characterization of information ball refinement. -/
@[simp, grind =]
theorem refines_iff (B' B : InformationBall X p) :
    B'.refines B ↔ B'.toSet ⊆ B.toSet := Iff.rfl

/-- Every information ball refines itself. -/
theorem refines_refl (B : InformationBall X p) : B.refines B :=
  Set.Subset.rfl

/-- Refinement of information balls is transitive. -/
theorem refines_trans {B₁ B₂ B₃ : InformationBall X p}
    (h₁₂ : B₁.refines B₂) (h₂₃ : B₂.refines B₃) : B₁.refines B₃ :=
  Set.Subset.trans h₁₂ h₂₃

/-- Pushforward of an information ball along an isometric bijection `f : X ≃ᵢ Y`. -/
def map {Y : Type*} [PseudoMetricSpace Y] (f : X ≃ᵢ Y) (B : InformationBall X p) :
    InformationBall Y p where
  center := f B.center
  depth := B.depth

/-- Center of the mapped information ball `B.map f`. -/
@[simp, grind =]
theorem map_center {Y : Type*} [PseudoMetricSpace Y] (f : X ≃ᵢ Y)
    (B : InformationBall X p) : (B.map f).center = f B.center := rfl

/-- Depth of the mapped information ball `B.map f`. -/
@[simp, grind =]
theorem map_depth {Y : Type*} [PseudoMetricSpace Y] (f : X ≃ᵢ Y)
    (B : InformationBall X p) : (B.map f).depth = B.depth := rfl

/-- The underlying set of `B.map f` is the image of `B.toSet` under `f`. -/
@[simp]
theorem toSet_map {Y : Type*} [PseudoMetricSpace Y] (f : X ≃ᵢ Y)
    (B : InformationBall X p) : (B.map f).toSet = f '' B.toSet :=
  (f.image_closedBall B.center ((p : ℝ) ^ (-B.depth))).symm

/-- Preimage of an information ball under an isometric bijection `f : X ≃ᵢ Y` is the information
ball centered at `f.symm B.center` of the same depth. -/
@[simp]
theorem preimage_toSet {Y : Type*} [PseudoMetricSpace Y] (f : X ≃ᵢ Y)
    (B : InformationBall Y p) : f ⁻¹' B.toSet = (B.map f.symm).toSet :=
  f.preimage_closedBall B.center ((p : ℝ) ^ (-B.depth))

end PseudoMetric

section Ultrametric

variable {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] {p : ℕ}

/-- In an ultrametric pseudometric space, an information ball with `0 < p` is open. -/
theorem isOpen_toSet (hp : 0 < p) (B : InformationBall X p) : IsOpen B.toSet :=
  IsUltrametricDist.isOpen_closedBall B.center (B.rad_pos hp).ne'

/-- In an ultrametric pseudometric space, an information ball with `0 < p` is clopen. -/
theorem isClopen_toSet (hp : 0 < p) (B : InformationBall X p) : IsClopen B.toSet :=
  IsUltrametricDist.isClopen_closedBall B.center (B.rad_pos hp).ne'

/-- In an ultrametric pseudometric space, any point of an information ball serves as its center
at the same depth. -/
theorem toSet_eq_of_mem {B' B : InformationBall X p} (hdepth : B'.depth = B.depth)
    (hc : B'.center ∈ B.toSet) : B.toSet = B'.toSet := by
  rw [toSet_def, toSet_def, hdepth]
  exact IsUltrametricDist.closedBall_eq_of_mem hc

/-- In an ultrametric pseudometric space with `1 ≤ p`, an information ball `B'` of depth at least
`B.depth` whose center lies in `B.toSet` refines `B`. -/
theorem refines_of_mem_of_le (hp : 1 ≤ p) {B' B : InformationBall X p}
    (hdepth : B.depth ≤ B'.depth) (hc : B'.center ∈ B.toSet) : B'.refines B := by
  have hcenter : Metric.closedBall B.center B.rad = Metric.closedBall B'.center B.rad :=
    IsUltrametricDist.closedBall_eq_of_mem hc
  have hrad : B'.rad ≤ B.rad := rad_le_rad_of_depth_le hp hdepth
  rw [refines_iff, toSet_eq_closedBall_rad, toSet_eq_closedBall_rad, hcenter]
  exact Metric.closedBall_subset_closedBall hrad

/-- In an ultrametric pseudometric space, two information balls of equal depth either coincide
or are disjoint. -/
theorem eq_or_disjoint {B' B : InformationBall X p} (hdepth : B'.depth = B.depth) :
    B'.toSet = B.toSet ∨ Disjoint B'.toSet B.toSet := by
  rw [toSet_def, toSet_def, hdepth]
  exact IsUltrametricDist.closedBall_eq_or_disjoint B'.center B.center ((p : ℝ) ^ (-B.depth))

/-- In an ultrametric pseudometric space, any two information balls either satisfy a refinement
inclusion in one direction or are disjoint. -/
theorem refines_or_disjoint (B' B : InformationBall X p) :
    B'.refines B ∨ B.refines B' ∨ Disjoint B'.toSet B.toSet :=
  IsUltrametricDist.closedBall_subset_trichotomy
    B'.center B.center ((p : ℝ) ^ (-B'.depth)) ((p : ℝ) ^ (-B.depth))

end Ultrametric

end InformationBall

end InformationBall

section SmallestCommonBall

/-- `IsSmallestCommonBall ℬ x y B` holds when `B` belongs to the family `ℬ`, contains both `x` and
`y`, and is contained in every member `C ∈ ℬ` containing both `x` and `y`. -/
def IsSmallestCommonBall {X : Type*} (ℬ : Set (Set X)) (x y : X) (B : Set X) : Prop :=
  B ∈ ℬ ∧ x ∈ B ∧ y ∈ B ∧ ∀ C ∈ ℬ, x ∈ C → y ∈ C → B ⊆ C

/-- Unfolding equation for `IsSmallestCommonBall`. -/
theorem isSmallestCommonBall_def {X : Type*} (ℬ : Set (Set X)) (x y : X) (B : Set X) :
    IsSmallestCommonBall ℬ x y B =
      (B ∈ ℬ ∧ x ∈ B ∧ y ∈ B ∧ ∀ C ∈ ℬ, x ∈ C → y ∈ C → B ⊆ C) := rfl

/-- Equivalence characterization of `IsSmallestCommonBall`. -/
@[simp, grind =]
theorem isSmallestCommonBall_iff {X : Type*} (ℬ : Set (Set X)) (x y : X) (B : Set X) :
    IsSmallestCommonBall ℬ x y B ↔
      B ∈ ℬ ∧ x ∈ B ∧ y ∈ B ∧ ∀ C ∈ ℬ, x ∈ C → y ∈ C → B ⊆ C := Iff.rfl

namespace IsSmallestCommonBall

/-- Any two smallest common balls for the same pair `(x, y)` in a family `ℬ` are equal. -/
theorem eq {X : Type*} {ℬ : Set (Set X)} {x y : X} {B₁ B₂ : Set X}
    (h₁ : IsSmallestCommonBall ℬ x y B₁) (h₂ : IsSmallestCommonBall ℬ x y B₂) :
    B₁ = B₂ :=
  Set.Subset.antisymm (h₁.2.2.2 B₂ h₂.1 h₂.2.1 h₂.2.2.1) (h₂.2.2.2 B₁ h₁.1 h₁.2.1 h₁.2.2.1)

/-- Symmetry of `IsSmallestCommonBall` in `x` and `y`. -/
theorem symm {X : Type*} {ℬ : Set (Set X)} {x y : X} {B : Set X}
    (h : IsSmallestCommonBall ℬ x y B) : IsSmallestCommonBall ℬ y x B :=
  ⟨h.1, h.2.2.1, h.2.1, fun C hC hy hx ↦ h.2.2.2 C hC hx hy⟩

end IsSmallestCommonBall

/-- In an ultrametric pseudometric space, if `ℬ` is a family of closed balls containing
`Metric.closedBall x (dist x y)`, then `Metric.closedBall x (dist x y)` is the smallest common ball
in `ℬ` containing `x` and `y`. -/
theorem isSmallestCommonBall_closedBall_dist {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] {ℬ : Set (Set X)}
    (hℬ : ∀ C ∈ ℬ, ∃ z : X, ∃ r : ℝ, C = Metric.closedBall z r)
    {x y : X} (hxy : Metric.closedBall x (dist x y) ∈ ℬ) :
    IsSmallestCommonBall ℬ x y (Metric.closedBall x (dist x y)) := by
  refine ⟨hxy, ?_, ?_, ?_⟩
  · simp [dist_nonneg]
  · simp [dist_comm]
  · intro C hC hxC hyC w hw
    obtain ⟨z, r, rfl⟩ := hℬ C hC
    simp only [Metric.mem_closedBall] at hxC hyC hw ⊢
    have hxy_le : dist x y ≤ r :=
      (IsUltrametricDist.dist_triangle_max x z y).trans
        (max_le hxC (by simpa [dist_comm] using hyC))
    exact (IsUltrametricDist.dist_triangle_max w x z).trans (max_le (hw.trans hxy_le) hxC)

end SmallestCommonBall

section LearningSystem

/-- An intrinsic $p$-adic learning system on a complete ultrametric Borel space `X` with
parameter space `Θ`, bundling the admissible family of positive-radius closed information balls,
an initial probability measure, and the parametrized measure-evolution operator. -/
@[ext]
structure IntrinsicLearningSystem (X Θ : Type*) [MetricSpace X] [CompleteSpace X]
    [IsUltrametricDist X] [MeasurableSpace X] [BorelSpace X] where
  /-- Hierarchical family of admissible information balls. -/
  balls : Set (Set X)
  /-- Every admissible ball is a closed metric ball of strictly positive radius. -/
  isClosedBall : ∀ B ∈ balls, ∃ x : X, ∃ r > 0, B = Metric.closedBall x r
  /-- Initial information-state probability measure. -/
  initialMeasure : ProbabilityMeasure X
  /-- Parametrized hierarchical evolution operator on probability measures. -/
  evolution : Θ → ProbabilityMeasure X → ProbabilityMeasure X

namespace IntrinsicLearningSystem

variable {X Θ : Type*} [MetricSpace X] [CompleteSpace X] [IsUltrametricDist X]
  [MeasurableSpace X] [BorelSpace X]

/-- Every admissible ball of an `IntrinsicLearningSystem` is clopen. -/
theorem isClopen_of_mem_balls (sys : IntrinsicLearningSystem X Θ) {B : Set X}
    (hB : B ∈ sys.balls) : IsClopen B := by
  obtain ⟨x, r, hr, rfl⟩ := sys.isClosedBall B hB
  exact IsUltrametricDist.isClopen_closedBall x hr.ne'

/-- Every admissible ball of an `IntrinsicLearningSystem` is Borel measurable. -/
theorem measurableSet_of_mem_balls (sys : IntrinsicLearningSystem X Θ) {B : Set X}
    (hB : B ∈ sys.balls) : MeasurableSet B :=
  (sys.isClopen_of_mem_balls hB).isClosed.measurableSet

end IntrinsicLearningSystem

section Trajectory

variable {X Θ : Type*} [MetricSpace X] [CompleteSpace X] [IsUltrametricDist X]
  [MeasurableSpace X] [BorelSpace X]

/-- Discrete-time learning trajectory `(μ_t)_{t ≥ 0}` of an intrinsic learning system `sys` under
a parameter schedule `θ : ℕ → Θ`, defined recursively by `μ_0 = sys.initialMeasure` and
`μ_{t+1} = sys.evolution (θ t) μ_t`. -/
def learningTrajectory (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ) :
    ℕ → ProbabilityMeasure X :=
  Nat.rec sys.initialMeasure fun t acc ↦ sys.evolution (θ t) acc

/-- Unfolding equation for `learningTrajectory`. -/
theorem learningTrajectory_def (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ) :
    learningTrajectory sys θ =
      Nat.rec sys.initialMeasure fun t acc ↦ sys.evolution (θ t) acc := rfl

/-- Initial value of `learningTrajectory` at time `0`. -/
@[simp, grind =]
theorem learningTrajectory_zero (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ) :
    learningTrajectory sys θ 0 = sys.initialMeasure := rfl

/-- Recursive step of `learningTrajectory` at time `t + 1`. -/
@[simp, grind =]
theorem learningTrajectory_succ (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ) (t : ℕ) :
    learningTrajectory sys θ (t + 1) = sys.evolution (θ t) (learningTrajectory sys θ t) := rfl

/-- Time-shift (cocycle) property of `learningTrajectory`. -/
theorem learningTrajectory_add (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ) (t s : ℕ) :
    learningTrajectory sys θ (t + s) =
      learningTrajectory { sys with initialMeasure := learningTrajectory sys θ t }
        (fun k ↦ θ (t + k)) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, learningTrajectory_succ, ih]
    rfl

/-- `LearnsRelativeTo sys θ I t` holds when the trajectory under schedule `θ` strictly increases
the information functional `I` from step `t` to step `t + 1`. -/
def LearnsRelativeTo (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ)
    (I : ProbabilityMeasure X → ℝ) (t : ℕ) : Prop :=
  I (learningTrajectory sys θ t) < I (learningTrajectory sys θ (t + 1))

/-- Unfolding equation for `LearnsRelativeTo`. -/
theorem learnsRelativeTo_def (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ)
    (I : ProbabilityMeasure X → ℝ) (t : ℕ) :
    LearnsRelativeTo sys θ I t =
      (I (learningTrajectory sys θ t) < I (learningTrajectory sys θ (t + 1))) := rfl

/-- Equivalence characterization of `LearnsRelativeTo`. -/
@[simp, grind =]
theorem learnsRelativeTo_iff (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ)
    (I : ProbabilityMeasure X → ℝ) (t : ℕ) :
    LearnsRelativeTo sys θ I t ↔
      I (learningTrajectory sys θ t) < I (learningTrajectory sys θ (t + 1)) := Iff.rfl

end Trajectory

section IntrinsicFunctional

/-- A real-valued functional `I : ProbabilityMeasure X → ℝ` is intrinsic if it is invariant under
pushforward by every isometric bijection `f : X ≃ᵢ X`. -/
def IsIntrinsicFunctional (X : Type*) [MetricSpace X] [MeasurableSpace X]
    (I : ProbabilityMeasure X → ℝ) : Prop :=
  ∀ (f : X ≃ᵢ X) (μ : ProbabilityMeasure X), I (μ.map f) = I μ

/-- Every constant functional on probability measures is intrinsic. -/
theorem isIntrinsicFunctional_const (X : Type*) [MetricSpace X] [MeasurableSpace X]
    (c : ℝ) : IsIntrinsicFunctional X (fun _ ↦ c) :=
  fun _ _ ↦ rfl

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Unfolding equation for `IsIntrinsicFunctional`. -/
theorem isIntrinsicFunctional_def (I : ProbabilityMeasure X → ℝ) :
    IsIntrinsicFunctional X I =
      (∀ (f : X ≃ᵢ X) (μ : ProbabilityMeasure X), I (μ.map f) = I μ) := rfl

/-- Equivalence characterization of `IsIntrinsicFunctional`. -/
@[simp, grind =]
theorem isIntrinsicFunctional_iff (I : ProbabilityMeasure X → ℝ) :
    IsIntrinsicFunctional X I ↔
      ∀ (f : X ≃ᵢ X) (μ : ProbabilityMeasure X), I (μ.map f) = I μ := Iff.rfl

/-- Evaluation of an intrinsic functional at an isometry pushforward measure. -/
theorem IsIntrinsicFunctional.apply_map {I : ProbabilityMeasure X → ℝ}
    (hI : IsIntrinsicFunctional X I) (f : X ≃ᵢ X) (μ : ProbabilityMeasure X) :
    I (μ.map f) = I μ :=
  hI f μ

/-- The sum of two intrinsic functionals is intrinsic. -/
theorem isIntrinsicFunctional_add {I₁ I₂ : ProbabilityMeasure X → ℝ}
    (h₁ : IsIntrinsicFunctional X I₁) (h₂ : IsIntrinsicFunctional X I₂) :
    IsIntrinsicFunctional X (fun μ ↦ I₁ μ + I₂ μ) :=
  fun f μ ↦ by dsimp only; rw [h₁ f μ, h₂ f μ]

/-- A scalar multiple of an intrinsic functional is intrinsic. -/
theorem isIntrinsicFunctional_smul (c : ℝ) {I : ProbabilityMeasure X → ℝ}
    (h : IsIntrinsicFunctional X I) :
    IsIntrinsicFunctional X (fun μ ↦ c * I μ) :=
  fun f μ ↦ by dsimp only; rw [h f μ]

/-- Post-composition of an intrinsic functional with any real function `φ : ℝ → ℝ` is intrinsic. -/
theorem isIntrinsicFunctional_comp_real (φ : ℝ → ℝ) {I : ProbabilityMeasure X → ℝ}
    (h : IsIntrinsicFunctional X I) :
    IsIntrinsicFunctional X (fun μ ↦ φ (I μ)) :=
  fun f μ ↦ by dsimp only; rw [h f μ]

/-- **General Isometry-Permuted Partition Functional Criterion**: any functional of the form
`fun μ ↦ ∑ B ∈ F, g (μ B)` over a finite measurable family `F : Finset (Set X)` such that every
isometric bijection `f : X ≃ᵢ X` induces a permutation `e : F ≃ F` satisfying
`f ⁻¹' B.1 = (e B).1` is an intrinsic functional. -/
theorem isIntrinsicFunctional_of_ballPartition [BorelSpace X]
    {F : Finset (Set X)} (hF : ∀ B ∈ F, MeasurableSet B)
    (g : ℝ≥0 → ℝ) {I : ProbabilityMeasure X → ℝ}
    (hI : ∀ μ : ProbabilityMeasure X, I μ = ∑ B ∈ F, g (μ B))
    (hperm : ∀ f : X ≃ᵢ X, ∃ e : F ≃ F, ∀ B : F, f ⁻¹' B.1 = (e B).1) :
    IsIntrinsicFunctional X I := by
  intro f μ
  rw [hI (μ.map f), hI μ]
  obtain ⟨e, he⟩ := hperm f
  have hf_meas : AEMeasurable f μ := f.continuous.measurable.aemeasurable
  calc
    ∑ B ∈ F, g ((μ.map f) B)
      = ∑ B ∈ F, g (μ (f ⁻¹' B)) := by
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [ProbabilityMeasure.map_apply μ hf_meas (hF B hB)]
    _ = ∑ B : F, g (μ (f ⁻¹' B.1)) :=
        (Finset.sum_coe_sort F (fun B ↦ g (μ (f ⁻¹' B)))).symm
    _ = ∑ B : F, g (μ (e B).1) := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [he B]
    _ = ∑ B : F, g (μ B.1) :=
        Fintype.sum_equiv e (fun B ↦ g (μ (e B).1)) (fun B ↦ g (μ B.1)) fun _ ↦ rfl
    _ = ∑ B ∈ F, g (μ B) :=
        Finset.sum_coe_sort F (fun B ↦ g (μ B))

/-- Specialization of `isIntrinsicFunctional_of_ballPartition` when the finite measurable family
`F` is closed under preimages by every isometric bijection `f : X ≃ᵢ X`. -/
theorem isIntrinsicFunctional_of_ballPartition_preimage [BorelSpace X]
    {F : Finset (Set X)} (hF : ∀ B ∈ F, MeasurableSet B)
    (g : ℝ≥0 → ℝ) {I : ProbabilityMeasure X → ℝ}
    (hI : ∀ μ : ProbabilityMeasure X, I μ = ∑ B ∈ F, g (μ B))
    (hpre : ∀ f : X ≃ᵢ X, ∀ B ∈ F, f ⁻¹' B ∈ F) :
    IsIntrinsicFunctional X I := by
  refine isIntrinsicFunctional_of_ballPartition hF g hI fun f ↦ ?_
  let φ : F → F := fun B ↦ ⟨f ⁻¹' B.1, hpre f B.1 B.2⟩
  have hφ_inj : Function.Injective φ := fun B₁ B₂ h ↦ by
    have hset : f ⁻¹' B₁.1 = f ⁻¹' B₂.1 := congrArg Subtype.val h
    exact Subtype.ext (Set.preimage_injective.mpr f.surjective hset)
  exact ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj), fun _ ↦ rfl⟩

end IntrinsicFunctional

section ObservationClosure

/-- Pushforward of an information-state probability measure along an observation, representation,
or implementation map `Φ : X → Y`. -/
noncomputable def observationPushforward {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (Φ : X → Y) (μ : ProbabilityMeasure X) : ProbabilityMeasure Y :=
  μ.map Φ

/-- Unfolding equation for `observationPushforward`. -/
theorem observationPushforward_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (Φ : X → Y) (μ : ProbabilityMeasure X) :
    observationPushforward Φ μ = μ.map Φ := rfl

/-- Evaluation of an observation pushforward on a measurable set. -/
@[simp, grind =]
theorem observationPushforward_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Φ : X → Y} (hΦ : Measurable Φ) (μ : ProbabilityMeasure X)
    {s : Set Y} (hs : MeasurableSet s) :
    observationPushforward Φ μ s = μ (Φ ⁻¹' s) :=
  ProbabilityMeasure.map_apply μ hΦ.aemeasurable hs

/-- Pushing forward along the identity map leaves a probability measure unchanged. -/
@[simp, grind =]
theorem observationPushforward_id {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) :
    observationPushforward id μ = μ :=
  ProbabilityMeasure.toMeasure_injective Measure.map_id

/-- Functorial composition of observation pushforwards along measurable maps. -/
theorem observationPushforward_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {Φ : X → Y} {Ψ : Y → Z} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (μ : ProbabilityMeasure X) :
    observationPushforward Ψ (observationPushforward Φ μ) = observationPushforward (Ψ ∘ Φ) μ :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hΨ hΦ)

/-- Evaluating the observation pushforward of a learning trajectory on a measurable observation set
reduces to evaluating the intrinsic learning trajectory on the preimage set. -/
theorem observationPushforward_learningTrajectory {X Y Θ : Type*}
    [MetricSpace X] [CompleteSpace X] [IsUltrametricDist X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ)
    {Φ : X → Y} (hΦ : Measurable Φ) (t : ℕ) {s : Set Y} (hs : MeasurableSet s) :
    observationPushforward Φ (learningTrajectory sys θ t) s =
      learningTrajectory sys θ t (Φ ⁻¹' s) :=
  observationPushforward_apply hΦ (learningTrajectory sys θ t) hs

/-- Initial step of the observation pushforward along a learning trajectory. -/
theorem observationPushforward_learningTrajectory_zero {X Y Θ : Type*}
    [MetricSpace X] [CompleteSpace X] [IsUltrametricDist X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ) (Φ : X → Y) :
    observationPushforward Φ (learningTrajectory sys θ 0) =
      observationPushforward Φ sys.initialMeasure := rfl

/-- Recursive step of the observation pushforward along a learning trajectory. -/
theorem observationPushforward_learningTrajectory_succ {X Y Θ : Type*}
    [MetricSpace X] [CompleteSpace X] [IsUltrametricDist X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] (sys : IntrinsicLearningSystem X Θ) (θ : ℕ → Θ) (Φ : X → Y) (t : ℕ) :
    observationPushforward Φ (learningTrajectory sys θ (t + 1)) =
      observationPushforward Φ (sys.evolution (θ t) (learningTrajectory sys θ t)) := rfl

/-- If a map `π : X → Y` intertwines the initial measures and evolution operators of two
intrinsic learning systems `sys` and `sys'`, then it intertwines their learning trajectories at
every time step `t`. -/
theorem learningTrajectory_map_of_comm {X Y Θ : Type*}
    [MetricSpace X] [CompleteSpace X] [IsUltrametricDist X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [IsUltrametricDist Y] [MeasurableSpace Y] [BorelSpace Y]
    (sys : IntrinsicLearningSystem X Θ) (sys' : IntrinsicLearningSystem Y Θ)
    (π : X → Y)
    (hinit : sys.initialMeasure.map π = sys'.initialMeasure)
    (hevol : ∀ (a : Θ) (μ : ProbabilityMeasure X),
      (sys.evolution a μ).map π = sys'.evolution a (μ.map π))
    (θ : ℕ → Θ) (t : ℕ) :
    (learningTrajectory sys θ t).map π = learningTrajectory sys' θ t := by
  induction t with
  | zero => simp [hinit]
  | succ t ih => simp only [learningTrajectory_succ, hevol, ih]

/-- Under an intertwining map `π : X → Y` preserving the information criteria
(`I' (μ.map π) = I μ`), learning relative to `I` in `sys` is equivalent to learning relative to
`I'` in `sys'`. -/
theorem learnsRelativeTo_iff_of_comm {X Y Θ : Type*}
    [MetricSpace X] [CompleteSpace X] [IsUltrametricDist X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [IsUltrametricDist Y] [MeasurableSpace Y] [BorelSpace Y]
    (sys : IntrinsicLearningSystem X Θ) (sys' : IntrinsicLearningSystem Y Θ)
    (π : X → Y)
    (hinit : sys.initialMeasure.map π = sys'.initialMeasure)
    (hevol : ∀ (a : Θ) (μ : ProbabilityMeasure X),
      (sys.evolution a μ).map π = sys'.evolution a (μ.map π))
    (I : ProbabilityMeasure X → ℝ) (I' : ProbabilityMeasure Y → ℝ)
    (hI : ∀ μ : ProbabilityMeasure X, I' (μ.map π) = I μ)
    (θ : ℕ → Θ) (t : ℕ) :
    LearnsRelativeTo sys θ I t ↔ LearnsRelativeTo sys' θ I' t := by
  simp only [learnsRelativeTo_iff,
    ← learningTrajectory_map_of_comm sys sys' π hinit hevol θ t,
    ← learningTrajectory_map_of_comm sys sys' π hinit hevol θ (t + 1),
    hI]

end ObservationClosure

end LearningSystem

section SanityChecks

private lemma padicTwo_mem_closedBall_zero_or_one (x : ℤ_[2]) :
    x ∈ Metric.closedBall (0 : ℤ_[2]) ((2 : ℝ) ^ (-1 : ℤ)) ∨
      x ∈ Metric.closedBall (1 : ℤ_[2]) ((2 : ℝ) ^ (-1 : ℤ)) := by
  have hz : PadicInt.toZMod x = 0 ∨ PadicInt.toZMod x = 1 := by
    have hv : (PadicInt.toZMod x).val < 2 := ZMod.val_lt _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h0 | h1
    · left
      rw [← ZMod.natCast_zmod_val (PadicInt.toZMod x), Nat.lt_one_iff.mp h0, Nat.cast_zero]
    · right
      rw [← ZMod.natCast_zmod_val (PadicInt.toZMod x), h1, Nat.cast_one]
  rcases hz with h0 | h1
  · left
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx : x ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
      rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p (p := 2), ← PadicInt.ker_toZMod,
        RingHom.mem_ker]
      exact h0
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x 1).mpr hx
  · right
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hx : x - 1 ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
      rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p (p := 2), ← PadicInt.ker_toZMod,
        RingHom.mem_ker, map_sub, map_one, h1, sub_self]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow (x - 1) 1).mpr hx

example :
    let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
    let _ : BorelSpace ℤ_[2] := ⟨rfl⟩
    ∃ (sys : IntrinsicLearningSystem ℤ_[2] Bool) (θ : ℕ → Bool)
      (I : ProbabilityMeasure ℤ_[2] → ℝ),
      IsIntrinsicFunctional ℤ_[2] I ∧ LearnsRelativeTo sys θ I 0 := by
  let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  let _ : BorelSpace ℤ_[2] := ⟨rfl⟩
  let B₀ : InformationBall ℤ_[2] 2 := ⟨0, 1⟩
  let B₁ : InformationBall ℤ_[2] 2 := ⟨1, 1⟩
  let F : Finset (Set ℤ_[2]) := {B₀.toSet, B₁.toSet}
  have hF : ∀ B ∈ F, MeasurableSet B := by
    intro B hB
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact B₀.measurableSet_toSet
    · exact B₁.measurableSet_toSet
  let I : ProbabilityMeasure ℤ_[2] → ℝ := fun μ ↦ 1 - ∑ B ∈ F, ((μ B : ℝ≥0) : ℝ) ^ 2
  have hI_intr : IsIntrinsicFunctional ℤ_[2] I := by
    refine isIntrinsicFunctional_comp_real (fun s ↦ 1 - s) ?_
    refine isIntrinsicFunctional_of_ballPartition_preimage hF
      (fun r ↦ (r : ℝ) ^ 2) (fun _ ↦ rfl) ?_
    intro f B hB
    have hpre_eq : ∀ c : ℤ_[2], f ⁻¹' (⟨c, 1⟩ : InformationBall ℤ_[2] 2).toSet ∈ F := by
      intro c
      rw [InformationBall.preimage_toSet]
      change Metric.closedBall (f.symm c) ((2 : ℝ) ^ (-1 : ℤ)) ∈ F
      rcases padicTwo_mem_closedBall_zero_or_one (f.symm c) with hc0 | hc1
      · have heq := (IsUltrametricDist.closedBall_eq_of_mem hc0).symm
        rw [heq]
        exact Finset.mem_insert_self _ _
      · have heq := (IsUltrametricDist.closedBall_eq_of_mem hc1).symm
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact hpre_eq 0
    · exact hpre_eq 1
  let μ₀ : ProbabilityMeasure ℤ_[2] := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  let μ₁ : ProbabilityMeasure ℤ_[2] :=
    ⟨(1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1, by
      refine ⟨?_⟩
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
      exact ENNReal.inv_two_add_inv_two⟩
  let sys : IntrinsicLearningSystem ℤ_[2] Bool :=
    { balls := {B | ∃ (c : ℤ_[2]) (k : ℤ), B = (⟨c, k⟩ : InformationBall ℤ_[2] 2).toSet}
      isClosedBall := by
        rintro B ⟨c, k, rfl⟩
        exact ⟨c, (2 : ℝ) ^ (-k), zpow_pos two_pos _, rfl⟩
      initialMeasure := μ₀
      evolution := fun b _ ↦ if b then μ₁ else μ₀ }
  refine ⟨sys, fun _ ↦ true, I, hI_intr, ?_⟩
  rw [learnsRelativeTo_iff, learningTrajectory_zero, learningTrajectory_succ]
  have hB₀1 : B₀.toSet ≠ B₁.toSet := by
    intro heq
    have hmem : (1 : ℤ_[2]) ∈ B₀.toSet := by
      rw [heq]
      exact B₁.center_mem_toSet
    rw [InformationBall.mem_toSet_iff, dist_zero_right, norm_one] at hmem
    norm_num at hmem
  have h0B₀ : (0 : ℤ_[2]) ∈ B₀.toSet := B₀.center_mem_toSet
  have h1B₁ : (1 : ℤ_[2]) ∈ B₁.toSet := B₁.center_mem_toSet
  have h0nB₁ : (0 : ℤ_[2]) ∉ B₁.toSet := by
    rw [InformationBall.mem_toSet_iff, dist_zero_left, norm_one]
    norm_num
  have h1nB₀ : (1 : ℤ_[2]) ∉ B₀.toSet := by
    rw [InformationBall.mem_toSet_iff, dist_zero_right, norm_one]
    norm_num
  have hμ₀_B₀ : μ₀ B₀.toSet = 1 := by
    apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_one]
    simp [μ₀, Measure.dirac_apply' _ B₀.measurableSet_toSet, h0B₀]
  have hμ₀_B₁ : μ₀ B₁.toSet = 0 := by
    rw [ProbabilityMeasure.null_iff_toMeasure_null]
    simp [μ₀, Measure.dirac_apply' _ B₁.measurableSet_toSet, h0nB₁]
  have hμ₁_B₀ : (μ₁ B₀.toSet : ℝ) = 1 / 2 := by
    have hcoe : (μ₁ B₀.toSet : ENNReal) = (1 / 2 : ENNReal) := by
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      simp [μ₁, Measure.dirac_apply' _ B₀.measurableSet_toSet, h0B₀, h1nB₀]
    have hnn : μ₁ B₀.toSet = 1 / 2 := by
      apply ENNReal.coe_injective
      simpa using hcoe
    simp [hnn]
  have hμ₁_B₁ : (μ₁ B₁.toSet : ℝ) = 1 / 2 := by
    have hcoe : (μ₁ B₁.toSet : ENNReal) = (1 / 2 : ENNReal) := by
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      simp [μ₁, Measure.dirac_apply' _ B₁.measurableSet_toSet, h0nB₁, h1B₁]
    have hnn : μ₁ B₁.toSet = 1 / 2 := by
      apply ENNReal.coe_injective
      simpa using hcoe
    simp [hnn]
  have hsum₀ : I μ₀ = 0 := by
    simp only [I, F, Finset.sum_pair hB₀1, hμ₀_B₀, hμ₀_B₁]
    norm_num
  have hsum₁ : I (sys.evolution true μ₀) = 1 / 2 := by
    change I μ₁ = 1 / 2
    simp only [I, F, Finset.sum_pair hB₀1, hμ₁_B₀, hμ₁_B₁]
    norm_num
  rw [hsum₀, hsum₁]
  norm_num

example (p : ℕ) [Fact p.Prime] :
    let ℬ : Set (Set ℤ_[p]) :=
      {B | ∃ (c : ℤ_[p]) (k : ℤ), B = (⟨c, k⟩ : InformationBall ℤ_[p] p).toSet}
    IsSmallestCommonBall ℬ 0 1 (Metric.closedBall (0 : ℤ_[p]) (dist (0 : ℤ_[p]) 1)) := by
  intro ℬ
  refine isSmallestCommonBall_closedBall_dist ?_ ?_
  · rintro B ⟨c, k, rfl⟩
    exact ⟨c, (p : ℝ) ^ (-k), rfl⟩
  · refine ⟨0, 0, ?_⟩
    simp [InformationBall.toSet_def, dist_zero_left]

end SanityChecks

end PadicLearning
