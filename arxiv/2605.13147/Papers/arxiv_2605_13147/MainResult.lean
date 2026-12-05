module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, "On fixed point results in
   metric spaces for large triangle-perimeter contractions", arXiv:2605.13147,
   https://arxiv.org/abs/2605.13147v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13147.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexample, Main Fixed-Point Theorem, and Uniqueness Criterion

Formalization under standard Lean axioms of the three-point counterexample refuting the fixed-
point claim of Mesmouli, Iambor, and Hassan (2026), Popescu's fixed-point theorem for large
triangle-perimeter contractions without periodic points of minimal period $2$ admitting a bounded
Picard orbit, and the uniqueness criterion for Picard iterations converging strictly to their limit
from Section 3 (up to Remark 3.1) of Ovidiu Popescu, *"On fixed point results in metric spaces for
large triangle-perimeter contractions"* (`arXiv:2605.13147v1`).

## Main declarations

- `Papers.arxiv_2605_13147.threePointRealSet`,
  `Papers.arxiv_2605_13147.instCompleteSpaceThreePointRealSet`,
  `Papers.arxiv_2605_13147.three_le_card_threePointRealSet`,
  `Papers.arxiv_2605_13147.zeroThreePoint`, `Papers.arxiv_2605_13147.oneThreePoint`,
  `Papers.arxiv_2605_13147.twoThreePoint`,
  `Papers.arxiv_2605_13147.mesmouliCounterexampleMap`: the complete three-point subspace
  $X = \{0, 1, 2\} \subset \mathbb{R}$ and the self-mapping $T(0) = 1$, $T(1) = 0$, $T(2) = 1$.
- `Papers.arxiv_2605_13147.trianglePerimeter_threePointRealSet`,
  `Papers.arxiv_2605_13147.trianglePerimeter_mesmouliCounterexampleMap`,
  `Papers.arxiv_2605_13147.isTrianglePerimeterContractionWith_mesmouliCounterexampleMap`,
  `Papers.arxiv_2605_13147.isLargeTrianglePerimeterContraction_mesmouliCounterexampleMap`,
  `Papers.arxiv_2605_13147.bounded_orbit_mesmouliCounterexampleMap`,
  `Papers.arxiv_2605_13147.minimalPeriod_mesmouliCounterexampleMap_zero`,
  `Papers.arxiv_2605_13147.not_isFixedPt_mesmouliCounterexampleMap`,
  `Papers.arxiv_2605_13147.fixedPoints_mesmouliCounterexampleMap_eq_empty`,
  `Papers.arxiv_2605_13147.not_forall_mesmouli_exists_isFixedPt`,
  `Papers.arxiv_2605_13147.not_forall_mesmouli_fixed_point_claim`: verification that $T$ is a
  fixed-point-free large triangle-perimeter contraction with bounded orbits and a periodic point of
  minimal period $2$, refuting the fixed-point claim of Mesmouli et al. (2026).
- `IsLargeTrianglePerimeterContraction.strictAnti_trianglePerimeter_iterate`,
  `IsLargeTrianglePerimeterContraction.injective_iterate_of_not_isFixedPt`,
  `IsLargeTrianglePerimeterContraction.cauchySeq_iterate_of_bdd_orbit`,
  `IsLargeTrianglePerimeterContraction.isFixedPt_of_tendsto_iterate`,
  `IsLargeTrianglePerimeterContraction.eq_or_eq_or_eq_of_isFixedPt`,
  `IsLargeTrianglePerimeterContraction.encard_fixedPoints_le_two`,
  `IsLargeTrianglePerimeterContraction.finite_fixedPoints`,
  `IsLargeTrianglePerimeterContraction.ncard_fixedPoints_le_two`,
  `IsLargeTrianglePerimeterContraction.exists_isFixedPt_tendsto_iterate_of_bdd_orbit`,
  `IsLargeTrianglePerimeterContraction.exists_isFixedPt_of_bdd_orbit`,
  `IsLargeTrianglePerimeterContraction.exists_isFixedPt_and_encard_le_two`,
  `IsLargeTrianglePerimeterContraction.exists_isFixedPt_and_ncard_le_two`
  (in `Papers.arxiv_2605_13147`): Popescu's main fixed-point theorem and its full four-step proof
  architecture (orbit perimeter decay and injectivity, Cauchy property under bounded orbits, fixed-
  point property of orbit limits, and the sharp two-point bound on $\mathrm{Fix}(T)$).
- `IsLargeTrianglePerimeterContraction.injective_iterate_of_tendsto_ne`,
  `IsLargeTrianglePerimeterContraction.isFixedPt_and_unique_of_tendsto_iterate_ne`,
  `IsLargeTrianglePerimeterContraction.existsUnique_isFixedPt_of_tendsto_iterate_ne`
  (in `Papers.arxiv_2605_13147`): uniqueness of the fixed point whenever a Picard iteration
  converges to a limit $x^*$ while avoiding $x^*$ at every step.
- `Papers.arxiv_2605_13147.exists_complete_isLargeTrianglePerimeterContraction_two_fixedPoints`:
  sharpness witness showing that the upper bound $|\mathrm{Fix}(T)| \le 2$ is attained on a
  complete metric space with `3 ≤ ENat.card X`.

## Source correspondence

- Source file: `Large_triangles.tex` (`arXiv:2605.13147v1`),
  Section 2 lines 161–167 and Section 3 lines 201–286.
- Theorem 2.3 (lines 163–167, quoted false claim of Mesmouli et al., 2026) and Example 3.1
  (lines 205–211): `threePointRealSet`, `mesmouliCounterexampleMap`,
  `trianglePerimeter_threePointRealSet`, `trianglePerimeter_mesmouliCounterexampleMap`,
  `isTrianglePerimeterContractionWith_mesmouliCounterexampleMap`,
  `isLargeTrianglePerimeterContraction_mesmouliCounterexampleMap`,
  `bounded_orbit_mesmouliCounterexampleMap`, `minimalPeriod_mesmouliCounterexampleMap_zero`,
  `not_isFixedPt_mesmouliCounterexampleMap`, `fixedPoints_mesmouliCounterexampleMap_eq_empty`,
  `not_forall_mesmouli_exists_isFixedPt`, `not_forall_mesmouli_fixed_point_claim`.
- Theorem 3.1 statement (lines 215–217): `exists_isFixedPt_and_ncard_le_two`,
  `exists_isFixedPt_and_encard_le_two`, `exists_isFixedPt_of_bdd_orbit`, and
  `exists_isFixedPt_tendsto_iterate_of_bdd_orbit` inside `IsLargeTrianglePerimeterContraction`
  (proved without requiring the redundant cardinality hypothesis `3 ≤ ENat.card X`, since the
  bounded-orbit hypothesis supplies a base point $x_0 \in X$).
- Theorem 3.1 proof Step 1 (lines 220–233, strict monotonicity of $P_n$ and orbit injectivity):
  `IsLargeTrianglePerimeterContraction.strictAnti_trianglePerimeter_iterate`,
  `IsLargeTrianglePerimeterContraction.injective_iterate_of_not_isFixedPt`.
- Theorem 3.1 proof Step 2 (lines 235–261, Cauchy property of bounded Picard orbits):
  `IsLargeTrianglePerimeterContraction.cauchySeq_iterate_of_bdd_orbit`.
- Theorem 3.1 proof Step 3 (lines 263–270, orbit limit is a fixed point, taking $n \ge n_0 + 1$
  when $x^* = x_{n_0}$ on line 267):
  `IsLargeTrianglePerimeterContraction.isFixedPt_of_tendsto_iterate`.
- Theorem 3.1 proof Step 4 (lines 271–275, $|\mathrm{Fix}(T)| \le 2$):
  `IsLargeTrianglePerimeterContraction.eq_or_eq_or_eq_of_isFixedPt`,
  `IsLargeTrianglePerimeterContraction.encard_fixedPoints_le_two`,
  `IsLargeTrianglePerimeterContraction.finite_fixedPoints`,
  `IsLargeTrianglePerimeterContraction.ncard_fixedPoints_le_two`, together with sharpness witness
  `exists_complete_isLargeTrianglePerimeterContraction_two_fixedPoints`.
- Remark 3.1 (lines 278–286):
  `IsLargeTrianglePerimeterContraction.injective_iterate_of_tendsto_ne`,
  `IsLargeTrianglePerimeterContraction.isFixedPt_and_unique_of_tendsto_iterate_ne`,
  `IsLargeTrianglePerimeterContraction.existsUnique_isFixedPt_of_tendsto_iterate_ne`.

## Formalization Notes

None in Section 3 (the inherited pairwise-distinctness convention for Definition 2.3 is documented
in `Papers/arxiv_2605_13147/Preliminaries.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2605_13147

open Set Filter Function
open scoped Topology NNReal

/-! ### Three-point counterexample refuting the unconditioned fixed-point claim -/

/-- The three-point subset $\{0, 1, 2\} \subset \mathbb{R}$, equipped with the induced Euclidean
metric $d(x, y) = |x - y|$. -/
def threePointRealSet : Set ℝ :=
  {0, 1, 2}

/-- Explicit definitional formula for `threePointRealSet`. -/
lemma threePointRealSet_def : threePointRealSet = ({0, 1, 2} : Set ℝ) :=
  rfl

/-- Membership characterization for `threePointRealSet`. -/
@[simp, grind =]
lemma mem_threePointRealSet_iff {x : ℝ} :
    x ∈ threePointRealSet ↔ x = 0 ∨ x = 1 ∨ x = 2 := by
  simp [threePointRealSet_def]

/-- The three-point subset $\{0, 1, 2\} \subset \mathbb{R}$ is closed in $\mathbb{R}$. -/
theorem isClosed_threePointRealSet : IsClosed threePointRealSet := by
  rw [threePointRealSet_def]
  exact (((Set.finite_singleton (2 : ℝ)).insert 1).insert 0).isClosed

/-- As a closed subset of $\mathbb{R}$, `threePointRealSet` is a complete metric space. -/
instance instCompleteSpaceThreePointRealSet : CompleteSpace threePointRealSet :=
  isClosed_threePointRealSet.completeSpace_coe

/-- The vertex $0 \in \{0, 1, 2\}$. -/
def zeroThreePoint : threePointRealSet :=
  ⟨0, by simp⟩

/-- Explicit definitional formula for `zeroThreePoint`. -/
lemma zeroThreePoint_def : zeroThreePoint = ⟨0, by simp⟩ :=
  rfl

/-- Underlying real coordinate `(zeroThreePoint : ℝ) = 0`. -/
@[simp, grind =]
lemma coe_zeroThreePoint : (zeroThreePoint : ℝ) = 0 :=
  rfl

/-- The vertex $1 \in \{0, 1, 2\}$. -/
def oneThreePoint : threePointRealSet :=
  ⟨1, by simp⟩

/-- Explicit definitional formula for `oneThreePoint`. -/
lemma oneThreePoint_def : oneThreePoint = ⟨1, by simp⟩ :=
  rfl

/-- Underlying real coordinate `(oneThreePoint : ℝ) = 1`. -/
@[simp, grind =]
lemma coe_oneThreePoint : (oneThreePoint : ℝ) = 1 :=
  rfl

/-- The vertex $2 \in \{0, 1, 2\}$. -/
def twoThreePoint : threePointRealSet :=
  ⟨2, by simp⟩

/-- Explicit definitional formula for `twoThreePoint`. -/
lemma twoThreePoint_def : twoThreePoint = ⟨2, by simp⟩ :=
  rfl

/-- Underlying real coordinate `(twoThreePoint : ℝ) = 2`. -/
@[simp, grind =]
lemma coe_twoThreePoint : (twoThreePoint : ℝ) = 2 :=
  rfl

/-- Exhaustive three-element case decomposition for points of `threePointRealSet`. -/
theorem eq_zero_or_one_or_two_threePointRealSet (x : threePointRealSet) :
    x = zeroThreePoint ∨ x = oneThreePoint ∨ x = twoThreePoint := by
  rcases mem_threePointRealSet_iff.mp x.2 with h0 | h1 | h2
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Or.inl (Subtype.ext h1))
  · exact Or.inr (Or.inr (Subtype.ext h2))

/-- The subspace `threePointRealSet` has at least three elements
(`3 ≤ ENat.card threePointRealSet`). -/
theorem three_le_card_threePointRealSet : 3 ≤ ENat.card threePointRealSet := by
  refine exists_three_pairwise_ne_of_three_le_card.mpr
    ⟨zeroThreePoint, oneThreePoint, twoThreePoint, ?_, ?_, ?_⟩ <;>
    (intro h; apply congrArg Subtype.val at h; norm_num at h)

/-- Counterexample self-map $T : \{0, 1, 2\} \to \{0, 1, 2\}$ defined by $T(0) = 1$, $T(1) = 0$,
and $T(2) = 1$. -/
noncomputable def mesmouliCounterexampleMap (x : threePointRealSet) : threePointRealSet :=
  if (x : ℝ) = 1 then zeroThreePoint else oneThreePoint

/-- Explicit definitional formula for `mesmouliCounterexampleMap`. -/
lemma mesmouliCounterexampleMap_def (x : threePointRealSet) :
    mesmouliCounterexampleMap x = if (x : ℝ) = 1 then zeroThreePoint else oneThreePoint :=
  rfl

/-- Real-coordinate formula `(mesmouliCounterexampleMap x : ℝ) = if (x : ℝ) = 1 then 0 else 1`. -/
lemma coe_mesmouliCounterexampleMap (x : threePointRealSet) :
    (mesmouliCounterexampleMap x : ℝ) = if (x : ℝ) = 1 then 0 else 1 := by
  rw [mesmouliCounterexampleMap_def]
  split_ifs <;> rfl

/-- Evaluation `mesmouliCounterexampleMap zeroThreePoint = oneThreePoint` ($T(0) = 1$). -/
@[simp, grind =]
lemma mesmouliCounterexampleMap_zero :
    mesmouliCounterexampleMap zeroThreePoint = oneThreePoint := by
  rw [mesmouliCounterexampleMap_def, coe_zeroThreePoint]
  split_ifs with h
  · norm_num at h
  · rfl

/-- Evaluation `mesmouliCounterexampleMap oneThreePoint = zeroThreePoint` ($T(1) = 0$). -/
@[simp, grind =]
lemma mesmouliCounterexampleMap_one :
    mesmouliCounterexampleMap oneThreePoint = zeroThreePoint := by
  rw [mesmouliCounterexampleMap_def, coe_oneThreePoint]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Evaluation `mesmouliCounterexampleMap twoThreePoint = oneThreePoint` ($T(2) = 1$). -/
@[simp, grind =]
lemma mesmouliCounterexampleMap_two :
    mesmouliCounterexampleMap twoThreePoint = oneThreePoint := by
  rw [mesmouliCounterexampleMap_def, coe_twoThreePoint]
  split_ifs with h
  · norm_num at h
  · rfl

/-- The perimeter of the triangle $(0, 1, 2)$ in `threePointRealSet` equals $4$. -/
theorem trianglePerimeter_threePointRealSet :
    trianglePerimeter zeroThreePoint oneThreePoint twoThreePoint = 4 := by
  rw [trianglePerimeter_def, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    coe_zeroThreePoint, coe_oneThreePoint, coe_twoThreePoint,
    Real.dist_eq, Real.dist_eq, Real.dist_eq]
  norm_num

/-- The image triangle $(T(0), T(1), T(2)) = (1, 0, 1)$ under `mesmouliCounterexampleMap` has
perimeter $2$. -/
theorem trianglePerimeter_mesmouliCounterexampleMap :
    trianglePerimeter (mesmouliCounterexampleMap zeroThreePoint)
      (mesmouliCounterexampleMap oneThreePoint)
      (mesmouliCounterexampleMap twoThreePoint) = 2 := by
  rw [mesmouliCounterexampleMap_zero, mesmouliCounterexampleMap_one, mesmouliCounterexampleMap_two,
    trianglePerimeter_self_outer, Subtype.dist_eq, coe_oneThreePoint, coe_zeroThreePoint,
    Real.dist_eq]
  norm_num

/-- `mesmouliCounterexampleMap` is a Petrov uniform triangle-perimeter contraction with constant
$\alpha = 1 / 2$, shrinking the unique nondegenerate triangle perimeter from $4$ to $2$. -/
theorem isTrianglePerimeterContractionWith_mesmouliCounterexampleMap :
    IsTrianglePerimeterContractionWith (1 / 2) mesmouliCounterexampleMap := by
  rw [isTrianglePerimeterContractionWith_iff]
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  rcases eq_zero_or_one_or_two_threePointRealSet x with rfl | rfl | rfl <;>
    rcases eq_zero_or_one_or_two_threePointRealSet y with rfl | rfl | rfl <;>
    rcases eq_zero_or_one_or_two_threePointRealSet z with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | (rw [trianglePerimeter_def, trianglePerimeter_def]
       simp only [mesmouliCounterexampleMap_zero, mesmouliCounterexampleMap_one,
         mesmouliCounterexampleMap_two, Subtype.dist_eq, coe_zeroThreePoint, coe_oneThreePoint,
         coe_twoThreePoint, Real.dist_eq]
       norm_num)

/-- `mesmouliCounterexampleMap` satisfies `IsTrianglePerimeterContraction`. -/
theorem isTrianglePerimeterContraction_mesmouliCounterexampleMap :
    IsTrianglePerimeterContraction mesmouliCounterexampleMap :=
  isTrianglePerimeterContractionWith_mesmouliCounterexampleMap.isTrianglePerimeterContraction

/-- `mesmouliCounterexampleMap` is a large triangle-perimeter contraction on `threePointRealSet`. -/
theorem isLargeTrianglePerimeterContraction_mesmouliCounterexampleMap :
    IsLargeTrianglePerimeterContraction mesmouliCounterexampleMap :=
  IsTrianglePerimeterContractionWith.isLargeTrianglePerimeterContraction
    isTrianglePerimeterContractionWith_mesmouliCounterexampleMap

/-- Every iterate $T^{[n]}(0)$ ($n \ge 1$) of `mesmouliCounterexampleMap` stays within distance $2$
(in fact distance $1$) of `zeroThreePoint`. -/
theorem bounded_orbit_mesmouliCounterexampleMap :
    ∀ n ≥ 1, dist zeroThreePoint (mesmouliCounterexampleMap^[n] zeroThreePoint) ≤ 2 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iterate_succ_apply', mesmouliCounterexampleMap_def]
  split_ifs
  · simp only [dist_self]
    norm_num
  · rw [Subtype.dist_eq, coe_zeroThreePoint, coe_oneThreePoint, Real.dist_eq]
    norm_num

/-- The point `zeroThreePoint` has minimal period $2$ under `mesmouliCounterexampleMap`
($T(0) = 1 \ne 0$ and $T(1) = 0$). -/
theorem minimalPeriod_mesmouliCounterexampleMap_zero :
    Function.minimalPeriod mesmouliCounterexampleMap zeroThreePoint = 2 := by
  rw [Function.minimalPeriod_eq_two_iff, mesmouliCounterexampleMap_zero,
    mesmouliCounterexampleMap_one]
  refine ⟨rfl, fun h ↦ ?_⟩
  have hv : (1 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at hv

/-- `mesmouliCounterexampleMap` has no fixed points on `threePointRealSet`. -/
theorem not_isFixedPt_mesmouliCounterexampleMap :
    ∀ x : threePointRealSet, ¬ Function.IsFixedPt mesmouliCounterexampleMap x := by
  intro x hx
  change mesmouliCounterexampleMap x = x at hx
  rcases eq_zero_or_one_or_two_threePointRealSet x with rfl | rfl | rfl
  · rw [mesmouliCounterexampleMap_zero] at hx
    have hv : (1 : ℝ) = 0 := congrArg Subtype.val hx
    norm_num at hv
  · rw [mesmouliCounterexampleMap_one] at hx
    have hv : (0 : ℝ) = 1 := congrArg Subtype.val hx
    norm_num at hv
  · rw [mesmouliCounterexampleMap_two] at hx
    have hv : (1 : ℝ) = 2 := congrArg Subtype.val hx
    norm_num at hv

/-- The fixed-point set of `mesmouliCounterexampleMap` is empty. -/
theorem fixedPoints_mesmouliCounterexampleMap_eq_empty :
    Function.fixedPoints mesmouliCounterexampleMap = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr not_isFixedPt_mesmouliCounterexampleMap

/-- Refutation of fixed-point existence without period-$2$ exclusion: it is not the case that every
large triangle-perimeter contraction with a bounded orbit on a complete metric space of cardinality
at least $3$ possesses a fixed point. -/
theorem not_forall_mesmouli_exists_isFixedPt :
    ¬ ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (T : X → X),
        3 ≤ ENat.card X →
        IsLargeTrianglePerimeterContraction T →
        (∃ x₀ : X, ∃ L > 0, ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) →
        ∃ p : X, Function.IsFixedPt T p := by
  intro hclaim
  obtain ⟨p, hp⟩ := hclaim threePointRealSet mesmouliCounterexampleMap
    three_le_card_threePointRealSet
    isLargeTrianglePerimeterContraction_mesmouliCounterexampleMap
    ⟨zeroThreePoint, 2, by norm_num, bounded_orbit_mesmouliCounterexampleMap⟩
  exact not_isFixedPt_mesmouliCounterexampleMap p hp

/-- Refutation of the unconditioned unique-fixed-point claim of Mesmouli, Iambor, and Hassan (2026),
demonstrated on $X = \{0, 1, 2\} \subset \mathbb{R}$ via `mesmouliCounterexampleMap`. -/
theorem not_forall_mesmouli_fixed_point_claim :
    ¬ ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (T : X → X),
        3 ≤ ENat.card X →
        IsLargeTrianglePerimeterContraction T →
        (∃ x₀ : X, ∃ L > 0, ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) →
        ∃! p : X, Function.IsFixedPt T p := by
  intro hclaim
  refine not_forall_mesmouli_exists_isFixedPt fun X _ _ T hcard hT hbdd ↦ ?_
  obtain ⟨p, hp, _⟩ := hclaim X T hcard hT hbdd
  exact ⟨p, hp⟩

/-! ### Main fixed-point theorem and uniqueness remark for large triangle-perimeter contractions -/

namespace IsLargeTrianglePerimeterContraction

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- Along any fixed-point-free Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ of a large triangle-perimeter
contraction without periodic points of minimal period $2$, the sequence of consecutive triangle
perimeters $P_n = p(T^{[n]}(x_0), T^{[n+1]}(x_0), T^{[n+2]}(x_0))$ is strictly decreasing. -/
theorem strictAnti_trianglePerimeter_iterate (hT : IsLargeTrianglePerimeterContraction T)
    {x₀ : X} (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x₀))
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) :
    StrictAnti (fun n ↦ trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀)) :=
  strictAnti_triple_of_not_isFixedPt_of_minimalPeriod_ne_two
    (fun _ _ _ hxy hyz hxz ↦ hT.trianglePerimeter_lt hxy hyz hxz) hfix hper

/-- Any fixed-point-free Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ of a large triangle-perimeter
contraction without periodic points of minimal period $2$ consists of pairwise distinct points. -/
theorem injective_iterate_of_not_isFixedPt (hT : IsLargeTrianglePerimeterContraction T)
    {x₀ : X} (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x₀))
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) :
    Injective (fun n ↦ T^[n] x₀) :=
  injective_iterate_of_strictAnti_triple (hT.strictAnti_trianglePerimeter_iterate hfix hper)

private lemma trianglePerimeter_iterate_add_le_pow_mul
    (hT : IsLargeTrianglePerimeterContraction T) {x₀ : X}
    (hinj : Injective (fun k : ℕ ↦ T^[k] x₀)) {ε₀ δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hbound : ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      ε₀ / 3 ≤ max (dist x y) (max (dist y z) (dist x z)) →
        trianglePerimeter (T x) (T y) (T z) ≤ δ * trianglePerimeter x y z)
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ k : ℕ, ε₀ ≤ trianglePerimeter (T^[d + k + 1] x₀) (T^[d + k] x₀) (T^[k] x₀) →
      trianglePerimeter (T^[d + k + 1] x₀) (T^[d + k] x₀) (T^[k] x₀) ≤
        δ ^ k * trianglePerimeter (T^[d + 1] x₀) (T^[d] x₀) x₀
  | 0, _ => by simp
  | k + 1, hε_succ => by
    have hidx₁ : d + (k + 1) + 1 = (d + k + 1) + 1 := by omega
    have hidx₂ : d + (k + 1) = (d + k) + 1 := by omega
    have hstep_eq :
        trianglePerimeter (T^[d + (k + 1) + 1] x₀) (T^[d + (k + 1)] x₀) (T^[k + 1] x₀) =
          trianglePerimeter (T (T^[d + k + 1] x₀)) (T (T^[d + k] x₀)) (T (T^[k] x₀)) := by
      rw [hidx₁, hidx₂, iterate_succ_apply', iterate_succ_apply', iterate_succ_apply']
    have hne₁₂ : T^[d + k + 1] x₀ ≠ T^[d + k] x₀ := fun h ↦ by
      have hk : d + k + 1 = d + k := hinj h
      omega
    have hne₂₃ : T^[d + k] x₀ ≠ T^[k] x₀ := fun h ↦ by
      have hk : d + k = k := hinj h
      omega
    have hne₁₃ : T^[d + k + 1] x₀ ≠ T^[k] x₀ := fun h ↦ by
      have hk : d + k + 1 = k := hinj h
      omega
    have hlt_prev :
        trianglePerimeter (T (T^[d + k + 1] x₀)) (T (T^[d + k] x₀)) (T (T^[k] x₀)) <
          trianglePerimeter (T^[d + k + 1] x₀) (T^[d + k] x₀) (T^[k] x₀) :=
      hT.trianglePerimeter_lt hne₁₂ hne₂₃ hne₁₃
    have hε_prev : ε₀ ≤ trianglePerimeter (T^[d + k + 1] x₀) (T^[d + k] x₀) (T^[k] x₀) := by
      rw [hstep_eq] at hε_succ
      exact hε_succ.trans hlt_prev.le
    have hmax : ε₀ / 3 ≤ max (dist (T^[d + k + 1] x₀) (T^[d + k] x₀))
        (max (dist (T^[d + k] x₀) (T^[k] x₀)) (dist (T^[d + k + 1] x₀) (T^[k] x₀))) := by
      have hdiv : ε₀ / 3 ≤
          trianglePerimeter (T^[d + k + 1] x₀) (T^[d + k] x₀) (T^[k] x₀) / 3 := by
        linarith
      exact hdiv.trans (div_three_le_max_dist _ _ _)
    have hih : trianglePerimeter (T^[d + k + 1] x₀) (T^[d + k] x₀) (T^[k] x₀) ≤
        δ ^ k * trianglePerimeter (T^[d + 1] x₀) (T^[d] x₀) x₀ :=
      trianglePerimeter_iterate_add_le_pow_mul hT hinj hδ₀ hbound hd k hε_prev
    calc trianglePerimeter (T^[d + (k + 1) + 1] x₀) (T^[d + (k + 1)] x₀) (T^[k + 1] x₀)
        = trianglePerimeter (T (T^[d + k + 1] x₀)) (T (T^[d + k] x₀)) (T (T^[k] x₀)) := hstep_eq
      _ ≤ δ * trianglePerimeter (T^[d + k + 1] x₀) (T^[d + k] x₀) (T^[k] x₀) :=
          hbound hne₁₂ hne₂₃ hne₁₃ hmax
      _ ≤ δ * (δ ^ k * trianglePerimeter (T^[d + 1] x₀) (T^[d] x₀) x₀) :=
          mul_le_mul_of_nonneg_left hih hδ₀
      _ = δ ^ (k + 1) * trianglePerimeter (T^[d + 1] x₀) (T^[d] x₀) x₀ := by
          rw [pow_succ', mul_assoc]

/-- Among any three fixed points of a large triangle-perimeter contraction, at least two coincide.
-/
theorem eq_or_eq_or_eq_of_isFixedPt (hT : IsLargeTrianglePerimeterContraction T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨hxy, hyz, hxz⟩ := h
  have hlt : trianglePerimeter (T x) (T y) (T z) < trianglePerimeter x y z :=
    hT.trianglePerimeter_lt hxy hyz hxz
  rw [hx.eq, hy.eq, hz.eq] at hlt
  exact lt_irrefl _ hlt

/-- Every large triangle-perimeter contraction has at most two fixed points
(`(fixedPoints T).encard ≤ 2`). -/
theorem encard_fixedPoints_le_two (hT : IsLargeTrianglePerimeterContraction T) :
    (fixedPoints T).encard ≤ 2 :=
  encard_le_two_of_forall_eq_or_eq_or_eq fun _ _ _ hx hy hz ↦
    hT.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- The fixed-point set of any large triangle-perimeter contraction is finite. -/
theorem finite_fixedPoints (hT : IsLargeTrianglePerimeterContraction T) :
    (fixedPoints T).Finite :=
  Set.finite_of_encard_le_coe hT.encard_fixedPoints_le_two

/-- Natural-number fixed-point cardinality bound `(fixedPoints T).ncard ≤ 2` for any large
triangle-perimeter contraction. -/
theorem ncard_fixedPoints_le_two (hT : IsLargeTrianglePerimeterContraction T) :
    (fixedPoints T).ncard ≤ 2 := by
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hT.encard_fixedPoints_le_two

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- If $T : X \to X$ is a large triangle-perimeter contraction on a metric space without periodic
points of minimal period $2$, and the Picard orbit of $x_0$ satisfies $d(x_0, T^{[n]}(x_0)) \le L$
for some $L > 0$ and all $n \ge 1$, then $(T^{[n]}(x_0))_{n \ge 0}$ is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_bdd_orbit {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T)
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) {x₀ : X} {L : ℝ}
    (hL : 0 < L) (hbdd : ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  by_cases hfix : ∃ n₀ : ℕ, IsFixedPt T (T^[n₀] x₀)
  · obtain ⟨n₀, hn₀⟩ := hfix
    have hconst : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 (T^[n₀] x₀)) :=
      tendsto_atTop_of_eventually_const (i₀ := n₀) fun m hm ↦ by
        have hmn : m = (m - n₀) + n₀ := (Nat.sub_add_cancel hm).symm
        rw [hmn, iterate_add_apply, hn₀.iterate]
    exact hconst.cauchySeq
  · push Not at hfix
    have hinj : Injective (fun n ↦ T^[n] x₀) :=
      hT.injective_iterate_of_not_isFixedPt hfix hper
    by_contra hnot
    rw [Metric.cauchySeq_iff] at hnot
    push Not at hnot
    obtain ⟨ε₀, hε₀, hfar⟩ := hnot
    obtain ⟨δ, hδ₀, hδ₁, hbound⟩ :=
      hT.exists_delta (div_pos hε₀ (by norm_num : (0 : ℝ) < 3))
    have h4L : 0 < 4 * L := by linarith
    have hpow : Tendsto (fun k : ℕ ↦ δ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀.le hδ₁
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow (ε₀ / (4 * L)) (div_pos hε₀ h4L)
    obtain ⟨m, hmN, n, hnN, hmn⟩ := hfar N
    have hne : m ≠ n := by
      rintro rfl
      rw [dist_self] at hmn
      linarith
    let n' : ℕ := min m n
    let m' : ℕ := max m n
    have hn'N : N ≤ n' := le_min hmN hnN
    have hlt : n' < m' := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa only [n', m', min_eq_left hlt.le, max_eq_right hlt.le] using hlt
      · simpa only [n', m', min_eq_right hgt.le, max_eq_left hgt.le] using hgt
    have hdist_eq : dist (T^[m'] x₀) (T^[n'] x₀) = dist (T^[m] x₀) (T^[n] x₀) := by
      rcases le_total m n with hle | hge
      · simp only [n', m', min_eq_left hle, max_eq_right hle, dist_comm]
      · simp only [n', m', min_eq_right hge, max_eq_left hge]
    let d : ℕ := m' - n'
    have hd_ge : 1 ≤ d := by omega
    have hdn' : d + n' = m' := Nat.sub_add_cancel hlt.le
    have hε_perim :
        ε₀ ≤ trianglePerimeter (T^[d + n' + 1] x₀) (T^[d + n'] x₀) (T^[n'] x₀) := by
      have hdist_dn' : ε₀ ≤ dist (T^[d + n'] x₀) (T^[n'] x₀) := by
        rw [hdn', hdist_eq]
        exact hmn
      exact hdist_dn'.trans
        (dist_le_trianglePerimeter_middle (T^[d + n' + 1] x₀) (T^[d + n'] x₀) (T^[n'] x₀))
    have hiter_le :
        trianglePerimeter (T^[d + n' + 1] x₀) (T^[d + n'] x₀) (T^[n'] x₀) ≤
          δ ^ n' * trianglePerimeter (T^[d + 1] x₀) (T^[d] x₀) x₀ :=
      hT.trianglePerimeter_iterate_add_le_pow_mul hinj hδ₀.le hbound hd_ge n' hε_perim
    have hd_bdd₁ : dist (T^[d + 1] x₀) x₀ ≤ L := by
      rw [dist_comm]
      exact hbdd (d + 1) (by omega)
    have hd_bdd₀ : dist (T^[d] x₀) x₀ ≤ L := by
      rw [dist_comm]
      exact hbdd d hd_ge
    have hbase_le : trianglePerimeter (T^[d + 1] x₀) (T^[d] x₀) x₀ ≤ 4 * L := by
      have htri : dist (T^[d + 1] x₀) (T^[d] x₀) ≤
          dist (T^[d + 1] x₀) x₀ + dist x₀ (T^[d] x₀) :=
        dist_triangle (T^[d + 1] x₀) x₀ (T^[d] x₀)
      have hsymm : dist x₀ (T^[d] x₀) = dist (T^[d] x₀) x₀ := dist_comm _ _
      rw [trianglePerimeter_def]
      linarith
    have hδn'_lt : δ ^ n' < ε₀ / (4 * L) := by
      have hdist_pow : dist (δ ^ n') 0 < ε₀ / (4 * L) := hN n' hn'N
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hδ₀ n')] using hdist_pow
    have hprod_lt : δ ^ n' * (4 * L) < ε₀ := (lt_div_iff₀ h4L).mp hδn'_lt
    have hprod_ge : ε₀ ≤ δ ^ n' * (4 * L) :=
      hε_perim.trans
        (hiter_le.trans (mul_le_mul_of_nonneg_left hbase_le (pow_nonneg hδ₀.le n')))
    linarith

private lemma isFixedPt_of_tendsto_iterate_of_eventually_ne {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T) {x₀ x_star : X}
    (hlim : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 x_star)) {N₀ : ℕ}
    (hstep : ∀ n ≥ N₀, T^[n + 1] x₀ ≠ T^[n] x₀)
    (hne : ∀ n ≥ N₀, T^[n] x₀ ≠ x_star) :
    IsFixedPt T x_star := by
  have hlim₁ : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 x_star) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hlhs : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T x_star)) atTop
      (𝓝 (dist x_star (T x_star))) :=
    hlim₁.dist tendsto_const_nhds
  have hrhs : Tendsto (fun n ↦ trianglePerimeter (T^[n + 1] x₀) (T^[n] x₀) x_star) atTop
      (𝓝 0) := by
    have hprod : Tendsto (fun n ↦ (T^[n + 1] x₀, T^[n] x₀, x_star)) atTop
        (𝓝 (x_star, x_star, x_star)) :=
      hlim₁.prodMk_nhds (hlim.prodMk_nhds tendsto_const_nhds)
    simpa only [Function.comp_def, trianglePerimeter_self] using
      (continuous_trianglePerimeter.tendsto (x_star, x_star, x_star)).comp hprod
  have hev : ∀ᶠ n in atTop,
      dist (T^[n + 1] x₀) (T x_star) ≤
        trianglePerimeter (T^[n + 1] x₀) (T^[n] x₀) x_star := by
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hne₁₂ : T^[n + 1] x₀ ≠ T^[n] x₀ := hstep n hn
    have hne₂₃ : T^[n] x₀ ≠ x_star := hne n hn
    have hne₁₃ : T^[n + 1] x₀ ≠ x_star := hne (n + 1) (by omega)
    have hlt : trianglePerimeter (T (T^[n + 1] x₀)) (T (T^[n] x₀)) (T x_star) <
        trianglePerimeter (T^[n + 1] x₀) (T^[n] x₀) x_star :=
      hT.trianglePerimeter_lt hne₁₂ hne₂₃ hne₁₃
    calc dist (T^[n + 1] x₀) (T x_star)
        = dist (T (T^[n] x₀)) (T x_star) := by rw [iterate_succ_apply']
      _ ≤ trianglePerimeter (T (T^[n + 1] x₀)) (T (T^[n] x₀)) (T x_star) :=
          dist_le_trianglePerimeter_middle _ _ _
      _ ≤ trianglePerimeter (T^[n + 1] x₀) (T^[n] x₀) x_star := hlt.le
  have hle_zero : dist x_star (T x_star) ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs hrhs hev
  have heq_zero : dist x_star (T x_star) = 0 :=
    le_antisymm hle_zero dist_nonneg
  exact (dist_eq_zero.mp heq_zero).symm

/-- If $T : X \to X$ is a large triangle-perimeter contraction on a metric space without periodic
points of minimal period $2$ and a Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ converges to $x^*$, then
$x^*$ is a fixed point of $T$. -/
theorem isFixedPt_of_tendsto_iterate {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T)
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) {x₀ x_star : X}
    (hlim : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 x_star)) :
    IsFixedPt T x_star := by
  by_cases hfix : ∃ n₀ : ℕ, IsFixedPt T (T^[n₀] x₀)
  · obtain ⟨n₀, hn₀⟩ := hfix
    have hconst : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 (T^[n₀] x₀)) :=
      tendsto_atTop_of_eventually_const (i₀ := n₀) fun m hm ↦ by
        have hmn : m = (m - n₀) + n₀ := (Nat.sub_add_cancel hm).symm
        rw [hmn, iterate_add_apply, hn₀.iterate]
    have hx_eq : x_star = T^[n₀] x₀ := tendsto_nhds_unique hlim hconst
    exact hx_eq ▸ hn₀
  · push Not at hfix
    have hinj : Injective (fun n ↦ T^[n] x₀) :=
      hT.injective_iterate_of_not_isFixedPt hfix hper
    have hstep : ∀ n : ℕ, T^[n + 1] x₀ ≠ T^[n] x₀ := fun n h ↦ by
      have hk : n + 1 = n := hinj h
      omega
    by_cases hhit : ∃ n₀ : ℕ, T^[n₀] x₀ = x_star
    · obtain ⟨n₀, hn₀⟩ := hhit
      refine hT.isFixedPt_of_tendsto_iterate_of_eventually_ne hlim (N₀ := n₀ + 1)
        (fun n _ ↦ hstep n) fun n hn hnx ↦ ?_
      have heq_idx : n = n₀ := hinj (hnx.trans hn₀.symm)
      omega
    · push Not at hhit
      exact hT.isFixedPt_of_tendsto_iterate_of_eventually_ne hlim (N₀ := 0)
        (fun n _ ↦ hstep n) (fun n _ ↦ hhit n)

/-- On a complete metric space, any bounded Picard orbit of a large triangle-perimeter contraction
without periodic points of minimal period $2$ converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate_of_bdd_orbit [CompleteSpace X] {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T)
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) {x₀ : X}
    (hbdd : ∃ L > 0, ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨L, hL, hL_bdd⟩ := hbdd
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
    (hT.cauchySeq_iterate_of_bdd_orbit hper hL hL_bdd)
  exact ⟨p, hT.isFixedPt_of_tendsto_iterate hper hp, hp⟩

/-- Every large triangle-perimeter contraction on a complete metric space without periodic points of
minimal period $2$ admitting a bounded Picard orbit possesses at least one fixed point. -/
theorem exists_isFixedPt_of_bdd_orbit [CompleteSpace X] {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T)
    (hper : ∀ x : X, minimalPeriod T x ≠ 2)
    (hbdd : ∃ x₀ : X, ∃ L > 0, ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) :
    ∃ p : X, IsFixedPt T p := by
  obtain ⟨x₀, hbdd₀⟩ := hbdd
  obtain ⟨p, hp, _⟩ := hT.exists_isFixedPt_tendsto_iterate_of_bdd_orbit hper hbdd₀
  exact ⟨p, hp⟩

/-- **Popescu's Fixed-Point Theorem** (`encard` form): on a complete metric space, every large
triangle-perimeter contraction without periodic points of minimal period $2$ admitting a bounded
Picard orbit possesses a fixed point and has at most two fixed points
(`(fixedPoints T).encard ≤ 2`). Note that no cardinality lower bound `3 ≤ ENat.card X` is required,
since the bounded-orbit hypothesis already witnesses nonemptiness of $X$. -/
theorem exists_isFixedPt_and_encard_le_two [CompleteSpace X] {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T)
    (hper : ∀ x : X, minimalPeriod T x ≠ 2)
    (hbdd : ∃ x₀ : X, ∃ L > 0, ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).encard ≤ 2 :=
  ⟨hT.exists_isFixedPt_of_bdd_orbit hper hbdd, hT.encard_fixedPoints_le_two⟩

/-- **Popescu's Fixed-Point Theorem** (`ncard` form): on a complete metric space, every large
triangle-perimeter contraction without periodic points of minimal period $2$ admitting a bounded
Picard orbit possesses a fixed point and satisfies `(fixedPoints T).ncard ≤ 2`. -/
theorem exists_isFixedPt_and_ncard_le_two [CompleteSpace X] {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T)
    (hper : ∀ x : X, minimalPeriod T x ≠ 2)
    (hbdd : ∃ x₀ : X, ∃ L > 0, ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).ncard ≤ 2 :=
  ⟨hT.exists_isFixedPt_of_bdd_orbit hper hbdd, hT.ncard_fixedPoints_le_two⟩

/-- If a Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ in a metric space converges to $x^*$ while
$T^{[n]}(x_0) \ne x^*$ for every $n \in \mathbb{N}$, then the orbit $n \mapsto T^{[n]}(x_0)$ is
injective (any repeat would yield a constant periodic subsequence converging to $x^*$). -/
theorem injective_iterate_of_tendsto_ne {T : X → X} {x₀ x_star : X}
    (hlim : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 x_star))
    (hne : ∀ n : ℕ, T^[n] x₀ ≠ x_star) :
    Injective (fun n ↦ T^[n] x₀) := by
  have hlt_imp : ∀ {i j : ℕ}, i < j → T^[i] x₀ ≠ T^[j] x₀ := by
    intro i j hij heq
    let p : ℕ := j - i
    have hp_pos : 0 < p := Nat.sub_pos_of_lt hij
    have hip : T^[i + p] x₀ = T^[i] x₀ := by
      have hsum : i + p = j := Nat.add_sub_of_le hij.le
      rw [hsum]
      exact heq.symm
    have hper_sub : ∀ q : ℕ, T^[i + q * p] x₀ = T^[i] x₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have hidx : i + (q + 1) * p = p + (i + q * p) := by ring
        rw [hidx, iterate_add_apply, ih, ← iterate_add_apply, Nat.add_comm, hip]
    have hmono : StrictMono (fun q : ℕ ↦ i + q * p) := fun a b hab ↦
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hp_pos) i
    have hsub_lim : Tendsto (fun q : ℕ ↦ T^[i + q * p] x₀) atTop (𝓝 x_star) :=
      hlim.comp hmono.tendsto_atTop
    have hconst_lim : Tendsto (fun q : ℕ ↦ T^[i + q * p] x₀) atTop (𝓝 (T^[i] x₀)) := by
      simpa only [hper_sub] using (tendsto_const_nhds (x := T^[i] x₀) (f := atTop))
    exact hne i (tendsto_nhds_unique hconst_lim hsub_lim)
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hlt_imp hlt)
  · rfl
  · exact absurd hij.symm (hlt_imp hgt)

/-- If $T : X \to X$ is a large triangle-perimeter contraction on a metric space and a Picard
iteration $(T^{[n]}(x_0))_{n \ge 0}$ converges to $x^*$ with $T^{[n]}(x_0) \ne x^*$ for every $n$,
then $x^*$ is a fixed point of $T$ and every fixed point of $T$ equals $x^*$. -/
theorem isFixedPt_and_unique_of_tendsto_iterate_ne {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T) {x₀ x_star : X}
    (hlim : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 x_star))
    (hne : ∀ n : ℕ, T^[n] x₀ ≠ x_star) :
    IsFixedPt T x_star ∧ ∀ y : X, IsFixedPt T y → y = x_star := by
  have hinj : Injective (fun n ↦ T^[n] x₀) := injective_iterate_of_tendsto_ne hlim hne
  have hstep : ∀ n : ℕ, T^[n + 1] x₀ ≠ T^[n] x₀ := fun n h ↦ by
    have hk : n + 1 = n := hinj h
    omega
  have hx_fix : IsFixedPt T x_star :=
    hT.isFixedPt_of_tendsto_iterate_of_eventually_ne hlim (N₀ := 0)
      (fun n _ ↦ hstep n) (fun n _ ↦ hne n)
  refine ⟨hx_fix, fun y hy_fix ↦ ?_⟩
  by_contra hyx
  have hxy : x_star ≠ y := Ne.symm hyx
  have hd_pos : 0 < dist x_star y := dist_pos.mpr hxy
  obtain ⟨δ, _, hδ₁, hbound⟩ := hT.exists_delta hd_pos
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (dist x_star y) hd_pos
  have hlim₁ : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 x_star) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hlhs : Tendsto (fun n ↦ trianglePerimeter (T^[n + 1] x₀) x_star y) atTop
      (𝓝 (2 * dist x_star y)) := by
    have hprod : Tendsto (fun n ↦ (T^[n + 1] x₀, x_star, y)) atTop
        (𝓝 (x_star, x_star, y)) :=
      hlim₁.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
    simpa only [Function.comp_def, trianglePerimeter_self_left] using
      (continuous_trianglePerimeter.tendsto (x_star, x_star, y)).comp hprod
  have hrhs : Tendsto (fun n ↦ δ * trianglePerimeter (T^[n] x₀) x_star y) atTop
      (𝓝 (δ * (2 * dist x_star y))) := by
    have hprod : Tendsto (fun n ↦ (T^[n] x₀, x_star, y)) atTop
        (𝓝 (x_star, x_star, y)) :=
      hlim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
    have hperim : Tendsto (fun n ↦ trianglePerimeter (T^[n] x₀) x_star y) atTop
        (𝓝 (2 * dist x_star y)) := by
      simpa only [Function.comp_def, trianglePerimeter_self_left] using
        (continuous_trianglePerimeter.tendsto (x_star, x_star, y)).comp hprod
    exact hperim.const_mul δ
  have hev : ∀ᶠ n in atTop,
      trianglePerimeter (T^[n + 1] x₀) x_star y ≤
        δ * trianglePerimeter (T^[n] x₀) x_star y := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist_lt : dist (T^[n] x₀) x_star < dist x_star y := hN n hn
    have hny : T^[n] x₀ ≠ y := fun h ↦ by
      rw [h, dist_comm] at hdist_lt
      exact lt_irrefl _ hdist_lt
    have hmax : dist x_star y ≤
        max (dist (T^[n] x₀) x_star) (max (dist x_star y) (dist (T^[n] x₀) y)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hstep_le :
        trianglePerimeter (T (T^[n] x₀)) (T x_star) (T y) ≤
          δ * trianglePerimeter (T^[n] x₀) x_star y :=
      hbound (hne n) hxy hny hmax
    simpa only [iterate_succ_apply', hx_fix.eq, hy_fix.eq] using hstep_le
  have hlim_le : 2 * dist x_star y ≤ δ * (2 * dist x_star y) :=
    le_of_tendsto_of_tendsto hlhs hrhs hev
  nlinarith

/-- **Uniqueness criterion for strictly approaching Picard iterations**: if $T : X \to X$ is a large
triangle-perimeter contraction on a metric space admitting a Picard iteration $(T^{[n]}(x_0))$ that
converges to $x^*$ with $T^{[n]}(x_0) \ne x^*$ for every $n \in \mathbb{N}$, then $T$ possesses a
unique fixed point. -/
theorem existsUnique_isFixedPt_of_tendsto_iterate_ne {T : X → X}
    (hT : IsLargeTrianglePerimeterContraction T)
    (hiter : ∃ x₀ x_star : X, Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 x_star) ∧
      ∀ n : ℕ, T^[n] x₀ ≠ x_star) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀, x_star, hlim, hne⟩ := hiter
  obtain ⟨hx_fix, huniq⟩ := hT.isFixedPt_and_unique_of_tendsto_iterate_ne hlim hne
  exact ⟨x_star, hx_fix, huniq⟩

end Metric

end IsLargeTrianglePerimeterContraction

/-- Sharpness witness for the upper bound $|\mathrm{Fix}(T)| \le 2$ in Popescu's fixed-point
theorem: there exists a compact complete metric space $X$ with `3 ≤ ENat.card X` and a large
triangle-perimeter contraction $T : X \to X$ without periodic points of minimal period $2$, with
bounded Picard orbits, whose fixed-point set has cardinality exactly $2$. -/
theorem exists_complete_isLargeTrianglePerimeterContraction_two_fixedPoints :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      3 ≤ ENat.card X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsLargeTrianglePerimeterContraction X m.toPseudoMetricSpace T ∧
        (∀ x : X, minimalPeriod T x ≠ 2) ∧
        (∃ x₀ : X, ∃ L > 0, ∀ n ≥ 1, @dist X m.toDist x₀ (T^[n] x₀) ≤ L) ∧
        (fixedPoints T).ncard = 2 := by
  refine ⟨EquilateralThreePoint, inferInstance, equilateralTwoFixedMap, ?_, inferInstance,
    IsTrianglePerimeterContractionWith.isLargeTrianglePerimeterContraction
      isTrianglePerimeterContractionWith_equilateralTwoFixedMap,
    minimalPeriod_ne_two_equilateralTwoFixedMap,
    ⟨.a, 1, by norm_num, fun n _ ↦ ?_⟩,
    ncard_fixedPoints_equilateralTwoFixedMap⟩
  · exact exists_three_pairwise_ne_of_three_le_card.mpr
      ⟨.a, .b, .c, by decide, by decide, by decide⟩
  · rw [EquilateralThreePoint.dist_eq]
    split_ifs <;> norm_num

end Papers.arxiv_2605_13147
