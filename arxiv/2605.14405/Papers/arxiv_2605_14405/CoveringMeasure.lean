module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hyuk Ko, Andrus Giraldo, Deok-Sun Lee,
   "Watch your neighbors: Training statistically accurate chaotic systems with local phase space
   information", arXiv:2605.14405 (v1), https://arxiv.org/abs/2605.14405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Local-to-Global Covering Measure Uniqueness and Pushforward Invariance

Formalization of the measure-theoretic foundations for neighborhood-based training of chaotic
dynamical systems from Joon-Hyuk Ko, Andrus Giraldo, and Deok-Sun Lee,
*"Watch your neighbors: Training statistically accurate chaotic systems with local phase space
information"* (`arXiv:2605.14405v1`).

## Main declarations

- **Covering uniqueness (`\label{theo:1}`, Appendix E)**:
  - `restrict_eq_iff_forall_subset`: equivalence between equality of restricted measures
    `ν₁.restrict B = ν₂.restrict B` on a measurable set `B` and agreement `ν₁ C = ν₂ C` on all
    measurable subsets `C ⊆ B`.
  - `measure_eq_of_restrict_cover_eq`: global equality `ν₁ = ν₂` of measures vanishing outside a
    measurable set `A` whenever `ν₁.restrict (B j) = ν₂.restrict (B j)` across a countable
    measurable cover `{B j}` of `A`, proved via sequential disjointification
    `C 0 := A ∩ B 0`, `C (n + 1) := (A ∩ B (n + 1)) \ ⋃ k ≤ n, B k` and `measure_iUnion`.
  - `theorem_1`: finite-measure statement matching the main covering theorem in the paper.
  - `measure_eq_of_restrict_finCover_eq` and `theorem_1_finCover`: finite-cover versions indexed
    by `Fin P`.
- **Local-to-global pushforward invariance (Section 4)**:
  - `image_cover_of_subset_image`, `measurableSet_image_of_measurableEquiv`, and
    `measurableSet_image_of_homeomorph`: transport of measurable covers under dynamics.
  - `measure_compl_eq_zero_of_restrict_cover_eq` and
    `measure_compl_eq_zero_of_measurePreserving`: automatic vanishing of `ν Aᶜ` for any measure
    `ν` with `ν univ = μ univ` matching `(Measure.map φ μ).restrict (B j)` on a cover of `A`.
  - `map_eq_of_restrict_image_cover_eq`, `measurePreserving_of_restrict_image_cover_eq`,
    `map_iterate_eq_of_restrict_image_cover_eq`, `map_eq_of_restrict_finImage_cover_eq`,
    `measurePreserving_of_restrict_finImage_cover_eq`, and
    `map_iterate_eq_of_restrict_finImage_cover_eq`: recovery of
    `Measure.map φ_θ μ = Measure.map φ μ`, `MeasurePreserving φ_θ μ μ`, and
    `Measure.map (φ_θ^[n]) μ = μ` from agreement on the evolved cover `{φ '' U_i}`.
  - `map_eq_of_map_restrict_cover_eq`, `map_eq_of_map_restrict_equiv_cover_eq`,
    `measurePreserving_of_map_restrict_cover_eq`, and `map_eq_of_map_restrict_finCover_eq`:
    pushforward-of-restriction invariance for measurable embeddings and measurable equivalences.
  - `map_eq_of_evolved_cover_eq`, `measurePreserving_of_evolved_cover_eq`,
    `map_eq_of_evolved_finCover_eq`, and `measurePreserving_of_evolved_finCover_eq`: local
    pushforward invariance when evolved cover sets satisfy `φ_θ '' U_i = φ '' U_i`.
- **Annular neighborhoods, 3D Euclidean non-vacuity witness, and sharpness**:
  - `annularNeighborhood`, `annularNeighborhood_def`, `mem_annularNeighborhood_iff`,
    `annularNeighborhood_eq_ball_sdiff_closedBall`, `isOpen_annularNeighborhood`,
    `measurableSet_annularNeighborhood`, and `nonempty_annularNeighborhood`.
  - `exists_finiteAnnularCover_surrogate_eq`: concrete witness on `EuclideanSpace ℝ (Fin 3)` with
    a compact invariant set covered by three open annular neighborhoods, an invariant probability
    measure, a nontrivial orthogonal linear isometry, and a distinct continuous surrogate map.
  - `exists_ne_of_restrict_cover_eq_without_compl_null`: sharpness counterexample showing that
    omitting `ν₁ Aᶜ = 0` invalidates covering uniqueness.

## Source correspondence

- `neurips_2026.tex`:
  - Theorem 1 and Appendix E:
    `restrict_eq_iff_forall_subset`, `measure_eq_of_restrict_cover_eq`, `theorem_1`,
    `measure_eq_of_restrict_finCover_eq`, `theorem_1_finCover`.
  - Section 4, Eq. `\label{eqn: local objective}` and surrounding analysis:
    `image_cover_of_subset_image`, `measurableSet_image_of_measurableEquiv`,
    `measurableSet_image_of_homeomorph`, `measure_compl_eq_zero_of_restrict_cover_eq`,
    `measure_compl_eq_zero_of_measurePreserving`, `map_eq_of_restrict_image_cover_eq`,
    `measurePreserving_of_restrict_image_cover_eq`, `map_iterate_eq_of_restrict_image_cover_eq`,
    `map_eq_of_restrict_finImage_cover_eq`, `measurePreserving_of_restrict_finImage_cover_eq`,
    `map_iterate_eq_of_restrict_finImage_cover_eq`, `map_eq_of_map_restrict_cover_eq`,
    `map_eq_of_map_restrict_equiv_cover_eq`, `measurePreserving_of_map_restrict_cover_eq`,
    `map_eq_of_map_restrict_finCover_eq`, `map_eq_of_evolved_cover_eq`,
    `measurePreserving_of_evolved_cover_eq`, `map_eq_of_evolved_finCover_eq`,
    `measurePreserving_of_evolved_finCover_eq`.
  - Section 4, annular phase-space neighborhoods and Figure 1b: `annularNeighborhood` and its
    topological,
    measurability, and nonemptiness API.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2605_14405

/-! ### Part 1: Covering Measure Uniqueness -/

section CoveringUniqueness

private def disjointifyCover {X : Type*} (A : Set X) (B : ℕ → Set X) : ℕ → Set X
  | 0 => A ∩ B 0
  | n + 1 => (A ∩ B (n + 1)) \ ⋃ k ≤ n, B k

private lemma disjointifyCover_subset {X : Type*} (A : Set X) (B : ℕ → Set X) (n : ℕ) :
    disjointifyCover A B n ⊆ B n := by
  cases n with
  | zero => exact inter_subset_right
  | succ n => exact sdiff_subset.trans inter_subset_right

private lemma disjointifyCover_subset_left {X : Type*} (A : Set X) (B : ℕ → Set X) (n : ℕ) :
    disjointifyCover A B n ⊆ A := by
  cases n with
  | zero => exact inter_subset_left
  | succ n => exact sdiff_subset.trans inter_subset_left

private lemma measurableSet_disjointifyCover {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) {B : ℕ → Set X} (hB : ∀ j, MeasurableSet (B j))
    (n : ℕ) : MeasurableSet (disjointifyCover A B n) := by
  cases n with
  | zero => exact hA.inter (hB 0)
  | succ n =>
    exact (hA.inter (hB (n + 1))).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hB k)

private lemma pairwiseDisjoint_disjointifyCover {X : Type*} (A : Set X) (B : ℕ → Set X) :
    Pairwise fun m n => Disjoint (disjointifyCover A B m) (disjointifyCover A B n) := by
  have hlt : ∀ m n : ℕ, m < n →
      Disjoint (disjointifyCover A B m) (disjointifyCover A B n) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    rw [disjoint_left]
    intro x hxm hxn
    have hxBm : x ∈ B m := disjointifyCover_subset A B m hxm
    have hx_not : x ∉ ⋃ j ≤ m + k, B j := hxn.2
    exact hx_not (mem_iUnion₂.mpr ⟨m, Nat.le_add_right m k, hxBm⟩)
  intro m n hne
  rcases lt_trichotomy m n with h | rfl | h
  · exact hlt m n h
  · exact (hne rfl).elim
  · exact (hlt n m h).symm

private lemma iUnion_disjointifyCover {X : Type*} {A : Set X} {B : ℕ → Set X}
    (hAB : A ⊆ ⋃ j, B j) : (⋃ n, disjointifyCover A B n) = A := by
  classical
  refine Subset.antisymm (iUnion_subset fun n => disjointifyCover_subset_left A B n) ?_
  intro x hxA
  have hex : ∃ j, x ∈ B j := mem_iUnion.mp (hAB hxA)
  let n : ℕ := Nat.find hex
  have hn : x ∈ B n := Nat.find_spec hex
  refine mem_iUnion.mpr ⟨n, ?_⟩
  cases h : n with
  | zero =>
    rw [h] at hn
    exact ⟨hxA, hn⟩
  | succ k =>
    rw [h] at hn
    refine ⟨⟨hxA, hn⟩, ?_⟩
    rw [mem_iUnion₂]
    push Not
    intro j hj
    have hj_lt : j < n := by omega
    exact Nat.find_min hex hj_lt

/-- Two measures on a measurable space agree when restricted to a measurable set `B` if and only
if they agree on every measurable subset `C ⊆ B`. -/
theorem restrict_eq_iff_forall_subset {X : Type*} [MeasurableSpace X]
    {ν₁ ν₂ : Measure X} {B : Set X} (hB : MeasurableSet B) :
    ν₁.restrict B = ν₂.restrict B ↔
      ∀ C, MeasurableSet C → C ⊆ B → ν₁ C = ν₂ C := by
  constructor
  · intro h C hC hCB
    have h1 : (ν₁.restrict B) C = ν₁ C := by
      rw [Measure.restrict_apply hC, inter_eq_left.mpr hCB]
    have h2 : (ν₂.restrict B) C = ν₂ C := by
      rw [Measure.restrict_apply hC, inter_eq_left.mpr hCB]
    rw [← h1, ← h2, h]
  · intro h
    ext S hS
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    exact h (S ∩ B) (hS.inter hB) inter_subset_right

private lemma measure_inter_eq_of_compl_eq_zero {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {A : Set X} (hA : MeasurableSet A) (hν : ν Aᶜ = 0) (S : Set X) :
    ν (S ∩ A) = ν S := by
  have h_diff : ν (S \ A) = 0 := measure_mono_null (fun _ hx => hx.2) hν
  have h_add := measure_inter_add_sdiff S hA (μ := ν)
  rwa [h_diff, add_zero] at h_add

private lemma measure_eq_tsum_disjointifyCover {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {A : Set X} (hA : MeasurableSet A) (hν : ν Aᶜ = 0)
    {B : ℕ → Set X} (hB : ∀ j, MeasurableSet (B j)) (hAB : A ⊆ ⋃ j, B j)
    {S : Set X} (hS : MeasurableSet S) :
    ν S = ∑' n, ν (S ∩ disjointifyCover A B n) := by
  have hC_meas : ∀ n, MeasurableSet (disjointifyCover A B n) :=
    measurableSet_disjointifyCover hA hB
  have hSC_meas : ∀ n, MeasurableSet (S ∩ disjointifyCover A B n) :=
    fun n => hS.inter (hC_meas n)
  have hSC_disj :
      Pairwise fun m n => Disjoint (S ∩ disjointifyCover A B m) (S ∩ disjointifyCover A B n) := by
    intro m n hmn
    exact (pairwiseDisjoint_disjointifyCover A B hmn).mono inter_subset_right inter_subset_right
  calc
    ν S = ν (S ∩ A) := (measure_inter_eq_of_compl_eq_zero ν hA hν S).symm
    _ = ν (S ∩ ⋃ n, disjointifyCover A B n) := by rw [iUnion_disjointifyCover hAB]
    _ = ν (⋃ n, S ∩ disjointifyCover A B n) := by rw [inter_iUnion]
    _ = ∑' n, ν (S ∩ disjointifyCover A B n) := measure_iUnion hSC_disj hSC_meas

/-- Two measures vanishing outside a measurable set `A` are equal if their restrictions coincide
on every set of a countable measurable cover `{B j}` of `A`. -/
theorem measure_eq_of_restrict_cover_eq {X : Type*} [MeasurableSpace X]
    {ν₁ ν₂ : Measure X} {A : Set X} (hA : MeasurableSet A)
    (hν₁ : ν₁ Aᶜ = 0) (hν₂ : ν₂ Aᶜ = 0)
    {B : ℕ → Set X} (hB : ∀ j, MeasurableSet (B j)) (hAB : A ⊆ ⋃ j, B j)
    (h_eq : ∀ j, ν₁.restrict (B j) = ν₂.restrict (B j)) :
    ν₁ = ν₂ := by
  ext S hS
  rw [measure_eq_tsum_disjointifyCover ν₁ hA hν₁ hB hAB hS,
    measure_eq_tsum_disjointifyCover ν₂ hA hν₂ hB hAB hS]
  refine tsum_congr fun n => ?_
  have hSC_meas : MeasurableSet (S ∩ disjointifyCover A B n) :=
    hS.inter (measurableSet_disjointifyCover hA hB n)
  have hSC_sub : S ∩ disjointifyCover A B n ⊆ B n :=
    inter_subset_right.trans (disjointifyCover_subset A B n)
  exact (restrict_eq_iff_forall_subset (hB n)).mp (h_eq n)
    (S ∩ disjointifyCover A B n) hSC_meas hSC_sub

/-- Two finite measures vanishing outside a measurable set `A` coincide globally whenever they
agree on all measurable subsets of each member of a countable measurable cover `{B j}` of `A`. -/
@[nolint unusedArguments]
theorem theorem_1 {X : Type*} [MeasurableSpace X]
    (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (A : Set X) (hA : MeasurableSet A)
    (hν₁ : ν₁ Aᶜ = 0) (hν₂ : ν₂ Aᶜ = 0)
    (B : ℕ → Set X) (hB : ∀ j, MeasurableSet (B j)) (hAB : A ⊆ ⋃ j, B j)
    (h_eq : ∀ j C, MeasurableSet C → C ⊆ B j → ν₁ C = ν₂ C) :
    ν₁ = ν₂ := by
  refine measure_eq_of_restrict_cover_eq hA hν₁ hν₂ hB hAB fun j => ?_
  exact (restrict_eq_iff_forall_subset (hB j)).mpr (h_eq j)

private def extendFinCover {X : Type*} {P : ℕ} (B : Fin P → Set X) (j : ℕ) : Set X :=
  if h : j < P then B ⟨j, h⟩ else ∅

private lemma measurableSet_extendFinCover {X : Type*} [MeasurableSpace X]
    {P : ℕ} {B : Fin P → Set X} (hB : ∀ i, MeasurableSet (B i)) (j : ℕ) :
    MeasurableSet (extendFinCover B j) := by
  by_cases h : j < P
  · simp [extendFinCover, h, hB]
  · simp [extendFinCover, h]

private lemma subset_iUnion_extendFinCover {X : Type*} {A : Set X} {P : ℕ}
    {B : Fin P → Set X} (hAB : A ⊆ ⋃ i, B i) : A ⊆ ⋃ j, extendFinCover B j := by
  intro x hxA
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAB hxA)
  refine mem_iUnion.mpr ⟨i.val, ?_⟩
  simpa [extendFinCover, i.isLt] using hxi

/-- Finite-cover variant of `measure_eq_of_restrict_cover_eq` for a finite measurable cover
indexed by `Fin P`. -/
theorem measure_eq_of_restrict_finCover_eq {X : Type*} [MeasurableSpace X]
    {ν₁ ν₂ : Measure X} {A : Set X} (hA : MeasurableSet A)
    (hν₁ : ν₁ Aᶜ = 0) (hν₂ : ν₂ Aᶜ = 0)
    {P : ℕ} {B : Fin P → Set X}
    (hB : ∀ i, MeasurableSet (B i)) (hAB : A ⊆ ⋃ i, B i)
    (h_eq : ∀ i, ν₁.restrict (B i) = ν₂.restrict (B i)) :
    ν₁ = ν₂ := by
  refine measure_eq_of_restrict_cover_eq hA hν₁ hν₂
    (measurableSet_extendFinCover hB) (subset_iUnion_extendFinCover hAB) fun j => ?_
  by_cases h : j < P
  · simp [extendFinCover, h, h_eq]
  · simp [extendFinCover, h]

/-- Finite-cover variant of `theorem_1` for a finite measurable cover indexed by `Fin P`. -/
@[nolint unusedArguments]
theorem theorem_1_finCover {X : Type*} [MeasurableSpace X]
    (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (A : Set X) (hA : MeasurableSet A)
    (hν₁ : ν₁ Aᶜ = 0) (hν₂ : ν₂ Aᶜ = 0)
    {P : ℕ} (B : Fin P → Set X) (hB : ∀ i, MeasurableSet (B i)) (hAB : A ⊆ ⋃ i, B i)
    (h_eq : ∀ i C, MeasurableSet C → C ⊆ B i → ν₁ C = ν₂ C) :
    ν₁ = ν₂ := by
  refine measure_eq_of_restrict_finCover_eq hA hν₁ hν₂ hB hAB fun i => ?_
  exact (restrict_eq_iff_forall_subset (hB i)).mpr (h_eq i)

end CoveringUniqueness

/-! ### Part 2: Local-to-Global Pushforward Invariance -/

section PushforwardInvariance

/-- If a family `{U i}` covers `A` and `A ⊆ φ '' A`, then the evolved family `{φ '' U i}` also
covers `A`. -/
theorem image_cover_of_subset_image {X ι : Type*} {A : Set X} {U : ι → Set X}
    {φ : X → X} (hU : A ⊆ ⋃ i, U i) (hA : A ⊆ φ '' A) :
    A ⊆ ⋃ i, φ '' U i := by
  intro x hx
  obtain ⟨y, hyA, rfl⟩ := hA hx
  obtain ⟨i, hyU⟩ := mem_iUnion.mp (hU hyA)
  exact mem_iUnion.mpr ⟨i, y, hyU, rfl⟩

/-- The image of a measurable set under a measurable equivalence is measurable. -/
theorem measurableSet_image_of_measurableEquiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (φ : X ≃ᵐ Y) {U : Set X} (hU : MeasurableSet U) :
    MeasurableSet (φ '' U) :=
  φ.measurableSet_image.mpr hU

/-- The image of a Borel measurable set under a homeomorphism between Borel spaces is
measurable. -/
theorem measurableSet_image_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (φ : X ≃ₜ Y) {U : Set X} (hU : MeasurableSet U) :
    MeasurableSet (φ '' U) :=
  measurableSet_image_of_measurableEquiv φ.toMeasurableEquiv hU

private lemma measure_compl_eq_zero_of_restrict_cover_aux {X : Type*} [MeasurableSpace X]
    {ν₁ ν₂ : Measure X} [IsFiniteMeasure ν₁] {A : Set X} (hA : MeasurableSet A)
    (hν₁ : ν₁ Aᶜ = 0) (h_univ : ν₂ univ = ν₁ univ)
    {B : ℕ → Set X} (hB : ∀ j, MeasurableSet (B j)) (hAB : A ⊆ ⋃ j, B j)
    (h_eq : ∀ j, ν₁.restrict (B j) = ν₂.restrict (B j)) :
    ν₂ Aᶜ = 0 := by
  have hC_meas : ∀ n, MeasurableSet (disjointifyCover A B n) :=
    measurableSet_disjointifyCover hA hB
  have hC_disj :
      Pairwise fun m n => Disjoint (disjointifyCover A B m) (disjointifyCover A B n) :=
    pairwiseDisjoint_disjointifyCover A B
  have h_eq_A : ν₂ A = ν₁ A := by
    calc
      ν₂ A = ν₂ (⋃ n, disjointifyCover A B n) := by rw [iUnion_disjointifyCover hAB]
      _ = ∑' n, ν₂ (disjointifyCover A B n) := measure_iUnion hC_disj hC_meas
      _ = ∑' n, ν₁ (disjointifyCover A B n) := by
        refine tsum_congr fun n => ?_
        exact ((restrict_eq_iff_forall_subset (hB n)).mp (h_eq n)
          (disjointifyCover A B n) (hC_meas n) (disjointifyCover_subset A B n)).symm
      _ = ν₁ (⋃ n, disjointifyCover A B n) := (measure_iUnion hC_disj hC_meas).symm
      _ = ν₁ A := by rw [iUnion_disjointifyCover hAB]
  have hν₁_A : ν₁ A = ν₁ univ := by
    have h_add := measure_add_measure_compl hA (μ := ν₁)
    rwa [hν₁, add_zero] at h_add
  have hν₂_fin : IsFiniteMeasure ν₂ := ⟨by rw [h_univ]; exact measure_lt_top ν₁ univ⟩
  have h_add₂ := measure_add_measure_compl hA (μ := ν₂)
  have h_eq_univ : ν₂ A = ν₂ univ := h_eq_A.trans (hν₁_A.trans h_univ.symm)
  rw [h_eq_univ] at h_add₂
  have h_self : ν₂ univ + ν₂ Aᶜ = ν₂ univ + 0 := by simpa only [add_zero] using h_add₂
  exact (ENNReal.add_right_inj (measure_ne_top ν₂ univ)).mp h_self

/-- If `μ` is a finite measure vanishing outside `A`, `φ` maps `A` into `A`, and `ν` is any
measure with `ν univ = μ univ` whose restrictions agree with `(Measure.map φ μ).restrict (B j)`
across a countable measurable cover `{B j}` of `A`, then `ν Aᶜ = 0` automatically. -/
theorem measure_compl_eq_zero_of_restrict_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ : X → X} (hφ : Measurable φ) (hφA : φ '' A ⊆ A)
    {ν : Measure X} (hν : ν univ = μ univ)
    {B : ℕ → Set X} (hB : ∀ j, MeasurableSet (B j)) (hAB : A ⊆ ⋃ j, B j)
    (h_eq : ∀ j, (Measure.map φ μ).restrict (B j) = ν.restrict (B j)) :
    ν Aᶜ = 0 := by
  have h_map_fin : IsFiniteMeasure (Measure.map φ μ) :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ]; exact measure_lt_top μ univ⟩
  have h_map_compl : (Measure.map φ μ) Aᶜ = 0 := by
    rw [Measure.map_apply hφ hA.compl]
    have h_sub : φ ⁻¹' Aᶜ ⊆ Aᶜ := fun x hx hxA => hx (hφA ⟨x, hxA, rfl⟩)
    exact measure_mono_null h_sub hμA
  have h_map_univ : ν univ = (Measure.map φ μ) univ := by
    rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, hν]
  exact measure_compl_eq_zero_of_restrict_cover_aux hA h_map_compl h_map_univ hB hAB h_eq

/-- Variant of `measure_compl_eq_zero_of_restrict_cover_eq` assuming `MeasurePreserving φ μ μ`
instead of forward invariance `φ '' A ⊆ A`. -/
theorem measure_compl_eq_zero_of_measurePreserving {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ : X → X} (hφ : MeasurePreserving φ μ μ)
    {ν : Measure X} (hν : ν univ = μ univ)
    {B : ℕ → Set X} (hB : ∀ j, MeasurableSet (B j)) (hAB : A ⊆ ⋃ j, B j)
    (h_eq : ∀ j, (Measure.map φ μ).restrict (B j) = ν.restrict (B j)) :
    ν Aᶜ = 0 := by
  have h_map_compl : (Measure.map φ μ) Aᶜ = 0 := by rwa [hφ.map_eq]
  have h_map_univ : ν univ = (Measure.map φ μ) univ := by rw [hφ.map_eq, hν]
  have h_map_fin : IsFiniteMeasure (Measure.map φ μ) := by rw [hφ.map_eq]; infer_instance
  exact measure_compl_eq_zero_of_restrict_cover_aux hA h_map_compl h_map_univ hB hAB h_eq

/-- If `μ` is a finite `φ`-invariant measure supported on `A`, and the pushforward
`Measure.map φ_θ μ` agrees with `Measure.map φ μ` when restricted to each set `φ '' U j` of a
countable measurable cover of `A`, then `Measure.map φ_θ μ = Measure.map φ μ`. -/
theorem map_eq_of_restrict_image_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {U : ℕ → Set X} (hB : ∀ j, MeasurableSet (φ '' U j))
    (hAB : A ⊆ ⋃ j, φ '' U j)
    (h_eq : ∀ j, (Measure.map φ_θ μ).restrict (φ '' U j) =
      (Measure.map φ μ).restrict (φ '' U j)) :
    Measure.map φ_θ μ = Measure.map φ μ := by
  have hφ_compl : (Measure.map φ μ) Aᶜ = 0 := by rwa [hφ.map_eq]
  have h_univ : (Measure.map φ_θ μ) univ = μ univ := by
    rw [Measure.map_apply hφθ MeasurableSet.univ, preimage_univ]
  have hφθ_compl : (Measure.map φ_θ μ) Aᶜ = 0 :=
    measure_compl_eq_zero_of_measurePreserving hA hμA hφ h_univ hB hAB
      fun j => (h_eq j).symm
  exact measure_eq_of_restrict_cover_eq hA hφθ_compl hφ_compl hB hAB h_eq

/-- Under the hypotheses of `map_eq_of_restrict_image_cover_eq`, the surrogate map `φ_θ` also
preserves the physical measure `μ`. -/
theorem measurePreserving_of_restrict_image_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {U : ℕ → Set X} (hB : ∀ j, MeasurableSet (φ '' U j))
    (hAB : A ⊆ ⋃ j, φ '' U j)
    (h_eq : ∀ j, (Measure.map φ_θ μ).restrict (φ '' U j) =
      (Measure.map φ μ).restrict (φ '' U j)) :
    MeasurePreserving φ_θ μ μ :=
  ⟨hφθ, (map_eq_of_restrict_image_cover_eq hA hμA hφ hφθ hB hAB h_eq).trans hφ.map_eq⟩

/-- Under the hypotheses of `map_eq_of_restrict_image_cover_eq`, every `n`-fold iterate `φ_θ^[n]`
preserves `μ`. -/
theorem map_iterate_eq_of_restrict_image_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {U : ℕ → Set X} (hB : ∀ j, MeasurableSet (φ '' U j))
    (hAB : A ⊆ ⋃ j, φ '' U j)
    (h_eq : ∀ j, (Measure.map φ_θ μ).restrict (φ '' U j) =
      (Measure.map φ μ).restrict (φ '' U j)) (n : ℕ) :
    Measure.map (φ_θ^[n]) μ = μ :=
  (measurePreserving_of_restrict_image_cover_eq hA hμA hφ hφθ hB hAB h_eq).iterate n |>.map_eq

/-- Finite-cover variant of `map_eq_of_restrict_image_cover_eq` for a finite cover indexed by
`Fin P`. -/
theorem map_eq_of_restrict_finImage_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {P : ℕ} {U : Fin P → Set X} (hB : ∀ i, MeasurableSet (φ '' U i))
    (hAB : A ⊆ ⋃ i, φ '' U i)
    (h_eq : ∀ i, (Measure.map φ_θ μ).restrict (φ '' U i) =
      (Measure.map φ μ).restrict (φ '' U i)) :
    Measure.map φ_θ μ = Measure.map φ μ := by
  have hφ_compl : (Measure.map φ μ) Aᶜ = 0 := by rwa [hφ.map_eq]
  have h_univ : (Measure.map φ_θ μ) univ = μ univ := by
    rw [Measure.map_apply hφθ MeasurableSet.univ, preimage_univ]
  have hB' : ∀ j, MeasurableSet (extendFinCover (fun i => φ '' U i) j) :=
    measurableSet_extendFinCover hB
  have hAB' : A ⊆ ⋃ j, extendFinCover (fun i => φ '' U i) j :=
    subset_iUnion_extendFinCover hAB
  have h_eq' : ∀ j,
      (Measure.map φ_θ μ).restrict (extendFinCover (fun i => φ '' U i) j) =
      (Measure.map φ μ).restrict (extendFinCover (fun i => φ '' U i) j) := by
    intro j
    by_cases h : j < P
    · simp [extendFinCover, h, h_eq]
    · simp [extendFinCover, h]
  have hφθ_compl : (Measure.map φ_θ μ) Aᶜ = 0 :=
    measure_compl_eq_zero_of_measurePreserving hA hμA hφ h_univ hB' hAB'
      fun j => (h_eq' j).symm
  exact measure_eq_of_restrict_finCover_eq hA hφθ_compl hφ_compl hB hAB h_eq

/-- Finite-cover variant of `measurePreserving_of_restrict_image_cover_eq`. -/
theorem measurePreserving_of_restrict_finImage_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {P : ℕ} {U : Fin P → Set X} (hB : ∀ i, MeasurableSet (φ '' U i))
    (hAB : A ⊆ ⋃ i, φ '' U i)
    (h_eq : ∀ i, (Measure.map φ_θ μ).restrict (φ '' U i) =
      (Measure.map φ μ).restrict (φ '' U i)) :
    MeasurePreserving φ_θ μ μ :=
  ⟨hφθ, (map_eq_of_restrict_finImage_cover_eq hA hμA hφ hφθ hB hAB h_eq).trans hφ.map_eq⟩

/-- Finite-cover variant of `map_iterate_eq_of_restrict_image_cover_eq`. -/
theorem map_iterate_eq_of_restrict_finImage_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {P : ℕ} {U : Fin P → Set X} (hB : ∀ i, MeasurableSet (φ '' U i))
    (hAB : A ⊆ ⋃ i, φ '' U i)
    (h_eq : ∀ i, (Measure.map φ_θ μ).restrict (φ '' U i) =
      (Measure.map φ μ).restrict (φ '' U i)) (n : ℕ) :
    Measure.map (φ_θ^[n]) μ = μ :=
  (measurePreserving_of_restrict_finImage_cover_eq hA hμA hφ hφθ hB hAB h_eq).iterate n |>.map_eq

private lemma map_restrict_union_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {φ φ_θ : X → X}
    (hφ : MeasurableEmbedding φ) (hφθ : Measurable φ_θ)
    {U₀ U₁ : Set X} (hU₀ : MeasurableSet U₀) (hU₁ : MeasurableSet U₁)
    (h₀ : Measure.map φ_θ (μ.restrict U₀) = Measure.map φ (μ.restrict U₀))
    (h₁ : Measure.map φ_θ (μ.restrict U₁) = Measure.map φ (μ.restrict U₁)) :
    Measure.map φ_θ (μ.restrict (U₀ ∪ U₁)) = Measure.map φ (μ.restrict (U₀ ∪ U₁)) := by
  let W : Set X := U₀ ∩ U₁
  have hW : MeasurableSet W := hU₀.inter hU₁
  have h_eval : ∀ (U : Set X), MeasurableSet U →
      Measure.map φ_θ (μ.restrict U) = Measure.map φ (μ.restrict U) →
      ∀ S, MeasurableSet S → μ (φ_θ ⁻¹' S ∩ U) = μ (φ ⁻¹' S ∩ U) := by
    intro U hU hEq S hS
    have h_app := DFunLike.congr_fun hEq S
    rwa [Measure.map_apply hφθ hS, Measure.map_apply hφ.measurable hS,
      Measure.restrict_apply (hφθ hS), Measure.restrict_apply (hφ.measurable hS)] at h_app
  have h_compl_null : ∀ (U : Set X), MeasurableSet U →
      Measure.map φ_θ (μ.restrict U) = Measure.map φ (μ.restrict U) →
      μ (φ_θ ⁻¹' (φ '' U)ᶜ ∩ U) = 0 := by
    intro U hU hEq
    have h_img_meas : MeasurableSet (φ '' U) := hφ.measurableSet_image' hU
    have h_eqU := h_eval U hU hEq (φ '' U)ᶜ h_img_meas.compl
    have h_rhs : μ (φ ⁻¹' (φ '' U)ᶜ ∩ U) = 0 := by
      have h_empty : φ ⁻¹' (φ '' U)ᶜ ∩ U = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro hnot hxU
        exact hnot ⟨x, hxU, rfl⟩
      rw [h_empty, measure_empty]
    rwa [h_rhs] at h_eqU
  have hW_compl : μ (φ_θ ⁻¹' (φ '' W)ᶜ ∩ W) = 0 := by
    have h_img_inter : φ '' W = (φ '' U₀) ∩ (φ '' U₁) := Set.image_inter hφ.injective
    have h_sub : φ_θ ⁻¹' (φ '' W)ᶜ ∩ W ⊆
        (φ_θ ⁻¹' (φ '' U₀)ᶜ ∩ W) ∪ (φ_θ ⁻¹' (φ '' U₁)ᶜ ∩ W) := by
      intro x ⟨hx_not, hxW⟩
      rw [mem_preimage, h_img_inter, mem_compl_iff, mem_inter_iff, not_and_or] at hx_not
      rcases hx_not with h_not0 | h_not1
      · exact Or.inl ⟨h_not0, hxW⟩
      · exact Or.inr ⟨h_not1, hxW⟩
    refine measure_mono_null h_sub (measure_union_null ?_ ?_)
    · exact measure_mono_null (inter_subset_inter_right _ inter_subset_left)
        (h_compl_null U₀ hU₀ h₀)
    · exact measure_mono_null (inter_subset_inter_right _ inter_subset_right)
        (h_compl_null U₁ hU₁ h₁)
  have hW_img_meas : MeasurableSet (φ '' W) := hφ.measurableSet_image' hW
  have hW_hit : μ (φ_θ ⁻¹' (φ '' W) ∩ W) = μ W := by
    have h_add := measure_inter_add_sdiff W (hφθ hW_img_meas) (μ := μ)
    rw [inter_comm W (φ_θ ⁻¹' (φ '' W))] at h_add
    have h_diff_eq : W \ φ_θ ⁻¹' (φ '' W) = φ_θ ⁻¹' (φ '' W)ᶜ ∩ W := by
      ext x
      simp [mem_inter_iff, and_comm]
    rw [h_diff_eq, hW_compl, add_zero] at h_add
    exact h_add
  have h_U0_diff_W : μ (φ_θ ⁻¹' (φ '' W) ∩ (U₀ \ W)) = 0 := by
    have h_eq0 := h_eval U₀ hU₀ h₀ (φ '' W) hW_img_meas
    have h_rhs : μ (φ ⁻¹' (φ '' W) ∩ U₀) = μ W := by
      rw [Set.preimage_image_eq W hφ.injective, inter_eq_left.mpr inter_subset_left]
    rw [h_rhs] at h_eq0
    have h_split : U₀ = W ∪ (U₀ \ W) := (union_sdiff_cancel inter_subset_left).symm
    have h_inter_split : φ_θ ⁻¹' (φ '' W) ∩ U₀ =
        (φ_θ ⁻¹' (φ '' W) ∩ W) ∪ (φ_θ ⁻¹' (φ '' W) ∩ (U₀ \ W)) := by
      nth_rw 1 [h_split]
      rw [inter_union_distrib_left]
    have h_disj : Disjoint (φ_θ ⁻¹' (φ '' W) ∩ W) (φ_θ ⁻¹' (φ '' W) ∩ (U₀ \ W)) :=
      disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
    rw [h_inter_split, measure_union h_disj ((hφθ hW_img_meas).inter (hU₀.diff hW)),
      hW_hit] at h_eq0
    have h_self : μ W + μ (φ_θ ⁻¹' (φ '' W) ∩ (U₀ \ W)) = μ W + 0 := by
      simpa only [add_zero] using h_eq0
    exact (ENNReal.add_right_inj (measure_ne_top μ W)).mp h_self
  have hW_eq : ∀ S, MeasurableSet S → μ (φ_θ ⁻¹' S ∩ W) = μ (φ ⁻¹' S ∩ W) := by
    intro S hS
    have h_left_null : μ (φ_θ ⁻¹' (S \ φ '' W) ∩ W) = 0 := by
      refine measure_mono_null ?_ hW_compl
      intro x ⟨hxS, hxW⟩
      exact ⟨hxS.2, hxW⟩
    have h_right_null : μ (φ ⁻¹' (S \ φ '' W) ∩ W) = 0 := by
      have h_empty : φ ⁻¹' (S \ φ '' W) ∩ W = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_empty_iff_false, iff_false,
          not_and]
        intro hxS hxW
        exact hxS.2 ⟨x, hxW, rfl⟩
      rw [h_empty, measure_empty]
    have h_inter_part : μ (φ_θ ⁻¹' (S ∩ φ '' W) ∩ W) = μ (φ ⁻¹' (S ∩ φ '' W) ∩ W) := by
      have h_eq0 := h_eval U₀ hU₀ h₀ (S ∩ φ '' W) (hS.inter hW_img_meas)
      have h_rhs0 : μ (φ ⁻¹' (S ∩ φ '' W) ∩ U₀) = μ (φ ⁻¹' (S ∩ φ '' W) ∩ W) := by
        congr 1
        ext x
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨⟨hxS, y, hyW, hyx⟩, _⟩
          have hxy : y = x := hφ.injective hyx
          subst hxy
          exact ⟨⟨hxS, y, hyW, rfl⟩, hyW⟩
        · rintro ⟨⟨hxS, hxW⟩, hxW'⟩
          exact ⟨⟨hxS, hxW⟩, hxW'.1⟩
      have h_lhs0 : μ (φ_θ ⁻¹' (S ∩ φ '' W) ∩ U₀) = μ (φ_θ ⁻¹' (S ∩ φ '' W) ∩ W) := by
        have h_split : U₀ = W ∪ (U₀ \ W) := (union_sdiff_cancel inter_subset_left).symm
        have h_inter_split : φ_θ ⁻¹' (S ∩ φ '' W) ∩ U₀ =
            (φ_θ ⁻¹' (S ∩ φ '' W) ∩ W) ∪ (φ_θ ⁻¹' (S ∩ φ '' W) ∩ (U₀ \ W)) := by
          nth_rw 1 [h_split]
          rw [inter_union_distrib_left]
        have h_disj : Disjoint (φ_θ ⁻¹' (S ∩ φ '' W) ∩ W)
            (φ_θ ⁻¹' (S ∩ φ '' W) ∩ (U₀ \ W)) :=
          disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
        have h_rem_null : μ (φ_θ ⁻¹' (S ∩ φ '' W) ∩ (U₀ \ W)) = 0 := by
          refine measure_mono_null ?_ h_U0_diff_W
          exact inter_subset_inter_left _ (preimage_mono inter_subset_right)
        rw [h_inter_split,
          measure_union h_disj ((hφθ (hS.inter hW_img_meas)).inter (hU₀.diff hW)),
          h_rem_null, add_zero]
      rw [← h_lhs0, ← h_rhs0, h_eq0]
    have h_split_map : ∀ (g : X → X), Measurable g →
        μ (g ⁻¹' S ∩ W) = μ (g ⁻¹' (S ∩ φ '' W) ∩ W) + μ (g ⁻¹' (S \ φ '' W) ∩ W) := by
      intro g hg
      have h_un : g ⁻¹' S ∩ W =
          (g ⁻¹' (S ∩ φ '' W) ∩ W) ∪ (g ⁻¹' (S \ φ '' W) ∩ W) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_union]
        tauto
      have h_disj : Disjoint (g ⁻¹' (S ∩ φ '' W) ∩ W) (g ⁻¹' (S \ φ '' W) ∩ W) := by
        rw [disjoint_left]
        intro x h1 h2
        exact h2.1.2 h1.1.2
      rw [h_un, measure_union h_disj ((hg (hS.diff hW_img_meas)).inter hW)]
    rw [h_split_map φ_θ hφθ, h_split_map φ hφ.measurable,
      h_left_null, h_right_null, add_zero, add_zero, h_inter_part]
  ext S hS
  rw [Measure.map_apply hφθ hS, Measure.map_apply hφ.measurable hS,
    Measure.restrict_apply (hφθ hS), Measure.restrict_apply (hφ.measurable hS)]
  have h_inc_exc : ∀ (g : X → X), Measurable g →
      μ (g ⁻¹' S ∩ (U₀ ∪ U₁)) + μ (g ⁻¹' S ∩ W) =
      μ (g ⁻¹' S ∩ U₀) + μ (g ⁻¹' S ∩ U₁) := by
    intro g hg
    have h_un : g ⁻¹' S ∩ (U₀ ∪ U₁) = (g ⁻¹' S ∩ U₀) ∪ (g ⁻¹' S ∩ U₁) :=
      inter_union_distrib_left _ _ _
    have h_in : (g ⁻¹' S ∩ U₀) ∩ (g ⁻¹' S ∩ U₁) = g ⁻¹' S ∩ W := by
      ext x
      simp only [W, mem_inter_iff, mem_preimage]
      tauto
    rw [h_un, ← h_in]
    exact measure_union_add_inter (g ⁻¹' S ∩ U₀) ((hg hS).inter hU₁)
  have h_sum_eq : μ (φ_θ ⁻¹' S ∩ (U₀ ∪ U₁)) + μ (φ_θ ⁻¹' S ∩ W) =
      μ (φ ⁻¹' S ∩ (U₀ ∪ U₁)) + μ (φ ⁻¹' S ∩ W) := by
    rw [h_inc_exc φ_θ hφθ, h_inc_exc φ hφ.measurable,
      h_eval U₀ hU₀ h₀ S hS, h_eval U₁ hU₁ h₁ S hS]
  rw [hW_eq S hS] at h_sum_eq
  exact (ENNReal.add_left_inj (measure_ne_top μ (φ ⁻¹' S ∩ W))).mp h_sum_eq

private def prefixUnion {X : Type*} (U : ℕ → Set X) : ℕ → Set X
  | 0 => U 0
  | n + 1 => prefixUnion U n ∪ U (n + 1)

private lemma measurableSet_prefixUnion {X : Type*} [MeasurableSpace X]
    {U : ℕ → Set X} (hU : ∀ j, MeasurableSet (U j)) (n : ℕ) :
    MeasurableSet (prefixUnion U n) := by
  induction n with
  | zero => exact hU 0
  | succ n ih => exact ih.union (hU (n + 1))

private lemma monotone_prefixUnion {X : Type*} (U : ℕ → Set X) :
    Monotone (prefixUnion U) := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact subset_union_left

private lemma iUnion_prefixUnion {X : Type*} (U : ℕ → Set X) :
    (⋃ n, prefixUnion U n) = ⋃ j, U j := by
  refine Subset.antisymm (iUnion_subset fun n => ?_) (iUnion_subset fun j => ?_)
  · induction n with
    | zero => exact subset_iUnion U 0
    | succ n ih => exact union_subset ih (subset_iUnion U (n + 1))
  · induction j with
    | zero => exact subset_iUnion (prefixUnion U) 0
    | succ j _ => exact subset_union_right.trans (subset_iUnion (prefixUnion U) (j + 1))

/-- Pushforward-of-restriction invariance for measurable embeddings: if `μ` is a finite measure
vanishing outside `A`, `φ` is a measurable embedding, `φ_θ` is measurable, and
`Measure.map φ_θ (μ.restrict (U j)) = Measure.map φ (μ.restrict (U j))` across a countable
measurable cover `{U j}` of `A`, then `Measure.map φ_θ μ = Measure.map φ μ`. -/
theorem map_eq_of_map_restrict_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X}
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurableEmbedding φ) (hφθ : Measurable φ_θ)
    {U : ℕ → Set X} (hU : ∀ j, MeasurableSet (U j)) (hAU : A ⊆ ⋃ j, U j)
    (h_eq : ∀ j, Measure.map φ_θ (μ.restrict (U j)) =
      Measure.map φ (μ.restrict (U j))) :
    Measure.map φ_θ μ = Measure.map φ μ := by
  have h_pref : ∀ n,
      Measure.map φ_θ (μ.restrict (prefixUnion U n)) =
      Measure.map φ (μ.restrict (prefixUnion U n)) := by
    intro n
    induction n with
    | zero => exact h_eq 0
    | succ n ih =>
      exact map_restrict_union_eq hφ hφθ (measurableSet_prefixUnion hU n) (hU (n + 1))
        ih (h_eq (n + 1))
  let V : Set X := ⋃ j, U j
  have hV : MeasurableSet V := MeasurableSet.iUnion hU
  have hV_compl : μ Vᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hAU) hμA
  ext S hS
  rw [Measure.map_apply hφθ hS, Measure.map_apply hφ.measurable hS,
    ← measure_inter_eq_of_compl_eq_zero μ hV hV_compl (φ_θ ⁻¹' S),
    ← measure_inter_eq_of_compl_eq_zero μ hV hV_compl (φ ⁻¹' S)]
  have h_tendsto : ∀ (g : X → X),
      Tendsto (fun n => μ (g ⁻¹' S ∩ prefixUnion U n)) atTop
        (𝓝 (μ (g ⁻¹' S ∩ V))) := by
    intro g
    have h_mono : Monotone (fun n => g ⁻¹' S ∩ prefixUnion U n) :=
      fun m n hmn => inter_subset_inter_right _ (monotone_prefixUnion U hmn)
    have h_un : (⋃ n, g ⁻¹' S ∩ prefixUnion U n) = g ⁻¹' S ∩ V := by
      rw [← inter_iUnion, iUnion_prefixUnion]
    rw [← h_un]
    exact tendsto_measure_iUnion_atTop h_mono
  have h_seq_eq : (fun n => μ (φ_θ ⁻¹' S ∩ prefixUnion U n)) =
      (fun n => μ (φ ⁻¹' S ∩ prefixUnion U n)) := by
    ext n
    have h_app := DFunLike.congr_fun (h_pref n) S
    rwa [Measure.map_apply hφθ hS, Measure.map_apply hφ.measurable hS,
      Measure.restrict_apply (hφθ hS), Measure.restrict_apply (hφ.measurable hS)] at h_app
  have h1 := h_tendsto φ_θ
  rw [h_seq_eq] at h1
  exact tendsto_nhds_unique h1 (h_tendsto φ)

/-- Variant of `map_eq_of_map_restrict_cover_eq` when `φ : X ≃ᵐ X` is a measurable
equivalence. -/
theorem map_eq_of_map_restrict_equiv_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X}
    (hμA : μ Aᶜ = 0) (φ : X ≃ᵐ X) {φ_θ : X → X} (hφθ : Measurable φ_θ)
    {U : ℕ → Set X} (hU : ∀ j, MeasurableSet (U j)) (hAU : A ⊆ ⋃ j, U j)
    (h_eq : ∀ j, Measure.map φ_θ (μ.restrict (U j)) =
      Measure.map φ (μ.restrict (U j))) :
    Measure.map φ_θ μ = Measure.map φ μ :=
  map_eq_of_map_restrict_cover_eq hμA φ.measurableEmbedding hφθ hU hAU h_eq

/-- Under the hypotheses of `map_eq_of_map_restrict_cover_eq` together with
`MeasurePreserving φ μ μ`, the surrogate map `φ_θ` also preserves `μ` and all its iterates
preserve `μ`. -/
theorem measurePreserving_of_map_restrict_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X}
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ_emb : MeasurableEmbedding φ) (hφ_mp : MeasurePreserving φ μ μ)
    (hφθ : Measurable φ_θ)
    {U : ℕ → Set X} (hU : ∀ j, MeasurableSet (U j)) (hAU : A ⊆ ⋃ j, U j)
    (h_eq : ∀ j, Measure.map φ_θ (μ.restrict (U j)) =
      Measure.map φ (μ.restrict (U j))) :
    MeasurePreserving φ_θ μ μ ∧ ∀ n : ℕ, Measure.map (φ_θ^[n]) μ = μ := by
  have h_mp : MeasurePreserving φ_θ μ μ :=
    ⟨hφθ, (map_eq_of_map_restrict_cover_eq hμA hφ_emb hφθ hU hAU h_eq).trans hφ_mp.map_eq⟩
  exact ⟨h_mp, fun n => (h_mp.iterate n).map_eq⟩

/-- Finite-cover variant of `map_eq_of_map_restrict_cover_eq` for a finite measurable cover
indexed by `Fin P`. -/
theorem map_eq_of_map_restrict_finCover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X}
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurableEmbedding φ) (hφθ : Measurable φ_θ)
    {P : ℕ} {U : Fin P → Set X} (hU : ∀ i, MeasurableSet (U i)) (hAU : A ⊆ ⋃ i, U i)
    (h_eq : ∀ i, Measure.map φ_θ (μ.restrict (U i)) =
      Measure.map φ (μ.restrict (U i))) :
    Measure.map φ_θ μ = Measure.map φ μ := by
  refine map_eq_of_map_restrict_cover_eq hμA hφ hφθ
    (measurableSet_extendFinCover hU) (subset_iUnion_extendFinCover hAU) fun j => ?_
  by_cases h : j < P
  · simp [extendFinCover, h, h_eq]
  · simp [extendFinCover, h]

/-- Local-to-global pushforward equality when the surrogate-evolved cover sets coincide with the
ground-truth evolved cover sets (`φ_θ '' U j = φ '' U j`) and the restricted pushforward
measures agree on them. -/
theorem map_eq_of_evolved_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {U : ℕ → Set X} (hB : ∀ j, MeasurableSet (φ '' U j))
    (hAB : A ⊆ ⋃ j, φ '' U j)
    (h_img : ∀ j, φ_θ '' U j = φ '' U j)
    (h_eq : ∀ j, (Measure.map φ_θ μ).restrict (φ_θ '' U j) =
      (Measure.map φ μ).restrict (φ '' U j)) :
    Measure.map φ_θ μ = Measure.map φ μ := by
  refine map_eq_of_restrict_image_cover_eq hA hμA hφ hφθ hB hAB fun j => ?_
  simpa only [h_img j] using h_eq j

/-- Under the hypotheses of `map_eq_of_evolved_cover_eq`, `Measure.map φ_θ μ = μ` and
`MeasurePreserving φ_θ μ μ`. -/
theorem measurePreserving_of_evolved_cover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {U : ℕ → Set X} (hB : ∀ j, MeasurableSet (φ '' U j))
    (hAB : A ⊆ ⋃ j, φ '' U j)
    (h_img : ∀ j, φ_θ '' U j = φ '' U j)
    (h_eq : ∀ j, (Measure.map φ_θ μ).restrict (φ_θ '' U j) =
      (Measure.map φ μ).restrict (φ '' U j)) :
    Measure.map φ_θ μ = μ ∧ MeasurePreserving φ_θ μ μ := by
  have h_map : Measure.map φ_θ μ = μ :=
    (map_eq_of_evolved_cover_eq hA hμA hφ hφθ hB hAB h_img h_eq).trans hφ.map_eq
  exact ⟨h_map, ⟨hφθ, h_map⟩⟩

/-- Finite-cover variant of `map_eq_of_evolved_cover_eq`. -/
theorem map_eq_of_evolved_finCover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {P : ℕ} {U : Fin P → Set X} (hB : ∀ i, MeasurableSet (φ '' U i))
    (hAB : A ⊆ ⋃ i, φ '' U i)
    (h_img : ∀ i, φ_θ '' U i = φ '' U i)
    (h_eq : ∀ i, (Measure.map φ_θ μ).restrict (φ_θ '' U i) =
      (Measure.map φ μ).restrict (φ '' U i)) :
    Measure.map φ_θ μ = Measure.map φ μ := by
  refine map_eq_of_restrict_finImage_cover_eq hA hμA hφ hφθ hB hAB fun i => ?_
  simpa only [h_img i] using h_eq i

/-- Finite-cover variant of `measurePreserving_of_evolved_cover_eq`. -/
theorem measurePreserving_of_evolved_finCover_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hμA : μ Aᶜ = 0) {φ φ_θ : X → X}
    (hφ : MeasurePreserving φ μ μ) (hφθ : Measurable φ_θ)
    {P : ℕ} {U : Fin P → Set X} (hB : ∀ i, MeasurableSet (φ '' U i))
    (hAB : A ⊆ ⋃ i, φ '' U i)
    (h_img : ∀ i, φ_θ '' U i = φ '' U i)
    (h_eq : ∀ i, (Measure.map φ_θ μ).restrict (φ_θ '' U i) =
      (Measure.map φ μ).restrict (φ '' U i)) :
    Measure.map φ_θ μ = μ ∧ MeasurePreserving φ_θ μ μ := by
  have h_map : Measure.map φ_θ μ = μ :=
    (map_eq_of_evolved_finCover_eq hA hμA hφ hφθ hB hAB h_img h_eq).trans hφ.map_eq
  exact ⟨h_map, ⟨hφθ, h_map⟩⟩

end PushforwardInvariance

/-! ### Part 3: Annular Neighborhoods, 3D Witness, and Sharpness -/

section AnnularNeighborhoods

/-- Open annular phase-space neighborhood `{x | rMin < ‖x - u‖ ∧ ‖x - u‖ < rMax}` centered at
`u` with inner radius `rMin` and outer radius `rMax`. -/
def annularNeighborhood {E : Type*} [NormedAddCommGroup E]
    (u : E) (rMin rMax : ℝ) : Set E :=
  {x | rMin < ‖x - u‖ ∧ ‖x - u‖ < rMax}

theorem annularNeighborhood_def {E : Type*} [NormedAddCommGroup E]
    (u : E) (rMin rMax : ℝ) :
    annularNeighborhood u rMin rMax = {x | rMin < ‖x - u‖ ∧ ‖x - u‖ < rMax} := rfl

@[simp, grind =]
theorem mem_annularNeighborhood_iff {E : Type*} [NormedAddCommGroup E]
    (u x : E) (rMin rMax : ℝ) :
    x ∈ annularNeighborhood u rMin rMax ↔ rMin < ‖x - u‖ ∧ ‖x - u‖ < rMax := Iff.rfl

/-- An annular neighborhood equals the difference between the open ball of radius `rMax` and
the closed ball of radius `rMin`. -/
theorem annularNeighborhood_eq_ball_sdiff_closedBall {E : Type*} [NormedAddCommGroup E]
    (u : E) (rMin rMax : ℝ) :
    annularNeighborhood u rMin rMax = Metric.ball u rMax \ Metric.closedBall u rMin := by
  ext x
  simp only [mem_annularNeighborhood_iff, Set.mem_sdiff, Metric.mem_ball,
    Metric.mem_closedBall, dist_eq_norm, not_le, and_comm]

/-- Every annular neighborhood in a normed additive commutative group is open. -/
theorem isOpen_annularNeighborhood {E : Type*} [NormedAddCommGroup E]
    (u : E) (rMin rMax : ℝ) :
    IsOpen (annularNeighborhood u rMin rMax) := by
  rw [annularNeighborhood_eq_ball_sdiff_closedBall]
  exact Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

/-- Every annular neighborhood is measurable with respect to any open-measurable σ-algebra
(in particular, the Borel σ-algebra). -/
theorem measurableSet_annularNeighborhood {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (u : E) (rMin rMax : ℝ) :
    MeasurableSet (annularNeighborhood u rMin rMax) :=
  (isOpen_annularNeighborhood u rMin rMax).measurableSet

/-- Any annular neighborhood in a nontrivial real normed space with `0 ≤ rMin` and
`rMin < rMax` is nonempty. -/
theorem nonempty_annularNeighborhood {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (u : E) {rMin rMax : ℝ}
    (hrMin : 0 ≤ rMin) (hr : rMin < rMax) :
    (annularNeighborhood u rMin rMax).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hr_pos : 0 < (rMin + rMax) / 2 := by linarith
  refine ⟨u + (((rMin + rMax) / 2) / ‖v‖) • v, ?_⟩
  rw [mem_annularNeighborhood_iff, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
    (div_nonneg hr_pos.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
  constructor <;> linarith

private noncomputable def cycleShift3 :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 2, x 0, x 1]
  invFun x := !₂[x 1, x 2, x 0]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    change x 2 ^ 2 + x 0 ^ 2 + x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

private def triOrbitPt : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[1, 0, 0]
  | 1 => !₂[0, 1, 0]
  | 2 => !₂[0, 0, 1]

private lemma cycleShift3_triOrbitPt (i : Fin 3) :
    cycleShift3 (triOrbitPt i) = triOrbitPt (i + 1) := by
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

private lemma norm_triOrbitPt (i : Fin 3) : ‖triOrbitPt i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> simp [triOrbitPt]

private lemma dist_triOrbitPt_succ (i : Fin 3) :
    1 < ‖triOrbitPt (i + 1) - triOrbitPt i‖ ∧ ‖triOrbitPt (i + 1) - triOrbitPt i‖ < 2 := by
  have h_sq : ‖triOrbitPt (i + 1) - triOrbitPt i‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [triOrbitPt] <;> norm_num
  have h1 : (1 : ℝ) ^ 2 < ‖triOrbitPt (i + 1) - triOrbitPt i‖ ^ 2 := by linarith
  have h2 : ‖triOrbitPt (i + 1) - triOrbitPt i‖ ^ 2 < (2 : ℝ) ^ 2 := by linarith
  exact ⟨(sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp h1,
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp h2⟩

/-- Concrete intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`: there exist a
compact invariant set `A`, an invariant probability measure `μ` supported on `A`, a nontrivial
orthogonal linear isometry `φ`, a distinct continuous surrogate map `φ_θ`, and three nonempty open
annular neighborhoods covering `A` such that all hypotheses and conclusions of
`map_eq_of_restrict_finImage_cover_eq` hold. -/
theorem exists_finiteAnnularCover_surrogate_eq :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 3)))
      (μ : Measure (EuclideanSpace ℝ (Fin 3)))
      (φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (φ_θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (centers : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      IsCompact A ∧ MeasurableSet A ∧ IsProbabilityMeasure μ ∧ μ Aᶜ = 0 ∧
      φ ≠ LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      Continuous φ_θ ∧ φ_θ ≠ φ ∧
      MeasurePreserving φ μ μ ∧
      (∀ i, (annularNeighborhood (centers i) 1 2).Nonempty) ∧
      (A ⊆ ⋃ i, annularNeighborhood (centers i) 1 2) ∧
      (∀ i, MeasurableSet (φ '' annularNeighborhood (centers i) 1 2)) ∧
      (A ⊆ ⋃ i, φ '' annularNeighborhood (centers i) 1 2) ∧
      (∀ i, (Measure.map φ_θ μ).restrict (φ '' annularNeighborhood (centers i) 1 2) =
        (Measure.map φ μ).restrict (φ '' annularNeighborhood (centers i) 1 2)) ∧
      Measure.map φ_θ μ = Measure.map φ μ ∧
      MeasurePreserving φ_θ μ μ ∧
      (∀ n : ℕ, Measure.map (φ_θ^[n]) μ = μ) := by
  let A : Set (EuclideanSpace ℝ (Fin 3)) := range triOrbitPt
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (1 / 3 : ℝ≥0∞) • (Measure.dirac (triOrbitPt 0) + Measure.dirac (triOrbitPt 1) +
      Measure.dirac (triOrbitPt 2))
  let φ := cycleShift3
  let φ_θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x => φ x + (‖x‖ - 1) • triOrbitPt 0
  have hA_comp : IsCompact A := (Set.finite_range triOrbitPt).isCompact
  have hA_meas : MeasurableSet A := hA_comp.measurableSet
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      measure_univ, smul_eq_mul, one_div]
    have h3 : (1 : ℝ≥0∞) + 1 + 1 = 3 := by norm_num
    rw [h3, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hμ_compl : μ Aᶜ = 0 := by
    have h0 : triOrbitPt 0 ∉ Aᶜ := not_not.mpr ⟨0, rfl⟩
    have h1 : triOrbitPt 1 ∉ Aᶜ := not_not.mpr ⟨1, rfl⟩
    have h2 : triOrbitPt 2 ∉ Aᶜ := not_not.mpr ⟨2, rfl⟩
    simp [μ, Measure.dirac_apply' _ hA_meas.compl, h0, h1, h2]
  have hφ_ne : φ ≠ LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
    intro heq
    have h_pt := DFunLike.congr_fun heq (triOrbitPt 0)
    have h0 : (triOrbitPt 0) 0 = 1 := rfl
    have h1 : (φ (triOrbitPt 0)) 0 = 0 := rfl
    rw [h_pt] at h1
    exact zero_ne_one (h1.symm.trans h0)
  have hφθ_cont : Continuous φ_θ :=
    φ.continuous.add ((continuous_norm.sub continuous_const).smul continuous_const)
  have hφθ_ne : φ_θ ≠ φ := by
    intro heq
    have h_zero := congr_fun heq 0
    simp only [φ_θ, map_zero, norm_zero, zero_sub, zero_add, neg_one_smul, neg_eq_zero] at h_zero
    have h_norm := congr_arg norm h_zero
    rw [norm_triOrbitPt 0, norm_zero] at h_norm
    exact one_ne_zero h_norm
  have hφ_mp : MeasurePreserving φ μ μ := by
    have hφ_meas : Measurable φ := φ.continuous.measurable
    refine ⟨hφ_meas, ?_⟩
    ext S hS
    have hdirac (x : EuclideanSpace ℝ (Fin 3)) :
        Measure.dirac x (φ ⁻¹' S) = Measure.dirac (φ x) S := by
      rw [Measure.dirac_apply' _ (hφ_meas hS), Measure.dirac_apply' _ hS]
      by_cases hx : φ x ∈ S <;> simp [hx]
    simp only [μ, φ, Measure.map_apply hφ_meas hS, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, hdirac, cycleShift3_triOrbitPt 0,
      cycleShift3_triOrbitPt 1, cycleShift3_triOrbitPt 2, smul_eq_mul]
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    ring
  have hU_ne : ∀ i, (annularNeighborhood (triOrbitPt i) 1 2).Nonempty :=
    fun i => nonempty_annularNeighborhood (triOrbitPt i) zero_le_one one_lt_two
  have hAU : A ⊆ ⋃ i, annularNeighborhood (triOrbitPt i) 1 2 := by
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact mem_iUnion.mpr ⟨2, by simpa using dist_triOrbitPt_succ 2⟩
    · exact mem_iUnion.mpr ⟨0, by simpa using dist_triOrbitPt_succ 0⟩
    · exact mem_iUnion.mpr ⟨1, by simpa using dist_triOrbitPt_succ 1⟩
  have h_img_eq : ∀ i,
      φ '' annularNeighborhood (triOrbitPt i) 1 2 =
      annularNeighborhood (triOrbitPt (i + 1)) 1 2 := by
    intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_annularNeighborhood_iff, ← cycleShift3_triOrbitPt i, ← map_sub,
        φ.norm_map]
      exact hx
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [mem_annularNeighborhood_iff] at hy ⊢
      have h_sub : φ.symm y - triOrbitPt i = φ.symm (y - triOrbitPt (i + 1)) := by
        rw [map_sub, ← cycleShift3_triOrbitPt i, φ.symm_apply_apply]
      rw [h_sub, φ.symm.norm_map]
      exact hy
  have hB_meas : ∀ i, MeasurableSet (φ '' annularNeighborhood (triOrbitPt i) 1 2) := by
    intro i
    rw [h_img_eq i]
    exact measurableSet_annularNeighborhood (triOrbitPt (i + 1)) 1 2
  have hAB : A ⊆ ⋃ i, φ '' annularNeighborhood (triOrbitPt i) 1 2 := by
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      rw [h_img_eq 0, mem_annularNeighborhood_iff, norm_sub_rev]
      simpa using dist_triOrbitPt_succ 0
    · refine mem_iUnion.mpr ⟨1, ?_⟩
      rw [h_img_eq 1, mem_annularNeighborhood_iff, norm_sub_rev]
      simpa using dist_triOrbitPt_succ 1
    · refine mem_iUnion.mpr ⟨2, ?_⟩
      rw [h_img_eq 2, mem_annularNeighborhood_iff, norm_sub_rev]
      simpa using dist_triOrbitPt_succ 2
  have h_ae : φ_θ =ᵐ[μ] φ := by
    refine ae_iff.mpr (measure_mono_null (s := {x | φ_θ x ≠ φ x}) ?_ hμ_compl)
    rintro x hx ⟨j, rfl⟩
    exact hx (by simp [φ_θ, norm_triOrbitPt j])
  have h_map_eq_direct : Measure.map φ_θ μ = Measure.map φ μ :=
    Measure.map_congr h_ae
  have h_rest_eq : ∀ i,
      (Measure.map φ_θ μ).restrict (φ '' annularNeighborhood (triOrbitPt i) 1 2) =
      (Measure.map φ μ).restrict (φ '' annularNeighborhood (triOrbitPt i) 1 2) :=
    fun i => by rw [h_map_eq_direct]
  refine ⟨A, μ, φ, φ_θ, triOrbitPt, hA_comp, hA_meas, hμ_prob, hμ_compl, hφ_ne,
    hφθ_cont, hφθ_ne, hφ_mp, hU_ne, hAU, hB_meas, hAB, h_rest_eq, ?_, ?_, ?_⟩
  · exact map_eq_of_restrict_finImage_cover_eq hA_meas hμ_compl hφ_mp hφθ_cont.measurable
      hB_meas hAB h_rest_eq
  · exact measurePreserving_of_restrict_finImage_cover_eq hA_meas hμ_compl hφ_mp
      hφθ_cont.measurable hB_meas hAB h_rest_eq
  · exact map_iterate_eq_of_restrict_finImage_cover_eq hA_meas hμ_compl hφ_mp
      hφθ_cont.measurable hB_meas hAB h_rest_eq

/-- Sharpness counterexample showing that the hypothesis `ν₁ Aᶜ = 0` in `theorem_1` and
`measure_eq_of_restrict_cover_eq` cannot be omitted: two finite measures on `ℝ` may agree on a
countable measurable cover of `A` and satisfy `ν₂ Aᶜ = 0` while differing globally. -/
theorem exists_ne_of_restrict_cover_eq_without_compl_null :
    ∃ (ν₁ ν₂ : Measure ℝ) (A : Set ℝ) (B : ℕ → Set ℝ),
      IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧
      MeasurableSet A ∧ ν₂ Aᶜ = 0 ∧
      (∀ j, MeasurableSet (B j)) ∧ (A ⊆ ⋃ j, B j) ∧
      (∀ j, ν₁.restrict (B j) = ν₂.restrict (B j)) ∧
      (∀ j C, MeasurableSet C → C ⊆ B j → ν₁ C = ν₂ C) ∧
      ν₁ ≠ ν₂ := by
  let ν₁ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
  let ν₂ : Measure ℝ := Measure.dirac 0
  let A : Set ℝ := {0}
  let B : ℕ → Set ℝ := fun _ => {0}
  have hA : MeasurableSet A := MeasurableSet.singleton 0
  have hB : ∀ j, MeasurableSet (B j) := fun _ => MeasurableSet.singleton 0
  have h_rest : ∀ j, ν₁.restrict (B j) = ν₂.restrict (B j) := by
    intro j
    ext S hS
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    have h_not1 : (1 : ℝ) ∉ S ∩ B j := fun h => one_ne_zero (mem_singleton_iff.mp h.2)
    simp [ν₁, ν₂, Measure.dirac_apply' _ (hS.inter (hB j)), h_not1]
  have h_sub : ∀ j C, MeasurableSet C → C ⊆ B j → ν₁ C = ν₂ C :=
    fun j => (restrict_eq_iff_forall_subset (hB j)).mp (h_rest j)
  have h_ne : ν₁ ≠ ν₂ := by
    intro heq
    have h1 := DFunLike.congr_fun heq {1}
    have h01 : (0 : ℝ) ∉ ({1} : Set ℝ) := zero_ne_one
    have h11 : (1 : ℝ) ∈ ({1} : Set ℝ) := rfl
    simp [ν₁, ν₂, Measure.dirac_apply' _ (MeasurableSet.singleton (1 : ℝ)), h01, h11] at h1
  refine ⟨ν₁, ν₂, A, B, inferInstance, inferInstance, hA, ?_, hB, ?_, h_rest, h_sub, h_ne⟩
  · simp [ν₂, A, Measure.dirac_apply' _ hA.compl]
  · intro x hx
    exact mem_iUnion.mpr ⟨0, hx⟩

end AnnularNeighborhoods

end Papers.arxiv_2605_14405
