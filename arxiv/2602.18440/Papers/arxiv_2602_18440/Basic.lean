module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Equidistant Spacings, Centers, and Radii

This file formalizes the core definitions and foundational theorems on equidistant spacings in
finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.IsEquidistantSpacing`: Predicate characterizing when an indexed
  family of subsets `Y : Fin I → Set (EuclideanSpace ℝ (Fin n))` forms an equidistant spacing.
* `Papers.arxiv_2602_18440.EquidistantSpacing`: Bundled structure of an equidistant spacing
  with `I` classes in `ℝ^n`, ordered by classwise set inclusion.
* `Papers.arxiv_2602_18440.exampleEquilateralTriangle`,
  `Papers.arxiv_2602_18440.exampleRhombus`, `Papers.arxiv_2602_18440.exampleCircleOrigin`:
  Concrete benchmark equidistant spacings in `ℝ^2`.
* `Papers.arxiv_2602_18440.EquidistantSpacing.classAffineSpan` and
  `Papers.arxiv_2602_18440.EquidistantSpacing.classDirection`: Minimal affine hulls $A_i$ and
  direction subspaces $V_i$ of classes, together with pairwise and strong orthogonality and the
  recoloring and restriction constructions.
* `Papers.arxiv_2602_18440.EquidistantSpacing.center` and
  `Papers.arxiv_2602_18440.EquidistantSpacing.radius`: Unique minimal-radius circumscribing
  center $c_i \in A_i$ and radius $r_i \in [0, 1]$ of each class, orthogonal projection formula,
  tri-part orthogonality, and compatibility equations.
* `Papers.arxiv_2602_18440.constructSpacing`: Construction of an equidistant spacing from
  compatible radii, centers, and pairwise orthogonal subspaces, together with the full
  characterization equivalence and subspace dimension feasibility criteria.

## Source correspondence

* `main.tex`, Subsections 2.1–2.2 of `arXiv:2602.18440v1`
  (lines 108–598).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Finset Function

namespace Papers.arxiv_2602_18440

/-! ### Core Equidistant Spacing Carrier & Examples -/

/-- A family of `I` subsets `Y : Fin I → Set (EuclideanSpace ℝ (Fin n))` is an *equidistant
spacing* if `1 ≤ I`, every class `Y i` is nonempty, points in distinct classes are at unit
Euclidean distance (`‖x - y‖ = 1` whenever `2 ≤ I` and `i ≠ j`), and in the single-class case
`I = 1` all points lie at a common distance `r ∈ [0, 1]` from some center `c`. -/
@[expose]
def IsEquidistantSpacing {I n : ℕ} (Y : Fin I → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  1 ≤ I ∧ (∀ i, (Y i).Nonempty) ∧
    (2 ≤ I → ∀ i j, i ≠ j → ∀ x ∈ Y i, ∀ y ∈ Y j, ‖x - y‖ = 1) ∧
    (I = 1 → ∃ c : EuclideanSpace ℝ (Fin n), ∃ r : ℝ,
      0 ≤ r ∧ r ≤ 1 ∧ ∀ i, ∀ y ∈ Y i, ‖y - c‖ = r)

/-- Explicit unfolding of `IsEquidistantSpacing`. -/
theorem isEquidistantSpacing_def {I n : ℕ} (Y : Fin I → Set (EuclideanSpace ℝ (Fin n))) :
    IsEquidistantSpacing Y ↔
      1 ≤ I ∧ (∀ i, (Y i).Nonempty) ∧
        (2 ≤ I → ∀ i j, i ≠ j → ∀ x ∈ Y i, ∀ y ∈ Y j, ‖x - y‖ = 1) ∧
        (I = 1 → ∃ c : EuclideanSpace ℝ (Fin n), ∃ r : ℝ,
          0 ≤ r ∧ r ≤ 1 ∧ ∀ i, ∀ y ∈ Y i, ‖y - c‖ = r) :=
  Iff.rfl

/-- Simp characterization of `IsEquidistantSpacing`. -/
@[simp]
theorem isEquidistantSpacing_iff {I n : ℕ} (Y : Fin I → Set (EuclideanSpace ℝ (Fin n))) :
    IsEquidistantSpacing Y ↔
      1 ≤ I ∧ (∀ i, (Y i).Nonempty) ∧
        (2 ≤ I → ∀ i j, i ≠ j → ∀ x ∈ Y i, ∀ y ∈ Y j, ‖x - y‖ = 1) ∧
        (I = 1 → ∃ c : EuclideanSpace ℝ (Fin n), ∃ r : ℝ,
          0 ≤ r ∧ r ≤ 1 ∧ ∀ i, ∀ y ∈ Y i, ‖y - c‖ = r) :=
  Iff.rfl

/-- Constructor for `IsEquidistantSpacing` when `2 ≤ I`. -/
theorem IsEquidistantSpacing.of_two_le {I n : ℕ} {Y : Fin I → Set (EuclideanSpace ℝ (Fin n))}
    (hI : 2 ≤ I) (hne : ∀ i, (Y i).Nonempty)
    (hdist : ∀ i j, i ≠ j → ∀ x ∈ Y i, ∀ y ∈ Y j, ‖x - y‖ = 1) :
    IsEquidistantSpacing Y :=
  ⟨by omega, hne, fun _ ↦ hdist, fun h1 ↦ absurd h1 (by omega)⟩

/-- Constructor for `IsEquidistantSpacing` when `I = 1`. -/
theorem IsEquidistantSpacing.of_eq_one {I n : ℕ} {Y : Fin I → Set (EuclideanSpace ℝ (Fin n))}
    (hI : I = 1) (hne : ∀ i, (Y i).Nonempty) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hdist : ∀ i, ∀ y ∈ Y i, ‖y - c‖ = r) :
    IsEquidistantSpacing Y :=
  ⟨by omega, hne, fun h2 ↦ absurd hI (by omega), fun _ ↦ ⟨c, r, hr0, hr1, hdist⟩⟩

/-- Set of all unbundled equidistant spacings with `I` classes in `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def equidistantSpacings (I n : ℕ) : Set (Fin I → Set (EuclideanSpace ℝ (Fin n))) :=
  {Y | IsEquidistantSpacing Y}

/-- Explicit definition of `equidistantSpacings`. -/
theorem equidistantSpacings_def (I n : ℕ) :
    equidistantSpacings I n = {Y | IsEquidistantSpacing Y} :=
  rfl

/-- Membership in `equidistantSpacings` is `IsEquidistantSpacing`. -/
@[simp]
theorem mem_equidistantSpacings_iff {I n : ℕ} {Y : Fin I → Set (EuclideanSpace ℝ (Fin n))} :
    Y ∈ equidistantSpacings I n ↔ IsEquidistantSpacing Y :=
  Iff.rfl

/-- Bundled equidistant spacing with `I` classes in `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure EquidistantSpacing (I n : ℕ) where
  /-- The indexed family of point classes $Y_1, \dots, Y_I \subseteq \mathbb{R}^n$. -/
  classes : Fin I → Set (EuclideanSpace ℝ (Fin n))
  /-- Proof that `classes` satisfies the equidistant spacing axioms. -/
  isEquidistant : IsEquidistantSpacing classes

namespace EquidistantSpacing

variable {I J n : ℕ}

/-- Every equidistant spacing has at least one class (`1 ≤ I`). -/
theorem one_le (Y : EquidistantSpacing I n) : 1 ≤ I :=
  Y.isEquidistant.1

/-- The index type `Fin I` of an equidistant spacing is nonempty. -/
theorem nonempty_fin (Y : EquidistantSpacing I n) : Nonempty (Fin I) :=
  Fin.pos_iff_nonempty.mp Y.one_le

/-- Every class of an equidistant spacing is nonempty. -/
theorem nonempty_classes (Y : EquidistantSpacing I n) (i : Fin I) : (Y.classes i).Nonempty :=
  Y.isEquidistant.2.1 i

/-- Points in distinct classes of an equidistant spacing are at unit Euclidean distance. -/
theorem norm_sub_eq_one (Y : EquidistantSpacing I n) {i j : Fin I} (hij : i ≠ j)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Y.classes i) (hy : y ∈ Y.classes j) :
    ‖x - y‖ = 1 := by
  have hI : 2 ≤ I := by
    by_contra hlt
    have hsub : Subsingleton (Fin I) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hij (Subsingleton.elim i j)
  exact Y.isEquidistant.2.2.1 hI i j hij x hx y hy

/-- Metric distance formulation of `norm_sub_eq_one`. -/
theorem dist_eq_one (Y : EquidistantSpacing I n) {i j : Fin I} (hij : i ≠ j)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Y.classes i) (hy : y ∈ Y.classes j) :
    dist x y = 1 := by
  rw [dist_eq_norm]
  exact Y.norm_sub_eq_one hij hx hy

/-- Distinct classes of an equidistant spacing are disjoint. -/
theorem disjoint_classes (Y : EquidistantSpacing I n) {i j : Fin I} (hij : i ≠ j) :
    Disjoint (Y.classes i) (Y.classes j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have h1 := Y.norm_sub_eq_one hij hxi hxj
  simp at h1

/-- The underlying point locus $|\mathcal{Y}| = \bigcup_i Y_i$ of an equidistant spacing. -/
@[expose]
def locus (Y : EquidistantSpacing I n) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ i, Y.classes i

/-- Explicit definition of `locus`. -/
theorem locus_def (Y : EquidistantSpacing I n) : Y.locus = ⋃ i, Y.classes i :=
  rfl

/-- Membership in `Y.locus`. -/
@[simp]
theorem mem_locus_iff (Y : EquidistantSpacing I n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Y.locus ↔ ∃ i, x ∈ Y.classes i :=
  Set.mem_iUnion

/-- Every class is contained in `Y.locus`. -/
theorem classes_subset_locus (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.classes i ⊆ Y.locus :=
  Set.subset_iUnion Y.classes i

/-- The locus of any equidistant spacing is nonempty. -/
theorem locus_nonempty (Y : EquidistantSpacing I n) : Y.locus.Nonempty := by
  obtain ⟨i⟩ := Y.nonempty_fin
  exact (Y.nonempty_classes i).mono (Y.classes_subset_locus i)

/-- Partial order on `EquidistantSpacing I n` given by classwise set inclusion. -/
instance instPartialOrder : PartialOrder (EquidistantSpacing I n) where
  le Y₁ Y₂ := ∀ i, Y₁.classes i ⊆ Y₂.classes i
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ i := (h₁₂ i).trans (h₂₃ i)
  le_antisymm _ _ h₁₂ h₂₁ := EquidistantSpacing.ext <| funext fun i ↦ (h₁₂ i).antisymm (h₂₁ i)

/-- Classwise inclusion characterization of `≤` on `EquidistantSpacing`. -/
@[simp]
theorem le_iff_classes_subset {Y₁ Y₂ : EquidistantSpacing I n} :
    Y₁ ≤ Y₂ ↔ ∀ i, Y₁.classes i ⊆ Y₂.classes i :=
  Iff.rfl

/-- Strict inclusion characterization of `<` on `EquidistantSpacing`. -/
theorem lt_iff_le_and_exists_ssubset {Y₁ Y₂ : EquidistantSpacing I n} :
    Y₁ < Y₂ ↔ Y₁ ≤ Y₂ ∧ ∃ i, Y₁.classes i ⊂ Y₂.classes i := by
  rw [lt_iff_le_not_ge]
  refine and_congr_right fun hle ↦ ?_
  simp only [le_iff_classes_subset, not_forall]
  exact exists_congr fun i ↦ ⟨fun hnot ↦ ⟨hle i, hnot⟩, fun ⟨_, hnot⟩ ↦ hnot⟩

end EquidistantSpacing

/-! #### Concrete Examples in `ℝ^2` -/

private lemma norm_eq_one_of_sq_eq_one {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (h : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := by
  nlinarith [norm_nonneg v]

/-- Equidistant spacing in `ℝ^2` with `3` singleton classes at the vertices `(0, 0)`, `(1, 0)`,
and `(1/2, √3/2)` of a unit equilateral triangle. -/
def exampleEquilateralTriangle : EquidistantSpacing 3 2 where
  classes := ![{!₂[(0 : ℝ), 0]}, {!₂[(1 : ℝ), 0]}, {!₂[(1 / 2 : ℝ), Real.sqrt 3 / 2]}]
  isEquidistant := by
    refine IsEquidistantSpacing.of_two_le (by decide) (fun i ↦ by fin_cases i <;> simp) ?_
    intro i j hij x hx y hy
    apply norm_eq_one_of_sq_eq_one
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      rcases hx with rfl
      rcases hy with rfl
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Equidistant spacing in `ℝ^2` with `2` two-point classes `{(3/5, 0), (-3/5, 0)}` and
`{(0, 4/5), (0, -4/5)}` forming the opposite vertex pairs of a unit-side rhombus. -/
def exampleRhombus : EquidistantSpacing 2 2 where
  classes := ![{!₂[(3 / 5 : ℝ), 0], !₂[(-3 / 5 : ℝ), 0]},
               {!₂[(0 : ℝ), 4 / 5], !₂[(0 : ℝ), -4 / 5]}]
  isEquidistant := by
    refine IsEquidistantSpacing.of_two_le (by decide) (fun i ↦ by fin_cases i <;> simp) ?_
    intro i j hij x hx y hy
    apply norm_eq_one_of_sq_eq_one
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- Equidistant spacing in `ℝ^2` with `2` classes given by the unit circle `Metric.sphere 0 1`
and the singleton `{0}` at the origin. -/
def exampleCircleOrigin : EquidistantSpacing 2 2 where
  classes := ![Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {(0 : EuclideanSpace ℝ (Fin 2))}]
  isEquidistant := by
    refine IsEquidistantSpacing.of_two_le (by decide) ?_ ?_
    · intro i
      fin_cases i
      · refine ⟨!₂[(1 : ℝ), 0], ?_⟩
        simp only [Fin.zero_eta, Matrix.cons_val_zero, mem_sphere_zero_iff_norm]
        apply norm_eq_one_of_sq_eq_one
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num
      · simp
    · intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · rcases hy with rfl
        simpa using hx
      · rcases hx with rfl
        simpa [norm_neg] using hy

/-! ### Orthogonality, Minimal Affine Spans & Recoloring Trick -/

namespace EquidistantSpacing

variable {I J n : ℕ}

/-- Minimal affine subspace $A_i = \mathrm{aff}(Y_i)$ containing class `i`. -/
@[expose]
def classAffineSpan (Y : EquidistantSpacing I n) (i : Fin I) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  affineSpan ℝ (Y.classes i)

/-- Explicit unfolding of `classAffineSpan`. -/
theorem classAffineSpan_def (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.classAffineSpan i = affineSpan ℝ (Y.classes i) :=
  rfl

/-- Every class `Y.classes i` is contained in its minimal affine span `Y.classAffineSpan i`. -/
theorem classes_subset_classAffineSpan (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.classes i ⊆ (Y.classAffineSpan i : Set (EuclideanSpace ℝ (Fin n))) :=
  subset_affineSpan ℝ (Y.classes i)

/-- The minimal affine span `Y.classAffineSpan i` is nonempty as a set. -/
theorem classAffineSpan_nonempty (Y : EquidistantSpacing I n) (i : Fin I) :
    (Y.classAffineSpan i : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  (Y.nonempty_classes i).mono (Y.classes_subset_classAffineSpan i)

/-- Nonempty coercion instance on `Y.classAffineSpan i` for orthogonal projections. -/
instance instNonemptyClassAffineSpan (Y : EquidistantSpacing I n) (i : Fin I) :
    Nonempty (Y.classAffineSpan i) :=
  (Y.classAffineSpan_nonempty i).to_subtype

/-- Direction subspace $V_i = \mathrm{dir}(A_i) = \mathrm{vectorSpan}_{\mathbb{R}}(Y_i)$ of
differences of class `i`. -/
@[expose]
def classDirection (Y : EquidistantSpacing I n) (i : Fin I) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Y.classAffineSpan i).direction

/-- Explicit unfolding of `classDirection`. -/
theorem classDirection_def (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.classDirection i = (Y.classAffineSpan i).direction :=
  rfl

/-- `Y.classDirection i` equals `vectorSpan ℝ (Y.classes i)`. -/
theorem classDirection_eq_vectorSpan (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.classDirection i = vectorSpan ℝ (Y.classes i) :=
  direction_affineSpan ℝ (Y.classes i)

/-- Difference vectors between points of class `i` lie in `Y.classDirection i`. -/
theorem sub_mem_classDirection (Y : EquidistantSpacing I n) {i : Fin I}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Y.classes i) (hy : y ∈ Y.classes i) :
    x - y ∈ Y.classDirection i := by
  rw [classDirection_eq_vectorSpan]
  exact vsub_mem_vectorSpan ℝ hx hy

private lemma inner_sub_sub_eq_zero_of_norm_eq_one {n : ℕ}
    {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (h11 : ‖x₁ - y₁‖ = 1) (h22 : ‖x₂ - y₂‖ = 1) (h12 : ‖x₁ - y₂‖ = 1) (h21 : ‖x₂ - y₁‖ = 1) :
    ⟪x₁ - x₂, y₁ - y₂⟫ = 0 := by
  have s1 := norm_sub_sq_real x₁ y₁
  have s2 := norm_sub_sq_real x₂ y₂
  have s3 := norm_sub_sq_real x₁ y₂
  have s4 := norm_sub_sq_real x₂ y₁
  have hexp : ⟪x₁ - x₂, y₁ - y₂⟫ = ⟪x₁, y₁⟫ - ⟪x₁, y₂⟫ - ⟪x₂, y₁⟫ + ⟪x₂, y₂⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  rw [h11] at s1; rw [h22] at s2; rw [h12] at s3; rw [h21] at s4
  linarith

/-- Orthogonality of difference vectors from distinct classes: for `i ≠ j`, `yi, yi' ∈ Y_i`,
and `yj, yj' ∈ Y_j`, we have `⟪yi - yi', yj - yj'⟫ = 0`. -/
theorem inner_sub_sub_eq_zero (Y : EquidistantSpacing I n) {i j : Fin I} (hij : i ≠ j)
    {yi yi' yj yj' : EuclideanSpace ℝ (Fin n)}
    (hyi : yi ∈ Y.classes i) (hyi' : yi' ∈ Y.classes i)
    (hyj : yj ∈ Y.classes j) (hyj' : yj' ∈ Y.classes j) :
    ⟪yi - yi', yj - yj'⟫ = 0 :=
  inner_sub_sub_eq_zero_of_norm_eq_one (Y.norm_sub_eq_one hij hyi hyj)
    (Y.norm_sub_eq_one hij hyi' hyj') (Y.norm_sub_eq_one hij hyi hyj')
    (Y.norm_sub_eq_one hij hyi' hyj)

/-- Pairwise orthogonality of minimal affine spans of distinct classes: for `i ≠ j`,
`Y.classDirection i ⟂ Y.classDirection j`. -/
theorem classDirection_ortho (Y : EquidistantSpacing I n) {i j : Fin I} (hij : i ≠ j) :
    Y.classDirection i ⟂ Y.classDirection j := by
  rw [classDirection_eq_vectorSpan, classDirection_eq_vectorSpan, vectorSpan_def, vectorSpan_def,
    Submodule.isOrtho_span]
  rintro u ⟨yi, hyi, yi', hyi', rfl⟩ v ⟨yj, hyj, yj', hyj', rfl⟩
  exact Y.inner_sub_sub_eq_zero hij hyi hyi' hyj hyj'

/-- Recoloring of an equidistant spacing along a partition `p : Fin J → Set (Fin I)` of `Fin I`
into `J ≥ 2` nonempty pairwise disjoint parts covering `Set.univ`. -/
@[expose]
def recolor (Y : EquidistantSpacing I n) (p : Fin J → Set (Fin I)) (hJ : 2 ≤ J)
    (hp : (∀ j, (p j).Nonempty) ∧ Pairwise (Disjoint on p) ∧ (⋃ j, p j) = Set.univ) :
    EquidistantSpacing J n where
  classes j := ⋃ i ∈ p j, Y.classes i
  isEquidistant := by
    refine IsEquidistantSpacing.of_two_le hJ ?_ ?_
    · intro j
      obtain ⟨i, hi⟩ := hp.1 j
      obtain ⟨x, hx⟩ := Y.nonempty_classes i
      exact ⟨x, Set.mem_biUnion hi hx⟩
    · intro j₁ j₂ hj x hx y hy
      simp only [Set.mem_iUnion, exists_prop] at hx hy
      obtain ⟨i₁, hi₁, hxi₁⟩ := hx
      obtain ⟨i₂, hi₂, hyi₂⟩ := hy
      have hi : i₁ ≠ i₂ := by
        rintro rfl
        exact Set.disjoint_left.mp (hp.2.1 hj) hi₁ hi₂
      exact Y.norm_sub_eq_one hi hxi₁ hyi₂

/-- Class `j` of `Y.recolor p hJ hp` is the union of `Y.classes i` over `i ∈ p j`. -/
@[simp]
theorem recolor_classes (Y : EquidistantSpacing I n) (p : Fin J → Set (Fin I)) (hJ : 2 ≤ J)
    (hp : (∀ j, (p j).Nonempty) ∧ Pairwise (Disjoint on p) ∧ (⋃ j, p j) = Set.univ) (j : Fin J) :
    (Y.recolor p hJ hp).classes j = ⋃ i ∈ p j, Y.classes i :=
  rfl

/-- Recoloring preserves the total point locus. -/
@[simp]
theorem recolor_locus (Y : EquidistantSpacing I n) (p : Fin J → Set (Fin I)) (hJ : 2 ≤ J)
    (hp : (∀ j, (p j).Nonempty) ∧ Pairwise (Disjoint on p) ∧ (⋃ j, p j) = Set.univ) :
    (Y.recolor p hJ hp).locus = Y.locus := by
  ext x
  simp only [mem_locus_iff, recolor_classes, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, i, _, hxi⟩ ↦ ⟨i, hxi⟩, fun ⟨i, hxi⟩ ↦ ?_⟩
  have hi : i ∈ ⋃ j, p j := by rw [hp.2.2]; trivial
  obtain ⟨j, hij⟩ := Set.mem_iUnion.mp hi
  exact ⟨j, i, hij, hxi⟩

/-- Recoloring of an equidistant spacing induced by a surjective class map `f : Fin I → Fin J`
with `2 ≤ J`. -/
@[expose]
def recolorByMap (Y : EquidistantSpacing I n) (f : Fin I → Fin J) (hJ : 2 ≤ J)
    (hf : Function.Surjective f) : EquidistantSpacing J n :=
  Y.recolor (fun j ↦ f ⁻¹' {j}) hJ
    ⟨fun j ↦ let ⟨i, hi⟩ := hf j; ⟨i, hi⟩,
     fun _ _ hj ↦ Disjoint.preimage f (Set.disjoint_singleton.mpr hj),
     by ext i; simp⟩

/-- Class `j` of `Y.recolorByMap f hJ hf` is `⋃ i ∈ f ⁻¹' {j}, Y.classes i`. -/
@[simp]
theorem recolorByMap_classes (Y : EquidistantSpacing I n) (f : Fin I → Fin J) (hJ : 2 ≤ J)
    (hf : Function.Surjective f) (j : Fin J) :
    (Y.recolorByMap f hJ hf).classes j = ⋃ i ∈ f ⁻¹' {j}, Y.classes i :=
  rfl

/-- Restriction of an equidistant spacing to a nonempty subset of classes indexed by an embedding
`e : Fin J ↪ Fin I` with `1 ≤ J`. -/
@[expose]
def restrict (Y : EquidistantSpacing I n) (e : Fin J ↪ Fin I) (hJ : 1 ≤ J) :
    EquidistantSpacing J n where
  classes j := Y.classes (e j)
  isEquidistant := by
    rcases le_or_gt 2 J with hJ2 | hJ1
    · refine IsEquidistantSpacing.of_two_le hJ2 (fun j ↦ Y.nonempty_classes (e j)) ?_
      intro j₁ j₂ hj x hx y hy
      exact Y.norm_sub_eq_one (e.injective.ne hj) hx hy
    · have hJeq : J = 1 := by omega
      rcases le_or_gt 2 I with hI2 | hI1
      · let j0 : Fin J := ⟨0, hJ⟩
        obtain ⟨k, hk⟩ : ∃ k : Fin I, k ≠ e j0 := by
          by_cases h0 : (⟨0, by omega⟩ : Fin I) = e j0
          · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
            have : (⟨0, by omega⟩ : Fin I) = ⟨1, by omega⟩ := h0.trans h1.symm
            simp at this
          · exact ⟨⟨0, by omega⟩, h0⟩
        obtain ⟨c, hc⟩ := Y.nonempty_classes k
        refine IsEquidistantSpacing.of_eq_one hJeq (fun j ↦ Y.nonempty_classes (e j))
          c 1 zero_le_one le_rfl fun j y hy ↦ ?_
        have hj : j = j0 := by subst hJeq; exact Subsingleton.elim j j0
        subst hj
        exact Y.norm_sub_eq_one hk.symm hy hc
      · have hIeq : I = 1 := by have := Y.one_le; omega
        obtain ⟨c, r, hr0, hr1, hcr⟩ := Y.isEquidistant.2.2.2 hIeq
        exact IsEquidistantSpacing.of_eq_one hJeq (fun j ↦ Y.nonempty_classes (e j))
          c r hr0 hr1 fun j y hy ↦ hcr (e j) y hy

/-- Class `j` of `Y.restrict e hJ` is `Y.classes (e j)`. -/
@[simp]
theorem restrict_classes (Y : EquidistantSpacing I n) (e : Fin J ↪ Fin I) (hJ : 1 ≤ J)
    (j : Fin J) :
    (Y.restrict e hJ).classes j = Y.classes (e j) :=
  rfl

/-- Minimal affine span of class `j` in `Y.restrict e hJ`. -/
@[simp]
theorem restrict_classAffineSpan (Y : EquidistantSpacing I n) (e : Fin J ↪ Fin I) (hJ : 1 ≤ J)
    (j : Fin J) :
    (Y.restrict e hJ).classAffineSpan j = Y.classAffineSpan (e j) :=
  rfl

/-- Direction subspace of class `j` in `Y.restrict e hJ`. -/
@[simp]
theorem restrict_classDirection (Y : EquidistantSpacing I n) (e : Fin J ↪ Fin I) (hJ : 1 ≤ J)
    (j : Fin J) :
    (Y.restrict e hJ).classDirection j = Y.classDirection (e j) :=
  rfl

/-- Strong orthogonality: for any subset `S : Set (Fin I)` of class indices, the affine hulls of
`⋃ i ∈ S, Y.classes i` and `⋃ i ∈ Sᶜ, Y.classes i` have orthogonal directions. -/
theorem strong_ortho (Y : EquidistantSpacing I n) (S : Set (Fin I)) :
    (affineSpan ℝ (⋃ i ∈ S, Y.classes i)).direction ⟂
      (affineSpan ℝ (⋃ i ∈ Sᶜ, Y.classes i)).direction := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_def, vectorSpan_def,
    Submodule.isOrtho_span]
  rintro u ⟨x₁, hx₁, x₂, hx₂, rfl⟩ v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  simp only [Set.mem_iUnion, exists_prop, Set.mem_compl_iff] at hx₁ hx₂ hy₁ hy₂
  obtain ⟨i₁, hi₁S, hxi₁⟩ := hx₁; obtain ⟨i₂, hi₂S, hxi₂⟩ := hx₂
  obtain ⟨j₁, hj₁S, hyj₁⟩ := hy₁; obtain ⟨j₂, hj₂S, hyj₂⟩ := hy₂
  exact inner_sub_sub_eq_zero_of_norm_eq_one
    (Y.norm_sub_eq_one (by rintro rfl; exact hj₁S hi₁S) hxi₁ hyj₁)
    (Y.norm_sub_eq_one (by rintro rfl; exact hj₂S hi₂S) hxi₂ hyj₂)
    (Y.norm_sub_eq_one (by rintro rfl; exact hj₂S hi₁S) hxi₁ hyj₂)
    (Y.norm_sub_eq_one (by rintro rfl; exact hj₁S hi₂S) hxi₂ hyj₁)

end EquidistantSpacing

/-- Necessity of `2 ≤ J` in the recoloring trick: merging all classes of `exampleCircleOrigin`
into a single class fails `IsEquidistantSpacing`. -/
theorem not_isEquidistantSpacing_singleton_exampleCircleOrigin_locus :
    ¬ IsEquidistantSpacing (fun _ : Fin 1 ↦ exampleCircleOrigin.locus) := by
  intro h
  obtain ⟨c, r, _, _, hcr⟩ := h.2.2.2 rfl
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ exampleCircleOrigin.locus :=
    EquidistantSpacing.mem_locus_iff _ |>.mpr ⟨1, by simp [exampleCircleOrigin]⟩
  have hmem_pm (s : ℝ) (hs : s ^ 2 = 1) : !₂[s, 0] ∈ exampleCircleOrigin.locus := by
    refine EquidistantSpacing.mem_locus_iff _ |>.mpr ⟨0, ?_⟩
    simp only [exampleCircleOrigin, Matrix.cons_val_zero, mem_sphere_zero_iff_norm]
    apply norm_eq_one_of_sq_eq_one
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [hs]
  have eq0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - c‖ ^ 2 = r ^ 2 := by rw [hcr 0 _ h0]
  have eqp : ‖!₂[(1 : ℝ), 0] - c‖ ^ 2 = r ^ 2 := by rw [hcr 0 _ (hmem_pm 1 (by norm_num))]
  have eqm : ‖!₂[(-1 : ℝ), 0] - c‖ ^ 2 = r ^ 2 := by rw [hcr 0 _ (hmem_pm (-1) (by norm_num))]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at eq0 eqp eqm
  simp only [PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_sub] at eq0 eqp eqm
  nlinarith

/-! ### Projection Theorem, Centers, Radii & Tri-Part Orthogonality -/

private lemma midpoint_reflection_eq_add_starProjection {n : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ A) :
    midpoint ℝ x (EuclideanGeometry.reflection A x) =
      p₀ + (A.direction.starProjection (x - p₀) : EuclideanSpace ℝ (Fin n)) := by
  rw [EuclideanGeometry.reflection_apply_of_mem A x hp₀, Submodule.reflection_apply,
    vsub_eq_sub, vadd_eq_add, midpoint_eq_smul_add, invOf_eq_inv]
  ext k; simp; ring

private lemma midpoint_reflection_mem {n : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) :
    midpoint ℝ x (EuclideanGeometry.reflection A x) ∈ A := by
  obtain ⟨⟨p₀, hp₀⟩⟩ := ‹Nonempty A›
  rw [midpoint_reflection_eq_add_starProjection A x hp₀, add_comm, ← vadd_eq_add]
  exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _) hp₀

private lemma sub_midpoint_reflection_mem_direction_orthogonal {n : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) :
    x - midpoint ℝ x (EuclideanGeometry.reflection A x) ∈ A.directionᗮ := by
  obtain ⟨⟨p₀, hp₀⟩⟩ := ‹Nonempty A›
  rw [midpoint_reflection_eq_add_starProjection A x hp₀,
    show x - (p₀ + (A.direction.starProjection (x - p₀) : EuclideanSpace ℝ (Fin n))) =
      (x - p₀) - A.direction.starProjection (x - p₀) by abel]
  exact Submodule.sub_starProjection_mem_orthogonal (x - p₀)

private lemma norm_sub_sq_eq_norm_sub_midpoint_reflection_sq_add {n : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A) :
    ‖y - x‖ ^ 2 =
      ‖y - midpoint ℝ x (EuclideanGeometry.reflection A x)‖ ^ 2 +
        ‖x - midpoint ℝ x (EuclideanGeometry.reflection A x)‖ ^ 2 := by
  set m := midpoint ℝ x (EuclideanGeometry.reflection A x)
  have hdir : y - m ∈ A.direction :=
    AffineSubspace.vsub_mem_direction hy (midpoint_reflection_mem A x)
  have hortho : ⟪y - m, m - x⟫ = 0 := by
    rw [show m - x = -(x - m) by abel, inner_neg_right,
      Submodule.inner_right_of_mem_orthogonal hdir
        (sub_midpoint_reflection_mem_direction_orthogonal A x),
      neg_zero]
  rw [show y - x = (y - m) + (m - x) by abel, sq, sq, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_real hortho, norm_sub_rev m x]

namespace EquidistantSpacing

variable {I J n : ℕ}

/-- Orthogonal projection of a point `x` onto `Y.classAffineSpan i`, realized as the midpoint of
`x` and its Euclidean reflection across `Y.classAffineSpan i`. -/
@[expose]
def projClassAffineSpan (Y : EquidistantSpacing I n) (i : Fin I)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  midpoint ℝ x (EuclideanGeometry.reflection (Y.classAffineSpan i) x)

/-- Explicit definition of `projClassAffineSpan`. -/
theorem projClassAffineSpan_def (Y : EquidistantSpacing I n) (i : Fin I)
    (x : EuclideanSpace ℝ (Fin n)) :
    Y.projClassAffineSpan i x =
      midpoint ℝ x (EuclideanGeometry.reflection (Y.classAffineSpan i) x) :=
  rfl

/-- Equivalence of `Y.projClassAffineSpan i x` with `p₀ + (Y.classDirection i).starProjection`
for any basepoint `p₀ ∈ Y.classAffineSpan i`. -/
theorem projClassAffineSpan_eq_add_starProjection (Y : EquidistantSpacing I n) (i : Fin I)
    (x : EuclideanSpace ℝ (Fin n)) {p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : p₀ ∈ Y.classAffineSpan i) :
    Y.projClassAffineSpan i x =
      p₀ + ((Y.classDirection i).starProjection (x - p₀) : EuclideanSpace ℝ (Fin n)) :=
  midpoint_reflection_eq_add_starProjection (Y.classAffineSpan i) x hp₀

/-- `Y.projClassAffineSpan i x` belongs to `Y.classAffineSpan i`. -/
theorem projClassAffineSpan_mem (Y : EquidistantSpacing I n) (i : Fin I)
    (x : EuclideanSpace ℝ (Fin n)) :
    Y.projClassAffineSpan i x ∈ Y.classAffineSpan i :=
  midpoint_reflection_mem (Y.classAffineSpan i) x

/-- `x - Y.projClassAffineSpan i x` lies in `(Y.classDirection i)ᗮ`. -/
theorem sub_projClassAffineSpan_mem_orthogonal (Y : EquidistantSpacing I n) (i : Fin I)
    (x : EuclideanSpace ℝ (Fin n)) :
    x - Y.projClassAffineSpan i x ∈ (Y.classDirection i)ᗮ :=
  sub_midpoint_reflection_mem_direction_orthogonal (Y.classAffineSpan i) x

/-- Set $\mathcal{A}_i = \{(c, r) \in \mathbb{R}^n \times \mathbb{R} : Y_i \subseteq S_r(c)\}$ of
circumscribing center-radius pairs for class `i`. -/
@[expose]
def equidistantPairs (Y : EquidistantSpacing I n) (i : Fin I) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {cr | Y.classes i ⊆ Metric.sphere cr.1 cr.2}

/-- Explicit definition of `equidistantPairs`. -/
theorem equidistantPairs_def (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.equidistantPairs i = {cr | Y.classes i ⊆ Metric.sphere cr.1 cr.2} :=
  rfl

/-- Membership in `Y.equidistantPairs i`. -/
@[simp]
theorem mem_equidistantPairs_iff (Y : EquidistantSpacing I n) {i : Fin I}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    (c, r) ∈ Y.equidistantPairs i ↔ ∀ y ∈ Y.classes i, ‖y - c‖ = r := by
  simp [equidistantPairs, Set.subset_def]

/-- Every radius appearing in `Y.equidistantPairs i` is nonnegative because `Y.classes i` is
nonempty. -/
theorem nonneg_of_mem_equidistantPairs (Y : EquidistantSpacing I n) {i : Fin I}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (h : (c, r) ∈ Y.equidistantPairs i) : 0 ≤ r := by
  obtain ⟨y, hy⟩ := Y.nonempty_classes i
  rw [← (Y.mem_equidistantPairs_iff).mp h y hy]
  exact norm_nonneg _

/-- First part of the Projection Theorem: `Y.equidistantPairs i` contains a pair with radius `≤ 1`.
-/
theorem exists_mem_equidistantPairs_le_one (Y : EquidistantSpacing I n) (i : Fin I) :
    ∃ c : EuclideanSpace ℝ (Fin n), ∃ r : ℝ, r ≤ 1 ∧ (c, r) ∈ Y.equidistantPairs i := by
  rcases le_or_gt 2 I with hI2 | hI1
  · obtain ⟨j, hj⟩ : ∃ j : Fin I, j ≠ i := by
      by_cases h0 : (⟨0, by omega⟩ : Fin I) = i
      · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
        have : (⟨0, by omega⟩ : Fin I) = ⟨1, by omega⟩ := h0.trans h1.symm
        simp at this
      · exact ⟨⟨0, by omega⟩, h0⟩
    obtain ⟨yj, hyj⟩ := Y.nonempty_classes j
    exact ⟨yj, 1, le_rfl,
      (Y.mem_equidistantPairs_iff).mpr fun y hy ↦ Y.norm_sub_eq_one hj.symm hy hyj⟩
  · have hIeq : I = 1 := by have := Y.one_le; omega
    obtain ⟨c, r, _, hr1, hcr⟩ := Y.isEquidistant.2.2.2 hIeq
    exact ⟨c, r, hr1, (Y.mem_equidistantPairs_iff).mpr (hcr i)⟩

/-- `Y.equidistantPairs i` is nonempty for every class `i`. -/
theorem equidistantPairs_nonempty (Y : EquidistantSpacing I n) (i : Fin I) :
    (Y.equidistantPairs i).Nonempty := by
  obtain ⟨c, r, _, hcr⟩ := Y.exists_mem_equidistantPairs_le_one i
  exact ⟨(c, r), hcr⟩

/-- Projecting any `(c, r) ∈ Y.equidistantPairs i` orthogonally onto `Y.classAffineSpan i` yields
a pair in `Y.equidistantPairs i` with squared radius `r ^ 2 - ‖c - proj(c)‖ ^ 2`. -/
private theorem proj_mem_equidistantPairs (Y : EquidistantSpacing I n) {i : Fin I}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (h : (c, r) ∈ Y.equidistantPairs i) :
    let c' : EuclideanSpace ℝ (Fin n) :=
      midpoint ℝ c (EuclideanGeometry.reflection (Y.classAffineSpan i) c)
    0 ≤ r ^ 2 - ‖c - c'‖ ^ 2 ∧
      (c', Real.sqrt (r ^ 2 - ‖c - c'‖ ^ 2)) ∈ Y.equidistantPairs i := by
  intro c'
  obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes i
  have hpyth₀ :=
    norm_sub_sq_eq_norm_sub_midpoint_reflection_sq_add (Y.classAffineSpan i) c
      (Y.classes_subset_classAffineSpan i hy₀)
  have hnorm₀ : ‖y₀ - c‖ = r := (Y.mem_equidistantPairs_iff).mp h y₀ hy₀
  have hnonneg : 0 ≤ r ^ 2 - ‖c - c'‖ ^ 2 := by
    rw [hnorm₀] at hpyth₀
    nlinarith [sq_nonneg ‖y₀ - c'‖]
  refine ⟨hnonneg, (Y.mem_equidistantPairs_iff).mpr fun y hy ↦ ?_⟩
  have hpyth :=
    norm_sub_sq_eq_norm_sub_midpoint_reflection_sq_add (Y.classAffineSpan i) c
      (Y.classes_subset_classAffineSpan i hy)
  have hnorm : ‖y - c‖ = r := (Y.mem_equidistantPairs_iff).mp h y hy
  have hsq : ‖y - c'‖ ^ 2 = r ^ 2 - ‖c - c'‖ ^ 2 := by
    rw [hnorm] at hpyth
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (y - c')), hsq]

/-- Uniqueness of circumscribing centers inside `Y.classAffineSpan i`. -/
private theorem eq_of_mem_classAffineSpan_of_mem_equidistantPairs (Y : EquidistantSpacing I n)
    {i : Fin I} {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hc₁ : c₁ ∈ Y.classAffineSpan i) (hc₂ : c₂ ∈ Y.classAffineSpan i)
    (h₁ : (c₁, r₁) ∈ Y.equidistantPairs i) (h₂ : (c₂, r₂) ∈ Y.equidistantPairs i) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes i
  have hdiff_dir : c₁ - c₂ ∈ Y.classDirection i := AffineSubspace.vsub_mem_direction hc₁ hc₂
  have hdiff_ortho : c₁ - c₂ ∈ (Y.classDirection i)ᗮ := by
    rw [classDirection_eq_vectorSpan, vectorSpan_def, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨y, hy, y', hy', rfl⟩
    change ⟪y - y', c₁ - c₂⟫ = 0
    have hy1 : ‖y - c₁‖ ^ 2 = r₁ ^ 2 := by rw [(Y.mem_equidistantPairs_iff).mp h₁ y hy]
    have hy'1 : ‖y' - c₁‖ ^ 2 = r₁ ^ 2 := by rw [(Y.mem_equidistantPairs_iff).mp h₁ y' hy']
    have hy2 : ‖y - c₂‖ ^ 2 = r₂ ^ 2 := by rw [(Y.mem_equidistantPairs_iff).mp h₂ y hy]
    have hy'2 : ‖y' - c₂‖ ^ 2 = r₂ ^ 2 := by rw [(Y.mem_equidistantPairs_iff).mp h₂ y' hy']
    rw [norm_sub_sq_real] at hy1 hy'1 hy2 hy'2
    have hinner : ⟪y - y', c₁ - c₂⟫ = ⟪y, c₁⟫ - ⟪y, c₂⟫ - ⟪y', c₁⟫ + ⟪y', c₂⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    linarith [real_inner_comm y c₁, real_inner_comm y' c₁, real_inner_comm y c₂,
      real_inner_comm y' c₂]
  have hzero : c₁ - c₂ = 0 := by
    have hmem : c₁ - c₂ ∈ Y.classDirection i ⊓ (Y.classDirection i)ᗮ := ⟨hdiff_dir, hdiff_ortho⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  obtain rfl : c₁ = c₂ := sub_eq_zero.mp hzero
  exact ⟨rfl, ((Y.mem_equidistantPairs_iff).mp h₁ y₀ hy₀).symm.trans
    ((Y.mem_equidistantPairs_iff).mp h₂ y₀ hy₀)⟩

/-- Existence of a center in `Y.classAffineSpan i` and a radius `≤ 1` circumscribing class `i`. -/
private theorem exists_center_in_classAffineSpan (Y : EquidistantSpacing I n) (i : Fin I) :
    ∃ cr : EuclideanSpace ℝ (Fin n) × ℝ,
      cr.1 ∈ Y.classAffineSpan i ∧ cr.2 ≤ 1 ∧ cr ∈ Y.equidistantPairs i := by
  obtain ⟨c₀, r₀, hr₀1, hc₀⟩ := Y.exists_mem_equidistantPairs_le_one i
  have hr₀0 : 0 ≤ r₀ := Y.nonneg_of_mem_equidistantPairs hc₀
  obtain ⟨_, hproj⟩ := proj_mem_equidistantPairs Y hc₀
  refine ⟨(midpoint ℝ c₀ (EuclideanGeometry.reflection (Y.classAffineSpan i) c₀), _),
    midpoint_reflection_mem (Y.classAffineSpan i) c₀,
    Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩, hproj⟩
  nlinarith [sq_nonneg ‖c₀ -
    midpoint ℝ c₀ (EuclideanGeometry.reflection (Y.classAffineSpan i) c₀)‖]

/-- The unique center $c_i \in A_i$ of class `i` in an equidistant spacing. -/
def center (Y : EquidistantSpacing I n) (i : Fin I) : EuclideanSpace ℝ (Fin n) :=
  (exists_center_in_classAffineSpan Y i).choose.1

/-- The minimal circumscribing radius $r_i \in [0, 1]$ of class `i` in an equidistant spacing. -/
def radius (Y : EquidistantSpacing I n) (i : Fin I) : ℝ :=
  (exists_center_in_classAffineSpan Y i).choose.2

/-- `Y.center i` lies in the minimal affine span `Y.classAffineSpan i`. -/
theorem center_mem_classAffineSpan (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.center i ∈ Y.classAffineSpan i :=
  (exists_center_in_classAffineSpan Y i).choose_spec.1

/-- `Y.radius i` is at most `1`. -/
theorem radius_le_one (Y : EquidistantSpacing I n) (i : Fin I) : Y.radius i ≤ 1 :=
  (exists_center_in_classAffineSpan Y i).choose_spec.2.1

/-- `(Y.center i, Y.radius i)` belongs to `Y.equidistantPairs i`. -/
theorem center_radius_mem_equidistantPairs (Y : EquidistantSpacing I n) (i : Fin I) :
    (Y.center i, Y.radius i) ∈ Y.equidistantPairs i :=
  (exists_center_in_classAffineSpan Y i).choose_spec.2.2

/-- `Y.radius i` is nonnegative. -/
theorem radius_nonneg (Y : EquidistantSpacing I n) (i : Fin I) : 0 ≤ Y.radius i :=
  Y.nonneg_of_mem_equidistantPairs (Y.center_radius_mem_equidistantPairs i)

/-- `Y.radius i` belongs to `[0, 1]`. -/
theorem radius_mem_Icc (Y : EquidistantSpacing I n) (i : Fin I) : Y.radius i ∈ Set.Icc 0 1 :=
  ⟨Y.radius_nonneg i, Y.radius_le_one i⟩

/-- Every point of `Y.classes i` has distance `Y.radius i` from `Y.center i`. -/
@[simp]
theorem norm_sub_center_eq_radius (Y : EquidistantSpacing I n) {i : Fin I}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.classes i) : ‖y - Y.center i‖ = Y.radius i :=
  (Y.mem_equidistantPairs_iff).mp (Y.center_radius_mem_equidistantPairs i) y hy

/-- Reversed-subtraction variant of `norm_sub_center_eq_radius`. -/
theorem norm_center_sub_eq_radius (Y : EquidistantSpacing I n) {i : Fin I}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.classes i) : ‖Y.center i - y‖ = Y.radius i := by
  rw [norm_sub_rev, Y.norm_sub_center_eq_radius hy]

/-- Metric distance formulation of `norm_sub_center_eq_radius`. -/
@[simp]
theorem dist_center_eq_radius (Y : EquidistantSpacing I n) {i : Fin I}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.classes i) : dist y (Y.center i) = Y.radius i := by
  rw [dist_eq_norm, Y.norm_sub_center_eq_radius hy]

/-- Uniqueness characterization of `Y.center i` and `Y.radius i`: any `c ∈ Y.classAffineSpan i`
and `r : ℝ` satisfying `∀ y ∈ Y.classes i, ‖y - c‖ = r` equal `Y.center i` and `Y.radius i`. -/
theorem eq_center_and_radius_of_mem_classAffineSpan (Y : EquidistantSpacing I n) {i : Fin I}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hc : c ∈ Y.classAffineSpan i)
    (hdist : ∀ y ∈ Y.classes i, ‖y - c‖ = r) :
    c = Y.center i ∧ r = Y.radius i :=
  eq_of_mem_classAffineSpan_of_mem_equidistantPairs Y hc (Y.center_mem_classAffineSpan i)
    ((Y.mem_equidistantPairs_iff).mpr hdist) (Y.center_radius_mem_equidistantPairs i)

/-- Every `(c, r) ∈ Y.equidistantPairs i` projects onto `Y.center i` in `Y.classAffineSpan i`,
with `r ^ 2 = Y.radius i ^ 2 + ‖c - Y.center i‖ ^ 2`. -/
theorem orthogonalProjection_eq_center_of_mem_equidistantPairs (Y : EquidistantSpacing I n)
    {i : Fin I} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (h : (c, r) ∈ Y.equidistantPairs i) :
    midpoint ℝ c (EuclideanGeometry.reflection (Y.classAffineSpan i) c) = Y.center i ∧
      r ^ 2 = Y.radius i ^ 2 + ‖c - Y.center i‖ ^ 2 := by
  obtain ⟨hnonneg, hproj⟩ := proj_mem_equidistantPairs Y h
  obtain ⟨hceq, hreq⟩ := eq_of_mem_classAffineSpan_of_mem_equidistantPairs Y
    (midpoint_reflection_mem (Y.classAffineSpan i) c) (Y.center_mem_classAffineSpan i) hproj
    (Y.center_radius_mem_equidistantPairs i)
  refine ⟨hceq, ?_⟩
  have hsq :
      Real.sqrt
          (r ^ 2 -
            ‖c - midpoint ℝ c (EuclideanGeometry.reflection (Y.classAffineSpan i) c)‖ ^ 2) ^ 2 =
        Y.radius i ^ 2 := by rw [hreq]
  rw [Real.sq_sqrt hnonneg, hceq] at hsq
  linarith

/-- Second part of the Projection Theorem (minimality): `Y.radius i` is the least second
coordinate among all pairs in `Y.equidistantPairs i`. -/
theorem isLeast_radius (Y : EquidistantSpacing I n) (i : Fin I) :
    IsLeast (Prod.snd '' Y.equidistantPairs i) (Y.radius i) := by
  refine ⟨⟨(Y.center i, Y.radius i), Y.center_radius_mem_equidistantPairs i, rfl⟩, ?_⟩
  rintro r ⟨⟨c, r⟩, hcr, rfl⟩
  have hr0 : 0 ≤ r := Y.nonneg_of_mem_equidistantPairs hcr
  have hsq := (Y.orthogonalProjection_eq_center_of_mem_equidistantPairs hcr).2
  nlinarith [Y.radius_nonneg i, sq_nonneg ‖c - Y.center i‖]

/-- Second part of the Projection Theorem (uniqueness): `Y.center i` is the unique point `c`
satisfying `(c, Y.radius i) ∈ Y.equidistantPairs i`. -/
theorem existsUnique_center_mem_equidistantPairs (Y : EquidistantSpacing I n) (i : Fin I) :
    ∃! c : EuclideanSpace ℝ (Fin n), (c, Y.radius i) ∈ Y.equidistantPairs i := by
  refine ⟨Y.center i, Y.center_radius_mem_equidistantPairs i, fun c hc ↦ ?_⟩
  have hsq := (Y.orthogonalProjection_eq_center_of_mem_equidistantPairs hc).2
  have hnorm0 : ‖c - Y.center i‖ = 0 := by nlinarith [norm_nonneg (c - Y.center i)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Third part of the Projection Theorem (pointwise form): for any `j ≠ i` and `y ∈ Y.classes j`,
the orthogonal projection of `y` onto `Y.classAffineSpan i` equals `Y.center i`. -/
theorem orthogonalProjection_classAffineSpan_eq_center (Y : EquidistantSpacing I n) {i j : Fin I}
    (hij : j ≠ i) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.classes j) :
    midpoint ℝ y (EuclideanGeometry.reflection (Y.classAffineSpan i) y) = Y.center i :=
  (Y.orthogonalProjection_eq_center_of_mem_equidistantPairs <|
    (Y.mem_equidistantPairs_iff).mpr fun _ hx ↦ Y.norm_sub_eq_one hij.symm hx hy).1

/-- Third part of the Projection Theorem (set image form): for any nonempty set `S : Set (Fin I)`
of class indices with `i ∉ S`, projecting `⋃ j ∈ S, Y.classes j` orthogonally onto
`Y.classAffineSpan i` yields `{Y.center i}`. -/
theorem image_orthogonalProjection_biUnion_eq_singleton_center (Y : EquidistantSpacing I n)
    {i : Fin I} {S : Set (Fin I)} (hS : S.Nonempty) (hi : i ∉ S) :
    (fun y ↦ midpoint ℝ y (EuclideanGeometry.reflection (Y.classAffineSpan i) y)) ''
        (⋃ j ∈ S, Y.classes j) = {Y.center i} := by
  ext z
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, ⟨j, hjS, hyj⟩, hproj⟩ ↦ hproj.symm.trans
    (Y.orthogonalProjection_classAffineSpan_eq_center (by rintro rfl; exact hi hjS) hyj), ?_⟩
  rintro rfl
  obtain ⟨j, hjS⟩ := hS
  obtain ⟨y, hyj⟩ := Y.nonempty_classes j
  exact ⟨y, ⟨j, hjS, hyj⟩,
    Y.orthogonalProjection_classAffineSpan_eq_center (by rintro rfl; exact hi hjS) hyj⟩

/-- Restriction preserves centers for all `1 ≤ J`. -/
@[simp]
theorem restrict_center (Y : EquidistantSpacing I n) (e : Fin J ↪ Fin I) (hJ : 1 ≤ J)
    (k : Fin J) :
    (Y.restrict e hJ).center k = Y.center (e k) := by
  refine ((Y.restrict e hJ).eq_center_and_radius_of_mem_classAffineSpan
    (r := Y.radius (e k)) ?_ fun y hy ↦ Y.norm_sub_center_eq_radius hy).1.symm
  rw [restrict_classAffineSpan]
  exact Y.center_mem_classAffineSpan (e k)

/-- Restriction preserves radii for all `1 ≤ J`. -/
@[simp]
theorem restrict_radius (Y : EquidistantSpacing I n) (e : Fin J ↪ Fin I) (hJ : 1 ≤ J)
    (k : Fin J) :
    (Y.restrict e hJ).radius k = Y.radius (e k) := by
  refine ((Y.restrict e hJ).eq_center_and_radius_of_mem_classAffineSpan
    (c := Y.center (e k)) ?_ fun y hy ↦ Y.norm_sub_center_eq_radius hy).2.symm
  rw [restrict_classAffineSpan]
  exact Y.center_mem_classAffineSpan (e k)

/-- Minimal affine span $\mathrm{aff}(c_1, \dots, c_I)$ of all class centers. -/
@[expose]
def centersAffineSpan (Y : EquidistantSpacing I n) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  affineSpan ℝ (Set.range Y.center)

/-- Explicit definition of `centersAffineSpan`. -/
theorem centersAffineSpan_def (Y : EquidistantSpacing I n) :
    Y.centersAffineSpan = affineSpan ℝ (Set.range Y.center) :=
  rfl

/-- Every center `Y.center i` belongs to `Y.centersAffineSpan`. -/
theorem center_mem_centersAffineSpan (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.center i ∈ Y.centersAffineSpan :=
  mem_affineSpan ℝ (Set.mem_range_self i)

/-- Direction subspace $\tilde V = \mathrm{vectorSpan}_{\mathbb{R}}(\{c_1, \dots, c_I\})$ spanned
by differences of class centers. -/
@[expose]
def centersDirection (Y : EquidistantSpacing I n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Y.centersAffineSpan.direction

/-- Explicit definition of `centersDirection`. -/
theorem centersDirection_def (Y : EquidistantSpacing I n) :
    Y.centersDirection = Y.centersAffineSpan.direction :=
  rfl

/-- `Y.centersDirection` equals `vectorSpan ℝ (Set.range Y.center)`. -/
theorem centersDirection_eq_vectorSpan (Y : EquidistantSpacing I n) :
    Y.centersDirection = vectorSpan ℝ (Set.range Y.center) :=
  direction_affineSpan ℝ (Set.range Y.center)

/-- Any difference `y - Y.center i` with `y ∈ Y.classes i` lies in `Y.classDirection i`. -/
theorem sub_center_mem_classDirection (Y : EquidistantSpacing I n) {i : Fin I}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.classes i) :
    y - Y.center i ∈ Y.classDirection i :=
  AffineSubspace.vsub_mem_direction (Y.classes_subset_classAffineSpan i hy)
    (Y.center_mem_classAffineSpan i)

/-- Pointwise tri-part orthogonality: for any `y ∈ Y.classes i` and any indices `j, k`,
`⟪y - Y.center i, Y.center j - Y.center k⟫ = 0`. -/
theorem inner_sub_center_center_sub_center_eq_zero (Y : EquidistantSpacing I n) {i : Fin I}
    (j k : Fin I) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.classes i) :
    ⟪y - Y.center i, Y.center j - Y.center k⟫ = 0 := by
  have hsingle : ∀ m : Fin I, ⟪y - Y.center i, Y.center i - Y.center m⟫ = 0 := by
    intro m
    rcases eq_or_ne m i with rfl | hmi
    · simp
    · obtain ⟨ym, hym⟩ := Y.nonempty_classes m
      have hdecomp : Y.center i - Y.center m = (Y.center i - ym) + (ym - Y.center m) := by abel
      rw [hdecomp, inner_add_right]
      have hortho : ym - Y.center i ∈ (Y.classDirection i)ᗮ := by
        have h := sub_midpoint_reflection_mem_direction_orthogonal (Y.classAffineSpan i) ym
        rwa [Y.orthogonalProjection_classAffineSpan_eq_center hmi hym] at h
      have h1 : ⟪y - Y.center i, Y.center i - ym⟫ = 0 := by
        rw [show Y.center i - ym = -(ym - Y.center i) by abel, inner_neg_right,
          Submodule.inner_right_of_mem_orthogonal (Y.sub_center_mem_classDirection hy) hortho,
          neg_zero]
      have h2 : ⟪y - Y.center i, ym - Y.center m⟫ = 0 :=
        (Y.classDirection_ortho hmi.symm).inner_eq
          (Y.sub_center_mem_classDirection hy) (Y.sub_center_mem_classDirection hym)
      rw [h1, h2, add_zero]
  rw [show Y.center j - Y.center k = (Y.center i - Y.center k) - (Y.center i - Y.center j) by abel,
    inner_sub_right, hsingle k, hsingle j, sub_zero]

/-- Tri-part orthogonality: every class direction `Y.classDirection i` is orthogonal to the
direction `Y.centersDirection` spanned by the centers. -/
theorem classDirection_ortho_centersDirection (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.classDirection i ⟂ Y.centersDirection := by
  rw [classDirection_eq_vectorSpan, centersDirection_eq_vectorSpan,
    vectorSpan_def, vectorSpan_def, Submodule.isOrtho_span]
  rintro u ⟨y₁, hy₁, y₂, hy₂, rfl⟩ v ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
  change ⟪y₁ - y₂, Y.center j - Y.center k⟫ = 0
  rw [show y₁ - y₂ = (y₁ - Y.center i) - (y₂ - Y.center i) by abel, inner_sub_left,
    Y.inner_sub_center_center_sub_center_eq_zero j k hy₁,
    Y.inner_sub_center_center_sub_center_eq_zero j k hy₂, sub_zero]

/-- Center-radius compatibility equation: for `i ≠ j`,
`‖Y.center i - Y.center j‖ ^ 2 = 1 - Y.radius i ^ 2 - Y.radius j ^ 2`. -/
theorem norm_center_sub_center_sq (Y : EquidistantSpacing I n) {i j : Fin I} (hij : i ≠ j) :
    ‖Y.center i - Y.center j‖ ^ 2 = 1 - Y.radius i ^ 2 - Y.radius j ^ 2 := by
  obtain ⟨yi, hyi⟩ := Y.nonempty_classes i
  obtain ⟨yj, hyj⟩ := Y.nonempty_classes j
  have h1 : ‖yi - yj‖ = 1 := Y.norm_sub_eq_one hij hyi hyj
  have hortho1 : ⟪yi - Y.center i, (Y.center i - Y.center j) + (Y.center j - yj)⟫ = 0 := by
    rw [inner_add_right, Y.inner_sub_center_center_sub_center_eq_zero i j hyi,
      show Y.center j - yj = -(yj - Y.center j) by abel, inner_neg_right,
      (Y.classDirection_ortho hij).inner_eq
        (Y.sub_center_mem_classDirection hyi) (Y.sub_center_mem_classDirection hyj),
      neg_zero, add_zero]
  have hortho2 : ⟪Y.center i - Y.center j, Y.center j - yj⟫ = 0 := by
    rw [show Y.center j - yj = -(yj - Y.center j) by abel, inner_neg_right, real_inner_comm,
      Y.inner_sub_center_center_sub_center_eq_zero i j hyj, neg_zero]
  have hpyth1 :
      ‖yi - yj‖ ^ 2 =
        ‖yi - Y.center i‖ ^ 2 + ‖(Y.center i - Y.center j) + (Y.center j - yj)‖ ^ 2 := by
    rw [show yi - yj = (yi - Y.center i) + ((Y.center i - Y.center j) + (Y.center j - yj)) by abel,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hortho1]
  have hpyth2 :
      ‖(Y.center i - Y.center j) + (Y.center j - yj)‖ ^ 2 =
        ‖Y.center i - Y.center j‖ ^ 2 + ‖Y.center j - yj‖ ^ 2 := by
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hortho2]
  rw [h1, Y.norm_sub_center_eq_radius hyi] at hpyth1
  rw [Y.norm_center_sub_eq_radius hyj] at hpyth2
  linarith

/-- Pairwise sum of squared radii bound: for `i ≠ j`, `Y.radius i ^ 2 + Y.radius j ^ 2 ≤ 1`. -/
theorem radius_sq_add_radius_sq_le_one (Y : EquidistantSpacing I n) {i j : Fin I} (hij : i ≠ j) :
    Y.radius i ^ 2 + Y.radius j ^ 2 ≤ 1 := by
  nlinarith [Y.norm_center_sub_center_sq hij, sq_nonneg ‖Y.center i - Y.center j‖]

/-- A class has radius zero if and only if it equals `{Y.center i}`. -/
theorem radius_eq_zero_iff_classes_eq_singleton (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.radius i = 0 ↔ Y.classes i = {Y.center i} := by
  constructor
  · intro hr
    ext y
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have h := Y.norm_sub_center_eq_radius hy
      rwa [hr, norm_eq_zero, sub_eq_zero] at h
    · rintro rfl
      obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes i
      have h := Y.norm_sub_center_eq_radius hy₀
      rw [hr, norm_eq_zero, sub_eq_zero] at h
      rwa [← h]
  · intro hsing
    have hmem : Y.center i ∈ Y.classes i := by rw [hsing]; exact Set.mem_singleton _
    have h := Y.norm_sub_center_eq_radius hmem
    simpa [eq_comm] using h

/-- `Y.radius i = 0` if and only if `Module.finrank ℝ (Y.classDirection i) = 0`. -/
theorem radius_eq_zero_iff_finrank_classDirection_eq_zero (Y : EquidistantSpacing I n)
    (i : Fin I) :
    Y.radius i = 0 ↔ Module.finrank ℝ (Y.classDirection i) = 0 := by
  rw [Y.radius_eq_zero_iff_classes_eq_singleton i, Submodule.finrank_eq_zero]
  refine ⟨fun hsing ↦ by rw [classDirection_eq_vectorSpan, hsing, vectorSpan_singleton],
    fun hbot ↦ ?_⟩
  ext y
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hmem := Y.sub_center_mem_classDirection hy
    rwa [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
  · rintro rfl
    obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes i
    have hmem := Y.sub_center_mem_classDirection hy₀
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
    rwa [← hmem]

/-- `0 < Y.radius i` if and only if `0 < Module.finrank ℝ (Y.classDirection i)`. -/
theorem radius_pos_iff_finrank_classDirection_pos (Y : EquidistantSpacing I n) (i : Fin I) :
    0 < Y.radius i ↔ 0 < Module.finrank ℝ (Y.classDirection i) := by
  have hr0 := Y.radius_nonneg i
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hle
    have hr := (Y.radius_eq_zero_iff_finrank_classDirection_eq_zero i).mpr (by omega)
    linarith
  · by_contra hle
    have hr : Y.radius i = 0 := le_antisymm (not_lt.mp hle) hr0
    have h0 := (Y.radius_eq_zero_iff_finrank_classDirection_eq_zero i).mp hr
    omega

/-- Combined family of subspaces `Option (Fin I) → Submodule ℝ (EuclideanSpace ℝ (Fin n))`
sending `some i` to `Y.classDirection i` and `none` to `Y.centersDirection`. -/
@[expose]
def extendedDirectionFamily (Y : EquidistantSpacing I n) :
    Option (Fin I) → Submodule ℝ (EuclideanSpace ℝ (Fin n))
  | some i => Y.classDirection i
  | none => Y.centersDirection

/-- Simp evaluation of `extendedDirectionFamily` at `some i`. -/
@[simp]
theorem extendedDirectionFamily_some (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.extendedDirectionFamily (some i) = Y.classDirection i :=
  rfl

/-- Simp evaluation of `extendedDirectionFamily` at `none`. -/
@[simp]
theorem extendedDirectionFamily_none (Y : EquidistantSpacing I n) :
    Y.extendedDirectionFamily none = Y.centersDirection :=
  rfl

/-- Pairwise orthogonality of `A_1, ..., A_I, aff(c_1, ..., c_I)`: the family
`Y.extendedDirectionFamily` is pairwise orthogonal. -/
theorem pairwise_ortho_extendedDirectionFamily (Y : EquidistantSpacing I n) :
    Pairwise (fun a b ↦ Y.extendedDirectionFamily a ⟂ Y.extendedDirectionFamily b) := by
  rintro (_ | i) (_ | j) hab
  · exact absurd rfl hab
  · exact (Y.classDirection_ortho_centersDirection j).symm
  · exact Y.classDirection_ortho_centersDirection i
  · exact Y.classDirection_ortho fun hij ↦ hab (congrArg some hij)

end EquidistantSpacing

/-! ### Helper Lemmas on Orthogonal Subspace Families and Spheres -/

private theorem sum_finrank_le_of_pairwise_isOrtho {ι : Type*} [Fintype ι] {n : ℕ}
    {V : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hV : Pairwise (fun i j ↦ V i ⟂ V j)) :
    ∑ i, Module.finrank ℝ (V i) ≤ n := by
  classical
  have hsup : ∀ s : Finset ι, ∑ i ∈ s, Module.finrank ℝ (V i) = Module.finrank ℝ ↥(s.sup V) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert, ih]
      have hs : s.sup V ≤ (V a)ᗮ := Finset.sup_le fun b hb ↦
        Submodule.isOrtho_iff_le.mp (hV (ne_of_mem_of_not_mem hb ha))
      have hinf : V a ⊓ s.sup V = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_left (V a) hs).trans_eq (Submodule.inf_orthogonal_eq_bot (V a)))
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V a) (s.sup V)
      rw [hinf, finrank_bot, add_zero] at hadd
      exact hadd.symm
  have hsum := (Finset.univ.sup V).finrank_add_finrank_orthogonal
  rw [← hsup Finset.univ, finrank_euclideanSpace_fin] at hsum
  omega

namespace EquidistantSpacing

/-- Total dimension bound for an equidistant spacing:
`finrank(centersDirection) + ∑ i, finrank(classDirection i) ≤ n`. -/
theorem finrank_centersDirection_add_sum_finrank_classDirection_le {I n : ℕ}
    (Y : EquidistantSpacing I n) :
    Module.finrank ℝ Y.centersDirection + ∑ i, Module.finrank ℝ (Y.classDirection i) ≤ n := by
  have h := sum_finrank_le_of_pairwise_isOrtho Y.pairwise_ortho_extendedDirectionFamily
  rw [Fintype.sum_option] at h
  exact h

end EquidistantSpacing

/-- For a subspace `V` of positive dimension and `0 < r`, the sphere intersection
`Metric.sphere c r ∩ AffineSubspace.mk' c V` is nonempty and spans `AffineSubspace.mk' c V`. -/
private theorem affineSpan_sphere_inter_mk'_eq {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hV : 0 < Module.finrank ℝ V) :
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.sphere c r ∩ (AffineSubspace.mk' c V : Set (EuclideanSpace ℝ (Fin n)))
    S.Nonempty ∧ affineSpan ℝ S = AffineSubspace.mk' c V := by
  intro S
  let b := stdOrthonormalBasis ℝ V
  let i0 : Fin (Module.finrank ℝ V) := ⟨0, hV⟩
  have hnorm_b : ∀ j : Fin (Module.finrank ℝ V), ‖(b j : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    fun j ↦ (Submodule.norm_coe (b j)).trans (b.orthonormal.1 j)
  have hmem_plus : ∀ j : Fin (Module.finrank ℝ V),
      c + r • (b j : EuclideanSpace ℝ (Fin n)) ∈ S := fun j ↦
    ⟨by rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hnorm_b j, mul_one],
     by rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk']; simpa using V.smul_mem r (b j).2⟩
  have hmem_minus : c - r • (b i0 : EuclideanSpace ℝ (Fin n)) ∈ S :=
    ⟨by rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr, hnorm_b i0, mul_one],
     by rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk']
        simpa [vsub_eq_sub] using V.neg_mem (V.smul_mem r (b i0).2)⟩
  refine ⟨⟨_, hmem_plus i0⟩, le_antisymm (affineSpan_le.mpr Set.inter_subset_right) ?_⟩
  have hc_mem : c ∈ affineSpan ℝ S := by
    let p₁ := c + r • (b i0 : EuclideanSpace ℝ (Fin n))
    let p₂ := c - r • (b i0 : EuclideanSpace ℝ (Fin n))
    have hmid : midpoint ℝ p₁ p₂ = c := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; ext k; simp [p₁, p₂]; ring
    have hp_sub : ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin n))) ⊆ S := by
      rintro x (rfl | rfl)
      · exact hmem_plus i0
      · exact hmem_minus
    rw [← hmid]
    exact affineSpan_mono ℝ hp_sub (AffineMap.lineMap_mem_affineSpan_pair (⅟2 : ℝ) p₁ p₂)
  have hdir_le : V ≤ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan]
    have hbasis_mem : ∀ j : Fin (Module.finrank ℝ V),
        (b j : EuclideanSpace ℝ (Fin n)) ∈ vectorSpan ℝ S := by
      intro j
      have hdiff : (c + r • (b j : EuclideanSpace ℝ (Fin n))) - c ∈ vectorSpan ℝ S :=
        vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
          (subset_affineSpan ℝ S (hmem_plus j)) hc_mem
      rw [add_sub_cancel_left] at hdiff
      simpa [inv_smul_smul₀ hr.ne'] using (vectorSpan ℝ S).smul_mem r⁻¹ hdiff
    intro v hv
    have hv_mem : (⟨v, hv⟩ : V) ∈ Submodule.span ℝ (Set.range (b : _ → V)) := by
      rw [← OrthonormalBasis.coe_toBasis, b.toBasis.span_eq]; trivial
    exact Submodule.span_induction
      (p := fun (w : V) _ ↦ (w : EuclideanSpace ℝ (Fin n)) ∈ vectorSpan ℝ S)
      (fun w hw ↦ by obtain ⟨j, rfl⟩ := Set.mem_range.mp hw; exact hbasis_mem j) (zero_mem _)
      (fun x y _ _ hx hy ↦ (vectorSpan ℝ S).add_mem hx hy)
      (fun a x _ hx ↦ (vectorSpan ℝ S).smul_mem a hx) hv_mem
  intro x hx
  rw [AffineSubspace.mem_mk'] at hx
  rw [← vsub_vadd x c]
  exact AffineSubspace.vadd_mem_of_mem_direction (hdir_le hx) hc_mem

/-! ### Radius Recipe, Characterization & Subspace Feasibility -/

/-- Radius recipe construction of an equidistant spacing: given `1 ≤ I`, radii `r i ∈ [0, 1]`,
centers `c i` satisfying `‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2` for `i ≠ j`, and pairwise
orthogonal subspaces `V i` orthogonal to `vectorSpan ℝ (Set.range c)` with
`0 < r i ↔ 0 < finrank (V i)`, setting `Y_i := Metric.sphere (c i) (r i) ∩ (c_i + V_i)` defines
an `EquidistantSpacing I n` with centers `c` and radii `r`. -/
@[expose]
def constructSpacing {I n : ℕ} (hI : 1 ≤ I) (r : Fin I → ℝ) (hr : ∀ i, r i ∈ Set.Icc 0 1)
    (c : Fin I → EuclideanSpace ℝ (Fin n))
    (V : Fin I → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hc : ∀ i j, i ≠ j → ‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2)
    (hdim : ∀ i, 0 < r i ↔ 0 < Module.finrank ℝ (V i))
    (hVortho : Pairwise (fun i j ↦ V i ⟂ V j))
    (hVcenters : ∀ i, V i ⟂ vectorSpan ℝ (Set.range c)) :
    EquidistantSpacing I n where
  classes i := Metric.sphere (c i) (r i) ∩ (AffineSubspace.mk' (c i) (V i) : Set _)
  isEquidistant := by
    have hne : ∀ i,
        (Metric.sphere (c i) (r i) ∩ (AffineSubspace.mk' (c i) (V i) : Set _)).Nonempty := by
      intro i
      rcases eq_or_lt_of_le (hr i).1 with hr0 | hrpos
      · exact ⟨c i, by simp [← hr0], AffineSubspace.self_mem_mk' (c i) (V i)⟩
      · exact (affineSpan_sphere_inter_mk'_eq (c i) hrpos (V i) ((hdim i).mp hrpos)).1
    rcases le_or_gt 2 I with hI2 | hI1
    · refine IsEquidistantSpacing.of_two_le hI2 hne fun i j hij x ⟨hxs, hxA⟩ y ⟨hys, hyA⟩ ↦ ?_
      apply norm_eq_one_of_sq_eq_one
      rw [Metric.mem_sphere, dist_eq_norm] at hxs hys
      rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hxA hyA
      have hci_cj_mem : c i - c j ∈ vectorSpan ℝ (Set.range c) :=
        vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
      have hortho1 : ⟪x - c i, (c i - c j) + (c j - y)⟫ = 0 := by
        rw [inner_add_right, (hVcenters i).inner_eq hxA hci_cj_mem,
          show c j - y = -(y - c j) by abel, inner_neg_right, (hVortho hij).inner_eq hxA hyA,
          neg_zero, add_zero]
      have hortho2 : ⟪c i - c j, c j - y⟫ = 0 := by
        rw [show c j - y = -(y - c j) by abel, inner_neg_right, real_inner_comm,
          (hVcenters j).inner_eq hyA hci_cj_mem, neg_zero]
      have hpyth1 : ‖x - y‖ ^ 2 = ‖x - c i‖ ^ 2 + ‖(c i - c j) + (c j - y)‖ ^ 2 := by
        rw [show x - y = (x - c i) + ((c i - c j) + (c j - y)) by abel,
          sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hortho1]
      have hpyth2 : ‖(c i - c j) + (c j - y)‖ ^ 2 = ‖c i - c j‖ ^ 2 + ‖c j - y‖ ^ 2 := by
        rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hortho2]
      rw [hxs] at hpyth1
      rw [hc i j hij, norm_sub_rev, hys] at hpyth2
      linarith
    · have hIeq : I = 1 := by omega
      let i0 : Fin I := ⟨0, hI⟩
      refine IsEquidistantSpacing.of_eq_one hIeq hne (c i0) (r i0) (hr i0).1 (hr i0).2 ?_
      intro i y ⟨hys, _⟩
      have hi : i = i0 := by subst hIeq; exact Subsingleton.elim i i0
      subst hi
      rwa [Metric.mem_sphere, dist_eq_norm] at hys

section ConstructSpacingAPI

variable {I n : ℕ} (hI : 1 ≤ I) (r : Fin I → ℝ) (hr : ∀ i, r i ∈ Set.Icc 0 1)
  (c : Fin I → EuclideanSpace ℝ (Fin n)) (V : Fin I → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
  (hc : ∀ i j, i ≠ j → ‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2)
  (hdim : ∀ i, 0 < r i ↔ 0 < Module.finrank ℝ (V i))
  (hVortho : Pairwise (fun i j ↦ V i ⟂ V j))
  (hVcenters : ∀ i, V i ⟂ vectorSpan ℝ (Set.range c))

/-- Class `i` of `constructSpacing` is `Metric.sphere (c i) (r i) ∩ AffineSubspace.mk' (c i) (V i)`.
-/
@[simp]
theorem constructSpacing_classes (i : Fin I) :
    (constructSpacing hI r hr c V hc hdim hVortho hVcenters).classes i =
      Metric.sphere (c i) (r i) ∩ (AffineSubspace.mk' (c i) (V i) : Set _) :=
  rfl

/-- Minimal affine span of class `i` in `constructSpacing` equals
`AffineSubspace.mk' (c i) (V i)`. -/
@[simp]
theorem constructSpacing_classAffineSpan (i : Fin I) :
    (constructSpacing hI r hr c V hc hdim hVortho hVcenters).classAffineSpan i =
      AffineSubspace.mk' (c i) (V i) := by
  rw [EquidistantSpacing.classAffineSpan_def, constructSpacing_classes]
  rcases eq_or_lt_of_le (hr i).1 with hr0 | hrpos
  · have hV0 : V i = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      by_contra hne
      linarith [(hdim i).mpr (Nat.pos_of_ne_zero hne)]
    have hinter :
        Metric.sphere (c i) (r i) ∩ (AffineSubspace.mk' (c i) (V i) : Set _) = {c i} := by
      ext y; simp [← hr0]
    rw [hinter, hV0]
    ext y; simp [AffineSubspace.mem_mk', sub_eq_zero]
  · exact (affineSpan_sphere_inter_mk'_eq (c i) hrpos (V i) ((hdim i).mp hrpos)).2

/-- Direction subspace of class `i` in `constructSpacing` equals `V i`. -/
@[simp]
theorem constructSpacing_classDirection (i : Fin I) :
    (constructSpacing hI r hr c V hc hdim hVortho hVcenters).classDirection i = V i := by
  rw [EquidistantSpacing.classDirection_def, constructSpacing_classAffineSpan,
    AffineSubspace.direction_mk']

/-- Center of class `i` in `constructSpacing` equals `c i`. -/
@[simp]
theorem constructSpacing_center (i : Fin I) :
    (constructSpacing hI r hr c V hc hdim hVortho hVcenters).center i = c i := by
  refine ((constructSpacing hI r hr c V hc hdim hVortho hVcenters
    ).eq_center_and_radius_of_mem_classAffineSpan (r := r i) ?_ ?_).1.symm
  · rw [constructSpacing_classAffineSpan]; exact AffineSubspace.self_mem_mk' (c i) (V i)
  · intro y hy; rw [constructSpacing_classes] at hy; simpa [dist_eq_norm] using hy.1

/-- Radius of class `i` in `constructSpacing` equals `r i`. -/
@[simp]
theorem constructSpacing_radius (i : Fin I) :
    (constructSpacing hI r hr c V hc hdim hVortho hVcenters).radius i = r i := by
  refine ((constructSpacing hI r hr c V hc hdim hVortho hVcenters
    ).eq_center_and_radius_of_mem_classAffineSpan (c := c i) ?_ ?_).2.symm
  · rw [constructSpacing_classAffineSpan]; exact AffineSubspace.self_mem_mk' (c i) (V i)
  · intro y hy; rw [constructSpacing_classes] at hy; simpa [dist_eq_norm] using hy.1

end ConstructSpacingAPI

/-- Full characterization of equidistant spacings in terms of centers, radii, and pairwise
orthogonal affine subspaces. -/
theorem isEquidistantSpacing_iff_exists_centers_radii_subspaces {I n : ℕ} (hI : 1 ≤ I)
    {Y : Fin I → Set (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (Y i).Nonempty) :
    IsEquidistantSpacing Y ↔
      ∃ (c : Fin I → EuclideanSpace ℝ (Fin n)) (r : Fin I → ℝ)
        (A : Fin I → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
        (∀ i, r i ∈ Set.Icc 0 1) ∧
        (∀ i j, i ≠ j → ‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2) ∧
        (∀ i, c i ∈ A i) ∧
        (∀ i, 0 < r i ↔ 0 < Module.finrank ℝ (A i).direction) ∧
        Pairwise (fun i j ↦ (A i).direction ⟂ (A j).direction) ∧
        (∀ i, (A i).direction ⟂ vectorSpan ℝ (Set.range c)) ∧
        (∀ i, Y i ⊆ Metric.sphere (c i) (r i) ∩ (A i : Set (EuclideanSpace ℝ (Fin n)))) := by
  constructor
  · intro hY
    let YS : EquidistantSpacing I n := ⟨Y, hY⟩
    refine ⟨YS.center, YS.radius, YS.classAffineSpan, YS.radius_mem_Icc,
      fun i j hij ↦ YS.norm_center_sub_center_sq hij, YS.center_mem_classAffineSpan,
      YS.radius_pos_iff_finrank_classDirection_pos, fun i j hij ↦ YS.classDirection_ortho hij,
      fun i ↦ ?_, fun i y hy ↦ ⟨?_, YS.classes_subset_classAffineSpan i hy⟩⟩
    · rw [← YS.centersDirection_eq_vectorSpan]; exact YS.classDirection_ortho_centersDirection i
    · rw [Metric.mem_sphere, dist_eq_norm]; exact YS.norm_sub_center_eq_radius hy
  · rintro ⟨c, r, A, hr, hc, hcA, hdim, hAortho, hAcenters, hsub⟩
    let S := constructSpacing hI r hr c (fun i ↦ (A i).direction) hc hdim hAortho hAcenters
    have hsubS : ∀ i, Y i ⊆ S.classes i := fun i ↦ by
      simpa [S, constructSpacing_classes, AffineSubspace.mk'_eq (hcA i)] using hsub i
    rcases le_or_gt 2 I with hI2 | hI1
    · exact IsEquidistantSpacing.of_two_le hI2 hne fun i j hij x hx y hy ↦
        S.norm_sub_eq_one hij (hsubS i hx) (hsubS j hy)
    · have hIeq : I = 1 := by omega
      let i0 : Fin I := ⟨0, hI⟩
      refine IsEquidistantSpacing.of_eq_one hIeq hne (c i0) (r i0) (hr i0).1 (hr i0).2
        fun i y hy ↦ ?_
      have hi : i = i0 := by subst hIeq; exact Subsingleton.elim i i0
      subst hi
      simpa [Metric.mem_sphere, dist_eq_norm] using (hsub i0 hy).1

/-- Non-triviality of choosing centers first: for `1 / 2 + ε ^ 2 < α ^ 2`, the three points
`(0, -ε)`, `(0, ε)`, `(α, 0)` in `ℝ^2` admit no radii `r : Fin 3 → ℝ` satisfying the
center-radius compatibility equations `‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2` for `i ≠ j`. -/
theorem not_exists_compatible_radii_three_points {ε α : ℝ} (hα : 1 / 2 + ε ^ 2 < α ^ 2) :
    let c : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), -ε], !₂[(0 : ℝ), ε], !₂[α, 0]]
    ¬ ∃ r : Fin 3 → ℝ, ∀ i j, i ≠ j → ‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2 := by
  intro c ⟨r, hr⟩
  have h01 := hr 0 1 (by decide)
  have h02 := hr 0 2 (by decide)
  have h12 := hr 1 2 (by decide)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h01 h02 h12
  simp [c] at h01 h02 h12
  nlinarith [sq_nonneg (r 2)]

/-- Helper: given any submodule `W` of `EuclideanSpace ℝ (Fin n)` and dimension weights
`d : Fin I → ℕ` with `finrank W + ∑ i, d i ≤ n`, there exist pairwise orthogonal submodules
`V : Fin I → Submodule ℝ (EuclideanSpace ℝ (Fin n))` orthogonal to `W` with `finrank (V i) = d i`.
-/
private theorem exists_pairwise_ortho_subspaces_with_finrank {I n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (d : Fin I → ℕ)
    (hd : Module.finrank ℝ W + ∑ i, d i ≤ n) :
    ∃ V : Fin I → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, Module.finrank ℝ (V i) = d i) ∧
      Pairwise (fun i j ↦ V i ⟂ V j) ∧
      (∀ i, V i ⟂ W) := by
  have hWperp_dim : ∑ i, d i ≤ Module.finrank ℝ Wᗮ := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hsum; omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let embSigma : (Σ i : Fin I, Fin (d i)) ↪ Fin (Module.finrank ℝ Wᗮ) := by
    have hcard : Fintype.card (Σ i : Fin I, Fin (d i)) ≤ Fintype.card (Fin (Module.finrank ℝ Wᗮ)) :=
      by simpa using hWperp_dim
    exact (Function.Embedding.nonempty_of_card_le hcard).some
  let vec : (Σ i : Fin I, Fin (d i)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (b (embSigma p) : EuclideanSpace ℝ (Fin n))
  have hvec_on : Orthonormal ℝ vec :=
    (b.orthonormal.comp_linearIsometry Wᗮ.subtypeₗᵢ).comp embSigma embSigma.injective
  refine ⟨fun i ↦ Submodule.span ℝ (Set.range fun k : Fin (d i) ↦ vec ⟨i, k⟩), ?_, ?_, ?_⟩
  · intro i
    have hon_i : Orthonormal ℝ (fun k : Fin (d i) ↦ vec ⟨i, k⟩) :=
      hvec_on.comp (fun k ↦ ⟨i, k⟩) fun _ _ hk ↦ by injection hk with _ hk'
    rw [finrank_span_eq_card hon_i.linearIndependent, Fintype.card_fin]
  · intro i j hij
    rw [Submodule.isOrtho_span]
    rintro u ⟨k₁, rfl⟩ v ⟨k₂, rfl⟩
    exact hvec_on.2 fun heq ↦ hij (by injection heq)
  · intro i
    rw [Submodule.isOrtho_iff_le]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact (b (embSigma ⟨i, k⟩)).2

/-- Subspace feasibility with prescribed dimensions: given nonnegative radii `r`, centers `c`,
and natural numbers `d : Fin I → ℕ` with `d i = 0 ↔ r i = 0` and
`finrank (vectorSpan ℝ (Set.range c)) + ∑ i, d i ≤ n`, there exist pairwise orthogonal subspaces
`V : Fin I → Submodule ℝ (EuclideanSpace ℝ (Fin n))` orthogonal to `vectorSpan ℝ (Set.range c)`
with `0 < r i ↔ 0 < finrank (V i)` and `finrank (V i) = d i`. -/
theorem exists_subspaces_with_finrank_of_sum_le {I n : ℕ}
    (r : Fin I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (c : Fin I → EuclideanSpace ℝ (Fin n))
    (d : Fin I → ℕ) (hd0 : ∀ i, d i = 0 ↔ r i = 0)
    (hd_sum : Module.finrank ℝ (vectorSpan ℝ (Set.range c)) + ∑ i, d i ≤ n) :
    ∃ V : Fin I → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, Module.finrank ℝ (V i) = d i) ∧
      (∀ i, 0 < r i ↔ 0 < Module.finrank ℝ (V i)) ∧
      Pairwise (fun i j ↦ V i ⟂ V j) ∧
      (∀ i, V i ⟂ vectorSpan ℝ (Set.range c)) := by
  obtain ⟨V, hVdim, hVortho, hVcenters⟩ :=
    exists_pairwise_ortho_subspaces_with_finrank (vectorSpan ℝ (Set.range c)) d hd_sum
  refine ⟨V, hVdim, fun i ↦ ?_, hVortho, hVcenters⟩
  rw [hVdim i]
  refine ⟨fun hrpos ↦ ?_, fun hdpos ↦ ?_⟩
  · by_contra hdle
    linarith [(hd0 i).mp (Nat.eq_zero_of_le_zero (not_lt.mp hdle))]
  · by_contra hrle
    have hdi0 := (hd0 i).mpr (le_antisymm (not_lt.mp hrle) (hr i))
    omega

/-- Subspace feasibility equivalence: for any `r : Fin I → ℝ` and `c : Fin I → ℝ^n`, pairwise
orthogonal subspaces `V i` orthogonal to `vectorSpan ℝ (Set.range c)` satisfying
`0 < r i ↔ 0 < finrank (V i)` exist in `ℝ^n` if and only if
`finrank (vectorSpan ℝ (Set.range c)) + #{i | 0 < r i} ≤ n`. -/
theorem exists_subspaces_iff_finrank_add_card_pos_le {I n : ℕ}
    (r : Fin I → ℝ) (c : Fin I → EuclideanSpace ℝ (Fin n)) :
    (∃ V : Fin I → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 < r i ↔ 0 < Module.finrank ℝ (V i)) ∧
        Pairwise (fun i j ↦ V i ⟂ V j) ∧
        (∀ i, V i ⟂ vectorSpan ℝ (Set.range c))) ↔
      Module.finrank ℝ (vectorSpan ℝ (Set.range c)) + #{i : Fin I | 0 < r i} ≤ n := by
  classical
  constructor
  · rintro ⟨V, hdim, hVortho, hVcenters⟩
    let fam : Option (Fin I) → Submodule ℝ (EuclideanSpace ℝ (Fin n))
      | some i => V i
      | none => vectorSpan ℝ (Set.range c)
    have hfam : Pairwise (fun a b ↦ fam a ⟂ fam b) := by
      rintro (_ | i) (_ | j) hab
      · exact absurd rfl hab
      · exact (hVcenters j).symm
      · exact hVcenters i
      · exact hVortho fun hij ↦ hab (congrArg some hij)
    have hbound :
        Module.finrank ℝ (vectorSpan ℝ (Set.range c)) + ∑ i, Module.finrank ℝ (V i) ≤ n := by
      simpa [Fintype.sum_option, fam] using sum_finrank_le_of_pairwise_isOrtho hfam
    have hcard_le : #{i : Fin I | 0 < r i} ≤ ∑ i, Module.finrank ℝ (V i) := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < r i)]
      have hle1 : ∑ i ∈ ({i : Fin I | 0 < r i} : Finset (Fin I)), 1 ≤
          ∑ i ∈ ({i : Fin I | 0 < r i} : Finset (Fin I)), Module.finrank ℝ (V i) :=
        Finset.sum_le_sum fun i hi ↦ (hdim i).mp (Finset.mem_filter.mp hi).2
      omega
    omega
  · intro hbound
    let d : Fin I → ℕ := fun i ↦ if 0 < r i then 1 else 0
    have hd_sum_eq : ∑ i, d i = #{i : Fin I | 0 < r i} := by simp [d]
    obtain ⟨V, hVdim, hVortho, hVcenters⟩ :=
      exists_pairwise_ortho_subspaces_with_finrank (vectorSpan ℝ (Set.range c)) d (by omega)
    refine ⟨V, fun i ↦ ?_, hVortho, hVcenters⟩
    rw [hVdim i]
    by_cases hpos : 0 < r i <;> simp [d, hpos]

/-- Geometric feasibility equivalence: given `1 ≤ I`, radii `r i ∈ [0, 1]`, and centers `c`
satisfying `‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2` for `i ≠ j`, there exists an equidistant
spacing `Y : EquidistantSpacing I n` with `Y.center = c` and `Y.radius = r` if and only if
`finrank (vectorSpan ℝ (Set.range c)) + #{i | 0 < r i} ≤ n`. -/
theorem exists_equidistantSpacing_iff_finrank_add_card_pos_le {I n : ℕ} (hI : 1 ≤ I)
    (r : Fin I → ℝ) (hr : ∀ i, r i ∈ Set.Icc 0 1)
    (c : Fin I → EuclideanSpace ℝ (Fin n))
    (hc : ∀ i j, i ≠ j → ‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2) :
    (∃ Y : EquidistantSpacing I n, Y.center = c ∧ Y.radius = r) ↔
      Module.finrank ℝ (vectorSpan ℝ (Set.range c)) + #{i : Fin I | 0 < r i} ≤ n := by
  rw [← exists_subspaces_iff_finrank_add_card_pos_le r c]
  constructor
  · rintro ⟨Y, rfl, rfl⟩
    refine ⟨Y.classDirection, Y.radius_pos_iff_finrank_classDirection_pos,
      fun i j hij ↦ Y.classDirection_ortho hij, fun i ↦ ?_⟩
    rw [← Y.centersDirection_eq_vectorSpan]
    exact Y.classDirection_ortho_centersDirection i
  · rintro ⟨V, hdim, hVortho, hVcenters⟩
    exact ⟨constructSpacing hI r hr c V hc hdim hVortho hVcenters,
      funext (constructSpacing_center hI r hr c V hc hdim hVortho hVcenters),
      funext (constructSpacing_radius hI r hr c V hc hdim hVortho hVcenters)⟩

end Papers.arxiv_2602_18440
