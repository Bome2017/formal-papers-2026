module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Yang Shu, Zixiang Xu, Wenjun
   Yu, "All simplices exhibit canonical Ramsey property", arXiv:2607.11782,
   https://arxiv.org/abs/2607.11782. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EuclideanRamsey.Basic
public import PaperLib.Combinatorics.EuclideanRamsey.Compactness
public import PaperLib.Combinatorics.EuclideanRamsey.Conjectures
public import PaperLib.Combinatorics.EuclideanRamsey.Simplex
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Simplices, Circumradii, Successive Heights, and Canonical Euclidean Ramsey Arrows

Foundational geometric and combinatorial definitions and basic structural lemmas for
`arXiv:2607.11782` ("All simplices exhibit canonical Ramsey property" by Gennian Ge, Yang Shu,
Zixiang Xu, and Wenjun Yu), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.11782».IsNondegenerateSimplex`: finite nonempty affinely independent subsets
  of a real inner product space, with congruence, isometric, and nonzero-scaling invariance and
  bridges to `Affine.Simplex`.
- `Papers.«arxiv-2607.11782».circumcenter`, `Papers.«arxiv-2607.11782».crad`: circumcenter and
  circumradius of a nondegenerate simplex in its affine span, with uniqueness, congruence
  invariance, positive homothety scaling, and centered coordinate realization.
- `Papers.«arxiv-2607.11782».prefixSet`, `Papers.«arxiv-2607.11782».successiveProj`,
  `Papers.«arxiv-2607.11782».successiveHeight`, `Papers.«arxiv-2607.11782».minSuccessiveHeight`:
  prefix vertex sets, projections onto prefix affine spans, and successive heights of ordered
  simplices.
- `Papers.«arxiv-2607.11782».euclidPow`,
  `Papers.«arxiv-2607.11782».exists_diagonal_copy_in_euclidPow`,
  `Papers.«arxiv-2607.11782».coordIncl`,
  `Papers.«arxiv-2607.11782».exists_congruent_subset_euclideanSpace`: orthogonal `L²` Cartesian
  powers, rescaled diagonal copies, isometric coordinate inclusions, and finite-dimensional
  coordinate embeddings.
- `Papers.«arxiv-2607.11782».HasMonoCopy`, `Papers.«arxiv-2607.11782».HasRainbowCopy`,
  `Papers.«arxiv-2607.11782».GallaiRamseyArrow`,
  `Papers.«arxiv-2607.11782».EuclideanGallaiRamsey`,
  `Papers.«arxiv-2607.11782».CanonicalArrow`,
  `Papers.«arxiv-2607.11782».IsCanonicallyRamsey`: monochromatic and rainbow copy predicates,
  Gallai–Ramsey and canonical Ramsey arrows with universe-polymorphic palette elimination, and
  reduction of the canonical Ramsey property to finite canonical arrow witnesses.

## Source correspondence

Corresponds to `all_simplices_canonical_ramsey.tex`:
- Section 1 (Introduction) and `\label{thm:main}`: `IsNondegenerateSimplex`, `HasMonoCopy`,
  `HasRainbowCopy`, `GallaiRamseyArrow`, `EuclideanGallaiRamsey`, `CanonicalArrow`,
  `IsCanonicallyRamsey`, `exists_euclideanGallaiRamsey_of_canonicalArrow`,
  `IsCanonicallyRamsey.of_canonicalArrow`.
- Section 2 geometric preliminaries: `circumcenter`, `crad`, `exists_centered_simplex_coords`,
  `prefixSet`, `successiveProj`, `successiveHeight`, `minSuccessiveHeight`, `euclidPow`,
  `exists_diagonal_copy_in_euclidPow`, `coordIncl`, `exists_congruent_subset_euclideanSpace`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_11782

/-! ### 1. Polarization Helpers and Nondegenerate Simplices -/

private lemma inner_sub_eq_of_dist_eq {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {p₁ : ι → E₁} {p₂ : ι → E₂}
    (hdist : ∀ i j, dist (p₁ i) (p₁ j) = dist (p₂ i) (p₂ j)) (i j k : ι) :
    ⟪p₁ i - p₁ k, p₁ j - p₁ k⟫ = ⟪p₂ i - p₂ k, p₂ j - p₂ k⟫ := by
  have hpol₁ : 2 * ⟪p₁ i - p₁ k, p₁ j - p₁ k⟫ =
      dist (p₁ i) (p₁ k) ^ 2 + dist (p₁ j) (p₁ k) ^ 2 - dist (p₁ i) (p₁ j) ^ 2 := by
    have hns := norm_sub_sq_real (p₁ i - p₁ k) (p₁ j - p₁ k)
    rw [sub_sub_sub_cancel_right] at hns; simp only [dist_eq_norm]; linarith
  have hpol₂ : 2 * ⟪p₂ i - p₂ k, p₂ j - p₂ k⟫ =
      dist (p₂ i) (p₂ k) ^ 2 + dist (p₂ j) (p₂ k) ^ 2 - dist (p₂ i) (p₂ j) ^ 2 := by
    have hns := norm_sub_sq_real (p₂ i - p₂ k) (p₂ j - p₂ k)
    rw [sub_sub_sub_cancel_right] at hns; simp only [dist_eq_norm]; linarith
  rw [hdist i k, hdist j k, hdist i j] at hpol₁; linarith

private lemma norm_sum_smul_sub_eq_of_dist_eq {α ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {p₁ : ι → E₁} {p₂ : ι → E₂} (hdist : ∀ i j, dist (p₁ i) (p₁ j) = dist (p₂ i) (p₂ j))
    (s : Finset α) (f : α → ι) (w : α → ℝ) (k : ι) :
    ‖∑ a ∈ s, w a • (p₁ (f a) - p₁ k)‖ ^ 2 = ‖∑ a ∈ s, w a • (p₂ (f a) - p₂ k)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simp only [real_inner_smul_left, real_inner_smul_right,
      inner_sub_eq_of_dist_eq hdist (f a) (f b) k]

section Simplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A configuration `T` in a real inner product space is a nondegenerate simplex if it is finite,
nonempty, and affinely independent. -/
def IsNondegenerateSimplex (T : Set E) : Prop :=
  T.Finite ∧ T.Nonempty ∧ AffineIndependent ℝ ((↑) : T → E)

theorem isNondegenerateSimplex_def (T : Set E) :
    IsNondegenerateSimplex T = (T.Finite ∧ T.Nonempty ∧ AffineIndependent ℝ ((↑) : T → E)) := rfl

@[simp, grind =]
theorem isNondegenerateSimplex_iff {T : Set E} :
    IsNondegenerateSimplex T ↔ T.Finite ∧ T.Nonempty ∧ AffineIndependent ℝ ((↑) : T → E) := Iff.rfl

/-- A nondegenerate simplex is finite. -/
theorem IsNondegenerateSimplex.finite {T : Set E} (hT : IsNondegenerateSimplex T) : T.Finite := hT.1

/-- A nondegenerate simplex is nonempty. -/
theorem IsNondegenerateSimplex.nonempty {T : Set E} (hT : IsNondegenerateSimplex T) : T.Nonempty :=
  hT.2.1

/-- The vertices of a nondegenerate simplex are affinely independent. -/
theorem IsNondegenerateSimplex.affineIndependent {T : Set E} (hT : IsNondegenerateSimplex T) :
    AffineIndependent ℝ ((↑) : T → E) := hT.2.2

/-- Every nondegenerate simplex has cardinality at least `1`. -/
theorem IsNondegenerateSimplex.ncard_pos {T : Set E} (hT : IsNondegenerateSimplex T) :
    1 ≤ T.ncard := (Set.ncard_pos hT.finite).mpr hT.nonempty

/-- Every singleton `{x}` is a nondegenerate simplex. -/
theorem isNondegenerateSimplex_singleton (x : E) : IsNondegenerateSimplex ({x} : Set E) :=
  ⟨Set.finite_singleton x, Set.singleton_nonempty x, affineIndependent_of_subsingleton ℝ _⟩

/-- The range of a nonempty finite affinely independent family is a nondegenerate simplex. -/
theorem isNondegenerateSimplex_range_of_affineIndependent {ι : Type*} [Finite ι] [Nonempty ι]
    {p : ι → E} (hp : AffineIndependent ℝ p) : IsNondegenerateSimplex (Set.range p) :=
  ⟨Set.finite_range p, Set.range_nonempty p, hp.range⟩

/-- The vertex set of any `Affine.Simplex ℝ E m` is a nondegenerate simplex. -/
theorem isNondegenerateSimplex_range_simplex {m : ℕ} (s : Affine.Simplex ℝ E m) :
    IsNondegenerateSimplex (Set.range s.points) :=
  isNondegenerateSimplex_range_of_affineIndependent s.independent

/-- Any nondegenerate simplex admits an injective `Fin T.ncard`-indexing with affinely independent
vertices. -/
theorem IsNondegenerateSimplex.exists_fin_indexing {T : Set E} (hT : IsNondegenerateSimplex T) :
    ∃ p : Fin T.ncard → E, Set.range p = T ∧ Function.Injective p ∧ AffineIndependent ℝ p := by
  have : Finite T := hT.finite.to_subtype
  let e : Fin T.ncard ≃ T := (Finite.equivFinOfCardEq (Set.ncard_def T).symm).symm
  let p : Fin T.ncard → E := fun i ↦ (e i : E)
  refine ⟨p, ?_, Subtype.val_injective.comp e.injective,
    hT.affineIndependent.comp_embedding e.toEmbedding⟩
  ext x; simp only [Set.mem_range, p]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- A subset `T : Set E` is a nondegenerate simplex if and only if it is the vertex range of some
`m`-simplex `Affine.Simplex ℝ E m`. -/
theorem isNondegenerateSimplex_iff_exists_simplex {T : Set E} :
    IsNondegenerateSimplex T ↔ ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), T = Set.range s.points := by
  refine ⟨fun hT ↦ ?_, fun ⟨_, s, hs⟩ ↦ hs ▸ isNondegenerateSimplex_range_simplex s⟩
  obtain ⟨p, hp_range, _, hp_indep⟩ := hT.exists_fin_indexing
  have hpos : 1 ≤ T.ncard := hT.ncard_pos
  let eqv : Fin (T.ncard - 1 + 1) ≃ Fin T.ncard := finCongr (by omega)
  refine ⟨T.ncard - 1, ⟨p ∘ eqv, hp_indep.comp_embedding eqv.toEmbedding⟩, hp_range.symm.trans ?_⟩
  ext x; simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨eqv.symm j, by simpa using hj⟩, fun ⟨i, hi⟩ ↦ ⟨eqv i, hi⟩⟩

/-- Congruence preserves nondegenerate simplices across arbitrary real inner product spaces. -/
theorem IsNondegenerateSimplex.of_areCongruent {E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {T₁ : Set E} {T₂ : Set E₂}
    (hcong : T₁.AreCongruent T₂) (hT₁ : IsNondegenerateSimplex T₁) :
    IsNondegenerateSimplex T₂ := by
  rw [Set.areCongruent_def] at hcong
  obtain ⟨e, he⟩ := hcong
  have : Finite T₁ := hT₁.finite.to_subtype
  have : Finite T₂ := Finite.of_equiv T₁ e
  obtain ⟨x₀, hx₀⟩ := hT₁.nonempty
  let o₁ : T₁ := ⟨x₀, hx₀⟩
  let p₁ : T₁ → E := fun x ↦ (x : E)
  let p₂ : T₁ → E₂ := fun x ↦ (e x : E₂)
  have hdist : ∀ x y : T₁, dist (p₁ x) (p₁ y) = dist (p₂ x) (p₂ y) := fun x y ↦ he.dist_eq x y
  have hp₂_indep : AffineIndependent ℝ p₂ := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p₂ o₁, linearIndependent_iff']
    have hli₁ := (affineIndependent_iff_linearIndependent_vsub ℝ p₁ o₁).mp hT₁.affineIndependent
    intro s c hc i hi
    have hcz : ∑ j ∈ s, c j • (p₂ j.1 - p₂ o₁) = 0 := hc
    have hnorm₁ : ‖∑ j ∈ s, c j • (p₁ j.1 - p₁ o₁)‖ ^ 2 = 0 := by
      rw [norm_sum_smul_sub_eq_of_dist_eq hdist s Subtype.val c o₁, hcz, norm_zero, sq, zero_mul]
    exact (linearIndependent_iff'.mp hli₁) s c (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm₁)) i hi
  have hT₂_indep : AffineIndependent ℝ ((↑) : T₂ → E₂) := by
    convert hp₂_indep.comp_embedding e.symm.toEmbedding using 1; ext y; simp [p₂]
  exact ⟨Set.toFinite T₂, ⟨(e o₁).1, (e o₁).2⟩, hT₂_indep⟩

/-- Congruence invariance of `IsNondegenerateSimplex`. -/
theorem isNondegenerateSimplex_iff_of_areCongruent {E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {T₁ : Set E} {T₂ : Set E₂}
    (hcong : T₁.AreCongruent T₂) :
    IsNondegenerateSimplex T₁ ↔ IsNondegenerateSimplex T₂ :=
  ⟨IsNondegenerateSimplex.of_areCongruent hcong,
    IsNondegenerateSimplex.of_areCongruent hcong.symm⟩

/-- Isometric images of nondegenerate simplices are nondegenerate simplices. -/
theorem IsNondegenerateSimplex.image_isometry {E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {T : Set E} {f : E → E₂}
    (hf : Isometry f) (hT : IsNondegenerateSimplex T) :
    IsNondegenerateSimplex (f '' T) :=
  hT.of_areCongruent (Set.AreCongruent.of_isometry hf hf.injective)

/-- Nonzero scalar dilations preserve nondegenerate simplices. -/
theorem IsNondegenerateSimplex.image_smul {T : Set E} {α : ℝ} (hα : α ≠ 0)
    (hT : IsNondegenerateSimplex T) : IsNondegenerateSimplex ((α • ·) '' T) := by
  obtain ⟨x₀, hx₀⟩ := hT.nonempty
  let e : T ≃ ((α • ·) '' T : Set E) := Equiv.Set.image (α • ·) T (smul_right_injective E hα)
  let o₁ : T := ⟨x₀, hx₀⟩
  let p₁ : T → E := fun x ↦ (x : E)
  let p₂ : T → E := fun x ↦ (e x : E)
  have hp₂_indep : AffineIndependent ℝ p₂ := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p₂ o₁, linearIndependent_iff']
    have hli₁ := (affineIndependent_iff_linearIndependent_vsub ℝ p₁ o₁).mp hT.affineIndependent
    intro s c hc i hi
    have hpull : ∑ j ∈ s, c j • (p₂ j.1 -ᵥ p₂ o₁) = α • ∑ j ∈ s, c j • (p₁ j.1 -ᵥ p₁ o₁) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change c j • (α • j.1.1 - α • o₁.1) = α • (c j • (j.1.1 - o₁.1))
      rw [← smul_sub, smul_comm]
    rw [hpull, smul_eq_zero] at hc
    exact hc.resolve_left hα |> fun hsum ↦ (linearIndependent_iff'.mp hli₁) s c hsum i hi
  have hindep : AffineIndependent ℝ ((↑) : ((α • ·) '' T : Set E) → E) := by
    convert hp₂_indep.comp_embedding e.symm.toEmbedding using 1; ext y; simp [p₂]
  exact ⟨hT.finite.image _, hT.nonempty.image _, hindep⟩

/-! ### 2. Circumcenter and Circumradius (`circumcenter`, `crad`) -/

/-- The circumcenter of a nondegenerate simplex `B`, i.e., the unique point in `affineSpan ℝ B`
equidistant from all vertices of `B`. -/
noncomputable def circumcenter (B : Set E) (hB : IsNondegenerateSimplex B) : E :=
  have : Nonempty B := hB.nonempty.to_subtype
  have : Finite B := hB.finite.to_subtype
  hB.affineIndependent.existsUnique_dist_eq.choose.center

theorem circumcenter_def (B : Set E) (hB : IsNondegenerateSimplex B) :
    circumcenter B hB =
      (have : Nonempty B := hB.nonempty.to_subtype
       have : Finite B := hB.finite.to_subtype
       hB.affineIndependent.existsUnique_dist_eq.choose.center) := rfl

/-- The circumradius of a nondegenerate simplex `B`, i.e., the common distance from all vertices of
`B` to `circumcenter B hB`. -/
noncomputable def crad (B : Set E) (hB : IsNondegenerateSimplex B) : ℝ :=
  have : Nonempty B := hB.nonempty.to_subtype
  have : Finite B := hB.finite.to_subtype
  hB.affineIndependent.existsUnique_dist_eq.choose.radius

theorem crad_def (B : Set E) (hB : IsNondegenerateSimplex B) :
    crad B hB =
      (have : Nonempty B := hB.nonempty.to_subtype
       have : Finite B := hB.finite.to_subtype
       hB.affineIndependent.existsUnique_dist_eq.choose.radius) := rfl

private lemma circumsphere_spec {B : Set E} (hB : IsNondegenerateSimplex B) :
    (circumcenter B hB ∈ affineSpan ℝ B ∧ ∀ x ∈ B, dist x (circumcenter B hB) = crad B hB) ∧
      ∀ (o : E) (r : ℝ),
        o ∈ affineSpan ℝ B → (∀ x ∈ B, dist x o = r) →
          o = circumcenter B hB ∧ r = crad B hB := by
  have : Nonempty B := hB.nonempty.to_subtype
  have : Finite B := hB.finite.to_subtype
  have hspec := hB.affineIndependent.existsUnique_dist_eq.choose_spec
  refine ⟨⟨?_, fun x hx ↦ ?_⟩, fun o r ho hr ↦ ?_⟩
  · have hm : circumcenter B hB ∈ affineSpan ℝ (Set.range ((↑) : B → E)) := hspec.1.1
    rwa [Subtype.range_coe] at hm
  · exact EuclideanGeometry.dist_of_mem_subset_sphere
      (Set.mem_range_self (⟨x, hx⟩ : B)) hspec.1.2
  · have hsub : Set.range ((↑) : B → E) ⊆ (⟨o, r⟩ : EuclideanGeometry.Sphere E) :=
      EuclideanGeometry.subset_sphere.mpr (by rintro _ ⟨y, rfl⟩; exact hr y.1 y.2)
    have huniq := hspec.2 ⟨o, r⟩ ⟨by simpa [Subtype.range_coe] using ho, hsub⟩
    rw [EuclideanGeometry.Sphere.ext_iff] at huniq
    exact ⟨huniq.1, huniq.2⟩

/-- The circumcenter of `B` lies in `affineSpan ℝ B`. -/
theorem circumcenter_mem_affineSpan {B : Set E} (hB : IsNondegenerateSimplex B) :
    circumcenter B hB ∈ affineSpan ℝ B := (circumsphere_spec hB).1.1

/-- Every vertex of `B` has distance `crad B hB` from `circumcenter B hB`. -/
@[simp]
theorem dist_circumcenter_eq_crad {B : Set E} (hB : IsNondegenerateSimplex B) {x : E} (hx : x ∈ B) :
    dist x (circumcenter B hB) = crad B hB := (circumsphere_spec hB).1.2 x hx

/-- Uniqueness of the circumcenter and circumradius inside `affineSpan ℝ B`. -/
theorem eq_circumcenter_and_crad_of_mem_affineSpan {B : Set E} (hB : IsNondegenerateSimplex B)
    {o : E} {r : ℝ} (ho : o ∈ affineSpan ℝ B) (hr : ∀ x ∈ B, dist x o = r) :
    o = circumcenter B hB ∧ r = crad B hB := (circumsphere_spec hB).2 o r ho hr

/-- The circumradius of any nondegenerate simplex is nonnegative. -/
theorem crad_nonneg {B : Set E} (hB : IsNondegenerateSimplex B) : 0 ≤ crad B hB := by
  obtain ⟨x, hx⟩ := hB.nonempty
  exact dist_circumcenter_eq_crad hB hx ▸ dist_nonneg

/-- Compatibility of `circumcenter` with `Affine.Simplex.circumcenter`. -/
theorem circumcenter_range_simplex {m : ℕ} (s : Affine.Simplex ℝ E m) :
    circumcenter (Set.range s.points) (isNondegenerateSimplex_range_simplex s) = s.circumcenter :=
  ((eq_circumcenter_and_crad_of_mem_affineSpan (isNondegenerateSimplex_range_simplex s)
    s.circumcenter_mem_affineSpan
    (by rintro _ ⟨i, rfl⟩; exact s.dist_circumcenter_eq_circumradius i)).1).symm

/-- Compatibility of `crad` with `Affine.Simplex.circumradius`. -/
theorem crad_range_simplex {m : ℕ} (s : Affine.Simplex ℝ E m) :
    crad (Set.range s.points) (isNondegenerateSimplex_range_simplex s) = s.circumradius :=
  ((eq_circumcenter_and_crad_of_mem_affineSpan (isNondegenerateSimplex_range_simplex s)
    s.circumcenter_mem_affineSpan
    (by rintro _ ⟨i, rfl⟩; exact s.dist_circumcenter_eq_circumradius i)).2).symm

/-- Congruent nondegenerate simplices have equal circumradii. -/
theorem crad_eq_of_areCongruent {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {B₁ : Set E} {B₂ : Set E₂} (hB₁ : IsNondegenerateSimplex B₁) (hB₂ : IsNondegenerateSimplex B₂)
    (hcong : B₁.AreCongruent B₂) : crad B₁ hB₁ = crad B₂ hB₂ := by
  classical
  rw [Set.areCongruent_def] at hcong
  obtain ⟨e, he⟩ := hcong
  have : Finite B₁ := hB₁.finite.to_subtype
  cases nonempty_fintype B₁
  let p₁ : B₁ → E := fun x ↦ (x : E)
  let p₂ : B₁ → E₂ := fun x ↦ (e x : E₂)
  have hdist : ∀ x y : B₁, dist (p₁ x) (p₁ y) = dist (p₂ x) (p₂ y) := fun x y ↦ he.dist_eq x y
  have ho₁_mem : circumcenter B₁ hB₁ ∈ affineSpan ℝ (Set.range p₁) := by
    simpa [p₁, Subtype.range_coe] using circumcenter_mem_affineSpan hB₁
  obtain ⟨w, hw, ho₁_eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype ho₁_mem
  let o₂ : E₂ := Finset.univ.affineCombination ℝ p₂ w
  have hrange₂ : Set.range p₂ = B₂ := by
    ext y; simp only [Set.mem_range, p₂]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e x).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have ho₂_mem : o₂ ∈ affineSpan ℝ B₂ := hrange₂ ▸ affineCombination_mem_affineSpan hw p₂
  have ho₂_dist : ∀ y ∈ B₂, dist y o₂ = crad B₁ hB₁ := by
    intro y hy
    let k : B₁ := e.symm ⟨y, hy⟩
    have hy_eq : p₂ k = y := by simp [p₂, k]
    rw [← hy_eq, ← dist_circumcenter_eq_crad hB₁ k.2, eq_comm, ← sq_eq_sq₀ dist_nonneg dist_nonneg]
    have hsub₁ : circumcenter B₁ hB₁ - p₁ k = ∑ i : B₁, w i • (p₁ i - p₁ k) := by
      rw [ho₁_eq, Finset.affineCombination_eq_linear_combination _ _ _ hw]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    have hsub₂ : o₂ - p₂ k = ∑ i : B₁, w i • (p₂ i - p₂ k) := by
      rw [show o₂ = Finset.univ.affineCombination ℝ p₂ w from rfl,
        Finset.affineCombination_eq_linear_combination _ _ _ hw]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    rw [dist_comm (p₁ k), dist_comm (p₂ k), dist_eq_norm, dist_eq_norm, hsub₁, hsub₂]
    exact norm_sum_smul_sub_eq_of_dist_eq hdist Finset.univ id w k
  exact (eq_circumcenter_and_crad_of_mem_affineSpan hB₂ ho₂_mem ho₂_dist).2

/-- Positive scalar dilation multiplies the circumradius by the scaling factor. -/
theorem crad_image_smul {B : Set E} {α : ℝ} (hα : 0 < α) (hB : IsNondegenerateSimplex B) :
    crad ((α • ·) '' B) (hB.image_smul hα.ne') = α * crad B hB := by
  let L : E →ᵃ[ℝ] E := (α • LinearMap.id : E →ₗ[ℝ] E).toAffineMap
  have ho_mem : α • circumcenter B hB ∈ affineSpan ℝ ((α • ·) '' B) := by
    have hm : L (circumcenter B hB) ∈ (affineSpan ℝ B).map L :=
      AffineSubspace.mem_map_of_mem L (circumcenter_mem_affineSpan hB)
    rwa [AffineSubspace.map_span] at hm
  have ho_dist : ∀ y ∈ (α • ·) '' B, dist y (α • circumcenter B hB) = α * crad B hB := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hα.le,
      ← dist_eq_norm, dist_circumcenter_eq_crad hB hx]
  exact ((eq_circumcenter_and_crad_of_mem_affineSpan (hB.image_smul hα.ne') ho_mem ho_dist).2).symm

/-- Every nondegenerate simplex `B` admits a congruent centered realization in
`EuclideanSpace ℝ (Fin (B.ncard - 1))` with all vertices at norm `crad B hB`. -/
theorem exists_centered_simplex_coords {B : Set E} (hB : IsNondegenerateSimplex B) :
    ∃ b : Fin B.ncard → EuclideanSpace ℝ (Fin (B.ncard - 1)),
      AffineIndependent ℝ b ∧ (∀ i, ‖b i‖ = crad B hB) ∧ B.AreCongruent (Set.range b) := by
  classical
  obtain ⟨p, hp_range, hp_inj, hp_indep⟩ := hB.exists_fin_indexing
  let o : E := circumcenter B hB
  let V : Submodule ℝ E := vectorSpan ℝ B
  have hV_fd : FiniteDimensional ℝ V :=
    have := FiniteDimensional.span_of_finite ℝ (hB.finite.vsub hB.finite)
    Module.Finite.equiv (LinearEquiv.ofEq _ _ (vectorSpan_def ℝ B)).symm
  have hcard : Fintype.card (Fin B.ncard) = (B.ncard - 1) + 1 := by
    have hpos := hB.ncard_pos; simp only [Fintype.card_fin]; omega
  have hfinrank : Module.finrank ℝ V = B.ncard - 1 := by
    rw [show V = vectorSpan ℝ (Set.range p) by rw [hp_range]]
    exact (affineIndependent_iff_finrank_vectorSpan_eq ℝ p hcard).mp hp_indep
  let eqvIdx : Fin (B.ncard - 1) ≃ Fin (Module.finrank ℝ V) := finCongr hfinrank.symm
  let castE : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (B.ncard - 1)) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v (eqvIdx i))
      invFun := fun w ↦ WithLp.toLp 2 (fun j ↦ w (eqvIdx.symm j))
      left_inv := fun v ↦ PiLp.ext fun j ↦ by simp
      right_inv := fun w ↦ PiLp.ext fun i ↦ by simp
      map_add' := fun v₁ v₂ ↦ PiLp.ext fun i ↦ by simp
      map_smul' := fun c v ↦ PiLp.ext fun i ↦ by simp
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        exact Fintype.sum_equiv eqvIdx _ _ fun _ ↦ rfl }
  let Φ : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (B.ncard - 1)) :=
    (stdOrthonormalBasis ℝ V).repr.trans castE
  have hmem_V : ∀ i : Fin B.ncard, p i - o ∈ V := fun i ↦ by
    change p i -ᵥ o ∈ vectorSpan ℝ B
    rw [← direction_affineSpan ℝ B]
    exact AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ B (hp_range ▸ Set.mem_range_self i)) (circumcenter_mem_affineSpan hB)
  let b : Fin B.ncard → EuclideanSpace ℝ (Fin (B.ncard - 1)) := fun i ↦ Φ ⟨p i - o, hmem_V i⟩
  have hb_norm : ∀ i, ‖b i‖ = crad B hB := fun i ↦ by
    have hpi : p i ∈ B := hp_range ▸ Set.mem_range_self i
    rw [show ‖b i‖ = ‖Φ ⟨p i - o, hmem_V i⟩‖ from rfl, Φ.norm_map]
    change ‖p i - o‖ = crad B hB
    rw [← dist_eq_norm, dist_circumcenter_eq_crad hB hpi]
  have hb_dist : ∀ i j, dist (p i) (p j) = dist (b i) (b j) := fun i j ↦ by
    rw [dist_eq_norm, dist_eq_norm, show b i - b j = Φ (⟨p i - o, hmem_V i⟩ - ⟨p j - o, hmem_V j⟩)
      from (Φ.map_sub _ _).symm, Φ.norm_map]
    change ‖p i - p j‖ = ‖(p i - o) - (p j - o)‖
    rw [sub_sub_sub_cancel_right]
  have hb_inj : Function.Injective b := fun i j hij ↦
    hp_inj (dist_eq_zero.mp (by rw [hb_dist i j, hij, dist_self]))
  have hcong_B_range : B.AreCongruent (Set.range p) := by
    rw [hp_range]; exact Set.AreCongruent.refl B
  have hcong_range : (Set.range p).AreCongruent (Set.range b) := by
    let e := (Equiv.ofInjective p hp_inj).symm.trans (Equiv.ofInjective b hb_inj)
    refine (Set.areCongruent_def _ _).mpr ⟨e, congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ ?_⟩
    let i₁ := (Equiv.ofInjective p hp_inj).symm x₁; let i₂ := (Equiv.ofInjective p hp_inj).symm x₂
    have hx₁ : p i₁ = x₁.1 := congrArg Subtype.val ((Equiv.ofInjective p hp_inj).apply_symm_apply _)
    have hx₂ : p i₂ = x₂.1 := congrArg Subtype.val ((Equiv.ofInjective p hp_inj).apply_symm_apply _)
    change dist x₁.1 x₂.1 = dist (b i₁) (b i₂); rw [← hx₁, ← hx₂, hb_dist i₁ i₂]
  have hcong : B.AreCongruent (Set.range b) := hcong_B_range.trans hcong_range
  have hb_simplex : IsNondegenerateSimplex (Set.range b) := hB.of_areCongruent hcong
  exact ⟨b, hb_simplex.affineIndependent.of_set_of_injective hb_inj, hb_norm, hcong⟩

end Simplex

/-! ### 3. Successive Heights (`prefixSet`, `successiveProj`, `successiveHeight`) -/

section PrefixBasic

/-- The prefix configuration `{t i | i < m}` of the first `m` vertices of `t : Fin k → E`. -/
def prefixSet {E : Type*} {k : ℕ} (t : Fin k → E) (m : ℕ) : Set E :=
  {x | ∃ i : Fin k, i.1 < m ∧ x = t i}

theorem prefixSet_def {E : Type*} {k : ℕ} (t : Fin k → E) (m : ℕ) :
    prefixSet t m = {x | ∃ i : Fin k, i.1 < m ∧ x = t i} := rfl

@[simp, grind =]
theorem mem_prefixSet_iff {E : Type*} {k : ℕ} {t : Fin k → E} {m : ℕ} {x : E} :
    x ∈ prefixSet t m ↔ ∃ i : Fin k, i.1 < m ∧ x = t i := Iff.rfl

/-- Every prefix set `prefixSet t m` is finite. -/
theorem prefixSet_finite {E : Type*} {k : ℕ} (t : Fin k → E) (m : ℕ) : (prefixSet t m).Finite :=
  (Set.finite_range t).subset fun _ ⟨i, _, hx⟩ ↦ ⟨i, hx.symm⟩

/-- For `1 ≤ m ≤ k`, `prefixSet t m` is nonempty. -/
theorem prefixSet_nonempty {E : Type*} {k : ℕ} (t : Fin k → E) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m ≤ k) : (prefixSet t m).Nonempty :=
  ⟨t ⟨0, by omega⟩, ⟨0, by omega⟩, by simp; omega, rfl⟩

end PrefixBasic

section SuccessiveHeights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction space of `affineSpan ℝ (prefixSet t m)` is finite-dimensional. -/
instance instFiniteDimensionalVectorSpanPrefixSet {k : ℕ} (t : Fin k → E) (m : ℕ) :
    FiniteDimensional ℝ (vectorSpan ℝ (prefixSet t m)) :=
  have := FiniteDimensional.span_of_finite ℝ ((prefixSet_finite t m).vsub (prefixSet_finite t m))
  Module.Finite.equiv (LinearEquiv.ofEq _ _ (vectorSpan_def ℝ (prefixSet t m))).symm

/-- Nearest-point projection of `t ⟨m, hmk⟩` onto `affineSpan ℝ (prefixSet t m)`, constructed via
`Submodule.starProjection` on `vectorSpan ℝ (prefixSet t m)`. -/
noncomputable def successiveProj {k : ℕ} (t : Fin k → E) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m < k) :
    E :=
  t ⟨(⟨0, hm1⟩ : Fin m).1, lt_trans (⟨0, hm1⟩ : Fin m).2 hmk⟩ +
    (vectorSpan ℝ (prefixSet t m)).starProjection
      (t ⟨m, hmk⟩ - t ⟨(⟨0, hm1⟩ : Fin m).1, lt_trans (⟨0, hm1⟩ : Fin m).2 hmk⟩)

theorem successiveProj_def {k : ℕ} (t : Fin k → E) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m < k) :
    successiveProj t m hm1 hmk =
      t ⟨0, by omega⟩ +
        (vectorSpan ℝ (prefixSet t m)).starProjection (t ⟨m, hmk⟩ - t ⟨0, by omega⟩) := rfl

/-- `successiveProj t m hm1 hmk` belongs to `affineSpan ℝ (prefixSet t m)`. -/
theorem successiveProj_mem_affineSpan {k : ℕ} (t : Fin k → E) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m < k) : successiveProj t m hm1 hmk ∈ affineSpan ℝ (prefixSet t m) := by
  rw [successiveProj_def, add_comm]
  have h0_mem : t ⟨0, by omega⟩ ∈ prefixSet t m := ⟨⟨0, by omega⟩, by simp; omega, rfl⟩
  have hproj_dir :
      (vectorSpan ℝ (prefixSet t m)).starProjection (t ⟨m, hmk⟩ - t ⟨0, by omega⟩) ∈
        (affineSpan ℝ (prefixSet t m)).direction := by
    rw [direction_affineSpan]; exact Submodule.starProjection_apply_mem _ _
  exact AffineSubspace.vadd_mem_of_mem_direction hproj_dir (subset_affineSpan ℝ _ h0_mem)

/-- Orthogonality of `t ⟨m, hmk⟩ - successiveProj t m hm1 hmk` to `affineSpan ℝ (prefixSet t m)`. -/
theorem inner_sub_successiveProj_eq_zero {k : ℕ} (t : Fin k → E) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m < k) {y : E} (hy : y ∈ affineSpan ℝ (prefixSet t m)) :
    ⟪t ⟨m, hmk⟩ - successiveProj t m hm1 hmk, y - successiveProj t m hm1 hmk⟫ = 0 := by
  have hy_dir : y - successiveProj t m hm1 hmk ∈ vectorSpan ℝ (prefixSet t m) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hy (successiveProj_mem_affineSpan t hm1 hmk)
  have hsub : t ⟨m, hmk⟩ - successiveProj t m hm1 hmk =
      (t ⟨m, hmk⟩ - t ⟨0, by omega⟩) -
        (vectorSpan ℝ (prefixSet t m)).starProjection (t ⟨m, hmk⟩ - t ⟨0, by omega⟩) := by
    rw [successiveProj_def]; abel
  rw [hsub]
  exact Submodule.starProjection_inner_eq_zero _ _ hy_dir

/-- Pythagorean decomposition of squared distances from `t ⟨m, hmk⟩` to points in
`affineSpan ℝ (prefixSet t m)`. -/
theorem dist_sq_eq_dist_successiveProj_sq_add {k : ℕ} (t : Fin k → E) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m < k) {y : E} (hy : y ∈ affineSpan ℝ (prefixSet t m)) :
    dist (t ⟨m, hmk⟩) y ^ 2 =
      dist (t ⟨m, hmk⟩) (successiveProj t m hm1 hmk) ^ 2 +
        dist (successiveProj t m hm1 hmk) y ^ 2 := by
  let p := successiveProj t m hm1 hmk
  rw [dist_eq_norm, dist_eq_norm, dist_comm p y, dist_eq_norm,
    show t ⟨m, hmk⟩ - y = (t ⟨m, hmk⟩ - p) - (y - p) by abel,
    norm_sub_sq_real, inner_sub_successiveProj_eq_zero t hm1 hmk hy]
  ring

/-- The `m`-th successive height of `t`, i.e., the Euclidean distance from `t ⟨m, hmk⟩` to
`affineSpan ℝ (prefixSet t m)`. -/
noncomputable def successiveHeight {k : ℕ} (t : Fin k → E) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m < k) : ℝ :=
  dist (t ⟨m, hmk⟩) (successiveProj t m hm1 hmk)

/-- The `m`-th successive height equals the distance from `t ⟨m, hmk⟩` to
`successiveProj t m hm1 hmk`. -/
theorem successiveHeight_eq_dist_successiveProj {k : ℕ} (t : Fin k → E) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m < k) :
    successiveHeight t m hm1 hmk = dist (t ⟨m, hmk⟩) (successiveProj t m hm1 hmk) := rfl

theorem successiveHeight_def {k : ℕ} (t : Fin k → E) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m < k) :
    successiveHeight t m hm1 hmk =
      Metric.infDist (t ⟨m, hmk⟩) (affineSpan ℝ (prefixSet t m) : Set E) := by
  rw [successiveHeight_eq_dist_successiveProj]
  have hp_mem : successiveProj t m hm1 hmk ∈ (affineSpan ℝ (prefixSet t m) : Set E) :=
    successiveProj_mem_affineSpan t hm1 hmk
  refine le_antisymm ((Metric.le_infDist ⟨_, hp_mem⟩).mpr fun y hy ↦ ?_)
    (Metric.infDist_le_dist_of_mem hp_mem)
  have hpyth := dist_sq_eq_dist_successiveProj_sq_add t hm1 hmk hy
  have hsq_le : dist (t ⟨m, hmk⟩) (successiveProj t m hm1 hmk) ^ 2 ≤ dist (t ⟨m, hmk⟩) y ^ 2 := by
    linarith [sq_nonneg (dist (successiveProj t m hm1 hmk) y)]
  nlinarith [dist_nonneg (x := t ⟨m, hmk⟩) (y := successiveProj t m hm1 hmk),
    dist_nonneg (x := t ⟨m, hmk⟩) (y := y)]

/-- Representation of `successiveHeight` as the infimum of norms over
`affineSpan ℝ (prefixSet t m)`. -/
theorem successiveHeight_eq_sInf {k : ℕ} (t : Fin k → E) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    successiveHeight t m hm1 hmk =
      sInf ((fun y ↦ ‖t ⟨m, hmk⟩ - y‖) '' (affineSpan ℝ (prefixSet t m) : Set E)) := by
  rw [successiveHeight_def, Metric.infDist_eq_iInf, ← sInf_image']; simp_rw [dist_eq_norm]

/-- Every successive height of an affinely independent tuple is strictly positive. -/
theorem successiveHeight_pos {k : ℕ} {t : Fin k → E} (ht : AffineIndependent ℝ t) {m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m < k) : 0 < successiveHeight t m hm1 hmk := by
  rw [successiveHeight_eq_dist_successiveProj, dist_pos]; intro heq
  have hmem : t ⟨m, hmk⟩ ∈ affineSpan ℝ (prefixSet t m) :=
    heq ▸ successiveProj_mem_affineSpan t hm1 hmk
  have hsub : prefixSet t m ⊆ t '' (Set.univ \ {⟨m, hmk⟩}) := by
    rintro _ ⟨i, hi, rfl⟩; refine ⟨i, ⟨Set.mem_univ i, fun him ↦ ?_⟩, rfl⟩
    have hval : i.1 = m := congrArg Fin.val him; omega
  exact ht.notMem_affineSpan_sdiff ⟨m, hmk⟩ Set.univ (affineSpan_mono ℝ hsub hmem)

/-- Affine-combination representation of `successiveProj` in terms of the prefix vertices
`t 0, ..., t (m - 1)`. -/
theorem exists_affine_weights_successiveProj {k : ℕ} (t : Fin k → E) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m < k) :
    ∃ γ : Fin m → ℝ, (∑ r : Fin m, γ r = 1) ∧
      successiveProj t m hm1 hmk = ∑ r : Fin m, γ r • t ⟨r.1, by omega⟩ := by
  classical
  let q : Fin m → E := fun r ↦ t ⟨r.1, by omega⟩
  have hrange : Set.range q = prefixSet t m := by
    ext x; simp only [Set.mem_range, mem_prefixSet_iff, q]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.1, by omega⟩, r.2, hr.symm⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i.1, hi⟩, hx.symm⟩⟩
  have hmem : successiveProj t m hm1 hmk ∈ affineSpan ℝ (Set.range q) :=
    hrange.symm ▸ successiveProj_mem_affineSpan t hm1 hmk
  obtain ⟨γ, hγ, heq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hmem
  exact ⟨γ, hγ, heq.trans (Finset.affineCombination_eq_linear_combination _ _ _ hγ)⟩

/-- Minimum successive height `min_{1 ≤ m ≤ k - 1} h_m` of an ordered configuration of `k ≥ 2`
points. -/
noncomputable def minSuccessiveHeight {k : ℕ} (t : Fin k → E) (hk : 2 ≤ k) : ℝ :=
  Finset.univ.inf'
    (by have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩; exact Finset.univ_nonempty)
    (fun s : Fin (k - 1) ↦ successiveHeight t (s.1 + 1) (by omega) (by omega))

theorem minSuccessiveHeight_def {k : ℕ} (t : Fin k → E) (hk : 2 ≤ k) :
    minSuccessiveHeight t hk =
      Finset.univ.inf'
        (by have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩; exact Finset.univ_nonempty)
        (fun s : Fin (k - 1) ↦ successiveHeight t (s.1 + 1) (by omega) (by omega)) := rfl

/-- `minSuccessiveHeight t hk` bounds every successive height from below. -/
theorem minSuccessiveHeight_le {k : ℕ} (t : Fin k → E) (hk : 2 ≤ k) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m < k) : minSuccessiveHeight t hk ≤ successiveHeight t m hm1 hmk := by
  let s : Fin (k - 1) := ⟨m - 1, by omega⟩
  have hle := Finset.inf'_le
    (fun s : Fin (k - 1) ↦ successiveHeight t (s.1 + 1) (by omega) (by omega)) (Finset.mem_univ s)
  have hcongr : ∀ (m' : ℕ) (h1 : 1 ≤ m') (h2 : m' < k), m' = m →
      successiveHeight t m' h1 h2 = successiveHeight t m hm1 hmk := by rintro _ _ _ rfl; rfl
  exact (minSuccessiveHeight_def t hk).trans_le
    (hle.trans_eq (hcongr (s.1 + 1) _ _ (by dsimp [s]; omega)))

/-- For an affinely independent tuple of `k ≥ 2` vertices, `minSuccessiveHeight` is strictly
positive. -/
theorem minSuccessiveHeight_pos {k : ℕ} {t : Fin k → E} (ht : AffineIndependent ℝ t)
    (hk : 2 ≤ k) : 0 < minSuccessiveHeight t hk :=
  (minSuccessiveHeight_def t hk).symm ▸ (Finset.lt_inf'_iff _).mpr fun _ _ ↦
    successiveHeight_pos ht (by omega) (by omega)

end SuccessiveHeights

/-! ### 4. Orthogonal Products, Diagonal Copies, and Coordinate Inclusion -/

section ProductsAndEmbeddings

/-- The `s`-fold orthogonal Euclidean `L²` Cartesian power `A^{\times s}` inside
`PiLp 2 (fun _ : Fin s ↦ E)`. -/
def euclidPow {E : Type*} (A : Set E) (s : ℕ) : Set (PiLp 2 (fun _ : Fin s ↦ E)) :=
  Set.euclidPi (fun _ : Fin s ↦ A)

theorem euclidPow_def {E : Type*} (A : Set E) (s : ℕ) :
    euclidPow A s = Set.euclidPi (fun _ : Fin s ↦ A) := rfl

@[simp, grind =]
theorem mem_euclidPow_iff {E : Type*} {A : Set E} {s : ℕ} {x : PiLp 2 (fun _ : Fin s ↦ E)} :
    x ∈ euclidPow A s ↔ ∀ i : Fin s, x i ∈ A := by rw [euclidPow_def, Set.mem_euclidPi_iff]

/-- Finiteness of `euclidPow A s` for finite `A`. -/
theorem euclidPow_finite {E : Type*} {A : Set E} (hA : A.Finite) (s : ℕ) :
    (euclidPow A s).Finite := euclidPow_def A s ▸ Set.euclidPi_finite fun _ ↦ hA

/-- Nonemptiness of `euclidPow A s` for nonempty `A`. -/
theorem euclidPow_nonempty {E : Type*} {A : Set E} (hA : A.Nonempty) (s : ℕ) :
    (euclidPow A s).Nonempty :=
  let ⟨a, ha⟩ := hA; ⟨WithLp.toLp 2 (fun _ : Fin s ↦ a), mem_euclidPow_iff.mpr fun _ ↦ ha⟩

/-- Congruence preservation of `euclidPow` in the base configuration. -/
theorem areCongruent_euclidPow_of_areCongruent {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {A : Set E} {B : Set F}
    (h : A.AreCongruent B) (s : ℕ) : (euclidPow A s).AreCongruent (euclidPow B s) := by
  rw [euclidPow_def, euclidPow_def]; exact Set.AreCongruent.euclidPi fun _ ↦ h

/-- The `1`-fold Euclidean power `euclidPow A 1` is congruent to `A`. -/
theorem areCongruent_euclidPow_one {E : Type*} [PseudoMetricSpace E] (A : Set E) :
    A.AreCongruent (euclidPow A 1) := by
  let e : A ≃ euclidPow A 1 :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ x.1), mem_euclidPow_iff.mpr fun _ ↦ x.2⟩
      invFun := fun y ↦ ⟨y.1 0, (mem_euclidPow_iff.mp y.2) 0⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun y ↦ Subtype.ext (PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]) }
  refine (Set.areCongruent_def _ _).mpr ⟨e, congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ ?_⟩
  rw [PiLp.dist_eq_sum (p := 2) (by norm_num), Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, show (2 : ENNReal).toReal = (2 : ℝ) by norm_num]
  change dist x₁.1 x₂.1 = (dist x₁.1 x₂.1 ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  rw [one_div, Real.rpow_rpow_inv dist_nonneg (by norm_num)]

/-- Recursive splitting congruence between `A.euclidProd (euclidPow A s)` and
`euclidPow A (s + 1)`. -/
theorem areCongruent_euclidProd_euclidPow {E : Type*} [PseudoMetricSpace E] (A : Set E) (s : ℕ) :
    (A.euclidProd (euclidPow A s)).AreCongruent (euclidPow A (s + 1)) := by
  let e : A.euclidProd (euclidPow A s) ≃ euclidPow A (s + 1) :=
    { toFun := fun p ↦
        let hp := Set.mem_euclidProd_iff.mp p.2
        ⟨WithLp.toLp 2 (Fin.cons p.1.fst (fun j : Fin s ↦ p.1.snd j)),
          mem_euclidPow_iff.mpr (Fin.cases hp.1 fun j ↦ (mem_euclidPow_iff.mp hp.2) j)⟩
      invFun := fun q ↦
        let hq := mem_euclidPow_iff.mp q.2
        ⟨WithLp.toLp 2 (q.1 0, WithLp.toLp 2 (fun j : Fin s ↦ q.1 j.succ)),
          Set.toLp_mem_euclidProd_iff.mpr ⟨hq 0, mem_euclidPow_iff.mpr fun j ↦ hq j.succ⟩⟩
      left_inv := fun p ↦ Subtype.ext ((WithLp.equiv 2 _).injective
        (Prod.ext rfl (PiLp.ext fun _ ↦ rfl)))
      right_inv := fun q ↦ Subtype.ext (PiLp.ext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) }
  refine (Set.areCongruent_def _ _).mpr ⟨e, congruent_iff_dist_eq.mpr fun p₁ p₂ ↦ ?_⟩
  rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num),
    PiLp.dist_eq_sum (p := 2) (by norm_num), PiLp.dist_eq_sum (p := 2) (by norm_num),
    show (2 : ENNReal).toReal = (2 : ℝ) by norm_num]
  have hsum_nn : 0 ≤ ∑ j : Fin s, dist (p₁.1.snd j) (p₂.1.snd j) ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _
  rw [one_div, Real.rpow_inv_rpow hsum_nn (by norm_num), Fin.sum_univ_succ]; rfl

/-- For `1 ≤ m`, the `m`-fold power `euclidPow (((Real.sqrt m)⁻¹ • ·) '' T) m` contains a diagonal
copy congruent to `T`. -/
theorem exists_diagonal_copy_in_euclidPow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : Set E) {m : ℕ} (hm : 1 ≤ m) :
    ∃ D ⊆ euclidPow (((Real.sqrt m)⁻¹ • ·) '' T) m, T.AreCongruent D := by
  let f : E → PiLp 2 (fun _ : Fin m ↦ E) :=
    fun x ↦ WithLp.toLp 2 (fun _ : Fin m ↦ (Real.sqrt m)⁻¹ • x)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hf_iso : Isometry f := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin m, ‖(f x - f y) i‖ ^ 2 = (m : ℝ)⁻¹ * ‖x - y‖ ^ 2 := fun _ ↦ by
      change ‖(Real.sqrt m)⁻¹ • x - (Real.sqrt m)⁻¹ • y‖ ^ 2 = _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hm_pos.le]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  refine ⟨f '' T, ?_, Set.AreCongruent.of_isometry hf_iso hf_iso.injective⟩
  rintro _ ⟨x, hx, rfl⟩; exact mem_euclidPow_iff.mpr fun _ ↦ ⟨x, hx, rfl⟩

/-- Canonical isometric coordinate inclusion `ℝ^{n₀} →ₗᵢ[ℝ] ℝ^n` for `n₀ ≤ n`, padding the
remaining coordinates by zero. -/
def coordIncl {n₀ n : ℕ} (h : n₀ ≤ n) :
    EuclideanSpace ℝ (Fin n₀) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦ if hi : i.1 < n₀ then x ⟨i.1, hi⟩ else 0)
  map_add' x y := PiLp.ext fun i ↦ by simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := PiLp.ext fun i ↦ by
    simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change ∑ i : Fin n, (if hi : i.1 < n₀ then x ⟨i.1, hi⟩ else 0) ^ 2 = ∑ j : Fin n₀, (x j) ^ 2
    let emb : Fin n₀ ↪ Fin n := Fin.castLEEmb h
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ Finset.univ.map emb →
        (if hi : i.1 < n₀ then x ⟨i.1, hi⟩ else 0) ^ 2 = 0 := fun i _ hnot ↦ by
      have hge : ¬ i.1 < n₀ := fun hi ↦
        hnot (Finset.mem_map.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩)
      simp [hge]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [emb]

theorem coordIncl_def {n₀ n : ℕ} (h : n₀ ≤ n) (x : EuclideanSpace ℝ (Fin n₀)) :
    coordIncl h x =
      WithLp.toLp 2 (fun i : Fin n ↦ if hi : i.1 < n₀ then x ⟨i.1, hi⟩ else 0) := rfl

@[simp, grind =]
theorem coordIncl_apply_lt {n₀ n : ℕ} (h : n₀ ≤ n) (x : EuclideanSpace ℝ (Fin n₀))
    {i : Fin n} (hi : i.1 < n₀) : coordIncl h x i = x ⟨i.1, hi⟩ := by simp [coordIncl_def, hi]

@[simp, grind =]
theorem coordIncl_apply_ge {n₀ n : ℕ} (h : n₀ ≤ n) (x : EuclideanSpace ℝ (Fin n₀))
    {i : Fin n} (hi : n₀ ≤ i.1) : coordIncl h x i = 0 := by
  simp [coordIncl_def, not_lt.mpr hi]

/-- Every finite subset `W` of a real inner product space is congruent to a finite subset of
`EuclideanSpace ℝ (Fin n₀)` for some `n₀ : ℕ`. -/
theorem exists_congruent_subset_euclideanSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Set E} (hW : W.Finite) :
    ∃ (n₀ : ℕ) (W₀ : Set (EuclideanSpace ℝ (Fin n₀))), W₀.Finite ∧ W.AreCongruent W₀ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨0, ∅, Set.finite_empty, (Set.areCongruent_def _ _).mpr
      ⟨Equiv.equivOfIsEmpty _ _, congruent_iff_dist_eq.mpr fun x ↦ False.elim x.2⟩⟩
  · let V : Submodule ℝ E := vectorSpan ℝ W
    have hV_fd : FiniteDimensional ℝ V :=
      have := FiniteDimensional.span_of_finite ℝ (hW.vsub hW)
      Module.Finite.equiv (LinearEquiv.ofEq _ _ (vectorSpan_def ℝ W)).symm
    let n₀ : ℕ := Module.finrank ℝ V
    let Φ : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₀) := (stdOrthonormalBasis ℝ V).repr
    have hmem : ∀ x ∈ W, x - w₀ ∈ V := fun x hx ↦ by
      change x -ᵥ w₀ ∈ vectorSpan ℝ W; rw [← direction_affineSpan ℝ W]
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ W hx) (subset_affineSpan ℝ W hw₀)
    let f : E → EuclideanSpace ℝ (Fin n₀) :=
      fun x ↦ if hx : x ∈ W then Φ ⟨x - w₀, hmem x hx⟩ else 0
    have hf_dist : ∀ x ∈ W, ∀ y ∈ W, dist x y = dist (f x) (f y) := fun x hx y hy ↦ by
      simp only [f, hx, hy, ↓reduceDIte, dist_eq_norm, ← Φ.map_sub, Φ.norm_map]
      change ‖x - y‖ = ‖(x - w₀) - (y - w₀)‖; rw [sub_sub_sub_cancel_right]
    have hf_inj : Set.InjOn f W := fun x hx y hy heq ↦
      dist_eq_zero.mp (by rw [hf_dist x hx y hy, heq, dist_self])
    exact ⟨n₀, f '' W, hW.image f, (Set.areCongruent_def _ _).mpr
      ⟨Equiv.Set.imageOfInjOn f W hf_inj,
        congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ hf_dist x₁.1 x₁.2 x₂.1 x₂.2⟩⟩

end ProductsAndEmbeddings

/-! ### 5. Gallai–Ramsey and Canonical Ramsey Arrows and Property -/

private lemma exists_subset_areCongruent_of_subset {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {A₁ A₂ : Set F} {A₂' : Set E}
    (hsub : A₁ ⊆ A₂) (hcong : A₂.AreCongruent A₂') : ∃ A₁' ⊆ A₂', A₁.AreCongruent A₁' := by
  rw [Set.areCongruent_def] at hcong; obtain ⟨e, he⟩ := hcong
  let g : A₁ → E := fun x ↦ (e ⟨x.1, hsub x.2⟩ : E)
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (Subtype.mk.inj (e.injective (Subtype.ext hab)))
  exact ⟨Set.range g, by rintro _ ⟨x, rfl⟩; exact (e ⟨x.1, hsub x.2⟩).2,
    (Set.areCongruent_def _ _).mpr
      ⟨Equiv.ofInjective g hg_inj, fun x₁ x₂ ↦ he ⟨x₁.1, hsub x₁.2⟩ ⟨x₂.1, hsub x₂.2⟩⟩⟩

private lemma pushforward_subset_along_congruence {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    (eX : X₁ ≃ X₂) (heX : Congruent (fun x : X₁ ↦ (x : E₁)) (fun x : X₁ ↦ (eX x : E₂)))
    {S : Set E₁} (hsub : S ⊆ X₁) :
    let g : S → E₂ := fun x ↦ (eX ⟨x.1, hsub x.2⟩ : E₂)
    Set.range g ⊆ X₂ ∧ S.AreCongruent (Set.range g) := by
  intro g
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (Subtype.mk.inj (eX.injective (Subtype.ext hab)))
  exact ⟨by rintro _ ⟨x, rfl⟩; exact (eX ⟨x.1, hsub x.2⟩).2,
    (Set.areCongruent_def _ _).mpr
      ⟨Equiv.ofInjective g hg_inj, fun x₁ x₂ ↦ heX ⟨x₁.1, hsub x₁.2⟩ ⟨x₂.1, hsub x₂.2⟩⟩⟩

private lemma singleton_areCongruent {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (a : F) (x : E) : ({a} : Set F).AreCongruent ({x} : Set E) := by
  let e : ({a} : Set F) ≃ ({x} : Set E) :=
    { toFun := fun _ ↦ ⟨x, rfl⟩, invFun := fun _ ↦ ⟨a, rfl⟩
      left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by simpa using hu.symm)
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by simpa using hv.symm) }
  refine (Set.areCongruent_def _ _).mpr ⟨e, congruent_iff_dist_eq.mpr fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hu₁ hu₂; subst hu₁ hu₂; simp [e]

section CopyPredicates

variable {E F G C : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- A coloring `χ : X → C` of a configuration `X` contains a monochromatic congruent copy of `A`
if some subset `A' ⊆ X` congruent to `A` assigns equal colors to all pairs of points in `A'`. -/
def HasMonoCopy (X : Set E) (χ : X → C) (A : Set F) : Prop :=
  ∃ (A' : Set E) (hsub : A' ⊆ X),
    A.AreCongruent A' ∧ ∀ x (hx : x ∈ A') y (hy : y ∈ A'), χ ⟨x, hsub hx⟩ = χ ⟨y, hsub hy⟩

theorem hasMonoCopy_def (X : Set E) (χ : X → C) (A : Set F) :
    HasMonoCopy X χ A =
      (∃ (A' : Set E) (hsub : A' ⊆ X), A.AreCongruent A' ∧
        ∀ x (hx : x ∈ A') y (hy : y ∈ A'), χ ⟨x, hsub hx⟩ = χ ⟨y, hsub hy⟩) := rfl

@[simp, grind =]
theorem hasMonoCopy_iff {X : Set E} {χ : X → C} {A : Set F} :
    HasMonoCopy X χ A ↔
      ∃ (A' : Set E) (hsub : A' ⊆ X), A.AreCongruent A' ∧
        ∀ x (hx : x ∈ A') y (hy : y ∈ A'), χ ⟨x, hsub hx⟩ = χ ⟨y, hsub hy⟩ := Iff.rfl

/-- Over a nonempty color set `C`, `HasMonoCopy X χ A` is equivalent to the existence of a witness
color `c : C`. -/
theorem hasMonoCopy_iff_exists_color [Nonempty C] {X : Set E} {χ : X → C} {A : Set F} :
    HasMonoCopy X χ A ↔
      ∃ (c : C) (A' : Set E) (hsub : A' ⊆ X),
        A.AreCongruent A' ∧ ∀ x (hx : x ∈ A'), χ ⟨x, hsub hx⟩ = c := by
  rw [hasMonoCopy_iff]
  refine ⟨fun ⟨A', hsub, hcong, hmono⟩ ↦ ?_, fun ⟨c, A', hsub, hcong, hmono⟩ ↦
    ⟨A', hsub, hcong, fun x hx y hy ↦ (hmono x hx).trans (hmono y hy).symm⟩⟩
  rcases A'.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Classical.arbitrary C, ∅, hsub, hcong, fun _ hx ↦ hx.elim⟩
  · exact ⟨χ ⟨x₀, hsub hx₀⟩, A', hsub, hcong, fun x hx ↦ hmono x hx x₀ hx₀⟩

/-- For a nonempty target `A`, `HasMonoCopy X χ A` is equivalent to the existence of a witness
color `c : C` without assuming `[Nonempty C]`. -/
theorem hasMonoCopy_iff_exists_color_of_nonempty {X : Set E} {χ : X → C} {A : Set F}
    (hA : A.Nonempty) :
    HasMonoCopy X χ A ↔
      ∃ (c : C) (A' : Set E) (hsub : A' ⊆ X),
        A.AreCongruent A' ∧ ∀ x (hx : x ∈ A'), χ ⟨x, hsub hx⟩ = c := by
  rw [hasMonoCopy_iff]
  refine ⟨fun ⟨A', hsub, hcong, hmono⟩ ↦ ?_, fun ⟨c, A', hsub, hcong, hmono⟩ ↦
    ⟨A', hsub, hcong, fun x hx y hy ↦ (hmono x hx).trans (hmono y hy).symm⟩⟩
  obtain ⟨a₀, ha₀⟩ := hA; rw [Set.areCongruent_def] at hcong; obtain ⟨e, he⟩ := hcong
  exact ⟨χ ⟨(e ⟨a₀, ha₀⟩).1, hsub (e ⟨a₀, ha₀⟩).2⟩, A', hsub,
    (Set.areCongruent_def A A').mpr ⟨e, he⟩, fun x hx ↦ hmono x hx _ (e ⟨a₀, ha₀⟩).2⟩

/-- A coloring `χ : X → C` of a configuration `X` contains a rainbow congruent copy of `T` if some
subset `T' ⊆ X` congruent to `T` assigns pairwise distinct colors to distinct points. -/
def HasRainbowCopy (X : Set E) (χ : X → C) (T : Set G) : Prop :=
  ∃ (T' : Set E) (hsub : T' ⊆ X), T.AreCongruent T' ∧
    ∀ x (hx : x ∈ T') y (hy : y ∈ T'), χ ⟨x, hsub hx⟩ = χ ⟨y, hsub hy⟩ → x = y

theorem hasRainbowCopy_def (X : Set E) (χ : X → C) (T : Set G) :
    HasRainbowCopy X χ T =
      (∃ (T' : Set E) (hsub : T' ⊆ X), T.AreCongruent T' ∧
        ∀ x (hx : x ∈ T') y (hy : y ∈ T'), χ ⟨x, hsub hx⟩ = χ ⟨y, hsub hy⟩ → x = y) := rfl

@[simp, grind =]
theorem hasRainbowCopy_iff {X : Set E} {χ : X → C} {T : Set G} :
    HasRainbowCopy X χ T ↔
      ∃ (T' : Set E) (hsub : T' ⊆ X), T.AreCongruent T' ∧
        ∀ x (hx : x ∈ T') y (hy : y ∈ T'), χ ⟨x, hsub hx⟩ = χ ⟨y, hsub hy⟩ → x = y := Iff.rfl

/-- Finite Gallai–Ramsey arrow relation `X \xrightarrow{r} (K₁; K₂)_{\mathrm{GR}}`: every
`r`-coloring of `X` contains either a monochromatic copy of `K₁` or a rainbow copy of `K₂`. -/
def GallaiRamseyArrow (X : Set E) (r : ℕ) (K₁ : Set F) (K₂ : Set G) : Prop :=
  ∀ χ : X → Fin r, HasMonoCopy X χ K₁ ∨ HasRainbowCopy X χ K₂

theorem gallaiRamseyArrow_def (X : Set E) (r : ℕ) (K₁ : Set F) (K₂ : Set G) :
    GallaiRamseyArrow X r K₁ K₂ =
      (∀ χ : X → Fin r, HasMonoCopy X χ K₁ ∨ HasRainbowCopy X χ K₂) := rfl

@[simp, grind =]
theorem gallaiRamseyArrow_iff {X : Set E} {r : ℕ} {K₁ : Set F} {K₂ : Set G} :
    GallaiRamseyArrow X r K₁ K₂ ↔
      ∀ χ : X → Fin r, HasMonoCopy X χ K₁ ∨ HasRainbowCopy X χ K₂ := Iff.rfl

/-- Ambient Euclidean Gallai–Ramsey relation `\mathbb{E}^n \xrightarrow{r} (K₁; K₂)_{\mathrm{GR}}`
for `r`-colorings of `EuclideanSpace ℝ (Fin n)`. -/
def EuclideanGallaiRamsey (n r : ℕ) (K₁ : Set F) (K₂ : Set G) : Prop :=
  ∀ χ : EuclideanSpace ℝ (Fin n) → Fin r,
    (∃ (c : Fin r) (K₁' : Set (EuclideanSpace ℝ (Fin n))),
      K₁.AreCongruent K₁' ∧ ∀ x ∈ K₁', χ x = c) ∨
    (∃ K₂' : Set (EuclideanSpace ℝ (Fin n)), K₂.AreCongruent K₂' ∧ Set.InjOn χ K₂')

theorem euclideanGallaiRamsey_def (n r : ℕ) (K₁ : Set F) (K₂ : Set G) :
    EuclideanGallaiRamsey n r K₁ K₂ =
      (∀ χ : EuclideanSpace ℝ (Fin n) → Fin r,
        (∃ (c : Fin r) (K₁' : Set (EuclideanSpace ℝ (Fin n))),
          K₁.AreCongruent K₁' ∧ ∀ x ∈ K₁', χ x = c) ∨
        (∃ K₂' : Set (EuclideanSpace ℝ (Fin n)), K₂.AreCongruent K₂' ∧ Set.InjOn χ K₂')) := rfl

@[simp, grind =]
theorem euclideanGallaiRamsey_iff {n r : ℕ} {K₁ : Set F} {K₂ : Set G} :
    EuclideanGallaiRamsey n r K₁ K₂ ↔
      ∀ χ : EuclideanSpace ℝ (Fin n) → Fin r,
        (∃ (c : Fin r) (K₁' : Set (EuclideanSpace ℝ (Fin n))),
          K₁.AreCongruent K₁' ∧ ∀ x ∈ K₁', χ x = c) ∨
        (∃ K₂' : Set (EuclideanSpace ℝ (Fin n)), K₂.AreCongruent K₂' ∧ Set.InjOn χ K₂') := Iff.rfl

/-- Equivalence between `GallaiRamseyArrow Set.univ r K₁ K₂` and `EuclideanGallaiRamsey n r K₁ K₂`
for `1 ≤ r`. -/
theorem gallaiRamseyArrow_univ_iff_euclideanGallaiRamsey {n r : ℕ} (hr : 1 ≤ r)
    {K₁ : Set F} {K₂ : Set G} :
    GallaiRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin n))) r K₁ K₂ ↔
      EuclideanGallaiRamsey n r K₁ K₂ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [gallaiRamseyArrow_iff, euclideanGallaiRamsey_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · rcases h (fun x ↦ χ x.1) with hmono | hrain
    · obtain ⟨c, K₁', _, hcong, hcol⟩ := hasMonoCopy_iff_exists_color.mp hmono
      exact Or.inl ⟨c, K₁', hcong, fun x hx ↦ hcol x hx⟩
    · obtain ⟨K₂', _, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
      exact Or.inr ⟨K₂', hcong, fun x hx y hy hxy ↦ hinj x hx y hy hxy⟩
  · rcases h (fun x ↦ χ ⟨x, Set.mem_univ x⟩) with ⟨c, K₁', hcong, hcol⟩ | ⟨K₂', hcong, hinj⟩
    · exact Or.inl (hasMonoCopy_iff_exists_color.mpr
        ⟨c, K₁', Set.subset_univ _, hcong, fun x hx ↦ hcol x hx⟩)
    · exact Or.inr (hasRainbowCopy_iff.mpr
        ⟨K₂', Set.subset_univ _, hcong, fun x hx y hy hxy ↦ hinj hx hy hxy⟩)

end CopyPredicates

section CanonicalArrow

universe u v w z

variable {E : Type u} {F : Type v} {G : Type w}
  [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- The canonical Euclidean Ramsey arrow `X \Longrightarrow (A; T)`: every coloring of `X` with an
arbitrary color set contains either a monochromatic copy of `A` or a rainbow copy of `T`. -/
def CanonicalArrow (X : Set E) (A : Set F) (T : Set G) : Prop :=
  ∀ (C : Type u) (χ : X → C), HasMonoCopy X χ A ∨ HasRainbowCopy X χ T

theorem canonicalArrow_def (X : Set E) (A : Set F) (T : Set G) :
    CanonicalArrow X A T =
      (∀ (C : Type u) (χ : X → C), HasMonoCopy X χ A ∨ HasRainbowCopy X χ T) := rfl

@[simp, grind =]
theorem canonicalArrow_iff {X : Set E} {A : Set F} {T : Set G} :
    CanonicalArrow X A T ↔
      ∀ (C : Type u) (χ : X → C), HasMonoCopy X χ A ∨ HasRainbowCopy X χ T := Iff.rfl

/-- Universe-polymorphic coloring elimination: `CanonicalArrow X A T` applies to colorings
`χ : X → C` taking values in any universe `Type z` by factoring through
`Quotient (Setoid.ker χ)`. -/
theorem CanonicalArrow.elim_coloring {C : Type z} {X : Set E} {A : Set F} {T : Set G}
    (h : CanonicalArrow X A T) (χ : X → C) : HasMonoCopy X χ A ∨ HasRainbowCopy X χ T := by
  rcases h (Quotient (Setoid.ker χ)) (Quotient.mk (Setoid.ker χ)) with
    ⟨A', hsub, hcong, hmono⟩ | ⟨T', hsub, hcong, hrain⟩
  · exact Or.inl ⟨A', hsub, hcong, fun x hx y hy ↦ Quotient.exact (hmono x hx y hy)⟩
  · exact Or.inr ⟨T', hsub, hcong, fun x hx y hy hxy ↦ hrain x hx y hy (Quotient.sound hxy)⟩

/-- For a finite host set `X`, `CanonicalArrow X A T` is equivalent to quantifying over palettes
`C : Type z` in any chosen universe `z`. -/
theorem canonicalArrow_iff_forall_type {X : Set E} (hX : X.Finite) {A : Set F} {T : Set G} :
    CanonicalArrow X A T ↔
      ∀ (C : Type z) (χ : X → C), HasMonoCopy X χ A ∨ HasRainbowCopy X χ T := by
  refine ⟨fun h C χ ↦ h.elim_coloring χ, fun h C₀ χ₀ ↦ ?_⟩
  have : Finite X := hX.to_subtype
  let Q := Quotient (Setoid.ker χ₀)
  have : Finite Q := Finite.of_surjective _ Quotient.mk_surjective
  let eQ : Q ≃ ULift.{z} (Fin (Nat.card Q)) := (Finite.equivFin Q).trans Equiv.ulift.symm
  rcases h (ULift.{z} (Fin (Nat.card Q))) (fun x ↦ eQ (Quotient.mk (Setoid.ker χ₀) x)) with
    ⟨A', hsub, hcong, hmono⟩ | ⟨T', hsub, hcong, hrain⟩
  · exact Or.inl ⟨A', hsub, hcong, fun x hx y hy ↦ Quotient.exact (eQ.injective (hmono x hx y hy))⟩
  · exact Or.inr ⟨T', hsub, hcong, fun x hx y hy hxy ↦
      hrain x hx y hy (congrArg eQ (Quotient.sound hxy))⟩

/-- Upward monotonicity of `CanonicalArrow` in the host configuration `X`. -/
theorem CanonicalArrow.mono_host {X₁ X₂ : Set E} {A : Set F} {T : Set G}
    (hsub : X₁ ⊆ X₂) (h : CanonicalArrow X₁ A T) : CanonicalArrow X₂ A T := fun C χ ↦
  (h C fun x ↦ χ ⟨x.1, hsub x.2⟩).imp
    (fun ⟨A', hAsub, hc, hm⟩ ↦ ⟨A', hAsub.trans hsub, hc, fun x hx y hy ↦ hm x hx y hy⟩)
    (fun ⟨T', hTsub, hc, hr⟩ ↦ ⟨T', hTsub.trans hsub, hc, fun x hx y hy hxy ↦ hr x hx y hy hxy⟩)

/-- Downward monotonicity of `CanonicalArrow` in the monochromatic target `A`. -/
theorem CanonicalArrow.mono_monoTarget {X : Set E} {A₁ A₂ : Set F} {T : Set G}
    (hsub : A₁ ⊆ A₂) (h : CanonicalArrow X A₂ T) : CanonicalArrow X A₁ T := by
  intro C χ; rcases h C χ with ⟨A₂', hA₂sub, hcong, hmono⟩ | hrain
  · obtain ⟨A₁', hA₁sub, hA₁cong⟩ := exists_subset_areCongruent_of_subset hsub hcong
    exact Or.inl ⟨A₁', hA₁sub.trans hA₂sub, hA₁cong,
      fun x hx y hy ↦ hmono x (hA₁sub hx) y (hA₁sub hy)⟩
  · exact Or.inr hrain

/-- Downward monotonicity of `CanonicalArrow` in the rainbow target `T`. -/
theorem CanonicalArrow.mono_rainbowTarget {X : Set E} {A : Set F} {T₁ T₂ : Set G}
    (hsub : T₁ ⊆ T₂) (h : CanonicalArrow X A T₂) : CanonicalArrow X A T₁ := by
  intro C χ; rcases h C χ with hmono | ⟨T₂', hT₂sub, hcong, hrain⟩
  · exact Or.inl hmono
  · obtain ⟨T₁', hT₁sub, hT₁cong⟩ := exists_subset_areCongruent_of_subset hsub hcong
    exact Or.inr ⟨T₁', hT₁sub.trans hT₂sub, hT₁cong,
      fun x hx y hy hxy ↦ hrain x (hT₁sub hx) y (hT₁sub hy) hxy⟩

/-- Transport of `CanonicalArrow` along a congruence of host configurations. -/
theorem CanonicalArrow.of_areCongruent_host {E₂ : Type z} [PseudoMetricSpace E₂]
    {X₁ : Set E} {X₂ : Set E₂} {A : Set F} {T : Set G}
    (hX : X₁.AreCongruent X₂) (h : CanonicalArrow X₁ A T) : CanonicalArrow X₂ A T := by
  rw [Set.areCongruent_def] at hX; obtain ⟨eX, heX⟩ := hX; intro C χ
  rcases h.elim_coloring (fun x ↦ χ (eX x)) with
    ⟨A', hAsub, hcong, hmono⟩ | ⟨T', hTsub, hcong, hrain⟩
  · obtain ⟨hsub₂, hcong₂⟩ := pushforward_subset_along_congruence eX heX hAsub
    refine Or.inl ⟨_, hsub₂, hcong.trans hcong₂, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact hmono x.1 x.2 y.1 y.2
  · obtain ⟨hsub₂, hcong₂⟩ := pushforward_subset_along_congruence eX heX hTsub
    refine Or.inr ⟨_, hsub₂, hcong.trans hcong₂, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact congrArg (fun z : T' ↦ (eX ⟨z.1, hTsub z.2⟩ : E₂))
      (Subtype.ext (hrain x.1 x.2 y.1 y.2 hxy))

/-- Transport of `CanonicalArrow` along a congruence of monochromatic target configurations. -/
theorem CanonicalArrow.of_areCongruent_monoTarget {F₂ : Type z} [PseudoMetricSpace F₂]
    {X : Set E} {A₁ : Set F} {A₂ : Set F₂} {T : Set G}
    (hA : A₁.AreCongruent A₂) (h : CanonicalArrow X A₁ T) : CanonicalArrow X A₂ T :=
  fun C χ ↦ (h C χ).imp_left fun ⟨A', hsub, hcong, hmono⟩ ↦ ⟨A', hsub, hA.symm.trans hcong, hmono⟩

/-- Transport of `CanonicalArrow` along a congruence of rainbow target configurations. -/
theorem CanonicalArrow.of_areCongruent_rainbowTarget {G₂ : Type z} [PseudoMetricSpace G₂]
    {X : Set E} {A : Set F} {T₁ : Set G} {T₂ : Set G₂}
    (hT : T₁.AreCongruent T₂) (h : CanonicalArrow X A T₁) : CanonicalArrow X A T₂ :=
  fun C χ ↦ (h C χ).imp_right fun ⟨T', hsub, hcong, hrain⟩ ↦ ⟨T', hsub, hT.symm.trans hcong, hrain⟩

/-- Specialization of `CanonicalArrow X A T` to finite `r`-colorings `GallaiRamseyArrow X r A T`. -/
theorem CanonicalArrow.gallaiRamseyArrow {X : Set E} {A : Set F} {T : Set G}
    (h : CanonicalArrow X A T) (r : ℕ) : GallaiRamseyArrow X r A T :=
  fun χ ↦ h.elim_coloring χ

/-- Any nonempty configuration canonically arrows a singleton monochromatic target. -/
theorem canonicalArrow_of_monoTarget_ncard_eq_one {X : Set E} (hX : X.Nonempty)
    {A : Set F} (hA : A.ncard = 1) (T : Set G) : CanonicalArrow X A T := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨a₀, rfl⟩ := Set.ncard_eq_one.mp hA; intro C χ
  refine Or.inl ⟨{x₀}, Set.singleton_subset_iff.mpr hx₀, singleton_areCongruent a₀ x₀, ?_⟩
  intro x hx y hy; simp only [Set.mem_singleton_iff] at hx hy; subst hx hy; rfl

/-- Any nonempty configuration canonically arrows a singleton rainbow target. -/
theorem canonicalArrow_of_rainbowTarget_ncard_eq_one {X : Set E} (hX : X.Nonempty)
    (A : Set F) {T : Set G} (hT : T.ncard = 1) : CanonicalArrow X A T := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨t₀, rfl⟩ := Set.ncard_eq_one.mp hT; intro C χ
  refine Or.inr ⟨{x₀}, Set.singleton_subset_iff.mpr hx₀, singleton_areCongruent t₀ x₀, ?_⟩
  intro x hx y hy _; simp only [Set.mem_singleton_iff] at hx hy; exact hx.trans hy.symm

/-- Every `1`-point configuration canonically arrows itself. -/
theorem canonicalArrow_self_of_ncard_eq_one {T : Set E} (hT : T.ncard = 1) :
    CanonicalArrow T T T := by
  obtain ⟨x₀, rfl⟩ := Set.ncard_eq_one.mp hT
  exact canonicalArrow_of_monoTarget_ncard_eq_one (Set.singleton_nonempty x₀)
    (Set.ncard_singleton x₀) {x₀}

end CanonicalArrow

section CanonicalRamseyProperty

/-- A configuration `S` has the canonical Ramsey property if `S` is finite and there exists an
ambient dimension `n₀` such that `\mathbb{E}^n \xrightarrow{r} (S; S)_{\mathrm{GR}}` holds for
every `r ≥ 1` and every `n ≥ n₀`. -/
def IsCanonicallyRamsey {E : Type*} [PseudoMetricSpace E] (S : Set E) : Prop :=
  S.Finite ∧ ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n → EuclideanGallaiRamsey n r S S

theorem isCanonicallyRamsey_def {E : Type*} [PseudoMetricSpace E] (S : Set E) :
    IsCanonicallyRamsey S =
      (S.Finite ∧ ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n → EuclideanGallaiRamsey n r S S) := rfl

@[simp, grind =]
theorem isCanonicallyRamsey_iff {E : Type*} [PseudoMetricSpace E] {S : Set E} :
    IsCanonicallyRamsey S ↔
      S.Finite ∧ ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n → EuclideanGallaiRamsey n r S S :=
  Iff.rfl

/-- Any finite configuration `W` in a real inner product space satisfying `CanonicalArrow W K₁ K₂`
embeds into `ℝ^{n₀}` so that `EuclideanGallaiRamsey n r K₁ K₂` holds for all `r ≥ 1` and
`n ≥ n₀`. -/
theorem exists_euclideanGallaiRamsey_of_canonicalArrow
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace F] [PseudoMetricSpace G] {W : Set E} {K₁ : Set F} {K₂ : Set G}
    (hW : W.Finite) (harrow : CanonicalArrow W K₁ K₂) :
    ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n → EuclideanGallaiRamsey n r K₁ K₂ := by
  obtain ⟨n₀, W₀, _, hcong₀⟩ := exists_congruent_subset_euclideanSpace hW
  refine ⟨n₀, fun r hr n hn ↦ ?_⟩
  have hcong_n : W₀.AreCongruent ((coordIncl hn) '' W₀) :=
    Set.AreCongruent.of_isometry (coordIncl hn).isometry (coordIncl hn).injective
  have harrow_univ : CanonicalArrow (Set.univ : Set (EuclideanSpace ℝ (Fin n))) K₁ K₂ :=
    (harrow.of_areCongruent_host (hcong₀.trans hcong_n)).mono_host (Set.subset_univ _)
  exact (gallaiRamseyArrow_univ_iff_euclideanGallaiRamsey hr).mp (harrow_univ.gallaiRamseyArrow r)

/-- Any configuration `S` admitting a finite witness `W` with `CanonicalArrow W S S` is canonically
Ramsey. -/
theorem IsCanonicallyRamsey.of_canonicalArrow
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace F]
    {W : Set E} {S : Set F} (hW : W.Finite) (harrow : CanonicalArrow W S S) :
    IsCanonicallyRamsey S := by
  refine ⟨?_, exists_euclideanGallaiRamsey_of_canonicalArrow hW harrow⟩
  obtain ⟨S', hsub, hcong⟩ : ∃ S' ⊆ W, S.AreCongruent S' :=
    (harrow.elim_coloring (fun _ : W ↦ ())).elim
      (fun ⟨S', hs, hc, _⟩ ↦ ⟨S', hs, hc⟩) (fun ⟨S', hs, hc, _⟩ ↦ ⟨S', hs, hc⟩)
  rw [Set.areCongruent_def] at hcong; obtain ⟨e, _⟩ := hcong
  have : Finite S' := (hW.subset hsub).to_subtype; have : Finite S := Finite.of_equiv S' e.symm
  exact Set.toFinite S

end CanonicalRamseyProperty
end Papers.arxiv_2607_11782
