module

/- Source paper attribution (adapted work):
   Adapted from: Sergey Korotov and Jérôme Michaud, "Largest-dihedral-angle bisection algorithm
   does not preserve mesh regularity for tetrahedral partitions", arXiv:2609.18788v1,
   https://arxiv.org/abs/2609.18788v1. Copyright (c) 2026 Sergey Korotov, Jérôme Michaud, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2609_18788.DihedralBisection

/-!
# Conforming Tetrahedral Partitions, Inductive LAB Refinements, and Apex-Coned Bisection Chains

This module develops the mesh-conformity, simplicial-complex, local refinement-tree, and
apex-coned boundary-bisection chain theory for largest-dihedral-angle bisection (LAB) of
nondegenerate Euclidean tetrahedra (`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`):

* **Ciarlet face-to-face conforming tetrahedral partitions** (`IsConformingTetraPartition`):
  domain covering, pairwise distinct closed simplices, face-to-face convex-hull intersections,
  pairwise disjoint open interiors (`IsConformingTetraPartition.disjoint_openSimplex`), sub-vertex
  convex-hull intersections (`convexHull_inter_convexHull_of_subset_vertexFinset`), canonical
  `Geometry.SimplicialComplex` realization (`IsConformingTetraPartition.toSimplicialComplex`) with
  space and facet recovery, and a concrete 3-tetrahedron hanging-node non-conformity benchmark
  (`exists_hangingNode_not_isConformingTetraPartition`).
* **Inductive $n$-cut LAB partitions** (`IsLABCutPartition`, `IsTieFreeLABCutPartition`):
  adaptive single-element LAB and tie-free LAB refinement sequences preserving the union of closed
  simplices.
* **Complete local LAB descendant levels** (`IsCompleteLABLevel`):
  depth-$n$ level-wise LAB descendant sets under arbitrary tie-breaking, nonemptiness, existence,
  and persistence up to vertex reindexing of any tie-free LAB branch together with face-angle and
  diameter transfer (`IsCompleteLABLevel.exists_reindex_of_tieFree_branch`).
* **Apex-coned boundary-bisection chain conformity** (`apexConeChainPartition`):
  for any chain of tetrahedra sharing a fixed apex edge $OP$ whose active base edge alternates
  between two boundary rays from $O$, exact closed-simplex intersections (shared face at lag $1$,
  shared edge at lag $2$, apex singleton $\{P\}$ at lag $\ge 3$), pairwise distinct closed
  simplices, exact cardinality $n + 1$, tie-free $n$-cut LAB realization, and full Ciarlet
  face-to-face conformity.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_18788`:

* `IsConformingTetraPartition`, `isConformingTetraPartition_singleton`,
  `IsConformingTetraPartition.disjoint_openSimplex`,
  `convexHull_inter_convexHull_of_subset_vertexFinset`,
  `IsConformingTetraPartition.toSimplicialComplex`,
  `IsConformingTetraPartition.toSimplicialComplex_space`,
  `IsConformingTetraPartition.vertexFinset_mem_facets`,
  `exists_hangingNode_not_isConformingTetraPartition`
* `IsLABCutPartition`, `IsTieFreeLABCutPartition`,
  `IsTieFreeLABCutPartition.isLABCutPartition`, `IsLABCutPartition.union_closedSimplex`
* `IsCompleteLABLevel`, `IsCompleteLABLevel.nonempty`, `exists_isCompleteLABLevel`,
  `IsCompleteLABLevel.exists_reindex_of_tieFree_branch`,
  `IsCompleteLABLevel.inf'_minFaceAngle_le_of_tieFree_branch`,
  `IsCompleteLABLevel.diam_closedSimplex_le_sup'_of_tieFree_branch`
* `apexConeChainPartition`, `apexConeChain_sibling_inter_branch_succ`,
  `apexConeChain_sibling_inter_branch_add_two`,
  `apexConeChain_sibling_inter_branch_of_add_two_lt`,
  `apexConeChain_sibling_inter_sibling_succ`,
  `apexConeChain_sibling_inter_sibling_add_two`,
  `apexConeChain_sibling_inter_sibling_of_add_two_lt`,
  `card_apexConeChainPartition`, `isTieFreeLABCutPartition_apexConeChainPartition`,
  `isConformingTetraPartition_apexConeChainPartition`

## Source correspondence

Corresponds to `Version-ArXiV-CP.tex` (`arXiv:2609.18788v1`):
* Section 1, final clause of Theorem 1.2: `IsConformingTetraPartition`,
  `IsLABCutPartition`, `IsTieFreeLABCutPartition`.
* Section 4, Theorem 4.1 and Equation (4.1):
  `apexConeChainPartition`, `card_apexConeChainPartition`,
  `isTieFreeLABCutPartition_apexConeChainPartition`,
  `isLABCutPartition_apexConeChainPartition`,
  `isConformingTetraPartition_apexConeChainPartition`.
* Section 4, Corollary 4.2: `IsCompleteLABLevel`,
  `exists_isCompleteLABLevel`, `IsCompleteLABLevel.exists_reindex_of_tieFree_branch`,
  `IsCompleteLABLevel.inf'_minFaceAngle_le_of_tieFree_branch`,
  `IsCompleteLABLevel.diam_closedSimplex_le_sup'_of_tieFree_branch`.
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Papers.arxiv_2609_18788

open Affine.Simplex

/-! ### 1. Conforming tetrahedral partitions and simplicial-complex bridge -/

section ConformingTetraPartition

/-- A finite family `𝒯` of nondegenerate Euclidean `3`-simplices in `ℝ³` is a Ciarlet face-to-face
conforming tetrahedral partition of `Ω ⊆ ℝ³` if the closed simplices of `𝒯` cover `Ω`, distinct
simplices in `𝒯` have distinct closed simplices, and every pairwise intersection of closed simplices
in `𝒯` equals the convex hull of the intersection of their vertex sets. -/
def IsConformingTetraPartition (Ω : Set ℝ³) (𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)) : Prop :=
  (⋃ s ∈ 𝒯, s.closedSimplex) = Ω ∧
  (∀ s₁ ∈ 𝒯, ∀ s₂ ∈ 𝒯, s₁ ≠ s₂ → s₁.closedSimplex ≠ s₂.closedSimplex) ∧
  (∀ s₁ ∈ 𝒯, ∀ s₂ ∈ 𝒯,
    s₁.closedSimplex ∩ s₂.closedSimplex =
      convexHull ℝ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³)))

/-- Definitional unfolding of `Papers.arxiv_2609_18788.IsConformingTetraPartition`. -/
theorem isConformingTetraPartition_def (Ω : Set ℝ³) (𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)) :
    IsConformingTetraPartition Ω 𝒯 =
      ((⋃ s ∈ 𝒯, s.closedSimplex) = Ω ∧
      (∀ s₁ ∈ 𝒯, ∀ s₂ ∈ 𝒯, s₁ ≠ s₂ → s₁.closedSimplex ≠ s₂.closedSimplex) ∧
      (∀ s₁ ∈ 𝒯, ∀ s₂ ∈ 𝒯,
        s₁.closedSimplex ∩ s₂.closedSimplex =
          convexHull ℝ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³)))) := rfl

@[simp, grind =] theorem isConformingTetraPartition_iff {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} :
    IsConformingTetraPartition Ω 𝒯 ↔
      (⋃ s ∈ 𝒯, s.closedSimplex) = Ω ∧
      (∀ s₁ ∈ 𝒯, ∀ s₂ ∈ 𝒯, s₁ ≠ s₂ → s₁.closedSimplex ≠ s₂.closedSimplex) ∧
      (∀ s₁ ∈ 𝒯, ∀ s₂ ∈ 𝒯,
        s₁.closedSimplex ∩ s₂.closedSimplex =
          convexHull ℝ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³))) := Iff.rfl

/-- The closed simplices of a conforming tetrahedral partition of `Ω` have union `Ω`. -/
theorem IsConformingTetraPartition.union_closedSimplex {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯) :
    (⋃ s ∈ 𝒯, s.closedSimplex) = Ω := h𝒯.1

/-- Distinct members of a conforming tetrahedral partition have distinct closed simplices. -/
theorem IsConformingTetraPartition.closedSimplex_ne_of_ne {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯)
    {s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} (hs₁ : s₁ ∈ 𝒯) (hs₂ : s₂ ∈ 𝒯) (hne : s₁ ≠ s₂) :
    s₁.closedSimplex ≠ s₂.closedSimplex := h𝒯.2.1 s₁ hs₁ s₂ hs₂ hne

/-- Distinct members of a conforming tetrahedral partition have distinct vertex finite sets. -/
theorem IsConformingTetraPartition.vertexFinset_ne_of_ne {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯)
    {s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} (hs₁ : s₁ ∈ 𝒯) (hs₂ : s₂ ∈ 𝒯) (hne : s₁ ≠ s₂) :
    vertexFinset s₁ ≠ vertexFinset s₂ := fun heq ↦
  h𝒯.closedSimplex_ne_of_ne hs₁ hs₂ hne (closedSimplex_eq_iff_vertexFinset_eq.mpr heq)

/-- In a conforming tetrahedral partition, the intersection of any two closed simplices equals the
convex hull of their shared vertices. -/
theorem IsConformingTetraPartition.inter_closedSimplex {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯)
    {s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} (hs₁ : s₁ ∈ 𝒯) (hs₂ : s₂ ∈ 𝒯) :
    s₁.closedSimplex ∩ s₂.closedSimplex =
      convexHull ℝ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³)) :=
  h𝒯.2.2 s₁ hs₁ s₂ hs₂

/-- Every singleton `{s₀}` forms a conforming tetrahedral partition of `s₀.closedSimplex`. -/
theorem isConformingTetraPartition_singleton (s₀ : Affine.Simplex ℝ ℝ³ 3) :
    IsConformingTetraPartition s₀.closedSimplex {s₀} := by
  refine ⟨by simp, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  · simp only [Finset.mem_singleton] at hs₁ hs₂; exact (hne (hs₁.trans hs₂.symm)).elim
  · simp only [Finset.mem_singleton] at hs₁ hs₂
    rw [hs₁, hs₂, Set.inter_self, Set.inter_self, closedSimplex_eq_convexHull_vertexFinset s₀]

private lemma inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_ne
    (s : Affine.Simplex ℝ ℝ³ 3) {m j : Fin 4} (hjm : j ≠ m) :
    ⟪s.outwardUnitNormal m, s.points j - s.altitudeFoot m⟫ = 0 :=
  vsub_eq_sub (s.points j) (s.altitudeFoot m) ▸ Submodule.inner_left_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction (s.points_mem_affineSpan_faceOpposite.mpr hjm)
      (s.altitudeFoot_mem_affineSpan_faceOpposite m))
    (s.outwardUnitNormal_mem_faceOpposite_orthogonal m)

private lemma inner_outwardUnitNormal_self_sub_altitudeFoot_eq_neg_height
    (s : Affine.Simplex ℝ ℝ³ 3) (m : Fin 4) :
    ⟪s.outwardUnitNormal m, s.points m - s.altitudeFoot m⟫ = -s.height m := by
  let j : Fin 4 := if m = 0 then 1 else 0
  have hjm : j ≠ m := by
    dsimp [j]; split_ifs with hm0; exacts [hm0 ▸ by decide, Ne.symm hm0]
  have hdiff : s.points m - s.altitudeFoot m =
      (s.points j - s.altitudeFoot m) - (s.points j - s.points m) := by abel
  rw [hdiff, inner_sub_right, inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_ne s hjm,
    s.inner_outwardUnitNormal_sub_vertex hjm, zero_sub]

private lemma sub_combo_of_add_eq_one (x y a : ℝ³) {t₁ t₂ : ℝ} (hts : t₁ + t₂ = 1) :
    (t₁ • x + t₂ • y) - a = t₁ • (x - a) + t₂ • (y - a) :=
  calc (t₁ • x + t₂ • y) - a = (t₁ • x + t₂ • y) - (t₁ + t₂) • a := by rw [hts, one_smul]
    _ = t₁ • (x - a) + t₂ • (y - a) := by rw [add_smul, smul_sub, smul_sub]; abel

private lemma convex_inner_sub_eq_zero (u a : ℝ³) : Convex ℝ {z : ℝ³ | ⟪u, z - a⟫ = 0} := by
  intro x hx y hy t₁ t₂ _ _ hts; simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [sub_combo_of_add_eq_one x y a hts, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hx, hy]; ring

private lemma convex_inner_sub_nonpos (u a : ℝ³) : Convex ℝ {z : ℝ³ | ⟪u, z - a⟫ ≤ 0} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hts; simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [sub_combo_of_add_eq_one x y a hts, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]; nlinarith

/-- Distinct simplices in a conforming tetrahedral partition have disjoint open interiors. -/
theorem IsConformingTetraPartition.disjoint_openSimplex {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯)
    {s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} (hs₁ : s₁ ∈ 𝒯) (hs₂ : s₂ ∈ 𝒯) (hne : s₁ ≠ s₂) :
    Disjoint s₁.openSimplex s₂.openSimplex := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hvf_ne := h𝒯.vertexFinset_ne_of_ne hs₁ hs₂ hne
  obtain ⟨m, hm⟩ : ∃ m : Fin 4, s₁.points m ∉ vertexFinset s₂ := by
    by_contra! hall
    refine hvf_ne (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp))
    obtain ⟨j, rfl⟩ := (mem_vertexFinset s₁).mp hy; exact hall j
  have hx_inter : x ∈ convexHull ℝ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³)) :=
    h𝒯.inter_closedSimplex hs₁ hs₂ ▸
      ⟨s₁.openSimplex_subset_closedSimplex hx₁, s₂.openSimplex_subset_closedSimplex hx₂⟩
  have hx_zero : ⟪s₁.outwardUnitNormal m, x - s₁.altitudeFoot m⟫ = 0 := by
    refine convexHull_min ?_ (convex_inner_sub_eq_zero _ _) hx_inter
    rintro y ⟨hy₁, hy₂⟩
    obtain ⟨j, rfl⟩ := (mem_vertexFinset s₁).mp (Finset.mem_coe.mp hy₁)
    exact inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_ne s₁ fun h ↦
      hm (h ▸ Finset.mem_coe.mp hy₂)
  have hall_nonpos : ∀ z ∈ s₁.closedSimplex,
      ⟪s₁.outwardUnitNormal m, z - s₁.altitudeFoot m⟫ ≤ 0 := fun z hz ↦ by
    rw [s₁.closedSimplex_def] at hz
    refine convexHull_min ?_ (convex_inner_sub_nonpos _ _) hz
    rintro _ ⟨j, rfl⟩
    by_cases hjm : j = m
    · subst hjm; simp only [Set.mem_ofPred_eq,
        inner_outwardUnitNormal_self_sub_altitudeFoot_eq_neg_height s₁ j]
      linarith [s₁.height_pos j]
    · simp [inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_ne s₁ hjm]
  rw [s₁.openSimplex_def, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₁
  obtain ⟨r, hr, hball⟩ := hx₁
  have hε : 0 < r / 2 := half_pos hr
  let z : ℝ³ := x + (r / 2) • s₁.outwardUnitNormal m
  have hz_le := hall_nonpos z <| hball (by
    rw [Metric.mem_ball, dist_eq_norm,
      show z - x = (r / 2) • s₁.outwardUnitNormal m by dsimp [z]; abel,
      norm_smul, Real.norm_of_nonneg hε.le, s₁.norm_outwardUnitNormal m, mul_one]
    exact half_lt_self hr)
  have hz_pos : ⟪s₁.outwardUnitNormal m, z - s₁.altitudeFoot m⟫ = r / 2 := by
    rw [show z - s₁.altitudeFoot m = (x - s₁.altitudeFoot m) + (r / 2) • s₁.outwardUnitNormal m by
        dsimp [z]; abel,
      inner_add_right, hx_zero, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq,
      s₁.norm_outwardUnitNormal m, one_pow, mul_one]
  linarith

/-- For any real `n`-simplex `s` and any subsets `U₁, U₂` of `vertexFinset s`, the intersection of
`convexHull ℝ U₁` and `convexHull ℝ U₂` equals `convexHull ℝ (U₁ ∩ U₂)`. -/
theorem convexHull_inter_convexHull_of_subset_vertexFinset {E : Type*} [AddCommGroup E]
    [Module ℝ E] {n : ℕ} (s : Affine.Simplex ℝ E n) {U₁ U₂ : Set E}
    (hU₁ : U₁ ⊆ (vertexFinset s : Set E)) (hU₂ : U₂ ⊆ (vertexFinset s : Set E)) :
    convexHull ℝ U₁ ∩ convexHull ℝ U₂ = convexHull ℝ (U₁ ∩ U₂) := by
  classical
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  have hcoords : ∀ {U : Set E}, U ⊆ (vertexFinset s : Set E) →
      convexHull ℝ U ⊆ {z : E | ∃ α : Fin (n + 1) → ℝ, (∀ i, 0 ≤ α i) ∧
        (∀ i, α i ≠ 0 → s.points i ∈ U) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • s.points i = z} := by
    intro U hU
    refine convexHull_min (fun y hy ↦ ?_) (fun x ⟨α₁, hα₁0, hα₁U, hα₁1, hx⟩
        y ⟨α₂, hα₂0, hα₂U, hα₂1, hy⟩ t₁ t₂ ht₁ ht₂ hts ↦ ?_)
    · obtain ⟨i₀, rfl⟩ := (mem_vertexFinset s).mp (Finset.mem_coe.mp (hU hy))
      refine ⟨fun i ↦ if i = i₀ then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> norm_num,
        fun i hi ↦ ?_, by simp, by simp⟩
      by_cases hii₀ : i = i₀ <;> [exact hii₀ ▸ hy; simp [hii₀] at hi]
    · refine ⟨fun i ↦ t₁ * α₁ i + t₂ * α₂ i,
        fun i ↦ add_nonneg (mul_nonneg ht₁ (hα₁0 i)) (mul_nonneg ht₂ (hα₂0 i)),
        fun i hne ↦ ?_,
        by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hα₁1, hα₂1, mul_one, hts],
        by simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hx, hy]⟩
      by_cases h1 : α₁ i = 0
      · exact hα₂U i fun h2 ↦ hne (by dsimp only; rw [h1, h2]; ring)
      · exact hα₁U i h1
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨α₁, hα₁0, hα₁U, hα₁1, hx₁_eq⟩ := hcoords hU₁ hx₁
  obtain ⟨α₂, -, hα₂U, hα₂1, hx₂_eq⟩ := hcoords hU₂ hx₂
  have hα_eq : α₁ = α₂ := s.barycentric_coords_injective hα₁1 hα₂1 (hx₁_eq.trans hx₂_eq.symm)
  let K : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ α₁ i ≠ 0
  have hsumK : ∑ i ∈ K, α₁ i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simpa [K] using hi).trans hα₁1
  have hxK : ∑ i ∈ K, α₁ i • s.points i = x :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
      rw [show α₁ i = 0 by simpa [K] using hi, zero_smul]).trans hx₁_eq
  rw [← hxK]
  exact (convex_convexHull ℝ (U₁ ∩ U₂)).sum_mem (fun i _ ↦ hα₁0 i) hsumK fun i hi ↦
    subset_convexHull ℝ _ ⟨hα₁U i (Finset.mem_filter.mp hi).2,
      hα₂U i (hα_eq ▸ (Finset.mem_filter.mp hi).2)⟩

/-- Canonical geometric `SimplicialComplex` associated to a conforming tetrahedral partition `𝒯`
of `Ω ⊆ ℝ³`, whose faces are all nonempty vertex subsets of simplices in `𝒯`. -/
noncomputable def IsConformingTetraPartition.toSimplicialComplex {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯) :
    Geometry.SimplicialComplex ℝ ℝ³ where
  faces := {σ : Finset ℝ³ | σ.Nonempty ∧ ∃ s ∈ 𝒯, σ ⊆ vertexFinset s}
  isRelLowerSet_faces := fun {_} ⟨hσ, s, hs, hsub⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, s, hs, hτσ.trans hsub⟩⟩
  indep := fun {σ} ⟨_, s, _, hsub⟩ ↦ by
    choose g hg using fun x : σ ↦ (mem_vertexFinset s).mp (hsub x.2)
    have hg_inj : Function.Injective g := fun x₁ x₂ hgx ↦
      Subtype.ext ((hg x₁).symm.trans ((congrArg s.points hgx).trans (hg x₂)))
    rw [show ((↑) : σ → ℝ³) = s.points ∘ g from funext fun x ↦ (hg x).symm]
    exact s.independent.comp_embedding ⟨g, hg_inj⟩
  inter_subset_convexHull := fun {σ₁ σ₂} ⟨_, s₁, hs₁, hsub₁⟩ ⟨_, s₂, hs₂, hsub₂⟩ x ⟨hx₁, hx₂⟩ ↦ by
    have hsub₁_coe : (σ₁ : Set ℝ³) ⊆ (vertexFinset s₁ : Set ℝ³) := Finset.coe_subset.mpr hsub₁
    have hsub₂_coe : (σ₂ : Set ℝ³) ⊆ (vertexFinset s₂ : Set ℝ³) := Finset.coe_subset.mpr hsub₂
    have hx_s₁s₂ : x ∈
        convexHull ℝ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³)) :=
      h𝒯.inter_closedSimplex hs₁ hs₂ ▸
        ⟨closedSimplex_eq_convexHull_vertexFinset s₁ ▸ convexHull_mono hsub₁_coe hx₁,
          closedSimplex_eq_convexHull_vertexFinset s₂ ▸ convexHull_mono hsub₂_coe hx₂⟩
    have hx_step₁ : x ∈ convexHull ℝ
        ((σ₁ : Set ℝ³) ∩ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³))) :=
      convexHull_inter_convexHull_of_subset_vertexFinset s₁ hsub₁_coe Set.inter_subset_left ▸
        ⟨hx₁, hx_s₁s₂⟩
    have hx_step₂ : x ∈ convexHull ℝ
        (((σ₁ : Set ℝ³) ∩ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³))) ∩
          (σ₂ : Set ℝ³)) :=
      convexHull_inter_convexHull_of_subset_vertexFinset s₂
        (Set.inter_subset_right.trans Set.inter_subset_right) hsub₂_coe ▸ ⟨hx_step₁, hx₂⟩
    exact convexHull_mono (Set.inter_subset_inter_left _ Set.inter_subset_left) hx_step₂

/-- Definitional face set of `IsConformingTetraPartition.toSimplicialComplex`. -/
theorem IsConformingTetraPartition.toSimplicialComplex_faces {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯) :
    h𝒯.toSimplicialComplex.faces =
      {σ : Finset ℝ³ | σ.Nonempty ∧ ∃ s ∈ 𝒯, σ ⊆ vertexFinset s} := rfl

@[simp, grind =] theorem IsConformingTetraPartition.mem_toSimplicialComplex_faces {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯) {σ : Finset ℝ³} :
    σ ∈ h𝒯.toSimplicialComplex.faces ↔ σ.Nonempty ∧ ∃ s ∈ 𝒯, σ ⊆ vertexFinset s := Iff.rfl

/-- The underlying geometric space of `h𝒯.toSimplicialComplex` equals `Ω`. -/
theorem IsConformingTetraPartition.toSimplicialComplex_space {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯) :
    h𝒯.toSimplicialComplex.space = Ω := by
  ext x; rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨fun ⟨σ, hσ, hx⟩ ↦ ?_, fun hxΩ ↦ ?_⟩
  · obtain ⟨_, s, hs, hsub⟩ := (h𝒯.mem_toSimplicialComplex_faces).mp hσ
    rw [← h𝒯.union_closedSimplex]
    exact Set.mem_iUnion₂.mpr ⟨s, hs, closedSimplex_eq_convexHull_vertexFinset s ▸
      convexHull_mono (Finset.coe_subset.mpr hsub) hx⟩
  · obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp (h𝒯.union_closedSimplex.symm ▸ hxΩ)
    exact ⟨vertexFinset s, (h𝒯.mem_toSimplicialComplex_faces).mpr
      ⟨⟨s.points 0, point_mem_vertexFinset s 0⟩, s, hs, Finset.Subset.refl _⟩,
      closedSimplex_eq_convexHull_vertexFinset s ▸ hx⟩

/-- For every tetrahedron `s ∈ 𝒯`, its vertex set `vertexFinset s` is a facet of
`h𝒯.toSimplicialComplex`. -/
theorem IsConformingTetraPartition.vertexFinset_mem_facets {Ω : Set ℝ³}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h𝒯 : IsConformingTetraPartition Ω 𝒯)
    {s : Affine.Simplex ℝ ℝ³ 3} (hs : s ∈ 𝒯) :
    vertexFinset s ∈ h𝒯.toSimplicialComplex.facets := by
  rw [Geometry.SimplicialComplex.mem_facets]
  refine ⟨(h𝒯.mem_toSimplicialComplex_faces).mpr
    ⟨⟨s.points 0, point_mem_vertexFinset s 0⟩, s, hs, Finset.Subset.refl _⟩, fun t ht hst ↦ ?_⟩
  obtain ⟨_, s', _, hts'⟩ := (h𝒯.mem_toSimplicialComplex_faces).mp ht
  exact Finset.eq_of_subset_of_card_le hst
    ((Finset.card_le_card hts').trans_eq (by rw [card_vertexFinset s', card_vertexFinset s]))

private lemma convexHull_inter_eq_of_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V₁ V₂ W : Set E} (hW₁ : W ⊆ V₁) (hW₂ : W ⊆ V₂)
    (hinter : convexHull ℝ V₁ ∩ convexHull ℝ V₂ = convexHull ℝ W) :
    convexHull ℝ V₁ ∩ convexHull ℝ V₂ = convexHull ℝ (V₁ ∩ V₂) :=
  Set.Subset.antisymm (hinter.subset.trans (convexHull_mono (Set.subset_inter hW₁ hW₂)))
    (Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right))

private lemma disjoint_openSimplex_replaceVertex_pair (s : Affine.Simplex ℝ ℝ³ 3)
    {i j k l : Fin 4} (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {p : ℝ³}
    (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    let hkl : k ≠ l := (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
    Disjoint (replaceVertex s l p hkl hp).openSimplex
      (replaceVertex s k p hkl.symm
        (openSegment_symm ℝ (s.points k) (s.points l) ▸ hp)).openSimplex := by
  classical
  intro hkl
  set s₁ := replaceVertex s l p hkl hp
  let hp' := openSegment_symm ℝ (s.points k) (s.points l) ▸ hp
  set s₂ := replaceVertex s k p hkl.symm hp'
  obtain ⟨_, hik, _, hjk, _, _⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  have huniv' : ({i, j, l, k} : Finset (Fin 4)) = Finset.univ := by
    rw [← huniv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hV₁ : (vertexFinset s₁ : Set ℝ³) = {s.points i, s.points j, s.points k, p} :=
    coe_vertexFinset_replaceVertex s huniv hkl hp
  have hV₂ : (vertexFinset s₂ : Set ℝ³) = {s.points i, s.points j, p, s.points l} := by
    rw [coe_vertexFinset_replaceVertex s huniv' hkl.symm hp']
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hcs_ne : s₁.closedSimplex ≠ s₂.closedSimplex := fun heq ↦ by
    have hk_mem : s.points k ∈ (vertexFinset s₂ : Set ℝ³) := by
      rw [← closedSimplex_eq_iff_vertexFinset_eq.mp heq, hV₁]; simp
    rw [hV₂] at hk_mem
    rcases hk_mem with hki | hkj | hkp | hkl_eq
    · exact hik (s.independent.injective hki).symm
    · exact hjk (s.independent.injective hkj).symm
    · exact hkl (s.independent.injective (left_mem_openSegment_iff.mp (hkp.symm ▸ hp)))
    · exact hkl (s.independent.injective hkl_eq)
  have hinter : s₁.closedSimplex ∩ s₂.closedSimplex =
      convexHull ℝ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³)) := by
    rw [closedSimplex_eq_convexHull_vertexFinset s₁, closedSimplex_eq_convexHull_vertexFinset s₂]
    refine convexHull_inter_eq_of_subset (W := {s.points i, s.points j, p})
      (by rw [hV₁]; intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
      (by rw [hV₂]; intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
      ?_
    rw [hV₁, hV₂]; exact convexHull_subtetrahedra_inter s huniv hp
  have hunion : s₁.closedSimplex ∪ s₂.closedSimplex = s.closedSimplex :=
    replaceVertex_closedSimplex_union s hkl hp
  have hconf : IsConformingTetraPartition s.closedSimplex ({s₁, s₂} : Finset _) := by
    refine ⟨?_, fun a ha b hb hab ↦ ?_, fun a ha b hb ↦ ?_⟩
    · rw [← hunion]
      ext x; simp only [Set.mem_iUnion₂, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
      exact ⟨by rintro ⟨t, rfl | rfl, hx⟩; exacts [Or.inl hx, Or.inr hx],
        by rintro (hx | hx); exacts [⟨s₁, Or.inl rfl, hx⟩, ⟨s₂, Or.inr rfl, hx⟩]⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact (hab rfl).elim | exact hcs_ne | exact hcs_ne.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rw [Set.inter_self, Set.inter_self, closedSimplex_eq_convexHull_vertexFinset s₁]
      · exact hinter
      · rw [Set.inter_comm, hinter, Set.inter_comm (vertexFinset s₁ : Set ℝ³)]
      · rw [Set.inter_self, Set.inter_self, closedSimplex_eq_convexHull_vertexFinset s₂]
  exact hconf.disjoint_openSimplex (Finset.mem_insert_self s₁ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂))
    fun h ↦ hcs_ne (congrArg closedSimplex h)

private lemma pairwise_triple_finset {α : Type*} [DecidableEq α] {x y z : α} {R : α → α → Prop}
    (hsymm : ∀ ⦃a b⦄, R a b → R b a) (hxy : R x y) (hxz : R x z) (hyz : R y z) :
    ∀ a ∈ ({x, y, z} : Finset α), ∀ b ∈ ({x, y, z} : Finset α), a ≠ b → R a b := by
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact hxy
  · exact hxz
  · exact hsymm hxy
  · exact (hab rfl).elim
  · exact hyz
  · exact hsymm hxz
  · exact hsymm hyz
  · exact (hab rfl).elim

private lemma hangingNode_subdivision_of_simplex (s₀ : Affine.Simplex ℝ ℝ³ 3) :
    ∃ 𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3),
      𝒯.card = 3 ∧
      (⋃ s ∈ 𝒯, s.closedSimplex) = s₀.closedSimplex ∧
      (∀ s₁ ∈ 𝒯, ∀ s₂ ∈ 𝒯, s₁ ≠ s₂ → s₁.closedSimplex ≠ s₂.closedSimplex) ∧
      (𝒯 : Set (Affine.Simplex ℝ ℝ³ 3)).PairwiseDisjoint openSimplex ∧
      ¬ IsConformingTetraPartition s₀.closedSimplex 𝒯 := by
  classical
  set m : ℝ³ := AffineMap.lineMap (s₀.points 2) (s₀.points 3) (1 / 2 : ℝ) with hm_def
  have hm : m ∈ openSegment ℝ (s₀.points 2) (s₀.points 3) :=
    lineMap_mem_openSegment (𝕜 := ℝ) _ _ ⟨by norm_num, by norm_num⟩
  have hm_symm : m ∈ openSegment ℝ (s₀.points 3) (s₀.points 2) :=
    openSegment_symm ℝ (s₀.points 2) (s₀.points 3) ▸ hm
  set s₁ := replaceVertex s₀ 3 m (by decide : (2 : Fin 4) ≠ 3) hm with hs₁_def
  set s₂ := replaceVertex s₀ 2 m (by decide : (3 : Fin 4) ≠ 2) hm_symm with hs₂_def
  set m' : ℝ³ := AffineMap.lineMap (s₁.points 0) (s₁.points 1) (1 / 2 : ℝ) with hm'_def
  have hm' : m' ∈ openSegment ℝ (s₁.points 0) (s₁.points 1) :=
    lineMap_mem_openSegment (𝕜 := ℝ) _ _ ⟨by norm_num, by norm_num⟩
  have hm'_symm : m' ∈ openSegment ℝ (s₁.points 1) (s₁.points 0) :=
    openSegment_symm ℝ (s₁.points 0) (s₁.points 1) ▸ hm'
  set s₁₁ := replaceVertex s₁ 1 m' (by decide : (0 : Fin 4) ≠ 1) hm' with hs₁₁_def
  set s₁₂ := replaceVertex s₁ 0 m' (by decide : (1 : Fin 4) ≠ 0) hm'_symm
  have hunion₁ : s₁.closedSimplex ∪ s₂.closedSimplex = s₀.closedSimplex :=
    replaceVertex_closedSimplex_union s₀ (by decide : (2 : Fin 4) ≠ 3) hm
  have hunion₁₁ : s₁₁.closedSimplex ∪ s₁₂.closedSimplex = s₁.closedSimplex :=
    replaceVertex_closedSimplex_union s₁ (by decide : (0 : Fin 4) ≠ 1) hm'
  have hdisj₁₂ : Disjoint s₁.openSimplex s₂.openSimplex :=
    disjoint_openSimplex_replaceVertex_pair s₀ (i := 0) (j := 1) (by decide) hm
  have hdisj₁₁₁₂ : Disjoint s₁₁.openSimplex s₁₂.openSimplex :=
    disjoint_openSimplex_replaceVertex_pair s₁ (i := 2) (j := 3) (by decide) hm'
  have hdisj₁₁₂ : Disjoint s₁₁.openSimplex s₂.openSimplex :=
    hdisj₁₂.mono_left (interior_mono (Set.subset_union_left.trans_eq hunion₁₁))
  have hdisj₁₂₂ : Disjoint s₁₂.openSimplex s₂.openSimplex :=
    hdisj₁₂.mono_left (interior_mono (Set.subset_union_right.trans_eq hunion₁₁))
  have hcs_ne : ∀ {a b : Affine.Simplex ℝ ℝ³ 3},
      Disjoint a.openSimplex b.openSimplex → a.closedSimplex ≠ b.closedSimplex :=
    fun {a b} hd heq ↦ by
      obtain ⟨x, hx⟩ := a.openSimplex_nonempty
      exact Set.disjoint_left.mp hd hx (by rwa [b.openSimplex_def, ← heq, ← a.openSimplex_def])
  have hne₁₁₁₂ : s₁₁ ≠ s₁₂ := fun h ↦ hcs_ne hdisj₁₁₁₂ (congrArg closedSimplex h)
  have hne₁₁₂ : s₁₁ ≠ s₂ := fun h ↦ hcs_ne hdisj₁₁₂ (congrArg closedSimplex h)
  have hne₁₂₂ : s₁₂ ≠ s₂ := fun h ↦ hcs_ne hdisj₁₂₂ (congrArg closedSimplex h)
  refine ⟨{s₁₁, s₁₂, s₂}, ?_, ?_,
    pairwise_triple_finset (fun _ _ h ↦ h.symm) (hcs_ne hdisj₁₁₁₂) (hcs_ne hdisj₁₁₂)
      (hcs_ne hdisj₁₂₂),
    fun a ha b hb hab ↦ pairwise_triple_finset
      (R := fun u v : Affine.Simplex ℝ ℝ³ 3 ↦ Disjoint u.openSimplex v.openSimplex)
      (fun _ _ h ↦ h.symm) hdisj₁₁₁₂ hdisj₁₁₂ hdisj₁₂₂ a (Finset.mem_coe.mp ha)
      b (Finset.mem_coe.mp hb) hab, ?_⟩
  · rw [Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne₁₂₂), Finset.card_singleton]
  · rw [← hunion₁, ← hunion₁₁]
    ext x; simp only [Set.mem_iUnion₂, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
    exact ⟨by rintro ⟨t, rfl | rfl | rfl, hx⟩; exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx),
        Or.inr hx],
      by rintro ((hx | hx) | hx); exacts [⟨s₁₁, Or.inl rfl, hx⟩, ⟨s₁₂, Or.inr (Or.inl rfl), hx⟩,
        ⟨s₂, Or.inr (Or.inr rfl), hx⟩]⟩
  · intro hconf
    have hm_eq : m = (1 / 2 : ℝ) • s₀.points 2 + (1 / 2 : ℝ) • s₀.points 3 := by
      rw [hm_def, AffineMap.lineMap_apply_module]; norm_num
    have hs₁0 : s₁.points 0 = s₀.points 0 := by rw [hs₁_def]; simp
    have hs₁1 : s₁.points 1 = s₀.points 1 := by rw [hs₁_def]; simp
    have hm'_eq : m' = (1 / 2 : ℝ) • s₀.points 0 + (1 / 2 : ℝ) • s₀.points 1 := by
      rw [hm'_def, AffineMap.lineMap_apply_module, hs₁0, hs₁1]; norm_num
    have hm'_mem_s₁₁ : m' ∈ s₁₁.closedSimplex :=
      (show s₁₁.points 1 = m' by rw [hs₁₁_def]; simp) ▸ s₁₁.point_mem_closedSimplex 1
    have hm'_mem_s₂ : m' ∈ s₂.closedSimplex := by
      have hs₂0 : s₂.points 0 = s₀.points 0 := by rw [hs₂_def]; simp
      have hs₂1 : s₂.points 1 = s₀.points 1 := by rw [hs₂_def]; simp
      have h := s₂.convex_closedSimplex (hs₂0 ▸ s₂.point_mem_closedSimplex 0)
        (hs₂1 ▸ s₂.point_mem_closedSimplex 1) (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
      rwa [← hm'_eq] at h
    have hm'_hull : m' ∈
        convexHull ℝ ((vertexFinset s₁₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³)) := by
      rw [← hconf.inter_closedSimplex (Finset.mem_insert_self s₁₁ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)))]
      exact ⟨hm'_mem_s₁₁, hm'_mem_s₂⟩
    have hV₁₁ : (vertexFinset s₁₁ : Set ℝ³) = {s₀.points 0, m', s₀.points 2, m} := by
      rw [hs₁₁_def, coe_vertexFinset_replaceVertex s₁ (i := 2) (j := 3) (k := 0) (l := 1)
        (by decide) (by decide) hm', hs₁0, show s₁.points 2 = s₀.points 2 by rw [hs₁_def]; simp,
        show s₁.points 3 = m by rw [hs₁_def]; simp]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hV₂ : (vertexFinset s₂ : Set ℝ³) = {s₀.points 0, s₀.points 1, m, s₀.points 3} := by
      rw [hs₂_def, coe_vertexFinset_replaceVertex s₀ (i := 0) (j := 1) (k := 3) (l := 2)
        (by decide) (by decide) hm_symm]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hm'_bary : ∀ β : Fin 4 → ℝ, ∑ i, β i = 1 → ∑ i, β i • s₀.points i = m' →
        β 0 = 1 / 2 ∧ β 1 = 1 / 2 := fun β hβ hsum ↦ by
      have heq := s₀.barycentric_coords_injective hβ
        (show ∑ i : Fin 4, (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) i = 1 by
          rw [Fin.sum_univ_four]; norm_num)
        (hsum.trans (by rw [Fin.sum_univ_four, hm'_eq]; simp))
      exact ⟨congrFun heq 0, congrFun heq 1⟩
    have hp₂_not : s₀.points 2 ∉ (vertexFinset s₂ : Set ℝ³) := by
      rw [hV₂]; rintro (h | h | h | h)
      · exact (by decide : (2 : Fin 4) ≠ 0) (s₀.independent.injective h)
      · exact (by decide : (2 : Fin 4) ≠ 1) (s₀.independent.injective h)
      · exact (by decide : (2 : Fin 4) ≠ 3)
          (s₀.independent.injective (left_mem_openSegment_iff.mp (h.symm ▸ hm)))
      · exact (by decide : (2 : Fin 4) ≠ 3) (s₀.independent.injective h)
    have hm'_not : m' ∉ (vertexFinset s₂ : Set ℝ³) := by
      rw [hV₂]; rintro (h | h | h | h)
      · have ⟨_, h1⟩ := hm'_bary ![1, 0, 0, 0] (by rw [Fin.sum_univ_four]; norm_num)
          (by rw [Fin.sum_univ_four]; simpa using h.symm)
        norm_num at h1
      · have ⟨h0, _⟩ := hm'_bary ![0, 1, 0, 0] (by rw [Fin.sum_univ_four]; norm_num)
          (by rw [Fin.sum_univ_four]; simpa using h.symm)
        norm_num at h0
      · have ⟨h0, _⟩ := hm'_bary ![0, 0, 1 / 2, 1 / 2] (by rw [Fin.sum_univ_four]; norm_num)
          (by rw [Fin.sum_univ_four, h, hm_eq]; simp)
        norm_num at h0
      · have ⟨h0, _⟩ := hm'_bary ![0, 0, 0, 1] (by rw [Fin.sum_univ_four]; norm_num)
          (by rw [Fin.sum_univ_four]; simpa using h.symm)
        norm_num at h0
    have hinter_sub : (vertexFinset s₁₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³) ⊆
        {s₀.points 0, m} := fun x ⟨hx₁₁, hx₂⟩ ↦ by
      rw [hV₁₁] at hx₁₁
      rcases hx₁₁ with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hm'_not hx₂).elim
      · exact (hp₂_not hx₂).elim
      · exact Or.inr rfl
    have hm'_seg : m' ∈ segment ℝ (s₀.points 0) m := by
      rw [← convexHull_pair]; exact convexHull_mono hinter_sub hm'_hull
    obtain ⟨a, b, _, _, hab, hm'_ab⟩ := hm'_seg
    have ⟨_, h1⟩ := hm'_bary ![a, 0, b / 2, b / 2]
      (by rw [Fin.sum_univ_four]; change a + 0 + b / 2 + b / 2 = 1; linarith)
      (by rw [Fin.sum_univ_four]
          change a • s₀.points 0 + (0 : ℝ) • s₀.points 1 + (b / 2) • s₀.points 2 +
            (b / 2) • s₀.points 3 = m'
          rw [zero_smul, add_zero, ← hm'_ab, hm_eq, smul_add, smul_smul, smul_smul,
            show b * (1 / 2 : ℝ) = b / 2 by ring]; abel)
    norm_num at h1

/-- Existence of a concrete 3-tetrahedron hanging-node subdivision of a nondegenerate tetrahedron
(`stdEuclideanSimplex 3`) whose closed simplices cover `s₀.closedSimplex` with pairwise distinct
closed simplices and pairwise disjoint open interiors, yet failing Ciarlet conformity. -/
theorem exists_hangingNode_not_isConformingTetraPartition :
    ∃ (s₀ : Affine.Simplex ℝ ℝ³ 3) (𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)),
      𝒯.card = 3 ∧
      (⋃ s ∈ 𝒯, s.closedSimplex) = s₀.closedSimplex ∧
      (∀ s₁ ∈ 𝒯, ∀ s₂ ∈ 𝒯, s₁ ≠ s₂ → s₁.closedSimplex ≠ s₂.closedSimplex) ∧
      (𝒯 : Set (Affine.Simplex ℝ ℝ³ 3)).PairwiseDisjoint openSimplex ∧
      ¬ IsConformingTetraPartition s₀.closedSimplex 𝒯 :=
  ⟨stdEuclideanSimplex 3, hangingNode_subdivision_of_simplex (stdEuclideanSimplex 3)⟩

end ConformingTetraPartition

/-! ### 2. Inductive $n$-cut LAB partitions -/

section LABCutPartition

/-- Inductive relation stating that `𝒯` is a tetrahedral family obtained from `s₀` by `n`
successive single-element largest-dihedral-angle bisection (LAB) cuts. -/
inductive IsLABCutPartition (s₀ : Affine.Simplex ℝ ℝ³ 3) :
    ℕ → Finset (Affine.Simplex ℝ ℝ³ 3) → Prop
  /-- Zero cuts produce the initial singleton `{s₀}`. -/
  | zero : IsLABCutPartition s₀ 0 {s₀}
  /-- One adaptive LAB step replaces a single simplex `s ∈ 𝒯` by a LAB child pair `(s₁, s₂)`. -/
  | step {n : ℕ} {𝒯 𝒯' : Finset (Affine.Simplex ℝ ℝ³ 3)}
      {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} :
      IsLABCutPartition s₀ n 𝒯 →
      s ∈ 𝒯 →
      IsLABBisection s s₁ s₂ →
      (∀ t, t ∈ 𝒯' ↔ (t ∈ 𝒯 ∧ t ≠ s) ∨ t = s₁ ∨ t = s₂) →
      IsLABCutPartition s₀ (n + 1) 𝒯'

/-- Inductive relation stating that `𝒯` is a tetrahedral family obtained from `s₀` by `n`
successive single-element tie-free LAB cuts (each bisected element has a strictly unique largest
dihedral edge). -/
inductive IsTieFreeLABCutPartition (s₀ : Affine.Simplex ℝ ℝ³ 3) :
    ℕ → Finset (Affine.Simplex ℝ ℝ³ 3) → Prop
  /-- Zero cuts produce the initial singleton `{s₀}`. -/
  | zero : IsTieFreeLABCutPartition s₀ 0 {s₀}
  /-- One adaptive tie-free LAB step replaces `s ∈ 𝒯` by its unique LAB child pair `(s₁, s₂)`. -/
  | step {n : ℕ} {𝒯 𝒯' : Finset (Affine.Simplex ℝ ℝ³ 3)}
      {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} :
      IsTieFreeLABCutPartition s₀ n 𝒯 →
      s ∈ 𝒯 →
      IsTieFreeLABBisection s s₁ s₂ →
      (∀ t, t ∈ 𝒯' ↔ (t ∈ 𝒯 ∧ t ≠ s) ∨ t = s₁ ∨ t = s₂) →
      IsTieFreeLABCutPartition s₀ (n + 1) 𝒯'

/-- Every tie-free `n`-cut LAB partition is an `n`-cut LAB partition. -/
theorem IsTieFreeLABCutPartition.isLABCutPartition {s₀ : Affine.Simplex ℝ ℝ³ 3} {n : ℕ}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h : IsTieFreeLABCutPartition s₀ n 𝒯) :
    IsLABCutPartition s₀ n 𝒯 := by
  induction h with
  | zero => exact .zero
  | step _ hs hbis hmem ih => exact .step ih hs hbis.isLABBisection hmem

/-- Every `n`-cut LAB partition of `s₀` covers `s₀.closedSimplex`. -/
theorem IsLABCutPartition.union_closedSimplex {s₀ : Affine.Simplex ℝ ℝ³ 3} {n : ℕ}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h : IsLABCutPartition s₀ n 𝒯) :
    (⋃ s ∈ 𝒯, s.closedSimplex) = s₀.closedSimplex := by
  induction h with
  | zero => simp
  | @step _ 𝒯 𝒯' s s₁ s₂ _ hs hbis hmem ih =>
    rw [← ih]; ext x; simp only [Set.mem_iUnion₂]
    refine ⟨fun ⟨t, ht', hx⟩ ↦ ?_, fun ⟨t, ht, hx⟩ ↦ ?_⟩
    · rcases (hmem t).mp ht' with ⟨ht, -⟩ | rfl | rfl
      · exact ⟨t, ht, hx⟩
      · exact ⟨s, hs, hbis.union_closedSimplex ▸ Or.inl hx⟩
      · exact ⟨s, hs, hbis.union_closedSimplex ▸ Or.inr hx⟩
    · by_cases hts : t = s
      · subst hts
        rcases hbis.union_closedSimplex.symm ▸ hx with hx₁ | hx₂
        · exact ⟨s₁, (hmem s₁).mpr (Or.inr (Or.inl rfl)), hx₁⟩
        · exact ⟨s₂, (hmem s₂).mpr (Or.inr (Or.inr rfl)), hx₂⟩
      · exact ⟨t, (hmem t).mpr (Or.inl ⟨ht, hts⟩), hx⟩

/-- Every tie-free `n`-cut LAB partition of `s₀` covers `s₀.closedSimplex`. -/
theorem IsTieFreeLABCutPartition.union_closedSimplex {s₀ : Affine.Simplex ℝ ℝ³ 3} {n : ℕ}
    {𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h : IsTieFreeLABCutPartition s₀ n 𝒯) :
    (⋃ s ∈ 𝒯, s.closedSimplex) = s₀.closedSimplex :=
  h.isLABCutPartition.union_closedSimplex

end LABCutPartition

/-! ### 3. Complete local LAB descendant levels -/

section CompleteLABLevel

/-- Inductive relation characterizing a depth-`n` complete local LAB descendant level `𝒟`
($\mathcal{D}_n(s_0)$) obtained by simultaneously bisecting every depth-`k` element using some
largest-dihedral-angle bisection choice. -/
inductive IsCompleteLABLevel (s₀ : Affine.Simplex ℝ ℝ³ 3) :
    ℕ → Finset (Affine.Simplex ℝ ℝ³ 3) → Prop
  /-- At depth `0`, the complete local LAB level is `{s₀}`. -/
  | zero : IsCompleteLABLevel s₀ 0 {s₀}
  /-- At depth `n + 1`, every `s ∈ 𝒟` is replaced by a LAB child pair `(c₁ s, c₂ s)`. -/
  | step {n : ℕ} {𝒟 𝒟' : Finset (Affine.Simplex ℝ ℝ³ 3)}
      (h𝒟 : IsCompleteLABLevel s₀ n 𝒟)
      (c₁ c₂ : Affine.Simplex ℝ ℝ³ 3 → Affine.Simplex ℝ ℝ³ 3)
      (hlab : ∀ s ∈ 𝒟, IsLABBisection s (c₁ s) (c₂ s))
      (hmem : ∀ t, t ∈ 𝒟' ↔ ∃ s ∈ 𝒟, t = c₁ s ∨ t = c₂ s) :
      IsCompleteLABLevel s₀ (n + 1) 𝒟'

/-- Every complete local LAB descendant level `𝒟` is nonempty. -/
theorem IsCompleteLABLevel.nonempty {s₀ : Affine.Simplex ℝ ℝ³ 3} {n : ℕ}
    {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h : IsCompleteLABLevel s₀ n 𝒟) : 𝒟.Nonempty := by
  induction h with
  | zero => exact Finset.singleton_nonempty s₀
  | step _ c₁ _ _ hmem ih =>
    obtain ⟨s, hs⟩ := ih; exact ⟨c₁ s, (hmem (c₁ s)).mpr ⟨s, hs, Or.inl rfl⟩⟩

/-- Every complete local LAB descendant level of `s₀` covers `s₀.closedSimplex`. -/
theorem IsCompleteLABLevel.union_closedSimplex {s₀ : Affine.Simplex ℝ ℝ³ 3} {n : ℕ}
    {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)} (h : IsCompleteLABLevel s₀ n 𝒟) :
    (⋃ s ∈ 𝒟, s.closedSimplex) = s₀.closedSimplex := by
  induction h with
  | zero => simp
  | step _ c₁ c₂ hlab hmem ih =>
    rw [← ih]; ext x; simp only [Set.mem_iUnion₂]
    refine ⟨fun ⟨t, ht', hx⟩ ↦ ?_, fun ⟨s, hs, hx⟩ ↦ ?_⟩
    · obtain ⟨s, hs, rfl | rfl⟩ := (hmem t).mp ht'
      · exact ⟨s, hs, (hlab s hs).union_closedSimplex ▸ Or.inl hx⟩
      · exact ⟨s, hs, (hlab s hs).union_closedSimplex ▸ Or.inr hx⟩
    · rcases (hlab s hs).union_closedSimplex.symm ▸ hx with hx₁ | hx₂
      · exact ⟨c₁ s, (hmem (c₁ s)).mpr ⟨s, hs, Or.inl rfl⟩, hx₁⟩
      · exact ⟨c₂ s, (hmem (c₂ s)).mpr ⟨s, hs, Or.inr rfl⟩, hx₂⟩

/-- For every initial tetrahedron `s₀` and depth `n`, there exists at least one depth-`n` complete
local LAB descendant level `𝒟`. -/
theorem exists_isCompleteLABLevel (s₀ : Affine.Simplex ℝ ℝ³ 3) (n : ℕ) :
    ∃ 𝒟, IsCompleteLABLevel s₀ n 𝒟 := by
  classical
  induction n with
  | zero => exact ⟨{s₀}, .zero⟩
  | succ k ih =>
    obtain ⟨𝒟, h𝒟⟩ := ih
    choose c₁ c₂ hlab using fun s : Affine.Simplex ℝ ℝ³ 3 ↦ exists_isLABBisection s
    exact ⟨𝒟.biUnion fun s ↦ {c₁ s, c₂ s}, .step h𝒟 c₁ c₂ (fun s _ ↦ hlab s) fun t ↦ by simp⟩

/-- Along any tie-free LAB branch `(T k, S k)`, every depth-`n` complete local LAB descendant level
`𝒟` of `T 0` (regardless of tie-breaking outside the branch) contains a vertex reindexing of
`T n`. -/
theorem IsCompleteLABLevel.exists_reindex_of_tieFree_branch
    {T S : ℕ → Affine.Simplex ℝ ℝ³ 3}
    (hbranch : ∀ k, IsTieFreeLABBisection (T k) (T (k + 1)) (S k))
    {n : ℕ} {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : IsCompleteLABLevel (T 0) n 𝒟) :
    ∃ t ∈ 𝒟, ∃ e : Fin 4 ≃ Fin 4, t = (T n).reindex e := by
  induction h𝒟 with
  | zero =>
    exact ⟨T 0, Finset.mem_singleton_self _, Equiv.refl (Fin 4), Affine.Simplex.ext fun _ ↦ rfl⟩
  | @step k 𝒟 𝒟' _ c₁ c₂ hlab hmem ih =>
    obtain ⟨t, ht, e, rfl⟩ := ih
    have hlab_Tk : IsLABBisection (T k) (c₁ ((T k).reindex e)) (c₂ ((T k).reindex e)) :=
      (isLABBisection_reindex_left_iff e).mp (hlab _ ht)
    obtain ⟨i, j, p, q, huniv, huniq, hTk1_vf, -⟩ := hbranch k
    rcases huniq.vertexFinset_eq_or_eq_of_isLABBisection huniv hlab_Tk with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · obtain ⟨e', he'⟩ := vertexFinset_eq_iff_exists_reindex.mp (h₁.trans hTk1_vf.symm)
      exact ⟨c₁ ((T k).reindex e), (hmem _).mpr ⟨_, ht, Or.inl rfl⟩, e', he'⟩
    · obtain ⟨e', he'⟩ := vertexFinset_eq_iff_exists_reindex.mp (h₂.trans hTk1_vf.symm)
      exact ⟨c₂ ((T k).reindex e), (hmem _).mpr ⟨_, ht, Or.inr rfl⟩, e', he'⟩

/-- Every depth-`n` complete local LAB descendant level `𝒟` of `T 0` along a tie-free LAB branch
`T` contains an element with the same closed simplex, minimum face angle, and diameter as `T n`. -/
theorem IsCompleteLABLevel.exists_closedSimplex_and_angles_eq_of_tieFree_branch
    {T S : ℕ → Affine.Simplex ℝ ℝ³ 3}
    (hbranch : ∀ k, IsTieFreeLABBisection (T k) (T (k + 1)) (S k))
    {n : ℕ} {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : IsCompleteLABLevel (T 0) n 𝒟) :
    ∃ t ∈ 𝒟, t.closedSimplex = (T n).closedSimplex ∧
      minFaceAngle t = minFaceAngle (T n) ∧
      Metric.diam t.closedSimplex = Metric.diam (T n).closedSimplex := by
  obtain ⟨t, ht, e, rfl⟩ := h𝒟.exists_reindex_of_tieFree_branch hbranch
  have hcs : ((T n).reindex e).closedSimplex = (T n).closedSimplex :=
    closedSimplex_eq_iff_exists_reindex.mpr ⟨e, rfl⟩
  exact ⟨(T n).reindex e, ht, hcs, minFaceAngle_reindex (T n) e, by rw [hcs]⟩

/-- The minimum face angle across any depth-`n` complete local LAB descendant level `𝒟` of `T 0`
is bounded above by `minFaceAngle (T n)` whenever `T` is a tie-free LAB branch. -/
theorem IsCompleteLABLevel.inf'_minFaceAngle_le_of_tieFree_branch
    {T S : ℕ → Affine.Simplex ℝ ℝ³ 3}
    (hbranch : ∀ k, IsTieFreeLABBisection (T k) (T (k + 1)) (S k))
    {n : ℕ} {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : IsCompleteLABLevel (T 0) n 𝒟) :
    𝒟.inf' h𝒟.nonempty minFaceAngle ≤ minFaceAngle (T n) := by
  obtain ⟨t, ht, -, hmin, -⟩ := h𝒟.exists_closedSimplex_and_angles_eq_of_tieFree_branch hbranch
  exact hmin ▸ Finset.inf'_le minFaceAngle ht

/-- The maximum element diameter across any depth-`n` complete local LAB descendant level `𝒟` of
`T 0` is bounded below by `Metric.diam (T n).closedSimplex` whenever `T` is a tie-free LAB
branch. -/
theorem IsCompleteLABLevel.diam_closedSimplex_le_sup'_of_tieFree_branch
    {T S : ℕ → Affine.Simplex ℝ ℝ³ 3}
    (hbranch : ∀ k, IsTieFreeLABBisection (T k) (T (k + 1)) (S k))
    {n : ℕ} {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : IsCompleteLABLevel (T 0) n 𝒟) :
    Metric.diam (T n).closedSimplex ≤ 𝒟.sup' h𝒟.nonempty (fun s ↦ Metric.diam s.closedSimplex) := by
  obtain ⟨t, ht, -, -, hdiam⟩ := h𝒟.exists_closedSimplex_and_angles_eq_of_tieFree_branch hbranch
  exact hdiam ▸ Finset.le_sup' (fun s : Affine.Simplex ℝ ℝ³ 3 ↦ Metric.diam s.closedSimplex) ht

end CompleteLABLevel

/-! ### 4. Apex-coned boundary-bisection chain conformity engine -/

section ApexConeChainDefs

/-- The `(n + 1)`-tetrahedron family `{T n} ∪ {S k | k < n}` produced by `n` single-branch cuts
along `(T, S)`. -/
noncomputable def apexConeChainPartition (T S : ℕ → Affine.Simplex ℝ ℝ³ 3) (n : ℕ) :
    Finset (Affine.Simplex ℝ ℝ³ 3) :=
  (((Set.finite_lt_nat n).image S).insert (T n)).toFinset

/-- Definitional unfolding of `Papers.arxiv_2609_18788.apexConeChainPartition`. -/
theorem apexConeChainPartition_def (T S : ℕ → Affine.Simplex ℝ ℝ³ 3) (n : ℕ) :
    apexConeChainPartition T S n =
      (((Set.finite_lt_nat n).image S).insert (T n)).toFinset := rfl

@[simp, grind =] theorem mem_apexConeChainPartition_iff {T S : ℕ → Affine.Simplex ℝ ℝ³ 3}
    {n : ℕ} {x : Affine.Simplex ℝ ℝ³ 3} :
    x ∈ apexConeChainPartition T S n ↔ x = T n ∨ ∃ k < n, x = S k := by
  rw [apexConeChainPartition_def, Set.Finite.mem_toFinset, Set.mem_insert_iff, Set.mem_image]
  exact or_congr_right ⟨fun ⟨k, hk, hSk⟩ ↦ ⟨k, hk, hSk.symm⟩,
    fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, hx.symm⟩⟩

@[simp] theorem apexConeChainPartition_zero (T S : ℕ → Affine.Simplex ℝ ℝ³ 3) :
    apexConeChainPartition T S 0 = {T 0} := by ext x; simp

/-- The active branch element `T n` belongs to `apexConeChainPartition T S n`. -/
theorem branch_mem_apexConeChainPartition (T S : ℕ → Affine.Simplex ℝ ℝ³ 3) (n : ℕ) :
    T n ∈ apexConeChainPartition T S n :=
  mem_apexConeChainPartition_iff.mpr (Or.inl rfl)

/-- Every unrefined sibling `S k` (`k < n`) belongs to `apexConeChainPartition T S n`. -/
theorem sibling_mem_apexConeChainPartition {T S : ℕ → Affine.Simplex ℝ ℝ³ 3} {k n : ℕ}
    (hkn : k < n) : S k ∈ apexConeChainPartition T S n :=
  mem_apexConeChainPartition_iff.mpr (Or.inr ⟨k, hkn, rfl⟩)

private lemma coe_vertexFinset_fin4 (s : Affine.Simplex ℝ ℝ³ 3) :
    (vertexFinset s : Set ℝ³) = {s.points 0, s.points 1, s.points 2, s.points 3} := by
  rw [coe_vertexFinset]; ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩⟩
  rintro ⟨m, rfl⟩; fin_cases m <;> simp

private lemma mem_coe_vertexFinset_of_point {s : Affine.Simplex ℝ ℝ³ 3} {i : Fin 4} {x : ℝ³}
    (h : s.points i = x) : x ∈ (vertexFinset s : Set ℝ³) :=
  h ▸ Finset.mem_coe.mpr (point_mem_vertexFinset s i)

end ApexConeChainDefs

section ApexConeChainBranch

variable {O P : ℝ³} {T : ℕ → Affine.Simplex ℝ ℝ³ 3}
  (hTO : ∀ k, (T k).points 0 = O) (hTP : ∀ k, (T k).points 1 = P)
  (hT3 : ∀ k, (T (k + 1)).points 3 = (T k).points 2)
  (hT2 : ∀ k, (T (k + 1)).points 2 ∈ openSegment ℝ O ((T k).points 3))

include hTO hTP in
private lemma closedSimplex_branch_eq (k : ℕ) :
    (T k).closedSimplex = convexHull ℝ ({P, (T k).points 2, O, (T k).points 3} : Set ℝ³) := by
  rw [closedSimplex_eq_convexHull_vertexFinset (T k), coe_vertexFinset_fin4, hTO k, hTP k]
  congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

include hTO hTP hT3 in
private lemma closedSimplex_branch_succ_eq (k : ℕ) :
    (T (k + 1)).closedSimplex =
      convexHull ℝ ({P, (T k).points 2, O, (T (k + 1)).points 2} : Set ℝ³) := by
  rw [closedSimplex_eq_convexHull_vertexFinset (T (k + 1)), coe_vertexFinset_fin4,
    hTO (k + 1), hTP (k + 1), hT3 k]
  congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

include hTO hTP hT3 hT2 in
/-- In an apex-coned boundary-bisection chain, the branch closed simplices `(T k).closedSimplex`
are nested (`m ≤ n → (T n).closedSimplex ⊆ (T m).closedSimplex`). -/
theorem apexConeChain_branch_closedSimplex_antitone :
    Antitone (fun k ↦ (T k).closedSimplex) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [closedSimplex_branch_succ_eq hTO hTP hT3 k, closedSimplex_branch_eq hTO hTP k]
  have hp_mem : (T (k + 1)).points 2 ∈
      convexHull ℝ ({P, (T k).points 2, O, (T k).points 3} : Set ℝ³) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment ℝ _ _ (hT2 k))
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro x (rfl | rfl | rfl | rfl)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact hp_mem

end ApexConeChainBranch

section ApexConeChainConformity

variable {O P : ℝ³} {T S : ℕ → Affine.Simplex ℝ ℝ³ 3}
  (hTO : ∀ k, (T k).points 0 = O) (hTP : ∀ k, (T k).points 1 = P)
  (hT3 : ∀ k, (T (k + 1)).points 3 = (T k).points 2)
  (hT2 : ∀ k, (T (k + 1)).points 2 ∈ openSegment ℝ O ((T k).points 3))
  (hS0 : ∀ k, (S k).points 0 = P) (hS1 : ∀ k, (S k).points 1 = (T k).points 2)
  (hS2 : ∀ k, (S k).points 2 = (T k).points 3)
  (hS3 : ∀ k, (S k).points 3 = (T (k + 1)).points 2)

include hS0 hS1 hS2 hS3 in
private lemma closedSimplex_sibling_eq (k : ℕ) :
    (S k).closedSimplex =
      convexHull ℝ ({P, (T k).points 2, (T (k + 1)).points 2, (T k).points 3} : Set ℝ³) := by
  rw [closedSimplex_eq_convexHull_vertexFinset (S k), coe_vertexFinset_fin4,
    hS0 k, hS1 k, hS2 k, hS3 k]
  congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

include hTO hTP hT2 hS0 hS1 hS2 hS3 in
private lemma apexConeChain_sibling_subset_branch (k : ℕ) :
    (S k).closedSimplex ⊆ (T k).closedSimplex := by
  rw [closedSimplex_sibling_eq hS0 hS1 hS2 hS3 k, closedSimplex_branch_eq hTO hTP k]
  have hp_mem : (T (k + 1)).points 2 ∈
      convexHull ℝ ({P, (T k).points 2, O, (T k).points 3} : Set ℝ³) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment ℝ _ _ (hT2 k))
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro x (rfl | rfl | rfl | rfl)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact hp_mem
  · exact subset_convexHull ℝ _ (by simp)

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- In an apex-coned boundary-bisection chain, `(T (k + 1)).closedSimplex ∪ (S k).closedSimplex`
equals `(T k).closedSimplex`. -/
theorem apexConeChain_union_closedSimplex_step (k : ℕ) :
    (T (k + 1)).closedSimplex ∪ (S k).closedSimplex = (T k).closedSimplex := by
  rw [closedSimplex_branch_succ_eq hTO hTP hT3 k, closedSimplex_sibling_eq hS0 hS1 hS2 hS3 k,
    closedSimplex_branch_eq hTO hTP k]
  simpa [hTO k, hTP k] using convexHull_subtetrahedra_union (T k)
    (i := 1) (j := 2) (k := 0) (l := 3) (by decide) ((hTO k).symm ▸ hT2 k)

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- **Exact sibling--branch intersection at lag `1`** (`m + 1 = n`): `(S m).closedSimplex` meets
`(T n).closedSimplex` in their common interior triangular face
`convexHull ℝ {P, (T n).points 2, (T n).points 3}`. -/
theorem apexConeChain_sibling_inter_branch_succ {m n : ℕ} (hmn : m + 1 = n) :
    (S m).closedSimplex ∩ (T n).closedSimplex =
      convexHull ℝ ({P, (T n).points 2, (T n).points 3} : Set ℝ³) := by
  subst hmn
  rw [Set.inter_comm, closedSimplex_branch_succ_eq hTO hTP hT3 m,
    closedSimplex_sibling_eq hS0 hS1 hS2 hS3 m]
  have hinter := convexHull_subtetrahedra_inter (T m)
    (i := 1) (j := 2) (k := 0) (l := 3) (by decide) ((hTO m).symm ▸ hT2 m)
  simp only [hTO m, hTP m] at hinter
  rw [hinter, hT3 m]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- **Exact sibling--branch intersection at lag `2`** (`m + 2 = n`): `(S m).closedSimplex` meets
`(T n).closedSimplex` in their shared edge `convexHull ℝ {P, (T n).points 3}`. -/
theorem apexConeChain_sibling_inter_branch_add_two {m n : ℕ} (hmn : m + 2 = n) :
    (S m).closedSimplex ∩ (T n).closedSimplex =
      convexHull ℝ ({P, (T n).points 3} : Set ℝ³) := by
  subst hmn
  have hsub := apexConeChain_branch_closedSimplex_antitone hTO hTP hT3 hT2 (Nat.le_succ (m + 1))
  have hassoc : (S m).closedSimplex ∩ (T (m + 2)).closedSimplex =
      ((S m).closedSimplex ∩ (T (m + 1)).closedSimplex) ∩ (T (m + 2)).closedSimplex := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
  rw [hassoc, apexConeChain_sibling_inter_branch_succ hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 rfl,
    closedSimplex_branch_succ_eq hTO hTP hT3 (m + 1)]
  have hface := convexHull_face_inter_subtetrahedron (T (m + 1))
    (i := 1) (j := 2) (k := 0) (l := 3) (by decide) ((hTO (m + 1)).symm ▸ hT2 (m + 1))
  simp only [hTO (m + 1), hTP (m + 1)] at hface
  rw [hface, hT3 (m + 1)]

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- **Exact sibling--branch intersection at lag `≥ 3`** (`m + 2 < n`): `(S m).closedSimplex` meets
`(T n).closedSimplex` solely at the common apex `convexHull ℝ {P}`. -/
theorem apexConeChain_sibling_inter_branch_of_add_two_lt {m n : ℕ} (hmn : m + 2 < n) :
    (S m).closedSimplex ∩ (T n).closedSimplex = convexHull ℝ ({P} : Set ℝ³) := by
  have hlag3 : (S m).closedSimplex ∩ (T (m + 3)).closedSimplex = convexHull ℝ ({P} : Set ℝ³) := by
    have hsub := apexConeChain_branch_closedSimplex_antitone hTO hTP hT3 hT2 (Nat.le_succ (m + 2))
    have hassoc : (S m).closedSimplex ∩ (T (m + 3)).closedSimplex =
        ((S m).closedSimplex ∩ (T (m + 2)).closedSimplex) ∩ (T (m + 3)).closedSimplex := by
      rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
    rw [hassoc, apexConeChain_sibling_inter_branch_add_two hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 rfl,
      closedSimplex_branch_succ_eq hTO hTP hT3 (m + 2)]
    simpa [hTO (m + 2), hTP (m + 2)] using convexHull_edge_inter_subtetrahedron (T (m + 2))
      (i := 1) (j := 2) (k := 0) (l := 3) (by decide) ((hTO (m + 2)).symm ▸ hT2 (m + 2))
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_min (Set.singleton_subset_iff.mpr
      (hS0 m ▸ (S m).point_mem_closedSimplex 0)) (S m).convex_closedSimplex)
    (convexHull_min (Set.singleton_subset_iff.mpr
      (hTP n ▸ (T n).point_mem_closedSimplex 1)) (T n).convex_closedSimplex))
  exact hlag3 ▸ Set.inter_subset_inter_right _
    (apexConeChain_branch_closedSimplex_antitone hTO hTP hT3 hT2 hmn)

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- **Exact sibling--sibling intersection at lag `1`** (`m₁ + 1 = m₂`): `(S m₁).closedSimplex`
meets `(S m₂).closedSimplex` in `convexHull ℝ {P, (T m₂).points 2, (T m₂).points 3}`. -/
theorem apexConeChain_sibling_inter_sibling_succ {m₁ m₂ : ℕ} (hm : m₁ + 1 = m₂) :
    (S m₁).closedSimplex ∩ (S m₂).closedSimplex =
      convexHull ℝ ({P, (T m₂).points 2, (T m₂).points 3} : Set ℝ³) := by
  have hsub := apexConeChain_sibling_subset_branch hTO hTP hT2 hS0 hS1 hS2 hS3 m₂
  have hinterT := apexConeChain_sibling_inter_branch_succ hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm
  refine Set.Subset.antisymm ((Set.inter_subset_inter_right _ hsub).trans hinterT.subset)
    (Set.subset_inter (hinterT.symm.subset.trans Set.inter_subset_left)
      (convexHull_min ?_ (S m₂).convex_closedSimplex))
  rintro x (rfl | rfl | rfl)
  · exact hS0 m₂ ▸ (S m₂).point_mem_closedSimplex 0
  · exact hS1 m₂ ▸ (S m₂).point_mem_closedSimplex 1
  · exact hS2 m₂ ▸ (S m₂).point_mem_closedSimplex 2

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- **Exact sibling--sibling intersection at lag `2`** (`m₁ + 2 = m₂`): `(S m₁).closedSimplex`
meets `(S m₂).closedSimplex` in `convexHull ℝ {P, (T m₂).points 3}`. -/
theorem apexConeChain_sibling_inter_sibling_add_two {m₁ m₂ : ℕ} (hm : m₁ + 2 = m₂) :
    (S m₁).closedSimplex ∩ (S m₂).closedSimplex =
      convexHull ℝ ({P, (T m₂).points 3} : Set ℝ³) := by
  have hsub := apexConeChain_sibling_subset_branch hTO hTP hT2 hS0 hS1 hS2 hS3 m₂
  have hinterT := apexConeChain_sibling_inter_branch_add_two hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm
  refine Set.Subset.antisymm ((Set.inter_subset_inter_right _ hsub).trans hinterT.subset)
    (Set.subset_inter (hinterT.symm.subset.trans Set.inter_subset_left)
      (convexHull_min ?_ (S m₂).convex_closedSimplex))
  rintro x (rfl | rfl)
  · exact hS0 m₂ ▸ (S m₂).point_mem_closedSimplex 0
  · exact hS2 m₂ ▸ (S m₂).point_mem_closedSimplex 2

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- **Exact sibling--sibling intersection at lag `≥ 3`** (`m₁ + 2 < m₂`): `(S m₁).closedSimplex`
meets `(S m₂).closedSimplex` solely at `convexHull ℝ {P}`. -/
theorem apexConeChain_sibling_inter_sibling_of_add_two_lt {m₁ m₂ : ℕ} (hm : m₁ + 2 < m₂) :
    (S m₁).closedSimplex ∩ (S m₂).closedSimplex = convexHull ℝ ({P} : Set ℝ³) := by
  have hsub := apexConeChain_sibling_subset_branch hTO hTP hT2 hS0 hS1 hS2 hS3 m₂
  have hinterT :=
    apexConeChain_sibling_inter_branch_of_add_two_lt hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm
  exact Set.Subset.antisymm ((Set.inter_subset_inter_right _ hsub).trans hinterT.subset)
    (Set.subset_inter (hinterT.symm.subset.trans Set.inter_subset_left)
      (convexHull_min (Set.singleton_subset_iff.mpr
        (hS0 m₂ ▸ (S m₂).point_mem_closedSimplex 0)) (S m₂).convex_closedSimplex))

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- Every sibling `(S m).closedSimplex` omits `O` and hence differs from `(T n).closedSimplex`. -/
theorem apexConeChain_sibling_closedSimplex_ne_branch (m n : ℕ) :
    (S m).closedSimplex ≠ (T n).closedSimplex := fun heq ↦ by
  have hO_inter : O ∈ (S m).closedSimplex ∩ (T (m + 1)).closedSimplex :=
    ⟨heq.symm ▸ hTO n ▸ (T n).point_mem_closedSimplex 0,
      hTO (m + 1) ▸ (T (m + 1)).point_mem_closedSimplex 0⟩
  rw [apexConeChain_sibling_inter_branch_succ hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 rfl] at hO_inter
  have hface_eq : convexHull ℝ ({P, (T (m + 1)).points 2, (T (m + 1)).points 3} : Set ℝ³) =
      (T (m + 1)).faceSet {1, 2, 3} := by
    rw [(T (m + 1)).faceSet_def]; congr 1; ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      hTP (m + 1)]
  rw [hface_eq, ← hTO (m + 1), (T (m + 1)).point_mem_faceSet_iff] at hO_inter
  exact absurd hO_inter (by decide)

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- Distinct siblings `(S m₁).closedSimplex` and `(S m₂).closedSimplex` (`m₁ < m₂`) are distinct
sets in `ℝ³`. -/
theorem apexConeChain_sibling_closedSimplex_ne_sibling {m₁ m₂ : ℕ} (hlt : m₁ < m₂) :
    (S m₁).closedSimplex ≠ (S m₂).closedSimplex := fun heq ↦ by
  have hq_inter : (T (m₂ + 1)).points 2 ∈ (S m₁).closedSimplex ∩ (T (m₂ + 1)).closedSimplex :=
    ⟨heq ▸ hS3 m₂ ▸ (S m₂).point_mem_closedSimplex 3, (T (m₂ + 1)).point_mem_closedSimplex 2⟩
  rcases eq_or_lt_of_le (show m₁ + 2 ≤ m₂ + 1 by omega) with hm_eq | hm_lt
  · rw [apexConeChain_sibling_inter_branch_add_two hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm_eq]
      at hq_inter
    have hface_eq : convexHull ℝ ({P, (T (m₂ + 1)).points 3} : Set ℝ³) =
        (T (m₂ + 1)).faceSet {1, 3} := by
      rw [(T (m₂ + 1)).faceSet_def]; congr 1; ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        hTP (m₂ + 1)]
    rw [hface_eq, (T (m₂ + 1)).point_mem_faceSet_iff] at hq_inter
    exact absurd hq_inter (by decide)
  · rw [apexConeChain_sibling_inter_branch_of_add_two_lt hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm_lt,
      convexHull_singleton, Set.mem_singleton_iff, ← hTP (m₂ + 1)] at hq_inter
    exact (by decide : (2 : Fin 4) ≠ 1) ((T (m₂ + 1)).independent.injective hq_inter)

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- In an apex-coned boundary-bisection chain, `apexConeChainPartition T S n` contains exactly
`n + 1` tetrahedra. -/
theorem card_apexConeChainPartition (n : ℕ) :
    (apexConeChainPartition T S n).card = n + 1 := by
  classical
  have heq : apexConeChainPartition T S n = insert (T n) ((Finset.range n).image S) := by
    ext x; simp only [mem_apexConeChainPartition_iff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range]
    exact or_congr_right (exists_congr fun k ↦ and_congr_right fun _ ↦ eq_comm)
  have hnotMem : T n ∉ (Finset.range n).image S := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]; intro m _ hSm
    exact apexConeChain_sibling_closedSimplex_ne_branch hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 m n
      (congrArg closedSimplex hSm)
  have hinj : Set.InjOn S (Finset.range n : Set ℕ) := fun m₁ _ m₂ _ hSm ↦ by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact (apexConeChain_sibling_closedSimplex_ne_sibling hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hlt
        (congrArg closedSimplex hSm)).elim
    · rfl
    · exact (apexConeChain_sibling_closedSimplex_ne_sibling hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hgt
        (congrArg closedSimplex hSm.symm)).elim
  rw [heq, Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injOn hinj, Finset.card_range,
    Nat.add_comm]

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- In an apex-coned boundary-bisection chain where each `(T k, T (k + 1), S k)` is a tie-free LAB
bisection, `apexConeChainPartition T S n` is a tie-free `n`-cut LAB partition of `T 0`. -/
theorem isTieFreeLABCutPartition_apexConeChainPartition
    (hlab : ∀ k, IsTieFreeLABBisection (T k) (T (k + 1)) (S k)) (n : ℕ) :
    IsTieFreeLABCutPartition (T 0) n (apexConeChainPartition T S n) := by
  induction n with
  | zero => rw [apexConeChainPartition_zero]; exact .zero
  | succ k ih =>
    refine .step ih (branch_mem_apexConeChainPartition T S k) (hlab k) fun t ↦ ?_
    simp only [mem_apexConeChainPartition_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | hmk
        · refine Or.inl ⟨Or.inr ⟨m, hlt, rfl⟩, fun hSm ↦ ?_⟩
          exact apexConeChain_sibling_closedSimplex_ne_branch hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 m k
            (congrArg closedSimplex hSm)
        · exact Or.inr (Or.inr (congrArg S hmk))
    · rintro (⟨rfl | ⟨m, hlt, rfl⟩, hne⟩ | rfl | rfl)
      · exact (hne rfl).elim
      · exact Or.inr ⟨m, Nat.lt_succ_of_lt hlt, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- In an apex-coned boundary-bisection chain where each `(T k, T (k + 1), S k)` is a tie-free LAB
bisection, `apexConeChainPartition T S n` is an `n`-cut LAB partition of `T 0`. -/
theorem isLABCutPartition_apexConeChainPartition
    (hlab : ∀ k, IsTieFreeLABBisection (T k) (T (k + 1)) (S k)) (n : ℕ) :
    IsLABCutPartition (T 0) n (apexConeChainPartition T S n) :=
  (isTieFreeLABCutPartition_apexConeChainPartition
    hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hlab n).isLABCutPartition

private lemma conforming_inter_of_eq {s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} {W : Set ℝ³}
    (hW₁ : W ⊆ (vertexFinset s₁ : Set ℝ³)) (hW₂ : W ⊆ (vertexFinset s₂ : Set ℝ³))
    (h : s₁.closedSimplex ∩ s₂.closedSimplex = convexHull ℝ W) :
    s₁.closedSimplex ∩ s₂.closedSimplex =
      convexHull ℝ ((vertexFinset s₁ : Set ℝ³) ∩ (vertexFinset s₂ : Set ℝ³)) := by
  rw [closedSimplex_eq_convexHull_vertexFinset s₁, closedSimplex_eq_convexHull_vertexFinset s₂]
  exact convexHull_inter_eq_of_subset hW₁ hW₂
    ((closedSimplex_eq_convexHull_vertexFinset s₁).symm ▸
      (closedSimplex_eq_convexHull_vertexFinset s₂).symm ▸ h)

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
private lemma apexConeChain_sibling_inter_branch_conforming {m n : ℕ} (hmn : m < n) :
    (S m).closedSimplex ∩ (T n).closedSimplex =
      convexHull ℝ ((vertexFinset (S m) : Set ℝ³) ∩ (vertexFinset (T n) : Set ℝ³)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmn) with hm1 | hm1_lt
  · refine conforming_inter_of_eq (by
        subst hm1; rintro x (rfl | rfl | rfl)
        · exact mem_coe_vertexFinset_of_point (hS0 m)
        · exact mem_coe_vertexFinset_of_point (hS3 m)
        · exact mem_coe_vertexFinset_of_point ((hS1 m).trans (hT3 m).symm))
      (by rintro x (rfl | rfl | rfl)
          · exact mem_coe_vertexFinset_of_point (hTP n)
          · exact mem_coe_vertexFinset_of_point rfl
          · exact mem_coe_vertexFinset_of_point rfl)
      (apexConeChain_sibling_inter_branch_succ hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm1)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1_lt) with hm2 | hm2_lt
    · refine conforming_inter_of_eq (by
          subst hm2; rintro x (rfl | rfl)
          · exact mem_coe_vertexFinset_of_point (hS0 m)
          · exact mem_coe_vertexFinset_of_point ((hS3 m).trans (hT3 (m + 1)).symm))
        (by rintro x (rfl | rfl)
            · exact mem_coe_vertexFinset_of_point (hTP n)
            · exact mem_coe_vertexFinset_of_point rfl)
        (apexConeChain_sibling_inter_branch_add_two hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm2)
    · exact conforming_inter_of_eq
        (Set.singleton_subset_iff.mpr (mem_coe_vertexFinset_of_point (hS0 m)))
        (Set.singleton_subset_iff.mpr (mem_coe_vertexFinset_of_point (hTP n)))
        (apexConeChain_sibling_inter_branch_of_add_two_lt hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm2_lt)

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
private lemma apexConeChain_sibling_inter_sibling_conforming {m₁ m₂ : ℕ} (hlt : m₁ < m₂) :
    (S m₁).closedSimplex ∩ (S m₂).closedSimplex =
      convexHull ℝ ((vertexFinset (S m₁) : Set ℝ³) ∩ (vertexFinset (S m₂) : Set ℝ³)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hm1 | hm1_lt
  · refine conforming_inter_of_eq (by
        subst hm1; rintro x (rfl | rfl | rfl)
        · exact mem_coe_vertexFinset_of_point (hS0 m₁)
        · exact mem_coe_vertexFinset_of_point (hS3 m₁)
        · exact mem_coe_vertexFinset_of_point ((hS1 m₁).trans (hT3 m₁).symm))
      (by rintro x (rfl | rfl | rfl)
          · exact mem_coe_vertexFinset_of_point (hS0 m₂)
          · exact mem_coe_vertexFinset_of_point (hS1 m₂)
          · exact mem_coe_vertexFinset_of_point (hS2 m₂))
      (apexConeChain_sibling_inter_sibling_succ hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm1)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1_lt) with hm2 | hm2_lt
    · refine conforming_inter_of_eq (by
          subst hm2; rintro x (rfl | rfl)
          · exact mem_coe_vertexFinset_of_point (hS0 m₁)
          · exact mem_coe_vertexFinset_of_point ((hS3 m₁).trans (hT3 (m₁ + 1)).symm))
        (by rintro x (rfl | rfl)
            · exact mem_coe_vertexFinset_of_point (hS0 m₂)
            · exact mem_coe_vertexFinset_of_point (hS2 m₂))
        (apexConeChain_sibling_inter_sibling_add_two hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm2)
    · exact conforming_inter_of_eq
        (Set.singleton_subset_iff.mpr (mem_coe_vertexFinset_of_point (hS0 m₁)))
        (Set.singleton_subset_iff.mpr (mem_coe_vertexFinset_of_point (hS0 m₂)))
        (apexConeChain_sibling_inter_sibling_of_add_two_lt hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm2_lt)

include hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 in
/-- **Apex-coned boundary-bisection chain conformity theorem**: for every `n : ℕ`,
`apexConeChainPartition T S n` is a Ciarlet face-to-face conforming tetrahedral partition of
`(T 0).closedSimplex`. -/
theorem isConformingTetraPartition_apexConeChainPartition (n : ℕ) :
    IsConformingTetraPartition (T 0).closedSimplex (apexConeChainPartition T S n) := by
  refine ⟨?_, ?_, ?_⟩
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [← ih]; ext x; simp only [Set.mem_iUnion₂, mem_apexConeChainPartition_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, rfl | ⟨m, hm, rfl⟩, hx⟩
        · exact ⟨T k, Or.inl rfl,
            (apexConeChain_union_closedSimplex_step hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 k) ▸ Or.inl hx⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | hmk
          · exact ⟨S m, Or.inr ⟨m, hlt, rfl⟩, hx⟩
          · subst hmk
            exact ⟨T m, Or.inl rfl,
              (apexConeChain_union_closedSimplex_step hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 m) ▸
                Or.inr hx⟩
      · rintro ⟨t, rfl | ⟨m, hlt, rfl⟩, hx⟩
        · rcases (apexConeChain_union_closedSimplex_step hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 k).symm ▸
            hx with hxT | hxS
          · exact ⟨T (k + 1), Or.inl rfl, hxT⟩
          · exact ⟨S k, Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩, hxS⟩
        · exact ⟨S m, Or.inr ⟨m, Nat.lt_succ_of_lt hlt, rfl⟩, hx⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    rcases mem_apexConeChainPartition_iff.mp hs₁ with rfl | ⟨m₁, hm₁, rfl⟩ <;>
      rcases mem_apexConeChainPartition_iff.mp hs₂ with rfl | ⟨m₂, hm₂, rfl⟩
    · exact (hne rfl).elim
    · exact (apexConeChain_sibling_closedSimplex_ne_branch
        hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 m₂ n).symm
    · exact apexConeChain_sibling_closedSimplex_ne_branch hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 m₁ n
    · rcases lt_or_gt_of_ne (fun h : m₁ = m₂ ↦ hne (congrArg S h)) with hlt | hgt
      · exact apexConeChain_sibling_closedSimplex_ne_sibling hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hlt
      · exact (apexConeChain_sibling_closedSimplex_ne_sibling
          hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hgt).symm
  · intro s₁ hs₁ s₂ hs₂
    rcases mem_apexConeChainPartition_iff.mp hs₁ with rfl | ⟨m₁, hm₁, rfl⟩ <;>
      rcases mem_apexConeChainPartition_iff.mp hs₂ with rfl | ⟨m₂, hm₂, rfl⟩
    · rw [Set.inter_self, Set.inter_self, closedSimplex_eq_convexHull_vertexFinset (T n)]
    · rw [Set.inter_comm,
        apexConeChain_sibling_inter_branch_conforming hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm₂,
        Set.inter_comm (vertexFinset (S m₂) : Set ℝ³)]
    · exact apexConeChain_sibling_inter_branch_conforming hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hm₁
    · rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact apexConeChain_sibling_inter_sibling_conforming hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hlt
      · rw [Set.inter_self, Set.inter_self, closedSimplex_eq_convexHull_vertexFinset (S m₁)]
      · rw [Set.inter_comm,
          apexConeChain_sibling_inter_sibling_conforming hTO hTP hT3 hT2 hS0 hS1 hS2 hS3 hgt,
          Set.inter_comm (vertexFinset (S m₂) : Set ℝ³)]

end ApexConeChainConformity

end Papers.arxiv_2609_18788
