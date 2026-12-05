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

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.Geometry.Euclidean.Tetrahedron

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Tetrahedral Largest-Dihedral-Angle Bisection and Spatial Angle-Bisector Geometry

This module develops the geometric foundations of largest-dihedral-angle bisection (LAB) for
nondegenerate Euclidean tetrahedra (`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`):
vertex finite sets (`vertexFinset`), open-edge subdivision (`replaceVertex`) and convex-hull
intersections, edge/face angle extrema and $\Gamma(T)$ (`maxAngle`), internal dihedral
angle-bisector planes/points (`dihedralBisectorPlane`, `dihedralBisectorPoint`) with half-angle and
spatial angle-bisector ratio formulas, and the LAB / tie-free LAB relations (`IsLABBisection`,
`IsTieFreeLABBisection`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_18788`:

* `vertexFinset`, `vertexFinset_eq_iff_exists_reindex`, `closedSimplex_eq_iff_vertexFinset_eq`
* `replaceVertex`, `replaceVertex_closedSimplex_union`, `convexHull_subtetrahedra_union`,
  `convexHull_subtetrahedra_inter`, `convexHull_face_inter_subtetrahedron`,
  `convexHull_edge_inter_subtetrahedron`
* `edgeDihedralAngle`, `minDihedralAngle`, `maxDihedralAngle`, `minFaceAngle`, `maxFaceAngle`,
  `maxAngle`
* `dihedralBisectorPlane`, `dihedralBisectorPoint`, `mem_segment_and_mem_dihedralBisectorPlane_iff`,
  `replaceVertex_dihedralBisectorPoint_right_dihedralAngle`,
  `replaceVertex_dihedralBisectorPoint_left_dihedralAngle`,
  `dist_dihedralBisectorPoint_div_eq_infDist_div`,
  `dist_div_dist_eq_infDist_div_infDist_of_dihedralBisector`
* `IsLargestDihedralEdge`, `IsUniqueLargestDihedralEdge`, `IsLABBisection`,
  `IsTieFreeLABBisection`, `IsUniqueLargestDihedralEdge.vertexFinset_eq_or_eq_of_isLABBisection`

## Source correspondence

Corresponds to `Version-ArXiV-CP.tex` (`arXiv:2609.18788v1`):
* Section 1, Definition 1.1: `dihedralBisectorPlane`, `dihedralBisectorPoint`,
  `IsLargestDihedralEdge`, `IsUniqueLargestDihedralEdge`, `IsLABBisection`,
  `IsTieFreeLABBisection`.
* Section 1, maximum-angle functional $\Gamma(T)$: `minDihedralAngle`, `maxDihedralAngle`,
  `minFaceAngle`, `maxFaceAngle`, `maxAngle`.
* Section 2, Lemma 2.2 (Equation (2.6)): `dist_dihedralBisectorPoint_div_eq_infDist_div`,
  `dist_div_dist_eq_infDist_div_infDist_of_dihedralBisector`.
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Papers.arxiv_2609_18788

open Affine.Simplex

/-! ### 1. Vertex finite sets, reindexing, and closed-simplex determination -/

section VertexFinset
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {m n : ℕ}

/-- The finite set of vertices of an affine simplex `s` in a real vector space `E`. -/
noncomputable def vertexFinset (s : Affine.Simplex ℝ E n) : Finset E :=
  (Set.finite_range s.points).toFinset
/-- Definitional unfolding of `Papers.arxiv_2609_18788.vertexFinset`. -/
theorem vertexFinset_def (s : Affine.Simplex ℝ E n) :
    vertexFinset s = (Set.finite_range s.points).toFinset := rfl
@[simp, grind =] theorem mem_vertexFinset (s : Affine.Simplex ℝ E n) {x : E} :
    x ∈ vertexFinset s ↔ x ∈ Set.range s.points := Set.Finite.mem_toFinset _
@[simp, grind =] theorem coe_vertexFinset (s : Affine.Simplex ℝ E n) :
    (vertexFinset s : Set E) = Set.range s.points := Set.Finite.coe_toFinset _
/-- Every vertex `s.points i` belongs to `vertexFinset s`. -/
@[grind ←] theorem point_mem_vertexFinset (s : Affine.Simplex ℝ E n) (i : Fin (n + 1)) :
    s.points i ∈ vertexFinset s := (mem_vertexFinset s).mpr ⟨i, rfl⟩
@[simp] theorem card_vertexFinset (s : Affine.Simplex ℝ E n) : (vertexFinset s).card = n + 1 := by
  classical
  rw [show vertexFinset s = Finset.univ.image s.points by ext; simp,
    Finset.card_image_of_injective _ s.independent.injective, Finset.card_fin]
/-- The closed simplex of `s` is the convex hull of `vertexFinset s`. -/
theorem closedSimplex_eq_convexHull_vertexFinset (s : Affine.Simplex ℝ E n) :
    s.closedSimplex = convexHull ℝ (vertexFinset s : Set E) := by
  rw [s.closedSimplex_def, coe_vertexFinset s]
@[simp, grind =] theorem vertexFinset_reindex (s : Affine.Simplex ℝ E m)
    (e : Fin (m + 1) ≃ Fin (n + 1)) : vertexFinset (s.reindex e) = vertexFinset s := by ext; simp
@[simp, grind =] theorem vertexFinset_map (s : Affine.Simplex ℝ E n) (f : E →ᵃ[ℝ] F)
    (hf : Function.Injective f) : vertexFinset (s.map f hf) = (vertexFinset s).map ⟨f, hf⟩ := by
  ext; simp [Affine.Simplex.map_points, Set.range_comp]
/-- Two `n`-simplices have the same `vertexFinset` if and only if one is a reindexing of the
other. -/
theorem vertexFinset_eq_iff_exists_reindex {s₁ s₂ : Affine.Simplex ℝ E n} :
    vertexFinset s₁ = vertexFinset s₂ ↔ ∃ e : Fin (n + 1) ≃ Fin (n + 1), s₁ = s₂.reindex e := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ he ▸ vertexFinset_reindex s₂ e⟩
  choose g hg using fun i ↦ (mem_vertexFinset s₂).mp (h ▸ point_mem_vertexFinset s₁ i)
  have hg_inj : Function.Injective g := fun i₁ i₂ hgi ↦
    s₁.independent.injective ((hg i₁).symm.trans ((congrArg s₂.points hgi).trans (hg i₂)))
  exact ⟨(Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)).symm,
    Affine.Simplex.ext fun i ↦ (hg i).symm⟩
private lemma vertexFinset_subset_of_closedSimplex_eq {s₁ s₂ : Affine.Simplex ℝ E n}
    (h : s₁.closedSimplex = s₂.closedSimplex) : vertexFinset s₁ ⊆ vertexFinset s₂ := by
  intro x hx; obtain ⟨i, rfl⟩ := (mem_vertexFinset s₁).mp hx
  obtain ⟨α, hα0, hα1, hα_eq⟩ := s₂.mem_closedSimplex_iff.mp (h ▸ s₁.point_mem_closedSimplex i)
  choose β hβ0 hβ1 hβ_eq using fun j ↦
    s₁.mem_closedSimplex_iff.mp (h.symm ▸ s₂.point_mem_closedSimplex j)
  let γ : Fin (n + 1) → ℝ := fun k ↦ ∑ j, α j * β j k
  have hγ1 : ∑ k, γ k = 1 := by
    dsimp [γ]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hβ1, mul_one]; exact hα1
  have hγ_eq : ∑ k, γ k • s₁.points k = ∑ k, (if k = i then (1 : ℝ) else 0) • s₁.points k := by
    rw [show ∑ k, (if k = i then (1 : ℝ) else 0) • s₁.points k = s₁.points i by simp, ← hα_eq]
    simp_rw [← hβ_eq, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [γ]; rw [Finset.sum_smul]
  have hγi : γ i = 1 := by
    simpa using congrFun (s₁.barycentric_coords_injective hγ1 (by simp) hγ_eq) i
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hα0 j)
    (sub_nonneg.mpr <| hβ1 j ▸ Finset.single_le_sum (fun k _ ↦ hβ0 j k) (Finset.mem_univ i))).mp
    (show ∑ j, α j * (1 - β j i) = 0 by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hα1]; change 1 - γ i = 0
      rw [hγi, sub_self])
  obtain ⟨j₀, -, hj₀⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin (n + 1))), 0 < α j₀ := by
    by_contra! hall; linarith [Finset.sum_eq_zero fun j hj ↦ le_antisymm (hall j hj) (hα0 j)]
  have hβj₀1 : β j₀ i = 1 := by
    rcases mul_eq_zero.mp (hterm_zero j₀ (Finset.mem_univ j₀)) with h0 | h1 <;> linarith
  have hβj₀0 : ∀ k, k ≠ i → β j₀ k = 0 := fun k hki ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hβ0 j₀ m).mp
      (by linarith [Finset.add_sum_erase Finset.univ (β j₀) (Finset.mem_univ i), hβ1 j₀, hβj₀1])
      k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
  exact (show s₂.points j₀ = s₁.points i by
    rw [← hβ_eq j₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hβj₀1, one_smul,
      Finset.sum_eq_zero fun k hk ↦ by rw [hβj₀0 k (Finset.mem_erase.mp hk).1, zero_smul],
      add_zero]) ▸ point_mem_vertexFinset s₂ j₀
/-- Two `n`-simplices in a real vector space have equal closed simplices if and only if they have
equal `vertexFinset`s. -/
theorem closedSimplex_eq_iff_vertexFinset_eq {s₁ s₂ : Affine.Simplex ℝ E n} :
    s₁.closedSimplex = s₂.closedSimplex ↔ vertexFinset s₁ = vertexFinset s₂ :=
  ⟨fun h ↦ Finset.Subset.antisymm (vertexFinset_subset_of_closedSimplex_eq h)
    (vertexFinset_subset_of_closedSimplex_eq h.symm), fun h ↦ by
    rw [closedSimplex_eq_convexHull_vertexFinset s₁, closedSimplex_eq_convexHull_vertexFinset s₂,
      h]⟩
/-- Two `n`-simplices in a real vector space have equal closed simplices if and only if one is a
reindexing of the other. -/
theorem closedSimplex_eq_iff_exists_reindex {s₁ s₂ : Affine.Simplex ℝ E n} :
    s₁.closedSimplex = s₂.closedSimplex ↔ ∃ e : Fin (n + 1) ≃ Fin (n + 1), s₁ = s₂.reindex e :=
  closedSimplex_eq_iff_vertexFinset_eq.trans vertexFinset_eq_iff_exists_reindex
end VertexFinset

/-! ### 2. General simplex edge subdivision and convex-hull intersections -/

section EdgeSubdivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
private lemma sum_split_pair {M : Type*} [AddCommMonoid M] {k l : Fin (n + 1)} (hkl : k ≠ l)
    (f : Fin (n + 1) → M) :
    ∑ m : Fin (n + 1), f m = f k + f l + ∑ m ∈ (Finset.univ.erase k).erase l, f m := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k), ← Finset.add_sum_erase
    (Finset.univ.erase k) f (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩), add_assoc]

/-- Updating vertex `l` of an `n`-simplex `s` by a point `p` in the open segment between
`s.points k` and `s.points l` (`k ≠ l`) preserves affine independence. -/
theorem affineIndependent_update_of_mem_openSegment (s : Affine.Simplex ℝ E n)
    {k l : Fin (n + 1)} {p : E} (hkl : k ≠ l)
    (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    AffineIndependent ℝ (Function.update s.points l p) := by
  obtain ⟨u, v, _, hv, huv, rfl⟩ := hp
  rw [affineIndependent_iff_of_fintype]; intro w hw0 hw_comb
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw0] at hw_comb
  let w' : Fin (n + 1) → ℝ := fun m ↦
    if m = k then w k + w l * u else if m = l then w l * v else w m
  have hw'0 : ∑ m, w' m = 0 := by
    rw [sum_split_pair hkl w']
    have hr : ∑ m ∈ (Finset.univ.erase k).erase l, w' m =
        ∑ m ∈ (Finset.univ.erase k).erase l, w m := Finset.sum_congr rfl fun m hm ↦ by
      simp [w', (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1]
    simp only [w', ↓reduceIte, hkl.symm]
    linear_combination hw0 - sum_split_pair hkl w + w l * huv + hr
  have hw'_comb : ∑ m, w' m • s.points m = 0 := by
    rw [sum_split_pair hkl (fun m ↦ w' m • s.points m)]
    have hr : ∑ m ∈ (Finset.univ.erase k).erase l, w' m • s.points m =
        ∑ m ∈ (Finset.univ.erase k).erase l,
          w m • Function.update s.points l (u • s.points k + v • s.points l) m :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp [w', (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1]
    have hcs := sum_split_pair hkl fun m ↦
      w m • Function.update s.points l (u • s.points k + v • s.points l) m
    simp only [Function.update_self, Function.update_of_ne hkl] at hcs
    simp only [w', ↓reduceIte, hkl.symm, hr]
    rw [add_smul, mul_smul, mul_smul, add_assoc (w k • s.points k), ← smul_add, ← hcs]
    exact hw_comb
  have hall := s.independent.eq_zero_of_sum_eq_zero hw'0 hw'_comb
  have hwl0 : w l = 0 := by
    have hl := hall l (Finset.mem_univ l)
    simp only [w', hkl.symm, ↓reduceIte, mul_eq_zero] at hl; exact hl.resolve_right hv.ne'
  intro m; by_cases hmk : m = k
  · subst hmk; simpa [w', hwl0] using hall m (Finset.mem_univ m)
  · by_cases hml : m = l
    · exact hml ▸ hwl0
    · simpa [w', hmk, hml] using hall m (Finset.mem_univ m)
/-- The sub-simplex obtained from `s` by replacing vertex `l` with an interior point `p` of the
edge between `s.points k` and `s.points l` (`k ≠ l`). -/
def replaceVertex (s : Affine.Simplex ℝ E n) {k : Fin (n + 1)} (l : Fin (n + 1)) (p : E)
    (hkl : k ≠ l) (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) : Affine.Simplex ℝ E n :=
  ⟨Function.update s.points l p, affineIndependent_update_of_mem_openSegment s hkl hp⟩

/-- Definitional unfolding of `Papers.arxiv_2609_18788.replaceVertex`. -/
theorem replaceVertex_def (s : Affine.Simplex ℝ E n) {k : Fin (n + 1)} (l : Fin (n + 1)) (p : E)
    (hkl : k ≠ l) (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    replaceVertex s l p hkl hp =
      ⟨Function.update s.points l p, affineIndependent_update_of_mem_openSegment s hkl hp⟩ := rfl
@[simp, grind =] theorem replaceVertex_points (s : Affine.Simplex ℝ E n) {k : Fin (n + 1)}
    (l : Fin (n + 1)) (p : E) (hkl : k ≠ l) (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    (replaceVertex s l p hkl hp).points = Function.update s.points l p := rfl
private lemma mem_replaceVertex_closedSimplex_half (s : Affine.Simplex ℝ E n) {k l : Fin (n + 1)}
    (hkl : k ≠ l) {p : E} (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) {u v : ℝ} (hv : 0 < v)
    (huv : u + v = 1) (hp_eq : u • s.points k + v • s.points l = p) {α : Fin (n + 1) → ℝ}
    (hα0 : ∀ m, 0 ≤ α m) (hα1 : ∑ m, α m = 1) (hle : α l * u ≤ α k * v) :
    ∑ m, α m • s.points m ∈ (replaceVertex s l p hkl hp).closedSimplex := by
  rw [mem_closedSimplex_iff]
  let β : Fin (n + 1) → ℝ := fun m ↦
    if m = k then α k - α l / v * u else if m = l then α l / v else α m
  refine ⟨β, fun m ↦ ?_, ?_, ?_⟩
  · by_cases hmk : m = k
    · subst hmk; simp only [β, ↓reduceIte, sub_nonneg]; rwa [div_mul_eq_mul_div, div_le_iff₀ hv]
    · by_cases hml : m = l
      · subst hml; simp only [β, hkl.symm, ↓reduceIte]; exact div_nonneg (hα0 m) hv.le
      · simp [β, hmk, hml, hα0 m]
  · rw [sum_split_pair hkl β]
    have hr : ∑ m ∈ (Finset.univ.erase k).erase l, β m =
        ∑ m ∈ (Finset.univ.erase k).erase l, α m := Finset.sum_congr rfl fun m hm ↦ by
      simp [β, (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1]
    simp only [β, ↓reduceIte, hkl.symm, hr]
    have : α k - α l / v * u + α l / v = α k + α l := by
      field_simp [hv.ne']; linear_combination -α l * huv
    linarith [sum_split_pair hkl α]
  · rw [sum_split_pair hkl (fun m ↦ β m • (replaceVertex s l p hkl hp).points m),
      sum_split_pair hkl (fun m ↦ α m • s.points m)]
    have hβk : β k • (replaceVertex s l p hkl hp).points k =
        (α k - α l / v * u) • s.points k := by simp [β, hkl]
    have hβl : β l • (replaceVertex s l p hkl hp).points l = (α l / v) • p := by simp [β, hkl.symm]
    have hr : ∑ m ∈ (Finset.univ.erase k).erase l,
          β m • (replaceVertex s l p hkl hp).points m =
        ∑ m ∈ (Finset.univ.erase k).erase l, α m • s.points m :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp [β, (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1]
    rw [hβk, hβl, hr, ← hp_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hv.ne',
      sub_smul, ← add_assoc, sub_add_cancel]
/-- Subdividing an edge `k ≠ l` of `s` at `p ∈ openSegment ℝ (s.points k) (s.points l)` partitions
`s.closedSimplex` as the union of the two sub-simplices. -/
theorem replaceVertex_closedSimplex_union (s : Affine.Simplex ℝ E n) {k l : Fin (n + 1)} {p : E}
    (hkl : k ≠ l) (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    (replaceVertex s l p hkl hp).closedSimplex ∪
      (replaceVertex s k p hkl.symm
        (openSegment_symm ℝ (s.points k) (s.points l) ▸ hp)).closedSimplex = s.closedSimplex := by
  have hp_mem : p ∈ s.closedSimplex := s.closedSimplex_def ▸
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_range_self k))
      (subset_convexHull ℝ _ (Set.mem_range_self l)) (openSegment_subset_segment ℝ _ _ hp)
  refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun x hx ↦ ?_
  · rw [closedSimplex_def]; refine convexHull_min ?_ s.convex_closedSimplex
    rintro _ ⟨m, rfl⟩; by_cases hm : m = l <;> [subst hm; skip] <;> [simpa using hp_mem; simp [hm]]
  · rw [closedSimplex_def]; refine convexHull_min ?_ s.convex_closedSimplex
    rintro _ ⟨m, rfl⟩; by_cases hm : m = k <;> [subst hm; skip] <;> [simpa using hp_mem; simp [hm]]
  · obtain ⟨α, hα0, hα1, rfl⟩ := s.mem_closedSimplex_iff.mp hx
    obtain ⟨u, v, hu, hv, huv, hp_eq⟩ := hp
    rcases le_total (α l * u) (α k * v) with hle | hle
    · exact Or.inl (mem_replaceVertex_closedSimplex_half s hkl ⟨u, v, hu, hv, huv, hp_eq⟩
        hv huv hp_eq hα0 hα1 hle)
    · exact Or.inr (mem_replaceVertex_closedSimplex_half s hkl.symm
        (openSegment_symm ℝ (s.points k) (s.points l) ▸ ⟨u, v, hu, hv, huv, hp_eq⟩)
        hu (by linarith) (by rw [add_comm]; exact hp_eq) hα0 hα1 hle)
/-- Four indices in `Fin 4` cover `Finset.univ` if and only if they are pairwise distinct. -/
theorem fin4_quadruple_eq_univ_iff {i j k l : Fin 4} :
    ({i, j, k, l} : Finset (Fin 4)) = Finset.univ ↔
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  refine ⟨fun h ↦ ?_, fun ⟨hij, hik, hil, hjk, hjl, hkl⟩ ↦ by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
      Finset.card_insert_of_notMem (by simp [hjk, hjl]),
      Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton, Fintype.card_fin]⟩
  have hcard : ({i, j, k, l} : Finset (Fin 4)).card = 4 := by rw [h, Finset.card_fin]
  have hne : ∀ {a b c d : Fin 4}, ({a, b, c, d} : Finset (Fin 4)) = {i, j, k, l} → a ≠ b := by
    intro a b c d heq hab; subst hab
    have hc4 : ({a, a, c, d} : Finset (Fin 4)).card = 4 := heq ▸ hcard
    have hle : ({a, a, c, d} : Finset (Fin 4)).card ≤ 3 := by
      rw [Finset.insert_idem]; exact Finset.card_le_three
    omega
  refine ⟨hne rfl, hne (c := j) (d := l) ?_, hne (c := j) (d := k) ?_, hne (c := i) (d := l) ?_,
    hne (c := i) (d := k) ?_, hne (c := i) (d := j) ?_⟩ <;>
  · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma fin4_quad_image {i j k l : Fin 4} (e : Fin 4 ≃ Fin 4)
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    ({e i, e j, e k, e l} : Finset (Fin 4)) = Finset.univ := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  exact fin4_quadruple_eq_univ_iff.mpr ⟨e.injective.ne hij, e.injective.ne hik,
    e.injective.ne hil, e.injective.ne hjk, e.injective.ne hjl, e.injective.ne hkl⟩
private lemma finset_quad_swap_last {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, d, c} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
private lemma finset_quad_swap_first {α : Type*} [DecidableEq α] (a b c d : α) :
    ({b, a, c, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
private lemma set_quad_swap_last {α : Type*} (a b c d : α) :
    ({a, b, d, c} : Set α) = {a, b, c, d} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩

/-- For `{i, j, k, l} = Finset.univ`, the vertex set of `replaceVertex s l p` is
`{s.points i, s.points j, s.points k, p}`. -/
theorem coe_vertexFinset_replaceVertex (s : Affine.Simplex ℝ E 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {p : E} (hkl : k ≠ l)
    (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    (vertexFinset (replaceVertex s l p hkl hp) : Set E) =
      {s.points i, s.points j, s.points k, p} := by
  rw [coe_vertexFinset]; obtain ⟨hij, hik, hil, hjk, hjl, -⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  ext x; simp only [Set.mem_range, replaceVertex_points, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨i, by simp [hil]⟩; exact ⟨j, by simp [hjl]⟩; exact ⟨k, by simp [hkl]⟩;
     exact ⟨l, by simp⟩]⟩
  have hm_mem : m ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ m
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
  rcases hm_mem with rfl | rfl | rfl | rfl <;> simp_all [Function.update_of_ne]
private lemma sum_fin4_of_univ {M : Type*} [AddCommGroup M] {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) (f : Fin 4 → M) :
    ∑ m : Fin 4, f m = f i + f j + f k + f l := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  rw [← huniv, Finset.sum_insert (by simp [hij, hik, hil]),
    Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_insert (by simp [hkl]), Finset.sum_singleton]
  abel
private lemma mem_convexHull_three_of_weights {a b c x : E} {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hx : w₁ • a + w₂ • b + w₃ • c = x) : x ∈ convexHull ℝ ({a, b, c} : Set E) :=
  mem_convexHull_of_exists_fintype ![w₁, w₂, w₃] ![a, b, c]
    (fun m ↦ by fin_cases m <;> assumption) (by rw [Fin.sum_univ_three]; exact hsum)
    (fun m ↦ by fin_cases m <;> simp) (by rw [Fin.sum_univ_three]; exact hx)
private lemma mem_convexHull_two_of_weights {a b x : E} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) (hx : w₁ • a + w₂ • b = x) :
    x ∈ convexHull ℝ ({a, b} : Set E) :=
  hx ▸ (convex_convexHull ℝ ({a, b} : Set E))
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hw₁ hw₂ hsum
private lemma mem_convexHull_subtetrahedron_coords (s : Affine.Simplex ℝ E 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {p x : E} {u v : ℝ}
    (hkl : k ≠ l) (hp : p ∈ openSegment ℝ (s.points k) (s.points l))
    (hp_eq : u • s.points k + v • s.points l = p)
    (hx : x ∈ convexHull ℝ ({s.points i, s.points j, s.points k, p} : Set E)) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧
      a • s.points i + b • s.points j + c • s.points k + d • p = x ∧
      a • s.points i + b • s.points j + (c + d * u) • s.points k + (d * v) • s.points l = x := by
  obtain ⟨_, _, hil, _, hjl, -⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  rw [← coe_vertexFinset_replaceVertex s huniv hkl hp,
    ← closedSimplex_eq_convexHull_vertexFinset, mem_closedSimplex_iff] at hx
  obtain ⟨α, hα0, hα1, hαx⟩ := hx
  rw [sum_fin4_of_univ huniv] at hα1 hαx
  simp only [replaceVertex_points, Function.update_of_ne hil, Function.update_of_ne hjl,
    Function.update_of_ne hkl, Function.update_self] at hαx
  refine ⟨α i, α j, α k, α l, hα0 i, hα0 j, hα0 k, hα0 l, hα1, hαx, ?_⟩
  rw [← hαx, ← hp_eq, smul_add, smul_smul, smul_smul, add_smul]; abel
private lemma eq_barycentric_fin4 (s : Affine.Simplex ℝ E 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (hs₁ : a₁ + b₁ + c₁ + d₁ = 1) (hs₂ : a₂ + b₂ + c₂ + d₂ = 1)
    (heq : a₁ • s.points i + b₁ • s.points j + c₁ • s.points k + d₁ • s.points l =
      a₂ • s.points i + b₂ • s.points j + c₂ • s.points k + d₂ • s.points l) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  let f := fun (a b c d : ℝ) (m : Fin 4) ↦
    if m = i then a else if m = j then b else if m = k then c else d
  have hf : ∀ a b c d, f a b c d i = a ∧ f a b c d j = b ∧ f a b c d k = c ∧ f a b c d l = d :=
    fun a b c d ↦ ⟨by simp [f], by simp [f, hij.symm], by simp [f, hik.symm, hjk.symm],
      by simp [f, hil.symm, hjl.symm, hkl.symm]⟩
  obtain ⟨h₁i, h₁j, h₁k, h₁l⟩ := hf a₁ b₁ c₁ d₁; obtain ⟨h₂i, h₂j, h₂k, h₂l⟩ := hf a₂ b₂ c₂ d₂
  have hw_eq := s.barycentric_coords_injective (α := f a₁ b₁ c₁ d₁) (β := f a₂ b₂ c₂ d₂)
    (by rw [sum_fin4_of_univ huniv, h₁i, h₁j, h₁k, h₁l]; exact hs₁)
    (by rw [sum_fin4_of_univ huniv, h₂i, h₂j, h₂k, h₂l]; exact hs₂)
    (by rw [sum_fin4_of_univ huniv, sum_fin4_of_univ huniv, h₁i, h₁j, h₁k, h₁l, h₂i, h₂j, h₂k, h₂l]
        exact heq)
  exact ⟨h₁i.symm.trans ((congrFun hw_eq i).trans h₂i),
    h₁j.symm.trans ((congrFun hw_eq j).trans h₂j),
    h₁k.symm.trans ((congrFun hw_eq k).trans h₂k),
    h₁l.symm.trans ((congrFun hw_eq l).trans h₂l)⟩
private lemma vertexFinset_eq_quad (s : Affine.Simplex ℝ E 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    (vertexFinset s : Set E) = {s.points i, s.points j, s.points k, s.points l} := by
  rw [coe_vertexFinset]; ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩⟩
  have hm_mem : m ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ m
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
  rcases hm_mem with rfl | rfl | rfl | rfl <;> simp [hm]
/-- **Subtetrahedron convex-hull union**: for `{i, j, k, l} = Finset.univ` and `p` in the open
segment `(Z, W)`, `conv{X, Y, Z, p} ∪ conv{X, Y, p, W} = conv{X, Y, Z, W}`. -/
theorem convexHull_subtetrahedra_union (s : Affine.Simplex ℝ E 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {p : E}
    (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    convexHull ℝ ({s.points i, s.points j, s.points k, p} : Set E) ∪
      convexHull ℝ ({s.points i, s.points j, p, s.points l} : Set E) =
        convexHull ℝ ({s.points i, s.points j, s.points k, s.points l} : Set E) := by
  have hkl : k ≠ l := (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
  rw [← set_quad_swap_last (s.points i) (s.points j) p (s.points l),
    ← coe_vertexFinset_replaceVertex s huniv hkl hp,
    ← coe_vertexFinset_replaceVertex s (finset_quad_swap_last i j k l ▸ huniv) hkl.symm
      (openSegment_symm ℝ (s.points k) (s.points l) ▸ hp),
    ← closedSimplex_eq_convexHull_vertexFinset, ← closedSimplex_eq_convexHull_vertexFinset,
    ← vertexFinset_eq_quad s huniv, ← closedSimplex_eq_convexHull_vertexFinset]
  exact replaceVertex_closedSimplex_union s hkl hp

/-- **Common interior face of subdivided tetrahedra**: for `{i, j, k, l} = Finset.univ` and `p` in
`(Z, W)`, `conv{X, Y, Z, p} ∩ conv{X, Y, p, W} = conv{X, Y, p}`. -/
theorem convexHull_subtetrahedra_inter (s : Affine.Simplex ℝ E 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {p : E}
    (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    convexHull ℝ ({s.points i, s.points j, s.points k, p} : Set E) ∩
      convexHull ℝ ({s.points i, s.points j, p, s.points l} : Set E) =
        convexHull ℝ ({s.points i, s.points j, p} : Set E) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
    (convexHull_mono fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
  rintro x ⟨hx₁, hx₂⟩
  have hkl : k ≠ l := (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
  obtain ⟨u, v, hu, hv, huv, hp_eq⟩ := hp
  have hp_mem : p ∈ openSegment ℝ (s.points k) (s.points l) := ⟨u, v, hu, hv, huv, hp_eq⟩
  obtain ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hd₁, hsum₁, hcomb₁, hexp₁⟩ :=
    mem_convexHull_subtetrahedron_coords s huniv hkl hp_mem hp_eq hx₁
  obtain ⟨a₂, b₂, c₂, d₂, _, _, hc₂, _, hsum₂, _, hexp₂⟩ :=
    mem_convexHull_subtetrahedron_coords s (finset_quad_swap_last i j k l ▸ huniv) hkl.symm
      (openSegment_symm ℝ (s.points k) (s.points l) ▸ hp_mem) (by rw [add_comm]; exact hp_eq)
      (set_quad_swap_last (s.points i) (s.points j) p (s.points l) ▸ hx₂)
  have hexp₂_ord : a₂ • s.points i + b₂ • s.points j + (d₂ * u) • s.points k +
      (c₂ + d₂ * v) • s.points l = x := by rw [← hexp₂]; simp only [add_smul, mul_smul]; abel
  have ⟨_, _, hck, hcl⟩ := eq_barycentric_fin4 s huniv (by linear_combination hsum₁ + d₁ * huv)
    (by linear_combination hsum₂ + d₂ * huv) (hexp₁.trans hexp₂_ord.symm)
  have hd_le : d₂ ≤ d₁ := le_of_mul_le_mul_right (by linarith) hv
  have hc₁_zero : c₁ = 0 := by linarith [mul_le_mul_of_nonneg_right hd_le hu.le]
  exact mem_convexHull_three_of_weights ha₁ hb₁ hd₁ (by linarith)
    (by rw [← hcomb₁, hc₁_zero, zero_smul, add_zero])

/-- **Face--subtetrahedron intersection**: for `{i, j, k, l} = Finset.univ` and
`p ∈ openSegment ℝ (s.points k) (s.points l)`, `conv{X, Y, W} ∩ conv{X, Y, Z, p} = conv{X, Y}`. -/
theorem convexHull_face_inter_subtetrahedron (s : Affine.Simplex ℝ E 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {p : E}
    (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    convexHull ℝ ({s.points i, s.points j, s.points l} : Set E) ∩
      convexHull ℝ ({s.points i, s.points j, s.points k, p} : Set E) =
        convexHull ℝ ({s.points i, s.points j} : Set E) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
    (convexHull_mono fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
  rintro x ⟨hxF, hx₁⟩
  have hkl : k ≠ l := (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
  obtain ⟨u, v, hu, hv, huv, hp_eq⟩ := hp
  obtain ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, _, hd₁, hsum₁, hcomb₁, hexp₁⟩ :=
    mem_convexHull_subtetrahedron_coords s huniv hkl ⟨u, v, hu, hv, huv, hp_eq⟩ hp_eq hx₁
  obtain ⟨a₂, b₂, d₂, _, _, _, hsum₂, hcomb₂⟩ : x ∈ {z : E | ∃ a₂ b₂ d₂ : ℝ,
      0 ≤ a₂ ∧ 0 ≤ b₂ ∧ 0 ≤ d₂ ∧ a₂ + b₂ + d₂ = 1 ∧
      a₂ • s.points i + b₂ • s.points j + d₂ • s.points l = z} := by
    refine convexHull_min ?_ ?_ hxF
    · rintro _ (rfl | rfl | rfl) <;>
        [exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩;
         exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩;
         exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩]
    · rintro _ ⟨p₁, q₁, r₁, hp₁, hq₁, hr₁, hs₁, rfl⟩ _ ⟨p₂, q₂, r₂, hp₂, hq₂, hr₂, hs₂, rfl⟩
        t₁ t₂ ht₁ ht₂ hts
      refine ⟨t₁ * p₁ + t₂ * p₂, t₁ * q₁ + t₂ * q₂, t₁ * r₁ + t₂ * r₂, by positivity,
        by positivity, by positivity, by linear_combination t₁ * hs₁ + t₂ * hs₂ + hts, ?_⟩
      simp only [add_smul, smul_add, mul_smul]; abel
  have hcomb₂' : a₂ • s.points i + b₂ • s.points j + (0 : ℝ) • s.points k + d₂ • s.points l = x :=
    by simpa using hcomb₂
  have ⟨_, _, hck, _⟩ := eq_barycentric_fin4 s huniv (by linear_combination hsum₁ + d₁ * huv)
    (by linarith) (hexp₁.trans hcomb₂'.symm)
  have hd₁_zero : d₁ = 0 :=
    (mul_eq_zero.mp (le_antisymm (by linarith) (mul_nonneg hd₁ hu.le))).resolve_right hu.ne'
  have hc₁_zero : c₁ = 0 := by linarith [show d₁ * u = 0 by rw [hd₁_zero, zero_mul]]
  exact mem_convexHull_two_of_weights ha₁ hb₁ (by linarith) (by simp [← hcomb₁, hc₁_zero, hd₁_zero])

/-- **Edge--subtetrahedron intersection**: for `{i, j, k, l} = Finset.univ` and
`p ∈ openSegment ℝ (s.points k) (s.points l)`, `conv{X, W} ∩ conv{X, Y, Z, p} = conv{X}`. -/
theorem convexHull_edge_inter_subtetrahedron (s : Affine.Simplex ℝ E 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {p : E}
    (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    convexHull ℝ ({s.points i, s.points l} : Set E) ∩
      convexHull ℝ ({s.points i, s.points j, s.points k, p} : Set E) =
        convexHull ℝ ({s.points i} : Set E) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    (convexHull_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
  rintro x ⟨hxE, hx₁⟩
  have hxXY : x ∈ convexHull ℝ ({s.points i, s.points j} : Set E) :=
    convexHull_face_inter_subtetrahedron s huniv hp ▸ ⟨convexHull_mono (fun y hy ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; tauto) hxE, hx₁⟩
  rw [convexHull_pair] at hxE hxXY
  obtain ⟨a₁, d₁, _, _, hs₁, hcomb₁⟩ := hxE; obtain ⟨a₂, b₂, _, _, hs₂, hcomb₂⟩ := hxXY
  have ⟨_, _, _, hdl⟩ := eq_barycentric_fin4 s huniv (by linarith : a₁ + 0 + 0 + d₁ = 1)
    (by linarith : a₂ + b₂ + 0 + 0 = 1) (by simpa using hcomb₁.trans hcomb₂.symm)
  exact (show x = s.points i by rw [← hcomb₁, show a₁ = 1 by linarith, hdl, one_smul, zero_smul,
    add_zero]) ▸ subset_convexHull ℝ _ (Set.mem_singleton _)
end EdgeSubdivision

/-! ### 3. Edge dihedral angles, face angles, and maximum-angle functional -/

section AnglesAndGamma

/-- Finite set of ordered pairs of distinct indices in `Fin 4`. -/
def distinctPairFinset : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2
/-- `distinctPairFinset` is nonempty. -/
theorem distinctPairFinset_nonempty : distinctPairFinset.Nonempty :=
  ⟨(0, 1), by simp [distinctPairFinset]⟩
private lemma mem_distinctPairFinset {p : Fin 4 × Fin 4} :
    p ∈ distinctPairFinset ↔ p.1 ≠ p.2 := by simp [distinctPairFinset]
/-- Finite set of ordered triples of pairwise distinct indices in `Fin 4`. -/
def distinctTripleFinset : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
/-- `distinctTripleFinset` is nonempty. -/
theorem distinctTripleFinset_nonempty : distinctTripleFinset.Nonempty :=
  ⟨(0, 1, 2), by simp [distinctTripleFinset]⟩
private lemma mem_distinctTripleFinset {t : Fin 4 × Fin 4 × Fin 4} :
    t ∈ distinctTripleFinset ↔ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  simp [distinctTripleFinset]
/-- Every internal dihedral angle between distinct facets of a `3`-simplex in `ℝ³` is strictly
positive. -/
theorem dihedralAngle_pos_three (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4} (hkl : k ≠ l) :
    0 < s.dihedralAngle k l := s.dihedralAngle_pos (by decide) hkl
/-- Every internal dihedral angle between distinct facets of a `3`-simplex in `ℝ³` is strictly
less than `π`. -/
theorem dihedralAngle_lt_pi_three (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4} (hkl : k ≠ l) :
    s.dihedralAngle k l < Real.pi := s.dihedralAngle_lt_pi (by decide) hkl
/-- The internal dihedral angle of a `3`-simplex in `ℝ³` along the edge `{s.points i, s.points j}`
(returning `0` when `i = j`). -/
noncomputable def edgeDihedralAngle (s : Affine.Simplex ℝ ℝ³ 3) (i j : Fin 4) : ℝ :=
  if h : i = j then 0 else
    let S : Finset (Fin 4) := (Finset.univ.erase i).erase j
    have hS : S.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
    s.dihedralAngle (S.min' hS) (S.max' hS)
/-- Definitional unfolding of `Papers.arxiv_2609_18788.edgeDihedralAngle`. -/
theorem edgeDihedralAngle_def (s : Affine.Simplex ℝ ℝ³ 3) (i j : Fin 4) :
    edgeDihedralAngle s i j = if h : i = j then 0 else
      let S : Finset (Fin 4) := (Finset.univ.erase i).erase j
      have hS : S.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
      s.dihedralAngle (S.min' hS) (S.max' hS) := rfl
@[simp] theorem edgeDihedralAngle_self (s : Affine.Simplex ℝ ℝ³ 3) (i : Fin 4) :
    edgeDihedralAngle s i i = 0 := by simp [edgeDihedralAngle_def]
/-- Symmetry of `Papers.arxiv_2609_18788.edgeDihedralAngle` in its edge endpoints. -/
theorem edgeDihedralAngle_comm (s : Affine.Simplex ℝ ℝ³ 3) (i j : Fin 4) :
    edgeDihedralAngle s i j = edgeDihedralAngle s j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [edgeDihedralAngle_def, hij, Ne.symm hij, ↓reduceDIte]
    simp_rw [Finset.erase_right_comm (a := i) (b := j)]
/-- For any pairwise distinct `i, j, k, l : Fin 4` (`{i, j, k, l} = Finset.univ`),
`edgeDihedralAngle s i j` equals `s.dihedralAngle k l`. -/
theorem edgeDihedralAngle_eq_dihedralAngle (s : Affine.Simplex ℝ ℝ³ 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    edgeDihedralAngle s i j = s.dihedralAngle k l := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  simp only [edgeDihedralAngle_def, hij, ↓reduceDIte]
  let S : Finset (Fin 4) := (Finset.univ.erase i).erase j
  have hS_eq : S = {k, l} := by
    ext m; have hm_univ : m ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ m
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton] at hm_univ ⊢
    exact ⟨fun ⟨hmj, hmi⟩ ↦ by rcases hm_univ with rfl | rfl | rfl | rfl <;> simp_all,
      by rintro (rfl | rfl) <;> [exact ⟨hjk.symm, hik.symm⟩; exact ⟨hjl.symm, hil.symm⟩]⟩
  have hS_ne : S.Nonempty := ⟨k, hS_eq ▸ Finset.mem_insert_self _ _⟩
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · rw [show S.min' hS_ne = k by simp [hS_eq, hlt.le],
      show S.max' hS_ne = l by simp [hS_eq, hlt.le]]
  · rw [show S.min' hS_ne = l by simp [hS_eq, hgt.le],
      show S.max' hS_ne = k by simp [hS_eq, hgt.le], s.dihedralAngle_comm]
private lemma fin4_compl_pair_exists {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
  let S : Finset (Fin 4) := (Finset.univ.erase i).erase j
  obtain ⟨k, l, hkl, hS_eq⟩ := Finset.card_eq_two.mp (show S.card = 2 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
  have hk : k ∈ S := hS_eq ▸ Finset.mem_insert_self _ _
  have hl : l ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hk hl
  exact ⟨k, l, fin4_quadruple_eq_univ_iff.mpr ⟨hij, hk.2.symm, hl.2.symm, hk.1.symm, hl.1.symm,
    hkl⟩⟩
theorem edgeDihedralAngle_pos (s : Affine.Simplex ℝ ℝ³ 3) {i j : Fin 4} (hij : i ≠ j) :
    0 < edgeDihedralAngle s i j :=
  let ⟨_, _, huniv⟩ := fin4_compl_pair_exists hij
  edgeDihedralAngle_eq_dihedralAngle s huniv ▸
    dihedralAngle_pos_three s (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
theorem edgeDihedralAngle_lt_pi (s : Affine.Simplex ℝ ℝ³ 3) {i j : Fin 4} (hij : i ≠ j) :
    edgeDihedralAngle s i j < Real.pi :=
  let ⟨_, _, huniv⟩ := fin4_compl_pair_exists hij
  edgeDihedralAngle_eq_dihedralAngle s huniv ▸
    dihedralAngle_lt_pi_three s (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
@[simp, grind =] theorem edgeDihedralAngle_reindex (s : Affine.Simplex ℝ ℝ³ 3)
    (e : Fin 4 ≃ Fin 4) (i j : Fin 4) :
    edgeDihedralAngle (s.reindex e) i j = edgeDihedralAngle s (e.symm i) (e.symm j) := by
  by_cases hij : i = j
  · subst hij; simp
  · obtain ⟨k, l, huniv⟩ := fin4_compl_pair_exists hij
    rw [edgeDihedralAngle_eq_dihedralAngle (s.reindex e) huniv, dihedralAngle_reindex,
      edgeDihedralAngle_eq_dihedralAngle s (fin4_quad_image e.symm huniv)]
@[simp, grind =] theorem edgeDihedralAngle_map (s : Affine.Simplex ℝ ℝ³ 3) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (i j : Fin 4) : edgeDihedralAngle (s.map f.toAffineMap f.injective) i j =
      edgeDihedralAngle s i j := by
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [edgeDihedralAngle_def, *]

/-- The minimum internal dihedral angle of a `3`-simplex in `ℝ³`. -/
noncomputable def minDihedralAngle (s : Affine.Simplex ℝ ℝ³ 3) : ℝ :=
  distinctPairFinset.inf' distinctPairFinset_nonempty fun p ↦ s.dihedralAngle p.1 p.2
/-- Definitional unfolding of `Papers.arxiv_2609_18788.minDihedralAngle`. -/
theorem minDihedralAngle_def (s : Affine.Simplex ℝ ℝ³ 3) : minDihedralAngle s =
    distinctPairFinset.inf' distinctPairFinset_nonempty fun p ↦ s.dihedralAngle p.1 p.2 := rfl
/-- The maximum internal dihedral angle of a `3`-simplex in `ℝ³`. -/
noncomputable def maxDihedralAngle (s : Affine.Simplex ℝ ℝ³ 3) : ℝ :=
  distinctPairFinset.sup' distinctPairFinset_nonempty fun p ↦ s.dihedralAngle p.1 p.2
/-- Definitional unfolding of `Papers.arxiv_2609_18788.maxDihedralAngle`. -/
theorem maxDihedralAngle_def (s : Affine.Simplex ℝ ℝ³ 3) : maxDihedralAngle s =
    distinctPairFinset.sup' distinctPairFinset_nonempty fun p ↦ s.dihedralAngle p.1 p.2 := rfl
/-- The minimum triangular face angle of a `3`-simplex in `ℝ³`. -/
noncomputable def minFaceAngle (s : Affine.Simplex ℝ ℝ³ 3) : ℝ :=
  distinctTripleFinset.inf' distinctTripleFinset_nonempty fun t ↦
    ∠ (s.points t.1) (s.points t.2.1) (s.points t.2.2)
/-- Definitional unfolding of `Papers.arxiv_2609_18788.minFaceAngle`. -/
theorem minFaceAngle_def (s : Affine.Simplex ℝ ℝ³ 3) :
    minFaceAngle s = distinctTripleFinset.inf' distinctTripleFinset_nonempty fun t ↦
      ∠ (s.points t.1) (s.points t.2.1) (s.points t.2.2) := rfl
/-- The maximum triangular face angle of a `3`-simplex in `ℝ³`. -/
noncomputable def maxFaceAngle (s : Affine.Simplex ℝ ℝ³ 3) : ℝ :=
  distinctTripleFinset.sup' distinctTripleFinset_nonempty fun t ↦
    ∠ (s.points t.1) (s.points t.2.1) (s.points t.2.2)
/-- Definitional unfolding of `Papers.arxiv_2609_18788.maxFaceAngle`. -/
theorem maxFaceAngle_def (s : Affine.Simplex ℝ ℝ³ 3) :
    maxFaceAngle s = distinctTripleFinset.sup' distinctTripleFinset_nonempty fun t ↦
      ∠ (s.points t.1) (s.points t.2.1) (s.points t.2.2) := rfl
/-- The maximum-angle functional $\Gamma(T)$ equal to the maximum over all face angles and all
internal dihedral angles of a `3`-simplex in `ℝ³`. -/
noncomputable def maxAngle (s : Affine.Simplex ℝ ℝ³ 3) : ℝ :=
  max (maxFaceAngle s) (maxDihedralAngle s)
/-- Definitional unfolding of `Papers.arxiv_2609_18788.maxAngle`. -/
theorem maxAngle_def (s : Affine.Simplex ℝ ℝ³ 3) :
    maxAngle s = max (maxFaceAngle s) (maxDihedralAngle s) := rfl
@[simp, grind =] theorem le_minDihedralAngle_iff (s : Affine.Simplex ℝ ℝ³ 3) {M : ℝ} :
    M ≤ minDihedralAngle s ↔ ∀ k l : Fin 4, k ≠ l → M ≤ s.dihedralAngle k l := by
  rw [minDihedralAngle_def, Finset.le_inf'_iff]
  exact ⟨fun h k l hkl ↦ h (k, l) (mem_distinctPairFinset.mpr hkl),
    fun h ⟨k, l⟩ hkl ↦ h k l (mem_distinctPairFinset.mp hkl)⟩
@[simp, grind =] theorem maxDihedralAngle_le_iff (s : Affine.Simplex ℝ ℝ³ 3) {M : ℝ} :
    maxDihedralAngle s ≤ M ↔ ∀ k l : Fin 4, k ≠ l → s.dihedralAngle k l ≤ M := by
  rw [maxDihedralAngle_def, Finset.sup'_le_iff]
  exact ⟨fun h k l hkl ↦ h (k, l) (mem_distinctPairFinset.mpr hkl),
    fun h ⟨k, l⟩ hkl ↦ h k l (mem_distinctPairFinset.mp hkl)⟩
@[simp, grind =] theorem le_minFaceAngle_iff (s : Affine.Simplex ℝ ℝ³ 3) {M : ℝ} :
    M ≤ minFaceAngle s ↔ ∀ i₁ i₂ i₃ : Fin 4, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      M ≤ ∠ (s.points i₁) (s.points i₂) (s.points i₃) := by
  rw [minFaceAngle_def, Finset.le_inf'_iff]
  exact ⟨fun h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃ ↦ h (i₁, i₂, i₃) (mem_distinctTripleFinset.mpr ⟨h₁₂, h₁₃, h₂₃⟩),
    fun h ⟨i₁, i₂, i₃⟩ ht ↦ let ⟨h₁₂, h₁₃, h₂₃⟩ := mem_distinctTripleFinset.mp ht
      h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃⟩
@[simp, grind =] theorem maxFaceAngle_le_iff (s : Affine.Simplex ℝ ℝ³ 3) {M : ℝ} :
    maxFaceAngle s ≤ M ↔ ∀ i₁ i₂ i₃ : Fin 4, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ∠ (s.points i₁) (s.points i₂) (s.points i₃) ≤ M := by
  rw [maxFaceAngle_def, Finset.sup'_le_iff]
  exact ⟨fun h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃ ↦ h (i₁, i₂, i₃) (mem_distinctTripleFinset.mpr ⟨h₁₂, h₁₃, h₂₃⟩),
    fun h ⟨i₁, i₂, i₃⟩ ht ↦ let ⟨h₁₂, h₁₃, h₂₃⟩ := mem_distinctTripleFinset.mp ht
      h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃⟩
@[simp, grind =] theorem maxAngle_le_iff (s : Affine.Simplex ℝ ℝ³ 3) {M : ℝ} :
    maxAngle s ≤ M ↔ maxFaceAngle s ≤ M ∧ maxDihedralAngle s ≤ M := max_le_iff
theorem minDihedralAngle_le_dihedralAngle (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4}
    (hkl : k ≠ l) : minDihedralAngle s ≤ s.dihedralAngle k l :=
  (le_minDihedralAngle_iff s).mp le_rfl k l hkl
theorem dihedralAngle_le_maxDihedralAngle (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4}
    (hkl : k ≠ l) : s.dihedralAngle k l ≤ maxDihedralAngle s :=
  (maxDihedralAngle_le_iff s).mp le_rfl k l hkl
theorem edgeDihedralAngle_le_maxDihedralAngle (s : Affine.Simplex ℝ ℝ³ 3) {i j : Fin 4}
    (hij : i ≠ j) : edgeDihedralAngle s i j ≤ maxDihedralAngle s :=
  let ⟨_, _, huniv⟩ := fin4_compl_pair_exists hij
  edgeDihedralAngle_eq_dihedralAngle s huniv ▸
    dihedralAngle_le_maxDihedralAngle s (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
theorem minFaceAngle_le_angle (s : Affine.Simplex ℝ ℝ³ 3) {i₁ i₂ i₃ : Fin 4}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    minFaceAngle s ≤ ∠ (s.points i₁) (s.points i₂) (s.points i₃) :=
  (le_minFaceAngle_iff s).mp le_rfl i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
theorem angle_le_maxFaceAngle (s : Affine.Simplex ℝ ℝ³ 3) {i₁ i₂ i₃ : Fin 4}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ∠ (s.points i₁) (s.points i₂) (s.points i₃) ≤ maxFaceAngle s :=
  (maxFaceAngle_le_iff s).mp le_rfl i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
private lemma not_collinear_three_vertices (s : Affine.Simplex ℝ ℝ³ 3) {i₁ i₂ i₃ : Fin 4}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ¬Collinear ℝ ({s.points i₁, s.points i₂, s.points i₃} : Set ℝ³) := by
  rw [← affineIndependent_iff_not_collinear_set]
  let f : Fin 3 → Fin 4 := ![i₁, i₂, i₃]
  rw [show ![s.points i₁, s.points i₂, s.points i₃] = s.points ∘ f by ext a; fin_cases a <;> rfl]
  exact s.independent.comp_embedding
    ⟨f, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [f]⟩
theorem minFaceAngle_pos (s : Affine.Simplex ℝ ℝ³ 3) : 0 < minFaceAngle s := by
  obtain ⟨⟨i₁, i₂, i₃⟩, ht, hmin⟩ := Finset.exists_mem_eq_inf' distinctTripleFinset_nonempty
    (fun t ↦ ∠ (s.points t.1) (s.points t.2.1) (s.points t.2.2))
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := mem_distinctTripleFinset.mp ht
  exact (minFaceAngle_def s).trans hmin ▸
    EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_three_vertices s h₁₂ h₁₃ h₂₃)
theorem minDihedralAngle_pos (s : Affine.Simplex ℝ ℝ³ 3) : 0 < minDihedralAngle s := by
  obtain ⟨⟨k, l⟩, hp, hmin⟩ :=
    Finset.exists_mem_eq_inf' distinctPairFinset_nonempty (fun p ↦ s.dihedralAngle p.1 p.2)
  exact (minDihedralAngle_def s).trans hmin ▸
    dihedralAngle_pos_three s (mem_distinctPairFinset.mp hp)
theorem maxFaceAngle_lt_pi (s : Affine.Simplex ℝ ℝ³ 3) : maxFaceAngle s < Real.pi := by
  obtain ⟨⟨i₁, i₂, i₃⟩, ht, hmax⟩ := Finset.exists_mem_eq_sup' distinctTripleFinset_nonempty
    (fun t ↦ ∠ (s.points t.1) (s.points t.2.1) (s.points t.2.2))
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := mem_distinctTripleFinset.mp ht
  exact (maxFaceAngle_def s).trans hmax ▸
    EuclideanGeometry.angle_lt_pi_of_not_collinear (not_collinear_three_vertices s h₁₂ h₁₃ h₂₃)
theorem maxDihedralAngle_lt_pi (s : Affine.Simplex ℝ ℝ³ 3) : maxDihedralAngle s < Real.pi := by
  obtain ⟨⟨k, l⟩, hp, hmax⟩ :=
    Finset.exists_mem_eq_sup' distinctPairFinset_nonempty (fun p ↦ s.dihedralAngle p.1 p.2)
  exact (maxDihedralAngle_def s).trans hmax ▸
    dihedralAngle_lt_pi_three s (mem_distinctPairFinset.mp hp)
theorem maxAngle_lt_pi (s : Affine.Simplex ℝ ℝ³ 3) : maxAngle s < Real.pi :=
  max_lt (maxFaceAngle_lt_pi s) (maxDihedralAngle_lt_pi s)
@[simp] theorem minDihedralAngle_reindex (s : Affine.Simplex ℝ ℝ³ 3) (e : Fin 4 ≃ Fin 4) :
    minDihedralAngle (s.reindex e) = minDihedralAngle s := by
  refine le_antisymm ?_ ?_ <;> rw [le_minDihedralAngle_iff] <;> intro k l hkl
  · simpa [dihedralAngle_reindex] using minDihedralAngle_le_dihedralAngle (s.reindex e)
      (e.injective.ne hkl)
  · rw [dihedralAngle_reindex]; exact minDihedralAngle_le_dihedralAngle s (e.symm.injective.ne hkl)
@[simp] theorem maxDihedralAngle_reindex (s : Affine.Simplex ℝ ℝ³ 3) (e : Fin 4 ≃ Fin 4) :
    maxDihedralAngle (s.reindex e) = maxDihedralAngle s := by
  refine le_antisymm ?_ ?_ <;> rw [maxDihedralAngle_le_iff] <;> intro k l hkl
  · rw [dihedralAngle_reindex]; exact dihedralAngle_le_maxDihedralAngle s (e.symm.injective.ne hkl)
  · simpa [dihedralAngle_reindex] using dihedralAngle_le_maxDihedralAngle (s.reindex e)
      (e.injective.ne hkl)
@[simp] theorem minFaceAngle_reindex (s : Affine.Simplex ℝ ℝ³ 3) (e : Fin 4 ≃ Fin 4) :
    minFaceAngle (s.reindex e) = minFaceAngle s := by
  refine le_antisymm ?_ ?_ <;> rw [le_minFaceAngle_iff] <;> intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  · simpa using minFaceAngle_le_angle (s.reindex e) (e.injective.ne h₁₂) (e.injective.ne h₁₃)
      (e.injective.ne h₂₃)
  · exact minFaceAngle_le_angle s (e.symm.injective.ne h₁₂) (e.symm.injective.ne h₁₃)
      (e.symm.injective.ne h₂₃)
@[simp] theorem maxFaceAngle_reindex (s : Affine.Simplex ℝ ℝ³ 3) (e : Fin 4 ≃ Fin 4) :
    maxFaceAngle (s.reindex e) = maxFaceAngle s := by
  refine le_antisymm ?_ ?_ <;> rw [maxFaceAngle_le_iff] <;> intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  · exact angle_le_maxFaceAngle s (e.symm.injective.ne h₁₂) (e.symm.injective.ne h₁₃)
      (e.symm.injective.ne h₂₃)
  · simpa using angle_le_maxFaceAngle (s.reindex e) (e.injective.ne h₁₂) (e.injective.ne h₁₃)
      (e.injective.ne h₂₃)
@[simp] theorem maxAngle_reindex (s : Affine.Simplex ℝ ℝ³ 3) (e : Fin 4 ≃ Fin 4) :
    maxAngle (s.reindex e) = maxAngle s := by simp [maxAngle_def]
@[simp] theorem minDihedralAngle_map (s : Affine.Simplex ℝ ℝ³ 3) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) :
    minDihedralAngle (s.map f.toAffineMap f.injective) = minDihedralAngle s := by
  simp [minDihedralAngle_def]
@[simp] theorem maxDihedralAngle_map (s : Affine.Simplex ℝ ℝ³ 3) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) :
    maxDihedralAngle (s.map f.toAffineMap f.injective) = maxDihedralAngle s := by
  simp [maxDihedralAngle_def]
@[simp] theorem minFaceAngle_map (s : Affine.Simplex ℝ ℝ³ 3) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) :
    minFaceAngle (s.map f.toAffineMap f.injective) = minFaceAngle s := by simp [minFaceAngle_def]
@[simp] theorem maxFaceAngle_map (s : Affine.Simplex ℝ ℝ³ 3) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) :
    maxFaceAngle (s.map f.toAffineMap f.injective) = maxFaceAngle s := by simp [maxFaceAngle_def]
@[simp] theorem maxAngle_map (s : Affine.Simplex ℝ ℝ³ 3) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) :
    maxAngle (s.map f.toAffineMap f.injective) = maxAngle s := by simp [maxAngle_def]
end AnglesAndGamma

/-! ### 4. Internal dihedral angle-bisector plane, point, half-angle, and spatial ratio -/

section DihedralBisector

/-- The internal dihedral angle-bisector plane opposite to the edge `{s.points k, s.points l}`
of a `3`-simplex `s` in `ℝ³`, consisting of points with equal inner products against the
outward unit normals `s.outwardUnitNormal k` and `s.outwardUnitNormal l`. -/
def dihedralBisectorPlane (s : Affine.Simplex ℝ ℝ³ 3) (k l : Fin 4) : Set ℝ³ :=
  {p | ⟪s.outwardUnitNormal k, p - s.altitudeFoot k⟫ =
    ⟪s.outwardUnitNormal l, p - s.altitudeFoot l⟫}
/-- Definitional unfolding of `Papers.arxiv_2609_18788.dihedralBisectorPlane`. -/
theorem dihedralBisectorPlane_def (s : Affine.Simplex ℝ ℝ³ 3) (k l : Fin 4) :
    dihedralBisectorPlane s k l = {p | ⟪s.outwardUnitNormal k, p - s.altitudeFoot k⟫ =
      ⟪s.outwardUnitNormal l, p - s.altitudeFoot l⟫} := rfl
@[simp, grind =] theorem mem_dihedralBisectorPlane (s : Affine.Simplex ℝ ℝ³ 3) (k l : Fin 4)
    {p : ℝ³} : p ∈ dihedralBisectorPlane s k l ↔
      ⟪s.outwardUnitNormal k, p - s.altitudeFoot k⟫ =
        ⟪s.outwardUnitNormal l, p - s.altitudeFoot l⟫ := Iff.rfl
theorem dihedralBisectorPlane_comm (s : Affine.Simplex ℝ ℝ³ 3) (k l : Fin 4) :
    dihedralBisectorPlane s k l = dihedralBisectorPlane s l k := by ext; simp [eq_comm]

theorem outwardUnitNormal_ne (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4} (hkl : k ≠ l) :
    s.outwardUnitNormal k ≠ s.outwardUnitNormal l := fun heq ↦ by
  have hcos := s.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal k l
  rw [heq, real_inner_self_eq_norm_sq, s.norm_outwardUnitNormal, one_pow] at hcos
  exact (dihedralAngle_lt_pi_three s hkl).ne <|
    (Real.arccos_cos (s.dihedralAngle_nonneg k l) (s.dihedralAngle_le_pi k l)).symm.trans
      (hcos ▸ Real.arccos_neg_one)
private lemma inner_outwardUnitNormal_sub_altitudeFoot_of_mem_face_eq
    (s : Affine.Simplex ℝ ℝ³ 3) (k : Fin 4) {q : ℝ³}
    (hq : q ∈ affineSpan ℝ (Set.range (s.faceOpposite k).points)) :
    ⟪s.outwardUnitNormal k, q - s.altitudeFoot k⟫ = 0 :=
  vsub_eq_sub q (s.altitudeFoot k) ▸ Submodule.inner_left_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction hq (s.altitudeFoot_mem_affineSpan_faceOpposite k))
    (s.outwardUnitNormal_mem_faceOpposite_orthogonal k)
private lemma inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_mem_face
    (s : Affine.Simplex ℝ ℝ³ 3) {k m : Fin 4} (hmk : m ≠ k) :
    ⟪s.outwardUnitNormal k, s.points m - s.altitudeFoot k⟫ = 0 :=
  inner_outwardUnitNormal_sub_altitudeFoot_of_mem_face_eq s k
    (s.points_mem_affineSpan_faceOpposite.mpr hmk)
theorem point_mem_dihedralBisectorPlane (s : Affine.Simplex ℝ ℝ³ 3) {i k l : Fin 4}
    (hik : i ≠ k) (hil : i ≠ l) : s.points i ∈ dihedralBisectorPlane s k l := by
  rw [mem_dihedralBisectorPlane,
    inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_mem_face s hik,
    inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_mem_face s hil]
/-- Characterization of `dihedralBisectorPlane s k l` as the hyperplane through any shared edge
vertex `s.points i` (`i ≠ k`, `i ≠ l`) orthogonal to
`s.outwardUnitNormal k - s.outwardUnitNormal l`. -/
theorem mem_dihedralBisectorPlane_iff_inner_sub_eq_zero (s : Affine.Simplex ℝ ℝ³ 3)
    {i k l : Fin 4} (hik : i ≠ k) (hil : i ≠ l) (p : ℝ³) :
    p ∈ dihedralBisectorPlane s k l ↔
      ⟪s.outwardUnitNormal k - s.outwardUnitNormal l, p - s.points i⟫ = 0 := by
  have heq : ∀ m (him : i ≠ m), ⟪s.outwardUnitNormal m, p - s.points i⟫ =
      ⟪s.outwardUnitNormal m, p - s.altitudeFoot m⟫ := fun m him ↦ by
    rw [show p - s.altitudeFoot m = (p - s.points i) + (s.points i - s.altitudeFoot m) by abel,
      inner_add_right, inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_mem_face s him, add_zero]
  rw [mem_dihedralBisectorPlane, inner_sub_left, heq k hik, heq l hil, sub_eq_zero]

/-- The entire edge line `affineSpan ℝ {s.points i, s.points j}` (`i, j ∉ {k, l}`) lies in
`dihedralBisectorPlane s k l`. -/
theorem affineSpan_pair_subset_dihedralBisectorPlane (s : Affine.Simplex ℝ ℝ³ 3)
    {i j k l : Fin 4} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³) : Set ℝ³) ⊆ dihedralBisectorPlane s k l := by
  intro p hp; rw [mem_dihedralBisectorPlane_iff_inner_sub_eq_zero s hik hil]
  have hdir : p -ᵥ s.points i ∈ (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)).direction :=
    AffineSubspace.vsub_mem_direction hp (subset_affineSpan ℝ _ (Set.mem_insert _ _))
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_left_ne ℝ (Set.mem_insert _ _),
    Set.insert_sdiff_of_mem _ (Set.mem_singleton _)] at hdir
  rw [← vsub_eq_sub, real_inner_comm]
  refine Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (Submodule.span_induction (p := fun w _ ↦
      w ∈ (Submodule.span ℝ {s.outwardUnitNormal k - s.outwardUnitNormal l})ᗮ) ?_
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun _ _ _ ↦ Submodule.smul_mem _ _) hdir)
  rintro _ ⟨_, ⟨rfl, _⟩, rfl⟩; dsimp only
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, ← neg_vsub_eq_vsub_rev,
    inner_neg_right, neg_eq_zero, vsub_eq_sub,
    ← mem_dihedralBisectorPlane_iff_inner_sub_eq_zero s hik hil]
  exact point_mem_dihedralBisectorPlane s hjk hjl
private lemma span_eq_faceOpposite_orthogonal (s : Affine.Simplex ℝ ℝ³ 3) (m : Fin 4) {u : ℝ³}
    (hu_orth : u ∈ (affineSpan ℝ (Set.range (s.faceOpposite m).points)).directionᗮ)
    (hu_norm : ‖u‖ = 1) :
    Submodule.span ℝ {u} = (affineSpan ℝ (Set.range (s.faceOpposite m).points)).directionᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_orth)) ?_
  have hrank_F : Module.finrank ℝ (affineSpan ℝ (Set.range (s.faceOpposite m).points)).direction =
      2 := by rw [direction_affineSpan,
        (s.faceOpposite m).independent.finrank_vectorSpan (Fintype.card_fin 3)]
  have hadd := Submodule.finrank_add_finrank_orthogonal
    (affineSpan ℝ (Set.range (s.faceOpposite m).points)).direction
  rw [hrank_F, finrank_euclideanSpace_fin] at hadd
  rw [finrank_span_singleton fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm]; omega

/-- Every point on `dihedralBisectorPlane s k l` is equidistant from the two face hyperplanes
`affineSpan ℝ (Set.range (s.faceOpposite k).points)` and
`affineSpan ℝ (Set.range (s.faceOpposite l).points)`. -/
theorem infDist_faceOpposite_eq_of_mem_dihedralBisectorPlane (s : Affine.Simplex ℝ ℝ³ 3)
    {k l : Fin 4} {p : ℝ³} (hp : p ∈ dihedralBisectorPlane s k l) :
    Metric.infDist p (affineSpan ℝ (Set.range (s.faceOpposite k).points)) =
      Metric.infDist p (affineSpan ℝ (Set.range (s.faceOpposite l).points)) := by
  have hdist_face : ∀ m : Fin 4,
      Metric.infDist p (affineSpan ℝ (Set.range (s.faceOpposite m).points)) =
        |⟪s.outwardUnitNormal m, p - s.altitudeFoot m⟫| := fun m ↦ by
    let F := affineSpan ℝ (Set.range (s.faceOpposite m).points); let a := s.altitudeFoot m
    let q : ℝ³ := a + F.direction.starProjection (p - a)
    have hq_mem : q ∈ F := by
      simpa [q, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.starProjection_apply_mem F.direction (p - a))
        (s.altitudeFoot_mem_affineSpan_faceOpposite m)
    have hpq_orth : p - q ∈ F.directionᗮ :=
      (show p - q = (p - a) - F.direction.starProjection (p - a) by simp [q]; abel) ▸
        Submodule.sub_starProjection_mem_orthogonal (p - a)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp <|
      (span_eq_faceOpposite_orthogonal s m (s.outwardUnitNormal_mem_faceOpposite_orthogonal m)
        (s.norm_outwardUnitNormal m)).symm ▸ hpq_orth
    have hdist_q : Metric.infDist p F = dist p q := by
      refine le_antisymm (Metric.infDist_le_dist_of_mem hq_mem)
        ((Metric.le_infDist ⟨a, s.altitudeFoot_mem_affineSpan_faceOpposite m⟩).mpr fun r hr ↦ ?_)
      have hqr : q - r ∈ F.direction := AffineSubspace.vsub_mem_direction hq_mem hr
      have hsq : dist p r ^ 2 = dist p q ^ 2 + dist q r ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show p - r = (p - q) + (q - r) by abel,
          norm_add_sq_real, Submodule.inner_left_of_mem_orthogonal hqr hpq_orth, mul_zero, add_zero]
      nlinarith [sq_nonneg (dist q r), dist_nonneg (x := p) (y := q), dist_nonneg (x := p) (y := r)]
    rw [hdist_q, dist_eq_norm, ← ht, norm_smul, s.norm_outwardUnitNormal, mul_one,
      Real.norm_eq_abs, show p - a = (p - q) + (q - a) by abel, inner_add_right,
      inner_outwardUnitNormal_sub_altitudeFoot_of_mem_face_eq s m hq_mem, add_zero, ← ht,
      real_inner_smul_right, real_inner_self_eq_norm_sq, s.norm_outwardUnitNormal, one_pow, mul_one]
  rw [hdist_face k, hdist_face l, (mem_dihedralBisectorPlane s k l).mp hp]
/-- The point where the internal dihedral angle-bisector plane opposite `{s.points k, s.points l}`
meets the segment between `s.points k` and `s.points l`. -/
noncomputable def dihedralBisectorPoint (s : Affine.Simplex ℝ ℝ³ 3) (k l : Fin 4) : ℝ³ :=
  AffineMap.lineMap (s.points k) (s.points l) (s.height k / (s.height k + s.height l))
/-- Definitional unfolding of `Papers.arxiv_2609_18788.dihedralBisectorPoint`. -/
theorem dihedralBisectorPoint_def (s : Affine.Simplex ℝ ℝ³ 3) (k l : Fin 4) :
    dihedralBisectorPoint s k l =
      AffineMap.lineMap (s.points k) (s.points l) (s.height k / (s.height k + s.height l)) := rfl
/-- Symmetry of `Papers.arxiv_2609_18788.dihedralBisectorPoint` in its opposite-edge endpoints. -/
theorem dihedralBisectorPoint_comm (s : Affine.Simplex ℝ ℝ³ 3) (k l : Fin 4) :
    dihedralBisectorPoint s l k = dihedralBisectorPoint s k l := by
  rw [dihedralBisectorPoint_def, dihedralBisectorPoint_def]
  have hsum : 0 < s.height k + s.height l := add_pos (s.height_pos k) (s.height_pos l)
  rw [← AffineMap.lineMap_apply_one_sub (s.points k) (s.points l),
    show 1 - s.height l / (s.height l + s.height k) = s.height k / (s.height k + s.height l) by
      field_simp [hsum.ne']; ring]
theorem dihedralBisectorPoint_mem_openSegment (s : Affine.Simplex ℝ ℝ³ 3) (k l : Fin 4) :
    dihedralBisectorPoint s k l ∈ openSegment ℝ (s.points k) (s.points l) := by
  have hk := s.height_pos k; have hl := s.height_pos l
  exact lineMap_mem_openSegment (𝕜 := ℝ) _ _ ⟨div_pos hk (add_pos hk hl),
    (div_lt_one (add_pos hk hl)).mpr (lt_add_of_pos_right _ hl)⟩
private lemma inner_outwardUnitNormal_self_sub_altitudeFoot (s : Affine.Simplex ℝ ℝ³ 3)
    (m : Fin 4) : ⟪s.outwardUnitNormal m, s.points m - s.altitudeFoot m⟫ = -s.height m := by
  rw [outwardUnitNormal_def, real_inner_smul_left, ← vsub_eq_sub,
    ← neg_vsub_eq_vsub_rev (s.points m) (s.altitudeFoot m), inner_neg_left,
    real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub', dist_comm, ← height,
    sq, mul_neg, ← mul_assoc, inv_mul_cancel₀ (s.height_pos m).ne', one_mul]
private lemma inner_outwardUnitNormal_lineMap (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4}
    (hkl : k ≠ l) (t : ℝ) :
    ⟪s.outwardUnitNormal k, AffineMap.lineMap (s.points k) (s.points l) t - s.altitudeFoot k⟫ =
      -((1 - t) * s.height k) ∧
    ⟪s.outwardUnitNormal l, AffineMap.lineMap (s.points k) (s.points l) t - s.altitudeFoot l⟫ =
      -(t * s.height l) := by
  have hdecomp : ∀ a b c : ℝ³, AffineMap.lineMap a b t - c = (1 - t) • (a - c) + t • (b - c) :=
    fun a b c ↦ by
      rw [AffineMap.lineMap_apply_module, smul_sub, smul_sub]
      have hc : (1 - t) • c + t • c = c := by rw [← add_smul, sub_add_cancel, one_smul]
      calc (1 - t) • a + t • b - c = (1 - t) • a + t • b - ((1 - t) • c + t • c) := by rw [hc]
        _ = (1 - t) • a - (1 - t) • c + (t • b - t • c) := by abel
  exact ⟨by rw [hdecomp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_outwardUnitNormal_self_sub_altitudeFoot s k,
      inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_mem_face s hkl.symm, mul_zero, add_zero,
      mul_neg],
    by rw [hdecomp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_outwardUnitNormal_sub_altitudeFoot_eq_zero_of_mem_face s hkl,
      inner_outwardUnitNormal_self_sub_altitudeFoot s l, mul_zero, zero_add, mul_neg]⟩

theorem dihedralBisectorPoint_mem_dihedralBisectorPlane (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4}
    (hkl : k ≠ l) : dihedralBisectorPoint s k l ∈ dihedralBisectorPlane s k l := by
  rw [mem_dihedralBisectorPlane, dihedralBisectorPoint_def]
  obtain ⟨hk_eq, hl_eq⟩ :=
    inner_outwardUnitNormal_lineMap s hkl (s.height k / (s.height k + s.height l))
  rw [hk_eq, hl_eq]
  have hsum : s.height k + s.height l ≠ 0 := (add_pos (s.height_pos k) (s.height_pos l)).ne'
  field_simp [hsum]; ring
/-- A point `E` on the segment `[s.points k, s.points l]` (`k ≠ l`) lies on the internal
dihedral angle-bisector plane `dihedralBisectorPlane s k l` if and only if
`E = dihedralBisectorPoint s k l`. -/
theorem mem_segment_and_mem_dihedralBisectorPlane_iff (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4}
    (hkl : k ≠ l) {E : ℝ³} :
    (E ∈ segment ℝ (s.points k) (s.points l) ∧ E ∈ dihedralBisectorPlane s k l) ↔
      E = dihedralBisectorPoint s k l := by
  refine ⟨fun ⟨hseg, hplane⟩ ↦ ?_, fun hE ↦ hE ▸
    ⟨openSegment_subset_segment ℝ _ _ (dihedralBisectorPoint_mem_openSegment s k l),
      dihedralBisectorPoint_mem_dihedralBisectorPlane s hkl⟩⟩
  obtain ⟨t, _, rfl⟩ := segment_eq_image' ℝ (s.points k) (s.points l) ▸ hseg
  have hlmap : (fun θ : ℝ ↦ s.points k + θ • (s.points l - s.points k)) t =
      AffineMap.lineMap (s.points k) (s.points l) t := by
    rw [AffineMap.lineMap_apply_module']; exact add_comm _ _
  rw [hlmap, mem_dihedralBisectorPlane] at hplane
  obtain ⟨hk_eq, hl_eq⟩ := inner_outwardUnitNormal_lineMap s hkl t; rw [hk_eq, hl_eq] at hplane
  have hsum : s.height k + s.height l ≠ 0 := (add_pos (s.height_pos k) (s.height_pos l)).ne'
  rw [hlmap, show t = s.height k / (s.height k + s.height l) by field_simp [hsum]; linarith,
    dihedralBisectorPoint_def]
@[simp, grind =] theorem dihedralBisectorPoint_reindex (s : Affine.Simplex ℝ ℝ³ 3)
    (e : Fin 4 ≃ Fin 4) (k l : Fin 4) :
    dihedralBisectorPoint (s.reindex e) k l = dihedralBisectorPoint s (e.symm k) (e.symm l) := by
  simp [dihedralBisectorPoint_def]
@[simp, grind =] theorem dihedralBisectorPoint_map (s : Affine.Simplex ℝ ℝ³ 3)
    (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) (k l : Fin 4) :
    dihedralBisectorPoint (s.map f.toAffineMap f.injective) k l =
      f (dihedralBisectorPoint s k l) := by
  rw [dihedralBisectorPoint_def, dihedralBisectorPoint_def, height_map, height_map,
    Affine.Simplex.map_points, Function.comp_apply, Function.comp_apply,
    AffineIsometry.coe_toAffineMap]
  exact (f.toAffineMap.apply_lineMap (s.points k) (s.points l) _).symm
private lemma outwardUnitNormal_replaceVertex_opposite (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4}
    {p : ℝ³} (hkl : k ≠ l) (hp : p ∈ openSegment ℝ (s.points k) (s.points l)) :
    (replaceVertex s l p hkl hp).outwardUnitNormal l = s.outwardUnitNormal l := by
  let s' := replaceVertex s l p hkl hp; obtain ⟨u, v, _, hv, huv, hp_eq⟩ := hp
  have hface_pts : (s'.faceOpposite l).points = (s.faceOpposite l).points := by
    ext j : 1; simp only [faceOpposite_point_eq_point_succAbove, s']
    exact Function.update_of_ne (Fin.succAbove_ne l _) _ _
  have hfoot_k : ((s.faceOpposite l).orthogonalProjectionSpan (s.points k) : ℝ³) = s.points k :=
    EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr
      (s.points_mem_affineSpan_faceOpposite.mpr hkl)
  have hproj_p : ((s'.faceOpposite l).orthogonalProjectionSpan p : ℝ³) =
      u • s.points k + v • s.altitudeFoot l := by
    rw [orthogonalProjectionSpan, EuclideanGeometry.orthogonalProjection_congr
        (by rw [hface_pts]) rfl, ← orthogonalProjectionSpan,
      ← show AffineMap.lineMap (s.points k) (s.points l) v = p by
        rw [AffineMap.lineMap_apply_module, show 1 - v = u by linarith, hp_eq],
      ((s.faceOpposite l).orthogonalProjectionSpan).apply_lineMap (s.points k) (s.points l) v]
    have hcoe : ∀ (a b : affineSpan ℝ (Set.range (s.faceOpposite l).points)) (t : ℝ),
        ((AffineMap.lineMap a b t : affineSpan ℝ (Set.range (s.faceOpposite l).points)) : ℝ³) =
          (1 - t) • (a : ℝ³) + t • (b : ℝ³) := fun a b t ↦ by
      change ((t • (b -ᵥ a) +ᵥ a : affineSpan ℝ (Set.range (s.faceOpposite l).points)) : ℝ³) = _
      rw [AffineSubspace.coe_vadd]; change (t • ((b : ℝ³) - a)) +ᵥ (a : ℝ³) = _
      rw [vadd_eq_add, smul_sub, sub_smul, one_smul]; abel
    rw [hcoe, hfoot_k, show (s.faceOpposite l).orthogonalProjectionSpan (s.points l) =
      s.altitudeFoot l from rfl, show 1 - v = u by linarith]
  have hdiff_vec : s'.altitudeFoot l -ᵥ s'.points l = v • (s.altitudeFoot l -ᵥ s.points l) := by
    have hpt : s'.points l = p := by
      change Function.update s.points l p l = p; exact Function.update_self l p s.points
    rw [altitudeFoot, hpt, vsub_eq_sub, hproj_p, ← hp_eq, vsub_eq_sub]; simp only [smul_sub]; abel
  have hh_eq : s'.height l = v * s.height l := by
    rw [height, dist_comm, dist_eq_norm_vsub, hdiff_vec, norm_smul, Real.norm_of_nonneg hv.le,
      ← dist_eq_norm_vsub, dist_comm, ← height]
  rw [outwardUnitNormal_def, outwardUnitNormal_def, hdiff_vec, hh_eq, smul_smul,
    show (v * s.height l)⁻¹ * v = (s.height l)⁻¹ by field_simp [hv.ne']]
private lemma outwardUnitNormal_replaceVertex_other (s : Affine.Simplex ℝ ℝ³ 3) {k l : Fin 4}
    {p : ℝ³} (hkl : k ≠ l) (hp : p ∈ openSegment ℝ (s.points k) (s.points l))
    (hplane : p ∈ dihedralBisectorPlane s k l) :
    (replaceVertex s l p hkl hp).outwardUnitNormal k =
      ‖s.outwardUnitNormal k - s.outwardUnitNormal l‖⁻¹ •
        (s.outwardUnitNormal k - s.outwardUnitNormal l) := by
  let s' := replaceVertex s l p hkl hp
  have hn_pos : 0 < ‖s.outwardUnitNormal k - s.outwardUnitNormal l‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (outwardUnitNormal_ne s hkl))
  let u : ℝ³ := ‖s.outwardUnitNormal k - s.outwardUnitNormal l‖⁻¹ •
    (s.outwardUnitNormal k - s.outwardUnitNormal l)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      inv_mul_cancel₀ hn_pos.ne']
  obtain ⟨i, _, huniv⟩ := fin4_compl_pair_exists hkl
  have hneq := fin4_quadruple_eq_univ_iff.mp huniv
  have hik : i ≠ k := hneq.2.1.symm; have hil : i ≠ l := hneq.2.2.2.1.symm
  have hu_orth : u ∈ (affineSpan ℝ (Set.range (s'.faceOpposite k).points)).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_left_ne ℝ
      (show s'.points i ∈ Set.range (s'.faceOpposite k).points by
        rw [range_faceOpposite_points]; exact ⟨i, by simp [hik], rfl⟩)]
    intro w hw; rw [real_inner_comm]
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨q, ⟨hq_range, -⟩, rfl⟩
    rw [range_faceOpposite_points] at hq_range; obtain ⟨m, hm_ne, rfl⟩ := hq_range
    have hm_plane : s'.points m ∈ dihedralBisectorPlane s k l := by
      by_cases hml : m = l <;> [subst hml; skip]
      · simpa [s'] using hplane
      · simp only [s', replaceVertex_points, Function.update_of_ne hml]
        exact point_mem_dihedralBisectorPlane s (by simpa using hm_ne) hml
    change ⟪u, s'.points i -ᵥ s'.points m⟫ = 0
    rw [show s'.points i = s.points i by simp [s', hil], vsub_eq_sub, real_inner_smul_left,
      ← neg_sub (s'.points m) (s.points i), inner_neg_right,
      (mem_dihedralBisectorPlane_iff_inner_sub_eq_zero s hik hil _).mp hm_plane, neg_zero, mul_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp <|
    (span_eq_faceOpposite_orthogonal s' k hu_orth hu_norm).symm ▸
      s'.outwardUnitNormal_mem_faceOpposite_orthogonal k
  have hc_abs : |c| = 1 := by
    have h1 := s'.norm_outwardUnitNormal k
    rwa [← hc, norm_smul, hu_norm, mul_one, Real.norm_eq_abs] at h1
  have hc_pos : 0 < c := by
    have hdot_s' := s'.inner_outwardUnitNormal_sub_vertex (by simp [hik] : i ≠ k)
    rw [← hc, real_inner_smul_left, show s'.points i = s.points i by simp [s', hil],
      show s'.points k = s.points k by simp [s', hkl]] at hdot_s'
    dsimp [u] at hdot_s'
    rw [real_inner_smul_left, inner_sub_left, s.inner_outwardUnitNormal_sub_vertex hik,
      show ⟪s.outwardUnitNormal l, s.points i - s.points k⟫ = 0 from by
        rw [← vsub_eq_sub]
        exact Submodule.inner_left_of_mem_orthogonal (AffineSubspace.vsub_mem_direction
          (s.points_mem_affineSpan_faceOpposite.mpr hil)
          (s.points_mem_affineSpan_faceOpposite.mpr hkl))
          (s.outwardUnitNormal_mem_faceOpposite_orthogonal l), sub_zero] at hdot_s'
    have hpos_r := mul_pos (inv_pos.mpr hn_pos) (s.height_pos k)
    exact (mul_pos_iff.mp (hdot_s'.symm ▸ s'.height_pos k)).elim (·.1) (absurd ·.2 hpos_r.not_gt)
  rcases (abs_eq zero_le_one).mp hc_abs with rfl | rfl <;> [rw [← hc, one_smul]; linarith]

/-- **Half-angle bisection property (right child)**: replacing vertex `l` of `s` by
`dihedralBisectorPoint s k l` halves the dihedral angle `s.dihedralAngle k l`. -/
theorem replaceVertex_dihedralBisectorPoint_right_dihedralAngle (s : Affine.Simplex ℝ ℝ³ 3)
    {k l : Fin 4} (hkl : k ≠ l) :
    (replaceVertex s l (dihedralBisectorPoint s k l) hkl
      (dihedralBisectorPoint_mem_openSegment s k l)).dihedralAngle k l =
      s.dihedralAngle k l / 2 := by
  let p := dihedralBisectorPoint s k l; have hp := dihedralBisectorPoint_mem_openSegment s k l
  let s' := replaceVertex s l p hkl hp
  have hcos_s := s.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal k l
  have hnorm_sq : ‖s.outwardUnitNormal k - s.outwardUnitNormal l‖ ^ 2 =
      2 + 2 * Real.cos (s.dihedralAngle k l) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, s.norm_outwardUnitNormal,
      s.norm_outwardUnitNormal, real_inner_comm (s.outwardUnitNormal k) (s.outwardUnitNormal l),
      show ⟪s.outwardUnitNormal k, s.outwardUnitNormal l⟫ = -Real.cos (s.dihedralAngle k l) by
        linarith [hcos_s]]
    ring
  have hcos_half_sq : Real.cos (s.dihedralAngle k l / 2) ^ 2 =
      (1 + Real.cos (s.dihedralAngle k l)) / 2 := by
    have h2 := Real.cos_two_mul (s.dihedralAngle k l / 2)
    rw [show 2 * (s.dihedralAngle k l / 2) = s.dihedralAngle k l by ring] at h2; linarith
  have hcos_half_pos : 0 < Real.cos (s.dihedralAngle k l / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [s.dihedralAngle_nonneg k l, Real.pi_pos],
      by linarith [dihedralAngle_lt_pi_three s hkl, Real.pi_pos]⟩
  have hnorm_eq : ‖s.outwardUnitNormal k - s.outwardUnitNormal l‖ =
      2 * Real.cos (s.dihedralAngle k l / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith [hnorm_sq, hcos_half_sq])
  have hcos_s' : Real.cos (s'.dihedralAngle k l) = Real.cos (s.dihedralAngle k l / 2) := by
    rw [s'.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal k l,
      outwardUnitNormal_replaceVertex_other s hkl hp
        (dihedralBisectorPoint_mem_dihedralBisectorPlane s hkl),
      outwardUnitNormal_replaceVertex_opposite s hkl hp, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, s.norm_outwardUnitNormal, one_pow, hnorm_eq,
      show ⟪s.outwardUnitNormal k, s.outwardUnitNormal l⟫ = -Real.cos (s.dihedralAngle k l) by
        linarith [hcos_s],
      show -((2 * Real.cos (s.dihedralAngle k l / 2))⁻¹ * (-Real.cos (s.dihedralAngle k l) - 1)) =
        (1 + Real.cos (s.dihedralAngle k l)) / (2 * Real.cos (s.dihedralAngle k l / 2)) by ring,
      show 1 + Real.cos (s.dihedralAngle k l) =
        2 * Real.cos (s.dihedralAngle k l / 2) ^ 2 by linarith [hcos_half_sq]]
    field_simp [hcos_half_pos.ne']
  exact Real.injOn_cos ⟨s'.dihedralAngle_nonneg k l, s'.dihedralAngle_le_pi k l⟩
    ⟨by linarith [s.dihedralAngle_nonneg k l],
      by linarith [dihedralAngle_lt_pi_three s hkl, Real.pi_pos]⟩ hcos_s'
/-- **Half-angle bisection property (left child)**: replacing vertex `k` of `s` by
`dihedralBisectorPoint s k l` halves the dihedral angle `s.dihedralAngle k l`. -/
theorem replaceVertex_dihedralBisectorPoint_left_dihedralAngle (s : Affine.Simplex ℝ ℝ³ 3)
    {k l : Fin 4} (hkl : k ≠ l) :
    (replaceVertex s k (dihedralBisectorPoint s k l) hkl.symm
      (openSegment_symm ℝ (s.points k) (s.points l) ▸
        dihedralBisectorPoint_mem_openSegment s k l)).dihedralAngle k l =
      s.dihedralAngle k l / 2 := by
  have heq : (replaceVertex s k (dihedralBisectorPoint s k l) hkl.symm
      (openSegment_symm ℝ (s.points k) (s.points l) ▸
        dihedralBisectorPoint_mem_openSegment s k l)).dihedralAngle k l =
      (replaceVertex s k (dihedralBisectorPoint s l k) hkl.symm
        (dihedralBisectorPoint_mem_openSegment s l k)).dihedralAngle l k := by
    rw [dihedralAngle_comm]; congr 1; ext m; simp [replaceVertex_points, dihedralBisectorPoint_comm]
  rw [heq, replaceVertex_dihedralBisectorPoint_right_dihedralAngle s hkl.symm, dihedralAngle_comm]
private lemma infDist_affineSpan_pair_eq_height_faceOpposite (s : Affine.Simplex ℝ ℝ³ 3)
    {i j k l : Fin 4} (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    2 * (s.faceOpposite l).volume = dist (s.points i) (s.points j) *
      Metric.infDist (s.points k) (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) := by
  obtain ⟨_, hik, hil, hjk, hjl, hkl⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  let F := s.faceOpposite l
  obtain ⟨k₀, hk₀⟩ := Set.mem_range.mp (show s.points k ∈ Set.range F.points by
    rw [range_faceOpposite_points]; exact ⟨k, by simp [hkl], rfl⟩)
  have hF_opp_pts : Set.range (F.faceOpposite k₀).points = {s.points i, s.points j} := by
    rw [range_faceOpposite_points]; ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨fun ⟨m, hm, hm_eq⟩ ↦ ?_, ?_⟩
    · subst hm_eq; have hm_range : F.points m ∈ Set.range F.points := Set.mem_range_self m
      rw [range_faceOpposite_points] at hm_range; obtain ⟨r, hr, hr_eq⟩ := hm_range
      have hr_univ : r ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ r
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_univ
      rcases hr_univ with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl hr_eq.symm | exact Or.inr hr_eq.symm |
          exact absurd (F.independent.injective (hr_eq.symm.trans hk₀.symm)) hm |
          exact absurd rfl hr
    · rintro (rfl | rfl)
      · obtain ⟨m, hm⟩ := Set.mem_range.mp (show s.points i ∈ Set.range F.points by
          rw [range_faceOpposite_points]; exact ⟨i, by simp [hil], rfl⟩)
        exact ⟨m, fun hmk ↦ hik (s.independent.injective (hm.symm.trans (hmk ▸ hk₀))), hm⟩
      · obtain ⟨m, hm⟩ := Set.mem_range.mp (show s.points j ∈ Set.range F.points by
          rw [range_faceOpposite_points]; exact ⟨j, by simp [hjl], rfl⟩)
        exact ⟨m, fun hmk ↦ hjk (s.independent.injective (hm.symm.trans (hmk ▸ hk₀))), hm⟩
  have hopp_vol : (F.faceOpposite k₀).volume = dist (s.points i) (s.points j) := by
    rw [volume_eq_dist]
    have hp0 : (F.faceOpposite k₀).points 0 ∈ ({s.points i, s.points j} : Set _) :=
      hF_opp_pts ▸ Set.mem_range_self 0
    have hp1 : (F.faceOpposite k₀).points 1 ∈ ({s.points i, s.points j} : Set _) :=
      hF_opp_pts ▸ Set.mem_range_self 1
    have hne01 := (F.faceOpposite k₀).independent.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    rcases hp0 with h0i | h0j <;> rcases hp1 with h1i | h1j
    · exact (hne01 (h0i.trans h1i.symm)).elim
    · rw [h0i, h1j]
    · rw [h0j, h1i, dist_comm]
    · exact (hne01 (h0j.trans h1j.symm)).elim
  rw [F.volume_eq k₀, height, altitudeFoot, orthogonalProjectionSpan,
    EuclideanGeometry.dist_orthogonalProjection_eq_infDist, hk₀, hF_opp_pts, hopp_vol]
  norm_num; ring
/-- Positivity of the distance from any opposite vertex `s.points k` to the edge line
`affineSpan ℝ {s.points i, s.points j}` in a `3`-simplex. -/
theorem infDist_affineSpan_pair_pos (s : Affine.Simplex ℝ ℝ³ 3) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    0 < Metric.infDist (s.points k) (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) := by
  have hvol := infDist_affineSpan_pair_eq_height_faceOpposite s huniv
  have hpos_vol : 0 < 2 * (s.faceOpposite l).volume := by positivity
  have hpos_dist :=
    dist_pos.mpr (s.independent.injective.ne (fin4_quadruple_eq_univ_iff.mp huniv).1)
  nlinarith
/-- **Spatial angle-bisector ratio** at `dihedralBisectorPoint s k l`:
`dist Z E / dist E W = dist(Z, line(X, Y)) / dist(W, line(X, Y))`. -/
theorem dist_dihedralBisectorPoint_div_eq_infDist_div (s : Affine.Simplex ℝ ℝ³ 3)
    {i j k l : Fin 4} (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    let E := dihedralBisectorPoint s k l
    dist (s.points k) E / dist E (s.points l) =
      Metric.infDist (s.points k) (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) /
        Metric.infDist (s.points l) (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) := by
  intro E; obtain ⟨_, _, _, _, _, hkl⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  have huniv_swap : ({i, j, l, k} : Finset (Fin 4)) = Finset.univ :=
    finset_quad_swap_last i j k l ▸ huniv
  have hk_pos := s.height_pos k; have hl_pos := s.height_pos l
  have hsum_pos : 0 < s.height k + s.height l := add_pos hk_pos hl_pos
  have hZW_pos := dist_pos.mpr (s.independent.injective.ne hkl)
  have hZE : dist (s.points k) E =
      (s.height k / (s.height k + s.height l)) * dist (s.points k) (s.points l) := by
    dsimp [E]; rw [dihedralBisectorPoint_def, dist_left_lineMap,
      Real.norm_of_nonneg (div_nonneg hk_pos.le hsum_pos.le)]
  have hEW : dist E (s.points l) =
      (s.height l / (s.height k + s.height l)) * dist (s.points k) (s.points l) := by
    dsimp [E]; rw [dihedralBisectorPoint_def, dist_lineMap_right,
      show 1 - s.height k / (s.height k + s.height l) = s.height l / (s.height k + s.height l) by
        field_simp [hsum_pos.ne']; ring,
      Real.norm_of_nonneg (div_nonneg hl_pos.le hsum_pos.le)]
  have hfk := (s.faceOpposite k).volume_pos
  have hface_ratio : s.height k / s.height l =
      (s.faceOpposite l).volume / (s.faceOpposite k).volume := by
    have hvk := s.volume_eq k; have hvl := s.volume_eq l; norm_num at hvk hvl
    rw [div_eq_div_iff hl_pos.ne' hfk.ne']; linarith
  have hinf_k := infDist_affineSpan_pair_eq_height_faceOpposite s huniv
  have hinf_l := infDist_affineSpan_pair_eq_height_faceOpposite s huniv_swap
  rw [show dist (s.points k) E / dist E (s.points l) = s.height k / s.height l by
      rw [hZE, hEW]; field_simp [hsum_pos.ne', hl_pos.ne', hZW_pos.ne'],
    hface_ratio, div_eq_div_iff hfk.ne' (infDist_affineSpan_pair_pos s huniv_swap).ne']
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  linear_combination Metric.infDist (s.points l)
    (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) * hinf_k -
    Metric.infDist (s.points k) (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) * hinf_l

/-- **Spatial angle-bisector ratio** for `E ∈ [Z, W] ∩ dihedralBisectorPlane s k l`:
`0 < dist E W`, `0 < dist(W, line(X, Y))`, and `dist Z E / dist E W` equals the distance ratio. -/
theorem dist_div_dist_eq_infDist_div_infDist_of_dihedralBisector (s : Affine.Simplex ℝ ℝ³ 3)
    {i j k l : Fin 4} (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) {E : ℝ³}
    (hseg : E ∈ segment ℝ (s.points k) (s.points l))
    (hplane : E ∈ dihedralBisectorPlane s k l) :
    0 < dist E (s.points l) ∧
      0 < Metric.infDist (s.points l) (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) ∧
      dist (s.points k) E / dist E (s.points l) =
        Metric.infDist (s.points k) (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) /
          Metric.infDist (s.points l) (affineSpan ℝ ({s.points i, s.points j} : Set ℝ³)) := by
  have hkl : k ≠ l := (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
  have hE := (mem_segment_and_mem_dihedralBisectorPlane_iff s hkl).mp ⟨hseg, hplane⟩
  subst hE
  have hopen := dihedralBisectorPoint_mem_openSegment s k l
  exact ⟨dist_pos.mpr fun hEq ↦ hkl (s.independent.injective (left_mem_openSegment_iff.mp
      (hEq ▸ openSegment_symm ℝ (s.points k) (s.points l) ▸ hopen)).symm),
    infDist_affineSpan_pair_pos s (finset_quad_swap_last i j k l ▸ huniv),
    dist_dihedralBisectorPoint_div_eq_infDist_div s huniv⟩
end DihedralBisector

/-! ### 5. Largest-dihedral-angle bisection (LAB) -/

section LargestDihedralBisection

/-- Predicate stating that `{s.points i, s.points j}` (`i ≠ j`) is an edge carrying the largest
internal dihedral angle of `s`. -/
def IsLargestDihedralEdge (s : Affine.Simplex ℝ ℝ³ 3) (i j : Fin 4) : Prop :=
  i ≠ j ∧ edgeDihedralAngle s i j = maxDihedralAngle s
/-- Predicate stating that `{s.points i, s.points j}` (`i ≠ j`) carries the strictly unique
largest internal dihedral angle among all six edges of `s`. -/
def IsUniqueLargestDihedralEdge (s : Affine.Simplex ℝ ℝ³ 3) (i j : Fin 4) : Prop :=
  i ≠ j ∧ ∀ i' j' : Fin 4, i' ≠ j' → ({i', j'} : Finset (Fin 4)) ≠ {i, j} →
    edgeDihedralAngle s i' j' < edgeDihedralAngle s i j
@[simp, grind =] theorem isLargestDihedralEdge_iff (s : Affine.Simplex ℝ ℝ³ 3) (i j : Fin 4) :
    IsLargestDihedralEdge s i j ↔ i ≠ j ∧ edgeDihedralAngle s i j = maxDihedralAngle s := Iff.rfl
@[simp, grind =] theorem isUniqueLargestDihedralEdge_iff (s : Affine.Simplex ℝ ℝ³ 3)
    (i j : Fin 4) : IsUniqueLargestDihedralEdge s i j ↔
      i ≠ j ∧ ∀ i' j' : Fin 4, i' ≠ j' → ({i', j'} : Finset (Fin 4)) ≠ {i, j} →
        edgeDihedralAngle s i' j' < edgeDihedralAngle s i j := Iff.rfl
theorem IsLargestDihedralEdge.symm {s : Affine.Simplex ℝ ℝ³ 3} {i j : Fin 4}
    (h : IsLargestDihedralEdge s i j) : IsLargestDihedralEdge s j i :=
  ⟨h.1.symm, (edgeDihedralAngle_comm s j i).trans h.2⟩
theorem IsUniqueLargestDihedralEdge.symm {s : Affine.Simplex ℝ ℝ³ 3} {i j : Fin 4}
    (h : IsUniqueLargestDihedralEdge s i j) : IsUniqueLargestDihedralEdge s j i :=
  ⟨h.1.symm, fun i' j' hij' hset ↦ (h.2 i' j' hij' fun heq ↦
    hset (heq.trans (Finset.pair_comm i j))).trans_eq (edgeDihedralAngle_comm s i j)⟩
private lemma finset_pair_eq_cases {i' j' i j : Fin 4} (hi'j' : i' ≠ j')
    (hset : ({i', j'} : Finset (Fin 4)) = {i, j}) : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  have hi' : i' ∈ ({i, j} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_self _ _
  have hj' : j' ∈ ({i, j} : Finset (Fin 4)) :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
    first | exact absurd rfl hi'j' | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
private lemma fin4_quad_rot {k l i j : Fin 4} (h : ({k, l, i, j} : Finset (Fin 4)) = Finset.univ) :
    ({i, j, l, k} : Finset (Fin 4)) = Finset.univ := by
  rw [← h]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩

theorem IsUniqueLargestDihedralEdge.isLargestDihedralEdge {s : Affine.Simplex ℝ ℝ³ 3}
    {i j : Fin 4} (h : IsUniqueLargestDihedralEdge s i j) : IsLargestDihedralEdge s i j := by
  refine ⟨h.1, le_antisymm (edgeDihedralAngle_le_maxDihedralAngle s h.1) ?_⟩
  rw [maxDihedralAngle_le_iff]; intro k l hkl
  obtain ⟨i', j', huniv⟩ := fin4_compl_pair_exists hkl
  have hi'j' : i' ≠ j' := (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
  rw [← s.dihedralAngle_comm l k, ← edgeDihedralAngle_eq_dihedralAngle s (fin4_quad_rot huniv)]
  by_cases hset : ({i', j'} : Finset (Fin 4)) = {i, j}
  · rcases finset_pair_eq_cases hi'j' hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact le_rfl; rw [edgeDihedralAngle_comm s]]
  · exact (h.2 i' j' hi'j' hset).le
theorem exists_isLargestDihedralEdge (s : Affine.Simplex ℝ ℝ³ 3) :
    ∃ i j : Fin 4, IsLargestDihedralEdge s i j := by
  obtain ⟨⟨k, l⟩, hkl_mem, hmax⟩ :=
    Finset.exists_mem_eq_sup' distinctPairFinset_nonempty (fun p ↦ s.dihedralAngle p.1 p.2)
  obtain ⟨i, j, huniv⟩ := fin4_compl_pair_exists (mem_distinctPairFinset.mp hkl_mem)
  refine ⟨i, j, (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2, ?_⟩
  rw [edgeDihedralAngle_eq_dihedralAngle s (fin4_quad_rot huniv), s.dihedralAngle_comm,
    maxDihedralAngle_def, hmax]
theorem isLargestDihedralEdge_reindex_iff (s : Affine.Simplex ℝ ℝ³ 3)
    (e : Fin 4 ≃ Fin 4) (i j : Fin 4) :
    IsLargestDihedralEdge (s.reindex e) i j ↔ IsLargestDihedralEdge s (e.symm i) (e.symm j) := by
  simp [isLargestDihedralEdge_iff, e.symm.injective.ne_iff]
theorem isUniqueLargestDihedralEdge_reindex_iff (s : Affine.Simplex ℝ ℝ³ 3)
    (e : Fin 4 ≃ Fin 4) (i j : Fin 4) : IsUniqueLargestDihedralEdge (s.reindex e) i j ↔
      IsUniqueLargestDihedralEdge s (e.symm i) (e.symm j) := by
  simp only [isUniqueLargestDihedralEdge_iff, e.symm.injective.ne_iff, edgeDihedralAngle_reindex]
  refine and_congr_right fun _ ↦ ⟨fun h i' j' hij' hset ↦ ?_, fun h i' j' hij' hset ↦ ?_⟩
  · simpa using h (e i') (e j') (e.injective.ne hij') fun heq ↦ hset (by
      simpa [Finset.image_insert, Finset.image_singleton] using congrArg (Finset.image e.symm) heq)
  · exact h (e.symm i') (e.symm j') (e.symm.injective.ne hij') fun heq ↦ hset (by
      simpa [Finset.image_insert, Finset.image_singleton] using congrArg (Finset.image e) heq)
theorem isLargestDihedralEdge_map_iff (s : Affine.Simplex ℝ ℝ³ 3) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (i j : Fin 4) : IsLargestDihedralEdge (s.map f.toAffineMap f.injective) i j ↔
      IsLargestDihedralEdge s i j := by simp [isLargestDihedralEdge_iff]
theorem isUniqueLargestDihedralEdge_map_iff (s : Affine.Simplex ℝ ℝ³ 3)
    (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) (i j : Fin 4) :
    IsUniqueLargestDihedralEdge (s.map f.toAffineMap f.injective) i j ↔
      IsUniqueLargestDihedralEdge s i j := by simp [isUniqueLargestDihedralEdge_iff]

/-- Largest-dihedral-angle bisection (LAB) relation: `s₁` and `s₂` are the two subtetrahedra
obtained by cutting `s` along the internal dihedral angle-bisector plane of a largest-dihedral
edge `{s.points i, s.points j}`. -/
def IsLABBisection (s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3) : Prop :=
  ∃ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ ∧
    IsLargestDihedralEdge s i j ∧
    vertexFinset s₁ = {s.points i, s.points j, s.points k, dihedralBisectorPoint s k l} ∧
    vertexFinset s₂ = {s.points i, s.points j, dihedralBisectorPoint s k l, s.points l}

/-- Tie-free largest-dihedral-angle bisection relation: `s₁` and `s₂` are the two LAB children
of `s` along a strictly unique largest-dihedral edge `{s.points i, s.points j}`. -/
def IsTieFreeLABBisection (s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3) : Prop :=
  ∃ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ ∧
    IsUniqueLargestDihedralEdge s i j ∧
    vertexFinset s₁ = {s.points i, s.points j, s.points k, dihedralBisectorPoint s k l} ∧
    vertexFinset s₂ = {s.points i, s.points j, dihedralBisectorPoint s k l, s.points l}

theorem IsTieFreeLABBisection.isLABBisection {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3}
    (h : IsTieFreeLABBisection s s₁ s₂) : IsLABBisection s s₁ s₂ :=
  let ⟨i, j, k, l, huniv, huniq, h₁, h₂⟩ := h
  ⟨i, j, k, l, huniv, huniq.isLargestDihedralEdge, h₁, h₂⟩
theorem IsLABBisection.symm {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} (h : IsLABBisection s s₁ s₂) :
    IsLABBisection s s₂ s₁ :=
  let ⟨i, j, k, l, huniv, hlargest, h₁, h₂⟩ := h
  ⟨i, j, l, k, finset_quad_swap_last i j k l ▸ huniv, hlargest,
    by rw [h₂, dihedralBisectorPoint_comm s l k, finset_quad_swap_last],
    by rw [h₁, dihedralBisectorPoint_comm s l k, finset_quad_swap_last]⟩
theorem IsTieFreeLABBisection.symm {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3}
    (h : IsTieFreeLABBisection s s₁ s₂) : IsTieFreeLABBisection s s₂ s₁ :=
  let ⟨i, j, k, l, huniv, huniq, h₁, h₂⟩ := h
  ⟨i, j, l, k, finset_quad_swap_last i j k l ▸ huniv, huniq,
    by rw [h₂, dihedralBisectorPoint_comm s l k, finset_quad_swap_last],
    by rw [h₁, dihedralBisectorPoint_comm s l k, finset_quad_swap_last]⟩
theorem exists_isLABBisection (s : Affine.Simplex ℝ ℝ³ 3) :
    ∃ s₁ s₂ : Affine.Simplex ℝ ℝ³ 3, IsLABBisection s s₁ s₂ := by
  obtain ⟨i, j, hlargest⟩ := exists_isLargestDihedralEdge s
  obtain ⟨k, l, huniv⟩ := fin4_compl_pair_exists hlargest.1
  have hkl : k ≠ l := (fin4_quadruple_eq_univ_iff.mp huniv).2.2.2.2.2
  let p := dihedralBisectorPoint s k l; have hp := dihedralBisectorPoint_mem_openSegment s k l
  refine ⟨replaceVertex s l p hkl hp,
    replaceVertex s k p hkl.symm (openSegment_symm ℝ (s.points k) (s.points l) ▸ hp),
    i, j, k, l, huniv, hlargest, ?_, ?_⟩
  · rw [← Finset.coe_inj]; simpa [p] using coe_vertexFinset_replaceVertex s huniv hkl hp
  · rw [← Finset.coe_inj, Finset.coe_insert, Finset.coe_insert, Finset.coe_insert,
      Finset.coe_singleton, coe_vertexFinset_replaceVertex s
        (finset_quad_swap_last i j k l ▸ huniv) hkl.symm _, set_quad_swap_last]
theorem IsLABBisection.union_closedSimplex {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3}
    (h : IsLABBisection s s₁ s₂) : s₁.closedSimplex ∪ s₂.closedSimplex = s.closedSimplex := by
  obtain ⟨i, j, k, l, huniv, -, h₁, h₂⟩ := h
  have h₁' : (vertexFinset s₁ : Set ℝ³) =
      {s.points i, s.points j, s.points k, dihedralBisectorPoint s k l} := by rw [h₁]; simp
  have h₂' : (vertexFinset s₂ : Set ℝ³) =
      {s.points i, s.points j, dihedralBisectorPoint s k l, s.points l} := by rw [h₂]; simp
  rw [closedSimplex_eq_convexHull_vertexFinset s₁, closedSimplex_eq_convexHull_vertexFinset s₂,
    closedSimplex_eq_convexHull_vertexFinset s, h₁', h₂', vertexFinset_eq_quad s huniv]
  exact convexHull_subtetrahedra_union s huniv (dihedralBisectorPoint_mem_openSegment s k l)

theorem IsLABBisection.vertexFinset_ne {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3}
    (h : IsLABBisection s s₁ s₂) : vertexFinset s₁ ≠ vertexFinset s₂ := by
  obtain ⟨i, j, k, l, huniv, -, h₁, h₂⟩ := h
  obtain ⟨_, hik, _, hjk, _, hkl⟩ := fin4_quadruple_eq_univ_iff.mp huniv
  intro heq; have hk_mem : s.points k ∈ vertexFinset s₂ := by rw [← heq, h₁]; simp
  rw [h₂] at hk_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
  rcases hk_mem with hki | hkj | hkp | hkl_pt
  · exact hik (s.independent.injective hki).symm
  · exact hjk (s.independent.injective hkj).symm
  · have hopen := dihedralBisectorPoint_mem_openSegment s k l
    rw [← hkp, left_mem_openSegment_iff] at hopen; exact hkl (s.independent.injective hopen)
  · exact hkl (s.independent.injective hkl_pt)
@[simp] theorem isLABBisection_reindex_left_iff {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3}
    (e : Fin 4 ≃ Fin 4) : IsLABBisection (s.reindex e) s₁ s₂ ↔ IsLABBisection s s₁ s₂ :=
  ⟨fun ⟨i, j, k, l, huniv, hlargest, h₁, h₂⟩ ↦ ⟨e.symm i, e.symm j, e.symm k, e.symm l,
      fin4_quad_image e.symm huniv, (isLargestDihedralEdge_reindex_iff s e i j).mp hlargest,
      by simpa [dihedralBisectorPoint_reindex] using h₁,
      by simpa [dihedralBisectorPoint_reindex] using h₂⟩,
    fun ⟨i, j, k, l, huniv, hlargest, h₁, h₂⟩ ↦ ⟨e i, e j, e k, e l, fin4_quad_image e huniv,
      by simpa [isLargestDihedralEdge_reindex_iff] using hlargest,
      by simpa [dihedralBisectorPoint_reindex] using h₁,
      by simpa [dihedralBisectorPoint_reindex] using h₂⟩⟩
@[simp] theorem isTieFreeLABBisection_reindex_left_iff {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3}
    (e : Fin 4 ≃ Fin 4) :
    IsTieFreeLABBisection (s.reindex e) s₁ s₂ ↔ IsTieFreeLABBisection s s₁ s₂ :=
  ⟨fun ⟨i, j, k, l, huniv, huniq, h₁, h₂⟩ ↦ ⟨e.symm i, e.symm j, e.symm k, e.symm l,
      fin4_quad_image e.symm huniv, (isUniqueLargestDihedralEdge_reindex_iff s e i j).mp huniq,
      by simpa [dihedralBisectorPoint_reindex] using h₁,
      by simpa [dihedralBisectorPoint_reindex] using h₂⟩,
    fun ⟨i, j, k, l, huniv, huniq, h₁, h₂⟩ ↦ ⟨e i, e j, e k, e l, fin4_quad_image e huniv,
      by rw [isUniqueLargestDihedralEdge_reindex_iff]; simpa using huniq,
      by simpa [dihedralBisectorPoint_reindex] using h₁,
      by simpa [dihedralBisectorPoint_reindex] using h₂⟩⟩
@[simp] theorem isLABBisection_map_iff {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) :
    IsLABBisection (s.map f.toAffineMap f.injective) (s₁.map f.toAffineMap f.injective)
      (s₂.map f.toAffineMap f.injective) ↔ IsLABBisection s s₁ s₂ := by
  classical
  let g : ℝ³ ↪ ℝ³ := ⟨f.toAffineMap, f.injective⟩
  exact ⟨fun ⟨i, j, k, l, huniv, hlargest, h₁, h₂⟩ ↦
      ⟨i, j, k, l, huniv, (isLargestDihedralEdge_map_iff s f i j).mp hlargest,
        Finset.map_injective g (by simpa [g, vertexFinset_map, dihedralBisectorPoint_map] using h₁),
        Finset.map_injective g
          (by simpa [g, vertexFinset_map, dihedralBisectorPoint_map] using h₂)⟩,
    fun ⟨i, j, k, l, huniv, hlargest, h₁, h₂⟩ ↦
      ⟨i, j, k, l, huniv, (isLargestDihedralEdge_map_iff s f i j).mpr hlargest,
        by simpa [g, vertexFinset_map, dihedralBisectorPoint_map] using congrArg (Finset.map g) h₁,
        by simpa [g, vertexFinset_map, dihedralBisectorPoint_map] using congrArg (Finset.map g) h₂⟩⟩
@[simp] theorem isTieFreeLABBisection_map_iff {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3}
    (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) :
    IsTieFreeLABBisection (s.map f.toAffineMap f.injective) (s₁.map f.toAffineMap f.injective)
      (s₂.map f.toAffineMap f.injective) ↔ IsTieFreeLABBisection s s₁ s₂ := by
  classical
  let g : ℝ³ ↪ ℝ³ := ⟨f.toAffineMap, f.injective⟩
  exact ⟨fun ⟨i, j, k, l, huniv, huniq, h₁, h₂⟩ ↦
      ⟨i, j, k, l, huniv, (isUniqueLargestDihedralEdge_map_iff s f i j).mp huniq,
        Finset.map_injective g (by simpa [g, vertexFinset_map, dihedralBisectorPoint_map] using h₁),
        Finset.map_injective g
          (by simpa [g, vertexFinset_map, dihedralBisectorPoint_map] using h₂)⟩,
    fun ⟨i, j, k, l, huniv, huniq, h₁, h₂⟩ ↦
      ⟨i, j, k, l, huniv, (isUniqueLargestDihedralEdge_map_iff s f i j).mpr huniq,
        by simpa [g, vertexFinset_map, dihedralBisectorPoint_map] using congrArg (Finset.map g) h₁,
        by simpa [g, vertexFinset_map, dihedralBisectorPoint_map] using congrArg (Finset.map g) h₂⟩⟩

/-- **Uniqueness of LAB children under a strictly unique largest dihedral edge**: if `{i, j}` is
the unique largest dihedral edge of `s` and `IsLABBisection s s₁ s₂` holds, then `(s₁, s₂)` has the
same unordered pair of vertex finsets as the bisection along `{i, j}`. -/
theorem IsUniqueLargestDihedralEdge.vertexFinset_eq_or_eq_of_isLABBisection
    {s s₁ s₂ : Affine.Simplex ℝ ℝ³ 3} {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ)
    (huniq : IsUniqueLargestDihedralEdge s i j) (hlab : IsLABBisection s s₁ s₂) :
    (vertexFinset s₁ = {s.points i, s.points j, s.points k, dihedralBisectorPoint s k l} ∧
        vertexFinset s₂ = {s.points i, s.points j, dihedralBisectorPoint s k l, s.points l}) ∨
      (vertexFinset s₁ = {s.points i, s.points j, dihedralBisectorPoint s k l, s.points l} ∧
        vertexFinset s₂ = {s.points i, s.points j, s.points k, dihedralBisectorPoint s k l}) := by
  obtain ⟨i', j', k', l', huniv', hlargest', h₁, h₂⟩ := hlab
  have hset_eq : ({i', j'} : Finset (Fin 4)) = {i, j} := by
    by_contra hne; have hlt := huniq.2 i' j' hlargest'.1 hne
    rw [hlargest'.2] at hlt; linarith [edgeDihedralAngle_le_maxDihedralAngle s huniq.1]
  have hij_pair := finset_pair_eq_cases hlargest'.1 hset_eq
  have hkl_set : ({k', l'} : Finset (Fin 4)) = {k, l} := by
    have hdisj : ∀ m, m ∈ ({k', l'} : Finset (Fin 4)) ↔ m ∉ ({i', j'} : Finset (Fin 4)) := by
      obtain ⟨_, hi'k', hi'l', hj'k', hj'l', -⟩ := fin4_quadruple_eq_univ_iff.mp huniv'
      intro m; have hm : m ∈ ({i', j', k', l'} : Finset (Fin 4)) := huniv'.symm ▸ Finset.mem_univ m
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      exact ⟨by rintro (rfl | rfl) <;> simp [hi'k'.symm, hj'k'.symm, hi'l'.symm, hj'l'.symm],
        fun hn ↦ by rcases hm with rfl | rfl | rfl | rfl <;> tauto⟩
    have hdisj2 : ∀ m, m ∈ ({k, l} : Finset (Fin 4)) ↔ m ∉ ({i, j} : Finset (Fin 4)) := by
      obtain ⟨_, hik, hil, hjk, hjl, -⟩ := fin4_quadruple_eq_univ_iff.mp huniv
      intro m; have hm : m ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ m
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      exact ⟨by rintro (rfl | rfl) <;> simp [hik.symm, hjk.symm, hil.symm, hjl.symm],
        fun hn ↦ by rcases hm with rfl | rfl | rfl | rfl <;> tauto⟩
    ext m; rw [hdisj, hdisj2, hset_eq]
  rcases finset_pair_eq_cases (fin4_quadruple_eq_univ_iff.mp huniv').2.2.2.2.2 hkl_set with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; rcases hij_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h₁, h₂⟩
    · exact ⟨by rw [h₁, finset_quad_swap_first], by rw [h₂, finset_quad_swap_first]⟩
  · right; rcases hij_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by rw [h₁, dihedralBisectorPoint_comm s k' l', finset_quad_swap_last],
        by rw [h₂, dihedralBisectorPoint_comm s k' l', finset_quad_swap_last]⟩
    · exact ⟨by rw [h₁, dihedralBisectorPoint_comm s k' l', finset_quad_swap_first,
          finset_quad_swap_last],
        by rw [h₂, dihedralBisectorPoint_comm s k' l', finset_quad_swap_first,
          finset_quad_swap_last]⟩
end LargestDihedralBisection

end Papers.arxiv_2609_18788
