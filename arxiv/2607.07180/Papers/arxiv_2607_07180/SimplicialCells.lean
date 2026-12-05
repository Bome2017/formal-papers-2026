module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Papers.arxiv_2607_07180.SemialgebraicHomeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Monoid
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# Simplicial Open-Cell Decomposition and Semialgebraic Cube Homeomorphisms

Formalization of the open-simplex partition of geometric simplicial complexes, semialgebraicity
and compactness of finite simplicial complexes, explicit semialgebraic homeomorphisms from
relatively open simplices to open unit cubes `(0, 1)^d`, and the Euclidean realization of finite
abstract simplicial complexes on `Fin m` (`arXiv:2607.07180`, Section 5, Corollary 5.3,
lines 855--884).

## Main declarations

- **Open simplices & complex partition**: `geomOpenSimplex`, `geomOpenSimplex_subset_convexHull`,
  `convexHull_eq_biUnion_geomOpenSimplex`, `space_eq_biUnion_geomOpenSimplex`,
  `pairwiseDisjoint_geomOpenSimplex`, `existsUnique_face_mem_geomOpenSimplex`,
  `isCompact_space_of_finite`.
- **Standard open simplex & stick-breaking**: `stdOpenSimplex`, `stdClosedSimplex`,
  `isSemialgebraic_stdOpenSimplex`, `isCompact_stdClosedSimplex`,
  `openCubeHomeomorphStdOpenSimplex`,
  `isSemialgebraicHomeomorph_openCubeHomeomorphStdOpenSimplex`,
  `stdOpenSimplexHomeomorphOpenCube`,
  `isSemialgebraicHomeomorph_stdOpenSimplexHomeomorphOpenCube`.
- **Geometric open simplices**: `isSemialgebraic_geomOpenSimplex`,
  `isSemialgebraic_space_of_finite`, `geomOpenSimplexHomeomorphOpenCube`,
  `isSemialgebraicHomeomorph_geomOpenSimplexHomeomorphOpenCube`.
- **Abstract complexes on `Fin m`**: `realizationCoordEmb`, `abstractAsGeomSimplicialComplex`,
  `abstractAsGeomSimplicialComplex_space_eq_range`, `realizationHomeomorphSpace`,
  `image_support_eq_geomOpenSimplex`, `abstractAsGeomSimplicialComplex_space_eq_biUnion`,
  `pairwiseDisjoint_geomOpenSimplex_abstractAsGeomSimplicialComplex`.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 5,
lines 855--884, Corollary 5.3 `\label{cor:compact-simplicial-euler-characteristic}`).
Source discrepancies: none.
-/

public section

open Finset MvPolynomial Set Topology

namespace Papers.arxiv_2607_07180

/-! ### Section 1: Relatively Open Simplices and Simplicial Complex Partition -/

section OpenSimplices

/-- The relatively open simplex spanned by a finite set of vertices `σ` in a real vector space:
the set of strict convex combinations of the vertices of `σ`. -/
@[expose] def geomOpenSimplex {E : Type*} [AddCommGroup E] [Module ℝ E] (σ : Finset E) :
    Set E :=
  {x : E | ∃ w : E → ℝ, (∀ v ∈ σ, 0 < w v) ∧ (∀ v ∉ σ, w v = 0) ∧
    ∑ v ∈ σ, w v = 1 ∧ ∑ v ∈ σ, w v • v = x}

theorem geomOpenSimplex_def {E : Type*} [AddCommGroup E] [Module ℝ E] (σ : Finset E) :
    geomOpenSimplex σ = {x : E | ∃ w : E → ℝ, (∀ v ∈ σ, 0 < w v) ∧ (∀ v ∉ σ, w v = 0) ∧
      ∑ v ∈ σ, w v = 1 ∧ ∑ v ∈ σ, w v • v = x} := rfl

@[simp, grind =] theorem mem_geomOpenSimplex_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {σ : Finset E} {x : E} :
    x ∈ geomOpenSimplex σ ↔ ∃ w : E → ℝ, (∀ v ∈ σ, 0 < w v) ∧ (∀ v ∉ σ, w v = 0) ∧
      ∑ v ∈ σ, w v = 1 ∧ ∑ v ∈ σ, w v • v = x :=
  Iff.rfl

@[simp] theorem geomOpenSimplex_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    geomOpenSimplex (∅ : Finset E) = ∅ := by
  ext x; simp

@[simp] theorem geomOpenSimplex_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E) :
    geomOpenSimplex ({p} : Finset E) = {p} := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨w, _, _, hsum, hcomb⟩
    simp only [sum_singleton] at hsum hcomb
    rw [Set.mem_singleton_iff, ← hcomb, hsum, one_smul]
  · rintro rfl
    classical
    refine ⟨fun v ↦ if v = x then 1 else 0, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Every relatively open simplex lies inside the closed convex hull of its vertices. -/
theorem geomOpenSimplex_subset_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (σ : Finset E) : geomOpenSimplex σ ⊆ convexHull ℝ (σ : Set E) := by
  rintro x ⟨w, hpos, _, hsum, hcomb⟩
  exact Finset.mem_convexHull'.mpr ⟨w, fun v hv ↦ (hpos v hv).le, hsum, hcomb⟩

/-- The barycenter of a nonempty finite vertex set lies in its relatively open simplex. -/
theorem geomOpenSimplex_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E] {σ : Finset E}
    (hσ : σ.Nonempty) : (geomOpenSimplex σ).Nonempty := by
  classical
  have hcard : (0 : ℝ) < σ.card := by exact_mod_cast hσ.card_pos
  refine ⟨∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v,
    fun v ↦ if v ∈ σ then (σ.card : ℝ)⁻¹ else 0, ?_, ?_, ?_, ?_⟩
  · intro v hv; simp [hv, hcard]
  · intro v hv; simp [hv]
  · rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard.ne']
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [hv]

/-- Characterization of `geomOpenSimplex σ` via any enumeration `e : Fin (d + 1) ≃ σ`. -/
theorem mem_geomOpenSimplex_of_equiv {E : Type*} [AddCommGroup E] [Module ℝ E] {σ : Finset E}
    {d : ℕ} (e : Fin (d + 1) ≃ σ) {x : E} :
    x ∈ geomOpenSimplex σ ↔ ∃ u : Fin (d + 1) → ℝ,
      (∀ i, 0 < u i) ∧ ∑ i, u i = 1 ∧ ∑ i, u i • (e i : E) = x := by
  classical
  constructor
  · rintro ⟨w, hpos, _, hsum, hcomb⟩
    refine ⟨fun i ↦ w (e i), fun i ↦ hpos _ (e i).2, ?_, ?_⟩
    · rw [Fintype.sum_equiv e (fun i ↦ w (e i)) (fun a : σ ↦ w a.1) fun _ ↦ rfl,
        Finset.sum_coe_sort σ w]
      exact hsum
    · rw [Fintype.sum_equiv e (fun i ↦ w (e i) • (e i : E)) (fun a : σ ↦ w a.1 • a.1)
          fun _ ↦ rfl, Finset.sum_coe_sort σ (fun v ↦ w v • v)]
      exact hcomb
  · rintro ⟨u, hpos, hsum, hcomb⟩
    refine ⟨fun v ↦ if hv : v ∈ σ then u (e.symm ⟨v, hv⟩) else 0,
      fun v hv ↦ by simpa [hv] using hpos _, fun v hv ↦ by simp [hv], ?_, ?_⟩
    · rw [← Finset.sum_coe_sort σ,
        Fintype.sum_equiv e.symm
          (fun a : σ ↦ if hv : a.1 ∈ σ then u (e.symm ⟨a.1, hv⟩) else 0) u
          fun a ↦ by simp [a.2]]
      exact hsum
    · rw [← Finset.sum_coe_sort σ (fun v ↦ (if hv : v ∈ σ then u (e.symm ⟨v, hv⟩) else 0) • v),
        Fintype.sum_equiv e.symm
          (fun a : σ ↦ (if hv : a.1 ∈ σ then u (e.symm ⟨a.1, hv⟩) else 0) • a.1)
          (fun i ↦ u i • (e i : E))
          fun a ↦ by simp [a.2]]
      exact hcomb

/-- A point of an `Affine.Simplex` lies in `geomOpenSimplex` of its vertex set iff it lies in
`s.setInterior (Set.Ioi 0)`. -/
theorem geomOpenSimplex_eq_setInterior_Ioi {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (s : Affine.Simplex ℝ E d) :
    geomOpenSimplex (Finset.univ.map ⟨s.points, s.independent.injective⟩) =
      s.setInterior (Set.Ioi 0) := by
  classical
  let σ : Finset E := Finset.univ.map ⟨s.points, s.independent.injective⟩
  let e : Fin (d + 1) ≃ σ := Equiv.ofBijective
    (fun i ↦ ⟨s.points i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h ↦ s.independent.injective (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ by
       obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
       exact ⟨i, Subtype.ext hi⟩⟩
  ext x
  rw [mem_geomOpenSimplex_of_equiv e]
  constructor
  · rintro ⟨u, hpos, hsum, hcomb⟩
    refine ⟨u, hsum, hpos, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum]
    exact hcomb
  · rintro ⟨u, hsum, hpos, hcomb⟩
    refine ⟨u, hpos, hsum, ?_⟩
    rw [← Finset.univ.affineCombination_eq_linear_combination _ _ hsum]
    exact hcomb

/-- For positive dimension `d ≠ 0`, `geomOpenSimplex` of the vertices of an `Affine.Simplex`
coincides with `Affine.Simplex.interior`. -/
theorem geomOpenSimplex_eq_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    geomOpenSimplex (Finset.univ.map ⟨s.points, s.independent.injective⟩) = s.interior := by
  classical
  rw [geomOpenSimplex_eq_setInterior_Ioi]
  ext x
  constructor
  · rintro ⟨u, hsum, hpos, rfl⟩
    rw [Affine.Simplex.affineCombination_mem_interior_iff hsum]
    intro i
    refine ⟨hpos i, ?_⟩
    have : Nontrivial (Fin (d + 1)) :=
      Fin.nontrivial_iff_two_le.mpr (Nat.succ_le_succ (Nat.pos_of_ne_zero (NeZero.ne d)))
    obtain ⟨j, hj⟩ := exists_ne i
    have hlt := Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j)
      (hpos j) (fun k _ _ ↦ (hpos k).le)
    linarith
  · rintro ⟨u, hsum, hIoo, rfl⟩
    exact ⟨u, hsum, fun i ↦ (hIoo i).1, rfl⟩

/-- A closed convex hull of a finset `σ` is the union of the relatively open simplices of its
nonempty subsets. -/
theorem convexHull_eq_biUnion_geomOpenSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (σ : Finset E) :
    convexHull ℝ (σ : Set E) =
      ⋃ τ ∈ σ.powerset.filter Finset.Nonempty, geomOpenSimplex τ := by
  classical
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro hx
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
    let τ : Finset E := σ.filter (fun v ↦ w v ≠ 0)
    have hτsub : τ ⊆ σ := Finset.filter_subset _ _
    have hτne : τ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hzero : ∀ v ∈ σ, w v = 0 := fun v hv ↦ by
        by_contra hne
        have hvτ : v ∈ τ := Finset.mem_filter.mpr ⟨hv, hne⟩
        rw [h] at hvτ
        exact Finset.notMem_empty v hvτ
      rw [Finset.sum_eq_zero hzero] at hw1
      exact zero_ne_one hw1
    refine ⟨τ, ⟨hτsub, hτne⟩, fun v ↦ if v ∈ τ then w v else 0, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      simp only [hv, ↓reduceIte]
      exact lt_of_le_of_ne (hw0 v hv'.1) hv'.2.symm
    · intro v hv; simp [hv]
    · rw [← hw1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      by_cases h : w v = 0 <;> simp [τ, hv, h]
    · rw [← hwx]
      calc
        ∑ v ∈ τ, (if v ∈ τ then w v else 0) • v = ∑ v ∈ τ, w v • v :=
          Finset.sum_congr rfl fun v hv ↦ by simp [hv]
        _ = ∑ v ∈ σ, (if w v ≠ 0 then w v • v else 0) := by simp [τ, Finset.sum_filter]
        _ = ∑ v ∈ σ, w v • v := Finset.sum_congr rfl fun v _ ↦ by
          by_cases h : w v = 0 <;> simp [h]
  · rintro ⟨τ, ⟨hτsub, _⟩, hx⟩
    exact convexHull_mono (Finset.coe_subset.mpr hτsub) (geomOpenSimplex_subset_convexHull τ hx)

/-- Every relatively open simplex of a face of `K` lies in `K.space`. -/
theorem geomOpenSimplex_subset_space {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces) :
    geomOpenSimplex s ⊆ K.space :=
  (geomOpenSimplex_subset_convexHull s).trans (K.convexHull_subset_space hs)

/-- Membership in `K.space` is equivalent to membership in `geomOpenSimplex s` for some face
`s ∈ K.faces`. -/
theorem mem_space_iff_exists_geomOpenSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {x : E} :
    x ∈ K.space ↔ ∃ s ∈ K.faces, x ∈ geomOpenSimplex s := by
  constructor
  · intro hx
    rw [Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨σ, hσ, hxσ⟩ := hx
    rw [convexHull_eq_biUnion_geomOpenSimplex] at hxσ
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset] at hxσ
    obtain ⟨τ, ⟨hτsub, hτne⟩, hxτ⟩ := hxσ
    exact ⟨τ, K.down_closed hσ hτsub hτne, hxτ⟩
  · rintro ⟨s, hs, hxs⟩
    exact geomOpenSimplex_subset_space hs hxs

/-- The underlying space of a geometric simplicial complex is the union of its relatively open
simplices. -/
theorem space_eq_biUnion_geomOpenSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) :
    K.space = ⋃ s ∈ K.faces, geomOpenSimplex s := by
  ext x; simp [mem_space_iff_exists_geomOpenSimplex]

private lemma subset_of_mem_geomOpenSimplex_and_convexHull {E : Type*} [AddCommGroup E]
    [Module ℝ E] {a u : Finset E} (ha : AffineIndependent ℝ ((↑) : a → E)) (hua : u ⊆ a)
    {x : E} (hxa : x ∈ geomOpenSimplex a) (hxu : x ∈ convexHull ℝ (u : Set E)) : a ⊆ u := by
  classical
  obtain ⟨w, hpos, _, hsum, hcomb⟩ := hxa
  obtain ⟨w', _, hw'1, hw'x⟩ := Finset.mem_convexHull'.mp hxu
  let w₀ : E → ℝ := fun v ↦ if v ∈ u then w' v else 0
  have hfilt : a.filter (· ∈ u) = u := by
    ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv ↦ hua hv
  have hsum1 : ∑ i : a, w i.1 = 1 := by rw [Finset.sum_coe_sort a w]; exact hsum
  have hw₀1 : ∑ i : a, w₀ i.1 = 1 := by
    rw [Finset.sum_coe_sort a w₀]
    dsimp only [w₀]
    rw [← Finset.sum_filter, hfilt]
    exact hw'1
  have hcomb1 : Finset.univ.affineCombination ℝ ((↑) : a → E) (fun i ↦ w i.1) = x := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum1,
      Finset.sum_coe_sort a (fun v ↦ w v • v)]
    exact hcomb
  have hcomb2 : Finset.univ.affineCombination ℝ ((↑) : a → E) (fun i ↦ w₀ i.1) = x := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw₀1,
      Finset.sum_coe_sort a (fun v ↦ w₀ v • v)]
    have hsum_eq : ∑ v ∈ a, w₀ v • v = ∑ v ∈ a, if v ∈ u then w' v • v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by dsimp only [w₀]; split_ifs <;> simp
    rw [hsum_eq, ← Finset.sum_filter, hfilt]
    exact hw'x
  have heq : (fun i : a ↦ w i.1) = (fun i : a ↦ w₀ i.1) :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ ((↑) : a → E)).mp ha
      _ _ hsum1 hw₀1 (hcomb1.trans hcomb2.symm)
  intro v hv
  have hvpos : 0 < w₀ v := by
    have hvi : w v = w₀ v := congrFun heq ⟨v, hv⟩
    rw [← hvi]; exact hpos v hv
  by_contra hvu
  simp [w₀, hvu] at hvpos

/-- Distinct faces of a geometric simplicial complex have disjoint relatively open simplices. -/
theorem disjoint_geomOpenSimplex_of_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {s t : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (hne : s ≠ t) :
    Disjoint (geomOpenSimplex s) (geomOpenSimplex t) := by
  classical
  rw [Set.disjoint_left]
  intro x hxs hxt
  have hxinter : x ∈ convexHull ℝ (↑(s ∩ t) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    exact ⟨geomOpenSimplex_subset_convexHull s hxs, geomOpenSimplex_subset_convexHull t hxt⟩
  have hst : s ⊆ s ∩ t :=
    subset_of_mem_geomOpenSimplex_and_convexHull (K.indep hs) Finset.inter_subset_left hxs hxinter
  have hts : t ⊆ s ∩ t :=
    subset_of_mem_geomOpenSimplex_and_convexHull (K.indep ht) Finset.inter_subset_right
      hxt hxinter
  exact hne (Finset.Subset.antisymm (hst.trans Finset.inter_subset_right)
    (hts.trans Finset.inter_subset_left))

/-- The relatively open simplices of a geometric simplicial complex are pairwise disjoint. -/
theorem pairwiseDisjoint_geomOpenSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) :
    K.faces.PairwiseDisjoint geomOpenSimplex :=
  fun _ hs _ ht hne ↦ disjoint_geomOpenSimplex_of_ne hs ht hne

/-- Every point of `K.space` belongs to the relatively open simplex of a unique face of `K`. -/
theorem existsUnique_face_mem_geomOpenSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) :
    ∃! s : Finset E, s ∈ K.faces ∧ x ∈ geomOpenSimplex s := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff_exists_geomOpenSimplex.mp hx
  refine ⟨s, ⟨hs, hxs⟩, fun t ⟨ht, hxt⟩ ↦ ?_⟩
  by_contra hne
  exact (disjoint_geomOpenSimplex_of_ne ht hs hne).notMem_of_mem_left hxt hxs

/-- The underlying space of a finite geometric simplicial complex in a normed vector space is
compact. -/
theorem isCompact_space_of_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) : IsCompact K.space := by
  rw [Geometry.SimplicialComplex.space]
  exact hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ

end OpenSimplices

/-! ### Section 2: Standard Open Simplex and Stick-Breaking Homeomorphism -/

section StickBreaking

/-- The standard open `d`-simplex `{u ∈ ℝ^{d+1} | (∀ i, 0 < u i) ∧ ∑ i, u i = 1}`. -/
@[expose] def stdOpenSimplex (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {u : Fin (d + 1) → ℝ | (∀ i : Fin (d + 1), 0 < u i) ∧ ∑ i : Fin (d + 1), u i = 1}

theorem stdOpenSimplex_def (d : ℕ) :
    stdOpenSimplex d =
      {u : Fin (d + 1) → ℝ | (∀ i : Fin (d + 1), 0 < u i) ∧ ∑ i : Fin (d + 1), u i = 1} :=
  rfl

@[simp, grind =] theorem mem_stdOpenSimplex_iff {d : ℕ} {u : Fin (d + 1) → ℝ} :
    u ∈ stdOpenSimplex d ↔ (∀ i : Fin (d + 1), 0 < u i) ∧ ∑ i : Fin (d + 1), u i = 1 :=
  Iff.rfl

/-- The standard closed `d`-simplex `{u ∈ ℝ^{d+1} | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}`. -/
@[expose] def stdClosedSimplex (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {u : Fin (d + 1) → ℝ | (∀ i : Fin (d + 1), 0 ≤ u i) ∧ ∑ i : Fin (d + 1), u i = 1}

theorem stdClosedSimplex_def (d : ℕ) :
    stdClosedSimplex d =
      {u : Fin (d + 1) → ℝ | (∀ i : Fin (d + 1), 0 ≤ u i) ∧ ∑ i : Fin (d + 1), u i = 1} :=
  rfl

@[simp, grind =] theorem mem_stdClosedSimplex_iff {d : ℕ} {u : Fin (d + 1) → ℝ} :
    u ∈ stdClosedSimplex d ↔ (∀ i : Fin (d + 1), 0 ≤ u i) ∧ ∑ i : Fin (d + 1), u i = 1 :=
  Iff.rfl

/-- Every standard open simplex `stdOpenSimplex d` is semialgebraic. -/
theorem isSemialgebraic_stdOpenSimplex (d : ℕ) :
    TauCeti.IsSemialgebraic (stdOpenSimplex d) := by
  have heq : stdOpenSimplex d =
      (⋂ i : Fin (d + 1), {u : Fin (d + 1) → ℝ | eval u 0 < eval u (X i)}) ∩
        {u : Fin (d + 1) → ℝ | eval u (∑ i : Fin (d + 1), X i) = eval u 1} := by
    ext u; simp [stdOpenSimplex_def, map_sum]
  rw [heq]
  exact (TauCeti.IsSemialgebraic.iInter fun i ↦
    TauCeti.isSemialgebraic_eval_lt 0 (X i)).inter
    (TauCeti.isSemialgebraic_eval_eq (∑ i : Fin (d + 1), X i) 1)

/-- Every standard closed simplex `stdClosedSimplex d` is semialgebraic. -/
theorem isSemialgebraic_stdClosedSimplex (d : ℕ) :
    TauCeti.IsSemialgebraic (stdClosedSimplex d) := by
  have heq : stdClosedSimplex d =
      (⋂ i : Fin (d + 1), {u : Fin (d + 1) → ℝ | eval u 0 ≤ eval u (X i)}) ∩
        {u : Fin (d + 1) → ℝ | eval u (∑ i : Fin (d + 1), X i) = eval u 1} := by
    ext u; simp [stdClosedSimplex_def, map_sum]
  rw [heq]
  exact (TauCeti.IsSemialgebraic.iInter fun i ↦
    TauCeti.isSemialgebraic_eval_le 0 (X i)).inter
    (TauCeti.isSemialgebraic_eval_eq (∑ i : Fin (d + 1), X i) 1)

/-- Every standard closed simplex `stdClosedSimplex d` is compact. -/
theorem isCompact_stdClosedSimplex (d : ℕ) : IsCompact (stdClosedSimplex d) := by
  have hclosed : IsClosed (stdClosedSimplex d) := by
    have heq : stdClosedSimplex d =
        (⋂ i : Fin (d + 1), {u : Fin (d + 1) → ℝ | 0 ≤ u i}) ∩
          {u : Fin (d + 1) → ℝ | ∑ i : Fin (d + 1), u i = 1} := by
      ext u; simp [stdClosedSimplex_def]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
  have hsub : stdClosedSimplex d ⊆ Set.univ.pi fun _ : Fin (d + 1) ↦ Set.Icc (0 : ℝ) 1 := by
    intro u hu i _
    refine ⟨hu.1 i, ?_⟩
    rw [← hu.2]
    exact Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private def prefixProd {d : ℕ} (v : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∏ l : Fin d, if (l : ℕ) < k then 1 - v l else 1

private lemma prefixProd_zero {d : ℕ} (v : Fin d → ℝ) : prefixProd v 0 = 1 := by
  simp [prefixProd]

private lemma prefixProd_succ {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    prefixProd v (j.1 + 1) = (1 - v j) * prefixProd v j.1 := by
  have heq : ∀ l : Fin d,
      (if (l : ℕ) < j.1 + 1 then 1 - v l else 1) =
        (if l = j then 1 - v j else 1) * (if (l : ℕ) < j.1 then 1 - v l else 1) := by
    intro l
    by_cases hlj : l = j
    · subst hlj; simp
    · have hne : (l : ℕ) ≠ j.1 := fun h ↦ hlj (Fin.ext h)
      have hlt : (l : ℕ) < j.1 + 1 ↔ (l : ℕ) < j.1 := by omega
      simp [hlj, hlt]
  simp only [prefixProd]
  rw [Finset.prod_congr rfl fun l _ ↦ heq l, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ j (fun _ ↦ 1 - v j)]
  simp

private lemma prefixProd_pos {d : ℕ} {v : Fin d → ℝ} (hv : v ∈ openCube d) (k : ℕ) :
    0 < prefixProd v k := by
  refine Finset.prod_pos fun l _ ↦ ?_
  split_ifs
  · exact sub_pos.mpr ((mem_openCube_iff.mp hv l).2)
  · exact zero_lt_one

private def fromCube {d : ℕ} (v : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.lastCases (prefixProd v d) (fun j ↦ v j * prefixProd v j.1)

private noncomputable def fromCubePoly (d : ℕ) (i : Fin (d + 1)) : MvPolynomial (Fin d) ℝ :=
  Fin.lastCases (∏ l : Fin d, (1 - X l))
    (fun j ↦ X j * ∏ l : Fin d, if (l : ℕ) < j.1 then 1 - X l else 1) i

private lemma eval_fromCubePoly {d : ℕ} (v : Fin d → ℝ) (i : Fin (d + 1)) :
    eval v (fromCubePoly d i) = fromCube v i := by
  cases i using Fin.lastCases with
  | cast j =>
    simp only [fromCubePoly, fromCube, Fin.lastCases_castSucc, map_mul, eval_X, map_prod,
      prefixProd]
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp
  | last =>
    simp only [fromCubePoly, fromCube, Fin.lastCases_last, map_prod, prefixProd]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [l.isLt]

private lemma continuous_fromCube (d : ℕ) : Continuous (fromCube (d := d)) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.lastCases with
  | cast j =>
    simp only [fromCube, Fin.lastCases_castSucc, prefixProd]
    exact (continuous_apply j).mul (continuous_finsetProd _ fun l _ ↦ by
      split_ifs
      · exact continuous_const.sub (continuous_apply l)
      · exact continuous_const)
  | last =>
    simp only [fromCube, Fin.lastCases_last, prefixProd]
    exact continuous_finsetProd _ fun l _ ↦ by
      split_ifs
      · exact continuous_const.sub (continuous_apply l)
      · exact continuous_const

private def tailSum {d : ℕ} (u : Fin (d + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin (d + 1), if k ≤ (i : ℕ) then u i else 0

private lemma tailSum_zero {d : ℕ} (u : Fin (d + 1) → ℝ) :
    tailSum u 0 = ∑ i : Fin (d + 1), u i := by
  simp [tailSum]

private lemma tailSum_last {d : ℕ} (u : Fin (d + 1) → ℝ) :
    tailSum u d = u (Fin.last d) := by
  have heq : ∀ i : Fin (d + 1),
      (if d ≤ (i : ℕ) then u i else 0) = if i = Fin.last d then u i else 0 := fun i ↦ by
    have hiff : d ≤ (i : ℕ) ↔ i = Fin.last d := by
      rw [Fin.ext_iff, Fin.val_last]; omega
    simp [hiff]
  simp only [tailSum]
  rw [Finset.sum_congr rfl fun i _ ↦ heq i, Finset.sum_ite_eq']
  simp

private lemma tailSum_eq_add {d : ℕ} (u : Fin (d + 1) → ℝ) (j : Fin d) :
    tailSum u j.1 = u j.castSucc + tailSum u (j.1 + 1) := by
  have heq : ∀ i : Fin (d + 1),
      (if j.1 ≤ (i : ℕ) then u i else 0) =
        (if i = j.castSucc then u i else 0) + (if j.1 + 1 ≤ (i : ℕ) then u i else 0) := by
    intro i
    by_cases hij : i = j.castSucc
    · subst hij; simp
    · have hne : (i : ℕ) ≠ j.1 := fun h ↦ hij (Fin.ext h)
      by_cases hle : j.1 ≤ (i : ℕ)
      · have hle' : j.1 + 1 ≤ (i : ℕ) := by omega
        simp [hij, hle, hle']
      · have hle' : ¬ j.1 + 1 ≤ (i : ℕ) := by omega
        simp [hij, hle, hle']
  simp only [tailSum]
  rw [Finset.sum_congr rfl fun i _ ↦ heq i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma tailSum_fromCube {d : ℕ} (v : Fin d → ℝ) :
    ∀ k ≤ d, tailSum (fromCube v) k = prefixProd v k := by
  have haux : ∀ m ≤ d, tailSum (fromCube v) (d - m) = prefixProd v (d - m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero]
      rw [tailSum_last, fromCube, Fin.lastCases_last]
    | succ m ih =>
      have hm_le : m ≤ d := Nat.le_of_succ_le hm
      have hdm : d - m = (d - (m + 1)) + 1 := by omega
      have hlt : d - (m + 1) < d := by omega
      let j : Fin d := ⟨d - (m + 1), hlt⟩
      have hts := tailSum_eq_add (fromCube v) j
      have hsucc : prefixProd v (j.1 + 1) = (1 - v j) * prefixProd v j.1 :=
        prefixProd_succ v j
      have hf : fromCube v j.castSucc = v j * prefixProd v j.1 := by simp [fromCube]
      have hrec : tailSum (fromCube v) (j.1 + 1) = prefixProd v (j.1 + 1) := by
        simpa [j, hdm] using ih hm_le
      change tailSum (fromCube v) j.1 = prefixProd v j.1
      rw [hts, hf, hrec, hsucc]
      ring
  intro k hk
  have hk' : d - (d - k) = k := by omega
  simpa [hk'] using haux (d - k) (Nat.sub_le d k)

private lemma fromCube_mem_stdOpenSimplex {d : ℕ} {v : Fin d → ℝ} (hv : v ∈ openCube d) :
    fromCube v ∈ stdOpenSimplex d := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i using Fin.lastCases with
    | cast j =>
      simp only [fromCube, Fin.lastCases_castSucc]
      exact mul_pos (mem_openCube_iff.mp hv j).1 (prefixProd_pos hv j.1)
    | last =>
      simp only [fromCube, Fin.lastCases_last]
      exact prefixProd_pos hv d
  · rw [← tailSum_zero, tailSum_fromCube v 0 (Nat.zero_le d), prefixProd_zero]

private noncomputable def toCube {d : ℕ} (u : Fin (d + 1) → ℝ) (j : Fin d) : ℝ :=
  u j.castSucc / tailSum u j.1

private lemma tailSum_pos {d : ℕ} {u : Fin (d + 1) → ℝ} (hu : u ∈ stdOpenSimplex d)
    {k : ℕ} (hk : k ≤ d) : 0 < tailSum u k := by
  have hle : u (Fin.last d) ≤ tailSum u k := by
    have hmem : Fin.last d ∈ (Finset.univ : Finset (Fin (d + 1))) := Finset.mem_univ _
    have hs := Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ if k ≤ (i : ℕ) then u i else 0)
      (fun i _ ↦ by split_ifs; exacts [(hu.1 i).le, le_rfl]) hmem
    simpa only [tailSum, Fin.val_last, hk, ↓reduceIte] using hs
  exact lt_of_lt_of_le (hu.1 (Fin.last d)) hle

private lemma toCube_mem_openCube {d : ℕ} {u : Fin (d + 1) → ℝ} (hu : u ∈ stdOpenSimplex d) :
    toCube u ∈ openCube d := by
  intro j
  have hts : tailSum u j.1 = u j.castSucc + tailSum u (j.1 + 1) := tailSum_eq_add u j
  have hpos1 : 0 < tailSum u (j.1 + 1) := tailSum_pos hu j.isLt
  have hpos0 : 0 < tailSum u j.1 := by linarith [hu.1 j.castSucc]
  refine ⟨div_pos (hu.1 j.castSucc) hpos0, (div_lt_one hpos0).mpr ?_⟩
  linarith

private lemma toCube_fromCube {d : ℕ} {v : Fin d → ℝ} (hv : v ∈ openCube d) :
    toCube (fromCube v) = v := by
  ext j
  rw [toCube, tailSum_fromCube v j.1 j.isLt.le]
  simp only [fromCube, Fin.lastCases_castSucc]
  exact mul_div_cancel_right₀ _ (prefixProd_pos hv j.1).ne'

private lemma prefixProd_toCube {d : ℕ} {u : Fin (d + 1) → ℝ} (hu : u ∈ stdOpenSimplex d) :
    ∀ k ≤ d, prefixProd (toCube u) k = tailSum u k := by
  intro k hk
  induction k with
  | zero => rw [prefixProd_zero, tailSum_zero, hu.2]
  | succ k ih =>
    let j : Fin d := ⟨k, hk⟩
    have hsucc : prefixProd (toCube u) (k + 1) = (1 - toCube u j) * prefixProd (toCube u) k :=
      prefixProd_succ (toCube u) j
    have hts : tailSum u k = u j.castSucc + tailSum u (k + 1) := tailSum_eq_add u j
    have hk' : k ≤ d := Nat.le_of_succ_le hk
    have hpos : 0 < tailSum u k := tailSum_pos hu hk'
    rw [hsucc, ih hk', toCube]
    change (1 - u j.castSucc / tailSum u k) * tailSum u k = tailSum u (k + 1)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    linarith

private lemma fromCube_toCube {d : ℕ} {u : Fin (d + 1) → ℝ} (hu : u ∈ stdOpenSimplex d) :
    fromCube (toCube u) = u := by
  ext i
  cases i using Fin.lastCases with
  | cast j =>
    simp only [fromCube, Fin.lastCases_castSucc]
    rw [prefixProd_toCube hu j.1 j.isLt.le, toCube]
    exact div_mul_cancel₀ _ (tailSum_pos hu j.isLt.le).ne'
  | last =>
    simp only [fromCube, Fin.lastCases_last]
    rw [prefixProd_toCube hu d le_rfl, tailSum_last]

/-- Canonical stick-breaking homeomorphism `(0, 1)^d ≃ₜ stdOpenSimplex d`. -/
noncomputable def openCubeHomeomorphStdOpenSimplex (d : ℕ) :
    ↥(openCube d) ≃ₜ ↥(stdOpenSimplex d) where
  toFun v := ⟨fromCube v.1, fromCube_mem_stdOpenSimplex v.2⟩
  invFun u := ⟨toCube u.1, toCube_mem_openCube u.2⟩
  left_inv v := Subtype.ext (toCube_fromCube v.2)
  right_inv u := Subtype.ext (fromCube_toCube u.2)
  continuous_toFun := ((continuous_fromCube d).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    have hden : Continuous fun u : ↥(stdOpenSimplex d) ↦ tailSum u.1 j.1 :=
      continuous_finsetSum _ fun i _ ↦ by
        split_ifs
        · exact (continuous_apply i).comp continuous_subtype_val
        · exact continuous_const
    exact (((continuous_apply j.castSucc).comp continuous_subtype_val).div hden
      fun u ↦ (tailSum_pos u.2 j.isLt.le).ne')

/-- The stick-breaking homeomorphism `(0, 1)^d ≃ₜ stdOpenSimplex d` is semialgebraic. -/
theorem isSemialgebraicHomeomorph_openCubeHomeomorphStdOpenSimplex (d : ℕ) :
    IsSemialgebraicHomeomorph (openCubeHomeomorphStdOpenSimplex d) := by
  have hev : TauCeti.IsSemialgebraicOn (fun v i ↦ eval v (fromCubePoly d i)) (openCube d) :=
    TauCeti.isSemialgebraicOn_eval (fromCubePoly d) (isSemialgebraic_openCube d)
  refine hev.congr fun v hv ↦ ?_
  rw [subtypeExtend_apply_of_mem _ hv]
  ext i
  exact eval_fromCubePoly v i

/-- Canonical stick-breaking homeomorphism `stdOpenSimplex d ≃ₜ (0, 1)^d`. -/
noncomputable def stdOpenSimplexHomeomorphOpenCube (d : ℕ) :
    ↥(stdOpenSimplex d) ≃ₜ ↥(openCube d) :=
  (openCubeHomeomorphStdOpenSimplex d).symm

/-- The stick-breaking homeomorphism `stdOpenSimplex d ≃ₜ (0, 1)^d` is semialgebraic. -/
theorem isSemialgebraicHomeomorph_stdOpenSimplexHomeomorphOpenCube (d : ℕ) :
    IsSemialgebraicHomeomorph (stdOpenSimplexHomeomorphOpenCube d) :=
  (isSemialgebraicHomeomorph_openCubeHomeomorphStdOpenSimplex d).symm

end StickBreaking

/-! ### Section 3: Geometric Open Simplices and Semialgebraic Cube Homeomorphisms -/

section GeometricCells

private noncomputable def simplexCombo {m d : ℕ} (p : Fin (d + 1) → Fin m → ℝ)
    (u : Fin (d + 1) → ℝ) : Fin m → ℝ :=
  ∑ i : Fin (d + 1), u i • p i

private lemma continuous_simplexCombo {m d : ℕ} (p : Fin (d + 1) → Fin m → ℝ) :
    Continuous (simplexCombo p) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const

private noncomputable def simplexComboPoly {m d : ℕ} (p : Fin (d + 1) → Fin m → ℝ)
    (k : Fin m) : MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ i : Fin (d + 1), C (p i k) * X i

private lemma eval_simplexComboPoly {m d : ℕ} (p : Fin (d + 1) → Fin m → ℝ)
    (u : Fin (d + 1) → ℝ) (k : Fin m) :
    eval u (simplexComboPoly p k) = simplexCombo p u k := by
  simp [simplexComboPoly, simplexCombo, map_sum, Finset.sum_apply, mul_comm]

private lemma simplexCombo_mem_convexHull {m d : ℕ} {σ : Finset (Fin m → ℝ)}
    (e : Fin (d + 1) ≃ σ) {u : Fin (d + 1) → ℝ} (hu : u ∈ stdClosedSimplex d) :
    simplexCombo (fun i ↦ (e i : Fin m → ℝ)) u ∈ convexHull ℝ (σ : Set (Fin m → ℝ)) :=
  (convex_convexHull ℝ (σ : Set (Fin m → ℝ))).sum_mem (fun i _ ↦ hu.1 i) hu.2
    fun i _ ↦ subset_convexHull ℝ _ (e i).2

private lemma convexHull_subset_image_simplexCombo {m d : ℕ} {σ : Finset (Fin m → ℝ)}
    (e : Fin (d + 1) ≃ σ) {x : Fin m → ℝ} (hx : x ∈ convexHull ℝ (σ : Set (Fin m → ℝ))) :
    ∃ u ∈ stdClosedSimplex d, simplexCombo (fun i ↦ (e i : Fin m → ℝ)) u = x := by
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨fun i ↦ w (e i), ⟨fun i ↦ hw0 _ (e i).2, ?_⟩, ?_⟩
  · rw [Fintype.sum_equiv e (fun i ↦ w (e i)) (fun a : σ ↦ w a.1) fun _ ↦ rfl,
      Finset.sum_coe_sort σ w]
    exact hw1
  · rw [simplexCombo,
      Fintype.sum_equiv e (fun i ↦ w (e i) • (e i : Fin m → ℝ)) (fun a : σ ↦ w a.1 • a.1)
        fun _ ↦ rfl, Finset.sum_coe_sort σ (fun v ↦ w v • v)]
    exact hwx

private lemma injOn_simplexCombo {m d : ℕ} {p : Fin (d + 1) → Fin m → ℝ}
    (hp : AffineIndependent ℝ p) : Set.InjOn (simplexCombo p) (stdClosedSimplex d) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hc₁ : Finset.univ.affineCombination ℝ p u₁ = simplexCombo p u₁ :=
    Finset.univ.affineCombination_eq_linear_combination p u₁ hu₁.2
  have hc₂ : Finset.univ.affineCombination ℝ p u₂ = simplexCombo p u₂ :=
    Finset.univ.affineCombination_eq_linear_combination p u₂ hu₂.2
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).mp hp
    u₁ u₂ hu₁.2 hu₂.2 (hc₁.trans (heq.trans hc₂.symm))

private noncomputable def stdOpenSimplexHomeomorphGeomOpenSimplexOfEquiv {m d : ℕ}
    {σ : Finset (Fin m → ℝ)} (e : Fin (d + 1) ≃ σ)
    (hind : AffineIndependent ℝ ((↑) : σ → Fin m → ℝ)) :
    ↥(stdOpenSimplex d) ≃ₜ ↥(geomOpenSimplex σ) := by
  let p : Fin (d + 1) → Fin m → ℝ := fun i ↦ (e i : Fin m → ℝ)
  have hp : AffineIndependent ℝ p := hind.comp_embedding e.toEmbedding
  have hinj : Function.Injective (fun u : ↥(stdClosedSimplex d) ↦
      (⟨simplexCombo p u.1, simplexCombo_mem_convexHull e u.2⟩ :
        ↥(convexHull ℝ (σ : Set (Fin m → ℝ))))) := fun u₁ u₂ h ↦
    Subtype.ext (injOn_simplexCombo hp u₁.2 u₂.2 (congrArg Subtype.val h))
  have hsurj : Function.Surjective (fun u : ↥(stdClosedSimplex d) ↦
      (⟨simplexCombo p u.1, simplexCombo_mem_convexHull e u.2⟩ :
        ↥(convexHull ℝ (σ : Set (Fin m → ℝ))))) := by
    rintro ⟨x, hx⟩
    obtain ⟨u, hu, rfl⟩ := convexHull_subset_image_simplexCombo e hx
    exact ⟨⟨u, hu⟩, rfl⟩
  let eqClosed : ↥(stdClosedSimplex d) ≃ ↥(convexHull ℝ (σ : Set (Fin m → ℝ))) :=
    Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hcontClosed : Continuous eqClosed :=
    ((continuous_simplexCombo p).comp continuous_subtype_val).subtype_mk _
  let _ : CompactSpace ↥(stdClosedSimplex d) :=
    isCompact_iff_compactSpace.mp (isCompact_stdClosedSimplex d)
  let hClosed : ↥(stdClosedSimplex d) ≃ₜ ↥(convexHull ℝ (σ : Set (Fin m → ℝ))) :=
    { toEquiv := eqClosed
      continuous_toFun := hcontClosed
      continuous_invFun := hcontClosed.continuous_symm_of_equiv_compact_to_t2 }
  have hmem_open : ∀ u ∈ stdOpenSimplex d, simplexCombo p u ∈ geomOpenSimplex σ := fun u hu ↦
    (mem_geomOpenSimplex_of_equiv e).mpr ⟨u, hu.1, hu.2, rfl⟩
  have hinv_mem : ∀ x (hx : x ∈ geomOpenSimplex σ),
      (hClosed.symm ⟨x, geomOpenSimplex_subset_convexHull σ hx⟩).1 ∈ stdOpenSimplex d := by
    intro x hx
    obtain ⟨u, hu_pos, hu_sum, hu_eq⟩ := (mem_geomOpenSimplex_of_equiv e).mp hx
    let ucl : ↥(stdClosedSimplex d) := ⟨u, fun i ↦ (hu_pos i).le, hu_sum⟩
    have hcl_eq : hClosed ucl = ⟨x, geomOpenSimplex_subset_convexHull σ hx⟩ :=
      Subtype.ext hu_eq
    have hsymm : hClosed.symm ⟨x, geomOpenSimplex_subset_convexHull σ hx⟩ = ucl :=
      (hClosed.symm_apply_eq).mpr hcl_eq.symm
    rw [hsymm]
    exact ⟨hu_pos, hu_sum⟩
  exact
    { toFun := fun u ↦ ⟨simplexCombo p u.1, hmem_open u.1 u.2⟩
      invFun := fun x ↦
        ⟨(hClosed.symm ⟨x.1, geomOpenSimplex_subset_convexHull σ x.2⟩).1, hinv_mem x.1 x.2⟩
      left_inv := fun u ↦ by
        dsimp only
        apply Subtype.ext
        let ucl : ↥(stdClosedSimplex d) := ⟨u.1, fun i ↦ (u.2.1 i).le, u.2.2⟩
        have h : (hClosed.symm (hClosed ucl)).1 = ucl.1 :=
          congrArg Subtype.val (hClosed.symm_apply_apply ucl)
        exact h
      right_inv := fun x ↦ by
        dsimp only
        apply Subtype.ext
        have h := congrArg Subtype.val
          (hClosed.apply_symm_apply ⟨x.1, geomOpenSimplex_subset_convexHull σ x.2⟩)
        exact h
      continuous_toFun := ((continuous_simplexCombo p).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (hClosed.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }

private lemma isSemialgebraicHomeomorph_stdOpenSimplexHomeomorphGeomOpenSimplexOfEquiv {m d : ℕ}
    {σ : Finset (Fin m → ℝ)} (e : Fin (d + 1) ≃ σ)
    (hind : AffineIndependent ℝ ((↑) : σ → Fin m → ℝ)) :
    IsSemialgebraicHomeomorph (stdOpenSimplexHomeomorphGeomOpenSimplexOfEquiv e hind) := by
  let p : Fin (d + 1) → Fin m → ℝ := fun i ↦ (e i : Fin m → ℝ)
  have hev : TauCeti.IsSemialgebraicOn (fun u k ↦ eval u (simplexComboPoly p k))
      (stdOpenSimplex d) :=
    TauCeti.isSemialgebraicOn_eval (simplexComboPoly p) (isSemialgebraic_stdOpenSimplex d)
  refine hev.congr fun u hu ↦ ?_
  rw [subtypeExtend_apply_of_mem _ hu]
  ext k
  exact eval_simplexComboPoly p u k

/-- Explicit homeomorphism from a nonempty affinely independent relatively open simplex
`geomOpenSimplex σ` in `ℝ^m` to the open unit cube `openCube (σ.card - 1)`. -/
noncomputable def geomOpenSimplexHomeomorphOpenCube {m : ℕ} {σ : Finset (Fin m → ℝ)}
    (hσ : σ.Nonempty) (hind : AffineIndependent ℝ ((↑) : σ → Fin m → ℝ)) :
    ↥(geomOpenSimplex σ) ≃ₜ ↥(openCube (σ.card - 1)) :=
  let e : Fin (σ.card - 1 + 1) ≃ σ :=
    (Finset.equivFinOfCardEq (s := σ) (n := σ.card - 1 + 1)
      (Nat.sub_add_cancel hσ.card_pos).symm).symm
  (stdOpenSimplexHomeomorphGeomOpenSimplexOfEquiv e hind).symm.trans
    (stdOpenSimplexHomeomorphOpenCube (σ.card - 1))

/-- Every nonempty affinely independent relatively open simplex `geomOpenSimplex σ` in `ℝ^m` is
semialgebraically homeomorphic to `openCube (σ.card - 1)`. -/
theorem isSemialgebraicHomeomorph_geomOpenSimplexHomeomorphOpenCube {m : ℕ}
    {σ : Finset (Fin m → ℝ)} (hσ : σ.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : σ → Fin m → ℝ)) :
    IsSemialgebraicHomeomorph (geomOpenSimplexHomeomorphOpenCube hσ hind) := by
  dsimp only [geomOpenSimplexHomeomorphOpenCube]
  let e : Fin (σ.card - 1 + 1) ≃ σ :=
    (Finset.equivFinOfCardEq (s := σ) (n := σ.card - 1 + 1)
      (Nat.sub_add_cancel hσ.card_pos).symm).symm
  exact (isSemialgebraicHomeomorph_stdOpenSimplexHomeomorphGeomOpenSimplexOfEquiv e hind).symm
    |>.trans (isSemialgebraicHomeomorph_stdOpenSimplexHomeomorphOpenCube (σ.card - 1))

/-- Every affinely independent relatively open simplex in `ℝ^m` is semialgebraic. -/
theorem isSemialgebraic_geomOpenSimplex {m : ℕ} {σ : Finset (Fin m → ℝ)}
    (hind : AffineIndependent ℝ ((↑) : σ → Fin m → ℝ)) :
    TauCeti.IsSemialgebraic (geomOpenSimplex σ) := by
  rcases σ.eq_empty_or_nonempty with rfl | hσ
  · rw [geomOpenSimplex_empty]; exact TauCeti.isSemialgebraic_empty
  · exact (isSemialgebraicHomeomorph_geomOpenSimplexHomeomorphOpenCube
      hσ hind).isSemialgebraic_dom

/-- Every closed simplex `convexHull ℝ (σ : Set (Fin m → ℝ))` spanned by a finite set `σ` is
semialgebraic. -/
theorem isSemialgebraic_convexHull {m : ℕ} (σ : Finset (Fin m → ℝ)) :
    TauCeti.IsSemialgebraic (convexHull ℝ (σ : Set (Fin m → ℝ))) := by
  rcases σ.eq_empty_or_nonempty with rfl | hσ
  · simp [TauCeti.isSemialgebraic_empty]
  · let e : Fin (σ.card - 1 + 1) ≃ σ :=
      (Finset.equivFinOfCardEq (s := σ) (n := σ.card - 1 + 1)
        (Nat.sub_add_cancel hσ.card_pos).symm).symm
    let p : Fin (σ.card - 1 + 1) → Fin m → ℝ := fun i ↦ (e i : Fin m → ℝ)
    have himg : convexHull ℝ (σ : Set (Fin m → ℝ)) =
        (fun u k ↦ eval u (simplexComboPoly p k)) '' stdClosedSimplex (σ.card - 1) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, hu, hux⟩ := convexHull_subset_image_simplexCombo e hx
        refine ⟨u, hu, funext fun k ↦ ?_⟩
        dsimp only
        rw [eval_simplexComboPoly]
        exact congrFun hux k
      · rintro ⟨u, hu, rfl⟩
        have heq : (fun k ↦ eval u (simplexComboPoly p k)) = simplexCombo p u :=
          funext fun k ↦ eval_simplexComboPoly p u k
        change (fun k ↦ eval u (simplexComboPoly p k)) ∈ convexHull ℝ (σ : Set (Fin m → ℝ))
        rw [heq]
        exact simplexCombo_mem_convexHull e hu
    rw [himg]
    exact (isSemialgebraic_stdClosedSimplex (σ.card - 1)).image_eval (simplexComboPoly p)

/-- The underlying space of a finite geometric simplicial complex in `ℝ^m` is semialgebraic. -/
theorem isSemialgebraic_space_of_finite {m : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}
    (hK : K.faces.Finite) : TauCeti.IsSemialgebraic K.space := by
  rw [space_eq_biUnion_geomOpenSimplex]
  exact TauCeti.IsSemialgebraic.biUnion hK fun s hs ↦ isSemialgebraic_geomOpenSimplex (K.indep hs)

end GeometricCells

/-! ### Section 4: Euclidean Realization of Abstract Simplicial Complexes on `Fin m` -/

section AbstractComplex

/-- The canonical coordinate embedding of the weak realization `K.Realization` of an abstract
simplicial complex on `Fin m` into `ℝ^m`. -/
@[expose] noncomputable def realizationCoordEmb {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) :
    K.Realization → Fin m → ℝ :=
  fun x i ↦ x.1 i

theorem realizationCoordEmb_def {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) :
    realizationCoordEmb K = fun x i ↦ x.1 i := rfl

@[simp, grind =] theorem realizationCoordEmb_apply {m : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (x : K.Realization) (i : Fin m) : realizationCoordEmb K x i = x.1 i := rfl

theorem continuous_realizationCoordEmb {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) :
    Continuous (realizationCoordEmb K) :=
  AbstractSimplicialComplex.continuous_realization_coe K

theorem injective_realizationCoordEmb {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) :
    Function.Injective (realizationCoordEmb K) :=
  AbstractSimplicialComplex.injective_realization_coe K

private lemma injective_piSingle_one (m : ℕ) :
    Function.Injective (fun i : Fin m ↦ Pi.single i (1 : ℝ)) := by
  intro i j h
  have hij := congrFun h i
  by_contra hne
  simp [hne] at hij

private lemma card_image_piSingle {m : ℕ} (σ : Finset (Fin m)) :
    (σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ))).card = σ.card :=
  Finset.card_image_of_injective σ (injective_piSingle_one m)

/-- The geometric simplicial complex in `ℝ^m` corresponding to an abstract simplicial complex on
`Fin m`, with each vertex `i : Fin m` realized at the standard basis vector `Pi.single i 1`. -/
noncomputable def abstractAsGeomSimplicialComplex {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) : Geometry.SimplicialComplex ℝ (Fin m → ℝ) :=
  Geometry.SimplicialComplex.ofAffineIndependent
    (K.toPreAbstractSimplicialComplex.map (fun i : Fin m ↦ Pi.single i (1 : ℝ)))
    ((Pi.linearIndependent_single_one (Fin m) ℝ).affineIndependent.range.mono fun _ hx ↦ by
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨_, ⟨_, _, rfl⟩, hx⟩ := hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Set.mem_range_self i)

/-- A finset `τ : Finset (Fin m → ℝ)` is a face of `abstractAsGeomSimplicialComplex K` iff it
is the standard-basis image of a face `σ ∈ K`. -/
theorem mem_abstractAsGeomSimplicialComplex_faces_iff {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) (τ : Finset (Fin m → ℝ)) :
    τ ∈ (abstractAsGeomSimplicialComplex K).faces ↔
      ∃ σ ∈ K, σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ)) = τ := by
  classical
  rw [abstractAsGeomSimplicialComplex]
  simp only [Geometry.SimplicialComplex.ofAffineIndependent,
    PreAbstractSimplicialComplex.faces_map, Set.mem_image]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, ?_⟩, fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, ?_⟩⟩
  · rw [← Finset.coe_inj] at h ⊢; simpa [Finset.coe_image] using h
  · rw [← Finset.coe_inj] at h ⊢; simpa [Finset.coe_image] using h

/-- Every abstract simplicial complex on `Fin m` induces a finite geometric simplicial complex in
`ℝ^m`. -/
theorem finite_abstractAsGeomSimplicialComplex_faces {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    (abstractAsGeomSimplicialComplex K).faces.Finite := by
  have heq : (abstractAsGeomSimplicialComplex K).faces =
      (fun σ : Finset (Fin m) ↦ σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ))) '' K.faces := by
    ext τ; simp [mem_abstractAsGeomSimplicialComplex_faces_iff]; rfl
  rw [heq]
  exact (Set.toFinite K.faces).image _

/-- The underlying space of `abstractAsGeomSimplicialComplex K` equals the range of the coordinate
embedding `realizationCoordEmb K`. -/
theorem abstractAsGeomSimplicialComplex_space_eq_range {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    (abstractAsGeomSimplicialComplex K).space = Set.range (realizationCoordEmb K) := by
  let eF := Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)
  ext z
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨τ, hτ, hz⟩
    obtain ⟨σ, hσ, rfl⟩ := (mem_abstractAsGeomSimplicialComplex_faces_iff K τ).mp hτ
    rw [Finset.coe_image] at hz
    have hz' : z ∈ convexHull ℝ ((fun i : Fin m ↦
        @Pi.single (Fin m) (fun _ ↦ ℝ) _ (Classical.decEq (Fin m)) i (1 : ℝ)) ''
          (σ : Set (Fin m))) := by
      convert hz
    have hzF : Finsupp.equivFunOnFinite.symm z ∈
        convexHull ℝ ((Finsupp.single · (1 : ℝ)) '' (σ : Set (Fin m))) :=
      Finsupp.mem_convexHull_single_equivFunOnFinite hz'
    have hzx : Finsupp.equivFunOnFinite.symm z ∈
        (AbstractSimplicialComplex.standardGeometricComplex K).space := by
      rw [AbstractSimplicialComplex.mem_realization_iff]
      refine ⟨σ, hσ, ?_⟩
      simpa [Finset.coe_image] using hzF
    refine ⟨⟨Finsupp.equivFunOnFinite.symm z, hzx⟩, ?_⟩
    ext i; rfl
  · rintro ⟨x, rfl⟩
    refine ⟨x.1.support.image (fun i : Fin m ↦ Pi.single i (1 : ℝ)),
      (mem_abstractAsGeomSimplicialComplex_faces_iff K _).mpr
        ⟨x.1.support, AbstractSimplicialComplex.support_mem K x, rfl⟩, ?_⟩
    have hx := AbstractSimplicialComplex.mem_convexHull_carrier K x
    rw [AbstractSimplicialComplex.carrier_val] at hx
    let S₀ : Set (Fin m →₀ ℝ) :=
      (fun v : Fin m ↦ Finsupp.single v (1 : ℝ)) '' (x.1.support : Set (Fin m))
    have hx' : x.1 ∈ convexHull ℝ S₀ := by simpa [S₀, Finset.coe_image] using hx
    have him := eF.toLinearMap.image_convexHull S₀
    have hmem : eF x.1 ∈ ⇑eF.toLinearMap '' convexHull ℝ S₀ := ⟨x.1, hx', rfl⟩
    rw [him] at hmem
    have himg : ⇑eF.toLinearMap '' S₀ =
        (x.1.support.image (fun i : Fin m ↦ Pi.single i (1 : ℝ)) : Set (Fin m → ℝ)) := by
      ext y
      simp only [S₀, Set.mem_image, Finset.mem_coe, Finset.mem_image, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, (Finsupp.linearEquivFunOnFinite_single ℝ ℝ (Fin m) i 1).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Finsupp.single i 1, ⟨i, hi, rfl⟩,
          Finsupp.linearEquivFunOnFinite_single ℝ ℝ (Fin m) i 1⟩
    rw [himg] at hmem
    exact hmem

/-- The underlying space of `abstractAsGeomSimplicialComplex K` equals
`realizationCoordEmb K '' Set.univ`. -/
theorem abstractAsGeomSimplicialComplex_space_eq_image {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    (abstractAsGeomSimplicialComplex K).space = realizationCoordEmb K '' Set.univ := by
  rw [abstractAsGeomSimplicialComplex_space_eq_range, Set.image_univ]

/-- The Euclidean realization `(abstractAsGeomSimplicialComplex K).space` is compact. -/
theorem isCompact_abstractAsGeomSimplicialComplex_space {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    IsCompact (abstractAsGeomSimplicialComplex K).space :=
  isCompact_space_of_finite (finite_abstractAsGeomSimplicialComplex_faces K)

/-- The Euclidean realization `(abstractAsGeomSimplicialComplex K).space` is semialgebraic. -/
theorem isSemialgebraic_abstractAsGeomSimplicialComplex_space {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    TauCeti.IsSemialgebraic (abstractAsGeomSimplicialComplex K).space :=
  isSemialgebraic_space_of_finite (finite_abstractAsGeomSimplicialComplex_faces K)

/-- Canonical homeomorphism between the weak realization `K.Realization` and the Euclidean
geometric realization `(abstractAsGeomSimplicialComplex K).space` in `ℝ^m`. -/
noncomputable def realizationHomeomorphSpace {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    K.Realization ≃ₜ ↥(abstractAsGeomSimplicialComplex K).space :=
  (K.realizationHomeomorphRange (Set.toFinite K.faces)).trans
    (Homeomorph.setCongr (abstractAsGeomSimplicialComplex_space_eq_range K).symm)

@[simp] theorem coe_realizationHomeomorphSpace_apply {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) (x : K.Realization) :
    (realizationHomeomorphSpace K x : Fin m → ℝ) = realizationCoordEmb K x :=
  K.coe_realizationHomeomorphRange_apply (Set.toFinite K.faces) x

@[simp] theorem coe_realizationHomeomorphSpace_symm_apply {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m))
    (y : ↥(abstractAsGeomSimplicialComplex K).space) :
    realizationCoordEmb K ((realizationHomeomorphSpace K).symm y) = y.1 := by
  let y' : ↥(Set.range fun x : K.Realization ↦ (x.1 : Fin m → ℝ)) :=
    ⟨y.1, (abstractAsGeomSimplicialComplex_space_eq_range K).subset y.2⟩
  change (((K.realizationHomeomorphRange (Set.toFinite K.faces)).symm y').1 : Fin m → ℝ) = y.1
  rw [K.coe_realizationHomeomorphRange_symm_apply (Set.toFinite K.faces)]

/-- For every face `σ ∈ K`, the image under `realizationCoordEmb K` of the support stratum
`{x : K.Realization | x.1.support = σ}` is the relatively open simplex
`geomOpenSimplex (σ.image (Pi.single · (1 : ℝ)))`. -/
theorem image_support_eq_geomOpenSimplex {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) {σ : Finset (Fin m)} (hσ : σ ∈ K) :
    realizationCoordEmb K '' {x : K.Realization | x.1.support = σ} =
      geomOpenSimplex (σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ))) := by
  classical
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hsupp, rfl⟩
    let w : (Fin m → ℝ) → ℝ :=
      fun v ↦ ∑ i ∈ σ, if v = Pi.single i (1 : ℝ) then x.1 i else 0
    have hterm : ∀ i ∈ σ, w (Pi.single i (1 : ℝ)) = x.1 i := by
      intro i hi
      dsimp only [w]
      have heq : ∀ j ∈ σ,
          (if (Pi.single i (1 : ℝ) : Fin m → ℝ) = Pi.single j (1 : ℝ) then x.1 j else 0) =
            if j = i then x.1 j else 0 := fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · have hne : (Pi.single i (1 : ℝ) : Fin m → ℝ) ≠ Pi.single j (1 : ℝ) :=
            fun h ↦ hji (injective_piSingle_one m h).symm
          simp [hji, hne]
      rw [Finset.sum_congr rfl heq]
      simp [Finset.sum_ite_eq', hi]
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · rintro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      rw [hterm i hi]
      exact AbstractSimplicialComplex.Realization.pos_of_mem_support K x (hsupp ▸ hi)
    · rintro v hv
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : v ≠ Pi.single i (1 : ℝ) := fun h ↦
        hv (Finset.mem_image.mpr ⟨i, hi, h.symm⟩)
      simp [hne]
    · rw [Finset.sum_image (injective_piSingle_one m).injOn, Finset.sum_congr rfl hterm,
        ← hsupp]
      simpa [Finsupp.sum] using AbstractSimplicialComplex.Realization.sum_eq_one K x
    · rw [Finset.sum_image (injective_piSingle_one m).injOn,
        Finset.sum_congr rfl fun i hi ↦ by rw [hterm i hi]]
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, realizationCoordEmb_apply]
      by_cases hk : k ∈ σ
      · simp [hk]
      · have hnot : k ∉ x.1.support := hsupp ▸ hk
        simp [hk, Finsupp.notMem_support_iff.mp hnot]
  · rintro ⟨w, hwpos, _, hwsum, hwcomb⟩
    have hz_eval : ∀ k : Fin m, z k = if k ∈ σ then w (Pi.single k (1 : ℝ)) else 0 := by
      intro k
      rw [← hwcomb, Finset.sum_apply, Finset.sum_image (injective_piSingle_one m).injOn]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hk : k ∈ σ <;> simp [hk]
    have hnn : ∀ k : Fin m, 0 ≤ z k := fun k ↦ by
      rw [hz_eval k]
      split_ifs with hk
      · exact (hwpos _ (Finset.mem_image_of_mem _ hk)).le
      · exact le_rfl
    have hsum1 : ∑ k : Fin m, z k = 1 := by
      have hcongr : ∑ k : Fin m, z k = ∑ k ∈ σ, w (Pi.single k (1 : ℝ)) := by
        calc
          ∑ k : Fin m, z k = ∑ k : Fin m, if k ∈ σ then w (Pi.single k (1 : ℝ)) else 0 :=
            Finset.sum_congr rfl fun k _ ↦ hz_eval k
          _ = ∑ k ∈ σ, w (Pi.single k (1 : ℝ)) := by simp [Finset.sum_ite_mem]
      rw [hcongr, ← Finset.sum_image (injective_piSingle_one m).injOn]
      exact hwsum
    have hsupp_eq : (Finsupp.equivFunOnFinite.symm z).support = σ := by
      ext k
      rw [Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm, hz_eval k]
      by_cases hk : k ∈ σ
      · simp [hk, (hwpos _ (Finset.mem_image_of_mem _ hk)).ne']
      · simp [hk]
    have hz_range : z ∈ Set.range (fun x : K.Realization ↦ (x.1 : Fin m → ℝ)) :=
      (AbstractSimplicialComplex.mem_range_realization_coe_iff).mpr ⟨hnn, hsum1, hsupp_eq ▸ hσ⟩
    obtain ⟨x, hx⟩ := hz_range
    refine ⟨x, ?_, hx⟩
    have hx_eq : x.1 = Finsupp.equivFunOnFinite.symm z := by
      ext k
      have hk := congrFun hx k
      simpa using hk
    rwa [hx_eq]

/-- Every face `σ ∈ K` produces a semialgebraic relatively open simplex
`geomOpenSimplex (σ.image (Pi.single · (1 : ℝ)))` in `ℝ^m` semialgebraically homeomorphic to
`openCube (σ.card - 1)`. -/
theorem exists_isSemialgebraicHomeomorph_openCube_of_mem_faces {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) {σ : Finset (Fin m)} (hσ : σ ∈ K) :
    ∃ ψ : ↥(geomOpenSimplex (σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ)))) ≃ₜ
        ↥(openCube (σ.card - 1)),
      IsSemialgebraicHomeomorph ψ := by
  classical
  let τ : Finset (Fin m → ℝ) := σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ))
  have hτne : τ.Nonempty := Finset.image_nonempty.mpr (K.isRelLowerSet_faces hσ).1
  have hτind : AffineIndependent ℝ ((↑) : τ → Fin m → ℝ) :=
    (abstractAsGeomSimplicialComplex K).indep
      ((mem_abstractAsGeomSimplicialComplex_faces_iff K τ).mpr ⟨σ, hσ, rfl⟩)
  rw [← card_image_piSingle σ]
  exact ⟨geomOpenSimplexHomeomorphOpenCube hτne hτind,
    isSemialgebraicHomeomorph_geomOpenSimplexHomeomorphOpenCube hτne hτind⟩

/-- The Euclidean realization `(abstractAsGeomSimplicialComplex K).space` is the union of the
relatively open simplices corresponding to the faces `σ ∈ K.faces`. -/
theorem abstractAsGeomSimplicialComplex_space_eq_biUnion {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    (abstractAsGeomSimplicialComplex K).space =
      ⋃ σ ∈ K.faces, geomOpenSimplex (σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ))) := by
  classical
  rw [space_eq_biUnion_geomOpenSimplex]
  ext x
  simp only [Set.mem_iUnion, mem_abstractAsGeomSimplicialComplex_faces_iff]
  exact ⟨fun ⟨τ, ⟨σ, hσ, hτ⟩, hx⟩ ↦ ⟨σ, hσ, hτ ▸ hx⟩,
    fun ⟨σ, hσ, hx⟩ ↦ ⟨_, ⟨σ, hσ, rfl⟩, hx⟩⟩

/-- Distinct faces of `K : AbstractSimplicialComplex (Fin m)` have pairwise disjoint relatively
open simplices in `(abstractAsGeomSimplicialComplex K).space`. -/
theorem pairwiseDisjoint_geomOpenSimplex_abstractAsGeomSimplicialComplex {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) :
    K.faces.PairwiseDisjoint
      (fun σ ↦ geomOpenSimplex (σ.image (fun i : Fin m ↦ Pi.single i (1 : ℝ)))) := by
  classical
  intro σ hσ τ hτ hne
  refine disjoint_geomOpenSimplex_of_ne
    ((mem_abstractAsGeomSimplicialComplex_faces_iff K _).mpr ⟨σ, hσ, rfl⟩)
    ((mem_abstractAsGeomSimplicialComplex_faces_iff K _).mpr ⟨τ, hτ, rfl⟩) ?_
  intro heq
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image] at heq
  exact hne (Finset.coe_injective ((injective_piSingle_one m).image_injective heq))

end AbstractComplex

end Papers.arxiv_2607_07180
