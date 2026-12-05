
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis Dillon, "Small lattice polytopes
   have few vertices", arXiv:2606.30856, https://arxiv.org/abs/2606.30856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme

/-!
# Lattice Polytopes, Vertices, Facets, and Towers

Core definitions and combinatorial face/tower infrastructure for Travis Dillon's note
*Small lattice polytopes have few vertices* (`arXiv:2606.30856`):

- **Lattice polytopes** (`Papers.«arxiv-2606.30856».IsLatticePolytope`): convex polytopes
  `P ⊆ EuclideanSpace ℝ (Fin d)` whose extreme points lie in `MeasureTheory.zLattice d`,
  together with characterization as convex hulls of finite subsets of `zLattice d`, closure
  under taking faces, and invariance under integer translations.
- **Vertex count** (`Papers.«arxiv-2606.30856».vertexCount`): cardinality of `P.extremePoints ℝ`,
  affine-equivalence invariance, and containment in facets when `affineDim P ≥ 1`.
- **Towers / flags** (`Papers.«arxiv-2606.30856».IsTower`, `Papers.«arxiv-2606.30856».towerCount`):
  maximal chains `G 0 ⊂ G 1 ⊂ ⋯ ⊂ G d` of `k`-faces of `P`, the facet recurrence
  `T(P) = ∑ i, T(Fᵢ)`, and surjection onto `k`-faces (`kFaceCount P k ≤ towerCount P`).

## Main declarations

- `Papers.«arxiv-2606.30856».IsLatticePolytope`,
  `Papers.«arxiv-2606.30856».isLatticePolytope_iff_exists_finset`
- `Papers.«arxiv-2606.30856».vertexCount`,
  `Papers.«arxiv-2606.30856».vertexCount_image_affineEquiv`
- `Papers.«arxiv-2606.30856».facetsFinset`
- `Papers.«arxiv-2606.30856».IsTower`, `Papers.«arxiv-2606.30856».towerCount`,
  `Papers.«arxiv-2606.30856».towerCount_eq_sum_facets`,
  `Papers.«arxiv-2606.30856».kFaceCount_le_towerCount`

## Source correspondence

- `main.tex`:
  - Introduction (lines 23–30): `IsLatticePolytope`, `vertexCount`.
  - Section 3 (lines 172–181): `IsTower`, `towerCount`, `towerCount_eq_sum_facets`.
  - Section 3 (lines 204–207): `kFaceCount_le_towerCount`.
-/

@[expose] public section

open Convex Finset MeasureTheory Set
open scoped Pointwise

namespace Papers.arxiv_2606_30856

/-! ### 1. Lattice polytopes -/

section LatticePolytope

variable {d : ℕ}

/-- A subset `P` of `EuclideanSpace ℝ (Fin d)` is a **lattice polytope** if it is a convex
polytope whose vertices (extreme points) all belong to the integer lattice `zLattice d`. -/
def IsLatticePolytope (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsPolytope P ∧ P.extremePoints ℝ ⊆ (zLattice d : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `IsLatticePolytope`. -/
theorem isLatticePolytope_def (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsLatticePolytope P =
      (IsPolytope P ∧ P.extremePoints ℝ ⊆ (zLattice d : Set (EuclideanSpace ℝ (Fin d)))) :=
  rfl

/-- Characterization of `IsLatticePolytope`. -/
@[simp, grind =]
theorem isLatticePolytope_iff {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsLatticePolytope P ↔
      IsPolytope P ∧ P.extremePoints ℝ ⊆ (zLattice d : Set (EuclideanSpace ℝ (Fin d))) :=
  Iff.rfl

theorem IsLatticePolytope.isPolytope {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsLatticePolytope P) : IsPolytope P := hP.1

theorem IsLatticePolytope.extremePoints_subset {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsLatticePolytope P) :
    P.extremePoints ℝ ⊆ (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := hP.2

/-- A subset `P` of `EuclideanSpace ℝ (Fin d)` is a lattice polytope if and only if it is the
convex hull of a finite set of integer lattice vectors. -/
theorem isLatticePolytope_iff_exists_finset {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsLatticePolytope P ↔
      ∃ S : Finset (Fin d → ℤ), convexHull ℝ (zLatticeVec '' (S : Set (Fin d → ℤ))) = P := by
  classical
  refine ⟨fun hP ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · have hfin := hP.isPolytope.extremePoints_finite
    let T : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
    have hT_sub : ∀ x ∈ T, ∃ k : Fin d → ℤ, zLatticeVec k = x := fun x hx ↦
      hP.extremePoints_subset (hfin.mem_toFinset.mp hx)
    choose φ hφ using hT_sub
    let S : Finset (Fin d → ℤ) := T.attach.image fun x ↦ φ x.1 x.2
    refine ⟨S, ?_⟩
    have himg : zLatticeVec '' (S : Set (Fin d → ℤ)) = P.extremePoints ℝ := by
      ext y
      simp only [S, Finset.coe_image, Finset.coe_attach, Set.mem_image, Set.mem_univ, true_and,
        Subtype.exists]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [hφ x hx]
        exact hfin.mem_toFinset.mp hx
      · have hyT : y ∈ T := hfin.mem_toFinset.mpr hy
        exact ⟨φ y hyT, ⟨y, hyT, rfl⟩, hφ y hyT⟩
    rw [himg, ← hP.isPolytope.convexHull_extremePoints]
  · refine ⟨⟨S.image zLatticeVec, by simpa [Finset.coe_image] using hS⟩, ?_⟩
    rw [← hS]
    refine extremePoints_convexHull_subset.trans ?_
    rintro _ ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩

/-- Every face of a lattice polytope is again a lattice polytope. -/
theorem IsLatticePolytope.of_isFace {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsLatticePolytope P) (hQ : IsFace P Q) : IsLatticePolytope Q := by
  refine ⟨hP.isPolytope.of_isFace hQ, ?_⟩
  rw [hQ.extremePoints_eq]
  exact Set.inter_subset_left.trans hP.extremePoints_subset

/-- Translating a lattice polytope by a lattice vector preserves `IsLatticePolytope`. -/
theorem IsLatticePolytope.vadd_zLatticeVec {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsLatticePolytope P) (k₀ : Fin d → ℤ) :
    IsLatticePolytope (zLatticeVec k₀ +ᵥ P) := by
  classical
  obtain ⟨S, rfl⟩ := isLatticePolytope_iff_exists_finset.mp hP
  refine isLatticePolytope_iff_exists_finset.mpr ⟨S.image (fun k ↦ k₀ + k), ?_⟩
  have himg : (zLatticeVec '' ((S.image (fun k ↦ k₀ + k) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) =
      zLatticeVec k₀ +ᵥ (zLatticeVec '' (S : Set (Fin d → ℤ))) := by
    ext y
    simp only [Finset.coe_image, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨zLatticeVec k, ⟨k, hk, rfl⟩, (zLatticeVec_add k₀ k).symm⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k₀ + k, ⟨k, hk, rfl⟩, zLatticeVec_add k₀ k⟩
  rw [himg, convexHull_vadd]

end LatticePolytope

/-! ### 2. Vertex count and facet finset -/

section VerticesAndFacets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Number of vertices (extreme points) of a subset `P`. -/
noncomputable def vertexCount (P : Set E) : ℕ := (P.extremePoints ℝ).ncard

/-- Definitional unfolding of `vertexCount`. -/
theorem vertexCount_def (P : Set E) : vertexCount P = (P.extremePoints ℝ).ncard := rfl

/-- A nonempty polytope has at least one vertex. -/
theorem vertexCount_pos_of_nonempty {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    0 < vertexCount P := by
  rw [vertexCount_def, Set.ncard_pos hP.extremePoints_finite]
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, hemp, convexHull_empty])

/-- Vertex count is invariant under affine equivalences. -/
theorem vertexCount_image_affineEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ᵃ[ℝ] F) (P : Set E) : vertexCount (e '' P) = vertexCount P := by
  have hext : (e '' P).extremePoints ℝ = e '' (P.extremePoints ℝ) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hseg : ∀ a b : E, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
      fun a b ↦ image_openSegment ℝ e.toAffineMap a b
    simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
      e.injective.eq_iff, ← hseg]
  rw [vertexCount_def, vertexCount_def, hext, Set.ncard_image_of_injective _ e.injective]

/-- The finite set of all facets of a polytope `P`. -/
noncomputable def facetsFinset {P : Set E} (hP : IsPolytope P) : Finset (Set E) := by
  classical
  exact hP.nonemptyFacesFinset.filter (fun F ↦ IsFacet P F)

/-- Membership criterion for `facetsFinset`. -/
@[simp, grind =]
theorem mem_facetsFinset_iff {P F : Set E} (hP : IsPolytope P) :
    F ∈ facetsFinset hP ↔ IsFacet P F := by
  classical
  simp only [facetsFinset, Finset.mem_filter, hP.mem_nonemptyFacesFinset_iff]
  exact ⟨And.right, fun hF ↦ ⟨⟨hF.1, hF.2.1⟩, hF⟩⟩

/-- Every facet of a polytope `P` has `affineDim F + 1 = affineDim P`. -/
theorem IsFacet.affineDim_add_one {P F : Set E} (hF : IsFacet P F) :
    affineDim F + 1 = affineDim P := hF.2.2.2

/-- If `affineDim P ≥ 1`, every vertex of `P` lies in at least one facet of `P`. -/
theorem exists_isFacet_mem_of_mem_extremePoints [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsPolytope P) (hdim : 1 ≤ affineDim P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    ∃ F ∈ facetsFinset hP, v ∈ F := by
  have hface : IsFace P ({v} : Set E) :=
    (hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
  have hne : ({v} : Set E) ≠ P := fun h ↦ by
    have := congrArg affineDim h
    simp only [affineDim_singleton] at this
    omega
  obtain ⟨F, hF, hvF⟩ := exists_isFacet_superset hP hface (singleton_nonempty v) hne
  exact ⟨F, (mem_facetsFinset_iff hP).mpr hF, hvF (mem_singleton v)⟩

/-- When `affineDim P ≥ 1`, the number of vertices of `P` is at most the sum of vertex counts of
its facets. -/
theorem vertexCount_le_sum_facets [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P)
    (hdim : 1 ≤ affineDim P) :
    vertexCount P ≤ ∑ F ∈ facetsFinset hP, vertexCount F := by
  classical
  let vertFin (F : Set E) : Finset E :=
    if hF : F ∈ facetsFinset hP then
      (hP.of_isFace ((mem_facetsFinset_iff hP).mp hF).1).extremePoints_finite.toFinset
    else ∅
  have hsub' : P.extremePoints ℝ ⊆ ((facetsFinset hP).biUnion vertFin : Finset E) := by
    intro v hv
    obtain ⟨F, hF, hvF⟩ := exists_isFacet_mem_of_mem_extremePoints hP hdim hv
    have hFface : IsFace P F := ((mem_facetsFinset_iff hP).mp hF).1
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨F, hF, ?_⟩
    dsimp only [vertFin]
    split_ifs
    rw [Set.Finite.mem_toFinset, hFface.extremePoints_eq]
    exact ⟨hv, hvF⟩
  calc vertexCount P = (P.extremePoints ℝ).ncard := rfl
    _ ≤ (((facetsFinset hP).biUnion vertFin : Finset E) : Set E).ncard :=
        Set.ncard_le_ncard hsub' (Finset.finite_toSet _)
    _ = ((facetsFinset hP).biUnion vertFin).card := Set.ncard_coe_finset _
    _ ≤ ∑ F ∈ facetsFinset hP, (vertFin F).card := Finset.card_biUnion_le
    _ = ∑ F ∈ facetsFinset hP, vertexCount F := by
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        dsimp only [vertFin]
        split_ifs
        rw [vertexCount_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

end VerticesAndFacets

/-! ### 3. Towers (flags) and k-face counts -/

section Towers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **tower** (or **flag**) of length `d` in `P` is a strictly increasing chain
`G 0 ⊂ G 1 ⊂ ⋯ ⊂ G d` where each `G k` is a `k`-face of `P`. -/
def IsTower (d : ℕ) (P : Set E) (G : Fin (d + 1) → Set E) : Prop :=
  (∀ k : Fin (d + 1), IsKFace P k (G k)) ∧ ∀ k : Fin d, G k.castSucc ⊂ G k.succ

/-- Definitional unfolding of `IsTower`. -/
theorem isTower_def (d : ℕ) (P : Set E) (G : Fin (d + 1) → Set E) :
    IsTower d P G =
      ((∀ k : Fin (d + 1), IsKFace P k (G k)) ∧ ∀ k : Fin d, G k.castSucc ⊂ G k.succ) :=
  rfl

/-- Characterization of `IsTower`. -/
@[simp, grind =]
theorem isTower_iff {d : ℕ} {P : Set E} {G : Fin (d + 1) → Set E} :
    IsTower d P G ↔
      (∀ k : Fin (d + 1), IsKFace P k (G k)) ∧ ∀ k : Fin d, G k.castSucc ⊂ G k.succ :=
  Iff.rfl

/-- Total number of `d`-towers (flags) of `P`. -/
noncomputable def towerCount (d : ℕ) (P : Set E) : ℕ :=
  {G : Fin (d + 1) → Set E | IsTower d P G}.ncard

/-- Definitional unfolding of `towerCount`. -/
theorem towerCount_def (d : ℕ) (P : Set E) :
    towerCount d P = {G : Fin (d + 1) → Set E | IsTower d P G}.ncard := rfl

/-- The set of all `d`-towers of a polytope `P` is finite. -/
theorem finite_towers (d : ℕ) {P : Set E} (hP : IsPolytope P) :
    {G : Fin (d + 1) → Set E | IsTower d P G}.Finite := by
  have hsub : {G : Fin (d + 1) → Set E | IsTower d P G} ⊆
      Set.pi Set.univ fun _ : Fin (d + 1) ↦ {Q : Set E | IsFace P Q} :=
    fun G hG k _ ↦ (hG.1 k).1
  exact (Set.Finite.pi fun _ ↦ hP.finite_faces).subset hsub

/-- If `affineDim P = d`, the top element `G (Fin.last d)` of any `d`-tower in `P` equals `P`. -/
theorem IsTower.top_eq [FiniteDimensional ℝ E] {d : ℕ} {P : Set E} (hP : Convex ℝ P)
    (hdim : affineDim P = d) {G : Fin (d + 1) → Set E} (hG : IsTower d P G) :
    G (Fin.last d) = P := by
  have hlast := hG.1 (Fin.last d)
  by_contra hne
  have hlt := affineDim_lt_of_isFace_ne hP hlast.1 hlast.2.1 hne
  have hlast_dim := hlast.2.2
  simp only [Fin.val_last] at hlast_dim
  omega

/-- Tower count is invariant under affine equivalences. -/
theorem towerCount_image_affineEquiv [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (d : ℕ) (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    towerCount d (e '' P) = towerCount d P := by
  let φ : (Fin (d + 1) → Set E) → (Fin (d + 1) → Set F) := fun G k ↦ e '' (G k)
  have hinj : Function.Injective φ := fun G₁ G₂ h ↦ funext fun k ↦ by
    have hk := congrFun h k
    ext x
    simpa [φ] using Set.ext_iff.mp hk (e x)
  have himg : {H : Fin (d + 1) → Set F | IsTower d (e '' P) H} =
      φ '' {G : Fin (d + 1) → Set E | IsTower d P G} := by
    ext H
    refine ⟨fun hH ↦ ?_, ?_⟩
    · refine ⟨fun k ↦ e.symm '' (H k), ⟨fun k ↦ ?_, fun k ↦ ?_⟩, funext fun k ↦ ?_⟩
      · have hk := (hH.1 k).image_affineEquiv e.symm
        have hPeq : e.symm '' (e '' P) = P := by ext x; simp
        rwa [hPeq] at hk
      · have hss := hH.2 k
        refine ⟨Set.image_mono hss.subset, fun hsub ↦ hss.not_subset fun y hy ↦ ?_⟩
        obtain ⟨z, hz, hzy⟩ := hsub ⟨y, hy, rfl⟩
        exact (e.symm.injective hzy) ▸ hz
      · ext y
        simp only [φ, Set.mem_image]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ hxy ▸ (by simpa using hx),
          fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    · rintro ⟨G, hG, rfl⟩
      refine ⟨fun k ↦ (hG.1 k).image_affineEquiv e, fun k ↦ ?_⟩
      have hss := hG.2 k
      refine ⟨Set.image_mono hss.subset, fun hsub ↦ hss.not_subset fun x hx ↦ ?_⟩
      obtain ⟨z, hz, hzx⟩ := hsub ⟨x, hx, rfl⟩
      exact (e.injective hzx) ▸ hz
  rw [towerCount_def, towerCount_def, himg, Set.ncard_image_of_injective _ hinj]

section FiniteDimTowers

variable [FiniteDimensional ℝ E]

/-- Every `(d + 1)`-tower of a `(d + 1)`-dimensional polytope `P` restricts to a `d`-tower of its
unique facet `G (Fin.last d).castSucc`, giving `T(P) = ∑ F ∈ facetsFinset hP, T(F)`. -/
theorem towerCount_eq_sum_facets {d : ℕ} {P : Set E} (hP : IsPolytope P)
    (hdim : affineDim P = d + 1) :
    towerCount (d + 1) P = ∑ F ∈ facetsFinset hP, towerCount d F := by
  classical
  let τ : Set (Fin (d + 2) → Set E) := {G | IsTower (d + 1) P G}
  let facetOf : (Fin (d + 2) → Set E) → Set E := fun G ↦ G (Fin.last d).castSucc
  have hmaps : ∀ G ∈ τ, facetOf G ∈ facetsFinset hP := by
    intro G hG
    rw [mem_facetsFinset_iff hP, isFacet_iff_isKFace_sub_one (by omega), hdim,
      Nat.add_sub_cancel]
    exact hG.1 (Fin.last d).castSucc
  have hfin : τ.Finite := finite_towers (d + 1) hP
  change τ.ncard = ∑ F ∈ facetsFinset hP, towerCount d F
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := facetOf)
    (s := hfin.toFinset) (t := facetsFinset hP) fun G hG ↦ hmaps G (hfin.mem_toFinset.mp hG)
  rw [hpart]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP).mp hF
  let extTower : (Fin (d + 1) → Set E) → (Fin (d + 2) → Set E) := fun H ↦ Fin.snoc H P
  have hext_inj : Function.Injective extTower := fun H₁ H₂ h ↦ funext fun k ↦ by
    have := congrFun h k.castSucc
    simpa [extTower] using this
  have hfib : ((hfin.toFinset.filter fun G ↦ facetOf G = F : Finset _) :
      Set (Fin (d + 2) → Set E)) =
      extTower '' {H : Fin (d + 1) → Set E | IsTower d F H} := by
    ext G
    simp only [Finset.coe_filter, hfin.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image, τ, facetOf]
    refine ⟨fun ⟨hG, hGF⟩ ↦ ?_, ?_⟩
    · refine ⟨fun k ↦ G k.castSucc, ⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
      · have hk := hG.1 k.castSucc
        have hsub : G k.castSucc ⊆ F := by
          rw [← hGF]
          have hmono : ∀ n : ℕ, ∀ j : Fin (d + 1), j.val + n = d →
              G j.castSucc ⊆ G (Fin.last d).castSucc := by
            intro n
            induction n with
            | zero =>
              intro j hj
              have heq : j = Fin.last d := Fin.ext (by simp; omega)
              subst heq; exact Subset.rfl
            | succ n ihn =>
              intro j hj
              let j₀ : Fin (d + 1) := ⟨j.val, by omega⟩
              let j' : Fin (d + 1) := ⟨j.val + 1, by omega⟩
              have hstep : G j.castSucc ⊆ G j'.castSucc := by
                have hinc := hG.2 j₀
                have hj₀_eq : j₀.castSucc = j.castSucc := Fin.ext rfl
                have hj'_eq : j₀.succ = j'.castSucc := Fin.ext rfl
                rw [hj₀_eq, hj'_eq] at hinc
                exact hinc.subset
              exact hstep.trans (ihn j' (by simp [j']; omega))
          exact hmono (d - k.val) k (by omega)
        exact ⟨hk.1.mono hF_fac.1.subset hsub, hk.2⟩
      · exact hG.2 k.castSucc
      · ext k
        refine Fin.lastCases ?_ (fun j ↦ by simp [extTower]) k
        simp only [extTower, Fin.snoc_last]
        rw [hG.top_eq hP.convex hdim]
    · rintro ⟨H, hH, rfl⟩
      have hHtop : H (Fin.last d) = F :=
        hH.top_eq (hF_fac.1.convex hP.convex) (by have := hF_fac.2.2.2; omega)
      refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, by simp [extTower, hHtop]⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [extTower, Fin.snoc_last, Fin.val_last]
          exact ⟨isFace_self P, hF_fac.2.1.mono hF_fac.1.subset, hdim⟩
        · simp only [extTower, Fin.snoc_castSucc, Fin.val_castSucc]
          exact ⟨hF_fac.1.trans hP (hH.1 j).1, (hH.1 j).2⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · change (Fin.snoc H P : Fin (d + 2) → Set E) (Fin.last d).castSucc ⊂
            (Fin.snoc H P : Fin (d + 2) → Set E) (Fin.last (d + 1))
          rw [Fin.snoc_castSucc, Fin.snoc_last, hHtop]
          exact ⟨hF_fac.1.subset, fun hPF ↦ hF_fac.2.2.1 (Subset.antisymm hF_fac.1.subset hPF)⟩
        · change (Fin.snoc H P : Fin (d + 2) → Set E) j.castSucc.castSucc ⊂
            (Fin.snoc H P : Fin (d + 2) → Set E) j.castSucc.succ
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hH.2 j
  rw [← Set.ncard_coe_finset, hfib, Set.ncard_image_of_injective _ hext_inj, towerCount_def]

/-- Number of `k`-faces of `P`. -/
noncomputable def kFaceCount (P : Set E) (k : ℕ) : ℕ := faceCount P k

omit [FiniteDimensional ℝ E] in
theorem kFaceCount_def (P : Set E) (k : ℕ) : kFaceCount P k = faceCount P k := rfl

/-- Every `k`-face (`k ≤ d`) of a `d`-dimensional polytope `P` extends to at least one `d`-tower,
hence `kFaceCount P k ≤ towerCount d P`. -/
theorem kFaceCount_le_towerCount {d : ℕ} {P : Set E} (hP : IsPolytope P)
    (hdim : affineDim P = d) {k : ℕ} (hk : k ≤ d) :
    kFaceCount P k ≤ towerCount d P := by
  classical
  have hdown : ∀ m : ℕ, ∀ Q : Set E, IsPolytope Q → Q.Nonempty → affineDim Q = m →
      ∃ H : Fin (m + 1) → Set E, IsTower m Q H := by
    intro m
    induction m with
    | zero =>
      intro Q _ hQne hQ0
      refine ⟨fun _ ↦ Q, fun j ↦ ?_, fun j ↦ j.elim0⟩
      fin_cases j
      exact ⟨isFace_self Q, hQne, hQ0⟩
    | succ m ih =>
      intro Q hQ hQne hQm
      obtain ⟨v, hv⟩ : (Q.extremePoints ℝ).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hQne.ne_empty (by rw [hQ.convexHull_extremePoints, hemp, convexHull_empty])
      have hv_face : IsFace Q ({v} : Set E) :=
        (hQ.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
      have hv_ne : ({v} : Set E) ≠ Q := fun h ↦ by
        have := congrArg affineDim h
        simp only [affineDim_singleton] at this
        omega
      obtain ⟨F, hF, -⟩ := exists_isFacet_superset hQ hv_face (singleton_nonempty v) hv_ne
      obtain ⟨H', hH'⟩ := ih F (hQ.of_isFace hF.1) hF.2.1 (by have := hF.2.2.2; omega)
      have hH'top : H' (Fin.last m) = F :=
        hH'.top_eq (hF.1.convex hQ.convex) (by have := hF.2.2.2; omega)
      refine ⟨Fin.snoc H' Q, fun j ↦ ?_, fun j ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last, Fin.val_last]
          exact ⟨isFace_self Q, hQne, hQm⟩
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact ⟨hF.1.trans hQ (hH'.1 i).1, (hH'.1 i).2⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · change (Fin.snoc H' Q : Fin (m + 2) → Set E) (Fin.last m).castSucc ⊂
            (Fin.snoc H' Q : Fin (m + 2) → Set E) (Fin.last (m + 1))
          rw [Fin.snoc_castSucc, Fin.snoc_last, hH'top]
          exact ⟨hF.1.subset, fun hQF ↦ hF.2.2.1 (Subset.antisymm hF.1.subset hQF)⟩
        · change (Fin.snoc H' Q : Fin (m + 2) → Set E) i.castSucc.castSucc ⊂
            (Fin.snoc H' Q : Fin (m + 2) → Set E) i.castSucc.succ
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hH'.2 i
  have hup : ∀ m : ℕ, (hm : m ≤ d) → ∀ F : Set E, IsKFace P m F →
      ∃ G : Fin (d + 1) → Set E, IsTower d P G ∧ G ⟨m, by omega⟩ = F := by
    intro m hm
    induction m with
    | zero =>
      intro F hF
      have hstep : ∀ n : ℕ, n ≤ d → ∃ G : Fin (d + 1) → Set E,
          (∀ j : Fin (d + 1), j.val ≤ n → IsKFace P j (G j)) ∧
          (∀ j : Fin d, j.val < n → G j.castSucc ⊂ G j.succ) ∧
          G 0 = F := by
        intro n hn
        induction n with
        | zero =>
          refine ⟨fun _ ↦ F, fun j hj ↦ ?_, fun j hj ↦ by omega, rfl⟩
          have hj0 : j.val = 0 := by omega
          simpa [hj0] using hF
        | succ n ihn =>
          obtain ⟨G, hG_face, hG_inc, hG0⟩ := ihn (by omega)
          have hGn : IsKFace P n (G ⟨n, by omega⟩) := hG_face ⟨n, by omega⟩ (le_refl n)
          obtain ⟨F', hsub', hF'⟩ := exists_isKFace_succ_of_isKFace hP hGn (by omega)
          let G' : Fin (d + 1) → Set E := fun j ↦ if j.val = n + 1 then F' else G j
          refine ⟨G', fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
          · dsimp only [G']
            split_ifs with heq
            · simpa [heq] using hF'
            · exact hG_face j (by omega)
          · dsimp only [G']
            have hne1 : j.castSucc.val ≠ n + 1 := by simp; omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
            split_ifs with heq2
            · simp only [Fin.val_succ] at heq2
              have hj_eq : j.castSucc = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
              rw [hj_eq]
              refine ⟨hsub', fun hsub2 ↦ ?_⟩
              have hd1 := hGn.2.2
              have hd2 := hF'.2.2
              rw [Subset.antisymm hsub' hsub2] at hd1
              omega
            · simp only [Fin.val_succ] at heq2
              exact hG_inc j (by omega)
          · simp [G', hG0]
      obtain ⟨G, hGf, hGi, hG0⟩ := hstep d (le_refl d)
      exact ⟨G, ⟨fun j ↦ hGf j (Nat.le_of_lt_succ j.2), fun j ↦ hGi j j.2⟩, hG0⟩
    | succ m ihm =>
      intro F hF
      have hF_poly : IsPolytope F := hP.of_isFace hF.1
      have hF_dim : affineDim F = m + 1 := hF.2.2
      obtain ⟨H, hH⟩ := hdown (m + 1) F hF_poly hF.2.1 hF_dim
      have hHtop : H (Fin.last (m + 1)) = F := hH.top_eq (hF.1.convex hP.convex) hF_dim
      have hHm : IsKFace P m (H (Fin.last m).castSucc) := by
        have hm' := hH.1 (Fin.last m).castSucc
        simp only [Fin.val_castSucc, Fin.val_last] at hm'
        exact ⟨hF.1.trans hP hm'.1, hm'.2⟩
      obtain ⟨G₀, hG₀, hG₀m⟩ := ihm (by omega) (H (Fin.last m).castSucc) hHm
      have hstep : ∀ n : ℕ, m + 1 ≤ n → n ≤ d → ∃ G : Fin (d + 1) → Set E,
          (∀ j : Fin (d + 1), j.val ≤ n → IsKFace P j (G j)) ∧
          (∀ j : Fin d, j.val < n → G j.castSucc ⊂ G j.succ) ∧
          G ⟨m + 1, by omega⟩ = F := by
        intro n hmn hnd
        induction n with
        | zero => omega
        | succ n ihn =>
          by_cases hbase : m = n
          · subst hbase
            let G : Fin (d + 1) → Set E := fun j ↦ if j.val = m + 1 then F else G₀ j
            refine ⟨G, fun j hj ↦ ?_, fun j hj ↦ ?_, by simp [G]⟩
            · dsimp only [G]
              split_ifs with heq
              · simpa [heq] using hF
              · exact hG₀.1 j
            · dsimp only [G]
              have hne1 : j.castSucc.val ≠ m + 1 := by simp; omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
              split_ifs with heq2
              · simp only [Fin.val_succ] at heq2
                have hj_eq : j.castSucc = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
                rw [hj_eq, hG₀m]
                have hsub : H (Fin.last m).castSucc ⊂ H (Fin.last (m + 1)) := by
                  simpa using hH.2 (Fin.last m)
                rwa [hHtop] at hsub
              · exact hG₀.2 j
          · obtain ⟨G, hG_face, hG_inc, hGm1⟩ := ihn (by omega) (by omega)
            have hGn : IsKFace P n (G ⟨n, by omega⟩) := hG_face ⟨n, by omega⟩ (le_refl n)
            obtain ⟨F', hsub', hF'⟩ := exists_isKFace_succ_of_isKFace hP hGn (by omega)
            let G' : Fin (d + 1) → Set E := fun j ↦ if j.val = n + 1 then F' else G j
            refine ⟨G', fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
            · dsimp only [G']
              split_ifs with heq
              · simpa [heq] using hF'
              · exact hG_face j (by omega)
            · dsimp only [G']
              have hne1 : j.castSucc.val ≠ n + 1 := by simp; omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
              split_ifs with heq2
              · simp only [Fin.val_succ] at heq2
                have hj_eq : j.castSucc = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
                rw [hj_eq]
                refine ⟨hsub', fun hsub2 ↦ ?_⟩
                have hd1 := hGn.2.2
                have hd2 := hF'.2.2
                rw [Subset.antisymm hsub' hsub2] at hd1
                omega
              · simp only [Fin.val_succ] at heq2
                exact hG_inc j (by omega)
            · simp only [G', show m + 1 ≠ n + 1 by omega, ↓reduceIte, hGm1]
      obtain ⟨G₂, hGf₂, hGi₂, hGm1₂⟩ := hstep d hm (le_refl d)
      exact ⟨G₂, ⟨fun j ↦ hGf₂ j (Nat.le_of_lt_succ j.2), fun j ↦ hGi₂ j j.2⟩, hGm1₂⟩
  let evalK : (Fin (d + 1) → Set E) → Set E := fun G ↦ G ⟨k, by omega⟩
  have hsub : {F : Set E | IsKFace P k F} ⊆ evalK '' {G : Fin (d + 1) → Set E | IsTower d P G} := by
    intro F hF
    obtain ⟨G, hG, hGk⟩ := hup k hk F hF
    exact ⟨G, hG, hGk⟩
  have hfin_k : {F : Set E | IsKFace P k F}.Finite := hP.finite_faces.subset fun _ h ↦ h.1
  have hfin_t : {G : Fin (d + 1) → Set E | IsTower d P G}.Finite := finite_towers d hP
  calc kFaceCount P k = Nat.card {F : Set E // IsKFace P k F} := rfl
    _ = {F : Set E | IsKFace P k F}.ncard := Nat.card_coe_set_eq {F : Set E | IsKFace P k F}
    _ ≤ (evalK '' {G : Fin (d + 1) → Set E | IsTower d P G}).ncard :=
        Set.ncard_le_ncard hsub (hfin_t.image evalK)
    _ ≤ {G : Fin (d + 1) → Set E | IsTower d P G}.ncard := Set.ncard_image_le hfin_t
    _ = towerCount d P := rfl

end FiniteDimTowers

end Towers

end Papers.arxiv_2606_30856
