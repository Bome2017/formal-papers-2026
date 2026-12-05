module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.OswaldErrorEstimate
public import PaperLib.NumericalAnalysis.FiniteElement.OswaldNodalAveraging
public import Papers.arxiv_2611_13588.WellPosedness

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2611_13588.AposterioriHelpers

/-!
# Non-Degenerate Two-Cell Heterogeneous Anisotropic Witness

Constructs a concrete two-triangle conforming face-to-face mixed-boundary reaction-diffusion
problem on the unit square `(0, 1)² ⊂ ℝ²` with heterogeneous anisotropic cellwise diffusion
tensors `K_lo = diag(1, 2)` and `K_hi = diag(2, 1)` (`χ_K = 2`), establishing joint intended-domain
non-vacuity of the continuous weak solution, prediction scheme, and bound-preserving
mass-conservative dG and `L²` correction schemes under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Two-Cell Unit-Square Mesh, Face-to-Face Conformity, and Facet Connectivity -/

section WitnessMesh

/-- Open unit-square domain `(0, 1)² ⊂ ℝ²`. -/
abbrev witnessDomain : Set Euc[2] := TaylorHood.unitSquareOpen

/-- Lower-right triangle `{(0,0), (1,0), (1,1)}` of the two-cell unit-square triangulation. -/
abbrev witnessLo : MeshSimplex[2] := TaylorHood.lowerTri 1 one_pos 0 0

/-- Upper-left triangle `{(0,0), (1,1), (0,1)}` of the two-cell unit-square triangulation. -/
abbrev witnessHi : MeshSimplex[2] := TaylorHood.upperTri 1 one_pos 0 0

/-- Structured two-triangle mesh `{witnessLo, witnessHi}` covering `[0, 1]²`. -/
abbrev witnessMesh : Finset MeshSimplex[2] := TaylorHood.uniformTriMesh 1 one_pos

theorem witnessLo_ne_witnessHi : witnessLo ≠ witnessHi := by
  intro h
  have h1 := congrArg (fun S : MeshSimplex[2] ↦ (S.points 1).ofLp 1) h
  rw [TaylorHood.lowerTri_points_one, TaylorHood.upperTri_points_one] at h1
  simp [TaylorHood.gridPoint_one] at h1

theorem mem_witnessMesh_iff (T : MeshSimplex[2]) :
    T ∈ witnessMesh ↔ T = witnessLo ∨ T = witnessHi := by
  rw [TaylorHood.mem_uniformTriMesh_iff]
  constructor
  · rintro ⟨i, j, h⟩
    rw [Fin.eq_zero i, Fin.eq_zero j] at h
    exact h
  · intro h
    exact ⟨0, 0, h⟩

theorem witnessMesh_card : witnessMesh.card = 2 := by
  simp

/-- Conformity, shape regularity (`σ = 2 + 2√2`), and quasi-uniformity (`Q = 1`) of
`witnessMesh`. -/
theorem witnessMesh_isConforming :
    IsConformingMesh witnessDomain witnessMesh (2 + 2 * Real.sqrt 2) 1 :=
  isConformingMesh_uniformTriMesh 1 one_pos

theorem witnessLo_mem : witnessLo ∈ witnessMesh :=
  TaylorHood.lowerTri_mem_uniformTriMesh one_pos 0 0

theorem witnessHi_mem : witnessHi ∈ witnessMesh :=
  TaylorHood.upperTri_mem_uniformTriMesh one_pos 0 0

private lemma witnessLo_closedInterior_iff (x : Euc[2]) :
    x ∈ witnessLo.closedInterior ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 := by
  simpa [witnessLo] using TaylorHood.mem_lowerTri_closedInterior_iff one_pos 0 0 x

private lemma witnessHi_closedInterior_iff (x : Euc[2]) :
    x ∈ witnessHi.closedInterior ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 ≤ x 1 := by
  simpa [witnessHi] using TaylorHood.mem_upperTri_closedInterior_iff one_pos 0 0 x

private lemma diag_convexHull_eq (x : Euc[2]) :
    x ∈ convexHull ℝ ({TaylorHood.gridPoint 1 0 0, TaylorHood.gridPoint 1 1 1} : Set Euc[2]) ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 0 = x 1 := by
  rw [convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp [TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one, ht0, ht1]
  · rintro ⟨hx0, hx1, heq⟩
    refine ⟨x 0, ⟨hx0, hx1⟩, ?_⟩
    ext k; fin_cases k
    · simp [TaylorHood.gridPoint_zero]
    · simp [TaylorHood.gridPoint_one, heq]

/-- `witnessMesh` satisfies Ciarlet's face-to-face simplicial complex condition. -/
theorem witnessMesh_isFaceToFace : IsFaceToFaceMesh witnessMesh := by
  intro T₁ T₂ h₁ h₂
  rw [mem_witnessMesh_iff] at h₁ h₂
  have hinter_diag :
      witnessLo.closedInterior ∩ witnessHi.closedInterior =
        convexHull ℝ (Set.range witnessLo.points ∩ Set.range witnessHi.points) := by
    have hrng : Set.range witnessLo.points ∩ Set.range witnessHi.points =
        {TaylorHood.gridPoint 1 0 0, TaylorHood.gridPoint 1 1 1} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
        fin_cases a
        · exact Or.inl rfl
        · exfalso
          change witnessHi.points b = witnessLo.points 1 at hb
          have hmem : witnessLo.points 1 ∈ witnessHi.closedInterior := by
            rw [← hb]; exact Affine.Simplex.point_mem_closedInterior witnessHi b
          rw [witnessHi_closedInterior_iff, TaylorHood.lowerTri_points_one,
            TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one] at hmem
          norm_num at hmem
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩
    rw [hrng]
    ext x
    rw [Set.mem_inter_iff, witnessLo_closedInterior_iff, witnessHi_closedInterior_iff,
      diag_convexHull_eq]
    exact ⟨fun ⟨⟨a0, a1, _, _, ale⟩, ⟨_, _, _, _, age⟩⟩ ↦ ⟨a0, a1, le_antisymm age ale⟩,
      fun ⟨a0, a1, heq⟩ ↦ ⟨⟨a0, a1, heq ▸ a0, heq ▸ a1, heq.ge⟩,
        ⟨a0, a1, heq ▸ a0, heq ▸ a1, heq.le⟩⟩⟩
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · simp [Affine.Simplex.convexHull_eq_closedInterior]
  · exact hinter_diag
  · rw [Set.inter_comm (witnessHi.closedInterior), Set.inter_comm (Set.range witnessHi.points)]
    exact hinter_diag
  · simp [Affine.Simplex.convexHull_eq_closedInterior]

private lemma affineMap_ext_on_simplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : MeshSimplex[2]) {f g : Euc[2] →ᵃ[ℝ] E}
    (h : ∀ i : Fin 3, f (T.points i) = g (T.points i)) : f = g := by
  ext x
  have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw f
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw g
  rw [hx] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Function.comp_apply, simplexAffineBasis_apply]
  congr 1; ext i; rw [h i]

/-- Explicit barycentric coordinates on `witnessLo`. -/
theorem barycentricCoord_witnessLo (x : Euc[2]) :
    barycentricCoord witnessLo 0 x = 1 - x.ofLp 0 ∧
    barycentricCoord witnessLo 1 x = x.ofLp 0 - x.ofLp 1 ∧
    barycentricCoord witnessLo 2 x = x.ofLp 1 := by
  have h0 : barycentricCoord witnessLo 0 =
      AffineMap.const ℝ Euc[2] 1 - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_simplex witnessLo fun j ↦ ?_
    rw [barycentricCoord_apply_vertex]; fin_cases j <;>
      simp [witnessLo, TaylorHood.gridPoint_zero]
  have h2 : barycentricCoord witnessLo 2 =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_simplex witnessLo fun j ↦ ?_
    rw [barycentricCoord_apply_vertex]; fin_cases j <;>
      simp [witnessLo, TaylorHood.gridPoint_one]
  have hx0 : barycentricCoord witnessLo 0 x = 1 - x.ofLp 0 := by rw [h0]; rfl
  have hx2 : barycentricCoord witnessLo 2 x = x.ofLp 1 := by rw [h2]; rfl
  have hsum := sum_barycentricCoord witnessLo x
  rw [Fin.sum_univ_three, hx0, hx2] at hsum
  exact ⟨hx0, by linarith, hx2⟩

/-- Explicit barycentric coordinates on `witnessHi`. -/
theorem barycentricCoord_witnessHi (x : Euc[2]) :
    barycentricCoord witnessHi 0 x = 1 - x.ofLp 1 ∧
    barycentricCoord witnessHi 1 x = x.ofLp 0 ∧
    barycentricCoord witnessHi 2 x = x.ofLp 1 - x.ofLp 0 := by
  have h0 : barycentricCoord witnessHi 0 =
      AffineMap.const ℝ Euc[2] 1 - (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_simplex witnessHi fun j ↦ ?_
    rw [barycentricCoord_apply_vertex]; fin_cases j <;>
      simp [witnessHi, TaylorHood.gridPoint_one]
  have h1 : barycentricCoord witnessHi 1 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_simplex witnessHi fun j ↦ ?_
    rw [barycentricCoord_apply_vertex]; fin_cases j <;>
      simp [witnessHi, TaylorHood.gridPoint_zero]
  have hx0 : barycentricCoord witnessHi 0 x = 1 - x.ofLp 1 := by rw [h0]; rfl
  have hx1 : barycentricCoord witnessHi 1 x = x.ofLp 0 := by rw [h1]; rfl
  have hsum := sum_barycentricCoord witnessHi x
  rw [Fin.sum_univ_three, hx0, hx1] at hsum
  exact ⟨hx0, hx1, by linarith⟩

private lemma simplexFace_witnessLo_one_eq_witnessHi_two :
    simplexFace witnessLo 1 = simplexFace witnessHi 2 := by
  ext x
  simp only [mem_simplexFace_iff, witnessLo_closedInterior_iff, witnessHi_closedInterior_iff,
    (barycentricCoord_witnessLo x).2.1, (barycentricCoord_witnessHi x).2.2]
  constructor <;> rintro ⟨⟨a, b, c, d, _⟩, h⟩
  · exact ⟨⟨a, b, c, d, by linarith⟩, by linarith⟩
  · exact ⟨⟨a, b, c, d, by linarith⟩, by linarith⟩

private lemma witnessLo_face_zero_subset : simplexFace witnessLo 0 ⊆ frontier witnessDomain := by
  intro x ⟨hx, h0⟩
  change barycentricCoord witnessLo 0 x = 0 at h0
  rw [witnessLo_closedInterior_iff] at hx
  rw [(barycentricCoord_witnessLo x).1] at h0
  change x ∈ TaylorHood.unitSquareBoundary
  rw [TaylorHood.mem_unitSquareBoundary_iff]
  exact ⟨⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2.1⟩⟩, Or.inr (Or.inl (by linarith))⟩

private lemma witnessLo_face_two_subset : simplexFace witnessLo 2 ⊆ frontier witnessDomain := by
  intro x ⟨hx, h2⟩
  change barycentricCoord witnessLo 2 x = 0 at h2
  rw [witnessLo_closedInterior_iff] at hx
  rw [(barycentricCoord_witnessLo x).2.2] at h2
  change x ∈ TaylorHood.unitSquareBoundary
  rw [TaylorHood.mem_unitSquareBoundary_iff]
  exact ⟨⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2.1⟩⟩, Or.inr (Or.inr (Or.inl h2))⟩

private lemma witnessHi_face_zero_subset : simplexFace witnessHi 0 ⊆ frontier witnessDomain := by
  intro x ⟨hx, h0⟩
  change barycentricCoord witnessHi 0 x = 0 at h0
  rw [witnessHi_closedInterior_iff] at hx
  rw [(barycentricCoord_witnessHi x).1] at h0
  change x ∈ TaylorHood.unitSquareBoundary
  rw [TaylorHood.mem_unitSquareBoundary_iff]
  exact ⟨⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2.1⟩⟩, Or.inr (Or.inr (Or.inr (by linarith)))⟩

private lemma witnessHi_face_one_subset : simplexFace witnessHi 1 ⊆ frontier witnessDomain := by
  intro x ⟨hx, h1⟩
  change barycentricCoord witnessHi 1 x = 0 at h1
  rw [witnessHi_closedInterior_iff] at hx
  rw [(barycentricCoord_witnessHi x).2.1] at h1
  change x ∈ TaylorHood.unitSquareBoundary
  rw [TaylorHood.mem_unitSquareBoundary_iff]
  exact ⟨⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2.1⟩⟩, Or.inl h1⟩

private lemma witnessLo_face_one_not_subset :
    ¬ simplexFace witnessLo 1 ⊆ frontier witnessDomain := by
  intro hsub
  let m : Euc[2] := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hm_face : m ∈ simplexFace witnessLo 1 := by
    rw [mem_simplexFace_iff, witnessLo_closedInterior_iff, (barycentricCoord_witnessLo m).2.1]
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hm_fr : m ∈ TaylorHood.unitSquareBoundary := hsub hm_face
  rw [TaylorHood.mem_unitSquareBoundary_iff] at hm_fr
  simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one] at hm_fr
  rcases hm_fr.2 with h | h | h | h <;> norm_num at h

private lemma witnessHi_face_two_not_subset :
    ¬ simplexFace witnessHi 2 ⊆ frontier witnessDomain := by
  rw [← simplexFace_witnessLo_one_eq_witnessHi_two]
  exact witnessLo_face_one_not_subset

theorem witnessLo_one_mem_interiorMeshFacets :
    (witnessLo, (1 : Fin 3)) ∈ interiorMeshFacets witnessDomain witnessMesh :=
  mem_interiorMeshFacets_iff.mpr ⟨witnessLo_mem, witnessLo_face_one_not_subset⟩

theorem witnessHi_two_mem_interiorMeshFacets :
    (witnessHi, (2 : Fin 3)) ∈ interiorMeshFacets witnessDomain witnessMesh :=
  mem_interiorMeshFacets_iff.mpr ⟨witnessHi_mem, witnessHi_face_two_not_subset⟩

theorem interiorPartner_witnessLo_one :
    witnessMesh_isConforming.interiorPartner (witnessLo, (1 : Fin 3)) =
      (witnessHi, (2 : Fin 3)) := by
  refine (witnessMesh_isConforming.existsUnique_interiorPartner
    witnessLo_one_mem_interiorMeshFacets).unique
    (witnessMesh_isConforming.interiorPartner_spec witnessLo_one_mem_interiorMeshFacets) ?_
  refine ⟨witnessHi_two_mem_interiorMeshFacets, simplexFace_witnessLo_one_eq_witnessHi_two, ?_⟩
  exact simplexOutwardNormal_eq_neg_of_simplexFace_eq
    (witnessMesh_isConforming.disjoint_interior witnessHi_mem witnessLo_mem
      witnessLo_ne_witnessHi.symm)
    simplexFace_witnessLo_one_eq_witnessHi_two.symm

/-- Every point `s : Euc[2]` has a facet-connected element patch in `witnessMesh`. -/
theorem witnessMesh_facetConnected (s : Euc[2]) :
    IsFacetConnectedAt witnessDomain witnessMesh s := by
  intro T₁ T₂ h₁ h₂
  obtain ⟨hT₁, hs₁⟩ := mem_nodePatch_iff.mp h₁
  obtain ⟨hT₂, hs₂⟩ := mem_nodePatch_iff.mp h₂
  rw [mem_witnessMesh_iff] at hT₁ hT₂
  rcases hT₁ with rfl | rfl <;> rcases hT₂ with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ?_
    refine ⟨witnessLo_mem, witnessHi_mem, 1, 2, witnessLo_one_mem_interiorMeshFacets,
      simplexFace_witnessLo_one_eq_witnessHi_two, ?_⟩
    rw [mem_simplexFace_iff, (barycentricCoord_witnessLo s).2.1]
    exact ⟨hs₁, sub_eq_zero.mpr (le_antisymm
      ((witnessLo_closedInterior_iff s).mp hs₁).2.2.2.2
      ((witnessHi_closedInterior_iff s).mp hs₂).2.2.2.2).symm⟩
  · refine Relation.ReflTransGen.single ?_
    refine ⟨witnessHi_mem, witnessLo_mem, 2, 1, witnessHi_two_mem_interiorMeshFacets,
      simplexFace_witnessLo_one_eq_witnessHi_two.symm, ?_⟩
    rw [mem_simplexFace_iff, (barycentricCoord_witnessHi s).2.2]
    exact ⟨hs₁, sub_eq_zero.mpr (le_antisymm
      ((witnessLo_closedInterior_iff s).mp hs₂).2.2.2.2
      ((witnessHi_closedInterior_iff s).mp hs₁).2.2.2.2)⟩
  · exact Relation.ReflTransGen.refl

/-- Dirichlet boundary facets: right (`x₀ = 1`), bottom (`x₁ = 0`), and left (`x₀ = 0`) edges. -/
def witnessGammaD : Finset (MeshSimplex[2] × Fin 3) := by
  classical
  exact {(witnessLo, 0), (witnessLo, 2), (witnessHi, 1)}

/-- Neumann boundary facet: top edge (`x₁ = 1`). -/
def witnessGammaN : Finset (MeshSimplex[2] × Fin 3) := by
  classical
  exact {(witnessHi, 0)}

theorem witnessGammaD_nonempty : witnessGammaD.Nonempty := by
  classical
  exact ⟨(witnessLo, 0), by simp [witnessGammaD]⟩

theorem witnessGammaN_nonempty : witnessGammaN.Nonempty := by
  classical
  exact ⟨(witnessHi, 0), by simp [witnessGammaN]⟩

/-- `(witnessGammaD, witnessGammaN)` partitions `boundaryMeshFacets witnessDomain witnessMesh`. -/
theorem witness_isBoundaryFacetPartition :
    IsBoundaryFacetPartition witnessDomain witnessMesh witnessGammaD witnessGammaN := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [witnessGammaD, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_boundaryMeshFacets_iff.mpr ⟨witnessLo_mem, witnessLo_face_zero_subset⟩
    · exact mem_boundaryMeshFacets_iff.mpr ⟨witnessLo_mem, witnessLo_face_two_subset⟩
    · exact mem_boundaryMeshFacets_iff.mpr ⟨witnessHi_mem, witnessHi_face_one_subset⟩
  · intro p hp
    simp only [witnessGammaN, Finset.mem_singleton] at hp
    rcases hp with rfl
    exact mem_boundaryMeshFacets_iff.mpr ⟨witnessHi_mem, witnessHi_face_zero_subset⟩
  · rw [Finset.disjoint_left]
    intro p hpD hpN
    simp only [witnessGammaN, Finset.mem_singleton] at hpN
    subst hpN
    simp only [witnessGammaD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpD
    rcases hpD with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact witnessLo_ne_witnessHi h.symm
    · exact witnessLo_ne_witnessHi h.symm
    · norm_num at h
  · intro p hp
    obtain ⟨hTm, hsub⟩ := mem_boundaryMeshFacets_iff.mp hp
    rw [mem_witnessMesh_iff] at hTm
    rcases p with ⟨T, i⟩
    dsimp only at hTm hsub
    rcases hTm with rfl | rfl
    · fin_cases i
      · exact Or.inl (by simp [witnessGammaD])
      · exact absurd hsub witnessLo_face_one_not_subset
      · exact Or.inl (by simp [witnessGammaD])
    · fin_cases i
      · exact Or.inr (by simp [witnessGammaN])
      · exact Or.inl (by simp [witnessGammaD])
      · exact absurd hsub witnessHi_face_two_not_subset

end WitnessMesh

/-! ### 2. Explicit Outward Normals, Heterogeneous Tensor, and Weak Solution -/

section WitnessPDE

private lemma witnessLo_normals :
    simplexOutwardNormal witnessLo 0 = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
    simplexOutwardNormal witnessLo 1 = WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] ∧
    simplexOutwardNormal witnessLo 2 = WithLp.toLp 2 ![(0 : ℝ), -1] := by
  have hgrad : ∀ (i : Fin 3) (c : Fin 2),
      (affineGrad (barycentricCoord witnessLo i)).ofLp c =
        barycentricCoord witnessLo i (EuclideanSpace.single c (1 : ℝ)) -
          barycentricCoord witnessLo i 0 := fun i c ↦ by
    have h := inner_affineGrad_sub (barycentricCoord witnessLo i) 0
      (EuclideanSpace.single c (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right] at h
    simpa only [one_mul, RCLike.conj_to_real] using h
  have hg0 : affineGrad (barycentricCoord witnessLo 0) = WithLp.toLp 2 ![(-1 : ℝ), 0] := by
    ext c; rw [hgrad 0 c, (barycentricCoord_witnessLo _).1, (barycentricCoord_witnessLo _).1]
    fin_cases c <;> simp
  have hg1 : affineGrad (barycentricCoord witnessLo 1) = WithLp.toLp 2 ![(1 : ℝ), -1] := by
    ext c; rw [hgrad 1 c, (barycentricCoord_witnessLo _).2.1,
      (barycentricCoord_witnessLo _).2.1]
    fin_cases c <;> simp
  have hg2 : affineGrad (barycentricCoord witnessLo 2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext c; rw [hgrad 2 c, (barycentricCoord_witnessLo _).2.2,
      (barycentricCoord_witnessLo _).2.2]
    fin_cases c <;> simp
  have hn0 : ‖WithLp.toLp 2 ![(-1 : ℝ), 0]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hn1 : ‖WithLp.toLp 2 ![(1 : ℝ), -1]‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]; congr 1; simp [Fin.sum_univ_two]; norm_num
  have hn2 : ‖WithLp.toLp 2 ![(0 : ℝ), 1]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · ext c; rw [simplexOutwardNormal_def, simplexAltitude_def, hg0, hn0, inv_one]
    fin_cases c <;> simp
  · ext c; rw [simplexOutwardNormal_def, simplexAltitude_def, hg1, hn1]
    fin_cases c <;> simp
  · ext c; rw [simplexOutwardNormal_def, simplexAltitude_def, hg2, hn2, inv_one]
    fin_cases c <;> simp

private lemma witnessHi_normals :
    simplexOutwardNormal witnessHi 0 = WithLp.toLp 2 ![(0 : ℝ), 1] ∧
    simplexOutwardNormal witnessHi 1 = WithLp.toLp 2 ![(-1 : ℝ), 0] ∧
    simplexOutwardNormal witnessHi 2 = WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
  have hgrad : ∀ (i : Fin 3) (c : Fin 2),
      (affineGrad (barycentricCoord witnessHi i)).ofLp c =
        barycentricCoord witnessHi i (EuclideanSpace.single c (1 : ℝ)) -
          barycentricCoord witnessHi i 0 := fun i c ↦ by
    have h := inner_affineGrad_sub (barycentricCoord witnessHi i) 0
      (EuclideanSpace.single c (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right] at h
    simpa only [one_mul, RCLike.conj_to_real] using h
  have hg0 : affineGrad (barycentricCoord witnessHi 0) = WithLp.toLp 2 ![(0 : ℝ), -1] := by
    ext c; rw [hgrad 0 c, (barycentricCoord_witnessHi _).1, (barycentricCoord_witnessHi _).1]
    fin_cases c <;> simp
  have hg1 : affineGrad (barycentricCoord witnessHi 1) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext c; rw [hgrad 1 c, (barycentricCoord_witnessHi _).2.1,
      (barycentricCoord_witnessHi _).2.1]
    fin_cases c <;> simp
  have hg2 : affineGrad (barycentricCoord witnessHi 2) = WithLp.toLp 2 ![(-1 : ℝ), 1] := by
    ext c; rw [hgrad 2 c, (barycentricCoord_witnessHi _).2.2,
      (barycentricCoord_witnessHi _).2.2]
    fin_cases c <;> simp
  have hn0 : ‖WithLp.toLp 2 ![(0 : ℝ), -1]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hn1 : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hn2 : ‖WithLp.toLp 2 ![(-1 : ℝ), 1]‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]; congr 1; simp [Fin.sum_univ_two]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext c; rw [simplexOutwardNormal_def, simplexAltitude_def, hg0, hn0, inv_one]
    fin_cases c <;> simp
  · ext c; rw [simplexOutwardNormal_def, simplexAltitude_def, hg1, hn1, inv_one]
    fin_cases c <;> simp
  · ext c; rw [simplexOutwardNormal_def, simplexAltitude_def, hg2, hn2]
    fin_cases c <;> simp

/-- Diagonal `2 × 2` continuous linear diffusion tensor `diag(a, b)`. -/
def diagTensor (a b : ℝ) : Euc[2] →L[ℝ] Euc[2] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![a * x 0, b * x 1]
      map_add' := fun x y ↦ by ext c; fin_cases c <;> simp <;> ring
      map_smul' := fun r x ↦ by ext c; fin_cases c <;> simp <;> ring }

@[simp] theorem diagTensor_apply (a b : ℝ) (x : Euc[2]) :
    diagTensor a b x = WithLp.toLp 2 ![a * x 0, b * x 1] := rfl

private lemma diagTensor_symm (a b : ℝ) (x y : Euc[2]) :
    ⟪diagTensor a b x, y⟫ = ⟪x, diagTensor a b y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    diagTensor_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma diagTensor_bounds_one_two (x : Euc[2]) :
    1 * ‖x‖ ^ 2 ≤ ⟪diagTensor 1 2 x, x⟫ ∧ ⟪diagTensor 1 2 x, x⟫ ≤ 2 * ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hin : ⟪diagTensor 1 2 x, x⟫ = x 0 ^ 2 + 2 * x 1 ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      diagTensor_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hnorm, hin]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma diagTensor_bounds_two_one (x : Euc[2]) :
    1 * ‖x‖ ^ 2 ≤ ⟪diagTensor 2 1 x, x⟫ ∧ ⟪diagTensor 2 1 x, x⟫ ≤ 2 * ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hin : ⟪diagTensor 2 1 x, x⟫ = 2 * x 0 ^ 2 + x 1 ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      diagTensor_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hnorm, hin]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Cellwise heterogeneous anisotropic diffusion tensor assigning `diag(1, 2)` on `witnessLo`
and `diag(2, 1)` on `witnessHi`. -/
def witnessCellK (T : MeshSimplex[2]) : Euc[2] →L[ℝ] Euc[2] := by
  classical
  exact if T = witnessLo then diagTensor 1 2 else diagTensor 2 1

@[simp] theorem witnessCellK_lo : witnessCellK witnessLo = diagTensor 1 2 := by
  classical
  simp [witnessCellK]

@[simp] theorem witnessCellK_hi : witnessCellK witnessHi = diagTensor 2 1 := by
  classical
  simp [witnessCellK, witnessLo_ne_witnessHi.symm]

/-- Exact affine manufactured solution `u(x) = (1 + x₀ - x₁) / 2` on `(0, 1)²`. -/
def witnessExactFun (x : Euc[2]) : ℝ := (1 + x 0 - x 1) / 2

theorem witnessExactFun_continuous : Continuous witnessExactFun :=
  ((continuous_const.add (PiLp.continuous_apply 2 _ (0 : Fin 2))).sub
    (PiLp.continuous_apply 2 _ (1 : Fin 2))).div_const 2

theorem witnessExactFun_mem_polyFunSubmodule {p : ℕ} (hp : 1 ≤ p) :
    witnessExactFun ∈ Module.polyFunSubmodule Euc[2] p := by
  let q : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (1 / 2) + MvPolynomial.C (1 / 2) * MvPolynomial.X 0 +
      MvPolynomial.C (-1 / 2) * MvPolynomial.X 1
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨q, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    have hdeg_c : MvPolynomial.totalDegree
        (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) ≤ 1 := by
      rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    have hdeg_x0 : MvPolynomial.totalDegree
        (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≤
        1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X 0).le)
    have hdeg_x1 : MvPolynomial.totalDegree
        (MvPolynomial.C (-1 / 2 : ℝ) * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≤
        1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X 1).le)
    have hsub := (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le hdeg_c hdeg_x0)) hdeg_x1)
    exact hsub.trans hp
  · simp only [q, witnessExactFun, map_add, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    ring

theorem witnessExactFun_mem_Icc_of_mem_closure {x : Euc[2]} (hx : x ∈ closure witnessDomain) :
    witnessExactFun x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [TaylorHood.closure_unitSquareOpen, TaylorHood.mem_unitSquareClosed_iff] at hx
  rcases hx with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
  simp only [witnessExactFun, Set.mem_Icc]
  constructor <;> linarith

theorem witnessExactFun_memLp_domain :
    MemLp witnessExactFun 2 (volume.restrict witnessDomain) := by
  have hfin : IsFiniteMeasure (volume.restrict witnessDomain) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  obtain ⟨M, hM⟩ := TaylorHood.isCompact_unitSquareClosed.exists_bound_of_continuousOn
    witnessExactFun_continuous.continuousOn
  exact MemLp.of_bound witnessExactFun_continuous.aestronglyMeasurable M
    ((ae_restrict_iff' TaylorHood.isOpen_unitSquareOpen.measurableSet).mpr
      (.of_forall fun x hx ↦ hM x (TaylorHood.closure_unitSquareOpen ▸ subset_closure hx)))

/-- Heterogeneous anisotropic reaction-diffusion data with `μ = 1`, `K_lo = diag(1, 2)`,
`K_hi = diag(2, 1)`, `f = u`, `g_D = u`, and `g_N = -1/2`. -/
def witnessData : ReactionDiffusionData witnessDomain witnessMesh witnessGammaD witnessGammaN where
  μ := 1
  hμ := one_pos
  cellK := witnessCellK
  kSymm T _ := by
    classical
    dsimp only [witnessCellK]
    split_ifs <;> exact diagTensor_symm _ _
  kMinCell := fun _ ↦ 1
  kMaxCell := fun _ ↦ 2
  hkMin_pos _ _ := one_pos
  hk_bounds T _ := by
    classical
    dsimp only [witnessCellK]
    split_ifs
    · exact diagTensor_bounds_one_two
    · exact diagTensor_bounds_two_one
  f := witnessExactFun
  hf := witnessExactFun_memLp_domain
  gD := witnessExactFun
  hgD _ _ := memLp_face_continuous witnessExactFun_continuous
  gN := fun _ ↦ -1 / 2
  hgN _ _ := memLp_face_continuous continuous_const

theorem witnessData_heterogeneous :
    witnessData.cellK witnessLo ≠ witnessData.cellK witnessHi := by
  intro h
  have h0 := congrArg (fun L : Euc[2] →L[ℝ] Euc[2] ↦
    (L (WithLp.toLp 2 ![(1 : ℝ), 0])).ofLp 0) h
  change (witnessCellK witnessLo (WithLp.toLp 2 ![(1 : ℝ), 0])).ofLp 0 =
    (witnessCellK witnessHi (WithLp.toLp 2 ![(1 : ℝ), 0])).ofLp 0 at h0
  rw [witnessCellK_lo, witnessCellK_hi] at h0
  simp at h0

theorem witnessData_anisotropic_lo :
    witnessData.cellK witnessLo (WithLp.toLp 2 ![(1 : ℝ), 0]) ≠
      (2 : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 0] ∧
    witnessData.cellK witnessLo (WithLp.toLp 2 ![(0 : ℝ), 1]) =
      (2 : ℝ) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
  change witnessCellK witnessLo (WithLp.toLp 2 ![(1 : ℝ), 0]) ≠ _ ∧
    witnessCellK witnessLo (WithLp.toLp 2 ![(0 : ℝ), 1]) = _
  rw [witnessCellK_lo]
  constructor
  · intro h
    have h0 := congrArg (fun v : Euc[2] ↦ v.ofLp 0) h
    simp at h0
  · ext c; fin_cases c <;> simp

private lemma chiK_def' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q) :
    data.chiK hmesh = data.kMax hmesh / data.kMin hmesh := rfl

theorem witnessData_chiK : witnessData.chiK witnessMesh_isConforming = 2 := by
  have hkmin : witnessData.kMin witnessMesh_isConforming = 1 :=
    le_antisymm (witnessData.kMin_le_cell witnessMesh_isConforming witnessLo_mem)
      ((Finset.le_inf'_iff witnessMesh_isConforming.nonempty _).mpr fun _ _ ↦ le_rfl)
  have hkmax : witnessData.kMax witnessMesh_isConforming = 2 :=
    le_antisymm ((Finset.sup'_le_iff witnessMesh_isConforming.nonempty _).mpr fun _ _ ↦ le_rfl)
      (witnessData.cell_le_kMax witnessMesh_isConforming witnessLo_mem)
  rw [chiK_def', hkmin, hkmax, div_one]

/-- Polynomial matching condition (Eq. (4.1)) for `witnessData` at every polynomial degree
`p ≥ 1`. -/
theorem witnessData_eq_aposteriori_data {p : ℕ} (hp : 1 ≤ p) :
    (∀ b ∈ witnessGammaD,
      ∃ r ∈ Module.polyFunSubmodule Euc[2] p, EqOn witnessData.gD r (simplexFace b.1 b.2)) ∧
    (∀ b ∈ witnessGammaN,
      ∃ r ∈ Module.polyFunSubmodule Euc[2] p, EqOn witnessData.gN r (simplexFace b.1 b.2)) := by
  refine ⟨fun b _ ↦ ⟨witnessExactFun, witnessExactFun_mem_polyFunSubmodule hp, fun _ _ ↦ rfl⟩,
    fun b _ ↦ ⟨fun _ ↦ -1 / 2, ?_, fun _ _ ↦ rfl⟩⟩
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C (-1 / 2), ?_, fun _ ↦ by
    simp⟩
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]
  exact Nat.zero_le p

/-- Constant gradient vector `(1/2, -1/2)` of `witnessExactFun`. -/
def witnessGradVec : Euc[2] := WithLp.toLp 2 ![1 / 2, -1 / 2]

private lemma hasGradientAt_witnessExactFun (x : Euc[2]) :
    HasGradientAt witnessExactFun witnessGradVec x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun y : Euc[2] ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Euc[2] ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hlin : HasFDerivAt witnessExactFun
      ((1 / 2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) x := by
    convert (((hasFDerivAt_const (1 : ℝ) x).add h0).sub h1).const_mul (1 / 2 : ℝ) using 1
    · ext y; simp [witnessExactFun]; ring
    · ext v; simp [sub_eq_add_neg]
  convert hlin using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, sub_apply, smul_eq_mul]
  change ⟪witnessGradVec, v⟫ = (1 / 2 : ℝ) * (v.ofLp 0 - v.ofLp 1)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    witnessGradVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma witnessExactFun_contDiff : ContDiff ℝ 1 witnessExactFun := by
  have h0 : ContDiff ℝ 1 (fun y : Euc[2] ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 1 (fun y : Euc[2] ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have heq : witnessExactFun = fun y : Euc[2] ↦ (1 / 2 : ℝ) * (1 + y 0 - y 1) := by
    ext y; simp [witnessExactFun]; ring
  rw [heq]
  exact contDiff_const.mul ((contDiff_const.add h0).sub h1)

theorem witnessGradVec_memLp :
    MemLp (fun _ : Euc[2] ↦ witnessGradVec) 2 (volume.restrict witnessDomain) := by
  have hfin : IsFiniteMeasure (volume.restrict witnessDomain) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  exact MemLp.of_bound aestronglyMeasurable_const ‖witnessGradVec‖ (.of_forall fun _ ↦ le_rfl)

/-- Exact weak solution `u(x) = (1 + x₀ - x₁) / 2` packaged in `W^{1,2}(witnessDomain)`. -/
def witnessU_w1p : TauCeti.W1p volume ⟨witnessDomain, witnessMesh_isConforming.isOpen⟩ 2 :=
  TauCeti.W1p.mk (witnessExactFun_memLp_domain.toLp witnessExactFun)
    (witnessGradVec_memLp.toLp (fun _ ↦ witnessGradVec)) (by
      have hweak := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
        (μ := volume) (Ω := ⟨witnessDomain, witnessMesh_isConforming.isOpen⟩)
        witnessExactFun_contDiff.contDiffOn
      have hgrad_eq : gradient witnessExactFun = fun _ ↦ witnessGradVec := by
        funext x; exact (hasGradientAt_witnessExactFun x).gradient
      rw [hgrad_eq] at hweak
      exact (hweak.congr_ae witnessExactFun_memLp_domain.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [witnessGradVec_memLp.coeFn_toLp] with x hx; simp [hx]))

theorem value_witnessU_w1p_ae :
    (TauCeti.W1p.value witnessU_w1p : Euc[2] → ℝ) =ᵐ[volume.restrict witnessDomain]
      witnessExactFun := by
  dsimp only [witnessU_w1p]; rw [TauCeti.W1p.value_mk]
  exact witnessExactFun_memLp_domain.coeFn_toLp

theorem gradient_witnessU_w1p_ae :
    (TauCeti.W1p.gradient witnessU_w1p : Euc[2] → Euc[2]) =ᵐ[volume.restrict witnessDomain]
      fun _ ↦ witnessGradVec := by
  dsimp only [witnessU_w1p]; rw [TauCeti.W1p.gradient_mk]
  exact witnessGradVec_memLp.coeFn_toLp

theorem witnessU_w1p_bounds_ae :
    ∀ᵐ x ∂(volume.restrict witnessDomain),
      TauCeti.W1p.value witnessU_w1p x ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [value_witnessU_w1p_ae,
    ae_restrict_mem TaylorHood.isOpen_unitSquareOpen.measurableSet] with x hx hxΩ
  rw [hx]
  exact witnessExactFun_mem_Icc_of_mem_closure (subset_closure hxΩ)

private lemma integral_coordOne_unitSquareOpen :
    ∫ x in witnessDomain, x 1 ∂(volume : Measure Euc[2]) = 1 / 2 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e (volume : Measure Euc[2]) (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = witnessDomain := by
    ext x; simp [e, witnessDomain, TaylorHood.mem_unitSquareOpen_iff]
  have hpush : ∫ x in e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), (fun p : ℝ × ℝ ↦ p.2) (e x)
      ∂(volume : Measure Euc[2]) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, p.2 ∂(volume.prod volume) :=
    he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × ℝ ↦ p.2) _
  rw [show ∫ x in witnessDomain, x 1 ∂(volume : Measure Euc[2]) =
      ∫ x in e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), (fun p : ℝ × ℝ ↦ p.2) (e x)
        ∂(volume : Measure Euc[2]) by rw [hpre]; rfl, hpush]
  rw [show (fun p : ℝ × ℝ ↦ p.2) = (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.2) from
      funext fun _ ↦ (one_mul _).symm,
    setIntegral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t),
    setIntegral_const, smul_eq_mul, mul_one,
    show (volume : Measure ℝ).real (Ioo (0 : ℝ) 1) = 1 by
      rw [measureReal_def, Real.volume_Ioo]; norm_num,
    one_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_id]
  norm_num

private lemma integral_coordZero_unitSquareOpen :
    ∫ x in witnessDomain, x 0 ∂(volume : Measure Euc[2]) = 1 / 2 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e (volume : Measure Euc[2]) (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = witnessDomain := by
    ext x; simp [e, witnessDomain, TaylorHood.mem_unitSquareOpen_iff]
  have hpush : ∫ x in e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), (fun p : ℝ × ℝ ↦ p.1) (e x)
      ∂(volume : Measure Euc[2]) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, p.1 ∂(volume.prod volume) :=
    he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × ℝ ↦ p.1) _
  rw [show ∫ x in witnessDomain, x 0 ∂(volume : Measure Euc[2]) =
      ∫ x in e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), (fun p : ℝ × ℝ ↦ p.1) (e x)
        ∂(volume : Measure Euc[2]) by rw [hpre]; rfl, hpush]
  rw [show (fun p : ℝ × ℝ ↦ p.1) = (fun p : ℝ × ℝ ↦ p.1 * (1 : ℝ)) from
      funext fun _ ↦ (mul_one _).symm,
    setIntegral_prod_mul (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ (1 : ℝ)),
    setIntegral_const, smul_eq_mul, mul_one,
    show (volume : Measure ℝ).real (Ioo (0 : ℝ) 1) = 1 by
      rw [measureReal_def, Real.volume_Ioo]; norm_num,
    mul_one, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_id]
  norm_num

theorem integral_witnessExactFun :
    ∫ x in witnessDomain, witnessExactFun x ∂(volume : Measure Euc[2]) = 1 / 2 := by
  have hint_const : IntegrableOn (fun _ : Euc[2] ↦ (1 : ℝ)) witnessDomain volume :=
    integrableOn_const (by rw [TaylorHood.volume_unitSquareOpen]; exact ENNReal.one_ne_top)
  have hint0 : IntegrableOn (fun x : Euc[2] ↦ x 0) witnessDomain volume :=
    ((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousOn.integrableOn_compact
      TaylorHood.isCompact_unitSquareClosed).mono_set
      (by rw [← TaylorHood.closure_unitSquareOpen]; exact subset_closure)
  have hint1 : IntegrableOn (fun x : Euc[2] ↦ x 1) witnessDomain volume :=
    ((PiLp.continuous_apply 2 _ (1 : Fin 2)).continuousOn.integrableOn_compact
      TaylorHood.isCompact_unitSquareClosed).mono_set
      (by rw [← TaylorHood.closure_unitSquareOpen]; exact subset_closure)
  have hint01 : IntegrableOn (fun x : Euc[2] ↦ (1 : ℝ) + x 0) witnessDomain volume :=
    hint_const.add hint0
  have heq : (fun x : Euc[2] ↦ witnessExactFun x) =
      fun x ↦ (1 / 2 : ℝ) * (((1 : ℝ) + x 0) - x 1) := by
    ext x; simp [witnessExactFun]; ring
  rw [heq, integral_const_mul, integral_sub hint01 hint1,
    integral_add hint_const hint0, integral_coordZero_unitSquareOpen,
    integral_coordOne_unitSquareOpen, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, TaylorHood.volume_unitSquareOpen, ENNReal.toReal_one]
  norm_num

theorem integral_witnessU_w1p :
    ∫ x in witnessDomain, TauCeti.W1p.value witnessU_w1p x = 1 / 2 := by
  rw [integral_congr_ae value_witnessU_w1p_ae, integral_witnessExactFun]

private lemma witnessLo_const_ibp (φT : TauCeti.W1p volume (simplexOpen witnessLo) 2) :
    ∫ x in interior witnessLo.closedInterior,
      ⟪diagTensor 1 2 witnessGradVec, TauCeti.W1p.gradient φT x⟫ =
      ∑ i : Fin 3, ⟪diagTensor 1 2 witnessGradVec, simplexOutwardNormal witnessLo i⟫ *
        ∫ x in simplexFace witnessLo i,
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen witnessLo) i φT x ∂μHE[2 - 1] := by
  have hgg := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (F := Euc[2]) (κ := Fin 3) (p := 2) ENNReal.ofNat_ne_top
    (norm_simplexOutwardNormal witnessLo) (pairwise_ne_simplexOutwardNormal witnessLo)
    (isBounded_simplexOpen witnessLo) φT (contDiff_const (c := (1 : ℝ)))
    (diagTensor 1 2 witnessGradVec)
  simp only [fderiv_const_apply, zero_apply, zero_mul, zero_add, one_mul] at hgg
  have hset : (interior witnessLo.closedInterior : Set Euc[2]) =
      TauCeti.openPolyhedron (simplexOutwardNormal witnessLo)
        (simplexFacetThreshold witnessLo) :=
    (coe_simplexOpen witnessLo).symm
  rw [hset, hgg]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  exact congrArg (fun ν : Measure Euc[2] ↦
    ∫ x, (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen witnessLo) i φT : Euc[2] → ℝ) x ∂ν)
    (BrokenH1Fun.measure_facet_eq witnessLo i)

private lemma witnessHi_const_ibp (φT : TauCeti.W1p volume (simplexOpen witnessHi) 2) :
    ∫ x in interior witnessHi.closedInterior,
      ⟪diagTensor 2 1 witnessGradVec, TauCeti.W1p.gradient φT x⟫ =
      ∑ i : Fin 3, ⟪diagTensor 2 1 witnessGradVec, simplexOutwardNormal witnessHi i⟫ *
        ∫ x in simplexFace witnessHi i,
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen witnessHi) i φT x ∂μHE[2 - 1] := by
  have hgg := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (F := Euc[2]) (κ := Fin 3) (p := 2) ENNReal.ofNat_ne_top
    (norm_simplexOutwardNormal witnessHi) (pairwise_ne_simplexOutwardNormal witnessHi)
    (isBounded_simplexOpen witnessHi) φT (contDiff_const (c := (1 : ℝ)))
    (diagTensor 2 1 witnessGradVec)
  simp only [fderiv_const_apply, zero_apply, zero_mul, zero_add, one_mul] at hgg
  have hset : (interior witnessHi.closedInterior : Set Euc[2]) =
      TauCeti.openPolyhedron (simplexOutwardNormal witnessHi)
        (simplexFacetThreshold witnessHi) :=
    (coe_simplexOpen witnessHi).symm
  rw [hset, hgg]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  exact congrArg (fun ν : Measure Euc[2] ↦
    ∫ x, (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen witnessHi) i φT : Euc[2] → ℝ) x ∂ν)
    (BrokenH1Fun.measure_facet_eq witnessHi i)

private lemma contBilinear_def' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} [NeZero d]
    {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (u v : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :
    contBilinear data hmesh u v =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
          TauCeti.W1p.value ((w1pToBrokenH1 hmesh v).cell T) x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
          TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh v).cell T) x⟫ := rfl

private lemma contRhs_def' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} [NeZero d]
    {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (v : BrokenH1Fun hmesh) :
    contRhs data hmesh hpart v =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.f x * TauCeti.W1p.value (v.cell T) x) +
      ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2, data.gN x * v.facetTrace
        ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩
        b.1.2 x ∂μHE[d - 1] := rfl

private lemma witnessU_cell_val_ae (T : {S // S ∈ witnessMesh}) :
    (TauCeti.W1p.value ((w1pToBrokenH1 witnessMesh_isConforming witnessU_w1p).cell T) :
      Euc[2] → ℝ) =ᵐ[volume.restrict (interior T.1.closedInterior)] witnessExactFun := by
  have h1 := TauCeti.W1p.value_restrictL_ae
    (simplexOpen_le_domain witnessMesh_isConforming T.2) witnessU_w1p
  have h2 := ae_mono (Measure.restrict_mono
    (witnessMesh_isConforming.interior_subset T.2) le_rfl) value_witnessU_w1p_ae
  rw [← coe_simplexOpen T.1]
  filter_upwards [h1, (coe_simplexOpen T.1).symm ▸ h2] with x hx1 hx2
  exact hx1.trans hx2

private lemma witnessU_cell_grad_ae (T : {S // S ∈ witnessMesh}) :
    (TauCeti.W1p.gradient ((w1pToBrokenH1 witnessMesh_isConforming witnessU_w1p).cell T) :
      Euc[2] → Euc[2]) =ᵐ[volume.restrict (interior T.1.closedInterior)]
      fun _ ↦ witnessGradVec := by
  have h1 := TauCeti.W1p.gradient_restrictL_ae
    (simplexOpen_le_domain witnessMesh_isConforming T.2) witnessU_w1p
  have h2 := ae_mono (Measure.restrict_mono
    (witnessMesh_isConforming.interior_subset T.2) le_rfl) gradient_witnessU_w1p_ae
  rw [← coe_simplexOpen T.1]
  filter_upwards [h1, (coe_simplexOpen T.1).symm ▸ h2] with x hx1 hx2
  exact hx1.trans hx2

private lemma witnessU_cell_int_eq
    (φ : TauCeti.W1p volume ⟨witnessDomain, witnessMesh_isConforming.isOpen⟩ 2)
    (T : {S // S ∈ witnessMesh}) :
    (∫ x in interior T.1.closedInterior,
      witnessData.μ * (TauCeti.W1p.value ((w1pToBrokenH1 witnessMesh_isConforming
        witnessU_w1p).cell T) x * TauCeti.W1p.value
        ((w1pToBrokenH1 witnessMesh_isConforming φ).cell T) x) +
      ⟪witnessData.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 witnessMesh_isConforming
        witnessU_w1p).cell T) x), TauCeti.W1p.gradient
        ((w1pToBrokenH1 witnessMesh_isConforming φ).cell T) x⟫) =
    (∫ x in interior T.1.closedInterior,
      witnessData.f x * TauCeti.W1p.value
        ((w1pToBrokenH1 witnessMesh_isConforming φ).cell T) x) +
    (∫ x in interior T.1.closedInterior,
      ⟪witnessCellK T.1 witnessGradVec, TauCeti.W1p.gradient
        ((w1pToBrokenH1 witnessMesh_isConforming φ).cell T) x⟫) := by
  have hint1 : Integrable (fun x ↦ witnessData.f x * TauCeti.W1p.value
        ((w1pToBrokenH1 witnessMesh_isConforming φ).cell T) x)
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]
    exact (witnessData.hf.mono_measure (Measure.restrict_mono
      ((coe_simplexOpen T.1).symm ▸ witnessMesh_isConforming.interior_subset T.2)
      le_rfl)).integrable_mul (Lp.memLp _)
  have hint2 : Integrable (fun x ↦ ⟪witnessCellK T.1 witnessGradVec,
        TauCeti.W1p.gradient ((w1pToBrokenH1 witnessMesh_isConforming φ).cell T) x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]
    have hfin : IsFiniteMeasure (volume.restrict (simplexOpen T.1 : Set Euc[2])) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
    have hc : MemLp (fun _ : Euc[2] ↦ witnessCellK T.1 witnessGradVec) 2
        (volume.restrict (simplexOpen T.1 : Set Euc[2])) :=
      MemLp.of_bound aestronglyMeasurable_const _ (.of_forall fun _ ↦ le_rfl)
    exact (L2.integrable_inner (hc.toLp _)
      (TauCeti.W1p.gradient ((w1pToBrokenH1 witnessMesh_isConforming φ).cell T))).congr
      (by filter_upwards [hc.coeFn_toLp] with x hx; rw [hx])
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [witnessU_cell_val_ae T, witnessU_cell_grad_ae T] with x hxv hxg
  rw [hxv, hxg]
  change (1 : ℝ) * (witnessExactFun x * _) + ⟪witnessCellK T.1 witnessGradVec, _⟫ =
    witnessExactFun x * _ + _
  rw [one_mul]

/-- Exact weak solution verification for `witnessU_w1p` on the heterogeneous anisotropic
mixed-boundary problem `witnessData`. -/
theorem witnessU_isWeakSolution :
    IsWeakSolution witnessData witnessMesh_isConforming witness_isBoundaryFacetPartition
      witnessU_w1p := by
  refine ⟨fun b ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hbm := (mem_boundaryMeshFacets_iff.mp
      (witness_isBoundaryFacetPartition.subset_dirichlet b.2)).1
    rw [← BrokenH1Fun.measure_facet_eq b.1.1 b.1.2]
    refine TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top
      (isBounded_simplexOpen b.1.1) b.1.2 witnessExactFun_continuous.continuousOn ?_
    have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain witnessMesh_isConforming hbm)
      witnessU_w1p
    have h2 := ae_mono (Measure.restrict_mono (witnessMesh_isConforming.interior_subset hbm) le_rfl)
      value_witnessU_w1p_ae
    filter_upwards [h1, (coe_simplexOpen b.1.1).symm ▸ h2] with x hx1 hx2
    exact hx1.trans hx2
  · classical
    have hsum_mesh : ∀ (g : {S // S ∈ witnessMesh} → ℝ),
        (∑ T ∈ witnessMesh.attach, g T) = g ⟨witnessLo, witnessLo_mem⟩ +
          g ⟨witnessHi, witnessHi_mem⟩ := fun g ↦ by
      have hat : (witnessMesh.attach : Finset {S // S ∈ witnessMesh}) =
          {⟨witnessLo, witnessLo_mem⟩, ⟨witnessHi, witnessHi_mem⟩} := by
        ext ⟨T, hT⟩
        have hT' := hT
        rw [mem_witnessMesh_iff] at hT'
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        exact hT'
      rw [hat, Finset.sum_pair (by intro h; exact witnessLo_ne_witnessHi (congrArg Subtype.val h))]
    rw [contBilinear_def', contRhs_def']
    simp_rw [witnessU_cell_int_eq, Finset.sum_add_distrib]
    have hN_sum : (∑ b ∈ witnessGammaN.attach, ∫ x in simplexFace b.1.1 b.1.2,
          witnessData.gN x * (w1pToBrokenH1 witnessMesh_isConforming φ).facetTrace
            ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp
              (witness_isBoundaryFacetPartition.subset_neumann b.2)).1⟩ b.1.2 x ∂μHE[2 - 1]) =
        (-1 / 2 : ℝ) * ∫ x in simplexFace witnessHi 0,
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen witnessHi) 0
            ((w1pToBrokenH1 witnessMesh_isConforming φ).cell ⟨witnessHi, witnessHi_mem⟩) x
            ∂μHE[2 - 1] := by
      have hsing : (witnessGammaN.attach : Finset {q // q ∈ witnessGammaN}) =
          {⟨(witnessHi, 0), by simp [witnessGammaN]⟩} := by
        ext ⟨p, hp⟩
        simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Finset.mem_singleton.mp (by simpa [witnessGammaN] using hp))
      rw [hsing, Finset.sum_singleton, ← integral_const_mul]
      rfl
    rw [hN_sum]
    congr 1
    rw [hsum_mesh]
    have hfl_lo1 : ⟪diagTensor 1 2 witnessGradVec, simplexOutwardNormal witnessLo 1⟫ =
        -(3 / 2 : ℝ) * (Real.sqrt 2)⁻¹ := by
      rw [witnessLo_normals.2.1]
      simp only [diagTensor_apply, witnessGradVec, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hfl_hi2 : ⟪diagTensor 2 1 witnessGradVec, simplexOutwardNormal witnessHi 2⟫ =
        (3 / 2 : ℝ) * (Real.sqrt 2)⁻¹ := by
      rw [witnessHi_normals.2.2]
      simp only [diagTensor_apply, witnessGradVec, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hfl_hi0 : ⟪diagTensor 2 1 witnessGradVec, simplexOutwardNormal witnessHi 0⟫ = -1 / 2 := by
      rw [witnessHi_normals.1]
      simp only [diagTensor_apply, witnessGradVec, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hD_zero : ∀ (T : {S // S ∈ witnessMesh}) (i : Fin 3), (T.1, i) ∈ witnessGammaD →
        ∫ x in simplexFace T.1 i,
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i
            ((w1pToBrokenH1 witnessMesh_isConforming φ).cell T) x ∂μHE[2 - 1] = 0 := by
      intro T i hmem
      have h0 := hφ ⟨(T.1, i), hmem⟩
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx
      exact hx
    have hz_lo0 := hD_zero ⟨witnessLo, witnessLo_mem⟩ 0 (by simp [witnessGammaD])
    have hz_lo2 := hD_zero ⟨witnessLo, witnessLo_mem⟩ 2 (by simp [witnessGammaD])
    have hz_hi1 := hD_zero ⟨witnessHi, witnessHi_mem⟩ 1 (by simp [witnessGammaD])
    have hlo_term :
        (∫ x in interior witnessLo.closedInterior,
          ⟪witnessCellK witnessLo witnessGradVec,
            TauCeti.W1p.gradient ((w1pToBrokenH1 witnessMesh_isConforming φ).cell
              ⟨witnessLo, witnessLo_mem⟩) x⟫) =
        -(3 / 2 : ℝ) * (Real.sqrt 2)⁻¹ *
          ∫ x in simplexFace witnessLo 1,
            TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen witnessLo) 1
              ((w1pToBrokenH1 witnessMesh_isConforming φ).cell ⟨witnessLo, witnessLo_mem⟩) x
              ∂μHE[2 - 1] := by
      let φLo := (w1pToBrokenH1 witnessMesh_isConforming φ).cell ⟨witnessLo, witnessLo_mem⟩
      have hk : (∫ x in interior witnessLo.closedInterior,
            ⟪witnessCellK witnessLo witnessGradVec, TauCeti.W1p.gradient φLo x⟫) =
          ∫ x in interior witnessLo.closedInterior,
            ⟪diagTensor 1 2 witnessGradVec, TauCeti.W1p.gradient φLo x⟫ :=
        congrArg (fun K : Euc[2] →L[ℝ] Euc[2] ↦
          ∫ x in interior witnessLo.closedInterior,
            ⟪K witnessGradVec, TauCeti.W1p.gradient φLo x⟫) witnessCellK_lo
      refine hk.trans ((witnessLo_const_ibp φLo).trans ((Fin.sum_univ_three _).trans ?_))
      have h0 := mul_eq_zero_of_right
        ⟪diagTensor 1 2 witnessGradVec, simplexOutwardNormal witnessLo 0⟫ hz_lo0
      have h2 := mul_eq_zero_of_right
        ⟪diagTensor 1 2 witnessGradVec, simplexOutwardNormal witnessLo 2⟫ hz_lo2
      have h1 := congrArg (· * ∫ x in simplexFace witnessLo 1,
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen witnessLo) 1 φLo x ∂μHE[2 - 1]) hfl_lo1
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2).trans (by ring)
    have hhi_term :
        (∫ x in interior witnessHi.closedInterior,
          ⟪witnessCellK witnessHi witnessGradVec,
            TauCeti.W1p.gradient ((w1pToBrokenH1 witnessMesh_isConforming φ).cell
              ⟨witnessHi, witnessHi_mem⟩) x⟫) =
        (-1 / 2 : ℝ) *
          (∫ x in simplexFace witnessHi 0,
            TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen witnessHi) 0
              ((w1pToBrokenH1 witnessMesh_isConforming φ).cell ⟨witnessHi, witnessHi_mem⟩) x
              ∂μHE[2 - 1]) +
        (3 / 2 : ℝ) * (Real.sqrt 2)⁻¹ *
          ∫ x in simplexFace witnessHi 2,
            TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen witnessHi) 2
              ((w1pToBrokenH1 witnessMesh_isConforming φ).cell ⟨witnessHi, witnessHi_mem⟩) x
              ∂μHE[2 - 1] := by
      let φHi := (w1pToBrokenH1 witnessMesh_isConforming φ).cell ⟨witnessHi, witnessHi_mem⟩
      have hk : (∫ x in interior witnessHi.closedInterior,
            ⟪witnessCellK witnessHi witnessGradVec, TauCeti.W1p.gradient φHi x⟫) =
          ∫ x in interior witnessHi.closedInterior,
            ⟪diagTensor 2 1 witnessGradVec, TauCeti.W1p.gradient φHi x⟫ :=
        congrArg (fun K : Euc[2] →L[ℝ] Euc[2] ↦
          ∫ x in interior witnessHi.closedInterior,
            ⟪K witnessGradVec, TauCeti.W1p.gradient φHi x⟫) witnessCellK_hi
      refine hk.trans ((witnessHi_const_ibp φHi).trans ((Fin.sum_univ_three _).trans ?_))
      have h1 := mul_eq_zero_of_right
        ⟪diagTensor 2 1 witnessGradVec, simplexOutwardNormal witnessHi 1⟫ hz_hi1
      have h0 := congrArg (· * ∫ x in simplexFace witnessHi 0,
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen witnessHi) 0 φHi x ∂μHE[2 - 1]) hfl_hi0
      have h2 := congrArg (· * ∫ x in simplexFace witnessHi 2,
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen witnessHi) 2 φHi x ∂μHE[2 - 1]) hfl_hi2
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2).trans (by ring)
    have hdiag_tr :
        ∫ x in simplexFace witnessLo 1,
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen witnessLo) 1
            ((w1pToBrokenH1 witnessMesh_isConforming φ).cell ⟨witnessLo, witnessLo_mem⟩) x
            ∂μHE[2 - 1] =
        ∫ x in simplexFace witnessHi 2,
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen witnessHi) 2
            ((w1pToBrokenH1 witnessMesh_isConforming φ).cell ⟨witnessHi, witnessHi_mem⟩) x
            ∂μHE[2 - 1] := by
      have hjmp := facetJump_w1pToBrokenH1_interior_ae witnessMesh_isConforming φ
        witnessLo_one_mem_interiorMeshFacets
      rw [← simplexFace_witnessLo_one_eq_witnessHi_two]
      refine integral_congr_ae ?_
      filter_upwards [hjmp] with x hx
      have hfx : (w1pToBrokenH1 witnessMesh_isConforming φ).facetJump (witnessLo, 1) x =
          (w1pToBrokenH1 witnessMesh_isConforming φ).facetTrace ⟨witnessLo, witnessLo_mem⟩ 1 x -
          (w1pToBrokenH1 witnessMesh_isConforming φ).facetTrace
            ⟨witnessHi, witnessHi_mem⟩ 2 x := by
        have hstep1 : (w1pToBrokenH1 witnessMesh_isConforming φ).facetJump (witnessLo, 1) x =
            (w1pToBrokenH1 witnessMesh_isConforming φ).facetTrace ⟨witnessLo, witnessLo_mem⟩ 1 x -
            (w1pToBrokenH1 witnessMesh_isConforming φ).facetTrace
              ⟨(witnessMesh_isConforming.interiorPartner (witnessLo, 1)).1,
                (mem_interiorMeshFacets_iff.mp (witnessMesh_isConforming.interiorPartner_spec
                  witnessLo_one_mem_interiorMeshFacets).1).1⟩
              (witnessMesh_isConforming.interiorPartner (witnessLo, 1)).2 x := by
          classical
          exact dite_eq_left witnessLo_one_mem_interiorMeshFacets
        have hstep2 :
            (⟨witnessMesh_isConforming.interiorPartner (witnessLo, 1),
              (witnessMesh_isConforming.interiorPartner_spec
                witnessLo_one_mem_interiorMeshFacets).1⟩ :
              {p : MeshSimplex[2] × Fin 3 //
                p ∈ interiorMeshFacets witnessDomain witnessMesh}) =
            ⟨(witnessHi, 2), witnessHi_two_mem_interiorMeshFacets⟩ :=
          Subtype.ext interiorPartner_witnessLo_one
        have hstep3 := congrArg
          (fun q : {p : MeshSimplex[2] × Fin 3 //
              p ∈ interiorMeshFacets witnessDomain witnessMesh} ↦
            (w1pToBrokenH1 witnessMesh_isConforming φ).facetTrace
              ⟨q.1.1, (mem_interiorMeshFacets_iff.mp q.2).1⟩ q.1.2 x) hstep2
        exact hstep1.trans (congrArg _ hstep3)
      exact sub_eq_zero.mp (hfx.symm.trans hx)
    refine (congrArg₂ (· + ·) hlo_term hhi_term).trans ?_
    have hd := congrArg (fun z : ℝ ↦ -(3 / 2 : ℝ) * (Real.sqrt 2)⁻¹ * z) hdiag_tr
    refine (congrArg (· + _) hd).trans ?_
    ring

end WitnessPDE

/-! ### 3. Joint Intended-Domain Non-Vacuity Theorem -/

section JointWitness

/-- **Joint intended-domain non-vacuity witness**: for every polynomial degree `p ≥ 1`, there
exists `γ_min > 0` such that for every `γ₀ ≥ γ_min`, a genuine 2-triangle conforming
face-to-face facet-connected mesh of `(0, 1)²` with nonempty mixed boundary partition
(`Γ_D.Nonempty ∧ Γ_N.Nonempty`) and heterogeneous anisotropic diffusion (`K_lo ≠ K_hi`, `χ_K > 1`,
satisfying Eq. (4.1)) simultaneously admits:
1. a non-constant exact weak solution `u` with `0 ≤ u ≤ 1` a.e. and `∫_Ω u = 1 / 2`,
2. a unique unconstrained SIPG prediction solution `ū_h`,
3. a unique bound-preserving, mass-conservative dG energy correction `u_h ∈ X_h^{0,1,1/2}`, and
4. a unique bound-preserving, mass-conservative `L²` correction `u_{L²} ∈ X_h^{0,1,1/2}`. -/
theorem exists_nondegenerate_witness (p : ℕ) (hp : 1 ≤ p) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min,
      ∃ (Ω : Set Euc[2]) (mesh : Finset MeshSimplex[2]) (σ Q : ℝ)
        (hmesh : IsConformingMesh Ω mesh σ Q)
        (Γ_D Γ_N : Finset (MeshSimplex[2] × Fin 3))
        (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
        (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
        (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
        (ubar u_dg u_l2 : BrokenDGSpace hmesh p),
        mesh.card = 2 ∧
        IsFaceToFaceMesh mesh ∧
        (∀ s : Euc[2], IsFacetConnectedAt Ω mesh s) ∧
        Γ_D.Nonempty ∧ Γ_N.Nonempty ∧
        (∃ T₁ ∈ mesh, ∃ T₂ ∈ mesh, data.cellK T₁ ≠ data.cellK T₂) ∧
        1 < data.chiK hmesh ∧
        (∀ b ∈ Γ_D, ∃ r ∈ Module.polyFunSubmodule Euc[2] p, EqOn data.gD r (simplexFace b.1 b.2)) ∧
        (∀ b ∈ Γ_N, ∃ r ∈ Module.polyFunSubmodule Euc[2] p, EqOn data.gN r (simplexFace b.1 b.2)) ∧
        IsWeakSolution data hmesh hpart u ∧
        (∀ᵐ x ∂(volume.restrict Ω), TauCeti.W1p.value u x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∫ x in Ω, TauCeti.W1p.value u x = 1 / 2) ∧
        IsPredictionSol data hmesh hpart γ₀ p ubar ∧
        IsDGEnergyCorrectionSol data hmesh hpart γ₀ p (admissibleBoundMassSet hmesh p 0 1 (1 / 2))
          ubar u_dg ∧
        IsL2CorrectionSol hmesh p (admissibleBoundMassSet hmesh p 0 1 (1 / 2)) ubar u_l2 := by
  obtain ⟨γ_min, hγ_pos, c_coer, hc_pos, hcb⟩ :=
    exists_dgBilinear_coercive_bounded 2 p (by norm_num) (2 + 2 * Real.sqrt 2)
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨_, _, hcoer⟩ := hcb γ₀ hγ₀
  have hcoer_w := (hcoer witnessMesh_isConforming witness_isBoundaryFacetPartition witnessData).1
  obtain ⟨ubar, hubar, -⟩ := existsUnique_predictionSol_of_coercive witnessData
    witnessMesh_isConforming witness_isBoundaryFacetPartition hc_pos p hcoer_w
  have hm_mem : (1 / 2 : ℝ) / volume.real witnessDomain ∈ Set.Icc (0 : ℝ) 1 := by
    have hvol : volume.real witnessDomain = 1 := by
      rw [measureReal_def, TaylorHood.volume_unitSquareOpen, ENNReal.toReal_one]
    rw [hvol, div_one]; norm_num
  have hne := nonempty_admissibleBoundMassSet witnessMesh_isConforming p hm_mem
  have hcpt := isCompact_admissibleBoundMassSet witnessMesh_isConforming p 0 1 (1 / 2)
  have hconv := convex_admissibleBoundMassSet witnessMesh_isConforming p 0 1 (1 / 2)
  obtain ⟨u_dg, hudg, -⟩ := existsUnique_dgEnergyCorrectionSol_of_coercive witnessData
    witnessMesh_isConforming witness_isBoundaryFacetPartition hc_pos p hcoer_w hne hcpt hconv ubar
  obtain ⟨u_l2, hul2, -⟩ :=
    existsUnique_l2CorrectionSol witnessMesh_isConforming p hne hcpt hconv ubar
  refine ⟨witnessDomain, witnessMesh, 2 + 2 * Real.sqrt 2, 1, witnessMesh_isConforming,
    witnessGammaD, witnessGammaN, witness_isBoundaryFacetPartition, witnessData, witnessU_w1p,
    ubar, u_dg, u_l2, witnessMesh_card, witnessMesh_isFaceToFace, witnessMesh_facetConnected,
    witnessGammaD_nonempty, witnessGammaN_nonempty,
    ⟨witnessLo, witnessLo_mem, witnessHi, witnessHi_mem, witnessData_heterogeneous⟩,
    by rw [witnessData_chiK]; norm_num, (witnessData_eq_aposteriori_data hp).1,
    (witnessData_eq_aposteriori_data hp).2, witnessU_isWeakSolution, witnessU_w1p_bounds_ae,
    integral_witnessU_w1p, hubar, hudg, hul2⟩

end JointWitness

end Papers.arxiv_2611_13588

end
