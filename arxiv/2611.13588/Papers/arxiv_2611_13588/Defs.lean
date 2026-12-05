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

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Core Definitions for High-Order Structure-Preserving Discontinuous Galerkin Schemes

This module defines the shared mathematical carriers, operators, variational formulations,
structure-preserving admissible sets, and a posteriori error estimators for the
prediction-correction discontinuous Galerkin (dG) schemes for heterogeneous anisotropic
reaction-diffusion problems on conforming simplicial meshes in `EuclideanSpace ℝ (Fin d)`
(`[NeZero d]`), built over `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

theorem integrableOn_face_continuous {d : ℕ} [NeZero d] {T : MeshSimplex[d]}
    {i : Fin (d + 1)} {f : Euc[d] → ℝ} (hf : Continuous f) :
    IntegrableOn f (simplexFace T i) μHE[d - 1] := by
  have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace T i)) :=
    ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  obtain ⟨M, hM⟩ := (isCompact_simplexFace T i).exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall hM))).integrable le_top

theorem memLp_face_continuous {d : ℕ} [NeZero d] {T : MeshSimplex[d]} {i : Fin (d + 1)}
    {f : Euc[d] → ℝ} (hf : Continuous f) :
    MemLp f 2 ((μHE[d - 1]).restrict (simplexFace T i)) := by
  have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace T i)) :=
    ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  obtain ⟨M, hM⟩ := (isCompact_simplexFace T i).exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall hM))).mono_exponent le_top

theorem integrableOn_closedInterior_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {T : MeshSimplex[d]} {f : Euc[d] → E} (hf : Continuous f) :
    IntegrableOn f T.closedInterior volume :=
  hf.continuousOn.integrableOn_compact (isCompact_closedInterior T)

theorem memLp_closedInterior_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {T : MeshSimplex[d]} {f : Euc[d] → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict T.closedInterior) := by
  have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by simp [(isCompact_closedInterior T).measure_lt_top]⟩
  obtain ⟨M, hM⟩ := (isCompact_closedInterior T).exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (isClosed_closedInterior T).measurableSet).mpr
      (.of_forall hM))).mono_exponent le_top

/-! ### 1. Oriented Interior Facets and Cell Facet Decompositions -/

section OrientedFacets

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Interior facets of `T` in `mesh`. -/
def cellInteriorFacets (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (T : MeshSimplex[d]) :
    Finset (MeshSimplex[d] × Fin (d + 1)) := by
  classical
  exact (interiorMeshFacets Ω mesh).filter (fun p ↦ p.1 = T)
/-- Dirichlet boundary facets of `T`. -/
def cellDirichletFacets (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))) (T : MeshSimplex[d]) :
    Finset (MeshSimplex[d] × Fin (d + 1)) := by
  classical
  exact Γ_D.filter (fun p ↦ p.1 = T)
/-- Neumann boundary facets of `T`. -/
def cellNeumannFacets (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (T : MeshSimplex[d]) :
    Finset (MeshSimplex[d] × Fin (d + 1)) := by
  classical
  exact Γ_N.filter (fun p ↦ p.1 = T)
@[simp, grind =] theorem mem_cellInteriorFacets_iff {T : MeshSimplex[d]}
    {p : MeshSimplex[d] × Fin (d + 1)} :
    p ∈ cellInteriorFacets Ω mesh T ↔ p ∈ interiorMeshFacets Ω mesh ∧ p.1 = T := by
  classical
  simp [cellInteriorFacets]
@[simp, grind =] theorem mem_cellDirichletFacets_iff
    {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))} {T : MeshSimplex[d]}
    {p : MeshSimplex[d] × Fin (d + 1)} :
    p ∈ cellDirichletFacets Γ_D T ↔ p ∈ Γ_D ∧ p.1 = T := by
  classical
  simp [cellDirichletFacets]
@[simp, grind =] theorem mem_cellNeumannFacets_iff
    {Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} {T : MeshSimplex[d]}
    {p : MeshSimplex[d] × Fin (d + 1)} :
    p ∈ cellNeumannFacets Γ_N T ↔ p ∈ Γ_N ∧ p.1 = T := by
  classical
  simp [cellNeumannFacets]
theorem sum_cellInteriorFacets {M : Type*} [AddCommMonoid M] (Ω : Set Euc[d])
    (mesh : Finset MeshSimplex[d]) (g : MeshSimplex[d] × Fin (d + 1) → M) :
    (∑ T ∈ mesh, ∑ p ∈ cellInteriorFacets Ω mesh T, g p) =
      ∑ p ∈ interiorMeshFacets Ω mesh, g p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := interiorMeshFacets Ω mesh) (t := mesh)
    (g := Prod.fst) (f := g) fun _ hp ↦ (mem_interiorMeshFacets_iff.mp hp).1]
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
theorem sum_cellSubset_eq {M : Type*} [AddCommMonoid M]
    {Γ : Finset (MeshSimplex[d] × Fin (d + 1))} (hΓ : Γ ⊆ boundaryMeshFacets Ω mesh)
    (g : MeshSimplex[d] × Fin (d + 1) → M) :
    (∑ T ∈ mesh, ∑ p ∈ cellDirichletFacets Γ T, g p) = ∑ p ∈ Γ, g p := by
  classical
  simpa [cellDirichletFacets] using
    Finset.sum_fiberwise_of_maps_to (s := Γ) (t := mesh) (g := Prod.fst) (f := g)
      fun _ hp ↦ (mem_boundaryMeshFacets_iff.mp (hΓ hp)).1

variable [NeZero d]
/-- Open interior of simplex `T` packaged as a `TauCeti` open polyhedron. -/
abbrev simplexOpen (T : MeshSimplex[d]) : Opens Euc[d] :=
  TauCeti.openPolyhedronOpens (simplexOutwardNormal T) (simplexFacetThreshold T)
theorem coe_simplexOpen (T : MeshSimplex[d]) :
    (simplexOpen T : Set Euc[d]) = interior T.closedInterior :=
  (interior_closedInterior_eq_openPolyhedron T).symm
theorem isBounded_simplexOpen (T : MeshSimplex[d]) : IsBounded (simplexOpen T : Set Euc[d]) :=
  (coe_simplexOpen T).symm ▸ isBounded_interior_closedInterior T
theorem simplexOpen_le_domain (hmesh : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]}
    (hT : T ∈ mesh) : simplexOpen T ≤ ⟨Ω, hmesh.isOpen⟩ :=
  fun _ hx ↦ hmesh.interior_subset hT ((coe_simplexOpen T).symm ▸ hx)
/-- Canonical orientation selecting one representative from each interior facet pair. -/
def orientedInteriorFacets (hmesh : IsConformingMesh Ω mesh σ Q) :
    Finset (MeshSimplex[d] × Fin (d + 1)) := by
  classical
  exact (interiorMeshFacets Ω mesh).filter (fun p ↦ WellOrderingRel p (hmesh.interiorPartner p))
@[simp, grind =] theorem mem_orientedInteriorFacets_iff (hmesh : IsConformingMesh Ω mesh σ Q)
    {p : MeshSimplex[d] × Fin (d + 1)} :
    p ∈ orientedInteriorFacets hmesh ↔
      p ∈ interiorMeshFacets Ω mesh ∧ WellOrderingRel p (hmesh.interiorPartner p) := by
  classical
  simp [orientedInteriorFacets]
theorem orientedInteriorFacets_subset (hmesh : IsConformingMesh Ω mesh σ Q) :
    orientedInteriorFacets hmesh ⊆ interiorMeshFacets Ω mesh := by
  classical
  exact Finset.filter_subset _ _
theorem interiorPartner_ne_self (hmesh : IsConformingMesh Ω mesh σ Q)
    {p : MeshSimplex[d] × Fin (d + 1)} (hp : p ∈ interiorMeshFacets Ω mesh) :
    hmesh.interiorPartner p ≠ p := by
  intro heq; have hnorm := (hmesh.interiorPartner_spec hp).2.2; rw [heq] at hnorm
  have h2 : (2 : ℝ) • simplexOutwardNormal p.1 p.2 = 0 := by
    rw [two_smul]; nth_rw 1 [hnorm]; exact neg_add_cancel _
  have hn0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h1 := norm_simplexOutwardNormal p.1 p.2; rw [hn0, norm_zero] at h1; exact zero_ne_one h1
theorem mem_orientedInteriorFacets_iff_partner_notMem (hmesh : IsConformingMesh Ω mesh σ Q)
    {p : MeshSimplex[d] × Fin (d + 1)} (hp : p ∈ interiorMeshFacets Ω mesh) :
    p ∈ orientedInteriorFacets hmesh ↔
      hmesh.interiorPartner p ∉ orientedInteriorFacets hmesh := by
  have hq := (hmesh.interiorPartner_spec hp).1
  have hne := interiorPartner_ne_self hmesh hp
  have hpp := hmesh.interiorPartner_interiorPartner hp
  rw [mem_orientedInteriorFacets_iff, mem_orientedInteriorFacets_iff, hpp]
  constructor
  · rintro ⟨_, hlt⟩ ⟨_, hgt⟩; exact absurd (IsTrans.trans _ _ _ hlt hgt) (irrefl p)
  · intro hnot
    rcases trichotomous (r := WellOrderingRel) p (hmesh.interiorPartner p) with hlt | heq | hgt
    · exact ⟨hp, hlt⟩
    · exact absurd heq.symm hne
    · exact absurd ⟨hq, hgt⟩ hnot
theorem sum_orientedInteriorFacets_add_partner {M : Type*} [AddCommMonoid M]
    (hmesh : IsConformingMesh Ω mesh σ Q) (g : MeshSimplex[d] × Fin (d + 1) → M) :
    (∑ p ∈ orientedInteriorFacets hmesh, (g p + g (hmesh.interiorPartner p))) =
      ∑ p ∈ interiorMeshFacets Ω mesh, g p := by
  classical
  have hdisj : Disjoint (orientedInteriorFacets hmesh)
      ((orientedInteriorFacets hmesh).image hmesh.interiorPartner) :=
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rcases Finset.mem_image.mp hp₂ with ⟨q, hq, hqp⟩; rw [← hqp] at hp₁
      exact ((mem_orientedInteriorFacets_iff_partner_notMem hmesh
        (orientedInteriorFacets_subset hmesh hq)).mp hq) hp₁
  have hunion : orientedInteriorFacets hmesh ∪
      ((orientedInteriorFacets hmesh).image hmesh.interiorPartner) =
        interiorMeshFacets Ω mesh := by
    ext p; simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hp | ⟨q, hq, rfl⟩)
      · exact orientedInteriorFacets_subset hmesh hp
      · exact (hmesh.interiorPartner_spec (orientedInteriorFacets_subset hmesh hq)).1
    · intro hp
      by_cases hor : p ∈ orientedInteriorFacets hmesh
      · exact Or.inl hor
      · exact Or.inr ⟨hmesh.interiorPartner p,
          not_not.mp ((mem_orientedInteriorFacets_iff_partner_notMem hmesh hp).not.mp hor),
          hmesh.interiorPartner_interiorPartner hp⟩
  have hinj : Set.InjOn hmesh.interiorPartner (orientedInteriorFacets hmesh) :=
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rw [← hmesh.interiorPartner_interiorPartner (orientedInteriorFacets_subset hmesh hp₁), heq,
        hmesh.interiorPartner_interiorPartner (orientedInteriorFacets_subset hmesh hp₂)]
  rw [Finset.sum_add_distrib, ← Finset.sum_image (f := g) hinj, ← Finset.sum_union hdisj, hunion]
theorem two_mul_sum_orientedInteriorFacets (hmesh : IsConformingMesh Ω mesh σ Q)
    {g : MeshSimplex[d] × Fin (d + 1) → ℝ}
    (hg : ∀ p ∈ interiorMeshFacets Ω mesh, g (hmesh.interiorPartner p) = g p) :
    2 * ∑ p ∈ orientedInteriorFacets hmesh, g p = ∑ p ∈ interiorMeshFacets Ω mesh, g p := by
  rw [← sum_orientedInteriorFacets_add_partner hmesh g, two_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [hg p (orientedInteriorFacets_subset hmesh hp)]
theorem sum_orientedInteriorFacets_eq_half (hmesh : IsConformingMesh Ω mesh σ Q)
    {g : MeshSimplex[d] × Fin (d + 1) → ℝ}
    (hg : ∀ p ∈ interiorMeshFacets Ω mesh, g (hmesh.interiorPartner p) = g p) :
    ∑ p ∈ orientedInteriorFacets hmesh, g p =
      (1 / 2 : ℝ) * ∑ p ∈ interiorMeshFacets Ω mesh, g p := by
  linarith [two_mul_sum_orientedInteriorFacets hmesh hg]
theorem interiorPartner_fst_ne (hmesh : IsConformingMesh Ω mesh σ Q)
    {p : MeshSimplex[d] × Fin (d + 1)} (hp : p ∈ interiorMeshFacets Ω mesh) :
    (hmesh.interiorPartner p).1 ≠ p.1 := by
  intro hfst; obtain ⟨_, hface, hnorm⟩ := hmesh.interiorPartner_spec hp
  rcases p with ⟨T, i⟩; rcases hq : hmesh.interiorPartner (T, i) with ⟨T', i'⟩
  rw [hq] at hfst hface hnorm; dsimp only at hfst hface hnorm; rw [hfst] at hface hnorm
  by_cases hi : i = i'
  · subst hi
    have h2 : (2 : ℝ) • simplexOutwardNormal T i = 0 := by
      rw [two_smul]; nth_rw 1 [hnorm]; exact neg_add_cancel _
    have hn0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have h1 := norm_simplexOutwardNormal T i; rw [hn0, norm_zero] at h1; exact zero_ne_one h1
  · have hmem : T.points i ∈ simplexFace T i' := by
      refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun j ↦ ?_, ?_⟩
      · rw [barycentricCoord_apply_vertex]; split_ifs <;> norm_num
      · change barycentricCoord T i' (T.points i) = 0
        rw [barycentricCoord_apply_vertex, ite_eq_right (Ne.symm hi)]
    rw [← hface] at hmem
    have hb : barycentricCoord T i (T.points i) = 0 := hmem.2
    rw [barycentricCoord_apply_vertex, ite_eq_left rfl] at hb; exact one_ne_zero hb
/-- Oriented interior facets bordering simplex `T`. -/
def cellOrientedInteriorFacets (hmesh : IsConformingMesh Ω mesh σ Q) (T : MeshSimplex[d]) :
    Finset (MeshSimplex[d] × Fin (d + 1)) := by
  classical
  exact (orientedInteriorFacets hmesh).filter (fun p ↦ p.1 = T ∨ (hmesh.interiorPartner p).1 = T)
@[simp, grind =] theorem mem_cellOrientedInteriorFacets_iff (hmesh : IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[d]} {p : MeshSimplex[d] × Fin (d + 1)} :
    p ∈ cellOrientedInteriorFacets hmesh T ↔
      p ∈ orientedInteriorFacets hmesh ∧ (p.1 = T ∨ (hmesh.interiorPartner p).1 = T) := by
  classical
  simp [cellOrientedInteriorFacets]
theorem sum_cellOrientedInteriorFacets (hmesh : IsConformingMesh Ω mesh σ Q)
    (g : MeshSimplex[d] × Fin (d + 1) → ℝ) :
    (∑ T ∈ mesh, ∑ F ∈ cellOrientedInteriorFacets hmesh T, (1 / 2 : ℝ) * g F) =
      ∑ F ∈ orientedInteriorFacets hmesh, g F := by
  classical
  have hswap : ∀ T ∈ mesh, ∑ F ∈ cellOrientedInteriorFacets hmesh T, (1 / 2 : ℝ) * g F =
      ∑ F ∈ orientedInteriorFacets hmesh,
        if F.1 = T ∨ (hmesh.interiorPartner F).1 = T then (1 / 2 : ℝ) * g F else 0 := fun T _ ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext F; simp) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hF_int := orientedInteriorFacets_subset hmesh hF
  have hT1 : F.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hF_int).1
  have hT2 : (hmesh.interiorPartner F).1 ∈ mesh :=
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF_int).1).1
  have hsum : (∑ T ∈ mesh,
      if F.1 = T ∨ (hmesh.interiorPartner F).1 = T then (1 / 2 : ℝ) * g F else 0) =
      (1 / 2 : ℝ) * g F + (1 / 2 : ℝ) * g F := by
    rw [← Finset.sum_filter, show (mesh.filter fun T ↦ F.1 = T ∨
        (hmesh.interiorPartner F).1 = T) = {F.1, (hmesh.interiorPartner F).1} by
      ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.imp Eq.symm Eq.symm, fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hT1, Or.inl h1.symm⟩)
        (fun h2 ↦ ⟨h2 ▸ hT2, Or.inr h2.symm⟩)⟩,
      Finset.sum_pair (interiorPartner_fst_ne hmesh hF_int).symm]
  linarith
end OrientedFacets

/-! ### 2. Broken Polynomial dG Space `BrokenDGSpace hmesh p` (`V_h^p`) -/

section BrokenDGSpace

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Closed simplex cell associated with a mesh element. -/
def meshCell (mesh : Finset MeshSimplex[d]) (T : {S // S ∈ mesh}) : Set Euc[d] :=
  T.1.closedInterior
theorem measurableSet_meshCell (mesh : Finset MeshSimplex[d]) (T : {S // S ∈ mesh}) :
    MeasurableSet (meshCell mesh T) := (isClosed_closedInterior T.1).measurableSet
variable [NeZero d]
theorem aeDisjoint_meshCell (hmesh : IsConformingMesh Ω mesh σ Q) :
    Pairwise (Function.onFun (AEDisjoint volume) (meshCell mesh)) := by
  intro T₁ T₂ hne; change volume (T₁.1.closedInterior ∩ T₂.1.closedInterior) = 0
  have hTne : T₁.1 ≠ T₂.1 := fun h ↦ hne (Subtype.ext h)
  refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (measure_union_null
    (volume_frontier_closedInterior_eq_zero T₁.1) (volume_frontier_closedInterior_eq_zero T₂.1))
  by_cases hi₁ : x ∈ interior T₁.1.closedInterior
  · exact Or.inr ((isClosed_closedInterior T₂.1).frontier_eq ▸
      ⟨hx₂, Set.disjoint_left.mp (hmesh.disjoint_interior T₁.2 T₂.2 hTne) hi₁⟩)
  · exact Or.inl ((isClosed_closedInterior T₁.1).frontier_eq ▸ ⟨hx₁, hi₁⟩)
/-- Broken degree-`≤ p` polynomial discontinuous Galerkin space on `(Ω, mesh)`. -/
@[ext] structure BrokenDGSpace (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) where
  /-- Cellwise polynomial restriction on each simplex `T ∈ mesh`. -/
  cellPoly : {T // T ∈ mesh} → Module.polyFunSubmodule Euc[d] p
namespace BrokenDGSpace
variable {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
theorem assembleBrokenPolyFun_eq_of_mem_interior (v : BrokenDGSpace hmesh p)
    {T : {S // S ∈ mesh}} {x : Euc[d]} (hx : x ∈ interior T.1.closedInterior) :
    assembleBrokenPolyFun (meshCell mesh) v.cellPoly x = (v.cellPoly T : Euc[d] → ℝ) x := by
  rw [assembleBrokenPolyFun_def]
  have hex : ∃ S : {S // S ∈ mesh}, x ∈ meshCell mesh S := ⟨T, interior_subset hx⟩
  rw [dite_eq_left hex]
  have hchoose := Classical.choose_spec hex
  have heq : Classical.choose hex = T := by
    by_contra hne
    have hcl : x ∈ closure (interior (Classical.choose hex).1.closedInterior) := by
      rwa [closure_interior_closedInterior]
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    obtain ⟨y, hyB, hy_int⟩ := mem_closure_iff_nhds.mp hcl (Metric.ball x ε)
      (Metric.ball_mem_nhds x hε)
    exact Set.disjoint_left.mp (hmesh.disjoint_interior (Classical.choose hex).2 T.2
      (fun h ↦ hne (Subtype.ext h))) hy_int (hsub hyB)
  rw [heq]
instance instFunLike : FunLike (BrokenDGSpace hmesh p) Euc[d] ℝ where
  coe v := assembleBrokenPolyFun (meshCell mesh) v.cellPoly
  coe_injective v w hvw := by
    ext T x
    have hsub : EqOn ((v.cellPoly T - w.cellPoly T : Module.polyFunSubmodule Euc[d] p) :
        Euc[d] → ℝ) (fun _ ↦ 0) (interior T.1.closedInterior) := fun y hy ↦ by
      have hv := assembleBrokenPolyFun_eq_of_mem_interior v hy
      have hw := assembleBrokenPolyFun_eq_of_mem_interior w hy
      have hvw_y := congrFun hvw y
      change assembleBrokenPolyFun (meshCell mesh) v.cellPoly y =
        assembleBrokenPolyFun (meshCell mesh) w.cellPoly y at hvw_y
      rw [hv, hw] at hvw_y
      change (v.cellPoly T : Euc[d] → ℝ) y - (w.cellPoly T : Euc[d] → ℝ) y = 0; linarith
    exact congrFun (sub_eq_zero.mp (polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rw [interior_interior]; exact nonempty_interior_closedInterior T.1)
      (Submodule.sub_mem _ (v.cellPoly T).2 (w.cellPoly T).2) hsub)) x
@[simp, grind =] theorem coe_mk (f : {T // T ∈ mesh} → Module.polyFunSubmodule Euc[d] p) :
    ⇑(⟨f⟩ : BrokenDGSpace hmesh p) = assembleBrokenPolyFun (meshCell mesh) f := rfl
theorem apply_eq_of_mem_interior (v : BrokenDGSpace hmesh p) {T : {S // S ∈ mesh}}
    {x : Euc[d]} (hx : x ∈ interior T.1.closedInterior) :
    v x = (v.cellPoly T : Euc[d] → ℝ) x := assembleBrokenPolyFun_eq_of_mem_interior v hx
theorem ae_eq_cellPoly (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    (v : Euc[d] → ℝ) =ᵐ[volume.restrict T.1.closedInterior] (v.cellPoly T : Euc[d] → ℝ) :=
  ae_eq_assembleBrokenPolyFun (measurableSet_meshCell mesh)
    (aeDisjoint_meshCell hmesh) v.cellPoly T
/-- Assembled broken polynomial element in `brokenPolySubmodule`. -/
def toBrokenPoly (v : BrokenDGSpace hmesh p) : brokenPolySubmodule volume p (meshCell mesh) :=
  assembleBrokenPoly volume p (meshCell mesh) (measurableSet_meshCell mesh)
    (aeDisjoint_meshCell hmesh) v.cellPoly
theorem mem_brokenPolySubmodule (v : BrokenDGSpace hmesh p) :
    (v : Euc[d] → ℝ) ∈ brokenPolySubmodule volume p (meshCell mesh) := (v.toBrokenPoly).2
instance instZero : Zero (BrokenDGSpace hmesh p) := ⟨⟨0⟩⟩
instance instAdd : Add (BrokenDGSpace hmesh p) := ⟨fun u v ↦ ⟨u.cellPoly + v.cellPoly⟩⟩
instance instNeg : Neg (BrokenDGSpace hmesh p) := ⟨fun u ↦ ⟨-u.cellPoly⟩⟩
instance instSub : Sub (BrokenDGSpace hmesh p) := ⟨fun u v ↦ ⟨u.cellPoly - v.cellPoly⟩⟩
instance instSMulNat : SMul ℕ (BrokenDGSpace hmesh p) := ⟨fun n u ↦ ⟨n • u.cellPoly⟩⟩
instance instSMulInt : SMul ℤ (BrokenDGSpace hmesh p) := ⟨fun n u ↦ ⟨n • u.cellPoly⟩⟩
instance instSMulReal : SMul ℝ (BrokenDGSpace hmesh p) := ⟨fun r u ↦ ⟨r • u.cellPoly⟩⟩
instance instAddCommGroup : AddCommGroup (BrokenDGSpace hmesh p) :=
  Function.Injective.addCommGroup BrokenDGSpace.cellPoly
    (fun _ _ h ↦ by ext T x; exact congrFun (congrArg Subtype.val (congrFun h T)) x)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ (BrokenDGSpace hmesh p) :=
  Function.Injective.module ℝ
    { toFun := BrokenDGSpace.cellPoly, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ by ext T x; exact congrFun (congrArg Subtype.val (congrFun h T)) x)
    (fun _ _ ↦ rfl)
omit [NeZero d] in @[simp, grind =] theorem zero_cellPoly (T : {S // S ∈ mesh}) :
    (0 : BrokenDGSpace hmesh p).cellPoly T = 0 := rfl
omit [NeZero d] in @[simp, grind =] theorem add_cellPoly (u v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) : (u + v).cellPoly T = u.cellPoly T + v.cellPoly T := rfl
omit [NeZero d] in @[simp, grind =] theorem neg_cellPoly (u : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) : (-u).cellPoly T = -u.cellPoly T := rfl
omit [NeZero d] in @[simp, grind =] theorem sub_cellPoly (u v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) : (u - v).cellPoly T = u.cellPoly T - v.cellPoly T := rfl
omit [NeZero d] in @[simp, grind =] theorem smul_cellPoly (r : ℝ) (u : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) : (r • u).cellPoly T = r • u.cellPoly T := rfl
theorem coe_add_ae (u v : BrokenDGSpace hmesh p) :
    ((u + v : BrokenDGSpace hmesh p) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ u x + v x :=
  .of_forall (congrFun (congrArg
    (fun z : brokenPolySubmodule volume p (meshCell mesh) ↦ (z : Euc[d] → ℝ))
    (map_add (assembleBrokenPoly volume p (meshCell mesh) (measurableSet_meshCell mesh)
      (aeDisjoint_meshCell hmesh)) u.cellPoly v.cellPoly)))
theorem coe_smul_ae (r : ℝ) (u : BrokenDGSpace hmesh p) :
    ((r • u : BrokenDGSpace hmesh p) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ r * u x :=
  .of_forall (congrFun (congrArg
    (fun z : brokenPolySubmodule volume p (meshCell mesh) ↦ (z : Euc[d] → ℝ))
    (map_smul (assembleBrokenPoly volume p (meshCell mesh) (measurableSet_meshCell mesh)
      (aeDisjoint_meshCell hmesh)) r u.cellPoly)))
/-- `InnerProductSpace.Core` on `BrokenDGSpace hmesh p` for the `L^2(Ω)` inner product. -/
@[instance_reducible]
def innerProductCore : InnerProductSpace.Core ℝ (BrokenDGSpace hmesh p) where
  inner u v := ∑ T ∈ mesh.attach,
    ∫ x in T.1.closedInterior, (u.cellPoly T : Euc[d] → ℝ) x * (v.cellPoly T : Euc[d] → ℝ) x
  conj_inner_symm u v := by
    simp only [conj_trivial]; refine Finset.sum_congr rfl fun T _ ↦ ?_; congr 1; ext x; ring
  re_inner_nonneg u := Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ mul_self_nonneg _
  add_left u₁ u₂ v := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hc : ∀ w : BrokenDGSpace hmesh p, Continuous (w.cellPoly T : Euc[d] → ℝ) := fun w ↦
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (w.cellPoly T).2).1.continuous
    have hi₁ := integrableOn_closedInterior_continuous (T := T.1)
      (f := fun x ↦ (u₁.cellPoly T : Euc[d] → ℝ) x * (v.cellPoly T : Euc[d] → ℝ) x)
      ((hc u₁).mul (hc v))
    have hi₂ := integrableOn_closedInterior_continuous (T := T.1)
      (f := fun x ↦ (u₂.cellPoly T : Euc[d] → ℝ) x * (v.cellPoly T : Euc[d] → ℝ) x)
      ((hc u₂).mul (hc v))
    rw [← integral_add hi₁ hi₂]; congr 1; ext x; simp [add_mul]
  smul_left u v r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [conj_trivial, smul_cellPoly, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul]
  definite u hu := by
    have hcell : ∀ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (u.cellPoly T : Euc[d] → ℝ) x * (u.cellPoly T : Euc[d] → ℝ) x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦
        integral_nonneg fun _ ↦ mul_self_nonneg _).mp hu
    ext T x
    have hcont : Continuous
        (fun y ↦ (u.cellPoly T : Euc[d] → ℝ) y * (u.cellPoly T : Euc[d] → ℝ) y) :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (u.cellPoly T).2).1.continuous.mul
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (u.cellPoly T).2).1.continuous
    have hae : (fun y ↦ (u.cellPoly T : Euc[d] → ℝ) y * (u.cellPoly T : Euc[d] → ℝ) y) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] 0 := by
      rw [Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
      exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _)
        (integrableOn_closedInterior_continuous hcont)).mp (hcell T (Finset.mem_attach _ T))
    have hzero : EqOn (u.cellPoly T : Euc[d] → ℝ) (fun _ ↦ 0) (interior T.1.closedInterior) :=
      fun y hy ↦ mul_self_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae isOpen_interior
        hcont.continuousOn continuousOn_const hy)
    exact congrFun (polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rw [interior_interior]; exact nonempty_interior_closedInterior T.1)
      (u.cellPoly T).2 hzero) x
instance instNormedAddCommGroup : NormedAddCommGroup (BrokenDGSpace hmesh p) :=
  innerProductCore.toNormedAddCommGroup
instance instInnerProductSpace : InnerProductSpace ℝ (BrokenDGSpace hmesh p) :=
  InnerProductSpace.ofCore innerProductCore.toCore
theorem inner_def (u v : BrokenDGSpace hmesh p) :
    ⟪u, v⟫ = ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
      (u.cellPoly T : Euc[d] → ℝ) x * (v.cellPoly T : Euc[d] → ℝ) x := rfl
theorem inner_eq_setIntegral_domain (u v : BrokenDGSpace hmesh p) :
    ⟪u, v⟫ = ∫ x in Ω, u x * v x := by
  have hint_cell : ∀ T : {S // S ∈ mesh},
      IntegrableOn (fun x ↦ u x * v x) T.1.closedInterior volume := fun T ↦ by
    have hcont := ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (u.cellPoly T).2).1.continuous).mul
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (v.cellPoly T).2).1.continuous
    refine (integrableOn_closedInterior_continuous hcont).congr_fun_ae ?_
    filter_upwards [u.ae_eq_cellPoly T, v.ae_eq_cellPoly T] with x hxu hxv; simp [hxu, hxv]
  have hint_dom : IntegrableOn (fun x ↦ u x * v x) Ω volume := by
    rw [integrableOn_congr_set_ae hmesh.ae_eq_closure, ← hmesh.iUnion_closedInterior,
      integrableOn_finset_iUnion]
    exact fun T hT ↦ hint_cell ⟨T, hT⟩
  rw [hmesh.setIntegral_eq_sum_closedInterior hint_dom, ← Finset.sum_attach, inner_def]
  refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae ?_
  filter_upwards [u.ae_eq_cellPoly T, v.ae_eq_cellPoly T] with x hxu hxv; rw [hxu, hxv]
@[simp] theorem norm_sq_eq_setIntegral (u : BrokenDGSpace hmesh p) :
    ‖u‖ ^ 2 = ∫ x in Ω, (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_setIntegral_domain]; congr 1; ext x; ring
/-- Index type for Lagrange degrees of freedom on `BrokenDGSpace hmesh p`. -/
abbrev BrokenDGDoF (mesh : Finset MeshSimplex[d]) (p : ℕ) :=
  {T // T ∈ mesh} × MvPolynomial.PrincipalLattice d p
/-- Nodal evaluation functional at degree of freedom `i`. -/
def dofEval (v : BrokenDGSpace hmesh p) (i : BrokenDGDoF mesh p) : ℝ :=
  (v.cellPoly i.1 : Euc[d] → ℝ) (i.1.1.principalNode i.2)
omit [NeZero d] in theorem dofEval_def (v : BrokenDGSpace hmesh p) (i : BrokenDGDoF mesh p) :
    dofEval v i = (v.cellPoly i.1 : Euc[d] → ℝ) (i.1.1.principalNode i.2) := rfl
/-- Cellwise nodal unisolvence linear equivalence on `Module.polyFunSubmodule Euc[d] p`. -/
def cellDofEquiv (T : MeshSimplex[d]) (p : ℕ) :
    Module.polyFunSubmodule Euc[d] p ≃ₗ[ℝ] (MvPolynomial.PrincipalLattice d p → ℝ) :=
  LinearEquiv.ofBijective
    ((Module.polyFunSubmodule Euc[d] p).nodalEvalMap
      (fun α : MvPolynomial.PrincipalLattice d p ↦ LinearMap.proj (T.principalNode α)))
    (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode p)
/-- Global nodal coordinate equivalence `BrokenDGSpace hmesh p ≃ₗ[ℝ] (BrokenDGDoF mesh p → ℝ)`. -/
def dofCoordsEquiv (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    BrokenDGSpace hmesh p ≃ₗ[ℝ] (BrokenDGDoF mesh p → ℝ) where
  toFun v i := dofEval v i
  map_add' u v := funext fun i ↦ by simp [dofEval]
  map_smul' r u := funext fun i ↦ by simp [dofEval, smul_eq_mul]
  invFun c := ⟨fun T ↦ (cellDofEquiv T.1 p).symm (fun α ↦ c (T, α))⟩
  left_inv v := congrArg BrokenDGSpace.mk (funext fun T ↦ by
    apply (cellDofEquiv T.1 p).injective; rw [(cellDofEquiv T.1 p).apply_symm_apply]; rfl)
  right_inv c := funext fun ⟨T, α⟩ ↦ by
    change (cellDofEquiv T.1 p) ((cellDofEquiv T.1 p).symm (fun β ↦ c (T, β))) α = c (T, α)
    rw [(cellDofEquiv T.1 p).apply_symm_apply]
omit [NeZero d] in @[simp, grind =] theorem dofCoordsEquiv_apply (v : BrokenDGSpace hmesh p)
    (i : BrokenDGDoF mesh p) : dofCoordsEquiv hmesh p v i = dofEval v i := rfl
instance instFiniteDimensional : FiniteDimensional ℝ (BrokenDGSpace hmesh p) :=
  (dofCoordsEquiv hmesh p).symm.finiteDimensional
instance instCompleteSpace : CompleteSpace (BrokenDGSpace hmesh p) :=
  FiniteDimensional.completeSpace ℝ (BrokenDGSpace hmesh p)
/-- Lagrange nodal basis function associated with degree of freedom `i`. -/
def nodalBasis (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (i : BrokenDGDoF mesh p) :
    BrokenDGSpace hmesh p := by
  classical
  exact (dofCoordsEquiv hmesh p).symm (Pi.single i 1)
omit [NeZero d] in theorem nodalBasis_kronecker_eq (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (i : BrokenDGDoF mesh p) : dofEval (nodalBasis hmesh p i) i = 1 := by
  classical
  rw [← dofCoordsEquiv_apply, nodalBasis, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
omit [NeZero d] in theorem nodalBasis_kronecker_ne (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    {i j : BrokenDGDoF mesh p} (hji : j ≠ i) : dofEval (nodalBasis hmesh p i) j = 0 := by
  classical
  rw [← dofCoordsEquiv_apply, nodalBasis, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hji]
omit [NeZero d] in theorem sum_dofEval_smul_nodalBasis (v : BrokenDGSpace hmesh p) :
    ∑ i : BrokenDGDoF mesh p, dofEval v i • nodalBasis hmesh p i = v := by
  classical
  apply (dofCoordsEquiv hmesh p).injective; ext j; rw [map_sum]
  simp only [Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
    dofCoordsEquiv_apply]
  rw [Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [nodalBasis_kronecker_ne hmesh p hij.symm, mul_zero])
    (fun hj ↦ absurd (Finset.mem_univ j) hj), nodalBasis_kronecker_eq, mul_one]
/-- Cellwise Euclidean gradient of `v` on simplex `T`. -/
def cellGrad (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) (x : Euc[d]) : Euc[d] :=
  gradient (v.cellPoly T : Euc[d] → ℝ) x
omit [NeZero d] in theorem cellGrad_def (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    (x : Euc[d]) : cellGrad v T x = gradient (v.cellPoly T : Euc[d] → ℝ) x := rfl
omit [NeZero d] in theorem cellGrad_add (u v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    (x : Euc[d]) : cellGrad (u + v) T x = cellGrad u T x + cellGrad v T x := by
  simp only [cellGrad, add_cellPoly, gradient_polyFun_add]
omit [NeZero d] in theorem cellGrad_smul (r : ℝ) (u : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    (x : Euc[d]) : cellGrad (r • u) T x = r • cellGrad u T x := by
  simp only [cellGrad, smul_cellPoly, gradient_polyFun_smul]
/-- Cellwise divergence `div(K ∇v)` on simplex `T`. -/
def cellDivKGrad (K : Euc[d] →L[ℝ] Euc[d]) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    (x : Euc[d]) : ℝ :=
  ∑ l : Fin d, (gradient (fun y ↦ (K (cellGrad v T y)).ofLp l) x).ofLp l
/-- Canonical linear embedding of conforming Lagrange elements into `BrokenDGSpace hmesh p`. -/
def conformingToBrokenDG (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    ConformingScalarFE hmesh p →ₗ[ℝ] BrokenDGSpace hmesh p where
  toFun q := ⟨fun T ↦ localPolyRep T.2 (ConformingFE.toSubmoduleLM q)⟩
  map_add' q₁ q₂ := by ext T x; simp
  map_smul' r q := by ext T x; simp
@[simp, grind =] theorem conformingToBrokenDG_cellPoly (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (q : ConformingScalarFE hmesh p) (T : {S // S ∈ mesh}) :
    (conformingToBrokenDG hmesh p q).cellPoly T =
      localPolyRep T.2 (ConformingFE.toSubmoduleLM q) := rfl
theorem conformingToBrokenDG_ae_eq (q : ConformingScalarFE hmesh p) :
    (conformingToBrokenDG hmesh p q : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] q := by
  rw [Measure.restrict_congr_set hmesh.ae_eq_closure, ← hmesh.iUnion_closedInterior]
  refine (ae_restrict_iff' (Finset.measurableSet_biUnion mesh fun T _ ↦
    (isClosed_closedInterior T).measurableSet)).mpr ?_
  have hall : ∀ᵐ x ∂volume, ∀ T : {S // S ∈ mesh}, x ∈ T.1.closedInterior →
      (conformingToBrokenDG hmesh p q : Euc[d] → ℝ) x = q x := by
    rw [ae_all_iff]; intro T
    have hae := (ae_restrict_iff' (isClosed_closedInterior T.1).measurableSet).mp
      ((conformingToBrokenDG hmesh p q).ae_eq_cellPoly T)
    filter_upwards [hae] with x hx hxT
    rw [hx hxT, conformingToBrokenDG_cellPoly]
    exact (eqOn_localPolyRep T.2 (ConformingFE.toSubmoduleLM q) hxT).symm
  filter_upwards [hall] with x hx hxU
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hxU; exact hx ⟨T, hT⟩ hxT
end BrokenDGSpace
end BrokenDGSpace

/-! ### 3. Unified Broken `H^1(T_h)` Carrier `BrokenH1Fun hmesh` -/

section BrokenH1
variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
/-- Broken Sobolev function with cellwise `W^{1,2}(T)` components on `mesh`. -/
@[ext] structure BrokenH1Fun (hmesh : IsConformingMesh Ω mesh σ Q) where
  /-- Cellwise `W^{1,2}` restriction on each simplex open interior. -/
  cell : ∀ T : {S // S ∈ mesh}, TauCeti.W1p volume (simplexOpen T.1) 2
namespace BrokenH1Fun
variable {hmesh : IsConformingMesh Ω mesh σ Q}
instance instZero : Zero (BrokenH1Fun hmesh) := ⟨⟨0⟩⟩
instance instAdd : Add (BrokenH1Fun hmesh) := ⟨fun u v ↦ ⟨u.cell + v.cell⟩⟩
instance instNeg : Neg (BrokenH1Fun hmesh) := ⟨fun u ↦ ⟨-u.cell⟩⟩
instance instSub : Sub (BrokenH1Fun hmesh) := ⟨fun u v ↦ ⟨u.cell - v.cell⟩⟩
instance instSMulNat : SMul ℕ (BrokenH1Fun hmesh) := ⟨fun n u ↦ ⟨n • u.cell⟩⟩
instance instSMulInt : SMul ℤ (BrokenH1Fun hmesh) := ⟨fun n u ↦ ⟨n • u.cell⟩⟩
instance instSMulReal : SMul ℝ (BrokenH1Fun hmesh) := ⟨fun r u ↦ ⟨r • u.cell⟩⟩
instance instAddCommGroup : AddCommGroup (BrokenH1Fun hmesh) :=
  Function.Injective.addCommGroup BrokenH1Fun.cell (fun u v h ↦ by cases u; cases v; congr)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ (BrokenH1Fun hmesh) :=
  Function.Injective.module ℝ
    { toFun := BrokenH1Fun.cell, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun u v h ↦ by cases u; cases v; congr) (fun _ _ ↦ rfl)
omit [NeZero d] in @[simp, grind =] theorem zero_cell (T : {S // S ∈ mesh}) :
    (0 : BrokenH1Fun hmesh).cell T = 0 := rfl
omit [NeZero d] in @[simp, grind =] theorem add_cell (u v : BrokenH1Fun hmesh)
    (T : {S // S ∈ mesh}) : (u + v).cell T = u.cell T + v.cell T := rfl
omit [NeZero d] in @[simp, grind =] theorem neg_cell (u : BrokenH1Fun hmesh)
    (T : {S // S ∈ mesh}) : (-u).cell T = -u.cell T := rfl
omit [NeZero d] in @[simp, grind =] theorem sub_cell (u v : BrokenH1Fun hmesh)
    (T : {S // S ∈ mesh}) : (u - v).cell T = u.cell T - v.cell T := rfl
omit [NeZero d] in @[simp, grind =] theorem smul_cell (r : ℝ) (u : BrokenH1Fun hmesh)
    (T : {S // S ∈ mesh}) : (r • u).cell T = r • u.cell T := rfl
theorem measure_facet_eq (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (μHE[Module.finrank ℝ Euc[d] - 1] : Measure Euc[d]).restrict
      (TauCeti.polyhedronFacet (simplexOutwardNormal T) (simplexFacetThreshold T) i) =
    (μHE[d - 1]).restrict (simplexFace T i) := by
  rw [finrank_euclideanSpace_fin, ← simplexFace_eq_polyhedronFacet]
/-- Sobolev trace of cell `T` onto its `i`-th facet. -/
def facetTrace (u : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}) (i : Fin (d + 1)) : Euc[d] → ℝ :=
  (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i (u.cell T) : Euc[d] → ℝ)
theorem memLp_facetTrace (u : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}) (i : Fin (d + 1)) :
    MemLp (u.facetTrace T i) 2 ((μHE[d - 1]).restrict (simplexFace T.1 i)) := by
  rw [← measure_facet_eq T.1 i]; exact Lp.memLp _
theorem facetTrace_zero_ae (T : {S // S ∈ mesh}) (i : Fin (d + 1)) :
    (0 : BrokenH1Fun hmesh).facetTrace T i =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 i)] 0 := by
  rw [← measure_facet_eq T.1 i]
  simpa [facetTrace, map_zero] using Lp.coeFn_zero ℝ 2
    ((μHE[Module.finrank ℝ Euc[d] - 1]).restrict
      (TauCeti.polyhedronFacet (simplexOutwardNormal T.1) (simplexFacetThreshold T.1) i))
theorem facetTrace_add_ae (u v : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}) (i : Fin (d + 1)) :
    (u + v).facetTrace T i =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 i)]
      fun x ↦ u.facetTrace T i x + v.facetTrace T i x := by
  rw [← measure_facet_eq T.1 i]
  have hcoe := Lp.coeFn_add
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T.1) i (u.cell T))
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T.1) i (v.cell T))
  rw [← map_add (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i) (u.cell T) (v.cell T)] at hcoe
  filter_upwards [hcoe] with x hx; exact hx
theorem facetTrace_smul_ae (r : ℝ) (u : BrokenH1Fun hmesh) (T : {S // S ∈ mesh})
    (i : Fin (d + 1)) :
    (r • u).facetTrace T i =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 i)]
      fun x ↦ r * u.facetTrace T i x := by
  rw [← measure_facet_eq T.1 i]
  have hcoe := Lp.coeFn_smul r (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i (u.cell T))
  rw [← map_smul (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i) r (u.cell T)] at hcoe
  filter_upwards [hcoe] with x hx; exact hx
/-- Jump of traces across interior facet `F` or trace on boundary facet `F`. -/
def facetJump (u : BrokenH1Fun hmesh) (F : MeshSimplex[d] × Fin (d + 1)) (x : Euc[d]) : ℝ := by
  classical
  exact if hF : F ∈ interiorMeshFacets Ω mesh then
    u.facetTrace ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ F.2 x -
      u.facetTrace ⟨(hmesh.interiorPartner F).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        (hmesh.interiorPartner F).2 x
  else if hFb : F ∈ boundaryMeshFacets Ω mesh then
    u.facetTrace ⟨F.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.2 x
  else 0
theorem memLp_facetJump (u : BrokenH1Fun hmesh) (F : MeshSimplex[d] × Fin (d + 1)) :
    MemLp (u.facetJump F) 2 ((μHE[d - 1]).restrict (simplexFace F.1 F.2)) := by
  classical
  by_cases hF : F ∈ interiorMeshFacets Ω mesh
  · have hT1 : F.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 : (hmesh.interiorPartner F).1 ∈ mesh :=
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    have h1 := u.memLp_facetTrace ⟨F.1, hT1⟩ F.2
    have h2 := u.memLp_facetTrace ⟨(hmesh.interiorPartner F).1, hT2⟩ (hmesh.interiorPartner F).2
    rw [← (hmesh.interiorPartner_spec hF).2.1] at h2
    have hpt : u.facetJump F = fun x ↦ u.facetTrace ⟨F.1, hT1⟩ F.2 x -
        u.facetTrace ⟨(hmesh.interiorPartner F).1, hT2⟩ (hmesh.interiorPartner F).2 x := by
      ext x; simp only [facetJump, dite_eq_left hF]
    rw [hpt]; exact h1.sub h2
  · by_cases hFb : F ∈ boundaryMeshFacets Ω mesh
    · have hT1 : F.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp hFb).1
      have hpt : u.facetJump F = u.facetTrace ⟨F.1, hT1⟩ F.2 := by
        ext x; simp only [facetJump, dite_eq_right hF, dite_eq_left hFb]
      rw [hpt]; exact u.memLp_facetTrace ⟨F.1, hT1⟩ F.2
    · have hpt : u.facetJump F = 0 := by
        ext x; simp only [facetJump, dite_eq_right hF, dite_eq_right hFb, Pi.zero_apply]
      rw [hpt]; exact MemLp.zero
end BrokenH1Fun
/-- Canonical linear restriction from `W^{1,2}(Ω)` into `BrokenH1Fun hmesh`. -/
def w1pToBrokenH1 (hmesh : IsConformingMesh Ω mesh σ Q) :
    TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 →ₗ[ℝ] BrokenH1Fun hmesh where
  toFun u := ⟨fun T ↦ TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) u⟩
  map_add' u v := congrArg BrokenH1Fun.mk (funext fun _ ↦ map_add _ u v)
  map_smul' r u := congrArg BrokenH1Fun.mk (funext fun _ ↦ map_smul _ r u)
theorem w1pToBrokenH1_cell (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (T : {S // S ∈ mesh}) :
    (w1pToBrokenH1 hmesh u).cell T =
      TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) u := rfl
theorem memLp_poly_simplexOpen {p : ℕ} (T : MeshSimplex[d])
    (q : Module.polyFunSubmodule Euc[d] p) :
    MemLp (q : Euc[d] → ℝ) 2 (volume.restrict (simplexOpen T)) :=
  (memLp_closedInterior_continuous
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q.2).1.continuous).mono_measure
    (Measure.restrict_mono ((coe_simplexOpen T).symm ▸ interior_subset) le_rfl)
theorem memLp_polyGrad_simplexOpen {p : ℕ} (T : MeshSimplex[d])
    (q : Module.polyFunSubmodule Euc[d] p) :
    MemLp (gradient (q : Euc[d] → ℝ)) 2 (volume.restrict (simplexOpen T)) :=
  (memLp_closedInterior_continuous (T := T)
    (f := fun x ↦ (InnerProductSpace.toDual ℝ Euc[d]).symm (fderiv ℝ (q : Euc[d] → ℝ) x))
    ((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q.2).2)).mono_measure
    (Measure.restrict_mono ((coe_simplexOpen T).symm ▸ interior_subset) le_rfl)
/-- Cellwise `W^{1,2}` element for a polynomial in `BrokenDGSpace hmesh p`. -/
def dgCellW1p {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) : TauCeti.W1p volume (simplexOpen T.1) 2 :=
  TauCeti.W1p.mk ((memLp_poly_simplexOpen T.1 (v.cellPoly T)).toLp (v.cellPoly T : Euc[d] → ℝ))
    ((memLp_polyGrad_simplexOpen T.1 (v.cellPoly T)).toLp (gradient (v.cellPoly T : Euc[d] → ℝ)))
    (by
      have hcd : ContDiffOn ℝ 1 (v.cellPoly T : Euc[d] → ℝ) (simplexOpen T.1) :=
        ((analyticOnNhd_of_mem_polyFunSubmodule
          (v.cellPoly T).2).contDiff.of_le (m := 1) le_top).contDiffOn
      exact ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hcd).congr_ae
        (memLp_poly_simplexOpen T.1 (v.cellPoly T)).coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [(memLp_polyGrad_simplexOpen T.1 (v.cellPoly T)).coeFn_toLp]
              with x hx; simp [hx]))
/-- Canonical linear embedding `BrokenDGSpace hmesh p →ₗ[ℝ] BrokenH1Fun hmesh`. -/
def brokenDGToBrokenH1 (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    BrokenDGSpace hmesh p →ₗ[ℝ] BrokenH1Fun hmesh where
  toFun v := ⟨dgCellW1p v⟩
  map_add' u v := congrArg BrokenH1Fun.mk (funext fun T ↦ by
    dsimp only [Pi.add_apply]; refine TauCeti.W1p.ext (Lp.ext ?_) ?_
    · filter_upwards [TauCeti.W1p.value_add_ae (dgCellW1p u T) (dgCellW1p v T),
        (memLp_poly_simplexOpen T.1 ((u + v).cellPoly T)).coeFn_toLp,
        (memLp_poly_simplexOpen T.1 (u.cellPoly T)).coeFn_toLp,
        (memLp_poly_simplexOpen T.1 (v.cellPoly T)).coeFn_toLp] with x hadd h12 h1 h2
      simp only [dgCellW1p, TauCeti.W1p.value_mk] at h12 h1 h2 hadd ⊢
      rw [h12, hadd, Pi.add_apply, h1, h2]; simp
    · simp only [dgCellW1p]
      rw [TauCeti.W1p.gradient_add, TauCeti.W1p.gradient_mk, TauCeti.W1p.gradient_mk,
        TauCeti.W1p.gradient_mk, ← (memLp_polyGrad_simplexOpen T.1 (u.cellPoly T)).toLp_add
        (memLp_polyGrad_simplexOpen T.1 (v.cellPoly T)), MemLp.toLp_eq_toLp_iff]
      exact .of_forall fun x ↦ by
        have h := BrokenDGSpace.cellGrad_add u v T x
        simp only [BrokenDGSpace.cellGrad_def, BrokenDGSpace.add_cellPoly] at h; exact h)
  map_smul' r u := congrArg BrokenH1Fun.mk (funext fun T ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply]; refine TauCeti.W1p.ext (Lp.ext ?_) ?_
    · filter_upwards [TauCeti.W1p.value_smul_ae r (dgCellW1p u T),
        (memLp_poly_simplexOpen T.1 ((r • u).cellPoly T)).coeFn_toLp,
        (memLp_poly_simplexOpen T.1 (u.cellPoly T)).coeFn_toLp] with x hsm hru h1
      simp only [dgCellW1p, TauCeti.W1p.value_mk] at hru h1 hsm ⊢
      rw [hru, hsm, Pi.smul_apply, h1]; simp
    · simp only [dgCellW1p]
      rw [TauCeti.W1p.gradient_mk, ← TauCeti.W1p.gradientL_apply, map_smul,
        TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_mk,
        ← (memLp_polyGrad_simplexOpen T.1 (u.cellPoly T)).toLp_const_smul r,
        MemLp.toLp_eq_toLp_iff]
      exact .of_forall fun x ↦ by
        have h := BrokenDGSpace.cellGrad_smul r u T x
        simp only [BrokenDGSpace.cellGrad_def, BrokenDGSpace.smul_cellPoly] at h; exact h)
theorem value_brokenDGToBrokenH1_ae {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)] (v.cellPoly T : Euc[d] → ℝ) := by
  change (TauCeti.W1p.value (dgCellW1p v T) : Euc[d] → ℝ) =ᵐ[_] _
  rw [dgCellW1p, TauCeti.W1p.value_mk]
  exact (memLp_poly_simplexOpen T.1 (v.cellPoly T)).coeFn_toLp
theorem gradient_brokenDGToBrokenH1_ae {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (simplexOpen T.1)] v.cellGrad T := by
  change (TauCeti.W1p.gradient (dgCellW1p v T) : Euc[d] → Euc[d]) =ᵐ[_] _
  rw [dgCellW1p, TauCeti.W1p.gradient_mk]
  exact (memLp_polyGrad_simplexOpen T.1 (v.cellPoly T)).coeFn_toLp
theorem facetTrace_brokenDGToBrokenH1_ae {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) (i : Fin (d + 1)) :
    (brokenDGToBrokenH1 hmesh p v).facetTrace T i =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 i)]
      (v.cellPoly T : Euc[d] → ℝ) := by
  have hcont : ContinuousOn (v.cellPoly T : Euc[d] → ℝ) (closure (simplexOpen T.1)) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (v.cellPoly T).2).1.continuous.continuousOn
  rw [← BrokenH1Fun.measure_facet_eq T.1 i]
  exact TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i hcont (value_brokenDGToBrokenH1_ae v T)
end BrokenH1

/-! ### 4. Reaction-Diffusion Data, Harmonic Weights, Weak Solution, and dG Forms -/

section ProblemAndForms

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Problem data for `μ u - div(K ∇u) = f` in `Ω`, `u = g_D` on `Γ_D`,
`K ∇u · n = g_N` on `Γ_N`. -/
structure ReactionDiffusionData (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d])
    (Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) where
  /-- Uniform positive reaction coefficient `μ`. -/
  μ : ℝ
  hμ : 0 < μ
  /-- Cellwise symmetric positive definite diffusion tensor `K_T`. -/
  cellK : MeshSimplex[d] → (Euc[d] →L[ℝ] Euc[d])
  kSymm : ∀ T ∈ mesh, ∀ x y : Euc[d], ⟪cellK T x, y⟫ = ⟪x, cellK T y⟫
  /-- Lower spectral bound `k_{min,T}` of `cellK T`. -/
  kMinCell : MeshSimplex[d] → ℝ
  /-- Upper spectral bound `k_{max,T}` of `cellK T`. -/
  kMaxCell : MeshSimplex[d] → ℝ
  hkMin_pos : ∀ T ∈ mesh, 0 < kMinCell T
  hk_bounds : ∀ T ∈ mesh, ∀ x : Euc[d],
    kMinCell T * ‖x‖ ^ 2 ≤ ⟪cellK T x, x⟫ ∧ ⟪cellK T x, x⟫ ≤ kMaxCell T * ‖x‖ ^ 2
  /-- Volume source term `f ∈ L^2(Ω)`. -/
  f : Euc[d] → ℝ
  hf : MemLp f 2 (volume.restrict Ω)
  /-- Dirichlet boundary data `g_D ∈ L^2(Γ_D)`. -/
  gD : Euc[d] → ℝ
  hgD : ∀ b ∈ Γ_D, MemLp gD 2 ((μHE[d - 1]).restrict (simplexFace b.1 b.2))
  /-- Neumann boundary data `g_N ∈ L^2(Γ_N)`. -/
  gN : Euc[d] → ℝ
  hgN : ∀ b ∈ Γ_N, MemLp gN 2 ((μHE[d - 1]).restrict (simplexFace b.1 b.2))
namespace ReactionDiffusionData
variable {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
/-- Global minimum diffusion ellipticity `k_{min}`. -/
def kMin (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) : ℝ := mesh.inf' hmesh.nonempty data.kMinCell
/-- Global maximum diffusion eigenvalue bound `k_{max}`. -/
def kMax (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) : ℝ := mesh.sup' hmesh.nonempty data.kMaxCell
/-- Global diffusion contrast ratio `χ_K = k_{max} / k_{min}`. -/
def chiK (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) : ℝ := data.kMax hmesh / data.kMin hmesh
theorem kMin_le_cell (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    data.kMin hmesh ≤ data.kMinCell T := Finset.inf'_le _ hT
theorem cell_le_kMax (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    data.kMaxCell T ≤ data.kMax hmesh := Finset.le_sup' _ hT
theorem kMin_pos (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) : 0 < data.kMin hmesh :=
  (Finset.lt_inf'_iff hmesh.nonempty).mpr fun _ hT ↦ data.hkMin_pos _ hT
theorem kMinCell_le_kMaxCell (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) [NeZero d]
    {T : MeshSimplex[d]} (hT : T ∈ mesh) : data.kMinCell T ≤ data.kMaxCell T := by
  let e : Euc[d] := EuclideanSpace.single 0 1
  have he : ‖e‖ ^ 2 = 1 := by simp [e]
  have hb := data.hk_bounds T hT e; rw [he, mul_one, mul_one] at hb; exact hb.1.trans hb.2
theorem kMin_le_kMax (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) : data.kMin hmesh ≤ data.kMax hmesh := by
  obtain ⟨T, hT⟩ := hmesh.nonempty
  exact (data.kMin_le_cell hmesh hT).trans
    ((data.kMinCell_le_kMaxCell hT).trans (data.cell_le_kMax hmesh hT))
theorem one_le_chiK (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) : 1 ≤ data.chiK hmesh :=
  (one_le_div (data.kMin_pos hmesh)).mpr (data.kMin_le_kMax hmesh)
variable [NeZero d]
/-- Normal diffusion coefficient `δ_F^+ = n_F^T K_{T_+} n_F`. -/
def deltaPlus (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (F : MeshSimplex[d] × Fin (d + 1)) : ℝ :=
  ⟪data.cellK F.1 (simplexOutwardNormal F.1 F.2), simplexOutwardNormal F.1 F.2⟫
/-- Neighbor normal diffusion coefficient `δ_F^- = n_F^T K_{T_-} n_F`. -/
def deltaMinus (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : MeshSimplex[d] × Fin (d + 1)) : ℝ :=
  ⟪data.cellK (hmesh.interiorPartner F).1 (simplexOutwardNormal F.1 F.2),
    simplexOutwardNormal F.1 F.2⟫
theorem deltaPlus_partner (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) :
    data.deltaPlus (hmesh.interiorPartner F) = data.deltaMinus hmesh F := by
  simp only [deltaPlus, deltaMinus, (hmesh.interiorPartner_spec hF).2.2, map_neg,
    inner_neg_left, inner_neg_right, neg_neg]
theorem deltaMinus_partner (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) :
    data.deltaMinus hmesh (hmesh.interiorPartner F) = data.deltaPlus F := by
  rw [deltaMinus, hmesh.interiorPartner_interiorPartner hF, (hmesh.interiorPartner_spec hF).2.2,
    map_neg, inner_neg_left, inner_neg_right, neg_neg, deltaPlus]
theorem kMinCell_le_deltaPlus (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F.1 ∈ mesh) :
    data.kMinCell F.1 ≤ data.deltaPlus F := by
  have hb := (data.hk_bounds F.1 hF (simplexOutwardNormal F.1 F.2)).1
  rwa [norm_simplexOutwardNormal, one_pow, mul_one] at hb
theorem deltaPlus_le_kMaxCell (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F.1 ∈ mesh) :
    data.deltaPlus F ≤ data.kMaxCell F.1 := by
  have hb := (data.hk_bounds F.1 hF (simplexOutwardNormal F.1 F.2)).2
  rwa [norm_simplexOutwardNormal, one_pow, mul_one] at hb
theorem deltaPlus_pos (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F.1 ∈ mesh) : 0 < data.deltaPlus F :=
  (data.hkMin_pos F.1 hF).trans_le (data.kMinCell_le_deltaPlus hF)
theorem deltaMinus_pos (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) : 0 < data.deltaMinus hmesh F := by
  rw [← data.deltaPlus_partner hmesh hF]
  exact data.deltaPlus_pos (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
/-- Left harmonic weight `ω_F^+` on interior facet `F`. -/
def omegaPlus (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : MeshSimplex[d] × Fin (d + 1)) : ℝ :=
  harmonicWeightLeft (data.deltaPlus F) (data.deltaMinus hmesh F)
/-- Right harmonic weight `ω_F^-` on interior facet `F`. -/
def omegaMinus (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : MeshSimplex[d] × Fin (d + 1)) : ℝ :=
  harmonicWeightRight (data.deltaPlus F) (data.deltaMinus hmesh F)
theorem omegaPlus_add_omegaMinus (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) :
    data.omegaPlus hmesh F + data.omegaMinus hmesh F = 1 :=
  harmonicWeightLeft_add_right
    (add_pos (data.deltaPlus_pos (mem_interiorMeshFacets_iff.mp hF).1)
      (data.deltaMinus_pos hmesh hF)).ne'
/-- Harmonic-weighted facet diffusion penalty weight `σ_F`. -/
def sigmaF (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : MeshSimplex[d] × Fin (d + 1)) : ℝ := by
  classical
  exact if F ∈ interiorMeshFacets Ω mesh then
    (1 / 2 : ℝ) * harmonicMean (data.deltaPlus F) (data.deltaMinus hmesh F)
  else data.deltaPlus F
theorem sigmaF_partner (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) :
    data.sigmaF hmesh (hmesh.interiorPartner F) = data.sigmaF hmesh F := by
  classical
  have hFp := (hmesh.interiorPartner_spec hF).1
  conv_lhs => rw [sigmaF, ite_eq_left hFp, data.deltaPlus_partner hmesh hF,
    data.deltaMinus_partner hmesh hF, harmonicMean_comm]
  conv_rhs => rw [sigmaF, ite_eq_left hF]
theorem sigmaF_interior_weighted_sq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) :
    data.omegaPlus hmesh F ^ 2 * data.deltaPlus F +
        data.omegaMinus hmesh F ^ 2 * data.deltaMinus hmesh F = data.sigmaF hmesh F := by
  classical
  have hsum_ne : data.deltaPlus F + data.deltaMinus hmesh F ≠ 0 :=
    (add_pos (data.deltaPlus_pos (mem_interiorMeshFacets_iff.mp hF).1)
      (data.deltaMinus_pos hmesh hF)).ne'
  simp only [omegaPlus, omegaMinus, sigmaF, ite_eq_left hF]
  rw [harmonicWeightLeft_def, harmonicWeightRight_def, harmonicMean_def]
  field_simp [hsum_ne]; ring
theorem sigmaF_pos (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F.1 ∈ mesh) : 0 < data.sigmaF hmesh F := by
  classical
  by_cases hi : F ∈ interiorMeshFacets Ω mesh
  · rw [sigmaF, ite_eq_left hi]
    exact mul_pos (by norm_num)
      (harmonicMean_pos (data.deltaPlus_pos hF) (data.deltaMinus_pos hmesh hi))
  · rw [sigmaF, ite_eq_right hi]; exact data.deltaPlus_pos hF
theorem half_kMin_le_sigmaF (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F.1 ∈ mesh) : data.kMin hmesh / 2 ≤ data.sigmaF hmesh F := by
  classical
  by_cases hi : F ∈ interiorMeshFacets Ω mesh
  · rw [sigmaF, ite_eq_left hi]
    have hp := (hmesh.interiorPartner_spec hi).1
    have h1 := (data.kMin_le_cell hmesh hF).trans (data.kMinCell_le_deltaPlus hF)
    have h2 : data.kMin hmesh ≤ data.deltaMinus hmesh F := by
      rw [← data.deltaPlus_partner hmesh hi]
      exact (data.kMin_le_cell hmesh (mem_interiorMeshFacets_iff.mp hp).1).trans
        (data.kMinCell_le_deltaPlus (mem_interiorMeshFacets_iff.mp hp).1)
    have hm := min_le_harmonicMean (data.deltaPlus_pos hF).le (data.deltaMinus_pos hmesh hi).le
    linarith [le_min h1 h2]
  · rw [sigmaF, ite_eq_right hi]
    linarith [(data.kMin_le_cell hmesh hF).trans (data.kMinCell_le_deltaPlus hF),
      data.kMin_pos hmesh]
theorem sigmaF_le_kMaxCell (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F.1 ∈ mesh) : data.sigmaF hmesh F ≤ data.kMaxCell F.1 := by
  classical
  by_cases hi : F ∈ interiorMeshFacets Ω mesh
  · rw [sigmaF, ite_eq_left hi]
    have hm := harmonicMean_le_two_mul_left (data.deltaPlus_pos hF).le
      (data.deltaMinus_pos hmesh hi).le
    linarith [data.deltaPlus_le_kMaxCell hF]
  · rw [sigmaF, ite_eq_right hi]; exact data.deltaPlus_le_kMaxCell hF
end ReactionDiffusionData
/-- Euclidean diameter `h_F` of a simplex facet. -/
def faceDiam (F : MeshSimplex[d] × Fin (d + 1)) : ℝ := Metric.diam (simplexFace F.1 F.2)
theorem faceDiam_nonneg (F : MeshSimplex[d] × Fin (d + 1)) : 0 ≤ faceDiam F := Metric.diam_nonneg
theorem faceDiam_pos (hd : 2 ≤ d) (F : MeshSimplex[d] × Fin (d + 1)) : 0 < faceDiam F := by
  rcases F with ⟨T, i⟩
  let a : Fin (d + 1) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let b : Fin (d + 1) := if i.val = 2 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have hai : a ≠ i := Fin.ne_of_val_ne (by by_cases h : i.val = 0 <;> simp [a, h, Ne.symm])
  have hbi : b ≠ i := Fin.ne_of_val_ne (by by_cases h : i.val = 2 <;> simp [b, h, Ne.symm])
  have hab : a ≠ b := Fin.ne_of_val_ne (by
    by_cases h0 : i.val = 0 <;> by_cases h2 : i.val = 2 <;> simp [a, b, h0, h2])
  have hmem : ∀ {j : Fin (d + 1)}, j ≠ i → T.points j ∈ simplexFace T i := fun {j} hj ↦
    ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun k ↦ by
        rw [barycentricCoord_apply_vertex]; split_ifs <;> norm_num,
      by change barycentricCoord T i (T.points j) = 0
         rw [barycentricCoord_apply_vertex, ite_eq_right hj.symm]⟩
  exact (dist_pos.mpr (T.independent.injective.ne hab)).trans_le
    (Metric.dist_le_diam_of_mem (isCompact_simplexFace T i).isBounded (hmem hai) (hmem hbi))
theorem faceDiam_partner [NeZero d] (hmesh : IsConformingMesh Ω mesh σ Q)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh) :
    faceDiam (hmesh.interiorPartner F) = faceDiam F := by
  simp only [faceDiam, ← (hmesh.interiorPartner_spec hF).2.1]

variable [NeZero d]

/-- Submodule `V_0 = {v ∈ W^{1,2}(Ω) | v|_{Γ_D} = 0}` of continuous test functions. -/
def dirichletZeroSubmodule (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) :
    Submodule ℝ (TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) where
  carrier := {v | ∀ b : {q // q ∈ Γ_D},
    (w1pToBrokenH1 hmesh v).facetTrace ⟨b.1.1,
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩ b.1.2 =ᵐ[
      (μHE[d - 1]).restrict (simplexFace b.1.1 b.1.2)] 0}
  zero_mem' b := by
    have hz : w1pToBrokenH1 hmesh 0 = 0 := map_zero _
    have h := BrokenH1Fun.facetTrace_zero_ae (hmesh := hmesh)
      ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩ b.1.2
    change (w1pToBrokenH1 hmesh 0).facetTrace _ _ =ᵐ[_] 0; rwa [hz]
  add_mem' {u v} hu hv b := by
    have hadd := BrokenH1Fun.facetTrace_add_ae (w1pToBrokenH1 hmesh u) (w1pToBrokenH1 hmesh v)
      ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩ b.1.2
    filter_upwards [hadd, hu b, hv b] with x hx hux hvx
    change (w1pToBrokenH1 hmesh (u + v)).facetTrace _ _ x = 0; rw [map_add, hx, hux, hvx]; simp
  smul_mem' r {u} hu b := by
    have hsm := BrokenH1Fun.facetTrace_smul_ae r (w1pToBrokenH1 hmesh u)
      ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩ b.1.2
    filter_upwards [hsm, hu b] with x hx hux
    change (w1pToBrokenH1 hmesh (r • u)).facetTrace _ _ x = 0; rw [map_smul, hx, hux]; simp

section Forms
variable {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
/-- Broken continuous reaction-diffusion bilinear form on `BrokenH1Fun hmesh`. -/
def brokenContBilinear (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v w : BrokenH1Fun hmesh) : ℝ :=
  ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
    data.μ * (TauCeti.W1p.value (v.cell T) x * TauCeti.W1p.value (w.cell T) x) +
      ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x), TauCeti.W1p.gradient (w.cell T) x⟫
/-- Cellwise continuous energy norm squared `‖v‖_{E,T}^2`. -/
def cellEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (T : {S // S ∈ mesh}) (v : BrokenH1Fun hmesh) : ℝ :=
  ∫ x in interior T.1.closedInterior, data.μ * (TauCeti.W1p.value (v.cell T) x) ^ 2 +
    ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x), TauCeti.W1p.gradient (v.cell T) x⟫
/-- Global broken continuous energy norm squared `‖v‖_E^2`. -/
def brokenEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenH1Fun hmesh) : ℝ :=
  brokenContBilinear data hmesh v v
/-- Continuous reaction-diffusion bilinear form `a(u, v)` on `W^{1,2}(Ω)`. -/
def contBilinear (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u v : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) : ℝ :=
  brokenContBilinear data hmesh (w1pToBrokenH1 hmesh u) (w1pToBrokenH1 hmesh v)
/-- Continuous linear functional `l(v)` on `BrokenH1Fun hmesh`. -/
def contRhs (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (v : BrokenH1Fun hmesh) : ℝ :=
  (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
      data.f x * TauCeti.W1p.value (v.cell T) x) +
    ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2, data.gN x * v.facetTrace
      ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x ∂μHE[d - 1]
/-- Variational weak solution predicate for the continuous reaction-diffusion BVP. -/
def IsWeakSolution (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) : Prop :=
  (∀ b : {q // q ∈ Γ_D},
    (w1pToBrokenH1 hmesh u).facetTrace ⟨b.1.1,
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩ b.1.2 =ᵐ[
      (μHE[d - 1]).restrict (simplexFace b.1.1 b.1.2)] data.gD) ∧
  (∀ φ ∈ dirichletZeroSubmodule hmesh hpart,
    contBilinear data hmesh u φ = contRhs data hmesh hpart (w1pToBrokenH1 hmesh φ))
omit [NeZero d] in theorem dg_poly_cont {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (z : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) : Continuous (z.cellPoly T : Euc[d] → ℝ) :=
  (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (z.cellPoly T).2).1.continuous
omit [NeZero d] in theorem dg_grad_cont {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (z : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) : Continuous (z.cellGrad T) :=
  (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (z.cellPoly T).2).2
/-- Helper bilinear form assembled by summing integrals over a finite index set. -/
def sumIntegralBilinear {α : Type*} (s : Finset α) (S : α → Set Euc[d])
    (μ : Measure Euc[d]) {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (F : α → BrokenDGSpace hmesh p → BrokenDGSpace hmesh p → Euc[d] → ℝ)
    (hint : ∀ a (v w : BrokenDGSpace hmesh p), IntegrableOn (F a v w) (S a) μ)
    (haddL : ∀ a (v₁ v₂ w : BrokenDGSpace hmesh p) x, F a (v₁ + v₂) w x = F a v₁ w x + F a v₂ w x)
    (haddR : ∀ a (v w₁ w₂ : BrokenDGSpace hmesh p) x, F a v (w₁ + w₂) x = F a v w₁ x + F a v w₂ x)
    (hsmulL : ∀ a (r : ℝ) (v w : BrokenDGSpace hmesh p) x, F a (r • v) w x = r * F a v w x)
    (hsmulR : ∀ a (r : ℝ) (v w : BrokenDGSpace hmesh p) x, F a v (r • w) x = r * F a v w x) :
    BrokenDGSpace hmesh p →ₗ[ℝ] BrokenDGSpace hmesh p →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w ↦ ∑ a ∈ s, ∫ x in S a, F a v w x ∂μ
      map_add' := fun w₁ w₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← integral_add (hint a v w₁) (hint a v w₂)]; congr 1; ext x; exact haddR a v w₁ w₂ x
      map_smul' := fun r w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← integral_const_mul]
        congr 1; ext x; exact hsmulR a r v w x }
  map_add' v₁ v₂ := by
    ext w; simp only [LinearMap.coe_mk, LinearMap.add_apply, AddHom.coe_mk,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← integral_add (hint a v₁ w) (hint a v₂ w)]; congr 1; ext x; exact haddL a v₁ v₂ w x
  map_smul' r v := by
    ext w; simp only [LinearMap.coe_mk, LinearMap.smul_apply, AddHom.coe_mk, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← integral_const_mul]
    congr 1; ext x; exact hsmulL a r v w x
/-- Volume contribution of the weighted SIPG bilinear form on `BrokenDGSpace hmesh p`. -/
def dgVolBilinear (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    BrokenDGSpace hmesh p →ₗ[ℝ] BrokenDGSpace hmesh p →ₗ[ℝ] ℝ :=
  sumIntegralBilinear mesh.attach (fun T ↦ T.1.closedInterior) volume
    (fun T v w x ↦ data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * (w.cellPoly T : Euc[d] → ℝ) x) +
      ⟪data.cellK T.1 (v.cellGrad T x), w.cellGrad T x⟫)
    (fun T v w ↦ integrableOn_closedInterior_continuous ((continuous_const.mul
      ((dg_poly_cont v T).mul (dg_poly_cont w T))).add (((data.cellK T.1).continuous.comp
      (dg_grad_cont v T)).inner (dg_grad_cont w T))))
    (fun T v₁ v₂ w x ↦ by simp [BrokenDGSpace.cellGrad_add, inner_add_left]; ring)
    (fun T v w₁ w₂ x ↦ by simp [BrokenDGSpace.cellGrad_add, inner_add_right]; ring)
    (fun T r v w x ↦ by simp [BrokenDGSpace.cellGrad_smul, real_inner_smul_left]; ring)
    (fun T r v w x ↦ by simp [BrokenDGSpace.cellGrad_smul, real_inner_smul_right]; ring)
/-- Interior facet consistency, symmetry, and penalty contribution to the dG bilinear form. -/
def dgIntBilinear (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (γ₀ : ℝ) (p : ℕ) :
    BrokenDGSpace hmesh p →ₗ[ℝ] BrokenDGSpace hmesh p →ₗ[ℝ] ℝ :=
  let avgK (F : {q // q ∈ orientedInteriorFacets hmesh}) (z : BrokenDGSpace hmesh p)
      (x : Euc[d]) : ℝ :=
    let hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
      ⟪data.cellK T1.1 (z.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫
      ⟪data.cellK T2.1 (z.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫
  let jmp (F : {q // q ∈ orientedInteriorFacets hmesh}) (z : BrokenDGSpace hmesh p)
      (x : Euc[d]) : ℝ :=
    let hF := orientedInteriorFacets_subset hmesh F.2
    (z.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
      (z.cellPoly ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ : Euc[d] → ℝ) x
  sumIntegralBilinear (orientedInteriorFacets hmesh).attach (fun F ↦ simplexFace F.1.1 F.1.2)
    μHE[d - 1]
    (fun F v w x ↦ - avgK F v x * jmp F w x - avgK F w x * jmp F v x +
      γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * jmp F v x * jmp F w x)
    (fun F v w ↦
      have ha : ∀ z, Continuous (avgK F z) := fun z ↦ (continuous_const.mul
        (((data.cellK _).continuous.comp (dg_grad_cont z _)).inner continuous_const)).add
        (continuous_const.mul (((data.cellK _).continuous.comp
          (dg_grad_cont z _)).inner continuous_const))
      have hj : ∀ z, Continuous (jmp F z) := fun z ↦ (dg_poly_cont z _).sub (dg_poly_cont z _)
      integrableOn_face_continuous ((((ha v).neg.mul (hj w)).sub ((ha w).mul (hj v))).add
        ((continuous_const.mul (hj v)).mul (hj w))))
    (fun F v₁ v₂ w x ↦ by
      simp only [avgK, jmp, Pi.add_apply, BrokenDGSpace.add_cellPoly, Submodule.coe_add,
        BrokenDGSpace.cellGrad_add, map_add, inner_add_left, weightedAvg_add]; ring)
    (fun F v w₁ w₂ x ↦ by
      simp only [avgK, jmp, Pi.add_apply, BrokenDGSpace.add_cellPoly, Submodule.coe_add,
        BrokenDGSpace.cellGrad_add, map_add, inner_add_left, weightedAvg_add]; ring)
    (fun F r v w x ↦ by simp only [avgK, jmp, BrokenDGSpace.smul_cellPoly, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul, BrokenDGSpace.cellGrad_smul, map_smul, real_inner_smul_left,
      weightedAvg_smul]; ring)
    (fun F r v w x ↦ by simp only [avgK, jmp, BrokenDGSpace.smul_cellPoly, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul, BrokenDGSpace.cellGrad_smul, map_smul, real_inner_smul_left,
      weightedAvg_smul]; ring)
/-- Dirichlet boundary consistency, symmetry, and penalty contribution to the dG form. -/
def dgDirBilinear (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) : BrokenDGSpace hmesh p →ₗ[ℝ] BrokenDGSpace hmesh p →ₗ[ℝ] ℝ :=
  let flux (F : {q // q ∈ Γ_D}) (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
    ⟪data.cellK T1.1 (z.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫
  let val (F : {q // q ∈ Γ_D}) (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
    (z.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ :
      Euc[d] → ℝ) x
  sumIntegralBilinear Γ_D.attach (fun F ↦ simplexFace F.1.1 F.1.2) μHE[d - 1]
    (fun F v w x ↦ - flux F v x * val F w x - flux F w x * val F v x +
      γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * val F v x * val F w x)
    (fun F v w ↦ integrableOn_face_continuous
      (((((data.cellK _).continuous.comp (dg_grad_cont v _)).inner continuous_const).neg.mul
        (dg_poly_cont w _)).sub ((((data.cellK _).continuous.comp
        (dg_grad_cont w _)).inner continuous_const).mul (dg_poly_cont v _)) |>.add
        ((continuous_const.mul (dg_poly_cont v _)).mul (dg_poly_cont w _))))
    (fun F v₁ v₂ w x ↦ by simp only [flux, val, Pi.add_apply, BrokenDGSpace.add_cellPoly,
      Submodule.coe_add, BrokenDGSpace.cellGrad_add, map_add, inner_add_left]; ring)
    (fun F v w₁ w₂ x ↦ by simp only [flux, val, Pi.add_apply, BrokenDGSpace.add_cellPoly,
      Submodule.coe_add, BrokenDGSpace.cellGrad_add, map_add, inner_add_left]; ring)
    (fun F r v w x ↦ by simp only [flux, val, BrokenDGSpace.smul_cellPoly, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul, BrokenDGSpace.cellGrad_smul, map_smul,
      real_inner_smul_left]; ring)
    (fun F r v w x ↦ by simp only [flux, val, BrokenDGSpace.smul_cellPoly, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul, BrokenDGSpace.cellGrad_smul, map_smul,
      real_inner_smul_left]; ring)
/-- Weighted symmetric interior-penalty dG bilinear form `a_h(u, v)`. -/
def dgBilinear (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) : BrokenDGSpace hmesh p →ₗ[ℝ] BrokenDGSpace hmesh p →ₗ[ℝ] ℝ :=
  dgVolBilinear data hmesh p + dgIntBilinear data hmesh γ₀ p + dgDirBilinear data hmesh hpart γ₀ p
theorem dgBilinear_def (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgBilinear data hmesh hpart γ₀ p v w = dgVolBilinear data hmesh p v w +
      dgIntBilinear data hmesh γ₀ p v w + dgDirBilinear data hmesh hpart γ₀ p v w := rfl
/-- Helper linear functional assembled by summing integrals over a finite index set. -/
def sumIntegralLinear {α : Type*} (s : Finset α) (S : α → Set Euc[d]) (μ : Measure Euc[d])
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (F : α → BrokenDGSpace hmesh p → Euc[d] → ℝ)
    (hint : ∀ a (v : BrokenDGSpace hmesh p), IntegrableOn (F a v) (S a) μ)
    (hadd : ∀ a (v₁ v₂ : BrokenDGSpace hmesh p) x, F a (v₁ + v₂) x = F a v₁ x + F a v₂ x)
    (hsmul : ∀ a (r : ℝ) (v : BrokenDGSpace hmesh p) x, F a (r • v) x = r * F a v x) :
    BrokenDGSpace hmesh p →ₗ[ℝ] ℝ where
  toFun v := ∑ a ∈ s, ∫ x in S a, F a v x ∂μ
  map_add' v₁ v₂ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← integral_add (hint a v₁) (hint a v₂)]; congr 1; ext x; exact hadd a v₁ v₂ x
  map_smul' r v := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← integral_const_mul]
    congr 1; ext x; exact hsmul a r v x
/-- Weighted SIPG discrete linear functional `l_h(v)`. -/
def dgLinearForm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) : BrokenDGSpace hmesh p →ₗ[ℝ] ℝ :=
  sumIntegralLinear mesh.attach (fun T ↦ T.1.closedInterior) volume
    (fun T v x ↦ data.f x * (v.cellPoly T : Euc[d] → ℝ) x)
    (fun T v ↦ by
      have hfT : MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
        rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
        exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
      exact hfT.integrable_mul (memLp_closedInterior_continuous (dg_poly_cont v T)))
    (fun T v₁ v₂ x ↦ by simp [mul_add])
    (fun T r v x ↦ by
      simp only [BrokenDGSpace.smul_cellPoly, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring) +
  sumIntegralLinear Γ_N.attach (fun F ↦ simplexFace F.1.1 F.1.2) μHE[d - 1]
    (fun F v x ↦ data.gN x * (v.cellPoly ⟨F.1.1,
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ : Euc[d] → ℝ) x)
    (fun F v ↦ (data.hgN F.1 F.2).integrable_mul (memLp_face_continuous (dg_poly_cont v _)))
    (fun F v₁ v₂ x ↦ by simp [mul_add])
    (fun F r v x ↦ by
      simp only [BrokenDGSpace.smul_cellPoly, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring) +
  sumIntegralLinear Γ_D.attach (fun F ↦ simplexFace F.1.1 F.1.2) μHE[d - 1]
    (fun F v x ↦
      let T1 : {S // S ∈ mesh} :=
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
      (- ⟪data.cellK T1.1 (v.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * (v.cellPoly T1 : Euc[d] → ℝ) x) *
        data.gD x)
    (fun F v ↦
      (memLp_face_continuous ((((data.cellK _).continuous.comp (dg_grad_cont v _)).inner
        continuous_const).neg.add (continuous_const.mul (dg_poly_cont v _)))).integrable_mul
        (data.hgD F.1 F.2))
    (fun F v₁ v₂ x ↦ by simp only [Pi.add_apply, BrokenDGSpace.add_cellPoly, Submodule.coe_add,
      BrokenDGSpace.cellGrad_add, map_add, inner_add_left]; ring)
    (fun F r v x ↦ by simp only [BrokenDGSpace.smul_cellPoly, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, BrokenDGSpace.cellGrad_smul, map_smul, real_inner_smul_left]; ring)
theorem dgLinearForm_def (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (v : BrokenDGSpace hmesh p) :
    dgLinearForm data hmesh hpart γ₀ p v =
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, data.f x * (v.cellPoly T : Euc[d] → ℝ) x) +
      (∑ F ∈ Γ_N.attach, ∫ x in simplexFace F.1.1 F.1.2, data.gN x * (v.cellPoly
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ : Euc[d] → ℝ) x
        ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2, (- ⟪data.cellK T1.1 (v.cellGrad T1 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ + γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          (v.cellPoly T1 : Euc[d] → ℝ) x) * data.gD x ∂μHE[d - 1]) := rfl
/-- Local dG energy norm squared `‖v‖_{dG,T}^2` on simplex `T`. -/
def dgCellEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1)))
    (T : {S // S ∈ mesh}) (v : BrokenH1Fun hmesh) : ℝ :=
  let pen (F : MeshSimplex[d] × Fin (d + 1)) : ℝ := (data.sigmaF hmesh F / faceDiam F) *
    ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1]
  cellEnergyNormSq data hmesh T v +
    (1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, pen F +
    ∑ F ∈ cellDirichletFacets Γ_D T.1, pen F
/-- Global dG energy norm squared `‖v‖_{dG}^2` on `BrokenH1Fun hmesh`. -/
def dgEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1)))
    (v : BrokenH1Fun hmesh) : ℝ :=
  let pen (F : MeshSimplex[d] × Fin (d + 1)) : ℝ := (data.sigmaF hmesh F / faceDiam F) *
    ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1]
  brokenEnergyNormSq data hmesh v +
    ∑ F ∈ orientedInteriorFacets hmesh, pen F + ∑ F ∈ Γ_D, pen F
/-- Global dG energy norm `‖v‖_{dG}` on `BrokenH1Fun hmesh`. -/
def dgEnergyNorm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1)))
    (v : BrokenH1Fun hmesh) : ℝ := Real.sqrt (dgEnergyNormSq data hmesh Γ_D v)
theorem sum_dgCellEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenH1Fun hmesh) :
    ∑ T ∈ mesh.attach, dgCellEnergyNormSq data hmesh Γ_D T v =
      dgEnergyNormSq data hmesh Γ_D v := by
  let pen (F : MeshSimplex[d] × Fin (d + 1)) : ℝ := (data.sigmaF hmesh F / faceDiam F) *
    ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1]
  simp only [dgCellEnergyNormSq, dgEnergyNormSq, Finset.sum_add_distrib]
  have h1 : ∑ T ∈ mesh.attach, cellEnergyNormSq data hmesh T v =
      brokenEnergyNormSq data hmesh v := by
    simp only [cellEnergyNormSq, brokenEnergyNormSq, brokenContBilinear, sq]
  have h2 : ∑ T ∈ mesh.attach, (1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
      pen F = ∑ F ∈ orientedInteriorFacets hmesh, pen F := by
    rw [Finset.sum_attach mesh fun T ↦
      (1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T, pen F]
    simp_rw [Finset.mul_sum]; exact sum_cellOrientedInteriorFacets hmesh _
  have h3 : ∑ T ∈ mesh.attach, ∑ F ∈ cellDirichletFacets Γ_D T.1, pen F =
      ∑ F ∈ Γ_D, pen F := by
    rw [Finset.sum_attach mesh fun T ↦ ∑ F ∈ cellDirichletFacets Γ_D T, pen F]
    exact sum_cellSubset_eq hpart.subset_dirichlet _
  rw [h1, h2, h3]
end Forms
end ProblemAndForms

/-! ### 5. Structure-Preserving Schemes and A Posteriori Error Estimators -/

section SchemesAndEstimators
variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
/-- Admissible bound-preserving discrete subset `X_h^{a,b}`. -/
def admissibleBoundSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b : ℝ) :
    Set (BrokenDGSpace hmesh p) :=
  {v | ∀ i : BrokenDGSpace.BrokenDGDoF mesh p, BrokenDGSpace.dofEval v i ∈ Set.Icc a b}
/-- Total discrete mass `∫_Ω v`. -/
def totalMass (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (v : BrokenDGSpace hmesh p) : ℝ :=
  ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (v.cellPoly T : Euc[d] → ℝ) x
theorem totalMass_eq_setIntegral (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (v : BrokenDGSpace hmesh p) : totalMass hmesh p v = ∫ x in Ω, v x := by
  have hint_cell : ∀ T : {S // S ∈ mesh},
      IntegrableOn (v : Euc[d] → ℝ) T.1.closedInterior volume := fun T ↦
    (integrableOn_closedInterior_continuous (T := T.1)
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (v.cellPoly T).2).1.continuous).congr_fun_ae (v.ae_eq_cellPoly T).symm
  have hint_dom : IntegrableOn (v : Euc[d] → ℝ) Ω volume := by
    rw [integrableOn_congr_set_ae hmesh.ae_eq_closure, ← hmesh.iUnion_closedInterior,
      integrableOn_finset_iUnion]
    exact fun T hT ↦ hint_cell ⟨T, hT⟩
  rw [hmesh.setIntegral_eq_sum_closedInterior hint_dom, ← Finset.sum_attach, totalMass]
  exact Finset.sum_congr rfl fun T _ ↦ integral_congr_ae (v.ae_eq_cellPoly T).symm
/-- Admissible bound-preserving and mass-conservative subset `X_h^{a,b,m}`. -/
def admissibleBoundMassSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b m : ℝ) :
    Set (BrokenDGSpace hmesh p) :=
  {v | v ∈ admissibleBoundSet hmesh p a b ∧ totalMass hmesh p v = m}
/-- Step 1 unconstrained weighted SIPG prediction solution `ū_h`. -/
def IsPredictionSol (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (ubar : BrokenDGSpace hmesh p) : Prop :=
  ∀ v : BrokenDGSpace hmesh p,
    dgBilinear data hmesh hpart γ₀ p ubar v = dgLinearForm data hmesh hpart γ₀ p v
/-- Step 2 dG energy-projection correction solution `u_h ∈ X_h`. -/
def IsDGEnergyCorrectionSol (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (X_h : Set (BrokenDGSpace hmesh p))
    (ubar u_h : BrokenDGSpace hmesh p) : Prop :=
  u_h ∈ X_h ∧ ∀ v ∈ X_h,
    dgBilinear data hmesh hpart γ₀ p (u_h - ubar) (u_h - ubar) ≤
      dgBilinear data hmesh hpart γ₀ p (v - ubar) (v - ubar)
/-- Step 2 `L^2`-projection correction solution `u_{L^2} ∈ X_h`. -/
def IsL2CorrectionSol (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (X_h : Set (BrokenDGSpace hmesh p)) (ubar u_l2 : BrokenDGSpace hmesh p) : Prop :=
  u_l2 ∈ X_h ∧ ∀ v ∈ X_h, ‖u_l2 - ubar‖ ^ 2 ≤ ‖v - ubar‖ ^ 2
/-- Euclidean diameter `h_T` of simplex `T`. -/
def cellDiam (T : MeshSimplex[d]) : ℝ := Metric.diam T.closedInterior
/-- Residual weight `α_{1,T} = min(h_T / √k_{min,T}, 1 / √μ)`. -/
def alpha1Cell (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) : ℝ :=
  min (cellDiam T / Real.sqrt (data.kMinCell T)) (1 / Real.sqrt data.μ)
/-- Jump penalty weight `α_{2,T}^2 = (k_{max,T} + μ h_T^2) / k_{min,T}`. -/
def alpha2CellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) : ℝ :=
  (data.kMaxCell T + data.μ * cellDiam T ^ 2) / data.kMinCell T
/-- Normal-flux weight `α_{3,T}`. -/
def alpha3Cell (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) : ℝ :=
  min (Real.sqrt (cellDiam T / data.kMinCell T))
    (1 / Real.sqrt (Real.sqrt (data.μ * data.kMinCell T)))
/-- Weighted trace jump constant `α_{4,T}^2 = (k_{max,T} / h_T) α_{3,T}^2`. -/
def alpha4CellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) : ℝ :=
  (data.kMaxCell T / cellDiam T) * alpha3Cell data T ^ 2
/-- Cellwise integral mean value `|T|^{-1} ∫_T g`. -/
def cellMeanValue (T : MeshSimplex[d]) (g : Euc[d] → ℝ) : ℝ :=
  (volume.real T.closedInterior)⁻¹ * ∫ x in T.closedInterior, g x
/-- Broken `L^2(Ω)` orthogonal projection `Π_h^p g` into `BrokenDGSpace hmesh p`. -/
def cellL2Proj (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) {g : Euc[d] → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) : BrokenDGSpace hmesh p where
  cellPoly T :=
    have hgT : MemLp g 2 (volume.restrict T.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
      exact hg.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
    l2RieszRepLM volume p (isCompact_closedInterior T.1) (nonempty_interior_closedInterior T.1)
      { toFun := fun q ↦ ∫ x in T.1.closedInterior, g x * (q : Euc[d] → ℝ) x
        map_add' := fun q₁ q₂ ↦ by
          have hi : ∀ q : Module.polyFunSubmodule Euc[d] p,
              Integrable (fun x ↦ g x * (q : Euc[d] → ℝ) x) (volume.restrict T.1.closedInterior) :=
            fun q ↦ hgT.integrable_mul (memLp_closedInterior_continuous (T := T.1)
              (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q.2).1.continuous)
          rw [← integral_add (hi q₁) (hi q₂)]; congr 1; ext x; simp [mul_add]
        map_smul' := fun r q ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]; congr 1; ext x
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring }
theorem setIntegral_cellL2Proj_mul (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    {g : Euc[d] → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) (T : {S // S ∈ mesh})
    (q : Module.polyFunSubmodule Euc[d] p) :
    ∫ x in T.1.closedInterior, ((cellL2Proj hmesh p hg).cellPoly T : Euc[d] → ℝ) x *
        (q : Euc[d] → ℝ) x = ∫ x in T.1.closedInterior, g x * (q : Euc[d] → ℝ) x :=
  setIntegral_l2RieszRepLM_mul volume p (isCompact_closedInterior T.1)
    (nonempty_interior_closedInterior T.1) _ q
/-- Cellwise PDE residual `f + div(K ∇v) - μ v`. -/
def cellResidual (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) (x : Euc[d]) : ℝ :=
  data.f x + BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x -
    data.μ * (v.cellPoly T : Euc[d] → ℝ) x
/-- Element residual indicator `η_{R,T}^2`. -/
def etaRCellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) : ℝ :=
  alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior,
    (cellResidual data v T x - cellMeanValue T.1 (cellResidual data v T)) ^ 2
/-- Interior normal-flux jump indicator `η_{J,T}^2`. -/
def etaJCellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) : ℝ :=
  (alpha3Cell data T.1 ^ 2 / 2) * ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
    let hF := orientedInteriorFacets_subset hmesh
      (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
    ∫ x in simplexFace F.1.1 F.1.2,
      ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ x) -
        data.cellK (hmesh.interiorPartner F.1).1 (v.cellGrad ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ x),
        simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]
/-- Neumann boundary flux residual indicator `η_{N,T}^2`. -/
def etaNCellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) : ℝ :=
  alpha3Cell data T.1 ^ 2 * ∑ F ∈ (cellNeumannFacets Γ_N T.1).attach,
    let hF := hpart.subset_neumann (Iff.mp mem_cellNeumannFacets_iff F.2).1
    ∫ x in simplexFace F.1.1 F.1.2, (data.gN x - ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1,
      (mem_boundaryMeshFacets_iff.mp hF).1⟩ x), simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]
/-- Interior jump indicator `η_{I,T}^2`. -/
def etaiCellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) : ℝ :=
  ((alpha2CellSq data T.1 + alpha4CellSq data T.1) / 2) *
    ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
      let hF := orientedInteriorFacets_subset hmesh
        (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
      (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
        ((v.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
          (v.cellPoly ⟨(hmesh.interiorPartner F.1).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ :
            Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1]
/-- Dirichlet boundary jump indicator `η_{D,T}^2`. -/
def etaDCellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) : ℝ :=
  (alpha2CellSq data T.1 + alpha4CellSq data T.1) * ∑ F ∈ (cellDirichletFacets Γ_D T.1).attach,
    let hF := hpart.subset_dirichlet (Iff.mp mem_cellDirichletFacets_iff F.2).1
    (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
      ((v.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
        data.gD x) ^ 2 ∂μHE[d - 1]
/-- Cellwise Step-1 prediction error indicator `η_{0,T}^2`. -/
def eta0CellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (ubar : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) : ℝ :=
  etaRCellSq data hmesh p ubar T + etaJCellSq data hmesh p ubar T +
    etaNCellSq data hmesh hpart p ubar T +
    data.chiK hmesh * (etaiCellSq data hmesh p ubar T + etaDCellSq data hmesh hpart p ubar T)
/-- Global Step-1 prediction error indicator `η_0^2`. -/
def eta0Sq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ)
    (ubar : BrokenDGSpace hmesh p) : ℝ := ∑ T ∈ mesh.attach, eta0CellSq data hmesh hpart p ubar T
/-- Cellwise Step-2 dG-correction error indicator `η_{dG,T}^2`. -/
def etaDGCellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (p : ℕ) (ubar u_h : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) : ℝ :=
  eta0CellSq data hmesh hpart p ubar T +
    dgCellEnergyNormSq data hmesh Γ_D T (brokenDGToBrokenH1 hmesh p (u_h - ubar))
/-- Global Step-2 dG-correction error indicator `η_{dG}^2`. -/
def etaDGSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ)
    (ubar u_h : BrokenDGSpace hmesh p) : ℝ :=
  ∑ T ∈ mesh.attach, etaDGCellSq data hmesh hpart p ubar u_h T
theorem etaDGSq_eq_eta0Sq_add (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (p : ℕ) (ubar u_h : BrokenDGSpace hmesh p) :
    etaDGSq data hmesh hpart p ubar u_h = eta0Sq data hmesh hpart p ubar +
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (u_h - ubar)) := by
  simp only [etaDGSq, etaDGCellSq, Finset.sum_add_distrib, eta0Sq]
  congr 1; exact sum_dgCellEnergyNormSq data hmesh hpart _
/-- Cellwise Step-2 `L^2`-correction error indicator `η_{L^2,T}^2`. -/
def etaL2CellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (p : ℕ) (ubar u_l2 : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) : ℝ :=
  etaDGCellSq data hmesh hpart p ubar u_l2 T
/-- Global Step-2 `L^2`-correction error indicator `η_{L^2}^2`. -/
def etaL2Sq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ)
    (ubar u_l2 : BrokenDGSpace hmesh p) : ℝ := etaDGSq data hmesh hpart p ubar u_l2
/-- Cellwise source data oscillation `osc_T(f)^2`. -/
def dataOscCellSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (T : {S // S ∈ mesh}) : ℝ :=
  alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior,
    (data.f x - ((cellL2Proj hmesh p data.hf).cellPoly T : Euc[d] → ℝ) x) ^ 2
/-- Global source data oscillation `osc(f)^2`. -/
def dataOscSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) : ℝ := ∑ T ∈ mesh.attach, dataOscCellSq data hmesh p T
end SchemesAndEstimators
end Papers.arxiv_2611_13588
end
