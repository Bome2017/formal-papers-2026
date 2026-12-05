module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Non-Conformal 3D Interface Geometry and Multi-Subdomain Junction Obstructions

Formalization under standard Lean axioms of the geometric and combinatorial obstructions underlying
Section IV of Chien V. Le and Kristof Cools, *Suppressing
Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE, Müller, and Multitrace
Müller Integral Equations* (`arXiv:2608.08314v1`):

1. **Non-conformal 3D embedded triangular meshes**: two closed triangulated surfaces in `ℝ³`
   (`octahedronEmbedded` and `tetrahedronEmbedded`) can share a non-degenerate two-dimensional
   interface triangle while failing mutual vertex conformity (hanging vertices on the interface).
2. **Multi-subdomain junction obstruction for single-trace BC dual-cell spaces**: for a subdomain
   adjacency graph `G : SimpleGraph ι`, the single-trace opposite-normal BC dual-cell divergence
   space collapses to `⊥` whenever `G` is connected and contains an odd cycle (in characteristic
   `≠ 2`), in sharp contrast with the single-trace RWG interface space and with the 2-subdomain
   non-junction case (`G = ⊤ : SimpleGraph (Fin 2)`).

## Main declarations

* `EmbeddedTriangularMesh`, `EmbeddedTriangularMesh.faceTriangle`,
  `EmbeddedTriangularMesh.surface`, `AreMutuallyConformalOnInterface`.
* `tetrahedronMesh`, `tetrahedronMesh_isTriangulated`, `card_edges_tetrahedronMesh`,
  `octahedronEmbedded`, `tetrahedronEmbedded`,
  `shared_interface_octahedron_tetrahedron_contains_triangle`,
  `not_areMutuallyConformalOnInterface_octahedron_tetrahedron`.
* `singleTraceBCDualCellSpace`, `singleTraceRwgInterfaceSpace`,
  `singleTraceBCDualCellSpace_apply_eq_zero_of_odd_cycle`,
  `singleTraceBCDualCellSpace_eq_bot_of_connected_odd_cycle`,
  `finrank_singleTraceRwgInterfaceSpace_pos`,
  `finrank_singleTraceBCDualCellSpace_fin2`, `finrank_singleTraceRwgInterfaceSpace_fin2`,
  `singleTrace_bc_twoSubdomain_dual_equiv`, `singleTraceBCDualCellSpace_fin3_eq_bot`,
  `finrank_singleTraceRwgInterfaceSpace_fin3`, `singleTrace_rwg_threeSubdomain_dual_equiv`.
-/

public section

namespace Papers.arxiv_2608_08314

open BoundaryElement (ClosedOrientableSurfaceMesh octahedronMesh)
open MeasureTheory (Euclid3)

/-! ### Section 1: 3D Embedded Triangular Meshes & Interface Non-Conformity -/

universe uV uE uF uV' uE' uF'

/-- A closed orientable combinatorial surface mesh geometrically embedded in `ℝ³` as a union of
triangular faces with distinct vertex positions and distinct vertices per triangle. -/
structure EmbeddedTriangularMesh : Type (max (uV + 1) (uE + 1) (uF + 1)) where
  /-- Underlying closed orientable combinatorial surface mesh. -/
  mesh : ClosedOrientableSurfaceMesh.{uV, uE, uF}
  /-- Three-dimensional Euclidean coordinates of each mesh vertex. -/
  pos : mesh.V → Euclid3
  /-- Distinct combinatorial vertices map to distinct points in `ℝ³`. -/
  pos_injective : Function.Injective pos
  /-- Ordered triple of vertices spanning each triangular face. -/
  faceVerts : mesh.F → Fin 3 → mesh.V
  /-- Each face has three distinct vertices. -/
  faceVerts_injective : ∀ f, Function.Injective (faceVerts f)

namespace EmbeddedTriangularMesh

/-- The closed geometric triangle in `ℝ³` spanned by the three vertices of face `f`. -/
def faceTriangle (M : EmbeddedTriangularMesh.{uV, uE, uF}) (f : M.mesh.F) : Set Euclid3 :=
  convexHull ℝ (Set.range (M.pos ∘ M.faceVerts f))

/-- The embedded polyhedral surface in `ℝ³` obtained as the union of all face triangles. -/
def surface (M : EmbeddedTriangularMesh.{uV, uE, uF}) : Set Euclid3 :=
  ⋃ f : M.mesh.F, M.faceTriangle f

/-- Every face triangle is a subset of the embedded surface. -/
theorem faceTriangle_subset_surface (M : EmbeddedTriangularMesh.{uV, uE, uF}) (f : M.mesh.F) :
    M.faceTriangle f ⊆ M.surface :=
  Set.subset_iUnion M.faceTriangle f

end EmbeddedTriangularMesh

/-- Two embedded triangular meshes are *mutually conformal on their shared interface*
`M₁.surface ∩ M₂.surface` if neither mesh has a hanging vertex on the shared interface: every
vertex of either mesh lying in `M₁.surface ∩ M₂.surface` coincides with a vertex of the other
mesh. -/
def AreMutuallyConformalOnInterface
    (M₁ : EmbeddedTriangularMesh.{uV, uE, uF})
    (M₂ : EmbeddedTriangularMesh.{uV', uE', uF'}) : Prop :=
  (∀ v₁ : M₁.mesh.V, M₁.pos v₁ ∈ M₁.surface ∩ M₂.surface →
    ∃ v₂ : M₂.mesh.V, M₂.pos v₂ = M₁.pos v₁) ∧
  (∀ v₂ : M₂.mesh.V, M₂.pos v₂ ∈ M₁.surface ∩ M₂.surface →
    ∃ v₁ : M₁.mesh.V, M₁.pos v₁ = M₂.pos v₂)

/-- The concrete coherently oriented tetrahedron surface mesh with `4` vertices (`Fin 4`), `6`
edges (`Fin 6`), and `4` faces (`Fin 4`). -/
@[expose] def tetrahedronMesh : ClosedOrientableSurfaceMesh.{0, 0, 0} where
  V := Fin 4
  E := Fin 6
  F := Fin 4
  vPlus := ![1, 2, 3, 2, 3, 3]
  vMinus := ![0, 0, 0, 1, 1, 2]
  vPlus_ne_vMinus := by decide
  tPlus := ![2, 3, 1, 0, 2, 0]
  tMinus := ![3, 1, 2, 3, 0, 1]
  tPlus_ne_tMinus := by decide
  boundary_sq_zero := fun f v ↦ by
    simp only [← Int.cast_one (R := ℝ), ← Int.cast_neg (R := ℝ), ← Int.cast_zero (R := ℝ),
      ← apply_ite (Int.cast (R := ℝ)), ← Int.cast_mul, ← Int.cast_sum]
    refine congrArg (Int.cast (R := ℝ)) ?_
    fin_cases f <;> fin_cases v <;> decide
  primal_connected := fun u v ↦ by
    have hto : ∀ a : Fin 4,
        Relation.ReflTransGen
          (fun x y ↦ ∃ e : Fin 6,
            (![1, 2, 3, 2, 3, 3] e = x ∧ ![0, 0, 0, 1, 1, 2] e = y) ∨
              (![1, 2, 3, 2, 3, 3] e = y ∧ ![0, 0, 0, 1, 1, 2] e = x)) a 0 := by
      intro a
      fin_cases a
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    have : Std.Symm (fun x y : Fin 4 ↦ ∃ e : Fin 6,
        (![1, 2, 3, 2, 3, 3] e = x ∧ ![0, 0, 0, 1, 1, 2] e = y) ∨
          (![1, 2, 3, 2, 3, 3] e = y ∧ ![0, 0, 0, 1, 1, 2] e = x)) :=
      ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩
    exact (hto u).trans (symm (hto v))
  dual_connected := fun f g ↦ by
    let tp : Fin 6 → Fin 4 := ![2, 3, 1, 0, 2, 0]
    let tm : Fin 6 → Fin 4 := ![3, 1, 2, 3, 0, 1]
    have hto : ∀ a : Fin 4,
        Relation.ReflTransGen
          (fun x y ↦ ∃ e : Fin 6, (tp e = x ∧ tm e = y) ∨ (tp e = y ∧ tm e = x)) a 0 := by
      intro a
      fin_cases a
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨5, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨4, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    have : Std.Symm (fun x y ↦ ∃ e : Fin 6, (tp e = x ∧ tm e = y) ∨ (tp e = y ∧ tm e = x)) :=
      ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩
    exact (hto f).trans (symm (hto g))

/-- The tetrahedron mesh has `6` edges. -/
theorem card_edges_tetrahedronMesh : Fintype.card tetrahedronMesh.E = 6 := by
  decide

/-- The tetrahedron mesh is triangulated (`3 * |F| = 2 * |E|`). -/
theorem tetrahedronMesh_isTriangulated : tetrahedronMesh.IsTriangulated := by
  rw [ClosedOrientableSurfaceMesh.isTriangulated_iff, card_edges_tetrahedronMesh]
  decide

private noncomputable def octaVEquiv : octahedronMesh.V ≃ Fin 6 :=
  Fintype.equivFinOfCardEq BoundaryElement.card_vertices_octahedronMesh

private noncomputable def octaFEquiv : octahedronMesh.F ≃ Fin 8 :=
  Fintype.equivFinOfCardEq BoundaryElement.card_faces_octahedronMesh

private def octaPosFin : Fin 6 → Euclid3
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 0, 1]
  | ⟨3, _⟩ => WithLp.toLp 2 ![-1, 0, 0]
  | ⟨4, _⟩ => WithLp.toLp 2 ![0, -1, 0]
  | ⟨5, _⟩ => WithLp.toLp 2 ![0, 0, -1]

private theorem octaPosFin_injective : Function.Injective octaPosFin := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (have h := congrArg (fun x : Euclid3 ↦ x 0) hij; norm_num [octaPosFin] at h; done)
    | (have h := congrArg (fun x : Euclid3 ↦ x 1) hij; norm_num [octaPosFin] at h; done)
    | (have h := congrArg (fun x : Euclid3 ↦ x 2) hij; norm_num [octaPosFin] at h)

private def octaFaceVertsFin : Fin 8 → Fin 3 → Fin 6
  | ⟨0, _⟩ => ![0, 1, 2]
  | ⟨1, _⟩ => ![3, 1, 2]
  | ⟨2, _⟩ => ![0, 4, 2]
  | ⟨3, _⟩ => ![3, 4, 2]
  | ⟨4, _⟩ => ![0, 1, 5]
  | ⟨5, _⟩ => ![3, 1, 5]
  | ⟨6, _⟩ => ![0, 4, 5]
  | ⟨7, _⟩ => ![3, 4, 5]

private theorem octaFaceVertsFin_injective (f : Fin 8) :
    Function.Injective (octaFaceVertsFin f) := by
  intro i j hij
  fin_cases f <;> fin_cases i <;> fin_cases j <;> simp_all [octaFaceVertsFin]

/-- The standard unit octahedron in `ℝ³` embedded on `BoundaryElement.octahedronMesh` with
vertices `±e₀, ±e₁, ±e₂`, so that one face is the positive-octant triangle
`Δ = convexHull ℝ {e₀, e₁, e₂}` in the plane `x + y + z = 1`. -/
noncomputable def octahedronEmbedded : EmbeddedTriangularMesh.{0, 0, 0} where
  mesh := octahedronMesh
  pos := fun v ↦ octaPosFin (octaVEquiv v)
  pos_injective := octaPosFin_injective.comp octaVEquiv.injective
  faceVerts := fun f i ↦ octaVEquiv.symm (octaFaceVertsFin (octaFEquiv f) i)
  faceVerts_injective := fun f ↦
    octaVEquiv.symm.injective.comp (octaFaceVertsFin_injective (octaFEquiv f))

/-- The underlying combinatorial mesh of `octahedronEmbedded` is `octahedronMesh`. -/
theorem octahedronEmbedded_mesh : octahedronEmbedded.mesh = octahedronMesh := by
  rfl

/-- The embedded tetrahedron on `tetrahedronMesh` whose base vertices
`q₀ = (0, 1/2, 1/2)`, `q₁ = (1/2, 0, 1/2)`, `q₂ = (1/2, 1/2, 0)` are the edge midpoints of the
octahedron face `Δ = convexHull ℝ {e₀, e₁, e₂}` and whose apex is `q₃ = (1, 1, 1)`. -/
@[expose] noncomputable def tetrahedronEmbedded : EmbeddedTriangularMesh.{0, 0, 0} where
  mesh := tetrahedronMesh
  pos := fun v : Fin 4 ↦
    match v with
    | ⟨0, _⟩ => WithLp.toLp 2 ![0, (1 : ℝ) / 2, (1 : ℝ) / 2]
    | ⟨1, _⟩ => WithLp.toLp 2 ![(1 : ℝ) / 2, 0, (1 : ℝ) / 2]
    | ⟨2, _⟩ => WithLp.toLp 2 ![(1 : ℝ) / 2, (1 : ℝ) / 2, 0]
    | ⟨3, _⟩ => WithLp.toLp 2 ![1, 1, 1]
  pos_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (have h := congrArg (fun x : Euclid3 ↦ x 0) hij; norm_num at h; done)
      | (have h := congrArg (fun x : Euclid3 ↦ x 1) hij; norm_num at h)
  faceVerts := fun f : Fin 4 ↦
    match f with
    | ⟨0, _⟩ => (![1, 2, 3] : Fin 3 → Fin 4)
    | ⟨1, _⟩ => (![0, 2, 3] : Fin 3 → Fin 4)
    | ⟨2, _⟩ => (![0, 1, 3] : Fin 3 → Fin 4)
    | ⟨3, _⟩ => (![0, 1, 2] : Fin 3 → Fin 4)
  faceVerts_injective := by
    intro f i j hij
    fin_cases f <;> fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by decide)

/-- The underlying combinatorial mesh of `tetrahedronEmbedded` is `tetrahedronMesh`. -/
theorem tetrahedronEmbedded_mesh : tetrahedronEmbedded.mesh = tetrahedronMesh := by
  rfl

private theorem octahedronEmbedded_pos_face0_range :
    Set.range (octahedronEmbedded.pos ∘ octahedronEmbedded.faceVerts (octaFEquiv.symm 0)) =
      {octaPosFin 0, octaPosFin 1, octaPosFin 2} := by
  ext x
  simp only [Set.mem_range, Function.comp_apply, octahedronEmbedded, Equiv.apply_symm_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [octaFaceVertsFin]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem tetrahedronEmbedded_pos_face3_range :
    Set.range (tetrahedronEmbedded.pos ∘ tetrahedronEmbedded.faceVerts (3 : Fin 4)) =
      {tetrahedronEmbedded.pos (0 : Fin 4), tetrahedronEmbedded.pos (1 : Fin 4),
        tetrahedronEmbedded.pos (2 : Fin 4)} := by
  ext x
  simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [tetrahedronEmbedded]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem tetrahedronEmbedded_base_mem_octaFace0 (i : Fin 3) :
    tetrahedronEmbedded.pos i.castSucc ∈
      convexHull ℝ {octaPosFin 0, octaPosFin 1, octaPosFin 2} := by
  have hmem : ∀ a b : Euclid3, a ∈ ({octaPosFin 0, octaPosFin 1, octaPosFin 2} : Set Euclid3) →
      b ∈ ({octaPosFin 0, octaPosFin 1, octaPosFin 2} : Set Euclid3) →
      ((1 : ℝ) / 2) • a + ((1 : ℝ) / 2) • b ∈
        convexHull ℝ {octaPosFin 0, octaPosFin 1, octaPosFin 2} := fun a b ha hb ↦
    convex_convexHull ℝ _ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (by norm_num) (by norm_num) (by norm_num)
  fin_cases i
  · convert hmem (octaPosFin 1) (octaPosFin 2) (by simp) (by simp) using 1
    ext k; fin_cases k <;> simp [tetrahedronEmbedded, octaPosFin]
  · convert hmem (octaPosFin 0) (octaPosFin 2) (by simp) (by simp) using 1
    ext k; fin_cases k <;> simp [tetrahedronEmbedded, octaPosFin]
  · convert hmem (octaPosFin 0) (octaPosFin 1) (by simp) (by simp) using 1
    ext k; fin_cases k <;> simp [tetrahedronEmbedded, octaPosFin]

/-- The shared interface between `octahedronEmbedded` and `tetrahedronEmbedded` contains the
non-degenerate 2D base triangle `convexHull ℝ {q₀, q₁, q₂}` (whose three vertices are affinely
independent in `ℝ³`). -/
theorem shared_interface_octahedron_tetrahedron_contains_triangle :
    convexHull ℝ
        {tetrahedronEmbedded.pos (0 : Fin 4), tetrahedronEmbedded.pos (1 : Fin 4),
          tetrahedronEmbedded.pos (2 : Fin 4)} ⊆
      octahedronEmbedded.surface ∩ tetrahedronEmbedded.surface ∧
    AffineIndependent ℝ (fun i : Fin 3 ↦ tetrahedronEmbedded.pos i.castSucc) := by
  constructor
  · intro x hx
    refine ⟨?_, ?_⟩
    · have hsub : convexHull ℝ
          {tetrahedronEmbedded.pos (0 : Fin 4), tetrahedronEmbedded.pos (1 : Fin 4),
            tetrahedronEmbedded.pos (2 : Fin 4)} ⊆
          convexHull ℝ {octaPosFin 0, octaPosFin 1, octaPosFin 2} := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro y hy
        rcases hy with rfl | rfl | rfl
        · exact tetrahedronEmbedded_base_mem_octaFace0 0
        · exact tetrahedronEmbedded_base_mem_octaFace0 1
        · exact tetrahedronEmbedded_base_mem_octaFace0 2
      have hface : x ∈ octahedronEmbedded.faceTriangle (octaFEquiv.symm 0) := by
        unfold EmbeddedTriangularMesh.faceTriangle
        rw [octahedronEmbedded_pos_face0_range]
        exact hsub hx
      exact octahedronEmbedded.faceTriangle_subset_surface (octaFEquiv.symm 0) hface
    · have hface : x ∈ tetrahedronEmbedded.faceTriangle (3 : Fin 4) := by
        unfold EmbeddedTriangularMesh.faceTriangle
        rw [tetrahedronEmbedded_pos_face3_range]
        exact hx
      exact tetrahedronEmbedded.faceTriangle_subset_surface (3 : Fin 4) hface
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : ∑ k : {x : Fin 3 // x ≠ 0},
        g k • (tetrahedronEmbedded.pos k.1.castSucc -ᵥ tetrahedronEmbedded.pos (0 : Fin 4)) = 0 :=
      hg
    have h1 := congrArg (fun x : Euclid3 ↦ x 1) hsum
    have h2 := congrArg (fun x : Euclid3 ↦ x 2) hsum
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨x, hx⟩
      fin_cases x <;> simp at hx ⊢
    rw [huniv] at h1 h2
    have h1' : g ⟨1, by decide⟩ = 0 := by
      simpa [tetrahedronEmbedded, vsub_eq_sub] using h1
    have h2' : g ⟨2, by decide⟩ = 0 := by
      simpa [tetrahedronEmbedded, vsub_eq_sub] using h2
    rcases i with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1'
    · exact h2'

private theorem norm_sq_octahedronEmbedded_pos (v : octahedronEmbedded.mesh.V) :
    ‖octahedronEmbedded.pos v‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ j : Fin 3, ‖octaPosFin (octaVEquiv v) j‖ ^ 2 = 1
  generalize octaVEquiv v = k
  fin_cases k <;> simp [octaPosFin, Fin.sum_univ_three]

private theorem norm_sq_tetrahedronEmbedded_pos_zero :
    ‖tetrahedronEmbedded.pos (0 : Fin 4)‖ ^ 2 = (1 : ℝ) / 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [tetrahedronEmbedded, Fin.sum_univ_three]
  norm_num

/-- The embedded octahedron and tetrahedron fail mutual vertex conformity on their shared 2D
interface: the vertex `q₀ = (0, 1/2, 1/2)` of `tetrahedronEmbedded` lies on the shared interface
yet cannot be a vertex of `octahedronEmbedded` since `‖q₀‖² = 1/2 ≠ 1 = ‖v‖²`. -/
theorem not_areMutuallyConformalOnInterface_octahedron_tetrahedron :
    ¬ AreMutuallyConformalOnInterface octahedronEmbedded tetrahedronEmbedded := by
  intro hconf
  have hmem : tetrahedronEmbedded.pos (0 : Fin 4) ∈
      octahedronEmbedded.surface ∩ tetrahedronEmbedded.surface :=
    shared_interface_octahedron_tetrahedron_contains_triangle.1
      (subset_convexHull ℝ _ (by simp))
  obtain ⟨v₁, hv₁⟩ := hconf.2 (0 : Fin 4) hmem
  have hnorm : ‖octahedronEmbedded.pos v₁‖ ^ 2 = ‖tetrahedronEmbedded.pos (0 : Fin 4)‖ ^ 2 := by
    rw [hv₁]
  rw [norm_sq_octahedronEmbedded_pos v₁, norm_sq_tetrahedronEmbedded_pos_zero] at hnorm
  norm_num at hnorm

/-! ### Section 2: `SimpleGraph` Multi-Subdomain Junction Space Obstruction -/

/-- The *single-trace Buffa–Christiansen (BC) dual-cell divergence space* on a subdomain adjacency
graph `G : SimpleGraph ι`: piecewise-constant dual-cell divergences `d : ι → K` satisfying the
opposite-normal single-trace transmission condition `d j + d k = 0` across every shared interface
`G.Adj j k`. -/
def singleTraceBCDualCellSpace (K : Type*) [Field K] {ι : Type*} (G : SimpleGraph ι) :
    Submodule K (ι → K) where
  carrier := { d : ι → K | ∀ j k, G.Adj j k → d j + d k = 0 }
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' := fun ha hb j k hjk ↦ by
    simp only [Pi.add_apply]
    linear_combination ha j k hjk + hb j k hjk
  smul_mem' := fun c _ ha j k hjk ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * ha j k hjk

/-- The *single-trace RWG interface panel-divergence space* on a subdomain adjacency graph
`G : SimpleGraph ι`: oriented interface divergences `r : ι × ι → K` supported on adjacent pairs
and anti-symmetric across opposite outward normals (`r (j, k) + r (k, j) = 0`). -/
def singleTraceRwgInterfaceSpace (K : Type*) [Field K] {ι : Type*} (G : SimpleGraph ι) :
    Submodule K (ι × ι → K) where
  carrier := { r : ι × ι → K |
    (∀ j k, ¬ G.Adj j k → r (j, k) = 0) ∧ (∀ j k, G.Adj j k → r (j, k) + r (k, j) = 0) }
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  add_mem' := fun ha hb ↦
    ⟨fun j k hjk ↦ by simp [ha.1 j k hjk, hb.1 j k hjk],
     fun j k hjk ↦ by
       simp only [Pi.add_apply]
       linear_combination ha.2 j k hjk + hb.2 j k hjk⟩
  smul_mem' := fun c _ ha ↦
    ⟨fun j k hjk ↦ by simp [ha.1 j k hjk],
     fun j k hjk ↦ by
       simp only [Pi.smul_apply, smul_eq_mul]
       linear_combination c * ha.2 j k hjk⟩

section JunctionSpace

variable {K : Type*} [Field K] {ι : Type*}

/-- Membership characterization for `singleTraceBCDualCellSpace`. -/
theorem mem_singleTraceBCDualCellSpace_iff {G : SimpleGraph ι} {d : ι → K} :
    d ∈ singleTraceBCDualCellSpace K G ↔ ∀ j k, G.Adj j k → d j + d k = 0 :=
  Iff.rfl

/-- Membership characterization for `singleTraceRwgInterfaceSpace`. -/
theorem mem_singleTraceRwgInterfaceSpace_iff {G : SimpleGraph ι} {r : ι × ι → K} :
    r ∈ singleTraceRwgInterfaceSpace K G ↔
      (∀ j k, ¬ G.Adj j k → r (j, k) = 0) ∧ (∀ j k, G.Adj j k → r (j, k) + r (k, j) = 0) :=
  Iff.rfl

private theorem singleTraceBCDualCellSpace_walk {G : SimpleGraph ι} {u v : ι}
    (w : G.Walk u v) {d : ι → K} (hd : d ∈ singleTraceBCDualCellSpace K G) :
    d v = (-1 : K) ^ w.length * d u := by
  induction w with
  | nil => simp
  | @cons a b c hab w' ih =>
    have hstep : d b = -d a := eq_neg_of_add_eq_zero_right (hd a b hab)
    rw [ih, hstep, SimpleGraph.Walk.length_cons, pow_succ]
    ring

/-- Along any odd-length closed walk in `G`, every element of the single-trace BC dual-cell space
vanishes at the base vertex when `2 ≠ 0` in `K`. -/
theorem singleTraceBCDualCellSpace_apply_eq_zero_of_odd_cycle {G : SimpleGraph ι} {u : ι}
    {d : ι → K} (hd : d ∈ singleTraceBCDualCellSpace K G)
    (w : G.Walk u u) (hw : Odd w.length) (h2 : (2 : K) ≠ 0) :
    d u = 0 := by
  have hwalk := singleTraceBCDualCellSpace_walk w hd
  rw [hw.neg_one_pow] at hwalk
  have hmul : (2 : K) * d u = 0 := by
    linear_combination hwalk
  exact (mul_eq_zero.mp hmul).resolve_left h2

/-- **Odd-cycle junction collapse**: if the subdomain adjacency graph `G` is connected and contains
an odd cycle, then the single-trace BC dual-cell space collapses to `⊥` whenever `2 ≠ 0` in `K`. -/
theorem singleTraceBCDualCellSpace_eq_bot_of_connected_odd_cycle {G : SimpleGraph ι}
    (hconn : G.Connected) (hodd : ∃ u : ι, ∃ w : G.Walk u u, Odd w.length)
    (h2 : (2 : K) ≠ 0) :
    singleTraceBCDualCellSpace K G = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro d hd
  obtain ⟨u, w, hw⟩ := hodd
  have hdu : d u = 0 := singleTraceBCDualCellSpace_apply_eq_zero_of_odd_cycle hd w hw h2
  ext v
  obtain ⟨w'⟩ := hconn u v
  rw [singleTraceBCDualCellSpace_walk w' hd, hdu, mul_zero, Pi.zero_apply]

/-- As an immediate corollary of `singleTraceBCDualCellSpace_eq_bot_of_connected_odd_cycle`, the
single-trace BC dual-cell space has dimension `0` on any connected graph with an odd cycle. -/
theorem finrank_singleTraceBCDualCellSpace_eq_zero_of_connected_odd_cycle {G : SimpleGraph ι}
    (hconn : G.Connected) (hodd : ∃ u : ι, ∃ w : G.Walk u u, Odd w.length)
    (h2 : (2 : K) ≠ 0) :
    Module.finrank K (singleTraceBCDualCellSpace K G) = 0 := by
  rw [singleTraceBCDualCellSpace_eq_bot_of_connected_odd_cycle hconn hodd h2,
    finrank_bot]

/-- Whenever `G` has at least one adjacent pair of subdomains (a shared interface), the
single-trace RWG interface space has strictly positive dimension. -/
theorem finrank_singleTraceRwgInterfaceSpace_pos [Finite ι] {G : SimpleGraph ι}
    (hadj : ∃ j k, G.Adj j k) :
    0 < Module.finrank K (singleTraceRwgInterfaceSpace K G) := by
  classical
  obtain ⟨j₀, k₀, hjk⟩ := hadj
  have hne : j₀ ≠ k₀ := G.ne_of_adj hjk
  have hswap : (k₀, j₀) ≠ (j₀, k₀) := fun h ↦ hne (Prod.mk.inj h).1.symm
  let r : ι × ι → K := fun p ↦
    if p = (j₀, k₀) then 1 else if p = (k₀, j₀) then -1 else 0
  have hr_mem : r ∈ singleTraceRwgInterfaceSpace K G := by
    refine ⟨fun j k hn ↦ ?_, fun j k _ ↦ ?_⟩
    · simp only [r]
      split_ifs with h1 h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact absurd hjk hn
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact absurd hjk.symm hn
      · rfl
    · simp only [r]
      by_cases h1 : (j, k) = (j₀, k₀)
      · rw [h1, (Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
        simp [hswap]
      · by_cases h2 : (j, k) = (k₀, j₀)
        · rw [h2, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2]
          simp [hswap]
        · have h1' : (k, j) ≠ (j₀, k₀) := fun h ↦
            h2 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          have h2' : (k, j) ≠ (k₀, j₀) := fun h ↦
            h1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          simp [h1, h2, h1', h2']
  have hr_ne : (⟨r, hr_mem⟩ : singleTraceRwgInterfaceSpace K G) ≠ 0 := by
    intro h0
    have hval : r (j₀, k₀) = 0 := congrArg (fun x ↦ x.1 (j₀, k₀)) h0
    simp [r] at hval
  exact Module.finrank_pos_iff.mpr ⟨⟨⟨r, hr_mem⟩, 0, hr_ne⟩⟩

/-! #### 2-Subdomain Interface (`G = ⊤ : SimpleGraph (Fin 2)`) -/

private def bcFin2Equiv :
    singleTraceBCDualCellSpace K (⊤ : SimpleGraph (Fin 2)) ≃ₗ[K] K where
  toFun d := d.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨![c, -c], fun j k hjk ↦ by
      fin_cases j <;> fin_cases k <;> simp at hjk ⊢⟩
  left_inv d := by
    ext i
    have h01 : d.1 0 + d.1 1 = 0 := d.2 0 1 (by decide)
    fin_cases i
    · rfl
    · exact (eq_neg_of_add_eq_zero_right h01).symm
  right_inv _ := rfl

private theorem bcFin2Equiv_apply (d : singleTraceBCDualCellSpace K (⊤ : SimpleGraph (Fin 2))) :
    bcFin2Equiv d = d.1 0 := rfl

private theorem bcFin2Equiv_symm_apply_zero (c : K) :
    ((bcFin2Equiv (K := K)).symm c).1 0 = c := rfl

private def rwgFin2Basis :
    singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 2)) :=
  ⟨fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0,
    ⟨fun j k hn ↦ by fin_cases j <;> fin_cases k <;> simp at hn ⊢,
     fun j k ha ↦ by fin_cases j <;> fin_cases k <;> simp at ha ⊢⟩⟩

private theorem rwgFin2Basis_apply_01 : (rwgFin2Basis (K := K)).1 (0, 1) = 1 := by
  simp [rwgFin2Basis]

private def rwgFin2Equiv :
    singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 2)) ≃ₗ[K] K where
  toFun r := r.1 (0, 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • rwgFin2Basis
  left_inv r := by
    ext ⟨j, k⟩
    have h00 : r.1 (0, 0) = 0 := r.2.1 0 0 (by decide)
    have h11 : r.1 (1, 1) = 0 := r.2.1 1 1 (by decide)
    have h01 : r.1 (0, 1) + r.1 (1, 0) = 0 := r.2.2 0 1 (by decide)
    fin_cases j <;> fin_cases k
    · simpa [rwgFin2Basis] using h00.symm
    · simp [rwgFin2Basis]
    · simp only [rwgFin2Basis, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, Fin.mk_one, Fin.zero_eta, Prod.mk.injEq, one_ne_zero, zero_ne_one,
        and_self, ↓reduceIte, mul_neg, mul_one]
      exact (eq_neg_of_add_eq_zero_right h01).symm
    · simpa [rwgFin2Basis] using h11.symm
  right_inv c := by
    simp [rwgFin2Basis]

/-- For a two-subdomain interface (`G = ⊤ : SimpleGraph (Fin 2)`, no junction), the single-trace
BC dual-cell space has dimension `1`. -/
theorem finrank_singleTraceBCDualCellSpace_fin2 :
    Module.finrank K (singleTraceBCDualCellSpace K (⊤ : SimpleGraph (Fin 2))) = 1 := by
  rw [(bcFin2Equiv (K := K)).finrank_eq, Module.finrank_self]

/-- For a two-subdomain interface (`G = ⊤ : SimpleGraph (Fin 2)`), the single-trace RWG interface
space has dimension `1`. -/
theorem finrank_singleTraceRwgInterfaceSpace_fin2 :
    Module.finrank K (singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 2))) = 1 := by
  rw [(rwgFin2Equiv (K := K)).finrank_eq, Module.finrank_self]

/-- For a two-subdomain interface (`G = ⊤ : SimpleGraph (Fin 2)`), the explicit duality pairing
`(d, r) ↦ d 0 * r (0, 1)` induces a linear isomorphism between the single-trace BC dual-cell space
and the dual of the single-trace RWG interface space. -/
theorem singleTrace_bc_twoSubdomain_dual_equiv :
    Nonempty
      (singleTraceBCDualCellSpace K (⊤ : SimpleGraph (Fin 2)) ≃ₗ[K]
        Module.Dual K (singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 2)))) := by
  refine ⟨{
    toFun := fun d ↦
      { toFun := fun r ↦ d.1 0 * r.1 (0, 1)
        map_add' := fun r₁ r₂ ↦ by simp [mul_add]
        map_smul' := fun c r ↦ by simp; ring }
    map_add' := fun d₁ d₂ ↦ by ext r; simp [add_mul]
    map_smul' := fun c d ↦ by ext r; simp; ring
    invFun := fun φ ↦ (bcFin2Equiv (K := K)).symm (φ (rwgFin2Basis (K := K)))
    left_inv := fun d ↦ by
      apply (bcFin2Equiv (K := K)).injective
      change bcFin2Equiv ((bcFin2Equiv (K := K)).symm (d.1 0 * (rwgFin2Basis (K := K)).1 (0, 1))) =
        bcFin2Equiv d
      rw [LinearEquiv.apply_symm_apply, rwgFin2Basis_apply_01, mul_one, bcFin2Equiv_apply]
    right_inv := fun φ ↦ by
      ext r
      have hr : r = r.1 (0, 1) • rwgFin2Basis (K := K) :=
        ((rwgFin2Equiv (K := K)).symm_apply_apply r).symm
      change ((bcFin2Equiv (K := K)).symm (φ (rwgFin2Basis (K := K)))).1 0 * r.1 (0, 1) = φ r
      calc
        ((bcFin2Equiv (K := K)).symm (φ (rwgFin2Basis (K := K)))).1 0 * r.1 (0, 1)
            = φ (rwgFin2Basis (K := K)) * r.1 (0, 1) := by rw [bcFin2Equiv_symm_apply_zero]
        _ = r.1 (0, 1) * φ (rwgFin2Basis (K := K)) := mul_comm _ _
        _ = φ (r.1 (0, 1) • rwgFin2Basis (K := K)) := by rw [map_smul, smul_eq_mul]
        _ = φ r := by rw [← hr]
  }⟩

/-! #### 3-Subdomain Junction (`G = ⊤ : SimpleGraph (Fin 3)`) -/

/-- For a three-subdomain junction (`G = ⊤ : SimpleGraph (Fin 3)`), the triangle `0 - 1 - 2 - 0`
is an odd cycle, so the single-trace BC dual-cell space collapses to `⊥` whenever `2 ≠ 0`. -/
theorem singleTraceBCDualCellSpace_fin3_eq_bot (h2 : (2 : K) ≠ 0) :
    singleTraceBCDualCellSpace K (⊤ : SimpleGraph (Fin 3)) = ⊥ := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
  let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    SimpleGraph.Walk.cons (by decide : (0 : Fin 3) ≠ 1)
      (SimpleGraph.Walk.cons (by decide : (1 : Fin 3) ≠ 2)
        (SimpleGraph.Walk.cons (by decide : (2 : Fin 3) ≠ 0) SimpleGraph.Walk.nil))
  have hw : Odd w.length := ⟨1, rfl⟩
  exact singleTraceBCDualCellSpace_eq_bot_of_connected_odd_cycle hconn ⟨0, w, hw⟩ h2

private def rwgFin3InvFun (c : Fin 3 → K) (p : Fin 3 × Fin 3) : K :=
  if p = (0, 1) then c 0
  else if p = (1, 0) then -c 0
  else if p = (0, 2) then c 1
  else if p = (2, 0) then -c 1
  else if p = (1, 2) then c 2
  else if p = (2, 1) then -c 2
  else 0

private def rwgFin3Equiv :
    singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 3)) ≃ₗ[K] (Fin 3 → K) where
  toFun r := ![r.1 (0, 1), r.1 (0, 2), r.1 (1, 2)]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun c :=
    ⟨rwgFin3InvFun c,
      ⟨fun j k hn ↦ by fin_cases j <;> fin_cases k <;> simp [rwgFin3InvFun] at hn ⊢,
       fun j k ha ↦ by fin_cases j <;> fin_cases k <;> simp [rwgFin3InvFun] at ha ⊢⟩⟩
  left_inv r := by
    ext ⟨j, k⟩
    have h00 : r.1 (0, 0) = 0 := r.2.1 0 0 (by decide)
    have h11 : r.1 (1, 1) = 0 := r.2.1 1 1 (by decide)
    have h22 : r.1 (2, 2) = 0 := r.2.1 2 2 (by decide)
    have h01 : r.1 (0, 1) + r.1 (1, 0) = 0 := r.2.2 0 1 (by decide)
    have h02 : r.1 (0, 2) + r.1 (2, 0) = 0 := r.2.2 0 2 (by decide)
    have h12 : r.1 (1, 2) + r.1 (2, 1) = 0 := r.2.2 1 2 (by decide)
    fin_cases j <;> fin_cases k
    · simpa [rwgFin3InvFun] using h00.symm
    · simp [rwgFin3InvFun]
    · simp [rwgFin3InvFun]
    · simpa [rwgFin3InvFun] using (eq_neg_of_add_eq_zero_right h01).symm
    · simpa [rwgFin3InvFun] using h11.symm
    · simp [rwgFin3InvFun]
    · simpa [rwgFin3InvFun] using (eq_neg_of_add_eq_zero_right h02).symm
    · simpa [rwgFin3InvFun] using (eq_neg_of_add_eq_zero_right h12).symm
    · simpa [rwgFin3InvFun] using h22.symm
  right_inv c := by
    ext i
    fin_cases i <;> simp [rwgFin3InvFun]

/-- For a three-subdomain junction (`G = ⊤ : SimpleGraph (Fin 3)`), the single-trace RWG interface
space has dimension `3` (one degree of freedom per pairwise interface). -/
theorem finrank_singleTraceRwgInterfaceSpace_fin3 :
    Module.finrank K (singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 3))) = 3 := by
  rw [(rwgFin3Equiv (K := K)).finrank_eq, Module.finrank_fin_fun]

/-- For a three-subdomain junction (`G = ⊤ : SimpleGraph (Fin 3)`), the single-trace RWG interface
space is linearly isomorphic to its own dual space (explicitly via the non-degenerate pairing
`∑ e, r₁ e * r₂ e` over the three interfaces `(0, 1)`, `(0, 2)`, `(1, 2)`). -/
theorem singleTrace_rwg_threeSubdomain_dual_equiv :
    Nonempty
      (singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 3)) ≃ₗ[K]
        Module.Dual K (singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 3)))) := by
  let e := rwgFin3Equiv (K := K)
  let b : Module.Basis (Fin 3) K (singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 3))) :=
    (Pi.basisFun K (Fin 3)).map e.symm
  exact ⟨b.equivFun.trans (Module.Basis.dualBasis b).equivFun.symm⟩

/-- In contrast with the 2-subdomain case, when `2 ≠ 0` no linear isomorphism can exist between
the collapsed single-trace BC dual-cell space (`dim = 0`) and the dual of the single-trace RWG
interface space (`dim = 3`) at a three-subdomain junction. -/
theorem not_nonempty_singleTrace_bc_threeSubdomain_dual_equiv (h2 : (2 : K) ≠ 0) :
    IsEmpty
      (singleTraceBCDualCellSpace K (⊤ : SimpleGraph (Fin 3)) ≃ₗ[K]
        Module.Dual K (singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 3)))) := by
  refine ⟨fun e ↦ ?_⟩
  have hdim := e.finrank_eq
  rw [singleTraceBCDualCellSpace_fin3_eq_bot h2, finrank_bot] at hdim
  have hfin : Module.Finite K (singleTraceRwgInterfaceSpace K (⊤ : SimpleGraph (Fin 3))) :=
    Module.Finite.equiv (rwgFin3Equiv (K := K)).symm
  rw [Subspace.dual_finrank_eq, finrank_singleTraceRwgInterfaceSpace_fin3] at hdim
  omega

end JunctionSpace

end Papers.arxiv_2608_08314
