module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Data.Nat.Log

/-!
# Core Definitions for Local Certification of Vertex and Edge Connectivity

This module defines the shared mathematical objects used across the formalization of
Yi-Jun Chang, Yi-Xuan Lee, and Meng-Tsung Tsai, *"Local Certification of Vertex and Edge
Connectivity"* (`arXiv:2607.13677`):

1. **1-round local certification (proof labeling schemes)**:
   `LocalVerifier`, `localView`, `LocalVerifier.Accepts`, `IsValidId`, and `CertifiesOn`.
2. **Faces, radial graphs, and augmented radial graphs of plane maps**:
   `Face`, `faceOf`, `VertexIncidentFace`, `EdgeIncidentFace`, `radialGraph` ($\Lambda(G)$),
   and `augRadialGraph` ($R(G)$) (`main.tex:280-290`, `main.tex:821-826`).
3. **Simple paths, simple cycles, $V_G(W)$, $W$-facial edges, $G$-chordlessness, and
   $G$-facial cycles**:
   `IsSimplePathList`, `IsSimpleCycleList`, `IsCyclicSubpath`, `radialVerts`,
   `IsPathFacialEdge`, `IsCycleFacialEdge`, `IsGChordlessPath`, `IsGChordlessCycle`, and
   `IsGFacialCycle` (`main.tex:295-369`).
4. **Vertex cuts and minimum vertex cuts**:
   `IsVertexCut`, `IsMinVertexCut`, and `IsMinVertexCut.encard_eq_vertexConnectivity`.
5. **Treedepth decompositions, low-treedepth colorings, shallow minors, and bounded expansion**:
   `IsForestAncestor`, `TreedepthDecomp`, `HasTreedepthLe`, `treedepth`,
   `AdmitsLowTreedepthColorings`, `IsShallowMinor`, and `HasBoundedExpansion`
   (`main.tex:771-807`).
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Local Certification Schemes (Proof Labeling Schemes) -/

section LocalCertification

/-- A deterministic 1-round local verification algorithm (proof labeling scheme verifier):
given a vertex's own identifier `ℕ`, its own bit-string certificate `List Bool`, and the finite
set of `(id, certificate)` pairs of its neighbors, outputs `true` (accept) or `false` (reject). -/
@[ext]
structure LocalVerifier where
  /-- Local decision function at a vertex from its own `(id, cert)` and neighbor pairs. -/
  decide : ℕ → List Bool → Finset (ℕ × List Bool) → Bool

/-- The 1-round local view of vertex `v` in `G` under identifier assignment `id` and certificate
assignment `cert`: the finite set of `(id u, cert u)` over neighbors `u` of `v`. -/
@[expose]
def localView {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (cert : V → List Bool) (v : V) : Finset (ℕ × List Bool) :=
  (G.neighborFinset v).image (fun u ↦ (id u, cert u))

/-- Evaluation of `localView` as the neighbor image `Finset`. -/
theorem localView_eq_image {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (cert : V → List Bool) (v : V) :
    localView G id cert v = (G.neighborFinset v).image (fun u ↦ (id u, cert u)) :=
  rfl

/-- Membership in `localView G id cert v`. -/
@[simp]
theorem mem_localView {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {id : V → ℕ} {cert : V → List Bool} {v : V} {p : ℕ × List Bool} :
    p ∈ localView G id cert v ↔ ∃ u : V, G.Adj v u ∧ (id u, cert u) = p := by
  simp [localView]

/-- A local verifier accepts `(G, id, cert)` when every vertex accepts its 1-round local view. -/
def LocalVerifier.Accepts {V : Type*} [Fintype V] (A : LocalVerifier)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (cert : V → List Bool) : Prop :=
  ∀ v : V, A.decide (id v) (cert v) (localView G id cert v) = true

/-- Semantic characterization of `LocalVerifier.Accepts`. -/
theorem LocalVerifier.accepts_iff {V : Type*} [Fintype V] (A : LocalVerifier)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (cert : V → List Bool) :
    A.Accepts G id cert ↔ ∀ v : V, A.decide (id v) (cert v) (localView G id cert v) = true :=
  Iff.rfl

/-- An identifier assignment `id : V → ℕ` is valid for polynomial exponent `idExp` when it is
injective and bounded by `(Fintype.card V) ^ idExp`. -/
def IsValidId {V : Type*} [Fintype V] (idExp : ℕ) (id : V → ℕ) : Prop :=
  Function.Injective id ∧ ∀ v : V, id v < (Fintype.card V) ^ idExp

/-- Semantic characterization of `IsValidId`. -/
theorem isValidId_iff {V : Type*} [Fintype V] {idExp : ℕ} {id : V → ℕ} :
    IsValidId idExp id ↔ Function.Injective id ∧ ∀ v : V, id v < (Fintype.card V) ^ idExp :=
  Iff.rfl

/-- `A` certifies property `P` on the promise class `Dom` with certificate size at most `size n`
bits (for `n`-vertex nonempty graphs with valid `idExp`-polynomial identifiers):
- **Completeness**: every nonempty `G` satisfying `Dom G` and `P G` admits, for every valid ID
  assignment, certificates of length `≤ size |V|` accepted by every vertex.
- **Soundness**: every nonempty `G` satisfying `Dom G` and `¬ P G` is rejected at some vertex
  for every valid ID assignment and every certificate assignment. -/
def CertifiesOn.{u}
    (Dom P : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop)
    (idExp : ℕ) (size : ℕ → ℕ) (A : LocalVerifier) : Prop :=
  (∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Dom G → P G → ∀ id : V → ℕ, IsValidId idExp id →
      ∃ cert : V → List Bool,
        (∀ v, (cert v).length ≤ size (Fintype.card V)) ∧ A.Accepts G id cert) ∧
  (∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Dom G → ¬ P G → ∀ id : V → ℕ, IsValidId idExp id →
      ∀ cert : V → List Bool, ¬ A.Accepts G id cert)

/-- Semantic characterization of `CertifiesOn`. -/
theorem certifiesOn_iff.{u}
    {Dom P : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop}
    {idExp : ℕ} {size : ℕ → ℕ} {A : LocalVerifier} :
    CertifiesOn Dom P idExp size A ↔
      (∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Dom G → P G → ∀ id : V → ℕ, IsValidId idExp id →
          ∃ cert : V → List Bool,
            (∀ v, (cert v).length ≤ size (Fintype.card V)) ∧ A.Accepts G id cert) ∧
      (∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Dom G → ¬ P G → ∀ id : V → ℕ, IsValidId idExp id →
          ∀ cert : V → List Bool, ¬ A.Accepts G id cert) :=
  Iff.rfl

/-- Strengthening the promise class from `Dom` to `Dom'` preserves certification when
`Dom' ≤ Dom`. -/
theorem CertifiesOn.mono_dom.{u}
    {Dom Dom' P : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {idExp : ℕ} {size : ℕ → ℕ}
    {A : LocalVerifier} (hsub : ∀ ⦃V : Type u⦄ (G : SimpleGraph V), Dom' G → Dom G)
    (h : CertifiesOn Dom P idExp size A) :
    CertifiesOn Dom' P idExp size A :=
  ⟨fun _ _ _ G _ hD' hP id hid ↦ h.1 G (hsub G hD') hP id hid,
   fun _ _ _ G _ hD' hP id hid cert ↦ h.2 G (hsub G hD') hP id hid cert⟩

/-- A full-domain certifier for `Dom ∧ P` also certifies `P` under the promise `Dom`. -/
theorem CertifiesOn.to_promise.{u}
    {Dom P : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {idExp : ℕ} {size : ℕ → ℕ}
    {A : LocalVerifier}
    (h : CertifiesOn (fun _ _ ↦ True) (fun _ G ↦ Dom G ∧ P G) idExp size A) :
    CertifiesOn Dom P idExp size A :=
  ⟨fun _ _ _ G _ hD hP id hid ↦ h.1 G trivial ⟨hD, hP⟩ id hid,
   fun _ _ _ G _ _ hP id hid cert ↦ h.2 G trivial (fun hDP ↦ hP hDP.2) id hid cert⟩

/-- Local views are invariant under graph isomorphisms transporting `id` and `cert`. -/
theorem localView_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (id : W → ℕ) (cert : W → List Bool) (v : V) :
    localView G (id ∘ e) (cert ∘ e) v = localView H id cert (e v) := by
  ext ⟨i, c⟩
  simp only [localView, Finset.mem_image, mem_neighborFinset, Function.comp_apply]
  constructor
  · rintro ⟨u, huv, hpair⟩
    exact ⟨e u, e.map_adj_iff.mpr huv, hpair⟩
  · rintro ⟨w, hvw, hpair⟩
    refine ⟨e.symm w, ?_, by simpa using hpair⟩
    have := e.symm.map_adj_iff.mpr hvw
    simpa using this

end LocalCertification

/-! ### 2. Faces, Radial Graphs, and Augmented Radial Graphs -/

section RadialGraphDefs

variable {V : Type*} {G : SimpleGraph V}

/-- The type of faces (dart orbits of `M.facePerm`) of a combinatorial planar map `M` on `G`. -/
abbrev Face (M : PlanarMap G) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)

/-- The face containing a dart `d : G.Dart`. -/
@[expose]
def faceOf (M : PlanarMap G) (d : G.Dart) : Face M :=
  ⟦d⟧

/-- Every face of `M` is represented by at least one dart. -/
theorem faceOf_surjective (M : PlanarMap G) : Function.Surjective (faceOf M) :=
  Quotient.exists_rep

/-- Two darts determine the same face iff they lie in the same `M.facePerm`-cycle. -/
theorem faceOf_eq_iff (M : PlanarMap G) {d₁ d₂ : G.Dart} :
    faceOf M d₁ = faceOf M d₂ ↔ M.SameFace d₁ d₂ :=
  Quotient.eq

/-- Stepping along `M.facePerm` stays on the same face. -/
theorem faceOf_facePerm (M : PlanarMap G) (d : G.Dart) :
    faceOf M (M.facePerm d) = faceOf M d :=
  Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩)

/-- Iterating `M.facePerm` stays on the same face. -/
@[simp]
theorem faceOf_facePerm_pow (M : PlanarMap G) (n : ℕ) (d : G.Dart) :
    faceOf M ((M.facePerm ^ n) d) = faceOf M d :=
  Quotient.sound (Equiv.Perm.SameCycle.symm ⟨(n : ℤ), by rw [zpow_natCast]⟩)

/-- A finite planar map has finitely many faces. -/
theorem finite_face [Finite V] (M : PlanarMap G) : Finite (Face M) := by
  have : Finite G.Dart := M.finite_dart
  exact Quotient.finite _

/-- A vertex `v ∈ V(G)` is incident to a face `f ∈ F(G)` (written `v ∈ ∂f`) if some dart
on `f` starts at `v`. -/
def VertexIncidentFace (M : PlanarMap G) (v : V) (f : Face M) : Prop :=
  ∃ d : G.Dart, faceOf M d = f ∧ d.fst = v

/-- Semantic characterization of `VertexIncidentFace`. -/
theorem vertexIncidentFace_iff (M : PlanarMap G) {v : V} {f : Face M} :
    VertexIncidentFace M v f ↔ ∃ d : G.Dart, faceOf M d = f ∧ d.fst = v :=
  Iff.rfl

/-- The tail vertex of a dart is incident to the dart's face. -/
theorem vertexIncidentFace_fst (M : PlanarMap G) (d : G.Dart) :
    VertexIncidentFace M d.fst (faceOf M d) :=
  ⟨d, rfl, rfl⟩

/-- The head vertex of a dart is incident to the dart's face. -/
theorem vertexIncidentFace_snd (M : PlanarMap G) (d : G.Dart) :
    VertexIncidentFace M d.snd (faceOf M d) :=
  ⟨M.facePerm d, faceOf_facePerm M d, M.facePerm_fst d⟩

/-- An undirected edge `e ∈ E(G)` lies on the boundary `∂f` of face `f` if some dart of `f`
has underlying edge `e`. -/
def EdgeIncidentFace (M : PlanarMap G) (e : Sym2 V) (f : Face M) : Prop :=
  ∃ d : G.Dart, faceOf M d = f ∧ d.edge = e

/-- Semantic characterization of `EdgeIncidentFace`. -/
theorem edgeIncidentFace_iff (M : PlanarMap G) {e : Sym2 V} {f : Face M} :
    EdgeIncidentFace M e f ↔ ∃ d : G.Dart, faceOf M d = f ∧ d.edge = e :=
  Iff.rfl

/-- Both endpoints of an edge on `∂f` are incident to `f`. -/
theorem EdgeIncidentFace.endpoints_incident {M : PlanarMap G} {u v : V} {f : Face M}
    (h : EdgeIncidentFace M s(u, v) f) :
    VertexIncidentFace M u f ∧ VertexIncidentFace M v f := by
  rcases h with ⟨d, rfl, hedge⟩
  rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ vertexIncidentFace_fst M d, h2 ▸ vertexIncidentFace_snd M d⟩
  · exact ⟨h2 ▸ vertexIncidentFace_snd M d, h1 ▸ vertexIncidentFace_fst M d⟩

/-- **Radial graph** `Λ(G)` (`main.tex:280-290`): the bipartite graph on `V ⊕ Face M` joining
`v : V` to `f : Face M` iff `v` is incident to `f`. -/
@[expose]
def radialGraph (M : PlanarMap G) : SimpleGraph (V ⊕ Face M) where
  Adj
    | .inl v, .inr f => VertexIncidentFace M v f
    | .inr f, .inl v => VertexIncidentFace M v f
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Adjacency between a vertex and a face in `radialGraph M`. -/
@[simp]
theorem radialGraph_adj_inl_inr (M : PlanarMap G) (v : V) (f : Face M) :
    (radialGraph M).Adj (.inl v) (.inr f) ↔ VertexIncidentFace M v f :=
  Iff.rfl

/-- Adjacency between a face and a vertex in `radialGraph M`. -/
@[simp]
theorem radialGraph_adj_inr_inl (M : PlanarMap G) (f : Face M) (v : V) :
    (radialGraph M).Adj (.inr f) (.inl v) ↔ VertexIncidentFace M v f :=
  Iff.rfl

/-- No two original vertices are adjacent in `radialGraph M`. -/
@[simp]
theorem radialGraph_adj_inl_inl (M : PlanarMap G) (u v : V) :
    ¬ (radialGraph M).Adj (.inl u) (.inl v) :=
  id

/-- No two face vertices are adjacent in `radialGraph M`. -/
@[simp]
theorem radialGraph_adj_inr_inr (M : PlanarMap G) (f g : Face M) :
    ¬ (radialGraph M).Adj (.inr f) (.inr g) :=
  id

/-- **Augmented radial graph** `R(G)` (`main.tex:821-826`): vertex set `V ⊕ Face M`, edge set
`E(Λ(G)) ∪ E(G)`. -/
@[expose]
def augRadialGraph (M : PlanarMap G) : SimpleGraph (V ⊕ Face M) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl v, .inr f => VertexIncidentFace M v f
    | .inr f, .inl v => VertexIncidentFace M v f
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact G.loopless.irrefl _ h
    · exact h⟩

/-- Adjacency between two original vertices in `augRadialGraph M`. -/
@[simp]
theorem augRadialGraph_adj_inl_inl (M : PlanarMap G) (u v : V) :
    (augRadialGraph M).Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

/-- Adjacency between an original vertex and a face in `augRadialGraph M`. -/
@[simp]
theorem augRadialGraph_adj_inl_inr (M : PlanarMap G) (v : V) (f : Face M) :
    (augRadialGraph M).Adj (.inl v) (.inr f) ↔ VertexIncidentFace M v f :=
  Iff.rfl

/-- Adjacency between a face and an original vertex in `augRadialGraph M`. -/
@[simp]
theorem augRadialGraph_adj_inr_inl (M : PlanarMap G) (f : Face M) (v : V) :
    (augRadialGraph M).Adj (.inr f) (.inl v) ↔ VertexIncidentFace M v f :=
  Iff.rfl

/-- No two face vertices are adjacent in `augRadialGraph M`. -/
@[simp]
theorem augRadialGraph_adj_inr_inr (M : PlanarMap G) (f g : Face M) :
    ¬ (augRadialGraph M).Adj (.inr f) (.inr g) :=
  id

/-- The radial graph `Λ(G)` is a spanning subgraph of `R(G)`. -/
theorem radialGraph_le_augRadialGraph (M : PlanarMap G) :
    radialGraph M ≤ augRadialGraph M := by
  intro x y h
  cases x <;> cases y
  · exact h.elim
  · exact h
  · exact h
  · exact h.elim

end RadialGraphDefs

/-! ### 3. Simple Paths, Simple Cycles, $W$-Facial Edges, $G$-Chordlessness, $G$-Faciality -/

section RadialPathsAndCycles

variable {V W : Type*}

/-- A list `P : List W` represents a **simple path** in `H` if it is nonempty, duplicate-free,
and consecutive entries are adjacent in `H`. Its edge-length is `P.length - 1`. -/
def IsSimplePathList (H : SimpleGraph W) (P : List W) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ P.IsChain H.Adj

/-- Semantic characterization of `IsSimplePathList`. -/
theorem isSimplePathList_iff {H : SimpleGraph W} {P : List W} :
    IsSimplePathList H P ↔ P ≠ [] ∧ P.Nodup ∧ P.IsChain H.Adj :=
  Iff.rfl

/-- Reversing a simple path list yields a simple path list. -/
theorem IsSimplePathList.reverse {H : SimpleGraph W} {P : List W}
    (hP : IsSimplePathList H P) : IsSimplePathList H P.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr hP.1, List.nodup_reverse.mpr hP.2.1, ?_⟩
  rw [List.isChain_reverse]
  exact hP.2.2.imp fun _ _ h ↦ h.symm

/-- A list `C : List W` represents a **simple cycle** in `H` if it has length at least `3`,
is duplicate-free, and every cyclically consecutive pair `(C[i], C[(i+1) % C.length])` is
adjacent in `H`. -/
def IsSimpleCycleList (H : SimpleGraph W) (C : List W) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
    ∀ (i : ℕ) (hi : i < C.length),
      H.Adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))

/-- Semantic characterization of `IsSimpleCycleList`. -/
theorem isSimpleCycleList_iff {H : SimpleGraph W} {C : List W} :
    IsSimpleCycleList H C ↔
      3 ≤ C.length ∧ C.Nodup ∧
        ∀ (i : ℕ) (hi : i < C.length),
          H.Adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
  Iff.rfl

/-- Rotating a simple cycle list yields a simple cycle list. -/
theorem IsSimpleCycleList.rotate {H : SimpleGraph W} {C : List W}
    (hC : IsSimpleCycleList H C) (r : ℕ) : IsSimpleCycleList H (C.rotate r) := by
  have hlen : (C.rotate r).length = C.length := List.length_rotate C r
  have hlen3 : 3 ≤ C.length := hC.1
  refine ⟨by omega, List.nodup_rotate.mpr hC.2.1, fun i hi ↦ ?_⟩
  have hpos : 0 < C.length := by omega
  have h1 : (C.rotate r)[i]'hi = C[(i + r) % C.length]'(Nat.mod_lt _ hpos) := by
    simp [List.getElem_rotate]
  have h2 : (C.rotate r)[(i + 1) % (C.rotate r).length]'(Nat.mod_lt _ (by omega)) =
      C[((i + 1) % C.length + r) % C.length]'(Nat.mod_lt _ hpos) := by
    simp [List.getElem_rotate, hlen]
  rw [h1, h2]
  have hidx : ((i + 1) % C.length + r) % C.length = ((i + r) % C.length + 1) % C.length := by
    rw [Nat.add_mod ((i + 1) % C.length) r, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((i + r) % C.length) 1, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  simpa only [hidx] using hC.2.2 ((i + r) % C.length) (Nat.mod_lt _ hpos)

/-- Reversing a simple cycle list yields a simple cycle list. -/
theorem IsSimpleCycleList.reverse {H : SimpleGraph W} {C : List W}
    (hC : IsSimpleCycleList H C) : IsSimpleCycleList H C.reverse := by
  have hlen : C.reverse.length = C.length := List.length_reverse
  have hlen3 : 3 ≤ C.length := hC.1
  refine ⟨by omega, List.nodup_reverse.mpr hC.2.1, fun i hi ↦ ?_⟩
  have hpos : 0 < C.length := by omega
  rw [List.getElem_reverse hi]
  have hj_lt : (i + 1) % C.reverse.length < C.reverse.length := Nat.mod_lt _ (by omega)
  rw [List.getElem_reverse hj_lt]
  by_cases hlt : i + 1 < C.length
  · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [hlen, hmod]
    have hstep := hC.2.2 (C.length - 1 - (i + 1)) (by omega)
    have hsucc : (C.length - 1 - (i + 1) + 1) % C.length = C.length - 1 - i := by
      rw [show C.length - 1 - (i + 1) + 1 = C.length - 1 - i by omega,
        Nat.mod_eq_of_lt (by omega)]
    simpa only [hsucc] using hstep.symm
  · have hi_eq : i = C.length - 1 := by omega
    have hmod : (i + 1) % C.length = 0 := by
      rw [hi_eq, Nat.sub_add_cancel hpos, Nat.mod_self]
    have hidx0 : C.length - 1 - (i + 1) % C.reverse.length = C.length - 1 := by
      rw [hlen, hmod, Nat.sub_zero]
    have hidx1 : C.length - 1 - i = 0 := by omega
    have hstep := hC.2.2 (C.length - 1) (by omega)
    have hsucc : (C.length - 1 + 1) % C.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    simp only [hidx0, hidx1]
    simpa only [hsucc] using hstep.symm

/-- `P` appears as a contiguous subpath of the undirected cycle `C` (in either cyclic
orientation). -/
def IsCyclicSubpath (P C : List W) : Prop :=
  ∃ r : ℕ, P <+: C.rotate r ∨ P <+: C.reverse.rotate r

/-- Semantic characterization of `IsCyclicSubpath`. -/
theorem isCyclicSubpath_iff {P C : List W} :
    IsCyclicSubpath P C ↔ ∃ r : ℕ, P <+: C.rotate r ∨ P <+: C.reverse.rotate r :=
  Iff.rfl

/-- Every vertex of a cyclic subpath of `C` belongs to `C`. -/
theorem IsCyclicSubpath.subset {P C : List W} (h : IsCyclicSubpath P C) :
    ∀ x ∈ P, x ∈ C := by
  intro x hx
  rcases h with ⟨r, hpre | hpre⟩
  · exact (List.mem_rotate).mp (hpre.subset hx)
  · exact List.mem_reverse.mp ((List.mem_rotate).mp (hpre.subset hx))

/-- **Vertex set `V_G(W)`** (`main.tex:295-302`): the set of vertices of `G` appearing on a
path or cycle `W` in `Λ(G)`. -/
@[expose]
def radialVerts {G : SimpleGraph V} {M : PlanarMap G} (W : List (V ⊕ Face M)) : Set V :=
  {v : V | Sum.inl v ∈ W}

/-- Membership in `radialVerts W`. -/
@[simp]
theorem mem_radialVerts {G : SimpleGraph V} {M : PlanarMap G}
    {W : List (V ⊕ Face M)} {v : V} :
    v ∈ radialVerts W ↔ Sum.inl v ∈ W :=
  Iff.rfl

/-- **`P`-facial edge** for a path `P` in `Λ(G)` (`main.tex:338-346`): an edge `{u, w} ∈ E(G)`
such that `(u, f, w)` or `(w, f, u)` occurs as a consecutive length-2 subpath of `P` and
`{u, w}` lies on the boundary of face `f`. -/
def IsPathFacialEdge {G : SimpleGraph V} (M : PlanarMap G)
    (P : List (V ⊕ Face M)) (u w : V) : Prop :=
  ∃ (i : ℕ) (hi : i + 2 < P.length) (f : Face M),
    EdgeIncidentFace M s(u, w) f ∧
    ((P[i]'(by omega) = .inl u ∧ P[i + 1]'(by omega) = .inr f ∧ P[i + 2]'hi = .inl w) ∨
     (P[i]'(by omega) = .inl w ∧ P[i + 1]'(by omega) = .inr f ∧ P[i + 2]'hi = .inl u))

/-- **`C`-facial edge** for a cycle `C` in `Λ(G)` (`main.tex:338-346` with indices modulo `|C|`):
an edge `{u, w} ∈ E(G)` such that `(u, f, w)` or `(w, f, u)` occurs cyclically consecutively on `C`
and `{u, w}` lies on the boundary of face `f`. -/
def IsCycleFacialEdge {G : SimpleGraph V} (M : PlanarMap G)
    (C : List (V ⊕ Face M)) (u w : V) : Prop :=
  ∃ (i : ℕ) (hi : i < C.length) (f : Face M),
    EdgeIncidentFace M s(u, w) f ∧
    ((C[i]'hi = .inl u ∧
      C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f ∧
      C[(i + 2) % C.length]'(Nat.mod_lt _ (by omega)) = .inl w) ∨
     (C[i]'hi = .inl w ∧
      C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f ∧
      C[(i + 2) % C.length]'(Nat.mod_lt _ (by omega)) = .inl u))

/-- Semantic characterization of `IsPathFacialEdge`. -/
theorem isPathFacialEdge_iff {G : SimpleGraph V} {M : PlanarMap G}
    {P : List (V ⊕ Face M)} {u w : V} :
    IsPathFacialEdge M P u w ↔
      ∃ (i : ℕ) (hi : i + 2 < P.length) (f : Face M),
        EdgeIncidentFace M s(u, w) f ∧
        ((P[i]'(by omega) = .inl u ∧ P[i + 1]'(by omega) = .inr f ∧ P[i + 2]'hi = .inl w) ∨
         (P[i]'(by omega) = .inl w ∧ P[i + 1]'(by omega) = .inr f ∧ P[i + 2]'hi = .inl u)) :=
  Iff.rfl

/-- Semantic characterization of `IsCycleFacialEdge`. -/
theorem isCycleFacialEdge_iff {G : SimpleGraph V} {M : PlanarMap G}
    {C : List (V ⊕ Face M)} {u w : V} :
    IsCycleFacialEdge M C u w ↔
      ∃ (i : ℕ) (hi : i < C.length) (f : Face M),
        EdgeIncidentFace M s(u, w) f ∧
        ((C[i]'hi = .inl u ∧
          C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f ∧
          C[(i + 2) % C.length]'(Nat.mod_lt _ (by omega)) = .inl w) ∨
         (C[i]'hi = .inl w ∧
          C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f ∧
          C[(i + 2) % C.length]'(Nat.mod_lt _ (by omega)) = .inl u)) :=
  Iff.rfl

/-- **`G`-chordless path** in `Λ(G)` (`main.tex:353-356`). -/
def IsGChordlessPath {G : SimpleGraph V} (M : PlanarMap G)
    (P : List (V ⊕ Face M)) : Prop :=
  IsSimplePathList (radialGraph M) P ∧
    ∀ u w : V, u ∈ radialVerts P → w ∈ radialVerts P → G.Adj u w →
      IsPathFacialEdge M P u w

/-- **`G`-chordless cycle** in `Λ(G)` (`main.tex:353-356`). -/
def IsGChordlessCycle {G : SimpleGraph V} (M : PlanarMap G)
    (C : List (V ⊕ Face M)) : Prop :=
  IsSimpleCycleList (radialGraph M) C ∧
    ∀ u w : V, u ∈ radialVerts C → w ∈ radialVerts C → G.Adj u w →
      IsCycleFacialEdge M C u w

/-- **`G`-facial cycle** in `Λ(G)` (`def:Gfacial`, `main.tex:363-369`): a simple cycle `C` in
`Λ(G)` such that all vertices of `G` on `C` lie on the boundary of a single face `f`. -/
def IsGFacialCycle {G : SimpleGraph V} (M : PlanarMap G)
    (C : List (V ⊕ Face M)) : Prop :=
  IsSimpleCycleList (radialGraph M) C ∧
    ∃ f : Face M, ∀ v ∈ radialVerts C, VertexIncidentFace M v f

/-- Semantic characterization of `IsGChordlessPath`. -/
theorem isGChordlessPath_iff {G : SimpleGraph V} {M : PlanarMap G}
    {P : List (V ⊕ Face M)} :
    IsGChordlessPath M P ↔
      IsSimplePathList (radialGraph M) P ∧
        ∀ u w : V, u ∈ radialVerts P → w ∈ radialVerts P → G.Adj u w →
          IsPathFacialEdge M P u w :=
  Iff.rfl

/-- Semantic characterization of `IsGChordlessCycle`. -/
theorem isGChordlessCycle_iff {G : SimpleGraph V} {M : PlanarMap G}
    {C : List (V ⊕ Face M)} :
    IsGChordlessCycle M C ↔
      IsSimpleCycleList (radialGraph M) C ∧
        ∀ u w : V, u ∈ radialVerts C → w ∈ radialVerts C → G.Adj u w →
          IsCycleFacialEdge M C u w :=
  Iff.rfl

/-- Semantic characterization of `IsGFacialCycle`. -/
theorem isGFacialCycle_iff {G : SimpleGraph V} {M : PlanarMap G}
    {C : List (V ⊕ Face M)} :
    IsGFacialCycle M C ↔
      IsSimpleCycleList (radialGraph M) C ∧
        ∃ f : Face M, ∀ v ∈ radialVerts C, VertexIncidentFace M v f :=
  Iff.rfl

/-- Every simple cycle in the bipartite radial graph `Λ(G)` has even length `≥ 4`. -/
theorem IsSimpleCycleList.even_length_radial {G : SimpleGraph V} {M : PlanarMap G}
    {C : List (V ⊕ Face M)} (hC : IsSimpleCycleList (radialGraph M) C) :
    Even C.length ∧ 4 ≤ C.length := by
  have hlen3 : 3 ≤ C.length := hC.1
  have hpos : 0 < C.length := by omega
  have halt : ∀ i : ℕ, (hi : i < C.length) →
      (C[i]'hi).isLeft ≠ (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)).isLeft := by
    intro i hi
    have hadj := hC.2.2 i hi
    cases h1 : C[i]'hi <;> cases h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ hpos) <;>
      simp_all [radialGraph]
  have hpar : ∀ k : ℕ, (hk : k < C.length) →
      (C[k]'hk).isLeft = if k % 2 = 0 then (C[0]'hpos).isLeft else !(C[0]'hpos).isLeft := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < C.length := by omega
      have hne := halt k hk'
      simp only [Nat.mod_eq_of_lt hk] at hne
      have hprev := ih hk'
      rw [hprev] at hne
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hk1' : (k + 1) % 2 = 1 := by omega
        simp only [hk0, ↓reduceIte] at hne
        simp only [hk1', show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        cases h0 : (C[0]'hpos).isLeft <;> cases hcur : (C[k + 1]'hk).isLeft <;>
          simp_all
      · have hk0' : (k + 1) % 2 = 0 := by omega
        simp only [hk1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hne
        simp only [hk0', ↓reduceIte]
        cases h0 : (C[0]'hpos).isLeft <;> cases hcur : (C[k + 1]'hk).isLeft <;>
          simp_all
  have hlast := halt (C.length - 1) (by omega)
  have hmod : (C.length - 1 + 1) % C.length = 0 := by
    rw [Nat.sub_add_cancel hpos, Nat.mod_self]
  simp only [hmod] at hlast
  rw [hpar (C.length - 1) (by omega)] at hlast
  have hodd : (C.length - 1) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (C.length - 1) with h0 | h1
    · simp [h0] at hlast
    · exact h1
  have heven : Even C.length := by
    refine ⟨C.length / 2, ?_⟩
    omega
  exact ⟨heven, by omega⟩

end RadialPathsAndCycles

/-! ### 4. Vertex Cuts and Minimum Vertex Cuts -/

section VertexCuts

variable {V : Type*}

/-- A subset `S ⊆ V` is a **vertex cut** of `G` if `G - S` is not preconnected (equivalently,
there exist two vertices outside `S` in distinct connected components of `G.induce Sᶜ`). -/
def IsVertexCut (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ (G.induce Sᶜ).Preconnected

/-- Semantic characterization of `IsVertexCut`. -/
theorem isVertexCut_iff {G : SimpleGraph V} {S : Set V} :
    IsVertexCut G S ↔ ¬ (G.induce Sᶜ).Preconnected :=
  Iff.rfl

/-- A **minimum vertex cut** of `G` is a vertex cut of minimum cardinality (`Set.encard`). -/
def IsMinVertexCut (G : SimpleGraph V) (S : Set V) : Prop :=
  IsVertexCut G S ∧ ∀ T : Set V, IsVertexCut G T → S.encard ≤ T.encard

/-- Semantic characterization of `IsMinVertexCut`. -/
theorem isMinVertexCut_iff {G : SimpleGraph V} {S : Set V} :
    IsMinVertexCut G S ↔ IsVertexCut G S ∧ ∀ T : Set V, IsVertexCut G T → S.encard ≤ T.encard :=
  Iff.rfl

/-- A finite non-complete graph `G` has vertex connectivity equal to the cardinality of any
minimum vertex cut. -/
theorem IsMinVertexCut.encard_eq_vertexConnectivity [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsMinVertexCut G S) :
    S.encard = G.vertexConnectivity := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hS.1 fun u ↦ isEmptyElim u.1
  have hfinS : S.Finite := Set.toFinite S
  refine le_antisymm ?_ ?_
  · have hlt_card : S.encard + 1 ≤ ENat.card V := by
      have hnotpre : ¬ (G.induce Sᶜ).Preconnected := hS.1
      change ¬ ∀ u v : ↑(Sᶜ : Set V), (G.induce Sᶜ).Reachable u v at hnotpre
      push Not at hnotpre
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩ := hnotpre
      have hsub : insert u S ⊆ Set.univ := Set.subset_univ _
      have hcard_le : (insert u S).encard ≤ (Set.univ : Set V).encard :=
        Set.encard_le_encard hsub
      rw [Set.encard_insert_of_notMem hu, Set.encard_univ] at hcard_le
      exact hcard_le
    obtain ⟨m, hm⟩ : ∃ m : ℕ, S.encard = m := ⟨S.ncard, (hfinS.cast_ncard_eq).symm⟩
    rw [hm] at hlt_card ⊢
    have hvc : G.IsVertexConnected m := by
      rw [isVertexConnected_iff]
      refine ⟨hlt_card, fun T hT ↦ ?_⟩
      by_contra hcut
      have hle := hS.2 T hcut
      rw [hm] at hle
      exact hle.not_gt hT
    exact (isVertexConnected_iff_le_vertexConnectivity (G := G) m).mp hvc
  · rw [← ENat.forall_natCast_le_iff_le]
    intro k hk
    have hvc : G.IsVertexConnected k :=
      (isVertexConnected_iff_le_vertexConnectivity (G := G) k).mpr hk
    by_contra hlt
    push Not at hlt
    exact hS.1 ((isVertexConnected_iff.mp hvc).2 hlt)

end VertexCuts

/-! ### 5. Treedepth Decompositions, Low-Treedepth Colorings, and Bounded Expansion -/

section TreedepthAndExpansion

variable {V W : Type*}

/-- Ancestor relation generated by a parent function `parent : V → Option V`:
`IsForestAncestor parent u v` means `u` is an ancestor of `v` (possibly `u = v`). -/
def IsForestAncestor (parent : V → Option V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun p c ↦ parent c = some p) u v

/-- Semantic characterization of `IsForestAncestor`. -/
theorem isForestAncestor_iff {parent : V → Option V} {u v : V} :
    IsForestAncestor parent u v ↔ Relation.ReflTransGen (fun p c ↦ parent c = some p) u v :=
  Iff.rfl

/-- Reflexivity of `IsForestAncestor`. -/
theorem isForestAncestor_refl (parent : V → Option V) (v : V) :
    IsForestAncestor parent v v :=
  Relation.ReflTransGen.refl

/-- Transitivity of `IsForestAncestor`. -/
theorem IsForestAncestor.trans {parent : V → Option V} {u v w : V}
    (h1 : IsForestAncestor parent u v) (h2 : IsForestAncestor parent v w) :
    IsForestAncestor parent u w :=
  Relation.ReflTransGen.trans h1 h2

/-- A parent is an ancestor of its child. -/
theorem isForestAncestor_of_parent {parent : V → Option V} {p c : V} (h : parent c = some p) :
    IsForestAncestor parent p c :=
  Relation.ReflTransGen.single h

/-- A **treedepth decomposition** of height at most `h` of `G` (`main.tex:771-781`):
a rooted forest `parent : V → Option V` with a strictly decreasing depth assignment
`level : V → Fin h` (so every root-to-leaf path has at most `h` vertices) such that every edge
`{u, v} ∈ E(G)` connects an ancestor and a descendant. -/
structure TreedepthDecomp (G : SimpleGraph V) (h : ℕ) where
  /-- Parent pointer (`none` for roots of the forest). -/
  parent : V → Option V
  /-- Zero-based depth in `Fin h`, strictly smaller at every parent than at its children. -/
  level : V → Fin h
  /-- Every child has strictly larger depth than its parent. -/
  level_parent_lt : ∀ v p, parent v = some p → (level p : ℕ) < level v
  /-- Every edge of `G` joins an ancestor and a descendant in the forest. -/
  edge_comparable : ∀ ⦃u v : V⦄, G.Adj u v →
    IsForestAncestor parent u v ∨ IsForestAncestor parent v u

/-- `G` has **treedepth at most `h`** (`main.tex:777-781`) if it admits a treedepth decomposition
of height at most `h`. -/
def HasTreedepthLe (G : SimpleGraph V) (h : ℕ) : Prop :=
  Nonempty (TreedepthDecomp G h)

/-- Semantic characterization of `HasTreedepthLe`. -/
theorem hasTreedepthLe_iff {G : SimpleGraph V} {h : ℕ} :
    HasTreedepthLe G h ↔ Nonempty (TreedepthDecomp G h) :=
  Iff.rfl

/-- `HasTreedepthLe` is monotone in the height bound `h`. -/
theorem HasTreedepthLe.mono {G : SimpleGraph V} {h₁ h₂ : ℕ}
    (h : HasTreedepthLe G h₁) (hle : h₁ ≤ h₂) : HasTreedepthLe G h₂ := by
  rcases h with ⟨D⟩
  exact ⟨{
    parent := D.parent
    level := fun v ↦ Fin.castLE hle (D.level v)
    level_parent_lt := fun v p hp ↦ D.level_parent_lt v p hp
    edge_comparable := D.edge_comparable
  }⟩

/-- Passing to a spanning subgraph preserves `HasTreedepthLe`. -/
theorem HasTreedepthLe.anti {G₁ G₂ : SimpleGraph V} {h : ℕ}
    (hle : G₁ ≤ G₂) (h2 : HasTreedepthLe G₂ h) : HasTreedepthLe G₁ h := by
  rcases h2 with ⟨D⟩
  exact ⟨{
    parent := D.parent
    level := D.level
    level_parent_lt := D.level_parent_lt
    edge_comparable := fun _ _ hadj ↦ D.edge_comparable (hle hadj)
  }⟩

/-- **Treedepth** `td(G)` (`main.tex:777-781`): the minimum height of a treedepth decomposition. -/
noncomputable def treedepth (G : SimpleGraph V) : ℕ :=
  sInf {h : ℕ | HasTreedepthLe G h}

/-- **Low-treedepth colorings** (`main.tex:783-800`): a graph class `𝒞` admits low-treedepth
colorings if there exist `f k : ℕ → ℕ` such that for every `p ≥ 1` and every finite `G ∈ 𝒞`,
there is a coloring `φ : V → Fin (k p)` where every subset of at most `p` colors induces a
subgraph of treedepth at most `f p`. -/
def AdmitsLowTreedepthColorings.{u} (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∃ (f k : ℕ → ℕ), ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G →
    ∀ p : ℕ, 1 ≤ p → ∃ φ : V → Fin (k p),
      ∀ X : Finset (Fin (k p)), X.card ≤ p →
        HasTreedepthLe (G.induce {v : V | φ v ∈ X}) (f p)

/-- Semantic characterization of `AdmitsLowTreedepthColorings`. -/
theorem admitsLowTreedepthColorings_iff.{u} {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} :
    AdmitsLowTreedepthColorings 𝒞 ↔
      ∃ (f k : ℕ → ℕ), ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G →
        ∀ p : ℕ, 1 ≤ p → ∃ φ : V → Fin (k p),
          ∀ X : Finset (Fin (k p)), X.card ≤ p →
            HasTreedepthLe (G.induce {v : V | φ v ∈ X}) (f p) :=
  Iff.rfl

/-- An **`r`-shallow minor model** of `H` in `G` (Nešetřil–Ossona de Mendez): pairwise disjoint
branch sets `B : W → Set V` with centers `c : W → V` (`c u ∈ B u`) such that every vertex in
`B u` lies at distance at most `r` from `c u` inside `G.induce (B u)`, and every edge `{u, v}`
of `H` is witnessed by an edge of `G` between `B u` and `B v`. -/
def IsShallowMinor (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (B : W → Set V) (c : W → V) (hc : ∀ u, c u ∈ B u),
    (∀ u (x : B u), ∃ p : (G.induce (B u)).Walk ⟨c u, hc u⟩ x, p.length ≤ r) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y

/-- Semantic characterization of `IsShallowMinor`. -/
theorem isShallowMinor_iff {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V} :
    IsShallowMinor r H G ↔
      ∃ (B : W → Set V) (c : W → V) (hc : ∀ u, c u ∈ B u),
        (∀ u (x : B u), ∃ p : (G.induce (B u)).Walk ⟨c u, hc u⟩ x, p.length ≤ r) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y :=
  Iff.rfl

/-- Every `r`-shallow minor is a graph minor (`SimpleGraph.IsMinor`). -/
theorem IsShallowMinor.isMinor {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsShallowMinor r H G) : IsMinor H G := by
  rcases h with ⟨B, c, hc, hrad, hdisj, hadj⟩
  refine ⟨B, fun u ↦ ⟨c u, hc u⟩, fun u ↦ ?_, hdisj, hadj⟩
  refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨c u, hc u⟩⟩
  obtain ⟨px, _⟩ := hrad u x
  obtain ⟨py, _⟩ := hrad u y
  exact px.reverse.reachable.trans py.reachable

/-- A graph class `𝒞` has **bounded expansion** (Nešetřil–Ossona de Mendez, `main.tex:804-807`)
if there is a function `d : ℕ → ℕ` such that for every `r : ℕ`, every finite `G ∈ 𝒞`, and every
finite `r`-shallow minor `H` of `G`, the average half-degree satisfies
`|E(H)| ≤ d r * |V(H)|`. -/
def HasBoundedExpansion.{u} (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∃ d : ℕ → ℕ, ∀ (r : ℕ) ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G →
    ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W), IsShallowMinor r H G →
      H.edgeSet.ncard ≤ d r * Nat.card W

/-- Semantic characterization of `HasBoundedExpansion`. -/
theorem hasBoundedExpansion_iff.{u} {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} :
    HasBoundedExpansion 𝒞 ↔
      ∃ d : ℕ → ℕ, ∀ (r : ℕ) ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G →
        ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W), IsShallowMinor r H G →
          H.edgeSet.ncard ≤ d r * Nat.card W :=
  Iff.rfl

end TreedepthAndExpansion

end Papers.arxiv_2607_13677
