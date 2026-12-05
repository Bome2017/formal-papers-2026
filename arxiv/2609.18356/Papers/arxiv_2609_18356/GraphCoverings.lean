module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
public import TauCeti.Combinatorics.Graph.Isomorphism

/-!
# Multigraph Coverings, Walk Distance, and Deck Transformations

This module formalizes the multigraph, walk distance, covering, and deck-transformation foundations
of Section 1.1 and Section 1.1.1 in Fabio Arz,
*Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*
(`arXiv:2609.18356v1`), built directly on Mathlib's multigraph carrier `Graph` and TauCeti's
multigraph isomorphism (`Graph.Iso`), walk (`Graph.Walk`), and connectivity (`Graph.Connected`)
APIs.

## Main declarations

* `Papers.arxiv_2609_18356.GraphHom`: multigraph homomorphisms `(f_V, f_E) : G → H`, together
  with `isoEquivBijectiveGraphHom` identifying `Graph.Iso G H` with bijective homomorphisms.
* `Papers.arxiv_2609_18356.vertexBoundary`: vertex boundary `∂Γ` of a subgraph `Γ ≤ G`.
* `Papers.arxiv_2609_18356.graphEdist`, `graphDist`, `setDist`, `graphDiam`: extended (`ℕ∞`) and
  natural-valued walk distances and finite-subset diameter.
* `Papers.arxiv_2609_18356.GraphCovering`: surjective multigraph homomorphisms inducing local
  bijections on incident edge sets `E_G(x) ≃ E_B(π_V(x))`.
* `Papers.arxiv_2609_18356.deckTransformations`, `GraphAut`, `deckSubgroup`,
  `projectableAutQuotientEmbedding`: deck transformations `𝒟(π) ⊆ Iso(G)` and the faithful
  quotient action `Iso_π(G_∞) / 𝒟(π) ↪ Iso(B)`.

## Source correspondence

* Section 1.1 (Definitions 1.1–1.2) and Section 1.1.1 (quotient symmetry descent) in
  `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18356

open Set Function
open scoped Graph

section GraphDefinitions

universe u₁ v₁ u₂ v₂ u₃ v₃

/-- A multigraph homomorphism `f = (f_V, f_E) : G → H` mapping actual vertices to actual vertices
and actual edges to actual edges while preserving incidence (`Definition 1.1(iii)`). -/
@[ext]
structure GraphHom {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    (G : Graph α₁ β₁) (H : Graph α₂ β₂) where
  /-- The map on actual vertices `V(G) → V(H)`. -/
  toVertex : V(G) → V(H)
  /-- The map on actual edges `E(G) → E(H)`. -/
  toEdge : E(G) → E(H)
  /-- Incidence preservation: if `e` links `x` and `y` in `G`, then `toEdge e` links
  `toVertex x` and `toVertex y` in `H`. -/
  map_isLink : ∀ {e : β₁} {x y : α₁} (h : G.IsLink e x y),
    H.IsLink (toEdge ⟨e, h.edge_mem⟩) (toVertex ⟨x, h.left_mem⟩) (toVertex ⟨y, h.right_mem⟩)

namespace GraphHom

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
variable {α₃ : Type u₃} {β₃ : Type v₃}
variable {G : Graph α₁ β₁} {H : Graph α₂ β₂} {K : Graph α₃ β₃}

/-- The identity homomorphism on a multigraph `G`. -/
def id (G : Graph α₁ β₁) : GraphHom G G where
  toVertex := _root_.id
  toEdge := _root_.id
  map_isLink h := h

@[simp]
theorem id_toVertex (G : Graph α₁ β₁) (x : V(G)) : (GraphHom.id G).toVertex x = x := rfl

@[simp]
theorem id_toEdge (G : Graph α₁ β₁) (e : E(G)) : (GraphHom.id G).toEdge e = e := rfl

/-- Composition of multigraph homomorphisms. -/
def comp (g : GraphHom H K) (f : GraphHom G H) : GraphHom G K where
  toVertex := g.toVertex ∘ f.toVertex
  toEdge := g.toEdge ∘ f.toEdge
  map_isLink h := by
    have h₁ := f.map_isLink h
    simpa only [Function.comp_apply] using g.map_isLink h₁

@[simp]
theorem comp_toVertex (g : GraphHom H K) (f : GraphHom G H) (x : V(G)) :
    (g.comp f).toVertex x = g.toVertex (f.toVertex x) := rfl

@[simp]
theorem comp_toEdge (g : GraphHom H K) (f : GraphHom G H) (e : E(G)) :
    (g.comp f).toEdge e = g.toEdge (f.toEdge e) := rfl

@[simp]
theorem id_comp (f : GraphHom G H) : (GraphHom.id H).comp f = f := by
  ext <;> simp

@[simp]
theorem comp_id (f : GraphHom G H) : f.comp (GraphHom.id G) = f := by
  ext <;> simp

theorem comp_assoc {α₄ : Type*} {β₄ : Type*} {L : Graph α₄ β₄}
    (h : GraphHom K L) (g : GraphHom H K) (f : GraphHom G H) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext <;> simp

/-- A homomorphism preserves unary edge-vertex incidence. -/
theorem map_inc (f : GraphHom G H) {e : β₁} {x : α₁} (h : G.Inc e x) :
    H.Inc (f.toEdge ⟨e, h.edge_mem⟩) (f.toVertex ⟨x, h.vertex_mem⟩) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨f.toVertex ⟨y, hy.right_mem⟩, f.map_isLink hy⟩

/-- A homomorphism preserves vertex adjacency. -/
theorem map_adj (f : GraphHom G H) {x y : α₁} (h : G.Adj x y) :
    H.Adj (f.toVertex ⟨x, h.left_mem⟩) (f.toVertex ⟨y, h.right_mem⟩) := by
  obtain ⟨e, he⟩ := h
  exact ⟨f.toEdge ⟨e, he.edge_mem⟩, f.map_isLink he⟩

/-- The induced map `E_G(x) → E_H(f_V(x))` on incident edge sets at a vertex `x ∈ V(G)`. -/
def edgeAt (f : GraphHom G H) (x : V(G)) :
    G.incidenceSet x.1 → H.incidenceSet (f.toVertex x).1 :=
  fun e ↦ ⟨(f.toEdge ⟨e.1, e.2.edge_mem⟩).1, f.map_inc e.2⟩

@[simp]
theorem edgeAt_coe (f : GraphHom G H) (x : V(G)) (e : G.incidenceSet x.1) :
    ((f.edgeAt x e : H.incidenceSet (f.toVertex x).1) : β₂) =
      (f.toEdge ⟨e.1, e.2.edge_mem⟩ : β₂) := rfl

/-- Push a walk in `G` forward along a multigraph homomorphism `f : G → H`. -/
def mapWalk (f : GraphHom G H) : {x y : α₁} → (hx : x ∈ V(G)) → (hy : y ∈ V(G)) →
    G.Walk x y → H.Walk (f.toVertex ⟨x, hx⟩).1 (f.toVertex ⟨y, hy⟩).1
  | _, _, _, _, .nil => .nil
  | _, _, _, hy, .cons e h p =>
    .cons (f.toEdge ⟨e, h.edge_mem⟩).1 (f.map_isLink h) (f.mapWalk h.right_mem hy p)

@[simp]
theorem length_mapWalk (f : GraphHom G H) {x y : α₁} (hx : x ∈ V(G)) (hy : y ∈ V(G))
    (p : G.Walk x y) : (f.mapWalk hx hy p).length = p.length := by
  induction p with
  | nil => simp [mapWalk, Graph.Walk.length_nil]
  | cons e h p ih =>
    simp [mapWalk, Graph.Walk.length_cons, ih h.right_mem hy]

end GraphHom

/-- Convert a TauCeti multigraph isomorphism `Graph.Iso G H` into a `GraphHom G H`. -/
def isoToGraphHom {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {H : Graph α₂ β₂} (φ : Graph.Iso G H) : GraphHom G H where
  toVertex := φ.vertexEquiv
  toEdge := φ.edgeEquiv
  map_isLink h := φ.map_isLink h

@[simp]
theorem isoToGraphHom_toVertex {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {H : Graph α₂ β₂} (φ : Graph.Iso G H) (x : V(G)) :
    (isoToGraphHom φ).toVertex x = φ.vertexEquiv x := rfl

@[simp]
theorem isoToGraphHom_toEdge {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {H : Graph α₂ β₂} (φ : Graph.Iso G H) (e : E(G)) :
    (isoToGraphHom φ).toEdge e = φ.edgeEquiv e := rfl

@[simp]
theorem isoToGraphHom_refl {α₁ : Type u₁} {β₁ : Type v₁} (G : Graph α₁ β₁) :
    isoToGraphHom (Graph.Iso.refl G) = GraphHom.id G := by
  ext <;> simp

@[simp]
theorem isoToGraphHom_trans {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {α₃ : Type u₃} {β₃ : Type v₃} {G : Graph α₁ β₁} {H : Graph α₂ β₂} {K : Graph α₃ β₃}
    (φ : Graph.Iso G H) (ψ : Graph.Iso H K) :
    isoToGraphHom (φ.trans ψ) = (isoToGraphHom ψ).comp (isoToGraphHom φ) := by
  ext <;> simp

theorem isoToGraphHom_injective {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {H : Graph α₂ β₂} :
    Injective (isoToGraphHom : Graph.Iso G H → GraphHom G H) := by
  intro φ ψ h
  ext x
  · exact congrArg (fun f : GraphHom G H ↦ (f.toVertex x : α₂)) h
  · exact congrArg (fun f : GraphHom G H ↦ (f.toEdge x : β₂)) h

/-- **Definition 1.1(iii) equivalence**: a multigraph homomorphism with bijective vertex and edge
maps is canonically equivalent to `Graph.Iso G H`. -/
noncomputable def isoEquivBijectiveGraphHom {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    Graph.Iso G H ≃ {f : GraphHom G H // Bijective f.toVertex ∧ Bijective f.toEdge} where
  toFun φ := ⟨isoToGraphHom φ, φ.vertexEquiv.bijective, φ.edgeEquiv.bijective⟩
  invFun f :=
    { vertexEquiv := Equiv.ofBijective f.1.toVertex f.2.1
      edgeEquiv := Equiv.ofBijective f.1.toEdge f.2.2
      map_isLink_iff := fun e x y ↦ by
        simp only [Equiv.ofBijective_apply]
        refine ⟨fun h ↦ ?_, fun h ↦ f.1.map_isLink h⟩
        obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
        have huvH := f.1.map_isLink huv
        rcases huvH.eq_and_eq_or_eq_and_eq h with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hux : (⟨u, huv.left_mem⟩ : V(G)) = x := f.2.1.1 (Subtype.ext hx)
          have hvy : (⟨v, huv.right_mem⟩ : V(G)) = y := f.2.1.1 (Subtype.ext hy)
          simpa [← hux, ← hvy] using huv
        · have huy : (⟨u, huv.left_mem⟩ : V(G)) = y := f.2.1.1 (Subtype.ext hx)
          have hvx : (⟨v, huv.right_mem⟩ : V(G)) = x := f.2.1.1 (Subtype.ext hy)
          simpa [← huy, ← hvx] using huv.symm }
  left_inv φ := by
    ext x <;> simp
  right_inv f := by
    apply Subtype.ext
    ext x <;> simp

/-- The vertex boundary `∂Γ` of a subgraph `Γ ≤ G` (`Definition 1.1(vi)`): vertices of `Γ`
adjacent in `G` to at least one vertex outside `V(Γ)`. -/
def vertexBoundary {α : Type u₁} {β : Type v₁} (Γ G : Graph α β) : Set α :=
  {x | x ∈ V(Γ) ∧ ∃ y ∈ V(G) \ V(Γ), G.Adj x y}

@[simp]
theorem mem_vertexBoundary_iff {α : Type u₁} {β : Type v₁} {Γ G : Graph α β} {x : α} :
    x ∈ vertexBoundary Γ G ↔ x ∈ V(Γ) ∧ ∃ y ∈ V(G) \ V(Γ), G.Adj x y := Iff.rfl

theorem vertexBoundary_subset {α : Type u₁} {β : Type v₁} (Γ G : Graph α β) :
    vertexBoundary Γ G ⊆ V(Γ) :=
  fun _ hx ↦ hx.1

/-- Extended walk-based graph distance `d_G(x, y) ∈ ℕ∞` (`Definition 1.1(vii)`), equal to the
minimum walk length when `x` and `y` are connected and `⊤` (`∞`) otherwise. -/
noncomputable def graphEdist {α : Type u₁} {β : Type v₁} (G : Graph α β) (x y : α) : ℕ∞ :=
  sInf (Set.range fun p : G.Walk x y ↦ (p.length : ℕ∞))

/-- Natural-valued graph distance `d_G(x, y) ∈ ℕ` (`Definition 1.1(vii)`), coinciding with
`graphEdist G x y` whenever `x` and `y` are reachable in `G`. -/
noncomputable def graphDist {α : Type u₁} {β : Type v₁} (G : Graph α β) (x y : α) : ℕ :=
  sInf (Set.range (Graph.Walk.length : G.Walk x y → ℕ))

/-- Distance `d_G(x, S)` from a vertex `x` to a subset `S ⊆ V(G)` (`Definition 1.1(vii)`). -/
noncomputable def setDist {α : Type u₁} {β : Type v₁} (G : Graph α β) (x : α) (S : Set α) : ℕ :=
  sInf (graphDist G x '' S)

/-- Diameter `diam_G(S)` of a vertex subset `S ⊆ V(G)` measured in `G` (`Definition 1.1(vii)`). -/
noncomputable def graphDiam {α : Type u₁} {β : Type v₁} (G : Graph α β) (S : Set α) : ℕ :=
  sSup ((fun p : α × α ↦ graphDist G p.1 p.2) '' (S ×ˢ S))

section DistanceAPI

variable {α : Type u₁} {β : Type v₁} {G : Graph α β}

theorem graphEdist_eq_top_of_not_nonempty_walk {x y : α} (h : IsEmpty (G.Walk x y)) :
    graphEdist G x y = ⊤ := by
  simp [graphEdist, Set.range_eq_empty_iff.mpr h]

theorem graphDist_le_length {x y : α} (p : G.Walk x y) : graphDist G x y ≤ p.length :=
  Nat.sInf_le ⟨p, rfl⟩

theorem exists_walk_length_eq_graphDist_of_nonempty {x y : α} (h : Nonempty (G.Walk x y)) :
    ∃ p : G.Walk x y, p.length = graphDist G x y :=
  Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr h)

theorem exists_walk_length_eq_graphDist {x y : α} (h : G.Reachable x y) :
    ∃ p : G.Walk x y, p.length = graphDist G x y :=
  exists_walk_length_eq_graphDist_of_nonempty (Graph.reachable_def.mp h).2

theorem coe_graphDist_eq_graphEdist {x y : α} (h : G.Reachable x y) :
    (graphDist G x y : ℕ∞) = graphEdist G x y := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact Nat.cast_le.mpr (graphDist_le_length p)
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_graphDist h
    rw [← hp]
    exact sInf_le ⟨p, rfl⟩

@[simp]
theorem graphDist_self (x : α) : graphDist G x x = 0 := by
  have h := graphDist_le_length (Graph.Walk.nil : G.Walk x x)
  rw [Graph.Walk.length_nil] at h
  exact Nat.le_zero.mp h

theorem graphDist_comm (x y : α) : graphDist G x y = graphDist G y x := by
  suffices h : ∀ a b : α, graphDist G b a ≤ graphDist G a b from (h y x).antisymm (h x y)
  intro a b
  rcases isEmpty_or_nonempty (G.Walk a b) with hab | hab
  · have hba : IsEmpty (G.Walk b a) := ⟨fun p ↦ hab.false p.reverse⟩
    simp [graphDist, Set.range_eq_empty_iff.mpr hab, Set.range_eq_empty_iff.mpr hba]
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_graphDist_of_nonempty hab
    calc graphDist G b a ≤ p.reverse.length := graphDist_le_length p.reverse
      _ = graphDist G a b := by rw [Graph.Walk.length_reverse, hp]

theorem graphDist_triangle {x y z : α} (hxy : G.Reachable x y) (hyz : G.Reachable y z) :
    graphDist G x z ≤ graphDist G x y + graphDist G y z := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_graphDist hxy
  obtain ⟨q, hq⟩ := exists_walk_length_eq_graphDist hyz
  calc graphDist G x z ≤ (p.append q).length := graphDist_le_length (p.append q)
    _ = graphDist G x y + graphDist G y z := by rw [Graph.Walk.length_append, hp, hq]

theorem graphDist_eq_zero_iff {x y : α} (h : G.Reachable x y) :
    graphDist G x y = 0 ↔ x = y := by
  refine ⟨fun hd ↦ ?_, fun hxy ↦ hxy ▸ graphDist_self x⟩
  obtain ⟨p, hp⟩ := exists_walk_length_eq_graphDist h
  exact Graph.Walk.eq_of_length_eq_zero (hp.trans hd)

private lemma graphDist_iso_le {α₁' : Type*} {β₁' : Type*} {α₂' : Type*} {β₂' : Type*}
    {G₁ : Graph α₁' β₁'} {G₂ : Graph α₂' β₂'} (ψ : Graph.Iso G₁ G₂) (u v : V(G₁)) :
    graphDist G₂ (ψ.vertexEquiv u).1 (ψ.vertexEquiv v).1 ≤ graphDist G₁ u.1 v.1 := by
  rcases isEmpty_or_nonempty (G₁.Walk u.1 v.1) with hemp | hne
  · have hemp₂ : IsEmpty (G₂.Walk (ψ.vertexEquiv u).1 (ψ.vertexEquiv v).1) := by
      refine ⟨fun q ↦ hemp.false ?_⟩
      have hq := (isoToGraphHom ψ.symm).mapWalk (ψ.vertexEquiv u).2 (ψ.vertexEquiv v).2 q
      simpa using hq
    simp [graphDist, Set.range_eq_empty_iff.mpr hemp, Set.range_eq_empty_iff.mpr hemp₂]
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_graphDist_of_nonempty hne
    calc graphDist G₂ (ψ.vertexEquiv u).1 (ψ.vertexEquiv v).1
        ≤ ((isoToGraphHom ψ).mapWalk u.2 v.2 p).length :=
          graphDist_le_length ((isoToGraphHom ψ).mapWalk u.2 v.2 p)
      _ = p.length := GraphHom.length_mapWalk _ u.2 v.2 p
      _ = graphDist G₁ u.1 v.1 := hp

theorem graphDist_iso_eq {α' : Type u₂} {β' : Type v₂} {H : Graph α' β'}
    (φ : Graph.Iso G H) (x y : V(G)) :
    graphDist H (φ.vertexEquiv x).1 (φ.vertexEquiv y).1 = graphDist G x.1 y.1 := by
  apply le_antisymm (graphDist_iso_le φ x y)
  simpa using graphDist_iso_le φ.symm (φ.vertexEquiv x) (φ.vertexEquiv y)

theorem GraphHom.graphDist_le {α' : Type u₂} {β' : Type v₂} {H : Graph α' β'}
    (f : GraphHom G H) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hr : G.Reachable x y) :
    graphDist H (f.toVertex ⟨x, hx⟩).1 (f.toVertex ⟨y, hy⟩).1 ≤ graphDist G x y := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_graphDist hr
  calc graphDist H (f.toVertex ⟨x, hx⟩).1 (f.toVertex ⟨y, hy⟩).1
      ≤ (f.mapWalk hx hy p).length := graphDist_le_length (f.mapWalk hx hy p)
    _ = p.length := f.length_mapWalk hx hy p
    _ = graphDist G x y := hp

theorem graphDist_le_graphDiam {S : Set α} (hS : S.Finite) {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) : graphDist G x y ≤ graphDiam G S := by
  apply le_csSup
  · exact ((hS.prod hS).image _).bddAbove
  · exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem setDist_le_graphDist {S : Set α} {x y : α} (hy : y ∈ S) :
    setDist G x S ≤ graphDist G x y :=
  Nat.sInf_le ⟨y, hy, rfl⟩

theorem exists_mem_setDist_eq {S : Set α} (hS : S.Nonempty) (x : α) :
    ∃ y ∈ S, graphDist G x y = setDist G x S := by
  have hmem := Nat.sInf_mem (hS.image (graphDist G x))
  rcases hmem with ⟨y, hy, heq⟩
  exact ⟨y, hy, heq⟩

/-- Any walk in `G` from a vertex `x ∈ V(Γ)` to a vertex `y ∈ V(G) \ V(Γ)` passes through some
boundary vertex `z ∈ ∂Γ` via a prefix walk of strictly smaller length. -/
theorem walk_exists_vertexBoundary_lt_length {Γ : Graph α β} {x y : α}
    (hx : x ∈ V(Γ)) (hyG : y ∈ V(G)) (hyΓ : y ∉ V(Γ)) (p : G.Walk x y) :
    ∃ z ∈ vertexBoundary Γ G, ∃ q : G.Walk x z, q.length < p.length := by
  induction p with
  | nil => exact (hyΓ hx).elim
  | @cons u v w e h q ih =>
    by_cases hv : v ∈ V(Γ)
    · obtain ⟨z, hz, r, hlt⟩ := ih hv hyG hyΓ
      refine ⟨z, hz, .cons e h r, ?_⟩
      rw [Graph.Walk.length_cons, Graph.Walk.length_cons]
      omega
    · refine ⟨u, ⟨hx, v, ⟨h.right_mem, hv⟩, h.adj⟩, .nil, ?_⟩
      rw [Graph.Walk.length_nil, Graph.Walk.length_cons]
      omega

/-- If `x ∈ V(Γ)` and `y ∈ V(G) \ V(Γ)` are connected in `G`, then `d_G(x, ∂Γ) < d_G(x, y)`. -/
theorem setDist_vertexBoundary_lt_graphDist {Γ : Graph α β} {x y : α}
    (hx : x ∈ V(Γ)) (hy : y ∈ V(G) \ V(Γ)) (hr : G.Reachable x y) :
    setDist G x (vertexBoundary Γ G) < graphDist G x y := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_graphDist hr
  obtain ⟨z, hz, q, hlt⟩ := walk_exists_vertexBoundary_lt_length hx hy.1 hy.2 p
  exact (setDist_le_graphDist hz).trans_lt ((graphDist_le_length q).trans_lt (hp ▸ hlt))

end DistanceAPI

end GraphDefinitions

section CoveringTheory

universe u₁ v₁ u₂ v₂

/-- A multigraph covering `π : G → B` (`Definition 1.2`): a surjective multigraph homomorphism
such that at every vertex `x ∈ V(G)`, the induced map `E_G(x) → E_B(π_V(x))` is a bijection. -/
structure GraphCovering {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) : Prop where
  /-- Surjectivity on vertices. -/
  surj_vertex : Surjective π.toVertex
  /-- Surjectivity on edges. -/
  surj_edge : Surjective π.toEdge
  /-- Local edge bijection at every vertex of `G`. -/
  bijective_edgeAt : ∀ x : V(G), Bijective (π.edgeAt x)

/-- Local incident-edge equivalence `E_G(x) ≃ E_B(π_V(x))` of a graph covering `π : G → B`. -/
noncomputable def GraphCovering.edgeAtEquiv {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {G : Graph α₁ β₁} {B : Graph α₂ β₂}
    {π : GraphHom G B} (hπ : GraphCovering π) (x : V(G)) :
    G.incidenceSet x.1 ≃ B.incidenceSet (π.toVertex x).1 :=
  Equiv.ofBijective (π.edgeAt x) (hπ.bijective_edgeAt x)

@[simp]
theorem GraphCovering.edgeAtEquiv_apply {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {G : Graph α₁ β₁} {B : Graph α₂ β₂}
    {π : GraphHom G B} (hπ : GraphCovering π) (x : V(G)) (e : G.incidenceSet x.1) :
    hπ.edgeAtEquiv x e = π.edgeAt x e := by
  simp [GraphCovering.edgeAtEquiv]

@[simp]
theorem GraphCovering.toEdge_edgeAtEquiv_symm {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {G : Graph α₁ β₁} {B : Graph α₂ β₂}
    {π : GraphHom G B} (hπ : GraphCovering π) (x : V(G))
    (eB : B.incidenceSet (π.toVertex x).1) :
    π.toEdge ⟨(hπ.edgeAtEquiv x |>.symm eB).1, (hπ.edgeAtEquiv x |>.symm eB).2.edge_mem⟩ =
      ⟨eB.1, eB.2.edge_mem⟩ := by
  apply Subtype.ext
  have h := (hπ.edgeAtEquiv x).apply_symm_apply eB
  rw [GraphCovering.edgeAtEquiv_apply] at h
  exact congrArg (Subtype.val : B.incidenceSet (π.toVertex x).1 → β₂) h

/-- The identity homomorphism is a graph covering. -/
theorem graphCovering_id {α : Type u₁} {β : Type v₁} (G : Graph α β) :
    GraphCovering (GraphHom.id G) where
  surj_vertex := Function.surjective_id
  surj_edge := Function.surjective_id
  bijective_edgeAt _ := Function.bijective_id

/-- Composition of graph coverings is a graph covering. -/
theorem GraphCovering.comp {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {α₃ : Type*} {β₃ : Type*} {G : Graph α₁ β₁} {H : Graph α₂ β₂} {K : Graph α₃ β₃}
    {ψ : GraphHom H K} {φ : GraphHom G H} (hψ : GraphCovering ψ) (hφ : GraphCovering φ) :
    GraphCovering (ψ.comp φ) where
  surj_vertex := hψ.surj_vertex.comp hφ.surj_vertex
  surj_edge := hψ.surj_edge.comp hφ.surj_edge
  bijective_edgeAt x := (hψ.bijective_edgeAt (φ.toVertex x)).comp (hφ.bijective_edgeAt x)

/-- A deck transformation of a covering `π : G → B` (`Definition 1.2`) is an automorphism
`h ∈ Iso(G)` commuting with `π`. -/
def IsDeckTransformation {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) (h : Graph.Iso G G) : Prop :=
  π.comp (isoToGraphHom h) = π

/-- The set of all deck transformations `𝒟(π) ⊆ Iso(G)` (`Definition 1.2`). -/
def deckTransformations {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) : Set (Graph.Iso G G) :=
  {h | IsDeckTransformation π h}

@[simp]
theorem mem_deckTransformations_iff {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} {h : Graph.Iso G G} :
    h ∈ deckTransformations π ↔ π.comp (isoToGraphHom h) = π := Iff.rfl

theorem refl_mem_deckTransformations {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) :
    Graph.Iso.refl G ∈ deckTransformations π := by
  rw [mem_deckTransformations_iff, isoToGraphHom_refl, GraphHom.comp_id]

theorem trans_mem_deckTransformations {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} {h₁ h₂ : Graph.Iso G G}
    (hh₁ : h₁ ∈ deckTransformations π) (hh₂ : h₂ ∈ deckTransformations π) :
    h₁.trans h₂ ∈ deckTransformations π := by
  rw [mem_deckTransformations_iff] at hh₁ hh₂ ⊢
  rw [isoToGraphHom_trans, ← GraphHom.comp_assoc, hh₂, hh₁]

theorem symm_mem_deckTransformations {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} {h : Graph.Iso G G}
    (hh : h ∈ deckTransformations π) :
    h.symm ∈ deckTransformations π := by
  rw [mem_deckTransformations_iff] at hh ⊢
  calc π.comp (isoToGraphHom h.symm)
      = (π.comp (isoToGraphHom h)).comp (isoToGraphHom h.symm) := by rw [hh]
    _ = π.comp ((isoToGraphHom h).comp (isoToGraphHom h.symm)) := by rw [GraphHom.comp_assoc]
    _ = π.comp (isoToGraphHom (h.symm.trans h)) := by rw [isoToGraphHom_trans]
    _ = π := by simp

/-- The automorphism group `Iso(G)` of a multigraph `G`, with multiplication `(g * h)(x) = g(h(x))`
so that `isoToGraphHom (g * h) = (isoToGraphHom g).comp (isoToGraphHom h)`. -/
@[ext]
structure GraphAut {α : Type u₁} {β : Type v₁} (G : Graph α β) where
  /-- Underlying multigraph automorphism in `Graph.Iso G G`. -/
  toIso : Graph.Iso G G

namespace GraphAut

variable {α : Type u₁} {β : Type v₁} {G : Graph α β}

instance instGroup : Group (GraphAut G) where
  one := ⟨Graph.Iso.refl G⟩
  mul g h := ⟨h.toIso.trans g.toIso⟩
  inv g := ⟨g.toIso.symm⟩
  mul_assoc f g h := by
    ext : 1
    exact (Graph.Iso.trans_assoc h.toIso g.toIso f.toIso).symm
  one_mul g := by
    ext : 1
    exact Graph.Iso.trans_refl g.toIso
  mul_one g := by
    ext : 1
    exact Graph.Iso.refl_trans g.toIso
  inv_mul_cancel g := by
    ext : 1
    exact Graph.Iso.self_trans_symm g.toIso

@[simp]
theorem one_toIso : (1 : GraphAut G).toIso = Graph.Iso.refl G := rfl

@[simp]
theorem mul_toIso (g h : GraphAut G) : (g * h).toIso = h.toIso.trans g.toIso := rfl

@[simp]
theorem inv_toIso (g : GraphAut G) : g⁻¹.toIso = g.toIso.symm := rfl

end GraphAut

/-- The subgroup `𝒟(π) ≤ Iso(G)` of deck transformations of `π : G → B` (`Definition 1.2`). -/
def deckSubgroup {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) : Subgroup (GraphAut G) where
  carrier := {g | g.toIso ∈ deckTransformations π}
  one_mem' := refl_mem_deckTransformations π
  mul_mem' hg hh := trans_mem_deckTransformations hh hg
  inv_mem' hg := symm_mem_deckTransformations hg

@[simp]
theorem mem_deckSubgroup_iff {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} {g : GraphAut G} :
    g ∈ deckSubgroup π ↔ π.comp (isoToGraphHom g.toIso) = π := Iff.rfl

/-- Predicate that `g ∈ GraphAut G` descends along `π : G → B` to some `s ∈ GraphAut B`
satisfying `s ∘ π = π ∘ g` (`Section 1.1.1`). -/
def IsProjectableAut {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) (g : GraphAut G) : Prop :=
  ∃ s : GraphAut B, (isoToGraphHom s.toIso).comp π = π.comp (isoToGraphHom g.toIso)

/-- The subgroup of automorphisms `g ∈ Iso(G)` that descend along a covering `π : G → B`
(`Section 1.1.1`). -/
def projectableAutSubgroup {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B) : Subgroup (GraphAut G) where
  carrier := {g | IsProjectableAut π g}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    refine ⟨s₁ * s₂, ?_⟩
    simp only [GraphAut.mul_toIso, isoToGraphHom_trans]
    rw [GraphHom.comp_assoc, hs₂, ← GraphHom.comp_assoc, hs₁, GraphHom.comp_assoc]
  inv_mem' := by
    rintro g ⟨s, hs⟩
    refine ⟨s⁻¹, ?_⟩
    ext x
    · simp only [GraphHom.comp_toVertex, isoToGraphHom_toVertex, GraphAut.inv_toIso,
        Graph.Iso.symm_vertexEquiv]
      apply congrArg (Subtype.val : V(B) → α₂)
      apply s.toIso.vertexEquiv.injective
      simp only [Equiv.apply_symm_apply]
      have hx := congrArg (fun f : GraphHom G B ↦ f.toVertex (g.toIso.vertexEquiv.symm x)) hs
      simpa using hx.symm
    · simp only [GraphHom.comp_toEdge, isoToGraphHom_toEdge, GraphAut.inv_toIso,
        Graph.Iso.symm_edgeEquiv]
      apply congrArg (Subtype.val : E(B) → β₂)
      apply s.toIso.edgeEquiv.injective
      simp only [Equiv.apply_symm_apply]
      have he := congrArg (fun f : GraphHom G B ↦ f.toEdge (g.toIso.edgeEquiv.symm x)) hs
      simpa using he.symm

private lemma graphAut_eq_of_comp_eq {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} (hπ : GraphCovering π)
    {s₁ s₂ : GraphAut B}
    (h : (isoToGraphHom s₁.toIso).comp π = (isoToGraphHom s₂.toIso).comp π) :
    s₁ = s₂ := by
  apply GraphAut.ext
  apply isoToGraphHom_injective
  ext x
  · obtain ⟨u, rfl⟩ := hπ.surj_vertex x
    exact congrArg (Subtype.val : V(B) → α₂) (congrArg (fun f : GraphHom G B ↦ f.toVertex u) h)
  · obtain ⟨e, rfl⟩ := hπ.surj_edge x
    exact congrArg (Subtype.val : E(B) → β₂) (congrArg (fun f : GraphHom G B ↦ f.toEdge e) h)

/-- Selected base automorphism for a projectable automorphism `g ∈ projectableAutSubgroup π`. -/
noncomputable def descendAut {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B)
    (g : projectableAutSubgroup π) : GraphAut B :=
  Classical.choose
    (show ∃ s : GraphAut B, (isoToGraphHom s.toIso).comp π = π.comp (isoToGraphHom g.1.toIso)
      from g.2)

theorem descendAut_spec {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} (π : GraphHom G B)
    (g : projectableAutSubgroup π) :
    (isoToGraphHom (descendAut π g).toIso).comp π = π.comp (isoToGraphHom g.1.toIso) :=
  Classical.choose_spec
    (show ∃ s : GraphAut B, (isoToGraphHom s.toIso).comp π = π.comp (isoToGraphHom g.1.toIso)
      from g.2)

/-- For a covering `π : G → B`, every projectable automorphism `g ∈ projectableAutSubgroup π`
induces a unique base automorphism `descendAutHom hπ g ∈ GraphAut B` satisfying `s ∘ π = π ∘ g`
(`Section 1.1.1`). -/
noncomputable def descendAutHom {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} (hπ : GraphCovering π) :
    projectableAutSubgroup π →* GraphAut B where
  toFun := descendAut π
  map_one' := by
    apply graphAut_eq_of_comp_eq hπ
    simpa using descendAut_spec π 1
  map_mul' g₁ g₂ := by
    apply graphAut_eq_of_comp_eq hπ
    calc (isoToGraphHom (descendAut π (g₁ * g₂)).toIso).comp π
        = π.comp (isoToGraphHom (g₁ * g₂).1.toIso) := descendAut_spec π (g₁ * g₂)
      _ = (π.comp (isoToGraphHom g₁.1.toIso)).comp (isoToGraphHom g₂.1.toIso) := by
          simp [Subgroup.coe_mul, GraphAut.mul_toIso, isoToGraphHom_trans, GraphHom.comp_assoc]
      _ = ((isoToGraphHom (descendAut π g₁).toIso).comp π).comp (isoToGraphHom g₂.1.toIso) := by
          rw [← descendAut_spec π g₁]
      _ = (isoToGraphHom (descendAut π g₁).toIso).comp (π.comp (isoToGraphHom g₂.1.toIso)) := by
          rw [GraphHom.comp_assoc]
      _ = (isoToGraphHom (descendAut π g₁).toIso).comp
            ((isoToGraphHom (descendAut π g₂).toIso).comp π) := by
          rw [← descendAut_spec π g₂]
      _ = (isoToGraphHom (descendAut π g₁ * descendAut π g₂).toIso).comp π := by
          simp [GraphAut.mul_toIso, isoToGraphHom_trans, GraphHom.comp_assoc]

theorem descendAutHom_spec {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} (hπ : GraphCovering π)
    (g : projectableAutSubgroup π) :
    (isoToGraphHom (descendAutHom hπ g).toIso).comp π = π.comp (isoToGraphHom g.1.toIso) :=
  descendAut_spec π g

theorem ker_descendAutHom_eq_deck {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} (hπ : GraphCovering π)
    (g : projectableAutSubgroup π) :
    g ∈ (descendAutHom hπ).ker ↔ g.1 ∈ deckSubgroup π := by
  rw [MonoidHom.mem_ker]
  have hspec := descendAutHom_spec hπ g
  constructor
  · intro h1
    rw [h1] at hspec
    change π.comp (isoToGraphHom g.1.toIso) = π
    simpa using hspec.symm
  · intro hdeck
    apply graphAut_eq_of_comp_eq hπ
    have hdeck' : π.comp (isoToGraphHom g.1.toIso) = π := hdeck
    rw [hspec, hdeck']
    simp

/-- The faithful embedding `Iso_π(G_∞) / 𝒟(π) ↪ Iso(B)` (`Section 1.1.1`). -/
noncomputable def projectableAutQuotientEmbedding
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} (hπ : GraphCovering π) :
    (projectableAutSubgroup π ⧸ (descendAutHom hπ).ker) →* GraphAut B :=
  QuotientGroup.kerLift (descendAutHom hπ)

theorem projectableAutQuotientEmbedding_injective
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α₁ β₁} {B : Graph α₂ β₂} {π : GraphHom G B} (hπ : GraphCovering π) :
    Injective (projectableAutQuotientEmbedding hπ) :=
  QuotientGroup.kerLift_injective (descendAutHom hπ)

end CoveringTheory

end Papers.arxiv_2609_18356
