module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Girth

/-!
# Unoriented Berge Cycles and Cycle Counts

This module develops unoriented Berge cycles `BergeCycle H`, the `2`-cycle constructor
`BergeCycle.twoCycle`, the cycle count `cycleCount H`, and hypergraph isomorphism bijections
`Iso.bergeCycleEquiv` in Lean with standard axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `walkCycleInc`, `BergeCycle`, `BergeCycle.ofWalk`, `BergeCycle.edgeSet`,
  `BergeCycle.traceVerts`, `BergeCycle.vertexSet`, `BergeCycle.length`, `BergeCycle.toHypergraph`,
  `BergeCycle.ofSubhypergraph`, `BergeCycle.twoCycle`, `BergeCycle.twoCycle_ne_of_ne`,
  `BergeCycle.finite`.
- `cycleCount`, `isEmpty_bergeCycle_iff_isAcyclic`, `cycleCount_pos_iff_nonempty`,
  `cycleCount_eq_zero_iff_isAcyclic`, `Iso.isCycle_walkMap`, `Iso.bergeCycleEquiv`,
  `Iso.cycleCount_eq`.

## Source correspondence

- `MatchingII-pert20260514.tex`, Section 1.2 (lines 209–218) and
  Section 2.1 (line 866).

## Formalization notes

None.
-/

public section

open Hypergraph

namespace Papers.arxiv_2605_14882

section BergeCycles

variable {V W : Type*}

/-- The set of vertex-hyperedge incidence pairs `(v, e)` traversed by a Berge walk `w`. -/
@[expose, nolint defsWithUnderscore]
def walkCycleInc {H : Hypergraph V} : ∀ {u v : V}, H.Walk u v → Set (V × Set V)
  | _, _, .nil _ => ∅
  | u, _, @Walk.cons _ _ _ v' _ e _ _ _ _ p => {(u, e), (v', e)} ∪ walkCycleInc p

lemma walkCycleInc_def {H : Hypergraph V} {u v : V} (w : H.Walk u v) :
    walkCycleInc w = match w with
      | .nil _ => ∅
      | @Walk.cons _ _ _ v' _ e _ _ _ _ p => {(u, e), (v', e)} ∪ walkCycleInc p := by
  cases w <;> rfl

@[simp, grind =] theorem walkCycleInc_nil {H : Hypergraph V} {u : V} (hu : u ∈ V(H)) :
    walkCycleInc (Walk.nil hu : H.Walk u u) = ∅ := rfl
@[simp, grind =] theorem walkCycleInc_cons {H : Hypergraph V} {u v' v : V} (e : Set V)
    (he : e ∈ E(H)) (hu : u ∈ e) (hv' : v' ∈ e) (hne : u ≠ v') (p : H.Walk v' v) :
    walkCycleInc (Walk.cons e he hu hv' hne p) = {(u, e), (v', e)} ∪ walkCycleInc p := rfl
@[simp, grind =] theorem walkCycleInc_ofSubhypergraph {H₁ H₂ : Hypergraph V}
    (hsub : H₁.IsSubhypergraph H₂) {u v : V} (w : H₁.Walk u v) :
    walkCycleInc (w.ofSubhypergraph hsub) = walkCycleInc w := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ _ p ih =>
    change {(_, _), (_, _)} ∪ walkCycleInc (p.ofSubhypergraph hsub) = _
    rw [ih]; rfl

private lemma mem_walkCycleInc_sub {H : Hypergraph V} {u v : V} (w : H.Walk u v)
    {x : V} {e : Set V} (h : (x, e) ∈ walkCycleInc w) : x ∈ w.vertices ∧ e ∈ w.edges ∧ x ∈ e := by
  induction w with
  | nil _ => simp at h
  | @cons a b _ e' _ ha hb _ p ih =>
    simp only [walkCycleInc_cons, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hp
    · exact ⟨by simp, by simp, ha⟩
    · exact ⟨by simp [p.start_mem_vertices], by simp, hb⟩
    · obtain ⟨hxv, hee, hxe⟩ := ih hp; exact ⟨by simp [hxv], by simp [hee], hxe⟩

private lemma exists_mem_walkCycleInc_of_mem_edges {H : Hypergraph V} {u v : V} (w : H.Walk u v)
    {e : Set V} (he : e ∈ w.edges) : ∃ x, (x, e) ∈ walkCycleInc w := by
  induction w with
  | nil _ => simp at he
  | @cons a _ _ e' _ _ _ _ p ih =>
    exact (List.mem_cons.mp he).elim (fun h ↦ ⟨a, by simp [h]⟩)
      fun hp ↦ let ⟨x, hx⟩ := ih hp; ⟨x, Set.mem_union_right _ hx⟩

private lemma exists_mem_walkCycleInc_of_mem_vertices {H : Hypergraph V} {u v : V}
    (w : H.Walk u v) (hlen : 1 ≤ w.length) {x : V} (hx : x ∈ w.vertices) :
    ∃ e, (x, e) ∈ walkCycleInc w := by
  induction w with
  | nil _ => simp at hlen
  | @cons a b _ e' _ _ _ _ p ih =>
    rcases List.mem_cons.mp hx with rfl | hxp
    · exact ⟨e', by simp⟩
    · cases p with
      | nil _ => simp only [Walk.vertices_nil, List.mem_singleton] at hxp; exact ⟨e', by simp [hxp]⟩
      | cons _ _ _ _ _ _ =>
        obtain ⟨e, he⟩ := ih (Nat.succ_pos _) hxp; exact ⟨e, Set.mem_union_right _ he⟩

/-- An unoriented *Berge cycle* in `H`, represented canonically by the set `inc` of basic
vertex-hyperedge incidence pairs traversed by a closed Berge cycle walk. -/
@[ext] structure BergeCycle (H : Hypergraph V) where
  /-- The set of traversed `(basic vertex, hyperedge)` incidence pairs. -/
  inc : Set (V × Set V)
  /-- Witness that `inc` arises from a closed Berge cycle walk in `H`. -/
  exists_walk : ∃ (u : V) (w : H.Walk u u), w.IsCycle ∧ walkCycleInc w = inc

attribute [nolint defsWithUnderscore] BergeCycle.inc

namespace BergeCycle

variable {H H₁ H₂ : Hypergraph V}

/-- Constructs an unoriented `BergeCycle H` from a closed Berge cycle walk `w : H.Walk u u`. -/
@[expose, nolint defsWithUnderscore]
def ofWalk {u : V} (w : H.Walk u u) (hw : w.IsCycle) : BergeCycle H :=
  ⟨walkCycleInc w, u, w, hw, rfl⟩
lemma ofWalk_def {u : V} (w : H.Walk u u) (hw : w.IsCycle) :
    ofWalk w hw = ⟨walkCycleInc w, u, w, hw, rfl⟩ := rfl
@[simp, grind =] theorem ofWalk_inc {u : V} (w : H.Walk u u) (hw : w.IsCycle) :
    (ofWalk w hw).inc = walkCycleInc w := rfl

/-- The hyperedge set `E(C)` of an unoriented Berge cycle `C`. -/
@[expose, nolint defsWithUnderscore]
def edgeSet (C : BergeCycle H) : Set (Set V) := {e | ∃ v, (v, e) ∈ C.inc}
lemma edgeSet_def (C : BergeCycle H) : C.edgeSet = {e | ∃ v, (v, e) ∈ C.inc} := rfl
@[simp, grind =] theorem mem_edgeSet_iff {C : BergeCycle H} {e : Set V} :
    e ∈ C.edgeSet ↔ ∃ v, (v, e) ∈ C.inc := Iff.rfl

/-- The set of basic trace vertices `v₁, ..., v_ℓ` of an unoriented Berge cycle `C`. -/
@[expose, nolint defsWithUnderscore]
def traceVerts (C : BergeCycle H) : Set V := {v | ∃ e, (v, e) ∈ C.inc}
lemma traceVerts_def (C : BergeCycle H) : C.traceVerts = {v | ∃ e, (v, e) ∈ C.inc} := rfl
@[simp, grind =] theorem mem_traceVerts_iff {C : BergeCycle H} {v : V} :
    v ∈ C.traceVerts ↔ ∃ e, (v, e) ∈ C.inc := Iff.rfl

/-- The full vertex set `V(C) = ⋃₀ C.edgeSet` of an unoriented Berge cycle `C`. -/
@[expose, nolint defsWithUnderscore]
def vertexSet (C : BergeCycle H) : Set V := ⋃₀ C.edgeSet
lemma vertexSet_def (C : BergeCycle H) : C.vertexSet = ⋃₀ C.edgeSet := rfl
@[simp, grind =] theorem mem_vertexSet_iff {C : BergeCycle H} {v : V} :
    v ∈ C.vertexSet ↔ ∃ e ∈ C.edgeSet, v ∈ e := Set.mem_sUnion

/-- The length (number of hyperedges) of an unoriented Berge cycle `C`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def length (C : BergeCycle H) : ℕ := C.edgeSet.ncard
lemma length_def (C : BergeCycle H) : C.length = C.edgeSet.ncard := rfl

/-- The edge-induced subhypergraph `H.edgeInduce C.edgeSet` viewing `C` as a hypergraph. -/
@[expose, nolint defsWithUnderscore]
def toHypergraph (C : BergeCycle H) : Hypergraph V := H.edgeInduce C.edgeSet
lemma toHypergraph_def (C : BergeCycle H) : C.toHypergraph = H.edgeInduce C.edgeSet := rfl

@[simp, grind =] theorem edgeSet_ofWalk {u : V} (w : H.Walk u u) (hw : w.IsCycle) :
    (ofWalk w hw).edgeSet = {e | e ∈ w.edges} := by
  ext e; simp only [mem_edgeSet_iff, ofWalk_inc, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h⟩ ↦ (mem_walkCycleInc_sub w h).2.1, exists_mem_walkCycleInc_of_mem_edges w⟩

@[simp, grind =] theorem traceVerts_ofWalk {u : V} (w : H.Walk u u) (hw : w.IsCycle) :
    (ofWalk w hw).traceVerts = {v | v ∈ w.vertices} := by
  ext v; simp only [mem_traceVerts_iff, ofWalk_inc, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h⟩ ↦ (mem_walkCycleInc_sub w h).1,
    exists_mem_walkCycleInc_of_mem_vertices w (by have := hw.1; omega)⟩

theorem exists_eq_ofWalk (C : BergeCycle H) :
    ∃ (u : V) (w : H.Walk u u) (hw : w.IsCycle), C = ofWalk w hw :=
  let ⟨u, w, hw, hinc⟩ := C.exists_walk; ⟨u, w, hw, BergeCycle.ext hinc.symm⟩

theorem mem_of_mem_inc (C : BergeCycle H) {v : V} {e : Set V} (h : (v, e) ∈ C.inc) :
    v ∈ e ∧ v ∈ C.traceVerts ∧ e ∈ C.edgeSet :=
  let ⟨_, w, _, hinc⟩ := C.exists_walk; ⟨(mem_walkCycleInc_sub w (hinc ▸ h)).2.2, ⟨e, h⟩, ⟨v, h⟩⟩

theorem finite_edgeSet (C : BergeCycle H) : C.edgeSet.Finite := by
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩; rw [edgeSet_ofWalk]; exact w.edges.finite_toSet
theorem finite_traceVerts (C : BergeCycle H) : C.traceVerts.Finite := by
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
  rw [traceVerts_ofWalk]; exact w.vertices.finite_toSet

@[simp, grind =] theorem length_ofWalk {u : V} (w : H.Walk u u) (hw : w.IsCycle) :
    (ofWalk w hw).length = w.length := by
  classical
  rw [length_def, edgeSet_ofWalk]
  have hfin : {e | e ∈ w.edges} = (w.edges.toFinset : Set (Set V)) := by ext; simp
  rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hw.2.2, w.length_edges]

theorem two_le_length (C : BergeCycle H) : 2 ≤ C.length := by
  rcases C.exists_eq_ofWalk with ⟨_, _, hw, rfl⟩; simpa using hw.1
theorem edgeSet_subset (C : BergeCycle H) : C.edgeSet ⊆ E(H) := by
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
  rw [edgeSet_ofWalk]; exact fun _ he ↦ w.mem_edgeSet_of_mem_edges he
theorem traceVerts_subset_vertexSet (C : BergeCycle H) : C.traceVerts ⊆ C.vertexSet :=
  fun v ⟨e, h⟩ ↦ Set.mem_sUnion.mpr ⟨e, ⟨v, h⟩, (C.mem_of_mem_inc h).1⟩
theorem vertexSet_subset (C : BergeCycle H) : C.vertexSet ⊆ V(H) :=
  fun _ ⟨_, he, hve⟩ ↦ H.mem_vertexSet_of_mem_edgeSet (C.edgeSet_subset he) hve
theorem inc_subset_prod (C : BergeCycle H) : C.inc ⊆ V(H) ×ˢ E(H) := fun ⟨_, _⟩ h ↦
  let ⟨hve, _, he⟩ := C.mem_of_mem_inc h
  ⟨H.mem_vertexSet_of_mem_edgeSet (C.edgeSet_subset he) hve, C.edgeSet_subset he⟩
@[simp, grind =] theorem toHypergraph_vertexSet (C : BergeCycle H) :
    V(C.toHypergraph) = C.vertexSet := (H.edgeInduce_eq_of_subset C.edgeSet_subset).1
@[simp, grind =] theorem toHypergraph_edgeSet (C : BergeCycle H) :
    E(C.toHypergraph) = C.edgeSet := (H.edgeInduce_eq_of_subset C.edgeSet_subset).2
theorem isSubhypergraph_toHypergraph (C : BergeCycle H) : C.toHypergraph.IsSubhypergraph H :=
  H.isSubhypergraph_edgeInduce C.edgeSet
@[simp, grind =] theorem toHypergraph_size (C : BergeCycle H) : C.toHypergraph.size = C.length := by
  rw [Hypergraph.size_def, toHypergraph_edgeSet, length_def]

@[simp, grind =] theorem ncard_traceVerts (C : BergeCycle H) : C.traceVerts.ncard = C.length := by
  classical
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩; rw [traceVerts_ofWalk, length_ofWalk]
  have htail : {v | v ∈ w.vertices} = (w.vertices.tail.toFinset : Set V) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    rw [w.vertices_eq_cons_tail, List.mem_cons]; refine ⟨?_, Or.inr⟩; rintro (rfl | hx)
    · cases w with | nil _ => simp at hw | cons _ _ _ _ _ p => simpa using p.end_mem_vertices
    · exact hx
  rw [htail, Set.ncard_coe_finset, List.toFinset_card_of_nodup hw.2.1]
  have hlen := w.length_vertices; rw [w.vertices_eq_cons_tail, List.length_cons] at hlen; omega

/-- Transport a `BergeCycle` along a subhypergraph inclusion `H₁.IsSubhypergraph H₂`. -/
@[expose, nolint defsWithUnderscore]
def ofSubhypergraph (hsub : H₁.IsSubhypergraph H₂) (C : BergeCycle H₁) : BergeCycle H₂ :=
  ⟨C.inc, let ⟨u, w, hw, hinc⟩ := C.exists_walk
    ⟨u, w.ofSubhypergraph hsub, hw.ofSubhypergraph hsub,
      (walkCycleInc_ofSubhypergraph hsub w).trans hinc⟩⟩

@[simp, grind =] theorem ofSubhypergraph_inc (hsub : H₁.IsSubhypergraph H₂) (C : BergeCycle H₁) :
    (C.ofSubhypergraph hsub).inc = C.inc := rfl
@[simp, grind =] theorem ofSubhypergraph_edgeSet (hsub : H₁.IsSubhypergraph H₂)
    (C : BergeCycle H₁) : (C.ofSubhypergraph hsub).edgeSet = C.edgeSet := rfl
@[simp, grind =] theorem ofSubhypergraph_traceVerts (hsub : H₁.IsSubhypergraph H₂)
    (C : BergeCycle H₁) : (C.ofSubhypergraph hsub).traceVerts = C.traceVerts := rfl
@[simp, grind =] theorem ofSubhypergraph_vertexSet (hsub : H₁.IsSubhypergraph H₂)
    (C : BergeCycle H₁) : (C.ofSubhypergraph hsub).vertexSet = C.vertexSet := rfl
@[simp, grind =] theorem ofSubhypergraph_length (hsub : H₁.IsSubhypergraph H₂) (C : BergeCycle H₁) :
    (C.ofSubhypergraph hsub).length = C.length := rfl
theorem ofSubhypergraph_injective (hsub : H₁.IsSubhypergraph H₂) :
    Function.Injective (ofSubhypergraph hsub) :=
  fun _ _ h ↦ BergeCycle.ext (congrArg (fun D : BergeCycle H₂ ↦ D.inc) h)

/-- The `2`-cycle `(u, e₁, v, e₂, u)` determined by `u ≠ v` in `e₁ ∩ e₂` and `e₁ ≠ e₂` in `E(H)`. -/
@[expose, nolint defsWithUnderscore]
def twoCycle {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂)
    (huv : u ≠ v) (he : e₁ ≠ e₂) : BergeCycle H :=
  ofWalk (Walk.cons e₁ he₁ hu₁ hv₁ huv
    (Walk.cons e₂ he₂ hv₂ hu₂ huv.symm (Walk.nil (H.mem_vertexSet_of_mem_edgeSet he₁ hu₁))))
    (Walk.isCycle_iff.mpr ⟨by simp, by simp [huv.symm], by simp [he]⟩)
lemma twoCycle_def {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) (huv : u ≠ v) (he : e₁ ≠ e₂) :
    twoCycle he₁ he₂ hu₁ hv₁ hu₂ hv₂ huv he = ofWalk (Walk.cons e₁ he₁ hu₁ hv₁ huv
      (Walk.cons e₂ he₂ hv₂ hu₂ huv.symm (Walk.nil (H.mem_vertexSet_of_mem_edgeSet he₁ hu₁))))
      (Walk.isCycle_iff.mpr ⟨by simp, by simp [huv.symm], by simp [he]⟩) := rfl
@[simp, grind =] theorem twoCycle_inc {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) (huv : u ≠ v) (he : e₁ ≠ e₂) :
    (twoCycle he₁ he₂ hu₁ hv₁ hu₂ hv₂ huv he).inc = {(u, e₁), (v, e₁), (u, e₂), (v, e₂)} := by
  rw [twoCycle_def, ofWalk_inc]; ext
  simp only [walkCycleInc_cons, walkCycleInc_nil, Set.union_empty, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
@[simp, grind =] theorem twoCycle_edgeSet {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H))
    (he₂ : e₂ ∈ E(H)) (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂)
    (huv : u ≠ v) (he : e₁ ≠ e₂) :
    (twoCycle he₁ he₂ hu₁ hv₁ hu₂ hv₂ huv he).edgeSet = {e₁, e₂} := by
  rw [twoCycle_def, edgeSet_ofWalk]; ext; simp
@[simp, grind =] theorem twoCycle_traceVerts {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H))
    (he₂ : e₂ ∈ E(H)) (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂)
    (huv : u ≠ v) (he : e₁ ≠ e₂) :
    (twoCycle he₁ he₂ hu₁ hv₁ hu₂ hv₂ huv he).traceVerts = {u, v} := by
  rw [twoCycle_def, traceVerts_ofWalk]; ext; simp; tauto
@[simp, grind =] theorem twoCycle_vertexSet {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H))
    (he₂ : e₂ ∈ E(H)) (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂)
    (huv : u ≠ v) (he : e₁ ≠ e₂) :
    (twoCycle he₁ he₂ hu₁ hv₁ hu₂ hv₂ huv he).vertexSet = e₁ ∪ e₂ := by
  rw [vertexSet_def, twoCycle_edgeSet, Set.sUnion_pair]
@[simp, grind =] theorem twoCycle_length {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H))
    (he₂ : e₂ ∈ E(H)) (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂)
    (huv : u ≠ v) (he : e₁ ≠ e₂) :
    (twoCycle he₁ he₂ hu₁ hv₁ hu₂ hv₂ huv he).length = 2 := by rw [twoCycle_def, length_ofWalk]; rfl
theorem twoCycle_comm_verts {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) (huv : u ≠ v) (he : e₁ ≠ e₂) :
    twoCycle he₁ he₂ hu₁ hv₁ hu₂ hv₂ huv he =
      twoCycle he₁ he₂ hv₁ hu₁ hv₂ hu₂ huv.symm he := by ext; simp [twoCycle_inc]; tauto
theorem twoCycle_comm_edges {u v : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) (huv : u ≠ v) (he : e₁ ≠ e₂) :
    twoCycle he₁ he₂ hu₁ hv₁ hu₂ hv₂ huv he =
      twoCycle he₂ he₁ hu₂ hv₂ hu₁ hv₁ huv he.symm := by ext; simp [twoCycle_inc]; tauto

/-- Three pairwise distinct vertices `x, y, z ∈ e₁ ∩ e₂` determine two **distinct** `2`-cycles. -/
theorem twoCycle_ne_of_ne {x y z : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (hx₁ : x ∈ e₁) (hy₁ : y ∈ e₁) (hz₁ : z ∈ e₁) (hx₂ : x ∈ e₂) (hy₂ : y ∈ e₂) (hz₂ : z ∈ e₂)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (he : e₁ ≠ e₂) :
    twoCycle he₁ he₂ hx₁ hy₁ hx₂ hy₂ hxy he ≠ twoCycle he₁ he₂ hx₁ hz₁ hx₂ hz₂ hxz he := by
  intro h
  have hy : y ∈ (twoCycle he₁ he₂ hx₁ hz₁ hx₂ hz₂ hxz he).traceVerts := by
    rw [← h, twoCycle_traceVerts]; simp
  rw [twoCycle_traceVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  exact hy.elim (fun hyx ↦ hxy hyx.symm) hyz

/-- When `V(H)` is finite, `BergeCycle H` is finite. -/
theorem finite {H : Hypergraph V} (hV : V(H).Finite) : Finite (BergeCycle H) := by
  let hfin : Finite (𝒫 (V(H) ×ˢ E(H))) :=
    (hV.prod (H.finite_edgeSet_of_finite_vertexSet hV)).powerset.to_subtype
  exact @Finite.of_injective _ _ hfin
    (fun C : BergeCycle H ↦ (⟨C.inc, C.inc_subset_prod⟩ : 𝒫 (V(H) ×ˢ E(H))))
    (fun _ _ h ↦ BergeCycle.ext (congrArg Subtype.val h))

end BergeCycle

/-- The *cycle count* `cycleCount H` of a hypergraph `H`: `Nat.card (BergeCycle H)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cycleCount (H : Hypergraph V) : ℕ := Nat.card (BergeCycle H)
lemma cycleCount_def (H : Hypergraph V) : cycleCount H = Nat.card (BergeCycle H) := rfl
theorem isEmpty_bergeCycle_iff_isAcyclic {H : Hypergraph V} :
    IsEmpty (BergeCycle H) ↔ H.IsAcyclic :=
  ⟨fun h _ w hw ↦ h.false (.ofWalk w hw),
    fun hA ↦ ⟨fun C ↦ let ⟨_, w, hw, _⟩ := C.exists_walk; hA w hw⟩⟩
theorem cycleCount_pos_iff_nonempty {H : Hypergraph V} (hV : V(H).Finite) :
    0 < cycleCount H ↔ Nonempty (BergeCycle H) := by
  let hfin : Finite (BergeCycle H) := BergeCycle.finite hV
  rw [cycleCount_def, Nat.card_pos_iff]; exact and_iff_left hfin
@[simp, grind =] theorem cycleCount_eq_zero_iff_isAcyclic {H : Hypergraph V} (hV : V(H).Finite) :
    cycleCount H = 0 ↔ H.IsAcyclic := by
  rw [← isEmpty_bergeCycle_iff_isAcyclic, ← not_nonempty_iff, ← cycleCount_pos_iff_nonempty hV]
  omega

private def mapInc {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (I : Set (V × Set V)) : Set (W × Set W) :=
  {p | ∃ x : V(G), ∃ e ⊆ V(G), (x.1, e) ∈ I ∧ p = ((φ.toEquiv x).1, mapSet φ.toEquiv e)}

private lemma walkCycleInc_walkMap_nil {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {u : V} (hu : u ∈ V(G)) : walkCycleInc (φ.walkMap (Walk.nil hu)) = ∅ := rfl

private lemma walkCycleInc_walkMap_cons {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {a b v' : V} (e : Set V) (he : e ∈ E(G)) (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b)
    (p : G.Walk b v') :
    walkCycleInc (φ.walkMap (Walk.cons e he ha hb hne p)) =
      {((φ.toEquiv ⟨a, G.mem_vertexSet_of_mem_edgeSet he ha⟩).1, mapSet φ.toEquiv e),
       ((φ.toEquiv ⟨b, p.start_mem⟩).1, mapSet φ.toEquiv e)} ∪ walkCycleInc (φ.walkMap p) := rfl

private lemma walkMap_edges_cons {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {a b v' : V} (e : Set V) (he : e ∈ E(G)) (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b)
    (p : G.Walk b v') :
    (φ.walkMap (Walk.cons e he ha hb hne p)).edges =
      mapSet φ.toEquiv e :: (φ.walkMap p).edges := rfl

private lemma walkMap_vertices_tail_cons {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {a b v' : V} (e : Set V) (he : e ∈ E(G)) (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b)
    (p : G.Walk b v') :
    (φ.walkMap (Walk.cons e he ha hb hne p)).vertices.tail = (φ.walkMap p).vertices := rfl

private lemma mapInc_walkCycleInc {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {u v : V} (w : G.Walk u v) : walkCycleInc (φ.walkMap w) = mapInc φ (walkCycleInc w) := by
  induction w with
  | nil hu => ext ⟨y, f⟩; rw [walkCycleInc_walkMap_nil]; simp [mapInc]
  | @cons a b _ e he ha hb hne p ih =>
    ext ⟨y, f⟩
    rw [walkCycleInc_walkMap_cons]
    simp only [walkCycleInc_cons, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, ih, mapInc, Set.mem_ofPred_eq]
    have heV : e ⊆ V(G) := G.subset_vertexSet_of_mem_edgeSet he
    have haV : a ∈ V(G) := heV ha; have hbV : b ∈ V(G) := p.start_mem
    refine ⟨?_, ?_⟩
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨x, g, hgV, hmem, rfl, rfl⟩)
      · exact ⟨⟨a, haV⟩, e, heV, Or.inl (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩
      · exact ⟨⟨b, hbV⟩, e, heV, Or.inl (Or.inr ⟨rfl, rfl⟩), rfl, rfl⟩
      · exact ⟨x, g, hgV, Or.inr hmem, rfl, rfl⟩
    · rintro ⟨x, g, _, ((⟨hx, hg⟩ | ⟨hx, hg⟩) | hmem), rfl, rfl⟩
      · subst hg; have hx' : x = ⟨a, haV⟩ := Subtype.ext hx; subst hx'
        exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · subst hg; have hx' : x = ⟨b, hbV⟩ := Subtype.ext hx; subst hx'
        exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr ⟨x, g, G.subset_vertexSet_of_mem_edgeSet
          (p.mem_edgeSet_of_mem_edges (mem_walkCycleInc_sub p hmem).2.1), hmem, rfl, rfl⟩

private lemma mapInc_symm_mapInc {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {I : Set (V × Set V)} (hI : I ⊆ V(G) ×ˢ E(G)) : mapInc φ.symm (mapInc φ I) = I := by
  ext ⟨a, e⟩; simp only [mapInc, Iso.symm_toEquiv, Set.mem_ofPred_eq, Prod.mk.injEq]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨y, f, _, ⟨x, g, hgV, hmem, hy, hf⟩, rfl, rfl⟩
    cases Subtype.ext hy; subst hf; simp [mapSet_symm_mapSet φ.toEquiv hgV, hmem]
  · obtain ⟨haV, heE⟩ := hI hmem
    have heV : e ⊆ V(G) := G.subset_vertexSet_of_mem_edgeSet heE
    exact ⟨φ.toEquiv ⟨a, haV⟩, mapSet φ.toEquiv e, mapSet_subset_vertexSet φ.toEquiv e,
      ⟨⟨a, haV⟩, e, heV, hmem, rfl, rfl⟩, by simp, (mapSet_symm_mapSet φ.toEquiv heV).symm⟩

/-- Pushing a Berge cycle walk forward along a hypergraph isomorphism yields a Berge cycle walk. -/
theorem Iso.isCycle_walkMap {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {u : V} {w : G.Walk u u} (hw : w.IsCycle) : (φ.walkMap w).IsCycle := by
  cases w with
  | nil _ => simp at hw
  | @cons a b _ e he ha hb hne p =>
    obtain ⟨hlen, hvt, hed⟩ := hw
    have hmap_path := φ.isPath_walkMap ⟨by simpa using hvt, (List.nodup_cons.mp hed).2⟩
    refine ⟨by rw [φ.length_walkMap]; exact hlen,
      by rw [walkMap_vertices_tail_cons]; exact hmap_path.1, ?_⟩
    rw [walkMap_edges_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ (List.nodup_cons.mp hed).1 ?_, hmap_path.2⟩
    have hex := exists_mem_walkCycleInc_of_mem_edges (φ.walkMap p) hmem
    rw [mapInc_walkCycleInc] at hex
    obtain ⟨_, _, g, hgV, hxg, hpair⟩ := hex
    have heg : e = g := by
      rw [← mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he),
        ← mapSet_symm_mapSet φ.toEquiv hgV, (Prod.mk.inj hpair).2]
    exact heg ▸ (mem_walkCycleInc_sub p hxg).2.1

/-- Equivalence of unoriented Berge cycles induced by a hypergraph isomorphism `φ : H₁.Iso H₂`. -/
@[nolint defsWithUnderscore]
def Iso.bergeCycleEquiv {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    BergeCycle H₁ ≃ BergeCycle H₂ where
  toFun C := ⟨mapInc φ C.inc, let ⟨u, w, hw, hinc⟩ := C.exists_walk
    ⟨(φ.toEquiv ⟨u, w.start_mem⟩).1, φ.walkMap w, Iso.isCycle_walkMap φ hw,
      by rw [mapInc_walkCycleInc, hinc]⟩⟩
  invFun D := ⟨mapInc φ.symm D.inc, let ⟨u, w, hw, hinc⟩ := D.exists_walk
    ⟨(φ.symm.toEquiv ⟨u, w.start_mem⟩).1, φ.symm.walkMap w, Iso.isCycle_walkMap φ.symm hw,
      by rw [mapInc_walkCycleInc, hinc]⟩⟩
  left_inv C := BergeCycle.ext (mapInc_symm_mapInc φ C.inc_subset_prod)
  right_inv D := BergeCycle.ext (by simpa using mapInc_symm_mapInc φ.symm D.inc_subset_prod)

@[simp, grind =] theorem Iso.bergeCycleEquiv_ofWalk {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {u : V} (w : H₁.Walk u u) (hw : w.IsCycle) :
    Iso.bergeCycleEquiv φ (BergeCycle.ofWalk w hw) =
      BergeCycle.ofWalk (φ.walkMap w) (Iso.isCycle_walkMap φ hw) :=
  BergeCycle.ext (mapInc_walkCycleInc φ w).symm

@[simp, grind =] theorem Iso.bergeCycleEquiv_edgeSet {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) (C : BergeCycle H₁) :
    (Iso.bergeCycleEquiv φ C).edgeSet = mapSet φ.toEquiv '' C.edgeSet := by
  ext f; simp only [BergeCycle.mem_edgeSet_iff, Iso.bergeCycleEquiv, Equiv.coe_fn_mk, mapInc,
    Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_image]
  constructor
  · rintro ⟨_, x, e, _, hxe, rfl, rfl⟩; exact ⟨e, ⟨x.1, hxe⟩, rfl⟩
  · rintro ⟨e, ⟨v, hve⟩, rfl⟩
    exact ⟨(φ.toEquiv ⟨v, (C.inc_subset_prod hve).1⟩).1, ⟨v, (C.inc_subset_prod hve).1⟩, e,
      H₁.subset_vertexSet_of_mem_edgeSet (C.inc_subset_prod hve).2, hve, rfl, rfl⟩

@[simp, grind =] theorem Iso.bergeCycleEquiv_vertexSet {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) (C : BergeCycle H₁) :
    (Iso.bergeCycleEquiv φ C).vertexSet = mapSet φ.toEquiv C.vertexSet := by
  ext y; rw [BergeCycle.mem_vertexSet_iff, Iso.bergeCycleEquiv_edgeSet, mem_mapSet_iff]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩
    obtain ⟨x, hxe, rfl⟩ := (mem_mapSet_iff φ.toEquiv).mp hy
    exact ⟨x, BergeCycle.mem_vertexSet_iff.mpr ⟨e, he, hxe⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := BergeCycle.mem_vertexSet_iff.mp hx
    exact ⟨mapSet φ.toEquiv e, Set.mem_image_of_mem _ he,
      (mem_mapSet_iff φ.toEquiv).mpr ⟨x, hxe, rfl⟩⟩

@[simp, grind =] theorem Iso.bergeCycleEquiv_length {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) (C : BergeCycle H₁) : (Iso.bergeCycleEquiv φ C).length = C.length := by
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩; simp [φ.length_walkMap]

theorem Iso.cycleCount_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    cycleCount H₁ = cycleCount H₂ := Nat.card_congr (Iso.bergeCycleEquiv φ)

end BergeCycles

end Papers.arxiv_2605_14882
