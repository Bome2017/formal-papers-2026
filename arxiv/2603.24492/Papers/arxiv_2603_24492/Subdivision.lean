module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2603_24492.CycleCovers

/-!
# Edge Subdivision and Reduction to Bipartite Graphs

This module formalizes Lemma `\label{lemma:reducetobipartite}` (`main.tex:616-626`) of Stefan
Kratsch, *"A faster polynomial-space algorithm for Hamiltonian cycle parameterized by treedepth"*
(`arXiv:2603.24492`):

* `subdivideGraph G` subdivides every edge of `G` with a degree-2 vertex, producing a bipartite
  graph (`subdivideGraph_isBipartite`) with `|𝒞_{k, ℓ}(G)| = |𝒞_{k, 2ℓ}(G')|`
  (`card_partialCycleCovers_subdivideGraph`).
* `subdivideElimForest T` constructs an elimination forest of `subdivideGraph G` of depth at most
  `T.depth + 1` (`subdivideElimForest_depth_le`), preserving elimination trees when `T` is a tree
  (`subdivideElimForest_isEliminationTree`).
* `exists_disconnected_subdivide_no_elimTree_depth_add_one` proves that the wording "an elimination
  tree `T'` of depth at most `τ + 1`" in `main.tex:619` fails for disconnected `G = K₃ ⊔ K₃`
  (depth `3`), whose subdivision `C₆ ⊔ C₆` admits no single elimination tree of depth `≤ 4` (while
  admitting an elimination forest of depth `4`, as constructed in the paper's proof `main.tex:625`).
-/

public section

namespace Papers.arxiv_2603_24492

open Finset

/-! ### Edge subdivision (Lemma `lemma:reducetobipartite`) and elimination-tree counterexample -/

section Subdivision

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The bipartite graph `G'` obtained from `G` by subdividing every edge `e ∈ E(G)` with a new
degree-2 vertex `Sum.inr e` (`main.tex:623`). -/
@[expose]
def subdivideGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (V ⊕ {e : Sym2 V // e ∈ G.edgeFinset}) where
  Adj
    | Sum.inl v, Sum.inr e => v ∈ e.1
    | Sum.inr e, Sum.inl v => v ∈ e.1
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

instance instDecidableRelSubdivideGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (subdivideGraph G).Adj := fun x y => by
  cases x <;> cases y
  · exact isFalse id
  · exact inferInstanceAs (Decidable (_ ∈ _))
  · exact inferInstanceAs (Decidable (_ ∈ _))
  · exact isFalse id

omit [DecidableEq V] in
theorem subdivideGraph_adj_inl_inr {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    (subdivideGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ e.1 := by
  rfl

omit [DecidableEq V] in
theorem subdivideGraph_adj_inr_inl {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : {e : Sym2 V // e ∈ G.edgeFinset}) (v : V) :
    (subdivideGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ e.1 := by
  rfl

omit [DecidableEq V] in
theorem not_subdivideGraph_adj_inl_inl {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) :
    ¬(subdivideGraph G).Adj (Sum.inl u) (Sum.inl v) := by
  intro h; exact h

omit [DecidableEq V] in
theorem not_subdivideGraph_adj_inr_inr {G : SimpleGraph V} [DecidableRel G.Adj]
    (e₁ e₂ : {e : Sym2 V // e ∈ G.edgeFinset}) :
    ¬(subdivideGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) := by
  intro h; exact h

omit [DecidableEq V] in
/-- The edge-subdivided graph `subdivideGraph G` is bipartite. -/
theorem subdivideGraph_isBipartite (G : SimpleGraph V) [DecidableRel G.Adj] :
    (subdivideGraph G).IsBipartite := by
  refine ⟨⟨fun x => match x with | Sum.inl _ => 0 | Sum.inr _ => 1, ?_⟩⟩
  intro x y hxy
  cases x <;> cases y
  · exact False.elim hxy
  · exact Fin.zero_ne_one
  · exact Fin.zero_ne_one.symm
  · exact False.elim hxy

/-- Map an edge set `C ⊆ E(G)` to the corresponding subdivided edge set in `subdivideGraph G`. -/
def subdivideEdges (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) :
    Finset (Sym2 (V ⊕ {e : Sym2 V // e ∈ G.edgeFinset})) :=
  (subdivideGraph G).edgeFinset.filter fun e' =>
    ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, e.1 ∈ C ∧ Sum.inr e ∈ e'

/-- Recover an edge set in `G` from a subdivided edge set `C'` in `subdivideGraph G`. -/
def unsubdivideEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (C' : Finset (Sym2 (V ⊕ {e : Sym2 V // e ∈ G.edgeFinset}))) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ he : e ∈ G.edgeFinset, Sum.inr ⟨e, he⟩ ∈ edgeVerts C'

private theorem subdivide_edge_mem_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {e' : Sym2 (V ⊕ {e : Sym2 V // e ∈ G.edgeFinset})} :
    e' ∈ subdivideEdges G C ↔
      ∃ (v : V) (e : {e : Sym2 V // e ∈ G.edgeFinset}),
        e.1 ∈ C ∧ v ∈ e.1 ∧ e' = s(Sum.inl v, Sum.inr e) := by
  simp only [subdivideEdges, mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨hadj, e, heC, hmem⟩
    induction e' using Sym2.ind with
    | _ x y =>
      cases x with
      | inl v =>
        cases y with
        | inl w => exact False.elim hadj
        | inr e₂ =>
          have heq : e = e₂ := by
            rcases Sym2.mem_iff.mp hmem with h | h
            · cases h
            · exact Sum.inr.inj h
          subst heq
          exact ⟨v, e, heC, hadj, rfl⟩
      | inr e₁ =>
        cases y with
        | inl v =>
          have heq : e = e₁ := by
            rcases Sym2.mem_iff.mp hmem with h | h
            · exact Sum.inr.inj h
            · cases h
          subst heq
          exact ⟨v, e, heC, hadj, Sym2.eq_swap⟩
        | inr e₂ => exact False.elim hadj
  · rintro ⟨v, e, heC, hve, rfl⟩
    exact ⟨hve, e, heC, Sym2.mem_mk_right _ _⟩

private theorem edgeDeg_subdivideEdges_inl {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} (hC : C ⊆ G.edgeFinset) (v : V) :
    edgeDeg (subdivideEdges G C) (Sum.inl v) = edgeDeg C v := by
  rw [edgeDeg_eq_card_filter, edgeDeg_eq_card_filter]
  refine Finset.card_bij (fun e' he' => (mem_filter.mp (mem_filter.mp he').1).2.choose.1)
    ?_ ?_ ?_
  · intro e' he'
    obtain ⟨he'sub, hvmem⟩ := mem_filter.mp he'
    obtain ⟨v', e, heC, hv'e, heq⟩ := subdivide_edge_mem_iff.mp he'sub
    have hchoose : (mem_filter.mp he'sub).2.choose = e := by
      have hspec : Sum.inr (mem_filter.mp he'sub).2.choose ∈ s(Sum.inl v', Sum.inr e) :=
        heq ▸ (mem_filter.mp he'sub).2.choose_spec.2
      rcases Sym2.mem_iff.mp hspec with h | h
      · cases h
      · exact Sum.inr.inj h
    have hv_eq : v = v' := by
      rw [heq] at hvmem
      rcases Sym2.mem_iff.mp hvmem with h | h
      · exact Sum.inl.inj h
      · cases h
    rw [hchoose, hv_eq]
    exact mem_filter.mpr ⟨heC, hv'e⟩
  · intro e₁' h1 e₂' h2 hval
    obtain ⟨h1sub, hv1⟩ := mem_filter.mp h1
    obtain ⟨h2sub, hv2⟩ := mem_filter.mp h2
    obtain ⟨v₁, e₁, _, _, heq1⟩ := subdivide_edge_mem_iff.mp h1sub
    obtain ⟨v₂, e₂, _, _, heq2⟩ := subdivide_edge_mem_iff.mp h2sub
    have hc1 : (mem_filter.mp h1sub).2.choose = e₁ := by
      have hspec : Sum.inr (mem_filter.mp h1sub).2.choose ∈ s(Sum.inl v₁, Sum.inr e₁) :=
        heq1 ▸ (mem_filter.mp h1sub).2.choose_spec.2
      rcases Sym2.mem_iff.mp hspec with h | h
      · cases h
      · exact Sum.inr.inj h
    have hc2 : (mem_filter.mp h2sub).2.choose = e₂ := by
      have hspec : Sum.inr (mem_filter.mp h2sub).2.choose ∈ s(Sum.inl v₂, Sum.inr e₂) :=
        heq2 ▸ (mem_filter.mp h2sub).2.choose_spec.2
      rcases Sym2.mem_iff.mp hspec with h | h
      · cases h
      · exact Sum.inr.inj h
    have he12 : e₁ = e₂ := Subtype.ext (by rwa [hc1, hc2] at hval)
    have hv1eq : v = v₁ := by
      rw [heq1] at hv1
      rcases Sym2.mem_iff.mp hv1 with h | h
      · exact Sum.inl.inj h
      · cases h
    have hv2eq : v = v₂ := by
      rw [heq2] at hv2
      rcases Sym2.mem_iff.mp hv2 with h | h
      · exact Sum.inl.inj h
      · cases h
    rw [heq1, heq2, ← hv1eq, ← hv2eq, he12]
  · intro e he
    obtain ⟨heC, hve⟩ := mem_filter.mp he
    let eSub : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨e, hC heC⟩
    have hmem' : s(Sum.inl v, Sum.inr eSub) ∈ subdivideEdges G C :=
      subdivide_edge_mem_iff.mpr ⟨v, eSub, heC, hve, rfl⟩
    refine ⟨s(Sum.inl v, Sum.inr eSub), mem_filter.mpr ⟨hmem', Sym2.mem_mk_left _ _⟩, ?_⟩
    have hspec := (mem_filter.mp hmem').2.choose_spec.2
    rcases Sym2.mem_iff.mp hspec with h | h
    · cases h
    · exact congrArg Subtype.val (Sum.inr.inj h)

private theorem edgeDeg_subdivideEdges_inr {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    edgeDeg (subdivideEdges G C) (Sum.inr e) = if e.1 ∈ C then 2 else 0 := by
  rw [edgeDeg_eq_card_filter]
  by_cases heC : e.1 ∈ C
  · simp only [heC, ↓reduceIte]
    have hfilt : ((subdivideEdges G C).filter fun e' => Sum.inr e ∈ e') =
        e.1.toFinset.image fun v => s(Sum.inl v, Sum.inr e) := by
      ext e'
      simp only [mem_filter, mem_image, Sym2.mem_toFinset]
      constructor
      · rintro ⟨he'sub, hmem⟩
        obtain ⟨v, e₂, _, hve₂, rfl⟩ := subdivide_edge_mem_iff.mp he'sub
        have heq : e = e₂ := by
          rcases Sym2.mem_iff.mp hmem with h | h
          · cases h
          · exact Sum.inr.inj h
        subst heq
        exact ⟨v, hve₂, rfl⟩
      · rintro ⟨v, hve, rfl⟩
        exact ⟨subdivide_edge_mem_iff.mpr ⟨v, e, heC, hve, rfl⟩, Sym2.mem_mk_right _ _⟩
    have hinj : Set.InjOn (fun v => s(Sum.inl v, Sum.inr e)) (e.1.toFinset : Set V) := by
      intro v₁ _ v₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact Sum.inl.inj h
      · cases h
    rw [hfilt, card_image_of_injOn hinj, card_toFinset_of_mem_edgeFinset e.2]
  · simp only [heC, ↓reduceIte, card_eq_zero, filter_eq_empty_iff]
    intro e' he'sub hmem
    obtain ⟨_, e₂, he₂C, _, rfl⟩ := subdivide_edge_mem_iff.mp he'sub
    have heq : e = e₂ := by
      rcases Sym2.mem_iff.mp hmem with h | h
      · cases h
      · exact Sum.inr.inj h
    exact heC (heq ▸ he₂C)

private theorem edgeVerts_subdivideEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} (hC : C ⊆ G.edgeFinset) :
    edgeVerts (subdivideEdges G C) =
      (edgeVerts C).image Sum.inl ∪
        (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => e.1 ∈ C).image Sum.inr := by
  ext x
  cases x with
  | inl v =>
    simp only [mem_edgeVerts, mem_union, mem_image, mem_filter, mem_univ, true_and,
      Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨e', he', hv⟩
      obtain ⟨v', e, heC, hv'e, rfl⟩ := subdivide_edge_mem_iff.mp he'
      have hvv' : v = v' := by
        rcases Sym2.mem_iff.mp hv with h | h
        · exact Sum.inl.inj h
        · cases h
      exact ⟨v, ⟨e.1, heC, hvv' ▸ hv'e⟩, rfl⟩
    · rintro ⟨v', ⟨e, heC, hve⟩, hv'⟩
      subst hv'
      exact ⟨s(Sum.inl v', Sum.inr ⟨e, hC heC⟩),
        subdivide_edge_mem_iff.mpr ⟨v', ⟨e, hC heC⟩, heC, hve, rfl⟩, Sym2.mem_mk_left _ _⟩
  | inr e =>
    simp only [mem_edgeVerts, mem_union, mem_image, mem_filter, mem_univ, true_and,
      reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right]
    constructor
    · rintro ⟨e', he', hmem⟩
      obtain ⟨_, e₂, he₂C, _, rfl⟩ := subdivide_edge_mem_iff.mp he'
      have heq : e = e₂ := by
        rcases Sym2.mem_iff.mp hmem with h | h
        · cases h
        · exact Sum.inr.inj h
      exact heq ▸ he₂C
    · intro heC
      have hne : e.1.toFinset.Nonempty := by
        rw [← card_pos, card_toFinset_of_mem_edgeFinset e.2]; omega
      obtain ⟨v, hv⟩ := hne
      exact ⟨s(Sum.inl v, Sum.inr e),
        subdivide_edge_mem_iff.mpr ⟨v, e, heC, Sym2.mem_toFinset.mp hv, rfl⟩,
        Sym2.mem_mk_right _ _⟩

private theorem card_edgeVerts_subdivideEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} (hC : IsPartialCycleCover G C) :
    (edgeVerts (subdivideEdges G C)).card = 2 * (edgeVerts C).card := by
  rw [edgeVerts_subdivideEdges hC.1, card_union_of_disjoint]
  · rw [card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
    have hcard_flt : (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} =>
        e.1 ∈ C).card = C.card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => (mem_filter.mp he).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, hC.1 he⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩)
    rw [hcard_flt, card_eq_card_edgeVerts_of_isPartialCycleCover hC, two_mul]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, _, h⟩ := mem_image.mp h2
    cases h

private theorem numCycles_subdivideEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} (hC : IsPartialCycleCover G C) :
    partialCycleCoverNumCycles (subdivideEdges G C) = partialCycleCoverNumCycles C := by
  rw [partialCycleCoverNumCycles_eq, partialCycleCoverNumCycles_eq]
  have hmem_inl : ∀ v : edgeVerts C, Sum.inl v.1 ∈ edgeVerts (subdivideEdges G C) := fun v => by
    rw [edgeVerts_subdivideEdges hC.1]
    exact mem_union_left _ (mem_image.mpr ⟨v.1, v.2, rfl⟩)
  let fwd : edgeVerts C → edgeVerts (subdivideEdges G C) := fun v => ⟨Sum.inl v.1, hmem_inl v⟩
  have hfwd_reach : ∀ {u v : edgeVerts C}, (coverGraph C).Reachable u v →
      (coverGraph (subdivideEdges G C)).Reachable (fwd u) (fwd v) := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab p ih =>
      have heC : s(a.1, b.1) ∈ C := (coverGraph_adj.mp hab).1
      let eSub : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(a.1, b.1), hC.1 heC⟩
      have heMem : Sum.inr eSub ∈ edgeVerts (subdivideEdges G C) := by
        rw [edgeVerts_subdivideEdges hC.1]
        exact mem_union_right _ (mem_image.mpr ⟨eSub, mem_filter.mpr ⟨mem_univ _, heC⟩, rfl⟩)
      let mid : edgeVerts (subdivideEdges G C) := ⟨Sum.inr eSub, heMem⟩
      have h1 : (coverGraph (subdivideEdges G C)).Adj (fwd a) mid := by
        rw [coverGraph_adj]
        exact ⟨subdivide_edge_mem_iff.mpr ⟨a.1, eSub, heC, Sym2.mem_mk_left a.1 b.1, rfl⟩,
          by simp [fwd, mid]⟩
      have h2 : (coverGraph (subdivideEdges G C)).Adj mid (fwd b) := by
        rw [coverGraph_adj]
        refine ⟨?_, by simp [fwd, mid]⟩
        rw [Sym2.eq_swap]
        exact subdivide_edge_mem_iff.mpr ⟨b.1, eSub, heC, Sym2.mem_mk_right a.1 b.1, rfl⟩
      exact (h1.reachable.trans h2.reachable).trans ih
  have hedge_ex : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, ∃ v : V, v ∈ e.1 := fun e => by
    have hne : e.1.toFinset.Nonempty := by
      rw [← card_pos, card_toFinset_of_mem_edgeFinset e.2]; omega
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, Sym2.mem_toFinset.mp hv⟩
  let bwd : edgeVerts (subdivideEdges G C) → edgeVerts C := fun x =>
    match hx : x.1 with
    | Sum.inl v => ⟨v, by
        have hv := x.2
        rw [hx, edgeVerts_subdivideEdges hC.1] at hv
        rcases mem_union.mp hv with h | h
        · obtain ⟨u, hu, heq⟩ := mem_image.mp h
          exact Sum.inl.inj heq ▸ hu
        · obtain ⟨_, _, heq⟩ := mem_image.mp h
          cases heq⟩
    | Sum.inr e =>
        have heC : e.1 ∈ C := by
          have hv := x.2
          rw [hx, edgeVerts_subdivideEdges hC.1] at hv
          rcases mem_union.mp hv with h | h
          · obtain ⟨_, _, heq⟩ := mem_image.mp h
            cases heq
          · obtain ⟨e', he', heq⟩ := mem_image.mp h
            exact Sum.inr.inj heq ▸ (mem_filter.mp he').2
        ⟨(hedge_ex e).choose, mem_edgeVerts.mpr ⟨e.1, heC, (hedge_ex e).choose_spec⟩⟩
  have hbwd_reach : ∀ {x y : edgeVerts (subdivideEdges G C)},
      (coverGraph (subdivideEdges G C)).Reachable x y →
      (coverGraph C).Reachable (bwd x) (bwd y) := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab p ih =>
      have hadj : (coverGraph C).Reachable (bwd a) (bwd b) := by
        have he' := (coverGraph_adj.mp hab).1
        obtain ⟨v, e, heC, hve, heq⟩ := subdivide_edge_mem_iff.mp he'
        have hcase : (a.1 = Sum.inl v ∧ b.1 = Sum.inr e) ∨ (a.1 = Sum.inr e ∧ b.1 = Sum.inl v) :=
          Sym2.eq_iff.mp heq
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hba : (bwd a).1 = v := by
            rcases a with ⟨aval, hamem⟩
            dsimp only at ha
            subst ha
            rfl
          have hbb_mem : (bwd b).1 ∈ e.1 := by
            rcases b with ⟨bval, hbmem⟩
            dsimp only at hb
            subst hb
            exact (hedge_ex e).choose_spec
          have hsame := edge_endpoints_same_component heC (hba ▸ hve) hbb_mem
          exact SimpleGraph.ConnectedComponent.eq.mp hsame
        · have hbb : (bwd b).1 = v := by
            rcases b with ⟨bval, hbmem⟩
            dsimp only at hb
            subst hb
            rfl
          have hba_mem : (bwd a).1 ∈ e.1 := by
            rcases a with ⟨aval, hamem⟩
            dsimp only at ha
            subst ha
            exact (hedge_ex e).choose_spec
          have hsame := edge_endpoints_same_component heC hba_mem (hbb ▸ hve)
          exact SimpleGraph.ConnectedComponent.eq.mp hsame
      exact hadj.trans ih
  let φ : (coverGraph C).ConnectedComponent →
      (coverGraph (subdivideEdges G C)).ConnectedComponent :=
    Quot.lift (fun v => (coverGraph (subdivideEdges G C)).connectedComponentMk (fwd v))
      fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (hfwd_reach h)
  let ψ : (coverGraph (subdivideEdges G C)).ConnectedComponent →
      (coverGraph C).ConnectedComponent :=
    Quot.lift (fun x => (coverGraph C).connectedComponentMk (bwd x))
      fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (hbwd_reach h)
  have hleft : Function.LeftInverse ψ φ := by
    intro K
    obtain ⟨v, rfl⟩ := K.exists_rep
    change (coverGraph C).connectedComponentMk (bwd (fwd v)) = (coverGraph C).connectedComponentMk v
    have : bwd (fwd v) = v := Subtype.ext rfl
    rw [this]
  have hright : Function.RightInverse ψ φ := by
    intro K
    obtain ⟨x, rfl⟩ := K.exists_rep
    change (coverGraph (subdivideEdges G C)).connectedComponentMk (fwd (bwd x)) =
      (coverGraph (subdivideEdges G C)).connectedComponentMk x
    rcases x with ⟨xval, hxmem⟩
    cases xval with
    | inl v =>
      have : fwd (bwd ⟨Sum.inl v, hxmem⟩) = ⟨Sum.inl v, hxmem⟩ := Subtype.ext rfl
      rw [this]
    | inr e =>
      have heC : e.1 ∈ C := by
        rw [edgeVerts_subdivideEdges hC.1] at hxmem
        rcases mem_union.mp hxmem with h | h
        · obtain ⟨_, _, heq⟩ := mem_image.mp h; cases heq
        · obtain ⟨e', he', heq⟩ := mem_image.mp h; exact Sum.inr.inj heq ▸ (mem_filter.mp he').2
      have hv_mem : (bwd ⟨Sum.inr e, hxmem⟩).1 ∈ e.1 := by
        simp only [bwd]
        exact (hedge_ex e).choose_spec
      have hadj : (coverGraph (subdivideEdges G C)).Adj
          (fwd (bwd ⟨Sum.inr e, hxmem⟩)) ⟨Sum.inr e, hxmem⟩ := by
        rw [coverGraph_adj]
        exact ⟨subdivide_edge_mem_iff.mpr ⟨_, e, heC, hv_mem, rfl⟩, by simp [fwd]⟩
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  exact (Nat.card_congr ⟨φ, ψ, hleft, hright⟩).symm

/-- **Lemma `lemma:reducetobipartite` (bijection part, `main.tex:616-620`)**: subdividing every
edge of `G` preserves the exact number of partial cycle covers with at most `k` cycles on `ℓ`
(respectively `2ℓ`) vertices. -/
theorem card_partialCycleCovers_subdivideGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (k ℓ : ℕ) :
    (partialCycleCovers G k ℓ).card =
      (partialCycleCovers (subdivideGraph G) k (2 * ℓ)).card := by
  refine Finset.card_bij (fun C _ => subdivideEdges G C) ?_ ?_ ?_
  · intro C hC
    obtain ⟨hcov, hnum, hcard⟩ := mem_partialCycleCovers.mp hC
    rw [mem_partialCycleCovers]
    refine ⟨⟨filter_subset _ _, fun x => ?_⟩, ?_, ?_⟩
    · cases x with
      | inl v =>
        rw [edgeDeg_subdivideEdges_inl hcov.1 v]
        exact hcov.2 v
      | inr e =>
        rw [edgeDeg_subdivideEdges_inr C e]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rwa [numCycles_subdivideEdges hcov]
    · rw [card_edgeVerts_subdivideEdges hcov, hcard]
  · intro C₁ h1 C₂ h2 heq
    have h1sub := (mem_partialCycleCovers.mp h1).1.1
    have h2sub := (mem_partialCycleCovers.mp h2).1.1
    ext e
    constructor
    · intro he1
      have hdeg := congrArg (fun S => edgeDeg S (Sum.inr ⟨e, h1sub he1⟩)) heq
      rw [edgeDeg_subdivideEdges_inr, edgeDeg_subdivideEdges_inr] at hdeg
      simp only [he1, ↓reduceIte] at hdeg
      by_contra he2
      simp [he2] at hdeg
    · intro he2
      have hdeg := congrArg (fun S => edgeDeg S (Sum.inr ⟨e, h2sub he2⟩)) heq
      rw [edgeDeg_subdivideEdges_inr, edgeDeg_subdivideEdges_inr] at hdeg
      simp only [he2, ↓reduceIte] at hdeg
      by_contra he1
      simp [he1] at hdeg
  · intro C' hC'
    obtain ⟨hcov', hnum', hcard'⟩ := mem_partialCycleCovers.mp hC'
    let C := unsubdivideEdges G C'
    have hCsub : C ⊆ G.edgeFinset := filter_subset _ _
    have hC'_eq : subdivideEdges G C = C' := by
      ext e'
      constructor
      · intro he'
        obtain ⟨v, e, heC, hve, rfl⟩ := subdivide_edge_mem_iff.mp he'
        obtain ⟨_, _, hmemV⟩ := mem_filter.mp heC
        have hdeg2 : edgeDeg C' (Sum.inr e) = 2 := by
          rcases hcov'.2 (Sum.inr e) with h0 | h2
          · exact False.elim (edgeDeg_eq_zero_iff.mp h0 hmemV)
          · exact h2
        let allInc := e.1.toFinset.image fun u => s(Sum.inl u, Sum.inr e)
        have hsub_inc : (C'.filter fun f => Sum.inr e ∈ f) ⊆ allInc := by
          intro f hf
          obtain ⟨hfC', hmemf⟩ := mem_filter.mp hf
          have hadj := SimpleGraph.mem_edgeFinset.mp (hcov'.1 hfC')
          induction f using Sym2.ind with
          | _ x y =>
            cases x with
            | inl u =>
              cases y with
              | inl _ => exact False.elim hadj
              | inr e₂ =>
                have heq : e = e₂ := by
                  rcases Sym2.mem_iff.mp hmemf with h | h
                  · cases h
                  · exact Sum.inr.inj h
                subst heq
                exact mem_image.mpr ⟨u, Sym2.mem_toFinset.mpr hadj, rfl⟩
            | inr e₁ =>
              cases y with
              | inl u =>
                have heq : e = e₁ := by
                  rcases Sym2.mem_iff.mp hmemf with h | h
                  · exact Sum.inr.inj h
                  · cases h
                subst heq
                exact mem_image.mpr ⟨u, Sym2.mem_toFinset.mpr hadj, Sym2.eq_swap⟩
              | inr _ => exact False.elim hadj
        have hcard_inc : allInc.card = 2 := by
          have hinj : Set.InjOn (fun u => s(Sum.inl u, Sum.inr e)) (e.1.toFinset : Set V) := by
            intro u₁ _ u₂ _ heq
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact Sum.inl.inj h
            · cases h
          rw [card_image_of_injOn hinj, card_toFinset_of_mem_edgeFinset e.2]
        have heq_inc : (C'.filter fun f => Sum.inr e ∈ f) = allInc :=
          eq_of_subset_of_card_le hsub_inc (by rw [hcard_inc, ← edgeDeg_eq_card_filter, hdeg2])
        have htarget : s(Sum.inl v, Sum.inr e) ∈ allInc :=
          mem_image.mpr ⟨v, Sym2.mem_toFinset.mpr hve, rfl⟩
        rw [← heq_inc] at htarget
        exact (mem_filter.mp htarget).1
      · intro he'C'
        have hadj := SimpleGraph.mem_edgeFinset.mp (hcov'.1 he'C')
        induction e' using Sym2.ind with
        | _ x y =>
          cases x with
          | inl v =>
            cases y with
            | inl _ => exact False.elim hadj
            | inr e =>
              have heC : e.1 ∈ C := mem_filter.mpr ⟨e.2, e.2,
                mem_edgeVerts.mpr ⟨s(Sum.inl v, Sum.inr e), he'C', Sym2.mem_mk_right _ _⟩⟩
              exact subdivide_edge_mem_iff.mpr ⟨v, e, heC, hadj, rfl⟩
          | inr e =>
            cases y with
            | inl v =>
              have heC : e.1 ∈ C := mem_filter.mpr ⟨e.2, e.2,
                mem_edgeVerts.mpr ⟨s(Sum.inr e, Sum.inl v), he'C', Sym2.mem_mk_left _ _⟩⟩
              exact subdivide_edge_mem_iff.mpr ⟨v, e, heC, hadj, Sym2.eq_swap⟩
            | inr _ => exact False.elim hadj
    have hCcov : IsPartialCycleCover G C := by
      refine ⟨hCsub, fun v => ?_⟩
      rw [← edgeDeg_subdivideEdges_inl hCsub v, hC'_eq]
      exact hcov'.2 (Sum.inl v)
    have hCcard : (edgeVerts C).card = ℓ := by
      have h2 := card_edgeVerts_subdivideEdges hCcov
      rw [hC'_eq, hcard'] at h2
      omega
    have hCnum : partialCycleCoverNumCycles C ≤ k := by
      rwa [← numCycles_subdivideEdges hCcov, hC'_eq]
    exact ⟨C, mem_partialCycleCovers.mpr ⟨hCcov, hCnum, hCcard⟩, hC'_eq⟩

theorem hasPartialCycleCover_subdivideGraph_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (k ℓ : ℕ) :
    HasPartialCycleCover G k ℓ ↔ HasPartialCycleCover (subdivideGraph G) k (2 * ℓ) := by
  rw [hasPartialCycleCover_iff, hasPartialCycleCover_iff, ← Finset.card_pos, ← Finset.card_pos,
    card_partialCycleCovers_subdivideGraph]

/-- Choose the deeper endpoint of an edge `e` in `T` (used to attach the subdividing vertex). -/
private noncomputable def deeperEndpoint {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : EliminationForest G) (e : {e : Sym2 V // e ∈ G.edgeFinset}) : V :=
  have hne : e.1.toFinset.Nonempty := by
    rw [← card_pos, card_toFinset_of_mem_edgeFinset e.2]; omega
  (e.1.toFinset.exists_max_image T.distToRoot hne).choose

private theorem deeperEndpoint_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : EliminationForest G) (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    deeperEndpoint T e ∈ e.1 := by
  have hne : e.1.toFinset.Nonempty := by
    rw [← card_pos, card_toFinset_of_mem_edgeFinset e.2]; omega
  exact Sym2.mem_toFinset.mp (e.1.toFinset.exists_max_image T.distToRoot hne).choose_spec.1

private theorem deeperEndpoint_max {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : EliminationForest G) (e : {e : Sym2 V // e ∈ G.edgeFinset}) {v : V} (hv : v ∈ e.1) :
    T.distToRoot v ≤ T.distToRoot (deeperEndpoint T e) := by
  have hne : e.1.toFinset.Nonempty := by
    rw [← card_pos, card_toFinset_of_mem_edgeFinset e.2]; omega
  exact (e.1.toFinset.exists_max_image T.distToRoot hne).choose_spec.2 v (Sym2.mem_toFinset.mpr hv)

/-- **Elimination forest for `subdivideGraph G`** (`main.tex:625`): keep all parent pointers of `T`
on original vertices `Sum.inl v`, and attach each subdividing vertex `Sum.inr e` as a child of the
deeper endpoint of `e` in `T`. -/
noncomputable def subdivideElimForest {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : EliminationForest G) : EliminationForest (subdivideGraph G) where
  parent
    | Sum.inl v => Sum.inl (T.parent v)
    | Sum.inr e => Sum.inl (deeperEndpoint T e)
  reachesRoot x := by
    let par : V ⊕ {e : Sym2 V // e ∈ G.edgeFinset} → V ⊕ {e : Sym2 V // e ∈ G.edgeFinset}
      | Sum.inl v => Sum.inl (T.parent v)
      | Sum.inr e => Sum.inl (deeperEndpoint T e)
    have hiter_inl : ∀ k v, par^[k] (Sum.inl v) = Sum.inl (T.parent^[k] v) := by
      intro k v
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    cases x with
    | inl v =>
      obtain ⟨k, hk⟩ := T.reachesRoot v
      exact ⟨k, by
        change par (par^[k] (Sum.inl v)) = par^[k] (Sum.inl v)
        rw [hiter_inl]; simp [par, hk]⟩
    | inr e =>
      obtain ⟨k, hk⟩ := T.reachesRoot (deeperEndpoint T e)
      refine ⟨k + 1, ?_⟩
      change par (par^[k + 1] (Sum.inr e)) = par^[k + 1] (Sum.inr e)
      rw [Function.iterate_succ_apply]
      change par (par^[k] (Sum.inl (deeperEndpoint T e))) = par^[k] (Sum.inl (deeperEndpoint T e))
      rw [hiter_inl]
      simp [par, hk]
  adj_comparable {x y} hxy := by
    let par : V ⊕ {e : Sym2 V // e ∈ G.edgeFinset} → V ⊕ {e : Sym2 V // e ∈ G.edgeFinset}
      | Sum.inl v => Sum.inl (T.parent v)
      | Sum.inr e => Sum.inl (deeperEndpoint T e)
    have hiter_inl : ∀ k v, par^[k] (Sum.inl v) = Sum.inl (T.parent^[k] v) := by
      intro k v
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hanc_v_e : ∀ (v : V) (e : {e : Sym2 V // e ∈ G.edgeFinset}), v ∈ e.1 →
        ∃ k : ℕ, par^[k] (Sum.inr e) = Sum.inl v := by
      intro v e hve
      have hanc : T.IsAncestor v (deeperEndpoint T e) := by
        by_cases hveq : v = deeperEndpoint T e
        · exact hveq ▸ T.isAncestor_refl _
        · have hadj : G.Adj v (deeperEndpoint T e) := by
            have heq : s(v, deeperEndpoint T e) = e.1 := by
              have hdm := deeperEndpoint_mem T e
              have hex : ∃ a b : V, e.1 = s(a, b) := by
                induction e.1 using Sym2.ind with
                | _ a b => exact ⟨a, b, rfl⟩
              obtain ⟨a, b, he1⟩ := hex
              rw [he1] at hve hdm ⊢
              rcases Sym2.mem_iff.mp hve with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hdm with h | h
              · exact absurd h.symm hveq
              · rw [h]
              · rw [h, Sym2.eq_swap]
              · exact absurd h.symm hveq
            exact SimpleGraph.mem_edgeFinset.mp (heq.symm ▸ e.2)
          rcases T.adj_comparable hadj with h1 | h2
          · exact h1
          · exfalso
            have hlt := h2.distToRoot_lt_of_ne (Ne.symm hveq)
            have hle := deeperEndpoint_max T e hve
            omega
      rcases hanc with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      change par^[k] (Sum.inl (deeperEndpoint T e)) = Sum.inl v
      rw [hiter_inl, hk]
    cases x with
    | inl v =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr e => exact Or.inl (hanc_v_e v e hxy)
    | inr e =>
      cases y with
      | inl v => exact Or.inr (hanc_v_e v e hxy)
      | inr _ => exact False.elim hxy

/-- **Lemma `lemma:reducetobipartite` (depth bound, `main.tex:619, 625`)**: the subdivided
elimination forest `subdivideElimForest T` has depth at most `T.depth + 1`. -/
theorem subdivideElimForest_depth_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : EliminationForest G) : (subdivideElimForest T).depth ≤ T.depth + 1 := by
  rw [RootedForest.depth_le_iff]
  intro x
  rw [RootedForest.depthOf_eq]
  have hiter : ∀ (k : ℕ) (v : V),
      (subdivideElimForest T).parent^[k] (Sum.inl v) = Sum.inl (T.parent^[k] v) := by
    intro k v
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  have hdist_inl : ∀ v : V, (subdivideElimForest T).distToRoot (Sum.inl v) ≤ T.distToRoot v := by
    intro v
    refine (subdivideElimForest T).distToRoot_le_of_iterate_eq ?_
    rw [hiter]
    have hroot := T.parent_rootOf v
    rw [T.rootOf_eq] at hroot
    change Sum.inl (T.parent (T.parent^[T.distToRoot v] v)) = Sum.inl (T.parent^[T.distToRoot v] v)
    exact congrArg Sum.inl hroot
  cases x with
  | inl v =>
    have h1 := hdist_inl v
    have h2 := T.depthOf_le_depth v
    rw [RootedForest.depthOf_eq] at h2
    omega
  | inr e =>
    by_cases hrt : (subdivideElimForest T).IsRoot (Sum.inr e)
    · have h0 := (subdivideElimForest T).distToRoot_eq_zero_iff.mpr hrt
      omega
    · have hstep := (subdivideElimForest T).distToRoot_eq_add_one hrt
      have hpar_inl : (subdivideElimForest T).parent (Sum.inr e) =
          Sum.inl (deeperEndpoint T e) := rfl
      rw [hpar_inl] at hstep
      have h1 := hdist_inl (deeperEndpoint T e)
      have h2 := T.depthOf_le_depth (deeperEndpoint T e)
      rw [RootedForest.depthOf_eq] at h2
      omega

/-- When `T` is an elimination tree with root `r`, `subdivideElimForest T` is also an elimination
tree with root `Sum.inl r`. -/
theorem subdivideElimForest_isEliminationTree {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : EliminationForest G} {r : V} (hT : T.IsEliminationTree r) :
    (subdivideElimForest T).IsEliminationTree (Sum.inl r) := by
  have hiter : ∀ (k : ℕ) (v : V),
      (subdivideElimForest T).parent^[k] (Sum.inl v) = Sum.inl (T.parent^[k] v) := by
    intro k v
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  intro x
  cases x with
  | inl v =>
    obtain ⟨k, hk⟩ := hT v
    exact ⟨k, by rw [hiter, hk]⟩
  | inr e =>
    have hpar_inl : (subdivideElimForest T).parent (Sum.inr e) =
        Sum.inl (deeperEndpoint T e) := rfl
    obtain ⟨k, hk⟩ := hT (deeperEndpoint T e)
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, hpar_inl, hiter, hk]

/-! #### Counterexample for the wording "elimination tree" in `main.tex:619` -/

/-- Auxiliary lemma: in any elimination forest `T`, a vertex of minimum depth in a connected induced
vertex subset `S` is an ancestor of every vertex in `S`. -/
private theorem isAncestor_of_min_depth_on_connected {W : Type*}
    {H : SimpleGraph W} (T : EliminationForest H) {S : Finset W} {u₀ : W}
    (hmin : ∀ w ∈ S, T.distToRoot u₀ ≤ T.distToRoot w)
    (hconn : ∀ w ∈ S, ∃ p : H.Walk u₀ w, ∀ z ∈ p.support, z ∈ S) :
    ∀ w ∈ S, T.IsAncestor u₀ w := by
  intro w hw
  obtain ⟨p, hpS⟩ := hconn w hw
  have haux : ∀ {a b : W} (q : H.Walk a b), (∀ z ∈ q.support, z ∈ S) →
      T.IsAncestor u₀ a → T.IsAncestor u₀ b := by
    intro a b q hqS ha
    induction q with
    | nil => exact ha
    | @cons x y z hxy q ih =>
      have hyS : y ∈ S := hqS y (by simp)
      have hy : T.IsAncestor u₀ y := by
        rcases T.adj_comparable hxy with h1 | h2
        · exact ha.trans h1
        · rcases ha.total h2 with h3 | h3
          · exact h3
          · by_cases heq : y = u₀
            · exact heq ▸ T.isAncestor_refl u₀
            · exfalso
              have hlt := h3.distToRoot_lt_of_ne heq
              have hle := hmin y hyS
              omega
      exact ih (fun z hz => hqS z (by simp [hz])) hy
  exact haux p hpS (T.isAncestor_refl u₀)

/-- Disjoint union `K₃ ⊔ K₃` on `Fin 3 ⊕ Fin 3`, used to refute the "elimination tree" phrasing
in `main.tex:619` while confirming the elimination forest version (`main.tex:625`). -/
@[expose]
def twoTrianglesGraph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inr j => i ≠ j
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h rfl⟩

instance instDecidableRelTwoTriangles : DecidableRel twoTrianglesGraph.Adj := fun x y => by
  cases x <;> cases y
  · exact inferInstanceAs (Decidable (_ ≠ _))
  · exact isFalse id
  · exact isFalse id
  · exact inferInstanceAs (Decidable (_ ≠ _))

/-- **Disproof of the "elimination tree" phrasing in Lemma `lemma:reducetobipartite`
(`main.tex:619`)**: for `G = K₃ ⊔ K₃` (which admits an elimination forest of depth `3`), the
subdivided graph `G' = subdivideGraph G` (`≅ C₆ ⊔ C₆`) admits **no** single elimination tree
`T'` of depth at most `3 + 1 = 4`. (It does admit an elimination forest of depth `4`, as proved in
`subdivideElimForest_depth_le`.) -/
theorem exists_disconnected_subdivide_no_elimTree_depth_add_one :
    ∃ T : EliminationForest twoTrianglesGraph, T.depth = 3 ∧
      ∀ (T' : EliminationForest (subdivideGraph twoTrianglesGraph))
        (r : (Fin 3 ⊕ Fin 3) ⊕ {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset}),
        T'.IsEliminationTree r → ¬(T'.depth ≤ T.depth + 1) := by
  let par : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3
    | Sum.inl 0 => Sum.inl 0
    | Sum.inl 1 => Sum.inl 0
    | Sum.inl 2 => Sum.inl 1
    | Sum.inr 0 => Sum.inr 0
    | Sum.inr 1 => Sum.inr 0
    | Sum.inr 2 => Sum.inr 1
  let T : EliminationForest twoTrianglesGraph :=
    { parent := par
      reachesRoot := fun x => by
        rcases x with (i | i) <;> fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      adj_comparable := fun {x y} hxy => by
        rcases x with (i | i) <;> rcases y with (j | j)
        · fin_cases i <;> fin_cases j <;> first
            | exact False.elim (hxy rfl)
            | exact Or.inl ⟨1, rfl⟩ | exact Or.inl ⟨2, rfl⟩
            | exact Or.inr ⟨1, rfl⟩ | exact Or.inr ⟨2, rfl⟩
        · exact False.elim hxy
        · exact False.elim hxy
        · fin_cases i <;> fin_cases j <;> first
            | exact False.elim (hxy rfl)
            | exact Or.inl ⟨1, rfl⟩ | exact Or.inl ⟨2, rfl⟩
            | exact Or.inr ⟨1, rfl⟩ | exact Or.inr ⟨2, rfl⟩ }
  have hTdepth : T.depth = 3 := by
    have hle : T.depth ≤ 3 := by
      rw [RootedForest.depth_le_iff]
      intro x
      rw [RootedForest.depthOf_eq]
      have hfind : T.distToRoot x ≤ 2 := by
        refine T.distToRoot_le_of_iterate_eq ?_
        rcases x with (i | i) <;> fin_cases i <;> rfl
      omega
    have hge : 3 ≤ T.depth := by
      have h := T.depthOf_le_depth (Sum.inl 2)
      rw [RootedForest.depthOf_eq] at h
      have hnot0 : T.distToRoot (Sum.inl 2) ≠ 0 := by
        intro h0
        have hr := T.distToRoot_eq_zero_iff.mp h0
        change par (Sum.inl 2) = Sum.inl 2 at hr
        simp [par] at hr
      have hnot1 : T.distToRoot (Sum.inl 2) ≠ 1 := by
        intro h1
        have hstep := T.distToRoot_eq_add_one (mt T.distToRoot_eq_zero_iff.mpr hnot0)
        change T.distToRoot (Sum.inl 2) = T.distToRoot (Sum.inl 1) + 1 at hstep
        have h0 : T.distToRoot (Sum.inl 1) = 0 := by omega
        have hr := T.distToRoot_eq_zero_iff.mp h0
        change par (Sum.inl 1) = Sum.inl 1 at hr
        simp [par] at hr
      omega
    omega
  refine ⟨T, hTdepth, fun T' r hTree hle4 => ?_⟩
  rw [hTdepth] at hle4
  let G' := subdivideGraph twoTrianglesGraph
  -- Helper: any 6-cycle `c : Fin 6 → W` disjoint from `r` forces `T'.depth ≥ 5`.
  have hcycle6 : ∀ (c : Fin 6 → _),
      Function.Injective c →
      (∀ i : Fin 6, G'.Adj (c i) (c (i + 1))) →
      (∀ i : Fin 6, c i ≠ r) → False := by
    intro c hc_inj hc_adj hc_ne_r
    let S : Finset _ := Finset.univ.image c
    have hS_ne : S.Nonempty := ⟨c 0, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := S.exists_min_image T'.distToRoot hS_ne
    obtain ⟨i₀, _, rfl⟩ := mem_image.mp hu₀S
    have hconn_step : ∀ (a : Fin 6) (k : ℕ),
        ∃ p : G'.Walk (c a) (c (a + ⟨k % 6, Nat.mod_lt k (by omega)⟩)),
          ∀ z ∈ p.support, ∃ j : Fin 6, z = c j ∧
            ∃ m ≤ k, j = a + ⟨m % 6, Nat.mod_lt m (by omega)⟩ := by
      intro a k
      induction k with
      | zero =>
        refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hz
        exact ⟨a, hz, 0, le_rfl, by simp⟩
      | succ k ih =>
        obtain ⟨p, hp⟩ := ih
        have hnext : (a + ⟨k % 6, Nat.mod_lt k (by omega)⟩) + 1 =
            a + ⟨(k + 1) % 6, Nat.mod_lt (k + 1) (by omega)⟩ := by
          ext; change ((a.1 + k % 6) % 6 + 1) % 6 = (a.1 + (k + 1) % 6) % 6; omega
        have hadj : G'.Adj (c (a + ⟨k % 6, Nat.mod_lt k (by omega)⟩))
            (c (a + ⟨(k + 1) % 6, Nat.mod_lt (k + 1) (by omega)⟩)) := by
          rw [← hnext]; exact hc_adj _
        refine ⟨p.concat hadj, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · obtain ⟨j, rfl, m, hm, hj⟩ := hp z hz
          exact ⟨j, rfl, m, Nat.le_succ_of_le hm, hj⟩
        · exact ⟨_, rfl, k + 1, le_rfl, rfl⟩
    have hfin_add : ∀ a b : Fin 6, a + ⟨(b - a).1 % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩ = b := by
      decide
    have hfin_sub_le : ∀ a b : Fin 6, b ≠ a → (b - (a + 1)).1 ≤ 4 := by decide
    have hfin_no_wrap : ∀ (a : Fin 6) (m : Fin 5),
        (a + 1) + ⟨m.1 % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩ ≠ a := by decide
    have hconnS : ∀ w ∈ S, ∃ p : G'.Walk (c i₀) w, ∀ z ∈ p.support, z ∈ S := by
      intro w hw
      obtain ⟨j, _, rfl⟩ := mem_image.mp hw
      let d : ℕ := (j - i₀).1
      have hd : i₀ + ⟨d % 6, Nat.mod_lt d (by omega)⟩ = j := hfin_add i₀ j
      obtain ⟨p, hp⟩ := hconn_step i₀ d
      refine ⟨p.copy rfl (by rw [hd]), fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hz
      obtain ⟨k', rfl, _⟩ := hp z hz
      exact mem_image.mpr ⟨k', mem_univ _, rfl⟩
    have hu₀_anc : ∀ w ∈ S, T'.IsAncestor (c i₀) w :=
      isAncestor_of_min_depth_on_connected T' hu₀_min hconnS
    have hu₀_ge1 : 1 ≤ T'.distToRoot (c i₀) := by
      have hne0 : T'.distToRoot (c i₀) ≠ 0 := fun h0 => by
        have hrt := T'.distToRoot_eq_zero_iff.mp h0
        have hr_in : c i₀ ∈ T'.roots := T'.mem_roots.mpr hrt
        rw [T'.roots_eq_singleton_of_isEliminationTree hTree, mem_singleton] at hr_in
        exact hc_ne_r i₀ hr_in
      omega
    -- S₁ = S \ {c i₀} is a 5-vertex path starting at `c (i₀ + 1)`, hence connected!
    let S₁ : Finset _ := S.erase (c i₀)
    have hsucc_ne : ∀ j : Fin 6, j + 1 ≠ j := by decide
    have hS₁_ne : S₁.Nonempty := ⟨c (i₀ + 1), mem_erase.mpr
      ⟨fun h => hsucc_ne i₀ (hc_inj h),
        mem_image.mpr ⟨i₀ + 1, mem_univ _, rfl⟩⟩⟩
    obtain ⟨u₁, hu₁S₁, hu₁_min⟩ := S₁.exists_min_image T'.distToRoot hS₁_ne
    have hu₁S : u₁ ∈ S := (mem_erase.mp hu₁S₁).2
    have hu₁_ne : u₁ ≠ c i₀ := (mem_erase.mp hu₁S₁).1
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp hu₁S
    have hconnS₁ : ∀ w ∈ S₁, ∃ p : G'.Walk (c i₁) w, ∀ z ∈ p.support, z ∈ S₁ := by
      -- Every vertex in S₁ is reachable from `c (i₀ + 1)` inside S₁ (indices `i₀+1, ..., i₀+5`)!
      have hreach_from_start : ∀ w ∈ S₁,
          ∃ p : G'.Walk (c (i₀ + 1)) w, ∀ z ∈ p.support, z ∈ S₁ := by
        intro w hw
        obtain ⟨hw_ne, hwS⟩ := mem_erase.mp hw
        obtain ⟨j, _, rfl⟩ := mem_image.mp hwS
        have hji₀ : j ≠ i₀ := fun h => hw_ne (congrArg c h)
        let d : ℕ := (j - (i₀ + 1)).1
        have hd_lt : d ≤ 4 := hfin_sub_le i₀ j hji₀
        have hd_eq : (i₀ + 1) + ⟨d % 6, Nat.mod_lt d (by omega)⟩ = j := hfin_add (i₀ + 1) j
        obtain ⟨p, hp⟩ := hconn_step (i₀ + 1) d
        refine ⟨p.copy rfl (by rw [hd_eq]), fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_copy] at hz
        obtain ⟨k', rfl, m, hm, rfl⟩ := hp z hz
        refine mem_erase.mpr ⟨fun h => ?_, mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
        exact hfin_no_wrap i₀ ⟨m, by omega⟩ (hc_inj h)
      intro w hw
      obtain ⟨p1, hp1⟩ := hreach_from_start (c i₁) hu₁S₁
      obtain ⟨p2, hp2⟩ := hreach_from_start w hw
      refine ⟨p1.reverse.append p2, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hz
      rcases hz with h | h
      · exact hp1 z h
      · exact hp2 z h
    have hu₁_anc : ∀ w ∈ S₁, T'.IsAncestor (c i₁) w :=
      isAncestor_of_min_depth_on_connected T' hu₁_min hconnS₁
    have hu₁_ge2 : 2 ≤ T'.distToRoot (c i₁) := by
      have hlt := (hu₀_anc (c i₁) hu₁S).distToRoot_lt_of_ne hu₁_ne.symm
      omega
    -- Among the 6 edges `(c k, c (k + 1))`, at least one avoids both `i₀` and `i₁`!
    have hex_edge_all : ∀ a b : Fin 6, ∃ k : Fin 6, k ≠ a ∧ k + 1 ≠ a ∧ k ≠ b ∧ k + 1 ≠ b := by
      decide
    obtain ⟨k, hk0, hk10, hk1, hk11⟩ := hex_edge_all i₀ i₁
    have hck_mem : c k ∈ S₁ :=
      mem_erase.mpr ⟨fun h => hk0 (hc_inj h), mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩
    have hck1_mem : c (k + 1) ∈ S₁ :=
      mem_erase.mpr ⟨fun h => hk10 (hc_inj h), mem_image.mpr ⟨k + 1, mem_univ _, rfl⟩⟩
    have hck_ge3 : 3 ≤ T'.distToRoot (c k) := by
      have hlt := (hu₁_anc (c k) hck_mem).distToRoot_lt_of_ne (fun h => hk1 (hc_inj h).symm)
      omega
    have hck1_ge3 : 3 ≤ T'.distToRoot (c (k + 1)) := by
      have hlt := (hu₁_anc (c (k + 1)) hck1_mem).distToRoot_lt_of_ne (fun h => hk11 (hc_inj h).symm)
      omega
    have hkne : c k ≠ c (k + 1) := fun h => hsucc_ne k (hc_inj h).symm
    have hge4 : 4 ≤ T'.distToRoot (c k) ∨ 4 ≤ T'.distToRoot (c (k + 1)) := by
      rcases T'.adj_comparable (hc_adj k) with h1 | h2
      · have hlt := h1.distToRoot_lt_of_ne hkne
        exact Or.inr (by omega)
      · have hlt := h2.distToRoot_lt_of_ne hkne.symm
        exact Or.inl (by omega)
    rcases hge4 with h | h
    · have hd := T'.depthOf_le_depth (c k)
      rw [RootedForest.depthOf_eq] at hd
      omega
    · have hd := T'.depthOf_le_depth (c (k + 1))
      rw [RootedForest.depthOf_eq] at hd
      omega
  -- Define the two disjoint 6-cycles `cL` (left K₃) and `cR` (right K₃) inside `G'`.
  let eL01 : {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset} :=
    ⟨s(Sum.inl 0, Sum.inl 1), SimpleGraph.mem_edgeFinset.mpr (show (0 : Fin 3) ≠ 1 by decide)⟩
  let eL12 : {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset} :=
    ⟨s(Sum.inl 1, Sum.inl 2), SimpleGraph.mem_edgeFinset.mpr (show (1 : Fin 3) ≠ 2 by decide)⟩
  let eL20 : {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset} :=
    ⟨s(Sum.inl 2, Sum.inl 0), SimpleGraph.mem_edgeFinset.mpr (show (2 : Fin 3) ≠ 0 by decide)⟩
  let eR01 : {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset} :=
    ⟨s(Sum.inr 0, Sum.inr 1), SimpleGraph.mem_edgeFinset.mpr (show (0 : Fin 3) ≠ 1 by decide)⟩
  let eR12 : {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset} :=
    ⟨s(Sum.inr 1, Sum.inr 2), SimpleGraph.mem_edgeFinset.mpr (show (1 : Fin 3) ≠ 2 by decide)⟩
  let eR20 : {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset} :=
    ⟨s(Sum.inr 2, Sum.inr 0), SimpleGraph.mem_edgeFinset.mpr (show (2 : Fin 3) ≠ 0 by decide)⟩
  let cL : Fin 6 → (Fin 3 ⊕ Fin 3) ⊕ {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset}
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inr eL01
    | 2 => Sum.inl (Sum.inl 1)
    | 3 => Sum.inr eL12
    | 4 => Sum.inl (Sum.inl 2)
    | 5 => Sum.inr eL20
  let cR : Fin 6 → (Fin 3 ⊕ Fin 3) ⊕ {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset}
    | 0 => Sum.inl (Sum.inr 0)
    | 1 => Sum.inr eR01
    | 2 => Sum.inl (Sum.inr 1)
    | 3 => Sum.inr eR12
    | 4 => Sum.inl (Sum.inr 2)
    | 5 => Sum.inr eR20
  let vertCode : Fin 3 ⊕ Fin 3 → ℕ
    | Sum.inl i => i.1 + 1
    | Sum.inr i => i.1 + 10
  let codeRaw : (Fin 3 ⊕ Fin 3) ⊕ Sym2 (Fin 3 ⊕ Fin 3) → ℕ
    | Sum.inl (Sum.inl i) => 2 * i.1
    | Sum.inl (Sum.inr i) => 100 + 2 * i.1
    | Sum.inr s => Sym2.lift ⟨fun x y => 10 * (vertCode x + vertCode y),
        fun x y => by simp [Nat.add_comm]⟩ s
  let code :
      (Fin 3 ⊕ Fin 3) ⊕ {e : Sym2 (Fin 3 ⊕ Fin 3) // e ∈ twoTrianglesGraph.edgeFinset} → ℕ :=
    fun x => codeRaw (Sum.map id Subtype.val x)
  let valL : Fin 6 → ℕ
    | 0 => 0
    | 1 => 30
    | 2 => 2
    | 3 => 50
    | 4 => 4
    | 5 => 40
  let valR : Fin 6 → ℕ
    | 0 => 100
    | 1 => 210
    | 2 => 102
    | 3 => 230
    | 4 => 104
    | 5 => 220
  have hcodeL : ∀ i : Fin 6, code (cL i) = valL i := by
    intro i; fin_cases i <;> rfl
  have hcodeR : ∀ i : Fin 6, code (cR i) = valR i := by
    intro i; fin_cases i <;> rfl
  have hvalL_inj : ∀ i j : Fin 6, valL i = valL j → i = j := by decide
  have hvalR_inj : ∀ i j : Fin 6, valR i = valR j → i = j := by decide
  have hval_disj : ∀ i j : Fin 6, valL i ≠ valR j := by decide
  have hcL_inj : Function.Injective cL := fun i j h =>
    hvalL_inj i j (by rw [← hcodeL i, ← hcodeL j, h])
  have hcR_inj : Function.Injective cR := fun i j h =>
    hvalR_inj i j (by rw [← hcodeR i, ← hcodeR j, h])
  have hcL_adj : ∀ i : Fin 6, G'.Adj (cL i) (cL (i + 1)) := by
    intro i
    fin_cases i
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  have hcR_adj : ∀ i : Fin 6, G'.Adj (cR i) (cR (i + 1)) := by
    intro i
    fin_cases i
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  have hdisj_LR : ∀ i j : Fin 6, cL i ≠ cR j := fun i j h =>
    hval_disj i j (by rw [← hcodeL i, ← hcodeR j, h])
  by_cases hrL : ∃ i : Fin 6, cL i = r
  · obtain ⟨i, rfl⟩ := hrL
    exact hcycle6 cR hcR_inj hcR_adj fun j h => hdisj_LR i j h.symm
  · exact hcycle6 cL hcL_inj hcL_adj fun i hi => hrL ⟨i, hi⟩

end Subdivision

end Papers.arxiv_2603_24492
