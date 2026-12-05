module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kiyoshi Hashimoto, Alexanna Little
   Berg, Priyaa Varshinee Srinivasan, "Categorical Message Passing Language (CaMPL) for
   programmers", arXiv:2605.09491, https://arxiv.org/abs/2605.09491. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Acyclic Communication Graph Topology Lemmas for CaMPL

This module establishes the `SimpleGraph` lemmas supporting runtime topology acyclicity and
deadlock freedom for CaMPL (`arXiv:2605.09491` §1, lines 192–197; Appendix D, Figures 1–2):

- `closed_trail_nil_of_isAcyclic`: every closed trail in an acyclic graph is trivial.
- `isAcyclic_of_edgeInj_hom` and `not_reachable_of_edgeInj_hom_eq`: edge-injective graph
  homomorphisms reflect acyclicity and separate distinct fibers.
- `isAcyclic_of_le`: subgraphs of acyclic graphs are acyclic (`close`/`halt`).
- `isAcyclic_plugEdge`: splitting a vertex disjointly and adding an edge between the two
  halves preserves `SimpleGraph.IsAcyclic` (`plug`).
- `isAcyclic_forkSplitEdge`: deleting an edge `u — v`, splitting `u` into `u` and fresh `u'`,
  and connecting both to `v` preserves `SimpleGraph.IsAcyclic` (`fork`/`split` on `(*)`/`(+)`).
- `isAcyclic_suppressDegTwo`: suppressing a degree-2 vertex `u` with distinct neighbors `x, y`
  into edge `x — y` preserves `SimpleGraph.IsAcyclic` (`|=|`).
- `exists_mutual_wait_of_isAcyclic`: in any nonempty finite vertex set `S` of an acyclic graph,
  any function `f : ℕ → ℕ` choosing an adjacent vertex inside `S` for each `u ∈ S` must have a
  mutual pair `f u = v ∧ f v = u` (the core graph-theoretic step of deadlock freedom).

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

open SimpleGraph

/-- In an acyclic graph, every closed trail is `nil`. -/
theorem closed_trail_nil_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {v : V} {p : G.Walk v v} (hp : p.IsTrail) : p = .nil := by
  have hpath : p.IsPath := (hG.isPath_iff_isTrail p).2 hp
  cases p with
  | nil => rfl
  | cons hadj rest =>
    have hnodup : (v :: rest.support).Nodup := hpath.support_nodup
    have hmem : v ∈ rest.support := rest.end_mem_support
    exact False.elim ((List.nodup_cons.1 hnodup).1 hmem)

/-- A subgraph of an acyclic graph is acyclic. -/
theorem isAcyclic_of_le {V : Type*} {H G : SimpleGraph V}
    (hle : H ≤ G) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro v p hp
  have htr : (p.map (Hom.ofLE hle)).IsTrail := by
    refine ⟨?_⟩
    rw [Walk.edges_map]
    simpa using hp.edges_nodup
  have hnil := closed_trail_nil_of_isAcyclic hG htr
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons _ _ => simp [Walk.map] at hnil

/-- Edge-injectivity condition on a graph homomorphism `φ : H →g G`: distinct adjacent edges of `H`
map to distinct edges of `G`. -/
def IsEdgeInj {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} (φ : H →g G) : Prop :=
  ∀ {u₁ v₁ u₂ v₂ : V}, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
    s(φ u₁, φ v₁) = s(φ u₂, φ v₂) → s(u₁, v₁) = s(u₂, v₂)

private lemma walk_map_isTrail_of_isEdgeInj {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H →g G) (hinj : IsEdgeInj φ) {u v : V} {p : H.Walk u v} (hp : p.IsTrail) :
    (p.map φ).IsTrail := by
  refine ⟨?_⟩
  rw [Walk.edges_map]
  refine List.Nodup.map_on ?_ hp.edges_nodup
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have hadj₁ : H.Adj a₁ b₁ := p.adj_of_mem_edges he₁
      have hadj₂ : H.Adj a₂ b₂ := p.adj_of_mem_edges he₂
      exact hinj hadj₁ hadj₂ heq

/-- An edge-injective graph homomorphism into an acyclic graph reflects acyclicity. -/
theorem isAcyclic_of_edgeInj_hom {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H →g G) (hinj : IsEdgeInj φ) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro v p hp
  have htr : (p.map φ).IsTrail := walk_map_isTrail_of_isEdgeInj φ hinj hp.isTrail
  have hnil := closed_trail_nil_of_isAcyclic hG htr
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons _ _ => simp [Walk.map] at hnil

/-- Distinct vertices mapped to the same vertex by an edge-injective homomorphism into an acyclic
graph cannot be connected by a path. -/
theorem not_reachable_of_edgeInj_hom_eq {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H →g G) (hinj : IsEdgeInj φ) (hG : G.IsAcyclic)
    {u v : V} (hne : u ≠ v) (hφ : φ u = φ v) : ¬ H.Reachable u v := by
  classical
  rintro ⟨p⟩
  let q := p.toPath
  have htr : (q.1.map φ).IsTrail := walk_map_isTrail_of_isEdgeInj φ hinj q.2.isTrail
  have htr' : ((q.1.map φ).copy rfl hφ.symm).IsTrail := (Walk.isTrail_copy _ _ _).2 htr
  have hnil := closed_trail_nil_of_isAcyclic hG htr'
  have hlen : q.1.length = 0 := by
    have h1 : ((q.1.map φ).copy rfl hφ.symm).length = 0 := by rw [hnil]; rfl
    simpa [Walk.length_copy, Walk.length_map] using h1
  cases hq : q.1 with
  | nil => exact hne rfl
  | cons _ _ =>
    rw [hq] at hlen
    simp at hlen

/-- Deleting an edge `u — v` from an acyclic graph disconnects `u` and `v`. -/
theorem not_reachable_deleteEdge_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u v : V} (hadj : G.Adj u v) :
    ¬ (G.deleteEdges {s(u, v)}).Reachable u v := by
  classical
  rintro ⟨p⟩
  let q := p.toPath
  have hle : G.deleteEdges {s(u, v)} ≤ G := deleteEdges_le _
  let qG : G.Walk u v := q.1.map (Hom.ofLE hle)
  have hedges : qG.edges = q.1.edges := by
    change (q.1.map (Hom.ofLE hle)).edges = q.1.edges
    rw [Walk.edges_map]
    simp
  have hnotmem : s(v, u) ∉ qG.edges := by
    rw [hedges]
    intro hmem
    have hdel : (G.deleteEdges {s(u, v)}).Adj v u := q.1.adj_of_mem_edges hmem
    have hnot : s(v, u) ∉ ({s(u, v)} : Set (Sym2 V)) := (deleteEdges_adj.1 hdel).2
    exact hnot (by rw [Sym2.eq_swap]; rfl)
  have htr : qG.IsTrail := ⟨hedges ▸ q.2.isTrail.edges_nodup⟩
  have hclosed : (Walk.cons hadj.symm qG).IsTrail :=
    Walk.IsTrail.cons htr hadj.symm hnotmem
  have hnil := closed_trail_nil_of_isAcyclic hG hclosed
  cases hnil

/-- Disjoint vertex split specification: `H` splits vertex `w` of `G` into `w` and fresh `w'`
(isolated in `G`, `w' ≠ w`) by redirecting a subset of `w`'s incident edges to `w'` without
adding an edge between `w` and `w'`. -/
structure IsVertexSplit (G H : SimpleGraph ℕ) (w w' : ℕ) : Prop where
  /-- The fresh vertex differs from `w`. -/
  hne : w' ≠ w
  /-- The fresh vertex has no incident edges in `G`. -/
  fresh : ∀ z, ¬ G.Adj w' z
  /-- `H` has no edge between `w` and `w'`. -/
  noBridge : ¬ H.Adj w w'
  /-- Every edge of `H` projects under `w' ↦ w` to an edge of `G`. -/
  proj : ∀ u v, H.Adj u v → G.Adj (if u = w' then w else u) (if v = w' then w else v)
  /-- No neighbor `z` of `w` is adjacent to both `w` and `w'` in `H`. -/
  disjoint : ∀ z, ¬ (H.Adj w z ∧ H.Adj w' z)

private def vertexSplitHom {G H : SimpleGraph ℕ} {w w' : ℕ}
    (hs : IsVertexSplit G H w w') : H →g G where
  toFun x := if x = w' then w else x
  map_rel' h := hs.proj _ _ h

private lemma vertexSplit_resolve {G H : SimpleGraph ℕ} {w w' : ℕ}
    (hs : IsVertexSplit G H w w') {a b c d : ℕ}
    (hab : H.Adj a b) (hcd : H.Adj c d)
    (h1 : (if a = w' then w else a) = (if c = w' then w else c))
    (h2 : (if b = w' then w else b) = (if d = w' then w else d)) :
    a = c ∧ b = d := by
  have hna : a = w' → b ≠ w := fun ha hb ↦ hs.noBridge (hb ▸ ha ▸ hab.symm)
  have hnb : b = w' → a ≠ w := fun hb ha ↦ hs.noBridge (ha ▸ hb ▸ hab)
  have hnc : c = w' → d ≠ w := fun hc hd ↦ hs.noBridge (hd ▸ hc ▸ hcd.symm)
  have hnd : d = w' → c ≠ w := fun hd hc ↦ hs.noBridge (hc ▸ hd ▸ hcd)
  by_cases ha : a = w' <;> by_cases hc : c = w'
  · rw [ha] at hab ⊢
    rw [hc] at hcd ⊢
    by_cases hb : b = w'
    · exact False.elim (H.ne_of_adj hab hb.symm)
    · by_cases hd : d = w'
      · exact False.elim (H.ne_of_adj hcd hd.symm)
      · simp only [hb, hd, ↓reduceIte] at h2
        exact ⟨rfl, h2⟩
  · simp only [ha, hc, ↓reduceIte] at h1
    rw [ha] at hab
    rw [← h1] at hcd hnd
    by_cases hb : b = w'
    · exact False.elim (H.ne_of_adj hab hb.symm)
    · by_cases hd : d = w'
      · exact False.elim (hnd hd rfl)
      · simp only [hb, hd, ↓reduceIte] at h2
        rw [h2] at hab
        exact False.elim (hs.disjoint d ⟨hcd, hab⟩)
  · simp only [ha, hc, ↓reduceIte] at h1
    rw [hc] at hcd
    rw [h1] at hab hnb
    by_cases hb : b = w'
    · exact False.elim (hnb hb rfl)
    · by_cases hd : d = w'
      · exact False.elim (H.ne_of_adj hcd hd.symm)
      · simp only [hb, hd, ↓reduceIte] at h2
        rw [h2] at hab
        exact False.elim (hs.disjoint d ⟨hab, hcd⟩)
  · simp only [ha, hc, ↓reduceIte] at h1
    rw [h1] at hab ⊢
    by_cases hb : b = w' <;> by_cases hd : d = w'
    · exact ⟨rfl, hb.trans hd.symm⟩
    · simp only [hb, hd, ↓reduceIte] at h2
      rw [hb] at hab
      rw [← h2] at hcd
      exact False.elim (hs.disjoint c ⟨hcd.symm, hab.symm⟩)
    · simp only [hb, hd, ↓reduceIte] at h2
      rw [hd] at hcd
      rw [h2] at hab
      exact False.elim (hs.disjoint c ⟨hab.symm, hcd.symm⟩)
    · simp only [hb, hd, ↓reduceIte] at h2
      exact ⟨rfl, h2⟩

private lemma vertexSplitHom_isEdgeInj {G H : SimpleGraph ℕ} {w w' : ℕ}
    (hs : IsVertexSplit G H w w') : IsEdgeInj (vertexSplitHom hs) := by
  intro u₁ v₁ u₂ v₂ h₁ h₂ heq
  have hmap := Sym2.eq_iff.1 heq
  dsimp [vertexSplitHom] at hmap
  rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases vertexSplit_resolve hs h₁ h₂ h1 h2 with ⟨rfl, rfl⟩
    rfl
  · rcases vertexSplit_resolve hs h₁ h₂.symm h1 h2 with ⟨rfl, rfl⟩
    exact Sym2.eq_swap

/-- Disjoint vertex splitting preserves acyclicity and leaves `w` and `w'` in separate
components. -/
theorem isAcyclic_and_not_reachable_vertexSplit {G H : SimpleGraph ℕ} {w w' : ℕ}
    (hG : G.IsAcyclic) (hs : IsVertexSplit G H w w') :
    H.IsAcyclic ∧ ¬ H.Reachable w w' := by
  refine ⟨isAcyclic_of_edgeInj_hom (vertexSplitHom hs) (vertexSplitHom_isEdgeInj hs) hG, ?_⟩
  exact not_reachable_of_edgeInj_hom_eq (vertexSplitHom hs) (vertexSplitHom_isEdgeInj hs) hG
    hs.hne.symm (by simp [vertexSplitHom, hs.hne.symm])

/-- Acyclicity preservation for `plug` (`arXiv:2605.09491` §1–§2): splitting vertex `w` disjointly
into `w` and fresh `w'` and adding the bridge edge `w — w'` preserves `SimpleGraph.IsAcyclic`. -/
theorem isAcyclic_plugEdge {G H : SimpleGraph ℕ} {w w' : ℕ}
    (hG : G.IsAcyclic) (hs : IsVertexSplit G H w w') :
    (H ⊔ SimpleGraph.edge w w').IsAcyclic := by
  rcases isAcyclic_and_not_reachable_vertexSplit hG hs with ⟨hH, hnr⟩
  exact hH.sup_edge_of_not_reachable hnr

/-- Acyclicity preservation for `fork`/`split` on `(*)` and `(+)` (`arXiv:2605.09491` §4.2.2,
Appendix D Figures 1–2): deleting edge `u — v`, splitting `u` disjointly into `u` and fresh `u'`,
and adding edges `u — v` and `u' — v` preserves `SimpleGraph.IsAcyclic`. -/
theorem isAcyclic_forkSplitEdge {G H : SimpleGraph ℕ} {u u' v : ℕ}
    (hG : G.IsAcyclic) (hadj : G.Adj u v) (hvu' : v ≠ u')
    (hs : IsVertexSplit (G.deleteEdges {s(u, v)}) H u u') :
    ((H ⊔ SimpleGraph.edge u v) ⊔ SimpleGraph.edge u' v).IsAcyclic := by
  have hG0 : (G.deleteEdges {s(u, v)}).IsAcyclic := isAcyclic_of_le (deleteEdges_le _) hG
  have hnr0 : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
    not_reachable_deleteEdge_of_isAcyclic hG hadj
  rcases isAcyclic_and_not_reachable_vertexSplit hG0 hs with ⟨hH, hnr_uu'⟩
  have hnr_uv : ¬ H.Reachable u v := by
    rintro ⟨p⟩
    have hp := p.map (vertexSplitHom hs)
    have hφu : vertexSplitHom hs u = u := by simp [vertexSplitHom, hs.hne.symm]
    have hφv : vertexSplitHom hs v = v := by simp [vertexSplitHom, hvu']
    exact hnr0 ⟨hp.copy hφu hφv⟩
  have hnr_u'v : ¬ H.Reachable u' v := by
    rintro ⟨p⟩
    have hp := p.map (vertexSplitHom hs)
    have hφu' : vertexSplitHom hs u' = u := by simp [vertexSplitHom]
    have hφv : vertexSplitHom hs v = v := by simp [vertexSplitHom, hvu']
    exact hnr0 ⟨hp.copy hφu' hφv⟩
  have hH1 : (H ⊔ SimpleGraph.edge u v).IsAcyclic := hH.sup_edge_of_not_reachable hnr_uv
  have hnr_u'v1 : ¬ (H ⊔ SimpleGraph.edge u v).Reachable u' v := by
    rintro ⟨p⟩
    have hreach_or : ∀ {x y : ℕ}, (H ⊔ SimpleGraph.edge u v).Walk x y →
        H.Reachable x y ∨ (H.Reachable x u ∨ H.Reachable x v) := by
      intro x y w
      induction w with
      | nil => exact Or.inl (Reachable.refl _)
      | @cons a b c hab _ ih =>
        rcases hab with hH_ab | hE_ab
        · rcases ih with h1 | h2 | h3
          · exact Or.inl (Reachable.trans ⟨Walk.cons hH_ab .nil⟩ h1)
          · exact Or.inr (Or.inl (Reachable.trans ⟨Walk.cons hH_ab .nil⟩ h2))
          · exact Or.inr (Or.inr (Reachable.trans ⟨Walk.cons hH_ab .nil⟩ h3))
        · rcases ((SimpleGraph.edge_adj u v a b).1 hE_ab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl (Reachable.refl _))
          · exact Or.inr (Or.inr (Reachable.refl _))
    rcases hreach_or p with h1 | h2 | h3
    · exact hnr_u'v h1
    · exact hnr_uu' h2.symm
    · exact hnr_u'v h3
  exact hH1.sup_edge_of_not_reachable hnr_u'v1

/-- Acyclicity preservation for channel identification `|=|` (`arXiv:2605.09491` Table 1, L644):
removing a vertex `u` with distinct neighbors `x ≠ y` from an acyclic graph `G` and adding edge
`x — y` preserves `SimpleGraph.IsAcyclic`. -/
theorem isAcyclic_suppressDegTwo {G H : SimpleGraph ℕ} {u x y : ℕ}
    (hG : G.IsAcyclic) (hux : G.Adj u x) (huy : G.Adj u y) (hxy : x ≠ y)
    (hHle : H ≤ G) (hH_no_u : ∀ a b, H.Adj a b → a ≠ u ∧ b ≠ u) :
    (H ⊔ SimpleGraph.edge x y).IsAcyclic := by
  have hH : H.IsAcyclic := isAcyclic_of_le hHle hG
  have hnr : ¬ H.Reachable x y := by
    rintro ⟨p⟩
    let q := p.toPath
    have hq_no_u : u ∉ q.1.support := by
      intro hmem
      cases hq : q.1 with
      | nil =>
        have hxu : u = x := by simpa [hq] using hmem
        exact (G.ne_of_adj hux) hxu
      | cons hab rest =>
        rw [hq, Walk.support_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact (hH_no_u _ _ hab).1 rfl
        · have hne : ∀ {a b : ℕ} (w : H.Walk a b), a ≠ u → u ∉ w.support := by
            intro a b w ha
            induction w with
            | nil => simp [ha.symm]
            | @cons c d e hcd _ ih =>
              simp only [Walk.support_cons, List.mem_cons, not_or]
              exact ⟨ha.symm, ih (hH_no_u _ _ hcd).2⟩
          exact hne rest (hH_no_u _ _ hab).2 hmem'
    let hmap : G.Walk x y := q.1.map (Hom.ofLE hHle)
    have hmap_edges : hmap.edges = q.1.edges := by
      change (q.1.map (Hom.ofLE hHle)).edges = q.1.edges
      rw [Walk.edges_map]
      simp
    have hmap_supp : hmap.support = q.1.support := by
      change (q.1.map (Hom.ofLE hHle)).support = q.1.support
      rw [Walk.support_map]
      simp
    have htr : hmap.IsTrail := ⟨hmap_edges ▸ q.2.isTrail.edges_nodup⟩
    have hno_ux : s(u, x) ∉ hmap.edges := by
      intro hmem
      have hu_supp : u ∈ hmap.support := hmap.fst_mem_support_of_mem_edges hmem
      rw [hmap_supp] at hu_supp
      exact hq_no_u hu_supp
    have hno_yu : s(y, u) ∉ hmap.edges := by
      intro hmem
      have hu_supp : u ∈ hmap.support := hmap.snd_mem_support_of_mem_edges hmem
      rw [hmap_supp] at hu_supp
      exact hq_no_u hu_supp
    have hclosed : (Walk.cons hux (hmap.concat huy.symm)).IsTrail := by
      refine Walk.IsTrail.cons (Walk.IsTrail.concat htr huy.symm hno_yu) hux ?_
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (h1 | h2)
      · exact hno_ux h1
      · rcases Sym2.eq_iff.1 h2 with ⟨h3, _⟩ | ⟨_, h4⟩
        · exact G.ne_of_adj huy h3
        · exact hxy h4
    have hnil := closed_trail_nil_of_isAcyclic hG hclosed
    cases hnil
  exact hH.sup_edge_of_not_reachable hnr

/-!
## Mutual-Waiting Theorem on Finite Acyclic Graphs (Deadlock-Freedom Core)
-/

private def iterWalk {G : SimpleGraph ℕ} (seq : ℕ → ℕ)
    (hadj : ∀ n, G.Adj (seq n) (seq (n + 1))) (i : ℕ) :
    (k : ℕ) → G.Walk (seq i) (seq (i + k))
  | 0 => .nil
  | k + 1 =>
    (iterWalk seq hadj i k).concat (by simpa [Nat.add_assoc] using hadj (i + k))

private lemma iterWalk_length {G : SimpleGraph ℕ} (seq : ℕ → ℕ)
    (hadj : ∀ n, G.Adj (seq n) (seq (n + 1))) (i k : ℕ) :
    (iterWalk seq hadj i k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterWalk, Walk.length_concat, ih]

private lemma iterWalk_edges {G : SimpleGraph ℕ} (seq : ℕ → ℕ)
    (hadj : ∀ n, G.Adj (seq n) (seq (n + 1))) (i k : ℕ) :
    (iterWalk seq hadj i k).edges =
      (List.range k).map (fun t ↦ s(seq (i + t), seq (i + t + 1))) := by
  induction k with
  | zero => simp [iterWalk]
  | succ k ih =>
    simp only [iterWalk, Walk.edges_concat, ih, List.range_succ, List.map_append,
      List.map_singleton, List.concat_eq_append, Nat.add_assoc]

/-- **Core Acyclic Mutual-Waiting Theorem**: in any nonempty finite set `S` of vertices of an
acyclic graph `G`, if every `u ∈ S` selects an adjacent neighbor `f u ∈ S`, then some adjacent
pair `u, v ∈ S` mutually select each other (`f u = v ∧ f v = u`). This directly powers the
proof of CaMPL deadlock freedom (`arXiv:2605.09491` §1, lines 192–197). -/
theorem exists_mutual_wait_of_isAcyclic {G : SimpleGraph ℕ} (hG : G.IsAcyclic)
    {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℕ)
    (hf : ∀ u ∈ S, f u ∈ S ∧ G.Adj u (f u)) :
    ∃ u ∈ S, ∃ v ∈ S, f u = v ∧ f v = u ∧ G.Adj u v := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨u₀, hu₀⟩ := hS
  let seq : ℕ → ℕ := fun n ↦ f^[n] u₀
  have hstep : ∀ n, seq (n + 1) = f (seq n) := fun n ↦ Function.iterate_succ_apply' f n u₀
  have hmem : ∀ n, seq n ∈ S := by
    intro n
    induction n with
    | zero => exact hu₀
    | succ n ih =>
      rw [hstep]
      exact (hf _ ih).1
  have hadj : ∀ n, G.Adj (seq n) (seq (n + 1)) := by
    intro n
    rw [hstep]
    exact (hf _ (hmem n)).2
  have hne2 : ∀ n, seq (n + 2) ≠ seq n := by
    intro n heq
    have h1 : f (seq n) = seq (n + 1) := (hstep n).symm
    have h2 : f (seq (n + 1)) = seq n := by rw [← hstep (n + 1), heq]
    exact hno (seq n) (hmem n) (seq (n + 1)) (hmem (n + 1)) h1 h2 (hadj n)
  have hex : ∃ k, 0 < k ∧ ∃ i, seq i = seq (i + k) := by
    have hlt : S.card < (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
    have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin (S.card + 1))), seq a.val ∈ S :=
      fun a _ ↦ hmem a.val
    obtain ⟨a, _, b, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · refine ⟨b.val - a.val, Nat.sub_pos_of_lt hlt', a.val, ?_⟩
      simpa [Nat.add_sub_of_le (Nat.le_of_lt hlt')] using heq
    · refine ⟨a.val - b.val, Nat.sub_pos_of_lt hgt', b.val, ?_⟩
      simpa [Nat.add_sub_of_le (Nat.le_of_lt hgt')] using heq.symm
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ ∃ i, seq i = seq (i + k) := Nat.find_spec hex
  have hk_min : ∀ m < k, ¬ (0 < m ∧ ∃ i, seq i = seq (i + m)) :=
    fun m hm ↦ Nat.find_min hex hm
  obtain ⟨i, hi⟩ := hk_spec.2
  have hk3 : 3 ≤ k := by
    by_contra hlt3
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with hk1 | hk2
    · rw [hk1] at hi
      exact G.ne_of_adj (hadj i) hi
    · rw [hk2] at hi
      exact hne2 i hi.symm
  have hdistinct : ∀ t₁ t₂, t₁ < k → t₂ < k → seq (i + t₁) = seq (i + t₂) → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · refine hk_min (t₂ - t₁) (by omega) ⟨by omega, i + t₁, ?_⟩
      have hadd : i + t₁ + (t₂ - t₁) = i + t₂ := by omega
      rw [hadd]
      exact heq
    · refine hk_min (t₁ - t₂) (by omega) ⟨by omega, i + t₂, ?_⟩
      have hadd : i + t₂ + (t₁ - t₂) = i + t₁ := by omega
      rw [hadd]
      exact heq.symm
  let w : G.Walk (seq i) (seq i) := (iterWalk seq hadj i k).copy rfl hi.symm
  have htr : w.IsTrail := by
    rw [Walk.isTrail_copy]
    refine ⟨?_⟩
    rw [iterWalk_edges, List.nodup_map_iff_inj_on List.nodup_range]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [List.mem_range] at ht₁ ht₂
    rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hdistinct t₁ t₂ ht₁ ht₂ h1
    · have hwrap : ∀ t < k, t + 1 < k ∨ t + 1 = k := fun t ht ↦ by omega
      rcases hwrap t₁ ht₁ with ht₁' | ht₁'
      · rcases hwrap t₂ ht₂ with ht₂' | ht₂'
        · have e1 := hdistinct t₁ (t₂ + 1) ht₁ ht₂' (by simpa [Nat.add_assoc] using h1)
          have e2 := hdistinct (t₁ + 1) t₂ ht₁' ht₂ (by simpa [Nat.add_assoc] using h2)
          omega
        · rw [Nat.add_assoc, ht₂', ← hi] at h1
          have e1 := hdistinct t₁ 0 ht₁ (by omega) (by simpa using h1)
          have e2 := hdistinct (t₁ + 1) t₂ ht₁' ht₂ (by simpa [Nat.add_assoc] using h2)
          omega
      · rw [Nat.add_assoc, ht₁', ← hi] at h2
        rcases hwrap t₂ ht₂ with ht₂' | ht₂'
        · have e1 := hdistinct t₁ (t₂ + 1) ht₁ ht₂' (by simpa [Nat.add_assoc] using h1)
          have e2 := hdistinct 0 t₂ (by omega) ht₂ (by simpa using h2)
          omega
        · omega
  have hnil := closed_trail_nil_of_isAcyclic hG htr
  have hlen : w.length = 0 := by rw [hnil]; rfl
  rw [Walk.length_copy, iterWalk_length] at hlen
  omega

end Papers.arxiv_2605_09491
