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

public import Papers.arxiv_2605_14882.CactusShift
public import Papers.arxiv_2605_14882.Shifting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Shifting Perturbations on `k`-Cactus Cycles

Cycle-shifting invariance and strict largest-matching-root increase lemmas for `k`-cacti and
linear `k`-cacti needed by Lemma 4.4(c) (`\label{structurallma}`, lines 1478–1492), Theorem 4.5
(A3)/(A4) (`\label{MainresutCactus111}`, lines 1540–1578), and Theorem 4.6 (`k = 2`,
`\label{MainresutCactus222}`, lines 1592–1599) of `arXiv:2605.14882v1`. All results are proved
under standard Lean axioms. Source discrepancies: none in this module.
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

variable {V : Type*}

/-! ### Section 1: Walk, Incidence, and Acyclic-Path Helpers -/

private lemma walkCycleInc_append {H : Hypergraph V} :
    ∀ {a b c : V} (p : H.Walk a b) (q : H.Walk b c),
      walkCycleInc (p.append q) = walkCycleInc p ∪ walkCycleInc q
  | _, _, _, .nil _, _ => by simp
  | _, _, _, .cons _ _ _ _ _ p, q => by
      simp only [Walk.cons_append, walkCycleInc_cons, walkCycleInc_append p q, Set.union_assoc]

private lemma walkCycleInc_reverse {H : Hypergraph V} :
    ∀ {a b : V} (w : H.Walk a b), walkCycleInc w.reverse = walkCycleInc w
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ _ _ _ p => by
      rw [Walk.reverse, walkCycleInc_append, walkCycleInc_reverse p, Walk.single, walkCycleInc_cons,
        walkCycleInc_nil, Set.union_empty, walkCycleInc_cons]
      ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma walk_append_assoc {H : Hypergraph V} :
    ∀ {a b c d : V} (p : H.Walk a b) (q : H.Walk b c) (r : H.Walk c d),
      (p.append q).append r = p.append (q.append r)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons _ _ _ _ _ p, q, r => congrArg (Walk.cons _ _ _ _ _) (walk_append_assoc p q r)

private lemma walk_append_nil {H : Hypergraph V} :
    ∀ {a b : V} (p : H.Walk a b), p.append (.nil p.end_mem) = p
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ _ _ _ p => congrArg (Walk.cons _ _ _ _ _) (walk_append_nil p)

private lemma walk_reverse_append {H : Hypergraph V} :
    ∀ {a b c : V} (p : H.Walk a b) (q : H.Walk b c),
      (p.append q).reverse = q.reverse.append p.reverse
  | _, _, _, .nil _, _ => by simp [Walk.reverse, walk_append_nil]
  | _, _, _, .cons _ _ _ _ _ p, q => by
      simp only [Walk.cons_append, Walk.reverse, walk_reverse_append p q, walk_append_assoc]

private lemma ne_of_isPath_length_pos {H : Hypergraph V} :
    ∀ {a b : V} (w : H.Walk a b), w.IsPath → 1 ≤ w.length → a ≠ b
  | _, _, .nil _, _, hlen => by simp at hlen
  | _, _, .cons _ _ _ _ _ r, hw, _ => fun h ↦ (List.nodup_cons.mp hw.1).1 (h ▸ r.end_mem_vertices)

private def liftWalkEdges {G₁ G₂ : Hypergraph V} :
    ∀ {a b : V} (w : G₁.Walk a b), b ∈ V(G₂) → (∀ e ∈ w.edges, e ∈ E(G₂)) → G₂.Walk a b
  | _, _, .nil _, hb, _ => .nil hb
  | _, _, .cons e _ ha hc hac p, hb, hE =>
    .cons e (hE e (.head _)) ha hc hac (liftWalkEdges p hb fun f hf ↦ hE f (.tail _ hf))

private lemma liftWalkEdges_vertices {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges w hb hE).vertices = w.vertices := by induction w <;> simp [liftWalkEdges, *]

private lemma liftWalkEdges_edges {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges w hb hE).edges = w.edges := by induction w <;> simp [liftWalkEdges, *]

private lemma liftWalkEdges_inc {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    walkCycleInc (liftWalkEdges w hb hE) = walkCycleInc w := by
  induction w <;> simp [liftWalkEdges, *]

private lemma liftWalkEdges_isPath {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) (hw : w.IsPath) :
    (liftWalkEdges w hb hE).IsPath := by
  rw [Walk.isPath_iff, liftWalkEdges_vertices, liftWalkEdges_edges]; exact hw

private lemma liftWalkEdges_isCycle {G₁ G₂ : Hypergraph V} {a : V} (w : G₁.Walk a a)
    (ha : a ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) (hw : w.IsCycle) :
    (liftWalkEdges w ha hE).IsCycle := by
  rw [Walk.isCycle_iff, ← Walk.length_edges, liftWalkEdges_edges, liftWalkEdges_vertices,
    Walk.length_edges, ← Walk.isCycle_iff]; exact hw

private lemma reach_left_of_mem_edges {G : Hypergraph V} :
    ∀ {a b : V} (w : G.Walk a b) {f : Set V}, f ∈ w.edges → ∀ z ∈ f, G.VertReachable a z
  | _, _, .nil _, _, hf, _, _ => by simp at hf
  | _, _, .cons e he ha hb _ p, _, hf, z, hzf => (List.mem_cons.mp hf).elim
      (fun hfe ↦ VertReachable.of_mem_edgeSet he ha (hfe ▸ hzf))
      fun hfp ↦ (VertReachable.of_mem_edgeSet he ha hb).trans (reach_left_of_mem_edges p hfp z hzf)

private lemma split_walk_at_edge {G : Hypergraph V} :
    ∀ {a b : V} (w : G.Walk a b) {e : Set V}, e ∈ w.edges →
      ∃ (x y : V) (he : e ∈ E(G)) (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y)
        (q₁ : G.Walk a x) (q₂ : G.Walk y b),
        w = q₁.append (.cons e he hx hy hxy q₂) ∧ e ∉ q₁.edges
  | _, _, .nil _, _, he => by simp at he
  | a, _, @Walk.cons _ _ _ c _ f hf ha hc hac r, e, he => by
    by_cases hfe : f = e
    · subst hfe
      exact ⟨a, c, hf, ha, hc, hac, .nil (G.mem_vertexSet_of_mem_edgeSet hf ha), r, rfl, by simp⟩
    · obtain ⟨x, y, heG, hx, hy, hxy, q₁, q₂, hr_eq, hnot⟩ :=
        split_walk_at_edge r ((List.mem_cons.mp he).resolve_left fun h ↦ hfe h.symm)
      exact ⟨x, y, heG, hx, hy, hxy, .cons f hf ha hc hac q₁, q₂, hr_eq ▸ rfl,
        by simp [Ne.symm hfe, hnot]⟩

private lemma mem_walkCycleInc_edges {H : Hypergraph V} :
    ∀ {a b : V} (w : H.Walk a b) {x : V} {e : Set V}, (x, e) ∈ walkCycleInc w → e ∈ w.edges
  | _, _, .nil _, _, _, h => by simp at h
  | _, _, .cons _ _ _ _ _ p, _, _, h => by
      simp only [walkCycleInc_cons, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h
      rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | hr
      exacts [.head _, .head _, .tail _ (mem_walkCycleInc_edges p hr)]

private lemma mem_walkCycleInc_at_edge {H : Hypergraph V} {a b x y : V} {e : Set V}
    {he : e ∈ E(H)} {hx : x ∈ e} {hy : y ∈ e} {hxy : x ≠ y} {q₁ : H.Walk a x} {q₂ : H.Walk y b}
    (hnd : (q₁.append (.cons e he hx hy hxy q₂)).edges.Nodup) {z : V} :
    (z, e) ∈ walkCycleInc (q₁.append (.cons e he hx hy hxy q₂)) ↔ z = x ∨ z = y := by
  rw [Walk.edges_append, Walk.edges_cons, List.nodup_append, List.nodup_cons] at hnd
  rw [walkCycleInc_append, walkCycleInc_cons]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, and_true]
  refine ⟨fun h ↦ h.elim (fun h₁ ↦ (hnd.2.2 e (mem_walkCycleInc_edges q₁ h₁) e (.head _) rfl).elim)
    fun h₂ ↦ h₂.elim id fun hq₂ ↦ (hnd.2.1.1 (mem_walkCycleInc_edges q₂ hq₂)).elim,
    fun h ↦ Or.inr (Or.inl h)⟩

private lemma exists_walk_starting_at_inc {H : Hypergraph V} {C : BergeCycle H}
    {v₀ v₁ : V} {e₀ : Set V} (hv₀ : (v₀, e₀) ∈ C.inc) (hv₁ : (v₁, e₀) ∈ C.inc) (h01 : v₀ ≠ v₁) :
    ∃ (he₀ : e₀ ∈ E(H)) (hv₀e₀ : v₀ ∈ e₀) (hv₁e₀ : v₁ ∈ e₀) (p : H.Walk v₁ v₀)
      (hw : (Walk.cons e₀ he₀ hv₀e₀ hv₁e₀ h01 p).IsCycle),
      C = BergeCycle.ofWalk (Walk.cons e₀ he₀ hv₀e₀ hv₁e₀ h01 p) hw := by
  rcases C.exists_eq_ofWalk with ⟨_, w₀, hw₀, rfl⟩
  obtain ⟨x, y, he₀, hx, hy, hxy, q₁, q₂, hw₀_eq, _⟩ :=
    split_walk_at_edge w₀ (mem_walkCycleInc_edges w₀ hv₀)
  have hnd_e : (q₁.append (.cons e₀ he₀ hx hy hxy q₂)).edges.Nodup := hw₀_eq ▸ hw₀.2.2
  rw [BergeCycle.ofWalk_inc, hw₀_eq] at hv₀ hv₁
  let w₁ : H.Walk x x := .cons e₀ he₀ hx hy hxy (q₂.append q₁)
  have hw₁_cyc : w₁.IsCycle := Walk.isCycle_iff.mpr
    ⟨by have h2 := hw₀.1; rw [hw₀_eq, Walk.length_append, Walk.length_cons] at h2
        simp only [w₁, Walk.length_cons, Walk.length_append]; omega,
     by have h := hw₀.2.1; rw [hw₀_eq, Walk.vertices_tail_append, Walk.vertices_cons,
          List.tail_cons] at h
        simp only [w₁, Walk.vertices_cons, Walk.vertices_append, ← List.cons_append,
          ← Walk.vertices_eq_cons_tail]; exact List.nodup_append_comm.mp h,
     by have h := hw₀.2.2; rw [hw₀_eq, Walk.edges_append] at h
        simpa only [w₁, Walk.edges_cons, Walk.edges_append, List.cons_append] using
          List.nodup_append_comm.mp h⟩
  have hinc₁ : walkCycleInc w₁ = walkCycleInc w₀ := by
    rw [hw₀_eq, walkCycleInc_append, walkCycleInc_cons]
    simp only [walkCycleInc_cons, walkCycleInc_append]; ext z; simp only [Set.mem_union]; tauto
  rcases (mem_walkCycleInc_at_edge hnd_e).mp hv₀ with rfl | rfl
  · have hy1 : v₁ = y := ((mem_walkCycleInc_at_edge hnd_e).mp hv₁).resolve_left h01.symm; subst hy1
    exact ⟨he₀, hx, hy, q₂.append q₁, hw₁_cyc, BergeCycle.ext hinc₁.symm⟩
  · have hx1 : v₁ = x := ((mem_walkCycleInc_at_edge hnd_e).mp hv₁).resolve_right h01.symm; subst hx1
    let p_rev : H.Walk v₁ v₀ := (q₂.append q₁).reverse
    have hw₂_cyc : (Walk.cons e₀ he₀ hy hx h01 p_rev).IsCycle := Walk.isCycle_iff.mpr
      ⟨by simpa only [w₁, p_rev, Walk.length_cons, Walk.length_reverse] using hw₁_cyc.1,
       by simpa only [w₁, p_rev, Walk.vertices_cons, List.tail_cons, Walk.vertices_reverse,
            List.nodup_reverse] using hw₁_cyc.2.1,
       by simpa only [w₁, p_rev, Walk.edges_cons, Walk.edges_reverse, List.nodup_cons,
            List.mem_reverse, List.nodup_reverse] using hw₁_cyc.2.2⟩
    refine ⟨he₀, hy, hx, p_rev, hw₂_cyc, BergeCycle.ext ?_⟩
    rw [BergeCycle.ofWalk_inc, BergeCycle.ofWalk_inc, ← hinc₁]
    simp only [w₁, p_rev, walkCycleInc_cons, walkCycleInc_reverse]
    ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma exists_other_inc_in_edge {H : Hypergraph V} (C : BergeCycle H)
    {a : V} {e : Set V} (ha : (a, e) ∈ C.inc) : ∃ b, (b, e) ∈ C.inc ∧ a ≠ b := by
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
  obtain ⟨x, y, he, hx, hy, hxy, q₁, q₂, hw_eq, _⟩ :=
    split_walk_at_edge w (mem_walkCycleInc_edges w ha)
  have hnd : (q₁.append (.cons e he hx hy hxy q₂)).edges.Nodup := hw_eq ▸ hw.2.2
  rw [BergeCycle.ofWalk_inc, hw_eq] at ha ⊢
  rcases (mem_walkCycleInc_at_edge hnd).mp ha with hax | hay
  · exact ⟨y, (mem_walkCycleInc_at_edge hnd).mpr (.inr rfl), hax ▸ hxy⟩
  · exact ⟨x, (mem_walkCycleInc_at_edge hnd).mpr (.inl rfl), hay ▸ hxy.symm⟩

/-- Every Berge cycle contains two distinct basic trace vertices incident to a common cycle edge. -/
theorem BergeCycle.exists_inc_edge_pair {H : Hypergraph V} (C : BergeCycle H) :
    ∃ v₀ v₁ e₀, (v₀, e₀) ∈ C.inc ∧ (v₁, e₀) ∈ C.inc ∧ v₀ ≠ v₁ := by
  rcases C.exists_eq_ofWalk with ⟨v₀, w, hw, rfl⟩
  cases w with
  | nil _ => simp at hw
  | @cons _ v₁ _ e₀ _ _ _ h01 _ => exact ⟨v₀, v₁, e₀, by simp, by simp, h01⟩

/-- Every basic trace vertex `v₀ ∈ C.traceVerts` of a Berge cycle has a distinct partner trace
vertex `v₁` along a common cycle edge `e₀`. -/
theorem BergeCycle.exists_inc_partner_of_mem_traceVerts {H : Hypergraph V} (C : BergeCycle H)
    {v₀ : V} (hv₀ : v₀ ∈ C.traceVerts) :
    ∃ v₁ e₀, (v₀, e₀) ∈ C.inc ∧ (v₁, e₀) ∈ C.inc ∧ v₀ ≠ v₁ := by
  obtain ⟨e₀, hv₀_inc⟩ := BergeCycle.mem_traceVerts_iff.mp hv₀
  obtain ⟨v₁, hv₁_inc, h01⟩ := exists_other_inc_in_edge C hv₀_inc
  exact ⟨v₁, e₀, hv₀_inc, hv₁_inc, h01⟩

private lemma walk_exists_last_edge {H : Hypergraph V} {a b : V} (r : H.Walk a b)
    (hr : 1 ≤ r.length) : ∃ f ∈ r.edges, b ∈ f := by
  cases hrev : r.reverse with
  | nil _ => have := congrArg Walk.length hrev; simp at this; omega
  | cons fl _ hbfl _ _ _ =>
    exact ⟨fl, by rw [← List.mem_reverse, ← Walk.edges_reverse, hrev]; simp, hbfl⟩

private lemma path_first_edge_inter {G : Hypergraph V} (hA : G.IsAcyclic)
    {v b : V} {e : Set V} (he : e ∈ E(G)) (hv : v ∈ e) (q : G.Walk v b) (hed : e ∉ q.edges)
    {x : V} (hxe : x ∈ e) {f : Set V} (hf : f ∈ q.edges) (hxf : x ∈ f) : x = v := by
  by_contra hxv
  let q' := liftWalkEdges (G₁ := G) (G₂ := G.deleteEdge e) q (by simp [q.end_mem])
    fun g hg ↦ ⟨q.mem_edgeSet_of_mem_edges hg, fun hge ↦ hed (hge ▸ hg)⟩
  exact hA.not_vertReachable_deleteEdge_of_mem he hv hxe (Ne.symm hxv)
    (reach_left_of_mem_edges q' ((liftWalkEdges_edges _ _ _).symm ▸ hf) x hxf)

private lemma reach_deleteEdge_of_walk {G : Hypergraph V} {e : Set V} {a b : V}
    (w : G.Walk a b) (he : e ∉ w.edges) : (G.deleteEdge e).VertReachable a b :=
  vertReachable_iff_exists_walk.mpr ⟨liftWalkEdges w (by simp [w.end_mem])
    fun g hg ↦ ⟨w.mem_edgeSet_of_mem_edges hg, fun h ↦ he (h ▸ hg)⟩⟩

private lemma path_unique_of_isAcyclic {G : Hypergraph V} (hA : G.IsAcyclic) :
    ∀ {x y : V} (p q : G.Walk x y), p.IsPath → q.IsPath → p = q
  | _, _, .nil _, .nil _, _, _ => rfl
  | _, _, .nil _, .cons _ _ _ _ _ r, _, hq => ((List.nodup_cons.mp hq.1).1 r.end_mem_vertices).elim
  | _, _, .cons _ _ _ _ _ r, .nil _, hp, _ => ((List.nodup_cons.mp hp.1).1 r.end_mem_vertices).elim
  | x, _, @Walk.cons _ _ _ z _ e he hx hz hxz p', @Walk.cons _ _ _ w _ f hf hx' hw hxw q', hp, hq =>
    by
      have hp' : p'.IsPath := ⟨(List.nodup_cons.mp hp.1).2, (List.nodup_cons.mp hp.2).2⟩
      have hq' : q'.IsPath := ⟨(List.nodup_cons.mp hq.1).2, (List.nodup_cons.mp hq.2).2⟩
      have hep' : e ∉ p'.edges := (List.nodup_cons.mp hp.2).1
      have hfe : f = e := by_contra fun hne ↦ by
        by_cases heq' : e ∈ q'.edges
        · obtain ⟨a, _, _, hae, _, _, r₁, _, hq'_eq, he_r₁⟩ := split_walk_at_edge q' heq'
          have hax : a ≠ x := fun h ↦ (List.nodup_cons.mp hq.1).1 (h ▸ by
            rw [hq'_eq, Walk.mem_vertices_append]; exact Or.inl r₁.end_mem_vertices)
          exact hA.not_vertReachable_deleteEdge_of_mem he hx hae hax.symm
            (reach_deleteEdge_of_walk (.cons f hf hx' hw hxw r₁) (by simp [Ne.symm hne, he_r₁]))
        · exact hA.not_vertReachable_deleteEdge_of_mem he hx hz hxz
            ((reach_deleteEdge_of_walk (.cons f hf hx' hw hxw q')
              (by simp [Ne.symm hne, heq'])).trans (reach_deleteEdge_of_walk p' hep').symm)
      subst hfe
      have hwz : w = z := by_contra fun hne ↦ hA.not_vertReachable_deleteEdge_of_mem hf hw hz hne
        ((reach_deleteEdge_of_walk q' (List.nodup_cons.mp hq.2).1).trans
          (reach_deleteEdge_of_walk p' hep').symm)
      subst hwz
      exact congrArg (Walk.cons f hf hx hw hxz) (path_unique_of_isAcyclic hA p' q' hp' hq')

/-! ### Section 2: Branch-Separation and Gluing Helpers -/

private noncomputable def isoImageOfInjOn' (G : Hypergraph V) (f : V → V)
    (hf : Set.InjOn f V(G)) : G.Iso (G.image f) := by
  let eqv := Equiv.ofBijective (fun x : V(G) ↦ (⟨f x.1, Set.mem_image_of_mem f x.2⟩ : V(G.image f)))
    ⟨fun x y h ↦ Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)),
      fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hmap : ∀ s ⊆ V(G), Hypergraph.mapSet eqv s = f '' s := fun s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, hxy⟩⟩
  exact Iso.ofBijectiveEdges eqv
    (fun e he ↦ by rw [hmap e (G.subset_vertexSet_of_mem_edgeSet he)]; exact ⟨e, he, rfl⟩)
    fun _ ⟨e, he, h⟩ ↦ by
      have hsub := G.subset_vertexSet_of_mem_edgeSet he
      rwa [← h, ← hmap e hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]

private lemma coalesceMap_image_eq_sdiff_union {u v : V} {g : Set V} (hv : v ∈ g) :
    coalesceMap u v '' g = (g \ {v}) ∪ {u} := by
  classical
  ext x; simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, hyg, hyx⟩ ↦ if hyv : y = v then
        Or.inr (hyx.symm.trans (hyv ▸ coalesceMap_self u v))
      else by rw [coalesceMap_of_ne hyv] at hyx; exact Or.inl ⟨hyx ▸ hyg, hyx ▸ hyv⟩,
    fun h ↦ h.elim (fun ⟨hxg, hxv⟩ ↦ ⟨x, hxg, coalesceMap_of_ne hxv⟩)
      fun hxu ↦ ⟨v, hv, (coalesceMap_self u v).trans hxu.symm⟩⟩

private lemma injOn_coalesceMap_of_notMem {S : Set V} {u v : V} (hu : u ∉ S) :
    Set.InjOn (coalesceMap u v) S := fun x hx y hy heq ↦ by
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact hxv.trans hyv.symm
  · rw [hxv, coalesceMap_self, coalesceMap_of_ne hyv] at heq; exact (hu (heq ▸ hy)).elim
  · rw [hyv, coalesceMap_self, coalesceMap_of_ne hxv] at heq; exact (hu (heq.symm ▸ hx)).elim
  · rwa [coalesceMap_of_ne hxv, coalesceMap_of_ne hyv] at heq

private lemma exists_mem_ne_of_two_le_uniform' {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hu : H.IsUniform k) {e : Set V} (he : e ∈ E(H)) (x : V) : ∃ y ∈ e, y ≠ x := by
  by_contra hall; push Not at hall
  have hle := (Set.ncard_le_ncard (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
    (Set.finite_singleton x)).trans_eq (Set.ncard_singleton x)
  have hcard := hu.ncard_eq he; omega

private lemma incEdges_cycle_eq_pair {k : ℕ} {H : Hypergraph V} (hH : IsKCactus k H)
    {C : BergeCycle H} {x : V} (hx : x ∈ C.traceVerts) {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ C.edgeSet) (he₂ : e₂ ∈ C.edgeSet) (hx₁ : x ∈ e₁) (hx₂ : x ∈ e₂) (hne : e₁ ≠ e₂) :
    C.toHypergraph.incEdges x = {e₁, e₂} := by
  have hsub : ({e₁, e₂} : Set (Set V)) ⊆ C.toHypergraph.incEdges x := fun _ h ↦ h.elim
    (fun h' ↦ ⟨C.toHypergraph_edgeSet.symm ▸ h' ▸ he₁, h' ▸ hx₁⟩)
    (fun h' ↦ ⟨C.toHypergraph_edgeSet.symm ▸ h' ▸ he₂, h' ▸ hx₂⟩)
  exact (Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_pair hne, ← degree_def, hH.degree_toHypergraph_eq_two hx])
    (C.finite_edgeSet.subset fun _ h ↦ C.toHypergraph_edgeSet ▸ h.1)).symm

private lemma branchAt_eq_of_mem {k : ℕ} {H : Hypergraph V} (hH : IsKCactus k H) {C : BergeCycle H}
    {x y z : V} (hx : x ∈ C.vertexSet) (hy : y ∈ C.vertexSet)
    (hzx : z ∈ V(branchAt H C x)) (hzy : z ∈ V(branchAt H C y)) : x = y :=
  by_contra fun hxy ↦ Set.disjoint_left.mp (hH.disjoint_branchAt_vertexSet hx hy hxy) hzx hzy

private lemma partner_branch_notMem_edgeSet {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKCactus k H) {C : BergeCycle H} {u v : V}
    (hu : u ∈ C.vertexSet) (hv : v ∈ C.vertexSet) (huv : u ≠ v)
    {g : Set V} (hg : g ∈ (branchAt H C u).incEdges u) : (g \ {u}) ∪ {v} ∉ E(H) := fun hmem ↦ by
  obtain ⟨z, hzg, hzu⟩ := exists_mem_ne_of_two_le_uniform' hk hH.isUniform
    ((branchAt_isSubhypergraph H C u).2 hg.1) u
  have hzB : z ∈ V(branchAt H C u) := (branchAt H C u).mem_vertexSet_of_mem_edgeSet hg.1 hzg
  rcases (hH.edgeSet_eq_cycle_union_biUnion_branchAt C ▸ hmem) with hgC | hgU
  · exact hzu (Set.mem_singleton_iff.mp ((hH.cycle_inter_branchAt_vertexSet hu).subset
      ⟨Set.mem_sUnion_of_mem (Or.inl ⟨hzg, hzu⟩) hgC, hzB⟩))
  · obtain ⟨x, hxC, hgx⟩ := Set.mem_iUnion₂.mp hgU
    exact huv ((branchAt_eq_of_mem hH hxC hu
        ((branchAt H C x).mem_vertexSet_of_mem_edgeSet hgx (Or.inl ⟨hzg, hzu⟩)) hzB).symm.trans
      (branchAt_eq_of_mem hH hxC hv ((branchAt H C x).mem_vertexSet_of_mem_edgeSet hgx (Or.inr rfl))
        (mem_branchAt_vertexSet_self hv)))

private lemma shiftEdge_branchAt_eq_coalesceMap {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKCactus k H) {C : BergeCycle H} {u v : V}
    (hu : u ∈ C.vertexSet) (hv : v ∈ C.vertexSet) (huv : u ≠ v)
    {g : Set V} (hg : g ∈ E(branchAt H C v)) : shiftEdge H u v g = coalesceMap u v '' g := by
  classical
  by_cases hvg : v ∈ g
  · have hug : u ∉ g := fun h ↦ huv (branchAt_eq_of_mem hH hu hv
      (mem_branchAt_vertexSet_self hu) ((branchAt H C v).mem_vertexSet_of_mem_edgeSet hg h))
    rw [coalesceMap_image_eq_sdiff_union hvg, shiftEdge_def]
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨C.vertexSet_subset hu, hvg, hug,
      partner_branch_notMem_edgeSet hk hH hv hu huv.symm ⟨hg, hvg⟩⟩).elim
  · rw [Set.image_congr fun y hy ↦ coalesceMap_of_ne fun (h : y = v) ↦ hvg (h ▸ hy), Set.image_id',
      shiftEdge_of_notMem_right hvg]

private def glueBranches (G₀ H : Hypergraph V) (C : BergeCycle H) (S : Finset V) :
    Hypergraph V where
  vertexSet := V(G₀) ∪ ⋃ x ∈ (S : Set V), V(branchAt H C x)
  edgeSet := E(G₀) ∪ ⋃ x ∈ (S : Set V), E(branchAt H C x)
  subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ he.elim
    (fun h ↦ (G₀.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_left)
    fun heU ↦ let ⟨x, hx, hex⟩ := Set.mem_iUnion₂.mp heU
      ((branchAt H C x).subset_vertexSet_of_mem_edgeSet hex).trans
        ((Set.subset_biUnion_of_mem (u := fun y ↦ V(branchAt H C y)) hx).trans
          Set.subset_union_right)

private lemma glue_branches_isKCactus_and_cycleCount {k : ℕ} {G₀ H : Hypergraph V}
    (hG₀ : IsKCactus k G₀) (hH : IsKCactus k H) {C : BergeCycle H} (S : Finset V)
    (hSC : ∀ x ∈ S, x ∈ C.vertexSet) (hInt : ∀ x ∈ S, V(G₀) ∩ V(branchAt H C x) = {x}) :
    IsKCactus k (glueBranches G₀ H C S) ∧
      cycleCount (glueBranches G₀ H C S) = cycleCount G₀ + ∑ x ∈ S, cycleCount (branchAt H C x) ∧
      (IsLinearKCactus k G₀ → H.IsLinear → IsLinearKCactus k (glueBranches G₀ H C S)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [show glueBranches G₀ H C ∅ = G₀ by ext x <;> simp [glueBranches]]
    exact ⟨hG₀, by simp, fun hlin _ ↦ hlin⟩
  | @insert a S ha ih =>
    obtain ⟨hCS, hccS, hlinS⟩ := ih (fun x hx ↦ hSC x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hInt x (Finset.mem_insert_of_mem hx))
    have haC := hSC a (Finset.mem_insert_self a S)
    have haInt := hInt a (Finset.mem_insert_self a S)
    have hVu : V(glueBranches G₀ H C (insert a S)) =
        V(glueBranches G₀ H C S) ∪ V(branchAt H C a) := by
      ext z; simp only [glueBranches, Finset.coe_insert, Set.biUnion_insert, Set.mem_union]; tauto
    have hEu : E(glueBranches G₀ H C (insert a S)) =
        E(glueBranches G₀ H C S) ∪ E(branchAt H C a) := by
      ext e; simp only [glueBranches, Finset.coe_insert, Set.biUnion_insert, Set.mem_union]; tauto
    have hVi : V(glueBranches G₀ H C S) ∩ V(branchAt H C a) = {a} := by
      ext z; simp only [glueBranches, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, hza⟩ ↦ hz.elim (fun hz₀ ↦ Set.mem_singleton_iff.mp (haInt.subset ⟨hz₀, hza⟩))
          fun ⟨y, hyS, hzy⟩ ↦ (Set.disjoint_left.mp (hH.disjoint_branchAt_vertexSet
            (hSC y (Finset.mem_insert_of_mem hyS)) haC fun h ↦ ha (h ▸ hyS)) hzy hza).elim,
        fun hz ↦ by rw [hz]; exact ⟨Or.inl (haInt.symm ▸ Set.mem_singleton a).1,
          mem_branchAt_vertexSet_self haC⟩⟩
    have hC' := (isKCactus_iff_of_single_cut hVu hVi hEu).mpr ⟨hCS, hH.isKCactus_branchAt haC⟩
    exact ⟨hC', by rw [cycleCount_eq_add_of_single_cut hC'.finite_vertexSet hVu hVi hEu, hccS,
        Finset.sum_insert ha]; omega,
      fun hlin₀ hlinH ↦ (isLinearKCactus_iff_of_single_cut hVu hVi hEu).mpr
        ⟨hlinS hlin₀ hlinH, IsLinearKCactus.isLinearKCactus_branchAt ⟨hH, hlinH⟩ haC⟩⟩

private lemma shift_with_core_replacement {k : ℕ} (hk : 2 ≤ k) {H G₀ : Hypergraph V}
    (hH : IsKCactus k H) {C : BergeCycle H} {v₀ v₁ : V}
    (hv₀C : v₀ ∈ C.vertexSet) (hv₁C : v₁ ∈ C.vertexSet) (h01 : v₀ ≠ v₁)
    (hG₀_cact : IsKCactus k G₀) (hG₀_cc : cycleCount G₀ = 1) (hVG₀ : V(G₀) = C.vertexSet)
    (hEG₀ : E(G₀) = shiftEdge H v₀ v₁ '' C.edgeSet) :
    let H' := shiftHypergraph H v₀ v₁
    IsKCactus k H' ∧ H'.size = H.size ∧ cycleCount H' = cycleCount H ∧
      (G₀.IsLinear → H.IsLinear → H'.IsLinear) := by
  classical
  let fC : Finset V := (hH.finite_vertexSet.subset C.vertexSet_subset).toFinset
  let G₁ := glueBranches G₀ H C (fC.erase v₁)
  obtain ⟨hG₁_cact, hG₁_cc, hG₁_lin⟩ := glue_branches_isKCactus_and_cycleCount hG₀_cact hH
    (fC.erase v₁) (fun _ hx ↦ (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hx))
    (fun _ hx ↦ hVG₀.symm ▸ hH.cycle_inter_branchAt_vertexSet
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hx)))
  let B := (branchAt H C v₁).image (coalesceMap v₀ v₁)
  let φB : (branchAt H C v₁).Iso B := isoImageOfInjOn' (branchAt H C v₁) (coalesceMap v₀ v₁)
    (injOn_coalesceMap_of_notMem fun h ↦ Set.disjoint_left.mp
      (hH.disjoint_branchAt_vertexSet hv₀C hv₁C h01) (mem_branchAt_vertexSet_self hv₀C) h)
  have hfC_er : ∀ x, x ∈ ((fC.erase v₁ : Finset V) : Set V) ↔ x ∈ C.vertexSet ∧ x ≠ v₁ :=
    fun x ↦ by simp only [fC, Finset.mem_coe, Finset.mem_erase, Set.Finite.mem_toFinset]; tauto
  have hVi_G₁B : V(G₁) ∩ V(B) = {v₀} := by
    ext z; simp only [G₁, glueBranches, hVG₀, B, image_vertexSet, Set.mem_inter_iff, Set.mem_union,
      Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, hfC_er]
    refine ⟨?_, fun hz ↦ by rw [hz]; exact ⟨Or.inl hv₀C, v₁, mem_branchAt_vertexSet_self hv₁C,
      coalesceMap_self v₀ v₁⟩⟩
    rintro ⟨hzC | ⟨x, ⟨hxC, hxv₁⟩, hzx⟩, y, hyB, rfl⟩
    · by_cases hy1 : y = v₁; · rw [hy1, coalesceMap_self]
      rw [coalesceMap_of_ne hy1] at hzC
      exact (hy1 (Set.mem_singleton_iff.mp
        ((hH.cycle_inter_branchAt_vertexSet hv₁C).subset ⟨hzC, hyB⟩))).elim
    · by_cases hy1 : y = v₁; · rw [hy1, coalesceMap_self]
      rw [coalesceMap_of_ne hy1] at hzx
      exact (Set.disjoint_left.mp (hH.disjoint_branchAt_vertexSet hxC hv₁C hxv₁) hzx hyB).elim
  have hV_H' : V(shiftHypergraph H v₀ v₁) = V(G₁) ∪ V(B) := by
    rw [shiftHypergraph_vertexSet, ← hH.biUnion_branchAt_vertexSet C]
    ext z; simp only [G₁, glueBranches, hVG₀, B, image_vertexSet, Set.mem_iUnion, Set.mem_union,
      Set.mem_image, hfC_er]
    refine ⟨fun ⟨x, hxC, hzx⟩ ↦ if hxv₁ : x = v₁ then
        if hz1 : z = v₁ then Or.inl (Or.inl (hz1 ▸ hv₁C))
        else Or.inr ⟨z, hxv₁ ▸ hzx, coalesceMap_of_ne hz1⟩
      else Or.inl (Or.inr ⟨x, ⟨hxC, hxv₁⟩, hzx⟩), ?_⟩
    rintro ((hzC | ⟨x, ⟨hxC, _⟩, hzx⟩) | ⟨y, hyB, rfl⟩)
    · exact ⟨z, hzC, mem_branchAt_vertexSet_self hzC⟩
    · exact ⟨x, hxC, hzx⟩
    · by_cases hy1 : y = v₁
      · rw [hy1, coalesceMap_self]; exact ⟨v₀, hv₀C, mem_branchAt_vertexSet_self hv₀C⟩
      · rw [coalesceMap_of_ne hy1]; exact ⟨v₁, hv₁C, hyB⟩
  have hE_H' : E(shiftHypergraph H v₀ v₁) = E(G₁) ∪ E(B) := by
    have hsh_br : ∀ x ∈ C.vertexSet, x ≠ v₁ → ∀ g ∈ E(branchAt H C x),
        shiftEdge H v₀ v₁ g = g := fun x hxC hxv₁ g hg ↦
      shiftEdge_of_notMem_right fun hv₁g ↦ Set.disjoint_left.mp
        (hH.disjoint_branchAt_vertexSet hxC hv₁C hxv₁)
        ((branchAt H C x).mem_vertexSet_of_mem_edgeSet hg hv₁g) (mem_branchAt_vertexSet_self hv₁C)
    ext f; simp only [mem_shiftHypergraph_edgeSet, G₁, glueBranches, hEG₀, B, image_edgeSet,
      Set.mem_union, Set.mem_iUnion, Set.mem_image, hfC_er]
    refine ⟨?_, fun h ↦ h.elim (fun h' ↦ h'.elim
        (fun ⟨g, hgC, hEq⟩ ↦ ⟨g, C.edgeSet_subset hgC, hEq⟩)
        fun ⟨x, ⟨hxC, hxv₁⟩, hfx⟩ ↦ ⟨f, (branchAt_isSubhypergraph H C x).2 hfx,
          hsh_br x hxC hxv₁ f hfx⟩)
      fun ⟨g, hgB, hEq⟩ ↦ ⟨g, (branchAt_isSubhypergraph H C v₁).2 hgB,
        (shiftEdge_branchAt_eq_coalesceMap hk hH hv₀C hv₁C h01 hgB).trans hEq⟩⟩
    rintro ⟨g, hgH, rfl⟩
    rcases (hH.edgeSet_eq_cycle_union_biUnion_branchAt C ▸ hgH) with hgC | hgU
    · exact Or.inl (Or.inl ⟨g, hgC, rfl⟩)
    · obtain ⟨x, hxC, hgx⟩ := Set.mem_iUnion₂.mp hgU
      by_cases hxv₁ : x = v₁
      · rw [hxv₁] at hgx; rw [shiftEdge_branchAt_eq_coalesceMap hk hH hv₀C hv₁C h01 hgx]
        exact Or.inr ⟨g, hgx, rfl⟩
      · rw [hsh_br x hxC hxv₁ g hgx]; exact Or.inl (Or.inr ⟨x, ⟨hxC, hxv₁⟩, hgx⟩)
  have hH'_cact : IsKCactus k (shiftHypergraph H v₀ v₁) :=
    (isKCactus_iff_of_single_cut hV_H' hVi_G₁B hE_H').mpr
      ⟨hG₁_cact, (Iso.isKCactus_iff φB).mp (hH.isKCactus_branchAt hv₁C)⟩
  have hcc_eq : cycleCount (shiftHypergraph H v₀ v₁) = cycleCount H := by
    have hadd := Finset.add_sum_erase fC (fun x ↦ cycleCount (branchAt H C x))
      ((Set.Finite.mem_toFinset _).mpr hv₁C)
    have hfeq : (hH.finite_vertexSet.subset C.vertexSet_subset).toFinset = fC := by
      ext x; simp [fC]
    rw [cycleCount_eq_add_of_single_cut hH'_cact.finite_vertexSet hV_H' hVi_G₁B hE_H',
      hG₁_cc, hG₀_cc, (Iso.cycleCount_eq φB).symm, hH.cycleCount_eq_one_add_sum_branchAt C,
      hfeq]; omega
  exact ⟨hH'_cact, shiftHypergraph_size H v₀ v₁, hcc_eq, fun hlin₀ hlinH ↦
    ((isLinearKCactus_iff_of_single_cut hV_H' hVi_G₁B hE_H').mpr
      ⟨hG₁_lin ⟨hG₀_cact, hlin₀⟩ hlinH, (Iso.isLinearKCactus_iff φB).mp
        (IsLinearKCactus.isLinearKCactus_branchAt ⟨hH, hlinH⟩ hv₁C)⟩).isLinear⟩

private def singleEdgeHypergraph (e₀ : Set V) : Hypergraph V where
  vertexSet := e₀
  edgeSet := {e₀}
  subset_vertexSet_of_mem_edgeSet' := fun _ h ↦ h ▸ Set.Subset.rfl

private lemma singleEdgeHypergraph_isLinearKCactus_and_cycleCount {k : ℕ} (hk : 2 ≤ k)
    {e₀ : Set V} (hfin : e₀.Finite) (hcard : e₀.ncard = k) :
    IsLinearKCactus k (singleEdgeHypergraph e₀) ∧ cycleCount (singleEdgeHypergraph e₀) = 0 := by
  have hempty : IsEmpty (BergeCycle (singleEdgeHypergraph e₀)) := ⟨fun D ↦ by
    have hle := (Set.ncard_le_ncard D.edgeSet_subset (Set.finite_singleton e₀)).trans_eq
      (Set.ncard_singleton e₀)
    have h2 := D.two_le_length; rw [BergeCycle.length_def] at h2; omega⟩
  exact ⟨⟨⟨hfin, fun _ h ↦ h ▸ ⟨hfin, hcard⟩,
      ⟨Set.nonempty_of_ncard_ne_zero (by change e₀.ncard ≠ 0; rw [hcard]; omega),
        fun _ hx _ hy ↦ VertReachable.of_mem_edgeSet (Set.mem_singleton e₀) hx hy⟩,
      fun D ↦ hempty.elim D⟩,
    isLinear_def.mpr fun _ h₁ _ h₂ hne ↦ (hne (h₁.trans h₂.symm)).elim⟩,
    (cycleCount_eq_zero_iff_isAcyclic hfin).mpr (isEmpty_bergeCycle_iff_isAcyclic.mp hempty)⟩

/-! ### Section 3: Cycle-Shrinking Shifts (Lemma 4.4(c)) -/

private lemma cycle_edge_inter_tail_subset {k : ℕ} {H : Hypergraph V} (hH : IsKCactus k H)
    {v₀ v₁ v₂ : V} {e₀ e₁ : Set V} {he₀ : e₀ ∈ E(H)} {hv₀e₀ : v₀ ∈ e₀} {hv₁e₀ : v₁ ∈ e₀}
    {h01 : v₀ ≠ v₁} {he₁ : e₁ ∈ E(H)} {hv₁e₁ : v₁ ∈ e₁} {hv₂e₁ : v₂ ∈ e₁} {h12 : v₁ ≠ v₂}
    {q : H.Walk v₂ v₀}
    (hw : (Walk.cons e₀ he₀ hv₀e₀ hv₁e₀ h01 (Walk.cons e₁ he₁ hv₁e₁ hv₂e₁ h12 q)).IsCycle)
    {z : V} (hze₀ : z ∈ e₀) {f : Set V} (hf : f ∈ q.edges) (hzf : z ∈ f) : z = v₀ := by
  let C := BergeCycle.ofWalk _ hw
  have hnd_e := hw.2.2
  rw [Walk.edges_cons, List.nodup_cons, Walk.edges_cons, List.nodup_cons] at hnd_e
  by_contra hzv₀
  let G₁ := H.spanningSub (C.edgeSet \ {e₁})
  have he₀_G₁ : e₀ ∈ E(G₁) := ⟨⟨by rw [BergeCycle.edgeSet_ofWalk]; simp,
    fun h ↦ hnd_e.1 (Set.mem_singleton_iff.mp h ▸ List.mem_cons_self)⟩, he₀⟩
  let q' := liftWalkEdges (G₁ := H) (G₂ := G₁.deleteEdge e₀) q (by simp [G₁, q.end_mem])
    fun g hg ↦ ⟨⟨⟨by rw [BergeCycle.edgeSet_ofWalk]; exact .tail _ (.tail _ hg),
      fun h ↦ hnd_e.2.1 (h ▸ hg)⟩, q.mem_edgeSet_of_mem_edges hg⟩,
      fun h ↦ hnd_e.1 (.tail _ (h ▸ hg))⟩
  exact (hH.isAcyclic_spanningSub_cycle_diff_singleton C
      (by rw [BergeCycle.edgeSet_ofWalk]; simp)).not_vertReachable_deleteEdge_of_mem
    he₀_G₁ hze₀ hv₀e₀ hzv₀ (reach_left_of_mem_edges q'.reverse
      (by rw [Walk.edges_reverse, List.mem_reverse, show q'.edges = q.edges from
        liftWalkEdges_edges _ _ _]; exact hf) z hzf).symm

private lemma notMem_edge_two_of_four_le {k : ℕ} {H : Hypergraph V} (hH : IsKCactus k H)
    {v₀ v₁ v₂ v₃ : V} {e₀ e₁ e₂ : Set V} {he₀ : e₀ ∈ E(H)} {hv₀e₀ : v₀ ∈ e₀} {hv₁e₀ : v₁ ∈ e₀}
    {h01 : v₀ ≠ v₁} {he₁ : e₁ ∈ E(H)} {hv₁e₁ : v₁ ∈ e₁} {hv₂e₁ : v₂ ∈ e₁} {h12 : v₁ ≠ v₂}
    {he₂ : e₂ ∈ E(H)} {hv₂e₂ : v₂ ∈ e₂} {hv₃e₂ : v₃ ∈ e₂} {h23 : v₂ ≠ v₃}
    {r : H.Walk v₃ v₀} (hr_len : 1 ≤ r.length)
    (hw : (Walk.cons e₀ he₀ hv₀e₀ hv₁e₀ h01
      (Walk.cons e₁ he₁ hv₁e₁ hv₂e₁ h12 (Walk.cons e₂ he₂ hv₂e₂ hv₃e₂ h23 r))).IsCycle) :
    v₀ ∉ e₂ := fun hv₀e₂ ↦ by
  let C := BergeCycle.ofWalk _ hw
  have hnd_e := hw.2.2
  rw [Walk.edges_cons, List.nodup_cons, Walk.edges_cons, List.nodup_cons,
    Walk.edges_cons, List.nodup_cons] at hnd_e
  obtain ⟨fl, hfl_r, hv₀_fl⟩ := walk_exists_last_edge r hr_len
  have hinc0 := incEdges_cycle_eq_pair (C := C) hH (by rw [BergeCycle.traceVerts_ofWalk]; simp)
    (by rw [BergeCycle.edgeSet_ofWalk]; simp)
    (by rw [BergeCycle.edgeSet_ofWalk]; exact .tail _ (.tail _ (.tail _ hfl_r)))
    hv₀e₀ hv₀_fl fun h ↦ hnd_e.1 (.tail _ (.tail _ (h ▸ hfl_r)))
  exact ((Set.ext_iff.mp hinc0 e₂).mp
    ⟨C.toHypergraph_edgeSet.symm ▸ (by rw [BergeCycle.edgeSet_ofWalk]; simp), hv₀e₂⟩).elim
    (fun h ↦ hnd_e.1 (by simp [h])) fun h ↦ hnd_e.2.2.1 (h ▸ hfl_r)

private lemma cycle_shift_e1_partner_notMem {k : ℕ} {H : Hypergraph V} (hH : IsKCactus k H)
    {v₀ v₁ v₂ : V} {e₀ e₁ : Set V} {he₀ : e₀ ∈ E(H)} {hv₀e₀ : v₀ ∈ e₀} {hv₁e₀ : v₁ ∈ e₀}
    {h01 : v₀ ≠ v₁} {he₁ : e₁ ∈ E(H)} {hv₁e₁ : v₁ ∈ e₁} {hv₂e₁ : v₂ ∈ e₁} {h12 : v₁ ≠ v₂}
    {q : H.Walk v₂ v₀} (hq_len : 1 ≤ q.length)
    (hw : (Walk.cons e₀ he₀ hv₀e₀ hv₁e₀ h01 (Walk.cons e₁ he₁ hv₁e₁ hv₂e₁ h12 q)).IsCycle)
    (hkl : 3 ≤ k ∨ 4 ≤ (BergeCycle.ofWalk _ hw).length) :
    v₀ ∉ e₁ ∧ (e₁ \ {v₁}) ∪ {v₀} ∉ E(H) := by
  let C := BergeCycle.ofWalk _ hw
  have hlinC := hH.isLinear_toHypergraph_of_three_le_length (C := C)
    (by rw [BergeCycle.length_ofWalk]; simp; omega)
  have hnd_e := hw.2.2
  rw [Walk.edges_cons, List.nodup_cons, Walk.edges_cons, List.nodup_cons] at hnd_e
  have hnd_v := hw.2.1; simp only [Walk.vertices_cons, List.tail_cons, List.nodup_cons] at hnd_v
  have h02 : v₀ ≠ v₂ := (ne_of_isPath_length_pos q ⟨hnd_v.2, hnd_e.2.2⟩ hq_len).symm
  have he₀C : e₀ ∈ C.edgeSet := by rw [BergeCycle.edgeSet_ofWalk]; simp
  have he₁C : e₁ ∈ C.edgeSet := by rw [BergeCycle.edgeSet_ofWalk]; simp
  have hv₀_not_e₁ : v₀ ∉ e₁ := fun h ↦ h01 (hlinC.inter_subsingleton
    (C.toHypergraph_edgeSet.symm ▸ he₀C) (C.toHypergraph_edgeSet.symm ▸ he₁C)
    (fun h' ↦ hnd_e.1 (by simp [h'])) ⟨hv₀e₀, h⟩ ⟨hv₁e₀, hv₁e₁⟩)
  refine ⟨hv₀_not_e₁, fun hmem ↦ ?_⟩
  let e₁' : Set V := (e₁ \ {v₁}) ∪ {v₀}
  have hv₀e₁' : v₀ ∈ e₁' := Or.inr rfl
  have hv₂e₁' : v₂ ∈ e₁' := Or.inl ⟨hv₂e₁, h12.symm⟩
  rcases (hH.edgeSet_eq_cycle_union_biUnion_branchAt C ▸ hmem) with he₁'C | he₁'U
  · rcases hkl with hk3 | h4
    · have hfin1 := hH.isUniform.finite_of_mem he₁
      have hadd := Set.ncard_sdiff_add_ncard_of_subset
        (Set.insert_subset hv₁e₁ (Set.singleton_subset_iff.mpr hv₂e₁)) hfin1
      rw [Set.ncard_pair h12, hH.isUniform.ncard_eq he₁] at hadd
      obtain ⟨z, hze₁, hz_not⟩ :=
        (Set.ncard_pos hfin1.sdiff).mp (by omega : 0 < (e₁ \ {v₁, v₂}).ncard)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
      exact hz_not.2 (hlinC.inter_subsingleton (C.toHypergraph_edgeSet.symm ▸ he₁C)
        (C.toHypergraph_edgeSet.symm ▸ he₁'C) (fun (h : e₁ = e₁') ↦ hv₀_not_e₁ (h ▸ hv₀e₁'))
        ⟨hze₁, Or.inl ⟨hze₁, hz_not.1⟩⟩ ⟨hv₂e₁, hv₂e₁'⟩)
    · cases q with
      | nil _ => simp at hq_len
      | @cons _ v₃ _ e₂ he₂ hv₂e₂ hv₃e₂ h23 r =>
        have hr_len : 1 ≤ r.length := by rw [BergeCycle.length_ofWalk] at h4; simp at h4; omega
        have hinc2 := incEdges_cycle_eq_pair (C := C) hH
          (by rw [BergeCycle.traceVerts_ofWalk]; simp) he₁C
          (by rw [BergeCycle.edgeSet_ofWalk]; simp) hv₂e₁ hv₂e₂ fun h ↦ hnd_e.2.1 (by simp [h])
        exact ((Set.ext_iff.mp hinc2 e₁').mp ⟨C.toHypergraph_edgeSet.symm ▸ he₁'C, hv₂e₁'⟩).elim
          (fun h ↦ hv₀_not_e₁ (h ▸ hv₀e₁')) fun h ↦
            notMem_edge_two_of_four_le hH hr_len hw (h ▸ hv₀e₁')
  · obtain ⟨x, hxC, hx_mem⟩ := Set.mem_iUnion₂.mp he₁'U
    exact h02 ((branchAt_eq_of_mem hH hxC (Set.mem_sUnion_of_mem hv₀e₀ he₀C)
        ((branchAt H C x).mem_vertexSet_of_mem_edgeSet hx_mem hv₀e₁')
        (mem_branchAt_vertexSet_self (Set.mem_sUnion_of_mem hv₀e₀ he₀C))).symm.trans
      (branchAt_eq_of_mem hH hxC (Set.mem_sUnion_of_mem hv₂e₁ he₁C)
        ((branchAt H C x).mem_vertexSet_of_mem_edgeSet hx_mem hv₂e₁')
        (mem_branchAt_vertexSet_self (Set.mem_sUnion_of_mem hv₂e₁ he₁C))))

private def shrunkCycleHyp (e₁' : Set V) (qEdges : List (Set V)) : Hypergraph V where
  vertexSet := ⋃₀ insert e₁' {f | f ∈ qEdges}
  edgeSet := insert e₁' {f | f ∈ qEdges}
  subset_vertexSet_of_mem_edgeSet' := fun _ hf ↦ Set.subset_sUnion_of_mem hf

private lemma shrunkCycleHyp_spec {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKCactus k H)
    {v₀ v₁ v₂ : V} {e₀ e₁ : Set V} {he₀ : e₀ ∈ E(H)} {hv₀e₀ : v₀ ∈ e₀} {hv₁e₀ : v₁ ∈ e₀}
    {h01 : v₀ ≠ v₁} {he₁ : e₁ ∈ E(H)} {hv₁e₁ : v₁ ∈ e₁} {hv₂e₁ : v₂ ∈ e₁} {h12 : v₁ ≠ v₂}
    {q : H.Walk v₂ v₀} (hq_len : 1 ≤ q.length)
    (hw : (Walk.cons e₀ he₀ hv₀e₀ hv₁e₀ h01 (Walk.cons e₁ he₁ hv₁e₁ hv₂e₁ h12 q)).IsCycle)
    (hv₀_not_e₁ : v₀ ∉ e₁) (he₁'_not_H : (e₁ \ {v₁}) ∪ {v₀} ∉ E(H)) :
    let C'_hyp := shrunkCycleHyp ((e₁ \ {v₁}) ∪ {v₀}) q.edges
    IsKCactus k C'_hyp ∧ cycleCount C'_hyp = 1 ∧ V(C'_hyp) ⊆ (BergeCycle.ofWalk _ hw).vertexSet ∧
      (4 ≤ (BergeCycle.ofWalk _ hw).length → H.IsLinear → C'_hyp.IsLinear) := by
  let C := BergeCycle.ofWalk _ hw
  let e₁' : Set V := (e₁ \ {v₁}) ∪ {v₀}
  let C'_hyp := shrunkCycleHyp e₁' q.edges
  have hnd_e := hw.2.2
  rw [Walk.edges_cons, List.nodup_cons, Walk.edges_cons, List.nodup_cons] at hnd_e
  have hnd_v := hw.2.1; simp only [Walk.vertices_cons, List.tail_cons, List.nodup_cons] at hnd_v
  have h02 : v₀ ≠ v₂ := (ne_of_isPath_length_pos q ⟨hnd_v.2, hnd_e.2.2⟩ hq_len).symm
  have he₀C : e₀ ∈ C.edgeSet := by rw [BergeCycle.edgeSet_ofWalk]; simp
  have he₁C : e₁ ∈ C.edgeSet := by rw [BergeCycle.edgeSet_ofWalk]; simp
  have hqC : ∀ f ∈ q.edges, f ∈ C.edgeSet := fun f hf ↦ by
    rw [BergeCycle.edgeSet_ofWalk]; exact .tail _ (.tail _ hf)
  have hq_ne_e₀ : ∀ f ∈ q.edges, f ≠ e₀ := fun f hf h ↦ hnd_e.1 (.tail _ (h ▸ hf))
  have hV_sub : V(C'_hyp) ⊆ C.vertexSet := fun _ ⟨f, hf, hzf⟩ ↦
    (Set.mem_insert_iff.mp hf).elim
      (fun h ↦ (h ▸ hzf).elim (fun h' ↦ Set.mem_sUnion_of_mem h'.1 he₁C)
        (fun h' ↦ h' ▸ Set.mem_sUnion_of_mem hv₀e₀ he₀C))
      (fun hfq ↦ Set.mem_sUnion_of_mem hzf (hqC f hfq))
  have he₁'_card : e₁'.Finite ∧ e₁'.ncard = k := by
    have hfin1 := hH.isUniform.finite_of_mem he₁
    rw [show e₁' = insert v₀ (e₁ \ {v₁}) by ext x; simp [e₁']]
    refine ⟨hfin1.sdiff.insert v₀, ?_⟩
    rw [Set.ncard_insert_of_notMem (fun (h : v₀ ∈ e₁ \ {v₁}) ↦ hv₀_not_e₁ h.1) hfin1.sdiff,
      Set.ncard_sdiff_singleton_of_mem hv₁e₁, hH.isUniform.ncard_eq he₁]; omega
  have he₁'_C' : e₁' ∈ E(C'_hyp) := Set.mem_insert _ _
  let q_C' : C'_hyp.Walk v₂ v₀ := liftWalkEdges q
    (Set.mem_sUnion_of_mem (Or.inr rfl) he₁'_C') fun _ hf ↦ Set.mem_insert_of_mem _ hf
  have hq_C'_v : q_C'.vertices = q.vertices := liftWalkEdges_vertices _ _ _
  have hq_C'_e : q_C'.edges = q.edges := liftWalkEdges_edges _ _ _
  have hv₀e₁' : v₀ ∈ e₁' := Or.inr rfl
  have hv₂e₁' : v₂ ∈ e₁' := Or.inl ⟨hv₂e₁, h12.symm⟩
  let w' : C'_hyp.Walk v₀ v₀ := Walk.cons e₁' he₁'_C' hv₀e₁' hv₂e₁' h02 q_C'
  have hw'_cyc : w'.IsCycle := Walk.isCycle_iff.mpr
    ⟨by dsimp only [w']; rw [Walk.length_cons, ← q_C'.length_edges, hq_C'_e, q.length_edges]; omega,
     by dsimp only [w']; rw [Walk.vertices_cons, List.tail_cons, hq_C'_v]; exact hnd_v.2,
     by dsimp only [w']; rw [Walk.edges_cons, hq_C'_e, List.nodup_cons]
        exact ⟨fun h ↦ he₁'_not_H (q.mem_edgeSet_of_mem_edges h), hnd_e.2.2⟩⟩
  let C' : BergeCycle C'_hyp := BergeCycle.ofWalk w' hw'_cyc
  have hC'_toH : C'.toHypergraph = C'_hyp := by
    have hE : C'.edgeSet = E(C'_hyp) := by
      ext f; rw [BergeCycle.edgeSet_ofWalk]
      change f ∈ w'.edges ↔ f ∈ insert e₁' {g | g ∈ q.edges}
      dsimp only [w']; rw [Walk.edges_cons, List.mem_cons, hq_C'_e]; rfl
    exact Hypergraph.ext
      (by rw [BergeCycle.toHypergraph_vertexSet, BergeCycle.vertexSet_def, hE]; rfl)
      (by rw [BergeCycle.toHypergraph_edgeSet, hE])
  let Q_ac := H.spanningSub (C.edgeSet \ {e₀})
  have hA₀ : Q_ac.IsAcyclic := hH.isAcyclic_spanningSub_cycle_diff_singleton C he₀C
  have hV_Q : ∀ z ∈ V(C'_hyp), z ∈ V(Q_ac) := fun z hz ↦ C.vertexSet_subset (hV_sub hz)
  have he₁'_inter_q : ∀ z ∈ e₁', ∀ f ∈ q.edges, z ∈ f → z = v₀ ∨ z = v₂ := by
    rintro z (⟨hze₁, _⟩ | rfl) f hfq hzf
    · exact Or.inr (path_first_edge_inter hA₀
        ⟨⟨he₁C, fun h ↦ hnd_e.1 (Set.mem_singleton_iff.mp h ▸ .head _)⟩, he₁⟩ hv₂e₁
        (liftWalkEdges (G₁ := H) (G₂ := Q_ac) q (by simp [Q_ac, q.end_mem])
          fun g hg ↦ ⟨⟨hqC g hg, hq_ne_e₀ g hg⟩, q.mem_edgeSet_of_mem_edges hg⟩)
        ((liftWalkEdges_edges _ _ _).symm ▸ hnd_e.2.1) hze₁
        ((liftWalkEdges_edges _ _ _).symm ▸ hfq) hzf)
    · exact Or.inl rfl
  have hC'_unique : ∀ D : BergeCycle C'_hyp, D = C' := fun D ↦ by
    have he₁'_D : e₁' ∈ D.edgeSet := by_contra fun hnot ↦ by
      rcases D.exists_eq_ofWalk with ⟨_, wD, hwD, hD⟩
      refine hA₀ _ (liftWalkEdges_isCycle (G₂ := Q_ac) wD (hV_Q _ wD.end_mem) (fun g hg ↦ ?_) hwD)
      have hgD : g ∈ D.edgeSet := by rw [hD, BergeCycle.edgeSet_ofWalk]; exact hg
      have hgq : g ∈ q.edges :=
        (Set.mem_insert_iff.mp (D.edgeSet_subset hgD)).resolve_left fun h ↦ hnot (h ▸ hgD)
      exact ⟨⟨hqC g hgq, hq_ne_e₀ g hgq⟩, q.mem_edgeSet_of_mem_edges hgq⟩
    obtain ⟨a, ha_inc⟩ := BergeCycle.mem_edgeSet_iff.mp he₁'_D
    obtain ⟨b, hb_inc, hab⟩ := exists_other_inc_in_edge D ha_inc
    obtain ⟨_, hae₁', hbe₁', rD, hwD, hDeq⟩ := exists_walk_starting_at_inc ha_inc hb_inc hab
    have hrD_q : ∀ f ∈ rD.edges, f ∈ q.edges := fun f hf ↦
      (Set.mem_insert_iff.mp (rD.mem_edgeSet_of_mem_edges hf)).resolve_left
        fun h ↦ (List.nodup_cons.mp hwD.2.2).1 (h ▸ hf)
    have hrD_len : 1 ≤ rD.length := by have h := hwD.1; simp at h; omega
    obtain ⟨fa, hfa_r, hafa⟩ := walk_exists_last_edge rD hrD_len
    obtain ⟨fb, hfb, hbfb⟩ : ∃ f ∈ q.edges, b ∈ f := by
      cases rD with
      | nil _ => simp at hrD_len
      | cons f _ hbf _ _ _ => exact ⟨f, hrD_q f (.head _), hbf⟩
    have hlift : ∀ {u v : V} (s : C'_hyp.Walk u v), (∀ f ∈ s.edges, f ∈ q.edges) → s.IsPath →
        ∃ s' : Q_ac.Walk u v, s'.IsPath ∧ walkCycleInc s' = walkCycleInc s := fun s hs_q hs_p ↦
      ⟨liftWalkEdges s (hV_Q _ s.end_mem) fun f hf ↦
          ⟨⟨hqC f (hs_q f hf), hq_ne_e₀ f (hs_q f hf)⟩, q.mem_edgeSet_of_mem_edges (hs_q f hf)⟩,
        liftWalkEdges_isPath _ _ _ hs_p, liftWalkEdges_inc _ _ _⟩
    obtain ⟨qQ, hqQ_p, hqQ_inc⟩ := hlift q_C' (fun f hf ↦ by rwa [hq_C'_e] at hf)
      (by rw [Walk.isPath_iff, hq_C'_v, hq_C'_e]; exact ⟨hnd_v.2, hnd_e.2.2⟩)
    have hrD_path : rD.IsPath := ⟨by simpa using hwD.2.1, (List.nodup_cons.mp hwD.2.2).2⟩
    have hC'_inc : C'.inc = {(v₀, e₁'), (v₂, e₁')} ∪ walkCycleInc q_C' := by
      dsimp only [C', w']; rw [BergeCycle.ofWalk_inc, walkCycleInc_cons]
    rcases he₁'_inter_q a hae₁' fa (hrD_q fa hfa_r) hafa with rfl | rfl
    · have hb2 : b = v₂ := (he₁'_inter_q b hbe₁' fb hfb hbfb).resolve_left hab.symm; subst hb2
      obtain ⟨rQ, hrQ_p, hrQ_inc⟩ := hlift rD hrD_q hrD_path
      rw [hDeq]; exact BergeCycle.ext (by rw [BergeCycle.ofWalk_inc, walkCycleInc_cons, hC'_inc,
        ← hrQ_inc, path_unique_of_isAcyclic hA₀ rQ qQ hrQ_p hqQ_p, hqQ_inc])
    · have hb0 : b = v₀ := (he₁'_inter_q b hbe₁' fb hfb hbfb).resolve_right hab.symm; subst hb0
      obtain ⟨rQ, hrQ_p, hrQ_inc⟩ := hlift rD.reverse (fun f hf ↦ hrD_q f (by simpa using hf))
        (by rwa [Walk.isPath_iff, Walk.vertices_reverse, Walk.edges_reverse, List.nodup_reverse,
          List.nodup_reverse])
      rw [hDeq]; refine BergeCycle.ext ?_
      rw [BergeCycle.ofWalk_inc, walkCycleInc_cons, hC'_inc, ← walkCycleInc_reverse rD,
        ← hrQ_inc, path_unique_of_isAcyclic hA₀ rQ qQ hrQ_p hqQ_p, hqQ_inc]
      ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨⟨hH.finite_vertexSet.subset (hV_sub.trans C.vertexSet_subset),
      fun f hf ↦ (Set.mem_insert_iff.mp hf).elim (fun h ↦ h ▸ he₁'_card)
        fun hfq ↦ hH.isUniform f (q.mem_edgeSet_of_mem_edges hfq),
      (show C'_hyp.IsConnected from hC'_toH ▸ C'.isConnected_toHypergraph),
      fun D₁ D₂ hne ↦ (hne ((hC'_unique D₁).trans (hC'_unique D₂).symm)).elim⟩,
    by let _ : Unique _ := ⟨⟨C'⟩, hC'_unique⟩; rw [cycleCount_def, Nat.card_unique],
    hV_sub, fun h4 hlinH ↦ ?_⟩
  have hsub_e₁' : ∀ f ∈ q.edges, (e₁' ∩ f).Subsingleton := by
    cases q with
    | nil _ => simp at hq_len
    | @cons _ v₃ _ e₂ he₂ hv₂e₂ hv₃e₂ h23 r =>
      have hr_len : 1 ≤ r.length := by rw [BergeCycle.length_ofWalk] at h4; simp at h4; omega
      have hinc2 := incEdges_cycle_eq_pair (C := C) hH (by rw [BergeCycle.traceVerts_ofWalk]; simp)
        he₁C (hqC e₂ (.head _)) hv₂e₁ hv₂e₂ fun h ↦ hnd_e.2.1 (by simp [h])
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hfr
      · exact Set.subsingleton_singleton.anti fun z ⟨hz₁, hz₂⟩ ↦
          (he₁'_inter_q z hz₁ f (.head _) hz₂).resolve_left fun h ↦
            notMem_edge_two_of_four_le hH hr_len hw (h ▸ hz₂)
      · exact Set.subsingleton_singleton.anti fun z ⟨hz₁, hz₂⟩ ↦
          (he₁'_inter_q z hz₁ f (.tail _ hfr) hz₂).resolve_right fun h ↦
            ((Set.ext_iff.mp hinc2 f).mp ⟨C.toHypergraph_edgeSet.symm ▸ hqC f (.tail _ hfr),
              h ▸ hz₂⟩).elim (fun h' ↦ hnd_e.2.1 (.tail _ (h' ▸ hfr)))
              fun h' ↦ (List.nodup_cons.mp hnd_e.2.2).1 (h' ▸ hfr)
  exact isLinear_def.mpr fun f₁ hf₁ f₂ hf₂ hne ↦
    (Set.mem_insert_iff.mp hf₁).elim
      (fun h₁ ↦ h₁ ▸ (Set.mem_insert_iff.mp hf₂).elim (fun h₂ ↦ (hne (h₁.trans h₂.symm)).elim)
        (hsub_e₁' f₂))
      fun hf₁q ↦ (Set.mem_insert_iff.mp hf₂).elim
        (fun h₂ ↦ by dsimp only; rw [h₂, Set.inter_comm]; exact hsub_e₁' f₁ hf₁q)
        fun hf₂q ↦ hlinH.inter_subsingleton (q.mem_edgeSet_of_mem_edges hf₁q)
          (q.mem_edgeSet_of_mem_edges hf₂q) hne

/-- Shifting along two consecutive trace vertices `(v₀, v₁)` of a cycle `C` of length `≥ 3` in a
`k`-cactus `H` (`2 ≤ k`, with `3 ≤ k` or `4 ≤ C.length`) preserves `IsKCactus`, `size`, and
`cycleCount`, and preserves linearity whenever `4 ≤ C.length`. -/
theorem shiftHypergraph_cycle_ge_three_isKCactus {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKCactus k H) {C : BergeCycle H} (h3 : 3 ≤ C.length) (hkl : 3 ≤ k ∨ 4 ≤ C.length)
    {v₀ v₁ : V} {e₀ : Set V} (hv₀ : (v₀, e₀) ∈ C.inc) (hv₁ : (v₁, e₀) ∈ C.inc) (h01 : v₀ ≠ v₁) :
    let H' := shiftHypergraph H v₀ v₁
    IsKCactus k H' ∧ H'.size = H.size ∧ cycleCount H' = cycleCount H ∧
      (4 ≤ C.length → H.IsLinear → H'.IsLinear) := by
  classical
  obtain ⟨he₀, hv₀e₀, hv₁e₀, p, hw, hCeq⟩ := exists_walk_starting_at_inc hv₀ hv₁ h01
  have hp_len : 2 ≤ p.length := by
    have h := h3; rw [hCeq, BergeCycle.length_ofWalk, Walk.length_cons] at h; omega
  cases p with
  | nil _ => simp at hp_len
  | @cons _ v₂ _ e₁ he₁ hv₁e₁ hv₂e₁ h12 q =>
    have hq_len : 1 ≤ q.length := by simp at hp_len; omega
    have hnd_e := hw.2.2
    rw [Walk.edges_cons, List.nodup_cons, Walk.edges_cons, List.nodup_cons] at hnd_e
    have he01 : e₀ ≠ e₁ := fun h ↦ hnd_e.1 (by simp [h])
    have he₀C : e₀ ∈ C.edgeSet := by rw [hCeq, BergeCycle.edgeSet_ofWalk]; simp
    have he₁C : e₁ ∈ C.edgeSet := by rw [hCeq, BergeCycle.edgeSet_ofWalk]; simp
    have hqC : ∀ f ∈ q.edges, f ∈ C.edgeSet := fun f hf ↦ by
      rw [hCeq, BergeCycle.edgeSet_ofWalk]; exact .tail _ (.tail _ hf)
    have hC_edges : C.edgeSet = insert e₀ (insert e₁ {f | f ∈ q.edges}) := by
      ext f; rw [hCeq, BergeCycle.edgeSet_ofWalk]; simp
    have hv₀C : v₀ ∈ C.vertexSet := Set.mem_sUnion_of_mem hv₀e₀ he₀C
    have hv₁C : v₁ ∈ C.vertexSet := Set.mem_sUnion_of_mem hv₁e₀ he₀C
    have hinc1 := incEdges_cycle_eq_pair hH (by rw [hCeq, BergeCycle.traceVerts_ofWalk]; simp)
      he₀C he₁C hv₁e₀ hv₁e₁ he01
    have hv₁_not_q : ∀ f ∈ q.edges, v₁ ∉ f := fun f hf hv₁f ↦
      ((Set.ext_iff.mp hinc1 f).mp ⟨C.toHypergraph_edgeSet.symm ▸ hqC f hf, hv₁f⟩).elim
        (fun h ↦ hnd_e.1 (.tail _ (h ▸ hf))) fun h ↦ hnd_e.2.1 (h ▸ hf)
    obtain ⟨hv₀_not_e₁, he₁'_not_H⟩ := cycle_shift_e1_partner_notMem hH hq_len hw (hCeq ▸ hkl)
    let e₁' : Set V := (e₁ \ {v₁}) ∪ {v₀}
    let C'_hyp := shrunkCycleHyp e₁' q.edges
    obtain ⟨hC'_cact, hC'_cc, hV_sub, hC'_lin⟩ :=
      shrunkCycleHyp_spec hk hH hq_len hw hv₀_not_e₁ he₁'_not_H
    have hC'_inter_e₀ : V(C'_hyp) ∩ V(singleEdgeHypergraph e₀) = {v₀} := by
      ext x; simp only [singleEdgeHypergraph, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨f, hf, hxf⟩, hxe₀⟩ ↦ (Set.mem_insert_iff.mp hf).elim (fun h ↦
          (h ▸ hxf).elim (fun ⟨hxe₁, hxv₁⟩ ↦ (hxv₁
            ((hH.isLinear_toHypergraph_of_three_le_length h3).inter_subsingleton
              (C.toHypergraph_edgeSet.symm ▸ he₀C) (C.toHypergraph_edgeSet.symm ▸ he₁C) he01
              ⟨hxe₀, hxe₁⟩ ⟨hv₁e₀, hv₁e₁⟩)).elim) id)
          fun hfq ↦ cycle_edge_inter_tail_subset hH hw hxe₀ hfq hxf,
        fun hx ↦ by rw [hx]; exact ⟨Set.mem_sUnion_of_mem (Or.inr rfl) (Set.mem_insert _ _), hv₀e₀⟩⟩
    let G₀ := unionDisjoint C'_hyp (singleEdgeHypergraph e₀)
    have hVG₀ : V(G₀) = C.vertexSet := by
      rw [unionDisjoint_vertexSet]
      refine Set.Subset.antisymm
        (Set.union_subset (hCeq ▸ hV_sub) fun _ h ↦ Set.mem_sUnion_of_mem h he₀C) fun x hx ↦ ?_
      obtain ⟨f, hfC, hxf⟩ := BergeCycle.mem_vertexSet_iff.mp hx
      rcases Set.mem_insert_iff.mp (hC_edges ▸ hfC) with rfl | hf1q
      · exact Or.inr hxf
      · rcases Set.mem_insert_iff.mp hf1q with rfl | hfq
        · exact if hx1 : x = v₁ then Or.inr (hx1 ▸ hv₁e₀)
            else Or.inl (Set.mem_sUnion_of_mem (Or.inl ⟨hxf, hx1⟩) (Set.mem_insert _ _))
        · exact Or.inl (Set.mem_sUnion_of_mem hxf (Set.mem_insert_of_mem _ hfq))
    obtain ⟨hE₀_lin, hE₀_cc⟩ := singleEdgeHypergraph_isLinearKCactus_and_cycleCount hk
      (hH.isUniform.finite_of_mem he₀) (hH.isUniform.ncard_eq he₀)
    have hG₀_cact : IsKCactus k G₀ := (isKCactus_iff_of_single_cut
      (unionDisjoint_vertexSet _ _) hC'_inter_e₀ (unionDisjoint_edgeSet _ _)).mpr
      ⟨hC'_cact, hE₀_lin.isKCactus⟩
    have hG₀_cc : cycleCount G₀ = 1 := by
      rw [cycleCount_eq_add_of_single_cut hG₀_cact.finite_vertexSet (unionDisjoint_vertexSet _ _)
        hC'_inter_e₀ (unionDisjoint_edgeSet _ _), hC'_cc, hE₀_cc]
    have hsh_e₁ : shiftEdge H v₀ v₁ e₁ = e₁' := by
      rw [shiftEdge_def]; exact ite_eq_left_iff.mpr fun h ↦
        (h ⟨C.vertexSet_subset hv₀C, hv₁e₁, hv₀_not_e₁, he₁'_not_H⟩).elim
    have hEG₀ : E(G₀) = shiftEdge H v₀ v₁ '' C.edgeSet := by
      ext f; simp only [G₀, unionDisjoint_edgeSet, C'_hyp, shrunkCycleHyp, singleEdgeHypergraph,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun hf ↦ ⟨e₁, he₁C, hsh_e₁.trans hf.symm⟩)
          fun hfq ↦ ⟨f, hqC f hfq, shiftEdge_of_notMem_right (hv₁_not_q f hfq)⟩)
        (fun hf ↦ ⟨e₀, he₀C, (shiftEdge_of_mem_left hv₀e₀).trans hf.symm⟩),
        fun ⟨g, hgC, hgf⟩ ↦ hgf ▸ (Set.mem_insert_iff.mp (hC_edges ▸ hgC)).elim
          (fun h ↦ by rw [h]; exact Or.inr (shiftEdge_of_mem_left hv₀e₀)) fun hg1q ↦
            (Set.mem_insert_iff.mp hg1q).elim (fun h ↦ by rw [h]; exact Or.inl (Or.inl hsh_e₁))
              fun hgq ↦ by
                rw [shiftEdge_of_notMem_right (hv₁_not_q g hgq)]; exact Or.inl (Or.inr hgq)⟩
    obtain ⟨hH'_cact, hsz, hcc, hlin⟩ := shift_with_core_replacement hk hH hv₀C hv₁C h01
      hG₀_cact hG₀_cc hVG₀ hEG₀
    exact ⟨hH'_cact, hsz, hcc, fun h4 hlinH ↦ hlin ((isLinearKCactus_iff_of_single_cut
      (unionDisjoint_vertexSet _ _) hC'_inter_e₀ (unionDisjoint_edgeSet _ _)).mpr
      ⟨⟨hC'_cact, hC'_lin (hCeq ▸ h4) hlinH⟩, hE₀_lin⟩).isLinear hlinH⟩

/-- Strict largest-matching-root increase under cycle-shrinking shift for a cycle of length `≥ 4`:
`λ(H) < λ(𝕊_{v₀ v₁}(H))`. -/
theorem largestMatchingRoot_lt_shiftHypergraph_cycle_ge_four {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKCactus k H) {C : BergeCycle H} (h4 : 4 ≤ C.length)
    {v₀ v₁ : V} {e₀ : Set V} (hv₀ : (v₀, e₀) ∈ C.inc) (hv₁ : (v₁, e₀) ∈ C.inc) (h01 : v₀ ≠ v₁) :
    largestMatchingRoot k H < largestMatchingRoot k (shiftHypergraph H v₀ v₁) := by
  obtain ⟨he₀, hv₀e₀, hv₁e₀, p, hw, hCeq⟩ := exists_walk_starting_at_inc hv₀ hv₁ h01
  have hp_len : 3 ≤ p.length := by
    have h := h4; rw [hCeq, BergeCycle.length_ofWalk, Walk.length_cons] at h; omega
  cases p with
  | nil _ => simp at hp_len
  | @cons _ v₂ _ e₁ he₁ hv₁e₁ hv₂e₁ h12 q => cases q with
    | nil _ => simp at hp_len
    | @cons _ v₃ _ e₂ he₂ hv₂e₂ hv₃e₂ h23 r =>
      have hnd_e := hw.2.2
      rw [Walk.edges_cons, List.nodup_cons, Walk.edges_cons, List.nodup_cons,
        Walk.edges_cons, List.nodup_cons] at hnd_e
      let p_full := Walk.cons e₁ he₁ hv₁e₁ hv₂e₁ h12 (Walk.cons e₂ he₂ hv₂e₂ hv₃e₂ h23 r)
      cases hrev : r.reverse with
      | nil _ => have := congrArg Walk.length hrev; simp at this hp_len; omega
      | @cons _ w_prev _ e_last he_last hv₀_el hw_el h0w r_rev =>
        have hel_r : e_last ∈ r.edges := by
          rw [← List.mem_reverse, ← Walk.edges_reverse, hrev]; simp
        obtain ⟨_, he₁_part⟩ := cycle_shift_e1_partner_notMem hH (by simp) hw (Or.inr (hCeq ▸ h4))
        let q_rev : H.Walk w_prev v₁ := r_rev.append (Walk.cons e₂ he₂ hv₃e₂ hv₂e₂ h23.symm
          (Walk.cons e₁ he₁ hv₂e₁ hv₁e₁ h12.symm (.nil (H.mem_vertexSet_of_mem_edgeSet he₁ hv₁e₁))))
        have hprev_eq : p_full.reverse = Walk.cons e_last he_last hv₀_el hw_el h0w q_rev := by
          change ((Walk.cons e₁ he₁ hv₁e₁ hv₂e₁ h12 (Walk.cons e₂ he₂ hv₂e₂ hv₃e₂ h23
            (.nil (H.mem_vertexSet_of_mem_edgeSet he₂ hv₃e₂)))).append r).reverse = _
          rw [walk_reverse_append, hrev]; rfl
        let w_rev : H.Walk v₁ v₁ := Walk.cons e₀ he₀ hv₁e₀ hv₀e₀ h01.symm
          (Walk.cons e_last he_last hv₀_el hw_el h0w q_rev)
        have hw_rev_cyc : w_rev.IsCycle := Walk.isCycle_iff.mpr
          ⟨by simpa only [w_rev, p_full, Walk.length_cons, ← hprev_eq, Walk.length_reverse]
                using hw.1,
           by simpa only [w_rev, p_full, Walk.vertices_cons, List.tail_cons, ← hprev_eq,
                Walk.vertices_reverse, List.nodup_reverse] using hw.2.1,
           by simpa only [w_rev, p_full, Walk.edges_cons, ← hprev_eq, Walk.edges_reverse,
                List.nodup_cons, List.mem_reverse, List.nodup_reverse]
                using List.nodup_cons.mp hw.2.2⟩
        obtain ⟨_, hel_part⟩ := cycle_shift_e1_partner_notMem hH (by simp [q_rev]) hw_rev_cyc
          (Or.inr (by rw [BergeCycle.length_ofWalk]; rw [hCeq, BergeCycle.length_ofWalk] at h4
                      simpa only [w_rev, p_full, Walk.length_cons, ← hprev_eq,
                        Walk.length_reverse] using h4))
        have hdisj : Disjoint e_last e₁ := Set.disjoint_left.mpr fun z hzel hze₁ ↦ by
          have he₀C : e₀ ∈ C.edgeSet := by rw [hCeq, BergeCycle.edgeSet_ofWalk]; simp
          have he₁C : e₁ ∈ C.edgeSet := by rw [hCeq, BergeCycle.edgeSet_ofWalk]; simp
          have he₂C : e₂ ∈ C.edgeSet := by rw [hCeq, BergeCycle.edgeSet_ofWalk]; simp
          let q₀ := liftWalkEdges (G₁ := H) (G₂ := H.spanningSub (C.edgeSet \ {e₀}))
            (Walk.cons e₂ he₂ hv₂e₂ hv₃e₂ h23 r) (by simp [r.end_mem]) fun g hg ↦
              ⟨⟨by rw [hCeq, BergeCycle.edgeSet_ofWalk]; exact .tail _ (.tail _ hg),
                fun h ↦ hnd_e.1 (.tail _ (h ▸ hg))⟩,
                (Walk.cons e₂ he₂ hv₂e₂ hv₃e₂ h23 r).mem_edgeSet_of_mem_edges hg⟩
          have hz_v₂ : z = v₂ := path_first_edge_inter
            (hH.isAcyclic_spanningSub_cycle_diff_singleton C he₀C)
            ⟨⟨he₁C, fun h ↦ hnd_e.1 (Set.mem_singleton_iff.mp h ▸ .head _)⟩, he₁⟩
            hv₂e₁ q₀ ((liftWalkEdges_edges _ _ _).symm ▸ hnd_e.2.1) hze₁
            ((liftWalkEdges_edges _ _ _).symm ▸ .tail _ hel_r) hzel
          have hmem : e_last ∈ ({e₁, e₂} : Set (Set V)) :=
            incEdges_cycle_eq_pair hH (by rw [hCeq, BergeCycle.traceVerts_ofWalk]; simp)
              he₁C he₂C hv₂e₁ hv₂e₂ (fun h ↦ hnd_e.2.1 (by simp [h])) ▸
              ⟨C.toHypergraph_edgeSet.symm ▸ (by
                rw [hCeq, BergeCycle.edgeSet_ofWalk]; exact .tail _ (.tail _ (.tail _ hel_r))),
                hz_v₂ ▸ hzel⟩
          exact hmem.elim (fun h ↦ hnd_e.2.1 (.tail _ (h ▸ hel_r))) fun h ↦ hnd_e.2.2.1 (h ▸ hel_r)
        exact largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges hk
          (isKGraph_iff.mpr ⟨hH.finite_vertexSet, hH.isUniform⟩) hH.isConnected
          (H.mem_vertexSet_of_mem_edgeSet he₀ hv₀e₀) (H.mem_vertexSet_of_mem_edgeSet he₀ hv₁e₀)
          ⟨he_last, hv₀_el⟩ ⟨he₁, hv₁e₁⟩ hdisj hel_part he₁_part

/-- Strict largest-matching-root increase under cycle-shrinking shift for a `3`-cycle when `3 ≤ k`
and `v₀` has an incident edge outside `C`: `λ(H) < λ(𝕊_{v₀ v₁}(H))`. -/
theorem largestMatchingRoot_lt_shiftHypergraph_cycle_three {k : ℕ} (hk : 3 ≤ k)
    {H : Hypergraph V} (hH : IsKCactus k H) {C : BergeCycle H} (h3 : C.length = 3)
    {v₀ v₁ : V} {e₀ : Set V} (hv₀ : (v₀, e₀) ∈ C.inc) (hv₁ : (v₁, e₀) ∈ C.inc) (h01 : v₀ ≠ v₁)
    {f₀ : Set V} (hf₀ : f₀ ∈ H.incEdges v₀) (hf₀C : f₀ ∉ C.edgeSet) :
    largestMatchingRoot k H < largestMatchingRoot k (shiftHypergraph H v₀ v₁) := by
  obtain ⟨he₀, hv₀e₀, hv₁e₀, p, hw, hCeq⟩ := exists_walk_starting_at_inc hv₀ hv₁ h01
  have hp_len : p.length = 2 := by
    have h := h3; rw [hCeq, BergeCycle.length_ofWalk, Walk.length_cons] at h; omega
  cases p with
  | nil _ => simp at hp_len
  | @cons _ v₂ _ e₁ he₁ hv₁e₁ hv₂e₁ h12 q =>
    obtain ⟨hv₀_not_e₁, he₁_part⟩ :=
      cycle_shift_e1_partner_notMem hH (by simp at hp_len; omega) hw (Or.inl hk)
    have he₀C : e₀ ∈ C.edgeSet := by rw [hCeq, BergeCycle.edgeSet_ofWalk]; simp
    have he₁C : e₁ ∈ C.edgeSet := by rw [hCeq, BergeCycle.edgeSet_ofWalk]; simp
    have hv₀C : v₀ ∈ C.vertexSet := Set.mem_sUnion_of_mem hv₀e₀ he₀C
    have hv₁C : v₁ ∈ C.vertexSet := Set.mem_sUnion_of_mem hv₁e₀ he₀C
    have hf₀_br : f₀ ∈ (branchAt H C v₀).incEdges v₀ :=
      (hH.incEdges_eq_cycle_union_branchAt hv₀C ▸ hf₀).resolve_left fun h ↦
        hf₀C (C.toHypergraph_edgeSet ▸ h.1)
    exact largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges (by omega)
      (isKGraph_iff.mpr ⟨hH.finite_vertexSet, hH.isUniform⟩) hH.isConnected
      (C.vertexSet_subset hv₀C) (C.vertexSet_subset hv₁C) hf₀ ⟨he₁, hv₁e₁⟩
      (Set.disjoint_left.mpr fun z hzf₀ hze₁ ↦ hv₀_not_e₁ (Set.mem_singleton_iff.mp
        ((hH.cycle_inter_branchAt_vertexSet hv₀C).subset ⟨Set.mem_sUnion_of_mem hze₁ he₁C,
          (branchAt H C v₀).mem_vertexSet_of_mem_edgeSet hf₀_br.1 hzf₀⟩) ▸ hze₁))
      (partner_branch_notMem_edgeSet (by omega) hH hv₀C hv₁C h01 hf₀_br) he₁_part

/-! ### Section 4: Hub-Concentration Shifts Across `2`-Cycles and Linear `2`-Graph `3`-Cycles -/

private lemma shiftHypergraph_of_cycle_fixed {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKCactus k H) {C : BergeCycle H} {u z : V}
    (hu : u ∈ C.vertexSet) (hz : z ∈ C.vertexSet) (huz : u ≠ z)
    (hfix : ∀ g ∈ C.edgeSet, shiftEdge H u z g = g)
    {e f : Set V} (he : e ∈ H.incEdges u) (heC : e ∉ C.edgeSet)
    (hf : f ∈ H.incEdges z) (hfC : f ∉ C.edgeSet) :
    let H' := shiftHypergraph H u z
    IsKCactus k H' ∧ H'.size = H.size ∧ cycleCount H' = cycleCount H ∧
      (H.IsLinear → H'.IsLinear) ∧ largestMatchingRoot k H < largestMatchingRoot k H' := by
  have hC_sub := C.isSubhypergraph_toHypergraph
  have hC_uniq : ∀ D₁ D₂ : BergeCycle C.toHypergraph, D₁ = D₂ := fun D₁ D₂ ↦
    BergeCycle.ofSubhypergraph_injective hC_sub
      ((hH.eq_of_edgeSet_subset (by simpa [C.toHypergraph_edgeSet] using D₁.edgeSet_subset)).trans
        (hH.eq_of_edgeSet_subset (by simpa [C.toHypergraph_edgeSet] using D₂.edgeSet_subset)).symm)
  have hC_ex : Nonempty (BergeCycle C.toHypergraph) := by
    rcases C.exists_eq_ofWalk with ⟨v, w, hw, hC⟩
    have hvC : v ∈ V(C.toHypergraph) := by
      cases w with
      | nil _ => have := hw.1; simp at this
      | cons _ _ hv _ _ _ => exact C.toHypergraph_vertexSet.symm ▸
          Set.mem_sUnion_of_mem hv (by rw [hC, BergeCycle.edgeSet_ofWalk]; simp)
    exact ⟨BergeCycle.ofWalk (liftWalkEdges (G₂ := C.toHypergraph) w hvC fun g hg ↦
      C.toHypergraph_edgeSet.symm ▸ (by rw [hC, BergeCycle.edgeSet_ofWalk]; exact hg))
      (liftWalkEdges_isCycle w _ _ hw)⟩
  have hC_cact : IsKCactus k C.toHypergraph :=
    ⟨hH.finite_vertexSet.subset hC_sub.1, fun g hg ↦ hH.isUniform g (hC_sub.2 hg),
      C.isConnected_toHypergraph, fun D₁ D₂ hne ↦ (hne (hC_uniq D₁ D₂)).elim⟩
  have hC_cc : cycleCount C.toHypergraph = 1 := by
    obtain ⟨C₀⟩ := hC_ex
    let _ : Unique _ := ⟨⟨C₀⟩, fun D ↦ hC_uniq D C₀⟩; rw [cycleCount_def, Nat.card_unique]
  have hEG₀ : E(C.toHypergraph) = shiftEdge H u z '' C.edgeSet := by
    rw [C.toHypergraph_edgeSet]; ext g; simp only [Set.mem_image]
    exact ⟨fun hg ↦ ⟨g, hg, hfix g hg⟩, fun ⟨g₀, hg₀, hEq⟩ ↦ (hfix g₀ hg₀).symm.trans hEq ▸ hg₀⟩
  obtain ⟨hH'_cact, hsz, hcc, hlin⟩ := shift_with_core_replacement hk hH hu hz huz
    hC_cact hC_cc C.toHypergraph_vertexSet hEG₀
  have he_br : e ∈ (branchAt H C u).incEdges u :=
    (hH.incEdges_eq_cycle_union_branchAt hu ▸ he).resolve_left fun h ↦
      heC (C.toHypergraph_edgeSet ▸ h.1)
  have hf_br : f ∈ (branchAt H C z).incEdges z :=
    (hH.incEdges_eq_cycle_union_branchAt hz ▸ hf).resolve_left fun h ↦
      hfC (C.toHypergraph_edgeSet ▸ h.1)
  refine ⟨hH'_cact, hsz, hcc,
    fun hlinH ↦ hlin (isLinear_def.mpr fun _ h₁ _ h₂ hne ↦
      hlinH.inter_subsingleton (hC_sub.2 h₁) (hC_sub.2 h₂) hne) hlinH,
    largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges hk
      (isKGraph_iff.mpr ⟨hH.finite_vertexSet, hH.isUniform⟩) hH.isConnected
      (C.vertexSet_subset hu) (C.vertexSet_subset hz) he hf
      (Set.disjoint_left.mpr fun x hxe hxf ↦ Set.disjoint_left.mp
        (hH.disjoint_branchAt_vertexSet hu hz huz)
        ((branchAt H C u).mem_vertexSet_of_mem_edgeSet he_br.1 hxe)
        ((branchAt H C z).mem_vertexSet_of_mem_edgeSet hf_br.1 hxf))
      (partner_branch_notMem_edgeSet hk hH hu hz huz he_br)
      (partner_branch_notMem_edgeSet hk hH hz hu huz.symm hf_br)⟩

/-- Hub-concentration shift across a `2`-cycle: if `u ≠ z` are the two trace vertices of a
`2`-cycle `C` in a `k`-cactus `H` (`3 ≤ k`), and both `u` and `z` have incident hyperedges
outside `C`, then `shiftHypergraph H u z` stays a `k`-cactus with the same size and cycle count
and strictly larger largest matching root. -/
theorem shiftHypergraph_twoCycle_isKCactus_and_lt {k : ℕ} (hk : 3 ≤ k) {H : Hypergraph V}
    (hH : IsKCactus k H) {C : BergeCycle H} (h2 : C.length = 2) {u z : V}
    (hu : u ∈ C.traceVerts) (hz : z ∈ C.traceVerts) (huz : u ≠ z)
    {e f : Set V} (he : e ∈ H.incEdges u) (heC : e ∉ C.edgeSet)
    (hf : f ∈ H.incEdges z) (hfC : f ∉ C.edgeSet) :
    let H' := shiftHypergraph H u z
    IsKCactus k H' ∧ H'.size = H.size ∧ cycleCount H' = cycleCount H ∧
      largestMatchingRoot k H < largestMatchingRoot k H' := by
  have hfix : ∀ g ∈ C.edgeSet, shiftEdge H u z g = g := fun g hg ↦ by
    rcases C.exists_eq_ofWalk with ⟨a, w, _, hCeq⟩
    have hw_len : w.length = 2 := by rw [hCeq, BergeCycle.length_ofWalk] at h2; exact h2
    cases w with
    | nil _ => simp at hw_len
    | @cons _ b _ e₁ _ ha₁ hb₁ _ p => cases p with
      | nil _ => simp at hw_len
      | @cons _ _ _ e₂ _ hb₂ ha₂ _ q => cases q with
        | cons _ _ _ _ _ _ => simp at hw_len
        | nil _ =>
          rw [hCeq, BergeCycle.traceVerts_ofWalk] at hu; rw [hCeq, BergeCycle.edgeSet_ofWalk] at hg
          rcases (by simpa using hg : g = e₁ ∨ g = e₂) with rfl | rfl <;>
            rcases (by simp at hu; tauto : u = a ∨ u = b) with rfl | rfl <;>
            exact shiftEdge_of_mem_left ‹_›
  obtain ⟨hC', hsz, hcc, _, hlt⟩ := shiftHypergraph_of_cycle_fixed (by omega) hH
    (C.traceVerts_subset_vertexSet hu) (C.traceVerts_subset_vertexSet hz) huz hfix he heC hf hfC
  exact ⟨hC', hsz, hcc, hlt⟩

/-- Hub-concentration shift across a `3`-cycle in a linear `2`-cactus: if `u ≠ z` are two trace
vertices of a `3`-cycle `C` in a linear `2`-cactus `H`, and both `u` and `z` have incident edges
outside `C`, then `shiftHypergraph H u z` stays a linear `2`-cactus with the same size and cycle
count and strictly larger largest matching root. -/
theorem shiftHypergraph_threeCycle_two_isLinearKCactus_and_lt {H : Hypergraph V}
    (hH : IsLinearKCactus 2 H) {C : BergeCycle H} (h3 : C.length = 3) {u z : V}
    (hu : u ∈ C.traceVerts) (hz : z ∈ C.traceVerts) (huz : u ≠ z)
    {e f : Set V} (he : e ∈ H.incEdges u) (heC : e ∉ C.edgeSet)
    (hf : f ∈ H.incEdges z) (hfC : f ∉ C.edgeSet) :
    let H' := shiftHypergraph H u z
    IsLinearKCactus 2 H' ∧ H'.size = H.size ∧ cycleCount H' = cycleCount H ∧
      largestMatchingRoot 2 H < largestMatchingRoot 2 H' := by
  classical
  have hfix : ∀ g ∈ C.edgeSet, shiftEdge H u z g = g := by
    rcases C.exists_eq_ofWalk with ⟨a, w, _, hCeq⟩
    have hw_len : w.length = 3 := by rw [hCeq, BergeCycle.length_ofWalk] at h3; exact h3
    cases w with
    | nil _ => simp at hw_len
    | @cons _ b _ e₁ he₁ ha₁ hb₁ hab p => cases p with
      | nil _ => simp at hw_len
      | @cons _ c _ e₂ he₂ hb₂ hc₂ hbc q => cases q with
        | nil _ => simp at hw_len
        | @cons _ _ _ e₃ he₃ hc₃ ha₃ hca r => cases r with
          | cons _ _ _ _ _ _ => simp at hw_len
          | nil _ =>
            have he₁_eq := eq_pair_of_isUniform_two hH.isKCactus.isUniform he₁ ha₁ hb₁ hab
            have he₂_eq := eq_pair_of_isUniform_two hH.isKCactus.isUniform he₂ hb₂ hc₂ hbc
            have he₃_eq := eq_pair_of_isUniform_two hH.isKCactus.isUniform he₃ hc₃ ha₃ hca
            have htr : C.traceVerts = {a, b, c} := by
              rw [hCeq, BergeCycle.traceVerts_ofWalk]; ext x; simp; tauto
            have hpair : ∀ x ∈ ({a, b, c} : Set V), ∀ y ∈ ({a, b, c} : Set V),
                x ≠ y → ({x, y} : Set V) ∈ E(H) := by
              rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
              all_goals first
                | exact (hxy rfl).elim
                | exact he₁_eq ▸ he₁ | exact he₂_eq ▸ he₂ | exact he₃_eq ▸ he₃
                | (rw [Set.pair_comm]; exact he₁_eq ▸ he₁)
                | (rw [Set.pair_comm]; exact he₂_eq ▸ he₂)
                | (rw [Set.pair_comm]; exact he₃_eq ▸ he₃)
            intro g hg
            by_cases hug : u ∈ g; · exact shiftEdge_of_mem_left hug
            by_cases hzg : z ∈ g
            · have hsub_tr : g ⊆ {a, b, c} := by
                rw [hCeq, BergeCycle.edgeSet_ofWalk] at hg
                rcases (by simpa using hg : g = e₁ ∨ g = e₂ ∨ g = e₃) with rfl | rfl | rfl <;>
                  simp [he₁_eq, he₂_eq, he₃_eq, Set.insert_subset_iff]
              obtain ⟨w₀, hw₀g, hw₀z⟩ := exists_mem_ne_of_two_le_uniform' le_rfl
                hH.isKCactus.isUniform (C.edgeSet_subset hg) z
              have hpart_eq : (g \ {z}) ∪ {u} = {u, w₀} := by
                rw [eq_pair_of_isUniform_two hH.isKCactus.isUniform (C.edgeSet_subset hg) hzg hw₀g
                  hw₀z.symm]; ext x
                simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
                exact ⟨fun h ↦ h.elim (fun ⟨hx, hxz⟩ ↦ Or.inr (hx.resolve_left hxz)) Or.inl,
                  fun h ↦ h.elim Or.inr fun hxw ↦ Or.inl ⟨Or.inr hxw, hxw ▸ hw₀z⟩⟩
              exact (shiftEdge_def H u z g).trans (ite_eq_right_iff.mpr fun h ↦ (h.2.2.2 (hpart_eq ▸
                hpair u (htr ▸ hu) w₀ (hsub_tr hw₀g) fun h' ↦ hug (h' ▸ hw₀g))).elim)
            · exact shiftEdge_of_notMem_right hzg
  obtain ⟨hC', hsz, hcc, hlin, hlt⟩ := shiftHypergraph_of_cycle_fixed le_rfl hH.isKCactus
    (C.traceVerts_subset_vertexSet hu) (C.traceVerts_subset_vertexSet hz) huz hfix he heC hf hfC
  exact ⟨⟨hC', hlin hH.isLinear⟩, hsz, hcc, hlt⟩

end Papers.arxiv_2605_14882
