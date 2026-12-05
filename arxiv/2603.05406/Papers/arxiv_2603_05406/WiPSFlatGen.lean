module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geevarghese Philip, Erlend Raa Vågset,
   "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes",
   arXiv:2603.05406, https://arxiv.org/abs/2603.05406, DOI:
   https://doi.org/10.4230/LIPIcs.SoCG.2026.85. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05406.WiPSCorrectness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic

/-!
# Polynomial-Time Flat Triangle Generator for Join-Free WiPS Trees

This module compiles any join-free operation sequence `ops : List WipsOp` (representing a linear
`EdgeNiceTree ℕ` built from `.leaf`, `.introduceVertex`, `.introduceEdge`, and `.forgetVertex`)
directly into its flat encoded triangle list `wipsFlatTris ops : List (List ℕ)` in polynomial time:

* `WipsOp`, `encWipsOp`, `applyOp`, `applyOps`, `opsToTree`: unary operation scripts and
  compositional validity / bag / processed-graph / bag-size preservation lemmas
  (`applyOps_introVerts`, `applyOps_introEdges`, `applyOps_forgetVerts`, `applyOps_cliques`).
* `lastLockOffset`, `lastFuseOffset`, `wipsFlatTris`, and `computableInPolyTime_wipsFlatTris`:
  stateless multi-tape polynomial-time flat triangle generator matching `wipsComplex` exactly.
* `encodedComplex_wipsFlatTris_eq`: for every valid script `ops`,
  `(EncodedSimplicialComplex.mk (wipsFlatTris ops)).toComplex = wipsComplex (opsToTree ops) 0`.
-/

public section

namespace Papers.arxiv_2603_05406

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Unary operation scripts and compositional `EdgeNiceTree` algebra -/

section OpScripts

/-- Unary WiPS operation `(tag, (u, v))`: `0` = introduce vertex `u`, `1` = introduce arc `(u, v)`,
`2` (else) = forget vertex `u`. -/
abbrev WipsOp : Type := ℕ × (ℕ × ℕ)

/-- Unary encoding of a `WipsOp` (all vertex IDs are polynomially bounded). -/
@[expose] def encWipsOp : WipsOp ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- Introduce vertex `v`. -/
@[expose] def opIntroV (v : ℕ) : WipsOp := (0, (v, 0))

/-- Introduce directed arc `(u, v)`. -/
@[expose] def opIntroE (u v : ℕ) : WipsOp := (1, (u, v))

/-- Forget vertex `v`. -/
@[expose] def opForgetV (v : ℕ) : WipsOp := (2, (v, 0))

/-- Apply one unary operation to an `EdgeNiceTree ℕ`. -/
@[expose] def applyOp (t : EdgeNiceTree ℕ) (op : WipsOp) : EdgeNiceTree ℕ :=
  if op.1 = 0 then .introduceVertex op.2.1 t
  else if op.1 = 1 then .introduceEdge op.2.1 op.2.2 t
  else .forgetVertex op.2.1 t

/-- Apply a list of unary operations sequentially from left to right. -/
@[expose] def applyOps (t : EdgeNiceTree ℕ) (ops : List WipsOp) : EdgeNiceTree ℕ :=
  ops.foldl applyOp t

/-- Build a join-free `EdgeNiceTree ℕ` starting from `.leaf`. -/
@[expose] def opsToTree (ops : List WipsOp) : EdgeNiceTree ℕ :=
  applyOps .leaf ops

theorem applyOps_nil (t : EdgeNiceTree ℕ) : applyOps t [] = t := rfl

theorem applyOps_append (t : EdgeNiceTree ℕ) (l₁ l₂ : List WipsOp) :
    applyOps t (l₁ ++ l₂) = applyOps (applyOps t l₁) l₂ :=
  List.foldl_append

theorem applyOps_singleton (t : EdgeNiceTree ℕ) (op : WipsOp) :
    applyOps t [op] = applyOp t op := rfl

theorem opsToTree_append_singleton (ops : List WipsOp) (op : WipsOp) :
    opsToTree (ops ++ [op]) = applyOp (opsToTree ops) op := by
  simp [opsToTree, applyOps_append, applyOps_singleton]

theorem applyOp_introV (t : EdgeNiceTree ℕ) (v : ℕ) :
    applyOp t (opIntroV v) = .introduceVertex v t := rfl

theorem applyOp_introE (t : EdgeNiceTree ℕ) (u v : ℕ) :
    applyOp t (opIntroE u v) = .introduceEdge u v t := rfl

theorem applyOp_forgetV (t : EdgeNiceTree ℕ) (v : ℕ) :
    applyOp t (opForgetV v) = .forgetVertex v t := rfl

theorem applyOps_cons (t : EdgeNiceTree ℕ) (op : WipsOp) (ops : List WipsOp) :
    applyOps t (op :: ops) = applyOps (applyOp t op) ops := rfl

theorem applyOps_leaf (ops : List WipsOp) :
    applyOps .leaf ops = opsToTree ops := rfl

theorem opsToTree_cons (op : WipsOp) (ops : List WipsOp) :
    opsToTree (op :: ops) = applyOps (applyOp .leaf op) ops := rfl

theorem applyOps_introVerts (vs : List ℕ) :
    ∀ t : EdgeNiceTree ℕ, t.Valid → vs.Nodup → Disjoint vs.toFinset t.subtreeVerts →
      let t' := applyOps t (vs.map opIntroV)
      t'.Valid ∧
      t'.bag = t.bag ∪ vs.toFinset ∧
      t'.subtreeVerts = t.subtreeVerts ∪ vs.toFinset ∧
      t'.processedGraph = t.processedGraph ∧
      t'.maxBagCard ≤ max t.maxBagCard (t.bag.card + vs.length) := by
  induction vs with
  | nil =>
    intro t ht _ _
    refine ⟨ht, by simp [applyOps], by simp [applyOps], rfl, le_max_left _ _⟩
  | cons v vs ih =>
    intro t ht hnd hdisj
    obtain ⟨hv_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hv_sub : v ∉ t.subtreeVerts :=
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hdisj1 : Disjoint vs.toFinset (EdgeNiceTree.introduceVertex v t).subtreeVerts := by
      refine Finset.disjoint_left.mpr fun x hx hxt => ?_
      rcases Finset.mem_insert.mp hxt with rfl | hxt'
      · exact hv_not (List.mem_toFinset.mp hx)
      · exact Finset.disjoint_left.mp hdisj
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))) hxt'
    have hstep : applyOps t ((v :: vs).map opIntroV) =
        applyOps (.introduceVertex v t) (vs.map opIntroV) := rfl
    obtain ⟨hv', hbag', hsub', hpg', hmax'⟩ := ih (.introduceVertex v t) ⟨hv_sub, ht⟩ hnd_vs hdisj1
    rw [hstep]
    refine ⟨hv', ?_, ?_, hpg', ?_⟩
    · rw [hbag']; ext x; simp
    · rw [hsub']; ext x; simp
    · have hcard_ins : (insert v t.bag).card ≤ t.bag.card + 1 := Finset.card_insert_le _ _
      simp only [EdgeNiceTree.maxBagCard_introduceVertex, EdgeNiceTree.bag_introduceVertex,
        List.length_cons] at hmax' ⊢
      omega

theorem applyOps_introEdges (es : List (ℕ × ℕ)) :
    ∀ t : EdgeNiceTree ℕ, t.Valid → es.Nodup →
      (∀ e ∈ es, e.1 ∈ t.bag ∧ e.2 ∈ t.bag ∧ e.1 ≠ e.2 ∧ ¬ t.processedGraph.Adj e.1 e.2) →
      let t' := applyOps t (es.map fun e => opIntroE e.1 e.2)
      t'.Valid ∧
      t'.bag = t.bag ∧
      t'.subtreeVerts = t.subtreeVerts ∧
      (∀ a b, t'.processedGraph.Adj a b ↔ t.processedGraph.Adj a b ∨ (a, b) ∈ es) ∧
      t'.maxBagCard = t.maxBagCard := by
  induction es with
  | nil =>
    intro t ht _ _
    exact ⟨ht, rfl, rfl, fun _ _ => by simp [applyOps], rfl⟩
  | cons e es ih =>
    intro t ht hnd hall
    obtain ⟨he_not, hnd_es⟩ := List.nodup_cons.mp hnd
    obtain ⟨h1, h2, hne, hna⟩ := hall e (List.mem_cons_self ..)
    have ht1 : (EdgeNiceTree.introduceEdge e.1 e.2 t).Valid := ⟨h1, h2, hne, hna, ht⟩
    have hall1 : ∀ e' ∈ es, e'.1 ∈ (EdgeNiceTree.introduceEdge e.1 e.2 t).bag ∧
        e'.2 ∈ (EdgeNiceTree.introduceEdge e.1 e.2 t).bag ∧
        e'.1 ≠ e'.2 ∧ ¬ (EdgeNiceTree.introduceEdge e.1 e.2 t).processedGraph.Adj e'.1 e'.2 := by
      intro e' he'
      obtain ⟨a1, a2, ane, ana⟩ := hall e' (List.mem_cons_of_mem _ he')
      refine ⟨a1, a2, ane, ?_⟩
      simp only [EdgeNiceTree.processedGraph_introduceEdge, Digraph.sup_adj,
        EdgeNiceTree.singleArc_adj, not_or]
      refine ⟨ana, fun h => he_not ?_⟩
      rcases h with ⟨h1', h2'⟩
      exact (Prod.ext h1'.symm h2'.symm) ▸ he'
    have hstep : applyOps t ((e :: es).map fun p => opIntroE p.1 p.2) =
        applyOps (.introduceEdge e.1 e.2 t) (es.map fun p => opIntroE p.1 p.2) := rfl
    obtain ⟨hv', hbag', hsub', hpg', hmax'⟩ := ih (.introduceEdge e.1 e.2 t) ht1 hnd_es hall1
    rw [hstep]
    refine ⟨hv', hbag', hsub', fun a b => ?_, ?_⟩
    · rw [hpg']
      rcases e with ⟨u, v⟩
      simp only [EdgeNiceTree.processedGraph_introduceEdge, Digraph.sup_adj,
        EdgeNiceTree.singleArc_adj, List.mem_cons, Prod.mk.injEq]
      tauto
    · rw [hmax']
      simp only [EdgeNiceTree.maxBagCard_introduceEdge]
      exact max_eq_right t.bag_card_le_maxBagCard

theorem applyOps_forgetVerts (vs : List ℕ) :
    ∀ t : EdgeNiceTree ℕ, t.Valid → vs.Nodup → vs.toFinset ⊆ t.bag →
      let t' := applyOps t (vs.map opForgetV)
      t'.Valid ∧
      t'.bag = t.bag \ vs.toFinset ∧
      t'.subtreeVerts = t.subtreeVerts ∧
      t'.processedGraph = t.processedGraph ∧
      t'.maxBagCard = t.maxBagCard := by
  induction vs with
  | nil =>
    intro t ht _ _
    exact ⟨ht, by simp [applyOps], rfl, rfl, rfl⟩
  | cons v vs ih =>
    intro t ht hnd hsub
    obtain ⟨hv_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hv_bag : v ∈ t.bag := hsub (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have ht1 : (EdgeNiceTree.forgetVertex v t).Valid := ⟨hv_bag, ht⟩
    have hsub1 : vs.toFinset ⊆ (EdgeNiceTree.forgetVertex v t).bag := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun hxv => hv_not (hxv ▸ List.mem_toFinset.mp hx),
        hsub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx)))⟩
    have hstep : applyOps t ((v :: vs).map opForgetV) =
        applyOps (.forgetVertex v t) (vs.map opForgetV) := rfl
    obtain ⟨hv', hbag', hsub', hpg', hmax'⟩ := ih (.forgetVertex v t) ht1 hnd_vs hsub1
    rw [hstep]
    refine ⟨hv', ?_, hsub', hpg', ?_⟩
    · rw [hbag']; ext x; simp; tauto
    · rw [hmax']
      simp only [EdgeNiceTree.maxBagCard_forgetVertex]
      exact max_eq_right (Finset.card_erase_le.trans t.bag_card_le_maxBagCard)

/-- Operations introducing a fresh leaf clique `vs`, its incident arcs `es`, and forgetting `vs`. -/
@[expose] def cliqueOps (vs : List ℕ) (es : List (ℕ × ℕ)) : List WipsOp :=
  vs.map opIntroV ++ es.map (fun e => opIntroE e.1 e.2) ++ vs.map opForgetV

theorem applyOps_clique {t : EdgeNiceTree ℕ} (ht : t.Valid)
    {vs : List ℕ} {es : List (ℕ × ℕ)} (hvs_nd : vs.Nodup)
    (hvs_disj : Disjoint vs.toFinset t.subtreeVerts)
    (hes_nd : es.Nodup)
    (hes_props : ∀ e ∈ es, e.1 ∈ t.bag ∪ vs.toFinset ∧ e.2 ∈ t.bag ∪ vs.toFinset ∧
      e.1 ≠ e.2 ∧ (e.1 ∈ vs ∨ e.2 ∈ vs)) :
    let t' := applyOps t (cliqueOps vs es)
    t'.Valid ∧
    t'.bag = t.bag ∧
    t'.subtreeVerts = t.subtreeVerts ∪ vs.toFinset ∧
    (∀ a b, t'.processedGraph.Adj a b ↔ t.processedGraph.Adj a b ∨ (a, b) ∈ es) ∧
    t'.maxBagCard ≤ max t.maxBagCard (t.bag.card + vs.length) := by
  dsimp only [cliqueOps]
  rw [applyOps_append, applyOps_append]
  obtain ⟨hv1, hbag1, hsub1, hpg1, hmax1⟩ := applyOps_introVerts vs t ht hvs_nd hvs_disj
  have hes1 : ∀ e ∈ es, e.1 ∈ (applyOps t (vs.map opIntroV)).bag ∧
      e.2 ∈ (applyOps t (vs.map opIntroV)).bag ∧ e.1 ≠ e.2 ∧
      ¬ (applyOps t (vs.map opIntroV)).processedGraph.Adj e.1 e.2 := by
    intro e he
    obtain ⟨h1, h2, hne, htouch⟩ := hes_props e he
    rw [hbag1, hpg1]
    refine ⟨h1, h2, hne, fun hadj => ?_⟩
    obtain ⟨ha, hb, _⟩ := ht.adj_mem_subtreeVerts hadj
    rcases htouch with hm | hm
    · exact Finset.disjoint_left.mp hvs_disj (List.mem_toFinset.mpr hm) ha
    · exact Finset.disjoint_left.mp hvs_disj (List.mem_toFinset.mpr hm) hb
  obtain ⟨hv2, hbag2, hsub2, hpg2, hmax2⟩ := applyOps_introEdges es _ hv1 hes_nd hes1
  have hsub_bag2 : vs.toFinset ⊆ (applyOps (applyOps t (vs.map opIntroV))
      (es.map fun e => opIntroE e.1 e.2)).bag := by
    rw [hbag2, hbag1]; exact Finset.subset_union_right
  obtain ⟨hv3, hbag3, hsub3, hpg3, hmax3⟩ := applyOps_forgetVerts vs _ hv2 hvs_nd hsub_bag2
  refine ⟨hv3, ?_, ?_, ?_, ?_⟩
  · rw [hbag3, hbag2, hbag1]
    have hdisj_bag : Disjoint t.bag vs.toFinset :=
      hvs_disj.symm.mono_left t.bag_subset_subtreeVerts
    exact Finset.union_sdiff_cancel_right hdisj_bag
  · rw [hsub3, hsub2, hsub1]
  · intro a b; rw [hpg3, hpg2, hpg1]
  · rw [hmax3, hmax2]; exact hmax1

theorem applyOps_cliques (cs : List (List ℕ × List (ℕ × ℕ))) (M : ℕ) :
    ∀ t : EdgeNiceTree ℕ, t.Valid →
      (∀ c ∈ cs, c.1.Nodup ∧ c.1.length ≤ M ∧ c.2.Nodup ∧
        Disjoint c.1.toFinset t.subtreeVerts ∧
        ∀ e ∈ c.2, e.1 ∈ t.bag ∪ c.1.toFinset ∧ e.2 ∈ t.bag ∪ c.1.toFinset ∧
          e.1 ≠ e.2 ∧ (e.1 ∈ c.1 ∨ e.2 ∈ c.1)) →
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.1.toFinset c₂.1.toFinset) →
      let t' := applyOps t (cs.flatMap fun c => cliqueOps c.1 c.2)
      t'.Valid ∧
      t'.bag = t.bag ∧
      t'.subtreeVerts = t.subtreeVerts ∪ (cs.flatMap Prod.fst).toFinset ∧
      (∀ a b, t'.processedGraph.Adj a b ↔
        t.processedGraph.Adj a b ∨ (a, b) ∈ cs.flatMap Prod.snd) ∧
      t'.maxBagCard ≤ max t.maxBagCard (t.bag.card + M) := by
  induction cs with
  | nil =>
    intro t ht _ _
    exact ⟨ht, rfl, by simp [applyOps], fun _ _ => by simp [applyOps], le_max_left _ _⟩
  | cons c cs ih =>
    intro t ht hall hpw
    obtain ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hnd1, hlen1, hnd2, hdisj1, hes1⟩ := hall c (List.mem_cons_self ..)
    obtain ⟨hv1, hbag1, hsub1, hpg1, hmax1⟩ := applyOps_clique ht hnd1 hdisj1 hnd2 hes1
    have hall_tl : ∀ c' ∈ cs, c'.1.Nodup ∧ c'.1.length ≤ M ∧ c'.2.Nodup ∧
        Disjoint c'.1.toFinset (applyOps t (cliqueOps c.1 c.2)).subtreeVerts ∧
        ∀ e ∈ c'.2, e.1 ∈ (applyOps t (cliqueOps c.1 c.2)).bag ∪ c'.1.toFinset ∧
          e.2 ∈ (applyOps t (cliqueOps c.1 c.2)).bag ∪ c'.1.toFinset ∧
          e.1 ≠ e.2 ∧ (e.1 ∈ c'.1 ∨ e.2 ∈ c'.1) := by
      intro c' hc'
      obtain ⟨a1, a2, a3, a4, a5⟩ := hall c' (List.mem_cons_of_mem _ hc')
      refine ⟨a1, a2, a3, ?_, ?_⟩
      · rw [hsub1]; exact Finset.disjoint_union_right.mpr ⟨a4, (hpw_hd c' hc').symm⟩
      · rw [hbag1]; exact a5
    obtain ⟨hv2, hbag2, hsub2, hpg2, hmax2⟩ := ih _ hv1 hall_tl hpw_tl
    rw [List.flatMap_cons, applyOps_append]
    refine ⟨hv2, hbag2.trans hbag1, ?_, fun a b => ?_, ?_⟩
    · rw [hsub2, hsub1, List.flatMap_cons, List.toFinset_append, Finset.union_assoc]
    · rw [hpg2, hpg1, List.flatMap_cons, List.mem_append]; tauto
    · rw [hbag1] at hmax2
      omega

end OpScripts

/-! ### Stateless flat triangle generator and polynomial-time certificate -/

section FlatGenerator

/-- Last lock-boundary offset assigned to vertex `w` by `ops` (`0` if `w` never appeared). -/
@[expose] def lastLockOffset (ops : List WipsOp) (w : ℕ) : ℕ :=
  (ops.zipIdx.reverse.flatMap fun p =>
    if p.1.2.1 == w then
      [if p.1.1 == 0 then 3 + 16 * p.2 + 1 else 3 + 16 * p.2]
    else []).headD 0

/-- Last fuse-boundary offset assigned to vertex `w` by `ops` (`0` if `w` never appeared). -/
@[expose] def lastFuseOffset (ops : List WipsOp) (w : ℕ) : ℕ :=
  (ops.zipIdx.reverse.flatMap fun p =>
    if p.1.1 == 0 then
      if p.1.2.1 == w then [3 + 16 * p.2 + 7] else []
    else if p.1.1 == 1 then
      if p.1.2.2 == w then [3 + 16 * p.2 + 12] else []
    else
      if p.1.2.1 == w then [3 + 16 * p.2] else []).headD 0

/-- Three-element vertex list representing one triangle. -/
@[expose] def mkTri3 (a b c : ℕ) : List ℕ := [a, b, c]

/-- Flat 3-triangle cap over `apex` and `mkCircle3 a`. -/
@[expose] def capTrisList (apex a : ℕ) : List (List ℕ) :=
  [mkTri3 apex a (a + 1), mkTri3 apex (a + 1) (a + 2), mkTri3 apex (a + 2) a]

/-- Flat 6-triangle cylinder prism between `mkCircle3 a` and `mkCircle3 b`. -/
@[expose] def prismTrisList (a b : ℕ) : List (List ℕ) :=
  [mkTri3 a (a + 1) (b + 1), mkTri3 a b (b + 1),
   mkTri3 (a + 1) (a + 2) (b + 2), mkTri3 (a + 1) (b + 1) (b + 2),
   mkTri3 (a + 2) a b, mkTri3 (a + 2) (b + 2) b]

/-- Flat 22-triangle genus-1 handle on circles `mkCircle3 a`, `b`, `p`, `q`. -/
@[expose] def handleTrisList (a b p q : ℕ) : List (List ℕ) :=
  [mkTri3 a (a + 1) p, mkTri3 a (a + 2) q, mkTri3 a p (p + 2),
   mkTri3 a (p + 2) (q + 1), mkTri3 a q (q + 1),
   mkTri3 (a + 1) (a + 2) (q + 2), mkTri3 (a + 1) p (p + 1),
   mkTri3 (a + 1) (p + 1) (q + 1), mkTri3 (a + 1) (q + 1) (q + 2),
   mkTri3 (a + 2) q (q + 2),
   mkTri3 b (b + 1) p, mkTri3 b (b + 2) (q + 1), mkTri3 b p (p + 2),
   mkTri3 b (p + 2) (q + 2), mkTri3 b (q + 1) (q + 2),
   mkTri3 (b + 1) (b + 2) q, mkTri3 (b + 1) p (p + 1),
   mkTri3 (b + 1) (p + 1) (q + 2), mkTri3 (b + 1) q (q + 2),
   mkTri3 (b + 2) q (q + 1),
   mkTri3 (p + 1) (p + 2) (q + 1), mkTri3 (p + 1) (p + 2) (q + 2)]

/-- Triangles emitted at indexed operation `p = (op, i)` of script `ops`. -/
@[expose] def wipsStepTris (ops : List WipsOp) (p : WipsOp × ℕ) : List (List ℕ) :=
  let op := p.1
  let i := p.2
  let m := 3 + 16 * i
  let pref := ops.take i
  if op.1 == 0 then
    capTrisList m (m + 1) ++ prismTrisList (m + 4) (m + 7)
  else if op.1 == 1 then
    let lOld := lastLockOffset pref op.2.1
    let fOld := lastFuseOffset pref op.2.2
    handleTrisList lOld m (m + 3) (m + 6) ++
      prismTrisList (m + 3) (m + 9) ++
      prismTrisList fOld (m + 9) ++
      prismTrisList (m + 9) (m + 12)
  else
    let lOld := lastLockOffset pref op.2.1
    let fOld := lastFuseOffset pref op.2.1
    prismTrisList lOld m ++ prismTrisList fOld m

/-- Flat encoded triangle list of the join-free WiPS complex for `ops`. -/
@[expose] def wipsFlatTris (ops : List WipsOp) : List (List ℕ) :=
  ops.zipIdx.flatMap (wipsStepTris ops)

@[local fun_prop]
private theorem computableInPolyTime_mkTri3 {γ : Type} {encIn : γ ↪ List Bool}
    {a b c : γ → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => mkTri3 (a x) (b x) (c x)) encIn (encList encNat) := by
  unfold mkTri3
  exact (cons encNat).comp ((unary_to_binary.comp ha).prod
    ((cons encNat).comp ((unary_to_binary.comp hb).prod
      ((cons encNat).comp ((unary_to_binary.comp hc).prod (const []))))))

@[local fun_prop]
private theorem computableInPolyTime_capTrisList {γ : Type} {encIn : γ ↪ List Bool}
    {apex a : γ → ℕ} (h1 : ComputableInPolyTime apex encIn encUnary)
    (h2 : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => capTrisList (apex x) (a x)) encIn (encList (encList encNat))
      := by
  unfold capTrisList
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_prismTrisList {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℕ} (h1 : ComputableInPolyTime a encIn encUnary)
    (h2 : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => prismTrisList (a x) (b x)) encIn (encList (encList encNat)) := by
  unfold prismTrisList
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_handleTrisList {γ : Type} {encIn : γ ↪ List Bool}
    {a b p q : γ → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => handleTrisList (a x) (b x) (p x) (q x))
      encIn (encList (encList encNat)) := by
  unfold handleTrisList
  fun_prop

private theorem computableInPolyTime_lastLockOffset :
    ComputableInPolyTime (fun q : List WipsOp × ℕ => lastLockOffset q.1 q.2)
      (encPair (encList encWipsOp) encUnary) encUnary := by
  unfold lastLockOffset encWipsOp
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_lastLockOffset_comp {γ : Type} {encIn : γ ↪ List Bool}
    {ops : γ → List WipsOp} {w : γ → ℕ}
    (hops : ComputableInPolyTime ops encIn (encList encWipsOp))
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => lastLockOffset (ops x) (w x)) encIn encUnary :=
  computableInPolyTime_lastLockOffset.comp (hops.prod hw)

private theorem computableInPolyTime_lastFuseOffset :
    ComputableInPolyTime (fun q : List WipsOp × ℕ => lastFuseOffset q.1 q.2)
      (encPair (encList encWipsOp) encUnary) encUnary := by
  unfold lastFuseOffset encWipsOp
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_lastFuseOffset_comp {γ : Type} {encIn : γ ↪ List Bool}
    {ops : γ → List WipsOp} {w : γ → ℕ}
    (hops : ComputableInPolyTime ops encIn (encList encWipsOp))
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => lastFuseOffset (ops x) (w x)) encIn encUnary :=
  computableInPolyTime_lastFuseOffset.comp (hops.prod hw)

private theorem computableInPolyTime_wipsStepTris :
    ComputableInPolyTime (fun q : List WipsOp × (WipsOp × ℕ) => wipsStepTris q.1 q.2)
      (encPair (encList encWipsOp) (encPair encWipsOp encUnary)) (encList (encList encNat)) := by
  unfold wipsStepTris
  let encQ := encPair (encList encWipsOp) (encPair encWipsOp encUnary)
  have hcond0 : ComputableInPolyTime (fun q : List WipsOp × (WipsOp × ℕ) => q.2.1.1 == 0)
      encQ encBool := by
    dsimp only [encQ, encWipsOp]; fun_prop
  have hcond1 : ComputableInPolyTime (fun q : List WipsOp × (WipsOp × ℕ) => q.2.1.1 == 1)
      encQ encBool := by
    dsimp only [encQ, encWipsOp]; fun_prop
  have hm : ComputableInPolyTime (fun q : List WipsOp × (WipsOp × ℕ) => 3 + 16 * q.2.2)
      encQ encUnary := by
    dsimp only [encQ, encWipsOp]; fun_prop
  have hpref : ComputableInPolyTime (fun q : List WipsOp × (WipsOp × ℕ) => q.1.take q.2.2)
      encQ (encList encWipsOp) := by
    dsimp only [encQ]; fun_prop
  have hu : ComputableInPolyTime (fun q : List WipsOp × (WipsOp × ℕ) => q.2.1.2.1)
      encQ encUnary := by
    dsimp only [encQ, encWipsOp]; fun_prop
  have hv : ComputableInPolyTime (fun q : List WipsOp × (WipsOp × ℕ) => q.2.1.2.2)
      encQ encUnary := by
    dsimp only [encQ, encWipsOp]; fun_prop
  have hlOld : ComputableInPolyTime
      (fun q : List WipsOp × (WipsOp × ℕ) => lastLockOffset (q.1.take q.2.2) q.2.1.2.1)
      encQ encUnary :=
    computableInPolyTime_lastLockOffset_comp hpref hu
  have hfOld2 : ComputableInPolyTime
      (fun q : List WipsOp × (WipsOp × ℕ) => lastFuseOffset (q.1.take q.2.2) q.2.1.2.2)
      encQ encUnary :=
    computableInPolyTime_lastFuseOffset_comp hpref hv
  have hfOld1 : ComputableInPolyTime
      (fun q : List WipsOp × (WipsOp × ℕ) => lastFuseOffset (q.1.take q.2.2) q.2.1.2.1)
      encQ encUnary :=
    computableInPolyTime_lastFuseOffset_comp hpref hu
  have hb0 : ComputableInPolyTime
      (fun q : List WipsOp × (WipsOp × ℕ) =>
        capTrisList (3 + 16 * q.2.2) (3 + 16 * q.2.2 + 1) ++
        prismTrisList (3 + 16 * q.2.2 + 4) (3 + 16 * q.2.2 + 7))
      encQ (encList (encList encNat)) :=
    listAppend'
      (computableInPolyTime_capTrisList hm (by fun_prop))
      (computableInPolyTime_prismTrisList (by fun_prop) (by fun_prop))
  have hb1 : ComputableInPolyTime
      (fun q : List WipsOp × (WipsOp × ℕ) =>
        handleTrisList (lastLockOffset (q.1.take q.2.2) q.2.1.2.1) (3 + 16 * q.2.2)
          (3 + 16 * q.2.2 + 3) (3 + 16 * q.2.2 + 6) ++
        prismTrisList (3 + 16 * q.2.2 + 3) (3 + 16 * q.2.2 + 9) ++
        prismTrisList (lastFuseOffset (q.1.take q.2.2) q.2.1.2.2) (3 + 16 * q.2.2 + 9) ++
        prismTrisList (3 + 16 * q.2.2 + 9) (3 + 16 * q.2.2 + 12))
      encQ (encList (encList encNat)) :=
    listAppend'
      (listAppend'
        (listAppend'
          (computableInPolyTime_handleTrisList hlOld hm (by fun_prop) (by fun_prop))
          (computableInPolyTime_prismTrisList (by fun_prop) (by fun_prop)))
        (computableInPolyTime_prismTrisList hfOld2 (by fun_prop)))
      (computableInPolyTime_prismTrisList (by fun_prop) (by fun_prop))
  have hb2 : ComputableInPolyTime
      (fun q : List WipsOp × (WipsOp × ℕ) =>
        prismTrisList (lastLockOffset (q.1.take q.2.2) q.2.1.2.1) (3 + 16 * q.2.2) ++
        prismTrisList (lastFuseOffset (q.1.take q.2.2) q.2.1.2.1) (3 + 16 * q.2.2))
      encQ (encList (encList encNat)) :=
    listAppend'
      (computableInPolyTime_prismTrisList hlOld hm)
      (computableInPolyTime_prismTrisList hfOld1 hm)
  exact ite' hcond0 hb0 (ite' hcond1 hb1 hb2)

/-- Multi-tape polynomial-time certificate for `opIntroV`. -/
theorem computableInPolyTime_opIntroV :
    ComputableInPolyTime opIntroV encUnary encWipsOp := by
  unfold opIntroV encWipsOp
  fun_prop

/-- Multi-tape polynomial-time certificate for `opForgetV`. -/
theorem computableInPolyTime_opForgetV :
    ComputableInPolyTime opForgetV encUnary encWipsOp := by
  unfold opForgetV encWipsOp
  fun_prop

/-- Multi-tape polynomial-time certificate for `opIntroE`. -/
theorem computableInPolyTime_opIntroE :
    ComputableInPolyTime (fun e : ℕ × ℕ => opIntroE e.1 e.2)
      (encPair encUnary encUnary) encWipsOp := by
  unfold opIntroE encWipsOp
  fun_prop

/-- Multi-tape polynomial-time certificate for `cliqueOps`. -/
theorem computableInPolyTime_cliqueOps :
    ComputableInPolyTime (fun c : List ℕ × List (ℕ × ℕ) => cliqueOps c.1 c.2)
      (encPair (encList encUnary) (encList (encPair encUnary encUnary))) (encList encWipsOp) := by
  unfold cliqueOps opIntroV opIntroE opForgetV encWipsOp
  fun_prop

/-- Multi-tape Turing-machine polynomial-time certificate for `wipsFlatTris`. -/
theorem computableInPolyTime_wipsFlatTris :
    ComputableInPolyTime wipsFlatTris (encList encWipsOp) (encList (encList encNat)) := by
  unfold wipsFlatTris
  exact flatMapWith computableInPolyTime_wipsStepTris (by fun_prop) (by fun_prop)

end FlatGenerator

/-! ### Exact equality between `wipsFlatTris` and `wipsComplex (opsToTree ops) 0` -/

section FlatEquality

private theorem lastLockOffset_append_singleton (ops : List WipsOp) (op : WipsOp) (w : ℕ) :
    lastLockOffset (ops ++ [op]) w =
      if op.2.1 = w then (if op.1 = 0 then 3 + 16 * ops.length + 1 else 3 + 16 * ops.length)
      else lastLockOffset ops w := by
  unfold lastLockOffset
  rw [List.zipIdx_append, List.zipIdx_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.flatMap_cons]
  by_cases h1 : op.2.1 = w
  · simp [h1]
  · simp [h1]

private theorem lastFuseOffset_append_singleton (ops : List WipsOp) (op : WipsOp) (w : ℕ) :
    lastFuseOffset (ops ++ [op]) w =
      if op.1 = 0 then (if op.2.1 = w then 3 + 16 * ops.length + 7 else lastFuseOffset ops w)
      else if op.1 = 1 then (if op.2.2 = w then 3 + 16 * ops.length + 12 else lastFuseOffset ops w)
      else if op.2.1 = w then 3 + 16 * ops.length else lastFuseOffset ops w := by
  unfold lastFuseOffset
  rw [List.zipIdx_append, List.zipIdx_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.flatMap_cons]
  by_cases h0 : op.1 = 0
  · by_cases hw : op.2.1 = w <;> simp [h0, hw]
  · by_cases h1 : op.1 = 1
    · by_cases hw : op.2.2 = w <;> simp [h1, hw]
    · by_cases hw : op.2.1 = w <;> simp [h0, h1, hw]

theorem wipsBuild_opsToTree_top_and_bdry (ops : List WipsOp) :
    let S := wipsBuild (opsToTree ops) 0
    S.top = 3 + 16 * ops.length ∧
    (∀ w, S.lockBdry w = mkCircle3 (lastLockOffset ops w)) ∧
    (∀ w, S.fuseBdry w = mkCircle3 (lastFuseOffset ops w)) := by
  induction ops using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | append_singleton ops op ih =>
    obtain ⟨htop, hL, hF⟩ := ih
    dsimp only
    rw [opsToTree_append_singleton, List.length_append, List.length_singleton]
    dsimp only [applyOp]
    by_cases h0 : op.1 = 0
    · simp only [h0, ↓reduceIte, wipsBuild_introduceVertex, stepIntroVert_top,
        stepIntroVert_lockBdry, stepIntroVert_fuseBdry]
      refine ⟨by omega, fun w => ?_, fun w => ?_⟩
      · rw [lastLockOffset_append_singleton]
        by_cases hw : w = op.2.1
        · subst hw; simp [h0, htop]
        · have hw' : op.2.1 ≠ w := Ne.symm hw
          simp [hw, hw', hL w]
      · rw [lastFuseOffset_append_singleton]
        by_cases hw : w = op.2.1
        · subst hw; simp [h0, htop]
        · have hw' : op.2.1 ≠ w := Ne.symm hw
          simp [h0, hw, hw', hF w]
    · by_cases h1 : op.1 = 1
      · simp only [h0, ↓reduceIte]
        simp only [h1, ↓reduceIte, wipsBuild_introduceEdge, stepIntroEdge_top,
          stepIntroEdge_lockBdry, stepIntroEdge_fuseBdry]
        refine ⟨by omega, fun w => ?_, fun w => ?_⟩
        · rw [lastLockOffset_append_singleton]
          by_cases hw : w = op.2.1
          · subst hw; simp [h0, htop]
          · have hw' : op.2.1 ≠ w := Ne.symm hw
            simp [hw, hw', hL w]
        · rw [lastFuseOffset_append_singleton]
          by_cases hw : w = op.2.2
          · subst hw; simp [h1, htop]
          · have hw' : op.2.2 ≠ w := Ne.symm hw
            simp [h1, hw, hw', hF w]
      · simp only [h0, ↓reduceIte]
        simp only [h1, ↓reduceIte, wipsBuild_forgetVertex, stepForgetVert_top,
          stepForgetVert_lockBdry, stepForgetVert_fuseBdry]
        refine ⟨by omega, fun w => ?_, fun w => ?_⟩
        · rw [lastLockOffset_append_singleton]
          by_cases hw : w = op.2.1
          · subst hw; simp [h0, htop]
          · have hw' : op.2.1 ≠ w := Ne.symm hw
            simp [hw, hw', hL w]
        · rw [lastFuseOffset_append_singleton]
          by_cases hw : w = op.2.1
          · subst hw; simp [h0, h1, htop]
          · have hw' : op.2.1 ≠ w := Ne.symm hw
            simp [h0, h1, hw, hw', hF w]

private theorem wipsFlatTris_append_singleton (ops : List WipsOp) (op : WipsOp) :
    wipsFlatTris (ops ++ [op]) =
      wipsFlatTris ops ++ wipsStepTris (ops ++ [op]) (op, ops.length) := by
  unfold wipsFlatTris
  rw [List.zipIdx_append, List.zipIdx_singleton, Nat.zero_add,
    List.flatMap_append, List.flatMap_singleton]
  congr 1
  refine List.flatMap_congr fun p hp => ?_
  have hlt : p.2 < ops.length := by
    have := List.mem_zipIdx hp
    omega
  simp only [wipsStepTris, List.take_append_of_le_length hlt.le]

private theorem capTrisList_toFinset (apex a : ℕ) (hapex : apex ∉ (mkCircle3 a).verts) :
    ((capTrisList apex a).map List.toFinset).toFinset = capTriangles apex (mkCircle3 a) hapex := by
  rw [capTriangles_eq]
  simp [capTrisList, mkTri3]

private theorem prismTrisList_toFinset (a b : ℕ)
    (hdisj : Disjoint (mkCircle3 a).verts (mkCircle3 b).verts) :
    ((prismTrisList a b).map List.toFinset).toFinset =
      prismTriangles (mkCircle3 a) (mkCircle3 b) hdisj := by
  rw [prismTriangles_eq]
  simp [prismTrisList, mkTri3]

private theorem handleTrisList_toFinset (a b p q : ℕ)
    (hAB : Disjoint (mkCircle3 a).verts (mkCircle3 b).verts)
    (hAP : Disjoint (mkCircle3 a).verts (mkCircle3 p).verts)
    (hAM : Disjoint (mkCircle3 a).verts (mkCircle3 q).verts)
    (hBP : Disjoint (mkCircle3 b).verts (mkCircle3 p).verts)
    (hBM : Disjoint (mkCircle3 b).verts (mkCircle3 q).verts)
    (hPM : Disjoint (mkCircle3 p).verts (mkCircle3 q).verts) :
    ((handleTrisList a b p q).map List.toFinset).toFinset =
      handleTriangles (mkCircle3 a) (mkCircle3 b) (mkCircle3 p) (mkCircle3 q)
        hAB hAP hAM hBP hBM hPM := by
  rw [handleTriangles_eq]
  simp [handleTrisList, mkTri3]

theorem wipsFlatTris_toFinset_eq (ops : List WipsOp) (hval : (opsToTree ops).Valid) :
    ((wipsFlatTris ops).map List.toFinset).toFinset =
      (wipsBuild (opsToTree ops) 0).allTris (opsToTree ops).subtreeVerts := by
  induction ops using List.reverseRecOn with
  | nil => simp [wipsFlatTris, opsToTree, applyOps, WipsState.allTris_eq_biUnion]
  | append_singleton ops op ih =>
    have ht_eq := opsToTree_append_singleton ops op
    obtain ⟨htop, hL, hF⟩ := wipsBuild_opsToTree_top_and_bdry ops
    set t := opsToTree ops
    set S := wipsBuild t 0
    have hS : wipsBuild t 0 = S := rfl
    have hflat := wipsFlatTris_append_singleton ops op
    rw [hflat, List.map_append, List.toFinset_append, ht_eq]
    rw [ht_eq] at hval
    dsimp only [applyOp] at hval ⊢
    by_cases h0 : op.1 = 0
    · simp only [h0, ↓reduceIte] at hval ⊢
      obtain ⟨hv_not, ht_val⟩ := hval
      rw [ih ht_val]
      have hstep_tris : ((wipsStepTris (ops ++ [op]) (op, ops.length)).map List.toFinset).toFinset =
          (wipsBuild (.introduceVertex op.2.1 t) 0).vertexTris op.2.1 := by
        dsimp only [wipsStepTris]
        simp only [h0, beq_self_eq_true, ↓reduceIte, List.map_append, List.toFinset_append,
          wipsBuild_introduceVertex, WipsState.vertexTris_eq, stepIntroVert_lockTri,
          stepIntroVert_fuseTri, hS]
        rw [← htop]
        rw [capTrisList_toFinset, prismTrisList_toFinset]
      rw [hstep_tris]
      ext τ
      simp only [WipsState.allTris_eq_biUnion, EdgeNiceTree.subtreeVerts_introduceVertex,
        Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro (⟨w, hw, hτw⟩ | hτv)
        · have hwv : w ≠ op.2.1 := fun h => hv_not (h ▸ hw)
          exact ⟨w, Or.inr hw, by simpa [WipsState.vertexTris_eq, hS, hwv] using hτw⟩
        · exact ⟨op.2.1, Or.inl rfl, hτv⟩
      · rintro ⟨w, rfl | hw, hτw⟩
        · exact Or.inr hτw
        · have hwv : w ≠ op.2.1 := fun h => hv_not (h ▸ hw)
          exact Or.inl ⟨w, hw, by simpa [WipsState.vertexTris_eq, hS, hwv] using hτw⟩
    · by_cases h1 : op.1 = 1
      · simp only [h0, ↓reduceIte] at hval ⊢
        simp only [h1, ↓reduceIte] at hval ⊢
        obtain ⟨hu_bag, hv_bag, hne_uv, _, ht_val⟩ := hval
        have hu_sub : op.2.1 ∈ t.subtreeVerts := t.bag_subset_subtreeVerts hu_bag
        have hv_sub : op.2.2 ∈ t.subtreeVerts := t.bag_subset_subtreeVerts hv_bag
        rw [ih ht_val]
        have hpref : (ops ++ [op]).take ops.length = ops := List.take_left
        have hstep_tris :
            ((wipsStepTris (ops ++ [op]) (op, ops.length)).map List.toFinset).toFinset =
              let m := S.top
              let H := handleTriangles (S.lockBdry op.2.1) (mkCircle3 m) (mkCircle3 (m + 3))
                (mkCircle3 (m + 6))
                (disjoint_lt_mkCircle3 (fun z hz => (S.lockBdry_bounds _ z hz).2) (by omega))
                (disjoint_lt_mkCircle3 (fun z hz => (S.lockBdry_bounds _ z hz).2) (by omega))
                (disjoint_lt_mkCircle3 (fun z hz => (S.lockBdry_bounds _ z hz).2) (by omega))
                (disjoint_mkCircle3_of_add (by omega)) (disjoint_mkCircle3_of_add (by omega))
                (disjoint_mkCircle3_of_add (by omega))
              let C_PJ := prismTriangles (mkCircle3 (m + 3)) (mkCircle3 (m + 9))
                (disjoint_mkCircle3_of_add (by omega))
              let C_FJ := prismTriangles (S.fuseBdry op.2.2) (mkCircle3 (m + 9))
                (disjoint_lt_mkCircle3 (fun z hz => (S.fuseBdry_bounds _ z hz).2) (by omega))
              let C_JN := prismTriangles (mkCircle3 (m + 9)) (mkCircle3 (m + 12))
                (disjoint_mkCircle3_of_add (by omega))
              H ∪ C_PJ ∪ C_FJ ∪ C_JN := by
          dsimp only [wipsStepTris]
          have h0b : (op.1 == 0) = false := beq_false_of_ne h0
          have h1b : (op.1 == 1) = true := beq_iff_eq.mpr h1
          simp only [h0b, h1b, Bool.false_eq_true, ↓reduceIte, hpref, List.map_append,
            List.toFinset_append]
          generalize_proofs p1 p2 p3 p4 p5 p6 p7 p8 p9
          have hLu : S.lockBdry op.2.1 = mkCircle3 (lastLockOffset ops op.2.1) := hL op.2.1
          have hFv : S.fuseBdry op.2.2 = mkCircle3 (lastFuseOffset ops op.2.2) := hF op.2.2
          have hH : ((handleTrisList (lastLockOffset ops op.2.1) (3 + 16 * ops.length)
              (3 + 16 * ops.length + 3) (3 + 16 * ops.length + 6)).map List.toFinset).toFinset =
              handleTriangles (S.lockBdry op.2.1) (mkCircle3 S.top) (mkCircle3 (S.top + 3))
                (mkCircle3 (S.top + 6)) p1 p2 p3 p4 p5 p6 := by
            rw [← htop]
            revert p1 p2 p3 p4 p5 p6
            rw [hLu]
            intro p1 p2 p3 p4 p5 p6
            exact handleTrisList_toFinset _ _ _ _ p1 p2 p3 p4 p5 p6
          have hPJ : ((prismTrisList (3 + 16 * ops.length + 3)
              (3 + 16 * ops.length + 9)).map List.toFinset).toFinset =
              prismTriangles (mkCircle3 (S.top + 3)) (mkCircle3 (S.top + 9)) p7 := by
            rw [← htop]
            exact prismTrisList_toFinset _ _ p7
          have hFJ : ((prismTrisList (lastFuseOffset ops op.2.2)
              (3 + 16 * ops.length + 9)).map List.toFinset).toFinset =
              prismTriangles (S.fuseBdry op.2.2) (mkCircle3 (S.top + 9)) p8 := by
            rw [← htop]
            revert p8; rw [hFv]; intro p8
            exact prismTrisList_toFinset _ _ p8
          have hJN : ((prismTrisList (3 + 16 * ops.length + 9)
              (3 + 16 * ops.length + 12)).map List.toFinset).toFinset =
              prismTriangles (mkCircle3 (S.top + 9)) (mkCircle3 (S.top + 12)) p9 := by
            rw [← htop]
            exact prismTrisList_toFinset _ _ p9
          rw [hH, hPJ, hFJ, hJN]
        rw [hstep_tris]
        ext τ
        simp only [WipsState.allTris_eq_biUnion, EdgeNiceTree.subtreeVerts_introduceEdge,
          Finset.mem_union, Finset.mem_biUnion, wipsBuild_introduceEdge, WipsState.vertexTris_eq,
          stepIntroEdge_lockTri, stepIntroEdge_fuseTri, hS]
        constructor
        · rintro (⟨w, hw, hτw⟩ | (((hH | hPJ) | hFJ) | hJN))
          · refine ⟨w, hw, ?_⟩
            by_cases hwu : w = op.2.1
            · subst hwu; rcases hτw with h | h <;> simp [hne_uv, h]
            · by_cases hwv : w = op.2.2
              · subst hwv; rcases hτw with h | h <;> simp [hwu, h]
              · rcases hτw with h | h <;> simp [hwu, hwv, h]
          · exact ⟨op.2.1, hu_sub, by simp [hne_uv, hH]⟩
          · exact ⟨op.2.2, hv_sub, by simp [hne_uv.symm, hPJ]⟩
          · exact ⟨op.2.2, hv_sub, by simp [hne_uv.symm, hFJ]⟩
          · exact ⟨op.2.2, hv_sub, by simp [hne_uv.symm, hJN]⟩
        · rintro ⟨w, hw, hτw⟩
          by_cases hwu : w = op.2.1
          · subst hwu; simp only [↓reduceIte, hne_uv, Finset.mem_union] at hτw
            rcases hτw with (hL' | hH) | hF'
            · exact Or.inl ⟨op.2.1, hw, Or.inl hL'⟩
            · exact Or.inr (Or.inl (Or.inl (Or.inl hH)))
            · exact Or.inl ⟨op.2.1, hw, Or.inr hF'⟩
          · by_cases hwv : w = op.2.2
            · subst hwv; simp only [↓reduceIte, hwu, Finset.mem_union] at hτw
              rcases hτw with hL' | (((hF' | hPJ) | hFJ) | hJN)
              · exact Or.inl ⟨op.2.2, hw, Or.inl hL'⟩
              · exact Or.inl ⟨op.2.2, hw, Or.inr hF'⟩
              · exact Or.inr (Or.inl (Or.inl (Or.inr hPJ)))
              · exact Or.inr (Or.inl (Or.inr hFJ))
              · exact Or.inr (Or.inr hJN)
            · simp only [hwu, hwv, ↓reduceIte] at hτw
              exact Or.inl ⟨w, hw, hτw⟩
      · simp only [h0, ↓reduceIte] at hval ⊢
        simp only [h1, ↓reduceIte] at hval ⊢
        obtain ⟨hu_bag, ht_val⟩ := hval
        have hu_sub : op.2.1 ∈ t.subtreeVerts := t.bag_subset_subtreeVerts hu_bag
        rw [ih ht_val]
        have hpref : (ops ++ [op]).take ops.length = ops := List.take_left
        have hstep_tris :
            ((wipsStepTris (ops ++ [op]) (op, ops.length)).map List.toFinset).toFinset =
              prismTriangles (S.lockBdry op.2.1) (mkCircle3 S.top)
                (disjoint_lt_mkCircle3 (fun z hz => (S.lockBdry_bounds _ z hz).2) le_rfl) ∪
              prismTriangles (S.fuseBdry op.2.1) (mkCircle3 S.top)
                (disjoint_lt_mkCircle3 (fun z hz => (S.fuseBdry_bounds _ z hz).2) le_rfl) := by
          dsimp only [wipsStepTris]
          have h0b : (op.1 == 0) = false := beq_false_of_ne h0
          have h1b : (op.1 == 1) = false := beq_false_of_ne h1
          simp only [h0b, h1b, Bool.false_eq_true, ↓reduceIte, hpref, List.map_append,
            List.toFinset_append]
          generalize_proofs p1 p2
          have hLu : S.lockBdry op.2.1 = mkCircle3 (lastLockOffset ops op.2.1) := hL op.2.1
          have hFu : S.fuseBdry op.2.1 = mkCircle3 (lastFuseOffset ops op.2.1) := hF op.2.1
          have hLB : ((prismTrisList (lastLockOffset ops op.2.1)
              (3 + 16 * ops.length)).map List.toFinset).toFinset =
              prismTriangles (S.lockBdry op.2.1) (mkCircle3 S.top) p1 := by
            rw [← htop]; revert p1; rw [hLu]; intro p1
            exact prismTrisList_toFinset _ _ p1
          have hFB : ((prismTrisList (lastFuseOffset ops op.2.1)
              (3 + 16 * ops.length)).map List.toFinset).toFinset =
              prismTriangles (S.fuseBdry op.2.1) (mkCircle3 S.top) p2 := by
            rw [← htop]; revert p2; rw [hFu]; intro p2
            exact prismTrisList_toFinset _ _ p2
          rw [hLB, hFB]
        rw [hstep_tris]
        ext τ
        simp only [WipsState.allTris_eq_biUnion, EdgeNiceTree.subtreeVerts_forgetVertex,
          Finset.mem_union, Finset.mem_biUnion, wipsBuild_forgetVertex, WipsState.vertexTris_eq,
          stepForgetVert_lockTri, stepForgetVert_fuseTri, hS]
        constructor
        · rintro (⟨w, hw, hτw⟩ | (hLB | hFB))
          · refine ⟨w, hw, ?_⟩
            by_cases hwu : w = op.2.1
            · subst hwu; rcases hτw with h | h <;> simp [h]
            · rcases hτw with h | h <;> simp [hwu, h]
          · exact ⟨op.2.1, hu_sub, by simp [hLB]⟩
          · exact ⟨op.2.1, hu_sub, by simp [hFB]⟩
        · rintro ⟨w, hw, hτw⟩
          by_cases hwu : w = op.2.1
          · subst hwu; simp only [↓reduceIte, Finset.mem_union] at hτw
            rcases hτw with (hL' | hLB) | (hF' | hFB)
            · exact Or.inl ⟨op.2.1, hw, Or.inl hL'⟩
            · exact Or.inr (Or.inl hLB)
            · exact Or.inl ⟨op.2.1, hw, Or.inr hF'⟩
            · exact Or.inr (Or.inr hFB)
          · simp only [hwu, ↓reduceIte] at hτw
            exact Or.inl ⟨w, hw, hτw⟩

/-- **Exact complex identity**: for any valid join-free operation script `ops`, the encoded
simplicial complex `⟨wipsFlatTris ops⟩` generates the exact same `PreAbstractSimplicialComplex ℕ`
as `wipsComplex (opsToTree ops) 0`. -/
theorem encodedComplex_wipsFlatTris_eq (ops : List WipsOp) (hval : (opsToTree ops).Valid) :
    (EncodedSimplicialComplex.mk (wipsFlatTris ops)).toComplex = wipsComplex (opsToTree ops) 0 := by
  ext σ
  change σ ∈ (EncodedSimplicialComplex.mk (wipsFlatTris ops)).toComplex ↔
    σ ∈ wipsComplex (opsToTree ops) 0
  rw [EncodedSimplicialComplex.mem_toComplex_iff, wipsComplex_eq_triComplex, mem_triComplex,
    ← wipsFlatTris_toFinset_eq ops hval]
  simp

end FlatEquality

end Papers.arxiv_2603_05406
