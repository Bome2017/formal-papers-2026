module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11207.Defs
public import Papers.arxiv_2611_11207.CycleAndEar
public import Papers.arxiv_2611_11207.StructureClass

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open

/-!
# Necessity Direction ($\mathcal{J}_k \subseteq \mathcal{H}_k$): Claims 1–3

This file establishes Claims 1–3 of Section 3 of Li's paper for graphs $G \in \mathcal{J}_k$
($k \ge 3$), characterizing $2$-connected induced subgraphs and nontrivial blocks of order at most
$k$.

## Main declarations

- `Papers.«arxiv-2611.11207».two_le_genKVertexCoverNum_of_forall_erase_exists_connected_ge`:
  lower bound $\tau_k(H) \ge 2$ when every vertex-deleted graph contains a connected induced
  subgraph of order $\ge k$.
- `Papers.«arxiv-2611.11207».two_le_degree_of_isVertexConnected_two`: minimum degree $\ge 2$ for
  finite $2$-vertex-connected graphs.
- `Papers.«arxiv-2611.11207».claim1_ncard_le_or_two_mul_le`: **Claim 1** — any $2$-connected
  induced subgraph $N$ of $G \in \mathcal{J}_k$ satisfies $n(N) \le k$ or $n(N) \ge 2k$.
- `Papers.«arxiv-2611.11207».claim2_ncard_le_of_exists_cycle_lt`: **Claim 2** — any nontrivial
  block $B$ of $G \in \mathcal{J}_k$ containing a cycle of length $< k$ has $n(B) \le k$.
- `Papers.«arxiv-2611.11207».claim3_of_ncard_le`: **Claim 3** — any nontrivial block $B$ of
  $G \in \mathcal{J}_k$ with $n(B) \le k$ satisfies condition (i) or (ii) of $\mathcal{H}_k$.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (lines 272–337,
  Claims 1–3 of $\mathcal{J}_k \subseteq \mathcal{H}_k$), `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph

public section

/-! ### Common lower-bound and connectivity helpers -/

/-- If `H` is connected of order at least `k + 1` and deleting any single vertex `x` leaves a
connected induced subgraph `H[S]` of order at least `k`, then `2 ≤ genKVertexCoverNum H k`. -/
theorem two_le_genKVertexCoverNum_of_forall_erase_exists_connected_ge {W : Type*} [Finite W]
    {H : SimpleGraph W} {k : ℕ} (hk1 : 1 ≤ k) (hkW : k + 1 ≤ Nat.card W) (hconn : H.Connected)
    (herase : ∀ x : W, ∃ S : Set W, x ∉ S ∧ k ≤ S.ncard ∧ (H.induce S).Connected) :
    2 ≤ genKVertexCoverNum H k := by
  obtain ⟨X, hXfin, hXcov, hXcard⟩ := exists_isGenKVertexCover_ncard_eq H k
  rw [← hXcard]
  by_contra hlt
  have hle1 : X.ncard ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · rw [Set.ncard_eq_zero hXfin] at h0
    subst h0
    have hk_le : k ≤ Nat.card W := by omega
    obtain ⟨T, hT⟩ := exists_isKTreeSubgraph_of_connected H hconn hk1 hk_le
    obtain ⟨v, hv, _⟩ := (isGenKVertexCover_def H k ∅).mp hXcov T hT
    exact hv
  · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
    obtain ⟨S, hxS, hSk, hSconn⟩ := herase x
    have hkS : k ≤ Nat.card ↥S := by rw [Nat.card_coe_set_eq]; exact hSk
    obtain ⟨T₀, hT₀⟩ := exists_isKTreeSubgraph_of_connected (H.induce S) hSconn hk1 hkS
    let T := T₀.map (Embedding.induce S).toHom
    have hT : IsKTreeSubgraph H k T := hT₀.map _ Subtype.coe_injective
    obtain ⟨v, hvX, hvT⟩ := (isGenKVertexCover_def H k {x}).mp hXcov T hT
    rw [Set.mem_singleton_iff] at hvX
    subst hvX
    rw [Subgraph.map_verts] at hvT
    obtain ⟨w, _, hw⟩ := hvT
    exact hxS (hw ▸ w.2)

/-- Every vertex in a finite $2$-vertex-connected graph has degree at least `2`. -/
theorem two_le_degree_of_isVertexConnected_two {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsVertexConnected 2) (v : W) : 2 ≤ (H.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite W
  have hcard := hH.add_one_le_natCard (n := 2)
  have : Nontrivial W :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  have hdeg := hH.isEdgeConnected.le_minDegree
  have hdeg' : 2 ≤ H.minDegree := Nat.cast_le.mp hdeg
  have hv := le_trans hdeg' (H.minDegree_le_degree v)
  rw [← H.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset] at hv
  exact hv

private lemma isVertexConnected_two_induce_compl_connected {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.IsVertexConnected 2) (x : W) :
    (H.induce ({x}ᶜ : Set W)).Connected := by
  have hcard := hH.add_one_le_natCard (n := 2)
  have hpre : (H.induce ({x}ᶜ : Set W)).Preconnected := by
    apply (isVertexConnected_iff.mp hH).2
    rw [Set.encard_singleton]
    exact (by decide : (1 : ℕ∞) < 2)
  have hne : ({x}ᶜ : Set W).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have h1 : ({x}ᶜ : Set W).ncard + 1 = Nat.card W := by
      rw [Set.compl_eq_univ_sdiff,
        Set.ncard_sdiff_singleton_add_one (Set.mem_univ x) Set.finite_univ, Set.ncard_univ]
    omega
  exact (connected_iff _).mpr ⟨hpre, hne.to_subtype⟩

private lemma induce_connected_of_forall_reachable {W : Type*} {H : SimpleGraph W}
    {B S : Set W} (hBS : B ⊆ S) (hB_conn : (H.induce B).Connected)
    (hreach : ∀ u (hu : u ∈ S), ∃ b : ↥B, (H.induce S).Reachable ⟨b.1, hBS b.2⟩ ⟨u, hu⟩) :
    (H.induce S).Connected := by
  obtain ⟨b₀, hb₀B⟩ := hB_conn.nonempty
  have hb₀S : b₀ ∈ S := hBS hb₀B
  rw [connected_iff]
  refine ⟨?_, ⟨⟨b₀, hb₀S⟩⟩⟩
  suffices hall : ∀ u : ↥S, (H.induce S).Reachable ⟨b₀, hb₀S⟩ u by
    intro u v
    exact (hall u).symm.trans (hall v)
  intro ⟨u, huS⟩
  obtain ⟨b, hbu⟩ := hreach u huS
  obtain ⟨p⟩ := hB_conn.preconnected ⟨b₀, hb₀B⟩ b
  have h0b : (H.induce S).Reachable ⟨b₀, hb₀S⟩ ⟨b.1, hBS b.2⟩ :=
    ⟨p.map (H.induceHomOfLE hBS).toHom⟩
  exact h0b.trans hbu

private lemma induce_connected_of_subset_compl {W : Type*} {H : SimpleGraph W}
    {B S : Set W} (hBS : B ⊆ S) (hB_conn : (H.induce B).Connected)
    (hadj : ∀ u ∈ S, u ∉ B → ∃ b ∈ B, H.Adj u b) :
    (H.induce S).Connected := by
  refine induce_connected_of_forall_reachable hBS hB_conn fun u huS ↦ ?_
  by_cases huB : u ∈ B
  · exact ⟨⟨u, huB⟩, Reachable.refl _⟩
  · obtain ⟨b, hbB, hub⟩ := hadj u huS huB
    exact ⟨⟨b, hbB⟩, Adj.reachable hub.symm⟩

/-! ### Claim 1 -/

/-- **Claim 1** (Section 3, lines 274–277): If $G \in \mathcal{J}_k$ ($k \ge 1$) and $N$ induces
a $2$-vertex-connected subgraph of $G$, then either $|N| \le k$ or $|N| \ge 2k$. -/
theorem claim1_ncard_le_or_two_mul_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk1 : 1 ≤ k) (hG : InClassJ G k) {N : Set V}
    (hN : (G.induce N).IsVertexConnected 2) :
    N.ncard ≤ k ∨ 2 * k ≤ N.ncard := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hk_lt, hlt_2k⟩ := hnot
  have hcardN : Nat.card ↥N = N.ncard := Nat.card_coe_set_eq N
  have hnu_lt : genKMatchingNum (G.induce N) k < 2 := by
    have hmul := genKMatchingNum_mul_le_card (G.induce N) hk1
    rw [hcardN] at hmul
    by_contra hge
    push Not at hge
    have : 2 * k ≤ genKMatchingNum (G.induce N) k * k := Nat.mul_le_mul_right k hge
    omega
  have htau_ge : 2 ≤ genKVertexCoverNum (G.induce N) k := by
    refine two_le_genKVertexCoverNum_of_forall_erase_exists_connected_ge hk1 (by omega)
      (hN.connected (by decide)) fun x ↦ ⟨{x}ᶜ, by simp, ?_, ?_⟩
    · have h1 : ({x}ᶜ : Set ↥N).ncard + 1 = Nat.card ↥N := by
        rw [Set.compl_eq_univ_sdiff,
          Set.ncard_sdiff_singleton_add_one (Set.mem_univ x) Set.finite_univ, Set.ncard_univ]
      omega
    · exact isVertexConnected_two_induce_compl_connected hN x
  have heq : genKMatchingNum (G.induce N) k = genKVertexCoverNum (G.induce N) k :=
    (inClassJ_def G k).mp hG N
  omega

/-! ### Claim 2 -/

private lemma end_edge_notMem_of_isPath_two_le {W : Type*} {H : SimpleGraph W}
    {u v : W} {p : H.Walk u v} (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ huw p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | @cons _ z _ hwz p₂ =>
      intro hmem
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem₁
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hwv⟩ | ⟨huw', _⟩
        · have hnodup := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons] at hnodup
          have hv_mem : v ∈ (Walk.cons hwz p₂).support := Walk.end_mem_support _
          rw [Walk.support_cons, List.mem_cons] at hv_mem
          rcases hv_mem with hvw | hv₂
          · rw [List.nodup_cons] at hnodup
            have hnodup₁ := hnodup.2
            rw [List.nodup_cons] at hnodup₁
            exact hnodup₁.1 (hwv ▸ Walk.end_mem_support p₂)
          · rw [List.nodup_cons] at hnodup
            have hnodup₁ := hnodup.2
            rw [List.nodup_cons] at hnodup₁
            exact hnodup₁.1 (hwv ▸ hv₂)
        · exact huw.ne huw'
      · have hu_mem : u ∈ (Walk.cons hwz p₂).support := Walk.fst_mem_support_of_mem_edges _ hmem₁
        have hnodup := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hu_mem

private lemma isCycle_append_of_internally_disjoint {W : Type*} {H : SimpleGraph W}
    {u v : W} {p : H.Walk u v} {q : H.Walk v u}
    (hp : p.IsPath) (hq : q.IsPath) (huv : u ≠ v)
    (_hp_len : 2 ≤ p.length)
    (hedges : p.edges.Disjoint q.edges)
    (hverts : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ q.support) :
    (p.append q).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_append]
    exact hp.isTrail.edges_nodup.append hq.isTrail.edges_nodup hedges
  · intro hnil
    have hlen : (p.append q).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_append] at hlen
    omega
  · rw [Walk.tail_support_append]
    refine List.Nodup.append hp.support_nodup.tail hq.support_nodup.tail ?_
    intro x hx_p hx_q
    have hx_p' : x ∈ p.support := List.mem_of_mem_tail hx_p
    have hx_q' : x ∈ q.support := List.mem_of_mem_tail hx_q
    by_cases hxu : x = u
    · subst hxu
      cases p with
      | nil => exact huv rfl
      | cons _ _ => exact (List.nodup_cons.mp hp.support_nodup).1 hx_p
    · by_cases hxv : x = v
      · subst hxv
        cases q with
        | nil => exact huv rfl
        | cons _ _ => exact (List.nodup_cons.mp hq.support_nodup).1 hx_q
      · exact hverts x hx_p' hxu hxv hx_q'

private lemma cycle_toSubgraph_verts_ncard {W : Type*} {H : SimpleGraph W}
    {u : W} {c : H.Walk u u} (hc : c.IsCycle) :
    c.toSubgraph.verts.ncard = c.length := by
  obtain ⟨φ⟩ := isCycle_nonempty_iso_cycleGraph hc
  rw [← Nat.card_coe_set_eq, Nat.card_congr φ.toEquiv, Nat.card_fin]

private lemma adj_of_shortest_walk_mem_support {W : Type*} {H : SimpleGraph W}
    {u v : W} {q : H.Walk u v} (hq_dist : q.length = H.dist u v) (huv : u ≠ v) :
    ∃ w : W, H.Adj u w ∧ w ∈ q.support ∧
      ∀ z ∈ q.support, H.Adj u z → z = w := by
  classical
  cases q with
  | nil => exact (huv rfl).elim
  | @cons _ w _ huw q' =>
    refine ⟨w, huw, ?_, fun z hz huz ↦ ?_⟩
    · rw [Walk.support_cons, List.mem_cons]
      exact Or.inr (Walk.start_mem_support q')
    · by_contra hzw
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact huz.ne rfl
      · let r := q'.dropUntil z hz'
        have hdrop_len : r.length ≤ q'.length := Walk.length_dropUntil_le_length q' hz'
        have hw_ne_z : w ≠ z := fun h ↦ hzw h.symm
        have hr_lt : r.length < q'.length := by
          by_contra hge
          have hlen_eq : r.length = q'.length := le_antisymm hdrop_len (by omega)
          have htake_add : (q'.takeUntil z hz').length + r.length = q'.length := by
            have h := congrArg Walk.length (q'.take_spec hz')
            rwa [Walk.length_append] at h
          have htake_nil : (q'.takeUntil z hz').length = 0 := by omega
          have hz_eq_w : z = w := by
            have := Walk.eq_of_length_eq_zero htake_nil
            exact this.symm
          exact hw_ne_z hz_eq_w.symm
        let s : H.Walk u v := Walk.cons huz r
        have hs_len : s.length < (Walk.cons huw q').length := by
          simp only [s, Walk.length_cons]
          omega
        have hdist_le : H.dist u v ≤ s.length := dist_le s
        omega

/-- **Claim 2** (Section 3, lines 281–289): If $G \in \mathcal{J}_k$ ($k \ge 3$) and $B$ is a
nontrivial block of $G$ containing a cycle of length less than $k$, then $|B| \le k$. -/
theorem claim2_ncard_le_of_exists_cycle_lt {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hcyc : ∃ (u : ↥B) (c : (G.induce B).Walk u u), c.IsCycle ∧ c.length < k) :
    B.ncard ≤ k := by
  classical
  have hk1 : 1 ≤ k := by omega
  by_contra hgt
  push Not at hgt
  have hB2k : 2 * k ≤ B.ncard := by
    rcases claim1_ncard_le_or_two_mul_le hk1 hG hB.isVertexConnected_two with hle | h2k
    · omega
    · exact h2k
  obtain ⟨u₀, c₀, hc₀, hc₀_len⟩ := hcyc
  obtain ⟨d, hd, hd_init⟩ :=
    whitney_earDecomposition_initial_cycle hB.isVertexConnected_two c₀ hc₀
  have hinit_card : d.initial.verts.ncard ≤ k := by
    rw [hd_init, cycle_toSubgraph_verts_ncard hc₀]
    omega
  have hkB : k < Nat.card ↥B := by rw [Nat.card_coe_set_eq]; omega
  obtain ⟨j, hj_prev, hj_next⟩ := EarDecomposition.IsOpen.exists_first_gt_ncard hd hinit_card hkB
  have hj_next_2k : 2 * k ≤ (d.subgraphAfter j.succ).verts.ncard := by
    have hvc_sub : (d.subgraphAfter j.succ).coe.IsVertexConnected 2 :=
      hd.isVertexConnected_two_subgraphAfter j.succ
    have hvc_ind : ((G.induce B).induce (d.subgraphAfter j.succ).verts).IsVertexConnected 2 :=
      (isVertexConnected_two_induce_verts hvc_sub).1
    let W_G : Set V := Subtype.val '' (d.subgraphAfter j.succ).verts
    have hIso_G : ((G.induce B).induce (d.subgraphAfter j.succ).verts) ≃g G.induce W_G :=
      { toFun := fun v ↦ ⟨v.1.1, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun w ↦
          have hwB : w.1 ∈ B := w.2.choose_spec.2 ▸ w.2.choose.2
          have h : (⟨w.1, hwB⟩ : ↥B) = w.2.choose := Subtype.ext w.2.choose_spec.2.symm
          ⟨⟨w.1, hwB⟩, Set.mem_of_eq_of_mem h w.2.choose_spec.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hvc_G : (G.induce W_G).IsVertexConnected 2 :=
      (Iso.isVertexConnected_iff hIso_G).mpr hvc_ind
    have hcard_eq : W_G.ncard = (d.subgraphAfter j.succ).verts.ncard :=
      Set.ncard_image_of_injective _ Subtype.coe_injective
    rcases claim1_ncard_le_or_two_mul_le hk1 hG hvc_G with hle | h2k
    · omega
    · omega
  have hp_len : k + 1 ≤ (d.walkAt j).2.2.length :=
    EarDecomposition.IsOpen.ear_length_ge_of_step hd j hj_prev hj_next_2k
  have hkind : (d.earAt j).kind = .«open» := hd.earAt_kind_eq_open j
  set Hprev := d.subgraphAfter j.castSucc
  cases hear : d.earAt j with
  | closed _ _ _ _ =>
    rw [hear, Ear.kind_closed] at hkind
    cases hkind
  | @«open» u v p hp hu hv huv hint hedge =>
    have hp_len' : k + 1 ≤ p.length := by
      have hwalk : (d.walkAt j).2.2.length = p.length := by
        rw [d.walkAt_def j, hear, Ear.toWalk_open]
      omega
    have hW_vc : ((G.induce B).induce Hprev.verts).IsVertexConnected 2 :=
      (isVertexConnected_two_induce_verts (hd.isVertexConnected_two_subgraphAfter j.castSucc)).1
    have hW_conn : ((G.induce B).induce Hprev.verts).Connected := hW_vc.connected (by decide)
    obtain ⟨q, hq_path, hq_dist⟩ := hW_conn.exists_path_of_dist ⟨u, hu⟩ ⟨v, hv⟩
    have hq_len_pos : 1 ≤ q.length := by
      by_contra h0
      have hq0 : q.length = 0 := by omega
      have : (⟨u, hu⟩ : ↥Hprev.verts) = ⟨v, hv⟩ := Walk.eq_of_length_eq_zero hq0
      exact huv (congrArg Subtype.val this)
    have hq_len_le : q.length ≤ k - 1 := by
      have hsupp : q.support.length ≤ Nat.card ↥Hprev.verts := by
        let := Fintype.ofFinite ↥Hprev.verts
        rw [Nat.card_eq_fintype_card]
        exact hq_path.support_nodup.length_le_card
      rw [Walk.length_support, Nat.card_coe_set_eq] at hsupp
      omega
    let qB : (G.induce B).Walk u v :=
      (q.map (Embedding.induce Hprev.verts).toHom).copy rfl rfl
    have hqB_supp : qB.support = q.support.map Subtype.val :=
      (Walk.support_copy _ rfl rfl).trans (Walk.support_map _ _)
    have hqB_path : qB.IsPath :=
      (Walk.isPath_copy _ rfl rfl).mpr (hq_path.map Subtype.coe_injective)
    have hqB_mem_H : ∀ x ∈ qB.support, x ∈ Hprev.verts := by
      intro x hx
      rw [hqB_supp, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    have hqB_rev_mem_H : ∀ x ∈ qB.reverse.support, x ∈ Hprev.verts := by
      intro x hx
      rw [Walk.support_reverse, List.mem_reverse] at hx
      exact hqB_mem_H x hx
    have hedges_disj : p.edges.Disjoint qB.reverse.edges := by
      intro e hep heq
      induction e using Sym2.ind with
      | _ a b =>
        have ha_p : a ∈ p.support := p.fst_mem_support_of_mem_edges hep
        have hb_p : b ∈ p.support := p.snd_mem_support_of_mem_edges hep
        have ha_q : a ∈ Hprev.verts := hqB_rev_mem_H a (qB.reverse.fst_mem_support_of_mem_edges heq)
        have hb_q : b ∈ Hprev.verts := hqB_rev_mem_H b (qB.reverse.snd_mem_support_of_mem_edges heq)
        have ha_uv : a = u ∨ a = v := by
          by_contra h
          push Not at h
          exact hint a ha_p h.1 h.2 ha_q
        have hb_uv : b = u ∨ b = v := by
          by_contra h
          push Not at h
          exact hint b hb_p h.1 h.2 hb_q
        have hab_ne : a ≠ b := (p.adj_of_mem_edges hep).ne
        have hs_eq : s(a, b) = s(u, v) := by
          rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
          · exact (hab_ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab_ne rfl).elim
        exact end_edge_notMem_of_isPath_two_le hp (by omega) (hs_eq ▸ hep)
    have hverts_disj : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ qB.reverse.support :=
      fun w hw hwu hwv hwq ↦ hint w hw hwu hwv (hqB_rev_mem_H w hwq)
    let cycB : (G.induce B).Walk u u := p.append qB.reverse
    have hcycB : cycB.IsCycle :=
      isCycle_append_of_internally_disjoint hp hqB_path.reverse huv (by omega) hedges_disj
        hverts_disj
    let cycG : G.Walk u.1 u.1 := (cycB.map (Embedding.induce B).toHom).copy rfl rfl
    have hcycG : cycG.IsCycle :=
      (Walk.isCycle_copy _ rfl).mpr (hcycB.map Subtype.coe_injective)
    have hcycG_len : k ≤ cycG.length := by
      have h1 : cycG.length = cycB.length :=
        (Walk.length_copy _ rfl rfl).trans (Walk.length_map _ _)
      have h2 : qB.length = q.length := (Walk.length_copy _ rfl rfl).trans (Walk.length_map _ _)
      have h3 : cycB.length = p.length + qB.length := by
        rw [Walk.length_append, Walk.length_reverse]
      omega
    have hcycG_supp : cycG.support = cycB.support.map Subtype.val :=
      (Walk.support_copy _ rfl rfl).trans (Walk.support_map _ _)
    have hcycG_edges : cycG.edges = cycB.edges.map (Sym2.map Subtype.val) :=
      (Walk.edges_copy _ rfl rfl).trans (Walk.edges_map _ _)
    have hsupp_cycG : ∀ z : ↥B, z.1 ∈ cycG.support → z ∈ p.support ∨ z ∈ qB.support := by
      intro z hz
      rw [hcycG_supp, List.mem_map] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      have hweq : w = z := Subtype.ext hwz
      rw [hweq] at hw
      rw [Walk.mem_support_append_iff] at hw
      rcases hw with hpz | hqz
      · exact Or.inl hpz
      · rw [Walk.support_reverse, List.mem_reverse] at hqz
        exact Or.inr hqz
    have hu_ext : ∃ u' ∉ cycG.support, G.Adj u.1 u' := by
      have hdeg := two_le_degree_of_isVertexConnected_two hW_vc ⟨u, hu⟩
      obtain ⟨w, huw, hw_supp, hw_uniq⟩ :=
        adj_of_shortest_walk_mem_support hq_dist (fun h ↦ huv (congrArg Subtype.val h))
      have hne_sub : ((G.induce B).induce Hprev.verts).neighborSet ⟨u, hu⟩ \ {w} |>.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hw_mem : w ∈ ((G.induce B).induce Hprev.verts).neighborSet ⟨u, hu⟩ := huw
        have := Set.ncard_sdiff_singleton_add_one hw_mem (Set.toFinite _)
        omega
      obtain ⟨u', hu'_adj, hu'_ne⟩ := hne_sub
      have hu'_not_q : u' ∉ q.support := fun hmem ↦ hu'_ne (hw_uniq u' hmem hu'_adj)
      have hu'_not_qB : u'.1 ∉ qB.support := by
        intro hmem
        rw [hqB_supp, List.mem_map] at hmem
        obtain ⟨z, hz, hze⟩ := hmem
        exact hu'_not_q (Subtype.ext hze ▸ hz)
      have hu'_not_p : u'.1 ∉ p.support := by
        intro hmem
        by_cases h1 : u'.1 = u
        · exact hu'_not_qB (h1 ▸ Walk.start_mem_support qB)
        · by_cases h2 : u'.1 = v
          · exact hu'_not_qB (h2 ▸ Walk.end_mem_support qB)
          · exact hint u'.1 hmem h1 h2 u'.2
      refine ⟨u'.1.1, fun hmem ↦ ?_, hu'_adj⟩
      rcases hsupp_cycG u'.1 hmem with hp_mem | hq_mem
      · exact hu'_not_p hp_mem
      · exact hu'_not_qB hq_mem
    have hv_ext : ∃ v' ∉ cycG.support, G.Adj v.1 v' := by
      have hdeg := two_le_degree_of_isVertexConnected_two hW_vc ⟨v, hv⟩
      have hqrev_dist :
          q.reverse.length = ((G.induce B).induce Hprev.verts).dist ⟨v, hv⟩ ⟨u, hu⟩ := by
        rw [Walk.length_reverse, dist_comm, hq_dist]
      obtain ⟨w, hvw, hw_supp, hw_uniq⟩ :=
        adj_of_shortest_walk_mem_support hqrev_dist (fun h ↦ huv (congrArg Subtype.val h).symm)
      have hne_sub : ((G.induce B).induce Hprev.verts).neighborSet ⟨v, hv⟩ \ {w} |>.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hw_mem : w ∈ ((G.induce B).induce Hprev.verts).neighborSet ⟨v, hv⟩ := hvw
        have := Set.ncard_sdiff_singleton_add_one hw_mem (Set.toFinite _)
        omega
      obtain ⟨v', hv'_adj, hv'_ne⟩ := hne_sub
      have hv'_not_qrev : v' ∉ q.reverse.support := fun hmem ↦ hv'_ne (hw_uniq v' hmem hv'_adj)
      have hv'_not_q : v' ∉ q.support := by
        intro hmem
        exact hv'_not_qrev (by rw [Walk.support_reverse, List.mem_reverse]; exact hmem)
      have hv'_not_qB : v'.1 ∉ qB.support := by
        intro hmem
        rw [hqB_supp, List.mem_map] at hmem
        obtain ⟨z, hz, hze⟩ := hmem
        exact hv'_not_q (Subtype.ext hze ▸ hz)
      have hv'_not_p : v'.1 ∉ p.support := by
        intro hmem
        by_cases h1 : v'.1 = u
        · exact hv'_not_qB (h1 ▸ Walk.start_mem_support qB)
        · by_cases h2 : v'.1 = v
          · exact hv'_not_qB (h2 ▸ Walk.end_mem_support qB)
          · exact hint v'.1 hmem h1 h2 v'.2
      refine ⟨v'.1.1, fun hmem ↦ ?_, hv'_adj⟩
      rcases hsupp_cycG v'.1 hmem with hp_mem | hq_mem
      · exact hv'_not_p hp_mem
      · exact hv'_not_qB hq_mem
    have hu_cyc : u.1 ∈ cycG.support := Walk.start_mem_support cycG
    have hv_cyc : v.1 ∈ cycG.support := by
      rw [hcycG_supp, List.mem_map]
      refine ⟨v, ?_, rfl⟩
      rw [Walk.mem_support_append_iff]
      exact Or.inl (Walk.end_mem_support p)
    have huv_G : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    have hdvd := cycle_dist_dvd_of_inClassJ hk hG hcycG hcycG_len hu_cyc hv_cyc huv_G hu_ext hv_ext
    have hq_edges_cyc : ∀ e ∈ qB.edges, Sym2.map Subtype.val e ∈ cycG.edges := by
      intro e he
      have he_rev : e ∈ qB.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse]; exact he
      have he_cycB : e ∈ cycB.edges := by
        rw [Walk.edges_append, List.mem_append]; exact Or.inr he_rev
      rw [hcycG_edges, List.mem_map]
      exact ⟨e, he_cycB, rfl⟩
    have hq_verts_cyc : ∀ x ∈ qB.support, x.1 ∈ cycG.toSubgraph.verts := by
      intro x hx
      rw [Walk.mem_verts_toSubgraph, hcycG_supp, List.mem_map]
      refine ⟨x, ?_, rfl⟩
      rw [Walk.mem_support_append_iff]
      refine Or.inr ?_
      rw [Walk.support_reverse, List.mem_reverse]
      exact hx
    have hwalk_lift : ∀ {a b : ↥B} (w : (G.induce B).Walk a b)
        (hw_v : ∀ x ∈ w.support, x.1 ∈ cycG.toSubgraph.verts)
        (hw_e : ∀ e ∈ w.edges, Sym2.map Subtype.val e ∈ cycG.edges),
        ∃ w' : cycG.toSubgraph.coe.Walk
          ⟨a.1, hw_v a (Walk.start_mem_support w)⟩
          ⟨b.1, hw_v b (Walk.end_mem_support w)⟩, w'.length = w.length := by
      intro a b w
      induction w with
      | nil =>
        intro hw_v _
        exact ⟨Walk.nil, rfl⟩
      | @cons a x b hax w' ih =>
        intro hw_v hw_e
        have hx_v : x.1 ∈ cycG.toSubgraph.verts :=
          hw_v x (Walk.support_cons hax w' ▸ List.mem_cons_of_mem _ (Walk.start_mem_support w'))
        have hadj_cyc : cycG.toSubgraph.Adj a.1 x.1 := by
          rw [← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
          exact hw_e s(a, x) (Walk.edges_cons _ _ ▸ List.mem_cons_self)
        obtain ⟨r', hr'⟩ := ih
          (fun z hz ↦ hw_v z (Walk.support_cons hax w' ▸ List.mem_cons_of_mem _ hz))
          (fun e he ↦ hw_e e (Walk.edges_cons _ _ ▸ List.mem_cons_of_mem _ he))
        exact ⟨Walk.cons (show cycG.toSubgraph.coe.Adj _ ⟨x.1, hx_v⟩ from hadj_cyc) r',
          by simp [hr']⟩
    obtain ⟨q_cyc, hq_cyc_len⟩ := hwalk_lift qB hq_verts_cyc hq_edges_cyc
    have hdist_le : cycG.toSubgraph.coe.dist
        ⟨u.1, (Walk.mem_verts_toSubgraph cycG).mpr hu_cyc⟩
        ⟨v.1, (Walk.mem_verts_toSubgraph cycG).mpr hv_cyc⟩ ≤ q.length := by
      have hle := dist_le q_cyc
      have hqlen : qB.length = q.length := Walk.length_map _ _
      omega
    have hdist_pos : 1 ≤ cycG.toSubgraph.coe.dist
        ⟨u.1, (Walk.mem_verts_toSubgraph cycG).mpr hu_cyc⟩
        ⟨v.1, (Walk.mem_verts_toSubgraph cycG).mpr hv_cyc⟩ := by
      by_contra h0
      have hdist0 : cycG.toSubgraph.coe.dist
          ⟨u.1, (Walk.mem_verts_toSubgraph cycG).mpr hu_cyc⟩
          ⟨v.1, (Walk.mem_verts_toSubgraph cycG).mpr hv_cyc⟩ = 0 := by omega
      have heq := (Reachable.dist_eq_zero_iff ⟨q_cyc⟩).mp hdist0
      exact huv_G (congrArg (fun z : cycG.toSubgraph.verts ↦ z.1) heq)
    obtain ⟨m, hm⟩ := hdvd
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · omega
    · have hkm : k ≤ k * m := Nat.le_mul_of_pos_right k hm_pos
      have hdist_eq : cycG.toSubgraph.coe.dist
          ⟨u.1, (Walk.mem_verts_toSubgraph cycG).mpr hu_cyc⟩
          ⟨v.1, (Walk.mem_verts_toSubgraph cycG).mpr hv_cyc⟩ = k * m := hm
      omega

/-! ### Claim 3 -/

private lemma exists_subset_ncard_eq_connected_of_isTree {W : Type*} [Finite W]
    (T : SimpleGraph W) (hT : T.IsTree) (r : W) (b : ℕ) (hb : b + 1 ≤ Nat.card W) :
    ∃ Y : Set W, r ∉ Y ∧ Y.ncard = b ∧ (T.induce (Y ∪ {r})).Connected := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hb
  induction m generalizing W with
  | zero =>
    rw [add_zero] at hm
    refine ⟨{r}ᶜ, by simp, ?_, ?_⟩
    · have h1 : ({r}ᶜ : Set W).ncard + 1 = Nat.card W := by
        rw [Set.compl_eq_univ_sdiff,
          Set.ncard_sdiff_singleton_add_one (Set.mem_univ r) Set.finite_univ, Set.ncard_univ]
      omega
    · have huniv : ({r}ᶜ ∪ {r} : Set W) = Set.univ := by ext x; simp
      rw [huniv]
      let e : T.induce (Set.univ : Set W) ≃g T :=
        { toFun := fun x ↦ x.1
          invFun := fun x ↦ ⟨x, Set.mem_univ x⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact e.connected_iff.mpr hT.connected
  | succ m ih =>
    classical
    let := Fintype.ofFinite W
    have hcard2 : 2 ≤ Fintype.card W := by rw [← Nat.card_eq_fintype_card]; omega
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hcard2
    obtain ⟨u, _, _, hdu, huv⟩ := hT.exists_ne_and_degree_eq_one
    -- Pick a leaf `v ≠ r`
    obtain ⟨v, hvr, hdv⟩ : ∃ v : W, v ≠ r ∧ T.degree v = 1 := by
      by_cases hur : u = r
      · subst hur
        obtain ⟨x, y, hxy, hdx, hdy⟩ := hT.exists_ne_and_degree_eq_one
        by_cases hxr : x = u
        · exact ⟨y, fun hy ↦ hxy (hxr.trans hy.symm), hdy⟩
        · exact ⟨x, hxr, hdx⟩
      · exact ⟨u, hur, hdu⟩
    have hT' : (T.induce ({v}ᶜ : Set W)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdv, hT.isAcyclic.induce _⟩
    have hcard' : Nat.card ({v}ᶜ : Set W) + 1 = Nat.card W := by
      rw [Nat.card_coe_set_eq, Set.compl_eq_univ_sdiff,
        Set.ncard_sdiff_singleton_add_one (Set.mem_univ v) Set.finite_univ, Set.ncard_univ]
    have hb' : b + 1 ≤ Nat.card ({v}ᶜ : Set W) := by omega
    have hm' : Nat.card ({v}ᶜ : Set W) = b + 1 + m := by omega
    obtain ⟨Y', hrY', hY'card, hY'conn⟩ :=
      ih (T.induce _) hT' ⟨r, hvr.symm⟩ hb' hm'
    refine ⟨Subtype.val '' Y', fun ⟨y, hy, hyr⟩ ↦ ?_,
      by rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hY'card], ?_⟩
    · have h : y = ⟨r, hvr.symm⟩ := Subtype.ext hyr
      exact hrY' (h ▸ hy)
    let e : (T.induce ({v}ᶜ : Set W)).induce (Y' ∪ {⟨r, hvr.symm⟩}) ≃g
        T.induce (Subtype.val '' Y' ∪ {r}) :=
      { toFun := fun x ↦ ⟨x.1.1, by
          rcases x.2 with hxY | hxr
          · exact Or.inl ⟨x.1, hxY, rfl⟩
          · rw [Set.mem_singleton_iff] at hxr
            exact Or.inr (congrArg Subtype.val hxr)⟩
        invFun := fun x ↦
          have hx_compl : x.1 ∈ ({v}ᶜ : Set W) := by
            rcases x.2 with ⟨y, _, hyx⟩ | hxr
            · exact hyx ▸ y.2
            · rw [Set.mem_singleton_iff] at hxr
              exact fun hxv ↦ hvr (hxv.symm.trans hxr)
          ⟨⟨x.1, hx_compl⟩, by
            rcases x.2 with hmem | hxr
            · have h : (⟨x.1, hx_compl⟩ : ↥({v}ᶜ : Set W)) = hmem.choose :=
                Subtype.ext hmem.choose_spec.2.symm
              exact Or.inl (Set.mem_of_eq_of_mem h hmem.choose_spec.1)
            · rw [Set.mem_singleton_iff] at hxr
              exact Or.inr (Subtype.ext hxr)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (Iso.connected_iff e).mp hY'conn

private lemma exists_subset_ncard_eq_connected {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.Connected) (r : W) (b : ℕ) (hb : b + 1 ≤ Nat.card W) :
    ∃ Y : Set W, r ∉ Y ∧ Y.ncard = b ∧ (H.induce (Y ∪ {r})).Connected := by
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  obtain ⟨Y, hrY, hYcard, hTconn⟩ := exists_subset_ncard_eq_connected_of_isTree T hT r b hb
  refine ⟨Y, hrY, hYcard, ?_⟩
  have hle : T.induce (Y ∪ {r}) ≤ H.induce (Y ∪ {r}) := fun _ _ h ↦ hTH h
  exact hTconn.mono hle

/-- **Claim 3** (Section 3, lines 293–318): Any nontrivial block $B$ of $G \in \mathcal{J}_k$
($k \ge 3$) with $|B| \le k$ satisfies condition (i) or (ii) in the definition of $\mathcal{H}_k$.
-/
theorem claim3_of_ncard_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : B.ncard ≤ k) :
    (IsEndblock G B ∧ B.ncard = k) ∨
      (B.ncard < k ∧ (cutVerticesIn G B).ncard ≤ k - B.ncard + 1 ∧
        (2 ≤ (cutVerticesIn G B).ncard →
          ∃ j ∈ cutVerticesIn G B,
            (⋃ x ∈ cutVerticesIn G B \ {j}, attachmentSet G B x).ncard < k - B.ncard + 1)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  by_cases hEq : B.ncard = k
  · left
    refine ⟨(isEndblock_def G B).mpr ⟨hB.isBlock, ?_⟩, hEq⟩
    by_contra hgt
    push Not at hgt
    have hgt' : 1 < (cutVerticesIn G B).ncard := hgt
    rw [Set.one_lt_ncard_iff (Set.toFinite _)] at hgt'
    obtain ⟨u, v, hu, hv, huv⟩ := hgt'
    have huB : u ∈ B := (mem_cutVerticesIn.mp hu).1
    have hvB : v ∈ B := (mem_cutVerticesIn.mp hv).1
    obtain ⟨u', hu'_att, huu'⟩ := exists_adj_attachmentSet_of_mem_cutVerticesIn hB.isBlock hu
    obtain ⟨v', hv'_att, hvv'⟩ := exists_adj_attachmentSet_of_mem_cutVerticesIn hB.isBlock hv
    have hu'_notB : u' ∉ B := Set.disjoint_left.mp attachmentSet_disjoint_block hu'_att
    have hv'_notB : v' ∉ B := Set.disjoint_left.mp attachmentSet_disjoint_block hv'_att
    have huv' : u' ≠ v' := fun heq ↦
      (attachmentSet_pairwise_disjoint hB.isBlock huB hvB huv).le_bot
        ⟨hu'_att, heq ▸ hv'_att⟩
    let K : Set V := B ∪ {u', v'}
    have hpair : ({u', v'} : Set V).ncard = 2 := Set.ncard_pair huv'
    have hdisj : Disjoint B {u', v'} := by
      rw [Set.disjoint_right]
      rintro w (rfl | rfl) hwB
      · exact hu'_notB hwB
      · exact hv'_notB hwB
    have hK_card : K.ncard = k + 2 := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hEq, hpair]
    have hK_natCard : Nat.card ↥K = k + 2 := by rw [Nat.card_coe_set_eq, hK_card]
    have hnu_lt : genKMatchingNum (G.induce K) k < 2 := by
      have hmul := genKMatchingNum_mul_le_card (G.induce K) hk1
      rw [hK_natCard] at hmul
      by_contra hge
      push Not at hge
      have h2k : 2 * k ≤ genKMatchingNum (G.induce K) k * k := Nat.mul_le_mul_right k hge
      omega
    have hK_conn : (G.induce K).Connected := by
      refine induce_connected_of_subset_compl Set.subset_union_left hB.isBlock.connected ?_
      rintro w hwK hwB
      rcases hwK with hwB' | (rfl | rfl)
      · exact (hwB hwB').elim
      · exact ⟨u, huB, huu'.symm⟩
      · exact ⟨v, hvB, hvv'.symm⟩
    have htau_ge : 2 ≤ genKVertexCoverNum (G.induce K) k := by
      refine two_le_genKVertexCoverNum_of_forall_erase_exists_connected_ge hk1 (by omega)
        hK_conn fun z ↦ ?_
      by_cases hzu : z.1 = u
      · let S : Set ↥K := {w : ↥K | w.1 ∈ (B \ {u}) ∪ {v'}}
        refine ⟨S, fun hzS ↦ ?_, ?_, ?_⟩
        · rcases hzS with ⟨_, hne⟩ | hzv'
          · exact hne hzu
          · rw [Set.mem_singleton_iff] at hzv'
            exact hv'_notB (hzv' ▸ hzu ▸ huB)
        · let S_V : Set V := (B \ {u}) ∪ {v'}
          have himg : Subtype.val '' S = S_V := by
            ext w
            simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
              exists_eq_right, S]
            refine ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨?_, hw⟩⟩
            rcases hw with ⟨hwB, _⟩ | rfl
            · exact Or.inl hwB
            · exact Or.inr (Or.inr rfl)
          have hdisj_S : Disjoint (B \ {u}) {v'} := by
            rw [Set.disjoint_right]
            rintro w rfl hwB
            exact hv'_notB hwB.1
          have hcard_SV : S_V.ncard = k := by
            rw [Set.ncard_union_eq hdisj_S (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
            have := Set.ncard_sdiff_singleton_add_one huB (Set.toFinite B)
            omega
          rw [← Set.ncard_image_of_injective S Subtype.coe_injective, himg, hcard_SV]
        · let S_V : Set V := (B \ {u}) ∪ {v'}
          have hIso : (G.induce K).induce S ≃g G.induce S_V :=
            { toFun := fun w ↦ ⟨w.1.1, w.2⟩
              invFun := fun w ↦ ⟨⟨w.1, by
                rcases w.2 with hwB | hwv'
                · exact Or.inl hwB.1
                · rw [Set.mem_singleton_iff] at hwv'
                  exact Or.inr (Or.inr hwv')⟩, w.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          rw [hIso.connected_iff]
          refine induce_connected_of_subset_compl Set.subset_union_left
            (hB.connected_compl_singleton ⟨u, huB⟩) ?_
          rintro w hwS hwB
          rcases hwS with hwB' | rfl
          · exact (hwB hwB').elim
          · exact ⟨v, ⟨hvB, huv.symm⟩, hvv'.symm⟩
      · by_cases hzv : z.1 = v
        · let S : Set ↥K := {w : ↥K | w.1 ∈ (B \ {v}) ∪ {u'}}
          refine ⟨S, fun hzS ↦ ?_, ?_, ?_⟩
          · rcases hzS with ⟨_, hne⟩ | hzu'
            · exact hne hzv
            · rw [Set.mem_singleton_iff] at hzu'
              exact hu'_notB (hzu' ▸ hzv ▸ hvB)
          · let S_V : Set V := (B \ {v}) ∪ {u'}
            have himg : Subtype.val '' S = S_V := by
              ext w
              simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
                exists_eq_right, S]
              refine ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨?_, hw⟩⟩
              rcases hw with ⟨hwB, _⟩ | rfl
              · exact Or.inl hwB
              · exact Or.inr (Or.inl rfl)
            have hdisj_S : Disjoint (B \ {v}) {u'} := by
              rw [Set.disjoint_right]
              rintro w rfl hwB
              exact hu'_notB hwB.1
            have hcard_SV : S_V.ncard = k := by
              rw [Set.ncard_union_eq hdisj_S (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
              have := Set.ncard_sdiff_singleton_add_one hvB (Set.toFinite B)
              omega
            rw [← Set.ncard_image_of_injective S Subtype.coe_injective, himg, hcard_SV]
          · let S_V : Set V := (B \ {v}) ∪ {u'}
            have hIso : (G.induce K).induce S ≃g G.induce S_V :=
              { toFun := fun w ↦ ⟨w.1.1, w.2⟩
                invFun := fun w ↦ ⟨⟨w.1, by
                  rcases w.2 with hwB | hwu'
                  · exact Or.inl hwB.1
                  · rw [Set.mem_singleton_iff] at hwu'
                    exact Or.inr (Or.inl hwu')⟩, w.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            rw [hIso.connected_iff]
            refine induce_connected_of_subset_compl Set.subset_union_left
              (hB.connected_compl_singleton ⟨v, hvB⟩) ?_
            rintro w hwS hwB
            rcases hwS with hwB' | rfl
            · exact (hwB hwB').elim
            · exact ⟨u, ⟨huB, huv⟩, huu'.symm⟩
        · refine ⟨{z}ᶜ, by simp, ?_, ?_⟩
          · have h1 : ({z}ᶜ : Set ↥K).ncard + 1 = Nat.card ↥K := by
              rw [Set.compl_eq_univ_sdiff,
                Set.ncard_sdiff_singleton_add_one (Set.mem_univ z) Set.finite_univ, Set.ncard_univ]
            omega
          · let S_V : Set V := K \ {z.1}
            have hIso : (G.induce K).induce ({z}ᶜ : Set ↥K) ≃g G.induce S_V :=
              { toFun := fun w ↦ ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩
                invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            rw [hIso.connected_iff]
            by_cases hzB : z.1 ∈ B
            · refine induce_connected_of_subset_compl (B := B \ {z.1})
                (fun _ hw ↦ ⟨Or.inl hw.1, hw.2⟩)
                (hB.connected_compl_singleton ⟨z.1, hzB⟩) ?_
              rintro w ⟨hwK, hwz⟩ hwB
              rcases hwK with hwB' | (rfl | rfl)
              · exact (hwB ⟨hwB', hwz⟩).elim
              · exact ⟨u, ⟨huB, fun h ↦ hzu h.symm⟩, huu'.symm⟩
              · exact ⟨v, ⟨hvB, fun h ↦ hzv h.symm⟩, hvv'.symm⟩
            · refine induce_connected_of_subset_compl (B := B)
                (fun _ hw ↦ ⟨Or.inl hw, fun h ↦ hzB (h ▸ hw)⟩)
                hB.isBlock.connected ?_
              rintro w ⟨hwK, _⟩ hwB
              rcases hwK with hwB' | (rfl | rfl)
              · exact (hwB hwB').elim
              · exact ⟨u, huB, huu'.symm⟩
              · exact ⟨v, hvB, hvv'.symm⟩
    have heq : genKMatchingNum (G.induce K) k = genKVertexCoverNum (G.induce K) k :=
      (inClassJ_def G k).mp hG K
    omega
  · right
    have hlt : B.ncard < k := lt_of_le_of_ne hBk hEq
    have hcut_le : (cutVerticesIn G B).ncard ≤ k - B.ncard + 1 := by
      by_contra hgt
      push Not at hgt
      have hge : k - B.ncard + 2 ≤ (cutVerticesIn G B).ncard := hgt
      obtain ⟨S₀, hS₀_sub, hS₀_card⟩ :=
        Set.exists_subset_card_eq (s := cutVerticesIn G B) hge
      have h_att : ∀ x : ↥S₀, ∃ y ∈ attachmentSet G B x.1, G.Adj x.1 y := fun x ↦
        exists_adj_attachmentSet_of_mem_cutVerticesIn hB.isBlock (hS₀_sub x.2)
      choose y hy_att hy_adj using h_att
      have hy_inj : Function.Injective y := by
        intro x₁ x₂ heq
        by_contra hne
        have hne' : x₁.1 ≠ x₂.1 := fun h ↦ hne (Subtype.ext h)
        exact (attachmentSet_pairwise_disjoint hB.isBlock
          (mem_cutVerticesIn.mp (hS₀_sub x₁.2)).1
          (mem_cutVerticesIn.mp (hS₀_sub x₂.2)).1 hne').le_bot ⟨hy_att x₁, heq ▸ hy_att x₂⟩
      have hy_disj_B : Disjoint B (Set.range y) := by
        rw [Set.disjoint_right]
        rintro _ ⟨x, rfl⟩ hwB
        exact Set.disjoint_left.mp attachmentSet_disjoint_block (hy_att x) hwB
      let K' : Set V := B ∪ Set.range y
      have hK'_card : K'.ncard = k + 2 := by
        rw [Set.ncard_union_eq hy_disj_B (Set.toFinite _) (Set.toFinite _),
          Set.ncard_range_of_injective hy_inj, Nat.card_coe_set_eq, hS₀_card]
        have := hB.three_le_ncard
        omega
      have hK'_natCard : Nat.card ↥K' = k + 2 := by rw [Nat.card_coe_set_eq, hK'_card]
      have hnu_lt : genKMatchingNum (G.induce K') k < 2 := by
        have hmul := genKMatchingNum_mul_le_card (G.induce K') hk1
        rw [hK'_natCard] at hmul
        by_contra hge2
        push Not at hge2
        have h2k : 2 * k ≤ genKMatchingNum (G.induce K') k * k := Nat.mul_le_mul_right k hge2
        omega
      have hK'_conn : (G.induce K').Connected := by
        refine induce_connected_of_subset_compl Set.subset_union_left hB.isBlock.connected ?_
        rintro w hwK hwB
        rcases hwK with hwB' | ⟨x, rfl⟩
        · exact (hwB hwB').elim
        · exact ⟨x.1, (mem_cutVerticesIn.mp (hS₀_sub x.2)).1, (hy_adj x).symm⟩
      have htau_ge : 2 ≤ genKVertexCoverNum (G.induce K') k := by
        refine two_le_genKVertexCoverNum_of_forall_erase_exists_connected_ge hk1 (by omega)
          hK'_conn fun z ↦ ?_
        by_cases hzS₀ : z.1 ∈ S₀
        · let x₀ : ↥S₀ := ⟨z.1, hzS₀⟩
          have hzB : z.1 ∈ B := (mem_cutVerticesIn.mp (hS₀_sub hzS₀)).1
          let S_V : Set V := (B \ {z.1}) ∪ (y '' ({x₀}ᶜ : Set ↥S₀))
          let S : Set ↥K' := {w : ↥K' | w.1 ∈ S_V}
          refine ⟨S, fun hzS ↦ ?_, ?_, ?_⟩
          · rcases hzS with ⟨_, hne⟩ | ⟨x, _, hxy⟩
            · exact hne rfl
            · exact Set.disjoint_left.mp attachmentSet_disjoint_block (hy_att x) (hxy ▸ hzB)
          · have himg : Subtype.val '' S = S_V := by
              ext w
              simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
                exists_eq_right, S]
              refine ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨?_, hw⟩⟩
              rcases hw with ⟨hwB, _⟩ | ⟨x, _, rfl⟩
              · exact Or.inl hwB
              · exact Or.inr ⟨x, rfl⟩
            have hdisj_S : Disjoint (B \ {z.1}) (y '' ({x₀}ᶜ : Set ↥S₀)) :=
              hy_disj_B.mono Set.sdiff_subset (Set.image_subset_range _ _)
            have hcard_x₀c : ({x₀}ᶜ : Set ↥S₀).ncard = k - B.ncard + 1 := by
              have h1 : ({x₀}ᶜ : Set ↥S₀).ncard + 1 = Nat.card ↥S₀ := by
                rw [Set.compl_eq_univ_sdiff,
                  Set.ncard_sdiff_singleton_add_one (Set.mem_univ x₀) Set.finite_univ,
                  Set.ncard_univ]
              rw [Nat.card_coe_set_eq, hS₀_card] at h1
              omega
            have hcard_B_diff : (B \ {z.1}).ncard + 1 = B.ncard :=
              Set.ncard_sdiff_singleton_add_one hzB (Set.toFinite B)
            have hcard_SV : S_V.ncard = k := by
              rw [Set.ncard_union_eq hdisj_S (Set.toFinite _) (Set.toFinite _),
                Set.ncard_image_of_injective _ hy_inj, hcard_x₀c]
              omega
            rw [← Set.ncard_image_of_injective S Subtype.coe_injective, himg, hcard_SV]
          · have hIso : (G.induce K').induce S ≃g G.induce S_V :=
              { toFun := fun w ↦ ⟨w.1.1, w.2⟩
                invFun := fun w ↦ ⟨⟨w.1, by
                  rcases w.2 with hwB | ⟨x, _, hyx⟩
                  · exact Or.inl hwB.1
                  · exact Or.inr (hyx ▸ ⟨x, rfl⟩)⟩, w.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            rw [hIso.connected_iff]
            refine induce_connected_of_subset_compl Set.subset_union_left
              (hB.connected_compl_singleton ⟨z.1, hzB⟩) ?_
            rintro w hwS hwB
            rcases hwS with hwB' | ⟨x, hx, rfl⟩
            · exact (hwB hwB').elim
            · refine ⟨x.1, ⟨(mem_cutVerticesIn.mp (hS₀_sub x.2)).1,
                fun h ↦ hx (Subtype.ext h)⟩, (hy_adj x).symm⟩
        · refine ⟨{z}ᶜ, by simp, ?_, ?_⟩
          · have h1 : ({z}ᶜ : Set ↥K').ncard + 1 = Nat.card ↥K' := by
              rw [Set.compl_eq_univ_sdiff,
                Set.ncard_sdiff_singleton_add_one (Set.mem_univ z) Set.finite_univ, Set.ncard_univ]
            omega
          · let S_V : Set V := K' \ {z.1}
            have hIso : (G.induce K').induce ({z}ᶜ : Set ↥K') ≃g G.induce S_V :=
              { toFun := fun w ↦ ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩
                invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            rw [hIso.connected_iff]
            by_cases hzB : z.1 ∈ B
            · refine induce_connected_of_subset_compl (B := B \ {z.1})
                (fun _ hw ↦ ⟨Or.inl hw.1, hw.2⟩)
                (hB.connected_compl_singleton ⟨z.1, hzB⟩) ?_
              rintro w ⟨hwK, _⟩ hwB
              rcases hwK with hwB' | ⟨x, rfl⟩
              · exact (hwB ⟨hwB', ‹_›⟩).elim
              · exact ⟨x.1, ⟨(mem_cutVerticesIn.mp (hS₀_sub x.2)).1,
                  fun h ↦ hzS₀ (h ▸ x.2)⟩, (hy_adj x).symm⟩
            · refine induce_connected_of_subset_compl (B := B)
                (fun _ hw ↦ ⟨Or.inl hw, fun h ↦ hzB (h ▸ hw)⟩)
                hB.isBlock.connected ?_
              rintro w ⟨hwK, _⟩ hwB
              rcases hwK with hwB' | ⟨x, rfl⟩
              · exact (hwB hwB').elim
              · exact ⟨x.1, (mem_cutVerticesIn.mp (hS₀_sub x.2)).1, (hy_adj x).symm⟩
      have heq : genKMatchingNum (G.induce K') k = genKVertexCoverNum (G.induce K') k :=
        (inClassJ_def G k).mp hG K'
      omega
    refine ⟨hlt, hcut_le, fun hm2 ↦ ?_⟩
    rw [small_condition_iff hB.isBlock k]
    by_contra hfail
    push Not at hfail
    let L : ℕ := k - B.ncard + 1
    have hL2 : 2 ≤ L := by omega
    let I := ↥(cutVerticesIn G B)
    let := (Set.toFinite (cutVerticesIn G B)).fintype
    have hI_nonempty : Nonempty I := by
      rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      omega
    let a : I → ℕ := fun i ↦ (attachmentSet G B i.1).ncard
    let c : I → ℕ := fun i ↦ min (a i) L
    have hsum_c : ∀ j : I, L ≤ (∑ i : I, c i) - c j := by
      intro j
      by_cases hex : ∃ i : I, i ≠ j ∧ a i ≥ L
      · obtain ⟨i, hij, hiL⟩ := hex
        have hci : c i = L := min_eq_right hiL
        have hle : c i ≤ (∑ x : I, c x) - c j := by
          have hsub : c i + c j ≤ ∑ x : I, c x := by
            have := Finset.add_sum_erase (Finset.univ : Finset I) c (Finset.mem_univ j)
            have hmem : i ∈ (Finset.univ : Finset I).erase j :=
              Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
            have hle2 : c i ≤ ∑ x ∈ (Finset.univ : Finset I).erase j, c x :=
              Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) hmem
            omega
          omega
        omega
      · push Not at hex
        have h_eq_on : ∀ i ∈ (Finset.univ : Finset I).erase j, c i = a i := by
          intro i hi
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          exact min_eq_left (le_of_lt (hex i hij))
        have hj_fail := hfail j.1 j.2
        have hdiff : (Set.toFinite (cutVerticesIn G B \ {j.1})).toFinset =
            Finset.map ⟨Subtype.val, Subtype.coe_injective⟩ ((Finset.univ : Finset I).erase j) := by
          ext x
          simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_map,
            Finset.mem_erase, Finset.mem_univ, Function.Embedding.coeFn_mk, Subtype.exists, I]
          constructor
          · rintro ⟨hx, hxj⟩
            exact ⟨x, hx, ⟨fun h ↦ hxj (congrArg Subtype.val h), trivial⟩, rfl⟩
          · rintro ⟨x, hx, ⟨hxj, _⟩, rfl⟩
            exact ⟨hx, fun h ↦ hxj (Subtype.ext h)⟩
        rw [hdiff, Finset.sum_map] at hj_fail
        have hsum_erase : (∑ x ∈ (Finset.univ : Finset I).erase j, a x) =
            ∑ x ∈ (Finset.univ : Finset I).erase j, c x :=
          Finset.sum_congr rfl fun i hi ↦ (h_eq_on i hi).symm
        change k - B.ncard < ∑ x ∈ Finset.univ.erase j, a x at hj_fail
        rw [hsum_erase] at hj_fail
        have htot : c j + ∑ x ∈ (Finset.univ : Finset I).erase j, c x = ∑ x : I, c x :=
          Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)
        omega
    let P : ℕ → Prop := fun s ↦
      ∃ b : I → ℕ, (∀ i, b i ≤ c i) ∧ (∀ j, L ≤ (∑ i : I, b i) - b j) ∧ ∑ i : I, b i = s
    have hP_ex : ∃ s, P s := ⟨∑ i : I, c i, c, fun _ ↦ le_rfl, hsum_c, rfl⟩
    let s := Nat.find hP_ex
    obtain ⟨b, hb_le_c, hb_sum, hs_eq⟩ := Nat.find_spec hP_ex
    let M : ℕ := Finset.univ.sup' Finset.univ_nonempty b
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b
    have hM_eq : M = b i₀ := hi₀
    have hbi_le_M : ∀ i : I, b i ≤ M := fun i ↦ Finset.le_sup' b (Finset.mem_univ i)
    have hML : M ≤ L := le_trans (hM_eq ▸ hb_le_c i₀) (min_le_right _ _)
    have hsM_ge : L ≤ s - M := by rw [show s = ∑ i : I, b i from hs_eq.symm, hM_eq]; exact hb_sum i₀
    have hsM_eq : s - M = L := by
      by_contra hne
      have hsM_ge1 : L + 1 ≤ s - M := by omega
      have hs_pos : 0 < s := by omega
      obtain ⟨i₁, hi₁⟩ : ∃ i₁ : I, 1 ≤ b i₁ := by
        by_contra h0
        push Not at h0
        have : ∑ i : I, b i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := h0 i; omega
        omega
      let b' : I → ℕ := fun i ↦ if i = i₁ then b i₁ - 1 else b i
      have hb'_le : ∀ i, b' i ≤ c i := fun i ↦ by
        dsimp [b']
        split_ifs with hi
        · subst hi
          exact le_trans (Nat.sub_le _ _) (hb_le_c i)
        · exact hb_le_c i
      have hb'_sum_eq : ∑ i : I, b' i = s - 1 := by
        have h1 := Finset.add_sum_erase Finset.univ b' (Finset.mem_univ i₁)
        have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i₁)
        have hcong : ∑ i ∈ Finset.univ.erase i₁, b' i = ∑ i ∈ Finset.univ.erase i₁, b i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ i₁ := (Finset.mem_erase.mp hi).1
            simp [b', hne]
        have hbi1' : b' i₁ = b i₁ - 1 := by simp [b']
        rw [hbi1', hcong] at h1
        omega
      have hb'_cond : ∀ j : I, L ≤ (∑ i : I, b' i) - b' j := fun j ↦ by
        rw [hb'_sum_eq]
        by_cases hj : j = i₁
        · subst hj
          have hbi1' : b' j = b j - 1 := by simp [b']
          have hbj := hb_sum j
          rw [show ∑ i : I, b i = s from hs_eq] at hbj
          rw [hbi1']
          omega
        · have hbj' : b' j = b j := by simp [b', hj]
          have hbjM := hbi_le_M j
          rw [hbj']
          omega
      have hP_lt : P (s - 1) := ⟨b', hb'_le, hb'_cond, hb'_sum_eq⟩
      have hmin := Nat.find_min hP_ex (show s - 1 < s by omega) hP_lt
      exact hmin
    have hs_le_2L : s ≤ 2 * L := by omega
    have hY_ex : ∀ i : I, ∃ Y : Set V,
        Y ⊆ attachmentSet G B i.1 ∧ Y.ncard = b i ∧ (G.induce (Y ∪ {i.1})).Connected := by
      intro i
      let W_i := ↥(attachmentSet G B i.1 ∪ {i.1})
      have hconn_i : (G.induce (attachmentSet G B i.1 ∪ {i.1})).Connected :=
        attachmentSet_union_singleton_connected hB.isBlock (mem_cutVerticesIn.mp i.2).1
      have hcard_i : b i + 1 ≤ Nat.card W_i := by
        have hdisj : Disjoint (attachmentSet G B i.1) {i.1} := by
          rw [Set.disjoint_right]
          rintro _ rfl hmem
          exact (mem_attachmentSet_iff.mp hmem).2.1 rfl
        have hcard_eq : Nat.card W_i = (attachmentSet G B i.1).ncard + 1 := by
          rw [Nat.card_coe_set_eq,
            Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
        have hle_a : b i ≤ a i := le_trans (hb_le_c i) (min_le_left _ _)
        change b i ≤ (attachmentSet G B i.1).ncard at hle_a
        omega
      let r_i : W_i := ⟨i.1, Or.inr rfl⟩
      obtain ⟨Y₀, hrY₀, hY₀card, hY₀conn⟩ :=
        exists_subset_ncard_eq_connected hconn_i r_i (b i) hcard_i
      refine ⟨Subtype.val '' Y₀, ?_, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        rcases w.2 with hwX | hwi
        · exact hwX
        · rw [Set.mem_singleton_iff] at hwi
          have hwr : w = r_i := Subtype.ext hwi
          exact (hrY₀ (hwr ▸ hw)).elim
      · rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hY₀card]
      · let e : (G.induce (attachmentSet G B i.1 ∪ {i.1})).induce (Y₀ ∪ {r_i}) ≃g
            G.induce (Subtype.val '' Y₀ ∪ {i.1}) :=
          { toFun := fun x ↦ ⟨x.1.1, by
              rcases x.2 with hx | hxr
              · exact Or.inl ⟨x.1, hx, rfl⟩
              · rw [Set.mem_singleton_iff] at hxr
                exact Or.inr (congrArg Subtype.val hxr)⟩
            invFun := fun x ↦
              have hx_mem : x.1 ∈ attachmentSet G B i.1 ∪ {i.1} := by
                rcases x.2 with ⟨w, _, hwx⟩ | hxi
                · exact hwx ▸ w.2
                · rw [Set.mem_singleton_iff] at hxi; exact Or.inr hxi
              ⟨⟨x.1, hx_mem⟩, by
                rcases x.2 with hmem | hxi
                · have h : (⟨x.1, hx_mem⟩ : W_i) = hmem.choose :=
                    Subtype.ext hmem.choose_spec.2.symm
                  exact Or.inl (Set.mem_of_eq_of_mem h hmem.choose_spec.1)
                · rw [Set.mem_singleton_iff] at hxi; exact Or.inr (Subtype.ext hxi)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact e.connected_iff.mp hY₀conn
    choose Y hY_sub hY_card hY_conn using hY_ex
    let H'V : Set V := B ∪ ⋃ i : I, Y i
    have hY_disj : Pairwise fun i₁ i₂ : I ↦ Disjoint (Y i₁) (Y i₂) := by
      intro i₁ i₂ hne
      have hne' : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
      exact (attachmentSet_pairwise_disjoint hB.isBlock
        (mem_cutVerticesIn.mp i₁.2).1 (mem_cutVerticesIn.mp i₂.2).1 hne').mono
        (hY_sub i₁) (hY_sub i₂)
    have hY_disj_B : Disjoint B (⋃ i : I, Y i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      exact attachmentSet_disjoint_block.symm.mono_right (hY_sub i)
    have hY_union_card : (⋃ i : I, Y i).ncard = s := by
      rw [Set.ncard_iUnion_of_finite (fun i ↦ Set.toFinite _) hY_disj,
        finsum_eq_sum_of_fintype]
      calc ∑ i : I, (Y i).ncard = ∑ i : I, b i := Finset.sum_congr rfl fun i _ ↦ hY_card i
        _ = s := hs_eq
    have hH'V_card : H'V.ncard = B.ncard + s := by
      rw [Set.ncard_union_eq hY_disj_B (Set.toFinite _) (Set.toFinite _), hY_union_card]
    have hH'V_lt_2k : H'V.ncard < 2 * k := by
      have h3 := hB.three_le_ncard
      omega
    have hH'V_natCard : Nat.card ↥H'V = B.ncard + s := by rw [Nat.card_coe_set_eq, hH'V_card]
    have hnu_lt : genKMatchingNum (G.induce H'V) k < 2 := by
      have hmul := genKMatchingNum_mul_le_card (G.induce H'V) hk1
      rw [hH'V_natCard] at hmul
      by_contra hge
      push Not at hge
      have h2k : 2 * k ≤ genKMatchingNum (G.induce H'V) k * k := Nat.mul_le_mul_right k hge
      omega
    have hH'V_conn : (G.induce H'V).Connected := by
      refine induce_connected_of_forall_reachable Set.subset_union_left hB.isBlock.connected ?_
      rintro u huH'
      rcases huH' with huB | huY
      · exact ⟨⟨u, huB⟩, Reachable.refl _⟩
      · rw [Set.mem_iUnion] at huY
        obtain ⟨i, hui⟩ := huY
        obtain ⟨p⟩ := (hY_conn i).preconnected ⟨i.1, Or.inr rfl⟩ ⟨u, Or.inl hui⟩
        have hsub : Y i ∪ {i.1} ⊆ H'V := by
          rintro w (hwY | hwi)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hwY⟩)
          · rw [Set.mem_singleton_iff] at hwi
            exact Or.inl (hwi ▸ (mem_cutVerticesIn.mp i.2).1)
        exact ⟨⟨i.1, (mem_cutVerticesIn.mp i.2).1⟩,
          ⟨(p.map (G.induceHomOfLE hsub).toHom).copy rfl rfl⟩⟩
    have htau_ge : 2 ≤ genKVertexCoverNum (G.induce H'V) k := by
      refine two_le_genKVertexCoverNum_of_forall_erase_exists_connected_ge hk1 (by omega)
        hH'V_conn fun z ↦ ?_
      by_cases hz_cut : ∃ i : I, z.1 = i.1
      · obtain ⟨i₀, hzi₀⟩ := hz_cut
        let S_V : Set V := (B \ {i₀.1}) ∪ ⋃ i ∈ ({i₀}ᶜ : Set I), Y i
        let S : Set ↥H'V := {w : ↥H'V | w.1 ∈ S_V}
        refine ⟨S, fun hzS ↦ ?_, ?_, ?_⟩
        · rcases hzS with ⟨_, hne⟩ | hmem
          · exact hne hzi₀
          · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff,
              exists_prop] at hmem
            obtain ⟨i, _, hui⟩ := hmem
            exact Set.disjoint_left.mp attachmentSet_disjoint_block (hY_sub i hui)
              (hzi₀ ▸ (mem_cutVerticesIn.mp i₀.2).1)
        · have himg : Subtype.val '' S = S_V := by
            ext w
            simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
              exists_eq_right, S]
            refine ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨?_, hw⟩⟩
            rcases hw with ⟨hwB, _⟩ | hwY
            · exact Or.inl hwB
            · simp only [Set.mem_iUnion, exists_prop] at hwY
              obtain ⟨i, _, hiw⟩ := hwY
              exact Or.inr (Set.mem_iUnion.mpr ⟨i, hiw⟩)
          have hdisj_S : Disjoint (B \ {i₀.1}) (⋃ i ∈ ({i₀}ᶜ : Set I), Y i) := by
            refine hY_disj_B.mono Set.sdiff_subset ?_
            exact Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion Y i
          have hdisj_Yi : ({i₀}ᶜ : Set I).PairwiseDisjoint Y := fun a _ b _ hab ↦ hY_disj hab
          have hcard_U : (⋃ i ∈ ({i₀}ᶜ : Set I), Y i).ncard = s - b i₀ := by
            rw [(Set.toFinite _).ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj_Yi,
              finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
            have hfin_eq : (Set.toFinite ({i₀}ᶜ : Set I)).toFinset = Finset.univ.erase i₀ := by
              ext x; simp
            rw [hfin_eq]
            have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (Y i).ncard) (Finset.mem_univ i₀)
            have hsum_all : (∑ i : I, (Y i).ncard) = s := by
              calc ∑ i : I, (Y i).ncard = ∑ i : I, b i := Finset.sum_congr rfl fun i _ ↦ hY_card i
                _ = s := hs_eq
            rw [hY_card i₀, hsum_all] at h1
            omega
          have hcard_B_diff : (B \ {i₀.1}).ncard + 1 = B.ncard :=
            Set.ncard_sdiff_singleton_add_one (mem_cutVerticesIn.mp i₀.2).1 (Set.toFinite B)
          have hbi₀_sum := hb_sum i₀
          rw [show ∑ i : I, b i = s from hs_eq] at hbi₀_sum
          have hcard_SV : S_V.ncard ≥ k := by
            rw [Set.ncard_union_eq hdisj_S (Set.toFinite _) (Set.toFinite _), hcard_U]
            omega
          rwa [← Set.ncard_image_of_injective S Subtype.coe_injective, himg]
        · have hIso : (G.induce H'V).induce S ≃g G.induce S_V :=
            { toFun := fun w ↦ ⟨w.1.1, w.2⟩
              invFun := fun w ↦ ⟨⟨w.1, by
                rcases w.2 with hwB | hwY
                · exact Or.inl hwB.1
                · simp only [Set.mem_iUnion, exists_prop] at hwY
                  obtain ⟨i, _, hiw⟩ := hwY
                  exact Or.inr (Set.mem_iUnion.mpr ⟨i, hiw⟩)⟩, w.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          rw [hIso.connected_iff]
          refine induce_connected_of_forall_reachable Set.subset_union_left
            (hB.connected_compl_singleton ⟨i₀.1, (mem_cutVerticesIn.mp i₀.2).1⟩) ?_
          rintro u huS
          rcases huS with huB | huY
          · exact ⟨⟨u, huB⟩, Reachable.refl _⟩
          · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff,
              exists_prop] at huY
            obtain ⟨i, hii₀, hui⟩ := huY
            have hi_ne : i.1 ≠ i₀.1 := fun h ↦ hii₀ (Subtype.ext h)
            obtain ⟨p⟩ := (hY_conn i).preconnected ⟨i.1, Or.inr rfl⟩ ⟨u, Or.inl hui⟩
            have hsub : Y i ∪ {i.1} ⊆ S_V := by
              rintro w (hwY | hwi)
              · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hii₀, hwY⟩)
              · rw [Set.mem_singleton_iff] at hwi
                exact Or.inl ⟨hwi ▸ (mem_cutVerticesIn.mp i.2).1, hwi ▸ hi_ne⟩
            exact ⟨⟨i.1, (mem_cutVerticesIn.mp i.2).1, hi_ne⟩,
              ⟨(p.map (G.induceHomOfLE hsub).toHom).copy rfl rfl⟩⟩
      · by_cases hzB : z.1 ∈ B
        · refine ⟨{z}ᶜ, by simp, ?_, ?_⟩
          · have h1 : ({z}ᶜ : Set ↥H'V).ncard + 1 = Nat.card ↥H'V := by
              rw [Set.compl_eq_univ_sdiff,
                Set.ncard_sdiff_singleton_add_one (Set.mem_univ z) Set.finite_univ, Set.ncard_univ]
            have hbi₀_sum := hb_sum i₀
            rw [show ∑ i : I, b i = s from hs_eq] at hbi₀_sum
            omega
          · let S_V : Set V := H'V \ {z.1}
            have hIso : (G.induce H'V).induce ({z}ᶜ : Set ↥H'V) ≃g G.induce S_V :=
              { toFun := fun w ↦ ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩
                invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            rw [hIso.connected_iff]
            refine induce_connected_of_forall_reachable (B := B \ {z.1})
              (fun _ hw ↦ ⟨Or.inl hw.1, hw.2⟩)
              (hB.connected_compl_singleton ⟨z.1, hzB⟩) ?_
            rintro u ⟨huH', huz⟩
            rcases huH' with huB | huY
            · exact ⟨⟨u, huB, huz⟩, Reachable.refl _⟩
            · rw [Set.mem_iUnion] at huY
              obtain ⟨i, hui⟩ := huY
              have hiz : i.1 ≠ z.1 := fun h ↦ hz_cut ⟨i, h.symm⟩
              obtain ⟨p⟩ := (hY_conn i).preconnected ⟨i.1, Or.inr rfl⟩ ⟨u, Or.inl hui⟩
              have hsub : Y i ∪ {i.1} ⊆ S_V := by
                rintro w (hwY | hwi)
                · refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨i, hwY⟩), fun hwz ↦ ?_⟩
                  exact Set.disjoint_left.mp attachmentSet_disjoint_block (hY_sub i hwY)
                    (hwz ▸ hzB)
                · rw [Set.mem_singleton_iff] at hwi
                  exact ⟨Or.inl (hwi ▸ (mem_cutVerticesIn.mp i.2).1), hwi ▸ hiz⟩
              exact ⟨⟨i.1, (mem_cutVerticesIn.mp i.2).1, hiz⟩,
                ⟨(p.map (G.induceHomOfLE hsub).toHom).copy rfl rfl⟩⟩
        · have hzY : z.1 ∈ ⋃ i : I, Y i := by
            rcases z.2 with hzB' | hzY'
            · exact (hzB hzB').elim
            · exact hzY'
          rw [Set.mem_iUnion] at hzY
          obtain ⟨i₀, hzi₀⟩ := hzY
          let S_V : Set V := B ∪ ⋃ i ∈ ({i₀}ᶜ : Set I), Y i
          let S : Set ↥H'V := {w : ↥H'V | w.1 ∈ S_V}
          refine ⟨S, fun hzS ↦ ?_, ?_, ?_⟩
          · rcases hzS with hzB' | hmem
            · exact hzB hzB'
            · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff,
                exists_prop] at hmem
              obtain ⟨i, hii₀, hzi⟩ := hmem
              exact (hY_disj (fun h ↦ hii₀ h)).le_bot ⟨hzi, hzi₀⟩
          · have himg : Subtype.val '' S = S_V := by
              ext w
              simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
                exists_eq_right, S]
              refine ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨?_, hw⟩⟩
              rcases hw with hwB | hwY
              · exact Or.inl hwB
              · simp only [Set.mem_iUnion, exists_prop] at hwY
                obtain ⟨i, _, hiw⟩ := hwY
                exact Or.inr (Set.mem_iUnion.mpr ⟨i, hiw⟩)
            have hdisj_S : Disjoint B (⋃ i ∈ ({i₀}ᶜ : Set I), Y i) :=
              hY_disj_B.mono_right (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion Y i)
            have hdisj_Yi : ({i₀}ᶜ : Set I).PairwiseDisjoint Y := fun a _ b _ hab ↦ hY_disj hab
            have hcard_U : (⋃ i ∈ ({i₀}ᶜ : Set I), Y i).ncard = s - b i₀ := by
              rw [(Set.toFinite _).ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj_Yi,
                finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
              have hfin_eq : (Set.toFinite ({i₀}ᶜ : Set I)).toFinset = Finset.univ.erase i₀ := by
                ext x; simp
              rw [hfin_eq]
              have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (Y i).ncard) (Finset.mem_univ i₀)
              have hsum_all : (∑ i : I, (Y i).ncard) = s := by
                calc ∑ i : I, (Y i).ncard = ∑ i : I, b i := Finset.sum_congr rfl fun i _ ↦ hY_card i
                  _ = s := hs_eq
              rw [hY_card i₀, hsum_all] at h1
              omega
            have hbi₀_sum := hb_sum i₀
            rw [show ∑ i : I, b i = s from hs_eq] at hbi₀_sum
            have hcard_SV : S_V.ncard ≥ k := by
              rw [Set.ncard_union_eq hdisj_S (Set.toFinite _) (Set.toFinite _), hcard_U]
              omega
            rwa [← Set.ncard_image_of_injective S Subtype.coe_injective, himg]
          · have hIso : (G.induce H'V).induce S ≃g G.induce S_V :=
              { toFun := fun w ↦ ⟨w.1.1, w.2⟩
                invFun := fun w ↦ ⟨⟨w.1, by
                  rcases w.2 with hwB | hwY
                  · exact Or.inl hwB
                  · simp only [Set.mem_iUnion, exists_prop] at hwY
                    obtain ⟨i, _, hiw⟩ := hwY
                    exact Or.inr (Set.mem_iUnion.mpr ⟨i, hiw⟩)⟩, w.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            rw [hIso.connected_iff]
            refine induce_connected_of_forall_reachable Set.subset_union_left
              hB.isBlock.connected ?_
            rintro u huS
            rcases huS with huB | huY
            · exact ⟨⟨u, huB⟩, Reachable.refl _⟩
            · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff,
                exists_prop] at huY
              obtain ⟨i, hii₀, hui⟩ := huY
              obtain ⟨p⟩ := (hY_conn i).preconnected ⟨i.1, Or.inr rfl⟩ ⟨u, Or.inl hui⟩
              have hsub : Y i ∪ {i.1} ⊆ S_V := by
                rintro w (hwY | hwi)
                · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hii₀, hwY⟩)
                · rw [Set.mem_singleton_iff] at hwi
                  exact Or.inl (hwi ▸ (mem_cutVerticesIn.mp i.2).1)
              exact ⟨⟨i.1, (mem_cutVerticesIn.mp i.2).1⟩,
                ⟨(p.map (G.induceHomOfLE hsub).toHom).copy rfl rfl⟩⟩
    have heq : genKMatchingNum (G.induce H'V) k = genKVertexCoverNum (G.induce H'V) k :=
      (inClassJ_def G k).mp hG H'V
    omega

end

end Papers.arxiv_2611_11207
