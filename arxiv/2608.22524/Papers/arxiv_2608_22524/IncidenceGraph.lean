module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Baligacs, Bartłomiej Bosek, Paweł
   Putra, Marek Sokołowski, Anna Zych-Pawlewicz, "A tight lower bound for malicious online
   bipartite matching with limited recourse budget", arXiv:2608.22524,
   https://arxiv.org/abs/2608.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22524.Model
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Incidence Graph Construction and Augmenting-Path Distance Lower Bound (Section 3.1)

This module formalizes the incidence-graph construction (`def:matching_instance`), the dead-vertex
observation (`obs:dead_vertices`), and the augmenting-path distance lower bound
(`lem:paths_incidence_graph`) from Section 3.1 of Baligács, Bosek, Putra, Sokołowski, and
Zych-Pawlewicz (`arXiv:2608.22524`).

## Main definitions

- `chordFinset`: the set `D = E(G) \ E(H)` of chords outside a Hamiltonian cycle `H`.
- `incidenceBipartiteGraph`: the bipartite graph `B` of Definition 4 (`def:matching_instance`).
- `edgeSetEdist`: minimum graph distance (`ℕ∞`) between endpoints of two edge sets.

## Main results

- `incidenceBipartiteGraph_hasPerfectMatching`: `B` admits a perfect matching.
- `obs_dead_vertices`: Observation (`obs:dead_vertices`).
- `lem_paths_incidence_graph`: Lemma (`lem:paths_incidence_graph`).
-/

public section

namespace Papers.arxiv_2608_22524

open Finset SimpleGraph

/-! ### Chord sets and the incidence-graph construction (`def:matching_instance`) -/

/-- The finite set of chords `D = E(G) \ E(H)` of `G` with respect to a Hamiltonian cycle `H`. -/
def chordFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (H : G.Walk a a) :
    Finset (Sym2 V) :=
  G.edgeFinset \ H.edges.toFinset

/-- Membership characterization for `chordFinset G H`. -/
theorem mem_chordFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (H : G.Walk a a) {e : Sym2 V} :
    e ∈ chordFinset G H ↔ e ∈ G.edgeSet ∧ e ∉ H.edges := by
  simp [chordFinset]

/-- Every chord belongs to the edge set of `G`. -/
theorem chordFinset_subset_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (H : G.Walk a a) :
    chordFinset G H ⊆ G.edgeFinset :=
  Finset.sdiff_subset

/-- The number of edges of `G` equals `|V| + |D|`. -/
theorem card_edgeFinset_eq_card_add_card_chordFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    (hH : H.IsHamiltonianCycle) :
    G.edgeFinset.card = Fintype.card V + (chordFinset G H).card := by
  have hsub : H.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact H.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hlen : H.length = Fintype.card V :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hH).2
  have hcardH : H.edges.toFinset.card = Fintype.card V := by
    rw [List.toFinset_card_of_nodup hH.isCycle.edges_nodup, SimpleGraph.Walk.length_edges, hlen]
  have hcard_le : H.edges.toFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  rw [chordFinset, Finset.card_sdiff_of_subset hsub, hcardH]
  omega

/-- **Definition (`def:matching_instance`)**: Given a Hamiltonian graph `G` with cycle `H`,
the bipartite graph `B` has server set `S = E(G)` and client set `C = V ⊕ D`, where each
vertex-client `Sum.inl v` is adjacent to every server `s_e` with `v ∈ e`, and each
chord-client `Sum.inr d` is adjacent only to `s_d`. -/
def incidenceBipartiteGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (H : G.Walk a a) :
    BipartiteGraph G.edgeFinset (V ⊕ chordFinset G H) where
  adj s c := match c with
    | .inl v => v ∈ s.val
    | .inr d => s.val = d.val

@[simp]
theorem incidenceBipartiteGraph_adj_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (H : G.Walk a a)
    (s : G.edgeFinset) (v : V) :
    (incidenceBipartiteGraph G H).adj s (.inl v) ↔ v ∈ s.val :=
  Iff.rfl

@[simp]
theorem incidenceBipartiteGraph_adj_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (H : G.Walk a a)
    (s : G.edgeFinset) (d : chordFinset G H) :
    (incidenceBipartiteGraph G H).adj s (.inr d) ↔ s.val = d.val :=
  Iff.rfl

/-- Lift a chord `d ∈ chordFinset G H` to its corresponding server in `G.edgeFinset`. -/
def chordServer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    (d : chordFinset G H) : G.edgeFinset :=
  ⟨d.val, chordFinset_subset_edgeFinset G H d.property⟩

@[simp]
theorem chordServer_val {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    (d : chordFinset G H) : (chordServer d).val = d.val := by
  simp [chordServer]

/-- Every incidence graph `B` constructed from a Hamiltonian graph `G` admits a perfect matching
(matching each chord-client `c_d` to `s_d` and each vertex-client `c_v` to its outgoing edge
along the Hamiltonian cycle `H`). -/
theorem incidenceBipartiteGraph_hasPerfectMatching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    (hH : H.IsHamiltonianCycle) :
    ∃ P : Finset (G.edgeFinset × (V ⊕ chordFinset G H)),
      IsPerfectMatching (incidenceBipartiteGraph G H) P := by
  have hcyc : H.IsCycle := hH.isCycle
  have hpos : 0 < H.length := by
    have := hcyc.three_le_length
    omega
  have hmem_vert : ∀ v : V, ∃ i : Fin H.length, H.getVert i.val = v := by
    intro v
    have hv : v ∈ H.support :=
      (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mp hH).2 v
    obtain ⟨n, hnv, hnle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hlt : n < H.length
    · exact ⟨⟨n, hlt⟩, hnv⟩
    · have hneq : n = H.length := by omega
      subst hneq
      rw [SimpleGraph.Walk.getVert_length] at hnv
      exact ⟨⟨0, hpos⟩, by simpa using hnv⟩
  have hget_inj : Function.Injective (fun i : Fin H.length ↦ H.getVert i.val) := by
    intro i j hij
    have h1 : i.val ≤ H.length - 1 := by omega
    have h2 : j.val ≤ H.length - 1 := by omega
    exact Fin.ext (hcyc.getVert_injOn' h1 h2 hij)
  let edgeAt : Fin H.length → G.edgeFinset := fun i ↦
    ⟨H.edges[i.val]'(by rw [SimpleGraph.Walk.length_edges]; exact i.isLt), by
      rw [SimpleGraph.mem_edgeFinset]
      exact H.edges_subset_edgeSet (List.getElem_mem _)⟩
  have hedgeAt_eq : ∀ i : Fin H.length,
      (edgeAt i).val = s(H.getVert i.val, H.getVert (i.val + 1)) := by
    intro i
    simp [edgeAt, SimpleGraph.Walk.getElem_edges]
  have hedgeAt_inj : Function.Injective edgeAt := by
    intro i j hij
    have hval : H.edges[i.val]'(by rw [SimpleGraph.Walk.length_edges]; exact i.isLt) =
        H.edges[j.val]'(by rw [SimpleGraph.Walk.length_edges]; exact j.isLt) :=
      congrArg Subtype.val hij
    have hinj := List.nodup_iff_injective_getElem.mp hcyc.edges_nodup
    have hfin : (⟨i.val, by rw [SimpleGraph.Walk.length_edges]; exact i.isLt⟩ :
        Fin H.edges.length) =
        ⟨j.val, by rw [SimpleGraph.Walk.length_edges]; exact j.isLt⟩ := hinj hval
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  let Pv : Finset (G.edgeFinset × (V ⊕ chordFinset G H)) :=
    Finset.univ.image (fun i : Fin H.length ↦ (edgeAt i, Sum.inl (H.getVert i.val)))
  let Pd : Finset (G.edgeFinset × (V ⊕ chordFinset G H)) :=
    Finset.univ.image (fun d : chordFinset G H ↦ (chordServer d, Sum.inr d))
  let P := Pv ∪ Pd
  have hdisj_srv : ∀ (i : Fin H.length) (d : chordFinset G H), edgeAt i ≠ chordServer d := by
    intro i d heq
    have hmemH : (edgeAt i).val ∈ H.edges.toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    have hnotH : (chordServer d).val ∉ H.edges.toFinset := by
      rw [chordServer_val]
      exact (Finset.mem_sdiff.mp d.property).2
    exact hnotH (heq ▸ hmemH)
  have hP_match : IsMatching (incidenceBipartiteGraph G H) P := by
    refine IsMatching.mk ?_ ?_ ?_
    · intro e he
      rcases mem_union.mp he with hv | hd
      · rcases mem_image.mp hv with ⟨i, _, rfl⟩
        simp only [incidenceBipartiteGraph_adj_inl, hedgeAt_eq, Sym2.mem_iff, true_or]
      · rcases mem_image.mp hd with ⟨d, _, rfl⟩
        simp
    · intro e₁ h₁ e₂ h₂ hfst
      rcases mem_union.mp h₁ with h1 | h1 <;> rcases mem_union.mp h₂ with h2 | h2
      · rcases mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases mem_image.mp h2 with ⟨j, _, rfl⟩
        have hij := hedgeAt_inj hfst
        subst hij; rfl
      · rcases mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases mem_image.mp h2 with ⟨d, _, rfl⟩
        exact (hdisj_srv i d hfst).elim
      · rcases mem_image.mp h1 with ⟨d, _, rfl⟩
        rcases mem_image.mp h2 with ⟨i, _, rfl⟩
        exact (hdisj_srv i d hfst.symm).elim
      · rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩
        rcases mem_image.mp h2 with ⟨d₂, _, rfl⟩
        have hveq : d₁.val = d₂.val := by
          have := congrArg Subtype.val hfst
          simpa [chordServer_val] using this
        have hd : d₁ = d₂ := Subtype.ext hveq
        subst hd; rfl
    · intro e₁ h₁ e₂ h₂ hsnd
      rcases mem_union.mp h₁ with h1 | h1 <;> rcases mem_union.mp h₂ with h2 | h2
      · rcases mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases mem_image.mp h2 with ⟨j, _, rfl⟩
        have hij := hget_inj (Sum.inl.inj hsnd)
        subst hij; rfl
      · rcases mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases mem_image.mp h2 with ⟨d, _, rfl⟩
        simp at hsnd
      · rcases mem_image.mp h1 with ⟨d, _, rfl⟩
        rcases mem_image.mp h2 with ⟨i, _, rfl⟩
        simp at hsnd
      · rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩
        rcases mem_image.mp h2 with ⟨d₂, _, rfl⟩
        have hd := Sum.inr.inj hsnd
        subst hd; rfl
  have hP_clients : matchedClients P = Finset.univ := by
    ext c
    simp only [mem_matchedClients, mem_univ, iff_true]
    cases c with
    | inl v =>
      obtain ⟨i, hi⟩ := hmem_vert v
      exact ⟨edgeAt i, mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, by simp [hi]⟩)⟩
    | inr d =>
      exact ⟨chordServer d, mem_union_right _ (mem_image.mpr ⟨d, mem_univ d, rfl⟩)⟩
  have hP_servers : matchedServers P = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hP_match.card_matchedServers, ← hP_match.card_matchedClients, hP_clients,
      Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    exact (card_edgeFinset_eq_card_add_card_chordFinset G hH).symm
  exact ⟨P, IsPerfectMatching.mk hP_match hP_servers hP_clients⟩

/-! ### Dead vertices (`obs:dead_vertices`) -/

/-- **Observation (`obs:dead_vertices`)**: Let `c` be a previously revealed client whose unique
neighbor in `B_t` is server `s`. Then with respect to any maximum matching `M` of `B_{t-1}`,
no augmenting path in `B_t` starting at a newly arrived client `c_t ≠ c` can pass through
either `s` or `c`. -/
theorem obs_dead_vertices {S C : Type*} [DecidableEq S] [DecidableEq C]
    {B_t : BipartiteGraph S C} {c_t c : C} {s : S} {M : Finset (S × C)}
    (hM : IsMaxMatching (B_t.restrictClients {x | x ≠ c_t}) M)
    (hc_ne : c ≠ c_t) (hunique : ∀ s', B_t.adj s' c ↔ s' = s)
    {p : List (S × C)} (hp : IsAugmentingPath B_t M c_t p) :
    s ∉ p.map Prod.fst ∧ c ∉ p.map Prod.snd := by
  have hc_not : c ∉ p.map Prod.snd := by
    intro hc_mem
    rcases List.mem_map.mp hc_mem with ⟨e, hep, rfl⟩
    rw [List.mem_iff_getElem] at hep
    rcases hep with ⟨i, hi, rfl⟩
    cases i with
    | zero =>
      have h0 : (p[0]'hi).2 = c_t := by
        rw [← List.head_eq_getElem hp.ne_nil, hp.head_client]
      exact hc_ne h0
    | succ j =>
      have hprevM : ((p[j]'(Nat.lt_of_succ_lt hi)).1, (p[j + 1]'hi).2) ∈ M :=
        List.isChain_iff_getElem.mp hp.chain j hi
      have hadj1 : B_t.adj (p[j]'(Nat.lt_of_succ_lt hi)).1 (p[j + 1]'hi).2 :=
        (BipartiteGraph.restrictClients_adj _ _ _ _).mp (hM.isMatching.adj_of_mem hprevM) |>.2
      have hadj2 : B_t.adj (p[j + 1]'hi).1 (p[j + 1]'hi).2 :=
        hp.adj _ (List.getElem_mem hi)
      have hs1 : (p[j]'(Nat.lt_of_succ_lt hi)).1 = s := (hunique _).mp hadj1
      have hs2 : (p[j + 1]'hi).1 = s := (hunique _).mp hadj2
      have hinj := List.nodup_iff_injective_getElem.mp hp.nodup_servers
      have hfin : (⟨j, by simp [Nat.lt_of_succ_lt hi]⟩ : Fin (p.map Prod.fst).length) =
          ⟨j + 1, by simp [hi]⟩ :=
        hinj (by simp [hs1, hs2])
      have hidx : j = j + 1 := congrArg Fin.val hfin
      omega
  refine ⟨?_, hc_not⟩
  intro hs_mem
  rcases List.mem_map.mp hs_mem with ⟨e, hep, rfl⟩
  rw [List.mem_iff_getElem] at hep
  rcases hep with ⟨j, hj, rfl⟩
  by_cases hsM : (p[j]'hj).1 ∈ matchedServers M
  · rcases mem_matchedServers.mp hsM with ⟨c', hc'M⟩
    have hj_lt : j + 1 < p.length := by
      by_contra hge
      have hj_last : j = p.length - 1 := by omega
      apply hp.last_unmatched
      rw [List.getLast_eq_getElem]
      simpa [hj_last] using hsM
    have hnextM : ((p[j]'hj).1, (p[j + 1]'hj_lt).2) ∈ M :=
      List.isChain_iff_getElem.mp hp.chain j hj_lt
    have hc'_eq : c' = (p[j + 1]'hj_lt).2 := hM.isMatching.eq_right hc'M hnextM
    have hc_ne_c' : c ≠ c' := by
      intro heq
      apply hc_not
      rw [heq, hc'_eq]
      exact List.mem_map.mpr ⟨p[j + 1]'hj_lt, List.getElem_mem hj_lt, rfl⟩
    have hc_unmatched : c ∉ matchedClients M := by
      intro hmem
      rcases mem_matchedClients.mp hmem with ⟨s', hs'M⟩
      have hadj' : B_t.adj s' c :=
        ((BipartiteGraph.restrictClients_adj _ _ _ _).mp (hM.isMatching.adj_of_mem hs'M)).2
      have hs'_eq : s' = (p[j]'hj).1 := (hunique s').mp hadj'
      exact hc_ne_c' (hM.isMatching.eq_right (hs'_eq ▸ hs'M) hc'M)
    let q : List (S × C) := ((p[j]'hj).1, c) :: p.drop (j + 1)
    have hdrop_ne : p.drop (j + 1) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp at this
      omega
    have hq_ne : q ≠ [] := List.cons_ne_nil _ _
    have hdrop_getLast : (p.drop (j + 1)).getLast hdrop_ne = p.getLast hp.ne_nil :=
      List.getLast_drop hdrop_ne
    have hq_last : q.getLast hq_ne = p.getLast hp.ne_nil := by
      simp [q, List.getLast_cons hdrop_ne, hdrop_getLast]
    have hdrop_head : (p.drop (j + 1)).head hdrop_ne = p[j + 1]'hj_lt := by
      rw [List.head_eq_getElem, List.getElem_drop]
    have hq_aug : IsAugmentingPath (B_t.restrictClients {x | x ≠ c_t}) M c q := by
      refine
        { ne_nil := hq_ne
          head_client := rfl
          head_unmatched := hc_unmatched
          last_unmatched := by rw [hq_last]; exact hp.last_unmatched
          adj := ?_
          chain := ?_
          nodup_servers := ?_
          nodup_clients := ?_ }
      · intro x hx
        rw [BipartiteGraph.restrictClients_adj]
        rcases List.mem_cons.mp hx with rfl | hxd
        · exact ⟨hc_ne, (hunique _).mpr rfl⟩
        · rw [List.mem_iff_getElem] at hxd
          rcases hxd with ⟨r, hr, rfl⟩
          rw [List.getElem_drop]
          have hr' : j + 1 + r < p.length := by
            simp only [List.length_drop] at hr
            omega
          refine ⟨?_, hp.adj _ (List.getElem_mem hr')⟩
          intro hceq
          have h0 : (p[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.succ_le_of_lt hj_lt))).2 =
              c_t := by
            rw [← List.head_eq_getElem hp.ne_nil, hp.head_client]
          have hinj := List.nodup_iff_injective_getElem.mp hp.nodup_clients
          have hfin : (⟨j + 1 + r, by simp [hr']⟩ : Fin (p.map Prod.snd).length) =
              ⟨0, by simp [Nat.pos_of_ne_zero (List.length_pos_iff.mpr hp.ne_nil).ne']⟩ :=
            hinj (by simp [hceq, h0])
          have hidx : j + 1 + r = 0 := congrArg Fin.val hfin
          omega
      · rw [List.isChain_cons]
        refine ⟨?_, hp.chain.drop (j + 1)⟩
        intro y hy
        rw [List.head?_eq_some_head hdrop_ne, Option.mem_def, Option.some.injEq] at hy
        rw [← hy, hdrop_head]
        exact hnextM
      · simp only [q, List.map_cons, List.nodup_cons]
        refine ⟨?_, (hp.nodup_servers.sublist ((List.drop_sublist (j + 1) p).map Prod.fst))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨x, hxd, hxfst⟩
        rw [List.mem_iff_getElem] at hxd
        rcases hxd with ⟨r, hr, rfl⟩
        rw [List.getElem_drop] at hxfst
        have hr' : j + 1 + r < p.length := by
          simp only [List.length_drop] at hr
          omega
        have hinj := List.nodup_iff_injective_getElem.mp hp.nodup_servers
        have hfin : (⟨j + 1 + r, by simp [hr']⟩ : Fin (p.map Prod.fst).length) =
            ⟨j, by simp [hj]⟩ :=
          hinj (by simpa using hxfst)
        have hidx : j + 1 + r = j := congrArg Fin.val hfin
        omega
      · simp only [q, List.map_cons, List.nodup_cons]
        refine ⟨?_, (hp.nodup_clients.sublist ((List.drop_sublist (j + 1) p).map Prod.snd))⟩
        intro hmem
        exact hc_not (((List.drop_sublist (j + 1) p).map Prod.snd).subset hmem)
    have hbig := hq_aug.isMatching_augment hM.isMatching
    have hcard := hq_aug.card_augment hM.isMatching
    have hle := hM.card_le hbig
    omega
  · have hc_unmatched : c ∉ matchedClients M := by
      intro hmem
      rcases mem_matchedClients.mp hmem with ⟨s', hs'M⟩
      have hadj' : B_t.adj s' c :=
        ((BipartiteGraph.restrictClients_adj _ _ _ _).mp (hM.isMatching.adj_of_mem hs'M)).2
      have hs'_eq : s' = (p[j]'hj).1 := (hunique s').mp hadj'
      exact hsM (mem_matchedServers.mpr ⟨c, hs'_eq ▸ hs'M⟩)
    let M' := insert ((p[j]'hj).1, c) M
    have hnotmem : ((p[j]'hj).1, c) ∉ M := fun h ↦ hsM (mem_matchedServers.mpr ⟨c, h⟩)
    have hM'_match : IsMatching (B_t.restrictClients {x | x ≠ c_t}) M' := by
      refine IsMatching.mk ?_ ?_ ?_
      · intro x hx
        rcases mem_insert.mp hx with rfl | hxM
        · exact (BipartiteGraph.restrictClients_adj _ _ _ _).mpr ⟨hc_ne, (hunique _).mpr rfl⟩
        · exact hM.isMatching.adj_of_mem_pair hxM
      · intro x₁ h₁ x₂ h₂ hfst
        rcases mem_insert.mp h₁ with rfl | h1 <;> rcases mem_insert.mp h₂ with rfl | h2
        · rfl
        · exact (hsM (mem_matchedServers.mpr ⟨x₂.2, hfst ▸ h2⟩)).elim
        · exact (hsM (mem_matchedServers.mpr ⟨x₁.2, hfst.symm ▸ h1⟩)).elim
        · exact hM.isMatching.eq_right_of_fst_eq h1 h2 hfst
      · intro x₁ h₁ x₂ h₂ hsnd
        rcases mem_insert.mp h₁ with rfl | h1 <;> rcases mem_insert.mp h₂ with rfl | h2
        · rfl
        · rcases x₂ with ⟨s₂, c₂⟩
          have hc₂ : c₂ = c := hsnd.symm
          exact (hc_unmatched (mem_matchedClients.mpr ⟨s₂, hc₂ ▸ h2⟩)).elim
        · rcases x₁ with ⟨s₁, c₁⟩
          have hc₁ : c₁ = c := hsnd
          exact (hc_unmatched (mem_matchedClients.mpr ⟨s₁, hc₁ ▸ h1⟩)).elim
        · exact hM.isMatching.eq_left_of_snd_eq h1 h2 hsnd
    have hle := hM.card_le hM'_match
    rw [Finset.card_insert_of_notMem hnotmem] at hle
    omega

/-! ### Edge-set distance and augmenting-path lower bound (`lem:paths_incidence_graph`) -/

/-- Minimum graph distance (`ℕ∞`) in `G'` between endpoints of edges in `E₁` and edges in `E₂`. -/
noncomputable def edgeSetEdist {V : Type*} (G' : SimpleGraph V) (E₁ E₂ : Set (Sym2 V)) : ℕ∞ :=
  ⨅ (e₁ ∈ E₁) (e₂ ∈ E₂) (u : V) (_ : u ∈ e₁) (v : V) (_ : v ∈ e₂), G'.edist u v

/-- Upper bound on `edgeSetEdist` from any pair of incident vertices. -/
theorem edgeSetEdist_le {V : Type*} {G' : SimpleGraph V} {E₁ E₂ : Set (Sym2 V)}
    {e₁ e₂ : Sym2 V} {u v : V} (he₁ : e₁ ∈ E₁) (he₂ : e₂ ∈ E₂) (hu : u ∈ e₁) (hv : v ∈ e₂) :
    edgeSetEdist G' E₁ E₂ ≤ G'.edist u v := by
  unfold edgeSetEdist
  exact iInf₂_le_of_le e₁ he₁ <| iInf₂_le_of_le e₂ he₂ <| iInf₂_le_of_le u hu <|
    iInf₂_le v hv

/-- Characterization of lower bounds on `edgeSetEdist`. -/
theorem le_edgeSetEdist_iff {V : Type*} {G' : SimpleGraph V} {E₁ E₂ : Set (Sym2 V)} {n : ℕ∞} :
    n ≤ edgeSetEdist G' E₁ E₂ ↔
      ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, ∀ u ∈ e₁, ∀ v ∈ e₂, n ≤ G'.edist u v := by
  simp [edgeSetEdist]

/-- Every edge has distance `0` to itself. -/
theorem edgeSetEdist_self_eq_zero {V : Type*} {G' : SimpleGraph V} {e : Sym2 V} :
    edgeSetEdist G' {e} {e} = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [← nonpos_iff_eq_zero]
    exact (edgeSetEdist_le rfl rfl (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u v)).trans
      (by simp)

private theorem edist_le_one_of_mem_edgeSet {V : Type*} {G' : SimpleGraph V}
    {e : Sym2 V} {u v : V} (he : e ∈ G'.edgeSet) (hu : u ∈ e) (hv : v ∈ e) :
    G'.edist u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · induction e using Sym2.ind with
    | _ a b =>
      have hadj : G'.Adj a b := he
      rw [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · rw [SimpleGraph.edist_le_one_iff_adj_or_eq]; exact Or.inl hadj
      · rw [SimpleGraph.edist_le_one_iff_adj_or_eq]; exact Or.inl hadj.symm
      · exact (huv rfl).elim

/-- **Lemma (`lem:paths_incidence_graph`)**: Upon arrival of chord-client `c_{d_i}` after all
vertex-clients and chord-clients in `D' = {d_1, ..., d_{i-1}} ⊆ D` have been revealed, let `M`
be a maximum matching of `B_{t-1}` and let `E' ⊆ E(G) \ D'` be the set of edges whose servers
are unmatched in `M`. Then every augmenting path `p` from `c_{d_i}` in `B_t` with respect to `M`
has edge length at least `2 * edgeSetEdist (G.deleteEdges D') {d_i} E' + 1`. -/
theorem lem_paths_incidence_graph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    {D' : Finset (Sym2 V)} (hD' : D' ⊆ chordFinset G H)
    {d_i : chordFinset G H} (hdi_not : d_i.val ∉ D')
    {M : Finset (G.edgeFinset × (V ⊕ chordFinset G H))}
    (hM : IsMaxMatching
      ((incidenceBipartiteGraph G H).restrictClients
        {c | (∃ v : V, c = .inl v) ∨ ∃ d : chordFinset G H, c = .inr d ∧ d.val ∈ D'}) M)
    {p : List (G.edgeFinset × (V ⊕ chordFinset G H))}
    (hp : IsAugmentingPath
      ((incidenceBipartiteGraph G H).restrictClients
        {c | (∃ v : V, c = .inl v) ∨ ∃ d : chordFinset G H,
          c = .inr d ∧ (d.val ∈ D' ∨ d = d_i)})
      M (.inr d_i) p) :
    2 * edgeSetEdist (G.deleteEdges (D' : Set (Sym2 V))) {d_i.val}
      {e' ∈ G.edgeSet \ (D' : Set (Sym2 V)) |
        ∃ s : G.edgeFinset, s.val = e' ∧ s ∉ matchedServers M} + 1 ≤
      (pathEdgeLength p : ℕ∞) := by
  let B_t := (incidenceBipartiteGraph G H).restrictClients
    {c | (∃ v : V, c = .inl v) ∨ ∃ d : chordFinset G H,
      c = .inr d ∧ (d.val ∈ D' ∨ d = d_i)}
  let G' := G.deleteEdges (D' : Set (Sym2 V))
  let E' : Set (Sym2 V) :=
    {e' ∈ G.edgeSet \ (D' : Set (Sym2 V)) |
      ∃ s : G.edgeFinset, s.val = e' ∧ s ∉ matchedServers M}
  have hprev_eq : B_t.restrictClients {x | x ≠ .inr d_i} =
      (incidenceBipartiteGraph G H).restrictClients
        {c | (∃ v : V, c = .inl v) ∨ ∃ d : chordFinset G H, c = .inr d ∧ d.val ∈ D'} := by
    ext s c
    simp only [B_t, BipartiteGraph.restrictClients_adj, Set.mem_ofPred_eq]
    cases c with
    | inl v => simp
    | inr d =>
      constructor
      · rintro ⟨hne, ⟨⟨_, h⟩ | ⟨d', heq, hmem | rfl⟩, hadj⟩⟩
        · simp at h
        · rcases Sum.inr.inj heq with rfl
          exact ⟨Or.inr ⟨d, rfl, hmem⟩, hadj⟩
        · exact (hne heq).elim
      · rintro ⟨⟨_, h⟩ | ⟨d', heq, hmem⟩, hadj⟩
        · simp at h
        · rcases Sum.inr.inj heq with rfl
          refine ⟨fun h ↦ hdi_not ((Sum.inr.inj h) ▸ hmem), Or.inr ⟨d, rfl, Or.inl hmem⟩, hadj⟩
  have hM' : IsMaxMatching (B_t.restrictClients {x | x ≠ .inr d_i}) M := hprev_eq ▸ hM
  have hdead : ∀ d : chordFinset G H, d.val ∈ D' →
      chordServer d ∉ p.map Prod.fst ∧ Sum.inr d ∉ p.map Prod.snd := by
    intro d hdD'
    have hne : (Sum.inr d : V ⊕ chordFinset G H) ≠ .inr d_i := fun h ↦
      hdi_not ((Sum.inr.inj h) ▸ hdD')
    have hunique : ∀ s', B_t.adj s' (.inr d) ↔ s' = chordServer d := by
      intro s'
      simp only [B_t, BipartiteGraph.restrictClients_adj, incidenceBipartiteGraph_adj_inr,
        Set.mem_ofPred_eq, Subtype.ext_iff, chordServer_val]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨Or.inr ⟨d, rfl, Or.inl hdD'⟩, h⟩
    exact obs_dead_vertices hM' hne hunique hp
  have hs_edgeG' : ∀ (r : ℕ) (hr : r < p.length), (p[r]'hr).1.val ∈ G'.edgeSet := by
    intro r hr
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨SimpleGraph.mem_edgeFinset.mp (p[r]'hr).1.property, ?_⟩
    intro hmemD'
    let d : chordFinset G H := ⟨(p[r]'hr).1.val, hD' hmemD'⟩
    apply (hdead d hmemD').1
    exact List.mem_map.mpr ⟨p[r]'hr, List.getElem_mem hr, Subtype.ext rfl⟩
  have hp0_pos : 0 < p.length := List.length_pos_iff.mpr hp.ne_nil
  have hp0_c : (p[0]'hp0_pos).2 = .inr d_i := by
    rw [← List.head_eq_getElem hp.ne_nil, hp.head_client]
  have hp0_s : (p[0]'hp0_pos).1.val = d_i.val := by
    have hadj := ((BipartiteGraph.restrictClients_adj _ _ _ _).mp
      (hp.adj _ (List.getElem_mem hp0_pos))).2
    rw [hp0_c] at hadj
    exact hadj
  have hlast_E' : (p[p.length - 1]'(Nat.sub_lt hp0_pos Nat.one_pos)).1.val ∈ E' := by
    have hge : (p[p.length - 1]'(Nat.sub_lt hp0_pos Nat.one_pos)).1.val ∈ G'.edgeSet :=
      hs_edgeG' _ _
    rw [SimpleGraph.edgeSet_deleteEdges] at hge
    refine ⟨hge, (p[p.length - 1]'(Nat.sub_lt hp0_pos Nat.one_pos)).1, rfl, ?_⟩
    rw [← List.getLast_eq_getElem hp.ne_nil]
    exact hp.last_unmatched
  have hclient_inl : ∀ (r : ℕ) (hr0 : 0 < r) (hr : r < p.length),
      ∃ v : V, (p[r]'hr).2 = .inl v := by
    intro r hr0 hr
    cases hc : (p[r]'hr).2 with
    | inl v => exact ⟨v, rfl⟩
    | inr d =>
      exfalso
      have hmem := ((BipartiteGraph.restrictClients_adj _ _ _ _).mp
        (hp.adj _ (List.getElem_mem hr))).1
      rw [hc] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨d', heq, hd'D' | rfl⟩
      · simp at h
      · rcases Sum.inr.inj heq with rfl
        exact (hdead d hd'D').2 (List.mem_map.mpr ⟨p[r]'hr, List.getElem_mem hr, hc⟩)
      · rcases Sum.inr.inj heq with rfl
        have hinj := List.nodup_iff_injective_getElem.mp hp.nodup_clients
        have hfin : (⟨r, by simp [hr]⟩ : Fin (p.map Prod.snd).length) =
            ⟨0, by simp [hp0_pos]⟩ := hinj (by simp [hc, hp0_c])
        have : r = 0 := congrArg Fin.val hfin
        omega
  by_cases hlen1 : p.length = 1
  · have hdi_in_E' : d_i.val ∈ E' := by
      have h0eq : p.length - 1 = 0 := by omega
      have heq : (p[0]'hp0_pos).1.val =
          (p[p.length - 1]'(Nat.sub_lt hp0_pos Nat.one_pos)).1.val := by
        simp [h0eq]
      rw [← hp0_s, heq]
      exact hlast_E'
    have hdist0 : edgeSetEdist G' {d_i.val} E' = 0 := by
      rw [← nonpos_iff_eq_zero]
      obtain ⟨u, w, hdi_eq⟩ : ∃ u w, d_i.val = s(u, w) := by
        induction d_i.val using Sym2.ind with | _ u w => exact ⟨u, w, rfl⟩
      have hu : u ∈ d_i.val := by rw [hdi_eq]; exact Sym2.mem_mk_left u w
      have := edgeSetEdist_le (G' := G') (E₁ := {d_i.val}) (E₂ := E')
        (e₁ := d_i.val) (e₂ := d_i.val) (u := u) (v := u) rfl hdi_in_E' hu hu
      simpa using this
    rw [hdist0, pathEdgeLength_eq, hlen1]
    simp
  · have hlen2 : 2 ≤ p.length := by omega
    let ℓ := p.length - 1
    have hℓ_pos : 1 ≤ ℓ := by omega
    have hv_step : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r < p.length),
        ∃ v : V, (p[r]'hr).2 = .inl v ∧ v ∈ (p[r]'hr).1.val ∧
          v ∈ (p[r - 1]'(by omega)).1.val := by
      intro r hr1 hr
      obtain ⟨v, hv⟩ := hclient_inl r (by omega) hr
      refine ⟨v, hv, ?_, ?_⟩
      · have hadj := ((BipartiteGraph.restrictClients_adj _ _ _ _).mp
          (hp.adj _ (List.getElem_mem hr))).2
        rw [hv] at hadj
        exact hadj
      · have hr' : (r - 1) + 1 < p.length := by omega
        have hch := List.isChain_iff_getElem.mp hp.chain (r - 1) hr'
        have hidx : (r - 1) + 1 = r := by omega
        have hadj := ((BipartiteGraph.restrictClients_adj _ _ _ _).mp
          (hM.isMatching.adj_of_mem hch)).2
        simp only [hidx, hv, incidenceBipartiteGraph_adj_inl] at hadj
        exact hadj
    have hind : ∀ (k : ℕ) (hk : 1 + k < p.length),
        ∃ v₁ vk : V, (p[1]'(by omega)).2 = .inl v₁ ∧ (p[1 + k]'hk).2 = .inl vk ∧
          G'.edist v₁ vk ≤ (k : ℕ∞) := by
      intro k
      induction k with
      | zero =>
        intro hk
        obtain ⟨v₁, hv₁, _, _⟩ := hv_step 1 le_rfl hk
        exact ⟨v₁, v₁, hv₁, hv₁, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨v₁, vk, hv₁, hvk, hdist⟩ := ih (by omega)
        obtain ⟨vk', hvk', _, hvk'_prev⟩ := hv_step (1 + (k + 1)) (by omega) hk
        have hvk_in : vk ∈ (p[1 + k]'(by omega)).1.val := by
          have hadj := ((BipartiteGraph.restrictClients_adj _ _ _ _).mp
            (hp.adj _ (List.getElem_mem (by omega : 1 + k < p.length)))).2
          rw [hvk] at hadj
          exact hadj
        have hvk'_in : vk' ∈ (p[1 + k]'(by omega)).1.val := by
          simpa [show 1 + (k + 1) - 1 = 1 + k by omega] using hvk'_prev
        have hstep : G'.edist vk vk' ≤ 1 :=
          edist_le_one_of_mem_edgeSet (hs_edgeG' (1 + k) (by omega)) hvk_in hvk'_in
        refine ⟨v₁, vk', hv₁, hvk', ?_⟩
        calc
          G'.edist v₁ vk' ≤ G'.edist v₁ vk + G'.edist vk vk' := SimpleGraph.edist_triangle
          _ ≤ (k : ℕ∞) + 1 := add_le_add hdist hstep
          _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    have hℓ_lt : 1 + (ℓ - 1) < p.length := by omega
    obtain ⟨v₁, vℓ, hv₁, hvℓ, hdist⟩ := hind (ℓ - 1) hℓ_lt
    obtain ⟨v₁', hv₁', _, hv₁'_prev⟩ := hv_step 1 le_rfl (by omega)
    have hv₁_eq : v₁ = v₁' := Sum.inl.inj (hv₁.symm.trans hv₁')
    have hv₁_mem : v₁ ∈ d_i.val := by
      rw [hv₁_eq, ← hp0_s]
      exact hv₁'_prev
    have hvℓ_mem : vℓ ∈ (p[p.length - 1]'(Nat.sub_lt hp0_pos Nat.one_pos)).1.val := by
      have hadj := ((BipartiteGraph.restrictClients_adj _ _ _ _).mp
        (hp.adj _ (List.getElem_mem hℓ_lt))).2
      rw [hvℓ] at hadj
      have hidx : 1 + (ℓ - 1) = p.length - 1 := by omega
      simpa [hidx] using hadj
    have hle_ℓ : edgeSetEdist G' {d_i.val} E' ≤ (ℓ : ℕ∞) :=
      calc
        edgeSetEdist G' {d_i.val} E'
            ≤ G'.edist v₁ vℓ := edgeSetEdist_le rfl hlast_E' hv₁_mem hvℓ_mem
        _ ≤ ((ℓ - 1 : ℕ) : ℕ∞) := hdist
        _ ≤ (ℓ : ℕ∞) := Nat.cast_le.mpr (Nat.sub_le ℓ 1)
    have hlen_eq : (pathEdgeLength p : ℕ∞) = 2 * (ℓ : ℕ∞) + 1 := by
      have hnat : pathEdgeLength p = 2 * ℓ + 1 := by
        rw [pathEdgeLength_eq]
        dsimp only [ℓ]
        omega
      rw [hnat]
      push_cast
      rfl
    rw [hlen_eq]
    gcongr

end Papers.arxiv_2608_22524
