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

public import Papers.arxiv_2608_22524.IncidenceGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forest-Covering Matchings and the Incidence-Graph Reduction (Section 3.1)

This module completes Section 3.1 (`sec:matching_instance`) of Baligács, Bosek, Putra,
Sokołowski, and Zych-Pawlewicz (`arXiv:2608.22524`): the forest-covering matching lemma
(`lem:tree_covering`) and the reduction turning any Hamiltonian graph with a chord ordering
into an instance of Malicious Online Bipartite Matching with Recourse
(`prop:matching_instance`).

## Main results

- `lem_tree_covering`: Lemma (`lem:tree_covering`) constructing a matching in `B` covering all
  servers of a forest `T ≤ G`, all vertex-clients, and any subset `D'` of chord-clients.
- `prop_matching_instance`: Proposition (`prop:matching_instance`) constructing an instance on
  `|E|` servers and `|E|` clients forcing total recourse at least
  `∑_{j=1}^k girth(G - {d_1, ..., d_{j-1}}) - 5k`.
-/

public section

namespace Papers.arxiv_2608_22524

open Finset SimpleGraph

/-! ### Forest-covering matching construction (`lem:tree_covering`) -/

private theorem tree_path_length_eq_dist {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p.length = T.dist u v := by
  classical
  have hle1 : T.dist u v ≤ p.length := SimpleGraph.dist_le p
  obtain ⟨q, hqlen⟩ := hT.connected.exists_walk_length_eq_dist u v
  have huniq := (SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 u v
  have heq : p = q.toPath.val := huniq.unique hp q.toPath.property
  have hle2 : p.length ≤ T.dist u v := by
    rw [heq, ← hqlen]
    exact SimpleGraph.Walk.length_bypass_le_length q
  omega

/-- **Lemma (`lem:tree_covering`)**: Let `G` have a Hamiltonian cycle `H`, let `T ≤ G` be a
forest (acyclic subgraph of `G`), and let `D' ⊆ D` be any subset of chords. Then there exists
a matching `M` in `B = incidenceBipartiteGraph G H` covering all servers `s_e` with `e ∈ E(T)`,
all vertex-clients `c_v` (`v ∈ V`), and precisely the chord-clients `c_d` with `d ∈ D'`. -/
theorem lem_tree_covering {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    (hH : H.IsHamiltonianCycle)
    {T : SimpleGraph V} (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic)
    (D' : Finset (chordFinset G H)) :
    ∃ M : Finset (G.edgeFinset × (V ⊕ chordFinset G H)),
      IsMatching (incidenceBipartiteGraph G H) M ∧
      (∀ e : G.edgeFinset, e.val ∈ T.edgeSet → e ∈ matchedServers M) ∧
      matchedClients M = Finset.univ.image Sum.inl ∪ D'.image Sum.inr := by
  obtain ⟨Tstar, hT_Tstar, hTstar_G, hTstar_tree⟩ :=
    hH.connected.exists_isTree_le_of_le_of_isAcyclic hT_le hT_acyc
  have hnot_le : ¬ (G ≤ Tstar) := by
    intro hle
    exact hTstar_tree.isAcyclic (H.mapLe hle) (hH.isCycle.mapLe hle)
  have hex_edge : ∃ r b : V, G.Adj r b ∧ ¬ Tstar.Adj r b := by
    by_contra hno
    push Not at hno
    exact hnot_le fun u v huv ↦ hno u v huv
  obtain ⟨r, b, hrb_G, hrb_notT⟩ := hex_edge
  have huniq : ∀ v : V, ∃! p : Tstar.Walk v r, p.IsPath :=
    fun v ↦ (SimpleGraph.isTree_iff_existsUnique_path.mp hTstar_tree).2 v r
  let parentEdge : V → G.edgeFinset := fun v ↦
    if hv : v = r then
      ⟨s(r, b), SimpleGraph.mem_edgeFinset.mpr hrb_G⟩
    else
      let p : Tstar.Walk v r := (huniq v).choose
      have hp_not_nil : ¬ p.Nil := fun hnil ↦ hv (SimpleGraph.Walk.Nil.eq hnil)
      ⟨s(v, p.snd), SimpleGraph.mem_edgeFinset.mpr (hTstar_G (p.adj_snd hp_not_nil))⟩
  have hmem_parentEdge : ∀ v : V, v ∈ (parentEdge v).val := by
    intro v
    dsimp only [parentEdge]
    split_ifs with hv
    · subst hv; exact Sym2.mem_mk_left v b
    · exact Sym2.mem_mk_left v _
  have hparent_dist : ∀ (v : V) (hv : v ≠ r),
      Tstar.Adj v ((huniq v).choose).snd ∧
      Tstar.dist ((huniq v).choose).snd r + 1 = Tstar.dist v r := by
    intro v hv
    set p : Tstar.Walk v r := (huniq v).choose
    have hp : p.IsPath := (huniq v).choose_spec.1
    have hp_not_nil : ¬ p.Nil := fun hnil ↦ hv (SimpleGraph.Walk.Nil.eq hnil)
    have hadj : Tstar.Adj v p.snd := p.adj_snd hp_not_nil
    refine ⟨hadj, ?_⟩
    have htail : p.tail.IsPath := by
      have heq := p.cons_tail_eq hp_not_nil
      rw [← heq] at hp
      exact hp.of_cons
    have hlen_p : p.length = Tstar.dist v r := tree_path_length_eq_dist hTstar_tree hp
    have hlen_tail : p.tail.length = Tstar.dist p.snd r :=
      tree_path_length_eq_dist hTstar_tree htail
    have hlen_eq : p.tail.length + 1 = p.length := SimpleGraph.Walk.length_tail_add_one hp_not_nil
    omega
  have hparentEdge_inj : Function.Injective parentEdge := by
    intro u v huv
    by_cases hu : u = r <;> by_cases hv : v = r
    · exact hu.trans hv.symm
    · exfalso
      have hval : s(r, b) = s(v, ((huniq v).choose).snd) := by
        have := congrArg Subtype.val huv
        simpa [parentEdge, hu, hv] using this
      have hadjT : Tstar.Adj v ((huniq v).choose).snd := (hparent_dist v hv).1
      have hmemT : s(r, b) ∈ Tstar.edgeSet := by
        rw [hval]; exact hadjT
      exact hrb_notT hmemT
    · exfalso
      have hval : s(u, ((huniq u).choose).snd) = s(r, b) := by
        have := congrArg Subtype.val huv
        simpa [parentEdge, hu, hv] using this
      have hadjT : Tstar.Adj u ((huniq u).choose).snd := (hparent_dist u hu).1
      have hmemT : s(r, b) ∈ Tstar.edgeSet := by
        rw [← hval]; exact hadjT
      exact hrb_notT hmemT
    · by_contra hne
      have hval : s(u, ((huniq u).choose).snd) = s(v, ((huniq v).choose).snd) := by
        have := congrArg Subtype.val huv
        simpa [parentEdge, hu, hv] using this
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨rfl, _⟩ | ⟨hu_eq, hv_eq⟩
      · exact hne rfl
      · have hd1 := (hparent_dist u hu).2
        have hd2 := (hparent_dist v hv).2
        rw [hv_eq] at hd1
        rw [← hu_eq] at hd2
        omega
  have hTstar_covered : ∀ e ∈ Tstar.edgeSet, ∃ v : V, (parentEdge v).val = e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : Tstar.Adj x y := he
      have hdist_cases := hTstar_tree.dist_eq_dist_add_one_of_adj r hadj
      have hdir : ∀ {u w : V}, Tstar.Adj u w → Tstar.dist r u = Tstar.dist r w + 1 →
          (parentEdge u).val = s(u, w) := by
        intro u w huw hd
        have hu_ne : u ≠ r := by
          intro h; subst h; simp at hd
        set qw : Tstar.Walk w r := (huniq w).choose
        have hqw_path : qw.IsPath := (huniq w).choose_spec.1
        have hu_not_qw : u ∉ qw.support := by
          intro hmem
          obtain ⟨q₁, q₂, _, _, hqw_eq⟩ := hqw_path.mem_support_iff_exists_append.mp hmem
          have hlen_q₂ : Tstar.dist u r ≤ q₂.length := SimpleGraph.dist_le q₂
          have hlen_qw : qw.length = Tstar.dist w r :=
            tree_path_length_eq_dist hTstar_tree hqw_path
          have hlen_app : qw.length = q₁.length + q₂.length := by
            rw [hqw_eq, SimpleGraph.Walk.length_append]
          rw [SimpleGraph.dist_comm (u := r) (v := u),
            SimpleGraph.dist_comm (u := r) (v := w)] at hd
          omega
        have hcons_path : (SimpleGraph.Walk.cons huw qw).IsPath := hqw_path.cons hu_not_qw
        have heq_p : (huniq u).choose = SimpleGraph.Walk.cons huw qw :=
          (huniq u).unique (huniq u).choose_spec.1 hcons_path
        simp only [parentEdge, hu_ne, ↓reduceDIte, heq_p, SimpleGraph.Walk.snd_cons]
      rcases hdist_cases with hd | hd
      · exact ⟨x, hdir hadj hd⟩
      · exact ⟨y, by rw [Sym2.eq_swap]; exact hdir hadj.symm hd⟩
  let M₀ : Finset (G.edgeFinset × (V ⊕ chordFinset G H)) :=
    Finset.univ.image (fun v : V ↦ (parentEdge v, Sum.inl v))
  have hM₀_match : IsMatching (incidenceBipartiteGraph G H) M₀ := by
    refine IsMatching.mk ?_ ?_ ?_
    · intro e he
      rcases mem_image.mp he with ⟨v, _, rfl⟩
      exact (incidenceBipartiteGraph_adj_inl G H _ _).mpr (hmem_parentEdge v)
    · intro e₁ h₁ e₂ h₂ hfst
      rcases mem_image.mp h₁ with ⟨u, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨v, _, rfl⟩
      have huv := hparentEdge_inj hfst
      subst huv; rfl
    · intro e₁ h₁ e₂ h₂ hsnd
      rcases mem_image.mp h₁ with ⟨u, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨v, _, rfl⟩
      have huv := Sum.inl.inj hsnd
      subst huv; rfl
  have hM₀_cov : ∀ e : G.edgeFinset, e.val ∈ T.edgeSet → e ∈ matchedServers M₀ := by
    intro e heT
    have heTstar : e.val ∈ Tstar.edgeSet := SimpleGraph.edgeSet_mono hT_Tstar heT
    obtain ⟨v, hv⟩ := hTstar_covered e.val heTstar
    refine mem_matchedServers.mpr ⟨Sum.inl v, mem_image.mpr ⟨v, mem_univ v, ?_⟩⟩
    exact Prod.ext (Subtype.ext hv) rfl
  have hM₀_clients : matchedClients M₀ = Finset.univ.image Sum.inl := by
    ext c
    simp only [mem_matchedClients, M₀, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, v, h⟩
      exact ⟨v, congrArg Prod.snd h⟩
    · rintro ⟨v, rfl⟩
      exact ⟨parentEdge v, v, rfl⟩
  obtain ⟨P, hP⟩ := incidenceBipartiteGraph_hasPerfectMatching hH
  induction D' using Finset.induction_on with
  | empty =>
    exact ⟨M₀, hM₀_match, hM₀_cov, by simpa using hM₀_clients⟩
  | @insert d S hd_not ih =>
    obtain ⟨M, hM_match, hM_cov, hM_clients⟩ := ih
    have hd_unmatched : (Sum.inr d : V ⊕ chordFinset G H) ∉ matchedClients M := by
      rw [hM_clients, mem_union]
      rintro (h1 | h2)
      · rcases mem_image.mp h1 with ⟨_, _, h⟩; simp at h
      · rcases mem_image.mp h2 with ⟨d', hd'S, h⟩
        exact hd_not ((Sum.inr.inj h) ▸ hd'S)
    obtain ⟨p, hp, _⟩ := exists_isAugmentingPath_of_isPerfectMatching hP hM_match hd_unmatched
    refine ⟨augmentAlongPath M p, hp.isMatching_augment hM_match, ?_, ?_⟩
    · intro e heT
      rw [hp.matchedServers_augment hM_match]
      exact mem_insert_of_mem (hM_cov e heT)
    · rw [hp.matchedClients_augment hM_match, hM_clients, Finset.image_insert]
      ext c
      simp only [mem_insert, mem_union]
      tauto

/-! ### Acyclicity of the ball around a chord (`prop:matching_instance` helper) -/

private theorem ball_edges_isAcyclic {V : Type*}
    {G' : SimpleGraph V} {d_i : Sym2 V} (hdi : d_i ∈ G'.edgeSet) :
    let T := SimpleGraph.fromEdgeSet
      {e ∈ G'.edgeSet | 2 * edgeSetEdist G' {d_i} {e} + 6 ≤ (G'.girth : ℕ∞)}
    T ≤ G' ∧ T.IsAcyclic := by
  classical
  dsimp only
  set g := G'.girth
  set T := SimpleGraph.fromEdgeSet
    {e ∈ G'.edgeSet | 2 * edgeSetEdist G' {d_i} {e} + 6 ≤ (g : ℕ∞)}
  have hT_le : T ≤ G' := by
    rw [SimpleGraph.fromEdgeSet_le]
    intro e he
    exact he.1.1
  refine ⟨hT_le, ?_⟩
  by_cases hg6 : g < 6
  · have hT_bot : T = ⊥ := by
      ext x y
      simp only [T, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.bot_adj,
        iff_false, not_and]
      intro h _
      have h6 : (6 : ℕ∞) ≤ (g : ℕ∞) := le_trans le_add_self h.2
      have h6' : 6 ≤ g := Nat.cast_le.mp h6
      omega
    rw [hT_bot]
    exact SimpleGraph.isAcyclic_bot
  · push Not at hg6
    obtain ⟨u₀, w₀, hdi_eq⟩ : ∃ u₀ w₀, d_i = s(u₀, w₀) := by
      induction d_i using Sym2.ind with | _ u₀ w₀ => exact ⟨u₀, w₀, rfl⟩
    have huw_G' : G'.Adj u₀ w₀ := by
      rw [← SimpleGraph.mem_edgeSet, ← hdi_eq]
      exact hdi
    have hdi_T : d_i ∈ T.edgeSet := by
      rw [hdi_eq, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      refine ⟨⟨by rwa [← hdi_eq], ?_⟩, huw_G'.ne⟩
      rw [← hdi_eq, edgeSetEdist_self_eq_zero]
      simp only [mul_zero, zero_add]
      exact Nat.cast_le.mpr hg6
    have huw_T : T.Adj u₀ w₀ := by
      rw [← SimpleGraph.mem_edgeSet, ← hdi_eq]
      exact hdi_T
    have hball_edist : ∀ {x y : V}, T.Adj x y →
        2 * T.edist u₀ x + 2 ≤ (g : ℕ∞) ∧ 2 * T.edist u₀ y + 2 ≤ (g : ℕ∞) := by
      intro x y hxyT
      have hxy_spec : s(x, y) ∈ G'.edgeSet ∧
          2 * edgeSetEdist G' {d_i} {s(x, y)} + 6 ≤ (g : ℕ∞) :=
        ((SimpleGraph.fromEdgeSet_adj (s := _) (v := x) (w := y)).mp hxyT).1
      have hdist_le := hxy_spec.2
      have hex_pair : ∃ p₀ ∈ d_i, ∃ q₀ ∈ s(x, y), 2 * G'.edist p₀ q₀ + 6 ≤ (g : ℕ∞) := by
        by_contra hno
        push Not at hno
        let m := min (min (G'.edist u₀ x) (G'.edist u₀ y))
          (min (G'.edist w₀ x) (G'.edist w₀ y))
        have hm_le : m ≤ edgeSetEdist G' {d_i} {s(x, y)} := by
          rw [le_edgeSetEdist_iff]
          intro e₁ he₁ e₂ he₂ p₀ hp₀ q₀ hq₀
          rw [Set.mem_singleton_iff] at he₁ he₂
          subst he₁; subst he₂
          rw [hdi_eq, Sym2.mem_iff] at hp₀
          rw [Sym2.mem_iff] at hq₀
          rcases hp₀ with rfl | rfl <;> rcases hq₀ with rfl | rfl
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
          · exact le_trans (min_le_left _ _) (min_le_right _ _)
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        have hm_gt : (g : ℕ∞) < 2 * m + 6 := by
          have hu₀ : u₀ ∈ d_i := by rw [hdi_eq]; exact Sym2.mem_mk_left u₀ w₀
          have hw₀ : w₀ ∈ d_i := by rw [hdi_eq]; exact Sym2.mem_mk_right u₀ w₀
          have h1 := hno u₀ hu₀ x (Sym2.mem_mk_left x y)
          have h2 := hno u₀ hu₀ y (Sym2.mem_mk_right x y)
          have h3 := hno w₀ hw₀ x (Sym2.mem_mk_left x y)
          have h4 := hno w₀ hw₀ y (Sym2.mem_mk_right x y)
          rcases min_choice (min (G'.edist u₀ x) (G'.edist u₀ y))
              (min (G'.edist w₀ x) (G'.edist w₀ y)) with hL | hR
          · change (g : ℕ∞) < 2 * min _ _ + 6
            rw [hL]
            rcases min_choice (G'.edist u₀ x) (G'.edist u₀ y) with hL' | hR'
            · rwa [hL']
            · rwa [hR']
          · change (g : ℕ∞) < 2 * min _ _ + 6
            rw [hR]
            rcases min_choice (G'.edist w₀ x) (G'.edist w₀ y) with hL' | hR'
            · rwa [hL']
            · rwa [hR']
        exact not_lt_of_ge (le_trans (by gcongr) hdist_le) hm_gt
      obtain ⟨p₀, hp₀, q₀, hq₀, hpq_le⟩ := hex_pair
      have hne_top : G'.edist p₀ q₀ ≠ ⊤ := by
        intro htop; rw [htop] at hpq_le; simp at hpq_le
      obtain ⟨P, hP_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
      have hP_in_T : ∀ e ∈ P.edges, e ∈ T.edgeSet := by
        intro e he
        rw [List.mem_iff_getElem] at he
        rcases he with ⟨j, hj, rfl⟩
        have hj_len : j < P.length := by rwa [SimpleGraph.Walk.length_edges] at hj
        rw [SimpleGraph.Walk.getElem_edges hj, SimpleGraph.mem_edgeSet,
          SimpleGraph.fromEdgeSet_adj]
        have hadj_j : G'.Adj (P.getVert j) (P.getVert (j + 1)) := P.adj_getVert_succ hj_len
        refine ⟨⟨hadj_j, ?_⟩, hadj_j.ne⟩
        have hed_j : edgeSetEdist G' {d_i} {s(P.getVert j, P.getVert (j + 1))} ≤
            G'.edist p₀ (P.getVert j) :=
          edgeSetEdist_le rfl rfl hp₀ (Sym2.mem_mk_left _ _)
        have hdist_j : G'.edist p₀ (P.getVert j) ≤ (j : ℕ∞) := by
          have htake := SimpleGraph.edist_le (P.take j)
          have hlen_take : (P.take j).length ≤ j := by simp
          exact htake.trans (Nat.cast_le.mpr hlen_take)
        have hj_le_P : (j : ℕ∞) ≤ G'.edist p₀ q₀ := by
          rw [← hP_len]
          exact Nat.cast_le.mpr (Nat.le_of_lt hj_len)
        calc
          2 * edgeSetEdist G' {d_i} {s(P.getVert j, P.getVert (j + 1))} + 6
              ≤ 2 * G'.edist p₀ q₀ + 6 := by
                gcongr
                exact hed_j.trans (hdist_j.trans hj_le_P)
          _ ≤ (g : ℕ∞) := hpq_le
      have hPT : T.edist p₀ q₀ ≤ G'.edist p₀ q₀ := by
        rw [← hP_len]
        simpa using SimpleGraph.edist_le (P.transfer T hP_in_T)
      have hu₀_p₀ : T.edist u₀ p₀ ≤ 1 := by
        rw [hdi_eq, Sym2.mem_iff] at hp₀
        rcases hp₀ with rfl | rfl
        · simp
        · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl huw_T)
      have hq₀_z : ∀ z ∈ s(x, y), T.edist q₀ z ≤ 1 := by
        intro z hz
        rw [Sym2.mem_iff] at hq₀ hz
        rcases hq₀ with rfl | rfl <;> rcases hz with rfl | rfl
        · simp
        · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hxyT)
        · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hxyT.symm)
        · simp
      have hz_bound : ∀ z ∈ s(x, y), 2 * T.edist u₀ z + 2 ≤ (g : ℕ∞) := by
        intro z hz
        have htri : T.edist u₀ z ≤ G'.edist p₀ q₀ + 2 :=
          calc
            T.edist u₀ z ≤ T.edist u₀ p₀ + T.edist p₀ z := SimpleGraph.edist_triangle
            _ ≤ T.edist u₀ p₀ + (T.edist p₀ q₀ + T.edist q₀ z) := by
              gcongr; exact SimpleGraph.edist_triangle
            _ ≤ 1 + (G'.edist p₀ q₀ + 1) :=
              add_le_add hu₀_p₀ (add_le_add hPT (hq₀_z z hz))
            _ = G'.edist p₀ q₀ + 2 := by ring
        calc
          2 * T.edist u₀ z + 2 ≤ 2 * (G'.edist p₀ q₀ + 2) + 2 := by gcongr
          _ = 2 * G'.edist p₀ q₀ + 6 := by ring
          _ ≤ (g : ℕ∞) := hpq_le
      exact ⟨hz_bound x (Sym2.mem_mk_left x y), hz_bound y (Sym2.mem_mk_right x y)⟩
    have hex_parent : ∀ v : V, T.Reachable u₀ v → v ≠ u₀ →
        ∃ p : V, T.Adj p v ∧ T.dist u₀ p + 1 = T.dist u₀ v := by
      intro v hreach hne
      obtain ⟨w, hwlen⟩ := hreach.exists_walk_length_eq_dist
      have hw_not_nil : ¬ w.Nil := fun hnil ↦ hne (SimpleGraph.Walk.Nil.eq hnil).symm
      refine ⟨w.penultimate, w.adj_penultimate hw_not_nil, ?_⟩
      have hdrop_len : w.dropLast.length + 1 = w.length :=
        SimpleGraph.Walk.length_dropLast_add_one hw_not_nil
      have hle1 : T.dist u₀ w.penultimate ≤ w.dropLast.length := SimpleGraph.dist_le w.dropLast
      have hle2 : T.dist u₀ v ≤ T.dist u₀ w.penultimate + 1 := by
        have htri := SimpleGraph.edist_triangle (G := T) (u := u₀) (v := w.penultimate) (w := v)
        have hr1 : T.Reachable u₀ w.penultimate := ⟨w.dropLast⟩
        have h1 : T.edist u₀ v = (T.dist u₀ v : ℕ∞) :=
          (ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach)).symm
        have h2 : T.edist u₀ w.penultimate = (T.dist u₀ w.penultimate : ℕ∞) :=
          (ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hr1)).symm
        have h3 : T.edist w.penultimate v = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr (w.adj_penultimate hw_not_nil)
        rw [h1, h2, h3] at htri
        exact_mod_cast htri
      omega
    let bfsParent : (v : V) → T.Reachable u₀ v → v ≠ u₀ → V :=
      fun v hr hne ↦ (hex_parent v hr hne).choose
    have hbfsParent_spec : ∀ (v : V) (hr : T.Reachable u₀ v) (hne : v ≠ u₀),
        T.Adj (bfsParent v hr hne) v ∧ T.dist u₀ (bfsParent v hr hne) + 1 = T.dist u₀ v :=
      fun v hr hne ↦ (hex_parent v hr hne).choose_spec
    let T₀ : SimpleGraph V :=
      { Adj := fun x y ↦
          (∃ (hx : T.Reachable u₀ x) (hxn : x ≠ u₀), bfsParent x hx hxn = y) ∨
          (∃ (hy : T.Reachable u₀ y) (hyn : y ≠ u₀), bfsParent y hy hyn = x)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x hx ↦ by
          rcases hx with ⟨hr, hne, heq⟩ | ⟨hr, hne, heq⟩
          · have hd := (hbfsParent_spec x hr hne).2; rw [heq] at hd; omega
          · have hd := (hbfsParent_spec x hr hne).2; rw [heq] at hd; omega⟩ }
    have hT₀_le : T₀ ≤ T := by
      intro x y hxy
      rcases hxy with ⟨hr, hne, rfl⟩ | ⟨hr, hne, rfl⟩
      · exact (hbfsParent_spec x hr hne).1.symm
      · exact (hbfsParent_spec y hr hne).1
    have hT₀_walk : ∀ (d : ℕ) (v : V), T.Reachable u₀ v → T.dist u₀ v = d →
        ∃ w : T₀.Walk u₀ v, w.length = d := by
      intro d
      induction d with
      | zero =>
        intro v hreach hd
        have heq : u₀ = v := (SimpleGraph.Reachable.dist_eq_zero_iff hreach).mp hd
        subst heq; exact ⟨.nil, rfl⟩
      | succ d ih =>
        intro v hreach hd
        have hne : v ≠ u₀ := fun h ↦ by subst h; simp at hd
        let p := bfsParent v hreach hne
        have hp_spec := hbfsParent_spec v hreach hne
        have hp_reach : T.Reachable u₀ p := hreach.trans ⟨hp_spec.1.symm.toWalk⟩
        have hp_dist : T.dist u₀ p = d := by dsimp only [p]; omega
        obtain ⟨w, hwlen⟩ := ih p hp_reach hp_dist
        exact ⟨w.concat (Or.inr ⟨hreach, hne, rfl⟩), by simp [hwlen]⟩
    have hT₀_acyc : T₀.IsAcyclic := by
      intro w c hc
      have hlen3 : 3 ≤ c.length := hc.three_le_length
      have hne_fin : (Finset.univ : Finset (Fin c.length)).Nonempty :=
        ⟨⟨0, by omega⟩, mem_univ _⟩
      obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin c.length))
        (fun i : Fin c.length ↦ T.dist u₀ (c.getVert i.val)) hne_fin
      let prevIdx : Fin c.length := ⟨(imax.val + c.length - 1) % c.length,
        Nat.mod_lt _ (by omega)⟩
      let nextIdx : Fin c.length := ⟨(imax.val + 1) % c.length,
        Nat.mod_lt _ (by omega)⟩
      have hprev_ne_next : prevIdx ≠ nextIdx := by
        intro h
        have hval := congrArg Fin.val h
        dsimp only [prevIdx, nextIdx] at hval
        by_cases h0 : imax.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
          omega
        · by_cases hlast : imax.val + 1 = c.length
          · rw [show imax.val + c.length - 1 = c.length + (imax.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hlast, Nat.mod_self] at hval
            omega
          · rw [show imax.val + c.length - 1 = c.length + (imax.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            omega
      have hget_inj : Function.Injective (fun i : Fin c.length ↦ c.getVert i.val) :=
        fun i j hij ↦ Fin.ext (hc.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
          (Nat.le_sub_one_of_lt j.isLt) hij)
      have hv_ne : c.getVert prevIdx.val ≠ c.getVert nextIdx.val :=
        fun h ↦ hprev_ne_next (hget_inj h)
      have hadj_next : T₀.Adj (c.getVert imax.val) (c.getVert nextIdx.val) := by
        have h1 := c.adj_getVert_succ imax.isLt
        by_cases hlast : imax.val + 1 = c.length
        · have hnext0 : nextIdx.val = 0 := by simp [nextIdx, hlast]
          rw [hnext0, SimpleGraph.Walk.getVert_zero]
          rwa [hlast, SimpleGraph.Walk.getVert_length] at h1
        · have hnext : nextIdx.val = imax.val + 1 := Nat.mod_eq_of_lt (by omega)
          rwa [hnext]
      have hadj_prev : T₀.Adj (c.getVert imax.val) (c.getVert prevIdx.val) := by
        by_cases h0 : imax.val = 0
        · have hprev : prevIdx.val = c.length - 1 := by
            simp only [prevIdx, h0, zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          have h1 := c.adj_getVert_succ (show c.length - 1 < c.length by omega)
          rw [show c.length - 1 + 1 = c.length by omega, SimpleGraph.Walk.getVert_length] at h1
          rw [h0, SimpleGraph.Walk.getVert_zero, hprev]
          exact h1.symm
        · have hprev : prevIdx.val = imax.val - 1 := by
            simp only [prevIdx, show imax.val + c.length - 1 = c.length + (imax.val - 1) by omega,
              Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          have h1 := c.adj_getVert_succ (show imax.val - 1 < c.length by omega)
          rw [show imax.val - 1 + 1 = imax.val by omega] at h1
          rw [hprev]
          exact h1.symm
      have hparent_of_max : ∀ (j : Fin c.length),
          T₀.Adj (c.getVert imax.val) (c.getVert j.val) →
          ∃ (hr : T.Reachable u₀ (c.getVert imax.val)) (hne : c.getVert imax.val ≠ u₀),
            bfsParent (c.getVert imax.val) hr hne = c.getVert j.val := by
        intro j hadj
        rcases hadj with ⟨hr, hne, heq⟩ | ⟨hr, hne, heq⟩
        · exact ⟨hr, hne, heq⟩
        · exfalso
          have hdist_le := himax j (mem_univ j)
          have hstep := (hbfsParent_spec (c.getVert j.val) hr hne).2
          rw [heq] at hstep
          omega
      obtain ⟨hr1, hne1, heq1⟩ := hparent_of_max prevIdx hadj_prev
      obtain ⟨hr2, hne2, heq2⟩ := hparent_of_max nextIdx hadj_next
      exact hv_ne (heq1.symm.trans heq2)
    by_contra hT_not_acyc
    have hnot_le : ¬ (T ≤ T₀) := by
      intro hle
      exact hT_not_acyc fun v c hc ↦ hT₀_acyc (c.mapLe hle) (hc.mapLe hle)
    have hex_extra : ∃ x y : V, T.Adj x y ∧ ¬ T₀.Adj x y := by
      by_contra hno
      push Not at hno
      exact hnot_le fun x y hxy ↦ hno x y hxy
    obtain ⟨x, y, hxyT, hxy_notT₀⟩ := hex_extra
    obtain ⟨hbx, hby⟩ := hball_edist hxyT
    have hx_ne_top : T.edist u₀ x ≠ ⊤ := fun h ↦ by rw [h] at hbx; simp at hbx
    have hy_ne_top : T.edist u₀ y ≠ ⊤ := fun h ↦ by rw [h] at hby; simp at hby
    have hrx : T.Reachable u₀ x := SimpleGraph.reachable_of_edist_ne_top hx_ne_top
    have hry : T.Reachable u₀ y := SimpleGraph.reachable_of_edist_ne_top hy_ne_top
    have hdx_bound : 2 * T.dist u₀ x + 2 ≤ g := by
      rw [← ENat.natCast_toNat hx_ne_top] at hbx; exact_mod_cast hbx
    have hdy_bound : 2 * T.dist u₀ y + 2 ≤ g := by
      rw [← ENat.natCast_toNat hy_ne_top] at hby; exact_mod_cast hby
    obtain ⟨wx, hwx_len⟩ := hT₀_walk (T.dist u₀ x) x hrx rfl
    obtain ⟨wy, hwy_len⟩ := hT₀_walk (T.dist u₀ y) y hry rfl
    let q : T₀.Path y x := (wy.reverse.append wx).toPath
    have hq_len : q.val.length ≤ T.dist u₀ y + T.dist u₀ x :=
      calc
        q.val.length ≤ (wy.reverse.append wx).length := SimpleGraph.Walk.length_bypass_le_length _
        _ = wy.length + wx.length := by simp
        _ = T.dist u₀ y + T.dist u₀ x := by rw [hwy_len, hwx_len]
    let qT : T.Walk y x := q.val.mapLe hT₀_le
    have hqT_path : qT.IsPath := (SimpleGraph.Walk.isPath_mapLe hT₀_le).mpr q.property
    have hxy_not_qT : s(x, y) ∉ qT.edges := by
      intro hmem
      have hmem' : s(x, y) ∈ q.val.edges := by simpa [qT] using hmem
      exact hxy_notT₀ (q.val.edges_subset_edgeSet hmem')
    have hcT : (SimpleGraph.Walk.cons hxyT qT).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff qT hxyT).mpr ⟨hqT_path, hxy_not_qT⟩
    have hcG' : ((SimpleGraph.Walk.cons hxyT qT).mapLe hT_le).IsCycle := hcT.mapLe hT_le
    have hgle := hcG'.girth_le_length
    have hclen : ((SimpleGraph.Walk.cons hxyT qT).mapLe hT_le).length = q.val.length + 1 := by
      rw [SimpleGraph.Walk.length_mapLe, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_mapLe]
    rw [hclen] at hgle
    omega

/-! ### Main reduction proposition (`prop:matching_instance`) -/

/-- **Proposition (`prop:matching_instance`)**: Let `G = (V, E)` be a graph containing a
Hamiltonian cycle `H`, let `D = E \ H` be the set of chords, and let `d_1, ..., d_k` be an
ordering of `D`. Then there exists an instance of Malicious Online Bipartite Matching with
Recourse on `|E|` servers and `|E|` clients such that every valid execution (and hence every
algorithm) incurs total recourse at least
`∑_{j=1}^k girth(G - {d_1, ..., d_{j-1}}) - 5k`. -/
theorem prop_matching_instance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    (hH : H.IsHamiltonianCycle)
    (d : Fin (chordFinset G H).card ≃ chordFinset G H) :
    ∃ inst : MaliciousInstance G.edgeFinset (V ⊕ chordFinset G H),
      inst.graph = incidenceBipartiteGraph G H ∧
      Fintype.card G.edgeFinset = G.edgeFinset.card ∧
      Fintype.card (V ⊕ chordFinset G H) = G.edgeFinset.card ∧
      ∀ exec : ValidExecution inst,
        (∑ j : Fin (chordFinset G H).card,
          ((G.deleteEdges
            (((Finset.univ.filter fun l : Fin (chordFinset G H).card ↦ l.val < j.val).image
              (fun l ↦ (d l).val) : Finset (Sym2 V)) : Set (Sym2 V))).girth : ℤ))
          - 5 * ((chordFinset G H).card : ℤ) ≤
          (inst.totalRecourse exec : ℤ) := by
  classical
  let B := incidenceBipartiteGraph G H
  let k := (chordFinset G H).card
  let nV := Fintype.card V
  let nC := Fintype.card (V ⊕ chordFinset G H)
  have hnC_eq : nC = nV + k := by simp [nC, nV, k]
  let vEquiv : Fin nV ≃ V := (Fintype.equivFin V).symm
  let sumEquiv : Fin nC ≃ Fin nV ⊕ Fin k :=
    (finCongr hnC_eq).trans finSumFinEquiv.symm
  let order : Fin nC ≃ (V ⊕ chordFinset G H) := sumEquiv.trans (Equiv.sumCongr vEquiv d)
  have horder_vert : ∀ (j : Fin nV), order ⟨j.val, by omega⟩ = Sum.inl (vEquiv j) := by
    intro j
    have h1 : finSumFinEquiv (Sum.inl j : Fin nV ⊕ Fin k) = ⟨j.val, by omega⟩ :=
      Fin.ext rfl
    have h2 : sumEquiv ⟨j.val, by omega⟩ = Sum.inl j := by
      dsimp only [sumEquiv]
      rw [Equiv.trans_apply]
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, h1]
      rfl
    simp [order, h2]
  have horder_chord : ∀ (i : Fin k), order ⟨nV + i.val, by omega⟩ = Sum.inr (d i) := by
    intro i
    have h1 : finSumFinEquiv (Sum.inr i : Fin nV ⊕ Fin k) = ⟨nV + i.val, by omega⟩ :=
      Fin.ext rfl
    have h2 : sumEquiv ⟨nV + i.val, by omega⟩ = Sum.inr i := by
      dsimp only [sumEquiv]
      rw [Equiv.trans_apply]
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, h1]
      rfl
    simp [order, h2]
  let prevChords : Fin k → Finset (chordFinset G H) := fun i ↦
    (Finset.univ.filter fun l : Fin k ↦ l.val < i.val).image d
  let prevChordEdges : Fin k → Finset (Sym2 V) := fun i ↦
    (Finset.univ.filter fun l : Fin k ↦ l.val < i.val).image (fun l ↦ (d l).val)
  have hprev_eq_revealed : ∀ (i : Fin k),
      revealedClients order (nV + i.val) =
        {c | (∃ v : V, c = .inl v) ∨
          ∃ ch : chordFinset G H, c = .inr ch ∧ ch.val ∈ prevChordEdges i} := by
    intro i
    ext c
    rw [mem_revealedClients]
    simp only [Set.mem_ofPred_eq]
    cases c with
    | inl v =>
      constructor
      · intro _; exact Or.inl ⟨v, rfl⟩
      · intro _
        have hsym : order.symm (.inl v) = ⟨(vEquiv.symm v).val, by omega⟩ := by
          apply order.injective
          rw [Equiv.apply_symm_apply, horder_vert]
          simp
        rw [hsym]
        dsimp only
        have := (vEquiv.symm v).isLt
        omega
    | inr ch =>
      have hsym : order.symm (.inr ch) = ⟨nV + (d.symm ch).val, by omega⟩ := by
        apply order.injective
        rw [Equiv.apply_symm_apply, horder_chord]
        simp
      rw [hsym]
      simp only [add_lt_add_iff_left]
      constructor
      · intro hlt
        refine Or.inr ⟨ch, rfl, mem_image.mpr ⟨d.symm ch, mem_filter.mpr ⟨mem_univ _, hlt⟩, ?_⟩⟩
        simp
      · rintro (⟨_, h⟩ | ⟨ch', heq, hmem⟩)
        · simp at h
        · rcases Sum.inr.inj heq with rfl
          rcases mem_image.mp hmem with ⟨l, hl, hval⟩
          have hl_eq : d l = ch := Subtype.ext hval
          have hsym_eq : d.symm ch = l := (Equiv.symm_apply_eq d).mpr hl_eq.symm
          rw [hsym_eq]
          exact (mem_filter.mp hl).2
  have hex_adv : ∀ i : Fin k,
      let G' := G.deleteEdges (prevChordEdges i : Set (Sym2 V))
      ∃ M : Finset (G.edgeFinset × (V ⊕ chordFinset G H)),
        IsMaxMatching (prefixGraph B order (nV + i.val)) M ∧
        (∀ e : G.edgeFinset,
          e.val ∈ G'.edgeSet →
          2 * edgeSetEdist G' {(d i).val} {e.val} + 6 ≤ (G'.girth : ℕ∞) →
          e ∈ matchedServers M) := by
    intro i
    let G' := G.deleteEdges (prevChordEdges i : Set (Sym2 V))
    have hdi_not : (d i).val ∉ prevChordEdges i := by
      intro hmem
      rcases mem_image.mp hmem with ⟨l, hl, hval⟩
      have hl_lt : l.val < i.val := (mem_filter.mp hl).2
      have : l = i := d.injective (Subtype.ext hval)
      omega
    have hdi_G' : (d i).val ∈ G'.edgeSet := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨SimpleGraph.mem_edgeFinset.mp (chordFinset_subset_edgeFinset G H (d i).property),
        hdi_not⟩
    obtain ⟨hT_le_G', hT_acyc⟩ := ball_edges_isAcyclic hdi_G'
    let T := SimpleGraph.fromEdgeSet
      {e ∈ G'.edgeSet | 2 * edgeSetEdist G' {(d i).val} {e} + 6 ≤ (G'.girth : ℕ∞)}
    have hT_le_G : T ≤ G := hT_le_G'.trans (SimpleGraph.deleteEdges_le _)
    obtain ⟨M, hM_match, hM_cov, hM_clients⟩ := lem_tree_covering hH hT_le_G hT_acyc (prevChords i)
    let A : Finset (V ⊕ chordFinset G H) := Finset.univ.image Sum.inl ∪ (prevChords i).image Sum.inr
    have hA_eq : (A : Set (V ⊕ chordFinset G H)) = revealedClients order (nV + i.val) := by
      rw [hprev_eq_revealed i]
      ext c
      simp only [A, Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_image, mem_univ,
        true_and, Set.mem_ofPred_eq, prevChords, prevChordEdges]
      cases c with
      | inl v => simp
      | inr ch =>
        constructor
        · rintro (⟨_, h⟩ | ⟨ch', ⟨l, hl, rfl⟩, heq⟩)
          · simp at h
          · rcases Sum.inr.inj heq with rfl
            exact Or.inr ⟨d l, rfl, ⟨l, hl, rfl⟩⟩
        · rintro (⟨_, h⟩ | ⟨ch', heq, ⟨l, hl, hval⟩⟩)
          · simp at h
          · rcases Sum.inr.inj heq with rfl
            have hdl : d l = ch := Subtype.ext hval
            exact Or.inr ⟨ch, ⟨l, hl, hdl⟩, rfl⟩
    have hM_pref : IsMatching (prefixGraph B order (nV + i.val)) M := by
      rw [prefixGraph_eq_restrictClients]
      refine IsMatching.mk (fun e he ↦ ?_)
        (fun e₁ h₁ e₂ h₂ hfst ↦ hM_match.eq_right_of_fst_eq h₁ h₂ hfst)
        (fun e₁ h₁ e₂ h₂ hsnd ↦ hM_match.eq_left_of_snd_eq h₁ h₂ hsnd)
      rw [BipartiteGraph.restrictClients_adj]
      refine ⟨?_, hM_match.adj_of_mem_pair he⟩
      rw [← hA_eq, Finset.mem_coe]
      dsimp only [A]
      rw [← hM_clients]
      exact mem_matchedClients.mpr ⟨e.1, he⟩
    have hM_max : IsMaxMatching (prefixGraph B order (nV + i.val)) M := by
      rw [prefixGraph_eq_restrictClients, ← hA_eq] at hM_pref ⊢
      exact hM_pref.isMaxMatching_of_card_eq_clients (fun c hc ↦ hM_clients ▸ hc)
    refine ⟨M, hM_max, fun e heG' hdist ↦ ?_⟩
    apply hM_cov e
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨heG', hdist⟩, G'.not_isDiag_of_mem_edgeSet heG'⟩
  let presented : Fin nC → Finset (G.edgeFinset × (V ⊕ chordFinset G H)) := fun t ↦
    if ht : t.val < nV then
      (exists_isMaxMatching (prefixGraph B order t.val)).choose
    else
      (hex_adv ⟨t.val - nV, by omega⟩).choose
  have hpres_max : ∀ t : Fin nC, IsMaxMatching (prefixGraph B order t.val) (presented t) := by
    intro t
    dsimp only [presented]
    split_ifs with ht
    · exact (exists_isMaxMatching (prefixGraph B order t.val)).choose_spec
    · have hidx : nV + (t.val - nV) = t.val := by omega
      simpa [hidx] using (hex_adv ⟨t.val - nV, by omega⟩).choose_spec.1
  let inst : MaliciousInstance G.edgeFinset (V ⊕ chordFinset G H) :=
    { graph := B
      order := order
      presented := presented
      presented_isMax := hpres_max }
  refine ⟨inst, rfl, Fintype.card_coe _, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_coe]
    exact (card_edgeFinset_eq_card_add_card_chordFinset G hH).symm
  · intro exec
    have hopt := sapAlgorithm_optimal inst exec
    have hsub_sum :
        ∑ i : Fin k, inst.stepRecourse (sapAlgorithm.run inst) ⟨nV + i.val, by omega⟩ ≤
          inst.totalRecourse (sapAlgorithm.run inst) := by
      rw [MaliciousInstance.totalRecourse_eq]
      let emb : Fin k ↪ Fin nC := ⟨fun i ↦ ⟨nV + i.val, by omega⟩, fun i j hij ↦ by
        have hval : nV + i.val = nV + j.val := congrArg Fin.val hij
        exact Fin.ext (by omega)⟩
      calc
        ∑ i : Fin k, inst.stepRecourse (sapAlgorithm.run inst) (emb i)
            = ∑ t ∈ Finset.univ.map emb, inst.stepRecourse (sapAlgorithm.run inst) t := by
              rw [Finset.sum_map]
        _ ≤ ∑ t : Fin nC, inst.stepRecourse (sapAlgorithm.run inst) t :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    obtain ⟨P, hP⟩ := incidenceBipartiteGraph_hasPerfectMatching hH
    have hstep_lb : ∀ i : Fin k,
        ((G.deleteEdges (prevChordEdges i : Set (Sym2 V))).girth : ℤ) - 5 ≤
          (inst.stepRecourse (sapAlgorithm.run inst) ⟨nV + i.val, by omega⟩ : ℤ) := by
      intro i
      let t : Fin nC := ⟨nV + i.val, by omega⟩
      let G' := G.deleteEdges (prevChordEdges i : Set (Sym2 V))
      have ht_ge : ¬ (t.val < nV) := by simp [t]
      have hpres_eq : inst.presented t = (hex_adv i).choose := by
        simp [inst, presented, t, ht_ge]
      have hcov_ball := (hex_adv i).choose_spec.2
      rw [← hpres_eq] at hcov_ball
      have hM_max : IsMaxMatching
          ((prefixGraph B order (t.val + 1)).restrictClients {c | c ≠ order t})
          (inst.presented t) := by
        rw [prefixGraph_prev_eq_restrict]
        exact inst.presented_isMax t
      have hM_not_max : ¬ IsMaxMatching (prefixGraph B order (t.val + 1)) (inst.presented t) := by
        intro hmax
        let A_prev : Finset (V ⊕ chordFinset G H) :=
          (Finset.univ.filter fun j : Fin nC ↦ j.val < t.val).image order
        let A_curr : Finset (V ⊕ chordFinset G H) :=
          (Finset.univ.filter fun j : Fin nC ↦ j.val < t.val + 1).image order
        have hA_prev : (A_prev : Set (V ⊕ chordFinset G H)) = revealedClients order t.val := by
          ext c
          rw [mem_revealedClients]
          simp only [A_prev, Finset.mem_coe, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; simpa using hj
          · intro hc; exact ⟨order.symm c, hc, by simp⟩
        have hA_curr :
            (A_curr : Set (V ⊕ chordFinset G H)) = revealedClients order (t.val + 1) := by
          ext c
          rw [mem_revealedClients]
          simp only [A_curr, Finset.mem_coe, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; simpa using hj
          · intro hc; exact ⟨order.symm c, hc, by simp⟩
        have hcard1 := (hP.isMaxMatching_restrict_covers A_prev
          (by rw [hA_prev, ← prefixGraph_eq_restrictClients]; exact inst.presented_isMax t)).2
        have hcard2 := (hP.isMaxMatching_restrict_covers A_curr
          (by rw [hA_curr, ← prefixGraph_eq_restrictClients]; exact hmax)).2
        have hA_ne : order t ∈ A_curr ∧ order t ∉ A_prev := by
          refine ⟨mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self _⟩, rfl⟩, ?_⟩
          intro hmem
          rcases mem_image.mp hmem with ⟨j, hj, heq⟩
          have : j = t := order.injective heq
          have := (mem_filter.mp hj).2
          omega
        have hsub : A_prev ⊂ A_curr := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun c hc ↦ ?_, fun heq ↦ hA_ne.2 (heq ▸ hA_ne.1)⟩
          rcases mem_image.mp hc with ⟨j, hj, rfl⟩
          exact mem_image.mpr
            ⟨j, mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp hj).2⟩, rfl⟩
        have hlt := Finset.card_lt_card hsub
        omega
      obtain ⟨p, hp, hplen⟩ := exists_isAugmentingPath_of_sapStep hM_max hM_not_max
      have hrec_eq : inst.stepRecourse (sapAlgorithm.run inst) t = pathEdgeLength p := by
        rw [sapAlgorithm_stepRecourse_eq]; exact hplen
      have hD'_sub : prevChordEdges i ⊆ chordFinset G H := by
        intro e he
        rcases mem_image.mp he with ⟨l, _, rfl⟩
        exact (d l).property
      have hdi_not : (d i).val ∉ prevChordEdges i := by
        intro hmem
        rcases mem_image.mp hmem with ⟨l, hl, hval⟩
        have hl_lt : l.val < i.val := (mem_filter.mp hl).2
        have : l = i := d.injective (Subtype.ext hval)
        omega
      have hcurr_eq : revealedClients order (t.val + 1) =
          {c | (∃ v : V, c = .inl v) ∨ ∃ ch : chordFinset G H,
            c = .inr ch ∧ (ch.val ∈ prevChordEdges i ∨ ch = d i)} := by
        rw [revealedClients_succ order t, horder_chord i, hprev_eq_revealed i]
        ext c
        simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
        cases c with
        | inl v => simp
        | inr ch =>
          constructor
          · rintro (heq | ⟨⟨_, h⟩ | ⟨ch', heq, hmem⟩⟩)
            · exact Or.inr ⟨ch, rfl, Or.inr (Sum.inr.inj heq)⟩
            · simp at h
            · rcases Sum.inr.inj heq with rfl
              exact Or.inr ⟨ch, rfl, Or.inl hmem⟩
          · rintro (⟨_, h⟩ | ⟨ch', heq, hmem | rfl⟩)
            · simp at h
            · rcases Sum.inr.inj heq with rfl
              exact Or.inr (Or.inr ⟨ch, rfl, hmem⟩)
            · rcases Sum.inr.inj heq with rfl
              exact Or.inl rfl
      have hM_prev_cast : IsMaxMatching
          ((incidenceBipartiteGraph G H).restrictClients
            {c | (∃ v : V, c = .inl v) ∨ ∃ ch : chordFinset G H,
              c = .inr ch ∧ ch.val ∈ prevChordEdges i}) (inst.presented t) := by
        rw [← hprev_eq_revealed i, ← prefixGraph_eq_restrictClients]
        exact inst.presented_isMax t
      have hp_cast : IsAugmentingPath
          ((incidenceBipartiteGraph G H).restrictClients
            {c | (∃ v : V, c = .inl v) ∨ ∃ ch : chordFinset G H,
              c = .inr ch ∧ (ch.val ∈ prevChordEdges i ∨ ch = d i)})
          (inst.presented t) (.inr (d i)) p := by
        rw [← hcurr_eq, ← prefixGraph_eq_restrictClients]
        simpa [t, horder_chord i] using hp
      have hlem := lem_paths_incidence_graph hD'_sub hdi_not hM_prev_cast hp_cast
      have hdist_gt : (G'.girth : ℕ∞) ≤
          2 * edgeSetEdist G' {(d i).val}
            {e' ∈ G.edgeSet \ (prevChordEdges i : Set (Sym2 V)) |
              ∃ s : G.edgeFinset, s.val = e' ∧ s ∉ matchedServers (inst.presented t)} + 5 := by
        have hall : ∀ e' ∈ {e' ∈ G.edgeSet \ (prevChordEdges i : Set (Sym2 V)) |
            ∃ s : G.edgeFinset, s.val = e' ∧ s ∉ matchedServers (inst.presented t)},
            ∀ u ∈ (d i).val, ∀ v ∈ e', (G'.girth : ℕ∞) ≤ 2 * G'.edist u v + 5 := by
          intro e' ⟨he'G', s, hs_val, hs_not⟩ u hu v hv
          have hnot_ball : ¬ (2 * edgeSetEdist G' {(d i).val} {e'} + 6 ≤ (G'.girth : ℕ∞)) := by
            intro hle
            have he'G'' : s.val ∈ G'.edgeSet := by
              rw [hs_val, SimpleGraph.edgeSet_deleteEdges]; exact he'G'
            exact hs_not (hcov_ball s he'G'' (by simpa [hs_val] using hle))
          have hlt : (G'.girth : ℕ∞) < 2 * edgeSetEdist G' {(d i).val} {e'} + 6 :=
            lt_of_not_ge hnot_ball
          have hlt2 : (G'.girth : ℕ∞) < 2 * G'.edist u v + 6 :=
            lt_of_lt_of_le hlt (by gcongr; exact edgeSetEdist_le rfl rfl hu hv)
          cases hd_val : G'.edist u v with
          | top => simp
          | coe m =>
            rw [hd_val] at hlt2
            have hlt_nat : G'.girth < 2 * m + 6 := by exact_mod_cast hlt2
            have hle_nat : G'.girth ≤ 2 * m + 5 := by omega
            exact_mod_cast hle_nat
        by_cases h5 : G'.girth ≤ 5
        · calc
            (G'.girth : ℕ∞) ≤ (5 : ℕ∞) := Nat.cast_le.mpr h5
            _ ≤ 2 * edgeSetEdist G' {(d i).val} _ + 5 := le_add_self
        · push Not at h5
          let m : ℕ := (G'.girth - 4) / 2
          have hm_ge : G'.girth ≤ 2 * m + 5 := by omega
          have hm_le_edist : (m : ℕ∞) ≤ edgeSetEdist G' {(d i).val}
              {e' ∈ G.edgeSet \ (prevChordEdges i : Set (Sym2 V)) |
                ∃ s : G.edgeFinset, s.val = e' ∧ s ∉ matchedServers (inst.presented t)} := by
            rw [le_edgeSetEdist_iff]
            intro e₁ he₁ e₂ he₂ u hu v hv
            rw [Set.mem_singleton_iff] at he₁
            subst he₁
            have hbound := hall e₂ he₂ u hu v hv
            cases hd_val : G'.edist u v with
            | top => exact le_top
            | coe dval =>
              rw [hd_val] at hbound
              have hnat : G'.girth ≤ 2 * dval + 5 := by exact_mod_cast hbound
              exact Nat.cast_le.mpr (by omega)
          calc
            (G'.girth : ℕ∞) ≤ ((2 * m + 5 : ℕ) : ℕ∞) := Nat.cast_le.mpr hm_ge
            _ = 2 * (m : ℕ∞) + 5 := by push_cast; rfl
            _ ≤ 2 * edgeSetEdist G' {(d i).val} _ + 5 := by gcongr
      have hcomb : (G'.girth : ℕ∞) ≤ (pathEdgeLength p : ℕ∞) + 4 :=
        calc
          (G'.girth : ℕ∞)
              ≤ 2 * edgeSetEdist G' {(d i).val} _ + 5 := hdist_gt
          _ = (2 * edgeSetEdist G' {(d i).val} _ + 1) + 4 := by ring
          _ ≤ (pathEdgeLength p : ℕ∞) + 4 := by gcongr
      have hcomb_nat : G'.girth ≤ pathEdgeLength p + 4 := by exact_mod_cast hcomb
      change (G'.girth : ℤ) - 5 ≤ (inst.stepRecourse (sapAlgorithm.run inst) t : ℤ)
      rw [hrec_eq]
      omega
    have hsum_lb :
        (∑ i : Fin k, ((G.deleteEdges (prevChordEdges i : Set (Sym2 V))).girth : ℤ)) - 5 * (k : ℤ) ≤
          (∑ i : Fin k,
            (inst.stepRecourse (sapAlgorithm.run inst) ⟨nV + i.val, by omega⟩ : ℤ)) := by
      have h1 : ∑ i : Fin k, (((G.deleteEdges (prevChordEdges i : Set (Sym2 V))).girth : ℤ) - 5) ≤
          ∑ i : Fin k, (inst.stepRecourse (sapAlgorithm.run inst) ⟨nV + i.val, by omega⟩ : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ hstep_lb i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm] at h1
      exact h1
    have hsum_cast :
        (∑ i : Fin k, (inst.stepRecourse (sapAlgorithm.run inst) ⟨nV + i.val, by omega⟩ : ℤ)) ≤
          (inst.totalRecourse exec : ℤ) := by
      have hnat : ∑ i : Fin k, inst.stepRecourse (sapAlgorithm.run inst) ⟨nV + i.val, by omega⟩ ≤
          inst.totalRecourse exec := hsub_sum.trans hopt
      exact_mod_cast hnat
    exact hsum_lb.trans hsum_cast

end Papers.arxiv_2608_22524
