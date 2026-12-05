module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Aoshima, Takashi Horiyama, Atsuki
   Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi, "Hardness of Forcing
   Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3", arXiv:2608.18617,
   https://arxiv.org/abs/2608.18617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18617.Defs
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Set.Card

/-!
# Section 2: `NP` Membership of Forcing and Anti-Forcing Perfect Matching Problems

Formalizes Lemma 1 (`\label{lem:FPM_in_NP}`, `arXiv.tex:132-142`) and Lemma 2
(`\label{lem:AFPM_in_NP}`, `arXiv.tex:147-158`) of `arXiv:2608.18617`, together with `NP`
membership of all restricted bipartite maximum-degree-`d` variants:

* `Papers.arxiv_2608_18617.lem_FPM_in_NP`: `ForcingGPM` and `ForcingPM` belong to `NP`.
* `Papers.arxiv_2608_18617.lem_AFPM_in_NP`: `AntiForcingGPM` and `AntiForcingPM` belong to `NP`.
* `Papers.arxiv_2608_18617.ForcingGPMBipartiteMaxDeg_mem_NP`,
  `Papers.arxiv_2608_18617.AntiForcingGPMBipartiteMaxDeg_mem_NP`,
  `Papers.arxiv_2608_18617.ForcingPMBipartiteMaxDeg_mem_NP`,
  `Papers.arxiv_2608_18617.AntiForcingPMBipartiteMaxDeg_mem_NP`: restricted `NP` membership.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] encForcingGPMInstance_graph_polyTime
  encForcingGPMInstance_matching_polyTime encForcingGPMInstance_bound_polyTime
  encForcingGPMInstance_mk_polyTime encForcingPMInstance_graph_polyTime
  encForcingPMInstance_bound_polyTime encForcingPMInstance_mk_polyTime

/-! ### Edge-list subset correspondence with `Sym2 {v // v ∈ G.vertices}` -/

private def finsetToEdgeSet (G : Graph) (S : Finset (ℕ × ℕ)) :
    Set (Sym2 { v // v ∈ G.vertices }) :=
  { s | ∃ u v : { w // w ∈ G.vertices },
      s = s(u, v) ∧ ((u.val, v.val) ∈ S ∨ (v.val, u.val) ∈ S) ∧ G.induced.Adj u v }

private theorem finsetToEdgeSet_subset (G : Graph) (S : Finset (ℕ × ℕ)) :
    finsetToEdgeSet G S ⊆ G.induced.edgeSet := by
  rintro _ ⟨u, v, rfl, _, hadj⟩
  exact hadj

private theorem mem_finsetToEdgeSet_mk {G : Graph} {S : Finset (ℕ × ℕ)}
    {u v : { w // w ∈ G.vertices }} :
    s(u, v) ∈ finsetToEdgeSet G S ↔
      ((u.val, v.val) ∈ S ∨ (v.val, u.val) ∈ S) ∧ G.induced.Adj u v := by
  constructor
  · rintro ⟨a, b, hs, hmem, hadj⟩
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hmem, hadj⟩
    · exact ⟨hmem.symm, hadj.symm⟩
  · intro ⟨hmem, hadj⟩
    exact ⟨u, v, rfl, hmem, hadj⟩

private theorem ncard_finsetToEdgeSet {G : Graph} {l : List (ℕ × ℕ)}
    (hl : l.Nodup) (hsub : ∀ e ∈ l, e ∈ G.edgeList) :
    (finsetToEdgeSet G l.toFinset).ncard = l.length := by
  have helem : ∀ i : Fin l.length,
      (l[i.val]).1 ∈ G.vertices ∧ (l[i.val]).2 ∈ G.vertices ∧
        G.induced.Adj ⟨(l[i.val]).1, (Graph.of_mem_edgeList (hsub _ (List.getElem_mem _))).2.2.1⟩
          ⟨(l[i.val]).2, (Graph.of_mem_edgeList (hsub _ (List.getElem_mem _))).2.2.2⟩ := by
    intro i
    have hm := Graph.of_mem_edgeList (hsub l[i.val] (List.getElem_mem i.isLt))
    exact ⟨hm.2.2.1, hm.2.2.2, (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr
      ⟨hm.2.1, Or.inl hm.1⟩⟩
  let toEdge : Fin l.length → finsetToEdgeSet G l.toFinset := fun i ↦
    ⟨s(⟨(l[i.val]).1, (helem i).1⟩, ⟨(l[i.val]).2, (helem i).2.1⟩),
      ⟨_, _, rfl, Or.inl (List.mem_toFinset.mpr (List.getElem_mem i.isLt)), (helem i).2.2⟩⟩
  have hinj : Function.Injective toEdge := by
    intro i j hij
    have hs : s((⟨(l[i.val]).1, (helem i).1⟩ : { w // w ∈ G.vertices }),
        ⟨(l[i.val]).2, (helem i).2.1⟩) =
        s(⟨(l[j.val]).1, (helem j).1⟩, ⟨(l[j.val]).2, (helem j).2.1⟩) :=
      congrArg Subtype.val hij
    have hp : l[i.val] = l[j.val] ∨ l[i.val] = (l[j.val]).swap := by
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · right
        exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    obtain ⟨ia, hia, ha⟩ := Graph.exists_getD_edgeList (hsub l[i.val] (List.getElem_mem i.isLt))
    obtain ⟨jb, hjb, hb⟩ := Graph.exists_getD_edgeList (hsub l[j.val] (List.getElem_mem j.isLt))
    have hij_ab : ia = jb :=
      Graph.eq_of_getD_edgeList hia hjb (by rw [ha, hb]; exact hp)
    have hval_eq : l[i.val] = l[j.val] := by rw [← ha, ← hb, hij_ab]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl).mp hval_eq)
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨s, u, v, rfl, hmem, _⟩
    rcases hmem with hm | hm
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      dsimp only [toEdge]
      have h1 : (l[i]).1 = u.val := congrArg Prod.fst heq
      have h2 : (l[i]).2 = v.val := congrArg Prod.snd heq
      congr 1 <;> exact Subtype.ext (by assumption)
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      dsimp only [toEdge]
      rw [Sym2.eq_swap]
      have h1 : (l[i]).1 = v.val := congrArg Prod.fst heq
      have h2 : (l[i]).2 = u.val := congrArg Prod.snd heq
      congr 1 <;> exact Subtype.ext (by assumption)
  have hcard := Nat.card_congr (Equiv.ofBijective toEdge ⟨hinj, hsurj⟩)
  simpa [Set.ncard_def] using hcard.symm

private theorem ncard_finsetToEdgeSet_finset {G : Graph} {S : Finset (ℕ × ℕ)}
    (hsub : ∀ e ∈ S, e ∈ G.edgeList) :
    (finsetToEdgeSet G S).ncard = S.card := by
  have hl := ncard_finsetToEdgeSet S.nodup_toList (fun e he ↦ hsub e (Finset.mem_toList.mp he))
  have hto : S.toList.toFinset = S := by
    ext x
    simp
  rw [hto, Finset.length_toList] at hl
  exact hl

private theorem exists_finset_subset_edgeList_of_edgeSet_subset (G : Graph)
    {E₀ : Set (Sym2 { v // v ∈ G.vertices })} (hE₀ : E₀ ⊆ G.induced.edgeSet) :
    ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ G.edgeList) ∧ finsetToEdgeSet G S = E₀ := by
  classical
  let S : Finset (ℕ × ℕ) := G.edgeList.toFinset.filter fun e ↦
    ∃ (hu : e.1 ∈ G.vertices) (hv : e.2 ∈ G.vertices), s(⟨e.1, hu⟩, ⟨e.2, hv⟩) ∈ E₀
  refine ⟨S, fun e he ↦ List.mem_toFinset.mp (Finset.mem_filter.mp he).1, ?_⟩
  ext s
  induction s using Sym2.ind with
  | _ u v =>
    rw [mem_finsetToEdgeSet_mk]
    constructor
    · rintro ⟨hm | hm, _⟩
      · obtain ⟨_, _, _, hs⟩ := Finset.mem_filter.mp hm
        exact hs
      · obtain ⟨_, _, _, hs⟩ := Finset.mem_filter.mp hm
        rwa [Sym2.eq_swap] at hs
    · intro hs
      have hadj : G.induced.Adj u v := hE₀ hs
      refine ⟨?_, hadj⟩
      rcases Graph.exists_mem_edgeList hadj with he | he
      · left
        rw [Finset.mem_filter]
        exact ⟨List.mem_toFinset.mpr he, u.2, v.2, hs⟩
      · right
        rw [Finset.mem_filter]
        exact ⟨List.mem_toFinset.mpr he, v.2, u.2, Sym2.eq_swap ▸ hs⟩

private theorem induced_deleteUndirEdges_eq (G : Graph) (l : List (ℕ × ℕ)) :
    (deleteUndirEdges G l).induced = G.induced.deleteEdges (finsetToEdgeSet G l.toFinset) := by
  apply _root_.SimpleGraph.ext
  funext (u : { v // v ∈ G.vertices }) (v : { v // v ∈ G.vertices })
  apply propext
  have hlhs : (deleteUndirEdges G l).induced.Adj u v ↔
      G.toSimpleGraph.Adj u.val v.val ∧ (u.val, v.val) ∉ l ∧ (v.val, u.val) ∉ l :=
    Graph.induced_adj.trans toSimpleGraph_deleteUndirEdges_adj
  have hrhs : (G.induced.deleteEdges (finsetToEdgeSet G l.toFinset)).Adj u v ↔
      G.toSimpleGraph.Adj u.val v.val ∧
        ¬ (((u.val, v.val) ∈ l ∨ (v.val, u.val) ∈ l) ∧ G.toSimpleGraph.Adj u.val v.val) := by
    rw [deleteEdges_adj, mem_finsetToEdgeSet_mk, Graph.induced_adj, List.mem_toFinset,
      List.mem_toFinset]
  have hmid : (G.toSimpleGraph.Adj u.val v.val ∧ (u.val, v.val) ∉ l ∧ (v.val, u.val) ∉ l) ↔
      (G.toSimpleGraph.Adj u.val v.val ∧
        ¬ (((u.val, v.val) ∈ l ∨ (v.val, u.val) ∈ l) ∧ G.toSimpleGraph.Adj u.val v.val)) := by
    tauto
  exact (hlhs.trans hmid).trans hrhs.symm

/-! ### Conflict-edge deletion for forcing sets -/

private def sharesEndpoint (e f : ℕ × ℕ) : Bool :=
  decide (f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2)

private def sameUndirEdge (e f : ℕ × ℕ) : Bool :=
  decide (f = e ∨ (f.2, f.1) = e)

private def deleteConflictEdges (G : Graph) (l : List (ℕ × ℕ)) : Graph :=
  ⟨G.vertices, G.edges.filter fun f ↦
    l.all fun e ↦ !sharesEndpoint e f || sameUndirEdge e f⟩

private def decideIsMatchingList (l : List (ℕ × ℕ)) : Bool :=
  l.all fun e₁ ↦ l.all fun e₂ ↦ !sharesEndpoint e₁ e₂ || sameUndirEdge e₁ e₂

private theorem computableInPolyTime_deleteConflictEdges :
    ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) ↦ deleteConflictEdges p.1 p.2)
      (encPair encGraph Graph.encMatching) encGraph := by
  unfold deleteConflictEdges sharesEndpoint sameUndirEdge Graph.encMatching
  have hinner : ComputableInPolyTime
      (fun q : ((Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        !decide (q.1.2.1 = q.2.1 ∨ q.1.2.1 = q.2.2 ∨ q.1.2.2 = q.2.1 ∨ q.1.2.2 = q.2.2) ||
          decide (q.1.2 = q.2 ∨ (q.1.2.2, q.1.2.1) = q.2))
      (encPair
        (encPair (encPair encGraph (encList (encPair encNat encNat))) (encPair encNat encNat))
        (encPair encNat encNat)) encBool := by
    fun_prop
  have hall : ComputableInPolyTime
      (fun r : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        r.1.2.all fun e ↦
          !decide (r.2.1 = e.1 ∨ r.2.1 = e.2 ∨ r.2.2 = e.1 ∨ r.2.2 = e.2) ||
            decide (r.2 = e ∨ (r.2.2, r.2.1) = e))
      (encPair (encPair encGraph (encList (encPair encNat encNat))) (encPair encNat encNat))
      encBool :=
    allWithInput (snd _ _ |>.comp (fst _ _)) hinner
  have hfilt : ComputableInPolyTime
      (fun p : Graph × List (ℕ × ℕ) ↦ p.1.edges.filter fun f ↦
        p.2.all fun e ↦
          !decide (f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2) ||
            decide (f = e ∨ (f.2, f.1) = e))
      (encPair encGraph (encList (encPair encNat encNat))) (encList (encPair encNat encNat)) :=
    filterWithInput (encGraph_edges_polyTime (fst _ _)) hall
  exact encGraph_mk_polyTime (encGraph_vertices_polyTime (fst _ _)) hfilt

private theorem computableInPolyTime_decideIsMatchingList :
    ComputableInPolyTime decideIsMatchingList Graph.encMatching encBool := by
  unfold decideIsMatchingList sharesEndpoint sameUndirEdge Graph.encMatching
  have hinner : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        !decide (q.2.1 = q.1.2.1 ∨ q.2.1 = q.1.2.2 ∨ q.2.2 = q.1.2.1 ∨ q.2.2 = q.1.2.2) ||
          decide (q.2 = q.1.2 ∨ (q.2.2, q.2.1) = q.1.2))
      (encPair (encPair (encList (encPair encNat encNat)) (encPair encNat encNat))
        (encPair encNat encNat)) encBool := by
    fun_prop
  have hall2 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1.all fun e₂ ↦
        !decide (e₂.1 = p.2.1 ∨ e₂.1 = p.2.2 ∨ e₂.2 = p.2.1 ∨ e₂.2 = p.2.2) ||
          decide (e₂ = p.2 ∨ (e₂.2, e₂.1) = p.2))
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) encBool :=
    allWithInput (fst _ _) hinner
  exact allWithInput id' hall2

private theorem induced_deleteConflictEdges_adj {G : Graph} {l : List (ℕ × ℕ)}
    {u v : { w // w ∈ G.vertices }} :
    (deleteConflictEdges G l).induced.Adj u v ↔
      G.induced.Adj u v ∧
        ∀ e ∈ l, (u.val = e.1 ∨ u.val = e.2 ∨ v.val = e.1 ∨ v.val = e.2) →
          (u.val, v.val) = e ∨ (v.val, u.val) = e := by
  simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, deleteConflictEdges, List.mem_filter,
    List.all_eq_true, sharesEndpoint, sameUndirEdge, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, ⟨h1, hall⟩ | ⟨h2, hall⟩⟩
    · refine ⟨⟨hne, Or.inl h1⟩, fun e he hsh ↦ ?_⟩
      rcases hall e he with hns | hsame
      · exact (hns hsh).elim
      · exact hsame
    · refine ⟨⟨hne, Or.inr h2⟩, fun e he hsh ↦ ?_⟩
      rcases hall e he with hns | hsame
      · refine (hns ?_).elim
        tauto
      · exact hsame.symm
  · rintro ⟨⟨hne, h1 | h2⟩, hall⟩
    · refine ⟨hne, Or.inl ⟨h1, fun e he ↦ ?_⟩⟩
      by_cases hsh : u.val = e.1 ∨ u.val = e.2 ∨ v.val = e.1 ∨ v.val = e.2
      · exact Or.inr (hall e he hsh)
      · exact Or.inl hsh
    · refine ⟨hne, Or.inr ⟨h2, fun e he ↦ ?_⟩⟩
      by_cases hsh : v.val = e.1 ∨ v.val = e.2 ∨ u.val = e.1 ∨ u.val = e.2
      · refine Or.inr ?_
        have hsh' : u.val = e.1 ∨ u.val = e.2 ∨ v.val = e.1 ∨ v.val = e.2 := by tauto
        exact (hall e he hsh').symm
      · exact Or.inl hsh

private theorem perfectMatching_deleteConflictEdges_iff {G : Graph} {l : List (ℕ × ℕ)}
    (hsub : ∀ e ∈ l, e ∈ G.edgeList) (_hmat : decideIsMatchingList l = true)
    (M : G.induced.Subgraph) :
    (∃ N : (deleteConflictEdges G l).induced.Subgraph,
      N.IsPerfectMatching ∧ ∀ u v : { w // w ∈ G.vertices }, N.Adj u v ↔ M.Adj u v) ↔
      M.IsPerfectMatching ∧ finsetToEdgeSet G l.toFinset ⊆ M.edgeSet := by
  constructor
  · rintro ⟨N, hN, hNM⟩
    have hM : M.IsPerfectMatching := by
      rw [Subgraph.isPerfectMatching_iff]
      intro u
      obtain ⟨v, huv, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hN u
      exact ⟨v, (hNM u v).mp huv, fun w huw ↦ huniq w ((hNM u w).mpr huw)⟩
    refine ⟨hM, ?_⟩
    intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨hm, hadjG⟩ := mem_finsetToEdgeSet_mk.mp hs
      obtain ⟨w, huw, -⟩ := Subgraph.isPerfectMatching_iff.mp hN u
      have huw_conf := (induced_deleteConflictEdges_adj).mp (N.adj_sub huw)
      rcases hm with h_uv | h_vu
      · rcases huw_conf.2 (u.val, v.val) (List.mem_toFinset.mp h_uv) (Or.inl rfl) with heq | heq
        · injection heq with _ h2
          have hwv : w = v := Subtype.ext h2
          exact (hNM u v).mp (hwv ▸ huw)
        · injection heq with _ h2
          exact (hadjG.ne (Subtype.ext h2)).elim
      · rcases huw_conf.2 (v.val, u.val) (List.mem_toFinset.mp h_vu)
          (Or.inr (Or.inl rfl)) with heq | heq
        · injection heq with h1 _
          exact (hadjG.ne (Subtype.ext h1)).elim
        · injection heq with h1 _
          have hwv : w = v := Subtype.ext h1
          exact (hNM u v).mp (hwv ▸ huw)
  · rintro ⟨hM, hFM⟩
    have hadj_sub : ∀ u v : { w // w ∈ G.vertices },
        M.Adj u v → (deleteConflictEdges G l).induced.Adj u v := by
      intro u v huv
      rw [induced_deleteConflictEdges_adj]
      refine ⟨M.adj_sub huv, fun e he hsh ↦ ?_⟩
      obtain ⟨he_mem, he_ne, he1, he2⟩ := Graph.of_mem_edgeList (hsub e he)
      have he_adjG : G.induced.Adj ⟨e.1, he1⟩ ⟨e.2, he2⟩ :=
        (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨he_ne, Or.inl he_mem⟩
      have heM : M.Adj ⟨e.1, he1⟩ ⟨e.2, he2⟩ :=
        hFM (mem_finsetToEdgeSet_mk.mpr ⟨Or.inl (List.mem_toFinset.mpr he), he_adjG⟩)
      rcases hsh with hu1 | hu2 | hv1 | hv2
      · have hue : u = ⟨e.1, he1⟩ := Subtype.ext hu1
        subst hue
        obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨e.1, he1⟩
        have hve := (huniq v huv).trans (huniq ⟨e.2, he2⟩ heM).symm
        left; exact Prod.ext rfl (congrArg Subtype.val hve)
      · have hue : u = ⟨e.2, he2⟩ := Subtype.ext hu2
        subst hue
        obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨e.2, he2⟩
        have hve := (huniq v huv).trans (huniq ⟨e.1, he1⟩ (M.adj_symm heM)).symm
        right; exact Prod.ext (congrArg Subtype.val hve) rfl
      · have hve : v = ⟨e.1, he1⟩ := Subtype.ext hv1
        subst hve
        obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨e.1, he1⟩
        have hue := (huniq u (M.adj_symm huv)).trans (huniq ⟨e.2, he2⟩ heM).symm
        right; exact Prod.ext rfl (congrArg Subtype.val hue)
      · have hve : v = ⟨e.2, he2⟩ := Subtype.ext hv2
        subst hve
        obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨e.2, he2⟩
        have hue := (huniq u (M.adj_symm huv)).trans (huniq ⟨e.1, he1⟩ (M.adj_symm heM)).symm
        left; exact Prod.ext (congrArg Subtype.val hue) rfl
    let N : (deleteConflictEdges G l).induced.Subgraph :=
      { verts := Set.univ
        Adj := M.Adj
        adj_sub := fun {u v} h ↦ hadj_sub u v h
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ M.adj_symm h⟩ }
    refine ⟨N, ?_, fun _ _ ↦ Iff.rfl⟩
    rw [Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨v, huv, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM u
    exact ⟨v, huv, huniq⟩

private theorem unique_deleteConflictEdges_iff_exists_isForcingSet {G : Graph} {l : List (ℕ × ℕ)}
    (hsub : ∀ e ∈ l, e ∈ G.edgeList) (hmat : decideIsMatchingList l = true) :
    (∃! N : (deleteConflictEdges G l).induced.Subgraph, N.IsPerfectMatching) ↔
      ∃ M : G.induced.Subgraph, IsForcingSet G.induced M (finsetToEdgeSet G l.toFinset) := by
  constructor
  · rintro ⟨N, hN, huniq⟩
    let M : G.induced.Subgraph :=
      { verts := Set.univ
        Adj := N.Adj
        adj_sub := fun {u v} h ↦ ((induced_deleteConflictEdges_adj).mp (N.adj_sub h)).1
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ N.adj_symm h⟩ }
    have hMF : M.IsPerfectMatching ∧ finsetToEdgeSet G l.toFinset ⊆ M.edgeSet :=
      (perfectMatching_deleteConflictEdges_iff hsub hmat M).mp ⟨N, hN, fun _ _ ↦ Iff.rfl⟩
    refine ⟨M, (PaperLib.SimpleGraph.isForcingSet_iff).mpr ⟨hMF.1, hMF.2, fun M' hM' hsubM' ↦ ?_⟩⟩
    obtain ⟨N', hN', hN'M'⟩ :=
      (perfectMatching_deleteConflictEdges_iff hsub hmat M').mpr ⟨hM', hsubM'⟩
    have hNN' : N' = N := huniq N' hN'
    ext u v
    · simp [hM'.2.verts_eq_univ, hMF.1.2.verts_eq_univ]
    · rw [← hN'M' u v, hNN']
  · rintro ⟨M, hfs⟩
    obtain ⟨hM, hFM, huniqM⟩ := (PaperLib.SimpleGraph.isForcingSet_iff).mp hfs
    obtain ⟨N, hN, hNM⟩ := (perfectMatching_deleteConflictEdges_iff hsub hmat M).mpr ⟨hM, hFM⟩
    refine ⟨N, hN, fun N' hN' ↦ ?_⟩
    let M' : G.induced.Subgraph :=
      { verts := Set.univ
        Adj := N'.Adj
        adj_sub := fun {u v} h ↦ ((induced_deleteConflictEdges_adj).mp (N'.adj_sub h)).1
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ N'.adj_symm h⟩ }
    have hM'F : M'.IsPerfectMatching ∧ finsetToEdgeSet G l.toFinset ⊆ M'.edgeSet :=
      (perfectMatching_deleteConflictEdges_iff hsub hmat M').mp ⟨N', hN', fun _ _ ↦ Iff.rfl⟩
    have hM'M : M' = M := huniqM M' hM'F.1 hM'F.2
    ext u v
    · simp [hN'.2.verts_eq_univ, hN.2.verts_eq_univ]
    · rw [hNM u v, ← hM'M]

private theorem decideIsMatchingList_of_subset_perfectMatching {G : Graph} {l : List (ℕ × ℕ)}
    (hsub : ∀ e ∈ l, e ∈ G.edgeList) {M : G.induced.Subgraph} (hM : M.IsPerfectMatching)
    (hFM : finsetToEdgeSet G l.toFinset ⊆ M.edgeSet) :
    decideIsMatchingList l = true := by
  simp only [decideIsMatchingList, List.all_eq_true, sharesEndpoint, sameUndirEdge,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  intro e₁ he₁ e₂ he₂
  by_cases hsh : e₂.1 = e₁.1 ∨ e₂.1 = e₁.2 ∨ e₂.2 = e₁.1 ∨ e₂.2 = e₁.2
  · right
    obtain ⟨h1_mem, h1_ne, h1a, h1b⟩ := Graph.of_mem_edgeList (hsub e₁ he₁)
    obtain ⟨h2_mem, h2_ne, h2a, h2b⟩ := Graph.of_mem_edgeList (hsub e₂ he₂)
    have hM1 : M.Adj ⟨e₁.1, h1a⟩ ⟨e₁.2, h1b⟩ :=
      hFM (mem_finsetToEdgeSet_mk.mpr ⟨Or.inl (List.mem_toFinset.mpr he₁),
        (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨h1_ne, Or.inl h1_mem⟩⟩)
    have hM2 : M.Adj ⟨e₂.1, h2a⟩ ⟨e₂.2, h2b⟩ :=
      hFM (mem_finsetToEdgeSet_mk.mpr ⟨Or.inl (List.mem_toFinset.mpr he₂),
        (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨h2_ne, Or.inl h2_mem⟩⟩)
    rcases hsh with h | h | h | h
    · have heq_u : (⟨e₂.1, h2a⟩ : { w // w ∈ G.vertices }) = ⟨e₁.1, h1a⟩ := Subtype.ext h
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨e₁.1, h1a⟩
      have hv := (huniq ⟨e₂.2, h2b⟩ (heq_u ▸ hM2)).trans (huniq ⟨e₁.2, h1b⟩ hM1).symm
      left; exact Prod.ext h (congrArg Subtype.val hv)
    · have heq_u : (⟨e₂.1, h2a⟩ : { w // w ∈ G.vertices }) = ⟨e₁.2, h1b⟩ := Subtype.ext h
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨e₁.2, h1b⟩
      have hv := (huniq ⟨e₂.2, h2b⟩ (heq_u ▸ hM2)).trans
        (huniq ⟨e₁.1, h1a⟩ (M.adj_symm hM1)).symm
      right; exact Prod.ext (congrArg Subtype.val hv) h
    · have heq_v : (⟨e₂.2, h2b⟩ : { w // w ∈ G.vertices }) = ⟨e₁.1, h1a⟩ := Subtype.ext h
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨e₁.1, h1a⟩
      have hu := (huniq ⟨e₂.1, h2a⟩ (heq_v ▸ M.adj_symm hM2)).trans
        (huniq ⟨e₁.2, h1b⟩ hM1).symm
      right; exact Prod.ext h (congrArg Subtype.val hu)
    · have heq_v : (⟨e₂.2, h2b⟩ : { w // w ∈ G.vertices }) = ⟨e₁.2, h1b⟩ := Subtype.ext h
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨e₁.2, h1b⟩
      have hu := (huniq ⟨e₂.1, h2a⟩ (heq_v ▸ M.adj_symm hM2)).trans
        (huniq ⟨e₁.1, h1a⟩ (M.adj_symm hM1)).symm
      left; exact Prod.ext (congrArg Subtype.val hu) h
  · exact Or.inl hsh

private theorem finsetToEdgeSet_subset_matchingSubgraph_iff {G : Graph} {edges l : List (ℕ × ℕ)}
    (hsub : ∀ e ∈ l, e ∈ G.edgeList) :
    (∀ e ∈ l, e ∈ edges ∨ (e.2, e.1) ∈ edges) ↔
      finsetToEdgeSet G l.toFinset ⊆ (matchingSubgraph G edges).edgeSet := by
  constructor
  · intro h s hs
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨hm, hadj⟩ := mem_finsetToEdgeSet_mk.mp hs
      rw [Subgraph.mem_edgeSet, matchingSubgraph_adj]
      refine ⟨hadj, ?_⟩
      rcases hm with h1 | h2
      · exact h (u.val, v.val) (List.mem_toFinset.mp h1)
      · exact (h (v.val, u.val) (List.mem_toFinset.mp h2)).symm
  · intro h e he
    obtain ⟨he_mem, he_ne, he1, he2⟩ := Graph.of_mem_edgeList (hsub e he)
    have hadj : G.induced.Adj ⟨e.1, he1⟩ ⟨e.2, he2⟩ :=
      (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨he_ne, Or.inl he_mem⟩
    have hm := h (mem_finsetToEdgeSet_mk.mpr ⟨Or.inl (List.mem_toFinset.mpr he), hadj⟩)
    exact (matchingSubgraph_adj.mp hm).2

private theorem finsetToEdgeSet_disjoint_matchingSubgraph_iff {G : Graph} {edges l : List (ℕ × ℕ)}
    (hsub : ∀ e ∈ l, e ∈ G.edgeList) :
    (∀ e ∈ l, e ∉ edges ∧ (e.2, e.1) ∉ edges) ↔
      Disjoint (matchingSubgraph G edges).edgeSet (finsetToEdgeSet G l.toFinset) := by
  rw [Set.disjoint_left]
  constructor
  · intro h s hsM hsA
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨_, hor⟩ := matchingSubgraph_adj.mp hsM
      obtain ⟨hm, _⟩ := mem_finsetToEdgeSet_mk.mp hsA
      rcases hm with h1 | h2
      · have hn := h (u.val, v.val) (List.mem_toFinset.mp h1)
        exact hor.elim hn.1 hn.2
      · have hn := h (v.val, u.val) (List.mem_toFinset.mp h2)
        exact hor.elim hn.2 hn.1
  · intro h e he
    obtain ⟨he_mem, he_ne, he1, he2⟩ := Graph.of_mem_edgeList (hsub e he)
    have hadj : G.induced.Adj ⟨e.1, he1⟩ ⟨e.2, he2⟩ :=
      (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨he_ne, Or.inl he_mem⟩
    have hsA : s((⟨e.1, he1⟩ : { w // w ∈ G.vertices }), ⟨e.2, he2⟩) ∈
        finsetToEdgeSet G l.toFinset :=
      mem_finsetToEdgeSet_mk.mpr ⟨Or.inl (List.mem_toFinset.mpr he), hadj⟩
    refine ⟨fun h1 ↦ h (matchingSubgraph_adj.mpr ⟨hadj, Or.inl h1⟩) hsA,
      fun h2 ↦ h (matchingSubgraph_adj.mpr ⟨hadj, Or.inr h2⟩) hsA⟩

/-! ### `NP` membership of `ForcingGPM` and `ForcingPM` (Lemma 1) -/

/-- `ForcingGPM` belongs to `NP` (`arXiv.tex:132-142`). -/
theorem ForcingGPM_mem_NP : ForcingGPM ∈ NP encForcingGPMInstance := by
  let check : ForcingGPMInstance × List (ℕ × ℕ) → Bool := fun ⟨x, l⟩ ↦
    decideValidPerfectMatching x.graph x.matching &&
      decide (l.length ≤ x.bound) &&
      l.all (fun e ↦ decide (e ∈ x.matching ∨ (e.2, e.1) ∈ x.matching)) &&
      decideUniquePerfectMatching (deleteConflictEdges x.graph l)
  have hvs : ComputableInPolyTime (fun x : ForcingGPMInstance ↦ x.graph.edgeList)
      encForcingGPMInstance (encList (encPair encNat encNat)) :=
    Graph.computableInPolyTime_edgeList.comp (by fun_prop)
  have hcheck : ComputableInPolyTime check
      (encWithEntries encForcingGPMInstance (encPair encNat encNat)) encBool := by
    unfold encWithEntries
    have hgm : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦ (p.1.graph, p.1.matching))
        (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
        (encPair encGraph Graph.encMatching) := by
      unfold Graph.encMatching
      fun_prop
    have hc1 : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦
          decideValidPerfectMatching p.1.graph p.1.matching)
        (encPair encForcingGPMInstance (encList (encPair encNat encNat))) encBool :=
      computableInPolyTime_decideValidPerfectMatching.comp hgm
    have hc2 : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦ decide (p.2.length ≤ p.1.bound))
        (encPair encForcingGPMInstance (encList (encPair encNat encNat))) encBool :=
      binary_le' (unary_to_binary.comp ((length_list (encPair encNat encNat)).comp (snd _ _)))
        (by fun_prop)
    have hc3_step : ComputableInPolyTime
        (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          decide (q.2 ∈ q.1.1.matching ∨ (q.2.2, q.2.1) ∈ q.1.1.matching))
        (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
          (encPair encNat encNat)) encBool := by
      have hm : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.1.1.matching)
          (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
            (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
        change ComputableInPolyTime _ _ Graph.encMatching
        fun_prop
      have h1 : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ decide (q.2 ∈ q.1.1.matching))
          (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
            (encPair encNat encNat)) encBool := by
        have hp : ComputableInPolyTime
            (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ (q.2, q.1.1.matching))
            (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
              (encPair encNat encNat))
            (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) :=
          (snd _ _).prod hm
        exact (by fun_prop : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (p.1 ∈ p.2))
          (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp hp
      have h2 : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
            decide ((q.2.2, q.2.1) ∈ q.1.1.matching))
          (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
            (encPair encNat encNat)) encBool := by
        have hp : ComputableInPolyTime
            (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
              ((q.2.2, q.2.1), q.1.1.matching))
            (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
              (encPair encNat encNat))
            (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) :=
          (by fun_prop : ComputableInPolyTime
            (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ (q.2.2, q.2.1)) _
            (encPair encNat encNat)).prod hm
        exact (by fun_prop : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (p.1 ∈ p.2))
          (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp hp
      exact decide_or h1 h2
    have hc3 : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦
          p.2.all fun e ↦ decide (e ∈ p.1.matching ∨ (e.2, e.1) ∈ p.1.matching))
        (encPair encForcingGPMInstance (encList (encPair encNat encNat))) encBool :=
      allWithInput (snd _ _) hc3_step
    have hc4 : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦
          decideUniquePerfectMatching (deleteConflictEdges p.1.graph p.2))
        (encPair encForcingGPMInstance (encList (encPair encNat encNat))) encBool :=
      computableInPolyTime_decideUniquePerfectMatching.comp
        (computableInPolyTime_deleteConflictEdges.comp
          ((by fun_prop : ComputableInPolyTime (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦
            p.1.graph) _ encGraph).prod (snd _ _)))
    dsimp only [check]
    exact bool_and.comp ((bool_and.comp ((bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)
  let P : ForcingGPMInstance → Finset (ℕ × ℕ) → Prop := fun x S ↦
    IsValidPerfectMatchingInput x.graph x.matching ∧
      S.card ≤ x.bound ∧
      IsForcingSet x.graph.induced (matchingSubgraph x.graph x.matching)
        (finsetToEdgeSet x.graph S)
  have hNP := mem_NP_of_subsetWitness hvs hcheck (P := P) fun x l hl hsub ↦ by
    dsimp only [check, P]
    simp only [Bool.and_eq_true, decideValidPerfectMatching_eq_true_iff, decide_eq_true_eq,
      List.all_eq_true, decideUniquePerfectMatching_eq_true_iff, List.toFinset_card_of_nodup hl]
    constructor
    · rintro ⟨⟨⟨hval, hlen⟩, hmem_m⟩, huniq⟩
      have hFM : finsetToEdgeSet x.graph l.toFinset ⊆
          (matchingSubgraph x.graph x.matching).edgeSet :=
        (finsetToEdgeSet_subset_matchingSubgraph_iff hsub).mp hmem_m
      have hmat : decideIsMatchingList l = true :=
        decideIsMatchingList_of_subset_perfectMatching hsub hval.isPerfectMatching hFM
      obtain ⟨M, hM_fs⟩ := (unique_deleteConflictEdges_iff_exists_isForcingSet hsub hmat).mp huniq
      have heqM : matchingSubgraph x.graph x.matching = M :=
        hM_fs.eq_of_subset hval.isPerfectMatching hFM
      exact ⟨hval, hlen, heqM ▸ hM_fs⟩
    · rintro ⟨hval, hlen, hfs⟩
      have hmem_m := (finsetToEdgeSet_subset_matchingSubgraph_iff hsub).mpr hfs.subset_edgeSet
      have hmat : decideIsMatchingList l = true :=
        decideIsMatchingList_of_subset_perfectMatching hsub hval.isPerfectMatching
          hfs.subset_edgeSet
      exact ⟨⟨⟨hval, hlen⟩, hmem_m⟩,
        (unique_deleteConflictEdges_iff_exists_isForcingSet hsub hmat).mpr ⟨_, hfs⟩⟩
  have hset : { x : ForcingGPMInstance | ∃ S : Finset (ℕ × ℕ),
      (∀ e ∈ S, e ∈ x.graph.edgeList) ∧ P x S } = ForcingGPM := by
    ext x
    rw [Set.mem_ofPred_eq, mem_ForcingGPM_iff]
    dsimp only [P]
    constructor
    · rintro ⟨S, hsub, hval, hcard, hfs⟩
      exact ⟨hval, finsetToEdgeSet x.graph S, hfs,
        (ncard_finsetToEdgeSet_finset hsub).trans_le hcard⟩
    · rintro ⟨hval, F, hfs, hFk⟩
      obtain ⟨S, hsub, rfl⟩ := exists_finset_subset_edgeList_of_edgeSet_subset x.graph
        (hfs.subset_edgeSet.trans (Subgraph.edgeSet_subset _))
      exact ⟨S, hsub, hval, (ncard_finsetToEdgeSet_finset hsub).symm.trans_le hFk, hfs⟩
  rwa [← hset]

/-- `ForcingPM` belongs to `NP` (`arXiv.tex:132-142`). -/
theorem ForcingPM_mem_NP : ForcingPM ∈ NP encForcingPMInstance := by
  let check : ForcingPMInstance × List (ℕ × ℕ) → Bool := fun ⟨x, l⟩ ↦
    decide (l.length ≤ x.bound) &&
      decideIsMatchingList l &&
      decideUniquePerfectMatching (deleteConflictEdges x.graph l)
  have hvs : ComputableInPolyTime (fun x : ForcingPMInstance ↦ x.graph.edgeList)
      encForcingPMInstance (encList (encPair encNat encNat)) :=
    Graph.computableInPolyTime_edgeList.comp (by fun_prop)
  have hcheck : ComputableInPolyTime check
      (encWithEntries encForcingPMInstance (encPair encNat encNat)) encBool := by
    unfold encWithEntries
    have hc1 : ComputableInPolyTime
        (fun p : ForcingPMInstance × List (ℕ × ℕ) ↦ decide (p.2.length ≤ p.1.bound))
        (encPair encForcingPMInstance (encList (encPair encNat encNat))) encBool :=
      binary_le' (unary_to_binary.comp ((length_list (encPair encNat encNat)).comp (snd _ _)))
        (by fun_prop)
    have hc2 : ComputableInPolyTime
        (fun p : ForcingPMInstance × List (ℕ × ℕ) ↦ decideIsMatchingList p.2)
        (encPair encForcingPMInstance (encList (encPair encNat encNat))) encBool :=
      computableInPolyTime_decideIsMatchingList.comp (snd _ _)
    have hc3 : ComputableInPolyTime
        (fun p : ForcingPMInstance × List (ℕ × ℕ) ↦
          decideUniquePerfectMatching (deleteConflictEdges p.1.graph p.2))
        (encPair encForcingPMInstance (encList (encPair encNat encNat))) encBool :=
      computableInPolyTime_decideUniquePerfectMatching.comp
        (computableInPolyTime_deleteConflictEdges.comp
          ((by fun_prop : ComputableInPolyTime (fun p : ForcingPMInstance × List (ℕ × ℕ) ↦
            p.1.graph) _ encGraph).prod (snd _ _)))
    dsimp only [check]
    exact bool_and.comp ((bool_and.comp (hc1.prod hc2)).prod hc3)
  let P : ForcingPMInstance → Finset (ℕ × ℕ) → Prop := fun x S ↦
    S.card ≤ x.bound ∧
      ∃ M : x.graph.induced.Subgraph, IsForcingSet x.graph.induced M (finsetToEdgeSet x.graph S)
  have hNP := mem_NP_of_subsetWitness hvs hcheck (P := P) fun x l hl hsub ↦ by
    dsimp only [check, P]
    simp only [Bool.and_eq_true, decide_eq_true_eq, decideUniquePerfectMatching_eq_true_iff,
      List.toFinset_card_of_nodup hl]
    constructor
    · rintro ⟨⟨hlen, hmat⟩, huniq⟩
      exact ⟨hlen, (unique_deleteConflictEdges_iff_exists_isForcingSet hsub hmat).mp huniq⟩
    · rintro ⟨hlen, M, hfs⟩
      have hmat : decideIsMatchingList l = true :=
        decideIsMatchingList_of_subset_perfectMatching hsub hfs.isPerfectMatching
          hfs.subset_edgeSet
      exact ⟨⟨hlen, hmat⟩,
        (unique_deleteConflictEdges_iff_exists_isForcingSet hsub hmat).mpr ⟨M, hfs⟩⟩
  have hset : { x : ForcingPMInstance | ∃ S : Finset (ℕ × ℕ),
      (∀ e ∈ S, e ∈ x.graph.edgeList) ∧ P x S } = ForcingPM := by
    ext x
    rw [Set.mem_ofPred_eq, mem_ForcingPM_iff]
    dsimp only [P]
    constructor
    · rintro ⟨S, hsub, hcard, M, hfs⟩
      exact ⟨M, finsetToEdgeSet x.graph S, hfs,
        (ncard_finsetToEdgeSet_finset hsub).trans_le hcard⟩
    · rintro ⟨M, F, hfs, hFk⟩
      obtain ⟨S, hsub, rfl⟩ := exists_finset_subset_edgeList_of_edgeSet_subset x.graph
        (hfs.subset_edgeSet.trans (Subgraph.edgeSet_subset _))
      exact ⟨S, hsub, (ncard_finsetToEdgeSet_finset hsub).symm.trans_le hFk, M, hfs⟩
  rwa [← hset]

/-- **Lemma 1** (`\label{lem:FPM_in_NP}`, `arXiv.tex:132-134`): `ForcingGPM` and `ForcingPM`
belong to `NP`. -/
theorem lem_FPM_in_NP :
    ForcingGPM ∈ NP encForcingGPMInstance ∧ ForcingPM ∈ NP encForcingPMInstance :=
  ⟨ForcingGPM_mem_NP, ForcingPM_mem_NP⟩

/-! ### `NP` membership of `Anti-ForcingGPM` and `Anti-ForcingPM` (Lemma 2) -/

/-- `Anti-ForcingGPM` belongs to `NP` (`arXiv.tex:147-158`). -/
theorem AntiForcingGPM_mem_NP : AntiForcingGPM ∈ NP encForcingGPMInstance := by
  let check : ForcingGPMInstance × List (ℕ × ℕ) → Bool := fun ⟨x, l⟩ ↦
    decideValidPerfectMatching x.graph x.matching &&
      decide (l.length ≤ x.bound) &&
      l.all (fun e ↦ decide (e ∉ x.matching ∧ (e.2, e.1) ∉ x.matching)) &&
      decideUniquePerfectMatching (deleteUndirEdges x.graph l)
  have hvs : ComputableInPolyTime (fun x : ForcingGPMInstance ↦ x.graph.edgeList)
      encForcingGPMInstance (encList (encPair encNat encNat)) :=
    Graph.computableInPolyTime_edgeList.comp (by fun_prop)
  have hcheck : ComputableInPolyTime check
      (encWithEntries encForcingGPMInstance (encPair encNat encNat)) encBool := by
    unfold encWithEntries
    have hgm : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦ (p.1.graph, p.1.matching))
        (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
        (encPair encGraph Graph.encMatching) := by
      unfold Graph.encMatching
      fun_prop
    have hc1 : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦
          decideValidPerfectMatching p.1.graph p.1.matching)
        (encPair encForcingGPMInstance (encList (encPair encNat encNat))) encBool :=
      computableInPolyTime_decideValidPerfectMatching.comp hgm
    have hc2 : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦ decide (p.2.length ≤ p.1.bound))
        (encPair encForcingGPMInstance (encList (encPair encNat encNat))) encBool :=
      binary_le' (unary_to_binary.comp ((length_list (encPair encNat encNat)).comp (snd _ _)))
        (by fun_prop)
    have hc3_step : ComputableInPolyTime
        (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          decide (q.2 ∉ q.1.1.matching ∧ (q.2.2, q.2.1) ∉ q.1.1.matching))
        (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
          (encPair encNat encNat)) encBool := by
      have hm : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.1.1.matching)
          (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
            (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
        change ComputableInPolyTime _ _ Graph.encMatching
        fun_prop
      have h1 : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ decide (q.2 ∉ q.1.1.matching))
          (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
            (encPair encNat encNat)) encBool := by
        have hp : ComputableInPolyTime
            (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ (q.2, q.1.1.matching))
            (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
              (encPair encNat encNat))
            (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) :=
          (snd _ _).prod hm
        exact ComputableInPolyTime.decide_not ((by fun_prop : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (p.1 ∈ p.2))
          (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp hp)
      have h2 : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
            decide ((q.2.2, q.2.1) ∉ q.1.1.matching))
          (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
            (encPair encNat encNat)) encBool := by
        have hp : ComputableInPolyTime
            (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
              ((q.2.2, q.2.1), q.1.1.matching))
            (encPair (encPair encForcingGPMInstance (encList (encPair encNat encNat)))
              (encPair encNat encNat))
            (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) :=
          (by fun_prop : ComputableInPolyTime
            (fun q : (ForcingGPMInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ (q.2.2, q.2.1)) _
            (encPair encNat encNat)).prod hm
        exact ComputableInPolyTime.decide_not ((by fun_prop : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (p.1 ∈ p.2))
          (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp hp)
      exact decide_and h1 h2
    have hc3 : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦
          p.2.all fun e ↦ decide (e ∉ p.1.matching ∧ (e.2, e.1) ∉ p.1.matching))
        (encPair encForcingGPMInstance (encList (encPair encNat encNat))) encBool :=
      allWithInput (snd _ _) hc3_step
    have hc4 : ComputableInPolyTime
        (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦
          decideUniquePerfectMatching (deleteUndirEdges p.1.graph p.2))
        (encPair encForcingGPMInstance (encList (encPair encNat encNat))) encBool :=
      computableInPolyTime_decideUniquePerfectMatching.comp
        (computableInPolyTime_deleteUndirEdges.comp
          ((by fun_prop : ComputableInPolyTime (fun p : ForcingGPMInstance × List (ℕ × ℕ) ↦
            p.1.graph) _ encGraph).prod (snd _ _)))
    dsimp only [check]
    exact bool_and.comp ((bool_and.comp ((bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)
  let P : ForcingGPMInstance → Finset (ℕ × ℕ) → Prop := fun x S ↦
    IsValidPerfectMatchingInput x.graph x.matching ∧
      S.card ≤ x.bound ∧
      IsAntiForcingSet x.graph.induced (matchingSubgraph x.graph x.matching)
        (finsetToEdgeSet x.graph S)
  have hNP := mem_NP_of_subsetWitness hvs hcheck (P := P) fun x l hl hsub ↦ by
    dsimp only [check, P]
    simp only [Bool.and_eq_true, decideValidPerfectMatching_eq_true_iff, decide_eq_true_eq,
      List.all_eq_true, decideUniquePerfectMatching_eq_true_iff, List.toFinset_card_of_nodup hl]
    constructor
    · rintro ⟨⟨⟨hval, hlen⟩, hdisj_m⟩, huniq⟩
      have hd : Disjoint (matchingSubgraph x.graph x.matching).edgeSet
          (finsetToEdgeSet x.graph l.toFinset) :=
        (finsetToEdgeSet_disjoint_matchingSubgraph_iff hsub).mp hdisj_m
      have hMA : (matchingSubgraph x.graph x.matching).spanningCoe ≤
          x.graph.induced.deleteEdges (finsetToEdgeSet x.graph l.toFinset) := by
        intro u v huv
        rw [deleteEdges_adj]
        exact ⟨(matchingSubgraph x.graph x.matching).adj_sub huv,
          fun hs ↦ Set.disjoint_left.mp hd huv hs⟩
      rw [induced_deleteUndirEdges_eq] at huniq
      obtain ⟨N, _, hNuniq⟩ := huniq
      have hM_in := (Subgraph.IsPerfectMatching.toSubgraph_iff hMA).mpr hval.isPerfectMatching
      have hAFS : IsAntiForcingSet x.graph.induced (matchingSubgraph x.graph x.matching)
          (finsetToEdgeSet x.graph l.toFinset) :=
        (PaperLib.SimpleGraph.isAntiForcingSet_iff_unique_deleteEdges).mpr
          ⟨finsetToEdgeSet_subset x.graph l.toFinset, hMA, hM_in,
            fun M' hM' ↦ (hNuniq M' hM').trans (hNuniq _ hM_in).symm⟩
      exact ⟨hval, hlen, hAFS⟩
    · rintro ⟨hval, hlen, hAFS⟩
      have hdisj_m := (finsetToEdgeSet_disjoint_matchingSubgraph_iff hsub).mpr hAFS.disjoint_edgeSet
      obtain ⟨_, _, hM_in, hMuniq⟩ :=
        (PaperLib.SimpleGraph.isAntiForcingSet_iff_unique_deleteEdges).mp hAFS
      refine ⟨⟨⟨hval, hlen⟩, hdisj_m⟩, ?_⟩
      rw [induced_deleteUndirEdges_eq]
      exact ⟨_, hM_in, hMuniq⟩
  have hset : { x : ForcingGPMInstance | ∃ S : Finset (ℕ × ℕ),
      (∀ e ∈ S, e ∈ x.graph.edgeList) ∧ P x S } = AntiForcingGPM := by
    ext x
    rw [Set.mem_ofPred_eq, mem_AntiForcingGPM_iff]
    dsimp only [P]
    constructor
    · rintro ⟨S, hsub, hval, hcard, hafs⟩
      exact ⟨hval, finsetToEdgeSet x.graph S, hafs,
        (ncard_finsetToEdgeSet_finset hsub).trans_le hcard⟩
    · rintro ⟨hval, A, hafs, hAk⟩
      obtain ⟨S, hsub, rfl⟩ :=
        exists_finset_subset_edgeList_of_edgeSet_subset x.graph hafs.subset_edgeSet
      exact ⟨S, hsub, hval, (ncard_finsetToEdgeSet_finset hsub).symm.trans_le hAk, hafs⟩
  rwa [← hset]

/-- `Anti-ForcingPM` belongs to `NP` (`arXiv.tex:147-158`). -/
theorem AntiForcingPM_mem_NP : AntiForcingPM ∈ NP encForcingPMInstance := by
  let check : ForcingPMInstance × List (ℕ × ℕ) → Bool := fun ⟨x, l⟩ ↦
    decide (l.length ≤ x.bound) &&
      decideUniquePerfectMatching (deleteUndirEdges x.graph l)
  have hvs : ComputableInPolyTime (fun x : ForcingPMInstance ↦ x.graph.edgeList)
      encForcingPMInstance (encList (encPair encNat encNat)) :=
    Graph.computableInPolyTime_edgeList.comp (by fun_prop)
  have hcheck : ComputableInPolyTime check
      (encWithEntries encForcingPMInstance (encPair encNat encNat)) encBool := by
    unfold encWithEntries
    have hc1 : ComputableInPolyTime
        (fun p : ForcingPMInstance × List (ℕ × ℕ) ↦ decide (p.2.length ≤ p.1.bound))
        (encPair encForcingPMInstance (encList (encPair encNat encNat))) encBool :=
      binary_le' (unary_to_binary.comp ((length_list (encPair encNat encNat)).comp (snd _ _)))
        (by fun_prop)
    have hc2 : ComputableInPolyTime
        (fun p : ForcingPMInstance × List (ℕ × ℕ) ↦
          decideUniquePerfectMatching (deleteUndirEdges p.1.graph p.2))
        (encPair encForcingPMInstance (encList (encPair encNat encNat))) encBool :=
      computableInPolyTime_decideUniquePerfectMatching.comp
        (computableInPolyTime_deleteUndirEdges.comp
          ((by fun_prop : ComputableInPolyTime (fun p : ForcingPMInstance × List (ℕ × ℕ) ↦
            p.1.graph) _ encGraph).prod (snd _ _)))
    dsimp only [check]
    exact bool_and.comp (hc1.prod hc2)
  let P : ForcingPMInstance → Finset (ℕ × ℕ) → Prop := fun x S ↦
    S.card ≤ x.bound ∧
      ∃ M : x.graph.induced.Subgraph,
        IsAntiForcingSet x.graph.induced M (finsetToEdgeSet x.graph S)
  have hNP := mem_NP_of_subsetWitness hvs hcheck (P := P) fun x l hl hsub ↦ by
    dsimp only [check, P]
    simp only [Bool.and_eq_true, decide_eq_true_eq, decideUniquePerfectMatching_eq_true_iff,
      List.toFinset_card_of_nodup hl]
    constructor
    · rintro ⟨hlen, huniq⟩
      rw [induced_deleteUndirEdges_eq] at huniq
      obtain ⟨N, hN, hNuniq⟩ := huniq
      let M : x.graph.induced.Subgraph :=
        { verts := Set.univ
          Adj := N.Adj
          adj_sub := fun h ↦ deleteEdges_le _ (N.adj_sub h)
          edge_vert := fun _ ↦ Set.mem_univ _
          symm := ⟨fun _ _ h ↦ N.adj_symm h⟩ }
      have hMA : M.spanningCoe ≤
          x.graph.induced.deleteEdges (finsetToEdgeSet x.graph l.toFinset) :=
        fun _ _ h ↦ N.adj_sub h
      have hN_eq : (x.graph.induced.deleteEdges (finsetToEdgeSet x.graph l.toFinset)).toSubgraph
          M.spanningCoe hMA = N := by
        ext u v
        · exact iff_of_true (Set.mem_univ u) (hN.2.verts_eq_univ ▸ Set.mem_univ u)
        · rfl
      refine ⟨hlen, M,
        (PaperLib.SimpleGraph.isAntiForcingSet_iff_unique_deleteEdges).mpr
          ⟨finsetToEdgeSet_subset x.graph l.toFinset, hMA, hN_eq.symm ▸ hN, fun M' hM' ↦ ?_⟩⟩
      rw [hN_eq]
      exact hNuniq M' hM'
    · rintro ⟨hlen, M, hAFS⟩
      obtain ⟨_, _, hM_in, hMuniq⟩ :=
        (PaperLib.SimpleGraph.isAntiForcingSet_iff_unique_deleteEdges).mp hAFS
      refine ⟨hlen, ?_⟩
      rw [induced_deleteUndirEdges_eq]
      exact ⟨_, hM_in, hMuniq⟩
  have hset : { x : ForcingPMInstance | ∃ S : Finset (ℕ × ℕ),
      (∀ e ∈ S, e ∈ x.graph.edgeList) ∧ P x S } = AntiForcingPM := by
    ext x
    rw [Set.mem_ofPred_eq, mem_AntiForcingPM_iff]
    dsimp only [P]
    constructor
    · rintro ⟨S, hsub, hcard, M, hafs⟩
      exact ⟨M, finsetToEdgeSet x.graph S, hafs,
        (ncard_finsetToEdgeSet_finset hsub).trans_le hcard⟩
    · rintro ⟨M, A, hafs, hAk⟩
      obtain ⟨S, hsub, rfl⟩ :=
        exists_finset_subset_edgeList_of_edgeSet_subset x.graph hafs.subset_edgeSet
      exact ⟨S, hsub, (ncard_finsetToEdgeSet_finset hsub).symm.trans_le hAk, M, hafs⟩
  rwa [← hset]

/-- **Lemma 2** (`\label{lem:AFPM_in_NP}`, `arXiv.tex:147-149`): `Anti-ForcingGPM` and
`Anti-ForcingPM` belong to `NP`. -/
theorem lem_AFPM_in_NP :
    AntiForcingGPM ∈ NP encForcingGPMInstance ∧ AntiForcingPM ∈ NP encForcingPMInstance :=
  ⟨AntiForcingGPM_mem_NP, AntiForcingPM_mem_NP⟩

/-! ### `NP` membership of bipartite bounded-degree restrictions -/

private theorem isBipartite_graph_mem_NP :
    { G : Graph | G.induced.IsBipartite } ∈ NP encGraph :=
  KColoring.mem_NP 2

/-- `ForcingGPM` on bipartite graphs of maximum degree at most `d` belongs to `NP`. -/
theorem ForcingGPMBipartiteMaxDeg_mem_NP (d : ℕ) :
    ForcingGPMBipartiteMaxDeg d ∈ NP encForcingGPMInstance := by
  have hbip : { x : ForcingGPMInstance | x.graph.induced.IsBipartite } ∈
      NP encForcingGPMInstance :=
    PolyTimeReducible.mem_NP ⟨ForcingGPMInstance.graph, by fun_prop, fun _ ↦ Iff.rfl⟩
      isBipartite_graph_mem_NP
  have hinter := inter_mem_NP ForcingGPM_mem_NP hbip
  have hc : ComputableInPolyTime (fun x : ForcingGPMInstance ↦ decideMaxDegreeLe d x.graph)
      encForcingGPMInstance encBool :=
    (computableInPolyTime_decideMaxDegreeLe d).comp (by fun_prop)
  exact mem_NP_of_guard hc hinter fun x ↦ by
    rw [mem_ForcingGPMBipartiteMaxDeg_iff, decideMaxDegreeLe_eq_true_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto

/-- `Anti-ForcingGPM` on bipartite graphs of maximum degree at most `d` belongs to `NP`. -/
theorem AntiForcingGPMBipartiteMaxDeg_mem_NP (d : ℕ) :
    AntiForcingGPMBipartiteMaxDeg d ∈ NP encForcingGPMInstance := by
  have hbip : { x : ForcingGPMInstance | x.graph.induced.IsBipartite } ∈
      NP encForcingGPMInstance :=
    PolyTimeReducible.mem_NP ⟨ForcingGPMInstance.graph, by fun_prop, fun _ ↦ Iff.rfl⟩
      isBipartite_graph_mem_NP
  have hinter := inter_mem_NP AntiForcingGPM_mem_NP hbip
  have hc : ComputableInPolyTime (fun x : ForcingGPMInstance ↦ decideMaxDegreeLe d x.graph)
      encForcingGPMInstance encBool :=
    (computableInPolyTime_decideMaxDegreeLe d).comp (by fun_prop)
  exact mem_NP_of_guard hc hinter fun x ↦ by
    rw [mem_AntiForcingGPMBipartiteMaxDeg_iff, decideMaxDegreeLe_eq_true_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto

/-- `ForcingPM` on bipartite graphs of maximum degree at most `d` belongs to `NP`. -/
theorem ForcingPMBipartiteMaxDeg_mem_NP (d : ℕ) :
    ForcingPMBipartiteMaxDeg d ∈ NP encForcingPMInstance := by
  have hbip : { x : ForcingPMInstance | x.graph.induced.IsBipartite } ∈
      NP encForcingPMInstance :=
    PolyTimeReducible.mem_NP ⟨ForcingPMInstance.graph, by fun_prop, fun _ ↦ Iff.rfl⟩
      isBipartite_graph_mem_NP
  have hinter := inter_mem_NP ForcingPM_mem_NP hbip
  have hc : ComputableInPolyTime (fun x : ForcingPMInstance ↦ decideMaxDegreeLe d x.graph)
      encForcingPMInstance encBool :=
    (computableInPolyTime_decideMaxDegreeLe d).comp (by fun_prop)
  exact mem_NP_of_guard hc hinter fun x ↦ by
    rw [mem_ForcingPMBipartiteMaxDeg_iff, decideMaxDegreeLe_eq_true_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto

/-- `Anti-ForcingPM` on bipartite graphs of maximum degree at most `d` belongs to `NP`. -/
theorem AntiForcingPMBipartiteMaxDeg_mem_NP (d : ℕ) :
    AntiForcingPMBipartiteMaxDeg d ∈ NP encForcingPMInstance := by
  have hbip : { x : ForcingPMInstance | x.graph.induced.IsBipartite } ∈
      NP encForcingPMInstance :=
    PolyTimeReducible.mem_NP ⟨ForcingPMInstance.graph, by fun_prop, fun _ ↦ Iff.rfl⟩
      isBipartite_graph_mem_NP
  have hinter := inter_mem_NP AntiForcingPM_mem_NP hbip
  have hc : ComputableInPolyTime (fun x : ForcingPMInstance ↦ decideMaxDegreeLe d x.graph)
      encForcingPMInstance encBool :=
    (computableInPolyTime_decideMaxDegreeLe d).comp (by fun_prop)
  exact mem_NP_of_guard hc hinter fun x ↦ by
    rw [mem_AntiForcingPMBipartiteMaxDeg_iff, decideMaxDegreeLe_eq_true_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto

end Papers.arxiv_2608_18617
