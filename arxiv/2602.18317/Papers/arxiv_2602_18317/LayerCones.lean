module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.BFS
public import Papers.arxiv_2602_18317.CyclicArcs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induced Subgraph Representations, BFS Layering, and Cone DP (`arXiv:2602.18317`)

Provides step-counted constructions of induced-subgraph adjacency-list representations, exact BFS
layerings, dynamic-programming computation of vertex cones $D(u)$ and strata unions $D_{a,b}$,
minimal heavy cyclic arc search, and closed-neighborhood weight-loss / pigeonhole bounds used in
Section 3 (`clm:set_X`).

## Main definitions

* `Papers.arxiv_2602_18317.AdjListRep.induceFinset`: induced adjacency-list representation on a
  vertex finset `S`.
* `Papers.arxiv_2602_18317.closedNbhdFinset`: finite closed neighborhood `N_G[S]`.
* `Papers.arxiv_2602_18317.timedBFSLayers`: step-counted BFS layers `L_0, ..., L_K`.
* `Papers.arxiv_2602_18317.timedCones`: step-counted DP computing exact cones in `G_2`.
* `Papers.arxiv_2602_18317.timedFindMinHeavyArc`: step-counted search for a minimal heavy arc.

## Main results

* `Papers.arxiv_2602_18317.timedBFSLayers_spec`: exact correspondence with `bfsLayer`.
* `Papers.arxiv_2602_18317.bfsLayer_induce_prefix_iff`: BFS layers match on prefix subgraphs.
* `Papers.arxiv_2602_18317.timedCones_spec`: exact correspondence with `cone`.
* `Papers.arxiv_2602_18317.timedFindMinHeavyArc_spec`: minimality and size guarantee of `(a₁, L)`.
* `Papers.arxiv_2602_18317.vertexSetWeight_inter_closedNbhd_le`: non-heavy weight-loss bound.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

section LayerCones

variable {V : Type*}

/-! ### 1. Basic Graph & Induced-Subgraph Helpers -/

/-- Every finite simple graph satisfies `|E(G)| ≤ |V(G)|²`. -/
theorem card_edgeFinset_le_sq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, G.degree v ≤ Fintype.card V := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_univ _
  have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
    Finset.sum_le_sum fun v _ ↦ hdeg v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

/-- Step-counted construction of an `AdjListRep` for the induced subgraph `G.induce S`. -/
def AdjListRep.induceFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (S : Finset V) :
    TimeM ℕ (AdjListRep (G.induce (S : Set V))) :=
  let verts : List ↥(S : Set V) :=
    (rep.verts.filter (fun v ↦ decide (v ∈ S))).attach.map fun ⟨v, hv⟩ ↦
      ⟨v, Finset.mem_coe.mpr (of_decide_eq_true (List.mem_filter.mp hv).2)⟩
  let adj : ↥(S : Set V) → List ↥(S : Set V) := fun u ↦
    ((rep.adj u.1).filter (fun v ↦ decide (v ∈ S))).attach.map fun ⟨v, hv⟩ ↦
      ⟨v, Finset.mem_coe.mpr (of_decide_eq_true (List.mem_filter.mp hv).2)⟩
  let repS : AdjListRep (G.induce (S : Set V)) :=
    { verts := verts
      verts_nodup := by
        have hnd : (rep.verts.filter (fun v ↦ decide (v ∈ S))).Nodup :=
          rep.verts_nodup.filter _
        exact List.Nodup.map_on
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Subtype.ext (congrArg (fun x : ↥(S : Set V) ↦ x.1) h))
          (List.nodup_attach.mpr hnd)
      mem_verts := fun u ↦ by
        have hu : u.1 ∈ rep.verts.filter (fun v ↦ decide (v ∈ S)) :=
          List.mem_filter.mpr ⟨rep.mem_verts u.1, decide_eq_true (Finset.mem_coe.mp u.2)⟩
        exact List.mem_map.mpr ⟨⟨u.1, hu⟩, List.mem_attach _ _, rfl⟩
      adj := adj
      adj_nodup := fun u ↦ by
        have hnd : ((rep.adj u.1).filter (fun v ↦ decide (v ∈ S))).Nodup :=
          (rep.adj_nodup u.1).filter _
        exact List.Nodup.map_on
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Subtype.ext (congrArg (fun x : ↥(S : Set V) ↦ x.1) h))
          (List.nodup_attach.mpr hnd)
      mem_adj_iff := fun u v ↦ by
        simp only [adj, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨w, hw, heq⟩
          have hw' := (List.mem_filter.mp hw).1
          have hweq : w = v.1 := congrArg Subtype.val heq
          rw [hweq] at hw'
          exact (rep.mem_adj_iff u.1 v.1).mp hw'
        · intro hadj
          exact ⟨v.1, List.mem_filter.mpr ⟨(rep.mem_adj_iff u.1 v.1).mpr hadj,
            decide_eq_true (Finset.mem_coe.mp v.2)⟩, rfl⟩ }
  ⟨repS, (S.card + 1) * (Fintype.card V + 1) + 1⟩

/-- Time bound for `AdjListRep.induceFinset`. -/
theorem AdjListRep.induceFinset_time_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (S : Finset V) :
    (rep.induceFinset S).time ≤ (Fintype.card V + 1) ^ 2 + 1 := by
  dsimp only [AdjListRep.induceFinset]
  have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
  nlinarith

/-- Lifting an induced cycle list from `G.induce S` to `G` via `Subtype.val`. -/
theorem isInducedCycleList_map_val_iff {G : SimpleGraph V} {S : Set V} {L : List ↥S} :
    IsInducedCycleList G (L.map Subtype.val) ↔ IsInducedCycleList (G.induce S) L := by
  rw [isInducedCycleList_iff, isInducedCycleList_iff]
  have hlen : (L.map Subtype.val).length = L.length := List.length_map _
  constructor
  · rintro ⟨hnd, h3, hadj⟩
    refine ⟨List.Nodup.of_map Subtype.val hnd, by omega, fun i j ↦ ?_⟩
    have h := hadj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    simp only [Fin.getElem_fin, List.getElem_map] at h
    have hcyc : (cycleGraph (L.map Subtype.val).length).Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
        (cycleGraph L.length).Adj i j := by
      rw [cycleGraph_adj_iff_cyclicDist (by omega), cycleGraph_adj_iff_cyclicDist (by omega)]
      simp only [hlen]
    exact h.trans hcyc
  · rintro ⟨hnd, h3, hadj⟩
    refine ⟨hnd.map Subtype.val_injective, by omega, fun i j ↦ ?_⟩
    have h := hadj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    simp only [Fin.getElem_fin, List.getElem_map]
    have hcyc : (cycleGraph L.length).Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
        (cycleGraph (L.map Subtype.val).length).Adj i j := by
      rw [cycleGraph_adj_iff_cyclicDist (by omega), cycleGraph_adj_iff_cyclicDist (by omega)]
      simp only [hlen]
    exact h.trans hcyc

/-- Lifting a hole list from `G.induce S` to `G` via `Subtype.val`. -/
theorem isHoleList_map_val_iff {G : SimpleGraph V} {S : Set V} {t : ℕ} {L : List ↥S} :
    IsHoleList G t (L.map Subtype.val) ↔ IsHoleList (G.induce S) t L := by
  rw [isHoleList_iff, isHoleList_iff, isInducedCycleList_map_val_iff, List.length_map]

/-- If `H` is a shortest long hole in `G` and every vertex of `H` lies in `S`, then `H` restricted
to `S` is a shortest long hole in `G.induce S`. -/
theorem isShortestLongHole_of_sub_induce {G : SimpleGraph V} {S : Set V} {t : ℕ}
    {H : List ↥S} (hH : IsShortestLongHole G t (H.map Subtype.val)) :
    IsShortestLongHole (G.induce S) t H := by
  rw [isShortestLongHole_iff] at hH ⊢
  refine ⟨isHoleList_map_val_iff.mp hH.1, fun L hL ↦ ?_⟩
  have h := hH.2 (L.map Subtype.val) (isHoleList_map_val_iff.mpr hL)
  simpa only [List.length_map] using h

/-! ### 2. Closed Neighborhoods, Weight-Loss, and Pigeonhole Lemmas -/

/-- Closed neighborhood `N_G[S]` of a vertex finset `S`. -/
def closedNbhdFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- Membership characterization of `closedNbhdFinset`. -/
theorem mem_closedNbhdFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} :
    v ∈ closedNbhdFinset G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  simp [closedNbhdFinset]

/-- `S` is a subset of its closed neighborhood `closedNbhdFinset G S`. -/
theorem subset_closedNbhdFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) :
    S ⊆ closedNbhdFinset G S :=
  fun _ hv ↦ mem_closedNbhdFinset_iff.mpr (Or.inl hv)

/-- Weight of `N_G[S] ∩ I` when no vertex of `S` is `γ`-heavy with respect to `I`. -/
theorem vertexSetWeight_inter_closedNbhd_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {γ : ℝ} {I S : Finset V}
    (hlight : ∀ u ∈ S, ¬ IsGammaHeavy G w γ I u) :
    vertexSetWeight w (closedNbhdFinset G S ∩ I) ≤
      (S.card : ℝ) * γ * vertexSetWeight w I := by
  have heq : closedNbhdFinset G S ∩ I = I.filter fun u ↦ ∃ v ∈ S, u = v ∨ G.Adj v u := by
    ext u
    simp only [Finset.mem_inter, mem_closedNbhdFinset_iff, Finset.mem_filter]
    constructor
    · rintro ⟨huS | ⟨v, hvS, hvu⟩, huI⟩
      · exact ⟨huI, u, huS, Or.inl rfl⟩
      · exact ⟨huI, v, hvS, Or.inr hvu⟩
    · rintro ⟨huI, v, hvS, rfl | hvu⟩
      · exact ⟨Or.inl hvS, huI⟩
      · exact ⟨Or.inr ⟨v, hvS, hvu⟩, huI⟩
  rw [heq]
  exact vertexSetWeight_closedNbhd_biUnion_le hw hlight

/-- Pigeonhole principle for `K` pairwise disjoint subsets of a weighted independent set `I`:
some set `f i` carries at most `w(I) / K` of the weight of `I`. -/
theorem exists_pigeonhole_weight_le [DecidableEq V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {K : ℕ} (hK : 0 < K) (f : Fin K → Finset V)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) (I : Finset V) :
    ∃ i : Fin K, (K : ℝ) * vertexSetWeight w (f i ∩ I) ≤ vertexSetWeight w I := by
  have hsum_le : ∑ i : Fin K, vertexSetWeight w (f i ∩ I) ≤ vertexSetWeight w I := by
    have hdisjI : Pairwise (fun i j ↦ Disjoint (f i ∩ I) (f j ∩ I)) :=
      fun i j hij ↦ (hdisj hij).mono Finset.inter_subset_left Finset.inter_subset_left
    have hbi : ∑ i : Fin K, vertexSetWeight w (f i ∩ I) =
        vertexSetWeight w (Finset.univ.biUnion fun i : Fin K ↦ f i ∩ I) :=
      (vertexSetWeight_biUnion_of_pairwiseDisjoint (fun i _ j _ hij ↦ hdisjI hij)).symm
    rw [hbi]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ ↦ hw v)
    intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter] at hv
    obtain ⟨_, _, hvI⟩ := hv
    exact hvI
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin K))
    (fun i ↦ vertexSetWeight w (f i ∩ I)) hne
  refine ⟨i₀, ?_⟩
  have hmul : (K : ℝ) * vertexSetWeight w (f i₀ ∩ I) ≤
      ∑ i : Fin K, vertexSetWeight w (f i ∩ I) := by
    calc (K : ℝ) * vertexSetWeight w (f i₀ ∩ I)
        = ∑ _i : Fin K, vertexSetWeight w (f i₀ ∩ I) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin K, vertexSetWeight w (f i ∩ I) :=
          Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
  exact hmul.trans hsum_le

/-! ### 3. Step-Counted BFS Layering and Prefix Layer Equivalence -/

/-- Auxiliary BFS layering loop producing `k + 1` consecutive layers starting from `cur`. -/
private def bfsLayersLoop [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Finset V → Finset V → TimeM ℕ (List (Finset V))
  | 0, cur, _ => ⟨[cur], 1⟩
  | k + 1, cur, seen =>
    let next : Finset V := Finset.univ.filter fun v ↦ v ∉ seen ∧ ∃ u ∈ cur, G.Adj u v
    charge (Fintype.card V * Fintype.card V + 2) <|
      seqM (bfsLayersLoop G k next (seen ∪ next)) fun rest ↦ ⟨cur :: rest, 0⟩

/-- Step-counted BFS layers `L_0, L_1, ..., L_K` from `Hset` in `G`. -/
def timedBFSLayers [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Hset : Finset V) (K : ℕ) : TimeM ℕ (List (Finset V)) :=
  bfsLayersLoop G K Hset Hset

/-- Specification and time bound of `timedBFSLayers` on a connected graph with nonempty seed
`Hset`: produces `K + 1` finsets matching `bfsLayer G Hset k` for `0 ≤ k ≤ K`. -/
theorem timedBFSLayers_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {Hset : Finset V} (hHne : (Hset : Set V).Nonempty) (K : ℕ) :
    let res := timedBFSLayers G Hset K
    res.time ≤ (K + 1) * (Fintype.card V * Fintype.card V + 2) + 1 ∧
    ∃ hlen : res.ret.length = K + 1,
      ∀ (k : ℕ) (hk : k ≤ K) (v : V),
        v ∈ res.ret[k]'(by omega) ↔ v ∈ bfsLayer G (Hset : Set V) k := by
  have hloop : ∀ (rem d : ℕ) (cur seen : Finset V),
      (∀ v, v ∈ cur ↔ v ∈ bfsLayer G (Hset : Set V) d) →
      (∀ v, v ∈ seen ↔ ∃ j ≤ d, v ∈ bfsLayer G (Hset : Set V) j) →
      let res := bfsLayersLoop G rem cur seen
      res.time ≤ rem * (Fintype.card V * Fintype.card V + 2) + 1 ∧
      ∃ hlen : res.ret.length = rem + 1,
        ∀ (i : ℕ) (hi : i ≤ rem) (v : V),
          v ∈ res.ret[i]'(by omega) ↔ v ∈ bfsLayer G (Hset : Set V) (d + i) := by
    intro rem
    induction rem with
    | zero =>
      intro d cur seen hcur _
      refine ⟨by simp [bfsLayersLoop], by simp [bfsLayersLoop], fun i hi v ↦ ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [bfsLayersLoop] using hcur v
    | succ rem ih =>
      intro d cur seen hcur hseen
      let next : Finset V := Finset.univ.filter fun v ↦ v ∉ seen ∧ ∃ u ∈ cur, G.Adj u v
      have hnext : ∀ v, v ∈ next ↔ v ∈ bfsLayer G (Hset : Set V) (d + 1) := by
        intro v
        simp only [next, Finset.mem_filter, Finset.mem_univ, true_and, hseen, hcur]
        constructor
        · rintro ⟨hns, u, hu, huv⟩
          obtain ⟨r, hvr⟩ := exists_bfsLayer_of_connected hconn hHne v
          have hr_le : r ≤ d + 1 := bfsLayer_adj_le_succ hu hvr huv
          by_cases hle : r ≤ d
          · exact (hns ⟨r, hle, hvr⟩).elim
          · have hreq : r = d + 1 := by omega
            rwa [← hreq]
        · intro hv
          refine ⟨?_, ?_⟩
          · rintro ⟨j, hj, hvj⟩
            exact Set.disjoint_left.mp (disjoint_bfsLayer (show j ≠ d + 1 by omega)) hvj hv
          · exact exists_adj_pred_of_mem_bfsLayer hv
      have hseen' : ∀ v, v ∈ seen ∪ next ↔ ∃ j ≤ d + 1, v ∈ bfsLayer G (Hset : Set V) j := by
        intro v
        simp only [Finset.mem_union, hseen, hnext]
        constructor
        · rintro (⟨j, hj, hvj⟩ | hv1)
          · exact ⟨j, by omega, hvj⟩
          · exact ⟨d + 1, le_rfl, hv1⟩
        · rintro ⟨j, hj, hvj⟩
          by_cases hle : j ≤ d
          · exact Or.inl ⟨j, hle, hvj⟩
          · have hjeq : j = d + 1 := by omega
            subst hjeq; exact Or.inr hvj
      have hrec := ih (d + 1) next (seen ∪ next) hnext hseen'
      obtain ⟨rt, rlen, rspec⟩ := hrec
      have hlen_cons : (bfsLayersLoop G (rem + 1) cur seen).ret.length = rem + 1 + 1 := by
        change (cur :: (bfsLayersLoop G rem next (seen ∪ next)).ret).length = rem + 1 + 1
        rw [List.length_cons, rlen]
      refine ⟨?_, hlen_cons, ?_⟩
      · change Fintype.card V * Fintype.card V + 2 +
            ((bfsLayersLoop G rem next (seen ∪ next)).time + 0) ≤ _
        have hmul : (rem + 1) * (Fintype.card V * Fintype.card V + 2) =
            rem * (Fintype.card V * Fintype.card V + 2) +
              (Fintype.card V * Fintype.card V + 2) := Nat.succ_mul _ _
        omega
      · intro i hi v
        cases i with
        | zero => simpa [bfsLayersLoop] using hcur v
        | succ i' =>
          have h := rspec i' (by omega) v
          have hidx : (bfsLayersLoop G (rem + 1) cur seen).ret[i' + 1]'(by omega) =
              (bfsLayersLoop G rem next (seen ∪ next)).ret[i']'(by omega) := rfl
          rw [hidx, h]
          have hadd : d + 1 + i' = d + (i' + 1) := by omega
          rw [hadd]
  have h0 := hloop K 0 Hset Hset
    (fun v ↦ by simp [bfsLayer_zero])
    (fun v ↦ by
      constructor
      · intro hv; exact ⟨0, le_rfl, by simpa [bfsLayer_zero] using hv⟩
      · rintro ⟨j, hj, hvj⟩
        have hj0 : j = 0 := by omega
        subst hj0; simpa [bfsLayer_zero] using hvj)
  obtain ⟨ht, hlen, hspec⟩ := h0
  dsimp only [timedBFSLayers]
  refine ⟨?_, hlen, fun k hk v ↦ ?_⟩
  · have hmul : (K + 1) * (Fintype.card V * Fintype.card V + 2) =
        K * (Fintype.card V * Fintype.card V + 2) + (Fintype.card V * Fintype.card V + 2) :=
      Nat.succ_mul _ _
    omega
  · have h := hspec k hk v
    rw [Nat.zero_add] at h
    exact h

/-- On the union `V₂` of the first `h'` (`1 ≤ h'`) BFS layers from a connected set `A`, `G[V₂]`
is connected. -/
theorem connected_induce_prefix_layers {G : SimpleGraph V} {A V₂ : Set V} {h' : ℕ}
    (hh' : 1 ≤ h') (hAconn : (G.induce A).Connected)
    (hV₂ : ∀ v, v ∈ V₂ ↔ ∃ j < h', v ∈ bfsLayer G A j) :
    (G.induce V₂).Connected := by
  obtain ⟨⟨a₀, ha₀⟩⟩ := hAconn.nonempty
  have ha₀V₂ : a₀ ∈ V₂ := (hV₂ a₀).mpr ⟨0, hh', by rwa [bfsLayer_zero]⟩
  rw [connected_iff]
  refine ⟨?_, ⟨⟨a₀, ha₀V₂⟩⟩⟩
  have hreachA : ∀ v : ↥V₂, ∃ u : ↥V₂, u.1 ∈ A ∧ (G.induce V₂).Reachable u v := by
    intro v
    obtain ⟨j, hj, hvj⟩ := (hV₂ v.1).mp v.2
    obtain ⟨u, huA, p, hp⟩ := exists_verticalWalk_of_mem_bfsLayer hvj
    obtain ⟨_, hplen, hplay⟩ := isVerticalWalk_iff.mp hp
    have hsupp : ∀ w ∈ p.support, w ∈ V₂ := by
      intro w hw
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
      have hidx' : idx ≤ p.length := by rw [Walk.length_support] at hidx; omega
      rw [← Walk.getVert_eq_support_getElem p hidx']
      exact (hV₂ _).mpr ⟨idx, by omega, by simpa using hplay idx hidx'⟩
    exact ⟨⟨u, hsupp u p.start_mem_support⟩, huA, ⟨p.induce V₂ hsupp⟩⟩
  have hA_reach : ∀ u₁ u₂ : ↥V₂, u₁.1 ∈ A → u₂.1 ∈ A → (G.induce V₂).Reachable u₁ u₂ := by
    intro u₁ u₂ h1 h2
    obtain ⟨p⟩ := hAconn ⟨u₁.1, h1⟩ ⟨u₂.1, h2⟩
    let ι : G.induce A →g G.induce V₂ :=
      ⟨fun z ↦ ⟨z.1, (hV₂ z.1).mpr ⟨0, hh', by rw [bfsLayer_zero]; exact z.2⟩⟩, fun h ↦ h⟩
    exact ⟨p.map ι⟩
  intro x y
  obtain ⟨ux, huxA, hrx⟩ := hreachA x
  obtain ⟨uy, huyA, hry⟩ := hreachA y
  exact hrx.symm.trans ((hA_reach ux uy huxA huyA).trans hry)

/-- On the union `V₂` of the first `h'` BFS layers from a connected set `A`, the BFS layers in
`G.induce V₂` coincide with the ambient BFS layers in `G`. -/
theorem bfsLayer_induce_prefix_iff {G : SimpleGraph V} {A V₂ : Set V} {h' : ℕ}
    (hh' : 1 ≤ h') (hAconn : (G.induce A).Connected)
    (hV₂ : ∀ v, v ∈ V₂ ↔ ∃ j < h', v ∈ bfsLayer G A j)
    {k : ℕ} (hk : k < h') (v : ↥V₂) :
    v ∈ bfsLayer (G.induce V₂) {x : ↥V₂ | x.1 ∈ A} k ↔ v.1 ∈ bfsLayer G A k := by
  let G₂ := G.induce V₂
  let A₂ : Set ↥V₂ := {x : ↥V₂ | x.1 ∈ A}
  have hconn₂ : G₂.Connected := connected_induce_prefix_layers hh' hAconn hV₂
  obtain ⟨⟨a₀, ha₀⟩⟩ := hAconn.nonempty
  have hA₂ne : A₂.Nonempty := ⟨⟨a₀, (hV₂ a₀).mpr ⟨0, hh', by rwa [bfsLayer_zero]⟩⟩, ha₀⟩
  suffices h : ∀ d : ℕ, d < h' → ∀ w : ↥V₂, w ∈ bfsLayer G₂ A₂ d ↔ w.1 ∈ bfsLayer G A d from
    h k hk v
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      intro _ w
      simp only [bfsLayer_zero, A₂, Set.mem_ofPred_eq]
    | succ d' =>
      intro hd w
      have hstep_G : w.1 ∈ bfsLayer G A (d' + 1) ↔
          (∀ j ≤ d', w.1 ∉ bfsLayer G A j) ∧ ∃ u ∈ bfsLayer G A d', G.Adj u w.1 := by
        constructor
        · intro hw
          refine ⟨fun j hj hwj ↦
              Set.disjoint_left.mp (disjoint_bfsLayer (show j ≠ d' + 1 by omega)) hwj hw,
            exists_adj_pred_of_mem_bfsLayer hw⟩
        · rintro ⟨hprev, u, hu, huw⟩
          obtain ⟨r, _, hwr⟩ := (hV₂ w.1).mp w.2
          have hr_le : r ≤ d' + 1 := bfsLayer_adj_le_succ hu hwr huw
          by_cases hle : r ≤ d'
          · exact (hprev r hle hwr).elim
          · have hreq : r = d' + 1 := by omega
            rwa [← hreq]
      have hstep_G₂ : w ∈ bfsLayer G₂ A₂ (d' + 1) ↔
          (∀ j ≤ d', w ∉ bfsLayer G₂ A₂ j) ∧ ∃ u ∈ bfsLayer G₂ A₂ d', G₂.Adj u w := by
        constructor
        · intro hw
          refine ⟨fun j hj hwj ↦
              Set.disjoint_left.mp (disjoint_bfsLayer (show j ≠ d' + 1 by omega)) hwj hw,
            exists_adj_pred_of_mem_bfsLayer hw⟩
        · rintro ⟨hprev, u, hu, huw⟩
          obtain ⟨r, hwr⟩ := exists_bfsLayer_of_connected hconn₂ hA₂ne w
          have hr_le : r ≤ d' + 1 := bfsLayer_adj_le_succ hu hwr huw
          by_cases hle : r ≤ d'
          · exact (hprev r hle hwr).elim
          · have hreq : r = d' + 1 := by omega
            rwa [← hreq]
      rw [hstep_G₂, hstep_G]
      refine and_congr ?_ ?_
      · refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
        exact not_congr (ih j (by omega) (by omega) w)
      · constructor
        · rintro ⟨u, hu, huw⟩
          exact ⟨u.1, (ih d' (by omega) (by omega) u).mp hu, huw⟩
        · rintro ⟨u, hu, huw⟩
          have huV₂ : u ∈ V₂ := (hV₂ u).mpr ⟨d', by omega, hu⟩
          exact ⟨⟨u, huV₂⟩, (ih d' (by omega) (by omega) ⟨u, huV₂⟩).mpr hu, huw⟩

/-! ### 4. Step-Counted Dynamic Programming for Vertex Cones and Strata -/

/-- One DP layer step updating `coneMap` on vertices in `curLayer` from `prevLayer`. -/
private def coneDPStep [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (prevLayer curLayer : Finset V) (coneMap : V → Finset V) : TimeM ℕ (V → Finset V) :=
  let nextMap : V → Finset V := fun v ↦
    if v ∈ curLayer then
      (prevLayer.filter fun w ↦ G.Adj w v).biUnion coneMap
    else coneMap v
  ⟨nextMap, Fintype.card V * Fintype.card V + 1⟩

/-- DP loop running over consecutive pairs of layers `L_0, L_1, ..., L_{h'-1}`. -/
private def coneDPLoop [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V → List (Finset V) → (V → Finset V) → TimeM ℕ (V → Finset V)
  | _, [], coneMap => ⟨coneMap, 1⟩
  | prev, cur :: rest, coneMap =>
    charge 1 <|
      seqM (coneDPStep G prev cur coneMap) fun nextMap ↦
        coneDPLoop G cur rest nextMap

/-- Step-counted exact cone map on the first `h'` BFS layers `layers.take h'` (`1 ≤ h'`). -/
def timedCones [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Hset : Finset V) (layers : List (Finset V)) (h' : ℕ) : TimeM ℕ (V → Finset V) :=
  let initMap : V → Finset V := fun v ↦ if v ∈ Hset then {v} else ∅
  match layers.take h' with
  | [] => ⟨initMap, 1⟩
  | l0 :: rest => charge (Fintype.card V + 1) (coneDPLoop G l0 rest initMap)

/-- Walk prefix helper: taking the first `j` steps of a vertical walk `0 → j + 1` gives a vertical
walk `0 → j`. -/
private lemma verticalWalk_pred {W : Type*} {G : SimpleGraph W} {A : Set W} {u v : W} {j : ℕ}
    (p : G.Walk u v) (hp : IsVerticalWalk G A p 0 (j + 1)) :
    ∃ w ∈ bfsLayer G A j, G.Adj w v ∧ ∃ q : G.Walk u w, IsVerticalWalk G A q 0 j := by
  classical
  obtain ⟨_, hplen, hplay⟩ := isVerticalWalk_iff.mp hp
  let w := p.getVert j
  have hw_lay : w ∈ bfsLayer G A j := by simpa [w] using hplay j (by omega)
  have hwv : G.Adj w v := by
    have h := Walk.adj_getVert_succ p (i := j) (by omega)
    have hend : p.getVert (j + 1) = v := by
      have : j + 1 = p.length := by omega
      rw [this, Walk.getVert_length]
    rwa [hend] at h
  have hw_mem : w ∈ p.support := Walk.getVert_mem_support p j
  let q := p.takeUntil w hw_mem
  have h1 : q.append (p.dropUntil w hw_mem) = p := Walk.take_spec p hw_mem
  have htake : ∀ {a b c : W} (r₁ : G.Walk a b) (r₂ : G.Walk b c) (i : ℕ),
      i ≤ r₁.length → (r₁.append r₂).getVert i = r₁.getVert i := by
    intro a b c r₁ r₂
    induction r₁ with
    | nil => intro i hi; simp only [Walk.length_nil, Nat.le_zero] at hi; subst hi; simp
    | cons _ r₁' ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i' => exact ih r₂ i' (by simp at hi; omega)
  have hq_len : q.length = j := by
    have hlen_sum := congrArg Walk.length h1
    rw [Walk.length_append] at hlen_sum
    have hge : j ≤ q.length := by
      by_contra hlt
      set ql := q.length
      have hqv : w = p.getVert ql := by
        have := htake q (p.dropUntil w hw_mem) q.length le_rfl
        rw [h1, Walk.getVert_length] at this
        exact this.symm
      have hq_lay : w ∈ bfsLayer G A ql := by
        have h := hplay ql (by omega)
        simp only [Nat.zero_add] at h
        rwa [hqv]
      exact Set.disjoint_left.mp (disjoint_bfsLayer (show ql ≠ j by omega)) hq_lay hw_lay
    have hle : q.length ≤ j := by
      by_contra hgt
      have hlen_drop : (p.dropUntil w hw_mem).length = 0 := by omega
      have hweq : w = v := Walk.eq_of_length_eq_zero hlen_drop
      exact hwv.ne hweq
    omega
  refine ⟨w, hw_lay, hwv, q, isVerticalWalk_iff.mpr ⟨Nat.zero_le j, by omega, fun k hk ↦ ?_⟩⟩
  have hget := htake q (p.dropUntil w hw_mem) k hk
  rw [h1] at hget
  rw [← hget]
  exact hplay k (by omega)

/-- Specification and time bound of `timedCones`: computes exact `cone (G.induce V₂) H₂ v` for all
vertices `v` in `V₂ = ⋃_{i < h'} L_i`. -/
theorem timedCones_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Hset : Finset V} (hHconn : (G.induce (Hset : Set V)).Connected)
    (layers : List (Finset V)) {h' : ℕ} (hh' : 1 ≤ h') (hlen : h' ≤ layers.length)
    (hlayers : ∀ (k : ℕ) (hk : k < h') (v : V),
      v ∈ layers[k]'(by omega) ↔ v ∈ bfsLayer G (Hset : Set V) k) :
    let V₂ : Finset V := (Finset.range h').biUnion fun k ↦
      if hk : k < layers.length then layers[k]'hk else ∅
    let res := timedCones G Hset layers h'
    res.time ≤ h' * (Fintype.card V * Fintype.card V + 2) + Fintype.card V + 2 ∧
    ∀ (v u : ↥(V₂ : Set V)),
      u.1 ∈ res.ret v.1 ↔ u ∈ cone (G.induce (V₂ : Set V)) {x : ↥(V₂ : Set V) | x.1 ∈ Hset} v := by
  intro V₂
  have hV₂_iff : ∀ v, v ∈ (V₂ : Set V) ↔ ∃ j < h', v ∈ bfsLayer G (Hset : Set V) j := by
    intro v
    simp only [V₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hv⟩
      have hj' : j < layers.length := by omega
      simp only [hj', ↓reduceDIte] at hv
      exact ⟨j, hj, (hlayers j hj v).mp hv⟩
    · rintro ⟨j, hj, hv⟩
      have hj' : j < layers.length := by omega
      exact ⟨j, hj, by simp only [hj', ↓reduceDIte]; exact (hlayers j hj v).mpr hv⟩
  let G₂ := G.induce (V₂ : Set V)
  let H₂ : Set ↥(V₂ : Set V) := {x : ↥(V₂ : Set V) | x.1 ∈ Hset}
  have hlay₂ : ∀ (k : ℕ) (hk : k < h') (v : ↥(V₂ : Set V)),
      v ∈ bfsLayer G₂ H₂ k ↔ v.1 ∈ bfsLayer G (Hset : Set V) k :=
    fun k hk v ↦ bfsLayer_induce_prefix_iff hh' hHconn hV₂_iff hk v
  have hloop : ∀ (rem : List (Finset V)) (d : ℕ) (prev : Finset V) (coneMap : V → Finset V),
      d + 1 + rem.length = h' →
      (∀ v, v ∈ prev ↔ v ∈ bfsLayer G (Hset : Set V) d) →
      (∀ (i : ℕ) (hi : i < rem.length) (v : V),
        v ∈ rem[i]'hi ↔ v ∈ bfsLayer G (Hset : Set V) (d + 1 + i)) →
      (∀ (v u : ↥(V₂ : Set V)), (∃ j ≤ d, v.1 ∈ bfsLayer G (Hset : Set V) j) →
        (u.1 ∈ coneMap v.1 ↔ u ∈ cone G₂ H₂ v)) →
      let res := coneDPLoop G prev rem coneMap
      res.time ≤ rem.length * (Fintype.card V * Fintype.card V + 2) + 1 ∧
      ∀ (v u : ↥(V₂ : Set V)), u.1 ∈ res.ret v.1 ↔ u ∈ cone G₂ H₂ v := by
    intro rem
    induction rem with
    | nil =>
      intro d prev coneMap hd _ _ hmap
      refine ⟨by simp [coneDPLoop], fun v u ↦ ?_⟩
      obtain ⟨j, hj, hvj⟩ := (hV₂_iff v.1).mp v.2
      exact hmap v u ⟨j, by simp at hd; omega, hvj⟩
    | cons cur rest ih =>
      intro d prev coneMap hd hprev hrem hmap
      have hcur : ∀ v, v ∈ cur ↔ v ∈ bfsLayer G (Hset : Set V) (d + 1) := by
        intro v
        have h := hrem 0 (by simp) v
        simpa [add_zero] using h
      have hnext_map : ∀ (v u : ↥(V₂ : Set V)),
          (∃ j ≤ d + 1, v.1 ∈ bfsLayer G (Hset : Set V) j) →
          (u.1 ∈ (coneDPStep G prev cur coneMap).ret v.1 ↔ u ∈ cone G₂ H₂ v) := by
        intro v u ⟨j, hj, hvj⟩
        dsimp only [coneDPStep]
        by_cases hvcur : v.1 ∈ cur
        · simp only [hvcur, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter]
          have hvd1 : v.1 ∈ bfsLayer G (Hset : Set V) (d + 1) := (hcur v.1).mp hvcur
          have hvd1_2 : v ∈ bfsLayer G₂ H₂ (d + 1) :=
            (hlay₂ (d + 1) (by simp at hd; omega) v).mpr hvd1
          constructor
          · rintro ⟨w, ⟨hwprev, hwv⟩, huw⟩
            have hwd : w ∈ bfsLayer G (Hset : Set V) d := (hprev w).mp hwprev
            have hwV₂ : w ∈ (V₂ : Set V) := (hV₂_iff w).mpr ⟨d, by simp at hd; omega, hwd⟩
            have hu_cone_w : u ∈ cone G₂ H₂ ⟨w, hwV₂⟩ :=
              (hmap ⟨w, hwV₂⟩ u ⟨d, le_rfl, hwd⟩).mp huw
            obtain ⟨huH₂, jw, q, hqv⟩ := mem_cone_iff.mp hu_cone_w
            obtain ⟨_, hqlen, hqlay⟩ := isVerticalWalk_iff.mp hqv
            have hjw_eq : jw = d := by
              have h1 := hqlay q.length le_rfl
              rw [Walk.getVert_length, hqlen, Nat.zero_add, Nat.sub_zero] at h1
              have h2 := (hlay₂ d (by simp at hd; omega) ⟨w, hwV₂⟩).mpr hwd
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_bfsLayer hne) h1 h2
            subst jw
            have hadj₂ : G₂.Adj ⟨w, hwV₂⟩ v := hwv
            refine mem_cone_iff.mpr ⟨huH₂, d + 1, q.append (Walk.cons hadj₂ Walk.nil),
              isVerticalWalk_iff.mpr ⟨Nat.zero_le _, by simp [Walk.length_append, hqlen], ?_⟩⟩
            intro k hk
            simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hqlen,
              Nat.sub_zero] at hk
            by_cases hkd : k ≤ d
            · have htake : ∀ {a b c : ↥(V₂ : Set V)} (r₁ : G₂.Walk a b) (r₂ : G₂.Walk b c)
                  (i : ℕ), i ≤ r₁.length → (r₁.append r₂).getVert i = r₁.getVert i := by
                intro a b c r₁ r₂
                induction r₁ with
                | nil => intro i hi; simp only [Walk.length_nil, Nat.le_zero] at hi; subst hi; simp
                | cons _ r₁' ih₁ =>
                  intro i hi
                  cases i with
                  | zero => rfl
                  | succ i' => exact ih₁ r₂ i' (by simp at hi; omega)
              rw [htake q _ k (by omega)]
              exact hqlay k (by omega)
            · have hkeq : k = d + 1 := by omega
              subst hkeq
              have hlen_all : (q.append (Walk.cons hadj₂ Walk.nil)).length = d + 1 := by
                simp [Walk.length_append, hqlen]
              rw [← hlen_all, Walk.getVert_length, hlen_all, Nat.zero_add]
              exact hvd1_2
          · intro hu_cone
            obtain ⟨huH₂, jv, p, hpv⟩ := mem_cone_iff.mp hu_cone
            obtain ⟨_, hplen, hplay⟩ := isVerticalWalk_iff.mp hpv
            have hjv_eq : jv = d + 1 := by
              have h1 := hplay p.length le_rfl
              rw [Walk.getVert_length, hplen, Nat.zero_add, Nat.sub_zero] at h1
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_bfsLayer hne) h1 hvd1_2
            subst jv
            obtain ⟨w, hwd₂, hwv₂, q, hqv⟩ := verticalWalk_pred p hpv
            have hwd : w.1 ∈ bfsLayer G (Hset : Set V) d :=
              (hlay₂ d (by simp at hd; omega) w).mp hwd₂
            refine ⟨w.1, ⟨(hprev w.1).mpr hwd, hwv₂⟩, ?_⟩
            exact (hmap w u ⟨d, le_rfl, hwd⟩).mpr (mem_cone_iff.mpr ⟨huH₂, d, q, hqv⟩)
        · simp only [hvcur, ↓reduceIte]
          have hne : j ≠ d + 1 := fun heq ↦ hvcur ((hcur v.1).mpr (heq ▸ hvj))
          exact hmap v u ⟨j, by omega, hvj⟩
      have hrec := ih (d + 1) cur (coneDPStep G prev cur coneMap).ret
        (by simp at hd; omega) hcur
        (fun i hi v ↦ by
          have h := hrem (i + 1) (by simp; omega) v
          have hidx : (cur :: rest)[i + 1]'(by simp; omega) = rest[i]'hi := rfl
          rw [hidx] at h
          have hadd : d + 1 + (i + 1) = d + 1 + 1 + i := by omega
          rwa [hadd] at h)
        hnext_map
      obtain ⟨rt, rspec⟩ := hrec
      refine ⟨?_, rspec⟩
      change 1 + ((Fintype.card V * Fintype.card V + 1) +
          (coneDPLoop G cur rest (coneDPStep G prev cur coneMap).ret).time) ≤
        (rest.length + 1) * (Fintype.card V * Fintype.card V + 2) + 1
      have hmul : (rest.length + 1) * (Fintype.card V * Fintype.card V + 2) =
          rest.length * (Fintype.card V * Fintype.card V + 2) +
            (Fintype.card V * Fintype.card V + 2) := Nat.succ_mul _ _
      omega
  have htake_len : (layers.take h').length = h' := by simp [List.length_take, hlen]
  cases htake : layers.take h' with
  | nil => rw [htake] at htake_len; simp at htake_len; omega
  | cons l0 rest =>
    rw [htake] at htake_len
    have hl0 : ∀ v, v ∈ l0 ↔ v ∈ bfsLayer G (Hset : Set V) 0 := by
      intro v
      have hget : (layers.take h')[0]'(by rw [htake]; simp) = l0 := by simp [htake]
      rw [← hget, List.getElem_take]
      exact hlayers 0 (by omega) v
    have hrest : ∀ (i : ℕ) (hi : i < rest.length) (v : V),
        v ∈ rest[i]'hi ↔ v ∈ bfsLayer G (Hset : Set V) (0 + 1 + i) := by
      intro i hi v
      have hget : (layers.take h')[i + 1]'(by rw [htake]; simp; omega) = rest[i]'hi := by
        simp [htake]
      rw [← hget, List.getElem_take]
      have hadd : 0 + 1 + i = i + 1 := by omega
      rw [hadd]
      exact hlayers (i + 1) (by simp at htake_len; omega) v
    have hinit : ∀ (v u : ↥(V₂ : Set V)),
        (∃ j ≤ 0, v.1 ∈ bfsLayer G (Hset : Set V) j) →
        (u.1 ∈ (if v.1 ∈ Hset then ({v.1} : Finset V) else ∅) ↔ u ∈ cone G₂ H₂ v) := by
      intro v u ⟨j, hj, hvj⟩
      have hj0 : j = 0 := by omega
      subst hj0
      have hvH : v.1 ∈ Hset := by simpa [bfsLayer_zero] using hvj
      have hcone := cone_eq_singleton_of_mem (G := G₂) (A := H₂) (u := v) hvH
      simp only [hvH, ↓reduceIte, Finset.mem_singleton, hcone, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    have hres := hloop rest 0 l0 (fun v ↦ if v ∈ Hset then {v} else ∅)
      (by simp at htake_len; omega) hl0 hrest hinit
    obtain ⟨rt, rspec⟩ := hres
    refine ⟨?_, ?_⟩
    · simp only [timedCones, htake, charge_time]
      have hlen_rest : rest.length + 1 = h' := by simpa using htake_len
      have hmul : h' * (Fintype.card V * Fintype.card V + 2) =
          rest.length * (Fintype.card V * Fintype.card V + 2) +
            (Fintype.card V * Fintype.card V + 2) := by
        rw [← hlen_rest, Nat.succ_mul]
      omega
    · simpa only [timedCones, htake, charge_ret] using rspec

/-! ### 5. Minimal Heavy Cyclic Arc Search -/

/-- Union of `L` consecutive cone fibers starting at `a₁` modulo `m`. -/
def arcFiberUnion [DecidableEq V] {m : ℕ} (hm : 0 < m) (D : Fin m → Finset V) (a₁ L : ℕ) :
    Finset V :=
  (Finset.range L).biUnion fun r ↦ D ⟨(a₁ + r) % m, Nat.mod_lt _ hm⟩

/-- Membership characterization for `arcFiberUnion`. -/
theorem mem_arcFiberUnion_iff [DecidableEq V] {m : ℕ} {hm : 0 < m} {D : Fin m → Finset V}
    {a₁ L : ℕ} {v : V} :
    v ∈ arcFiberUnion hm D a₁ L ↔
      ∃ r < L, v ∈ D ⟨(a₁ + r) % m, Nat.mod_lt _ hm⟩ := by
  simp [arcFiberUnion]

/-- Step-counted search over `a₁ ∈ [0, m)` for a heavy arc of fixed length `L`. -/
private def findHeavyArcAtLen [DecidableEq V] {m : ℕ} (hm : 0 < m) (D : Fin m → Finset V)
    (n₂ L : ℕ) : List ℕ → TimeM ℕ (Option ℕ)
  | [] => ⟨none, 1⟩
  | a₁ :: rest =>
    charge (L + n₂ + 1) <|
      if n₂ ≤ 6 * (arcFiberUnion hm D a₁ L).card then ⟨some a₁, 0⟩
      else findHeavyArcAtLen hm D n₂ L rest

/-- Step-counted search over lengths `L = 1, ..., q` for the shortest heavy cyclic arc. -/
private def findMinHeavyArcLoop [DecidableEq V] {m : ℕ} (hm : 0 < m) (D : Fin m → Finset V)
    (n₂ : ℕ) : List ℕ → TimeM ℕ (ℕ × ℕ)
  | [] => ⟨(0, 1), 1⟩
  | L :: rest =>
    charge 1 <|
      seqM (findHeavyArcAtLen hm D n₂ L (List.range m)) fun opt ↦
        match opt with
        | some a₁ => ⟨(a₁, L), 0⟩
        | none => findMinHeavyArcLoop hm D n₂ rest

/-- Step-counted search returning `(a₁, L)` minimizing `L ≥ 1` subject to
`6 * |⋃_{r < L} D((a₁ + r) mod m)| ≥ n₂`. -/
def timedFindMinHeavyArc [DecidableEq V] {m : ℕ} (hm : 0 < m) (D : Fin m → Finset V) (n₂ : ℕ) :
    TimeM ℕ (ℕ × ℕ) :=
  findMinHeavyArcLoop hm D n₂ (List.range' 1 ((m + 5) / 6))

/-- Existence of a heavy cyclic arc of length `q = (m + 5) / 6` whenever `D` covers `V₂`. -/
theorem exists_heavy_cyclicArc [DecidableEq V] {m : ℕ} (hm : 0 < m) (D : Fin m → Finset V)
    (V₂ : Finset V) (hcov : ∀ v ∈ V₂, ∃ i : Fin m, v ∈ D i) :
    ∃ a₁ < m, V₂.card ≤ 6 * (arcFiberUnion hm D a₁ ((m + 5) / 6)).card := by
  set q := (m + 5) / 6
  have h6q : m ≤ 6 * q := by omega
  have hsub : V₂ ⊆ (Finset.range 6).biUnion (fun p ↦ arcFiberUnion hm D ((p * q) % m) q) := by
    intro v hv
    obtain ⟨i, hi⟩ := hcov v hv
    let p := i.val / q
    let r := i.val % q
    have hq_pos : 0 < q := by omega
    have hp : p < 6 := by
      have : p * q ≤ i.val := Nat.div_mul_le_self i.val q
      have := i.isLt
      nlinarith
    have hr : r < q := Nat.mod_lt _ hq_pos
    have hmod : ((p * q) % m + r) % m = i.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hdiv : p * q + r = i.val := by
        simpa [p, r, mul_comm] using Nat.div_add_mod i.val q
      rw [hdiv, Nat.mod_eq_of_lt i.isLt]
    simp only [Finset.mem_biUnion, Finset.mem_range, arcFiberUnion]
    exact ⟨p, hp, r, hr, by simpa [hmod] using hi⟩
  have hcard : V₂.card ≤ ∑ p ∈ Finset.range 6, (arcFiberUnion hm D ((p * q) % m) q).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hne : (Finset.range 6).Nonempty := ⟨0, by simp⟩
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image (Finset.range 6)
    (fun p ↦ (arcFiberUnion hm D ((p * q) % m) q).card) hne
  refine ⟨(p₀ * q) % m, Nat.mod_lt _ hm, ?_⟩
  have hsum_le : ∑ p ∈ Finset.range 6, (arcFiberUnion hm D ((p * q) % m) q).card ≤
      6 * (arcFiberUnion hm D ((p₀ * q) % m) q).card := by
    calc _ ≤ ∑ _p ∈ Finset.range 6, (arcFiberUnion hm D ((p₀ * q) % m) q).card :=
          Finset.sum_le_sum fun p hp ↦ hmax p hp
      _ = 6 * (arcFiberUnion hm D ((p₀ * q) % m) q).card := by simp
  exact hcard.trans hsum_le

/-- Specification and time bound of `timedFindMinHeavyArc`. -/
theorem timedFindMinHeavyArc_spec [DecidableEq V] {m : ℕ} (hm : 0 < m) (D : Fin m → Finset V)
    (V₂ : Finset V) (hcov : ∀ v ∈ V₂, ∃ i : Fin m, v ∈ D i) :
    let res := timedFindMinHeavyArc hm D V₂.card
    res.time ≤ (m + 1) * (m + 1) * (m + V₂.card + 3) + 1 ∧
    res.ret.1 < m ∧
    1 ≤ res.ret.2 ∧
    res.ret.2 ≤ (m + 5) / 6 ∧
    V₂.card ≤ 6 * (arcFiberUnion hm D res.ret.1 res.ret.2).card ∧
    ∀ L' < res.ret.2, 1 ≤ L' → ∀ a' < m,
      6 * (arcFiberUnion hm D a' L').card < V₂.card := by
  have hinner : ∀ (L : ℕ) (as : List ℕ),
      let r := findHeavyArcAtLen hm D V₂.card L as
      r.time ≤ as.length * (L + V₂.card + 1) + 1 ∧
      (∀ a₁, r.ret = some a₁ → a₁ ∈ as ∧ V₂.card ≤ 6 * (arcFiberUnion hm D a₁ L).card) ∧
      (r.ret = none → ∀ a₁ ∈ as, 6 * (arcFiberUnion hm D a₁ L).card < V₂.card) := by
    intro L as
    induction as with
    | nil =>
      refine ⟨by simp [findHeavyArcAtLen], fun _ h ↦ ?_, fun _ _ h ↦ absurd h List.not_mem_nil⟩
      simp [findHeavyArcAtLen] at h
    | cons a as ih =>
      obtain ⟨it, isome, inone⟩ := ih
      simp only [findHeavyArcAtLen, charge_ret, charge_time, List.length_cons]
      split_ifs with hcond
      · refine ⟨?_, fun a₁ h ↦ ?_, fun h ↦ ?_⟩
        · dsimp only
          have hmul : (as.length + 1) * (L + V₂.card + 1) =
              as.length * (L + V₂.card + 1) + (L + V₂.card + 1) := Nat.succ_mul _ _
          omega
        · injection h with ha; subst ha; exact ⟨List.mem_cons_self, hcond⟩
        · cases h
      · refine ⟨?_, fun a₁ h ↦ ?_, fun h x hx ↦ ?_⟩
        · have hmul : (as.length + 1) * (L + V₂.card + 1) =
              as.length * (L + V₂.card + 1) + (L + V₂.card + 1) := Nat.succ_mul _ _
          omega
        · obtain ⟨hmem, hle⟩ := isome a₁ h
          exact ⟨List.mem_cons_of_mem a hmem, hle⟩
        · rcases List.mem_cons.mp hx with rfl | hmem
          · omega
          · exact inone h x hmem
  have houter : ∀ (start len : ℕ),
      1 ≤ start → start + len ≤ m + 1 →
      (∃ L ∈ List.range' start len, ∃ a₁ < m, V₂.card ≤ 6 * (arcFiberUnion hm D a₁ L).card) →
      (∀ L' < start, 1 ≤ L' → ∀ a' < m, 6 * (arcFiberUnion hm D a' L').card < V₂.card) →
      let r := findMinHeavyArcLoop hm D V₂.card (List.range' start len)
      r.time ≤ len * (m * (m + V₂.card + 2) + 2) + 1 ∧
      r.ret.1 < m ∧
      start ≤ r.ret.2 ∧
      r.ret.2 < start + len ∧
      V₂.card ≤ 6 * (arcFiberUnion hm D r.ret.1 r.ret.2).card ∧
      ∀ L' < r.ret.2, 1 ≤ L' → ∀ a' < m, 6 * (arcFiberUnion hm D a' L').card < V₂.card := by
    intro start len
    induction len generalizing start with
    | zero =>
      intro _ _ hex _
      obtain ⟨L, hL, _⟩ := hex
      simp at hL
    | succ len ih =>
      intro hst hle hex hmin
      rw [List.range'_succ]
      simp only [findMinHeavyArcLoop, charge_ret, charge_time, seqM_ret, seqM_time]
      have hin := hinner start (List.range m)
      obtain ⟨hin_t, hin_s, hin_n⟩ := hin
      rw [List.length_range] at hin_t
      have hst_le : start ≤ m + 1 := by omega
      cases hopt : (findHeavyArcAtLen hm D V₂.card start (List.range m)).ret with
      | some a₁ =>
        obtain ⟨ha₁_mem, ha₁_le⟩ := hin_s a₁ hopt
        rw [List.mem_range] at ha₁_mem
        dsimp only
        refine ⟨?_, ha₁_mem, le_rfl, by omega, ha₁_le, hmin⟩
        have h1 : m * (start + V₂.card + 1) ≤ m * (m + V₂.card + 2) :=
          Nat.mul_le_mul_left m (by omega)
        have hmul : (len + 1) * (m * (m + V₂.card + 2) + 2) =
            len * (m * (m + V₂.card + 2) + 2) + (m * (m + V₂.card + 2) + 2) := Nat.succ_mul _ _
        omega
      | none =>
        have hnone := hin_n hopt
        have hex' : ∃ L ∈ List.range' (start + 1) len,
            ∃ a₁ < m, V₂.card ≤ 6 * (arcFiberUnion hm D a₁ L).card := by
          obtain ⟨L, hL, a₁, ha₁, hle'⟩ := hex
          rw [List.range'_succ, List.mem_cons] at hL
          rcases hL with rfl | hL'
          · have := hnone a₁ (List.mem_range.mpr ha₁); omega
          · exact ⟨L, hL', a₁, ha₁, hle'⟩
        have hmin' : ∀ L' < start + 1, 1 ≤ L' → ∀ a' < m,
            6 * (arcFiberUnion hm D a' L').card < V₂.card := by
          intro L' hL' hL1 a' ha'
          by_cases hlt : L' < start
          · exact hmin L' hlt hL1 a' ha'
          · have heq : L' = start := by omega
            subst heq
            exact hnone a' (List.mem_range.mpr ha')
        have hrec := ih (start + 1) (by omega) (by omega) hex' hmin'
        obtain ⟨rt, ra1, rge, rlt, rheavy, rmin⟩ := hrec
        dsimp only
        refine ⟨?_, ra1, by omega, by omega, rheavy, rmin⟩
        have h1 : m * (start + V₂.card + 1) ≤ m * (m + V₂.card + 2) :=
          Nat.mul_le_mul_left m (by omega)
        have hmul : (len + 1) * (m * (m + V₂.card + 2) + 2) =
            len * (m * (m + V₂.card + 2) + 2) + (m * (m + V₂.card + 2) + 2) := Nat.succ_mul _ _
        omega
  obtain ⟨a₀, ha₀, hheavy₀⟩ := exists_heavy_cyclicArc hm D V₂ hcov
  have hmain := houter 1 ((m + 5) / 6) le_rfl (by omega)
    ⟨(m + 5) / 6, List.mem_range'.mpr ⟨(m + 5) / 6 - 1, by omega, by omega⟩, a₀, ha₀, hheavy₀⟩
    (fun L' h1 h2 ↦ by omega)
  obtain ⟨ht, ha1, hL1, hLle, hheavy, hmin⟩ := hmain
  dsimp only [timedFindMinHeavyArc]
  refine ⟨?_, ha1, hL1, by omega, hheavy, hmin⟩
  have hq : (m + 5) / 6 ≤ m + 1 := by omega
  have h2 : m * (m + V₂.card + 2) + 2 ≤ (m + 1) * (m + V₂.card + 3) := by nlinarith
  have h3 : ((m + 5) / 6) * (m * (m + V₂.card + 2) + 2) ≤
      (m + 1) * ((m + 1) * (m + V₂.card + 3)) :=
    Nat.mul_le_mul hq h2
  nlinarith

end LayerCones

end Papers.arxiv_2602_18317

end
