module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.PolyTimeEDClusterProofs
public import Papers.arxiv_2602_15015.DecompInvariant
import Papers.arxiv_2602_15015.PolyTimeMWU
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgraph Bridges, Potential Accounting, and `edSplitCluster` Base Case

This module proves that the exact-integer partition-refinement loop `edRunParts` from
`PolyTimeEDDefs.lean` terminates within `2 * n` iterations and produces a partition of
`Fin n` whose crossing edge set `C` satisfies:

- `IsExpanderDecompOn (indexedGraph n edges_all) (listWeight n A_idx) (p / q) Finset.univ C`
- `(#C : ℝ) ≤ edPolyPot (p / q) A_idx.sum`
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

/-! ### Subgraph Embedding and Local-to-Ambient Bridges -/

section SubgraphBridge

theorem edSubgraphEdges_valid (edges_all : List (ℕ × ℕ)) (W : List ℕ) :
    EdgesValid W.length (edSubgraphEdges edges_all W) := by
  refine EdgesValid.of_parts ?_ ((nodup_mwuPairs W.length).filter _)
  intro e he
  exact mem_mwuPairs_iff.mp (List.mem_filter.mp he).1

/-- Embedding of local indices `Fin W.length` into ambient vertices `Fin n`. -/
def embedW {n : ℕ} {W : List ℕ} (hWlt : ∀ v ∈ W, v < n) (i : Fin W.length) : Fin n :=
  ⟨W.getD i.1 0, by
    rw [List.getD_eq_getElem W 0 i.2]
    exact hWlt _ (List.getElem_mem i.2)⟩

theorem embedW_val {n : ℕ} {W : List ℕ} (hWlt : ∀ v ∈ W, v < n) (i : Fin W.length) :
    (embedW hWlt i).1 = W.getD i.1 0 := by rfl

theorem embedW_injective {n : ℕ} {W : List ℕ} (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n) :
    Function.Injective (embedW hWlt) := by
  intro i j hij
  have hv : W.getD i.1 0 = W.getD j.1 0 := congrArg Fin.val hij
  rw [List.getD_eq_getElem W 0 i.2, List.getD_eq_getElem W 0 j.2] at hv
  exact Fin.ext ((List.Nodup.getElem_inj_iff hWnd).mp hv)

theorem embedW_mem {n : ℕ} {W : List ℕ} (hWlt : ∀ v ∈ W, v < n) (i : Fin W.length) :
    embedW hWlt i ∈ listToFinsetFin n W := by
  rw [mem_listToFinsetFin_iff, embedW_val, List.getD_eq_getElem W 0 i.2]
  exact List.getElem_mem i.2

theorem edSubgraphEdges_adj_iff {n : ℕ} {edges_all : List (ℕ × ℕ)} {W : List ℕ}
    (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n) (i j : Fin W.length) :
    (indexedGraph W.length (edSubgraphEdges edges_all W)).Adj i j ↔
      (indexedGraph n edges_all).Adj (embedW hWlt i) (embedW hWlt j) := by
  rw [indexedGraph_adj_iff, indexedGraph_adj_iff]
  have hne_iff : i ≠ j ↔ embedW hWlt i ≠ embedW hWlt j :=
    ⟨fun h heq => h (embedW_injective hWnd hWlt heq), fun h heq => h (heq ▸ rfl)⟩
  rw [hne_iff]
  refine and_congr_right fun hne => ?_
  have hij_ne : i.1 ≠ j.1 := fun h => hne (congrArg (embedW hWlt) (Fin.ext h))
  simp only [mem_edSubgraphEdges_iff, embedW_val]
  constructor
  · rintro (⟨_, _, e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl (by convert he using 1; exact Prod.ext h1.symm h2.symm)
    · exact Or.inr (by convert he using 1; exact Prod.ext h1.symm h2.symm)
    · exact Or.inr (by convert he using 1; exact Prod.ext h1.symm h2.symm)
    · exact Or.inl (by convert he using 1; exact Prod.ext h1.symm h2.symm)
  · rintro (hmem | hmem)
    · rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact Or.inl ⟨hlt, j.2, _, hmem, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hgt, i.2, _, hmem, Or.inr ⟨rfl, rfl⟩⟩
    · rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact Or.inl ⟨hlt, j.2, _, hmem, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hgt, i.2, _, hmem, Or.inl ⟨rfl, rfl⟩⟩

theorem listToFinsetFin_map_embedW {n : ℕ} {W : List ℕ} (hWlt : ∀ v ∈ W, v < n)
    {S : List ℕ} (hSlt : ∀ i ∈ S, i < W.length) :
    listToFinsetFin n (S.map fun i => W.getD i 0) =
      (listToFinsetFin W.length S).image (embedW hWlt) := by
  ext u
  rw [mem_listToFinsetFin_iff, Finset.mem_image]
  constructor
  · intro hu
    rcases List.mem_map.mp hu with ⟨i, hiS, hiEq⟩
    exact ⟨⟨i, hSlt i hiS⟩, mem_listToFinsetFin_iff.mpr hiS, Fin.ext hiEq⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i.1, mem_listToFinsetFin_iff.mp hi, rfl⟩

theorem edSubgraph_nodeWeightSum_eq {n : ℕ} {A_idx : List ℕ} {W : List ℕ}
    (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n) (Sfin : Finset (Fin W.length)) :
    nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) Sfin =
      nodeWeightSum (natWeight (restrictNat (listWeight n A_idx) (listToFinsetFin n W)))
        (Sfin.image (embedW hWlt)) := by
  rw [nodeWeightSum_eq_sum, nodeWeightSum_eq_sum,
    Finset.sum_image (fun a _ b _ h => embedW_injective hWnd hWlt h)]
  apply Finset.sum_congr rfl
  intro i _
  rw [natWeight_apply, natWeight_apply, restrictNat_apply]
  have hmem : embedW hWlt i ∈ listToFinsetFin n W := embedW_mem hWlt i
  simp only [hmem, ↓reduceIte]
  rw [listWeight_apply, listWeight_apply, edSubgraphWeights_getD A_idx W i.2, embedW_val]

theorem edSubgraphWeights_sum_eq {n : ℕ} {A_idx : List ℕ} {W : List ℕ}
    (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n) :
    (edSubgraphWeights A_idx W).sum =
      totalNatWeight (restrictNat (listWeight n A_idx) (listToFinsetFin n W)) := by
  have h1 : ((edSubgraphWeights A_idx W).sum : ℝ) =
      (totalNatWeight (restrictNat (listWeight n A_idx) (listToFinsetFin n W)) : ℝ) := by
    have himg : Finset.univ.image (embedW hWlt) = listToFinsetFin n W := by
      ext u
      rw [Finset.mem_image, mem_listToFinsetFin_iff]
      constructor
      · rintro ⟨i, _, rfl⟩
        rw [embedW_val, List.getD_eq_getElem W 0 i.2]; exact List.getElem_mem i.2
      · intro hu
        obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hu
        exact ⟨⟨i, hi⟩, Finset.mem_univ _,
          Fin.ext (by rw [embedW_val, List.getD_eq_getElem W 0 hi, hiEq])⟩
    rw [← totalWeight_listWeight (edSubgraphWeights_length A_idx W),
      totalWeight_eq_sum, ← nodeWeightSum_eq_sum, edSubgraph_nodeWeightSum_eq hWnd hWlt,
      himg, nodeWeightSum_restrictNat_eq, Finset.inter_self, ← totalWeight_restrictNat_eq,
      totalWeight_natWeight]
  exact_mod_cast h1

theorem edSubgraph_cutSize_eq {n : ℕ} {edges_all : List (ℕ × ℕ)} {W : List ℕ}
    (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n) (Sfin : Finset (Fin W.length)) :
    cutSize (indexedGraph W.length (edSubgraphEdges edges_all W)) Sfin =
      cutSize (restrictGraph (indexedGraph n edges_all) (listToFinsetFin n W))
        (Sfin.image (embedW hWlt)) := by
  rw [cutSize_eq_card_interedges, cutSize_eq_card_interedges]
  refine Finset.card_bij (fun p _ => (embedW hWlt p.1, embedW hWlt p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_image,
      restrictGraph_adj_iff] at hp ⊢
    refine ⟨⟨p.1, hp.1, rfl⟩, fun ⟨j, hj, heq⟩ => hp.2.1 ((embedW_injective hWnd hWlt heq) ▸ hj),
      embedW_mem hWlt p.1, embedW_mem hWlt p.2,
      (edSubgraphEdges_adj_iff hWnd hWlt p.1 p.2).mp hp.2.2⟩
  · intro p _ q _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (embedW_injective hWnd hWlt heq.1) (embedW_injective hWnd hWlt heq.2)
  · intro q hq
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_image,
      restrictGraph_adj_iff] at hq
    rcases hq with ⟨⟨i, hiS, hiEq⟩, hq2n, _, hq2W, hadj⟩
    have hq2_mem : q.2.1 ∈ W := mem_listToFinsetFin_iff.mp hq2W
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hq2_mem
    have hj_emb : embedW hWlt ⟨j, hj⟩ = q.2 :=
      Fin.ext (by rw [embedW_val, List.getD_eq_getElem W 0 hj, hjEq])
    refine ⟨(i, ⟨j, hj⟩), ?_, Prod.ext hiEq hj_emb⟩
    rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl]
    refine ⟨hiS, fun hjS => hq2n ⟨⟨j, hj⟩, hjS, hj_emb⟩,
      (edSubgraphEdges_adj_iff hWnd hWlt i ⟨j, hj⟩).mpr (by rw [hiEq, hj_emb]; exact hadj)⟩

/-- Lift a walk in `indexedGraph W.length (edSubgraphEdges edges_all W)` to
`restrictGraph (indexedGraph n edges_all) (listToFinsetFin n W)`. -/
private def walkMapEmbedW {n : ℕ} {edges_all : List (ℕ × ℕ)} {W : List ℕ}
    (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n) :
    ∀ {i j : Fin W.length},
      (indexedGraph W.length (edSubgraphEdges edges_all W)).Walk i j →
      (restrictGraph (indexedGraph n edges_all) (listToFinsetFin n W)).Walk
        (embedW hWlt i) (embedW hWlt j)
  | _, _, .nil => .nil
  | i, _, .cons hadj rest =>
    .cons ((restrictGraph_adj_iff _ _ _ _).mpr
        ⟨embedW_mem hWlt i, embedW_mem hWlt _, (edSubgraphEdges_adj_iff hWnd hWlt i _).mp hadj⟩)
      (walkMapEmbedW hWnd hWlt rest)

private lemma walkMapEmbedW_edges {n : ℕ} {edges_all : List (ℕ × ℕ)} {W : List ℕ}
    (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n) :
    ∀ {i j : Fin W.length} (w : (indexedGraph W.length (edSubgraphEdges edges_all W)).Walk i j),
      (walkMapEmbedW hWnd hWlt w).edges = w.edges.map (Sym2.map (embedW hWlt))
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by
    dsimp only [walkMapEmbedW]
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
      walkMapEmbedW_edges hWnd hWlt rest]
    rfl

theorem isExpanderDecompOn_of_local_routable {n : ℕ} {edges_all : List (ℕ × ℕ)}
    {A_idx : List ℕ} {W : List ℕ} (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n)
    {φ : ℝ} (hφ : 0 < φ)
    (hrout : Routable (indexedGraph W.length (edSubgraphEdges edges_all W))
      (productDemand (natWeight (listWeight W.length (edSubgraphWeights A_idx W)))
        (natWeight_nonneg _)) (1 / (2 * φ))) :
    IsExpanderDecompOn (indexedGraph n edges_all) (listWeight n A_idx) φ
      (listToFinsetFin n W) ∅ := by
  let G := indexedGraph n edges_all
  let Wfin := listToFinsetFin n W
  let H := restrictGraph G Wfin
  let A_loc := listWeight W.length (edSubgraphWeights A_idx W)
  let A_amb := restrictNat (listWeight n A_idx) Wfin
  have h2φ : 0 < 2 * φ := by positivity
  suffices hrout_amb : Routable H (productDemand (natWeight A_amb) (natWeight_nonneg _))
    (1 / (2 * φ)) by
    have h := isExpanderDecompOn_of_routable G (listWeight n A_idx) h2φ Wfin hrout_amb
    rwa [show 2 * φ / 2 = φ by ring] at h
  obtain ⟨hρ, F, hF⟩ := (routable_iff _ _ _).mp hrout
  have htot_eq : totalWeight (natWeight A_loc) = totalWeight (natWeight A_amb) := by
    rw [totalWeight_listWeight (edSubgraphWeights_length A_idx W),
      totalWeight_natWeight, edSubgraphWeights_sum_eq hWnd hWlt]
  have hA_emb : ∀ i : Fin W.length, natWeight A_loc i = natWeight A_amb (embedW hWlt i) := by
    intro i
    rw [natWeight_apply, natWeight_apply]
    have hmem : embedW hWlt i ∈ Wfin := embedW_mem hWlt i
    dsimp only [A_loc, A_amb]
    rw [restrictNat_apply]
    simp only [hmem, ↓reduceIte]
    rw [listWeight_apply, listWeight_apply, edSubgraphWeights_getD A_idx W i.2,
      ← embedW_val hWlt i]
  let routes' : List (FlowRoute H) :=
    F.routes.map fun r =>
      ⟨embedW hWlt r.src, embedW hWlt r.dst, walkMapEmbedW hWnd hWlt r.walk,
        r.amount, r.amount_nonneg⟩
  rw [routable_iff]
  refine ⟨hρ, ⟨routes', ?_⟩, ?_⟩
  · intro u v huv
    by_cases huW : u ∈ Wfin
    · by_cases hvW : v ∈ Wfin
      · obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp (mem_listToFinsetFin_iff.mp huW)
        obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (mem_listToFinsetFin_iff.mp hvW)
        have hi_emb : embedW hWlt ⟨i, hi⟩ = u :=
          Fin.ext (by rw [embedW_val, List.getD_eq_getElem W 0 hi, hiEq])
        have hj_emb : embedW hWlt ⟨j, hj⟩ = v :=
          Fin.ext (by rw [embedW_val, List.getD_eq_getElem W 0 hj, hjEq])
        have hij : (⟨i, hi⟩ : Fin W.length) ≠ ⟨j, hj⟩ :=
          fun h => huv (by rw [← hi_emb, ← hj_emb, h])
        have hD_eq : (productDemand (natWeight A_amb) (natWeight_nonneg _)).val u v =
            (productDemand (natWeight A_loc) (natWeight_nonneg _)).val ⟨i, hi⟩ ⟨j, hj⟩ := by
          rw [productDemand_val_of_ne _ huv, productDemand_val_of_ne _ hij, ← hi_emb, ← hj_emb,
            ← hA_emb, ← hA_emb, htot_eq]
        rw [hD_eq, ← F.routes_demand ⟨i, hi⟩ ⟨j, hj⟩ hij]
        dsimp only [routes']
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply]
        have hiff : s(embedW hWlt r.src, embedW hWlt r.dst) = s(u, v) ↔
            s(r.src, r.dst) = s(⟨i, hi⟩, ⟨j, hj⟩) := by
          rw [← hi_emb, ← hj_emb, Sym2.eq_iff, Sym2.eq_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨embedW_injective hWnd hWlt h1, embedW_injective hWnd hWlt h2⟩
            · exact Or.inr ⟨embedW_injective hWnd hWlt h1, embedW_injective hWnd hWlt h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨congrArg _ h1, congrArg _ h2⟩
            · exact Or.inr ⟨congrArg _ h1, congrArg _ h2⟩
        by_cases h : s(r.src, r.dst) = s(⟨i, hi⟩, ⟨j, hj⟩)
        · simp [h, hiff.mpr h]
        · have h' : ¬(s(embedW hWlt r.src, embedW hWlt r.dst) = s(u, v)) := fun hc => h (hiff.mp hc)
          simp [h, h']
      · have hD0 : (productDemand (natWeight A_amb) (natWeight_nonneg _)).val u v = 0 := by
          rw [productDemand_val_of_ne _ huv, natWeight_apply, natWeight_apply,
            show A_amb v = 0 by dsimp only [A_amb]; rw [restrictNat_apply]; simp [hvW]]
          simp
        rw [hD0]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨r', hr', rfl⟩
        rcases List.mem_map.mp hr' with ⟨r, _, rfl⟩
        have hne : s(embedW hWlt r.src, embedW hWlt r.dst) ≠ s(u, v) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hvW (h2 ▸ embedW_mem hWlt r.dst)
          · exact hvW (h1 ▸ embedW_mem hWlt r.src)
        simp [hne]
    · have hD0 : (productDemand (natWeight A_amb) (natWeight_nonneg _)).val u v = 0 := by
        rw [productDemand_val_of_ne _ huv, natWeight_apply,
          show A_amb u = 0 by dsimp only [A_amb]; rw [restrictNat_apply]; simp [huW]]
        simp
      rw [hD0]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨r', hr', rfl⟩
      rcases List.mem_map.mp hr' with ⟨r, _, rfl⟩
      have hne : s(embedW hWlt r.src, embedW hWlt r.dst) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huW (h1 ▸ embedW_mem hWlt r.src)
        · exact huW (h2 ▸ embedW_mem hWlt r.dst)
      simp [hne]
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hex : ∃ i j : Fin W.length, embedW hWlt i = u ∧ embedW hWlt j = v
      · rcases hex with ⟨i, j, rfl, rfl⟩
        refine le_trans ?_ (hF s(i, j))
        rw [MulticommodityFlow.edgeLoad_eq_sum, MulticommodityFlow.edgeLoad_eq_sum]
        dsimp only [routes']
        rw [List.map_map]
        apply le_of_eq
        congr 1
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply, walkMapEmbedW_edges hWnd hWlt]
        have hinj : Function.Injective (Sym2.map (embedW hWlt)) :=
          Sym2.map.injective (embedW_injective hWnd hWlt)
        rw [show s(embedW hWlt i, embedW hWlt j) = Sym2.map (embedW hWlt) s(i, j) from rfl,
          List.count_map_of_injective _ _ hinj]
      · have hzero : (routes'.map fun r => r.amount * (r.walk.edges.count s(u, v) : ℝ)).sum =
        0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨r', hr', rfl⟩
          rcases List.mem_map.mp hr' with ⟨r, _, rfl⟩
          have hnot : s(u, v) ∉ (walkMapEmbedW hWnd hWlt r.walk).edges := by
            rw [walkMapEmbedW_edges hWnd hWlt, List.mem_map]
            rintro ⟨e0, _, he0⟩
            induction e0 using Sym2.ind with
            | _ a b =>
              rcases Sym2.eq_iff.mp he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hex ⟨a, b, h1, h2⟩
              · exact hex ⟨b, a, h2, h1⟩
          simp [List.count_eq_zero.mpr hnot]
        rw [MulticommodityFlow.edgeLoad_eq_sum, hzero]
        positivity

end SubgraphBridge

/-! ### Potential Function and Crossing Edge Accounting -/

section PotentialAndCuts

/-- Potential function `Φ(N) = φ · edBetaPoly(N) · N · log₂ N` (0 for `N ≤ 1`). -/
noncomputable def edPolyPot (φ : ℝ) (N : ℕ) : ℝ :=
  if N ≤ 1 then 0 else φ * edBetaPoly N * (N : ℝ) * Real.logb 2 (N : ℝ)

theorem edPolyPot_eq (φ : ℝ) (N : ℕ) :
    edPolyPot φ N = if N ≤ 1 then 0 else φ * edBetaPoly N * (N : ℝ) * Real.logb 2 (N : ℝ) := by
  unfold edPolyPot; rfl

private lemma twentyfour_le_edBetaPoly (N : ℕ) : 24 ≤ edBetaPoly N := by
  rw [edBetaPoly_eq]
  have h12 := twelve_le_edBeta
    (show (1 : ℝ) < (edGammaNat N : ℝ) by
      have := edGammaNat_ge_four N; exact_mod_cast (by omega : 1 < edGammaNat N))
    (show 1 ≤ edLNat N by have := edLNat_ge_three N; omega)
  linarith

theorem edPolyPot_nonneg {φ : ℝ} (hφ : 0 < φ) (N : ℕ) : 0 ≤ edPolyPot φ N := by
  rw [edPolyPot_eq]
  split_ifs with h1
  · exact le_rfl
  · have hβ : 0 ≤ edBetaPoly N := by linarith [twentyfour_le_edBetaPoly N]
    have hlog : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    positivity

theorem edPolyPot_le {φ : ℝ} (hφ : 0 < φ) {k N : ℕ} {M : ℝ}
    (hkN : k ≤ N) (hkM : (k : ℝ) ≤ M) (hM1 : 1 ≤ M) :
    edPolyPot φ k ≤ φ * edBetaPoly N * (k : ℝ) * Real.logb 2 M := by
  have hβN : 0 ≤ edBetaPoly N := by linarith [twentyfour_le_edBetaPoly N]
  have hlogM : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  rw [edPolyPot_eq]
  split_ifs with hk1
  · positivity
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hβ_le : edBetaPoly k ≤ edBetaPoly N := edBetaPoly_mono hkN
    have hlog_le : Real.logb 2 (k : ℝ) ≤ Real.logb 2 M :=
      Real.logb_le_logb_of_le (by norm_num) hk_pos hkM
    have hlogk : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
    calc φ * edBetaPoly k * (k : ℝ) * Real.logb 2 (k : ℝ)
        ≤ φ * edBetaPoly N * (k : ℝ) * Real.logb 2 (k : ℝ) := by gcongr
      _ ≤ φ * edBetaPoly N * (k : ℝ) * Real.logb 2 M := by gcongr

theorem edPolyPot_two_way_drop {φ : ℝ} (hφ : 0 < φ) {n₁ n₂ N : ℕ} {c : ℝ}
    (hsum : n₁ + n₂ = N) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hc : c ≤ 24 * φ * min (n₁ : ℝ) (n₂ : ℝ)) :
    c + edPolyPot φ n₁ + edPolyPot φ n₂ ≤ edPolyPot φ N := by
  have hN2 : 2 ≤ N := by omega
  have hnot1 : ¬(N ≤ 1) := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_cast : (n₁ : ℝ) + (n₂ : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  have hβ24 : 24 ≤ edBetaPoly N := twentyfour_le_edBetaPoly N
  have hlog_half : Real.logb 2 ((N : ℝ) / 2) = Real.logb 2 (N : ℝ) - 1 := by
    rw [Real.logb_div hN_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
  rw [edPolyPot_eq φ N]
  simp only [hnot1, ↓reduceIte]
  rcases le_total n₁ n₂ with h12 | h21
  · have hn1_half : (n₁ : ℝ) ≤ (N : ℝ) / 2 := by
      have : (2 : ℝ) * (n₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * n₁ ≤ N by omega)
      linarith
    have hp1 : edPolyPot φ n₁ ≤ φ * edBetaPoly N * (n₁ : ℝ) * (Real.logb 2 (N : ℝ) - 1) := by
      rw [← hlog_half]; exact edPolyPot_le hφ (by omega) hn1_half (by linarith)
    have hp2 : edPolyPot φ n₂ ≤ φ * edBetaPoly N * (n₂ : ℝ) * Real.logb 2 (N : ℝ) :=
      edPolyPot_le hφ (by omega) (by exact_mod_cast (show n₂ ≤ N by omega)) (by linarith)
    have hc' : c ≤ 24 * φ * (n₁ : ℝ) := by
      rwa [min_eq_left (show (n₁ : ℝ) ≤ (n₂ : ℝ) by exact_mod_cast h12)] at hc
    have h24 : 24 * φ * (n₁ : ℝ) ≤ φ * edBetaPoly N * (n₁ : ℝ) := by
      have hpn : 0 < φ * (n₁ : ℝ) := mul_pos hφ (by positivity)
      nlinarith
    have hsum_log :
        φ * edBetaPoly N * (n₁ : ℝ) * (Real.logb 2 (N : ℝ) - 1) +
          φ * edBetaPoly N * (n₂ : ℝ) * Real.logb 2 (N : ℝ) =
        φ * edBetaPoly N * (N : ℝ) * Real.logb 2 (N : ℝ) - φ * edBetaPoly N * (n₁ : ℝ) := by
      rw [← hN_cast]; ring
    linarith
  · have hn2_half : (n₂ : ℝ) ≤ (N : ℝ) / 2 := by
      have : (2 : ℝ) * (n₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * n₂ ≤ N by omega)
      linarith
    have hp2 : edPolyPot φ n₂ ≤ φ * edBetaPoly N * (n₂ : ℝ) * (Real.logb 2 (N : ℝ) - 1) := by
      rw [← hlog_half]; exact edPolyPot_le hφ (by omega) hn2_half (by linarith)
    have hp1 : edPolyPot φ n₁ ≤ φ * edBetaPoly N * (n₁ : ℝ) * Real.logb 2 (N : ℝ) :=
      edPolyPot_le hφ (by omega) (by exact_mod_cast (show n₁ ≤ N by omega)) (by linarith)
    have hc' : c ≤ 24 * φ * (n₂ : ℝ) := by
      rwa [min_eq_right (show (n₂ : ℝ) ≤ (n₁ : ℝ) by exact_mod_cast h21)] at hc
    have h24 : 24 * φ * (n₂ : ℝ) ≤ φ * edBetaPoly N * (n₂ : ℝ) := by
      have hpn : 0 < φ * (n₂ : ℝ) := mul_pos hφ (by positivity)
      nlinarith
    have hsum_log :
        φ * edBetaPoly N * (n₁ : ℝ) * Real.logb 2 (N : ℝ) +
          φ * edBetaPoly N * (n₂ : ℝ) * (Real.logb 2 (N : ℝ) - 1) =
        φ * edBetaPoly N * (N : ℝ) * Real.logb 2 (N : ℝ) - φ * edBetaPoly N * (n₂ : ℝ) := by
      rw [← hN_cast]; ring
    linarith

/-- Crossing edges of `G` whose endpoints do not belong to a common part in `parts`. -/
noncomputable def cutEdgesOfParts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (parts : List (List ℕ)) : Finset (Sym2 (Fin n)) := by
  classical
  exact G.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => ¬∃ P ∈ parts, u.1 ∈ P ∧ v.1 ∈ P,
      fun _ _ => propext ⟨fun h ⟨P, hP, h1, h2⟩ => h ⟨P, hP, h2, h1⟩,
        fun h ⟨P, hP, h1, h2⟩ => h ⟨P, hP, h2, h1⟩⟩⟩ e

theorem mem_cutEdgesOfParts_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {parts : List (List ℕ)} {u v : Fin n} :
    s(u, v) ∈ cutEdgesOfParts G parts ↔ G.Adj u v ∧ ¬∃ P ∈ parts, u.1 ∈ P ∧ v.1 ∈ P := by
  classical
  simp [cutEdgesOfParts]

theorem cutEdgesOfParts_subset_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (parts : List (List ℕ)) : cutEdgesOfParts G parts ⊆ G.edgeFinset := by
  classical
  exact Finset.filter_subset _ _

theorem cutEdgesOfParts_of_mem_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {parts₁ parts₂ : List (List ℕ)} (h : ∀ P, P ∈ parts₁ ↔ P ∈ parts₂) :
    cutEdgesOfParts G parts₁ = cutEdgesOfParts G parts₂ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cutEdgesOfParts_iff, mem_cutEdgesOfParts_iff]
    refine and_congr_right fun _ => not_congr ?_
    exact ⟨fun ⟨P, hP, h12⟩ => ⟨P, (h P).mp hP, h12⟩, fun ⟨P, hP, h12⟩ => ⟨P, (h P).mpr hP, h12⟩⟩

end PotentialAndCuts

/-! ### Single-Step Specification of `edSplitCluster` -/

section SplitClusterSpec

theorem twoSplit_spec {n : ℕ} {W : List ℕ} (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n)
    (f : ℕ → Bool) :
    let W1 := ((List.range W.length).filter f).map fun i => W.getD i 0
    let W2 := ((List.range W.length).filter fun i => !f i).map fun i => W.getD i 0
    let Sfin : Finset (Fin W.length) := Finset.univ.filter fun i => f i.1 = true
    W1.Nodup ∧ W2.Nodup ∧
    (∀ v ∈ W1, v < n) ∧ (∀ v ∈ W2, v < n) ∧
    listToFinsetFin n W1 = Sfin.image (embedW hWlt) ∧
    listToFinsetFin n W2 = listToFinsetFin n W \ Sfin.image (embedW hWlt) ∧
    Disjoint (listToFinsetFin n W1) (listToFinsetFin n W2) ∧
    listToFinsetFin n W1 ∪ listToFinsetFin n W2 = listToFinsetFin n W := by
  intro W1 W2 Sfin
  have hnd_map : ∀ p : ℕ →
    Bool, (((List.range W.length).filter p).map fun i => W.getD i 0).Nodup := by
    intro p
    rw [List.nodup_map_iff_inj_on (List.nodup_range.filter _)]
    intro i hi j hj heq
    have hilt : i < W.length := List.mem_range.mp (List.mem_filter.mp hi).1
    have hjlt : j < W.length := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [List.getD_eq_getElem W 0 hilt, List.getD_eq_getElem W 0 hjlt] at heq
    exact (List.Nodup.getElem_inj_iff hWnd).mp heq
  have hlt_map : ∀ p : ℕ → Bool, ∀ v ∈ ((List.range W.length).filter p).map fun i => W.getD i 0,
      v < n := by
    intro p v hv
    rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
    have hilt : i < W.length := List.mem_range.mp (List.mem_filter.mp hi).1
    rw [List.getD_eq_getElem W 0 hilt]
    exact hWlt _ (List.getElem_mem hilt)
  have hW1_eq : listToFinsetFin n W1 = Sfin.image (embedW hWlt) := by
    have h1 := listToFinsetFin_map_embedW hWlt
      (S := (List.range W.length).filter f)
        (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1)
    rw [h1]
    congr 1
    ext i
    rw [mem_listToFinsetFin_iff]
    simp [Sfin, i.2]
  have hW2_eq : listToFinsetFin n W2 = listToFinsetFin n W \ Sfin.image (embedW hWlt) := by
    have h1 := listToFinsetFin_map_embedW hWlt
      (S := (List.range W.length).filter fun i => !f i)
      (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1)
    rw [h1]
    ext u
    simp only [Finset.mem_image, Finset.mem_sdiff, mem_listToFinsetFin_iff, List.mem_filter,
      List.mem_range, Bool.not_eq_true', Sfin, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨_, hfi⟩, rfl⟩
      refine ⟨by rw [embedW_val, List.getD_eq_getElem W 0 i.2]; exact List.getElem_mem i.2, ?_⟩
      rintro ⟨j, hfj, heq⟩
      have hij := embedW_injective hWnd hWlt heq
      subst hij
      rw [hfj] at hfi; cases hfi
    · rintro ⟨huW, hnot⟩
      obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp huW
      have hi_emb : embedW hWlt ⟨i, hi⟩ = u :=
        Fin.ext (by rw [embedW_val, List.getD_eq_getElem W 0 hi, hiEq])
      have hfi : f i = false := by
        rw [Bool.eq_false_iff]
        intro ht
        exact hnot ⟨⟨i, hi⟩, ht, hi_emb⟩
      exact ⟨⟨i, hi⟩, ⟨hi, hfi⟩, hi_emb⟩
  have hW1_sub : listToFinsetFin n W1 ⊆ listToFinsetFin n W := by
    rw [hW1_eq]
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact embedW_mem hWlt i
  refine ⟨hnd_map f, hnd_map _, hlt_map f, hlt_map _, hW1_eq, hW2_eq, ?_, ?_⟩
  · rw [hW1_eq, hW2_eq]; exact Finset.disjoint_sdiff
  · rw [hW1_eq, hW2_eq, Finset.union_sdiff_of_subset (hW1_eq ▸ hW1_sub)]

theorem edSplitCluster_none_spec {n : ℕ} {edges_all : List (ℕ × ℕ)} {A_idx : List ℕ}
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {W : List ℕ} (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n)
    (hnone : edSplitCluster edges_all A_idx p q W = none) :
    IsExpanderDecompOn (indexedGraph n edges_all) (listWeight n A_idx) ((p : ℝ) / (q : ℝ))
      (listToFinsetFin n W) ∅ := by
  let G := indexedGraph n edges_all
  let φ : ℝ := (p : ℝ) / (q : ℝ)
  have hφ : 0 < φ := by positivity
  rw [edSplitCluster_eq_ite] at hnone
  dsimp only at hnone
  by_cases hle1 : decide ((edSubgraphWeights A_idx W).sum ≤ 1) = true
  · have htot : totalNatWeight (restrictNat (listWeight n A_idx) (listToFinsetFin n W)) ≤ 1 := by
      rw [← edSubgraphWeights_sum_eq hWnd hWlt]
      exact of_decide_eq_true hle1
    exact isExpanderDecompOn_of_total_le_one G (listWeight n A_idx) hφ (listToFinsetFin n W) htot
  · simp only [hle1, Bool.false_eq_true, ↓reduceIte] at hnone
    have hWtot_gt1 : 1 < (edSubgraphWeights A_idx W).sum := by
      simp only [decide_eq_true_eq, not_le] at hle1; exact hle1
    set k := W.length
    set edges_W := edSubgraphEdges edges_all W
    set A_W := edSubgraphWeights A_idx W
    set u0 := ((List.range k).filter fun u => decide (0 < A_W.getD u 0)).headD 0
    set comp := reachComponent k edges_W u0
    by_cases hdis : ((List.range k).any fun v =>
        decide (0 < A_W.getD v 0) && !edListMem comp v) = true
    · simp only [hdis, ↓reduceIte] at hnone; cases hnone
    · simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hnone
      cases hmwu : mwuConcurrentFlow k edges_W A_W (2 * p) q with
      | some L =>
        rw [hmwu] at hnone
        dsimp only at hnone
        cases hhv : edHeavyVertex k (allPairsDist k edges_W L) A_W (2 * p) q L.sum <;>
          (rw [hhv] at hnone; cases hnone)
      | none =>
        have hvW : EdgesValid k edges_W := edSubgraphEdges_valid edges_all W
        have hAW_len : A_W.length = k := edSubgraphWeights_length A_idx W
        -- Since `hdis` is false, all positive-weight vertices in `W` are mutually reachable!
        have hex_pos : ∃ u : Fin k, 0 < A_W.getD u.1 0 := by
          by_contra hall
          push Not at hall
          have hsum0 : A_W.sum = 0 := by
            have h := totalWeight_listWeight (k := k) hAW_len
            rw [totalWeight_eq_sum] at h
            have hz : (∑ u : Fin k, natWeight (listWeight k A_W) u) = 0 :=
              Finset.sum_eq_zero fun u _ => by
                rw [natWeight_apply, listWeight_apply, Nat.eq_zero_of_le_zero (hall u)]; simp
            rw [hz] at h
            exact_mod_cast h.symm
          omega
        have hu0_mem : u0 ∈ (List.range k).filter fun u => decide (0 < A_W.getD u 0) := by
          rcases hex_pos with ⟨u1, hu1⟩
          have hne : ((List.range k).filter fun u => decide (0 < A_W.getD u 0)) ≠ [] :=
            List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr u1.2, decide_eq_true hu1⟩)
          cases hf : (List.range k).filter fun u => decide (0 < A_W.getD u 0) with
          | nil => exact absurd hf hne
          | cons a t => dsimp only [u0]; rw [hf]; exact List.mem_cons_self ..
        have hu0_lt : u0 < k := List.mem_range.mp (List.mem_filter.mp hu0_mem).1
        have hreach : ∀ u v : Fin k, 0 < A_W.getD u.1 0 → 0 < A_W.getD v.1 0 →
            (indexedGraph k edges_W).Reachable u v := by
          have hto_u0 : ∀ v : Fin k, 0 < A_W.getD v.1 0 →
              (indexedGraph k edges_W).Reachable ⟨u0, hu0_lt⟩ v := by
            intro v hv_pos
            have hmem_comp : v.1 ∈ comp := by
              by_contra hnot
              apply hdis
              rw [List.any_eq_true]
              exact ⟨v.1, List.mem_range.mpr v.2, by
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                  edListMem_false_iff]
                exact ⟨hv_pos, hnot⟩⟩
            exact (mem_reachComponent_iff hvW ⟨u0, hu0_lt⟩ v).mp hmem_comp
          intro u v hu hv
          exact (hto_u0 u hu).symm.trans (hto_u0 v hv)
        have hrout_mwu := mwuConcurrentFlow_none_spec hvW hAW_len (by omega : 0 < 2 * p) hq
          (by omega : 0 < A_W.sum) hreach hmwu
        have hρ_eq : (q : ℝ) / ((2 * p : ℕ) : ℝ) = 1 / (2 * φ) := by
          dsimp only [φ]
          have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
          have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
          push_cast; field_simp [hpR.ne', hqR.ne']
        rw [hρ_eq] at hrout_mwu
        exact isExpanderDecompOn_of_local_routable hWnd hWlt hφ hrout_mwu


end SplitClusterSpec

end Papers.arxiv_2602_15015
