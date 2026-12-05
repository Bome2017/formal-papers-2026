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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O_{h, d}(n log n)` Upper Bound for Expander Graphs (Section 4, Theorem 2)

This module formalizes Section 4 (`sec:expander`) and Theorem 2 (`thm:expanders` /
`thm:expanders-formal`) of Baligács, Bosek, Putra, Sokołowski, and Zych-Pawlewicz
(`arXiv:2608.22524`):

## Main definitions

- `edgeBoundary`: the cut `∂_G(W) = {{u, v} ∈ E(G) | u ∈ W, v ∉ W}`.
- `IsEdgeExpander`: `G` is an `h`-edge expander if `|∂_G(W)| ≥ h |W|` for every nonempty
  `W ⊆ V(G)` with `|W| ≤ |V(G)| / 2`.
- `HasRegularExpanderSpanningSubgraph`: bipartite graph `B` contains a `d`-regular
  `h`-edge-expanding spanning subgraph `B_hat`.

## Main results

- `regular_bipartite_hasPerfectMatching`: every `d`-regular bipartite graph (`d ≥ 1`) admits a
  perfect matching (via Hall's marriage theorem).
- `thm_expanders`: Theorem 2 (`thm:expanders` / `thm:expanders-formal`), showing that for any
  `h > 0` and `d ≥ 1`, there exists `C > 0` depending only on `h` and `d` such that on every
  instance on `n ≥ 2` servers and `n` clients containing a `d`-regular `h`-edge-expanding spanning
  subgraph, `SAP` incurs total recourse at most `C * n * log₂ n`.
- `thm_expanders_all_n`: variant holding for all `n ≥ 1` with bound `C * n * (log₂ n + 1)`.
- `hasRegularExpanderSpanningSubgraph_K22_witness`: explicit non-degenerate witness (`K_{2,2}`
  is a 2-regular 1-edge-expanding bipartite graph).
-/

public section

namespace Papers.arxiv_2608_22524

open Finset SimpleGraph

/-! ### Edge expansion and regular expander spanning subgraphs -/

/-- The edge boundary `∂_G(W) = {{u, v} ∈ E(G) | u ∈ W, v ∉ W}` of a vertex subset `W`. -/
def edgeBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (∃ u ∈ W, u ∈ e) ∧ (∃ v ∉ W, v ∈ e)

/-- Taking the complement of `W` preserves the edge boundary `∂_G(Wᶜ) = ∂_G(W)`. -/
theorem edgeBoundary_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    edgeBoundary G Wᶜ = edgeBoundary G W := by
  ext e
  simp only [edgeBoundary, mem_filter, mem_compl]
  tauto

/-- A finite simple graph `G` is an `h`-edge expander if `|∂_G(W)| ≥ h * |W|` for every nonempty
vertex subset `W` of size at most `|V(G)| / 2`. -/
def IsEdgeExpander {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : Prop :=
  ∀ W : Finset V, 1 ≤ W.card → 2 * W.card ≤ Fintype.card V →
    h * (W.card : ℝ) ≤ ((edgeBoundary G W).card : ℝ)

/-- Introduction lemma for `IsEdgeExpander`. -/
theorem IsEdgeExpander.mk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℝ}
    (H : ∀ W : Finset V, 1 ≤ W.card → 2 * W.card ≤ Fintype.card V →
      h * (W.card : ℝ) ≤ ((edgeBoundary G W).card : ℝ)) :
    IsEdgeExpander G h :=
  H

/-- Elimination lemma for `IsEdgeExpander`. -/
theorem IsEdgeExpander.bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℝ} (hexp : IsEdgeExpander G h)
    {W : Finset V} (h1 : 1 ≤ W.card) (h2 : 2 * W.card ≤ Fintype.card V) :
    h * (W.card : ℝ) ≤ ((edgeBoundary G W).card : ℝ) :=
  hexp W h1 h2

/-- A bipartite graph `B` contains a `d`-regular `h`-edge-expanding spanning subgraph if there is
a spanning subgraph `B_hat` on the same vertex set `S ⊕ C` whose simple graph is `d`-regular and
an `h`-edge expander. -/
def HasRegularExpanderSpanningSubgraph {S C : Type*}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (B : BipartiteGraph S C) (d : ℕ) (h : ℝ) : Prop :=
  ∃ B_hat : BipartiteGraph S C,
    (∀ s c, B_hat.adj s c → B.adj s c) ∧
    have := Classical.decRel B_hat.toSimpleGraph.Adj
    B_hat.toSimpleGraph.IsRegularOfDegree d ∧
    IsEdgeExpander B_hat.toSimpleGraph h

/-! ### Degree counting, perfect matchings, and cut identities for regular bipartite graphs -/

private theorem card_neighbors_of_regular_server {S C : Type*}
    [Fintype S] [Fintype C]
    (B : BipartiteGraph S C) [DecidableRel B.adj] [DecidableRel B.toSimpleGraph.Adj] {d : ℕ}
    (hreg : B.toSimpleGraph.IsRegularOfDegree d) (s : S) :
    (Finset.univ.filter fun c : C ↦ B.adj s c).card = d := by
  classical
  have hdeg : B.toSimpleGraph.degree (Sum.inl s) = d := hreg (Sum.inl s)
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have himg : (Finset.univ.filter fun c : C ↦ B.adj s c).image Sum.inr =
      B.toSimpleGraph.neighborFinset (Sum.inl s) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, mem_image]
    cases x with
    | inl s' => simp
    | inr c =>
      simp only [mem_filter, mem_univ, true_and, Sum.inr.injEq, exists_eq_right,
        BipartiteGraph.toSimpleGraph_adj_inl_inr]
  rw [← himg, Finset.card_image_of_injective _ Sum.inr_injective] at hdeg
  exact hdeg

private theorem card_neighbors_of_regular_client {S C : Type*}
    [Fintype S] [Fintype C]
    (B : BipartiteGraph S C) [DecidableRel B.adj] [DecidableRel B.toSimpleGraph.Adj] {d : ℕ}
    (hreg : B.toSimpleGraph.IsRegularOfDegree d) (c : C) :
    (Finset.univ.filter fun s : S ↦ B.adj s c).card = d := by
  classical
  have hdeg : B.toSimpleGraph.degree (Sum.inr c) = d := hreg (Sum.inr c)
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have himg : (Finset.univ.filter fun s : S ↦ B.adj s c).image Sum.inl =
      B.toSimpleGraph.neighborFinset (Sum.inr c) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, mem_image]
    cases x with
    | inl s =>
      simp only [mem_filter, mem_univ, true_and, Sum.inl.injEq, exists_eq_right,
        BipartiteGraph.toSimpleGraph_adj_inr_inl]
    | inr c' => simp
  rw [← himg, Finset.card_image_of_injective _ Sum.inl_injective] at hdeg
  exact hdeg

/-- Every `d`-regular bipartite graph (`d ≥ 1`) has `|S| = |C|` and admits a perfect matching. -/
theorem regular_bipartite_hasPerfectMatching {S C : Type*}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (B : BipartiteGraph S C) [DecidableRel B.toSimpleGraph.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : B.toSimpleGraph.IsRegularOfDegree d) :
    Fintype.card S = Fintype.card C ∧ ∃ P : Finset (S × C), IsPerfectMatching B P := by
  classical
  let E_all : Finset (S × C) := Finset.univ.filter fun p : S × C ↦ B.adj p.1 p.2
  have hcount_S : E_all.card = d * Fintype.card S := by
    have hbij : E_all = Finset.univ.biUnion fun s : S ↦
        (Finset.univ.filter fun c : C ↦ B.adj s c).image (fun c ↦ (s, c)) := by
      ext ⟨s, c⟩
      simp [E_all]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset S) : Set S)
        (fun s : S ↦ (Finset.univ.filter fun c : C ↦ B.adj s c).image (fun c ↦ (s, c))) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      rcases mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨c₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    rw [hbij, Finset.card_biUnion hdisj]
    calc
      ∑ s : S, ((Finset.univ.filter fun c : C ↦ B.adj s c).image (fun c ↦ (s, c))).card
          = ∑ s : S, (Finset.univ.filter fun c : C ↦ B.adj s c).card :=
            Finset.sum_congr rfl fun s _ ↦
              Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
      _ = ∑ _s : S, d := Finset.sum_congr rfl fun s _ ↦ card_neighbors_of_regular_server B hreg s
      _ = d * Fintype.card S := by simp [mul_comm]
  have hcount_C : E_all.card = d * Fintype.card C := by
    have hbij : E_all = Finset.univ.biUnion fun c : C ↦
        (Finset.univ.filter fun s : S ↦ B.adj s c).image (fun s ↦ (s, c)) := by
      ext ⟨s, c⟩
      simp [E_all]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset C) : Set C)
        (fun c : C ↦ (Finset.univ.filter fun s : S ↦ B.adj s c).image (fun s ↦ (s, c))) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      rcases mem_image.mp h1 with ⟨s₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨s₂, _, heq⟩
      exact hne (congrArg Prod.snd heq).symm
    rw [hbij, Finset.card_biUnion hdisj]
    calc
      ∑ c : C, ((Finset.univ.filter fun s : S ↦ B.adj s c).image (fun s ↦ (s, c))).card
          = ∑ c : C, (Finset.univ.filter fun s : S ↦ B.adj s c).card :=
            Finset.sum_congr rfl fun c _ ↦
              Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
      _ = ∑ _c : C, d := Finset.sum_congr rfl fun c _ ↦ card_neighbors_of_regular_client B hreg c
      _ = d * Fintype.card C := by simp [mul_comm]
  have hcard_eq : Fintype.card S = Fintype.card C :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (hcount_S.symm.trans hcount_C)
  -- Verify Hall's condition for `r c s := B.adj s c`.
  have hHall : ∀ A : Finset C,
      A.card ≤ (Finset.univ.filter fun s : S ↦ ∃ c ∈ A, B.adj s c).card := by
    intro A
    let N_A : Finset S := Finset.univ.filter fun s : S ↦ ∃ c ∈ A, B.adj s c
    let E_A : Finset (S × C) := Finset.univ.filter fun p : S × C ↦ p.2 ∈ A ∧ B.adj p.1 p.2
    have hEA_left : E_A.card = d * A.card := by
      have hbij : E_A = A.biUnion fun c : C ↦
          (Finset.univ.filter fun s : S ↦ B.adj s c).image (fun s ↦ (s, c)) := by
        ext ⟨s, c⟩
        simp [E_A]
      have hdisj : Set.PairwiseDisjoint (A : Set C)
          (fun c : C ↦ (Finset.univ.filter fun s : S ↦ B.adj s c).image (fun s ↦ (s, c))) := by
        intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        rcases mem_image.mp h1 with ⟨s₁, _, rfl⟩
        rcases mem_image.mp h2 with ⟨s₂, _, heq⟩
        exact hne (congrArg Prod.snd heq).symm
      rw [hbij, Finset.card_biUnion hdisj]
      calc
        ∑ c ∈ A, ((Finset.univ.filter fun s : S ↦ B.adj s c).image (fun s ↦ (s, c))).card
            = ∑ c ∈ A, (Finset.univ.filter fun s : S ↦ B.adj s c).card :=
              Finset.sum_congr rfl fun c _ ↦
                Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
        _ = ∑ _c ∈ A, d := Finset.sum_congr rfl fun c _ ↦ card_neighbors_of_regular_client B hreg c
        _ = d * A.card := by simp [mul_comm]
    have hEA_right : E_A.card ≤ d * N_A.card := by
      have hsub : E_A ⊆ N_A.biUnion fun s : S ↦
          (Finset.univ.filter fun c : C ↦ B.adj s c).image (fun c ↦ (s, c)) := by
        intro ⟨s, c⟩ hp
        rcases mem_filter.mp hp with ⟨_, hcA, hadj⟩
        refine mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, ⟨c, hcA, hadj⟩⟩, ?_⟩
        exact mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hadj⟩, rfl⟩
      calc
        E_A.card
            ≤ (N_A.biUnion fun s : S ↦
                (Finset.univ.filter fun c : C ↦ B.adj s c).image (fun c ↦ (s, c))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ s ∈ N_A, ((Finset.univ.filter fun c : C ↦ B.adj s c).image (fun c ↦ (s, c))).card :=
              Finset.card_biUnion_le
        _ = ∑ s ∈ N_A, (Finset.univ.filter fun c : C ↦ B.adj s c).card :=
              Finset.sum_congr rfl fun s _ ↦
                Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
        _ = ∑ _s ∈ N_A, d :=
              Finset.sum_congr rfl fun s _ ↦ card_neighbors_of_regular_server B hreg s
        _ = d * N_A.card := by simp [mul_comm]
    have hmul : d * A.card ≤ d * N_A.card := hEA_left ▸ hEA_right
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hHall' : ∀ A : Finset C,
      A.card ≤ (A.biUnion fun c : C ↦ Finset.univ.filter fun s : S ↦ B.adj s c).card := by
    intro A
    have heq : (A.biUnion fun c : C ↦ Finset.univ.filter fun s : S ↦ B.adj s c) =
        Finset.univ.filter (fun s : S ↦ ∃ c ∈ A, B.adj s c) := by
      ext s; simp
    rw [heq]
    exact hHall A
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun c : C ↦ Finset.univ.filter fun s : S ↦ B.adj s c)).mp hHall'
  have hf_adj : ∀ c : C, B.adj (f c) c := fun c ↦ (mem_filter.mp (hf_mem c)).2
  let P : Finset (S × C) := Finset.univ.image fun c : C ↦ (f c, c)
  have hP_match : IsMatching B P := by
    refine IsMatching.mk (fun e he ↦ ?_) (fun e₁ h₁ e₂ h₂ hfst ↦ ?_) (fun e₁ h₁ e₂ h₂ hsnd ↦ ?_)
    · rcases mem_image.mp he with ⟨c, _, rfl⟩; exact hf_adj c
    · rcases mem_image.mp h₁ with ⟨c₁, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨c₂, _, rfl⟩
      exact hf_inj hfst
    · rcases mem_image.mp h₁ with ⟨c₁, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨c₂, _, rfl⟩
      exact congrArg f hsnd
  have hP_clients : matchedClients P = Finset.univ := by
    ext c
    simp only [mem_matchedClients, mem_univ, iff_true]
    exact ⟨f c, mem_image.mpr ⟨c, mem_univ c, rfl⟩⟩
  have hP_servers : matchedServers P = Finset.univ := by
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq.symm⟩
    ext s
    simp only [mem_matchedServers, mem_univ, iff_true]
    obtain ⟨c, rfl⟩ := hbij.2 s
    exact ⟨c, mem_image.mpr ⟨c, mem_univ c, rfl⟩⟩
  exact ⟨hcard_eq, P, IsPerfectMatching.mk hP_match hP_servers hP_clients⟩

/-- Cut identity in a `d`-regular bipartite graph `B_hat`: if every `B_hat`-neighbor of `C_set`
belongs to `S_set`, then `d * |C_set| + |∂_{B_hat}(S_set ∪ C_set)| = d * |S_set|`. -/
private theorem cut_card_of_closed_neighborhood {S C : Type*}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (B_hat : BipartiteGraph S C) [DecidableRel B_hat.toSimpleGraph.Adj] {d : ℕ}
    (hreg : B_hat.toSimpleGraph.IsRegularOfDegree d)
    (C_set : Finset C) (S_set : Finset S)
    (hclosed : ∀ c ∈ C_set, ∀ s : S, B_hat.adj s c → s ∈ S_set) :
    d * C_set.card +
        (edgeBoundary B_hat.toSimpleGraph (S_set.image Sum.inl ∪ C_set.image Sum.inr)).card =
      d * S_set.card := by
  classical
  let W : Finset (S ⊕ C) := S_set.image Sum.inl ∪ C_set.image Sum.inr
  let E_in : Finset (S × C) := (S_set ×ˢ C_set).filter fun p ↦ B_hat.adj p.1 p.2
  let E_cut : Finset (S × C) := (S_set ×ˢ C_setᶜ).filter fun p ↦ B_hat.adj p.1 p.2
  -- Bijection between `E_cut` and `edgeBoundary B_hat.toSimpleGraph W`.
  let emb : S × C → Sym2 (S ⊕ C) := fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
  have hemb_inj : Function.Injective emb := by
    intro ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · simp at h1
  have hcut_eq : E_cut.image emb = edgeBoundary B_hat.toSimpleGraph W := by
    ext e
    simp only [mem_image, edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨⟨s, c⟩, hp, heq⟩
        rcases mem_filter.mp hp with ⟨hprod, hadj⟩
        rcases mem_product.mp hprod with ⟨hs, hc⟩
        rw [mem_compl] at hc
        change s(Sum.inl s, Sum.inr c) = s(x, y) at heq
        rw [← heq]
        refine ⟨by simpa using hadj, ⟨Sum.inl s, ?_, Sym2.mem_mk_left _ _⟩,
          ⟨Sum.inr c, ?_, Sym2.mem_mk_right _ _⟩⟩
        · exact mem_union.mpr (Or.inl (mem_image_of_mem _ hs))
        · intro hmem
          rcases mem_union.mp hmem with h1 | h2
          · rcases mem_image.mp h1 with ⟨_, _, h⟩; simp at h
          · rcases mem_image.mp h2 with ⟨c', hc', h⟩
            exact hc (Sum.inr.inj h ▸ hc')
      · rintro ⟨hadj, ⟨u, huW, hux⟩, ⟨v, hvW, hvx⟩⟩
        cases x with
        | inl s =>
          cases y with
          | inl s' => simp at hadj
          | inr c =>
            have hB : B_hat.adj s c := by simpa using hadj
            have hs_or_c : s ∈ S_set ∨ c ∈ C_set := by
              rw [Sym2.mem_iff] at hux
              rcases hux with rfl | rfl
              · rcases mem_union.mp huW with h1 | h2
                · rcases mem_image.mp h1 with ⟨s', hs', h⟩
                  exact Or.inl (Sum.inl.inj h ▸ hs')
                · rcases mem_image.mp h2 with ⟨_, _, h⟩; simp at h
              · rcases mem_union.mp huW with h1 | h2
                · rcases mem_image.mp h1 with ⟨_, _, h⟩; simp at h
                · rcases mem_image.mp h2 with ⟨c', hc', h⟩
                  exact Or.inr (Sum.inr.inj h ▸ hc')
            have hnot_both : s ∉ S_set ∨ c ∉ C_set := by
              rw [Sym2.mem_iff] at hvx
              rcases hvx with rfl | rfl
              · exact Or.inl fun hs ↦ hvW (mem_union.mpr (Or.inl (mem_image_of_mem _ hs)))
              · exact Or.inr fun hc ↦ hvW (mem_union.mpr (Or.inr (mem_image_of_mem _ hc)))
            have hc_not : c ∉ C_set := by
              intro hc
              have hs := hclosed c hc s hB
              rcases hnot_both with h | h
              · exact h hs
              · exact h hc
            have hs_in : s ∈ S_set := hs_or_c.resolve_right hc_not
            exact ⟨(s, c), mem_filter.mpr ⟨mem_product.mpr ⟨hs_in, mem_compl.mpr hc_not⟩, hB⟩,
              rfl⟩
        | inr c =>
          cases y with
          | inr c' => simp at hadj
          | inl s =>
            have hB : B_hat.adj s c := by simpa using hadj
            have hs_or_c : s ∈ S_set ∨ c ∈ C_set := by
              rw [Sym2.mem_iff] at hux
              rcases hux with rfl | rfl
              · rcases mem_union.mp huW with h1 | h2
                · rcases mem_image.mp h1 with ⟨_, _, h⟩; simp at h
                · rcases mem_image.mp h2 with ⟨c', hc', h⟩
                  exact Or.inr (Sum.inr.inj h ▸ hc')
              · rcases mem_union.mp huW with h1 | h2
                · rcases mem_image.mp h1 with ⟨s', hs', h⟩
                  exact Or.inl (Sum.inl.inj h ▸ hs')
                · rcases mem_image.mp h2 with ⟨_, _, h⟩; simp at h
            have hnot_both : s ∉ S_set ∨ c ∉ C_set := by
              rw [Sym2.mem_iff] at hvx
              rcases hvx with rfl | rfl
              · exact Or.inr fun hc ↦ hvW (mem_union.mpr (Or.inr (mem_image_of_mem _ hc)))
              · exact Or.inl fun hs ↦ hvW (mem_union.mpr (Or.inl (mem_image_of_mem _ hs)))
            have hc_not : c ∉ C_set := by
              intro hc
              have hs := hclosed c hc s hB
              rcases hnot_both with h | h
              · exact h hs
              · exact h hc
            have hs_in : s ∈ S_set := hs_or_c.resolve_right hc_not
            exact ⟨(s, c), mem_filter.mpr ⟨mem_product.mpr ⟨hs_in, mem_compl.mpr hc_not⟩, hB⟩,
              Sym2.eq_swap⟩
  -- Count `E_in.card = d * C_set.card` and `E_in.card + E_cut.card = d * S_set.card`.
  have hEin_card : E_in.card = d * C_set.card := by
    have hbij : E_in = C_set.biUnion fun c : C ↦
        (Finset.univ.filter fun s : S ↦ B_hat.adj s c).image (fun s ↦ (s, c)) := by
      ext ⟨s, c⟩
      simp only [E_in, mem_filter, mem_product, mem_biUnion, mem_image, mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, hc⟩, hadj⟩; exact ⟨c, hc, s, hadj, rfl, rfl⟩
      · rintro ⟨c₁, hc, s₁, hadj, h1, h2⟩
        subst h1; subst h2
        exact ⟨⟨hclosed c₁ hc s₁ hadj, hc⟩, hadj⟩
    have hdisj : Set.PairwiseDisjoint (C_set : Set C)
        (fun c : C ↦ (Finset.univ.filter fun s : S ↦ B_hat.adj s c).image (fun s ↦ (s, c))) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.snd heq).symm
    rw [hbij, Finset.card_biUnion hdisj]
    calc
      ∑ c ∈ C_set, ((Finset.univ.filter fun s : S ↦ B_hat.adj s c).image (fun s ↦ (s, c))).card
          = ∑ c ∈ C_set, (Finset.univ.filter fun s : S ↦ B_hat.adj s c).card :=
            Finset.sum_congr rfl fun c _ ↦
              Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
      _ = ∑ _c ∈ C_set, d :=
            Finset.sum_congr rfl fun c _ ↦ card_neighbors_of_regular_client B_hat hreg c
      _ = d * C_set.card := by simp [mul_comm]
  have hEtotal_card : E_in.card + E_cut.card = d * S_set.card := by
    have hdisj : Disjoint E_in E_cut := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hc1 : p.2 ∈ C_set := (mem_product.mp (mem_filter.mp h1).1).2
      have hc2 : p.2 ∈ C_setᶜ := (mem_product.mp (mem_filter.mp h2).1).2
      exact (mem_compl.mp hc2) hc1
    have hunion : E_in ∪ E_cut = S_set.biUnion fun s : S ↦
        (Finset.univ.filter fun c : C ↦ B_hat.adj s c).image (fun c ↦ (s, c)) := by
      ext ⟨s, c⟩
      simp only [E_in, E_cut, mem_union, mem_filter, mem_product, mem_compl, mem_biUnion,
        mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨hs, _⟩, hadj⟩ | ⟨⟨hs, _⟩, hadj⟩) <;> exact ⟨s, hs, c, hadj, rfl, rfl⟩
      · rintro ⟨s₁, hs, c₁, hadj, h1, h2⟩
        subst h1; subst h2
        by_cases hc : c₁ ∈ C_set
        · left; exact ⟨⟨hs, hc⟩, hadj⟩
        · right; exact ⟨⟨hs, hc⟩, hadj⟩
    have hdisjS : Set.PairwiseDisjoint (S_set : Set S)
        (fun s : S ↦ (Finset.univ.filter fun c : C ↦ B_hat.adj s c).image (fun c ↦ (s, c))) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_biUnion hdisjS]
    calc
      ∑ s ∈ S_set, ((Finset.univ.filter fun c : C ↦ B_hat.adj s c).image (fun c ↦ (s, c))).card
          = ∑ s ∈ S_set, (Finset.univ.filter fun c : C ↦ B_hat.adj s c).card :=
            Finset.sum_congr rfl fun s _ ↦
              Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
      _ = ∑ _s ∈ S_set, d :=
            Finset.sum_congr rfl fun s _ ↦ card_neighbors_of_regular_server B_hat hreg s
      _ = d * S_set.card := by simp [mul_comm]
  rw [← hcut_eq, Finset.card_image_of_injective _ hemb_inj, ← hEin_card]
  exact hEtotal_card

/-! ### Alternating reachability layers and short augmenting paths -/

/-- Recursive client reachability layers `C_i` starting from an unmatched client `c'`. -/
private def clientLayer {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C]
    (B' : BipartiteGraph S C) [DecidableRel B'.adj] (M : Finset (S × C)) (c' : C) : ℕ → Finset C
  | 0 => {c'}
  | i + 1 =>
      let Si := Finset.univ.filter fun s : S ↦ ∃ c ∈ clientLayer B' M c' i, B'.adj s c
      insert c' (Finset.univ.filter fun c : C ↦ ∃ s ∈ Si, (s, c) ∈ M)

/-- Server reachability layer `S_i = N_{B'}(C_i)`. -/
private def serverLayer {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C]
    (B' : BipartiteGraph S C) [DecidableRel B'.adj] (M : Finset (S × C)) (c' : C) (i : ℕ) :
    Finset S :=
  Finset.univ.filter fun s : S ↦ ∃ c ∈ clientLayer B' M c' i, B'.adj s c

private theorem clientLayer_mono {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C]
    (B' : BipartiteGraph S C) [DecidableRel B'.adj] (M : Finset (S × C)) (c' : C) :
    ∀ i : ℕ, clientLayer B' M c' i ⊆ clientLayer B' M c' (i + 1)
  | 0 => by
    intro c hc
    rw [clientLayer, mem_singleton] at hc
    subst hc
    exact mem_insert_self _ _
  | i + 1 => by
    have ih := clientLayer_mono B' M c' i
    intro c hc
    rw [clientLayer, mem_insert] at hc ⊢
    rcases hc with rfl | hc'
    · exact Or.inl rfl
    · right
      rw [mem_filter] at hc' ⊢
      rcases hc'.2 with ⟨s, hs, hsc⟩
      rw [mem_filter] at hs
      rcases hs.2 with ⟨c₁, hc₁, hadj⟩
      exact ⟨mem_univ c, s, mem_filter.mpr ⟨mem_univ s, c₁, ih hc₁, hadj⟩, hsc⟩

private theorem serverLayer_mono {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C]
    (B' : BipartiteGraph S C) [DecidableRel B'.adj] (M : Finset (S × C)) (c' : C) (i : ℕ) :
    serverLayer B' M c' i ⊆ serverLayer B' M c' (i + 1) := by
  intro s hs
  rw [serverLayer, mem_filter] at hs ⊢
  rcases hs.2 with ⟨c, hc, hadj⟩
  exact ⟨mem_univ s, c, clientLayer_mono B' M c' i hc, hadj⟩

private theorem card_clientLayer_succ {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C]
    {B' : BipartiteGraph S C} [DecidableRel B'.adj] {M : Finset (S × C)} {c' : C}
    (hM : IsMatching B' M) (hc'_unm : c' ∉ matchedClients M) {i : ℕ}
    (hcov : serverLayer B' M c' i ⊆ matchedServers M) :
    (clientLayer B' M c' (i + 1)).card = (serverLayer B' M c' i).card + 1 := by
  classical
  let Si := serverLayer B' M c' i
  let matched : Finset C := Finset.univ.filter fun c : C ↦ ∃ s ∈ Si, (s, c) ∈ M
  have hnot_mem : c' ∉ matched := by
    intro h
    rcases (mem_filter.mp h).2 with ⟨s, _, hsc⟩
    exact hc'_unm (mem_matchedClients.mpr ⟨s, hsc⟩)
  have heq_layer : clientLayer B' M c' (i + 1) = insert c' matched := by
    ext c
    simp [clientLayer, matched, Si, serverLayer]
  rw [heq_layer, Finset.card_insert_of_notMem hnot_mem]
  -- Bijection between `Si` and `matched` induced by `M`.
  have hex_c : ∀ s ∈ Si, ∃ c : C, (s, c) ∈ M := fun s hs ↦
    mem_matchedServers.mp (hcov hs)
  let partner : S → C := fun s ↦ if hs : s ∈ Si then (hex_c s hs).choose else c'
  have himg : Si.image partner = matched := by
    ext c
    simp only [mem_image, matched, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      simp only [partner, hs, ↓reduceDIte]
      exact (hex_c s hs).choose_spec
    · rintro ⟨s, hs, hsc⟩
      refine ⟨s, hs, ?_⟩
      simp only [partner, hs, ↓reduceDIte]
      exact hM.eq_right (hex_c s hs).choose_spec hsc
  have hinj : Set.InjOn partner Si := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs₁' : s₁ ∈ Si := hs₁
    have hs₂' : s₂ ∈ Si := hs₂
    simp only [partner, hs₁', hs₂', ↓reduceDIte] at heq
    exact hM.eq_left (hex_c s₁ hs₁').choose_spec (heq ▸ (hex_c s₂ hs₂').choose_spec)
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- Prefix of a valid alternating edge list stays a valid alternating edge list. -/
private theorem isChain_take {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} (n : ℕ), l.IsChain R → (l.take n).IsChain R
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | [_], _ + 1, _ => by simp
  | a :: b :: t, 1, _ => by simp
  | a :: b :: t, n + 2, h => by
    rw [List.isChain_cons_cons] at h
    simpa [List.isChain_cons_cons] using And.intro h.1 (isChain_take (n + 1) h.2)

/-- Extract simple alternating paths from the recursive layers `clientLayer` and `serverLayer`. -/
private theorem layer_path_extraction {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C]
    {B' : BipartiteGraph S C} [DecidableRel B'.adj] {M : Finset (S × C)} {c' : C}
    (hc'_unm : c' ∉ matchedClients M) :
    ∀ i : ℕ,
      (∀ c ∈ clientLayer B' M c' i,
        c = c' ∨ ∃ (p : List (S × C)) (hne : p ≠ []),
          p.length ≤ i ∧ (p.head hne).2 = c' ∧
          (∀ e ∈ p, B'.adj e.1 e.2) ∧
          p.IsChain (fun a b ↦ (a.1, b.2) ∈ M) ∧
          (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
          ((p.getLast hne).1, c) ∈ M ∧ c ∉ p.map Prod.snd) ∧
      (∀ s ∈ serverLayer B' M c' i,
        ∃ (p : List (S × C)) (hne : p ≠ []),
          p.length ≤ i + 1 ∧ (p.head hne).2 = c' ∧
          (∀ e ∈ p, B'.adj e.1 e.2) ∧
          p.IsChain (fun a b ↦ (a.1, b.2) ∈ M) ∧
          (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
          (p.getLast hne).1 = s) := by
  have hstep_S : ∀ (i : ℕ),
      (∀ c ∈ clientLayer B' M c' i,
        c = c' ∨ ∃ (p : List (S × C)) (hne : p ≠ []),
          p.length ≤ i ∧ (p.head hne).2 = c' ∧
          (∀ e ∈ p, B'.adj e.1 e.2) ∧
          p.IsChain (fun a b ↦ (a.1, b.2) ∈ M) ∧
          (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
          ((p.getLast hne).1, c) ∈ M ∧ c ∉ p.map Prod.snd) →
      ∀ s ∈ serverLayer B' M c' i,
        ∃ (p : List (S × C)) (hne : p ≠ []),
          p.length ≤ i + 1 ∧ (p.head hne).2 = c' ∧
          (∀ e ∈ p, B'.adj e.1 e.2) ∧
          p.IsChain (fun a b ↦ (a.1, b.2) ∈ M) ∧
          (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
          (p.getLast hne).1 = s := by
    intro i hCi s hs
    classical
    rcases (mem_filter.mp hs).2 with ⟨c, hc, hadj⟩
    rcases hCi c hc with hcc' | ⟨p₀, hne₀, hlen₀, hhead₀, hadj₀, hch₀, hndS₀, hndC₀, hlastM, hcnot⟩
    · rw [hcc'] at hadj
      refine ⟨[(s, c')], List.cons_ne_nil _ _, by simp, rfl,
        fun e he ↦ by rw [List.mem_singleton.mp he]; exact hadj, by simp, by simp, by simp, rfl⟩
    · by_cases hs_in : s ∈ p₀.map Prod.fst
      · -- Truncate `p₀` at the occurrence of `s`.
        rw [List.mem_iff_getElem] at hs_in
        rcases hs_in with ⟨j, hj, hjeq⟩
        have hj_lt : j < p₀.length := by simpa using hj
        let p := p₀.take (j + 1)
        have hplen : p.length = j + 1 := by simp [p, Nat.min_eq_left (Nat.succ_le_of_lt hj_lt)]
        have hne : p ≠ [] := fun h ↦ by simp [h] at hplen
        have hhead : (p.head hne).2 = c' := by
          rw [← List.getElem_zero (by omega : 0 < p.length), List.getElem_take,
            List.getElem_zero (List.length_pos_iff.mpr hne₀)]
          exact hhead₀
        have hlast : (p.getLast hne).1 = s := by
          rw [List.getLast_eq_getElem]
          have hidx : p.length - 1 = j := by omega
          simp only [hidx, p, List.getElem_take]
          simpa using hjeq
        have hndS : (p.map Prod.fst).Nodup :=
          hndS₀.sublist ((List.take_sublist _ _).map Prod.fst)
        have hndC : (p.map Prod.snd).Nodup :=
          hndC₀.sublist ((List.take_sublist _ _).map Prod.snd)
        refine ⟨p, hne, by omega, hhead,
          fun e he ↦ hadj₀ e (List.mem_of_mem_take he),
          isChain_take (j + 1) hch₀, hndS, hndC, hlast⟩
      · -- Append `(s, c)` to `p₀`.
        let p := p₀ ++ [(s, c)]
        have hne : p ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hhead : (p.head hne).2 = c' := by
          rw [List.head_append_of_ne_nil hne₀]; exact hhead₀
        have hch : p.IsChain (fun a b ↦ (a.1, b.2) ∈ M) := by
          rw [List.isChain_append]
          refine ⟨hch₀, by simp, fun x hx y hy ↦ ?_⟩
          rw [List.getLast?_eq_some_getLast hne₀, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx; subst hy
          exact hlastM
        have hndS : (p.map Prod.fst).Nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hndS₀, List.nodup_singleton s, fun x hx y hy hxy ↦ ?_⟩
          have hy' : y = s := List.mem_singleton.mp hy
          subst hy'; subst hxy
          exact hs_in hx
        have hndC : (p.map Prod.snd).Nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hndC₀, List.nodup_singleton c, fun x hx y hy hxy ↦ ?_⟩
          have hy' : y = c := List.mem_singleton.mp hy
          subst hy'; subst hxy
          exact hcnot hx
        refine ⟨p, hne, by simp [p]; omega, hhead, fun e he ↦ ?_, hch, hndS, hndC,
          by simp [p]⟩
        rcases List.mem_append.mp he with h1 | h2
        · exact hadj₀ e h1
        · rw [List.mem_singleton.mp h2]; exact hadj
  intro i
  induction i with
  | zero =>
    have hC0 : ∀ c ∈ clientLayer B' M c' 0,
        c = c' ∨ ∃ (p : List (S × C)) (hne : p ≠ []),
          p.length ≤ 0 ∧ (p.head hne).2 = c' ∧
          (∀ e ∈ p, B'.adj e.1 e.2) ∧
          p.IsChain (fun a b ↦ (a.1, b.2) ∈ M) ∧
          (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
          ((p.getLast hne).1, c) ∈ M ∧ c ∉ p.map Prod.snd := by
      intro c hc
      left; exact mem_singleton.mp hc
    exact ⟨hC0, hstep_S 0 hC0⟩
  | succ k ih =>
    have hCk1 : ∀ c ∈ clientLayer B' M c' (k + 1),
        c = c' ∨ ∃ (p : List (S × C)) (hne : p ≠ []),
          p.length ≤ k + 1 ∧ (p.head hne).2 = c' ∧
          (∀ e ∈ p, B'.adj e.1 e.2) ∧
          p.IsChain (fun a b ↦ (a.1, b.2) ∈ M) ∧
          (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
          ((p.getLast hne).1, c) ∈ M ∧ c ∉ p.map Prod.snd := by
      intro c hc
      rw [clientLayer, mem_insert] at hc
      rcases hc with rfl | hc'
      · exact Or.inl rfl
      · right
        rcases (mem_filter.mp hc').2 with ⟨s, hs, hsc⟩
        have hs' : s ∈ serverLayer B' M c' k := hs
        obtain ⟨p₀, hne₀, hlen₀, hhead₀, hadj₀, hch₀, hndS₀, hndC₀, hlast₀⟩ := ih.2 s hs'
        by_cases hc_in : c ∈ p₀.map Prod.snd
        · -- `c` already occurs in `p₀` at some index `j ≥ 1`; truncate `p₀` to `p₀.take j`.
          rw [List.mem_iff_getElem] at hc_in
          rcases hc_in with ⟨j, hj, hjeq⟩
          have hj_lt : j < p₀.length := by simpa using hj
          have hjeq' : (p₀[j]'hj_lt).2 = c := by simpa using hjeq
          have hj_pos : 0 < j := by
            by_contra hj0
            have h0 : j = 0 := by omega
            subst h0
            have hc_eq : c' = c := by
              rw [← hhead₀, ← List.getElem_zero (List.length_pos_iff.mpr hne₀), hjeq']
            exact hc'_unm (mem_matchedClients.mpr ⟨s, hc_eq ▸ hsc⟩)
          let p := p₀.take j
          have hplen : p.length = j := by simp [p, Nat.min_eq_left (Nat.le_of_lt hj_lt)]
          have hne : p ≠ [] := fun h ↦ by simp [h] at hplen; omega
          have hhead : (p.head hne).2 = c' := by
            rw [← List.getElem_zero (by omega : 0 < p.length), List.getElem_take,
              List.getElem_zero (List.length_pos_iff.mpr hne₀)]
            exact hhead₀
          have hlastM : ((p.getLast hne).1, c) ∈ M := by
            rw [List.getLast_eq_getElem]
            have hidx : p.length - 1 = j - 1 := by omega
            simp only [hidx, p, List.getElem_take]
            have hrel := List.isChain_iff_getElem.mp hch₀ (j - 1) (by omega)
            have hidx_eq : p₀[j - 1 + 1]'(by omega) = p₀[j]'hj_lt := by
              congr 1; omega
            rw [hidx_eq, hjeq'] at hrel
            exact hrel
          have hcnot : c ∉ p.map Prod.snd := by
            intro hmem
            rw [List.mem_iff_getElem] at hmem
            rcases hmem with ⟨r, hr, hreq⟩
            have hr_lt : r < j := by simpa [hplen] using hr
            have hreq' : (p₀[r]'(by omega)).2 = c := by simpa [p] using hreq
            have hinj := List.nodup_iff_injective_getElem.mp hndC₀
            have heq_fin : (⟨r, by simpa using (show r < p₀.length by omega)⟩ :
                Fin (p₀.map Prod.snd).length) = ⟨j, hj⟩ :=
              hinj (by simp [hreq', hjeq'])
            have : r = j := congrArg Fin.val heq_fin
            omega
          have hndS : (p.map Prod.fst).Nodup :=
            hndS₀.sublist ((List.take_sublist _ _).map Prod.fst)
          have hndC : (p.map Prod.snd).Nodup :=
            hndC₀.sublist ((List.take_sublist _ _).map Prod.snd)
          refine ⟨p, hne, by omega, hhead,
            fun e he ↦ hadj₀ e (List.mem_of_mem_take he),
            isChain_take j hch₀, hndS, hndC, hlastM, hcnot⟩
        · refine ⟨p₀, hne₀, hlen₀, hhead₀, hadj₀, hch₀, hndS₀, hndC₀, ?_, hc_in⟩
          rwa [hlast₀]
    exact ⟨hCk1, hstep_S (k + 1) hCk1⟩

/-! ### Exponential layer growth/decay and logarithmic augmenting path bound -/

/-- On a single step of an instance containing a `d`-regular `h`-edge-expanding spanning subgraph,
`SAP` finds an augmenting path of length at most `5 + 4 * log_θ n`, where `h' = min h (1 / 2)`
and `θ = (d + h') / (d - h') > 1`. -/
private theorem exists_short_augmenting_path_of_expander {S C : Type*}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    {B B_hat : BipartiteGraph S C} [DecidableRel B_hat.toSimpleGraph.Adj]
    {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h)
    (hsub : ∀ s c, B_hat.adj s c → B.adj s c)
    (hreg : B_hat.toSimpleGraph.IsRegularOfDegree d)
    (hexp : IsEdgeExpander B_hat.toSimpleGraph h)
    (A : Set C) {c' : C} (hc'A : c' ∈ A)
    {M : Finset (S × C)}
    (hM_match : IsMatching (B.restrictClients A) M)
    (hc'_unm : c' ∉ matchedClients M) :
    let h' : ℝ := min h (1 / 2)
    let θ : ℝ := ((d : ℝ) + h') / ((d : ℝ) - h')
    ∃ p : List (S × C),
      IsAugmentingPath (B.restrictClients A) M c' p ∧
      (pathEdgeLength p : ℝ) ≤ 5 + 4 * Real.logb θ (Fintype.card C : ℝ) := by
  classical
  set n := Fintype.card C
  have hcard_eq : Fintype.card S = n :=
    (regular_bipartite_hasPerfectMatching B_hat hd hreg).1
  have hn_pos : 1 ≤ n := by
    have : Nonempty C := ⟨c'⟩
    exact Fintype.card_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let h' : ℝ := min h (1 / 2)
  have hh'_pos : 0 < h' := lt_min hh (by norm_num)
  have hh'_le_half : h' ≤ 1 / 2 := min_le_right h (1 / 2)
  have hh'_le_h : h' ≤ h := min_le_left h (1 / 2)
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - h' := by linarith
  have hd_add_pos : 0 < (d : ℝ) + h' := by linarith
  let θ : ℝ := ((d : ℝ) + h') / ((d : ℝ) - h')
  have hθ_gt_one : 1 < θ := (one_lt_div hd_sub_pos).mpr (by linarith)
  have hθ_pos : 0 < θ := by linarith
  let B' := B.restrictClients A
  have hexp' : IsEdgeExpander B_hat.toSimpleGraph h' :=
    IsEdgeExpander.mk fun W h1 h2 ↦
      le_trans (mul_le_mul_of_nonneg_right hh'_le_h (by positivity)) (hexp.bound h1 h2)
  let k : ℕ → ℕ := fun i ↦ (clientLayer B' M c' i).card
  -- Every client in `clientLayer B' M c' i` lies in `A`.
  have hC_in_A : ∀ i : ℕ, ∀ c ∈ clientLayer B' M c' i, c ∈ A := by
    intro i
    induction i with
    | zero =>
      intro c hc
      rw [clientLayer, mem_singleton] at hc
      exact hc ▸ hc'A
    | succ r _ =>
      intro c hc
      rw [clientLayer, mem_insert] at hc
      rcases hc with rfl | hc'
      · exact hc'A
      · rcases (mem_filter.mp hc').2 with ⟨s, _, hsc⟩
        exact ((BipartiteGraph.restrictClients_adj B A s c).mp (hM_match.adj_of_mem hsc)).1
  -- `serverLayer B' M c' i` contains all `B_hat`-neighbors of `clientLayer B' M c' i`.
  have hclosed : ∀ i : ℕ, ∀ c ∈ clientLayer B' M c' i, ∀ s : S,
      B_hat.adj s c → s ∈ serverLayer B' M c' i := by
    intro i c hc s hadj
    rw [serverLayer, mem_filter]
    exact ⟨mem_univ s, c, hc,
      (BipartiteGraph.restrictClients_adj B A s c).mpr ⟨hC_in_A i c hc, hsub s c hadj⟩⟩
  -- Key step bound whenever `serverLayer B' M c' i ⊆ matchedServers M`.
  have hstep_ineq : ∀ i : ℕ, serverLayer B' M c' i ⊆ matchedServers M →
      let W : Finset (S ⊕ C) :=
        (serverLayer B' M c' i).image Sum.inl ∪ (clientLayer B' M c' i).image Sum.inr
      (W.card ≤ n → θ * (k i : ℝ) + 1 ≤ (k (i + 1) : ℝ)) ∧
      (n < W.card → ((n : ℝ) - (k (i + 1) : ℝ)) ≤ ((n : ℝ) - (k i : ℝ)) / θ - 1) ∧
      k i < k (i + 1) := by
    intro i hcov
    dsimp only
    let Ci := clientLayer B' M c' i
    let Si := serverLayer B' M c' i
    let W : Finset (S ⊕ C) := Si.image Sum.inl ∪ Ci.image Sum.inr
    have hdisjW : Disjoint (Si.image Sum.inl) (Ci.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, h⟩; simp at h
    have hW_card : W.card = Si.card + k i := by
      rw [Finset.card_union_of_disjoint hdisjW,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hki1 : k (i + 1) = Si.card + 1 := card_clientLayer_succ hM_match hc'_unm hcov
    have hki_pos : 1 ≤ k i := by
      have hc0 : c' ∈ Ci := by
        induction i with
        | zero => exact mem_singleton_self c'
        | succ r _ => exact mem_insert_self c' _
      exact Finset.card_pos.mpr ⟨c', hc0⟩
    have hcut_nat := cut_card_of_closed_neighborhood B_hat hreg Ci Si (hclosed i)
    have hcut_real : ((edgeBoundary B_hat.toSimpleGraph W).card : ℝ) =
        (d : ℝ) * ((k (i + 1) : ℝ) - (k i : ℝ) - 1) := by
      have hcast : (d : ℝ) * (k i : ℝ) + ((edgeBoundary B_hat.toSimpleGraph W).card : ℝ) =
          (d : ℝ) * (Si.card : ℝ) := by exact_mod_cast hcut_nat
      have hk1_cast : (k (i + 1) : ℝ) = (Si.card : ℝ) + 1 := by exact_mod_cast hki1
      have hring : (d : ℝ) * ((k (i + 1) : ℝ) - (k i : ℝ) - 1) =
          (d : ℝ) * (Si.card : ℝ) - (d : ℝ) * (k i : ℝ) := by rw [hk1_cast]; ring
      linarith
    have hW_real : (W.card : ℝ) = (k i : ℝ) + (k (i + 1) : ℝ) - 1 := by
      have h1 : (W.card : ℝ) = (Si.card : ℝ) + (k i : ℝ) := by exact_mod_cast hW_card
      have h2 : (k (i + 1) : ℝ) = (Si.card : ℝ) + 1 := by exact_mod_cast hki1
      linarith
    have hV_card : Fintype.card (S ⊕ C) = 2 * n := by
      rw [Fintype.card_sum, hcard_eq]; omega
    have hcase1 : W.card ≤ n → θ * (k i : ℝ) + 1 ≤ (k (i + 1) : ℝ) := by
      intro hWn
      have hexpW := hexp'.bound (by omega : 1 ≤ W.card)
        (by omega : 2 * W.card ≤ Fintype.card (S ⊕ C))
      rw [hcut_real, hW_real] at hexpW
      have h1 : ((d : ℝ) + h') * (k i : ℝ) + ((d : ℝ) - h') ≤
          ((d : ℝ) - h') * (k (i + 1) : ℝ) := by linarith
      have h2 := (div_le_iff₀ hd_sub_pos).mpr (by linarith :
        ((d : ℝ) + h') * (k i : ℝ) + ((d : ℝ) - h') ≤ (k (i + 1) : ℝ) * ((d : ℝ) - h'))
      have h3 : (((d : ℝ) + h') * (k i : ℝ) + ((d : ℝ) - h')) / ((d : ℝ) - h') =
          θ * (k i : ℝ) + 1 := by
        dsimp only [θ]; field_simp [ne_of_gt hd_sub_pos]
      linarith
    have hcase2 : n < W.card → ((n : ℝ) - (k (i + 1) : ℝ)) ≤ ((n : ℝ) - (k i : ℝ)) / θ - 1 := by
      intro hWn
      have hW_le_2n : W.card ≤ 2 * n := by
        have := Finset.card_le_univ W; omega
      have hWc_card : Wᶜ.card = 2 * n - W.card := by
        rw [Finset.card_compl, hV_card]
      by_cases hWc0 : Wᶜ.card = 0
      · -- `W = univ`, so `k i = n` and `Si = univ`, giving `k (i + 1) = n + 1`, impossible!
        exfalso
        have hki1_le : k (i + 1) ≤ n := Finset.card_le_univ _
        have hki_le : k i ≤ n := Finset.card_le_univ _
        omega
      · have hexpWc := hexp'.bound (by omega : 1 ≤ Wᶜ.card)
          (by omega : 2 * Wᶜ.card ≤ Fintype.card (S ⊕ C))
        rw [edgeBoundary_compl, hcut_real] at hexpWc
        have hWc_real : (Wᶜ.card : ℝ) = 2 * (n : ℝ) - (W.card : ℝ) := by
          rw [hWc_card, Nat.cast_sub hW_le_2n, Nat.cast_mul, Nat.cast_ofNat]
        rw [hWc_real, hW_real] at hexpWc
        have h1 : ((d : ℝ) + h') * ((n : ℝ) - (k (i + 1) : ℝ)) + ((d : ℝ) + h') ≤
            ((d : ℝ) - h') * ((n : ℝ) - (k i : ℝ)) := by linarith
        have h2 : (n : ℝ) - (k (i + 1) : ℝ) + 1 ≤
            (((d : ℝ) - h') * ((n : ℝ) - (k i : ℝ))) / ((d : ℝ) + h') :=
          (le_div_iff₀ hd_add_pos).mpr (by linarith)
        have h3 : (((d : ℝ) - h') * ((n : ℝ) - (k i : ℝ))) / ((d : ℝ) + h') =
            ((n : ℝ) - (k i : ℝ)) / θ := by
          dsimp only [θ]; field_simp [ne_of_gt hd_sub_pos, ne_of_gt hd_add_pos]
        linarith
    have hstrict : k i < k (i + 1) := by
      by_cases hWn : W.card ≤ n
      · have h1 := hcase1 hWn
        have hki_r : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hki_pos
        have : (k i : ℝ) < (k (i + 1) : ℝ) := by nlinarith
        exact_mod_cast this
      · push Not at hWn
        have h2 := hcase2 hWn
        have hki_le : (k i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ Ci)
        have hdiv_le : ((n : ℝ) - (k i : ℝ)) / θ ≤ (n : ℝ) - (k i : ℝ) := by
          rw [div_le_iff₀ hθ_pos]
          nlinarith
        have : (k i : ℝ) < (k (i + 1) : ℝ) := by linarith
        exact_mod_cast this
    exact ⟨hcase1, hcase2, hstrict⟩
  -- Deduce that some layer `L` must contain an unmatched server.
  have hex_unm : ∃ L : ℕ, ¬ (serverLayer B' M c' L ⊆ matchedServers M) := by
    by_contra hall
    push Not at hall
    have hge : ∀ i : ℕ, i + 1 ≤ k i := by
      intro i
      induction i with
      | zero => simp [k, clientLayer]
      | succ r ih =>
        have hlt := (hstep_ineq r (hall r)).2.2
        omega
    have hkn : n + 1 ≤ k n := hge n
    have hle : k n ≤ n := Finset.card_le_univ _
    omega
  -- Bound any prefix `ℓ` where `∀ i ≤ ℓ, serverLayer i ⊆ matchedServers M`.
  have hprefix_bound : ∀ ℓ : ℕ,
      (∀ i ≤ ℓ, serverLayer B' M c' i ⊆ matchedServers M) →
      (ℓ : ℝ) ≤ 1 + 2 * Real.logb θ (n : ℝ) := by
    intro ℓ hcov_all
    let Wsize : ℕ → ℕ := fun i ↦
      ((serverLayer B' M c' i).image Sum.inl ∪ (clientLayer B' M c' i).image Sum.inr).card
    have hW_mono : ∀ i j : ℕ, i ≤ j → Wsize i ≤ Wsize j := by
      intro i j hij
      have hC_sub : ∀ a b : ℕ, a ≤ b → clientLayer B' M c' a ⊆ clientLayer B' M c' b := by
        intro a b hab
        induction hab with
        | refl => exact Subset.rfl
        | step _ ih => exact ih.trans (clientLayer_mono B' M c' _)
      have hS_sub : ∀ a b : ℕ, a ≤ b → serverLayer B' M c' a ⊆ serverLayer B' M c' b := by
        intro a b hab
        induction hab with
        | refl => exact Subset.rfl
        | step _ ih => exact ih.trans (serverLayer_mono B' M c' _)
      exact Finset.card_le_card (Finset.union_subset_union
        (Finset.image_subset_image (hS_sub i j hij))
        (Finset.image_subset_image (hC_sub i j hij)))
    -- Number `m_small` of indices `i ∈ {0, ..., ℓ}` with `Wsize i ≤ n`.
    let smallSet := (Finset.range (ℓ + 1)).filter fun i ↦ Wsize i ≤ n
    let m := smallSet.card
    -- Because `Wsize` is monotone, `Wsize i ≤ n ↔ i < m` for `i ≤ ℓ`.
    have hm_le : m ≤ ℓ + 1 := by
      calc
        m ≤ (Finset.range (ℓ + 1)).card := Finset.card_filter_le _ _
        _ = ℓ + 1 := Finset.card_range _
    have hsmall_prefix : ∀ i ≤ ℓ, Wsize i ≤ n ↔ i < m := by
      -- `smallSet` is downward-closed in `range (ℓ + 1)`, so `smallSet = range m`.
      have hdown : ∀ a b : ℕ, a ≤ b → b ∈ smallSet → a ∈ smallSet := by
        intro a b hab hb
        rcases mem_filter.mp hb with ⟨hbr, hbW⟩
        exact mem_filter.mpr ⟨mem_range.mpr (by rw [mem_range] at hbr; omega),
          (hW_mono a b hab).trans hbW⟩
      have hset_eq : smallSet = Finset.range m := by
        by_contra hne
        have hnot_sub : ¬ (Finset.range m ⊆ smallSet) := fun hsub ↦
          hne (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])).symm
        obtain ⟨a, ha_r, ha_not⟩ := Finset.not_subset.mp hnot_sub
        rw [mem_range] at ha_r
        have hsub_a : smallSet ⊆ Finset.range a := by
          intro b hb
          rw [mem_range]
          by_contra hge
          exact ha_not (hdown a b (by omega) hb)
        have hcard_le := Finset.card_le_card hsub_a
        rw [Finset.card_range] at hcard_le
        omega
      intro i hi
      have h1 : i ∈ smallSet ↔ Wsize i ≤ n := by
        simp [smallSet, show i < ℓ + 1 by omega]
      rw [← h1, hset_eq, mem_range]
    -- Phase 1 (growth): `θ ^ m ≤ k m ≤ n`, so `m ≤ log_θ n`.
    have hphase1 : (m : ℝ) ≤ Real.logb θ (n : ℝ) := by
      have hgrow : ∀ r : ℕ, r ≤ m → θ ^ r ≤ (k r : ℝ) := by
        intro r
        induction r with
        | zero => intro _; simp [k, clientLayer]
        | succ j ih =>
          intro hj
          have hle_j : j ≤ ℓ := by omega
          have hWj : Wsize j ≤ n := (hsmall_prefix j hle_j).mpr (by omega)
          have hstep := (hstep_ineq j (hcov_all j hle_j)).1 hWj
          have hih := ih (by omega)
          calc
            θ ^ (j + 1) = θ * θ ^ j := by rw [pow_succ']
            _ ≤ θ * (k j : ℝ) := mul_le_mul_of_nonneg_left hih (le_of_lt hθ_pos)
            _ ≤ (k (j + 1) : ℝ) := by linarith
      have hpow_le : θ ^ m ≤ (n : ℝ) :=
        (hgrow m le_rfl).trans (by exact_mod_cast (Finset.card_le_univ (clientLayer B' M c' m)))
      have hlog := Real.logb_le_logb_of_le hθ_gt_one (by positivity) hpow_le
      rwa [Real.logb_pow, Real.logb_self_eq_one hθ_gt_one, mul_one] at hlog
    -- Phase 2 (decay): if `m < ℓ`, then `θ ^ (ℓ - m) ≤ n - k m ≤ n`, so `ℓ - m ≤ log_θ n`.
    have hphase2 : ((ℓ - m : ℕ) : ℝ) ≤ Real.logb θ (n : ℝ) := by
      by_cases hml : ℓ ≤ m
      · have h0 : ℓ - m = 0 := by omega
        rw [h0, Nat.cast_zero]
        exact Real.logb_nonneg hθ_gt_one (by exact_mod_cast hn_pos)
      · have hdecay : ∀ t : ℕ, t ≤ ℓ - m →
            ((n : ℝ) - (k (m + t) : ℝ)) ≤ ((n : ℝ) - (k m : ℝ)) / θ ^ t := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ j ih =>
            intro hj
            have hle_j : m + j ≤ ℓ := by omega
            have hWj : n < Wsize (m + j) := by
              by_contra hle
              push Not at hle
              have := (hsmall_prefix (m + j) hle_j).mp hle
              omega
            have hstep := (hstep_ineq (m + j) (hcov_all (m + j) hle_j)).2.1 hWj
            have hih := ih (by omega)
            rw [show m + (j + 1) = m + j + 1 by omega]
            calc
              (n : ℝ) - (k (m + j + 1) : ℝ)
                  ≤ ((n : ℝ) - (k (m + j) : ℝ)) / θ - 1 := hstep
              _ ≤ ((n : ℝ) - (k (m + j) : ℝ)) / θ := by linarith
              _ ≤ (((n : ℝ) - (k m : ℝ)) / θ ^ j) / θ :=
                    div_le_div_of_nonneg_right hih (le_of_lt hθ_pos)
              _ = ((n : ℝ) - (k m : ℝ)) / θ ^ (j + 1) := by rw [div_div, pow_succ]
        have hdec_end := hdecay (ℓ - m) le_rfl
        rw [show m + (ℓ - m) = ℓ by omega] at hdec_end
        -- Note `k ℓ < k (ℓ + 1) ≤ n`, so `1 ≤ n - k ℓ`.
        have hkℓ_lt : k ℓ < n := lt_of_lt_of_le (hstep_ineq ℓ (hcov_all ℓ le_rfl)).2.2
          (Finset.card_le_univ _)
        have h1_le : (1 : ℝ) ≤ (n : ℝ) - (k ℓ : ℝ) := by
          have : 1 + k ℓ ≤ n := by omega
          have hcast : (1 : ℝ) + (k ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hpow_le : θ ^ (ℓ - m) ≤ (n : ℝ) := by
          have h1 : θ ^ (ℓ - m) ≤ (n : ℝ) - (k m : ℝ) :=
            (le_div_iff₀ (pow_pos hθ_pos _)).mp (h1_le.trans hdec_end) |> fun h ↦ by linarith
          have hkm_nonneg : (0 : ℝ) ≤ (k m : ℝ) := by positivity
          linarith
        have hlog := Real.logb_le_logb_of_le hθ_gt_one (by positivity) hpow_le
        rwa [Real.logb_pow, Real.logb_self_eq_one hθ_gt_one, mul_one] at hlog
    -- Combine `ℓ ≤ m + (ℓ - m)` (or `ℓ + 1 ≥ m`): note `m ≤ ℓ + 1`, so `ℓ ≤ m + (ℓ - m) + 1`.
    have hnat_le : ℓ ≤ m + (ℓ - m) := by omega
    have hcast : (ℓ : ℝ) ≤ (m : ℝ) + ((ℓ - m : ℕ) : ℝ) := by exact_mod_cast hnat_le
    linarith
  -- Let `L` be the first index where `serverLayer B' M c' L` contains an unmatched server.
  let L := Nat.find hex_unm
  have hL_not : ¬ (serverLayer B' M c' L ⊆ matchedServers M) := Nat.find_spec hex_unm
  obtain ⟨s_unm, hs_in, hs_unm⟩ := Finset.not_subset.mp hL_not
  obtain ⟨p, hne, hplen, hhead, hadj, hch, hndS, hndC, hlast⟩ :=
    (layer_path_extraction hc'_unm L).2 s_unm hs_in
  have haug : IsAugmentingPath B' M c' p :=
    { ne_nil := hne
      head_client := hhead
      head_unmatched := hc'_unm
      last_unmatched := hlast.symm ▸ hs_unm
      adj := hadj
      chain := hch
      nodup_servers := hndS
      nodup_clients := hndC }
  have hL_bound : (L : ℝ) ≤ 2 + 2 * Real.logb θ (n : ℝ) := by
    by_cases hL0 : L = 0
    · rw [hL0, Nat.cast_zero]
      have hlog_nn : 0 ≤ Real.logb θ (n : ℝ) :=
        Real.logb_nonneg hθ_gt_one (by exact_mod_cast hn_pos)
      linarith
    · have hcov_prev : ∀ i ≤ L - 1, serverLayer B' M c' i ⊆ matchedServers M := by
        intro i hi
        by_contra hnot
        exact Nat.find_min hex_unm (show i < L by omega) hnot
      have hprev := hprefix_bound (L - 1) hcov_prev
      have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      linarith
  refine ⟨p, haug, ?_⟩
  rw [pathEdgeLength_eq]
  have hlen_nat : 2 * p.length - 1 ≤ 2 * L + 1 := by omega
  have hlen_real : ((2 * p.length - 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast hlen_nat
  linarith

/-! ### Main expander upper bound (Theorem 2 / `thm:expanders`) -/

/-- **Theorem 2 (`thm:expanders`, all `n ≥ 1` form)**: Let `h > 0` and `d ≥ 1`. There exists a
constant `C > 0` depending only on `h` and `d` such that on every instance of Malicious Online
Bipartite Matching with Recourse on `n` servers and `n` clients containing a `d`-regular
`h`-edge-expanding spanning subgraph, `SAP` incurs total recourse at most
`C * n * (log₂ n + 1)`. -/
theorem thm_expanders_all_n {h : ℝ} (hh : 0 < h) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S C_t : Type*} [Fintype S] [Fintype C_t] [DecidableEq S] [DecidableEq C_t]
        (inst : MaliciousInstance S C_t),
        HasRegularExpanderSpanningSubgraph inst.graph d h →
        (inst.totalRecourse (sapAlgorithm.run inst) : ℝ) ≤
          C * (Fintype.card C_t : ℝ) * (Real.logb 2 (Fintype.card C_t : ℝ) + 1) := by
  classical
  let h' : ℝ := min h (1 / 2)
  have hh'_pos : 0 < h' := lt_min hh (by norm_num)
  have hh'_le_half : h' ≤ 1 / 2 := min_le_right h (1 / 2)
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - h' := by linarith
  let θ : ℝ := ((d : ℝ) + h') / ((d : ℝ) - h')
  have hθ_gt_one : 1 < θ := (one_lt_div hd_sub_pos).mpr (by linarith)
  have hlog2θ_pos : 0 < Real.logb 2 θ := Real.logb_pos (by norm_num) hθ_gt_one
  let C_const : ℝ := 5 + 4 / Real.logb 2 θ
  have hC_pos : 0 < C_const := by positivity
  refine ⟨C_const, hC_pos, ?_⟩
  intro S C_t _ _ _ _ inst hexp_sub
  rcases hexp_sub with ⟨B_hat, hsub, hreg, hexp⟩
  let _ : DecidableRel B_hat.toSimpleGraph.Adj := Classical.decRel _
  set n := Fintype.card C_t
  by_cases hn0 : n = 0
  · rw [MaliciousInstance.totalRecourse_eq]
    have hempty : (Finset.univ : Finset (Fin n)) = ∅ := by
      ext t; exact (Nat.not_lt_zero t.val (hn0 ▸ t.isLt)).elim
    rw [hempty, Finset.sum_empty, Nat.cast_zero, hn0, Nat.cast_zero]
    simp
  have hn_pos : 1 ≤ n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_change : Real.logb θ (n : ℝ) = Real.logb 2 (n : ℝ) / Real.logb 2 θ := by
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hlogθ_ne : Real.log θ ≠ 0 := ne_of_gt (Real.log_pos hθ_gt_one)
    simp only [Real.logb]
    field_simp [hlog2_ne, hlogθ_ne]
  have hlog2n_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn_pos)
  have hstep_bound : ∀ t : Fin n,
      (inst.stepRecourse (sapAlgorithm.run inst) t : ℝ) ≤
        C_const * (Real.logb 2 (n : ℝ) + 1) := by
    intro t
    rw [sapAlgorithm_stepRecourse_eq]
    let A := revealedClients inst.order (t.val + 1)
    have ht_in_A : inst.order t ∈ A := by
      rw [mem_revealedClients]; simp
    have hM_max := inst.presented_isMax t
    have hM_match : IsMatching (inst.graph.restrictClients A) (inst.presented t) := by
      rw [prefixGraph_eq_restrictClients] at hM_max
      refine hM_max.isMatching.mono fun s c h ↦ ?_
      rw [BipartiteGraph.restrictClients_adj] at h ⊢
      refine ⟨?_, h.2⟩
      rw [mem_revealedClients] at h ⊢
      omega
    have ht_unm : inst.order t ∉ matchedClients (inst.presented t) := by
      intro hmem
      rcases mem_matchedClients.mp hmem with ⟨s, hs⟩
      rw [prefixGraph_eq_restrictClients] at hM_max
      have hadj := hM_max.isMatching.adj_of_mem hs
      rw [BipartiteGraph.restrictClients_adj, mem_revealedClients] at hadj
      have hlt := hadj.1
      simp at hlt
    obtain ⟨p, hp_aug, hp_len⟩ :=
      exists_short_augmenting_path_of_expander hd hh hsub hreg hexp A ht_in_A hM_match ht_unm
    have haug_pref : IsAugmentingPath (prefixGraph inst.graph inst.order (t.val + 1))
        (inst.presented t) (inst.order t) p := by
      rwa [prefixGraph_eq_restrictClients]
    have hrec_le := sapStep_recourse_le_of_isAugmentingPath
      (by rw [prefixGraph_prev_eq_restrict]; exact inst.presented_isMax t) haug_pref
    have hrec_real : ((symmDiff (inst.presented t)
        (sapStep (prefixGraph inst.graph inst.order (t.val + 1)) (inst.order t) (inst.presented t)
          (by rw [prefixGraph_prev_eq_restrict]; exact inst.presented_isMax t))).card : ℝ) ≤
        (pathEdgeLength p : ℝ) := by exact_mod_cast hrec_le
    have hstep1 : (pathEdgeLength p : ℝ) ≤ 5 + 4 * (Real.logb 2 (n : ℝ) / Real.logb 2 θ) := by
      rw [← hlog_change]
      exact hp_len
    have hstep2 : 5 + 4 * (Real.logb 2 (n : ℝ) / Real.logb 2 θ) ≤
        C_const * (Real.logb 2 (n : ℝ) + 1) := by
      have h1 : 4 * (Real.logb 2 (n : ℝ) / Real.logb 2 θ) =
          (4 / Real.logb 2 θ) * Real.logb 2 (n : ℝ) := by ring
      rw [h1]
      dsimp only [C_const]
      nlinarith [div_pos (show (0 : ℝ) < 4 by norm_num) hlog2θ_pos]
    exact hrec_real.trans (hstep1.trans hstep2)
  rw [MaliciousInstance.totalRecourse_eq, Nat.cast_sum]
  calc
    ∑ t : Fin n, (inst.stepRecourse (sapAlgorithm.run inst) t : ℝ)
        ≤ ∑ _t : Fin n, C_const * (Real.logb 2 (n : ℝ) + 1) :=
          Finset.sum_le_sum fun t _ ↦ hstep_bound t
    _ = C_const * (n : ℝ) * (Real.logb 2 (n : ℝ) + 1) := by
          simp [Finset.sum_const]; ring

/-- **Theorem 2 (`thm:expanders` / `thm:expanders-formal`)**: Let `h > 0` and `d ≥ 1`. There
exists a constant `C > 0` depending only on `h` and `d` such that on every instance of Malicious
Online Bipartite Matching with Recourse on `n ≥ 2` servers and `n` clients containing a
`d`-regular `h`-edge-expanding spanning subgraph, `SAP` achieves total recourse budget at most
`C * n * log₂ n`. -/
theorem thm_expanders {h : ℝ} (hh : 0 < h) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S C_t : Type*} [Fintype S] [Fintype C_t] [DecidableEq S] [DecidableEq C_t]
        (inst : MaliciousInstance S C_t),
        2 ≤ Fintype.card C_t →
        HasRegularExpanderSpanningSubgraph inst.graph d h →
        (inst.totalRecourse (sapAlgorithm.run inst) : ℝ) ≤
          C * (Fintype.card C_t : ℝ) * Real.logb 2 (Fintype.card C_t : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hbound⟩ := thm_expanders_all_n hh hd
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro S C_t _ _ _ _ inst hn2 hexp
  have h1 := hbound inst hexp
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (Fintype.card C_t : ℝ) := by
    have h2 : (2 : ℝ) ≤ (Fintype.card C_t : ℝ) := by exact_mod_cast hn2
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at hle
  have hn_nn : (0 : ℝ) ≤ (Fintype.card C_t : ℝ) := by positivity
  calc
    (inst.totalRecourse (sapAlgorithm.run inst) : ℝ)
        ≤ C₀ * (Fintype.card C_t : ℝ) * (Real.logb 2 (Fintype.card C_t : ℝ) + 1) := h1
    _ ≤ C₀ * (Fintype.card C_t : ℝ) * (2 * Real.logb 2 (Fintype.card C_t : ℝ)) := by
          gcongr; linarith
    _ = 2 * C₀ * (Fintype.card C_t : ℝ) * Real.logb 2 (Fintype.card C_t : ℝ) := by ring

/-! ### Non-degenerate joint-hypothesis witness (`K_{2,2}`) -/

/-- Explicit non-vacuity witness for `thm_expanders`: the complete bipartite graph `K_{2,2}` on
`Fin 2` servers and `Fin 2` clients is `2`-regular and a `1`-edge expander, and admits a valid
`MaliciousInstance` satisfying all hypotheses of `thm_expanders` (`n = 2 ≥ 2`, `d = 2 ≥ 1`,
`h = 1 > 0`). -/
theorem hasRegularExpanderSpanningSubgraph_K22_witness :
    let B : BipartiteGraph (Fin 2) (Fin 2) := ⟨fun _ _ ↦ True⟩
    ∃ inst : MaliciousInstance (Fin 2) (Fin 2),
      inst.graph = B ∧
      2 ≤ Fintype.card (Fin 2) ∧
      HasRegularExpanderSpanningSubgraph inst.graph 2 1 := by
  classical
  let B : BipartiteGraph (Fin 2) (Fin 2) := ⟨fun _ _ ↦ True⟩
  let inst : MaliciousInstance (Fin 2) (Fin 2) :=
    { graph := B
      order := Equiv.refl (Fin 2)
      presented := fun t ↦ (exists_isMaxMatching (prefixGraph B (Equiv.refl (Fin 2)) t.val)).choose
      presented_isMax := fun t ↦
        (exists_isMaxMatching (prefixGraph B (Equiv.refl (Fin 2)) t.val)).choose_spec }
  refine ⟨inst, rfl, by decide, B, fun _ _ h ↦ h, ?_, ?_⟩
  · -- `K_{2,2}` is 2-regular.
    intro v
    have hcongr : (have := Classical.decRel B.toSimpleGraph.Adj; B.toSimpleGraph.degree v) =
        B.toSimpleGraph.degree v := by congr 1
    rw [hcongr, ← SimpleGraph.card_neighborFinset_eq_degree]
    cases v with
    | inl s =>
      have heq : B.toSimpleGraph.neighborFinset (Sum.inl s) =
          (Finset.univ : Finset (Fin 2)).image Sum.inr := by
        ext x; cases x <;> simp [B]
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    | inr c =>
      have heq : B.toSimpleGraph.neighborFinset (Sum.inr c) =
          (Finset.univ : Finset (Fin 2)).image Sum.inl := by
        ext x; cases x <;> simp [B]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
  · -- `K_{2,2}` is a 1-edge expander: for every `W ⊆ Fin 2 ⊕ Fin 2` with `1 ≤ |W| ≤ 2`,
    -- `|∂(W)| ≥ |W|`.
    refine IsEdgeExpander.mk fun W h1 h2 ↦ ?_
    have hV : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
    have hW12 : W.card = 1 ∨ W.card = 2 := by omega
    -- Every vertex of `W` has `2` neighbors in `K_{2,2}` (on the opposite side).
    have hnat : W.card ≤ (edgeBoundary B.toSimpleGraph W).card := by
      rcases hW12 with hW1 | hW2
      · -- `|W| = 1`: `W = {u}`, and both incident edges of `u` cross `∂(W)`, so `|∂(W)| = 2 ≥ 1`.
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hW1
        have hdeg2 : (B.toSimpleGraph.neighborFinset u).card = 2 := by
          cases u with
          | inl s =>
            have heq : B.toSimpleGraph.neighborFinset (Sum.inl s) =
                (Finset.univ : Finset (Fin 2)).image Sum.inr := by
              ext x; cases x <;> simp [B]
            rw [heq, Finset.card_image_of_injective _ Sum.inr_injective]; decide
          | inr c =>
            have heq : B.toSimpleGraph.neighborFinset (Sum.inr c) =
                (Finset.univ : Finset (Fin 2)).image Sum.inl := by
              ext x; cases x <;> simp [B]
            rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]; decide
        obtain ⟨v, hv⟩ := Finset.card_pos.mp
          (by omega : 0 < (B.toSimpleGraph.neighborFinset u).card)
        have huv : B.toSimpleGraph.Adj u v := by rwa [SimpleGraph.mem_neighborFinset] at hv
        have hne : v ≠ u := huv.ne.symm
        have he_mem : s(u, v) ∈ edgeBoundary B.toSimpleGraph {u} := by
          rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
          exact ⟨huv, ⟨u, mem_singleton_self u, Sym2.mem_mk_left u v⟩,
            ⟨v, by simp [hne], Sym2.mem_mk_right u v⟩⟩
        have hpos : 1 ≤ (edgeBoundary B.toSimpleGraph {u}).card :=
          Finset.card_pos.mpr ⟨s(u, v), he_mem⟩
        simpa using hpos
      · -- `|W| = 2`: `W = {u, v}` with `u ≠ v`; there are at least `2` edges in `∂(W)`.
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hW2
        have hcardW : ({u, v} : Finset (Fin 2 ⊕ Fin 2)).card = 2 := Finset.card_pair huv
        rw [hcardW]
        -- Case split on sides of `u` and `v`:
        cases u with
        | inl s₁ =>
          cases v with
          | inl s₂ =>
            -- Both servers: `s(inl s₁, inr 0)` and `s(inl s₁, inr 1)` both lie in `∂(W)`.
            have h1 : s(Sum.inl s₁, Sum.inr (0 : Fin 2)) ∈
                edgeBoundary B.toSimpleGraph {Sum.inl s₁, Sum.inl s₂} := by
              rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
              exact ⟨by simp [B], ⟨Sum.inl s₁, by simp, Sym2.mem_mk_left _ _⟩,
                ⟨Sum.inr 0, by simp, Sym2.mem_mk_right _ _⟩⟩
            have h2 : s(Sum.inl s₁, Sum.inr (1 : Fin 2)) ∈
                edgeBoundary B.toSimpleGraph {Sum.inl s₁, Sum.inl s₂} := by
              rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
              exact ⟨by simp [B], ⟨Sum.inl s₁, by simp, Sym2.mem_mk_left _ _⟩,
                ⟨Sum.inr 1, by simp, Sym2.mem_mk_right _ _⟩⟩
            have hne : s((Sum.inl s₁ : Fin 2 ⊕ Fin 2), Sum.inr 0) ≠ s(Sum.inl s₁, Sum.inr 1) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h'⟩ | ⟨h', _⟩
              · exact absurd (Sum.inr.inj h') (by decide)
              · simp at h'
            have hsub : ({s(Sum.inl s₁, Sum.inr 0), s(Sum.inl s₁, Sum.inr 1)} :
                Finset (Sym2 (Fin 2 ⊕ Fin 2))) ⊆
                edgeBoundary B.toSimpleGraph {Sum.inl s₁, Sum.inl s₂} := by
              intro e he; rcases mem_insert.mp he with rfl | h'
              · exact h1
              · rwa [mem_singleton.mp h']
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at this
          | inr c₁ =>
            -- One server `s₁` and one client `c₁`: pick `s₂ ≠ s₁` and `c₂ ≠ c₁`.
            let s₂ : Fin 2 := ⟨1 - s₁.val, by omega⟩
            let c₂ : Fin 2 := ⟨1 - c₁.val, by omega⟩
            have hsne : s₂ ≠ s₁ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [s₂] at this; omega
            have hcne : c₂ ≠ c₁ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [c₂] at this; omega
            have h1 : s(Sum.inl s₁, Sum.inr c₂) ∈
                edgeBoundary B.toSimpleGraph {Sum.inl s₁, Sum.inr c₁} := by
              rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
              exact ⟨by simp [B], ⟨Sum.inl s₁, by simp, Sym2.mem_mk_left _ _⟩,
                ⟨Sum.inr c₂, by simp [hcne], Sym2.mem_mk_right _ _⟩⟩
            have h2 : s(Sum.inl s₂, Sum.inr c₁) ∈
                edgeBoundary B.toSimpleGraph {Sum.inl s₁, Sum.inr c₁} := by
              rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
              exact ⟨by simp [B], ⟨Sum.inr c₁, by simp, Sym2.mem_mk_right _ _⟩,
                ⟨Sum.inl s₂, by simp [hsne], Sym2.mem_mk_left _ _⟩⟩
            have hne : s((Sum.inl s₁ : Fin 2 ⊕ Fin 2), Sum.inr c₂) ≠ s(Sum.inl s₂, Sum.inr c₁) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h', _⟩ | ⟨h', _⟩
              · exact hsne (Sum.inl.inj h').symm
              · simp at h'
            have hsub : ({s(Sum.inl s₁, Sum.inr c₂), s(Sum.inl s₂, Sum.inr c₁)} :
                Finset (Sym2 (Fin 2 ⊕ Fin 2))) ⊆
                edgeBoundary B.toSimpleGraph {Sum.inl s₁, Sum.inr c₁} := by
              intro e he; rcases mem_insert.mp he with rfl | h'
              · exact h1
              · rwa [mem_singleton.mp h']
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at this
        | inr c₁ =>
          cases v with
          | inl s₁ =>
            let s₂ : Fin 2 := ⟨1 - s₁.val, by omega⟩
            let c₂ : Fin 2 := ⟨1 - c₁.val, by omega⟩
            have hsne : s₂ ≠ s₁ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [s₂] at this; omega
            have hcne : c₂ ≠ c₁ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [c₂] at this; omega
            have h1 : s(Sum.inl s₁, Sum.inr c₂) ∈
                edgeBoundary B.toSimpleGraph {Sum.inr c₁, Sum.inl s₁} := by
              rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
              exact ⟨by simp [B], ⟨Sum.inl s₁, by simp, Sym2.mem_mk_left _ _⟩,
                ⟨Sum.inr c₂, by simp [hcne], Sym2.mem_mk_right _ _⟩⟩
            have h2 : s(Sum.inl s₂, Sum.inr c₁) ∈
                edgeBoundary B.toSimpleGraph {Sum.inr c₁, Sum.inl s₁} := by
              rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
              exact ⟨by simp [B], ⟨Sum.inr c₁, by simp, Sym2.mem_mk_right _ _⟩,
                ⟨Sum.inl s₂, by simp [hsne], Sym2.mem_mk_left _ _⟩⟩
            have hne : s((Sum.inl s₁ : Fin 2 ⊕ Fin 2), Sum.inr c₂) ≠ s(Sum.inl s₂, Sum.inr c₁) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h', _⟩ | ⟨h', _⟩
              · exact hsne (Sum.inl.inj h').symm
              · simp at h'
            have hsub : ({s(Sum.inl s₁, Sum.inr c₂), s(Sum.inl s₂, Sum.inr c₁)} :
                Finset (Sym2 (Fin 2 ⊕ Fin 2))) ⊆
                edgeBoundary B.toSimpleGraph {Sum.inr c₁, Sum.inl s₁} := by
              intro e he; rcases mem_insert.mp he with rfl | h'
              · exact h1
              · rwa [mem_singleton.mp h']
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at this
          | inr c₂ =>
            have h1 : s(Sum.inl (0 : Fin 2), Sum.inr c₁) ∈
                edgeBoundary B.toSimpleGraph {Sum.inr c₁, Sum.inr c₂} := by
              rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
              exact ⟨by simp [B], ⟨Sum.inr c₁, by simp, Sym2.mem_mk_right _ _⟩,
                ⟨Sum.inl 0, by simp, Sym2.mem_mk_left _ _⟩⟩
            have h2 : s(Sum.inl (1 : Fin 2), Sum.inr c₁) ∈
                edgeBoundary B.toSimpleGraph {Sum.inr c₁, Sum.inr c₂} := by
              rw [edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset]
              exact ⟨by simp [B], ⟨Sum.inr c₁, by simp, Sym2.mem_mk_right _ _⟩,
                ⟨Sum.inl 1, by simp, Sym2.mem_mk_left _ _⟩⟩
            have hne : s((Sum.inl 0 : Fin 2 ⊕ Fin 2), Sum.inr c₁) ≠ s(Sum.inl 1, Sum.inr c₁) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h', _⟩ | ⟨h', _⟩
              · exact absurd (Sum.inl.inj h') (by decide)
              · simp at h'
            have hsub : ({s(Sum.inl 0, Sum.inr c₁), s(Sum.inl 1, Sum.inr c₁)} :
                Finset (Sym2 (Fin 2 ⊕ Fin 2))) ⊆
                edgeBoundary B.toSimpleGraph {Sum.inr c₁, Sum.inr c₂} := by
              intro e he; rcases mem_insert.mp he with rfl | h'
              · exact h1
              · rwa [mem_singleton.mp h']
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at this
    simpa using (Nat.cast_le (α := ℝ)).mpr hnat

end Papers.arxiv_2608_22524
