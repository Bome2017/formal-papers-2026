module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21920.GraphLowerBound.Defs

import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 2a): Simple-Graph Ordering Helpers and Lemma 4.7 (`lem:prefix-1`)

This module provides edge-cover and effective-coverage identities for simple graphs and proves
Lemma 4.7 (`lem:prefix-1`) of Zhongyi Zhang and Yixin Cao, *"Minimum Sum Set Cover: Structures and
Algorithm"* (`arXiv:2605.21920`).

## Main results

- `Papers.«arxiv-2605.21920».edgeCoverPos_toHypergraph_pair`: for any edge `{u, v}` of `G`,
  `edgeCoverPos G.toHypergraph σ {u, v} = min (σ u) (σ v) + 1`.
- `Papers.«arxiv-2605.21920».sumCoverCost_toHypergraph_eq_sum_edgeFinset`: sum cover cost equals
  the sum of edge cover positions over `G.edgeFinset`.
- `Papers.«arxiv-2605.21920».effCov_toHypergraph_eq_card_laterNeighbors`: effective coverage equals
  the number of neighbors appearing later in `σ`.
- `Papers.«arxiv-2605.21920».isMinSumSetCover_disjointCopies_prefix` (Lemma 4.7 / `lem:prefix-1`):
  every optimal ordering of `G_{p, q}` starts each copy `B_q^c` with either all of `R_q^c` or a
  proper subset of `R_q^c` followed by all of `L^c`.
-/

public section

namespace Papers.arxiv_2605_21920

open Finset
open scoped Hypergraph

section SimpleGraphOrderingHelpers

variable {V : Type*}

/-- For an edge `{u, v}` of `G.toHypergraph`, `edgeCoverPos` equals `min (σ u) (σ v) + 1`. -/
theorem edgeCoverPos_toHypergraph_pair (G : SimpleGraph V) (σ : VertexOrdering G.toHypergraph)
    {u v : V} (huv : G.Adj u v) :
    edgeCoverPos G.toHypergraph σ {u, v} = min (σ ⟨u, trivial⟩).1 (σ ⟨v, trivial⟩).1 + 1 := by
  have he : ({u, v} : Set V) ∈ E(G.toHypergraph) := ⟨u, v, huv, rfl⟩
  apply le_antisymm
  · rcases le_total (σ ⟨u, trivial⟩).1 (σ ⟨v, trivial⟩).1 with hle | hle
    · rw [min_eq_left hle]
      exact edgeCoverPos_le_of_mem σ (e := {u, v}) (v := ⟨u, trivial⟩) (Set.mem_insert u {v})
    · rw [min_eq_right hle]
      exact edgeCoverPos_le_of_mem σ (e := {u, v}) (v := ⟨v, trivial⟩)
        (Set.mem_insert_of_mem u rfl)
  · obtain ⟨w, hw, hpos⟩ := exists_mem_edgeCoverPos_eq (toHypergraph_hasNonemptyEdges G) σ he
    rw [hpos]
    rcases hw with hw | hw
    · have hw' : w = ⟨u, trivial⟩ := Subtype.ext hw
      rw [hw']
      exact Nat.add_le_add_right (min_le_left _ _) 1
    · have hw' : w = ⟨v, trivial⟩ := Subtype.ext hw
      rw [hw']
      exact Nat.add_le_add_right (min_le_right _ _) 1

/-- Sum cover cost of a simple graph equals the sum of `edgeCoverPos` over `G.edgeFinset`. -/
theorem sumCoverCost_toHypergraph_eq_sum_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : VertexOrdering G.toHypergraph) :
    sumCoverCost G.toHypergraph σ =
      ∑ e ∈ G.edgeFinset, edgeCoverPos G.toHypergraph σ (e : Set V) := by
  classical
  have hV := toHypergraph_finite_vertexSet G
  have hne := toHypergraph_hasNonemptyEdges G
  rw [sumCoverCost_eq_sum_edgeCoverPos hV hne σ]
  have hE := G.toHypergraph.finite_edgeSet_of_finite_vertexSet hV
  symm
  refine Finset.sum_bij (fun e _ => (e : Set V)) ?_ ?_ ?_ ?_
  · intro e he
    rw [hE.mem_toFinset]
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨u, v, SimpleGraph.mem_edgeFinset.mp he, by ext x; simp⟩
  · intro e₁ _ e₂ _ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have ha : a = c ∨ a = d := by
          have h : a ∈ (s(a, b) : Set V) := by simp
          rw [heq] at h; simpa using h
        have hb : b = c ∨ b = d := by
          have h : b ∈ (s(a, b) : Set V) := by simp
          rw [heq] at h; simpa using h
        have hc : c = a ∨ c = b := by
          have h : c ∈ (s(c, d) : Set V) := by simp
          rw [← heq] at h; simpa using h
        have hd : d = a ∨ d = b := by
          have h : d ∈ (s(c, d) : Set V) := by simp
          rw [← heq] at h; simpa using h
        rcases ha with rfl | rfl <;> rcases hb with hbc | hbd
        · rcases hd with rfl | rfl <;> simp [hbc]
        · simp [hbd]
        · simp [hbc, Sym2.eq_swap]
        · rcases hc with rfl | rfl <;> simp [hbd]
  · intro s hs
    rcases hE.mem_toFinset.mp hs with ⟨u, v, huv, rfl⟩
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, by ext x; simp⟩
  · intro _ _; rfl

/-- Effective coverage of vertex `v = σ.symm i` in a simple graph equals the number of neighbors
of `v` appearing strictly after position `i`. -/
theorem effCov_toHypergraph_eq_card_laterNeighbors [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : VertexOrdering G.toHypergraph) (i : Fin G.toHypergraph.order) :
    effCov G.toHypergraph σ i =
      ((G.neighborFinset (σ.symm i : V)).filter (fun w => i.1 < (σ ⟨w, trivial⟩).1)).card := by
  classical
  set v : V := (σ.symm i : V)
  have hne := toHypergraph_hasNonemptyEdges G
  rw [effCov_eq_ncard_coveredAt]
  let S : Finset V := (G.neighborFinset v).filter (fun w => i.1 < (σ ⟨w, trivial⟩).1)
  have himg : (fun w : V => ({v, w} : Set V)) '' (S : Set V) = coveredAt G.toHypergraph σ i := by
    ext e
    rw [mem_coveredAt_iff hne σ]
    simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
      SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hvw, hlt⟩, rfl⟩
      refine ⟨⟨v, w, hvw, rfl⟩, Set.mem_insert v {w}, fun j hj hje => ?_⟩
      rcases hje with h1 | h2
      · have hji : j = i := σ.symm.injective (Subtype.ext h1)
        exact absurd hji (ne_of_lt hj)
      · have hjw : j = σ ⟨w, trivial⟩ := by
          apply σ.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Subtype.ext h2
        have hjlt : j.1 < i.1 := hj
        rw [hjw] at hjlt
        omega
    · rintro ⟨⟨a, b, hab, rfl⟩, hmem, hmin⟩
      have hcase : ∃ w, G.Adj v w ∧ ({a, b} : Set V) = {v, w} := by
        rcases hmem with rfl | rfl
        · exact ⟨b, hab, rfl⟩
        · exact ⟨a, hab.symm, Set.pair_comm _ _⟩
      rcases hcase with ⟨w, hvw, heq⟩
      refine ⟨w, ⟨hvw, ?_⟩, heq.symm⟩
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq_i
      · have hmin_w := hmin (σ ⟨w, trivial⟩) (Fin.lt_def.mpr hlt)
        rw [Equiv.symm_apply_apply, heq] at hmin_w
        exact hmin_w (Set.mem_insert_of_mem v rfl)
      · have hwv : w = v := by
          have : σ ⟨w, trivial⟩ = i := Fin.ext heq_i
          have := congrArg (fun x => (σ.symm x : V)) this
          rwa [Equiv.symm_apply_apply] at this
        exact hvw.ne hwv.symm
  rw [← himg, ← Finset.coe_image, Set.ncard_coe_finset]
  exact Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq => by
    have h1 : G.Adj v w₁ :=
      (SimpleGraph.mem_neighborFinset G v w₁).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).1
    have hmem : w₁ ∈ ({v, w₂} : Set V) := heq ▸ Set.mem_insert_of_mem v rfl
    rcases hmem with rfl | rfl
    · exact absurd rfl h1.ne
    · rfl

/-- Swapping two non-adjacent vertices `v, w` where `N(v) ⊂neq N(w)`, `σ(v) < σ(w)`, and every
neighbor of `w` appears strictly after `v` strictly decreases the sum cover cost. -/
private theorem sumCoverCost_swap_strict_superset_neighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : VertexOrdering G.toHypergraph) {v w : V}
    (hlt : (σ ⟨v, trivial⟩).1 < (σ ⟨w, trivial⟩).1)
    (hnotadj : ¬ G.Adj v w)
    (hsub : G.neighborFinset v ⊂ G.neighborFinset w)
    (hafter : ∀ x ∈ G.neighborFinset w, (σ ⟨v, trivial⟩).1 < (σ ⟨x, trivial⟩).1) :
    sumCoverCost G.toHypergraph ((Equiv.swap (⟨v, trivial⟩ : ↥V(G.toHypergraph))
      ⟨w, trivial⟩).trans σ) < sumCoverCost G.toHypergraph σ := by
  classical
  let σ' : VertexOrdering G.toHypergraph :=
    (Equiv.swap (⟨v, trivial⟩ : ↥V(G.toHypergraph)) ⟨w, trivial⟩).trans σ
  have hne_vw : v ≠ w := fun h => by subst h; omega
  have hσ'_v : (σ' ⟨v, trivial⟩).1 = (σ ⟨w, trivial⟩).1 := by
    dsimp only [σ', Equiv.trans_apply]; rw [Equiv.swap_apply_left]
  have hσ'_w : (σ' ⟨w, trivial⟩).1 = (σ ⟨v, trivial⟩).1 := by
    dsimp only [σ', Equiv.trans_apply]; rw [Equiv.swap_apply_right]
  have hσ'_other : ∀ x : V, x ≠ v → x ≠ w → (σ' ⟨x, trivial⟩).1 = (σ ⟨x, trivial⟩).1 := by
    intro x hxv hxw
    have h1 : (⟨x, trivial⟩ : ↥V(G.toHypergraph)) ≠ ⟨v, trivial⟩ :=
      fun h => hxv (congrArg Subtype.val h)
    have h2 : (⟨x, trivial⟩ : ↥V(G.toHypergraph)) ≠ ⟨w, trivial⟩ :=
      fun h => hxw (congrArg Subtype.val h)
    dsimp only [σ', Equiv.trans_apply]; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let E_v : Finset (Sym2 V) := (G.neighborFinset v).image (fun x => s(v, x))
  let E_w_in : Finset (Sym2 V) := (G.neighborFinset v).image (fun x => s(w, x))
  let E_w_out : Finset (Sym2 V) :=
    (G.neighborFinset w \ G.neighborFinset v).image (fun x => s(w, x))
  let E_rest : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∉ e ∧ w ∉ e)
  have hpart : G.edgeFinset = E_v ∪ E_w_in ∪ E_w_out ∪ E_rest := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, E_v, E_w_in, E_w_out, E_rest,
        Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_filter,
        Sym2.mem_iff, not_or]
      constructor
      · intro hab
        by_cases hav : a = v
        · subst hav; left; left; left; exact ⟨b, hab, rfl⟩
        · by_cases hbv : b = v
          · subst hbv; left; left; left; exact ⟨a, hab.symm, Sym2.eq_swap⟩
          · by_cases haw : a = w
            · subst haw
              by_cases hvb : G.Adj v b
              · left; left; right; exact ⟨b, hvb, rfl⟩
              · left; right; exact ⟨b, ⟨hab, hvb⟩, rfl⟩
            · by_cases hbw : b = w
              · subst hbw
                by_cases hva : G.Adj v a
                · left; left; right; exact ⟨a, hva, Sym2.eq_swap⟩
                · left; right; exact ⟨a, ⟨hab.symm, hva⟩, Sym2.eq_swap⟩
              · right; exact ⟨hab, ⟨Ne.symm hav, Ne.symm hbv⟩, ⟨Ne.symm haw, Ne.symm hbw⟩⟩
      · rintro (((⟨x, hx, h⟩ | ⟨x, hx, h⟩) | ⟨x, ⟨hx, -⟩, h⟩) | ⟨hab, -⟩)
        · rw [← h]; exact hx
        · rw [← h]; exact (SimpleGraph.mem_neighborFinset G w x).mp (hsub.1 (by simpa using hx))
        · rw [← h]; exact hx
        · exact hab
  have hdisj_v_win : Disjoint E_v E_w_in := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y, -, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hvw, -⟩ | ⟨hvw, hxy⟩
    · exact hne_vw hvw.symm
    · have h1 : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp hx
      rw [← hvw] at h1
      exact hnotadj h1
  have hdisj_vw_wout : Disjoint (E_v ∪ E_w_in) E_w_out := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
    have hyw : G.Adj w y := (SimpleGraph.mem_neighborFinset G w y).mp (Finset.mem_sdiff.mp hy).1
    have hynv : ¬ G.Adj v y := fun h =>
      (Finset.mem_sdiff.mp hy).2 ((SimpleGraph.mem_neighborFinset G v y).mpr h)
    rcases Finset.mem_union.mp h1 with hv | hwin
    · rcases Finset.mem_image.mp hv with ⟨x, -, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvw, -⟩ | ⟨hvy, -⟩
      · exact hne_vw hvw
      · exact hnotadj (hvy ▸ hyw).symm
    · rcases Finset.mem_image.mp hwin with ⟨x, hx, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨-, hxy⟩ | ⟨hwy, -⟩
      · exact hynv (hxy ▸ (SimpleGraph.mem_neighborFinset G v x).mp hx)
      · exact hyw.ne hwy
  have hdisj_all_rest : Disjoint (E_v ∪ E_w_in ∪ E_w_out) E_rest := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have ⟨hv, hw⟩ := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · rcases Finset.mem_image.mp h1' with ⟨x, -, rfl⟩; exact hv (by simp)
      · rcases Finset.mem_image.mp h2' with ⟨x, -, rfl⟩; exact hw (by simp)
    · rcases Finset.mem_image.mp h3 with ⟨x, -, rfl⟩; exact hw (by simp)
  have hinj_pair : ∀ (z : V), Function.Injective (fun x : V => s(z, x)) := by
    intro z x y h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hsum_v : ∀ τ : VertexOrdering G.toHypergraph,
      ∑ e ∈ E_v, edgeCoverPos G.toHypergraph τ (e : Set V) =
      ∑ x ∈ G.neighborFinset v, (min (τ ⟨v, trivial⟩).1 (τ ⟨x, trivial⟩).1 + 1) := fun τ => by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj_pair v h)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp hx
    have hset : (s(v, x) : Set V) = {v, x} := by ext z; simp
    rw [hset, edgeCoverPos_toHypergraph_pair G τ hvx]
  have hsum_win : ∀ τ : VertexOrdering G.toHypergraph,
      ∑ e ∈ E_w_in, edgeCoverPos G.toHypergraph τ (e : Set V) =
      ∑ x ∈ G.neighborFinset v, (min (τ ⟨w, trivial⟩).1 (τ ⟨x, trivial⟩).1 + 1) := fun τ => by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj_pair w h)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hwx : G.Adj w x := (SimpleGraph.mem_neighborFinset G w x).mp (hsub.1 hx)
    have hset : (s(w, x) : Set V) = {w, x} := by ext z; simp
    rw [hset, edgeCoverPos_toHypergraph_pair G τ hwx]
  have hsum_wout : ∀ τ : VertexOrdering G.toHypergraph,
      ∑ e ∈ E_w_out, edgeCoverPos G.toHypergraph τ (e : Set V) =
      ∑ x ∈ G.neighborFinset w \ G.neighborFinset v,
        (min (τ ⟨w, trivial⟩).1 (τ ⟨x, trivial⟩).1 + 1) := fun τ => by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj_pair w h)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hwx : G.Adj w x := (SimpleGraph.mem_neighborFinset G w x).mp (Finset.mem_sdiff.mp hx).1
    have hset : (s(w, x) : Set V) = {w, x} := by ext z; simp
    rw [hset, edgeCoverPos_toHypergraph_pair G τ hwx]
  have hpair_eq :
      ∑ e ∈ E_v, edgeCoverPos G.toHypergraph σ' (e : Set V) +
      ∑ e ∈ E_w_in, edgeCoverPos G.toHypergraph σ' (e : Set V) =
      ∑ e ∈ E_v, edgeCoverPos G.toHypergraph σ (e : Set V) +
      ∑ e ∈ E_w_in, edgeCoverPos G.toHypergraph σ (e : Set V) := by
    rw [hsum_v σ', hsum_win σ', hsum_v σ, hsum_win σ, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun x hx => ?_
    · have hxv : x ≠ v := ((SimpleGraph.mem_neighborFinset G v x).mp hx).ne.symm
      have hxw : x ≠ w := ((SimpleGraph.mem_neighborFinset G w x).mp (hsub.1 hx)).ne.symm
      rw [hσ'_w, hσ'_other x hxv hxw]
    · have hxv : x ≠ v := ((SimpleGraph.mem_neighborFinset G v x).mp hx).ne.symm
      have hxw : x ≠ w := ((SimpleGraph.mem_neighborFinset G w x).mp (hsub.1 hx)).ne.symm
      rw [hσ'_v, hσ'_other x hxv hxw]
  have hrest_eq : ∑ e ∈ E_rest, edgeCoverPos G.toHypergraph σ' (e : Set V) =
      ∑ e ∈ E_rest, edgeCoverPos G.toHypergraph σ (e : Set V) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have ⟨heG, hnv, hnw⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      have hset : (s(a, b) : Set V) = {a, b} := by ext z; simp
      rw [hset, edgeCoverPos_toHypergraph_pair G σ' hab, edgeCoverPos_toHypergraph_pair G σ hab]
      have hav : a ≠ v := fun h => hnv (by simp [h])
      have hbv : b ≠ v := fun h => hnv (by simp [h])
      have haw : a ≠ w := fun h => hnw (by simp [h])
      have hbw : b ≠ w := fun h => hnw (by simp [h])
      rw [hσ'_other a hav haw, hσ'_other b hbv hbw]
  have hwout_lt : ∑ e ∈ E_w_out, edgeCoverPos G.toHypergraph σ' (e : Set V) <
      ∑ e ∈ E_w_out, edgeCoverPos G.toHypergraph σ (e : Set V) := by
    rw [hsum_wout σ', hsum_wout σ]
    have hne_sdiff : (G.neighborFinset w \ G.neighborFinset v).Nonempty :=
      Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hsub)
    refine Finset.sum_lt_sum_of_nonempty hne_sdiff fun x hx => ?_
    have hxw_mem : x ∈ G.neighborFinset w := (Finset.mem_sdiff.mp hx).1
    have hxv : x ≠ v := fun h =>
      hnotadj (h ▸ (SimpleGraph.mem_neighborFinset G w x).mp hxw_mem).symm
    have hxw : x ≠ w := ((SimpleGraph.mem_neighborFinset G w x).mp hxw_mem).ne.symm
    have hx_gt := hafter x hxw_mem
    rw [hσ'_w, hσ'_other x hxv hxw, min_eq_left (le_of_lt hx_gt)]
    omega
  rw [sumCoverCost_toHypergraph_eq_sum_edgeFinset G σ',
    sumCoverCost_toHypergraph_eq_sum_edgeFinset G σ, hpart,
    Finset.sum_union hdisj_all_rest, Finset.sum_union hdisj_vw_wout,
    Finset.sum_union hdisj_v_win,
    Finset.sum_union hdisj_all_rest, Finset.sum_union hdisj_vw_wout,
    Finset.sum_union hdisj_v_win]
  omega

end SimpleGraphOrderingHelpers

section PrefixLemma

/-- Helper for Lemma 4.7: constructs the copy-local reordering `σ'` that keeps the first `P.card`
slots of copy `c` inside `P`, places all `2 * n ^ q` vertices of `L^c` in the next `2 * n ^ q`
slots of copy `c`, and puts all remaining vertices of copy `c` in the trailing slots of copy `c`,
while leaving all other copies untouched. -/
private lemma exists_reordered_copy_ordering {n p q : ℕ} (hn : 2 ≤ n)
    (σ : VertexOrdering (disjointCopies n p q).toHypergraph) (c : Fin p)
    (copyPos : Finset (Fin (disjointCopies n p q).toHypergraph.order))
    (hcopyPos : copyPos = Finset.univ.image (fun v : BVertex n q => σ ⟨(c, v), trivial⟩))
    (hM : copyPos.card = (q + 4) * n ^ q)
    (P : Finset (BVertex n q))
    (hP_lt : P.card < n ^ q)
    (hP_notLeft : ∀ w ∈ P, ¬ w.isLeft)
    (hslot_lt_h_mem : ∀ m : Fin ((q + 4) * n ^ q), m.1 < P.card →
      (σ.symm ((Finset.orderIsoOfFin copyPos hM m).1) : Fin p × BVertex n q).2 ∈ P) :
    let slot : Fin ((q + 4) * n ^ q) → Fin (disjointCopies n p q).toHypergraph.order :=
      fun m => (Finset.orderIsoOfFin copyPos hM m).1
    ∃ (vAt : Fin ((q + 4) * n ^ q) → BVertex n q)
      (eqC : Fin ((q + 4) * n ^ q) ≃ BVertex n q)
      (σ' : VertexOrdering (disjointCopies n p q).toHypergraph),
      (∀ m, eqC m = vAt m) ∧
      (∀ m, m.1 < P.card → vAt m ∈ P) ∧
      (∀ m, P.card ≤ m.1 → m.1 < P.card + 2 * n ^ q → (vAt m).isLeft) ∧
      (∀ m, P.card + 2 * n ^ q ≤ m.1 → vAt m ∉ P ∧ ¬ (vAt m).isLeft) ∧
      (∀ i : Fin (disjointCopies n p q).toHypergraph.order,
        (σ.symm i : Fin p × BVertex n q).1 ≠ c → σ'.symm i = σ.symm i) ∧
      (∀ m, (σ'.symm (slot m) : Fin p × BVertex n q) = (c, vAt m)) ∧
      (∀ x : Fin p × BVertex n q, x.1 ≠ c → σ' ⟨x, trivial⟩ = σ ⟨x, trivial⟩) ∧
      (∀ v : BVertex n q, σ' ⟨(c, v), trivial⟩ = slot (eqC.symm v)) := by
  classical
  let G := disjointCopies n p q
  let ordC : Fin ((q + 4) * n ^ q) ≃o copyPos := Finset.orderIsoOfFin copyPos hM
  let slot : Fin ((q + 4) * n ^ q) → Fin G.toHypergraph.order := fun m => (ordC m).1
  have hslot_mem : ∀ m, (σ.symm (slot m) : Fin p × BVertex n q).1 = c := by
    intro m
    have hmem : (ordC m).1 ∈ Finset.univ.image (fun v : BVertex n q => σ ⟨(c, v), trivial⟩) :=
      hcopyPos ▸ (ordC m).2
    rcases Finset.mem_image.mp hmem with ⟨v, -, hv⟩
    change (σ.symm (ordC m).1 : Fin p × BVertex n q).1 = c
    rw [← hv, Equiv.symm_apply_apply]
  let h := P.card
  have hh_lt' : h < n ^ q := hP_lt
  let Lfin : Finset (BVertex n q) := Finset.univ.filter (fun v => v.isLeft)
  have hLfin_card : Lfin.card = 2 * n ^ q := by
    rw [← Set.ncard_coe_finset]
    convert leftSet_ncard n q
    ext v
    simp only [Lfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_leftSet_iff]
  have hPL_disj : Disjoint P Lfin := by
    rw [Finset.disjoint_left]
    intro v hvP hvL
    exact hP_notLeft v hvP (Finset.mem_filter.mp hvL).2
  have h_le_M : h + 2 * n ^ q ≤ (q + 4) * n ^ q := by
    have hpow : 1 ≤ n ^ q := Nat.one_le_pow q n (by omega)
    nlinarith
  let restFin : Finset (BVertex n q) := Finset.univ \ (P ∪ Lfin)
  have hrest_card : restFin.card = (q + 4) * n ^ q - (h + 2 * n ^ q) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, BVertex_card,
      Finset.card_union_of_disjoint hPL_disj, hLfin_card]
  let eL : Fin (2 * n ^ q) ≃ { v : BVertex n q // v ∈ Lfin } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hLfin_card])).symm
  let eR : Fin ((q + 4) * n ^ q - (h + 2 * n ^ q)) ≃ { v : BVertex n q // v ∈ restFin } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let vAt : Fin ((q + 4) * n ^ q) → BVertex n q := fun m =>
    if hm1 : m.1 < h then (σ.symm (slot m) : Fin p × BVertex n q).2
    else if hm2 : m.1 < h + 2 * n ^ q then (eL ⟨m.1 - h, by omega⟩).1
    else (eR ⟨m.1 - (h + 2 * n ^ q), by have := m.2; omega⟩).1
  have hvAt_inj : Function.Injective vAt := by
    intro m₁ m₂ heq
    dsimp only [vAt] at heq
    by_cases h11 : m₁.1 < h <;> by_cases h21 : m₂.1 < h
    · simp only [h11, h21, ↓reduceDIte] at heq
      have hpair : (σ.symm (slot m₁) : Fin p × BVertex n q) =
          (σ.symm (slot m₂) : Fin p × BVertex n q) :=
        Prod.ext ((hslot_mem m₁).trans (hslot_mem m₂).symm) heq
      exact ordC.injective (Subtype.ext (σ.symm.injective (Subtype.ext hpair)))
    · simp only [h11, h21, ↓reduceDIte] at heq
      have hp1 : (σ.symm (slot m₁) : Fin p × BVertex n q).2 ∈ P := hslot_lt_h_mem m₁ h11
      split_ifs at heq with h22
      · exact absurd (heq ▸ (eL _).2) (Finset.disjoint_left.mp hPL_disj hp1)
      · exact absurd (Finset.mem_union_left Lfin hp1) (Finset.mem_sdiff.mp (heq ▸ (eR _).2)).2
    · simp only [h11, h21, ↓reduceDIte] at heq
      have hp2 : (σ.symm (slot m₂) : Fin p × BVertex n q).2 ∈ P := hslot_lt_h_mem m₂ h21
      split_ifs at heq with h12
      · exact absurd (heq.symm ▸ (eL _).2) (Finset.disjoint_left.mp hPL_disj hp2)
      · exact absurd (Finset.mem_union_left Lfin hp2) (Finset.mem_sdiff.mp (heq.symm ▸ (eR _).2)).2
    · simp only [h11, h21, ↓reduceDIte] at heq
      by_cases h12 : m₁.1 < h + 2 * n ^ q <;> by_cases h22 : m₂.1 < h + 2 * n ^ q
      · simp only [h12, h22, ↓reduceDIte] at heq
        have hidx := congrArg Fin.val (eL.injective (Subtype.ext heq))
        dsimp at hidx; exact Fin.ext (by omega)
      · simp only [h12, h22, ↓reduceDIte] at heq
        exact absurd (Finset.mem_union_right P (eL _).2) (Finset.mem_sdiff.mp (heq ▸ (eR _).2)).2
      · simp only [h12, h22, ↓reduceDIte] at heq
        exact absurd (Finset.mem_union_right P (eL _).2)
          (Finset.mem_sdiff.mp (heq.symm ▸ (eR _).2)).2
      · simp only [h12, h22, ↓reduceDIte] at heq
        have hidx := congrArg Fin.val (eR.injective (Subtype.ext heq))
        dsimp at hidx; exact Fin.ext (by omega)
  let eqC : Fin ((q + 4) * n ^ q) ≃ BVertex n q :=
    Equiv.ofBijective vAt ((Fintype.bijective_iff_injective_and_card vAt).mpr
      ⟨hvAt_inj, by rw [Fintype.card_fin, BVertex_card]⟩)
  let permV : ↥V(G.toHypergraph) ≃ ↥V(G.toHypergraph) :=
    { toFun := fun x =>
        if hx : x.1.1 = c then
          let m : Fin ((q + 4) * n ^ q) :=
            ordC.symm ⟨σ x, by
              rw [hcopyPos, Finset.mem_image]
              refine ⟨x.1.2, Finset.mem_univ _, ?_⟩
              congr 1; exact Subtype.ext (Prod.ext hx.symm rfl)⟩
          ⟨(c, eqC m), trivial⟩
        else x
      invFun := fun y =>
        if hy : y.1.1 = c then σ.symm (slot (eqC.symm y.1.2)) else y
      left_inv := fun x => by
        by_cases hx : x.1.1 = c
        · simp only [hx, ↓reduceDIte, Equiv.symm_apply_apply]
          have hx_mem : σ x ∈ copyPos := by
            rw [hcopyPos, Finset.mem_image]
            refine ⟨x.1.2, Finset.mem_univ _, ?_⟩
            congr 1; exact Subtype.ext (Prod.ext hx.symm rfl)
          have hslot_eq : slot (ordC.symm ⟨σ x, hx_mem⟩) = σ x :=
            congrArg Subtype.val (ordC.apply_symm_apply ⟨σ x, hx_mem⟩)
          rw [hslot_eq, Equiv.symm_apply_apply]
        · simp only [hx, ↓reduceDIte]
      right_inv := fun y => by
        by_cases hy : y.1.1 = c
        · simp only [hy, ↓reduceDIte]
          have hfst : (σ.symm (slot (eqC.symm y.1.2)) : Fin p × BVertex n q).1 = c := hslot_mem _
          simp only [hfst, ↓reduceDIte, Equiv.apply_symm_apply]
          apply Subtype.ext
          apply Prod.ext hy.symm
          dsimp only
          have hord_eq : ∀ hmem, ordC.symm ⟨slot (eqC.symm y.1.2), hmem⟩ = eqC.symm y.1.2 :=
            fun hmem => ordC.injective (Subtype.ext
              (congrArg Subtype.val (ordC.apply_symm_apply ⟨slot (eqC.symm y.1.2), hmem⟩)))
          rw [hord_eq, Equiv.apply_symm_apply]
        · simp only [hy, ↓reduceDIte] }
  let σ' : VertexOrdering G.toHypergraph := permV.symm.trans σ
  refine ⟨vAt, eqC, σ', fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    dsimp only [vAt, h]
    simp only [hm, ↓reduceDIte]
    exact hslot_lt_h_mem m hm
  · intro m hm1 hm2
    have hnot1 : ¬ m.1 < P.card := by omega
    dsimp only [vAt, h]
    simp only [hnot1, hm2, ↓reduceDIte]
    exact (Finset.mem_filter.mp (eL _).2).2
  · intro m hm
    have hnot1 : ¬ m.1 < P.card := by omega
    have hnot2 : ¬ m.1 < P.card + 2 * n ^ q := by omega
    dsimp only [vAt, h]
    simp only [hnot1, hnot2, ↓reduceDIte]
    have hmem := (Finset.mem_sdiff.mp
      (eR ⟨m.1 - (h + 2 * n ^ q), by have := m.2; omega⟩).2).2
    refine ⟨fun hp => hmem (Finset.mem_union_left Lfin hp), fun hL =>
      hmem (Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩))⟩
  · intro i hi
    dsimp only [σ', Equiv.symm_trans_apply, Equiv.symm_symm, permV, Equiv.coe_fn_mk]
    simp only [hi, ↓reduceDIte]
  · intro m
    dsimp only [σ', Equiv.symm_trans_apply, Equiv.symm_symm, permV, Equiv.coe_fn_mk]
    have hfst : (σ.symm (slot m) : Fin p × BVertex n q).1 = c := hslot_mem m
    change (if hx : (σ.symm (slot m) : Fin p × BVertex n q).1 = c then _ else _ :
      ↥V(G.toHypergraph)).1 = (c, vAt m)
    simp only [hfst, ↓reduceDIte, Equiv.apply_symm_apply]
    congr 1
    have hord_eq : ∀ hmem, ordC.symm ⟨(copyPos.orderIsoOfFin hM m).1, hmem⟩ = m := fun hmem =>
      ordC.injective (Subtype.ext
        (congrArg Subtype.val (ordC.apply_symm_apply ⟨(copyPos.orderIsoOfFin hM m).1, hmem⟩)))
    rw [hord_eq]
    rfl
  · intro x hx
    dsimp only [σ', Equiv.trans_apply, permV, Equiv.coe_fn_symm_mk]
    simp only [hx, ↓reduceDIte]
  · intro v
    dsimp only [σ', Equiv.trans_apply, permV, Equiv.coe_fn_symm_mk]
    simp only [↓reduceDIte, Equiv.apply_symm_apply]
    rfl

/-- Helper for Lemma 4.7: in Case 2 (`u₀ < v` for every non-top right vertex `v` and strictly fewer
than `n^q` vertices of `R_q^c` precede `u₀`), all vertices of `L^c` must precede every vertex of
copy `c` outside `P ∪ L^c`. -/
private lemma prefix_case2_all_left_before_rest {n p q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    {σ : VertexOrdering (disjointCopies n p q).toHypergraph}
    (hσ : IsMinSumSetCover (disjointCopies n p q).toHypergraph σ) (c : Fin p)
    (u₀ : BVertex n q) (hu₀L : u₀.isLeft)
    (hu₀_min : ∀ x' ∈ Finset.univ.filter (fun v : BVertex n q => v.isLeft),
      (σ ⟨(c, u₀), trivial⟩).1 ≤ (σ ⟨(c, x'), trivial⟩).1)
    (hcase1 : ∀ v : BVertex n q, ¬ v.isLeft → ¬ v.isRightTop →
      (σ ⟨(c, u₀), trivial⟩).1 ≤ (σ ⟨(c, v), trivial⟩).1)
    (hh_lt : (Finset.univ.filter (fun w : BVertex n q =>
      w.isRightTop ∧ (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1)).card < n ^ q) :
    ∀ u x : BVertex n q, u.isLeft → ¬ x.isLeft →
      (¬ x.isRightTop ∨ ∃ u' : BVertex n q, u'.isLeft ∧
        (σ ⟨(c, u'), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1) →
      (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1 := by
  classical
  let G := disjointCopies n p q
  have hV := toHypergraph_finite_vertexSet G
  have hne := toHypergraph_hasNonemptyEdges G
  let P : Finset (BVertex n q) :=
    Finset.univ.filter (fun w : BVertex n q =>
      w.isRightTop ∧ (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1)
  have hP_notLeft : ∀ w ∈ P, ¬ w.isLeft := fun w hw =>
    BVertex.not_isLeft_of_isRightTop (Finset.mem_filter.mp hw).2.1
  by_contra hnot2
  push Not at hnot2
  rcases hnot2 with ⟨u_bad, x_bad, hu_badL, hx_badL, hx_notP, hbad_le⟩
  let copyPos : Finset (Fin G.toHypergraph.order) :=
    Finset.univ.image (fun v : BVertex n q => σ ⟨(c, v), trivial⟩)
  have hM : copyPos.card = (q + 4) * n ^ q := by
    rw [Finset.card_image_of_injective Finset.univ (fun v₁ v₂ h =>
      congrArg Prod.snd (congrArg Subtype.val (σ.injective h))), Finset.card_univ, BVertex_card]
  let ordC : Fin ((q + 4) * n ^ q) ≃o copyPos := Finset.orderIsoOfFin copyPos hM
  let slot : Fin ((q + 4) * n ^ q) → Fin G.toHypergraph.order := fun m => (ordC m).1
  have hslot_strictMono : StrictMono slot := fun _ _ h => ordC.strictMono h
  have hslot_mem : ∀ m, (σ.symm (slot m) : Fin p × BVertex n q).1 = c := by
    intro m
    rcases Finset.mem_image.mp (ordC m).2 with ⟨v, -, hv⟩
    change (σ.symm (ordC m).1 : Fin p × BVertex n q).1 = c
    rw [← hv, Equiv.symm_apply_apply]
  let h := P.card
  have hh_lt' : h < n ^ q := hh_lt
  let Lfin : Finset (BVertex n q) := Finset.univ.filter (fun v => v.isLeft)
  have hLfin_card : Lfin.card = 2 * n ^ q := by
    rw [← Set.ncard_coe_finset]
    convert leftSet_ncard n q
    ext v
    simp only [Lfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_leftSet_iff]
  have hPL_disj : Disjoint P Lfin := by
    rw [Finset.disjoint_left]
    intro v hvP hvL
    exact hP_notLeft v hvP (Finset.mem_filter.mp hvL).2
  have h_le_M : h + 2 * n ^ q ≤ (q + 4) * n ^ q := by
    have hpow : 1 ≤ n ^ q := Nat.one_le_pow q n (by omega)
    nlinarith
  have hlt_u0_iff : ∀ v : BVertex n q,
      (σ ⟨(c, v), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1 ↔ v ∈ P := by
    intro v
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      refine ⟨?_, hlt⟩
      by_contra hnotTop
      by_cases hvL : v.isLeft
      · have := hu₀_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvL⟩)
        omega
      · have := hcase1 v hvL hnotTop
        omega
    · exact And.right
  have hu₀_slot : slot ⟨h, by omega⟩ = σ ⟨(c, u₀), trivial⟩ := by
    have hmem_u₀ : σ ⟨(c, u₀), trivial⟩ ∈ copyPos :=
      Finset.mem_image_of_mem _ (Finset.mem_univ u₀)
    let m₀ : Fin ((q + 4) * n ^ q) := ordC.symm ⟨σ ⟨(c, u₀), trivial⟩, hmem_u₀⟩
    have hm₀_slot : slot m₀ = σ ⟨(c, u₀), trivial⟩ :=
      congrArg Subtype.val (ordC.apply_symm_apply _)
    have hm₀_eq : m₀.1 = h := by
      have hcard_lt : (Finset.univ.filter (fun m : Fin ((q + 4) * n ^ q) => m < m₀)).card =
          m₀.1 := by
        have hbij : Finset.univ.filter (fun m : Fin ((q + 4) * n ^ q) => m < m₀) =
            (Finset.range m₀.1).attach.image
              (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) m₀.2⟩) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hm; exact ⟨m.1, hm, rfl⟩
          · rintro ⟨a, ha, hma⟩; have := congrArg Fin.val hma; dsimp at this; omega
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hcard_P : (Finset.univ.filter (fun m : Fin ((q + 4) * n ^ q) => m < m₀)).card =
          P.card := by
        refine Finset.card_bij (fun m _ => (σ.symm (slot m) : Fin p × BVertex n q).2) ?_ ?_ ?_
        · intro m hm
          have hlt_m : slot m < slot m₀ := hslot_strictMono (Finset.mem_filter.mp hm).2
          rw [hm₀_slot] at hlt_m
          rw [← hlt_u0_iff]
          have hpair : (c, (σ.symm (slot m) : Fin p × BVertex n q).2) =
              (σ.symm (slot m) : Fin p × BVertex n q) := Prod.ext (hslot_mem m).symm rfl
          have hsub_eq : (⟨(c, (σ.symm (slot m) : Fin p × BVertex n q).2), trivial⟩ :
              ↥V(G.toHypergraph)) = σ.symm (slot m) := Subtype.ext hpair
          rw [hsub_eq, Equiv.apply_symm_apply]
          exact hlt_m
        · intro m₁ _ m₂ _ heq
          have h1 : (σ.symm (slot m₁) : Fin p × BVertex n q) =
              (σ.symm (slot m₂) : Fin p × BVertex n q) :=
            Prod.ext ((hslot_mem m₁).trans (hslot_mem m₂).symm) heq
          exact ordC.injective (Subtype.ext (σ.symm.injective (Subtype.ext h1)))
        · intro w hwP
          have hw_mem : σ ⟨(c, w), trivial⟩ ∈ copyPos :=
            Finset.mem_image_of_mem _ (Finset.mem_univ w)
          let m := ordC.symm ⟨σ ⟨(c, w), trivial⟩, hw_mem⟩
          have hm_slot : slot m = σ ⟨(c, w), trivial⟩ :=
            congrArg Subtype.val (ordC.apply_symm_apply _)
          refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [← ordC.lt_iff_lt]
            change slot m < slot m₀
            rw [hm_slot, hm₀_slot]
            exact (hlt_u0_iff w).mpr hwP
          · rw [hm_slot, Equiv.symm_apply_apply]
      rw [← hcard_lt, hcard_P]
    have hm₀_fin : m₀ = ⟨h, by omega⟩ := Fin.ext hm₀_eq
    rw [← hm₀_fin, hm₀_slot]
  let X : Finset (BVertex n q) :=
    (Finset.univ.filter (fun m : Fin ((q + 4) * n ^ q) => m.1 < h + 2 * n ^ q)).image
      (fun m => (σ.symm (slot m) : Fin p × BVertex n q).2)
  have hX_card : X.card = h + 2 * n ^ q := by
    rw [Finset.card_image_of_injective]
    · have hbij : Finset.univ.filter (fun m : Fin ((q + 4) * n ^ q) => m.1 < h + 2 * n ^ q) =
          (Finset.range (h + 2 * n ^ q)).attach.image
            (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) h_le_M⟩) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hm; exact ⟨m.1, hm, rfl⟩
        · rintro ⟨a, ha, hma⟩; have := congrArg Fin.val hma; dsimp at this; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    · intro m₁ m₂ heq
      have h1 : (σ.symm (slot m₁) : Fin p × BVertex n q) =
          (σ.symm (slot m₂) : Fin p × BVertex n q) :=
        Prod.ext ((hslot_mem m₁).trans (hslot_mem m₂).symm) heq
      exact ordC.injective (Subtype.ext (σ.symm.injective (Subtype.ext h1)))
  have hP_sub_X : P ⊆ X := by
    intro w hwP
    have hw_mem : σ ⟨(c, w), trivial⟩ ∈ copyPos := Finset.mem_image_of_mem _ (Finset.mem_univ w)
    let m := ordC.symm ⟨σ ⟨(c, w), trivial⟩, hw_mem⟩
    have hm_slot : slot m = σ ⟨(c, w), trivial⟩ := congrArg Subtype.val (ordC.apply_symm_apply _)
    have hm_lt : m < ⟨h, by omega⟩ := by
      rw [← ordC.lt_iff_lt]
      change slot m < slot ⟨h, by omega⟩
      rw [hm_slot, hu₀_slot]
      exact (hlt_u0_iff w).mpr hwP
    refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have : m.1 < h := hm_lt; omega
    · rw [hm_slot, Equiv.symm_apply_apply]
  have hL_not_sub_X : ¬ leftSet n q ⊆ (X : Set (BVertex n q)) := by
    intro hLsub
    have hLfin_sub : Lfin ⊆ X := fun u hu =>
      Finset.mem_coe.mp (hLsub (mem_leftSet_iff.mpr (Finset.mem_filter.mp hu).2))
    have hPL_sub : P ∪ Lfin ⊆ X := Finset.union_subset hP_sub_X hLfin_sub
    have hPL_eq : P ∪ Lfin = X :=
      Finset.eq_of_subset_of_card_le hPL_sub (by
        rw [Finset.card_union_of_disjoint hPL_disj, hLfin_card, hX_card])
    have hx_not_P : x_bad ∉ P := by
      intro hxP
      have hxP' := Finset.mem_filter.mp hxP
      rcases hx_notP with hnotTop | ⟨u', hu'L, hu'_lt⟩
      · exact hnotTop hxP'.2.1
      · have := hu₀_min u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'L⟩)
        omega
    have hx_not_X : x_bad ∉ X := by
      rw [← hPL_eq, Finset.mem_union]
      rintro (hxP | hxL)
      · exact hx_not_P hxP
      · exact hx_badL (Finset.mem_filter.mp hxL).2
    have hu_in_X : u_bad ∈ X := hLfin_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_badL⟩)
    rcases Finset.mem_image.mp hu_in_X with ⟨m_u, hm_u, hmu_eq⟩
    have hx_mem : σ ⟨(c, x_bad), trivial⟩ ∈ copyPos :=
      Finset.mem_image_of_mem _ (Finset.mem_univ x_bad)
    let m_x := ordC.symm ⟨σ ⟨(c, x_bad), trivial⟩, hx_mem⟩
    have hmx_slot : slot m_x = σ ⟨(c, x_bad), trivial⟩ :=
      congrArg Subtype.val (ordC.apply_symm_apply _)
    have hmu_slot : slot m_u = σ ⟨(c, u_bad), trivial⟩ := by
      apply σ.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext (Prod.ext (hslot_mem m_u) hmu_eq)
    have hmx_le : m_x ≤ m_u := by
      rw [← ordC.le_iff_le]
      change slot m_x ≤ slot m_u
      rw [hmx_slot, hmu_slot]
      exact hbad_le
    have hmx_lt : m_x.1 < h + 2 * n ^ q := lt_of_le_of_lt hmx_le (Finset.mem_filter.mp hm_u).2
    apply hx_not_X
    refine Finset.mem_image.mpr ⟨m_x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmx_lt⟩, ?_⟩
    rw [hmx_slot, Equiv.symm_apply_apply]
  have hX_not_vc : ¬ (BGraph n q).IsVertexCover (X : Set (BVertex n q)) := by
    intro hvc
    have hge := BGraph_vertexCover_not_superset_leftSet n q hq hvc hL_not_sub_X
    rw [Set.ncard_coe_finset, hX_card] at hge
    omega
  have hslot_lt_h_mem : ∀ m : Fin ((q + 4) * n ^ q), m.1 < h →
      (σ.symm (slot m) : Fin p × BVertex n q).2 ∈ P := by
    intro m hm
    rw [← hlt_u0_iff]
    have hlt_m : slot m < slot ⟨h, by omega⟩ := hslot_strictMono (Fin.lt_def.mpr hm)
    rw [hu₀_slot] at hlt_m
    have hsub_eq : (⟨(c, (σ.symm (slot m) : Fin p × BVertex n q).2), trivial⟩ :
        ↥V(G.toHypergraph)) = σ.symm (slot m) :=
      Subtype.ext (Prod.ext (hslot_mem m).symm rfl)
    rw [hsub_eq, Equiv.apply_symm_apply]
    exact hlt_m
  obtain ⟨vAt, eqC, σ', heqC, hvAt_P, hvAt_L, hvAt_rest, hσ'_symm_other, hσ'_symm_slot,
      hσ'_apply_other, hσ'_apply_c⟩ :=
    exists_reordered_copy_ordering hn σ c copyPos rfl hM P hh_lt hP_notLeft hslot_lt_h_mem
  have hvAt_symm : ∀ w : BVertex n q, vAt (eqC.symm w) = w := fun w => by
    rw [← heqC, eqC.apply_symm_apply]
  have heqC_symm_P : ∀ w ∈ P, (eqC.symm w).1 < h := by
    intro w hwP
    by_contra hge; push Not at hge
    by_cases hlt2 : (eqC.symm w).1 < h + 2 * n ^ q
    · exact hP_notLeft w hwP (hvAt_symm w ▸ hvAt_L _ hge hlt2)
    · exact (hvAt_rest _ (by omega)).1 (hvAt_symm w ▸ hwP)
  have heqC_symm_L : ∀ u : BVertex n q, u.isLeft →
      h ≤ (eqC.symm u).1 ∧ (eqC.symm u).1 < h + 2 * n ^ q := by
    intro u huL
    have huL' : (vAt (eqC.symm u)).isLeft := by rw [hvAt_symm]; exact huL
    constructor
    · by_contra hlt; push Not at hlt
      exact hP_notLeft u (hvAt_symm u ▸ hvAt_P _ hlt) huL
    · by_contra hge; push Not at hge
      exact (hvAt_rest _ hge).2 huL'
  have hcov_u0 : effCov G.toHypergraph σ (slot ⟨h, by omega⟩) = geomSum n q - h := by
    rw [effCov_toHypergraph_eq_card_laterNeighbors, hu₀_slot, Equiv.symm_apply_apply]
    have hdeg : (G.neighborFinset (c, u₀)).card = geomSum n q := by
      change G.degree (c, u₀) = geomSum n q
      dsimp only [G]; rw [disjointCopies_degree]
      cases u₀ with
      | left x b => exact BGraph_degree_left n q x b
      | right0 _ _ => cases hu₀L
      | rightPos _ _ => cases hu₀L
    have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset (c, u₀))
      (p := fun w => (σ ⟨(c, u₀), trivial⟩).1 < (σ ⟨w, trivial⟩).1)
    have hle_eq : (G.neighborFinset (c, u₀)).filter
        (fun w => ¬ (σ ⟨(c, u₀), trivial⟩).1 < (σ ⟨w, trivial⟩).1) =
        P.image (fun w => (c, w)) := by
      ext ⟨c', w⟩
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, G, disjointCopies_adj_iff,
        not_lt, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, hadj⟩, hle⟩
        have hne_wu : w ≠ u₀ := hadj.ne.symm
        have hlt : (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1 :=
          lt_of_le_of_ne hle fun heq =>
            hne_wu (congrArg Prod.snd (congrArg Subtype.val (σ.injective (Fin.ext heq))))
        exact ⟨w, (hlt_u0_iff w).mp hlt, rfl, rfl⟩
      · rintro ⟨w', hw'P, rfl, rfl⟩
        have h1 := Finset.mem_filter.mp hw'P
        refine ⟨⟨rfl, ?_⟩, le_of_lt h1.2.2⟩
        cases u₀ with
        | left x b =>
          cases w' with
          | left _ _ => cases h1.2.1
          | right0 _ _ => cases h1.2.1
          | rightPos i y =>
            have hi : i = ⟨q - 1, by omega⟩ := Fin.ext (by
              have : i.1 + 1 = q := h1.2.1; dsimp; omega)
            rw [hi]
            exact BGraph_adj_left_top hq x y b
        | right0 _ _ => cases hu₀L
        | rightPos _ _ => cases hu₀L
    rw [hle_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      hdeg] at hpart
    change ((G.neighborFinset (c, u₀)).filter
      (fun w => (σ ⟨(c, u₀), trivial⟩).1 < (σ ⟨w, trivial⟩).1)).card = geomSum n q - P.card
    omega
  have hpos_2nq : 0 < 2 * n ^ q := by
    have := Nat.one_le_pow q n (by omega); omega
  let lastLIdx : Fin ((q + 4) * n ^ q) := ⟨h + 2 * n ^ q - 1, by omega⟩
  let k : ℕ := (slot lastLIdx).1 + 1
  have hcov_outside : ∀ i : Fin G.toHypergraph.order,
      (σ.symm i : Fin p × BVertex n q).1 ≠ c →
      effCov G.toHypergraph σ' i = effCov G.toHypergraph σ i := by
    intro i hi
    rw [effCov_toHypergraph_eq_card_laterNeighbors, effCov_toHypergraph_eq_card_laterNeighbors,
      hσ'_symm_other i hi]
    congr 1
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine and_congr_right fun hadj => ?_
    dsimp only [G] at hadj
    rw [disjointCopies_adj_iff] at hadj
    have hw_ne : w.1 ≠ c := by rw [← hadj.1]; exact hi
    rw [hσ'_apply_other w hw_ne]
  have hcov'_zero_of_ge : ∀ m : Fin ((q + 4) * n ^ q), h + 2 * n ^ q ≤ m.1 →
      effCov G.toHypergraph σ' (slot m) = 0 := by
    intro m hm_ge
    rw [effCov_toHypergraph_eq_card_laterNeighbors, hσ'_symm_slot m,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨c', u⟩ hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    dsimp only [G] at hu; rw [disjointCopies_adj_iff] at hu
    rcases hu with ⟨rfl, hadj⟩
    have hvm_notL : ¬ (vAt m).isLeft := (hvAt_rest m hm_ge).2
    have huL : u.isLeft := by
      by_contra huNotL
      exact BGraph_not_adj_right_right hvm_notL huNotL hadj
    rw [hσ'_apply_c u, not_lt]
    have hmu_lt : (eqC.symm u).1 < h + 2 * n ^ q := (heqC_symm_L u huL).2
    exact le_of_lt (hslot_strictMono (Fin.lt_def.mpr (by omega)))
  have hcov_lt : ∀ i : Fin G.toHypergraph.order, i.1 < k →
      effCov G.toHypergraph σ i ≤ effCov G.toHypergraph σ' i := by
    intro i hi
    by_cases hci : (σ.symm i : Fin p × BVertex n q).1 = c
    · have hi_mem : i ∈ copyPos := by
        rw [Finset.mem_image]
        refine ⟨(σ.symm i : Fin p × BVertex n q).2, Finset.mem_univ _, ?_⟩
        have hsub : (⟨(c, (σ.symm i : Fin p × BVertex n q).2), trivial⟩ :
            ↥V(G.toHypergraph)) = σ.symm i := Subtype.ext (Prod.ext hci.symm rfl)
        rw [hsub, Equiv.apply_symm_apply]
      let m := ordC.symm ⟨i, hi_mem⟩
      have hm_slot : slot m = i := congrArg Subtype.val (ordC.apply_symm_apply _)
      have hm_le : m ≤ lastLIdx := by
        rw [← ordC.le_iff_le]
        change slot m ≤ slot lastLIdx
        rw [hm_slot]
        exact Fin.le_def.mpr (by omega)
      have hm_lt : m.1 < h + 2 * n ^ q := by
        have : m.1 ≤ h + 2 * n ^ q - 1 := hm_le; omega
      rw [← hm_slot]
      by_cases hm_h : m.1 < h
      · have hwP : vAt m ∈ P := hvAt_P m hm_h
        have hwTop : (vAt m).isRightTop := (Finset.mem_filter.mp hwP).2.1
        have hcov'_eq : effCov G.toHypergraph σ' (slot m) = 2 * n ^ q := by
          rw [effCov_toHypergraph_eq_card_laterNeighbors, hσ'_symm_slot m]
          have hall : (G.neighborFinset (c, vAt m)).filter
              (fun w => (slot m).1 < (σ' ⟨w, trivial⟩).1) = G.neighborFinset (c, vAt m) := by
            rw [Finset.filter_eq_self]
            intro ⟨c', u⟩ hu
            rw [SimpleGraph.mem_neighborFinset] at hu
            dsimp only [G] at hu; rw [disjointCopies_adj_iff] at hu
            rcases hu with ⟨rfl, hadj⟩
            have huL : u.isLeft := by
              by_contra hnotL
              exact BGraph_not_adj_right_right (hP_notLeft _ hwP) hnotL hadj
            rw [hσ'_apply_c u]
            have hmu : h ≤ (eqC.symm u).1 := (heqC_symm_L u huL).1
            exact hslot_strictMono (Fin.lt_def.mpr (by omega))
          rw [hall]
          change G.degree (c, vAt m) = 2 * n ^ q
          dsimp only [G]; rw [disjointCopies_degree]
          cases hv : vAt m with
          | left _ _ => rw [hv] at hwTop; cases hwTop
          | right0 _ _ => rw [hv] at hwTop; cases hwTop
          | rightPos idx y =>
            rw [hv] at hwTop
            have hidx : idx = ⟨q - 1, by omega⟩ := Fin.ext (by
              have : idx.1 + 1 = q := hwTop; dsimp; omega)
            rw [hidx]
            exact BGraph_degree_top n q hq y
        rw [hcov'_eq]
        have hle_deg := effCov_le_degree hV hne σ (slot m)
        rw [toHypergraph_degree_eq] at hle_deg
        dsimp only [G] at hle_deg; rw [disjointCopies_degree] at hle_deg
        exact hle_deg.trans (BGraph_degree_le_top n q hn _)
      · have hvL : (vAt m).isLeft := hvAt_L m (by omega) hm_lt
        have hcov'_eq : effCov G.toHypergraph σ' (slot m) = geomSum n q - h := by
          rw [effCov_toHypergraph_eq_card_laterNeighbors, hσ'_symm_slot m]
          have hdeg : (G.neighborFinset (c, vAt m)).card = geomSum n q := by
            change G.degree (c, vAt m) = geomSum n q
            dsimp only [G]; rw [disjointCopies_degree]
            cases hv : vAt m with
            | left x b => exact BGraph_degree_left n q x b
            | right0 _ _ => rw [hv] at hvL; cases hvL
            | rightPos _ _ => rw [hv] at hvL; cases hvL
          have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset (c, vAt m))
            (p := fun w => (slot m).1 < (σ' ⟨w, trivial⟩).1)
          have hle_eq : (G.neighborFinset (c, vAt m)).filter
              (fun w => ¬ (slot m).1 < (σ' ⟨w, trivial⟩).1) =
              P.image (fun w => (c, w)) := by
            ext ⟨c', w⟩
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, G,
              disjointCopies_adj_iff, not_lt, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨rfl, hadj⟩, hle⟩
              rw [hσ'_apply_c w] at hle
              have hmw_le : eqC.symm w ≤ m := ordC.le_iff_le.mp hle
              have hw_notL : ¬ w.isLeft := fun hwL => BGraph_not_adj_of_isLeft hvL hwL hadj
              have hmw_lt_h : (eqC.symm w).1 < h := by
                by_contra hge_h
                push Not at hge_h
                have hmw_lt : (eqC.symm w).1 < h + 2 * n ^ q := by
                  have : (eqC.symm w).1 ≤ m.1 := hmw_le; omega
                exact hw_notL (hvAt_symm w ▸ hvAt_L (eqC.symm w) hge_h hmw_lt)
              have hwP : w ∈ P := hvAt_symm w ▸ hvAt_P (eqC.symm w) hmw_lt_h
              exact ⟨w, hwP, rfl, rfl⟩
            · rintro ⟨w', hw'P, rfl, rfl⟩
              have hw'Top : w'.isRightTop := (Finset.mem_filter.mp hw'P).2.1
              refine ⟨⟨rfl, ?_⟩, ?_⟩
              · cases hv : vAt m with
                | left x b =>
                  cases w' with
                  | left _ _ => cases hw'Top
                  | right0 _ _ => cases hw'Top
                  | rightPos idx y =>
                    have hidx : idx = ⟨q - 1, by omega⟩ := Fin.ext (by
                      have : idx.1 + 1 = q := hw'Top; dsimp; omega)
                    rw [hidx]
                    exact BGraph_adj_left_top hq x y b
                | right0 _ _ => rw [hv] at hvL; cases hvL
                | rightPos _ _ => rw [hv] at hvL; cases hvL
              · rw [hσ'_apply_c w']
                have hmw'_lt : (eqC.symm w').1 < h := heqC_symm_P w' hw'P
                exact le_of_lt (hslot_strictMono (Fin.lt_def.mpr (by omega)))
          rw [hle_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
            hdeg] at hpart
          change ((G.neighborFinset (c, vAt m)).filter
            (fun w => (slot m).1 < (σ' ⟨w, trivial⟩).1)).card = geomSum n q - P.card
          omega
        rw [hcov'_eq, ← hcov_u0]
        have hanti := effCov_antitone_of_isMinSumSetCover hV hne hσ
        have hle_slot : (slot ⟨h, by omega⟩).1 ≤ (slot m).1 :=
          le_of_lt_or_eq (by
            rcases lt_or_eq_of_le (show h ≤ m.1 by omega) with hlt' | heq'
            · left; exact hslot_strictMono (Fin.lt_def.mpr hlt')
            · right; exact congrArg (fun x => (slot x).1) (Fin.ext heq'))
        exact hanti hle_slot
    · rw [hcov_outside i hci]
  have hcov_ge : ∀ i : Fin G.toHypergraph.order, k ≤ i.1 →
      effCov G.toHypergraph σ' i ≤ effCov G.toHypergraph σ i := by
    intro i hi
    by_cases hci : (σ.symm i : Fin p × BVertex n q).1 = c
    · have hi_mem : i ∈ copyPos := by
        rw [Finset.mem_image]
        refine ⟨(σ.symm i : Fin p × BVertex n q).2, Finset.mem_univ _, ?_⟩
        have hsub : (⟨(c, (σ.symm i : Fin p × BVertex n q).2), trivial⟩ :
            ↥V(G.toHypergraph)) = σ.symm i := Subtype.ext (Prod.ext hci.symm rfl)
        rw [hsub, Equiv.apply_symm_apply]
      let m := ordC.symm ⟨i, hi_mem⟩
      have hm_slot : slot m = i := congrArg Subtype.val (ordC.apply_symm_apply _)
      have hm_gt : lastLIdx < m := by
        rw [← ordC.lt_iff_lt]
        change slot lastLIdx < slot m
        rw [hm_slot]
        exact Fin.lt_def.mpr (by omega)
      have hm_ge : h + 2 * n ^ q ≤ m.1 := by have : h + 2 * n ^ q - 1 < m.1 := hm_gt; omega
      rw [← hm_slot, hcov'_zero_of_ge m hm_ge]
      exact Nat.zero_le _
    · rw [hcov_outside i hci]
  have hne_eff : effCov G.toHypergraph σ' ≠ effCov G.toHypergraph σ := by
    intro heq_fn
    apply hX_not_vc
    intro a b hab
    by_contra hnot
    push Not at hnot
    have haX : a ∉ X := fun h => hnot.1 (Finset.mem_coe.mpr h)
    have hbX : b ∉ X := fun h => hnot.2 (Finset.mem_coe.mpr h)
    have ha_mem : σ ⟨(c, a), trivial⟩ ∈ copyPos := Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have hb_mem : σ ⟨(c, b), trivial⟩ ∈ copyPos := Finset.mem_image_of_mem _ (Finset.mem_univ b)
    let ma := ordC.symm ⟨σ ⟨(c, a), trivial⟩, ha_mem⟩
    let mb := ordC.symm ⟨σ ⟨(c, b), trivial⟩, hb_mem⟩
    have hma_slot : slot ma = σ ⟨(c, a), trivial⟩ :=
      congrArg Subtype.val (ordC.apply_symm_apply _)
    have hmb_slot : slot mb = σ ⟨(c, b), trivial⟩ :=
      congrArg Subtype.val (ordC.apply_symm_apply _)
    have hma_ge : h + 2 * n ^ q ≤ ma.1 := by
      by_contra hlt; push Not at hlt
      apply haX
      refine Finset.mem_image.mpr ⟨ma, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      rw [hma_slot, Equiv.symm_apply_apply]
    have hmb_ge : h + 2 * n ^ q ≤ mb.1 := by
      by_contra hlt; push Not at hlt
      apply hbX
      refine Finset.mem_image.mpr ⟨mb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      rw [hmb_slot, Equiv.symm_apply_apply]
    have hmin_contra : ∀ x y : BVertex n q, (BGraph n q).Adj x y →
        ∀ mx : Fin ((q + 4) * n ^ q),
        h + 2 * n ^ q ≤ mx.1 → slot mx = σ ⟨(c, x), trivial⟩ →
        (σ ⟨(c, x), trivial⟩).1 < (σ ⟨(c, y), trivial⟩).1 → False := by
      intro x y hxy mx hmx_ge hmx_slot hxy_lt
      have hcov_pos : 0 < effCov G.toHypergraph σ (slot mx) := by
        rw [effCov_toHypergraph_eq_card_laterNeighbors, hmx_slot, Equiv.symm_apply_apply,
          Finset.card_pos]
        refine ⟨(c, y), Finset.mem_filter.mpr ⟨?_, hxy_lt⟩⟩
        rw [SimpleGraph.mem_neighborFinset]
        dsimp only [G]
        exact disjointCopies_adj_iff.mpr ⟨rfl, hxy⟩
      have hcov'_zero : effCov G.toHypergraph σ' (slot mx) = 0 :=
        hcov'_zero_of_ge mx hmx_ge
      have hsame := congrFun heq_fn (slot mx)
      omega
    have hne_ab : a ≠ b := hab.ne
    have hne_pos : (σ ⟨(c, a), trivial⟩).1 ≠ (σ ⟨(c, b), trivial⟩).1 := fun heq =>
      hne_ab (congrArg Prod.snd (congrArg Subtype.val (σ.injective (Fin.ext heq))))
    rcases lt_or_gt_of_ne hne_pos with hlt | hgt
    · exact hmin_contra a b hab ma hma_ge hma_slot hlt
    · exact hmin_contra b a hab.symm mb hmb_ge hmb_slot hgt
  have hlt_cost : sumCoverCost G.toHypergraph σ' < sumCoverCost G.toHypergraph σ := by
    rw [sumCoverCost_eq_sum_effCov, sumCoverCost_eq_sum_effCov]
    exact weighted_sum_gt_of_prefix_le_suffix_ge_of_ne
      (effCov G.toHypergraph σ) (effCov G.toHypergraph σ')
      (by rw [sum_effCov_eq_size hV hne σ, sum_effCov_eq_size hV hne σ'])
      k hcov_lt hcov_ge (Function.ne_iff.mp hne_eff.symm)
  have hopt := hσ.le σ'
  dsimp only [G] at hlt_cost
  omega

/-- **Lemma 4.7 (`lem:prefix-1`, `main.tex:732-781`)**: in any minimum sum vertex cover `σ` of
`G_{p, q}` (`2 ≤ n`, `1 ≤ q`), for every copy `c : Fin p`, the induced subsequence `σ^c` starts
with either all of `R_q^c`, or a proper (possibly empty) subset of `R_q^c` followed by all of
`L^c`. -/
theorem isMinSumSetCover_disjointCopies_prefix {n p q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    {σ : VertexOrdering (disjointCopies n p q).toHypergraph}
    (hσ : IsMinSumSetCover (disjointCopies n p q).toHypergraph σ) (c : Fin p) :
    (∀ w x : BVertex n q, w.isRightTop → ¬ x.isRightTop →
      (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1) ∨
    (∀ u x : BVertex n q, u.isLeft → ¬ x.isLeft →
      (¬ x.isRightTop ∨ ∃ u' : BVertex n q, u'.isLeft ∧
        (σ ⟨(c, u'), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1) →
      (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1) := by
  classical
  let G := disjointCopies n p q
  have hL_ne : (Finset.univ.filter (fun v : BVertex n q => v.isLeft)).Nonempty :=
    ⟨BVertex.left (fun _ => ⟨0, by omega⟩) 0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, BVertex.isLeft_left _ _⟩⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun v : BVertex n q => v.isLeft))
      (fun u => (σ ⟨(c, u), trivial⟩).1) hL_ne
  have hu₀L : u₀.isLeft := (Finset.mem_filter.mp hu₀_mem).2
  have hno_R_after_nonTop : ∀ v w : BVertex n q, ¬ v.isLeft → ¬ v.isRightTop → w.isRightTop →
      (σ ⟨(c, v), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1 →
      (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, v), trivial⟩).1 := by
    intro v w hvL hvTop hwTop hv_lt
    by_contra hnot
    push Not at hnot
    have hne_vw : v ≠ w := fun h => hvTop (h ▸ hwTop)
    have hlt_vw : (σ ⟨(c, v), trivial⟩).1 < (σ ⟨(c, w), trivial⟩).1 :=
      lt_of_le_of_ne hnot fun heq =>
        hne_vw (congrArg Prod.snd (congrArg Subtype.val (σ.injective (Fin.ext heq))))
    have hnotadj : ¬ G.Adj (c, v) (c, w) := by
      dsimp only [G]; rw [disjointCopies_adj_iff]
      intro h
      have hwL : ¬ w.isLeft := BVertex.not_isLeft_of_isRightTop hwTop
      exact BGraph_not_adj_right_right hvL hwL h.2
    have hN_w : G.neighborFinset (c, w) =
        (Finset.univ.filter (fun u : BVertex n q => u.isLeft)).image (fun u => (c, u)) := by
      ext ⟨c', u⟩
      simp only [SimpleGraph.mem_neighborFinset, G, disjointCopies_adj_iff, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      cases w with
      | left _ _ => cases hwTop
      | right0 _ _ => cases hwTop
      | rightPos i y =>
        have hi : i = ⟨q - 1, by omega⟩ := Fin.ext (by
          have : i.1 + 1 = q := hwTop; dsimp; omega)
        rw [hi]
        constructor
        · rintro ⟨rfl, hadj⟩
          cases u with
          | left x b => exact ⟨.left x b, trivial, rfl, rfl⟩
          | right0 _ _ => exact absurd hadj (BGraph_not_adj_right_right id id)
          | rightPos _ _ => exact absurd hadj (BGraph_not_adj_right_right id id)
        · rintro ⟨u', hu'L, rfl, rfl⟩
          cases u' with
          | left x b => exact ⟨rfl, (BGraph_adj_left_top hq x y b).symm⟩
          | right0 _ _ => cases hu'L
          | rightPos _ _ => cases hu'L
    have hsub : G.neighborFinset (c, v) ⊂ G.neighborFinset (c, w) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro ⟨c', u⟩ hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        dsimp only [G] at hu; rw [disjointCopies_adj_iff] at hu
        rw [hN_w, Finset.mem_image]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hu.1 rfl⟩
        by_contra huL
        exact BGraph_not_adj_right_right hvL huL hu.2
      · intro heq
        have hcard := congrArg Finset.card heq
        change G.degree (c, v) = G.degree (c, w) at hcard
        dsimp only [G] at hcard
        rw [disjointCopies_degree, disjointCopies_degree] at hcard
        have hw_deg : (BGraph n q).degree w = 2 * n ^ q := by
          cases w with
          | left _ _ => cases hwTop
          | right0 _ _ => cases hwTop
          | rightPos i y =>
            have hi : i = ⟨q - 1, by omega⟩ := Fin.ext (by
              have : i.1 + 1 = q := hwTop; dsimp; omega)
            rw [hi]
            exact BGraph_degree_top n q hq y
        have hv_lt_deg : (BGraph n q).degree v < 2 * n ^ q := by
          cases v with
          | left _ _ => exact absurd trivial hvL
          | right0 x b =>
            rw [BGraph_degree_right0]
            have : 1 ≤ n ^ q := Nat.one_le_pow q n (by omega)
            omega
          | rightPos i y =>
            rw [BGraph_degree_rightPos]
            have hilt : i.1 + 1 < q := by
              have hne' : i.1 + 1 ≠ q := hvTop
              have := i.2; omega
            have hpow : n ^ (i.1 + 1) < n ^ q := Nat.pow_lt_pow_right (by omega) hilt
            omega
        omega
    have hafter : ∀ x ∈ G.neighborFinset (c, w), (σ ⟨(c, v), trivial⟩).1 < (σ ⟨x, trivial⟩).1 := by
      intro x hx
      rw [hN_w, Finset.mem_image] at hx
      rcases hx with ⟨u, hu, rfl⟩
      exact lt_of_lt_of_le hv_lt (hu₀_min u hu)
    have hlt_cost := sumCoverCost_swap_strict_superset_neighbors G σ hlt_vw hnotadj hsub hafter
    have hopt := hσ.le ((Equiv.swap ⟨(c, v), trivial⟩ ⟨(c, w), trivial⟩).trans σ)
    dsimp only [G] at hlt_cost
    omega
  by_cases hcase1 : ∃ v : BVertex n q, ¬ v.isLeft ∧ ¬ v.isRightTop ∧
      (σ ⟨(c, v), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1
  · left
    rcases hcase1 with ⟨v₀, hv₀L, hv₀Top, hv₀_lt⟩
    intro w x hwTop hxTop
    by_cases hxL : x.isLeft
    · have hw_lt_v0 := hno_R_after_nonTop v₀ w hv₀L hv₀Top hwTop hv₀_lt
      have hu₀_le := hu₀_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩)
      omega
    · by_cases hx_lt : (σ ⟨(c, x), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1
      · exact hno_R_after_nonTop x w hxL hxTop hwTop hx_lt
      · have hw_lt_v0 := hno_R_after_nonTop v₀ w hv₀L hv₀Top hwTop hv₀_lt
        omega
  · push Not at hcase1
    let P : Finset (BVertex n q) :=
      Finset.univ.filter (fun w : BVertex n q =>
        w.isRightTop ∧ (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1)
    have hP_card_le : P.card ≤ n ^ q := by
      have hsub : (P : Set (BVertex n q)) ⊆ topSet n q := fun w hw =>
        mem_topSet_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2.1
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, topSet_ncard n q hq] at hle
      exact hle
    by_cases hfull : P.card = n ^ q
    · left
      have hP_eq : (P : Set (BVertex n q)) = topSet n q := by
        refine Set.eq_of_subset_of_ncard_le (fun w hw =>
          mem_topSet_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2.1) ?_ (Set.toFinite _)
        rw [Set.ncard_coe_finset, topSet_ncard n q hq, hfull]
      intro w x hwTop hxTop
      have hwP : w ∈ P := Finset.mem_coe.mp (hP_eq.symm ▸ mem_topSet_iff.mpr hwTop)
      have hw_lt : (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, u₀), trivial⟩).1 :=
        (Finset.mem_filter.mp hwP).2.2
      by_cases hxL : x.isLeft
      · have hu₀_le := hu₀_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩)
        omega
      · have := hcase1 x hxL hxTop
        omega
    · right
      exact prefix_case2_all_left_before_rest hn hq hσ c u₀ hu₀L hu₀_min hcase1
        (lt_of_le_of_ne hP_card_le hfull)

end PrefixLemma

end Papers.arxiv_2605_21920
