/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20018.Defs
public import Papers.arxiv_2608_20018.Multidigraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Trail Cover Accounting (`lem:pair-component-accounting`) and Eulerian OPT (`lem:eulerian-optimum`)

This module proves:
- `FinMultidigraph.trailCoverNum_of_isWeaklyConnected`: `τ(G) = max(β(G), 1)` for weakly connected
  nonempty finite directed multigraphs;
- `FinMultidigraph.trailCoverNum_eq_sum_weakComponents` and
  `FinMultidigraph.card_openTrails_in_component`: Lemma 5.5 (`lem:pair-component-accounting`,
  Gallant–Maier–Storer 1980);
- `deBruijnSubgraph` and `eulerian_optimum`: Lemma 2.3 (`lem:eulerian-optimum`, Pevzner 1989).

## Main definitions

- `Papers.arxiv_2608_20018.FinMultidigraph.componentOpenTrails`:
  the open trails of a cover `C` lying inside a given weak component `E'`.
- `Papers.arxiv_2608_20018.deBruijnSubgraph`:
  the de Bruijn edge-subgraph `𝒢(S)` of a `k`-SCS instance `S`.
- `Papers.arxiv_2608_20018.spellDeBruijnTrail`:
  spells a chain of length-`k` de Bruijn edges into a string.

## Main results

- `Papers.arxiv_2608_20018.FinMultidigraph.trailCoverNum_of_isWeaklyConnected`:
  `τ(G) = max(β(G), 1)` on weakly connected nonempty directed multigraphs.
- `Papers.arxiv_2608_20018.FinMultidigraph.trailCoverNum_eq_sum_weakComponents`:
  Lemma `lem:pair-component-accounting`, part 1 (`τ(G) = ∑_j max(β_j, 1)`).
- `Papers.arxiv_2608_20018.FinMultidigraph.card_openTrails_in_component`:
  Lemma `lem:pair-component-accounting`, part 2 (exactly `β_j` open trails of `C` in `H_j`).
- `Papers.arxiv_2608_20018.eulerian_optimum`:
  Lemma `lem:eulerian-optimum` (`OPT(S) = |S| + k - 1` when `𝒢(S)` is balanced and weakly
  connected).
-/

public section

namespace Papers.arxiv_2608_20018

namespace FinMultidigraph

section TrailCoverDecomposition

variable {V E : Type*}

/-- Every list over `E ⊕ ι` decomposes into maximal nonempty contiguous runs of `Sum.inl _`
elements, whose count is at most the number of `Sum.inr _` separators (plus `1` if the list starts
with `Sum.inl`). -/
private theorem exists_runs_of_sum_list {ι : Type*} :
    ∀ (L : List (E ⊕ ι)),
      ∃ R : List (List E),
        (∀ r ∈ R, r ≠ []) ∧
        R.flatten = L.filterMap Sum.getLeft? ∧
        (∀ r ∈ R, r.map Sum.inl <:+: L) ∧
        R.length ≤ L.countP Sum.isRight +
          (match L with | Sum.inl _ :: _ => 1 | _ => 0) ∧
        (∀ e xs, L = Sum.inl e :: xs →
          ∃ r₀ rs, R = r₀ :: rs ∧ r₀.map Sum.inl <+: L)
  | [] => ⟨[], fun _ h ↦ absurd h List.not_mem_nil, rfl, fun _ h ↦ absurd h List.not_mem_nil,
      by simp, fun _ _ h ↦ by cases h⟩
  | Sum.inr j :: xs => by
    obtain ⟨R, hne, hflat, hinf, hlen, _⟩ := exists_runs_of_sum_list xs
    refine ⟨R, hne, by rw [hflat]; rfl,
      fun r hr ↦ (hinf r hr).trans (List.suffix_cons (Sum.inr j) xs).isInfix, ?_,
      fun _ _ h ↦ by cases h⟩
    cases xs with
    | nil => simp only [List.countP_cons, List.countP_nil, Sum.isRight_inr, ↓reduceIte] at hlen ⊢
             omega
    | cons y ys =>
      cases y <;> simp only [List.countP_cons, Sum.isRight_inr, Sum.isRight_inl,
        Bool.false_eq_true, ↓reduceIte] at hlen ⊢ <;> omega
  | Sum.inl e :: xs => by
    obtain ⟨R, hne, hflat, hinf, hlen, hhead⟩ := exists_runs_of_sum_list xs
    cases xs with
    | nil =>
      refine ⟨[[e]], by simp, by simp, fun r hr ↦ ?_, by simp, ?_⟩
      · rw [List.mem_singleton.mp hr]
        exact List.infix_refl _
      · intro e' xs' h
        cases h
        exact ⟨[e], [], rfl, ⟨[], rfl⟩⟩
    | cons y ys =>
      cases y with
      | inr j =>
        refine ⟨[e] :: R, ?_, by simp [hflat], ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact List.cons_ne_nil _ _
          · exact hne r hr
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨[], Sum.inr j :: ys, rfl⟩
          · exact (hinf r hr).trans (List.suffix_cons (Sum.inl e) _).isInfix
        · simp only [List.length_cons, List.countP_cons, Sum.isRight_inl, Sum.isRight_inr,
            Bool.false_eq_true, ↓reduceIte] at hlen ⊢
          omega
        · intro e' xs' h
          cases h
          exact ⟨[e], R, rfl, ⟨Sum.inr j :: ys, rfl⟩⟩
      | inl e' =>
        obtain ⟨r₀, rs, rfl, hpref⟩ := hhead e' ys rfl
        refine ⟨(e :: r₀) :: rs, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact List.cons_ne_nil _ _
          · exact hne r (List.mem_cons_of_mem r₀ hr)
        · simp only [List.flatten_cons, List.cons_append] at hflat ⊢
          rw [hflat]
          simp
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · obtain ⟨t, ht⟩ := hpref
            exact ⟨[], t, by simpa using congrArg (List.cons (Sum.inl e)) ht⟩
          · exact (hinf r (List.mem_cons_of_mem r₀ hr)).trans
              (List.suffix_cons (Sum.inl e) _).isInfix
        · simp only [List.length_cons, List.countP_cons, Sum.isRight_inl,
            Bool.false_eq_true, ↓reduceIte] at hlen ⊢
          omega
        · intro e'' xs'' h
          cases h
          obtain ⟨t, ht⟩ := hpref
          exact ⟨e :: r₀, rs, rfl, ⟨t, by simpa using congrArg (List.cons (Sum.inl e)) ht⟩⟩

/-- For a weakly connected, nonempty finite directed multigraph `G`, `τ(G) = max(β(G), 1)`. -/
theorem trailCoverNum_of_isWeaklyConnected (G : FinMultidigraph V E)
    (hconn : G.IsWeaklyConnected) (hne : G.edges.Nonempty) :
    G.trailCoverNum = max G.posImbalance 1 := by
  classical
  apply le_antisymm
  · by_cases hβ : G.posImbalance = 0
    · rw [hβ, max_eq_right (Nat.zero_le 1)]
      have hbal : G.IsBalanced := G.isBalanced_iff_posImbalance_eq_zero.mpr hβ
      obtain ⟨T, hT, _, hcov⟩ := G.exists_eulerTour hbal hconn hne
      have hTC : G.IsTrailCover {T} := by
        rw [G.isTrailCover_iff]
        refine ⟨fun P hP ↦ (Finset.mem_singleton.mp hP) ▸ hT,
          fun P hP Q hQ hPQ ↦ absurd ((Finset.mem_singleton.mp hP).trans
            (Finset.mem_singleton.mp hQ).symm) hPQ,
          fun e he ↦ ⟨T, Finset.mem_singleton_self T, hcov e he⟩⟩
      exact (G.trailCoverNum_le_card hTC).trans (by simp)
    · have hβ_pos : 0 < G.posImbalance := Nat.pos_of_ne_zero hβ
      rw [max_eq_left hβ_pos]
      let posList : List V := G.vertices.toList.flatMap fun v ↦
        List.replicate (G.outDeg v - G.inDeg v) v
      let negList : List V := G.vertices.toList.flatMap fun v ↦
        List.replicate (G.inDeg v - G.outDeg v) v
      have hpos_len : posList.length = G.posImbalance := by
        rw [G.posImbalance_eq_sum]
        simp [posList, List.length_flatMap]
      have hneg_len : negList.length = G.posImbalance := by
        rw [G.posImbalance_eq_negImbalance, G.negImbalance_eq_sum]
        simp [negList, List.length_flatMap]
      have hpos_count : ∀ v : V, posList.count v = G.outDeg v - G.inDeg v := by
        intro v
        have h1 : posList.count v =
            ∑ u ∈ G.vertices, (List.replicate (G.outDeg u - G.inDeg u) u).count v := by
          unfold posList
          rw [List.count_flatMap]
          simp [Function.comp_def]
        have h2 : ∑ u ∈ G.vertices, (List.replicate (G.outDeg u - G.inDeg u) u).count v =
            ∑ u ∈ G.vertices, (if u = v then G.outDeg u - G.inDeg u else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, List.count_replicate]
        rw [h1, h2, Finset.sum_ite_eq']
        split_ifs with hv
        · rfl
        · rw [G.outDeg_eq_zero_of_not_mem hv, G.inDeg_eq_zero_of_not_mem hv]
          rfl
      have hneg_count : ∀ v : V, negList.count v = G.inDeg v - G.outDeg v := by
        intro v
        have h1 : negList.count v =
            ∑ u ∈ G.vertices, (List.replicate (G.inDeg u - G.outDeg u) u).count v := by
          unfold negList
          rw [List.count_flatMap]
          simp [Function.comp_def]
        have h2 : ∑ u ∈ G.vertices, (List.replicate (G.inDeg u - G.outDeg u) u).count v =
            ∑ u ∈ G.vertices, (if u = v then G.inDeg u - G.outDeg u else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, List.count_replicate]
        rw [h1, h2, Finset.sum_ite_eq']
        split_ifs with hv
        · rfl
        · rw [G.outDeg_eq_zero_of_not_mem hv, G.inDeg_eq_zero_of_not_mem hv]
          rfl
      let auxSrc : Fin G.posImbalance → V := fun i ↦ negList[i.val]'(by omega)
      let auxTgt : Fin G.posImbalance → V := fun i ↦ posList[i.val]'(by omega)
      let Gplus : FinMultidigraph V (E ⊕ Fin G.posImbalance) :=
        { edges := G.edges.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ : Finset (Fin G.posImbalance)).map ⟨Sum.inr, Sum.inr_injective⟩
          src := Sum.elim G.src auxSrc
          tgt := Sum.elim G.tgt auxTgt }
      have hdisj_edges : Disjoint (G.edges.map ⟨Sum.inl, Sum.inl_injective⟩)
          ((Finset.univ : Finset (Fin G.posImbalance)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
        cases h
      have hcard_fin : ∀ (f : Fin G.posImbalance → V) (L : List V)
          (hL : L.length = G.posImbalance)
          (hf : ∀ i : Fin G.posImbalance, f i = L[i.val]'(by omega)) (v : V),
          (Finset.univ.filter fun i : Fin G.posImbalance ↦ f i = v).card = L.count v := by
        intro f L hL hf v
        have hmap : L = (List.finRange G.posImbalance).map f := by
          apply List.ext_getElem (by simp [hL])
          intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          exact (hf ⟨i, by omega⟩).symm
        rw [hmap, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
        have hfin : (Finset.univ.filter fun i : Fin G.posImbalance ↦ f i = v) =
            ((List.finRange G.posImbalance).filter fun i ↦ decide (f i = v)).toFinset := by
          ext i
          simp
        have heq_f : (fun i : Fin G.posImbalance ↦ (f i == v)) =
            (fun i : Fin G.posImbalance ↦ decide (f i = v)) := by
          funext i
          by_cases h : f i = v <;> simp [h]
        rw [Function.comp_def, heq_f, hfin,
          List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      have hbal_plus : Gplus.IsBalanced := by
        rw [Gplus.isBalanced_iff]
        intro v
        have hout_plus : Gplus.outDeg v = G.outDeg v + (G.inDeg v - G.outDeg v) := by
          rw [Gplus.outDeg_eq_card_filter]
          simp only [Gplus, Finset.filter_union]
          rw [Finset.card_union_of_disjoint
            (hdisj_edges.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          congr 1
          · rw [Finset.filter_map, Finset.card_map, G.outDeg_eq_card_filter]
            rfl
          · rw [Finset.filter_map, Finset.card_map]
            have h := (hcard_fin auxSrc negList hneg_len (fun _ ↦ rfl) v).trans (hneg_count v)
            convert h using 2
            ext i
            simp
        have hin_plus : Gplus.inDeg v = G.inDeg v + (G.outDeg v - G.inDeg v) := by
          rw [Gplus.inDeg_eq_card_filter]
          simp only [Gplus, Finset.filter_union]
          rw [Finset.card_union_of_disjoint
            (hdisj_edges.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          congr 1
          · rw [Finset.filter_map, Finset.card_map, G.inDeg_eq_card_filter]
            rfl
          · rw [Finset.filter_map, Finset.card_map]
            have h := (hcard_fin auxTgt posList hpos_len (fun _ ↦ rfl) v).trans (hpos_count v)
            convert h using 2
            ext i
            simp
        rw [hout_plus, hin_plus]
        omega
      have hauxSrc_mem : ∀ i : Fin G.posImbalance, auxSrc i ∈ G.vertices := by
        intro i
        have hmem : auxSrc i ∈ negList := List.getElem_mem _
        obtain ⟨u, hu, hrep⟩ := List.mem_flatMap.mp hmem
        rw [(List.mem_replicate.mp hrep).2]
        exact Finset.mem_toList.mp hu
      have hauxTgt_mem : ∀ i : Fin G.posImbalance, auxTgt i ∈ G.vertices := by
        intro i
        have hmem : auxTgt i ∈ posList := List.getElem_mem _
        obtain ⟨u, hu, hrep⟩ := List.mem_flatMap.mp hmem
        rw [(List.mem_replicate.mp hrep).2]
        exact Finset.mem_toList.mp hu
      have hV_plus : Gplus.vertices = G.vertices := by
        ext v
        rw [Gplus.mem_vertices_iff]
        constructor
        · rintro ⟨x, hx, hinc⟩
          simp only [Gplus, Finset.mem_union, Finset.mem_map] at hx
          rcases hx with ⟨e, he, rfl⟩ | ⟨i, _, rfl⟩
          · exact G.mem_vertices_iff.mpr ⟨e, he, hinc⟩
          · rcases hinc with rfl | rfl
            · exact hauxSrc_mem i
            · exact hauxTgt_mem i
        · intro hv
          obtain ⟨e, he, hinc⟩ := G.mem_vertices_iff.mp hv
          exact ⟨Sum.inl e,
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, he, rfl⟩), hinc⟩
      have hconn_plus : Gplus.IsWeaklyConnected := by
        rw [Gplus.isWeaklyConnected_iff]
        rw [G.isWeaklyConnected_iff] at hconn
        refine ⟨hV_plus.symm ▸ hconn.1, fun u hu v hv ↦ ?_⟩
        rw [hV_plus] at hu hv
        exact G.weakReach_of_map Gplus
          (fun e he ↦ ⟨Sum.inl e, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, he, rfl⟩),
            rfl, rfl⟩)
          (hconn.2 u hu v hv)
      have hne_plus : Gplus.edges.Nonempty := by
        obtain ⟨e, he⟩ := hne
        exact ⟨Sum.inl e, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, he, rfl⟩)⟩
      obtain ⟨T, hT, hcl, hcov⟩ := Gplus.exists_eulerTour hbal_plus hconn_plus hne_plus
      rw [Gplus.isTrail_iff] at hT
      let sep : E ⊕ Fin G.posImbalance := Sum.inr ⟨0, hβ_pos⟩
      have hsep_mem : sep ∈ T :=
        hcov sep (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨⟨0, hβ_pos⟩, Finset.mem_univ _, rfl⟩))
      obtain ⟨A, B, hTAB⟩ := List.append_of_mem hsep_mem
      let Trot : List (E ⊕ Fin G.posImbalance) := sep :: (B ++ A)
      have hTrot_perm : Trot.Perm T := by
        have h1 : (A ++ sep :: B).Perm (sep :: B ++ A) := List.perm_append_comm
        simpa [Trot, hTAB] using h1.symm
      have hTrot_nd : Trot.Nodup := hTrot_perm.nodup_iff.mpr hT.2.1
      have hTrot_chain : Trot.IsChain (fun a b ↦ Gplus.tgt a = Gplus.src b) := by
        have hT_c := hT.2.2.2
        rw [hTAB] at hT_c
        have hcA : A.IsChain (fun a b ↦ Gplus.tgt a = Gplus.src b) := hT_c.left_of_append
        have hcB : (sep :: B).IsChain (fun a b ↦ Gplus.tgt a = Gplus.src b) := hT_c.right_of_append
        have hBA : ((sep :: B) ++ A).IsChain (fun a b ↦ Gplus.tgt a = Gplus.src b) := by
          refine List.IsChain.append hcB hcA ?_
          intro x hx y hy
          cases A with
          | nil => cases hy
          | cons a as =>
            rw [Option.mem_def, List.head?_cons] at hy
            have hya : a = y := Option.some.inj hy
            subst hya
            obtain ⟨w, hws, hwe⟩ := Gplus.isClosedTrail_iff.mp hcl
            have hT_head : T.head? = some a := by rw [hTAB]; rfl
            have hT_last : T.getLast? = some x := by
              rw [hTAB, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
              exact Option.mem_def.mp hx
            have h1 : Gplus.src a = w :=
              Gplus.trailStart_unique (Gplus.isTrailStart_iff.mpr ⟨a, hT_head, rfl⟩) hws
            have h2 : Gplus.tgt x = w :=
              Gplus.trailEnd_unique (Gplus.isTrailEnd_iff.mpr ⟨x, hT_last, rfl⟩) hwe
            exact h2.trans h1.symm
        simpa [Trot] using hBA
      obtain ⟨runs, hruns_ne, hruns_flat, hruns_inf, hruns_len_bound, _⟩ :=
        exists_runs_of_sum_list Trot
      have hflat_nd : runs.flatten.Nodup := by
        rw [hruns_flat]
        exact hTrot_nd.filterMap fun a b c ha hb ↦ by
          cases a <;> cases b <;> simp at ha hb
          exact congrArg Sum.inl (ha.trans hb.symm)
      have hruns_len : runs.length ≤ G.posImbalance := by
        have h1 : runs.length ≤ Trot.countP Sum.isRight := by
          refine hruns_len_bound.trans ?_
          change Trot.countP Sum.isRight + 0 ≤ Trot.countP Sum.isRight
          omega
        have hcnt : Trot.countP Sum.isRight = G.posImbalance := by
          rw [List.countP_eq_length_filter]
          have hfin : (Trot.filter Sum.isRight).toFinset =
              (Finset.univ : Finset (Fin G.posImbalance)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
            ext x
            simp only [List.mem_toFinset, List.mem_filter, Finset.mem_map, Finset.mem_univ,
              Function.Embedding.coeFn_mk, true_and]
            constructor
            · rintro ⟨_, hx⟩
              cases x with
              | inl _ => simp at hx
              | inr j => exact ⟨j, rfl⟩
            · rintro ⟨j, rfl⟩
              refine ⟨hTrot_perm.mem_iff.mpr (hcov (Sum.inr j)
                (Finset.mem_union_right _
                  (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩))), rfl⟩
          have := List.toFinset_card_of_nodup (hTrot_nd.filter Sum.isRight)
          rw [← this, hfin, Finset.card_map, Finset.card_fin]
        omega
      have hTC : G.IsTrailCover runs.toFinset := by
        rw [G.isTrailCover_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro r hr
          have hr' : r ∈ runs := List.mem_toFinset.mp hr
          have hinf : r.map Sum.inl <:+: Trot := hruns_inf r hr'
          rw [G.isTrail_iff]
          refine ⟨hruns_ne r hr', ?_, ?_, ?_⟩
          · exact List.Nodup.of_map Sum.inl (hTrot_nd.sublist hinf.sublist)
          · intro e he
            have hinT : Sum.inl e ∈ Trot := hinf.subset (List.mem_map_of_mem he)
            have hinGplus : Sum.inl e ∈ Gplus.edges :=
              hT.2.2.1 _ (hTrot_perm.mem_iff.mp hinT)
            simp only [Gplus, Finset.mem_union, Finset.mem_map] at hinGplus
            rcases hinGplus with ⟨e', he', h⟩ | ⟨_, _, h⟩
            · cases h; exact he'
            · cases h
          · have hc_map : (r.map Sum.inl).IsChain (fun a b ↦ Gplus.tgt a = Gplus.src b) :=
              hTrot_chain.infix hinf
            rw [List.isChain_map] at hc_map
            exact hc_map
        · intro P hP Q hQ hPQ
          have hP' : P ∈ runs := List.mem_toFinset.mp hP
          have hQ' : Q ∈ runs := List.mem_toFinset.mp hQ
          have hpair : runs.Pairwise List.Disjoint := (List.nodup_flatten.mp hflat_nd).2
          rw [List.disjoint_left]
          intro e heP heQ
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ'
          have hij : i ≠ j := fun h ↦ hPQ (by subst h; rfl)
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp hpair i j hi hj hlt) heP heQ
          · exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp hpair j i hj hi hgt) heQ heP
        · intro e he
          have heT : Sum.inl e ∈ Trot := hTrot_perm.mem_iff.mpr
            (hcov (Sum.inl e) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, he, rfl⟩)))
          have heFlat : e ∈ runs.flatten := by
            rw [hruns_flat, List.mem_filterMap]
            exact ⟨Sum.inl e, heT, rfl⟩
          obtain ⟨r, hr, her⟩ := List.mem_flatten.mp heFlat
          exact ⟨r, List.mem_toFinset.mpr hr, her⟩
      exact (G.trailCoverNum_le_card hTC).trans
        ((List.toFinset_card_le runs).trans hruns_len)
  · exact max_le G.posImbalance_le_trailCoverNum (G.one_le_trailCoverNum hne)

/-- **Lemma 5.5 (`lem:pair-component-accounting`, part 1 — Gallant–Maier–Storer 1980)**:
`τ(G) = ∑_{E' ∈ weakComponentEdgeSets(G)} max(β(G.restrict E'), 1)`. -/
theorem trailCoverNum_eq_sum_weakComponents (G : FinMultidigraph V E) :
    G.trailCoverNum =
      ∑ E' ∈ G.weakComponentEdgeSets, max (G.restrict E').posImbalance 1 := by
  classical
  have hcomp_tau : ∀ E' ∈ G.weakComponentEdgeSets,
      (G.restrict E').trailCoverNum = max (G.restrict E').posImbalance 1 := fun E' hE' ↦
    (G.restrict E').trailCoverNum_of_isWeaklyConnected
      (G.isWeaklyConnected_restrict_component hE')
      (by rw [restrict_edges]; exact (G.mem_weakComponentEdgeSets_nonempty hE').1)
  rw [← Finset.sum_congr rfl hcomp_tau]
  apply le_antisymm
  · choose f hf using fun E' : G.weakComponentEdgeSets ↦ (G.restrict E'.1).exists_isTrailCover_min
    let C : Finset (List E) := G.weakComponentEdgeSets.attach.biUnion fun E' ↦ f E'
    have hdisj_C : Set.PairwiseDisjoint (G.weakComponentEdgeSets.attach : Set _)
        (fun E' ↦ f E') := by
      intro E₁ _ E₂ _ hne
      exact Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦ by
        have htr₁ := (G.restrict E₁.1).isTrail_iff.mp
          (((G.restrict E₁.1).isTrailCover_iff.mp (hf E₁).1).1 P hP₁)
        have htr₂ := (G.restrict E₂.1).isTrail_iff.mp
          (((G.restrict E₂.1).isTrailCover_iff.mp (hf E₂).1).1 P hP₂)
        simp only [restrict_edges] at htr₁ htr₂
        obtain ⟨e, heP⟩ := List.exists_mem_of_ne_nil P htr₁.1
        exact Finset.disjoint_left.mp
          (G.disjoint_weakComponentEdgeSets E₁.2 E₂.2 (fun h ↦ hne (Subtype.ext h)))
          (htr₁.2.2.1 e heP) (htr₂.2.2.1 e heP)
    have hTC : G.IsTrailCover C := by
      rw [G.isTrailCover_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro P hP
        obtain ⟨E', _, hPE'⟩ := Finset.mem_biUnion.mp hP
        have htr := (G.restrict E'.1).isTrail_iff.mp
          (((G.restrict E'.1).isTrailCover_iff.mp (hf E').1).1 P hPE')
        simp only [restrict_edges, restrict_src, restrict_tgt] at htr
        rw [G.isTrail_iff]
        exact ⟨htr.1, htr.2.1,
          fun e he ↦ (G.mem_weakComponentEdgeSets_nonempty E'.2).2 (htr.2.2.1 e he), htr.2.2.2⟩
      · intro P hP Q hQ hPQ
        obtain ⟨E₁, _, hPE₁⟩ := Finset.mem_biUnion.mp hP
        obtain ⟨E₂, _, hQE₂⟩ := Finset.mem_biUnion.mp hQ
        by_cases hE : E₁ = E₂
        · subst hE
          exact ((G.restrict E₁.1).isTrailCover_iff.mp (hf E₁).1).2.1 P hPE₁ Q hQE₂ hPQ
        · rw [List.disjoint_left]
          intro e heP heQ
          have htr₁ := (G.restrict E₁.1).isTrail_iff.mp
            (((G.restrict E₁.1).isTrailCover_iff.mp (hf E₁).1).1 P hPE₁)
          have htr₂ := (G.restrict E₂.1).isTrail_iff.mp
            (((G.restrict E₂.1).isTrailCover_iff.mp (hf E₂).1).1 Q hQE₂)
          simp only [restrict_edges] at htr₁ htr₂
          exact Finset.disjoint_left.mp
            (G.disjoint_weakComponentEdgeSets E₁.2 E₂.2 (fun h ↦ hE (Subtype.ext h)))
            (htr₁.2.2.1 e heP) (htr₂.2.2.1 e heQ)
      · intro e he
        have heU : e ∈ G.weakComponentEdgeSets.biUnion id := by
          rw [G.biUnion_weakComponentEdgeSets]; exact he
        obtain ⟨E', hE', heE'⟩ := Finset.mem_biUnion.mp heU
        have heE'' : e ∈ (G.restrict E').edges := by simpa [restrict_edges] using heE'
        obtain ⟨P, hP, heP⟩ :=
          ((G.restrict E').isTrailCover_iff.mp (hf ⟨E', hE'⟩).1).2.2 e heE''
        exact ⟨P, Finset.mem_biUnion.mpr ⟨⟨E', hE'⟩, Finset.mem_attach _ _, hP⟩, heP⟩
    calc G.trailCoverNum
        ≤ C.card := G.trailCoverNum_le_card hTC
      _ = ∑ E' ∈ G.weakComponentEdgeSets.attach, (f E').card := Finset.card_biUnion hdisj_C
      _ = ∑ E' ∈ G.weakComponentEdgeSets.attach, (G.restrict E'.1).trailCoverNum :=
          Finset.sum_congr rfl fun E' _ ↦ (hf E').2
      _ = ∑ E' ∈ G.weakComponentEdgeSets, (G.restrict E').trailCoverNum :=
          Finset.sum_attach G.weakComponentEdgeSets (fun E' ↦ (G.restrict E').trailCoverNum)
  · obtain ⟨C, hC, hcard⟩ := G.exists_isTrailCover_min
    have hC' := G.isTrailCover_iff.mp hC
    let Ccomp : Finset E → Finset (List E) := fun E' ↦ C.filter fun P ↦ ∀ e ∈ P, e ∈ E'
    have hcomp_cov : ∀ E' ∈ G.weakComponentEdgeSets, (G.restrict E').IsTrailCover (Ccomp E') := by
      intro E' hE'
      rw [(G.restrict E').isTrailCover_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro P hP
        obtain ⟨hPC, hsub⟩ := Finset.mem_filter.mp hP
        have htr := G.isTrail_iff.mp (hC'.1 P hPC)
        rw [(G.restrict E').isTrail_iff]
        simp only [restrict_edges, restrict_src, restrict_tgt]
        exact ⟨htr.1, htr.2.1, hsub, htr.2.2.2⟩
      · intro P hP Q hQ hPQ
        exact hC'.2.1 P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 hPQ
      · intro e heE'
        rw [restrict_edges] at heE'
        have heG : e ∈ G.edges := (G.mem_weakComponentEdgeSets_nonempty hE').2 heE'
        obtain ⟨P, hPC, heP⟩ := hC'.2.2 e heG
        refine ⟨P, Finset.mem_filter.mpr ⟨hPC, ?_⟩, heP⟩
        intro e' he'P
        obtain ⟨e₀, _, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp hE'
        have hreach : G.WeakReach (G.src e) (G.src e') :=
          G.weakReach_of_mem_isTrail (hC'.1 P hPC) heP he'P
        exact G.mem_componentEdges_iff.mpr
          ⟨(G.isTrail_iff.mp (hC'.1 P hPC)).2.2.1 e' he'P,
            G.weakReach_trans (G.mem_componentEdges_iff.mp heE').2 hreach⟩
    have hdisj : Set.PairwiseDisjoint (G.weakComponentEdgeSets : Set (Finset E)) Ccomp := by
      intro E₁ h₁ E₂ h₂ hne
      exact Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦ by
        have htr := G.isTrail_iff.mp (hC'.1 P (Finset.mem_filter.mp hP₁).1)
        obtain ⟨e, heP⟩ := List.exists_mem_of_ne_nil P htr.1
        exact Finset.disjoint_left.mp (G.disjoint_weakComponentEdgeSets h₁ h₂ hne)
          ((Finset.mem_filter.mp hP₁).2 e heP) ((Finset.mem_filter.mp hP₂).2 e heP)
    calc ∑ E' ∈ G.weakComponentEdgeSets, (G.restrict E').trailCoverNum
        ≤ ∑ E' ∈ G.weakComponentEdgeSets, (Ccomp E').card :=
          Finset.sum_le_sum fun E' hE' ↦ (G.restrict E').trailCoverNum_le_card (hcomp_cov E' hE')
      _ = (G.weakComponentEdgeSets.biUnion Ccomp).card := (Finset.card_biUnion hdisj).symm
      _ ≤ C.card := Finset.card_le_card fun P hP ↦ by
          obtain ⟨E', _, hPE'⟩ := Finset.mem_biUnion.mp hP
          exact (Finset.mem_filter.mp hPE').1
      _ = G.trailCoverNum := hcard

/-- The finset of open trails in `C` whose edges all lie in `E'`. -/
noncomputable def componentOpenTrails (G : FinMultidigraph V E) (C : Finset (List E))
    (E' : Finset E) : Finset (List E) := by
  classical
  exact C.filter fun P ↦ (∀ e ∈ P, e ∈ E') ∧ G.IsOpenTrail P

/-- Membership in `G.componentOpenTrails C E'`. -/
theorem mem_componentOpenTrails_iff (G : FinMultidigraph V E) {C : Finset (List E)}
    {E' : Finset E} {P : List E} :
    P ∈ G.componentOpenTrails C E' ↔ P ∈ C ∧ (∀ e ∈ P, e ∈ E') ∧ G.IsOpenTrail P := by
  classical
  simp [componentOpenTrails]

/-- **Lemma 5.5 (`lem:pair-component-accounting`, part 2 — Gallant–Maier–Storer 1980)**:
For any maximal trail cover `C` of `G` and any weak component `E' ∈ G.weakComponentEdgeSets`,
the number of open trails of `C` lying in `E'` is exactly `β(G.restrict E')`. -/
theorem card_openTrails_in_component (G : FinMultidigraph V E) {C : Finset (List E)}
    (hC : G.IsMaximalTrailCover C) {E' : Finset E} (hE' : E' ∈ G.weakComponentEdgeSets) :
    (G.componentOpenTrails C E').card = (G.restrict E').posImbalance := by
  classical
  have hC' := G.isMaximalTrailCover_iff.mp hC
  have hcov' := G.isTrailCover_iff.mp hC'.1
  let C' : Finset (List E) := C.filter fun P ↦ ∀ e ∈ P, e ∈ E'
  have hmax' : (G.restrict E').IsMaximalTrailCover C' := by
    rw [(G.restrict E').isMaximalTrailCover_iff, (G.restrict E').isTrailCover_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro P hP
      obtain ⟨hPC, hsub⟩ := Finset.mem_filter.mp hP
      have htr := G.isTrail_iff.mp (hcov'.1 P hPC)
      rw [(G.restrict E').isTrail_iff]
      simp only [restrict_edges, restrict_src, restrict_tgt]
      exact ⟨htr.1, htr.2.1, hsub, htr.2.2.2⟩
    · intro P hP Q hQ hPQ
      exact hcov'.2.1 P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 hPQ
    · intro e heE'
      rw [restrict_edges] at heE'
      have heG : e ∈ G.edges := (G.mem_weakComponentEdgeSets_nonempty hE').2 heE'
      obtain ⟨P, hPC, heP⟩ := hcov'.2.2 e heG
      refine ⟨P, Finset.mem_filter.mpr ⟨hPC, ?_⟩, heP⟩
      intro e' he'P
      obtain ⟨e₀, _, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp hE'
      have hreach : G.WeakReach (G.src e) (G.src e') :=
        G.weakReach_of_mem_isTrail (hcov'.1 P hPC) heP he'P
      exact G.mem_componentEdges_iff.mpr
        ⟨(G.isTrail_iff.mp (hcov'.1 P hPC)).2.2.1 e' he'P,
          G.weakReach_trans (G.mem_componentEdges_iff.mp heE').2 hreach⟩
    · intro P hP Q hQ hPQ v hPend hQstart
      have hPend' : G.IsTrailEnd P v := by
        rw [G.isTrailEnd_iff]
        simpa [restrict_tgt] using (G.restrict E').isTrailEnd_iff.mp hPend
      have hQstart' : G.IsTrailStart Q v := by
        rw [G.isTrailStart_iff]
        simpa [restrict_src] using (G.restrict E').isTrailStart_iff.mp hQstart
      exact hC'.2 P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 hPQ v hPend' hQstart'
  have h := (G.restrict E').card_openTrails_eq_posImbalance_of_maximal hmax'
  have heq_set : G.componentOpenTrails C E' = (G.restrict E').openTrails C' := by
    ext P
    rw [G.mem_componentOpenTrails_iff, (G.restrict E').mem_openTrails_iff,
      Finset.mem_filter, G.isOpenTrail_iff, (G.restrict E').isOpenTrail_iff]
    simp only [isTrailStart_iff, isTrailEnd_iff, restrict_src, restrict_tgt]
    tauto
  rw [heq_set, h]

end TrailCoverDecomposition

end FinMultidigraph

/-! ### De Bruijn subgraph `𝒢(S)` and Lemma 2.3 (`lem:eulerian-optimum`) -/

section DeBruijn

variable {α : Type*}

/-- The de Bruijn edge-subgraph `𝒢(S)` for a `k`-SCS instance `S`: vertices are length-`(k - 1)`
strings and each `s ∈ S` is a directed edge from `s.take (k - 1)` to `s.drop 1`. -/
def deBruijnSubgraph (k : ℕ) (S : Finset (List α)) : FinMultidigraph (List α) (List α) where
  edges := S
  src s := s.take (k - 1)
  tgt s := s.drop 1

@[simp] theorem deBruijnSubgraph_edges (k : ℕ) (S : Finset (List α)) :
    (deBruijnSubgraph k S).edges = S := by rfl

@[simp] theorem deBruijnSubgraph_src (k : ℕ) (S : Finset (List α)) (s : List α) :
    (deBruijnSubgraph k S).src s = s.take (k - 1) := by rfl

@[simp] theorem deBruijnSubgraph_tgt (k : ℕ) (S : Finset (List α)) (s : List α) :
    (deBruijnSubgraph k S).tgt s = s.drop 1 := by rfl

/-- Spell a nonempty chain of length-`k` de Bruijn edges into a string. -/
def spellDeBruijnTrail : List (List α) → List α
  | [] => []
  | [s] => s
  | s :: t :: rest =>
    match s with
    | [] => spellDeBruijnTrail (t :: rest)
    | c :: _ => c :: spellDeBruijnTrail (t :: rest)

@[simp] theorem spellDeBruijnTrail_nil :
    spellDeBruijnTrail ([] : List (List α)) = [] := by rfl

@[simp] theorem spellDeBruijnTrail_singleton (s : List α) :
    spellDeBruijnTrail [s] = s := by rfl

@[simp] theorem spellDeBruijnTrail_cons_cons (c : α) (cs t : List α) (rest : List (List α)) :
    spellDeBruijnTrail ((c :: cs) :: t :: rest) = c :: spellDeBruijnTrail (t :: rest) := by rfl

/-- Length of `spellDeBruijnTrail` on a nonempty list of length-`k` strings (`k ≥ 1`). -/
theorem spellDeBruijnTrail_length {k : ℕ} (hk : 1 ≤ k) :
    ∀ {T : List (List α)}, T ≠ [] → (∀ s ∈ T, s.length = k) →
      (spellDeBruijnTrail T).length = T.length + k - 1
  | [], h, _ => absurd rfl h
  | [s], _, hlen => by
    have := hlen s List.mem_cons_self
    simp [spellDeBruijnTrail, this]
  | s :: t :: rest, _, hlen => by
    have hs : s.length = k := hlen s List.mem_cons_self
    cases s with
    | nil => simp at hs; omega
    | cons c cs =>
      have ih := spellDeBruijnTrail_length hk (List.cons_ne_nil t rest)
        (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))
      simp only [spellDeBruijnTrail, List.length_cons] at ih ⊢
      omega

/-- The prefix of `spellDeBruijnTrail (s :: T)` of length `k` is `s`, when the list is a de Bruijn
chain of length-`k` strings (`k ≥ 1`). -/
theorem spellDeBruijnTrail_isPrefix {k : ℕ} (hk : 1 ≤ k) :
    ∀ {s : List α} {T : List (List α)},
      (∀ x ∈ s :: T, x.length = k) →
      (s :: T).IsChain (fun a b ↦ a.drop 1 = b.take (k - 1)) →
      s <+: spellDeBruijnTrail (s :: T)
  | s, [], _, _ => ⟨[], by simp [spellDeBruijnTrail]⟩
  | s, t :: rest, hlen, hchain => by
    have hs : s.length = k := hlen s List.mem_cons_self
    cases s with
    | nil => simp at hs; omega
    | cons c cs =>
      have hst : cs = t.take (k - 1) := by
        simpa using (List.isChain_cons_cons.mp hchain).1
      have ih : t <+: spellDeBruijnTrail (t :: rest) :=
        spellDeBruijnTrail_isPrefix hk
          (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))
          (List.isChain_cons_cons.mp hchain).2
      have hcs_pref : cs <+: spellDeBruijnTrail (t :: rest) :=
        (hst ▸ List.take_prefix (k - 1) t).trans ih
      obtain ⟨r, hr⟩ := hcs_pref
      exact ⟨r, by simp [spellDeBruijnTrail, ← hr]⟩

/-- Every string in a de Bruijn trail occurs as a substring of `spellDeBruijnTrail T`. -/
theorem mem_isInfix_spellDeBruijnTrail {k : ℕ} (hk : 1 ≤ k) :
    ∀ {T : List (List α)},
      (∀ x ∈ T, x.length = k) →
      T.IsChain (fun a b ↦ a.drop 1 = b.take (k - 1)) →
      ∀ s ∈ T, s <:+: spellDeBruijnTrail T
  | [], _, _, _, h => absurd h List.not_mem_nil
  | [a], _, _, s, hs => by
    rw [List.mem_singleton.mp hs]
    exact List.infix_refl a
  | a :: b :: rest, hlen, hchain, s, hs => by
    have ha : a.length = k := hlen a List.mem_cons_self
    cases a with
    | nil => simp at ha; omega
    | cons c cs =>
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact (spellDeBruijnTrail_isPrefix hk hlen hchain).isInfix
      · have ih := mem_isInfix_spellDeBruijnTrail hk
          (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))
          (List.isChain_cons_cons.mp hchain).2 s hs'
        simpa [spellDeBruijnTrail] using ih.trans (List.suffix_cons c _).isInfix

/-- **Lemma 2.3 (`lem:eulerian-optimum`, Pevzner 1989)**:
For any `k`-SCS instance `S` (`k ≥ 1`), if the de Bruijn subgraph `𝒢(S)` is balanced and weakly
connected, then `OPT(S) = |S| + k - 1`. -/
theorem eulerian_optimum {k : ℕ} (hk : 1 ≤ k) {S : Finset (List α)} (hS : IsKInstance k S)
    (hbal : (deBruijnSubgraph k S).IsBalanced)
    (hconn : (deBruijnSubgraph k S).IsWeaklyConnected) :
    optLen S = S.card + k - 1 := by
  apply le_antisymm
  · obtain ⟨T, hT, _, hcov⟩ := (deBruijnSubgraph k S).exists_eulerTour hbal hconn hS.nonempty
    have hT' := (deBruijnSubgraph k S).isTrail_iff.mp hT
    have hlen_all : ∀ s ∈ T, s.length = k := fun s hs ↦ hS.length_eq (hT'.2.2.1 s hs)
    have hsup : IsCommonSuperstring S (spellDeBruijnTrail T) :=
      isCommonSuperstring_iff.mpr fun s hs ↦
        mem_isInfix_spellDeBruijnTrail hk hlen_all hT'.2.2.2 s (hcov s hs)
    have hT_len : T.length = S.card := by
      classical
      rw [← List.toFinset_card_of_nodup hT'.2.1]
      congr 1
      ext s
      simp only [List.mem_toFinset]
      exact ⟨hT'.2.2.1 s, hcov s⟩
    calc optLen S
        ≤ (spellDeBruijnTrail T).length := optLen_le_of_isCommonSuperstring hsup
      _ = T.length + k - 1 := spellDeBruijnTrail_length hk hT'.1 hlen_all
      _ = S.card + k - 1 := by rw [hT_len]
  · exact hS.card_add_sub_one_le_optLen hk

end DeBruijn

end Papers.arxiv_2608_20018
