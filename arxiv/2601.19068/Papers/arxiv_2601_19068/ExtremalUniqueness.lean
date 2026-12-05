module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.FourEdgeClassification

/-!
# Gray-Pair Exclusion, Case Elimination, and Uniqueness of the Extremal `3`-Graph `G₀`

This module formalizes the second part of Section 4 of `arXiv:2601.19068v1`: in any connected
`P_5`-free linear `3`-uniform extremal candidate `G` avoiding two vertex-disjoint copies of `P_2`,
no link-graph edge is disjoint from an induced `P_2` in the complement, Cases 1–5 of the `8`-vertex
residual `3`-graph are impossible, and Case 6 forces `G` to be uniquely isomorphic to `extremalG0`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19068.not_embeds_loosePath_two_disjoint_of_linkGraph_adj`: no edge of
  `linkGraph G e₀` is vertex-disjoint from an induced `P_2` outside `e₀`.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.isIso_extremalG0`: every extremal candidate `G`
  avoiding two vertex-disjoint copies of `P_2` satisfies `G.IsIso extremalG0`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 1924–1928: `not_embeds_loosePath_two_disjoint_of_linkGraph_adj` and elimination of
    Cases 1–5.
  - Lines 1930–2219 (Figures 9–11):
    Case 6 analysis and `IsExtremalCandidate.isIso_extremalG0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Gray-Pair Lemma, Elimination of Cases 1–5, Case 6 Analysis, and Uniqueness of `G₀` -/

section UniquenessProof

/-- In a `2 P_2`-free linear `3`-uniform hypergraph `G`, if `e₀ ∈ G.edges` and `x, y` are adjacent
in `linkGraph G e₀`, then no vertex subset `S` disjoint from `e₀` and avoiding `x` and `y` can
induce an embedded copy of `P_2`. -/
theorem not_embeds_loosePath_two_disjoint_of_linkGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G)
    {e₀ : Finset V} (he₀ : e₀ ∈ G.edges)
    {x y : ↥(e₀ᶜ : Finset V)} (hadj : (linkGraph G e₀).Adj x y)
    {S : Finset V} (hSe₀ : Disjoint S e₀) (hSxy : x.1 ∉ S ∧ y.1 ∉ S) :
    ¬ (loosePath 3 2).Embeds (G.induce S) := by
  intro hemb
  rcases linkGraph_adj.mp hadj with ⟨_, z, hze₀, hxyz⟩
  have hne : ({x.1, y.1, z} : Finset V) ≠ e₀ := fun h ↦
    mem_compl.mp x.2 (Eq.ndrec (motive := fun s ↦ x.1 ∈ s) (mem_insert_self x.1 _) h)
  have hdisj : Disjoint ({x.1, y.1, z} ∪ e₀) S := by
    refine disjoint_union_left.mpr ⟨?_, hSe₀.symm⟩
    rw [disjoint_insert_left, disjoint_insert_left, disjoint_singleton_left]
    exact ⟨hSxy.1, hSxy.2, fun hzS ↦ disjoint_left.mp hSe₀ hzS hze₀⟩
  exact h2p2 (embeds_two_p2_of_disjoint_p2_sets hdisj
    (embeds_p2_induce_of_inter hlin hxyz he₀ hne ⟨z, mem_inter.mpr ⟨by simp, hze₀⟩⟩) hemb)

private def emb8 : Fin 8 ↪ Fin 11 := Fin.castLEEmb (by decide)

private lemma emb8_ne_of_ge_eight (i : Fin 8) {z : Fin 11} (hz : 8 ≤ z.1) : emb8 i ≠ z := by
  intro h; have hi : (emb8 i).1 = i.1 := rfl; have := i.2; omega

private lemma notMem_map_emb8_of_ge_eight (p : Finset (Fin 8)) {z : Fin 11} (hz : 8 ≤ z.1) :
    z ∉ p.map emb8 := fun hm ↦ by
  rcases mem_map.mp hm with ⟨i, _, hi⟩; exact emb8_ne_of_ge_eight i hz hi

private def allowedPairsSet : Fin 6 → Finset (Finset (Fin 8))
  | 0 => {{0, 5}, {1, 3}, {2, 4}}
  | 1 => {{0, 3}, {0, 6}, {1, 4}, {1, 5}, {2, 7}, {3, 5}, {4, 6}}
  | 2 => {{0, 4}, {0, 5}, {1, 3}, {1, 4}, {1, 6}, {2, 5}, {2, 6}, {3, 5}, {3, 7}}
  | 3 => {{0, 3}, {1, 4}, {1, 5}, {2, 5}, {2, 6}, {2, 7}, {4, 6}, {4, 7}}
  | 4 => {{0, 3}, {0, 6}, {0, 7}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {2, 6}, {2, 7}, {4, 6}, {4, 7}}
  | 5 => {{0, 3}, {0, 4}, {0, 5}, {1, 4}, {1, 5}, {1, 6}, {2, 5}, {2, 6}, {2, 7},
          {3, 6}, {3, 7}, {4, 7}}

private def caseEdgesList : Fin 6 → List (Finset (Fin 8))
  | 0 => [{0, 1, 2}, {0, 3, 4}, {2, 3, 5}, {1, 4, 5}]
  | 1 => [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {2, 5, 6}]
  | 2 => [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {0, 3, 6}]
  | 3 => [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {0, 6, 7}]
  | 4 => [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}]
  | 5 => [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 0}]

private lemma caseEdges_eq_toFinset (c : Fin 6) : caseEdges c = (caseEdgesList c).toFinset := by
  fin_cases c <;> decide

private lemma pair_blocked_or_mem_allowed (c : Fin 6) :
    (List.finRange 8).all (fun a ↦ (List.finRange 8).all fun b ↦
      decide (a = b) || decide (({a, b} : Finset (Fin 8)) ∈ allowedPairsSet c) ||
      (caseEdgesList c).any (fun e ↦ decide (({a, b} : Finset (Fin 8)) ⊆ e)) ||
      (caseEdgesList c).any fun e₁ ↦ (caseEdgesList c).any fun e₂ ↦
        decide (e₁ ≠ e₂ ∧ (e₁ ∩ e₂).Nonempty ∧ Disjoint ({a, b} : Finset (Fin 8)) (e₁ ∪ e₂))) =
      true := by
  fin_cases c <;> decide

private lemma mem_allowedPairsSet_of_prop {c : Fin 6} {p : Finset (Fin 8)} (hp2 : #p = 2)
    (hnsub : ∀ e ∈ caseEdges c, ¬ (p ⊆ e))
    (hndisj : ∀ e₁ ∈ caseEdges c, ∀ e₂ ∈ caseEdges c, e₁ ≠ e₂ →
      (e₁ ∩ e₂).Nonempty → ¬ Disjoint p (e₁ ∪ e₂)) :
    p ∈ allowedPairsSet c := by
  rcases card_eq_two.mp hp2 with ⟨a, b, hab, rfl⟩
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (pair_blocked_or_mem_allowed c) a (List.mem_finRange a))
    b (List.mem_finRange b)
  rcases Bool.or_eq_true_iff.mp h with h1 | hdisj
  · rcases Bool.or_eq_true_iff.mp h1 with h2 | hsub
    · rcases Bool.or_eq_true_iff.mp h2 with heq | hmem
      · exact (hab (of_decide_eq_true heq)).elim
      · exact of_decide_eq_true hmem
    · obtain ⟨e, he, hpe⟩ := List.any_eq_true.mp hsub
      exact (hnsub e (caseEdges_eq_toFinset c ▸ List.mem_toFinset.mpr he)
        (of_decide_eq_true hpe)).elim
  · obtain ⟨e₁, he₁, hany⟩ := List.any_eq_true.mp hdisj
    obtain ⟨e₂, he₂, hbad⟩ := List.any_eq_true.mp hany
    rcases of_decide_eq_true hbad with ⟨hne, hi, hd⟩
    exact (hndisj e₁ (caseEdges_eq_toFinset c ▸ List.mem_toFinset.mpr he₁)
      e₂ (caseEdges_eq_toFinset c ▸ List.mem_toFinset.mpr he₂) hne hi hd).elim

private def colEdgesFin8 (G' : UniformHypergraph 3 (Fin 11)) (z : Fin 11) :
    Finset (Finset (Fin 8)) :=
  ((univ : Finset (Fin 8)).powersetCard 2).filter fun p ↦ insert z (p.map emb8) ∈ G'.edges

private lemma cases1to4_low_degree (c : Fin 6) (hc : c.1 < 4) :
    ∃ w : Fin 8,
      #((caseEdges c).filter (w ∈ ·)) + #((allowedPairsSet c).filter (w ∈ ·)) ≤ 2 := by
  fin_cases c
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨3, by decide⟩
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide

private lemma case5_allowed_facts :
    #((caseEdges 4).filter (3 ∈ ·)) = 1 ∧
      (allowedPairsSet 4).filter (3 ∈ ·) = {{0, 3}, {1, 3}} ∧
      #((caseEdges 4).filter (5 ∈ ·)) = 1 ∧
      (allowedPairsSet 4).filter (5 ∈ ·) = {{1, 5}, {2, 5}} ∧
      ({0, 1, 2} : Finset (Fin 8)) ∈ caseEdges 4 := by
  decide

private def c4MidCol10List : List (Finset (Fin 8)) :=
  [{1, 5}, {3, 7}, {0, 3}, {0, 5}, {1, 4}, {1, 6}, {2, 5}, {2, 7}, {3, 6}, {4, 7}]

private def c4CornerCol10List : List (Finset (Fin 8)) :=
  [{0, 4}, {2, 6}, {0, 3}, {0, 5}, {1, 4}, {1, 6}, {2, 5}, {2, 7}, {3, 6}, {4, 7}]

private def c4MidCol10 : Finset (Finset (Fin 8)) := c4MidCol10List.toFinset

private def c4CornerCol10 : Finset (Finset (Fin 8)) := c4CornerCol10List.toFinset

private def c4Match1 : Finset (Finset (Fin 8)) := {{0, 5}, {1, 4}, {2, 7}, {3, 6}}
private def c4Match2 : Finset (Finset (Fin 8)) := {{0, 3}, {1, 6}, {2, 5}, {4, 7}}

private lemma case6_mid_deg_and_allowed :
    (∀ w ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
      #((caseEdges 5).filter (w ∈ ·)) = 1 ∧ #((allowedPairsSet 5).filter (w ∈ ·)) = 3) ∧
    (∀ w ∈ ({0, 2, 4, 6} : Finset (Fin 8)),
      #((caseEdges 5).filter (w ∈ ·)) = 2 ∧ #((allowedPairsSet 5).filter (w ∈ ·)) = 3) := by
  decide

private lemma case6_cov_mid_cor :
    (∀ p ∈ c4MidCol10,
      ∃ w ∈ ({1, 3, 5, 7} : Finset (Fin 8)), p ∈ (allowedPairsSet 5).filter (w ∈ ·)) ∧
    (∀ p ∈ c4CornerCol10,
      ∃ w ∈ ({0, 2, 4, 6} : Finset (Fin 8)), p ∈ (allowedPairsSet 5).filter (w ∈ ·)) ∧
    #c4MidCol10 = 10 ∧ #c4CornerCol10 = 10 := by
  have hmid : c4MidCol10List.all (fun p ↦
      ([1, 3, 5, 7] : List (Fin 8)).any fun w ↦
        decide (p ∈ allowedPairsSet 5 ∧ w ∈ p)) = true := by decide
  have hcor : c4CornerCol10List.all (fun p ↦
      ([0, 2, 4, 6] : List (Fin 8)).any fun w ↦
        decide (p ∈ allowedPairsSet 5 ∧ w ∈ p)) = true := by decide
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_,
    List.toFinset_card_of_nodup (by decide),
    List.toFinset_card_of_nodup (by decide)⟩
  · obtain ⟨w, hw, hpw⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp hmid p (List.mem_toFinset.mp hp))
    exact ⟨w, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; simp [hw],
      mem_filter.mpr (of_decide_eq_true hpw)⟩
  · obtain ⟨w, hw, hpw⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp hcor p (List.mem_toFinset.mp hp))
    exact ⟨w, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; simp [hw],
      mem_filter.mpr (of_decide_eq_true hpw)⟩

private lemma case6_corner_allowed :
    (allowedPairsSet 5).filter (0 ∈ ·) = {{0, 3}, {0, 4}, {0, 5}} ∧
    (allowedPairsSet 5).filter (2 ∈ ·) = {{2, 5}, {2, 6}, {2, 7}} ∧
    (allowedPairsSet 5).filter (4 ∈ ·) = {{0, 4}, {1, 4}, {4, 7}} ∧
    (allowedPairsSet 5).filter (6 ∈ ·) = {{1, 6}, {2, 6}, {3, 6}} := by
  decide

private def isMatchList : List (Finset (Fin 8)) → Bool
  | [] => true
  | p :: ps => ps.all (fun q ↦ decide (Disjoint p q)) && isMatchList ps

private def sublistsOfLen {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (sublistsOfLen k xs).map (x :: ·) ++ sublistsOfLen (k + 1) xs

private lemma exists_sublist_toFinset {α : Type*} [DecidableEq α] :
    ∀ {L : List α} {S : Finset α}, S ⊆ L.toFinset →
      ∃ M : List α, M ∈ sublistsOfLen #S L ∧ M.toFinset = S ∧ M.Nodup
  | [], S, hS => by
      have h0 : S = ∅ := subset_empty.mp (by simpa using hS)
      subst h0; exact ⟨[], by simp [sublistsOfLen], rfl, List.nodup_nil⟩
  | x :: xs, S, hS => by
      by_cases hx : x ∈ S
      · by_cases hxs : x ∈ xs
        · have hS' : S ⊆ xs.toFinset := fun y hy ↦ List.mem_toFinset.mpr <|
            (List.mem_cons.mp (List.mem_toFinset.mp (hS hy))).elim (fun h ↦ h ▸ hxs) id
          obtain ⟨M, hM, hMeq, hMnd⟩ := exists_sublist_toFinset hS'
          cases hc : #S with
          | zero => exfalso; exact (card_pos.mpr ⟨x, hx⟩).ne' hc
          | succ k => rw [hc] at hM; exact ⟨M, List.mem_append_right _ hM, hMeq, hMnd⟩
        · have hS' : S.erase x ⊆ xs.toFinset := fun y hy ↦ List.mem_toFinset.mpr <|
            (List.mem_cons.mp (List.mem_toFinset.mp (hS (mem_erase.mp hy).2))).resolve_left
              (mem_erase.mp hy).1
          obtain ⟨M, hM, hMeq, hMnd⟩ := exists_sublist_toFinset hS'
          have hcard : #S = #(S.erase x) + 1 := (card_erase_add_one hx).symm
          have hxM : x ∉ M := fun hm ↦ notMem_erase x S (hMeq ▸ List.mem_toFinset.mpr hm)
          refine ⟨x :: M, ?_, by rw [List.toFinset_cons, hMeq, insert_erase hx],
            List.nodup_cons.mpr ⟨hxM, hMnd⟩⟩
          rw [hcard]; exact List.mem_append_left _ (List.mem_map.mpr ⟨M, hM, rfl⟩)
      · have hS' : S ⊆ xs.toFinset := fun y hy ↦ List.mem_toFinset.mpr <|
          (List.mem_cons.mp (List.mem_toFinset.mp (hS hy))).resolve_left fun h ↦ hx (h ▸ hy)
        obtain ⟨M, hM, hMeq, hMnd⟩ := exists_sublist_toFinset hS'
        cases hc : #S with
        | zero =>
            rw [hc] at hM; have hMnil : M = [] := by simpa [sublistsOfLen] using hM
            subst hMnil; exact ⟨[], by simp [sublistsOfLen], hMeq, hMnd⟩
        | succ k => rw [hc] at hM; exact ⟨M, List.mem_append_right _ hM, hMeq, hMnd⟩

private lemma isMatchList_of_pairwiseDisjoint :
    ∀ {M : List (Finset (Fin 8))}, M.Nodup →
      ((M.toFinset : Set (Finset (Fin 8)))).PairwiseDisjoint id → isMatchList M = true
  | [], _, _ => rfl
  | p :: ps, hnd, hpd => by
      rcases List.nodup_cons.mp hnd with ⟨hp_not, hps_nd⟩
      refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun q hq ↦ ?_,
        isMatchList_of_pairwiseDisjoint hps_nd (hpd.subset fun x hx ↦
          List.mem_toFinset.mpr (List.mem_cons_of_mem p (List.mem_toFinset.mp hx)))⟩
      exact decide_eq_true (hpd (List.mem_toFinset.mpr List.mem_cons_self)
        (List.mem_toFinset.mpr (List.mem_cons_of_mem p hq)) (fun h ↦ hp_not (h ▸ hq)))

private lemma c4MidCol10_four_matchings_aux :
    (sublistsOfLen 4 c4MidCol10List).all (fun M ↦
      !isMatchList M || decide (M.toFinset = c4Match1 ∨ M.toFinset = c4Match2)) = true := by
  decide

private lemma c4MidCol10_four_matchings {M : Finset (Finset (Fin 8))} (hsub : M ⊆ c4MidCol10)
    (hcard : #M = 4) (hpd : (M : Set (Finset (Fin 8))).PairwiseDisjoint id) :
    M = c4Match1 ∨ M = c4Match2 := by
  obtain ⟨L, hLmem, hLeq, hLnd⟩ := exists_sublist_toFinset hsub
  rw [hcard] at hLmem
  have hm := isMatchList_of_pairwiseDisjoint hLnd (hLeq.symm ▸ hpd)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp c4MidCol10_four_matchings_aux L hLmem) with
    hnot | hok
  · rw [hm] at hnot; simp at hnot
  · rw [← hLeq]; exact of_decide_eq_true hok

private def toG0Fun (swap : Bool) : Fin 11 → Fin 11
  | 0 => 5 | 1 => 0 | 2 => 6 | 3 => 4 | 4 => 7 | 5 => 1 | 6 => 8 | 7 => 3
  | 8 => if swap then 10 else 9 | 9 => if swap then 9 else 10 | 10 => 2

private lemma bijective_toG0Fun (swap : Bool) : Function.Bijective (toG0Fun swap) :=
  Finite.injective_iff_bijective.mp (by cases swap <;> decide)

private def reconstructedEdges (R Gr Bl : Finset (Finset (Fin 8))) : Finset (Finset (Fin 11)) :=
  insert {8, 9, 10}
    (((caseEdges 5).image (·.map emb8)) ∪
      (R.image fun p ↦ insert 8 (p.map emb8)) ∪
      (Gr.image fun p ↦ insert 9 (p.map emb8)) ∪
      (Bl.image fun p ↦ insert 10 (p.map emb8)))

private lemma reconstructedEdges_image_toG0 (swap : Bool) :
    (reconstructedEdges
      (if swap then c4Match2 else c4Match1)
      (if swap then c4Match1 else c4Match2)
      {{0, 4}, {2, 6}}).image (fun e ↦ e.image (toG0Fun swap)) = extremalG0.edges := by
  rw [edges_extremalG0]; cases swap <;> decide

private lemma colEdges_spec {G' : UniformHypergraph 3 (Fin 11)} (hlin : G'.IsLinear)
    (he₀ : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges) {z : Fin 11}
    (hz : z ∈ ({8, 9, 10} : Finset (Fin 11))) :
    #(colEdgesFin8 G' z) = G'.degree z - 1 ∧
      ((colEdgesFin8 G' z : Set (Finset (Fin 8)))).PairwiseDisjoint id := by
  let S₀ : Finset (Fin 11) := {8, 9, 10}
  have hS₀_ge8 : ∀ w ∈ S₀, 8 ≤ w.1 := fun w hw ↦ by
    simp only [S₀, mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> decide
  have hz8 : 8 ≤ z.1 := hS₀_ge8 z hz
  have hcard_eq : #(colEdgesFin8 G' z) = #((G'.incEdges z).erase S₀) := by
    refine card_bij (fun p _ ↦ insert z (p.map emb8)) ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hp2, hins⟩
      refine mem_erase.mpr ⟨fun hEq ↦ ?_, mem_incEdges_iff.mpr ⟨hins, mem_insert_self _ _⟩⟩
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [(mem_powersetCard.mp hp2).2]; decide : 0 < #p)
      exact emb8_ne_of_ge_eight i (hS₀_ge8 _ (hEq ▸ mem_insert_of_mem (mem_map_of_mem emb8 hi))) rfl
    · intro p₁ _ p₂ _ hEq
      exact (Finset.mapEmbedding emb8).injective (by
        change p₁.map emb8 = p₂.map emb8
        rw [← erase_insert (notMem_map_emb8_of_ge_eight p₁ hz8),
          ← erase_insert (notMem_map_emb8_of_ge_eight p₂ hz8), hEq])
    · intro h hh
      rcases mem_erase.mp hh with ⟨hne_S₀, hinc⟩
      rcases mem_incEdges_iff.mp hinc with ⟨hhE, hzh⟩
      have hsub8 : ∀ w ∈ h.erase z, w.1 < 8 := fun w hw ↦ by
        rcases mem_erase.mp hw with ⟨hwz, hwh⟩; by_contra hge8
        have hw11 := w.2
        have hwS₀ : w ∈ S₀ := by
          rcases (by omega : w.1 = 8 ∨ w.1 = 9 ∨ w.1 = 10) with h1 | h1 | h1
          · have : w = 8 := Fin.ext h1; simp [S₀, this]
          · have : w = 9 := Fin.ext h1; simp [S₀, this]
          · have : w = 10 := Fin.ext h1; simp [S₀, this]
        exact hne_S₀ (hlin.eq_of_pair_subset hhE he₀ hwz hwh hzh hwS₀ hz)
      let p : Finset (Fin 8) := univ.filter fun i ↦ emb8 i ∈ h.erase z
      have hp_map : p.map emb8 = h.erase z := by
        ext w; simp only [p, mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hw ↦ ⟨⟨w.1, hsub8 w hw⟩, hw, Fin.ext rfl⟩⟩
      have hp_card : #p = 2 := by
        rw [← card_map emb8, hp_map, card_erase_of_mem hzh, G'.edge_card h hhE]
      exact ⟨p, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hp_card⟩,
        by rw [hp_map, insert_erase hzh]; exact hhE⟩, by rw [hp_map, insert_erase hzh]⟩
  refine ⟨by rw [hcard_eq, card_erase_of_mem (mem_incEdges_iff.mpr ⟨he₀, hz⟩), degree_def], ?_⟩
  intro p₁ hp₁ p₂ hp₂ hne
  rcases mem_filter.mp hp₁ with ⟨_, he₁⟩; rcases mem_filter.mp hp₂ with ⟨_, he₂⟩
  refine disjoint_left.mpr fun i hi₁ hi₂ ↦ hne ?_
  have heq := hlin.eq_of_pair_subset he₁ he₂ (emb8_ne_of_ge_eight i hz8)
    (mem_insert_of_mem (mem_map_of_mem emb8 hi₁)) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_map_of_mem emb8 hi₂)) (mem_insert_self _ _)
  exact (Finset.mapEmbedding emb8).injective (by
    change p₁.map emb8 = p₂.map emb8
    rw [← erase_insert (notMem_map_emb8_of_ge_eight p₁ hz8),
      ← erase_insert (notMem_map_emb8_of_ge_eight p₂ hz8), heq])

private lemma colEdges_disjoint {G' : UniformHypergraph 3 (Fin 11)} (hlin : G'.IsLinear)
    {z₁ z₂ : Fin 11} (hz₁ : 8 ≤ z₁.1) (hz₁₂ : z₁ ≠ z₂) :
    Disjoint (colEdgesFin8 G' z₁) (colEdgesFin8 G' z₂) := by
  refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  rcases mem_filter.mp hp₁ with ⟨hp2, he₁⟩; rcases mem_filter.mp hp₂ with ⟨_, he₂⟩
  rcases card_eq_two.mp (mem_powersetCard.mp hp2).2 with ⟨x, y, hxy, rfl⟩
  have heq := hlin.eq_of_pair_subset he₁ he₂ (emb8.injective.ne hxy)
    (by simp) (by simp) (by simp) (by simp)
  rcases mem_insert.mp (by rw [← heq]; exact mem_insert_self _ _ :
      z₁ ∈ insert z₂ (({x, y} : Finset (Fin 8)).map emb8)) with hEq | hxy_mem
  · exact hz₁₂ hEq
  · exact notMem_map_emb8_of_ge_eight {x, y} hz₁ hxy_mem

private lemma colEdges_subset_allowed {G' : UniformHypergraph 3 (Fin 11)}
    (hlin : G'.IsLinear) (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G')
    (he₀ : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges) (c : Fin 6)
    (hH₁ : ∀ e : Finset (Fin 8), #e = 3 → (e.map emb8 ∈ G'.edges ↔ e ∈ caseEdges c)) :
    colEdgesFin8 G' 8 ∪ colEdgesFin8 G' 9 ∪ colEdgesFin8 G' 10 ⊆ allowedPairsSet c := by
  let S₀ : Finset (Fin 11) := {8, 9, 10}
  have hS₀_ge8 : ∀ w ∈ S₀, 8 ≤ w.1 := fun w hw ↦ by
    simp only [S₀, mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> decide
  intro p hp
  have hp_ex : ∃ z ∈ S₀, p ∈ colEdgesFin8 G' z := by
    rcases mem_union.mp hp with hpRG | hpB
    · rcases mem_union.mp hpRG with hpR | hpG
      · exact ⟨8, by simp [S₀], hpR⟩
      · exact ⟨9, by simp [S₀], hpG⟩
    · exact ⟨10, by simp [S₀], hpB⟩
  rcases hp_ex with ⟨z, hzS₀, hpz⟩
  have hz8 : 8 ≤ z.1 := hS₀_ge8 z hzS₀
  rcases mem_filter.mp hpz with ⟨hp2, hins⟩
  rcases card_eq_two.mp (mem_powersetCard.mp hp2).2 with ⟨x, y, hxy, rfl⟩
  refine mem_allowedPairsSet_of_prop (card_pair hxy) ?_ ?_
  · intro e he hsub
    have heG' : e.map emb8 ∈ G'.edges :=
      (hH₁ e ((caseGraph c).edge_card e (edges_caseGraph c ▸ he))).mpr he
    have heq := hlin.eq_of_pair_subset heG' hins (emb8.injective.ne hxy)
      (mem_map_of_mem emb8 (hsub (by simp))) (mem_map_of_mem emb8 (hsub (by simp)))
      (by simp) (by simp)
    exact notMem_map_emb8_of_ge_eight e hz8 (by rw [heq]; exact mem_insert_self _ _)
  · intro e₁ he₁ e₂ he₂ he₁₂ hinter hdisj
    have he₁G' := (hH₁ e₁ ((caseGraph c).edge_card e₁ (edges_caseGraph c ▸ he₁))).mpr he₁
    have he₂G' := (hH₁ e₂ ((caseGraph c).edge_card e₂ (edges_caseGraph c ▸ he₂))).mpr he₂
    have hne_map : e₁.map emb8 ≠ e₂.map emb8 := fun h ↦
      he₁₂ ((Finset.mapEmbedding emb8).injective h)
    have hne_S₀ : insert z (({x, y} : Finset (Fin 8)).map emb8) ≠ S₀ := fun h ↦
      emb8_ne_of_ge_eight x (hS₀_ge8 _ (by rw [← h]; simp)) rfl
    have hdisjG' : Disjoint (insert z (({x, y} : Finset (Fin 8)).map emb8) ∪ S₀)
        (e₁.map emb8 ∪ e₂.map emb8) := by
      rw [← map_union]
      refine disjoint_union_left.mpr ⟨disjoint_insert_left.mpr
        ⟨notMem_map_emb8_of_ge_eight (e₁ ∪ e₂) hz8, disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩,
        disjoint_left.mpr fun w hw₁ hw₂ ↦ notMem_map_emb8_of_ge_eight _ (hS₀_ge8 w hw₁) hw₂⟩
      rcases mem_map.mp hw₁ with ⟨i, hi, rfl⟩; rcases mem_map.mp hw₂ with ⟨j, hj, hij⟩
      exact disjoint_left.mp hdisj hi (emb8.injective hij ▸ hj)
    exact h2p2 (embeds_two_p2_of_disjoint_p2_sets hdisjG'
      (embeds_p2_induce_of_inter hlin hins he₀ hne_S₀
        ⟨z, mem_inter.mpr ⟨mem_insert_self _ _, hzS₀⟩⟩)
      (embeds_p2_induce_of_inter hlin he₁G' he₂G' hne_map (by rw [← map_inter]; exact hinter.map)))

private lemma fin11_edges_partition {G' : UniformHypergraph 3 (Fin 11)}
    (hlin : G'.IsLinear) (he₀ : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges) (c : Fin 6)
    (hH₁ : ∀ e : Finset (Fin 8), #e = 3 → (e.map emb8 ∈ G'.edges ↔ e ∈ caseEdges c))
    {h : Finset (Fin 11)} (hh : h ∈ G'.edges) :
    h = {8, 9, 10} ∨
    (∃ e ∈ caseEdges c, h = e.map emb8) ∨
    (∃ p ∈ colEdgesFin8 G' 8, h = insert 8 (p.map emb8)) ∨
    (∃ p ∈ colEdgesFin8 G' 9, h = insert 9 (p.map emb8)) ∨
    (∃ p ∈ colEdgesFin8 G' 10, h = insert 10 (p.map emb8)) := by
  let S₀ : Finset (Fin 11) := {8, 9, 10}
  have memS₀ : ∀ w : Fin 11, ¬ w.1 < 8 → w ∈ S₀ := fun w hw ↦ by
    have hw11 := w.2
    rcases (by omega : w.1 = 8 ∨ w.1 = 9 ∨ w.1 = 10) with h1 | h1 | h1
    · have : w = 8 := Fin.ext h1; simp [S₀, this]
    · have : w = 9 := Fin.ext h1; simp [S₀, this]
    · have : w = 10 := Fin.ext h1; simp [S₀, this]
  by_cases hS : (h ∩ S₀).Nonempty
  · rcases hS with ⟨z, hz⟩; rcases mem_inter.mp hz with ⟨hzh, hzS₀⟩
    by_cases hEq : h = S₀
    · exact Or.inl hEq
    · have hsub8 : ∀ w ∈ h.erase z, w.1 < 8 := fun w hw ↦ by
        rcases mem_erase.mp hw with ⟨hwz, hwh⟩; by_contra hge8
        exact hEq (hlin.eq_of_pair_subset hh he₀ hwz hwh hzh (memS₀ w hge8) hzS₀)
      let p : Finset (Fin 8) := univ.filter fun i ↦ emb8 i ∈ h.erase z
      have hp_map : p.map emb8 = h.erase z := by
        ext w; simp only [p, mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hEq'⟩ ↦ hEq' ▸ hi, fun hw ↦ ⟨⟨w.1, hsub8 w hw⟩, hw, Fin.ext rfl⟩⟩
      have hp_col : p ∈ colEdgesFin8 G' z := mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, by
          rw [← card_map emb8, hp_map, card_erase_of_mem hzh, G'.edge_card h hh]⟩,
          by rw [hp_map, insert_erase hzh]; exact hh⟩
      have hh_eq : h = insert z (p.map emb8) := by rw [hp_map, insert_erase hzh]
      simp only [S₀, mem_insert, mem_singleton] at hzS₀
      rcases hzS₀ with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨p, hp_col, hh_eq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp_col, hh_eq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp_col, hh_eq⟩)))
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hS
    have hsub8 : ∀ w ∈ h, w.1 < 8 := fun w hw ↦ by
      by_contra hge8; exact disjoint_left.mp hS hw (memS₀ w hge8)
    let e : Finset (Fin 8) := univ.filter fun i ↦ emb8 i ∈ h
    have he_map : e.map emb8 = h := by
      ext w; simp only [e, mem_map, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq'⟩ ↦ hEq' ▸ hi, fun hw ↦ ⟨⟨w.1, hsub8 w hw⟩, hw, Fin.ext rfl⟩⟩
    exact Or.inr (Or.inl ⟨e, (hH₁ e (by rw [← card_map emb8, he_map, G'.edge_card h hh])).mp
      (he_map.symm ▸ hh), he_map.symm⟩)

private lemma fin11_degree_decomp {G' : UniformHypergraph 3 (Fin 11)}
    (hlin : G'.IsLinear) (he₀ : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges) (c : Fin 6)
    (hH₁ : ∀ e : Finset (Fin 8), #e = 3 → (e.map emb8 ∈ G'.edges ↔ e ∈ caseEdges c)) (w : Fin 8) :
    G'.degree (emb8 w) =
      #((caseEdges c).filter (w ∈ ·)) +
      #((colEdgesFin8 G' 8 ∪ colEdgesFin8 G' 9 ∪ colEdgesFin8 G' 10).filter (w ∈ ·)) := by
  let R := colEdgesFin8 G' 8; let Gr := colEdgesFin8 G' 9; let Bl := colEdgesFin8 G' 10
  have hd_RG : Disjoint R Gr := colEdges_disjoint hlin (by decide) (by decide)
  have hd_RB : Disjoint R Bl := colEdges_disjoint hlin (by decide) (by decide)
  have hd_GB : Disjoint Gr Bl := colEdges_disjoint hlin (by decide) (by decide)
  have hinj_emb : Function.Injective (fun e : Finset (Fin 8) ↦ e.map emb8) :=
    (Finset.mapEmbedding emb8).injective
  have hinj_col : ∀ {z : Fin 11}, 8 ≤ z.1 →
      Function.Injective (fun p : Finset (Fin 8) ↦ insert z (p.map emb8)) :=
    fun {z} hz p₁ p₂ hEq ↦ hinj_emb (by
      dsimp only
      rw [← erase_insert (notMem_map_emb8_of_ge_eight p₁ hz),
        ← erase_insert (notMem_map_emb8_of_ge_eight p₂ hz)]
      exact congrArg (fun s : Finset (Fin 11) ↦ s.erase z) hEq)
  have hd_col_img : ∀ {z₁ z₂ : Fin 11}, 8 ≤ z₁.1 → z₁ ≠ z₂ →
      Disjoint (((colEdgesFin8 G' z₁).filter (w ∈ ·)).image fun p ↦ insert z₁ (p.map emb8))
        (((colEdgesFin8 G' z₂).filter (w ∈ ·)).image fun p ↦ insert z₂ (p.map emb8)) := by
    intro z₁ z₂ hz₁ hz₁₂; refine disjoint_left.mpr fun h h1 h2 ↦ ?_
    rcases mem_image.mp h1 with ⟨p₁, _, rfl⟩; rcases mem_image.mp h2 with ⟨p₂, _, hp₂⟩
    rcases mem_insert.mp (by rw [hp₂]; exact mem_insert_self _ _ :
      z₁ ∈ insert z₂ (p₂.map emb8)) with rfl | hm
    · exact hz₁₂ rfl
    · exact notMem_map_emb8_of_ge_eight p₂ hz₁ hm
  have hdisj_inc : Disjoint (((caseEdges c).filter (w ∈ ·)).image (·.map emb8))
      (((R.filter (w ∈ ·)).image fun p ↦ insert 8 (p.map emb8)) ∪
        ((Gr.filter (w ∈ ·)).image fun p ↦ insert 9 (p.map emb8)) ∪
        ((Bl.filter (w ∈ ·)).image fun p ↦ insert 10 (p.map emb8))) := by
    refine disjoint_left.mpr fun h h1 h2 ↦ ?_
    rcases mem_image.mp h1 with ⟨e, _, rfl⟩; simp only [mem_union, mem_image] at h2
    rcases h2 with (⟨p, _, hp⟩ | ⟨p, _, hp⟩) | ⟨p, _, hp⟩
    · exact notMem_map_emb8_of_ge_eight e (by decide : 8 ≤ (8 : Fin 11).1)
        (hp ▸ mem_insert_self _ _)
    · exact notMem_map_emb8_of_ge_eight e (by decide : 8 ≤ (9 : Fin 11).1)
        (hp ▸ mem_insert_self _ _)
    · exact notMem_map_emb8_of_ge_eight e (by decide : 8 ≤ (10 : Fin 11).1)
        (hp ▸ mem_insert_self _ _)
  have hinc_eq : G'.incEdges (emb8 w) =
      (((caseEdges c).filter (w ∈ ·)).image (·.map emb8)) ∪
      (((R.filter (w ∈ ·)).image fun p ↦ insert 8 (p.map emb8)) ∪
       ((Gr.filter (w ∈ ·)).image fun p ↦ insert 9 (p.map emb8)) ∪
       ((Bl.filter (w ∈ ·)).image fun p ↦ insert 10 (p.map emb8))) := by
    ext h; simp only [mem_incEdges_iff, mem_union, mem_image, mem_filter]
    constructor
    · rintro ⟨hh, hwh⟩
      rcases fin11_edges_partition hlin he₀ c hH₁ hh with rfl | ⟨e, he, rfl⟩ | ⟨p, hp, rfl⟩ |
          ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exfalso; simp only [mem_insert, mem_singleton] at hwh
        rcases hwh with h1 | h1 | h1 <;> exact emb8_ne_of_ge_eight w (by decide) h1
      · rcases mem_map.mp hwh with ⟨i, hi, hiw⟩
        exact Or.inl ⟨e, ⟨he, emb8.injective hiw ▸ hi⟩, rfl⟩
      · rcases mem_map.mp ((mem_insert.mp hwh).resolve_left (emb8_ne_of_ge_eight w (by decide)))
          with ⟨i, hi, hiw⟩
        exact Or.inr (Or.inl (Or.inl ⟨p, ⟨hp, emb8.injective hiw ▸ hi⟩, rfl⟩))
      · rcases mem_map.mp ((mem_insert.mp hwh).resolve_left (emb8_ne_of_ge_eight w (by decide)))
          with ⟨i, hi, hiw⟩
        exact Or.inr (Or.inl (Or.inr ⟨p, ⟨hp, emb8.injective hiw ▸ hi⟩, rfl⟩))
      · rcases mem_map.mp ((mem_insert.mp hwh).resolve_left (emb8_ne_of_ge_eight w (by decide)))
          with ⟨i, hi, hiw⟩
        exact Or.inr (Or.inr ⟨p, ⟨hp, emb8.injective hiw ▸ hi⟩, rfl⟩)
    · rintro (⟨e, ⟨he, hwe⟩, rfl⟩ |
          ((⟨p, ⟨hp, hwp⟩, rfl⟩ | ⟨p, ⟨hp, hwp⟩, rfl⟩) | ⟨p, ⟨hp, hwp⟩, rfl⟩))
      · exact ⟨(hH₁ e ((caseGraph c).edge_card e (edges_caseGraph c ▸ he))).mpr he,
          mem_map_of_mem emb8 hwe⟩
      · exact ⟨(mem_filter.mp hp).2, mem_insert_of_mem (mem_map_of_mem emb8 hwp)⟩
      · exact ⟨(mem_filter.mp hp).2, mem_insert_of_mem (mem_map_of_mem emb8 hwp)⟩
      · exact ⟨(mem_filter.mp hp).2, mem_insert_of_mem (mem_map_of_mem emb8 hwp)⟩
  have hallCol_filt : (R ∪ Gr ∪ Bl).filter (w ∈ ·) =
      R.filter (w ∈ ·) ∪ Gr.filter (w ∈ ·) ∪ Bl.filter (w ∈ ·) := by
    ext p; simp only [mem_filter, mem_union, or_and_right]
  rw [degree_def, hinc_eq, card_union_of_disjoint hdisj_inc,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨hd_col_img (by decide) (by decide), hd_col_img (by decide) (by decide)⟩),
    card_union_of_disjoint (hd_col_img (by decide) (by decide)),
    card_image_of_injective _ hinj_emb,
    card_image_of_injective _ (hinj_col (z := 8) (by decide)),
    card_image_of_injective _ (hinj_col (z := 9) (by decide)),
    card_image_of_injective _ (hinj_col (z := 10) (by decide)),
    show (colEdgesFin8 G' 8 ∪ colEdgesFin8 G' 9 ∪ colEdgesFin8 G' 10).filter (w ∈ ·) =
        R.filter (w ∈ ·) ∪ Gr.filter (w ∈ ·) ∪ Bl.filter (w ∈ ·) from hallCol_filt,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨hd_RB.mono (filter_subset _ _) (filter_subset _ _),
       hd_GB.mono (filter_subset _ _) (filter_subset _ _)⟩),
    card_union_of_disjoint (hd_RG.mono (filter_subset _ _) (filter_subset _ _))]

private lemma colEdges_cover_of_degree_five {G' : UniformHypergraph 3 (Fin 11)}
    (hlin : G'.IsLinear) (he₀ : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges)
    {z : Fin 11} (hz : z ∈ ({8, 9, 10} : Finset (Fin 11))) (hdz : G'.degree z = 5) (x : Fin 8) :
    ∃ p ∈ colEdgesFin8 G' z, x ∈ p := by
  obtain ⟨hcz, hpdz⟩ := colEdges_spec hlin he₀ hz
  have hcardU : #((colEdgesFin8 G' z).biUnion id) = 8 := by
    rw [card_biUnion hpdz]
    calc ∑ p ∈ colEdgesFin8 G' z, #p
        = ∑ _p ∈ colEdgesFin8 G' z, 2 :=
          sum_congr rfl fun p hp ↦ (mem_powersetCard.mp (mem_filter.mp hp).1).2
      _ = 8 := by simp [hcz, hdz]
  have huniv : (colEdgesFin8 G' z).biUnion id = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hcardU])
  rcases mem_biUnion.mp (huniv.symm ▸ mem_univ x) with ⟨p, hp, hxp⟩
  exact ⟨p, hp, hxp⟩

private lemma case6_not_all_degree_four {G' : UniformHypergraph 3 (Fin 11)}
    (hlin : G'.IsLinear) (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G')
    (he₀ : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges) (hd8 : G'.degree 8 = 5)
    (hallCol_card : #(colEdgesFin8 G' 8 ∪ colEdgesFin8 G' 9 ∪ colEdgesFin8 G' 10) = 10)
    (hH₁ : ∀ e : Finset (Fin 8), #e = 3 → (e.map emb8 ∈ G'.edges ↔ e ∈ caseEdges 5))
    (hall4 : ∀ i : Fin 8, G'.degree (emb8 i) = 4) : False := by
  let R := colEdgesFin8 G' 8
  let allCol := R ∪ colEdgesFin8 G' 9 ∪ colEdgesFin8 G' 10
  have hallCol_allow := colEdges_subset_allowed hlin h2p2 he₀ 5 hH₁
  obtain ⟨hR_card, hR_pd⟩ :=
    colEdges_spec hlin he₀ (by decide : (8 : Fin 11) ∈ ({8, 9, 10} : Finset (Fin 11)))
  obtain ⟨hmid_info, _⟩ := case6_mid_deg_and_allowed
  obtain ⟨hc4Mid_cov, _, hc4Mid_card, _⟩ := case6_cov_mid_cor
  have hmid_all : ∀ w ∈ ({1, 3, 5, 7} : Finset (Fin 8)),
      allCol.filter (w ∈ ·) = (allowedPairsSet 5).filter (w ∈ ·) := fun w hw ↦ by
    refine eq_of_subset_of_card_le (filter_subset_filter _ hallCol_allow) ?_
    have hd4 := hall4 w
    rw [fin11_degree_decomp hlin he₀ 5 hH₁ w, (hmid_info w hw).1] at hd4
    change 1 + #(allCol.filter (w ∈ ·)) = 4 at hd4
    rw [(hmid_info w hw).2]; omega
  have hallCol_eq : allCol = c4MidCol10 :=
    (eq_of_subset_of_card_le (fun p hp ↦ by
      obtain ⟨w, hw, hpw⟩ := hc4Mid_cov p hp; exact (mem_filter.mp (hmid_all w hw ▸ hpw)).1)
      (by rw [hc4Mid_card, hallCol_card])).symm
  have hR_m := c4MidCol10_four_matchings
    (hallCol_eq ▸ subset_union_left.trans subset_union_left) (by omega) hR_pd
  have hgb_edge : ∀ p ∈ c4MidCol10, p ∉ R →
      ∃ z : Fin 11, (z = 9 ∨ z = 10) ∧ insert z (p.map emb8) ∈ G'.edges := fun p hp hpR ↦ by
    rcases mem_union.mp (hallCol_eq.symm ▸ hp) with hpRG | hpB
    · exact ⟨9, Or.inl rfl, (mem_filter.mp ((mem_union.mp hpRG).resolve_left hpR)).2⟩
    · exact ⟨10, Or.inr rfl, (mem_filter.mp hpB).2⟩
  have h_contra : ∀ (p₁ p₂ r₀ b₀ : Finset (Fin 8)),
      p₁ ∈ c4MidCol10 → p₁ ∉ R → p₂ ∈ c4MidCol10 → p₂ ∉ R → p₁ ≠ p₂ →
      (p₁ ∩ p₂).Nonempty → b₀ ∈ caseEdges 5 → #b₀ = 3 → r₀ ∈ R → (b₀ ∩ r₀).Nonempty →
      Disjoint (p₁ ∪ p₂) (b₀ ∪ r₀) → False := by
    intro p₁ p₂ r₀ b₀ hp₁ hnp₁ hp₂ hnp₂ hp₁₂ hi₁₂ hb₀ hb₀3 hr₀ hir₀ hdisj
    obtain ⟨z₁, hz₁, he₁⟩ := hgb_edge p₁ hp₁ hnp₁
    obtain ⟨z₂, hz₂, he₂⟩ := hgb_edge p₂ hp₂ hnp₂
    have hbG := (hH₁ b₀ hb₀3).mpr hb₀; have hrG := (mem_filter.mp hr₀).2
    have hz_ge : ∀ {z : Fin 11}, (z = 9 ∨ z = 10) → 8 ≤ z.1 := fun hz ↦ by
      rcases hz with rfl | rfl <;> decide
    have hne_gb : insert z₁ (p₁.map emb8) ≠ insert z₂ (p₂.map emb8) := fun hEq ↦ by
      by_cases hzz : z₁ = z₂
      · subst hzz
        exact hp₁₂ ((Finset.mapEmbedding emb8).injective (by
          change p₁.map emb8 = p₂.map emb8
          rw [← erase_insert (notMem_map_emb8_of_ge_eight p₁ (hz_ge hz₁)),
            ← erase_insert (notMem_map_emb8_of_ge_eight p₂ (hz_ge hz₁)), hEq]))
      · rcases mem_insert.mp (hEq ▸ mem_insert_self _ _ : z₁ ∈ insert z₂ (p₂.map emb8)) with
          rfl | hm
        · exact hzz rfl
        · exact notMem_map_emb8_of_ge_eight p₂ (hz_ge hz₁) hm
    have hi_gb : (insert z₁ (p₁.map emb8) ∩ insert z₂ (p₂.map emb8)).Nonempty := by
      rcases hi₁₂ with ⟨u, hu⟩; rcases mem_inter.mp hu with ⟨hu₁, hu₂⟩
      exact ⟨emb8 u, mem_inter.mpr ⟨mem_insert_of_mem (mem_map_of_mem emb8 hu₁),
        mem_insert_of_mem (mem_map_of_mem emb8 hu₂)⟩⟩
    have hne_br : b₀.map emb8 ≠ insert 8 (r₀.map emb8) := fun h ↦
      notMem_map_emb8_of_ge_eight b₀ (by decide : 8 ≤ (8 : Fin 11).1) (h ▸ mem_insert_self _ _)
    have hi_br : (b₀.map emb8 ∩ insert 8 (r₀.map emb8)).Nonempty := by
      rcases hir₀ with ⟨u, hu⟩; rcases mem_inter.mp hu with ⟨hub, hur⟩
      exact ⟨emb8 u, mem_inter.mpr ⟨mem_map_of_mem emb8 hub,
        mem_insert_of_mem (mem_map_of_mem emb8 hur)⟩⟩
    have hdisjG : Disjoint (insert z₁ (p₁.map emb8) ∪ insert z₂ (p₂.map emb8))
        (b₀.map emb8 ∪ insert 8 (r₀.map emb8)) := by
      refine disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      have hz_ne8 : ∀ {z : Fin 11}, (z = 9 ∨ z = 10) → z ≠ 8 := fun hz ↦ by
        rcases hz with rfl | rfl <;> decide
      have hw₁' : w = z₁ ∨ w = z₂ ∨ w ∈ (p₁ ∪ p₂).map emb8 := by
        rw [map_union]
        rcases mem_union.mp hw₁ with h1 | h2
        · exact (mem_insert.mp h1).imp_right fun hm ↦ Or.inr (mem_union_left _ hm)
        · exact Or.inr ((mem_insert.mp h2).imp_right fun hm ↦ mem_union_right _ hm)
      have hw₂' : w = 8 ∨ w ∈ (b₀ ∪ r₀).map emb8 := by
        rw [map_union]
        rcases mem_union.mp hw₂ with h1 | h2
        · exact Or.inr (mem_union_left _ h1)
        · exact (mem_insert.mp h2).imp_right fun hm ↦ mem_union_right _ hm
      rcases hw₁' with rfl | rfl | hw₁m <;> rcases hw₂' with h8 | hw₂m
      · exact hz_ne8 hz₁ h8
      · exact notMem_map_emb8_of_ge_eight (b₀ ∪ r₀) (hz_ge hz₁) hw₂m
      · exact hz_ne8 hz₂ h8
      · exact notMem_map_emb8_of_ge_eight (b₀ ∪ r₀) (hz_ge hz₂) hw₂m
      · exact notMem_map_emb8_of_ge_eight (p₁ ∪ p₂) (by decide : 8 ≤ (8 : Fin 11).1) (h8 ▸ hw₁m)
      · rcases mem_map.mp hw₁m with ⟨i, hi, rfl⟩; rcases mem_map.mp hw₂m with ⟨j, hj, hij⟩
        exact disjoint_left.mp hdisj hi (emb8.injective hij ▸ hj)
    exact h2p2 (embeds_two_p2_of_disjoint_p2_sets hdisjG
      (embeds_p2_induce_of_inter hlin he₁ he₂ hne_gb hi_gb)
      (embeds_p2_induce_of_inter hlin hbG hrG hne_br hi_br))
  rcases hR_m with hR1 | hR2
  · exact h_contra {1, 5} {1, 6} {2, 7} {2, 3, 4}
      (List.mem_toFinset.mpr (by decide)) (by rw [show R = c4Match1 from hR1]; decide)
      (List.mem_toFinset.mpr (by decide)) (by rw [show R = c4Match1 from hR1]; decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [show R = c4Match1 from hR1]; decide) (by decide) (by decide)
  · exact h_contra {1, 5} {0, 5} {4, 7} {2, 3, 4}
      (List.mem_toFinset.mpr (by decide)) (by rw [show R = c4Match2 from hR2]; decide)
      (List.mem_toFinset.mpr (by decide)) (by rw [show R = c4Match2 from hR2]; decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [show R = c4Match2 from hR2]; decide) (by decide) (by decide)

private lemma case6_uniqueness_553 {G' : UniformHypergraph 3 (Fin 11)}
    (hlin : G'.IsLinear) (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G')
    (hdeg_bounds : ∀ x : Fin 11, 3 ≤ G'.degree x ∧ G'.degree x ≤ 5)
    (hdeg_sum8 : ∀ {v a b : Fin 11},
      ({v, a, b} : Finset (Fin 11)) ∈ G'.edges → G'.degree v = 5 →
      G'.degree a + G'.degree b = 8)
    (he₀ : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges)
    (hd8 : G'.degree 8 = 5) (h9_5 : G'.degree 9 = 5) (h10_3 : G'.degree 10 = 3)
    (hH₁ : ∀ e : Finset (Fin 8), #e = 3 → (e.map emb8 ∈ G'.edges ↔ e ∈ caseEdges 5)) :
    G'.IsIso extremalG0 := by
  let R := colEdgesFin8 G' 8; let Gr := colEdgesFin8 G' 9; let Bl := colEdgesFin8 G' 10
  let allCol := R ∪ Gr ∪ Bl
  obtain ⟨hR_card, hR_pd⟩ :=
    colEdges_spec hlin he₀ (by decide : (8 : Fin 11) ∈ ({8, 9, 10} : Finset (Fin 11)))
  obtain ⟨hGr_card, hGr_pd⟩ :=
    colEdges_spec hlin he₀ (by decide : (9 : Fin 11) ∈ ({8, 9, 10} : Finset (Fin 11)))
  obtain ⟨hBl_card, _⟩ :=
    colEdges_spec hlin he₀ (by decide : (10 : Fin 11) ∈ ({8, 9, 10} : Finset (Fin 11)))
  have hd_RG : Disjoint R Gr := colEdges_disjoint hlin (by decide) (by decide)
  have hd_RB : Disjoint R Bl := colEdges_disjoint hlin (by decide) (by decide)
  have hd_GB : Disjoint Gr Bl := colEdges_disjoint hlin (by decide) (by decide)
  have hallCol_card : #allCol = 10 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_RB, hd_GB⟩),
      card_union_of_disjoint hd_RG, hR_card, hGr_card, hBl_card, hd8, h9_5, h10_3]
  have hallCol_allow := colEdges_subset_allowed hlin h2p2 he₀ 5 hH₁
  obtain ⟨hmid_info, hcor_info⟩ := case6_mid_deg_and_allowed
  obtain ⟨_, hc4Cor_cov, _, hc4Cor_card⟩ := case6_cov_mid_cor
  have hmid_le4 : ∀ w ∈ ({1, 3, 5, 7} : Finset (Fin 8)), G'.degree (emb8 w) ≤ 4 := fun w hw ↦ by
    rw [fin11_degree_decomp hlin he₀ 5 hH₁ w, (hmid_info w hw).1]
    have hle := card_le_card (filter_subset_filter (w ∈ ·) hallCol_allow)
    rw [(hmid_info w hw).2] at hle; omega
  have hdeg_rg_sum : ∀ {x y : Fin 8}, ({x, y} : Finset (Fin 8)) ∈ R ∪ Gr →
      G'.degree (emb8 x) + G'.degree (emb8 y) = 8 := fun {x y} hxy ↦ by
    rcases mem_union.mp hxy with hpR | hpG
    · exact hdeg_sum8 (by simpa using (mem_filter.mp hpR).2) hd8
    · exact hdeg_sum8 (by simpa using (mem_filter.mp hpG).2) h9_5
  have hrg_neighbors : ∀ x : Fin 8, ∃ y₁ y₂ : Fin 8, y₁ ≠ y₂ ∧
      ({x, y₁} : Finset (Fin 8)) ∈ R ∧ ({x, y₂} : Finset (Fin 8)) ∈ Gr := fun x ↦ by
    obtain ⟨pR, hpR, hxpR⟩ := colEdges_cover_of_degree_five hlin he₀ (by decide) hd8 x
    obtain ⟨pG, hpG, hxpG⟩ := colEdges_cover_of_degree_five hlin he₀ (by decide) h9_5 x
    obtain ⟨y₁, hy₁⟩ := card_eq_one.mp (by
      rw [card_erase_of_mem hxpR, (mem_powersetCard.mp (mem_filter.mp hpR).1).2])
    obtain ⟨y₂, hy₂⟩ := card_eq_one.mp (by
      rw [card_erase_of_mem hxpG, (mem_powersetCard.mp (mem_filter.mp hpG).1).2])
    have hpR_eq : pR = {x, y₁} := by rw [← insert_erase hxpR, hy₁]
    have hpG_eq : pG = {x, y₂} := by rw [← insert_erase hxpG, hy₂]
    exact ⟨y₁, y₂, fun h ↦ disjoint_left.mp hd_RG (hpR_eq ▸ hpR) (h ▸ hpG_eq ▸ hpG),
      hpR_eq ▸ hpR, hpG_eq ▸ hpG⟩
  have hcor_of_deg5 : ∀ x : Fin 8, G'.degree (emb8 x) = 5 →
      x ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := fun x hdx ↦ by
    by_contra hnot; have hmid : x ∈ ({1, 3, 5, 7} : Finset (Fin 8)) := by fin_cases x <;> simp_all
    have := hmid_le4 x hmid; omega
  have hdeg5_c4_edge : ∀ {a b d : Fin 8}, ({a, b, d} : Finset (Fin 8)) ∈ caseEdges 5 →
      G'.degree (emb8 a) = 5 → G'.degree (emb8 b) ≤ 4 → G'.degree (emb8 d) ≤ 4 →
      G'.degree (emb8 b) = 4 ∧ G'.degree (emb8 d) = 4 := by
    intro a b d habd hda hdb hdd
    have he : ({emb8 a, emb8 b, emb8 d} : Finset (Fin 11)) ∈ G'.edges := by
      simpa using (hH₁ {a, b, d} ((caseGraph 5).edge_card _ (edges_caseGraph 5 ▸ habd))).mpr habd
    have h8 := hdeg_sum8 he hda; omega
  have hcor_prop : ∀ {c₀ opp m₁ m₂ adj₁ adj₂ : Fin 8},
      (allowedPairsSet 5).filter (c₀ ∈ ·) = {{c₀, opp}, {c₀, m₁}, {c₀, m₂}} →
      m₁ ∈ ({1, 3, 5, 7} : Finset (Fin 8)) → m₂ ∈ ({1, 3, 5, 7} : Finset (Fin 8)) →
      ({adj₁, m₁, opp} : Finset (Fin 8)) ∈ caseEdges 5 →
      ({adj₂, m₂, opp} : Finset (Fin 8)) ∈ caseEdges 5 →
      G'.degree (emb8 c₀) = 5 →
      (G'.degree (emb8 adj₁) = 5 ↔ G'.degree (emb8 opp) = 5) ∧
        (G'.degree (emb8 adj₂) = 5 ↔ G'.degree (emb8 opp) = 5) := by
    intro c₀ opp m₁ m₂ adj₁ adj₂ hfilt hm1 hm2 he₁ he₂ hdc₀
    obtain ⟨y₁, y₂, hy₁₂, hy₁R, hy₂G⟩ := hrg_neighbors c₀
    have hy_in : ∀ {y : Fin 8}, ({c₀, y} : Finset (Fin 8)) ∈ R ∪ Gr →
        y = opp ∨ y = m₁ ∨ y = m₂ := fun {y} hy ↦ by
      have hmem : ({c₀, y} : Finset (Fin 8)) ∈ {{c₀, opp}, {c₀, m₁}, {c₀, m₂}} :=
        hfilt ▸ mem_filter.mpr ⟨hallCol_allow (mem_union_left _ hy), by simp⟩
      have hpair_eq : ∀ u : Fin 8, ({c₀, y} : Finset (Fin 8)) = {c₀, u} → y = u := fun u hEq ↦ by
        rcases mem_insert.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self y)) with hyc | hyu
        · subst hyc
          have hu_mem : u ∈ ({y, y} : Finset (Fin 8)) :=
            hEq.symm ▸ mem_insert_of_mem (mem_singleton_self u)
          simp only [mem_insert, mem_singleton, or_self] at hu_mem; exact hu_mem.symm
        · exact mem_singleton.mp hyu
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact Or.inl (hpair_eq opp h)
      · exact Or.inr (Or.inl (hpair_eq m₁ h))
      · exact Or.inr (Or.inr (hpair_eq m₂ h))
    have hdy₁ : G'.degree (emb8 y₁) = 3 := by
      have := hdeg_rg_sum (mem_union_left _ hy₁R); omega
    have hdy₂ : G'.degree (emb8 y₂) = 3 := by
      have := hdeg_rg_sum (mem_union_right _ hy₂G); omega
    have h1 := hy_in (mem_union_left _ hy₁R); have h2 := hy_in (mem_union_right _ hy₂G)
    have hnot44 : ∀ {adj m : Fin 8}, m ∈ ({1, 3, 5, 7} : Finset (Fin 8)) →
        ({adj, m, opp} : Finset (Fin 8)) ∈ caseEdges 5 →
        (G'.degree (emb8 opp) = 3 ∨ G'.degree (emb8 m) = 3) →
        (G'.degree (emb8 adj) = 5 ↔ G'.degree (emb8 opp) = 5) := fun {adj m} hm hed hor ↦ by
      have hdm4 := hmid_le4 m hm
      have hadj5 := (hdeg_bounds (emb8 adj)).2; have hopp5 := (hdeg_bounds (emb8 opp)).2
      refine ⟨fun hadj ↦ by by_contra hopp; have := hdeg5_c4_edge hed hadj hdm4 (by omega); omega,
        fun hopp ↦ by
          have hed' : ({opp, m, adj} : Finset (Fin 8)) ∈ caseEdges 5 := by
            have hset : ({opp, m, adj} : Finset (Fin 8)) = {adj, m, opp} := by
              ext w; simp only [mem_insert, mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
            rwa [hset]
          by_contra hadj; have := hdeg5_c4_edge hed' hopp hdm4 (by omega); omega⟩
    have hor1 : G'.degree (emb8 opp) = 3 ∨ G'.degree (emb8 m₁) = 3 := by
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first | exact (hy₁₂ rfl).elim | exact Or.inl hdy₁ | exact Or.inl hdy₂ |
          exact Or.inr hdy₁ | exact Or.inr hdy₂
    have hor2 : G'.degree (emb8 opp) = 3 ∨ G'.degree (emb8 m₂) = 3 := by
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first | exact (hy₁₂ rfl).elim | exact Or.inl hdy₁ | exact Or.inl hdy₂ |
          exact Or.inr hdy₁ | exact Or.inr hdy₂
    exact ⟨hnot44 hm1 he₁ hor1, hnot44 hm2 he₂ hor2⟩
  let F5 := (univ : Finset (Fin 8)).filter fun i ↦ G'.degree (emb8 i) = 5
  have htwo_deg5 : 2 ≤ #F5 := by
    by_contra hlt2
    have hnot0 : 1 ≤ #F5 := by
      by_contra h0
      have hnone : ∀ i : Fin 8, G'.degree (emb8 i) ≠ 5 := fun i hi ↦ by
        have him : i ∈ F5 := mem_filter.mpr ⟨mem_univ i, hi⟩
        have := card_pos.mpr ⟨i, him⟩; omega
      have hno3 : ∀ i : Fin 8, G'.degree (emb8 i) ≠ 3 := fun i hi ↦ by
        obtain ⟨y₁, _, _, hy₁R, _⟩ := hrg_neighbors i
        have := hdeg_rg_sum (mem_union_left _ hy₁R); exact hnone y₁ (by omega)
      exact case6_not_all_degree_four hlin h2p2 he₀ hd8 hallCol_card hH₁ fun i ↦ by
        have hb := hdeg_bounds (emb8 i); have h5 := hnone i; have h3 := hno3 i; omega
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp (by omega : #F5 = 1)
    have hu_mem : u ∈ F5 := by rw [hu_eq]; exact mem_singleton_self u
    have hdu : G'.degree (emb8 u) = 5 := (mem_filter.mp hu_mem).2
    obtain ⟨y₁, _, _, hy₁R, _⟩ := hrg_neighbors u
    have hdy₁ : G'.degree (emb8 y₁) = 3 := by have := hdeg_rg_sum (mem_union_left _ hy₁R); omega
    obtain ⟨_, z, _, _, hzG⟩ := hrg_neighbors y₁
    have hdz : G'.degree (emb8 z) = 5 := by have := hdeg_rg_sum (mem_union_right _ hzG); omega
    have hz_mem : z ∈ F5 := mem_filter.mpr ⟨mem_univ z, hdz⟩
    have hzu : z = u := by rwa [hu_eq, mem_singleton] at hz_mem
    subst hzu; exact disjoint_left.mp hd_RG hy₁R (pair_comm y₁ z ▸ hzG)
  obtain ⟨hc0_al, hc2_al, hc4_al, _⟩ := case6_corner_allowed
  have hp0 := fun h ↦ hcor_prop (opp := 4) (m₁ := 3) (m₂ := 5) (adj₁ := 2) (adj₂ := 6)
    (by rw [hc0_al]; decide) (by decide) (by decide) (by decide) (by decide) h
  have hp2 := fun h ↦ hcor_prop (opp := 6) (m₁ := 5) (m₂ := 7) (adj₁ := 4) (adj₂ := 0)
    (by rw [hc2_al]; decide) (by decide) (by decide) (by decide) (by decide) h
  have hp4 := fun h ↦ hcor_prop (opp := 0) (m₁ := 1) (m₂ := 7) (adj₁ := 2) (adj₂ := 6)
    (by rw [hc4_al]; decide) (by decide) (by decide) (by decide) (by decide) h
  have hall_of_0 : G'.degree (emb8 0) = 5 →
      (G'.degree (emb8 2) = 5 ∨ G'.degree (emb8 4) = 5 ∨ G'.degree (emb8 6) = 5) →
      G'.degree (emb8 0) = 5 ∧ G'.degree (emb8 2) = 5 ∧
        G'.degree (emb8 4) = 5 ∧ G'.degree (emb8 6) = 5 := by
    intro h0 h246
    obtain ⟨h24, h64⟩ := hp0 h0
    have h4 : G'.degree (emb8 4) = 5 := h246.elim h24.mp fun h46 ↦ h46.elim id h64.mp
    exact ⟨h0, h24.mpr h4, h4, h64.mpr h4⟩
  have hall_cor5 : G'.degree (emb8 0) = 5 ∧ G'.degree (emb8 2) = 5 ∧
      G'.degree (emb8 4) = 5 ∧ G'.degree (emb8 6) = 5 := by
    obtain ⟨u, v, hu, hv, huv⟩ := one_lt_card_iff.mp (by omega : 1 < #F5)
    have hdu := (mem_filter.mp hu).2; have hdv := (mem_filter.mp hv).2
    have huC : u = 0 ∨ u = 2 ∨ u = 4 ∨ u = 6 := by
      have := hcor_of_deg5 u hdu; simp only [mem_insert, mem_singleton] at this; exact this
    have hvC : v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6 := by
      have := hcor_of_deg5 v hdv; simp only [mem_insert, mem_singleton] at this; exact this
    rcases huC with rfl | rfl | rfl | rfl <;> rcases hvC with rfl | rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hall_of_0 hdu (Or.inl hdv)
    · exact hall_of_0 hdu (Or.inr (Or.inl hdv))
    · exact hall_of_0 hdu (Or.inr (Or.inr hdv))
    · exact hall_of_0 hdv (Or.inl hdu)
    · exact (huv rfl).elim
    · obtain ⟨h46, h06⟩ := hp2 hdu; have h6 := h46.mp hdv; exact ⟨h06.mpr h6, hdu, hdv, h6⟩
    · obtain ⟨h46, h06⟩ := hp2 hdu; exact ⟨h06.mpr hdv, hdu, h46.mpr hdv, hdv⟩
    · exact hall_of_0 hdv (Or.inr (Or.inl hdu))
    · obtain ⟨h46, h06⟩ := hp2 hdv; have h6 := h46.mp hdu; exact ⟨h06.mpr h6, hdv, hdu, h6⟩
    · exact (huv rfl).elim
    · obtain ⟨h20, h60⟩ := hp4 hdu; have h0 := h60.mp hdv; exact ⟨h0, h20.mpr h0, hdu, hdv⟩
    · exact hall_of_0 hdv (Or.inr (Or.inr hdu))
    · obtain ⟨h46, h06⟩ := hp2 hdv; exact ⟨h06.mpr hdu, hdv, h46.mpr hdu, hdu⟩
    · obtain ⟨h20, h60⟩ := hp4 hdv; have h0 := h60.mp hdu; exact ⟨h0, h20.mpr h0, hdv, hdu⟩
    · exact (huv rfl).elim
  obtain ⟨hd0, hd2, hd4, hd6⟩ := hall_cor5
  have hcor_all : ∀ w ∈ ({0, 2, 4, 6} : Finset (Fin 8)),
      allCol.filter (w ∈ ·) = (allowedPairsSet 5).filter (w ∈ ·) := fun w hw ↦ by
    refine eq_of_subset_of_card_le (filter_subset_filter _ hallCol_allow) ?_
    have hd5 : G'.degree (emb8 w) = 5 := by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    rw [fin11_degree_decomp hlin he₀ 5 hH₁ w, (hcor_info w hw).1] at hd5
    change 2 + #(allCol.filter (w ∈ ·)) = 5 at hd5
    rw [(hcor_info w hw).2]; omega
  have hallCol_eq : allCol = c4CornerCol10 :=
    (eq_of_subset_of_card_le (fun p hp ↦ by
      obtain ⟨w, hw, hpw⟩ := hc4Cor_cov p hp; exact (mem_filter.mp (hcor_all w hw ▸ hpw)).1)
      (by rw [hc4Cor_card, hallCol_card])).symm
  have h04_not_RG : ({0, 4} : Finset (Fin 8)) ∉ R ∪ Gr := fun h ↦ by have := hdeg_rg_sum h; omega
  have h26_not_RG : ({2, 6} : Finset (Fin 8)) ∉ R ∪ Gr := fun h ↦ by have := hdeg_rg_sum h; omega
  have hcyc_aux : c4CornerCol10List.all (fun p ↦
      decide (p = {0, 4} ∨ p = {2, 6} ∨ p ∈ c4MidCol10List)) = true := by decide
  have hcyc_of_cor : ∀ p ∈ c4CornerCol10, p ≠ {0, 4} → p ≠ {2, 6} → p ∈ c4MidCol10 := by
    intro p hp h1 h2
    rcases of_decide_eq_true (List.all_eq_true.mp hcyc_aux p (List.mem_toFinset.mp hp)) with
      rfl | rfl | hm
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · exact List.mem_toFinset.mpr hm
  have hR_cases := c4MidCol10_four_matchings
    (fun p hp ↦ hcyc_of_cor p (hallCol_eq ▸ mem_union_left _ (mem_union_left _ hp))
      (fun h ↦ h04_not_RG (mem_union_left _ (h ▸ hp)))
      (fun h ↦ h26_not_RG (mem_union_left _ (h ▸ hp)))) (by dsimp only [R]; omega) hR_pd
  have hGr_cases := c4MidCol10_four_matchings
    (fun p hp ↦ hcyc_of_cor p (hallCol_eq ▸ mem_union_left _ (mem_union_right _ hp))
      (fun h ↦ h04_not_RG (mem_union_right _ (h ▸ hp)))
      (fun h ↦ h26_not_RG (mem_union_right _ (h ▸ hp)))) (by dsimp only [Gr]; omega) hGr_pd
  have hBl_eq : Bl = {{0, 4}, {2, 6}} := by
    have h04_in := (mem_union.mp (hallCol_eq.symm ▸
      List.mem_toFinset.mpr (by decide) : {0, 4} ∈ allCol)).resolve_left h04_not_RG
    have h26_in := (mem_union.mp (hallCol_eq.symm ▸
      List.mem_toFinset.mpr (by decide) : {2, 6} ∈ allCol)).resolve_left h26_not_RG
    refine (eq_of_subset_of_card_le (fun p hp ↦ by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) ?_).symm
    have hc2 : #({{0, 4}, {2, 6}} : Finset (Finset (Fin 8))) = 2 := by decide
    dsimp only [Bl]; omega
  have hEdges_eq : G'.edges = reconstructedEdges R Gr Bl := by
    ext h; simp only [reconstructedEdges, mem_insert, mem_union, mem_image]
    constructor
    · intro hh
      rcases fin11_edges_partition hlin he₀ 5 hH₁ hh with rfl | ⟨e, he, rfl⟩ | ⟨p, hp, rfl⟩ |
          ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨e, he, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr ⟨p, hp, rfl⟩))
      · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
    · rintro (rfl | (((⟨e, he, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩))
      · exact he₀
      · exact (hH₁ e ((caseGraph 5).edge_card e (edges_caseGraph 5 ▸ he))).mpr he
      · exact (mem_filter.mp hp).2
      · exact (mem_filter.mp hp).2
      · exact (mem_filter.mp hp).2
  have hRG_eq : (R = c4Match1 ∧ Gr = c4Match2) ∨ (R = c4Match2 ∧ Gr = c4Match1) := by
    rcases hR_cases with hR1 | hR2 <;> rcases hGr_cases with hG1 | hG2
    · exfalso; exact disjoint_left.mp hd_RG
        (by rw [show R = c4Match1 from hR1]; decide : {0, 5} ∈ R)
        (by rw [show Gr = c4Match1 from hG1]; decide)
    · exact Or.inl ⟨hR1, hG2⟩
    · exact Or.inr ⟨hR2, hG1⟩
    · exfalso; exact disjoint_left.mp hd_RG
        (by rw [show R = c4Match2 from hR2]; decide : {0, 3} ∈ R)
        (by rw [show Gr = c4Match2 from hG2]; decide)
  have hfinish : ∀ swap : Bool,
      R = (if swap then c4Match2 else c4Match1) →
      Gr = (if swap then c4Match1 else c4Match2) → G'.IsIso extremalG0 := fun swap hR_eq hGr_eq ↦ by
    let φ : Fin 11 ≃ Fin 11 := Equiv.ofBijective (toG0Fun swap) (bijective_toG0Fun swap)
    have heq_G0 : G'.mapEquiv φ = extremalG0 := uniformHypergraph_eq_of_edges_eq (by
      rw [edges_mapEquiv, hEdges_eq, hR_eq, hGr_eq, hBl_eq, ← reconstructedEdges_image_toG0 swap]
      have heq_f : ∀ e : Finset (Fin 11), e.map φ.toEmbedding = e.image (toG0Fun swap) := fun e ↦ by
        ext y; simp only [mem_map, mem_image, Equiv.coe_toEmbedding]; rfl
      ext f; simp only [mem_map, mem_image]
      exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, (heq_f a).symm.trans hEq⟩,
        fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, (heq_f a).trans hEq⟩⟩)
    exact isIso_iff.mpr ⟨heq_G0 ▸ G'.isoMapEquiv φ⟩
  rcases hRG_eq with ⟨hR1, hG2⟩ | ⟨hR2, hG1⟩
  · exact hfinish false hR1 hG2
  · exact hfinish true hR2 hG1

private lemma fin11_uniqueness_from_caseGraph {G' : UniformHypergraph 3 (Fin 11)}
    (hlin : G'.IsLinear) (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G')
    (hdeg_bounds : ∀ x : Fin 11, 3 ≤ G'.degree x ∧ G'.degree x ≤ 5)
    (hdeg_sum8 : ∀ {v a b : Fin 11},
      ({v, a, b} : Finset (Fin 11)) ∈ G'.edges → G'.degree v = 5 →
      G'.degree a + G'.degree b = 8)
    (he₀ : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges) (hd8 : G'.degree 8 = 5)
    (hbranch : (G'.degree 9 = 5 ∧ G'.degree 10 = 3) ∨
      (G'.degree 9 = 4 ∧ G'.degree 10 = 4 ∧ ∀ i : Fin 8, G'.degree (emb8 i) = 4))
    (c : Fin 6)
    (hH₁ : ∀ e : Finset (Fin 8), #e = 3 → (e.map emb8 ∈ G'.edges ↔ e ∈ caseEdges c)) :
    G'.IsIso extremalG0 := by
  let R := colEdgesFin8 G' 8; let Gr := colEdgesFin8 G' 9; let Bl := colEdgesFin8 G' 10
  let allCol := R ∪ Gr ∪ Bl
  have hd_RG : Disjoint R Gr := colEdges_disjoint hlin (by decide) (by decide)
  have hd_RB : Disjoint R Bl := colEdges_disjoint hlin (by decide) (by decide)
  have hd_GB : Disjoint Gr Bl := colEdges_disjoint hlin (by decide) (by decide)
  obtain ⟨hR_card, _⟩ :=
    colEdges_spec hlin he₀ (by decide : (8 : Fin 11) ∈ ({8, 9, 10} : Finset (Fin 11)))
  obtain ⟨hGr_card, _⟩ :=
    colEdges_spec hlin he₀ (by decide : (9 : Fin 11) ∈ ({8, 9, 10} : Finset (Fin 11)))
  obtain ⟨hBl_card, _⟩ :=
    colEdges_spec hlin he₀ (by decide : (10 : Fin 11) ∈ ({8, 9, 10} : Finset (Fin 11)))
  have hallCol_card : #allCol = 10 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_RB, hd_GB⟩),
      card_union_of_disjoint hd_RG, hR_card, hGr_card, hBl_card, hd8]
    rcases hbranch with ⟨h9, h10⟩ | ⟨h9, h10, _⟩ <;> omega
  have hallCol_allow := colEdges_subset_allowed hlin h2p2 he₀ c hH₁
  by_cases hc4 : c.1 < 4
  · obtain ⟨w, hw_le2⟩ := cases1to4_low_degree c hc4
    have hdeg3 : 3 ≤ G'.degree (emb8 w) := (hdeg_bounds (emb8 w)).1
    have hfilt_le := card_le_card (filter_subset_filter (w ∈ ·) hallCol_allow)
    rw [fin11_degree_decomp hlin he₀ c hH₁ w] at hdeg3; omega
  by_cases hc5 : c = 4
  · subst hc5
    obtain ⟨h3_e, h3_al, h5_e, h5_al, h012_mem⟩ := case5_allowed_facts
    have h3_le : #(allCol.filter (3 ∈ ·)) ≤ 2 :=
      (card_le_card (filter_subset_filter (3 ∈ ·) hallCol_allow)).trans (h3_al ▸ by decide)
    have h5_le : #(allCol.filter (5 ∈ ·)) ≤ 2 :=
      (card_le_card (filter_subset_filter (5 ∈ ·) hallCol_allow)).trans (h5_al ▸ by decide)
    have h3_eq : G'.degree (emb8 3) = 3 := by
      have hb := hdeg_bounds (emb8 3)
      rw [fin11_degree_decomp hlin he₀ 4 hH₁ 3, h3_e] at hb ⊢
      dsimp only [allCol, R, Gr, Bl] at h3_le; omega
    have h5_eq : G'.degree (emb8 5) = 3 := by
      have hb := hdeg_bounds (emb8 5)
      rw [fin11_degree_decomp hlin he₀ 4 hH₁ 5, h5_e] at hb ⊢
      dsimp only [allCol, R, Gr, Bl] at h5_le; omega
    have h3_filt_eq : allCol.filter (3 ∈ ·) = {{0, 3}, {1, 3}} := by
      refine eq_of_subset_of_card_le ((filter_subset_filter _ hallCol_allow).trans h3_al.subset) ?_
      have hd3 := fin11_degree_decomp hlin he₀ 4 hH₁ 3
      have hc2 : #({{0, 3}, {1, 3}} : Finset (Finset (Fin 8))) = 2 := by decide
      rw [h3_eq, h3_e] at hd3
      dsimp only [allCol, R, Gr, Bl]; omega
    have h5_filt_eq : allCol.filter (5 ∈ ·) = {{1, 5}, {2, 5}} := by
      refine eq_of_subset_of_card_le ((filter_subset_filter _ hallCol_allow).trans h5_al.subset) ?_
      have hd5 := fin11_degree_decomp hlin he₀ 4 hH₁ 5
      have hc2 : #({{1, 5}, {2, 5}} : Finset (Finset (Fin 8))) = 2 := by decide
      rw [h5_eq, h5_e] at hd5
      dsimp only [allCol, R, Gr, Bl]; omega
    have h95 : G'.degree 9 = 5 := by
      rcases hbranch with ⟨h9, _⟩ | ⟨_, _, hall4⟩
      · exact h9
      · have := hall4 3; omega
    have hdeg5_of_hit : ∀ {x y : Fin 8}, G'.degree (emb8 x) = 3 →
        ({y, x} : Finset (Fin 8)) ∈ R ∪ Gr → G'.degree (emb8 y) = 5 := fun {x y} hdx hxy ↦ by
      rcases mem_union.mp hxy with hpR | hpG
      · have he : ({8, emb8 y, emb8 x} : Finset (Fin 11)) ∈ G'.edges := by
          simpa using (mem_filter.mp hpR).2
        have h8 := hdeg_sum8 he hd8; omega
      · have he : ({9, emb8 y, emb8 x} : Finset (Fin 11)) ∈ G'.edges := by
          simpa using (mem_filter.mp hpG).2
        have h8 := hdeg_sum8 he h95; omega
    have hpair_in_RG : ∀ (x a b : Fin 8), allCol.filter (x ∈ ·) = {{a, x}, {b, x}} →
        ({a, x} : Finset (Fin 8)) ∈ R ∪ Gr ∧ ({b, x} : Finset (Fin 8)) ∈ R ∪ Gr := by
      intro x a b hfilt
      obtain ⟨pR, hpR, hxpR⟩ := colEdges_cover_of_degree_five hlin he₀ (by decide) hd8 x
      obtain ⟨pG, hpG, hxpG⟩ := colEdges_cover_of_degree_five hlin he₀ (by decide) h95 x
      have hpR_in : pR ∈ ({{a, x}, {b, x}} : Finset (Finset (Fin 8))) :=
        hfilt ▸ mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hpR), hxpR⟩
      have hpG_in : pG ∈ ({{a, x}, {b, x}} : Finset (Finset (Fin 8))) :=
        hfilt ▸ mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ hpG), hxpG⟩
      have hpRG_ne : pR ≠ pG := fun h ↦ disjoint_left.mp hd_RG hpR (h ▸ hpG)
      rcases mem_insert.mp hpR_in with rfl | hpR' <;> rcases mem_insert.mp hpG_in with hG | hpG'
      · exact (hpRG_ne hG.symm).elim
      · exact ⟨mem_union_left _ hpR, mem_union_right _ (mem_singleton.mp hpG' ▸ hpG)⟩
      · exact ⟨mem_union_right _ (hG ▸ hpG), mem_union_left _ (mem_singleton.mp hpR' ▸ hpR)⟩
      · exact (hpRG_ne ((mem_singleton.mp hpR').trans (mem_singleton.mp hpG').symm)).elim
    obtain ⟨h03_RG, h13_RG⟩ := hpair_in_RG 3 0 1 h3_filt_eq
    obtain ⟨_, h25_RG⟩ := hpair_in_RG 5 1 2 h5_filt_eq
    have hd0 := hdeg5_of_hit h3_eq h03_RG
    have hd1 := hdeg5_of_hit h3_eq h13_RG
    have hd2 := hdeg5_of_hit h5_eq h25_RG
    have he012 : ({emb8 0, emb8 1, emb8 2} : Finset (Fin 11)) ∈ G'.edges := by
      simpa using (hH₁ {0, 1, 2} (by decide)).mpr h012_mem
    have h8 := hdeg_sum8 he012 hd0; omega
  have hc6 : c = 5 := by omega
  subst hc6
  obtain ⟨h9_5, h10_3⟩ := hbranch.resolve_right fun ⟨_, _, hall4⟩ ↦
    case6_not_all_degree_four hlin h2p2 he₀ hd8 hallCol_card hH₁ hall4
  exact case6_uniqueness_553 hlin h2p2 hdeg_bounds hdeg_sum8 he₀ hd8 h9_5 h10_3 hH₁

private lemma triple_ne_of_card_three {V : Type*} [DecidableEq V] {a b c : V}
    (h : #({a, b, c} : Finset V) = 3) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hpair : ∀ x y : V, #({x, y} : Finset V) ≤ 2 := fun x y ↦
    (card_insert_le x {y}).trans (by simp)
  refine ⟨fun hab ↦ ?_, fun hbc ↦ ?_, fun hac ↦ ?_⟩
  · subst hab; have hs : ({a, a, c} : Finset V) = {a, c} := by ext w; simp
    rw [hs] at h; have := hpair a c; omega
  · subst hbc; have hs : ({a, b, b} : Finset V) = {a, b} := by ext w; simp
    rw [hs] at h; have := hpair a b; omega
  · subst hac
    have hs : ({a, b, a} : Finset V) = {a, b} := by
      ext w; simp only [mem_insert, mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
    rw [hs] at h; have := hpair a b; omega

/-- Every connected `P_5`-free linear `3`-uniform extremal candidate `G` avoiding two
vertex-disjoint copies of `P_2` is isomorphic to `extremalG0`. -/
theorem IsExtremalCandidate.isIso_extremalG0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) :
    G.IsIso extremalG0 := by
  let _ : Nonempty V := hG.nonempty
  obtain ⟨hcard11, hedges15⟩ := hG.card_eq_eleven_and_card_edges_eq_fifteen h2p2
  have hmax : G.maxDegree = 5 := hG.maxDegree_eq_five h2p2
  have hex_edge : ∃ v₀ v₉ v₁₀ : V,
      v₀ ≠ v₉ ∧ v₉ ≠ v₁₀ ∧ v₀ ≠ v₁₀ ∧ ({v₀, v₉, v₁₀} : Finset V) ∈ G.edges ∧
      G.degree v₀ = 5 ∧
      ((G.degree v₉ = 5 ∧ G.degree v₁₀ = 3) ∨
       (G.degree v₉ = 4 ∧ G.degree v₁₀ = 4 ∧
        ∀ x : V, x ≠ v₀ → x ≠ v₉ → x ≠ v₁₀ → G.degree x = 4)) := by
    by_cases h553 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        ({a, b, c} : Finset V) ∈ G.edges ∧ G.degree a = 5 ∧ G.degree b = 5 ∧ G.degree c = 3
    · rcases h553 with ⟨a, b, c, hab, hbc, hac, he, ha, hb, hc⟩
      exact ⟨a, b, c, hab, hbc, hac, he, ha, Or.inl ⟨hb, hc⟩⟩
    · rcases mem_image.mp (maxDegree_def G ▸ max'_mem _ _) with ⟨v₀, _, hv₀_eq⟩
      have hv₀5 : G.degree v₀ = 5 := hv₀_eq.trans hmax
      obtain ⟨e, he_inc⟩ := card_pos.mp (by rw [← degree_def, hv₀5]; decide : 0 < #(G.incEdges v₀))
      rcases mem_incEdges_iff.mp he_inc with ⟨heE, hv₀e⟩
      rcases card_eq_two.mp (by rw [card_erase_of_mem hv₀e, G.edge_card e heE]) with
        ⟨v₉, v₁₀, h910, her⟩
      have he_eq : e = {v₀, v₉, v₁₀} := by rw [← insert_erase hv₀e, her]
      have h09 : v₀ ≠ v₉ := by rintro rfl; exact notMem_erase v₀ e (her ▸ by simp)
      have h010 : v₀ ≠ v₁₀ := by rintro rfl; exact notMem_erase v₀ e (her ▸ by simp)
      have hsum_all : ∀ {a b : V}, ({v₀, a, b} : Finset V) ∈ G.edges →
          G.degree a = 4 ∧ G.degree b = 4 := by
        intro a b habE
        have h8 := hG.degree_add_degree_eq_eight_of_degree_eq_five h2p2 habE hv₀5
        have hba := hG.three_le_degree_and_degree_le_five h2p2 a
        have hbb := hG.three_le_degree_and_degree_le_five h2p2 b
        obtain ⟨h0a, hab', h0b⟩ := triple_ne_of_card_three (G.edge_card _ habE)
        by_contra hnot44
        rcases (by omega : (G.degree a = 5 ∧ G.degree b = 3) ∨
            (G.degree b = 5 ∧ G.degree a = 3)) with ⟨ha5, hb3⟩ | ⟨hb5, ha3⟩
        · exact h553 ⟨v₀, a, b, h0a, hab', h0b, habE, hv₀5, ha5, hb3⟩
        · have habE' : ({v₀, b, a} : Finset V) ∈ G.edges := by
            have hset : ({v₀, b, a} : Finset V) = {v₀, a, b} := by
              ext w; simp only [mem_insert, mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
            rwa [hset]
          exact h553 ⟨v₀, b, a, h0b, hab'.symm, h0a, habE', hv₀5, hb5, ha3⟩
      obtain ⟨hd9, hd10⟩ := hsum_all (he_eq ▸ heE)
      obtain ⟨hins_card, _, _⟩ := degree_five_neighborhood_accounting hG h2p2 hv₀5
      have huniv : insert v₀ ((linkEdgesOf G ∅ v₀).biUnion id) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcard11, hins_card])
      refine ⟨v₀, v₉, v₁₀, h09, h910, h010, he_eq ▸ heE, hv₀5, Or.inr ⟨hd9, hd10, ?_⟩⟩
      intro x hx0 _ _
      rcases mem_insert.mp (huniv.symm ▸ mem_univ x) with rfl | hxN
      · exact (hx0 rfl).elim
      · rcases mem_biUnion.mp hxN with ⟨p, hp, hxp⟩; dsimp only [id_eq] at hxp
        rcases mem_linkEdgesOf_iff.mp hp with ⟨hp2, _, _, hins⟩
        obtain ⟨y, hy_er⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxp, hp2])
        exact (hsum_all ((by rw [← insert_erase hxp, hy_er] : p = {x, y}) ▸ hins)).1
  rcases hex_edge with ⟨v₀, v₉, v₁₀, h09, h910, h010, he₀, hv₀5, hbranchV⟩
  let S₀ : Finset V := {v₀, v₉, v₁₀}
  have hS₀_card : #S₀ = 3 := by
    rw [card_insert_of_notMem (by simp [h09, h010]), card_pair h910]
  have hcompl_card : Fintype.card ↥(S₀ᶜ : Finset V) = 8 := by
    rw [Fintype.card_coe, card_compl, hcard11, hS₀_card]
  have hE1_card : #(incEdgesSet G S₀) = 11 := by
    have hE2_empty : incEdgesAt G S₀ 2 = ∅ := by
      ext e; simp only [mem_incEdgesAt_iff, notMem_empty, iff_false, not_and]
      intro he h2; rcases card_eq_two.mp h2 with ⟨a, b, hab, hab_eq⟩
      have ha_inter : a ∈ e ∩ S₀ := by rw [hab_eq]; simp
      have hb_inter : b ∈ e ∩ S₀ := by rw [hab_eq]; simp
      have heq := hG.isLinear.eq_of_pair_subset he he₀ hab
        (mem_inter.mp ha_inter).1 (mem_inter.mp hb_inter).1
        (mem_inter.mp ha_inter).2 (mem_inter.mp hb_inter).2
      rw [heq, inter_self, hS₀_card] at h2; omega
    have hE3_eq : incEdgesAt G S₀ 3 = {S₀} := by
      ext e; simp only [mem_incEdgesAt_iff, mem_singleton]
      refine ⟨fun ⟨he, h3⟩ ↦ (eq_of_subset_of_card_le
        ((eq_of_subset_of_card_le inter_subset_right (by omega) : e ∩ S₀ = S₀) ▸ inter_subset_left)
        (by rw [hS₀_card, G.edge_card e he])).symm, ?_⟩
      rintro rfl; exact ⟨he₀, by rw [inter_self, hS₀_card]⟩
    have hE1_eq : incEdgesAt G S₀ 1 =
        (G.incEdges v₀).erase S₀ ∪ (G.incEdges v₉).erase S₀ ∪ (G.incEdges v₁₀).erase S₀ := by
      ext e; simp only [mem_incEdgesAt_iff, mem_union, mem_erase, mem_incEdges_iff]
      constructor
      · rintro ⟨he, h1⟩; obtain ⟨z, hz_eq⟩ := card_eq_one.mp h1
        have hz_inter : z ∈ e ∩ S₀ := by rw [hz_eq]; simp
        have hne : e ≠ S₀ := fun h ↦ by rw [h, inter_self, hS₀_card] at h1; omega
        have hzS := (mem_inter.mp hz_inter).2
        simp only [S₀, mem_insert, mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨hne, he, (mem_inter.mp hz_inter).1⟩)
        · exact Or.inl (Or.inr ⟨hne, he, (mem_inter.mp hz_inter).1⟩)
        · exact Or.inr ⟨hne, he, (mem_inter.mp hz_inter).1⟩
      · have hne_inter : ∀ {z : V}, z ∈ S₀ → e ≠ S₀ → e ∈ G.edges → z ∈ e → #(e ∩ S₀) = 1 :=
          fun {z} hzS hne he hze ↦ by
            have hle : #(e ∩ S₀) ≤ 1 := isLinear_iff_card_inter_le_one.mp hG.isLinear he he₀ hne
            have hge : 1 ≤ #(e ∩ S₀) := card_pos.mpr ⟨z, mem_inter.mpr ⟨hze, hzS⟩⟩; omega
        rintro ((⟨hne, he, hv⟩ | ⟨hne, he, hv⟩) | ⟨hne, he, hv⟩)
        · exact ⟨he, hne_inter (by simp [S₀]) hne he hv⟩
        · exact ⟨he, hne_inter (by simp [S₀]) hne he hv⟩
        · exact ⟨he, hne_inter (by simp [S₀]) hne he hv⟩
    have hdisj_inc : ∀ {a b : V}, a ∈ S₀ → b ∈ S₀ → a ≠ b →
        Disjoint ((G.incEdges a).erase S₀) ((G.incEdges b).erase S₀) := fun haS hbS hab ↦
      disjoint_left.mpr fun e h1 h2 ↦
        (mem_erase.mp h1).1 (hG.isLinear.eq_of_pair_subset
          (mem_incEdges_iff.mp (mem_erase.mp h1).2).1 he₀ hab
          (mem_incEdges_iff.mp (mem_erase.mp h1).2).2
          (mem_incEdges_iff.mp (mem_erase.mp h2).2).2 haS hbS)
    rw [card_incEdgesSet_eq_add, hE2_empty, hE3_eq, hE1_eq, card_empty, card_singleton,
      card_union_of_disjoint (disjoint_union_left.mpr
        ⟨hdisj_inc (by simp [S₀]) (by simp [S₀]) h010,
         hdisj_inc (by simp [S₀]) (by simp [S₀]) h910⟩),
      card_union_of_disjoint (hdisj_inc (by simp [S₀]) (by simp [S₀]) h09),
      card_erase_of_mem (mem_incEdges_iff.mpr ⟨he₀, by simp⟩),
      card_erase_of_mem (mem_incEdges_iff.mpr ⟨he₀, by simp⟩),
      card_erase_of_mem (mem_incEdges_iff.mpr ⟨he₀, by simp⟩),
      ← degree_def, ← degree_def, ← degree_def]
    rcases hbranchV with ⟨h9, h10⟩ | ⟨h9, h10, _⟩ <;> omega
  have hG1_edges : #(G.restrict (S₀ᶜ : Finset V)).edges = 4 := by
    rw [card_edges_restrict]; have := card_edges_eq_induce_compl_add_incEdgesSet G S₀; omega
  let e8 : ↥(S₀ᶜ : Finset V) ≃ Fin 8 :=
    Fintype.equivOfCardEq (hcompl_card.trans (Fintype.card_fin 8).symm)
  obtain ⟨c, hc_iso⟩ := exists_caseGraph_iso_of_fin8 ((G.restrict (S₀ᶜ : Finset V)).mapEquiv e8)
    ((isLinear_mapEquiv e8 _).mpr (hG.isLinear.restrict _))
    ((card_edges_mapEquiv e8 _).trans hG1_edges)
  rcases isIso_iff.mp hc_iso with ⟨φ₈⟩
  let ψ₈ : (G.restrict (S₀ᶜ : Finset V)).Iso (caseGraph c) :=
    ((G.restrict (S₀ᶜ : Finset V)).isoMapEquiv e8).trans φ₈
  let toFin11 : V → Fin 11 := fun x ↦
    if hx : x ∈ (S₀ᶜ : Finset V) then emb8 (ψ₈ ⟨x, hx⟩)
    else if x = v₀ then 8 else if x = v₉ then 9 else 10
  have htoFin11_inj : Function.Injective toFin11 := by
    intro x y hxy; dsimp [toFin11] at hxy
    by_cases hx : x ∈ (S₀ᶜ : Finset V) <;> by_cases hy : y ∈ (S₀ᶜ : Finset V)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (EquivLike.injective ψ₈ (emb8.injective hxy))
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso; split_ifs at hxy <;> exact emb8_ne_of_ge_eight _ (by decide) hxy
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso; split_ifs at hxy <;> exact emb8_ne_of_ge_eight _ (by decide) hxy.symm
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hxS : x ∈ S₀ := by simpa [mem_compl] using hx
      have hyS : y ∈ S₀ := by simpa [mem_compl] using hy
      simp only [S₀, mem_insert, mem_singleton] at hxS hyS
      rcases hxS with rfl | rfl | rfl <;> rcases hyS with rfl | rfl | rfl
      · rfl
      · simp [h09.symm] at hxy
      · simp [h010.symm, h910.symm] at hxy
      · simp [h09.symm] at hxy
      · rfl
      · simp [h09.symm, h010.symm, h910.symm] at hxy
      · simp [h010.symm, h910.symm] at hxy
      · simp [h09.symm, h010.symm, h910.symm] at hxy
      · rfl
  let α : V ≃ Fin 11 := Equiv.ofBijective toFin11
    ((Fintype.bijective_iff_injective_and_card toFin11).mpr
      ⟨htoFin11_inj, hcard11.trans (Fintype.card_fin 11).symm⟩)
  have hα_v0 : α v₀ = 8 := by
    have hv : v₀ ∉ (S₀ᶜ : Finset V) := fun h ↦ mem_compl.mp h (by simp [S₀])
    change toFin11 v₀ = 8; simp only [toFin11, hv, ↓reduceDIte, ↓reduceIte]
  have hα_v9 : α v₉ = 9 := by
    have hv : v₉ ∉ (S₀ᶜ : Finset V) := fun h ↦ mem_compl.mp h (by simp [S₀])
    change toFin11 v₉ = 9; simp only [toFin11, hv, h09.symm, ↓reduceDIte, ↓reduceIte]
  have hα_v10 : α v₁₀ = 10 := by
    have hv : v₁₀ ∉ (S₀ᶜ : Finset V) := fun h ↦ mem_compl.mp h (by simp [S₀])
    change toFin11 v₁₀ = 10
    simp only [toFin11, hv, h010.symm, h910.symm, ↓reduceDIte, ↓reduceIte]
  have hα_emb8 : ∀ i : Fin 8, α (ψ₈.toEquiv.symm i).1 = emb8 i := fun i ↦ by
    change toFin11 (ψ₈.toEquiv.symm i).1 = emb8 i
    simp only [toFin11, (ψ₈.toEquiv.symm i).2, ↓reduceDIte]
    have hEq : ψ₈ (ψ₈.toEquiv.symm i) = i := by rw [← Iso.coe_toEquiv]; simp
    rw [hEq]
  let G' := G.mapEquiv α
  let isoG : G.Iso G' := G.isoMapEquiv α
  have hG'_lin : G'.IsLinear := (isLinear_mapEquiv α G).mpr hG.isLinear
  have hG'_2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G' := fun hemb ↦ by
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact h2p2 ((isoG.symm.isInducedEmbed.isEmbed.comp hf).embeds)
  have hG'_deg : ∀ x : Fin 11, G'.degree x = G.degree (α.symm x) := fun x ↦ by
    have h := isoG.degree_eq (α.symm x)
    rwa [isoMapEquiv_apply, α.apply_symm_apply] at h
  have hG'_bounds : ∀ x : Fin 11, 3 ≤ G'.degree x ∧ G'.degree x ≤ 5 := fun x ↦ by
    rw [hG'_deg]; exact hG.three_le_degree_and_degree_le_five h2p2 (α.symm x)
  have hG'_sum8 : ∀ {v a b : Fin 11},
      ({v, a, b} : Finset (Fin 11)) ∈ G'.edges → G'.degree v = 5 →
      G'.degree a + G'.degree b = 8 := by
    intro v a b he hv
    rw [mem_mapEquiv_edges_iff] at he
    have hmap : ({v, a, b} : Finset (Fin 11)).map α.symm.toEmbedding =
        {α.symm v, α.symm a, α.symm b} := by ext w; simp
    rw [hmap] at he; rw [hG'_deg] at hv ⊢; rw [hG'_deg]
    exact hG.degree_add_degree_eq_eight_of_degree_eq_five h2p2 he hv
  have hG'_e0 : ({8, 9, 10} : Finset (Fin 11)) ∈ G'.edges := by
    have hm : S₀.map α.toEmbedding ∈ G'.edges := map_mem_mapEquiv_edges_iff.mpr he₀
    have hmap : S₀.map α.toEmbedding = {8, 9, 10} := by simp [S₀, hα_v0, hα_v9, hα_v10]
    rwa [hmap] at hm
  have hG'_d8 : G'.degree 8 = 5 := by
    rw [hG'_deg, ← hα_v0, Equiv.symm_apply_apply]; exact hv₀5
  have hG'_branch : (G'.degree 9 = 5 ∧ G'.degree 10 = 3) ∨
      (G'.degree 9 = 4 ∧ G'.degree 10 = 4 ∧ ∀ i : Fin 8, G'.degree (emb8 i) = 4) := by
    have hd9_eq : G'.degree 9 = G.degree v₉ := by rw [hG'_deg, ← hα_v9, Equiv.symm_apply_apply]
    have hd10_eq : G'.degree 10 = G.degree v₁₀ := by rw [hG'_deg, ← hα_v10, Equiv.symm_apply_apply]
    rcases hbranchV with ⟨h9, h10⟩ | ⟨h9, h10, hall⟩
    · exact Or.inl ⟨hd9_eq.trans h9, hd10_eq.trans h10⟩
    · refine Or.inr ⟨hd9_eq.trans h9, hd10_eq.trans h10, fun i ↦ ?_⟩
      rw [hG'_deg, ← hα_emb8 i, Equiv.symm_apply_apply]
      have hnotS : (ψ₈.toEquiv.symm i).1 ∉ S₀ := mem_compl.mp (ψ₈.toEquiv.symm i).2
      exact hall _ (fun h ↦ hnotS (h ▸ by simp [S₀]))
        (fun h ↦ hnotS (h ▸ by simp [S₀])) (fun h ↦ hnotS (h ▸ by simp [S₀]))
  have hG'_H1 : ∀ e : Finset (Fin 8), #e = 3 → (e.map emb8 ∈ G'.edges ↔ e ∈ caseEdges c) := by
    intro e _
    rw [← edges_caseGraph c, ← ψ₈.symm.map_mem_edges_iff, mem_edges_restrict_iff,
      ← map_mem_mapEquiv_edges_iff (φ := α)]
    have hmap : ((e.map ψ₈.symm.toEquiv.toEmbedding).map
        (Function.Embedding.subtype (· ∈ (S₀ᶜ : Finset V)))).map α.toEmbedding = e.map emb8 := by
      ext u; simp only [mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
        Iso.symm_toEquiv]
      exact ⟨fun ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hu⟩ ↦ ⟨i, hi, (hα_emb8 i).symm.trans hu⟩,
        fun ⟨i, hi, hu⟩ ↦ ⟨_, ⟨ψ₈.toEquiv.symm i, ⟨i, hi, rfl⟩, rfl⟩, (hα_emb8 i).trans hu⟩⟩
    rw [hmap]
  exact (isIso_iff.mpr ⟨isoG⟩).trans
    (fin11_uniqueness_from_caseGraph hG'_lin hG'_2p2 hG'_bounds hG'_sum8
      hG'_e0 hG'_d8 hG'_branch c hG'_H1)

end UniquenessProof

end Papers.arxiv_2601_19068
