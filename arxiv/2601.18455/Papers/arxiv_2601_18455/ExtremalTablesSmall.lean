module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455 (v1),
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Gadget
public import Papers.arxiv_2601_18455.Invariants

import Mathlib.Tactic.FinCases

/-!
# Appendix A Table 1: Extremal Hypergraphs of Orders 5, 6, and 8

This module formalizes the Order $5$ ($6$ entries), Order $6$ ($1$ entry), and Order $8$
($17$ entries) extremal Berge-$K_4$-saturated $3$-uniform hypergraphs from Appendix A, Table 1
of `arXiv:2601.18455v1`, certifying saturation, edge counts, pairwise non-isomorphism,
degree-$2$ twin status, exact $\mathcal{T}$-attachment behavior (`CanAddT` and automorphism
orbits), and completeness of the Order $5$ classification under standard Lean axioms.

## Main declarations

- **Order $5$**: `order5No1`–`order5No6`, `tableOrder5List`,
  `tableOrder5List_saturated_and_card_edges`, `tableOrder5List_pairwise_not_isIso`,
  `tableOrder5List_not_hasDegTwoTwin`, `order5No1_not_canAddT`–`order5No6_canAddT_iff`,
  `order5No4AutSwap23`, `order5No4_canAddT_orbit_rep`, `order5No6_canAddT_orbit_rep`,
  `order5No6_isIso_oddBaseHypergraph`, `order5SymmCands`, `exists_iso_order5SymmCands`,
  `exists_iso_tableOrder5List`, `tableOrder5List_complete`,
  `isBergeSaturated_of_card_edges_five`.
- **Order $6$**: `order6No1`, `tableOrder6List`, `tableOrder6List_saturated_and_card_edges`,
  `tableOrder6List_not_hasDegTwoTwin`, `order6No1_not_canAddT`,
  `order6No1_isIso_order5No6_addIsolated`.
- **Order $8$**: `order8No1`–`order8No17`, `tableOrder8List`,
  `tableOrder8List_saturated_and_card_edges`, `tableOrder8List_pairwise_not_isIso`,
  `order8_hasDegTwoTwin`, `order8_not_hasDegTwoTwin`, `order8_canAddT_positive`,
  `tableOrder8_canAddT_exact`, `order8No1_canAddT_iff`–`order8No15_canAddT_iff`,
  `order8_twinFreeExtendable_degrees_ge_two`, `order8No4_not_canAddT`–`order8No17_not_canAddT`,
  `order8No1_isIso_addT_evenBaseHypergraph`, `order8No1_isIso_evenExtremalHypergraph`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Appendix A (`Table: Extremal hypergraphs`,
  lines 825–841 and 942–977).
- For Order $5$, No. $4$ and No. $6$ (lines 832, 836), Table 1 lists
  $\mathrm{Aut}(\mathcal{H})$-orbit representatives `(0, 3), (1, 2)` and `(0, 2), (0, 4)` in the
  "Can add $\mathcal{T}$?" column;
  all $4$ pairs `{0, 2}, {0, 3}, {1, 2}, {1, 3}` (No. $4$) and all $10$ distinct pairs (No. $6$)
  admit $\mathcal{T}$ (`order5No4_canAddT_iff`, `order5No4_canAddT_orbit_rep`,
  `order5No6_canAddT_iff`, `order5No6_canAddT_orbit_rep`).
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Private isomorphism, sublist, and `CanAddT` pruning helpers -/

section TableHelpers

private def checkIsoFun {n : ℕ} (H₁ H₂ : UniformHypergraph 3 (Fin n)) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun x ↦ (List.finRange n).any fun y ↦ decide (f y = x)) &&
    (edgeList H₁).all (fun e ↦ decide (e.image f ∈ H₂.edges)) &&
    decide ((edgeList H₁).length = (edgeList H₂).length)

private lemma isIso_of_checkIsoFun {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)}
    {f : Fin n → Fin n} (h : checkIsoFun H₁ H₂ f = true) : H₁.IsIso H₂ := by
  dsimp only [checkIsoFun] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    decide_eq_true_eq, mem_edgeList_iff, length_edgeList] at h
  rcases h with ⟨⟨hsurj, himg⟩, hcard⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨fun x ↦ let ⟨y, _, hy⟩ := hsurj x trivial; ⟨y, hy⟩, rfl⟩)
  have hmap : ∀ e ∈ H₁.edges, e.map σ.toEmbedding ∈ H₂.edges := fun e he ↦ by
    rw [Finset.map_eq_image]; exact himg e he
  have himg_eq : H₁.edges.image (·.map σ.toEmbedding) = H₂.edges :=
    Finset.eq_of_subset_of_card_le (fun g hg ↦ by
      rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩; exact hmap e he)
      (by rw [Finset.card_image_of_injective _ (Finset.map_injective σ.toEmbedding), hcard])
  refine isIso_iff.mpr ⟨{ toEquiv := σ, mem_edges_iff := fun e _ ↦ ⟨hmap e, fun he ↦ ?_⟩ }⟩
  rw [← himg_eq, Finset.mem_image] at he
  rcases he with ⟨_, he₀, hEq⟩; rwa [← Finset.map_injective σ.toEmbedding hEq]

private def allPairsDistinctBEq {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y ↦ !(x == y)) && allPairsDistinctBEq xs

private lemma pairwise_ne_of_allPairsDistinctBEq {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, allPairsDistinctBEq l = true → l.Pairwise (· ≠ ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [allPairsDistinctBEq, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    exact List.pairwise_cons.mpr ⟨fun y hy ↦ h.1 y hy, pairwise_ne_of_allPairsDistinctBEq h.2⟩

private def allSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => allSublists xs ++ (allSublists xs).map (x :: ·)

private lemma filter_mem_allSublists {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.filter p ∈ allSublists l
  | [] => by simp [allSublists]
  | x :: xs => by
    simp only [List.filter_cons, allSublists]; split_ifs
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, filter_mem_allSublists p xs, rfl⟩)
    · exact List.mem_append_left _ (filter_mem_allSublists p xs)

private def mkHypergraphClean {n : ℕ} (ts : List (Fin n × Fin n × Fin n)) :
    UniformHypergraph 3 (Fin n) where
  edges := ((ts.filter fun t ↦ decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).map
    fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n))).toFinset
  edge_card e he := by
    rw [List.mem_toFinset, List.mem_map] at he; rcases he with ⟨t, ht, rfl⟩
    have h := of_decide_eq_true (List.mem_filter.mp ht).2
    rw [card_insert_of_notMem (by simp [h.1, h.2.1]), card_pair h.2.2]

private lemma mem_mkHypergraphClean_edges_iff {n : ℕ} {ts : List (Fin n × Fin n × Fin n)}
    {e : Finset (Fin n)} : e ∈ (mkHypergraphClean ts).edges ↔
      ∃ t ∈ ts, (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
        ({t.1, t.2.1, t.2.2} : Finset (Fin n)) = e := by
  simp only [mkHypergraphClean, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨fun ⟨t, ⟨ht, hd⟩, he⟩ ↦ ⟨t, ht, hd, he⟩, fun ⟨t, ht, hd, he⟩ ↦ ⟨t, ⟨ht, hd⟩, he⟩⟩

private lemma canAddT_mem_incNeighbors_all {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v w : V} (hc : CanAddT H u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    w ∈ incNeighbors H u ∧ w ∈ incNeighbors H v := by
  have huv := hc.ne; have hsat := (canAddT_iff.mp hc).2
  have hnot : ({Sum.inr 0, Sum.inr 1, Sum.inl w} : Finset (V ⊕ Fin 2)) ∉
      (addT H u v huv).edges := by
    rw [mem_addT_edges_iff]; rintro (⟨e₀, _, hEq⟩ | hEq | hEq)
    · have : (Sum.inr 0 : V ⊕ Fin 2) ∈ e₀.map Function.Embedding.inl := hEq.symm ▸ (by simp)
      simp at this
    · have : (Sum.inl w : V ⊕ Fin 2) ∈ ({Sum.inl u, Sum.inr 0, Sum.inr 1} : Finset _) :=
        hEq ▸ (by simp)
      simp [hwu] at this
    · have : (Sum.inl w : V ⊕ Fin 2) ∈ ({Sum.inl v, Sum.inr 0, Sum.inr 1} : Finset _) :=
        hEq ▸ (by simp)
      simp [hwv] at this
  have htwo {e : Finset (V ⊕ Fin 2)} (he : e ∈ (addT H u v huv).edges) {j : Fin 2}
      (hj : Sum.inr j ∈ e) : e = {Sum.inl u, Sum.inr 0, Sum.inr 1} ∨
        e = {Sum.inl v, Sum.inr 0, Sum.inr 1} := by
    rcases (mem_addT_edges_iff huv).mp he with ⟨_, _, rfl⟩ | hEq
    · simp at hj
    · exact hEq
  have hno01 : ¬ IsGoodPair (addT H u v huv) (Sum.inr 0) (Sum.inr 1) := fun hg ↦ by
    rcases isGoodPair_iff_explicit.mp hg with
      ⟨_, _, _, _, _, _, _, _, e₁, e₂, e₃, _, _, d₁, d₂, _, _, d₅, _, _, _, _, _,
        m₁, _, m₃, _, m₅, _, _, _, _, _⟩
    rcases htwo e₁.2 m₁ with h1 | h1 <;> rcases htwo e₂.2 m₃ with h2 | h2 <;>
      rcases htwo e₃.2 m₅ with h3 | h3 <;>
      first | exact d₁ (Subtype.ext (h1.trans h2.symm))
            | exact d₂ (Subtype.ext (h1.trans h3.symm))
            | exact d₅ (Subtype.ext (h2.trans h3.symm))
  obtain ⟨j, hgj⟩ : ∃ j : Fin 2, IsGoodPair (addT H u v huv) (Sum.inr j) (Sum.inl w) := by
    rcases exists_isGoodPair_of_notMem_saturated hsat (Sum.inr_injective.ne (by decide))
        Sum.inr_ne_inl Sum.inr_ne_inl hnot with h | h | h
    · exact absurd h hno01
    · exact ⟨1, h⟩
    · exact ⟨0, h⟩
  rcases isGoodPair_iff_explicit.mp hgj with
    ⟨_, p, q, _, _, _, _, hpq, _, _, _, _, _,
      _, d₂, _, d₄, _, d₆, d₇, _, d₉, d₁₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
  have hdeg3 {z : V ⊕ Fin 2} {a b c : (addT H u v huv).edges} (hab : a ≠ b) (hac : a ≠ c)
      (hbc : b ≠ c) (ha : z ∈ a.1) (hb : z ∈ b.1) (hc' : z ∈ c.1) :
      3 ≤ (addT H u v huv).degree z := by
    have hsub : ({a.1, b.1, c.1} : Finset _) ⊆ (addT H u v huv).incEdges z := fun e he ↦ by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_incEdges_iff.mpr ⟨Subtype.property _, ‹_›⟩
    have hc3 : #({a.1, b.1, c.1} : Finset _) = 3 := by
      rw [card_insert_of_notMem (by simp [Subtype.val_injective.ne hab,
        Subtype.val_injective.ne hac]), card_pair (Subtype.val_injective.ne hbc)]
    rw [degree_def]; exact hc3.symm.trans_le (card_le_card hsub)
  have hmem_uv {z : V ⊕ Fin 2} {e : (addT H u v huv).edges} (hd : 3 ≤ (addT H u v huv).degree z)
      (hj : Sum.inr j ∈ e.1) (hz : z ∈ e.1) : z = Sum.inl u ∨ z = Sum.inl v := by
    have hni (k : Fin 2) : z ≠ Sum.inr k := by rintro rfl; rw [degree_addT_inr] at hd; omega
    rcases htwo e.2 hj with hEq | hEq <;> rw [hEq] at hz <;>
      simp only [mem_insert, mem_singleton] at hz
    · exact Or.inl (hz.resolve_right fun h ↦ h.elim (hni 0) (hni 1))
    · exact Or.inr (hz.resolve_right fun h ↦ h.elim (hni 0) (hni 1))
  have hinH {x : V} {e : (addT H u v huv).edges} (hmw : Sum.inl w ∈ e.1)
      (hmx : Sum.inl x ∈ e.1) (hwx : w ≠ x) : w ∈ incNeighbors H x := by
    rcases (mem_addT_edges_iff huv).mp e.2 with ⟨e₀, he₀, hEq⟩ | hEq | hEq
    · rw [← hEq] at hmw hmx
      exact mem_incNeighbors_iff.mpr ⟨hwx, e₀, he₀, by simpa using hmx, by simpa using hmw⟩
    · rw [hEq] at hmw; simp [hwu] at hmw
    · rw [hEq] at hmw; simp [hwv] at hmw
  rcases hmem_uv (hdeg3 d₂ d₄ d₉ m₂ m₆ m₉) m₁ m₂ with rfl | rfl <;>
    rcases hmem_uv (hdeg3 d₆ d₇ d₁₀ m₄ m₈ m₁₀) m₃ m₄ with rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨hinH m₅ m₆ hwu, hinH m₇ m₈ hwv⟩
  · exact ⟨hinH m₇ m₈ hwu, hinH m₅ m₆ hwv⟩
  · exact absurd rfl hpq

private lemma not_canAddT_all_of_decide {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    (h : (List.finRange n).all (fun u ↦
      let adj (a b : Fin n) : Bool := (edgeList H).any fun e ↦ decide (a ∈ e ∧ b ∈ e)
      ((List.finRange n).filter (fun v ↦ decide (u < v) && adj u v &&
        (List.finRange n).all fun w ↦ decide (w = u ∨ w = v) || (adj u w && adj v w))).all
        fun v ↦ !decideCanAddT H u v) = true) :
    ∀ u v : Fin n, ¬ CanAddT H u v := by
  intro u v hc
  have hcond {a b : Fin n} (hab : CanAddT H a b) (hlt : a < b) : False := by
    have hmem : b ∈ (List.finRange n).filter (fun w ↦
        decide (a < w) && ((edgeList H).any fun e ↦ decide (a ∈ e ∧ w ∈ e)) &&
        (List.finRange n).all fun z ↦ decide (z = a ∨ z = w) ||
          (((edgeList H).any fun e ↦ decide (a ∈ e ∧ z ∈ e)) &&
           ((edgeList H).any fun e ↦ decide (w ∈ e ∧ z ∈ e)))) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, mem_edgeList_iff, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨hlt, (mem_incNeighbors_iff.mp (canAddT_mem_incNeighbors hab)).2⟩, fun z _ ↦ ?_⟩
      by_cases hza : z = a
      · exact Or.inl (Or.inl hza)
      · by_cases hzb : z = b
        · exact Or.inl (Or.inr hzb)
        · have ⟨h1, h2⟩ := canAddT_mem_incNeighbors_all hab hza hzb
          exact Or.inr ⟨(mem_incNeighbors_iff.mp h1).2, (mem_incNeighbors_iff.mp h2).2⟩
    have hf := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange a)) b hmem
    exact absurd (decideCanAddT_eq_true_iff.mpr hab) (by simp at hf; simp [hf])
  rcases lt_or_gt_of_ne hc.ne with hlt | hgt
  · exact hcond hc hlt
  · exact hcond hc.symm hgt

private def perm5OfVec (f g : Fin 5 → Fin 5)
    (h : (List.finRange 5).all (fun i ↦ decide (g (f i) = i ∧ f (g i) = i)) = true) :
    Equiv.Perm (Fin 5) where
  toFun := f; invFun := g
  left_inv i := (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))).1
  right_inv i := (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))).2

private lemma sat_and_card_of_decide {n m : ℕ} {H : UniformHypergraph 3 (Fin n)}
    (h : decideBergeK4Saturated H && decide ((edgeList H).length = m) = true) :
    H.IsBergeSaturated bergeK4Graph ∧ #H.edges = m := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨decideBergeK4Saturated_eq_true_iff.mp h.1, (length_edgeList H).symm.trans h.2⟩

private lemma length_filter_eq_card_finset {α β : Type*} (l : List α) (f : α → β) (p : α → Bool)
    (S : Finset β) (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    (hset : ∀ b : β, b ∈ S ↔ ∃ a ∈ l, p a = true ∧ f a = b) : (l.filter p).length = #S := by
  classical
  have hmap_nd : ((l.filter p).map f).Nodup :=
    (hnd.filter p).map_on fun a ha b hb ↦ hinj a (List.mem_filter.mp ha).1 b
      (List.mem_filter.mp hb).1
  have htoF : ((l.filter p).map f).toFinset = S := by
    ext b; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, hset]
    exact ⟨fun ⟨a, ⟨ha, hp⟩, hf⟩ ↦ ⟨a, ha, hp, hf⟩, fun ⟨a, ha, hp, hf⟩ ↦ ⟨a, ⟨ha, hp⟩, hf⟩⟩
  rw [← htoF, List.toFinset_card_of_nodup hmap_nd, List.length_map]

private lemma canAddT_iff_of_lt_decide {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {P : Fin n → Fin n → Bool}
    (hchk : (List.finRange n).all (fun a ↦ ((List.finRange n).filter (a < ·)).all
      fun b ↦ decideCanAddT H a b == P a b) = true)
    {u v : Fin n} (huv : u < v) : CanAddT H u v ↔ P u v = true := by
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hchk u (List.mem_finRange u)) v
    (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true huv⟩)
  rw [beq_iff_eq] at hrow; rw [← decideCanAddT_eq_true_iff, hrow]

private lemma canAddT_iff_sym2_eq_of_decide {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {u₀ v₀ : Fin n} (hpos : decideCanAddT H u₀ v₀ = true)
    (hneg : (List.finRange n).all (fun u ↦
      let adj (a b : Fin n) : Bool := (edgeList H).any fun e ↦ decide (a ∈ e ∧ b ∈ e)
      ((List.finRange n).filter (fun v ↦ decide (u < v) && !(u == u₀ && v == v₀) && adj u v &&
        (List.finRange n).all fun w ↦ decide (w = u ∨ w = v) || (adj u w && adj v w))).all
        fun v ↦ !decideCanAddT H u v) = true)
    (u v : Fin n) : CanAddT H u v ↔ s(u, v) = s(u₀, v₀) := by
  have hlt : ∀ {a b : Fin n}, a < b → CanAddT H a b → a = u₀ ∧ b = v₀ := by
    intro a b hab hc
    by_contra hne
    have hnot : (!(a == u₀ && b == v₀)) = true := by
      rw [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      exact not_and_or.mp hne
    have hmem : b ∈ (List.finRange n).filter (fun w ↦
        decide (a < w) && !(a == u₀ && w == v₀) &&
        ((edgeList H).any fun e ↦ decide (a ∈ e ∧ w ∈ e)) &&
        (List.finRange n).all fun z ↦ decide (z = a ∨ z = w) ||
          (((edgeList H).any fun e ↦ decide (a ∈ e ∧ z ∈ e)) &&
           ((edgeList H).any fun e ↦ decide (w ∈ e ∧ z ∈ e)))) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, mem_edgeList_iff, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨hab, ?_⟩, (mem_incNeighbors_iff.mp (canAddT_mem_incNeighbors hc)).2⟩, ?_⟩
      · simpa using hnot
      · intro z _
        by_cases hza : z = a
        · exact Or.inl (Or.inl hza)
        · by_cases hzb : z = b
          · exact Or.inl (Or.inr hzb)
          · have ⟨h1, h2⟩ := canAddT_mem_incNeighbors_all hc hza hzb
            exact Or.inr ⟨(mem_incNeighbors_iff.mp h1).2, (mem_incNeighbors_iff.mp h2).2⟩
    have hf := List.all_eq_true.mp (List.all_eq_true.mp hneg a (List.mem_finRange a)) b hmem
    exact absurd (decideCanAddT_eq_true_iff.mpr hc) (by simp at hf; simp [hf])
  constructor
  · intro hc
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rcases hlt huv hc with ⟨rfl, rfl⟩; rfl
    · exact absurd rfl hc.ne
    · rcases hlt hvu hc.symm with ⟨rfl, rfl⟩; exact Sym2.eq_swap
  · intro hsym
    have h0 : CanAddT H u₀ v₀ := decideCanAddT_eq_true_iff.mp hpos
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0
    · exact h0.symm

end TableHelpers

/-! ### Order 5 extremal hypergraphs (6 entries) -/

section Order5

/-- First Order-$5$ extremal Berge-$K_4$-saturated $3$-graph. -/
def order5No1 : UniformHypergraph 3 (Fin 5) :=
  mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,3,4)] (by decide)
/-- Second Order-$5$ extremal Berge-$K_4$-saturated $3$-graph. -/
def order5No2 : UniformHypergraph 3 (Fin 5) :=
  mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(1,2,4)] (by decide)
/-- Third Order-$5$ extremal Berge-$K_4$-saturated $3$-graph. -/
def order5No3 : UniformHypergraph 3 (Fin 5) :=
  mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(1,2,3)] (by decide)
/-- Fourth Order-$5$ extremal Berge-$K_4$-saturated $3$-graph. -/
def order5No4 : UniformHypergraph 3 (Fin 5) :=
  mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(2,3,4)] (by decide)
/-- Fifth Order-$5$ extremal Berge-$K_4$-saturated $3$-graph. -/
def order5No5 : UniformHypergraph 3 (Fin 5) :=
  mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,2,3),(1,2,4),(1,3,4)] (by decide)
/-- Sixth Order-$5$ extremal Berge-$K_4$-saturated $3$-graph (isomorphic to $C_5^{(3)}$). -/
def order5No6 : UniformHypergraph 3 (Fin 5) :=
  mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,2,4),(1,3,4),(2,3,4)] (by decide)

lemma order5No1_def : order5No1 =
    mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,3,4)] (by decide) := by rfl
lemma order5No2_def : order5No2 =
    mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(1,2,4)] (by decide) := by rfl
lemma order5No3_def : order5No3 =
    mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(1,2,3)] (by decide) := by rfl
lemma order5No4_def : order5No4 =
    mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(2,3,4)] (by decide) := by rfl
lemma order5No5_def : order5No5 =
    mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,2,3),(1,2,4),(1,3,4)] (by decide) := by rfl
lemma order5No6_def : order5No6 =
    mkHypergraphFromTriples [(0,1,2),(0,1,3),(0,2,4),(1,3,4),(2,3,4)] (by decide) := by rfl

/-- The list of all $6$ Order-$5$ extremal Berge-$K_4$-saturated $3$-graphs. -/
def tableOrder5List : List (UniformHypergraph 3 (Fin 5)) :=
  [order5No1, order5No2, order5No3, order5No4, order5No5, order5No6]

lemma tableOrder5List_def : tableOrder5List =
    [order5No1, order5No2, order5No3, order5No4, order5No5, order5No6] := by rfl

@[simp] theorem tableOrder5List_length : tableOrder5List.length = 6 := by rfl

/-- Every hypergraph in `tableOrder5List` is Berge-$K_4$-saturated with $5$ hyperedges. -/
theorem tableOrder5List_saturated_and_card_edges :
    ∀ H ∈ tableOrder5List, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = 5 := by
  have hchk : tableOrder5List.all (fun H ↦
      decideBergeK4Saturated H && decide ((edgeList H).length = 5)) = true := by
    rw [tableOrder5List_def, order5No1_def, order5No2_def, order5No3_def,
      order5No4_def, order5No5_def, order5No6_def]; decide
  exact fun H hH ↦ sat_and_card_of_decide (List.all_eq_true.mp hchk H hH)

/-- The $6$ hypergraphs in `tableOrder5List` are pairwise non-isomorphic. -/
theorem tableOrder5List_pairwise_not_isIso :
    tableOrder5List.Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
  have hfp : allPairsDistinctBEq (tableOrder5List.map isoFingerprint) = true := by
    rw [tableOrder5List_def, order5No1_def, order5No2_def, order5No3_def,
      order5No4_def, order5No5_def, order5No6_def]; decide
  exact (List.pairwise_map.mp (pairwise_ne_of_allPairsDistinctBEq hfp)).imp
    fun hne ↦ not_isIso_of_isoFingerprint_ne hne

/-- None of the $6$ hypergraphs in `tableOrder5List` has a degree-$2$ twin pair. -/
theorem tableOrder5List_not_hasDegTwoTwin :
    ∀ H ∈ tableOrder5List, ¬ HasDegTwoTwin H := by
  have hchk : tableOrder5List.all (fun H ↦ !decideHasDegTwoTwin H) = true := by
    rw [tableOrder5List_def, order5No1_def, order5No2_def, order5No3_def,
      order5No4_def, order5No5_def, order5No6_def]; decide
  exact fun H hH ↦ decideHasDegTwoTwin_eq_false_iff.mp <|
    Bool.not_eq_true _ |>.mp (by simpa using List.all_eq_true.mp hchk H hH)

/-- No vertex pair in `order5No1` admits $\mathcal{T}$. -/
theorem order5No1_not_canAddT : ∀ u v : Fin 5, ¬ CanAddT order5No1 u v :=
  not_canAddT_all_of_decide (by rw [order5No1_def]; decide)
/-- No vertex pair in `order5No2` admits $\mathcal{T}$. -/
theorem order5No2_not_canAddT : ∀ u v : Fin 5, ¬ CanAddT order5No2 u v :=
  not_canAddT_all_of_decide (by rw [order5No2_def]; decide)
/-- No vertex pair in `order5No3` admits $\mathcal{T}$. -/
theorem order5No3_not_canAddT : ∀ u v : Fin 5, ¬ CanAddT order5No3 u v :=
  not_canAddT_all_of_decide (by rw [order5No3_def]; decide)

/-- Exact `CanAddT` characterization for `order5No4`. -/
theorem order5No4_canAddT_iff (u v : Fin 5) :
    CanAddT order5No4 u v ↔
      s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) := by
  let P (a b : Fin 5) : Bool :=
    (a == 0 && b == 2) || (a == 0 && b == 3) || (a == 1 && b == 2) || (a == 1 && b == 3)
  have hchk : (List.finRange 5).all (fun a ↦ ((List.finRange 5).filter (a < ·)).all
      fun b ↦ decideCanAddT order5No4 a b == P a b) = true := by rw [order5No4_def]; decide
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [canAddT_iff_of_lt_decide hchk huv]; fin_cases u <;> fin_cases v <;> simp at huv <;> decide
  · exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ by fin_cases u <;> simp at h⟩
  · rw [canAddT_comm, canAddT_iff_of_lt_decide hchk hvu, Sym2.eq_swap]
    fin_cases u <;> fin_cases v <;> simp at hvu <;> decide

/-- Swapping `2` and `3` is an automorphism of `order5No4`, mapping `(0, 2)` to `(0, 3)` and
`(1, 3)` to `(1, 2)`. -/
def order5No4AutSwap23 : order5No4.Iso order5No4 :=
  mkAutOfPerm order5No4 (Equiv.swap 2 3) (by rw [order5No4_def]; decide)

lemma order5No4AutSwap23_apply (x : Fin 5) : order5No4AutSwap23 x = Equiv.swap 2 3 x := by rfl

/-- Every valid `CanAddT` pair of `order5No4` lies in the $\mathrm{Aut}$-orbit of `(0, 3)` or
`(1, 2)`. -/
theorem order5No4_canAddT_orbit_rep {u v : Fin 5} (h : CanAddT order5No4 u v) :
    ∃ φ : order5No4.Iso order5No4, s(φ u, φ v) = s(0, 3) ∨ s(φ u, φ v) = s(1, 2) := by
  rcases (order5No4_canAddT_iff u v).mp h with h02 | h03 | h12 | h13
  · exact ⟨order5No4AutSwap23, Or.inl <| by
      simpa [order5No4AutSwap23_apply] using (by decide : ∀ x y : Fin 5, s(x, y) = s(0, 2) →
        s(Equiv.swap (2 : Fin 5) 3 x, Equiv.swap (2 : Fin 5) 3 y) = s(0, 3)) u v h02⟩
  · exact ⟨Iso.refl _, Or.inl (by simp [Iso.refl_apply, h03])⟩
  · exact ⟨Iso.refl _, Or.inr (by simp [Iso.refl_apply, h12])⟩
  · exact ⟨order5No4AutSwap23, Or.inr <| by
      simpa [order5No4AutSwap23_apply] using (by decide : ∀ x y : Fin 5, s(x, y) = s(1, 3) →
        s(Equiv.swap (2 : Fin 5) 3 x, Equiv.swap (2 : Fin 5) 3 y) = s(1, 2)) u v h13⟩

/-- Exact `CanAddT` characterization for `order5No5`: `{2, 3}` is the unique valid pair. -/
theorem order5No5_canAddT_iff (u v : Fin 5) : CanAddT order5No5 u v ↔ s(u, v) = s(2, 3) := by
  have hchk : (List.finRange 5).all (fun a ↦ ((List.finRange 5).filter (a < ·)).all
      fun b ↦ decideCanAddT order5No5 a b == (a == 2 && b == 3)) = true := by
    rw [order5No5_def]; decide
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [canAddT_iff_of_lt_decide hchk huv]; fin_cases u <;> fin_cases v <;> simp at huv <;> decide
  · exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ by fin_cases u <;> simp at h⟩
  · rw [canAddT_comm, canAddT_iff_of_lt_decide hchk hvu, Sym2.eq_swap]
    fin_cases u <;> fin_cases v <;> simp at hvu <;> decide

/-- `order5No6` is isomorphic to `oddBaseHypergraph` ($C_5^{(3)}$). -/
theorem order5No6_isIso_oddBaseHypergraph : order5No6.IsIso oddBaseHypergraph := by
  have hiso := isIso_of_checkIsoFun (f := ![0, 1, 4, 2, 3]) (H₁ := order5No6)
    (H₂ := mkHypergraphFromTriples [(0,1,2),(1,2,3),(2,3,4),(3,4,0),(4,0,1)] (by decide))
    (by rw [order5No6_def]; decide)
  have hodd : oddBaseHypergraph =
      mkHypergraphFromTriples [(0,1,2),(1,2,3),(2,3,4),(3,4,0),(4,0,1)] (by decide) := by
    have harc (i : Fin 5) : cyclicArcFinset 5 3 i =
        {i, ⟨(i.1 + 1) % 5, by omega⟩, ⟨(i.1 + 2) % 5, by omega⟩} := by
      ext x; simp only [mem_cyclicArcFinset_iff, mem_insert, mem_singleton, Fin.ext_iff]
      refine ⟨fun ⟨j, hj, hx⟩ ↦ by omega, fun h ↦ ?_⟩
      rcases h with h | h | h <;>
        [exact ⟨0, by decide, by omega⟩; exact ⟨1, by decide, h.symm⟩;
         exact ⟨2, by decide, h.symm⟩]
    ext e
    rw [oddBaseHypergraph_def, mem_tightCycle_edges_iff, mem_mkHypergraphFromTriples_edges_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨t, ht, hEq⟩ ↦ ?_⟩
    · rw [hi, harc i]; fin_cases i <;>
        first | exact ⟨(0,1,2), by decide, rfl⟩ | exact ⟨(1,2,3), by decide, rfl⟩
              | exact ⟨(2,3,4), by decide, rfl⟩ | exact ⟨(3,4,0), by decide, rfl⟩
              | exact ⟨(4,0,1), by decide, rfl⟩
    · subst hEq; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, (harc _).symm⟩
  exact hodd ▸ hiso

private lemma order5No6_orbit_rep_of_ne {u v : Fin 5} (huv : u ≠ v) :
    ∃ φ : order5No6.Iso order5No6, s(φ u, φ v) = s(0, 2) ∨ s(φ u, φ v) = s(0, 4) := by
  let mkA (f g : Fin 5 → Fin 5)
      (hfg : (List.finRange 5).all (fun i ↦ decide (g (f i) = i ∧ f (g i) = i)) = true)
      (hm : (edgeList order5No6).all (fun e ↦
        decide (e.image (perm5OfVec f g hfg) ∈ order5No6.edges)) = true) :=
    mkAutOfPerm order5No6 (perm5OfVec f g hfg) hm
  let ρ₁ := mkA ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by rw [order5No6_def]; decide)
  let ρ₂ := mkA ![1,3,0,4,2] ![2,0,4,1,3] (by decide) (by rw [order5No6_def]; decide)
  let ρ₃ := mkA ![2,0,4,1,3] ![1,3,0,4,2] (by decide) (by rw [order5No6_def]; decide)
  let ρ₄ := mkA ![3,4,1,2,0] ![4,2,3,0,1] (by decide) (by rw [order5No6_def]; decide)
  let ρ₅ := mkA ![4,2,3,0,1] ![3,4,1,2,0] (by decide) (by rw [order5No6_def]; decide)
  have hchk : ∀ a b : Fin 5, a ≠ b →
      (s(ρ₁ a, ρ₁ b) = s(0, 2) ∨ s(ρ₁ a, ρ₁ b) = s(0, 4)) ∨
      (s(ρ₂ a, ρ₂ b) = s(0, 2) ∨ s(ρ₂ a, ρ₂ b) = s(0, 4)) ∨
      (s(ρ₃ a, ρ₃ b) = s(0, 2) ∨ s(ρ₃ a, ρ₃ b) = s(0, 4)) ∨
      (s(ρ₄ a, ρ₄ b) = s(0, 2) ∨ s(ρ₄ a, ρ₄ b) = s(0, 4)) ∨
      (s(ρ₅ a, ρ₅ b) = s(0, 2) ∨ s(ρ₅ a, ρ₅ b) = s(0, 4)) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab <;> decide
  rcases hchk u v huv with h | h | h | h | h
  · exact ⟨ρ₁, h⟩
  · exact ⟨ρ₂, h⟩
  · exact ⟨ρ₃, h⟩
  · exact ⟨ρ₄, h⟩
  · exact ⟨ρ₅, h⟩

/-- Exact `CanAddT` characterization for `order5No6`: every distinct pair admits $\mathcal{T}$. -/
theorem order5No6_canAddT_iff (u v : Fin 5) : CanAddT order5No6 u v ↔ u ≠ v := by
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  have h02 : CanAddT order5No6 0 2 := by rw [order5No6_def, ← decideCanAddT_eq_true_iff]; decide
  have h04 : CanAddT order5No6 0 4 := by rw [order5No6_def, ← decideCanAddT_eq_true_iff]; decide
  rcases order5No6_orbit_rep_of_ne huv with ⟨φ, hEq | hEq⟩ <;> rw [canAddT_iso_iff φ] <;>
    (rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [rwa [h1, h2]; rw [h1, h2, canAddT_comm]])
  · exact h02
  · exact h04

/-- Every valid `CanAddT` pair of `order5No6` lies in the $\mathrm{Aut}$-orbit of `(0, 2)` or
`(0, 4)`. -/
theorem order5No6_canAddT_orbit_rep {u v : Fin 5} (h : CanAddT order5No6 u v) :
    ∃ φ : order5No6.Iso order5No6, s(φ u, φ v) = s(0, 2) ∨ s(φ u, φ v) = s(0, 4) :=
  order5No6_orbit_rep_of_ne h.ne

end Order5

/-! ### Order 5 completeness via 27 symmetry-reduced candidates -/

section Order5Complete

private def pairs4Order5 : List (Fin 5 × Fin 5) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
private def nonZero4Order5 : List (Fin 5 × Fin 5 × Fin 5) := [(1,2,3),(1,2,4),(1,3,4),(2,3,4)]
private def canonLinksOrder5 : List (List (Fin 5 × Fin 5)) :=
  [ [(1,2),(1,3),(1,4),(2,3),(2,4)], [(1,2),(1,3),(1,4),(2,3)], [(1,2),(1,3),(2,4),(3,4)],
    [(1,2),(1,3),(1,4)], [(1,2),(1,3),(2,3)], [(1,2),(2,3),(3,4)] ]

private def order5SymmTripleLists : List (List (Fin 5 × Fin 5 × Fin 5)) :=
  canonLinksOrder5.flatMap fun L ↦
    ((allSublists nonZero4Order5).filter fun N ↦ decide (L.length + N.length = 5)).map
      fun N ↦ L.map (fun p ↦ ((0 : Fin 5), p.1, p.2)) ++ N

/-- The $27$ symmetry-reduced $5$-edge candidate hypergraphs on `Fin 5` obtained by placing a
maximum-degree vertex at `0` and canonicalizing its link graph up to $S_4$ on `{1, 2, 3, 4}`. -/
def order5SymmCands : List (UniformHypergraph 3 (Fin 5)) :=
  let canon : List (List (Fin 5 × Fin 5)) :=
    [ [(1,2),(1,3),(1,4),(2,3),(2,4)], [(1,2),(1,3),(1,4),(2,3)], [(1,2),(1,3),(2,4),(3,4)],
      [(1,2),(1,3),(1,4)], [(1,2),(1,3),(2,3)], [(1,2),(2,3),(3,4)] ]
  let nzSubs : List (List (Fin 5 × Fin 5 × Fin 5)) :=
    [ [], [(2,3,4)], [(1,3,4)], [(1,3,4),(2,3,4)], [(1,2,4)], [(1,2,4),(2,3,4)],
      [(1,2,4),(1,3,4)], [(1,2,4),(1,3,4),(2,3,4)], [(1,2,3)], [(1,2,3),(2,3,4)],
      [(1,2,3),(1,3,4)], [(1,2,3),(1,3,4),(2,3,4)], [(1,2,3),(1,2,4)],
      [(1,2,3),(1,2,4),(2,3,4)], [(1,2,3),(1,2,4),(1,3,4)], [(1,2,3),(1,2,4),(1,3,4),(2,3,4)] ]
  canon.flatMap fun L ↦ (nzSubs.filter fun N ↦ decide (L.length + N.length = 5)).map fun N ↦
    let ts := (L.map (fun p ↦ ((0 : Fin 5), p.1, p.2)) ++ N).filter fun t ↦
      decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    { edges := (ts.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin 5))).toFinset
      edge_card := fun e he ↦ by
        rw [List.mem_toFinset, List.mem_map] at he; rcases he with ⟨t, ht, rfl⟩
        have h := of_decide_eq_true (List.mem_filter.mp ht).2
        rw [card_insert_of_notMem (by simp [h.1, h.2.1]), card_pair h.2.2] }

private lemma order5SymmCands_eq_aux :
    order5SymmCands = order5SymmTripleLists.map mkHypergraphClean := by rfl

@[simp] theorem order5SymmCands_length : order5SymmCands.length = 27 := by
  rw [order5SymmCands_eq_aux]; decide

private def perms4OnFin5 : List (Equiv.Perm (Fin 5)) :=
  let rec inserts (x : Fin 5) : List (Fin 5) → List (List (Fin 5))
    | [] => [[x]]
    | y :: ys => (x :: y :: ys) :: (inserts x ys).map (y :: ·)
  let rec perms : List (Fin 5) → List (List (Fin 5))
    | [] => [[]]
    | x :: xs => (perms xs).flatMap (inserts x)
  (perms [1, 2, 3, 4]).map fun l ↦
    let f (i : Fin 5) : Fin 5 := if i = 0 then 0 else l.getD (i.1 - 1) 0
    let g (x : Fin 5) : Fin 5 :=
      if x = 0 then 0 else ((List.finRange 5).find? fun i ↦ f i == x).getD 0
    if h : (List.finRange 5).all (fun i ↦ decide (g (f i) = i ∧ f (g i) = i)) = true then
      perm5OfVec f g h else 1

private def linkList5 (H : UniformHypergraph 3 (Fin 5)) : List (Fin 5 × Fin 5) :=
  pairs4Order5.filter fun p ↦ decide ({0, p.1, p.2} ∈ H.edges)

private def nzList5 (H : UniformHypergraph 3 (Fin 5)) : List (Fin 5 × Fin 5 × Fin 5) :=
  nonZero4Order5.filter fun t ↦ decide ({t.1, t.2.1, t.2.2} ∈ H.edges)

private def actLink5 (σ : Equiv.Perm (Fin 5)) (L : List (Fin 5 × Fin 5)) : List (Fin 5 × Fin 5) :=
  pairs4Order5.filter fun q ↦
    L.any fun p ↦ decide (({0, σ p.1, σ p.2} : Finset (Fin 5)) = {0, q.1, q.2})

private lemma perms4OnFin5_fix0 : ∀ σ ∈ perms4OnFin5, σ 0 = 0 := by
  have h : perms4OnFin5.all (fun σ ↦ decide (σ 0 = 0)) = true := by decide
  exact fun σ hσ ↦ of_decide_eq_true (List.all_eq_true.mp h σ hσ)

private lemma perms4OnFin5_canon :
    ∀ L ∈ allSublists pairs4Order5, 3 ≤ L.length → L.length ≤ 5 →
      ∃ σ ∈ perms4OnFin5, actLink5 σ L ∈ canonLinksOrder5 := by
  have h : ((allSublists pairs4Order5).filter fun L ↦ decide (3 ≤ L.length ∧ L.length ≤ 5)).all
      (fun L ↦ perms4OnFin5.any fun σ ↦ decide (actLink5 σ L ∈ canonLinksOrder5)) = true := by
    decide
  intro L hL h3 h5
  simpa [List.any_eq_true, decide_eq_true_eq] using
    List.all_eq_true.mp h L (List.mem_filter.mpr ⟨hL, decide_eq_true ⟨h3, h5⟩⟩)

private lemma linkList5_mapEquiv (H : UniformHypergraph 3 (Fin 5))
    {σ : Equiv.Perm (Fin 5)} (h0 : σ 0 = 0) :
    linkList5 (H.mapEquiv σ) = actLink5 σ (linkList5 H) := by
  dsimp only [linkList5, actLink5]
  refine List.filter_congr fun q hq ↦ Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq, List.any_eq_true, List.mem_filter, mem_mapEquiv_edges_iff]
  have h0s : σ.symm 0 = 0 := σ.symm_apply_eq.mpr h0.symm
  have hpair (a b : Fin 5) :
      ({0, σ a, σ b} : Finset (Fin 5)) = ({0, a, b} : Finset (Fin 5)).map σ.toEmbedding := by
    ext x; simp [h0]
  constructor
  · intro hmem
    have hpre : ({0, σ.symm q.1, σ.symm q.2} : Finset (Fin 5)) ∈ H.edges := by
      rwa [show ({0, q.1, q.2} : Finset (Fin 5)).map σ.symm.toEmbedding =
        {0, σ.symm q.1, σ.symm q.2} by ext x; simp [h0s]] at hmem
    have hqne := (by decide : ∀ p ∈ pairs4Order5, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2) q hq
    have ⟨p, hp, hEq⟩ := (by decide : ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → a ≠ b →
        ∃ p ∈ pairs4Order5, ({0, p.1, p.2} : Finset (Fin 5)) = {0, a, b})
      (σ.symm q.1) (σ.symm q.2) (fun h ↦ hqne.1 (by rw [← σ.apply_symm_apply q.1, h, h0]))
      (fun h ↦ hqne.2.1 (by rw [← σ.apply_symm_apply q.2, h, h0]))
      (fun h ↦ hqne.2.2 (σ.symm.injective h))
    refine ⟨p, ⟨hp, hEq ▸ hpre⟩, ?_⟩
    rw [hpair, hEq]; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_insert, mem_singleton]
    exact ⟨fun ⟨y, hy, hx⟩ ↦ by rcases hy with rfl | rfl | rfl <;> simp [← hx, h0],
      fun hx ↦ by rcases hx with rfl | rfl | rfl
                  · exact ⟨0, Or.inl rfl, h0⟩
                  · exact ⟨σ.symm q.1, Or.inr (Or.inl rfl), σ.apply_symm_apply _⟩
                  · exact ⟨σ.symm q.2, Or.inr (Or.inr rfl), σ.apply_symm_apply _⟩⟩
  · rintro ⟨p, ⟨_, hp⟩, hEq⟩; rw [← hEq, hpair, Finset.map_map]; convert hp using 1; ext x; simp

private lemma eq_mkHypergraphClean_link_nz (H : UniformHypergraph 3 (Fin 5)) :
    H = mkHypergraphClean ((linkList5 H).map (fun p ↦ ((0 : Fin 5), p.1, p.2)) ++ nzList5 H) := by
  ext e; rw [mem_mkHypergraphClean_edges_iff]
  constructor
  · intro he
    have hcov : ∀ f ∈ allTriplesList 5,
        (∃ p ∈ pairs4Order5, ({0, p.1, p.2} : Finset (Fin 5)) = f ∧
          ((0 : Fin 5) ≠ p.1 ∧ (0 : Fin 5) ≠ p.2 ∧ p.1 ≠ p.2)) ∨
        (∃ t ∈ nonZero4Order5, ({t.1, t.2.1, t.2.2} : Finset (Fin 5)) = f ∧
          (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) := by decide
    rcases hcov e (mem_allTriplesList_iff.mpr (H.edge_card e he)) with
      ⟨p, hp, hEq, hd⟩ | ⟨t, ht, hEq, hd⟩
    · exact ⟨(0, p.1, p.2), List.mem_append_left _ (List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (hEq ▸ he)⟩, rfl⟩), hd, hEq⟩
    · exact ⟨t, List.mem_append_right _ (List.mem_filter.mpr ⟨ht, decide_eq_true (hEq ▸ he)⟩),
        hd, hEq⟩
  · rintro ⟨t, ht, _, rfl⟩
    rcases List.mem_append.mp ht with ht0 | ht1
    · rcases List.mem_map.mp ht0 with ⟨p, hp, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hp).2
    · exact of_decide_eq_true (List.mem_filter.mp ht1).2

private lemma linkList5_length_eq_degree (H : UniformHypergraph 3 (Fin 5)) :
    (linkList5 H).length = H.degree 0 := by
  rw [degree_def, incEdges_def]
  refine length_filter_eq_card_finset pairs4Order5 (fun p ↦ ({0, p.1, p.2} : Finset (Fin 5))) _ _
    (by decide) (by decide) fun e ↦ ?_
  simp only [Finset.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨he, h0⟩ ↦ ?_, fun ⟨p, _, hp, hEq⟩ ↦ ⟨hEq ▸ hp, hEq ▸ by simp⟩⟩
  have ⟨p, hp, hEq⟩ := (by decide : ∀ f ∈ allTriplesList 5, (0 : Fin 5) ∈ f →
      ∃ p ∈ pairs4Order5, ({0, p.1, p.2} : Finset (Fin 5)) = f)
    e (mem_allTriplesList_iff.mpr (H.edge_card e he)) h0
  exact ⟨p, hp, hEq ▸ he, hEq⟩

private lemma link_add_nz_length (H : UniformHypergraph 3 (Fin 5)) :
    (linkList5 H).length + (nzList5 H).length = #H.edges := by
  have hnz : (nzList5 H).length = #(H.edges.filter (0 ∉ ·)) := by
    refine length_filter_eq_card_finset nonZero4Order5
      (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin 5))) _ _ (by decide) ?_ fun e ↦ ?_
    · intro a ha b hb hEq
      simp only [nonZero4Order5, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first | rfl | (have h := congrArg (fun S : Finset (Fin 5) ↦
          ((1 : Fin 5) ∈ S, (2 : Fin 5) ∈ S, (3 : Fin 5) ∈ S)) hEq; simp at h)
    simp only [Finset.mem_filter, decide_eq_true_eq]
    refine ⟨fun ⟨he, h0⟩ ↦ ?_, fun ⟨t, ht, hmem, hEq⟩ ↦ ⟨hEq ▸ hmem, ?_⟩⟩
    · have ⟨t, ht, hEq⟩ := (by decide : ∀ f ∈ allTriplesList 5, (0 : Fin 5) ∉ f →
          ∃ t ∈ nonZero4Order5, ({t.1, t.2.1, t.2.2} : Finset (Fin 5)) = f)
        e (mem_allTriplesList_iff.mpr (H.edge_card e he)) h0
      exact ⟨t, ht, hEq ▸ he, hEq⟩
    · simp only [nonZero4Order5, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst hEq; rcases ht with rfl | rfl | rfl | rfl <;> simp
  have hdisj : Disjoint (H.edges.filter (0 ∈ ·)) (H.edges.filter (0 ∉ ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : H.edges.filter (0 ∈ ·) ∪ H.edges.filter (0 ∉ ·) = H.edges := by
    ext e; simp only [mem_union, Finset.mem_filter]; tauto
  rw [linkList5_length_eq_degree, degree_def, incEdges_def, hnz, ← card_union_of_disjoint hdisj,
    hunion]

/-- Every $5$-edge $3$-uniform hypergraph on `Fin 5` is isomorphic to one of the $27$
symmetry-reduced candidates in `order5SymmCands`. -/
theorem exists_iso_order5SymmCands (H : UniformHypergraph 3 (Fin 5)) (hcard : #H.edges = 5) :
    ∃ G ∈ order5SymmCands, H.IsIso G := by
  have hmax : 3 ≤ H.maxDegree := by
    have hmul := mul_card_edges_le_card_mul_maxDegree H
    rw [hcard, Fintype.card_fin] at hmul; omega
  obtain ⟨v₀, _, hv₀⟩ : ∃ v₀ ∈ (univ : Finset (Fin 5)), H.degree v₀ = H.maxDegree :=
    mem_image.mp (by rw [maxDegree_def]; exact max'_mem _ _)
  let H₁ := H.mapEquiv (Equiv.swap v₀ 0)
  have hdeg0 : 3 ≤ H₁.degree 0 := by
    have hEq := (isoMapEquiv (Equiv.swap v₀ 0) H).degree_eq v₀
    rw [isoMapEquiv_apply, Equiv.swap_apply_left] at hEq
    change 3 ≤ (H.mapEquiv (Equiv.swap v₀ 0)).degree 0; omega
  have hlen5 : (linkList5 H₁).length ≤ 5 := by
    have hs := link_add_nz_length H₁; rw [card_edges_mapEquiv, hcard] at hs; omega
  obtain ⟨σ, hσ, hcanon⟩ := perms4OnFin5_canon (linkList5 H₁)
    (filter_mem_allSublists _ pairs4Order5) (by rwa [linkList5_length_eq_degree]) hlen5
  let H₂ := H₁.mapEquiv σ
  have hlink : linkList5 H₂ ∈ canonLinksOrder5 := by
    rwa [linkList5_mapEquiv H₁ (perms4OnFin5_fix0 σ hσ)]
  have hsum : (linkList5 H₂).length + (nzList5 H₂).length = 5 := by
    rw [link_add_nz_length, card_edges_mapEquiv, card_edges_mapEquiv, hcard]
  refine ⟨H₂, ?_, (isIso_iff.mpr ⟨isoMapEquiv _ H⟩).trans (isIso_iff.mpr ⟨isoMapEquiv σ H₁⟩)⟩
  rw [order5SymmCands_eq_aux, eq_mkHypergraphClean_link_nz H₂]
  refine List.mem_map.mpr ⟨_, ?_, rfl⟩
  rw [order5SymmTripleLists, List.mem_flatMap]
  exact ⟨linkList5 H₂, hlink, List.mem_map.mpr ⟨nzList5 H₂,
    List.mem_filter.mpr ⟨filter_mem_allSublists _ nonZero4Order5, decide_eq_true hsum⟩, rfl⟩⟩

private def order5CandWitnesses : List (Fin 6 × (Fin 5 → Fin 5)) :=
  [ (0, ![0,1,3,2,4]), (3, ![0,1,2,3,4]), (1, ![0,1,3,2,4]), (1, ![0,1,2,3,4]), (2, ![0,1,2,3,4]),
    (4, ![1,4,2,3,0]), (4, ![1,2,4,0,3]), (4, ![1,2,0,4,3]), (4, ![1,0,2,3,4]), (3, ![1,0,4,2,3]),
    (3, ![1,0,2,4,3]), (0, ![1,0,2,4,3]), (3, ![1,0,2,3,4]), (0, ![1,0,2,3,4]), (0, ![1,0,3,2,4]),
    (4, ![0,2,3,1,4]), (4, ![0,2,1,3,4]), (4, ![0,1,2,3,4]), (2, ![2,3,0,1,4]), (2, ![2,0,3,1,4]),
    (2, ![2,0,1,3,4]), (3, ![2,4,3,0,1]), (4, ![2,4,1,0,3]), (5, ![0,3,1,2,4]), (1, ![2,3,0,1,4]),
    (4, ![2,3,0,1,4]), (3, ![2,1,0,3,4]) ]

/-- Every $5$-edge $3$-uniform hypergraph on `Fin 5` is isomorphic to a member of
`tableOrder5List`. -/
theorem exists_iso_tableOrder5List (H : UniformHypergraph 3 (Fin 5)) (hcard : #H.edges = 5) :
    ∃ H' ∈ tableOrder5List, H.IsIso H' := by
  obtain ⟨G, hG, hHG⟩ := exists_iso_order5SymmCands H hcard
  have hchk : (order5SymmCands.zip order5CandWitnesses).all (fun (C, idx, f) ↦
      checkIsoFun C (tableOrder5List.getD idx.1 order5No1) f) = true := by
    rw [order5SymmCands_eq_aux, tableOrder5List_def, order5No1_def, order5No2_def, order5No3_def,
      order5No4_def, order5No5_def, order5No6_def]; decide
  have hlen : order5SymmCands.length = order5CandWitnesses.length := by
    rw [order5SymmCands_length]; rfl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
  let w := order5CandWitnesses[i]'(hlen ▸ hi)
  have hmem_zip : (order5SymmCands[i], w) ∈ order5SymmCands.zip order5CandWitnesses :=
    List.mem_iff_getElem.mpr
      ⟨i, by rw [List.length_zip, hlen, min_self]; exact hlen ▸ hi, by simp [w]⟩
  have hGiso := isIso_of_checkIsoFun (List.all_eq_true.mp hchk _ hmem_zip)
  have hget : tableOrder5List.getD w.1.1 order5No1 =
      tableOrder5List[w.1.1]'(by rw [tableOrder5List_length]; exact w.1.2) := by
    simp [List.getD_eq_getElem?_getD, tableOrder5List_length, w.1.2]
  exact ⟨tableOrder5List[w.1.1]'(by rw [tableOrder5List_length]; exact w.1.2),
    List.getElem_mem _, hHG.trans (hget ▸ hGiso)⟩

/-- Completeness of the Order-$5$ classification: every $5$-edge $3$-uniform hypergraph on `Fin 5`
is isomorphic to a unique member of `tableOrder5List`. -/
theorem tableOrder5List_complete (H : UniformHypergraph 3 (Fin 5)) (hcard : #H.edges = 5) :
    ∃! H', H' ∈ tableOrder5List ∧ H.IsIso H' := by
  obtain ⟨H', hH', hIso⟩ := exists_iso_tableOrder5List H hcard
  refine ⟨H', ⟨hH', hIso⟩, fun H'' ⟨hH'', hIso''⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hH''
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp tableOrder5List_pairwise_not_isIso i j hi hj hlt)
      (hIso.symm.trans hIso'')
  · exact (List.pairwise_iff_getElem.mp tableOrder5List_pairwise_not_isIso j i hj hi hgt)
      (hIso''.symm.trans hIso)

/-- Every $5$-edge $3$-uniform hypergraph on `Fin 5` is automatically Berge-$K_4$-saturated. -/
theorem isBergeSaturated_of_card_edges_five (H : UniformHypergraph 3 (Fin 5))
    (hcard : #H.edges = 5) : H.IsBergeSaturated bergeK4Graph := by
  obtain ⟨H', hH', hIso⟩ := exists_iso_tableOrder5List H hcard
  rcases isIso_iff.mp hIso with ⟨e⟩
  exact e.isBergeSaturated_iff.mpr
    (tableOrder5List_saturated_and_card_edges H' hH').1

end Order5Complete

/-! ### Order 6 extremal hypergraph (1 entry) -/

section Order6

/-- Unique Order-$6$ extremal Berge-$K_4$-saturated $3$-graph (`orderSixBaseHypergraph`). -/
def order6No1 : UniformHypergraph 3 (Fin 6) := orderSixBaseHypergraph
lemma order6No1_def : order6No1 = orderSixBaseHypergraph := by rfl

/-- The list of all Order-$6$ extremal Berge-$K_4$-saturated $3$-graphs ($1$ entry). -/
def tableOrder6List : List (UniformHypergraph 3 (Fin 6)) := [order6No1]
lemma tableOrder6List_def : tableOrder6List = [order6No1] := by rfl
@[simp] theorem tableOrder6List_length : tableOrder6List.length = 1 := by rfl

/-- Every hypergraph in `tableOrder6List` is Berge-$K_4$-saturated with $5$ hyperedges. -/
theorem tableOrder6List_saturated_and_card_edges :
    ∀ H ∈ tableOrder6List, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = 5 := by
  intro H hH; rw [tableOrder6List_def, List.mem_singleton] at hH; subst hH
  exact ⟨orderSixBaseHypergraph_isBergeSaturated, card_edges_orderSixBaseHypergraph⟩

/-- `order6No1` has no degree-$2$ twin vertices. -/
theorem tableOrder6List_not_hasDegTwoTwin : ¬ HasDegTwoTwin order6No1 :=
  decideHasDegTwoTwin_eq_false_iff.mp (by rw [order6No1_def, orderSixBaseHypergraph_def]; decide)

/-- No vertex pair in `order6No1` admits $\mathcal{T}$. -/
theorem order6No1_not_canAddT : ∀ u v : Fin 6, ¬ CanAddT order6No1 u v :=
  not_canAddT_all_of_decide (by rw [order6No1_def, orderSixBaseHypergraph_def]; decide)

/-- `order6No1` equals `order5No6` embedded into `Fin 6` via `Fin.castSucc`, with vertex `5`
isolated (`degree 5 = 0`). -/
theorem order6No1_isIso_order5No6_addIsolated :
    order6No1.edges = (order5No6.mapEmb ⟨Fin.castSucc, Fin.castSucc_injective 5⟩).edges ∧
      order6No1.degree 5 = 0 := by
  refine ⟨?_, by rw [degree_def, incEdges_def, order6No1_def, orderSixBaseHypergraph_def]; decide⟩
  ext e
  rw [order6No1_def, orderSixBaseHypergraph_def, mem_mkHypergraphFromTriples_edges_iff,
    mem_mapEmb_edges_iff]
  simp only [order5No6_def, mem_mkHypergraphFromTriples_edges_iff, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨{0,1,2}, ⟨(0,1,2), by simp, rfl⟩, by decide⟩
    · exact ⟨{0,1,3}, ⟨(0,1,3), by simp, rfl⟩, by decide⟩
    · exact ⟨{0,2,4}, ⟨(0,2,4), by simp, rfl⟩, by decide⟩
    · exact ⟨{1,3,4}, ⟨(1,3,4), by simp, rfl⟩, by decide⟩
    · exact ⟨{2,3,4}, ⟨(2,3,4), by simp, rfl⟩, by decide⟩
  · rintro ⟨_, ⟨_, rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
    · exact ⟨(0,1,2), by simp, by decide⟩
    · exact ⟨(0,1,3), by simp, by decide⟩
    · exact ⟨(0,2,4), by simp, by decide⟩
    · exact ⟨(1,3,4), by simp, by decide⟩
    · exact ⟨(2,3,4), by simp, by decide⟩

end Order6

/-! ### Order 8 extremal hypergraphs (17 entries) -/

section Order8

/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $1$. -/
def order8No1 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,5),(0,6,7),(3,4,5),(3,6,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $2$. -/
def order8No2 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(1,2,5),(1,6,7),(3,4,5),(3,6,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $3$. -/
def order8No3 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,1,4),(0,2,5),(0,6,7),(1,3,5),(2,4,5),(5,6,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $4$. -/
def order8No4 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,1,4),(0,2,5),(0,6,7),(2,3,6),(2,3,7),(3,4,5)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $5$. -/
def order8No5 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,3),(0,4,5),(0,6,7),(1,2,4),(1,3,5),(1,6,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $6$. -/
def order8No6 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,5),(1,4,6),(1,4,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $7$. -/
def order8No7 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,5),(3,4,5),(5,6,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $8$. -/
def order8No8 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,6),(1,3,7),(1,4,5)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $9$. -/
def order8No9 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,6),(1,4,5),(1,4,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $10$. -/
def order8No10 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,6),(1,4,7),(5,6,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $11$. -/
def order8No11 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,4),(2,3,6),(3,5,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $12$. -/
def order8No12 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,4),(2,4,5),(4,6,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $13$. -/
def order8No13 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,4),(2,4,6),(4,5,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $14$. -/
def order8No14 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,5),(2,3,6),(3,4,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $15$. -/
def order8No15 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,6),(2,3,7),(3,4,5)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $16$. -/
def order8No16 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,4,5),(0,4,6),(1,4,7),(1,5,6),(2,4,7),(3,5,7)] (by decide)
/-- Order-$8$ extremal Berge-$K_4$-saturated $3$-graph No. $17$. -/
def order8No17 : UniformHypergraph 3 (Fin 8) := mkHypergraphFromTriples
  [(0,1,2),(0,1,3),(0,4,5),(0,4,6),(1,5,7),(2,3,5),(2,4,7),(3,5,6)] (by decide)

lemma order8No1_def : order8No1 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,5),(0,6,7),(3,4,5),(3,6,7)] (by decide) := by rfl
lemma order8No2_def : order8No2 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(1,2,5),(1,6,7),(3,4,5),(3,6,7)] (by decide) := by rfl
lemma order8No3_def : order8No3 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,1,4),(0,2,5),(0,6,7),(1,3,5),(2,4,5),(5,6,7)] (by decide) := by rfl
lemma order8No4_def : order8No4 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,1,4),(0,2,5),(0,6,7),(2,3,6),(2,3,7),(3,4,5)] (by decide) := by rfl
lemma order8No5_def : order8No5 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,3),(0,4,5),(0,6,7),(1,2,4),(1,3,5),(1,6,7)] (by decide) := by rfl
lemma order8No6_def : order8No6 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,5),(1,4,6),(1,4,7)] (by decide) := by rfl
lemma order8No7_def : order8No7 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,5),(3,4,5),(5,6,7)] (by decide) := by rfl
lemma order8No8_def : order8No8 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,6),(1,3,7),(1,4,5)] (by decide) := by rfl
lemma order8No9_def : order8No9 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,6),(1,4,5),(1,4,7)] (by decide) := by rfl
lemma order8No10_def : order8No10 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,6,7),(1,2,6),(1,4,7),(5,6,7)] (by decide) := by rfl
lemma order8No11_def : order8No11 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,4),(2,3,6),(3,5,7)] (by decide) := by rfl
lemma order8No12_def : order8No12 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,4),(2,4,5),(4,6,7)] (by decide) := by rfl
lemma order8No13_def : order8No13 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,4),(2,4,6),(4,5,7)] (by decide) := by rfl
lemma order8No14_def : order8No14 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,5),(2,3,6),(3,4,7)] (by decide) := by rfl
lemma order8No15_def : order8No15 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,2,4),(0,5,6),(0,5,7),(1,3,6),(2,3,7),(3,4,5)] (by decide) := by rfl
lemma order8No16_def : order8No16 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,4,5),(0,4,6),(1,4,7),(1,5,6),(2,4,7),(3,5,7)] (by decide) := by rfl
lemma order8No17_def : order8No17 = mkHypergraphFromTriples
    [(0,1,2),(0,1,3),(0,4,5),(0,4,6),(1,5,7),(2,3,5),(2,4,7),(3,5,6)] (by decide) := by rfl

/-- The list of all $17$ Order-$8$ extremal Berge-$K_4$-saturated $3$-graphs. -/
def tableOrder8List : List (UniformHypergraph 3 (Fin 8)) :=
  [ order8No1, order8No2, order8No3, order8No4, order8No5, order8No6, order8No7, order8No8,
    order8No9, order8No10, order8No11, order8No12, order8No13, order8No14, order8No15,
    order8No16, order8No17 ]

lemma tableOrder8List_def : tableOrder8List =
    [ order8No1, order8No2, order8No3, order8No4, order8No5, order8No6, order8No7, order8No8,
      order8No9, order8No10, order8No11, order8No12, order8No13, order8No14, order8No15,
      order8No16, order8No17 ] := by rfl

@[simp] theorem tableOrder8List_length : tableOrder8List.length = 17 := by rfl

/-- Every hypergraph in `tableOrder8List` is Berge-$K_4$-saturated with $8$ hyperedges. -/
theorem tableOrder8List_saturated_and_card_edges :
    ∀ H ∈ tableOrder8List, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = 8 := by
  let p (H : UniformHypergraph 3 (Fin 8)) :=
    decideBergeK4Saturated H && decide ((edgeList H).length = 8)
  have hb1 : [order8No1, order8No2, order8No3, order8No4, order8No5].all p = true := by
    dsimp only [p]
    rw [order8No1_def, order8No2_def, order8No3_def, order8No4_def, order8No5_def]; decide
  have hb2 : [order8No6, order8No7, order8No8, order8No9].all p = true := by
    dsimp only [p]; rw [order8No6_def, order8No7_def, order8No8_def, order8No9_def]; decide
  have hb3 : [order8No10, order8No11, order8No12, order8No13].all p = true := by
    dsimp only [p]; rw [order8No10_def, order8No11_def, order8No12_def, order8No13_def]; decide
  have hb4 : [order8No14, order8No15, order8No16, order8No17].all p = true := by
    dsimp only [p]; rw [order8No14_def, order8No15_def, order8No16_def, order8No17_def]; decide
  intro H hH
  have hsp : tableOrder8List =
      [order8No1, order8No2, order8No3, order8No4, order8No5] ++
      [order8No6, order8No7, order8No8, order8No9] ++
      [order8No10, order8No11, order8No12, order8No13] ++
      [order8No14, order8No15, order8No16, order8No17] := by rfl
  rw [hsp] at hH; simp only [List.mem_append] at hH
  rcases hH with ((h | h) | h) | h
  · exact sat_and_card_of_decide (List.all_eq_true.mp hb1 H h)
  · exact sat_and_card_of_decide (List.all_eq_true.mp hb2 H h)
  · exact sat_and_card_of_decide (List.all_eq_true.mp hb3 H h)
  · exact sat_and_card_of_decide (List.all_eq_true.mp hb4 H h)

/-- The $17$ hypergraphs in `tableOrder8List` are pairwise non-isomorphic (`isoFingerprint`
separates all pairs except No. $6$ and No. $9$, which are separated by `hasTranspositionAut`). -/
theorem tableOrder8List_pairwise_not_isIso :
    tableOrder8List.Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
  have hinv : allPairsDistinctBEq (tableOrder8List.map fun H ↦
      (isoFingerprint H, hasTranspositionAut H)) = true := by
    rw [tableOrder8List_def, order8No1_def, order8No2_def, order8No3_def, order8No4_def,
      order8No5_def, order8No6_def, order8No7_def, order8No8_def, order8No9_def, order8No10_def,
      order8No11_def, order8No12_def, order8No13_def, order8No14_def, order8No15_def,
      order8No16_def, order8No17_def]; decide
  exact (List.pairwise_map.mp (pairwise_ne_of_allPairsDistinctBEq hinv)).imp fun hne hIso ↦ by
    rcases isIso_iff.mp hIso with ⟨e⟩
    exact hne (Prod.ext (isoFingerprint_eq_of_iso e) (hasTranspositionAut_eq_of_iso e))

/-- `order8No1`, `order8No2`, `order8No3`, `order8No5`, and `order8No7` each have a degree-$2$
twin pair (vertices `6` and `7`). -/
theorem order8_hasDegTwoTwin :
    ∀ H ∈ [order8No1, order8No2, order8No3, order8No5, order8No7], HasDegTwoTwin H := by
  have hchk : [order8No1, order8No2, order8No3, order8No5, order8No7].all
      decideHasDegTwoTwin = true := by
    rw [order8No1_def, order8No2_def, order8No3_def, order8No5_def, order8No7_def]; decide
  exact fun H hH ↦ decideHasDegTwoTwin_eq_true_iff.mp (List.all_eq_true.mp hchk H hH)

/-- The remaining $12$ Order-$8$ extremal hypergraphs (including the $5$ extendable base
hypergraphs `order8No11`–`order8No15`) have no degree-$2$ twin pairs. -/
theorem order8_not_hasDegTwoTwin :
    ∀ H ∈ [order8No4, order8No6, order8No8, order8No9, order8No10, order8No11,
      order8No12, order8No13, order8No14, order8No15, order8No16, order8No17],
      ¬ HasDegTwoTwin H := by
  have hchk : [order8No4, order8No6, order8No8, order8No9, order8No10, order8No11,
      order8No12, order8No13, order8No14, order8No15, order8No16, order8No17].all
      (fun H ↦ !decideHasDegTwoTwin H) = true := by
    rw [order8No4_def, order8No6_def, order8No8_def, order8No9_def, order8No10_def,
      order8No11_def, order8No12_def, order8No13_def, order8No14_def, order8No15_def,
      order8No16_def, order8No17_def]; decide
  exact fun H hH ↦ decideHasDegTwoTwin_eq_false_iff.mp <|
    Bool.not_eq_true _ |>.mp (by simpa using List.all_eq_true.mp hchk H hH)

/-- Exact `CanAddT` characterization for `order8No1`. -/
theorem order8No1_canAddT_iff (u v : Fin 8) :
    CanAddT order8No1 u v ↔ s(u, v) = s(0, 3) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No1_def]; decide) (by rw [order8No1_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No2`. -/
theorem order8No2_canAddT_iff (u v : Fin 8) :
    CanAddT order8No2 u v ↔ s(u, v) = s(1, 3) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No2_def]; decide) (by rw [order8No2_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No3`. -/
theorem order8No3_canAddT_iff (u v : Fin 8) :
    CanAddT order8No3 u v ↔ s(u, v) = s(0, 5) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No3_def]; decide) (by rw [order8No3_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No5`. -/
theorem order8No5_canAddT_iff (u v : Fin 8) :
    CanAddT order8No5 u v ↔ s(u, v) = s(0, 1) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No5_def]; decide) (by rw [order8No5_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No7`. -/
theorem order8No7_canAddT_iff (u v : Fin 8) :
    CanAddT order8No7 u v ↔ s(u, v) = s(0, 5) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No7_def]; decide) (by rw [order8No7_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No11`. -/
theorem order8No11_canAddT_iff (u v : Fin 8) :
    CanAddT order8No11 u v ↔ s(u, v) = s(0, 3) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No11_def]; decide) (by rw [order8No11_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No12`. -/
theorem order8No12_canAddT_iff (u v : Fin 8) :
    CanAddT order8No12 u v ↔ s(u, v) = s(0, 4) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No12_def]; decide) (by rw [order8No12_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No13`. -/
theorem order8No13_canAddT_iff (u v : Fin 8) :
    CanAddT order8No13 u v ↔ s(u, v) = s(0, 4) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No13_def]; decide) (by rw [order8No13_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No14`. -/
theorem order8No14_canAddT_iff (u v : Fin 8) :
    CanAddT order8No14 u v ↔ s(u, v) = s(0, 3) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No14_def]; decide) (by rw [order8No14_def]; decide) u v

/-- Exact `CanAddT` characterization for `order8No15`. -/
theorem order8No15_canAddT_iff (u v : Fin 8) :
    CanAddT order8No15 u v ↔ s(u, v) = s(0, 3) :=
  canAddT_iff_sym2_eq_of_decide
    (by rw [order8No15_def]; decide) (by rw [order8No15_def]; decide) u v

/-- Exact `CanAddT` characterizations for all $10$ extendable Order-$8$ extremal hypergraphs in
Appendix A, Table 1. -/
theorem tableOrder8_canAddT_exact (u v : Fin 8) :
    (CanAddT order8No1 u v ↔ s(u, v) = s(0, 3)) ∧
    (CanAddT order8No2 u v ↔ s(u, v) = s(1, 3)) ∧
    (CanAddT order8No3 u v ↔ s(u, v) = s(0, 5)) ∧
    (CanAddT order8No5 u v ↔ s(u, v) = s(0, 1)) ∧
    (CanAddT order8No7 u v ↔ s(u, v) = s(0, 5)) ∧
    (CanAddT order8No11 u v ↔ s(u, v) = s(0, 3)) ∧
    (CanAddT order8No12 u v ↔ s(u, v) = s(0, 4)) ∧
    (CanAddT order8No13 u v ↔ s(u, v) = s(0, 4)) ∧
    (CanAddT order8No14 u v ↔ s(u, v) = s(0, 3)) ∧
    (CanAddT order8No15 u v ↔ s(u, v) = s(0, 3)) :=
  ⟨order8No1_canAddT_iff u v, order8No2_canAddT_iff u v, order8No3_canAddT_iff u v,
   order8No5_canAddT_iff u v, order8No7_canAddT_iff u v, order8No11_canAddT_iff u v,
   order8No12_canAddT_iff u v, order8No13_canAddT_iff u v, order8No14_canAddT_iff u v,
   order8No15_canAddT_iff u v⟩

/-- Positive `CanAddT` witnesses for all $10$ extendable Order-$8$ extremal hypergraphs. -/
theorem order8_canAddT_positive :
    CanAddT order8No1 0 3 ∧ CanAddT order8No2 1 3 ∧ CanAddT order8No3 0 5 ∧
    CanAddT order8No5 0 1 ∧ CanAddT order8No7 0 5 ∧ CanAddT order8No11 0 3 ∧
    CanAddT order8No12 0 4 ∧ CanAddT order8No13 0 4 ∧ CanAddT order8No14 0 3 ∧
    CanAddT order8No15 0 3 :=
  ⟨(order8No1_canAddT_iff 0 3).mpr rfl, (order8No2_canAddT_iff 1 3).mpr rfl,
   (order8No3_canAddT_iff 0 5).mpr rfl, (order8No5_canAddT_iff 0 1).mpr rfl,
   (order8No7_canAddT_iff 0 5).mpr rfl, (order8No11_canAddT_iff 0 3).mpr rfl,
   (order8No12_canAddT_iff 0 4).mpr rfl, (order8No13_canAddT_iff 0 4).mpr rfl,
   (order8No14_canAddT_iff 0 3).mpr rfl, (order8No15_canAddT_iff 0 3).mpr rfl⟩

/-- The $5$ twin-free extendable Order-$8$ hypergraphs (`order8No11`–`order8No15`) all have
degree at least $2$ at both attachment vertices of their `CanAddT` pairs. -/
theorem order8_twinFreeExtendable_degrees_ge_two :
    (2 ≤ order8No11.degree 0 ∧ 2 ≤ order8No11.degree 3) ∧
    (2 ≤ order8No12.degree 0 ∧ 2 ≤ order8No12.degree 4) ∧
    (2 ≤ order8No13.degree 0 ∧ 2 ≤ order8No13.degree 4) ∧
    (2 ≤ order8No14.degree 0 ∧ 2 ≤ order8No14.degree 3) ∧
    (2 ≤ order8No15.degree 0 ∧ 2 ≤ order8No15.degree 3) := by
  simp only [degree_def, incEdges_def, order8No11_def, order8No12_def, order8No13_def,
    order8No14_def, order8No15_def]; decide

/-- No vertex pair in `order8No4` admits $\mathcal{T}$. -/
theorem order8No4_not_canAddT : ∀ u v : Fin 8, ¬ CanAddT order8No4 u v :=
  not_canAddT_all_of_decide (by rw [order8No4_def]; decide)
/-- No vertex pair in `order8No6` admits $\mathcal{T}$. -/
theorem order8No6_not_canAddT : ∀ u v : Fin 8, ¬ CanAddT order8No6 u v :=
  not_canAddT_all_of_decide (by rw [order8No6_def]; decide)
/-- No vertex pair in `order8No8` admits $\mathcal{T}$. -/
theorem order8No8_not_canAddT : ∀ u v : Fin 8, ¬ CanAddT order8No8 u v :=
  not_canAddT_all_of_decide (by rw [order8No8_def]; decide)
/-- No vertex pair in `order8No9` admits $\mathcal{T}$. -/
theorem order8No9_not_canAddT : ∀ u v : Fin 8, ¬ CanAddT order8No9 u v :=
  not_canAddT_all_of_decide (by rw [order8No9_def]; decide)
/-- No vertex pair in `order8No10` admits $\mathcal{T}$. -/
theorem order8No10_not_canAddT : ∀ u v : Fin 8, ¬ CanAddT order8No10 u v :=
  not_canAddT_all_of_decide (by rw [order8No10_def]; decide)
/-- No vertex pair in `order8No16` admits $\mathcal{T}$. -/
theorem order8No16_not_canAddT : ∀ u v : Fin 8, ¬ CanAddT order8No16 u v :=
  not_canAddT_all_of_decide (by rw [order8No16_def]; decide)
/-- No vertex pair in `order8No17` admits $\mathcal{T}$. -/
theorem order8No17_not_canAddT : ∀ u v : Fin 8, ¬ CanAddT order8No17 u v :=
  not_canAddT_all_of_decide (by rw [order8No17_def]; decide)

/-- `order8No1` is isomorphic to attaching one copy of $\mathcal{T}$ on `(0, 1)` to
`evenBaseHypergraph`. -/
theorem order8No1_isIso_addT_evenBaseHypergraph :
    order8No1.IsIso (addT evenBaseHypergraph 0 1 (by decide)) := by
  have hfin : (addTFin evenBaseHypergraph 0 1 (by decide)).IsIso order8No1 :=
    isIso_of_checkIsoFun (f := ![0, 3, 1, 2, 4, 5, 6, 7])
      (by rw [evenBaseHypergraph_def, order8No1_def]; decide)
  exact hfin.symm.trans (isIso_iff.mpr ⟨(addTFinIso evenBaseHypergraph (by decide)).symm⟩)

/-- `order8No1` is isomorphic to `evenExtremalHypergraph 8`. -/
theorem order8No1_isIso_evenExtremalHypergraph :
    order8No1.IsIso (evenExtremalHypergraph 8 (by decide) (by decide)) := by
  rw [evenExtremalHypergraph_def]
  exact (order8No1_isIso_addT_evenBaseHypergraph.trans
    (isIso_iff.mpr ⟨(addTCopiesOneIso evenBaseHypergraph (by decide)).symm⟩)).trans
    (isIso_iff.mpr ⟨isoMapEquiv _ _⟩)

end Order8

end Papers.arxiv_2601_18455
