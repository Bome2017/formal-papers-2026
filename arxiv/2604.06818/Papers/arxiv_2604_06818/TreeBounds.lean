module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Bounds for
   (strong) Roman k-dominations", arXiv:2604.06818, https://arxiv.org/abs/2604.06818, DOI:
   https://doi.org/10.1016/j.disc.2026.115168. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06818.SmallGraphs
public import Papers.arxiv_2604_06818.CycleFive
public import Papers.arxiv_2604_06818.TreeDecomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp Tree and Connected Upper Bounds for (Strong) Roman $k$-Domination

Sharp upper bounds for Roman and strong Roman $k$-domination numbers on trees
and connected graphs of order `n ≥ 3`, single-step equality decompositions for
extremal-tree induction, and repaired Theorem `\label{bound}`(4) under `3 ≤ n`.

## Main declarations

- **Base-case isomorphism**: `doubleStarOneOneIsoPathGraphFour`.
- **Equality-step decompositions**: `romanDominationNumber_eq_tree_decomp`,
  `strongRomanDominationNumber_eq_tree_decomp`.
- **Theorem `\label{3.3}`**: `romanDominationNumber_le_of_isTree`,
  `strongRomanDominationNumber_le_of_isTree`, `romanDominationNumber_rat_le_of_isTree`,
  `strongRomanDominationNumber_rat_le_of_isTree`.
- **Corollary `\label{3.5}`**: `romanDominationNumber_le_of_connected`,
  `strongRomanDominationNumber_le_of_connected`, `romanDominationNumber_rat_le_of_connected`,
  `strongRomanDominationNumber_rat_le_of_connected`.
- **Repaired Theorem `\label{bound}`(4)**: `romanDominationNumber_le_bound_four_even`,
  `strongRomanDominationNumber_le_bound_four_even`, `romanDominationNumber_le_bound_four_odd`,
  `strongRomanDominationNumber_le_bound_four_odd`, `domination_bounds_four_rat`.

## Source correspondence

Anchored to `manuscript.tex`: `\label{3.3}` (lines 292–327),
`\label{3.5}` (lines 376–391), and repaired `\label{bound}`(4) (lines 179–183).

## Formalization Notes

See `Papers/arxiv_2604_06818/README.md` (`## Formalization Notes`) for the `n ≥ 3` hypothesis
required in `\label{bound}`(4).
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

/-! ### 1. Double-Star `1, 1` Isomorphism Helper -/

/-- The balanced double star `doubleStar 1 1` is isomorphic to `pathGraph 4`. -/
def doubleStarOneOneIsoPathGraphFour : doubleStar 1 1 ≃g pathGraph 4 :=
  (pathGraphTwoCoronaBotIsoDoubleStar 1).symm.trans pathGraphTwoCoronaBotFinOneIso

/-! ### 2. Inductive Tree Bounds and Equality-Step Decompositions -/

section TreeInduction

private def RomanDecompProp {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (k : ℕ) : Prop :=
  Nonempty (T ≃g pathGraph 4) ∨ ∃ r u : V, u ≠ r ∧
    ∀ [Fintype (hT.sector r u)] [Fintype ((hT.sector r u)ᶜ : Set V)],
      3 ≤ Fintype.card ((hT.sector r u)ᶜ : Set V) ∧
      Fintype.card ((hT.sector r u)ᶜ : Set V) < Fintype.card V ∧
      8 * (T.induce ((hT.sector r u)ᶜ : Set V)).romanKDominationNumber k =
        romanUpperNum k * Fintype.card ((hT.sector r u)ᶜ : Set V) ∧
      ∃ e : T.induce (hT.sector r u) ≃g pathGraph 4, e ⟨u, hT.self_mem_sector r u⟩ = 1

private def StrongRomanDecompProp {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (k : ℕ) : Prop :=
  (((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8) ∧ Nonempty (T ≃g pathGraph 4)) ∨
    ((k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) ∧ Nonempty (T ≃g pathGraph 5)) ∨
    ∃ r u : V, u ≠ r ∧
      ∀ [Fintype (hT.sector r u)] [Fintype ((hT.sector r u)ᶜ : Set V)],
        3 ≤ Fintype.card ((hT.sector r u)ᶜ : Set V) ∧
        Fintype.card ((hT.sector r u)ᶜ : Set V) < Fintype.card V ∧
        strongRomanDen k * (T.induce ((hT.sector r u)ᶜ : Set V)).strongRomanDominationNumber k =
          strongRomanNumer k * Fintype.card ((hT.sector r u)ᶜ : Set V) ∧
        ((((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8) ∧
            ∃ e : T.induce (hT.sector r u) ≃g pathGraph 4, e ⟨u, hT.self_mem_sector r u⟩ = 1) ∨
          ((k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) ∧
            ∃ e : T.induce (hT.sector r u) ≃g pathGraph 5, e ⟨u, hT.self_mem_sector r u⟩ = 2))

private theorem one_le_ncard_leafNeighbors_of_two_nonLeaf {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hnl : {v : V | T.IsNonLeaf v}.ncard = 2)
    {u₁ u₂ : V} (hu12 : u₁ ≠ u₂) (hu₁ : T.IsNonLeaf u₁) (hu₂ : T.IsNonLeaf u₂) :
    1 ≤ (T.leafNeighbors u₁).ncard := by
  classical
  have hsub : ({u₁, u₂} : Set V) ⊆ {v : V | T.IsNonLeaf v} := by
    rintro x (rfl | rfl) <;> assumption
  have hset : {v : V | T.IsNonLeaf v} = ({u₁, u₂} : Set V) :=
    (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hu12, hnl]) (Set.toFinite _)).symm
  obtain ⟨a, ha, b, hb, hab⟩ := hu₁
  obtain ⟨z, haz, hzu2⟩ : ∃ z, T.Adj u₁ z ∧ z ≠ u₂ :=
    if h : a = u₂ then ⟨b, hb, fun h' ↦ hab (h.trans h'.symm)⟩ else ⟨a, ha, h⟩
  have hzu1 : z ≠ u₁ := fun h ↦ T.loopless.irrefl u₁ (h ▸ haz)
  have : Nontrivial V := ⟨⟨u₁, u₂, hu12⟩⟩
  have hz_leaf : T.IsLeaf z := by
    refine (isNonLeaf_iff_not_isLeaf hT.connected).not_left.mp fun hznl ↦ ?_
    rcases (show z ∈ ({u₁, u₂} : Set V) from hset ▸ hznl) with rfl | rfl
    · exact hzu1 rfl
    · exact hzu2 rfl
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, haz, hz_leaf⟩

private theorem card_sector_eq_three_of_deg_three {V : Type*} [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {r v₀ : V} (hv₀ : T.dist r v₀ = T.diam - 1)
    (h4 : 4 ≤ T.diam) (hdeg : T.degree v₀ = 3) [Fintype (hT.sector r v₀)] :
    Fintype.card (hT.sector r v₀) = 3 := by
  have h1d : 1 ≤ T.diam := by omega
  obtain ⟨hln, hdeg_eq⟩ :=
    leafNeighbors_eq_children_of_dist_eq hT (by omega : 2 ≤ T.dist r v₀) hv₀
  have hch_card : (hT.children r v₀).ncard = 2 := by rw [← hln]; omega
  have hsec : hT.sector r v₀ = insert v₀ (hT.children r v₀) := by
    rw [hT.sector_eq_insert_biUnion_children]
    congr 1; ext z
    simp only [Set.mem_iUnion, exists_prop, IsTree.mem_children_iff]
    refine ⟨fun ⟨c, hvc, hzc⟩ ↦ ?_, fun h ↦ ⟨z, h, hT.self_mem_sector r z⟩⟩
    have hcd : T.dist r c = T.diam := by
      have := (hT.isChild_iff_adj_and_dist_eq.mp hvc).2
      rw [this, hv₀, Nat.sub_add_cancel h1d]
    have hcs : hT.sector r c = {c} := by
      rw [hT.sector_eq_insert_biUnion_children, children_eq_empty_of_dist_eq_diam hT hcd]; simp
    rw [hcs, Set.mem_singleton_iff] at hzc; rwa [hzc]
  have hv₀_not : v₀ ∉ hT.children r v₀ := fun h ↦ by
    have := (hT.isChild_iff_adj_and_dist_eq.mp h).2; omega
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsec,
    Set.ncard_insert_of_notMem hv₀_not (Set.toFinite _), hch_card]

private theorem three_le_card_compl_sector_of_child {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u v₀ : V} (huv : hT.IsChild r u v₀) (hu2 : 2 ≤ T.dist r u)
    [Fintype ((hT.sector r v₀)ᶜ : Set V)] :
    3 ≤ Fintype.card ((hT.sector r v₀)ᶜ : Set V) := by
  classical
  let p := hT.uniquePath r u
  have hv₀_dist : T.dist r u + 1 = T.dist r v₀ := (hT.isChild_iff_adj_and_dist_eq.mp huv).2.symm
  have hsub : (p.support.toFinset : Set V) ⊆ ((hT.sector r v₀)ᶜ : Set V) := by
    intro z hz hanc
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
      (List.mem_toFinset.mp (Finset.mem_coe.mp hz))
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
    omega
  have hlen : p.support.toFinset.card = T.dist r u + 1 := by
    rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath r u).support_nodup,
      Walk.length_support, hT.uniquePath_length_eq_dist]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hlen, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hle
  omega

private theorem le_add_of_induce_compl {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [DecidablePred (· ∈ S)] (k : ℕ) :
    G.romanKDominationNumber k ≤
        (G.induce S).romanKDominationNumber k + (G.induce (Sᶜ : Set V)).romanKDominationNumber k ∧
      G.strongRomanDominationNumber k ≤
        (G.induce S).strongRomanDominationNumber k +
          (G.induce (Sᶜ : Set V)).strongRomanDominationNumber k := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨f₁, hf₁, hs₁⟩ := (G.induce S).exists_isRomanDomFunc_sum_eq k
    obtain ⟨f₂, hf₂, hs₂⟩ := (G.induce (Sᶜ : Set V)).exists_isRomanDomFunc_sum_eq k
    exact (romanKDominationNumber_le_of_isRomanDomFunc
      (isRomanDomFunc_of_induce_compl S hf₁ hf₂)).trans_eq
      ((sum_induce_compl_add S f₁ f₂).trans (by rw [hs₁, hs₂]))
  · obtain ⟨f₁, hf₁, hs₁⟩ := (G.induce S).exists_isStrongRomanDomFunc_sum_eq k
    obtain ⟨f₂, hf₂, hs₂⟩ := (G.induce (Sᶜ : Set V)).exists_isStrongRomanDomFunc_sum_eq k
    exact (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      (isStrongRomanDomFunc_of_induce_compl S hf₁ hf₂)).trans_eq
      ((sum_induce_compl_add S f₁ f₂).trans (by rw [hs₁, hs₂]))

private theorem sector_deg_three_le {V : Type*} [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (hvw : hT.IsChild r v₀ w₀) (h4 : 4 ≤ T.diam)
    {k : ℕ} (hk : 1 ≤ k) [Fintype (hT.sector r v₀)] :
    (T.induce (hT.sector r v₀)).strongRomanDominationNumber k ≤ k := by
  classical
  have h1d : 1 ≤ T.diam := by omega
  have hv₀_dist : T.dist r v₀ = T.diam - 1 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hvw).2; omega
  obtain ⟨hln, _⟩ :=
    leafNeighbors_eq_children_of_dist_eq hT (by omega : 2 ≤ T.dist r v₀) hv₀_dist
  let f : hT.sector r v₀ → ℕ := fun x ↦ if x.1 = v₀ then k else 0
  have hf : (T.induce (hT.sector r v₀)).IsStrongRomanDomFunc k f :=
    isStrongRomanDomFunc_of_single_dom (fun x ↦ by dsimp [f]; split_ifs <;> omega) fun x ↦ by
      by_cases hxv : x.1 = v₀
      · left; simp [f, hxv]; omega
      · right; refine ⟨⟨v₀, hT.self_mem_sector r v₀⟩, ?_, by simp [f]; omega, by simp [f]⟩
        change T.Adj x.1 v₀
        obtain ⟨c, ⟨hvc, hxc⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := v₀) (v := x.1)).mp ⟨x.2, hxv⟩
        have hcd : T.dist r c = T.diam := by
          have := (hT.isChild_iff_adj_and_dist_eq.mp hvc).2
          rw [this, hv₀_dist, Nat.sub_add_cancel h1d]
        have hcs : hT.sector r c = {c} := by
          rw [hT.sector_eq_insert_biUnion_children, children_eq_empty_of_dist_eq_diam hT hcd]
          simp
        rw [hcs, Set.mem_singleton_iff] at hxc
        rw [hxc]; exact hvc.adj.symm
  refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
  rw [Finset.sum_eq_single ⟨v₀, hT.self_mem_sector r v₀⟩]
  · simp [f]
  · intro y _ hy; simp [f, Subtype.ext_iff.not.mp hy]
  · simp

private theorem strongRomanDen_mul_eq_numer_mul_five {k : ℕ}
    (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) {a b : ℕ}
    (ha : a = if k = 8 then 15 else 2 * k) (hb : b = 5) :
    strongRomanDen k * a = strongRomanNumer k * b := by
  rw [ha, hb]
  rcases hk with rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := strongRomanNumer_two_four_six (Or.inl rfl); rw [h1, h2]; simp
  · obtain ⟨h1, h2⟩ := strongRomanNumer_two_four_six (Or.inr (Or.inl rfl)); rw [h1, h2]; simp
  · obtain ⟨h1, h2⟩ := strongRomanNumer_two_four_six (Or.inr (Or.inr rfl)); rw [h1, h2]; simp
  · obtain ⟨h1, h2⟩ := strongRomanNumer_not_two_four_six (k := 8) (by decide)
    rw [h1, h2, romanUpperNum_of_even (by decide)]; decide

private theorem tree_bound_and_decomp.{u} :
    ∀ (n : ℕ) (W : Type u) [Fintype W] (T : SimpleGraph W) (hT : T.IsTree),
      Fintype.card W = n → 3 ≤ n → ∀ {k : ℕ}, 2 ≤ k →
        (8 * T.romanKDominationNumber k ≤ romanUpperNum k * Fintype.card W ∧
          (8 * T.romanKDominationNumber k = romanUpperNum k * Fintype.card W →
            RomanDecompProp hT k)) ∧
        (strongRomanDen k * T.strongRomanDominationNumber k ≤
            strongRomanNumer k * Fintype.card W ∧
          (strongRomanDen k * T.strongRomanDominationNumber k =
              strongRomanNumer k * Fintype.card W →
            StrongRomanDecompProp hT k)) := by
  intro n
  refine Nat.strong_induction_on n fun n ih W _ T hT hn h3n k hk ↦ ?_
  classical
  have hnl_pos : 1 ≤ {v : W | T.IsNonLeaf v}.ncard := by
    have hcard_nat : 3 ≤ Nat.card W := by rw [Nat.card_eq_fintype_card]; omega
    obtain ⟨v, hv⟩ := hT.connected.exists_isNonLeaf hcard_nat
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩
  by_cases hnl1 : {v : W | T.IsNonLeaf v}.ncard = 1
  · obtain ⟨c, _, _, _, ⟨e⟩⟩ := hT.eq_starGraph_of_ncard_isNonLeaf_eq_one hnl1
    have hcard_eq : Fintype.card W = (T.leafNeighbors c).ncard + 1 := by
      simpa [add_comm] using Fintype.card_congr e.toEquiv
    have hd2 : 2 ≤ (T.leafNeighbors c).ncard := by omega
    have hrom_lt := e.romanKDominationNumber_eq k ▸ Fintype.card_congr e.toEquiv ▸
      romanDominationNumber_starGraph_lt hd2 hk
    have hstr_lt := e.strongRomanDominationNumber_eq k ▸ Fintype.card_congr e.toEquiv ▸
      strongRomanDominationNumber_starGraph_lt hd2 hk
    exact ⟨⟨by omega, fun h ↦ by omega⟩, ⟨by omega, fun h ↦ by omega⟩⟩
  · by_cases hnl2 : {v : W | T.IsNonLeaf v}.ncard = 2
    · obtain ⟨u₁, u₂, hu12, hu₁, hu₂, _, ⟨e⟩⟩ :=
        hT.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two hnl2
      have hr1 := one_le_ncard_leafNeighbors_of_two_nonLeaf hT hnl2 hu12 hu₁ hu₂
      have hr2 := one_le_ncard_leafNeighbors_of_two_nonLeaf hT hnl2 hu12.symm hu₂ hu₁
      by_cases h11 : (T.leafNeighbors u₁).ncard = 1 ∧ (T.leafNeighbors u₂).ncard = 1
      · let e₄ : T ≃g pathGraph 4 :=
          (h11.1 ▸ h11.2 ▸ e).trans doubleStarOneOneIsoPathGraphFour
        have hcard4 : Fintype.card W = 4 := by simpa using Fintype.card_congr e₄.toEquiv
        have hrom_val : T.romanKDominationNumber k = (3 * k + 1) / 2 :=
          (e₄.romanKDominationNumber_eq k).trans (romanDominationNumber_pathGraph_four hk)
        have hstr_val : T.strongRomanDominationNumber k = (3 * k + 1) / 2 :=
          (e₄.strongRomanDominationNumber_eq k).trans
            (strongRomanDominationNumber_pathGraph_four hk)
        have h2 := two_mul_add_one_div_two_eq_romanUpperNum k
        refine ⟨⟨by rw [hcard4, hrom_val]; omega, fun _ ↦ Or.inl ⟨e₄⟩⟩, ?_⟩
        by_cases h246 : k = 2 ∨ k = 4 ∨ k = 6
        · obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six h246
          rw [hnum, hden, hcard4, hstr_val]
          have hlt : 5 * ((3 * k + 1) / 2) < 2 * k * 4 := by
            rcases h246 with rfl | rfl | rfl <;> omega
          exact ⟨by omega, fun h ↦ by omega⟩
        · push Not at h246
          obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six h246
          rw [hnum, hden, hcard4, hstr_val]
          refine ⟨by omega, fun _ ↦ Or.inl ⟨?_, ⟨e₄⟩⟩⟩
          rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
          · by_cases h8 : 2 * m = 8
            · exact Or.inr (Or.inr h8)
            · left; exact ⟨even_two_mul m, by omega⟩
          · right; left; exact ⟨odd_two_mul_add_one m, by omega⟩
      · have hrom_lt := e.romanKDominationNumber_eq k ▸ Fintype.card_congr e.toEquiv ▸
          romanDominationNumber_doubleStar_lt hr1 hr2 h11 hk
        have hstr_lt := e.strongRomanDominationNumber_eq k ▸ Fintype.card_congr e.toEquiv ▸
          strongRomanDominationNumber_doubleStar_lt hr1 hr2 h11 hk
        exact ⟨⟨by omega, fun h ↦ by omega⟩, ⟨by omega, fun h ↦ by omega⟩⟩
    · have hnl3 : 3 ≤ {v : W | T.IsNonLeaf v}.ncard := by omega
      have hdiam : 4 ≤ T.diam := four_le_diam_of_three_le_ncard_isNonLeaf hT hnl3
      obtain ⟨r, u, v₀, w₀, hr, huv, hvw, hur, hv₀r, _, hu2, hmax⟩ := exists_max_diam_end hT hdiam
      have hv₀_dist : T.dist r v₀ = T.diam - 1 := by
        have := (hT.isChild_iff_adj_and_dist_eq.mp hvw).2; omega
      obtain ⟨hln_v₀, hdeg_v₀⟩ := leafNeighbors_eq_children_of_dist_eq hT (by omega) hv₀_dist
      have hw₀_mem : w₀ ∈ T.leafNeighbors v₀ := hln_v₀ ▸ hvw
      have h5W : 5 ≤ Fintype.card W := by
        let p := hT.uniquePath r w₀
        have hlen : p.support.toFinset.card = T.diam + 1 := by
          rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath r w₀).support_nodup,
            Walk.length_support, hT.uniquePath_length_eq_dist, hr]
        have hle := Finset.card_le_card (Finset.subset_univ p.support.toFinset)
        rw [hlen, Finset.card_univ] at hle; omega
      have hdeg2 : 2 ≤ T.degree v₀ := by
        have : 1 ≤ (T.leafNeighbors v₀).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨w₀, hw₀_mem⟩
        omega
      by_cases hdeg4 : 4 ≤ T.degree v₀
      · have hw₀r : w₀ ≠ r := fun h ↦ by rw [h, SimpleGraph.dist_self] at hr; omega
        have hsec_w₀ : hT.sector r w₀ = {w₀} := by
          rw [hT.sector_eq_insert_biUnion_children, children_eq_empty_of_dist_eq_diam hT hr]; simp
        have hT' : (T.induce ({w₀} : Set W)ᶜ).IsTree :=
          hsec_w₀ ▸ isTree_induce_compl_sector hT r w₀ hw₀r
        have hcard' : Fintype.card (({w₀} : Set W)ᶜ : Set W) = Fintype.card W - 1 := by
          have hsum := Fintype.card_congr (Equiv.Set.sumCompl ({w₀} : Set W))
          simp only [Fintype.card_sum, Fintype.card_unique] at hsum; omega
        obtain ⟨⟨ih_r, _⟩, ⟨ih_s, _⟩⟩ :=
          ih (Fintype.card W - 1) (by omega) _ _ hT' hcard' (by omega) hk
        rw [romanDominationNumber_deleteLeaf_eq T k hw₀_mem (by omega), hcard'] at ih_r
        rw [strongRomanDominationNumber_deleteLeaf_eq T k hw₀_mem (by omega), hcard'] at ih_s
        have hlt_r : romanUpperNum k * (Fintype.card W - 1) < romanUpperNum k * Fintype.card W :=
          Nat.mul_lt_mul_of_pos_left (by omega) (romanUpperNum_pos (by omega : 1 ≤ k))
        have hlt_s : strongRomanNumer k * (Fintype.card W - 1) <
            strongRomanNumer k * Fintype.card W :=
          Nat.mul_lt_mul_of_pos_left (by omega) (strongRomanNumer_pos (by omega : 1 ≤ k))
        exact ⟨⟨by omega, fun h ↦ by omega⟩, ⟨by omega, fun h ↦ by omega⟩⟩
      · by_cases hdeg3 : T.degree v₀ = 3
        · let S := hT.sector r v₀
          have hT'' : (T.induce (Sᶜ : Set W)).IsTree := isTree_induce_compl_sector hT r v₀ hv₀r
          have hcardS : Fintype.card S = 3 :=
            card_sector_eq_three_of_deg_three hT hv₀_dist hdiam hdeg3
          have hsum_card : Fintype.card S + Fintype.card (Sᶜ : Set W) = Fintype.card W := by
            simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl S)
          have h3Sc : 3 ≤ Fintype.card (Sᶜ : Set W) :=
            three_le_card_compl_sector_of_child hT huv hu2
          obtain ⟨⟨ih_r, _⟩, ⟨ih_s, _⟩⟩ :=
            ih (Fintype.card (Sᶜ : Set W)) (by omega) _ _ hT'' rfl h3Sc hk
          obtain ⟨hle_r, hle_s⟩ := le_add_of_induce_compl T S k
          have hsec_le := sector_deg_three_le hT hr hvw hdiam (by omega : 1 ≤ k)
          have hsec_le_r : (T.induce S).romanKDominationNumber k ≤ k :=
            ((T.induce S).romanKDominationNumber_le_strongRomanDominationNumber k).trans hsec_le
          have hlt3_r := eight_mul_lt_romanUpperNum_mul_three hk
          have hlt3_s := strongRomanDen_mul_lt_numer_mul_three hk
          have hmul_r : 8 * T.romanKDominationNumber k < romanUpperNum k * Fintype.card W := by
            have h1 : 8 * T.romanKDominationNumber k ≤
                8 * (T.induce S).romanKDominationNumber k +
                  8 * (T.induce (Sᶜ : Set W)).romanKDominationNumber k := by omega
            have h2 : 8 * (T.induce S).romanKDominationNumber k ≤ 8 * k := by omega
            have h3 : romanUpperNum k * Fintype.card W =
                romanUpperNum k * 3 + romanUpperNum k * Fintype.card (Sᶜ : Set W) := by
              rw [← hsum_card, hcardS]; ring
            omega
          have hmul_s : strongRomanDen k * T.strongRomanDominationNumber k <
              strongRomanNumer k * Fintype.card W := by
            have h1 : strongRomanDen k * T.strongRomanDominationNumber k ≤
                strongRomanDen k * (T.induce S).strongRomanDominationNumber k +
                  strongRomanDen k *
                    (T.induce (Sᶜ : Set W)).strongRomanDominationNumber k :=
              (Nat.mul_le_mul_left _ hle_s).trans_eq (Nat.mul_add _ _ _)
            have h2 : strongRomanDen k * (T.induce S).strongRomanDominationNumber k ≤
                strongRomanDen k * k :=
              Nat.mul_le_mul_left _ hsec_le
            have h4 : strongRomanNumer k * Fintype.card W =
                strongRomanNumer k * 3 + strongRomanNumer k * Fintype.card (Sᶜ : Set W) := by
              rw [← hsum_card, hcardS]; ring
            omega
          exact ⟨⟨by omega, fun h ↦ by omega⟩, ⟨by omega, fun h ↦ by omega⟩⟩
        · have hdeg2_eq : T.degree v₀ = 2 := by omega
          by_cases hcompl : Fintype.card ((hT.sector r u)ᶜ : Set W) ≤ 2
          · have hrom_lt := roman_full_spider_bound hT hdiam hr huv hvw hmax hdeg2_eq hk hcompl
            refine ⟨⟨by omega, fun h ↦ by omega⟩, ?_⟩
            rcases strongRoman_full_spider_bound hT hdiam hr huv hvw hmax hdeg2_eq hk hcompl with
              hstr_lt | ⟨_, _, h2468, hval, ⟨e₅⟩⟩
            · exact ⟨by omega, fun h ↦ by omega⟩
            · have hcard5 : Fintype.card W = 5 := by
                rw [Fintype.card_congr e₅.toEquiv, Fintype.card_fin]
              have heq5 := strongRomanDen_mul_eq_numer_mul_five h2468 hval hcard5
              exact ⟨heq5.le, fun _ ↦ Or.inr (Or.inl ⟨h2468, ⟨e₅⟩⟩)⟩
          · have h3Sc : 3 ≤ Fintype.card ((hT.sector r u)ᶜ : Set W) := by omega
            have h1S : 1 ≤ Fintype.card (hT.sector r u) :=
              Fintype.card_pos_iff.mpr ⟨⟨u, hT.self_mem_sector r u⟩⟩
            have hsum_card : Fintype.card (hT.sector r u) +
                Fintype.card ((hT.sector r u)ᶜ : Set W) = Fintype.card W := by
              simpa [Fintype.card_sum] using
                Fintype.card_congr (Equiv.Set.sumCompl (hT.sector r u))
            have hT'' : (T.induce ((hT.sector r u)ᶜ : Set W)).IsTree :=
              isTree_induce_compl_sector hT r u hur
            obtain ⟨⟨ih_r_le, _⟩, ⟨ih_s_le, _⟩⟩ :=
              ih (Fintype.card ((hT.sector r u)ᶜ : Set W)) (by omega) _ _ hT'' rfl h3Sc hk
            obtain ⟨hle_r, hle_s⟩ := le_add_of_induce_compl T (hT.sector r u) k
            have h2 := two_mul_add_one_div_two_eq_romanUpperNum k
            have hmul_r_add : 8 * T.romanKDominationNumber k ≤
                8 * (T.induce (hT.sector r u)).romanKDominationNumber k +
                  8 * (T.induce ((hT.sector r u)ᶜ : Set W)).romanKDominationNumber k := by omega
            have hmul_s_add : strongRomanDen k * T.strongRomanDominationNumber k ≤
                strongRomanDen k * (T.induce (hT.sector r u)).strongRomanDominationNumber k +
                  strongRomanDen k *
                    (T.induce ((hT.sector r u)ᶜ : Set W)).strongRomanDominationNumber k :=
              (Nat.mul_le_mul_left _ hle_s).trans_eq (Nat.mul_add _ _ _)
            let instS0 : Fintype (hT.sector r u) := inferInstance
            let instSc0 : Fintype ((hT.sector r u)ᶜ : Set W) := inferInstance
            refine ⟨?_, ?_⟩
            · rcases roman_spider_sector_bound hT hdiam hr huv hvw hmax hdeg2_eq hk with
                hsec_lt | ⟨_, _, hsec_val, e₄, he₄⟩
              · have hdist_r : romanUpperNum k * Fintype.card W =
                    romanUpperNum k * Fintype.card (hT.sector r u) +
                    romanUpperNum k * Fintype.card ((hT.sector r u)ᶜ : Set W) := by
                  rw [← hsum_card]; ring
                exact ⟨by omega, fun h ↦ by omega⟩
              · have hcardS4 : Fintype.card (hT.sector r u) = 4 := by
                  rw [Fintype.card_congr e₄.toEquiv, Fintype.card_fin]
                have hdist_r4 : romanUpperNum k * Fintype.card W =
                    romanUpperNum k * 4 +
                    romanUpperNum k * Fintype.card ((hT.sector r u)ᶜ : Set W) := by
                  rw [← hsum_card, hcardS4]; ring
                have hsec_eq : 8 * (T.induce (hT.sector r u)).romanKDominationNumber k =
                    romanUpperNum k * 4 := by rw [hsec_val]; omega
                refine ⟨by omega, fun heq_r ↦ Or.inr ⟨r, u, hur, ?_⟩⟩
                intro inst1 inst2
                have hi1 : inst1 = instS0 := Subsingleton.elim _ _
                have hi2 : inst2 = instSc0 := Subsingleton.elim _ _
                subst hi1; subst hi2
                exact ⟨h3Sc, by omega, by omega, e₄, he₄⟩
            · rcases strongRoman_spider_sector_bound hT hdiam hr huv hvw hmax hdeg2_eq hk with
                hsec_lt | ⟨_, _, hk4, hsec_val, e₄, he₄⟩ | ⟨_, _, hk5, hsec_val, e₅, he₅⟩
              · have hdist_s : strongRomanNumer k * Fintype.card W =
                    strongRomanNumer k * Fintype.card (hT.sector r u) +
                    strongRomanNumer k * Fintype.card ((hT.sector r u)ᶜ : Set W) := by
                  rw [← hsum_card]; ring
                exact ⟨by omega, fun h ↦ by omega⟩
              · have hcardS4 : Fintype.card (hT.sector r u) = 4 := by
                  rw [Fintype.card_congr e₄.toEquiv, Fintype.card_fin]
                have hdist_s4 : strongRomanNumer k * Fintype.card W =
                    strongRomanNumer k * 4 +
                    strongRomanNumer k * Fintype.card ((hT.sector r u)ᶜ : Set W) := by
                  rw [← hsum_card, hcardS4]; ring
                have hne246 : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 := by
                  rcases hk4 with ⟨_, h⟩ | ⟨ho, _⟩ | rfl
                  · omega
                  · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd ho (by decide)
                  · decide
                obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six hne246
                have hsec_eq :
                    strongRomanDen k * (T.induce (hT.sector r u)).strongRomanDominationNumber k =
                      strongRomanNumer k * 4 := by rw [hsec_val, hnum, hden]; omega
                refine ⟨by omega, fun heq_s ↦ Or.inr (Or.inr ⟨r, u, hur, ?_⟩)⟩
                intro inst1 inst2
                have hi1 : inst1 = instS0 := Subsingleton.elim _ _
                have hi2 : inst2 = instSc0 := Subsingleton.elim _ _
                subst hi1; subst hi2
                exact ⟨h3Sc, by omega, by omega, Or.inl ⟨hk4, e₄, he₄⟩⟩
              · have hcardS5 : Fintype.card (hT.sector r u) = 5 := by
                  rw [Fintype.card_congr e₅.toEquiv, Fintype.card_fin]
                have hdist_s5 : strongRomanNumer k * Fintype.card W =
                    strongRomanNumer k * 5 +
                    strongRomanNumer k * Fintype.card ((hT.sector r u)ᶜ : Set W) := by
                  rw [← hsum_card, hcardS5]; ring
                have hsec_eq := strongRomanDen_mul_eq_numer_mul_five hk5 hsec_val hcardS5
                rw [hcardS5] at hsec_eq
                refine ⟨by omega, fun heq_s ↦ Or.inr (Or.inr ⟨r, u, hur, ?_⟩)⟩
                intro inst1 inst2
                have hi1 : inst1 = instS0 := Subsingleton.elim _ _
                have hi2 : inst2 = instSc0 := Subsingleton.elim _ _
                subst hi1; subst hi2
                exact ⟨h3Sc, by omega, by omega, Or.inr ⟨hk5, e₅, he₅⟩⟩

end TreeInduction

/-! ### 3. Main Exported Theorems (`\label{3.3}`, and `\label{bound}`(4)) -/

section ExportedTheorems

variable {V : Type*} [Fintype V]

/-- Single-step equality decomposition for Roman $k$-domination on extremal trees: any tree
achieving `8 * γ_k(T) = romanUpperNum k * n` is either `P_4` or splits off a `P_4` sector. -/
theorem romanDominationNumber_eq_tree_decomp {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (heq : 8 * T.romanKDominationNumber k = romanUpperNum k * Fintype.card V) :
    Nonempty (T ≃g pathGraph 4) ∨ ∃ r u : V, u ≠ r ∧
      ∀ [Fintype (hT.sector r u)] [Fintype ((hT.sector r u)ᶜ : Set V)],
        3 ≤ Fintype.card ((hT.sector r u)ᶜ : Set V) ∧
        Fintype.card ((hT.sector r u)ᶜ : Set V) < Fintype.card V ∧
        8 * (T.induce ((hT.sector r u)ᶜ : Set V)).romanKDominationNumber k =
          romanUpperNum k * Fintype.card ((hT.sector r u)ᶜ : Set V) ∧
        ∃ e : T.induce (hT.sector r u) ≃g pathGraph 4, e ⟨u, hT.self_mem_sector r u⟩ = 1 :=
  (tree_bound_and_decomp (Fintype.card V) V T hT rfl hcard hk).1.2 heq

/-- Single-step equality decomposition for strong Roman $k$-domination on extremal trees. -/
theorem strongRomanDominationNumber_eq_tree_decomp {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (heq : strongRomanDen k * T.strongRomanDominationNumber k =
      strongRomanNumer k * Fintype.card V) :
    (((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8) ∧ Nonempty (T ≃g pathGraph 4)) ∨
      ((k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) ∧ Nonempty (T ≃g pathGraph 5)) ∨
      ∃ r u : V, u ≠ r ∧
        ∀ [Fintype (hT.sector r u)] [Fintype ((hT.sector r u)ᶜ : Set V)],
          3 ≤ Fintype.card ((hT.sector r u)ᶜ : Set V) ∧
          Fintype.card ((hT.sector r u)ᶜ : Set V) < Fintype.card V ∧
          strongRomanDen k * (T.induce ((hT.sector r u)ᶜ : Set V)).strongRomanDominationNumber k =
            strongRomanNumer k * Fintype.card ((hT.sector r u)ᶜ : Set V) ∧
          ((((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8) ∧
              ∃ e : T.induce (hT.sector r u) ≃g pathGraph 4, e ⟨u, hT.self_mem_sector r u⟩ = 1) ∨
            ((k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) ∧
              ∃ e : T.induce (hT.sector r u) ≃g pathGraph 5,
                e ⟨u, hT.self_mem_sector r u⟩ = 2)) :=
  (tree_bound_and_decomp (Fintype.card V) V T hT rfl hcard hk).2.2 heq

/-- Theorem `\label{3.3}` (Roman): `8 * T.romanKDominationNumber k ≤ romanUpperNum k * n` for
every tree `T` of order `n ≥ 3` and every `k ≥ 2`. -/
theorem romanDominationNumber_le_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    8 * T.romanKDominationNumber k ≤ romanUpperNum k * Fintype.card V :=
  (tree_bound_and_decomp (Fintype.card V) V T hT rfl hcard hk).1.1

/-- Theorem `\label{3.3}` (strong Roman):
`strongRomanDen k * T.strongRomanDominationNumber k ≤ strongRomanNumer k * n` for every tree `T`
of order `n ≥ 3` and every `k ≥ 2`. -/
theorem strongRomanDominationNumber_le_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    strongRomanDen k * T.strongRomanDominationNumber k ≤ strongRomanNumer k * Fintype.card V :=
  (tree_bound_and_decomp (Fintype.card V) V T hT rfl hcard hk).2.1

/-- Rational form of Theorem `\label{3.3}` for Roman $k$-domination on trees. -/
theorem romanDominationNumber_rat_le_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    (T.romanKDominationNumber k : ℚ) ≤ romanUpperCoeff k * Fintype.card V :=
  mul_le_romanUpperCoeff_mul_iff.mpr (romanDominationNumber_le_of_isTree hT hcard hk)

/-- Rational form of Theorem `\label{3.3}` for strong Roman $k$-domination on trees. -/
theorem strongRomanDominationNumber_rat_le_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    (T.strongRomanDominationNumber k : ℚ) ≤ strongRomanUpperCoeff k * Fintype.card V :=
  mul_le_strongRomanUpperCoeff_mul_iff.mpr (strongRomanDominationNumber_le_of_isTree hT hcard hk)

/-- Corollary `\label{3.5}` (Roman): `8 * G.romanKDominationNumber k ≤ romanUpperNum k * n` for
every connected graph `G` of order `n ≥ 3` and every `k ≥ 2`. -/
theorem romanDominationNumber_le_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    8 * G.romanKDominationNumber k ≤ romanUpperNum k * Fintype.card V := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (Nat.mul_le_mul_left 8 (romanKDominationNumber_anti hTG k)).trans
    (romanDominationNumber_le_of_isTree hT hcard hk)

/-- Corollary `\label{3.5}` (strong Roman):
`strongRomanDen k * G.strongRomanDominationNumber k ≤ strongRomanNumer k * n` for every connected
graph `G` of order `n ≥ 3` and every `k ≥ 2`. -/
theorem strongRomanDominationNumber_le_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    strongRomanDen k * G.strongRomanDominationNumber k ≤ strongRomanNumer k * Fintype.card V := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (Nat.mul_le_mul_left (strongRomanDen k) (strongRomanDominationNumber_anti hTG k)).trans
    (strongRomanDominationNumber_le_of_isTree hT hcard hk)

/-- Rational form of Corollary `\label{3.5}` for Roman $k$-domination on connected graphs. -/
theorem romanDominationNumber_rat_le_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    (G.romanKDominationNumber k : ℚ) ≤ romanUpperCoeff k * Fintype.card V :=
  mul_le_romanUpperCoeff_mul_iff.mpr (romanDominationNumber_le_of_connected hG hcard hk)

/-- Rational form of Corollary `\label{3.5}` for strong Roman $k$-domination on connected
graphs. -/
theorem strongRomanDominationNumber_rat_le_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    (G.strongRomanDominationNumber k : ℚ) ≤ strongRomanUpperCoeff k * Fintype.card V :=
  mul_le_strongRomanUpperCoeff_mul_iff.mpr
    (strongRomanDominationNumber_le_of_connected hG hcard hk)

/-- Repaired Theorem `\label{bound}`(4) (even `k`, Roman): `8 * γ_k(G) ≤ 3 * k * n` for every
connected graph `G` of order `n ≥ 3`. -/
theorem romanDominationNumber_le_bound_four_even {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    8 * G.romanKDominationNumber k ≤ 3 * k * Fintype.card V := by
  have h := romanDominationNumber_le_of_connected hG hcard hk
  rwa [romanUpperNum_of_even he] at h

/-- Repaired Theorem `\label{bound}`(4) (even `k`, strong Roman): `5 * γ_k^s(G) ≤ 2 * k * n` for
every connected graph `G` of order `n ≥ 3`. -/
theorem strongRomanDominationNumber_le_bound_four_even {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    5 * G.strongRomanDominationNumber k ≤ 2 * k * Fintype.card V := by
  have h := strongRomanDominationNumber_le_of_connected hG hcard hk
  by_cases h246 : k = 2 ∨ k = 4 ∨ k = 6
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six h246
    rwa [hnum, hden] at h
  · push Not at h246
    obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six h246
    rw [hnum, hden, romanUpperNum_of_even he] at h
    nlinarith

/-- Repaired Theorem `\label{bound}`(4) (odd `k`, Roman): `8 * γ_k(G) ≤ (3 * k + 5) * n` for
every connected graph `G` of order `n ≥ 3`. -/
theorem romanDominationNumber_le_bound_four_odd {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) (ho : Odd k) :
    8 * G.romanKDominationNumber k ≤ (3 * k + 5) * Fintype.card V := by
  have h := romanDominationNumber_le_of_connected hG hcard hk
  rw [romanUpperNum_of_odd ho] at h
  have : (3 * k + 1) * Fintype.card V ≤ (3 * k + 5) * Fintype.card V :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Repaired Theorem `\label{bound}`(4) (odd `k`, strong Roman):
`5 * γ_k^s(G) ≤ 2 * (k + 1) * n` for every connected graph `G` of order `n ≥ 3`. -/
theorem strongRomanDominationNumber_le_bound_four_odd {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) (ho : Odd k) :
    5 * G.strongRomanDominationNumber k ≤ 2 * (k + 1) * Fintype.card V := by
  have h := strongRomanDominationNumber_le_of_connected hG hcard hk
  have h246 : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd ho (by decide)
  obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six h246
  rw [hnum, hden, romanUpperNum_of_odd ho] at h
  have : (3 * k + 1) * Fintype.card V ≤ (3 * k + 5) * Fintype.card V :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- Repaired Theorem `\label{bound}`(4) in rational form for any connected graph `G` of order
`n ≥ 3` and any `k ≥ 2`. -/
theorem domination_bounds_four_rat {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    (Even k →
      (G.romanKDominationNumber k : ℚ) ≤ 3 * (k : ℚ) * Fintype.card V / 8 ∧
      (G.strongRomanDominationNumber k : ℚ) ≤ 2 * (k : ℚ) * Fintype.card V / 5) ∧
    (Odd k →
      (G.romanKDominationNumber k : ℚ) ≤ (3 * (k : ℚ) + 5) * Fintype.card V / 8 ∧
      (G.strongRomanDominationNumber k : ℚ) ≤ 2 * ((k : ℚ) + 1) * Fintype.card V / 5) := by
  refine ⟨fun he ↦ ⟨?_, ?_⟩, fun ho ↦ ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (by norm_num), mul_comm _ 8]
    exact_mod_cast (romanDominationNumber_le_bound_four_even hG hcard hk he).trans_eq (by ring)
  · rw [le_div_iff₀ (by norm_num), mul_comm _ 5]
    exact_mod_cast
      (strongRomanDominationNumber_le_bound_four_even hG hcard hk he).trans_eq (by ring)
  · rw [le_div_iff₀ (by norm_num), mul_comm _ 8]
    exact_mod_cast (romanDominationNumber_le_bound_four_odd hG hcard hk ho).trans_eq (by ring)
  · rw [le_div_iff₀ (by norm_num), mul_comm _ 5]
    exact_mod_cast
      (strongRomanDominationNumber_le_bound_four_odd hG hcard hk ho).trans_eq (by ring)

end ExportedTheorems

end Papers.arxiv_2604_06818
