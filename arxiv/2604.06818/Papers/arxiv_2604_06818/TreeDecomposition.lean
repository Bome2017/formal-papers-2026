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

public import Papers.arxiv_2604_06818.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_06818.CycleFive
import Papers.arxiv_2604_06818.SmallGraphs

/-!
# Rooted Tree Sector Decomposition and Spider Bounds

Rooted-tree sector decomposition, disjoint-sum domination merging, longest-path end-vertex
maximality (`exists_max_diam_end`), spider-sector classification when the penultimate vertex on a
maximum-degree longest path has degree `2`, and sharp sector / full-spider domination bounds.

## Main declarations

- **Sector trees and domination merging**: `isTree_induce_compl_sector`, `isTree_induce_sector`,
  `sector_compl_adj_iff`, `isRomanDomFunc_of_induce_compl`,
  `isStrongRomanDomFunc_of_induce_compl`, `sum_induce_compl_add`.
- **Diameter and longest-path end-vertex choice**: `four_le_diam_of_three_le_ncard_isNonLeaf`,
  `exists_max_diam_end`, `children_eq_empty_of_dist_eq_diam`,
  `leafNeighbors_eq_children_of_dist_eq`, `degree_child_le_of_nonempty_children`.
- **Spider sector structure and bounds**: `healthyChildren`, `woundedChildren`,
  `card_sector_eq_of_degree_eq_two`, `compl_sector_eq_pair_of_card_le_two`,
  `iso_pathGraph_four_of_spider_sector`, `iso_pathGraph_five_of_spider_sector`,
  `iso_pathGraph_five_of_full_spider`, `strongRoman_spider_sector_bound`,
  `roman_spider_sector_bound`, `strongRoman_full_spider_bound`, `roman_full_spider_bound`.

## Source correspondence

Anchored to `manuscript.tex`:
- Diameter-4 reduction, maximal-path end-vertex choice, spider sector decomposition, and Cases III
  and IV of `\label{3.3}` (lines 312–327), plus structural `P_4`/`P_5` sector isomorphisms used in
  `\label{3.7}` (lines 500–760) and `\label{3.9}` (lines 766–773).
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

/-! ### 1. Induced Sector Trees and Disjoint-Sum Domination Merging -/

section SectorTrees

variable {V : Type*}

/-- Removing a non-root sector `hT.sector r x` (`x ≠ r`) from a tree leaves a tree. -/
theorem isTree_induce_compl_sector {T : SimpleGraph V} (hT : T.IsTree) (r x : V) (hxr : x ≠ r) :
    (T.induce ((hT.sector r x)ᶜ : Set V)).IsTree := by
  have hr : r ∈ ((hT.sector r x)ᶜ : Set V) := by
    simpa [IsTree.mem_sector_iff, hT.isAncestor_root_iff] using hxr
  have : Nonempty ((hT.sector r x)ᶜ : Set V) := ⟨⟨r, hr⟩⟩
  have hreach : ∀ a : ((hT.sector r x)ᶜ : Set V),
      (T.induce ((hT.sector r x)ᶜ : Set V)).Reachable ⟨r, hr⟩ a := fun a ↦ by
    have hmem : ∀ z ∈ (hT.uniquePath r a.1).support, z ∈ ((hT.sector r x)ᶜ : Set V) :=
      fun z hz hzx ↦ a.2 (hT.isAncestor_trans hzx hz)
    exact ⟨((hT.uniquePath r a.1).induce ((hT.sector r x)ᶜ : Set V) hmem).copy
      (Subtype.ext rfl) (Subtype.ext rfl)⟩
  refine ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩, hT.isAcyclic.induce _⟩

/-- Every rooted sector `T.induce (hT.sector r x)` in a tree is a tree. -/
theorem isTree_induce_sector {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    (T.induce (hT.sector r x)).IsTree := by
  have hx : x ∈ hT.sector r x := hT.self_mem_sector r x
  have : Nonempty (hT.sector r x) := ⟨⟨x, hx⟩⟩
  have hreach : ∀ a : hT.sector r x, (T.induce (hT.sector r x)).Reachable ⟨x, hx⟩ a := fun a ↦ by
    have hmem : ∀ z ∈ (hT.uniquePath x a.1).support, z ∈ hT.sector r x := fun z hz ↦ by
      have ha_supp : z ∈ (hT.uniquePath r a.1).support := by
        rw [← hT.uniquePath_append_of_mem_support a.2]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp a.2
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
      have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_supp
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact ⟨((hT.uniquePath x a.1).induce (hT.sector r x) hmem).copy
      (Subtype.ext rfl) (Subtype.ext rfl)⟩
  refine ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩, hT.isAcyclic.induce _⟩

/-- The unique edge crossing between a non-root sector `hT.sector r u` (`u ≠ r`) and its
complement joins `u` to `hT.treeParent r u`. -/
theorem sector_compl_adj_iff {T : SimpleGraph V} (hT : T.IsTree) {r u : V} (hur : u ≠ r)
    {a b : V} (ha : a ∈ hT.sector r u) (hb : b ∈ ((hT.sector r u)ᶜ : Set V)) :
    T.Adj a b ↔ a = u ∧ b = hT.treeParent r u := by
  constructor
  · intro hadj
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hab | hba
    · exact absurd (hT.isAncestor_trans ha hab.isAncestor) hb
    · have hpar : hT.treeParent r a = b := hT.isAncestor_treeParent_of_isChild hba
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hba.ne_root).mp ha with rfl | hanc
      · exact ⟨rfl, hpar.symm⟩
      · exact absurd (hpar ▸ hanc) hb
  · rintro ⟨rfl, rfl⟩; exact (hT.adj_treeParent hur).symm

private theorem sum_induce_le_neighborFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Set V) [Fintype A] [DecidableRel (G.induce A).Adj]
    (g : V → ℕ) (gA : A → ℕ) (hg : ∀ x : A, gA x = g x.1) {u : V} (hu : u ∈ A) :
    ∑ w ∈ (G.induce A).neighborFinset ⟨u, hu⟩, gA w ≤ ∑ v ∈ G.neighborFinset u, g v := by
  let emb : A ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  calc
    ∑ w ∈ (G.induce A).neighborFinset ⟨u, hu⟩, gA w
      = ∑ w ∈ (G.induce A).neighborFinset ⟨u, hu⟩, g (emb w) :=
        Finset.sum_congr rfl fun w _ ↦ hg w
    _ = ∑ v ∈ ((G.induce A).neighborFinset ⟨u, hu⟩).map emb, g v := (Finset.sum_map _ emb g).symm
    _ ≤ ∑ v ∈ G.neighborFinset u, g v := Finset.sum_le_sum_of_subset fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact (mem_neighborFinset G u w.1).mpr ((mem_neighborFinset (G.induce A) ⟨u, hu⟩ w).mp hw)

/-- Combining Roman $k$-dominating functions on `G.induce S` and `G.induce Sᶜ` yields a Roman
$k$-dominating function on `G`. -/
theorem isRomanDomFunc_of_induce_compl [Fintype V] {G : SimpleGraph V} {k : ℕ} (S : Set V)
    [DecidablePred (· ∈ S)] {f₁ : S → ℕ} {f₂ : (Sᶜ : Set V) → ℕ}
    (h₁ : (G.induce S).IsRomanDomFunc k f₁) (h₂ : (G.induce Sᶜ).IsRomanDomFunc k f₂) :
    G.IsRomanDomFunc k (fun v ↦ if hv : v ∈ S then f₁ ⟨v, hv⟩ else f₂ ⟨v, hv⟩) := by
  classical
  set f : V → ℕ := fun v ↦ if hv : v ∈ S then f₁ ⟨v, hv⟩ else f₂ ⟨v, hv⟩
  rw [isRomanDomFunc_iff]
  refine ⟨fun v ↦ by by_cases hv : v ∈ S <;> simp [f, hv, h₁.le, h₂.le], fun u hu ↦ ?_⟩
  by_cases huS : u ∈ S
  · have hfu : f u = f₁ ⟨u, huS⟩ := by simp [f, huS]
    have hd := (isRomanDomFunc_iff.mp h₁).2 ⟨u, huS⟩ (by omega)
    have hsub := sum_induce_le_neighborFinset G S f f₁ (fun x ↦ by simp [f, x.2]) huS
    omega
  · have hfu : f u = f₂ ⟨u, huS⟩ := by simp [f, huS]
    have hd := (isRomanDomFunc_iff.mp h₂).2 ⟨u, huS⟩ (by omega)
    have hsub := sum_induce_le_neighborFinset G (Sᶜ : Set V) f f₂
      (fun x ↦ by have h : x.1 ∉ S := x.2; simp [f, h]) huS
    omega

/-- Combining strong Roman $k$-dominating functions on `G.induce S` and `G.induce Sᶜ` yields a
strong Roman $k$-dominating function on `G`. -/
theorem isStrongRomanDomFunc_of_induce_compl [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : Set V) [DecidablePred (· ∈ S)] {f₁ : S → ℕ} {f₂ : (Sᶜ : Set V) → ℕ}
    (h₁ : (G.induce S).IsStrongRomanDomFunc k f₁)
    (h₂ : (G.induce Sᶜ).IsStrongRomanDomFunc k f₂) :
    G.IsStrongRomanDomFunc k (fun v ↦ if hv : v ∈ S then f₁ ⟨v, hv⟩ else f₂ ⟨v, hv⟩) := by
  classical
  set f : V → ℕ := fun v ↦ if hv : v ∈ S then f₁ ⟨v, hv⟩ else f₂ ⟨v, hv⟩
  rw [isStrongRomanDomFunc_iff]
  refine ⟨fun v ↦ by by_cases hv : v ∈ S <;> simp [f, hv, h₁.le, h₂.le], fun u hu ↦ ?_⟩
  let w : V → ℕ := fun v ↦ if k < 2 * f v then f v else 0
  by_cases huS : u ∈ S
  · have hfu : f u = f₁ ⟨u, huS⟩ := by simp [f, huS]
    have hd := (isStrongRomanDomFunc_iff.mp h₁).2 ⟨u, huS⟩ (by omega)
    have hsub := sum_induce_le_neighborFinset G S w (fun x ↦ if k < 2 * f₁ x then f₁ x else 0)
      (fun x ↦ by simp [w, f, x.2]) huS
    change k ≤ f u + ∑ v ∈ G.neighborFinset u, w v; omega
  · have hfu : f u = f₂ ⟨u, huS⟩ := by simp [f, huS]
    have hd := (isStrongRomanDomFunc_iff.mp h₂).2 ⟨u, huS⟩ (by omega)
    have hsub := sum_induce_le_neighborFinset G (Sᶜ : Set V) w
      (fun x ↦ if k < 2 * f₂ x then f₂ x else 0)
      (fun x ↦ by have h : x.1 ∉ S := x.2; simp [w, f, h]) huS
    change k ≤ f u + ∑ v ∈ G.neighborFinset u, w v; omega

/-- Splitting a finite sum over `V` along `S` and `Sᶜ`. -/
theorem sum_induce_compl_add [Fintype V] (S : Set V) [DecidablePred (· ∈ S)] (f₁ : S → ℕ)
    (f₂ : (Sᶜ : Set V) → ℕ) :
    (∑ v : V, if hv : v ∈ S then f₁ ⟨v, hv⟩ else f₂ ⟨v, hv⟩) =
      (∑ v : S, f₁ v) + ∑ v : (Sᶜ : Set V), f₂ v := by
  let g : S ⊕ (Sᶜ : Set V) → ℕ | .inl x => f₁ x | .inr y => f₂ y
  calc
    (∑ v : V, if hv : v ∈ S then f₁ ⟨v, hv⟩ else f₂ ⟨v, hv⟩) = ∑ x : S ⊕ (Sᶜ : Set V), g x := by
      refine (Fintype.sum_equiv (Equiv.Set.sumCompl S) _ _ fun x ↦ ?_).symm
      rcases x with x | y
      · simp [g, x.2]
      · have hnot : y.1 ∉ S := y.2; simp [g, hnot]
    _ = (∑ v : S, f₁ v) + ∑ v : (Sᶜ : Set V), f₂ v := Fintype.sum_sum_type g

end SectorTrees

/-! ### 2. Diameter and Longest-Path End-Vertex Choice -/

section DiameterAndEnds

variable {V : Type*}

/-- Every finite tree with at least three non-leaf vertices has diameter at least `4`. -/
theorem four_le_diam_of_three_le_ncard_isNonLeaf [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hnl : 3 ≤ {v : V | T.IsNonLeaf v}.ncard) : 4 ≤ T.diam := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v₀, hv₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (by omega : 0 < {v : V | T.IsNonLeaf v}.ncard)
  have h3V : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hv₀
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := hT.connected.nonempty
  let T_sp := T.induce T.leafSetᶜ
  have hsp : T_sp.IsTree := hT.isTree_induce_compl_leafSet h3V
  have hcompl : T.leafSetᶜ = {v : V | T.IsNonLeaf v} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.connected).symm
  have hnc_sp : 3 ≤ Fintype.card (T.leafSetᶜ : Set V) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcompl]; exact hnl
  have : Nontrivial (T.leafSetᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha_deg⟩ := hsp.exists_vert_degree_one_of_nontrivial
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at ha_deg
  obtain ⟨c, hac⟩ := ha_deg
  have ha_uniq : ∀ z, T_sp.Adj a z → z = c := fun z hz ↦ by
    simpa [hac] using (mem_neighborFinset T_sp a z).mpr hz
  have hb_nonempty : (Finset.univ \ {a, c} : Finset (T.leafSetᶜ : Set V)).Nonempty := by
    rw [← Finset.card_pos]
    have hdiff := Finset.card_sdiff_add_card_inter Finset.univ ({a, c} : Finset _)
    have hinter : (Finset.univ ∩ ({a, c} : Finset _)).card ≤ 2 := by
      simpa using Finset.card_le_two
    rw [Finset.card_univ] at hdiff; omega
  obtain ⟨b, hb⟩ := hb_nonempty
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hb
  obtain ⟨hba, hbc⟩ := hb
  let p_sp := hsp.uniquePath a b
  have hp_sp_path : p_sp.IsPath := hsp.uniquePath_isPath a b
  have hp_sp_nil : ¬ p_sp.Nil := Walk.not_nil_of_ne (Ne.symm hba)
  have hp_sp_snd : p_sp.snd = c := ha_uniq p_sp.snd (p_sp.adj_snd hp_sp_nil)
  have hp_sp_len : 2 ≤ p_sp.length := by
    by_contra hlt
    have hne0 : p_sp.length ≠ 0 := fun h0 ↦ (Ne.symm hba) (Walk.eq_of_length_eq_zero h0)
    have h1 : p_sp.length = 1 := by omega
    cases hq : p_sp with
    | nil => exact hp_sp_nil (hq ▸ Walk.Nil.nil)
    | cons _ tail =>
      rw [hq, Walk.length_cons] at h1
      have htail : tail.length = 0 := by omega
      have hb_eq : b = p_sp.snd := by
        rw [hq, Walk.snd_cons]; exact (Walk.eq_of_length_eq_zero htail).symm
      exact hbc (hb_eq.trans hp_sp_snd)
  let p : T.Walk a.1 b.1 := p_sp.map (Embedding.induce T.leafSetᶜ).toHom
  have hp_path : p.IsPath := hp_sp_path.map (f := (Embedding.induce T.leafSetᶜ).toHom)
    Subtype.val_injective
  have hp_snd : p.snd = c.1 := by
    change (p_sp.map (Embedding.induce T.leafSetᶜ).toHom).snd = c.1
    cases hq : p_sp with
    | nil => exact absurd (hq ▸ Walk.Nil.nil) hp_sp_nil
    | @cons _ nxt _ _ _ =>
      have hs : p_sp.snd = nxt := by rw [hq, Walk.snd_cons]
      rw [Walk.map_cons, Walk.snd_cons]
      exact congrArg Subtype.val (hs.symm.trans hp_sp_snd)
  have ha_nl : T.IsNonLeaf a.1 := (isNonLeaf_iff_not_isLeaf hT.connected).mpr a.2
  have hb_nl : T.IsNonLeaf b.1 := (isNonLeaf_iff_not_isLeaf hT.connected).mpr b.2
  obtain ⟨a', ha'_adj, ha'_ne⟩ : ∃ a', T.Adj a.1 a' ∧ a' ≠ c.1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := ha_nl
    exact if hxc : x = c.1 then ⟨y, hy, fun h ↦ hxy (hxc.trans h.symm)⟩ else ⟨x, hx, hxc⟩
  obtain ⟨b', hb'_adj, hb'_ne⟩ : ∃ b', T.Adj b.1 b' ∧ b' ≠ p.penultimate := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hb_nl
    exact if hxp : x = p.penultimate then ⟨y, hy, fun h ↦ hxy (hxp.trans h.symm)⟩
      else ⟨x, hx, hxp⟩
  have ha'_supp : a' ∉ p.support := fun hmem ↦
    ha'_ne (hT.isAcyclic.eq_snd_of_adj_start hp_path ha'_adj hmem |>.trans hp_snd)
  have hb'_supp : b' ∉ p.support := fun hmem ↦
    hb'_ne (hT.isAcyclic.eq_penultimate_of_adj_end hp_path hb'_adj hmem)
  have hp_len : p.length = p_sp.length := Walk.length_map _ _
  have ha'b' : a' ≠ b' := fun heq ↦ by
    subst heq
    have hp1 : (Walk.cons ha'_adj.symm p).IsPath := hp_path.cons ha'_supp
    have hp2 : (Walk.cons hb'_adj.symm .nil).IsPath := Walk.IsPath.of_adj hb'_adj.symm
    have heq_w := (hT.uniquePath_eq_of_isPath hp1).trans (hT.uniquePath_eq_of_isPath hp2).symm
    have hlen := congrArg Walk.length heq_w
    rw [Walk.length_cons, Walk.length_cons, Walk.length_nil, hp_len] at hlen; omega
  have hq_path : (Walk.cons ha'_adj.symm (p.concat hb'_adj)).IsPath := by
    refine (hp_path.concat hb'_supp hb'_adj).cons ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact ha'_supp h
    · exact ha'b' h
  have hdist : 4 ≤ T.dist a' b' := by
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hq_path,
      Walk.length_cons, Walk.length_concat, hp_len]; omega
  exact hdist.trans (T.dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected))

/-- When `4 ≤ T.diam`, there exists a diametral rooted path `(r, u, v₀, w₀)` with
`T.dist r w₀ = T.diam`, `u` the grandparent and `v₀` the parent of `w₀`, maximizing `T.degree v₀`
among all parents of diametral endpoints. -/
theorem exists_max_diam_end [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    (hdiam : 4 ≤ T.diam) :
    ∃ r u v₀ w₀ : V,
      T.dist r w₀ = T.diam ∧ hT.IsChild r u v₀ ∧ hT.IsChild r v₀ w₀ ∧
        u ≠ r ∧ v₀ ≠ r ∧ w₀ ≠ v₀ ∧ 2 ≤ T.dist r u ∧
        ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ T.dist p.1 p.2 = T.diam
  have hS : S.Nonempty := by
    have : Nonempty V := hT.connected.nonempty
    obtain ⟨r', w', hrw⟩ := T.exists_dist_eq_diam
    exact ⟨(r', w'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrw⟩⟩
  obtain ⟨⟨r, w₀⟩, hmem, hmax⟩ :=
    Finset.exists_max_image S (fun p ↦ T.degree (hT.treeParent p.1 p.2)) hS
  have hrw₀ : T.dist r w₀ = T.diam := (Finset.mem_filter.mp hmem).2
  have hw₀r : w₀ ≠ r := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at hrw₀; omega
  let v₀ := hT.treeParent r w₀
  have hvw : hT.IsChild r v₀ w₀ := hT.isChild_treeParent hw₀r
  have hv₀_dist : T.dist r v₀ + 1 = T.diam := by
    simpa [v₀, vertexLength_def, hrw₀] using hT.vertexLength_treeParent_add_one (o := r) hw₀r
  have hv₀r : v₀ ≠ r := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at hv₀_dist; omega
  let u := hT.treeParent r v₀
  have huv : hT.IsChild r u v₀ := hT.isChild_treeParent hv₀r
  have hu_dist : T.dist r u + 1 = T.dist r v₀ := hT.vertexLength_treeParent_add_one (o := r) hv₀r
  have h2u : 2 ≤ T.dist r u := by omega
  have hur : u ≠ r := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at h2u; omega
  exact ⟨r, u, v₀, w₀, hrw₀, huv, hvw, hur, hv₀r, hvw.ne.symm, h2u,
    fun r' w' hrw' ↦ hmax (r', w') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrw'⟩)⟩

/-- Every vertex at maximum distance `T.diam` from the root `r` has no children. -/
theorem children_eq_empty_of_dist_eq_diam [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r w : V} (hw : T.dist r w = T.diam) : hT.children r w = ∅ := by
  have : Nonempty V := ⟨r⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hdist := (hT.isChild_iff_adj_and_dist_eq.mp hz).2
  have hle := T.dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := r) (v := z)
  omega

/-- For any vertex `v` at distance `T.diam - 1` (`≥ 2`) from `r`, its leaf neighbors coincide with
its children, and `T.degree v = (T.leafNeighbors v).ncard + 1`. -/
theorem leafNeighbors_eq_children_of_dist_eq [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r v : V} (hrv2 : 2 ≤ T.dist r v) (hv : T.dist r v = T.diam - 1) :
    T.leafNeighbors v = hT.children r v ∧ T.degree v = (T.leafNeighbors v).ncard + 1 := by
  have hvr : v ≠ r := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at hrv2; omega
  have hset : T.leafNeighbors v = hT.children r v := by
    ext w
    simp only [mem_leafNeighbors_iff, IsTree.mem_children_iff]
    constructor
    · rintro ⟨hvw, hw_leaf⟩
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hvw with hchild | hpar
      · exact hchild
      · exfalso
        have hw_dist := (hT.isChild_iff_adj_and_dist_eq.mp hpar).2
        have hwr : w ≠ r := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at hw_dist; omega
        have hgp := hT.isChild_treeParent (o := r) hwr
        have hgp_dist := hgp.vertexLength_eq
        rw [vertexLength_def, vertexLength_def] at hgp_dist
        have hne_pv : hT.treeParent r w ≠ v := fun heq ↦ by rw [heq] at hgp_dist; omega
        exact hne_pv (hw_leaf.eq_of_adj hgp.adj.symm hpar.adj)
    · intro hchild
      refine ⟨hchild.adj, v, hchild.adj.symm, fun z hwz ↦ ?_⟩
      have hw_dist : T.dist r w = T.diam := by
        have := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2; omega
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hwz with hzc | hzp
      · exfalso; have := children_eq_empty_of_dist_eq_diam hT hw_dist
        exact Set.eq_empty_iff_forall_notMem.mp this z hzc
      · exact hzp.unique_parent hchild
  refine ⟨hset, ?_⟩
  rw [hset, ← ncard_neighborSet]
  let p := hT.treeParent r v
  have hp_child : hT.IsChild r p v := hT.isChild_treeParent hvr
  have hnb : T.neighborSet v = insert p (hT.children r v) := by
    ext x
    simp only [mem_neighborSet, Set.mem_insert_iff, IsTree.mem_children_iff]
    rw [hT.adj_iff_isChild_or_isChild (o := r), or_comm]
    have hxp : hT.IsChild r x v ↔ x = p := by
      dsimp only [p]; rw [← hT.treeParent_eq_iff hvr, eq_comm]
    rw [hxp]
  have hp_not : p ∉ hT.children r v := fun hp ↦ by
    have := hp_child.vertexLength_eq; have := hp.vertexLength_eq; omega
  rw [hnb, Set.ncard_insert_of_notMem hp_not (Set.toFinite _)]

/-- Under a degree-maximizing diametral choice `(r, u, v₀, w₀)`, every child `v` of `u` that has
children has `T.degree v ≤ T.degree v₀`, and all its children are leaves at distance `T.diam`. -/
theorem degree_child_le_of_nonempty_children [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam) (huv : hT.IsChild r u v₀)
    (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    {v : V} (hv : v ∈ hT.children r u) (hne : (hT.children r v).Nonempty) :
    T.degree v ≤ T.degree v₀ ∧
      ∀ w ∈ hT.children r v, T.dist r w = T.diam ∧ hT.children r w = ∅ ∧
        w ∈ T.leafNeighbors v := by
  have hv₀_dist : T.dist r v₀ = T.diam - 1 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hvw).2; omega
  have hu_dist : T.dist r u + 1 = T.dist r v₀ := (hT.isChild_iff_adj_and_dist_eq.mp huv).2.symm
  have hv_dist : T.dist r v = T.dist r u + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hv).2
  obtain ⟨w₁, hw₁⟩ := hne
  have hw₁_dist : T.dist r w₁ = T.diam := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hw₁).2; omega
  refine ⟨hT.isAncestor_treeParent_of_isChild hw₁ ▸ hmax r w₁ hw₁_dist, fun w hw ↦ ?_⟩
  have hw_dist : T.dist r w = T.diam := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hw).2; omega
  have hw_empty := children_eq_empty_of_dist_eq_diam hT hw_dist
  refine ⟨hw_dist, hw_empty, hw.adj, v, hw.adj.symm, fun z hwz ↦ ?_⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hwz with hzc | hzp
  · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hw_empty z hzc
  · exact hzp.unique_parent hw

end DiameterAndEnds

/-! ### 3. Spider Sector Structure (`T.degree v₀ = 2`) and Bounds -/

section SpiderSector

variable {V : Type*}

/-- Healthy children of `u` relative to `r`: children `v` with `(hT.children r v).Nonempty`. -/
noncomputable def healthyChildren [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ hT.IsChild r u v ∧ (hT.children r v).Nonempty

/-- Wounded children of `u` relative to `r`: children `v` with `hT.children r v = ∅`. -/
noncomputable def woundedChildren [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ hT.IsChild r u v ∧ hT.children r v = ∅

@[simp]
theorem mem_healthyChildren_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    v ∈ healthyChildren hT r u ↔ hT.IsChild r u v ∧ (hT.children r v).Nonempty := by
  classical simp [healthyChildren]

@[simp]
theorem mem_woundedChildren_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    v ∈ woundedChildren hT r u ↔ hT.IsChild r u v ∧ hT.children r v = ∅ := by
  classical simp [woundedChildren]

/-- `healthyChildren hT r u` and `woundedChildren hT r u` are disjoint. -/
theorem disjoint_healthyChildren_woundedChildren [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r u : V) : Disjoint (healthyChildren hT r u) (woundedChildren hT r u) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact ((mem_healthyChildren_iff hT).mp hv₁).2.ne_empty ((mem_woundedChildren_iff hT).mp hv₂).2

private noncomputable def healthyFoot {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : V := by
  classical
  exact if h : (hT.children r v).Nonempty then Classical.choose h else v

private theorem healthyFoot_mem_children {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : (hT.children r v).Nonempty) : healthyFoot hT r v ∈ hT.children r v := by
  classical simp only [healthyFoot, hv, ↓reduceDIte]; exact Classical.choose_spec hv

private theorem spider_sector_props [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) :
    v₀ ∈ healthyChildren hT r u ∧
      (∀ v, v ∈ hT.children r u ↔ v ∈ healthyChildren hT r u ∨ v ∈ woundedChildren hT r u) ∧
      (∀ v ∈ healthyChildren hT r u,
        let w := healthyFoot hT r v
        hT.children r v = {w} ∧ hT.children r w = ∅ ∧ hT.sector r v = {v, w} ∧ v ≠ w ∧
          T.Adj u v ∧ T.Adj v w ∧ T.neighborSet v = {u, w} ∧ T.neighborSet w = {v}) ∧
      (∀ v ∈ woundedChildren hT r u,
        hT.children r v = ∅ ∧ hT.sector r v = {v} ∧ T.Adj u v ∧ T.neighborSet v = {u}) := by
  have hv₀_dist : T.dist r v₀ = T.diam - 1 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hvw).2; omega
  have hu_dist : T.dist r u = T.diam - 2 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp huv).2; omega
  refine ⟨(mem_healthyChildren_iff hT).mpr ⟨huv, ⟨w₀, hvw⟩⟩, fun v ↦ ?_, fun v hv ↦ ?_,
    fun v hv ↦ ?_⟩
  · simp only [mem_healthyChildren_iff, mem_woundedChildren_iff, IsTree.mem_children_iff]
    rw [Set.nonempty_iff_ne_empty]; tauto
  · rw [mem_healthyChildren_iff] at hv
    have hv_dist : T.dist r v = T.diam - 1 := by
      have := (hT.isChild_iff_adj_and_dist_eq.mp hv.1).2; omega
    obtain ⟨hd_le, hchild_w⟩ :=
      degree_child_le_of_nonempty_children hT hr huv hvw hmax hv.1 hv.2
    obtain ⟨hln_eq, hdeg_eq⟩ :=
      leafNeighbors_eq_children_of_dist_eq hT (by omega : 2 ≤ T.dist r v) hv_dist
    have hncard1 : (hT.children r v).ncard = 1 := by
      have := (Set.ncard_pos (Set.toFinite _)).mpr hv.2; rw [hln_eq] at hdeg_eq; omega
    obtain ⟨w', hw'⟩ := Set.ncard_eq_one.mp hncard1
    have hw_mem := healthyFoot_mem_children hT hv.2
    have hcv : hT.children r v = {healthyFoot hT r v} := (hw' ▸ hw_mem) ▸ hw'
    have hw_empty := (hchild_w _ hw_mem).2.1
    have hsec_w : hT.sector r (healthyFoot hT r v) = {healthyFoot hT r v} := by
      rw [hT.sector_eq_insert_biUnion_children, hw_empty]; simp
    have hsec_v : hT.sector r v = {v, healthyFoot hT r v} := by
      rw [hT.sector_eq_insert_biUnion_children, hcv]; ext z; simp [hsec_w]
    have hvr : v ≠ r := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at hv_dist; omega
    have hnb_v : T.neighborSet v = {u, healthyFoot hT r v} := by
      ext x; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hT.adj_iff_isChild_or_isChild (o := r), or_comm]
      have h1 : hT.IsChild r x v ↔ x = u := by
        rw [← hT.treeParent_eq_iff hvr, hT.isAncestor_treeParent_of_isChild hv.1, eq_comm]
      have h2 : hT.IsChild r v x ↔ x = healthyFoot hT r v :=
        show x ∈ hT.children r v ↔ _ by rw [hcv, Set.mem_singleton_iff]
      rw [h1, h2]
    have hnb_w : T.neighborSet (healthyFoot hT r v) = {v} := by
      ext x; simp only [mem_neighborSet, Set.mem_singleton_iff]
      rw [hT.adj_iff_isChild_or_isChild (o := r)]
      refine ⟨fun h ↦ h.elim (fun hc ↦ by
        have hmem : x ∈ hT.children r (healthyFoot hT r v) := hc
        rw [hw_empty] at hmem; exact absurd hmem (Set.notMem_empty x))
        (fun hp ↦ hp.unique_parent hw_mem), fun h ↦ Or.inr (h ▸ hw_mem)⟩
    exact ⟨hcv, hw_empty, hsec_v, hw_mem.ne, hv.1.adj, hw_mem.adj, hnb_v, hnb_w⟩
  · rw [mem_woundedChildren_iff] at hv
    have hsec_v : hT.sector r v = {v} := by
      rw [hT.sector_eq_insert_biUnion_children, hv.2]; simp
    have hnb_v : T.neighborSet v = {u} := by
      ext x; simp only [mem_neighborSet, Set.mem_singleton_iff]
      rw [hT.adj_iff_isChild_or_isChild (o := r)]
      refine ⟨fun h ↦ h.elim (fun hc ↦ by
        have hmem : x ∈ hT.children r v := hc
        rw [hv.2] at hmem; exact absurd hmem (Set.notMem_empty x))
        (fun hp ↦ hp.unique_parent hv.1), fun h ↦ Or.inr (h ▸ hv.1)⟩
    exact ⟨hv.2, hsec_v, hv.1.adj, hnb_v⟩

/-- Cardinality split of the spider sector `hT.sector r u` when `T.degree v₀ = 2`. -/
theorem card_sector_eq_of_degree_eq_two [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) [Fintype (hT.sector r u)] :
    v₀ ∈ healthyChildren hT r u ∧ 1 ≤ (healthyChildren hT r u).card ∧
      Fintype.card (hT.sector r u) =
        1 + 2 * (healthyChildren hT r u).card + (woundedChildren hT r u).card := by
  classical
  obtain ⟨hv₀_mem, hpart, hhealthy, hwounded⟩ :=
    spider_sector_props hT hdiam hr huv hvw hmax hdeg
  let e1 : hT.sector r u ≃ Unit ⊕ {v : V // v ∈ hT.sector r u ∧ v ≠ u} :=
    { toFun := fun x ↦ if h : x.1 = u then .inl () else .inr ⟨x.1, x.2, h⟩
      invFun := fun | .inl () => ⟨u, hT.self_mem_sector r u⟩ | .inr y => ⟨y.1, y.2.1⟩
      left_inv := fun x ↦ by by_cases h : x.1 = u <;> simp [h, Subtype.ext_iff]
      right_inv := fun | .inl () => by simp | .inr y => by simp [y.2.2] }
  have hcard_sec : Fintype.card (hT.sector r u) =
      1 + ∑ c : hT.children r u, Fintype.card (hT.sector r c.1) := by
    rw [Fintype.card_congr (e1.trans (Equiv.sumCongr (Equiv.refl Unit)
      (hT.sigmaChildrenSectorEquiv r u).symm)), Fintype.card_sum, Fintype.card_unit,
      Fintype.card_sigma]
  let g : V → ℕ := fun c ↦ Fintype.card (hT.sector r c)
  have heq_f : healthyChildren hT r u ∪ woundedChildren hT r u = hT.childrenFinset r u := by
    ext c; simp only [Finset.mem_union, IsTree.mem_childrenFinset_iff]; exact (hpart c).symm
  have hsum1 : ∑ c : hT.children r u, Fintype.card (hT.sector r c.1) =
      ∑ c ∈ healthyChildren hT r u ∪ woundedChildren hT r u, g c := by
    rw [heq_f, ← Finset.sum_coe_sort (hT.childrenFinset r u) g]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
  rw [hsum1, Finset.sum_union (disjoint_healthyChildren_woundedChildren hT r u)] at hcard_sec
  have hsumH : ∑ c ∈ healthyChildren hT r u, g c = 2 * (healthyChildren hT r u).card := by
    rw [Finset.sum_congr rfl fun c hc ↦ ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨_, _, hsec, hne, _⟩ := hhealthy c hc
    dsimp only [g]; rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsec, Set.ncard_pair hne]
  have hsumW : ∑ c ∈ woundedChildren hT r u, g c = (woundedChildren hT r u).card := by
    rw [Finset.sum_congr rfl fun c hc ↦ ?_, Finset.sum_const, smul_eq_mul, mul_one]
    obtain ⟨_, hsec, _⟩ := hwounded c hc
    dsimp only [g]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsec, Set.ncard_singleton]
  exact ⟨hv₀_mem, Finset.card_pos.mpr ⟨v₀, hv₀_mem⟩, by omega⟩

/-- When `(hT.sector r u)ᶜ` has at most `2` vertices (and `2 ≤ T.dist r u`), it has exact
cardinality `2`, `T.dist r u = 2`, `(hT.sector r u)ᶜ = {r, hT.treeParent r u}`, and `r` / `p`
form an additional degree-2 leg attached to `u`. -/
theorem compl_sector_eq_pair_of_card_le_two [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u : V} (h2u : 2 ≤ T.dist r u) [Fintype ((hT.sector r u)ᶜ : Set V)]
    (hcompl : Fintype.card ((hT.sector r u)ᶜ : Set V) ≤ 2) :
    Fintype.card ((hT.sector r u)ᶜ : Set V) = 2 ∧ T.dist r u = 2 ∧
      (hT.sector r u)ᶜ = {r, hT.treeParent r u} ∧ r ≠ hT.treeParent r u ∧
      T.neighborSet r = {hT.treeParent r u} ∧ T.neighborSet (hT.treeParent r u) = {r, u} := by
  classical
  let p := hT.treeParent r u
  have hur : u ≠ r := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at h2u; omega
  have hpu : hT.IsChild r p u := hT.isChild_treeParent hur
  have hp_dist : T.dist r p + 1 = T.dist r u := hT.vertexLength_treeParent_add_one hur
  have hrp : r ≠ p := fun heq ↦ by
    dsimp only [p] at hp_dist heq
    rw [← heq, SimpleGraph.dist_self] at hp_dist; omega
  have hr_mem : r ∈ ((hT.sector r u)ᶜ : Set V) := by
    simpa [IsTree.mem_sector_iff, hT.isAncestor_root_iff] using hur
  have hp_mem : p ∈ ((hT.sector r u)ᶜ : Set V) := fun hmem ↦ by
    have := hT.vertexLength_le_of_isAncestor hmem
    rw [vertexLength_def, vertexLength_def] at this; omega
  have hsub : ({r, p} : Set V) ⊆ (hT.sector r u)ᶜ := by
    rintro z (rfl | rfl) <;> assumption
  have hnc_c : ((hT.sector r u)ᶜ : Set V).ncard = Fintype.card ((hT.sector r u)ᶜ : Set V) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hcard_eq : Fintype.card ((hT.sector r u)ᶜ : Set V) = 2 := by
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hrp, hnc_c] at this; omega
  have heq_set : (hT.sector r u)ᶜ = {r, p} := by
    refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair hrp, hnc_c, hcard_eq]
  have hrp_adj : T.Adj r p := by
    have h1 : T.dist r p = 1 := by
      by_contra hne
      let mid := (hT.uniquePath r p).snd
      have hmid_adj : T.Adj r mid := (hT.uniquePath r p).adj_snd (Walk.not_nil_of_ne hrp)
      have hmid_dist : T.dist r mid = 1 := dist_eq_one_iff_adj.mpr hmid_adj
      have hmid_c : mid ∈ ((hT.sector r u)ᶜ : Set V) := fun hm ↦
        hp_mem (hT.isAncestor_trans hm ((hT.uniquePath r p).getVert_mem_support 1))
      rcases (heq_set ▸ hmid_c : mid ∈ ({r, p} : Set V)) with hmr | hmp
      · rw [hmr, SimpleGraph.dist_self] at hmid_dist; omega
      · rw [hmp] at hmid_dist; omega
    exact dist_eq_one_iff_adj.mp h1
  have hdu2 : T.dist r u = 2 := by rw [dist_eq_one_iff_adj.mpr hrp_adj] at hp_dist; omega
  have hnb_r : T.neighborSet r = {p} := by
    ext z; simp only [mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hrz ↦ ?_, fun h ↦ h ▸ hrp_adj⟩
    by_cases hz : z ∈ hT.sector r u
    · exact absurd (sector_compl_adj_iff hT hur hz hr_mem |>.mp hrz.symm).2 hrp
    · exact (heq_set ▸ hz : z ∈ ({r, p} : Set V)).resolve_left (T.ne_of_adj hrz).symm
  have hnb_p : T.neighborSet p = {r, u} := by
    ext z; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hpz ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hrp_adj.symm) fun e ↦ e ▸ hpu.adj⟩
    by_cases hz : z ∈ hT.sector r u
    · exact Or.inr (sector_compl_adj_iff hT hur hz hp_mem |>.mp hpz.symm).1
    · exact Or.inl ((heq_set ▸ hz : z ∈ ({r, p} : Set V)).resolve_right (T.ne_of_adj hpz).symm)
  exact ⟨hcard_eq, hdu2, heq_set, hrp, hnb_r, hnb_p⟩

private theorem pathGraph_four_iso_of_chain {W : Type*} [Fintype W] {G : SimpleGraph W}
    (hcard : Fintype.card W = 4) {x₀ x₁ x₂ x₃ : W}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (ha01 : G.Adj x₀ x₁) (ha12 : G.Adj x₁ x₂) (ha23 : G.Adj x₂ x₃)
    (hn0 : G.neighborSet x₀ = {x₁}) (hn3 : G.neighborSet x₃ = {x₂}) :
    ∃ e : G ≃g pathGraph 4, e x₁ = 1 := by
  let toFun : Fin 4 → W | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃
  have hinj : Function.Injective toFun := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [toFun] at hij
    all_goals first
      | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
      | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23
      | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03
      | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23
  let eqv : Fin 4 ≃ W := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)
  have hnb0 : ∀ {y}, G.Adj x₀ y → y = x₁ := fun {y} h ↦ by
    have : y ∈ ({x₁} : Set W) := hn0 ▸ h; exact this
  have hnb3 : ∀ {y}, G.Adj x₃ y → y = x₂ := fun {y} h ↦ by
    have : y ∈ ({x₂} : Set W) := hn3 ▸ h; exact this
  let iso : pathGraph 4 ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp only [eqv, Equiv.ofBijective_apply, toFun]
        all_goals first
          | exact iff_of_true ha01 (by decide) | exact iff_of_true ha01.symm (by decide)
          | exact iff_of_true ha12 (by decide) | exact iff_of_true ha12.symm (by decide)
          | exact iff_of_true ha23 (by decide) | exact iff_of_true ha23.symm (by decide)
          | exact iff_of_false (fun h ↦ G.ne_of_adj h rfl) (by decide)
          | exact iff_of_false (fun h ↦ h12 (hnb0 h).symm) (by decide)
          | exact iff_of_false (fun h ↦ h13 (hnb0 h).symm) (by decide)
          | exact iff_of_false (fun h ↦ h12 (hnb0 h.symm).symm) (by decide)
          | exact iff_of_false (fun h ↦ h13 (hnb0 h.symm).symm) (by decide)
          | exact iff_of_false (fun h ↦ h12 (hnb3 h)) (by decide)
          | exact iff_of_false (fun h ↦ h12 (hnb3 h.symm)) (by decide) }
  exact ⟨iso.symm, eqv.symm_apply_eq.mpr rfl⟩

private theorem pathGraph_five_iso_of_chain {W : Type*} [Fintype W] {G : SimpleGraph W}
    (hcard : Fintype.card W = 5) {x₀ x₁ x₂ x₃ x₄ : W}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (ha01 : G.Adj x₀ x₁) (ha12 : G.Adj x₁ x₂) (ha23 : G.Adj x₂ x₃) (ha34 : G.Adj x₃ x₄)
    (hn0 : G.neighborSet x₀ = {x₁}) (hn1 : G.neighborSet x₁ = {x₀, x₂})
    (hn4 : G.neighborSet x₄ = {x₃}) :
    ∃ e : G ≃g pathGraph 5, e x₂ = 2 := by
  let toFun : Fin 5 → W | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄
  have hinj : Function.Injective toFun := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [toFun] at hij
    all_goals first
      | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
      | exact absurd hij h04 | exact absurd hij h12 | exact absurd hij h13
      | exact absurd hij h14 | exact absurd hij h23 | exact absurd hij h24
      | exact absurd hij h34 | exact absurd hij.symm h01 | exact absurd hij.symm h02
      | exact absurd hij.symm h03 | exact absurd hij.symm h04 | exact absurd hij.symm h12
      | exact absurd hij.symm h13 | exact absurd hij.symm h14 | exact absurd hij.symm h23
      | exact absurd hij.symm h24 | exact absurd hij.symm h34
  let eqv : Fin 5 ≃ W := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)
  have hnb0 : ∀ {y}, G.Adj x₀ y → y = x₁ := fun {y} h ↦ by
    have : y ∈ ({x₁} : Set W) := hn0 ▸ h; exact this
  have hnb1 : ∀ {y}, G.Adj x₁ y → y = x₀ ∨ y = x₂ := fun {y} h ↦ by
    have : y ∈ ({x₀, x₂} : Set W) := hn1 ▸ h; exact this
  have hnb4 : ∀ {y}, G.Adj x₄ y → y = x₃ := fun {y} h ↦ by
    have : y ∈ ({x₃} : Set W) := hn4 ▸ h; exact this
  let iso : pathGraph 5 ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp only [eqv, Equiv.ofBijective_apply, toFun]
        all_goals first
          | exact iff_of_true ha01 (by decide) | exact iff_of_true ha01.symm (by decide)
          | exact iff_of_true ha12 (by decide) | exact iff_of_true ha12.symm (by decide)
          | exact iff_of_true ha23 (by decide) | exact iff_of_true ha23.symm (by decide)
          | exact iff_of_true ha34 (by decide) | exact iff_of_true ha34.symm (by decide)
          | exact iff_of_false (fun h ↦ G.ne_of_adj h rfl) (by decide)
          | exact iff_of_false (fun h ↦ h12 (hnb0 h).symm) (by decide)
          | exact iff_of_false (fun h ↦ h13 (hnb0 h).symm) (by decide)
          | exact iff_of_false (fun h ↦ h14 (hnb0 h).symm) (by decide)
          | exact iff_of_false (fun h ↦ h12 (hnb0 h.symm).symm) (by decide)
          | exact iff_of_false (fun h ↦ h13 (hnb0 h.symm).symm) (by decide)
          | exact iff_of_false (fun h ↦ h14 (hnb0 h.symm).symm) (by decide)
          | exact iff_of_false (fun h ↦ (hnb1 h).elim h03.symm h23.symm) (by decide)
          | exact iff_of_false (fun h ↦ (hnb1 h).elim h04.symm h24.symm) (by decide)
          | exact iff_of_false (fun h ↦ (hnb1 h.symm).elim h03.symm h23.symm) (by decide)
          | exact iff_of_false (fun h ↦ (hnb1 h.symm).elim h04.symm h24.symm) (by decide)
          | exact iff_of_false (fun h ↦ h23 (hnb4 h)) (by decide)
          | exact iff_of_false (fun h ↦ h23 (hnb4 h.symm)) (by decide) }
  exact ⟨iso.symm, eqv.symm_apply_eq.mpr rfl⟩

private theorem neighborSet_induce_singleton {W : Type*} {G : SimpleGraph W}
    {S : Set W} {a b : W} (ha : a ∈ S) (hb : b ∈ S) (hnb : G.neighborSet a = {b}) :
    (G.induce S).neighborSet ⟨a, ha⟩ = {⟨b, hb⟩} := by
  ext ⟨z, _⟩
  simp only [mem_neighborSet, induce_adj, Set.mem_singleton_iff, Subtype.mk.injEq]
  exact show z ∈ G.neighborSet a ↔ z = b by rw [hnb, Set.mem_singleton_iff]

/-- Explicit isomorphism `T.induce (hT.sector r u) ≃g pathGraph 4` sending `⟨u, _⟩` to `1`
when the spider sector has `1` healthy child and `1` wounded child. -/
theorem iso_pathGraph_four_of_spider_sector [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2)
    (hH : (healthyChildren hT r u).card = 1) (hW : (woundedChildren hT r u).card = 1) :
    ∃ e : T.induce (hT.sector r u) ≃g pathGraph 4, e ⟨u, hT.self_mem_sector r u⟩ = 1 := by
  classical
  obtain ⟨hv₀_mem, _, hhealthy, hwounded⟩ := spider_sector_props hT hdiam hr huv hvw hmax hdeg
  obtain ⟨_, _, hcard_sec⟩ := card_sector_eq_of_degree_eq_two hT hdiam hr huv hvw hmax hdeg
  rw [hH, hW] at hcard_sec
  obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hW
  have hu₁_mem : u₁ ∈ woundedChildren hT r u := hu₁_eq ▸ Finset.mem_singleton_self u₁
  obtain ⟨_, _, huu₁, hnb_u₁⟩ := hwounded u₁ hu₁_mem
  obtain ⟨_, _, _, hv₀w₁_ne, huv₀, hv₀w₁, _, hnb_w₁⟩ := hhealthy v₀ hv₀_mem
  let w₁ := healthyFoot hT r v₀
  have hw₁_mem : hT.IsChild r v₀ w₁ :=
    healthyFoot_mem_children hT ((mem_healthyChildren_iff hT).mp hv₀_mem).2
  have hu₁_c : hT.IsChild r u u₁ := ((mem_woundedChildren_iff hT).mp hu₁_mem).1
  have hu_sec : u ∈ hT.sector r u := hT.self_mem_sector r u
  have hu₁_sec : u₁ ∈ hT.sector r u :=
    hT.isAncestor_trans hu₁_c.isAncestor (hT.self_mem_sector r u₁)
  have hv₀_sec : v₀ ∈ hT.sector r u :=
    hT.isAncestor_trans huv.isAncestor (hT.self_mem_sector r v₀)
  have hw₁_sec : w₁ ∈ hT.sector r u :=
    hT.isAncestor_trans huv.isAncestor (hT.isAncestor_trans hw₁_mem.isAncestor
      (hT.self_mem_sector r w₁))
  have hdisj : Disjoint (hT.sector r v₀) (hT.sector r u₁) :=
    hT.disjoint_sector_of_isChild_ne huv hu₁_c (fun heq ↦
      Finset.disjoint_left.mp (disjoint_healthyChildren_woundedChildren hT r u)
        hv₀_mem (heq ▸ hu₁_mem))
  exact pathGraph_four_iso_of_chain hcard_sec
    (fun h ↦ hu₁_c.ne.symm (Subtype.mk.inj h))
    (fun h ↦ Set.disjoint_left.mp hdisj
      (by have e : u₁ = v₀ := Subtype.mk.inj h; rw [e]; exact hT.self_mem_sector r v₀)
      (hT.self_mem_sector r u₁))
    (fun h ↦ Set.disjoint_left.mp hdisj
      (by have e : u₁ = w₁ := Subtype.mk.inj h; rw [e]; exact hw₁_mem.isAncestor)
      (hT.self_mem_sector r u₁))
    (fun h ↦ huv.ne (Subtype.mk.inj h))
    (fun h ↦ hT.notMem_sector_of_isChild huv
      (by have e : u = w₁ := Subtype.mk.inj h; rw [e]; exact hw₁_mem.isAncestor))
    (fun h ↦ hv₀w₁_ne (Subtype.mk.inj h))
    huu₁.symm huv₀ hv₀w₁
    (neighborSet_induce_singleton hu₁_sec hu_sec hnb_u₁)
    (neighborSet_induce_singleton hw₁_sec hv₀_sec hnb_w₁)

/-- Explicit isomorphism `T.induce (hT.sector r u) ≃g pathGraph 5` sending `⟨u, _⟩` to `2`
when the spider sector has `2` healthy children and `0` wounded children. -/
theorem iso_pathGraph_five_of_spider_sector [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2)
    (hH : (healthyChildren hT r u).card = 2) (hW : (woundedChildren hT r u).card = 0) :
    ∃ e : T.induce (hT.sector r u) ≃g pathGraph 5, e ⟨u, hT.self_mem_sector r u⟩ = 2 := by
  classical
  obtain ⟨_, _, hhealthy, _⟩ := spider_sector_props hT hdiam hr huv hvw hmax hdeg
  obtain ⟨_, _, hcard_sec⟩ := card_sector_eq_of_degree_eq_two hT hdiam hr huv hvw hmax hdeg
  rw [hH, hW] at hcard_sec
  obtain ⟨v₁, v₂, hv₁₂, hpair⟩ := Finset.card_eq_two.mp hH
  have hv₁_mem : v₁ ∈ healthyChildren hT r u := hpair ▸ Finset.mem_insert_self v₁ {v₂}
  have hv₂_mem : v₂ ∈ healthyChildren hT r u :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
  obtain ⟨_, _, _, hv₁w₁_ne, huv₁, hv₁w₁, hnb_v₁, hnb_w₁⟩ := hhealthy v₁ hv₁_mem
  obtain ⟨_, _, _, hv₂w₂_ne, huv₂, hv₂w₂, _, hnb_w₂⟩ := hhealthy v₂ hv₂_mem
  let w₁ := healthyFoot hT r v₁; let w₂ := healthyFoot hT r v₂
  have hc₁ : hT.IsChild r u v₁ := ((mem_healthyChildren_iff hT).mp hv₁_mem).1
  have hc₂ : hT.IsChild r u v₂ := ((mem_healthyChildren_iff hT).mp hv₂_mem).1
  have hw₁_mem : hT.IsChild r v₁ w₁ :=
    healthyFoot_mem_children hT ((mem_healthyChildren_iff hT).mp hv₁_mem).2
  have hw₂_mem : hT.IsChild r v₂ w₂ :=
    healthyFoot_mem_children hT ((mem_healthyChildren_iff hT).mp hv₂_mem).2
  have hdisj : Disjoint (hT.sector r v₁) (hT.sector r v₂) :=
    hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hv₁₂
  have hu_sec : u ∈ hT.sector r u := hT.self_mem_sector r u
  have hv₁_sec : v₁ ∈ hT.sector r u :=
    hT.isAncestor_trans hc₁.isAncestor (hT.self_mem_sector r v₁)
  have hv₂_sec : v₂ ∈ hT.sector r u :=
    hT.isAncestor_trans hc₂.isAncestor (hT.self_mem_sector r v₂)
  have hw₁_sec : w₁ ∈ hT.sector r u :=
    hT.isAncestor_trans hc₁.isAncestor (hT.isAncestor_trans hw₁_mem.isAncestor
      (hT.self_mem_sector r w₁))
  have hw₂_sec : w₂ ∈ hT.sector r u :=
    hT.isAncestor_trans hc₂.isAncestor (hT.isAncestor_trans hw₂_mem.isAncestor
      (hT.self_mem_sector r w₂))
  have hn1 : (T.induce (hT.sector r u)).neighborSet ⟨v₁, hv₁_sec⟩ =
      {⟨w₁, hw₁_sec⟩, ⟨u, hu_sec⟩} := by
    ext ⟨z, _⟩
    simp only [mem_neighborSet, induce_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.mk.injEq]
    exact show z ∈ T.neighborSet v₁ ↔ z = w₁ ∨ z = u by
      rw [hnb_v₁, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
  exact pathGraph_five_iso_of_chain hcard_sec
    (fun h ↦ hv₁w₁_ne.symm (Subtype.mk.inj h))
    (fun h ↦ hT.notMem_sector_of_isChild hc₁
      (by have e : w₁ = u := Subtype.mk.inj h; rw [← e]; exact hw₁_mem.isAncestor))
    (fun h ↦ Set.disjoint_left.mp hdisj hw₁_mem.isAncestor
      (by have e : w₁ = v₂ := Subtype.mk.inj h; rw [e]; exact hT.self_mem_sector r v₂))
    (fun h ↦ Set.disjoint_left.mp hdisj hw₁_mem.isAncestor
      (by have e : w₁ = w₂ := Subtype.mk.inj h; rw [e]; exact hw₂_mem.isAncestor))
    (fun h ↦ hc₁.ne.symm (Subtype.mk.inj h))
    (fun h ↦ hv₁₂ (Subtype.mk.inj h))
    (fun h ↦ Set.disjoint_left.mp hdisj (hT.self_mem_sector r v₁)
      (by have e : v₁ = w₂ := Subtype.mk.inj h; rw [e]; exact hw₂_mem.isAncestor))
    (fun h ↦ hc₂.ne (Subtype.mk.inj h))
    (fun h ↦ hT.notMem_sector_of_isChild hc₂
      (by have e : u = w₂ := Subtype.mk.inj h; rw [e]; exact hw₂_mem.isAncestor))
    (fun h ↦ hv₂w₂_ne (Subtype.mk.inj h))
    hv₁w₁.symm huv₁.symm huv₂ hv₂w₂
    (neighborSet_induce_singleton hw₁_sec hv₁_sec hnb_w₁)
    hn1
    (neighborSet_induce_singleton hw₂_sec hv₂_sec hnb_w₂)

/-- Explicit isomorphism `T ≃g pathGraph 5` when the spider has
`Fintype.card (hT.sector r u)ᶜ ≤ 2`, `1` healthy child, and `0` wounded children. -/
theorem iso_pathGraph_five_of_full_spider [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) [Fintype ((hT.sector r u)ᶜ : Set V)]
    (hcompl : Fintype.card ((hT.sector r u)ᶜ : Set V) ≤ 2)
    (hH : (healthyChildren hT r u).card = 1) (hW : (woundedChildren hT r u).card = 0) :
    Nonempty (T ≃g pathGraph 5) := by
  classical
  have hu_dist : T.dist r u = T.diam - 2 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp huv).2
    have := (hT.isChild_iff_adj_and_dist_eq.mp hvw).2; omega
  obtain ⟨hcard_c, _, hset_c, hrp, hnb_r, hnb_p⟩ :=
    compl_sector_eq_pair_of_card_le_two hT (by omega : 2 ≤ T.dist r u) hcompl
  obtain ⟨hv₀_mem, _, hhealthy, _⟩ := spider_sector_props hT hdiam hr huv hvw hmax hdeg
  obtain ⟨_, _, hcard_sec⟩ := card_sector_eq_of_degree_eq_two hT hdiam hr huv hvw hmax hdeg
  rw [hH, hW] at hcard_sec
  obtain ⟨_, _, _, hv₀w₁_ne, huv₀, _, _, hnb_w₁⟩ := hhealthy v₀ hv₀_mem
  let p := hT.treeParent r u; let w₁ := healthyFoot hT r v₀
  have hw₁_mem : hT.IsChild r v₀ w₁ :=
    healthyFoot_mem_children hT ((mem_healthyChildren_iff hT).mp hv₀_mem).2
  have hcardV : Fintype.card V = 5 := by
    have hsum := @Fintype.card_sum (hT.sector r u) ((hT.sector r u)ᶜ : Set V) _ _
    rw [Fintype.card_congr (Equiv.Set.sumCompl (hT.sector r u)), hcard_sec, hcard_c] at hsum
    omega
  have hr_c : r ∈ ((hT.sector r u)ᶜ : Set V) := hset_c ▸ Or.inl rfl
  have hp_c : p ∈ ((hT.sector r u)ᶜ : Set V) := hset_c ▸ Or.inr rfl
  have hdisj_c : ∀ {x y : V}, x ∈ ((hT.sector r u)ᶜ : Set V) → y ∈ hT.sector r u → x ≠ y :=
    fun hx hy hxy ↦ hx (hxy ▸ hy)
  have hrp_adj : T.Adj r p := by change p ∈ T.neighborSet r; rw [hnb_r, Set.mem_singleton_iff]
  have hpu_adj : T.Adj p u := by
    change u ∈ T.neighborSet p; rw [hnb_p]; exact Or.inr rfl
  obtain ⟨e, _⟩ := pathGraph_five_iso_of_chain hcardV hrp
    (hdisj_c hr_c (hT.self_mem_sector r u)) (hdisj_c hr_c huv.isAncestor)
    (hdisj_c hr_c (hT.isAncestor_trans huv.isAncestor hw₁_mem.isAncestor))
    (hdisj_c hp_c (hT.self_mem_sector r u)) (hdisj_c hp_c huv.isAncestor)
    (hdisj_c hp_c (hT.isAncestor_trans huv.isAncestor hw₁_mem.isAncestor))
    huv.ne (fun h ↦ hT.notMem_sector_of_isChild huv (h ▸ hw₁_mem.isAncestor)) hv₀w₁_ne
    hrp_adj hpu_adj huv₀ hw₁_mem.adj hnb_r hnb_p hnb_w₁
  exact ⟨e⟩

private theorem sum_ite_hub_feet {W : Type*} [Fintype W] [DecidableEq W]
    (u : W) (feet : Finset W) (hu : u ∉ feet) (a b : ℕ) :
    ∑ x : W, (if x = u then a else if x ∈ feet then b else 0) = a + feet.card * b := by
  have hsplit : ∀ x : W, (if x = u then a else if x ∈ feet then b else 0) =
      (if x = u then a else 0) + if x ∈ feet then b else 0 := fun x ↦ by
    by_cases h1 : x = u
    · subst h1; simp [hu]
    · by_cases h2 : x ∈ feet <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', Finset.sum_ite_mem]

private theorem dom_upper_of_hub_cover {W : Type*} [Fintype W] {G : SimpleGraph W}
    (k : ℕ) (hk : 2 ≤ k) (u : W) (feet : Finset W) (hu_not : u ∉ feet)
    (hcov1 : ∀ x : W, x ≠ u → x ∉ feet → G.Adj x u) :
    G.strongRomanDominationNumber k ≤ k + feet.card * ((k + 1) / 2) ∧
      G.romanKDominationNumber k ≤ k + feet.card * ((k + 1) / 2) := by
  classical
  let f₁ : W → ℕ := fun x ↦ if x = u then k else if x ∈ feet then (k + 1) / 2 else 0
  have hf₁ : G.IsStrongRomanDomFunc k f₁ :=
    isStrongRomanDomFunc_of_single_dom (fun x ↦ by dsimp [f₁]; split_ifs <;> omega) fun x ↦ by
      by_cases hxu : x = u
      · left; simp [f₁, hxu]; omega
      · by_cases hxf : x ∈ feet
        · left; simp [f₁, hxu, hxf]; omega
        · right; exact ⟨u, hcov1 x hxu hxf, by simp [f₁]; omega, by simp [f₁]⟩
  have h1s := (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf₁).trans_eq
    (sum_ite_hub_feet u feet hu_not k ((k + 1) / 2))
  exact ⟨h1s, (G.romanKDominationNumber_le_strongRomanDominationNumber k).trans h1s⟩

private theorem dom_upper_of_double_cover {W : Type*} [Fintype W] {G : SimpleGraph W}
    (k : ℕ) (u : W) (feet : Finset W) (hu_not : u ∉ feet)
    (hcov1 : ∀ x : W, x ≠ u → x ∉ feet → G.Adj x u)
    (hcov2 : ∀ x : W, x ≠ u → x ∉ feet → ∃ y ∈ feet, G.Adj x y) :
    (Odd k → G.strongRomanDominationNumber k ≤ (feet.card + 1) * ((k + 1) / 2)) ∧
      G.romanKDominationNumber k ≤ (feet.card + 1) * ((k + 1) / 2) := by
  classical
  let f₂ : W → ℕ := fun x ↦ if x = u then (k + 1) / 2 else if x ∈ feet then (k + 1) / 2 else 0
  have hsum2 : ∑ x : W, f₂ x = (feet.card + 1) * ((k + 1) / 2) := by
    rw [sum_ite_hub_feet u feet hu_not ((k + 1) / 2) ((k + 1) / 2)]; ring
  have hle : ∀ x : W, f₂ x ≤ k := fun x ↦ by dsimp [f₂]; split_ifs <;> omega
  have hpair : ∀ x : W, 2 * f₂ x < k →
      ∃ y ∈ feet, u ≠ y ∧ ({u, y} : Finset W) ⊆ G.neighborFinset x := fun x hx ↦ by
    have hxu : x ≠ u := fun h ↦ by simp [f₂, h] at hx; omega
    have hxf : x ∉ feet := fun h ↦ by simp [f₂, hxu, h] at hx; omega
    obtain ⟨y, hy, hxy⟩ := hcov2 x hxu hxf
    refine ⟨y, hy, fun h ↦ hu_not (h ▸ hy), fun z hz ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact (mem_neighborFinset _ _ _).mpr (hz.elim (· ▸ hcov1 x hxu hxf) (· ▸ hxy))
  have hf₂_r : G.IsRomanDomFunc k f₂ := by
    rw [isRomanDomFunc_iff]
    refine ⟨hle, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hyu, hsub⟩ := hpair x hx
    have hs := Finset.sum_le_sum_of_subset (f := f₂) hsub
    rw [Finset.sum_pair hyu] at hs
    have hfu : f₂ u = (k + 1) / 2 := by simp [f₂]
    have hfy : f₂ y = (k + 1) / 2 := by simp [f₂, (hyu.symm : y ≠ u), hy]
    omega
  refine ⟨fun hk_odd ↦ ?_, (romanKDominationNumber_le_of_isRomanDomFunc hf₂_r).trans_eq hsum2⟩
  have hk_lt : k < 2 * ((k + 1) / 2) := by rcases hk_odd with ⟨m, rfl⟩; omega
  have hf₂_s : G.IsStrongRomanDomFunc k f₂ := by
    rw [isStrongRomanDomFunc_iff]
    refine ⟨hle, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hyu, hsub⟩ := hpair x hx
    have hs := Finset.sum_le_sum_of_subset (f := fun z ↦ if k < 2 * f₂ z then f₂ z else 0) hsub
    rw [Finset.sum_pair hyu] at hs
    have hfu : f₂ u = (k + 1) / 2 := by simp [f₂]
    have hfy : f₂ y = (k + 1) / 2 := by simp [f₂, (hyu.symm : y ≠ u), hy]
    rw [hfu, hfy, ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)] at hs
    omega
  exact (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf₂_s).trans_eq hsum2

private theorem spider_sector_feet_props [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V}
    (hr : T.dist r w₀ = T.diam) (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) :
    let feet := (healthyChildren hT r u).image (healthyFoot hT r)
    feet.card = (healthyChildren hT r u).card ∧ (∀ z ∈ feet, z ∈ hT.sector r u) ∧ u ∉ feet ∧
      (∀ x ∈ hT.sector r u, x ≠ u → x ∉ feet → T.Adj x u) ∧
      ((woundedChildren hT r u).card = 0 →
        ∀ x ∈ hT.sector r u, x ≠ u → x ∉ feet → ∃ y ∈ feet, T.Adj x y) := by
  obtain ⟨_, hpart, hhealthy, hwounded⟩ := spider_sector_props hT hdiam hr huv hvw hmax hdeg
  intro feet
  have hfeet_inj : Set.InjOn (healthyFoot hT r) (healthyChildren hT r u) := fun x hx y hy hxy ↦ by
    have hnx := (hhealthy x hx).2.2.2.2.2.2.2
    have hy_adj : T.Adj (healthyFoot hT r x) y := hxy ▸ (hhealthy y hy).2.2.2.2.2.1.symm
    exact (hnx ▸ hy_adj : y ∈ ({x} : Set V)).symm
  have hfeet_sec : ∀ z ∈ feet, z ∈ hT.sector r u := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
    exact hT.isAncestor_trans ((mem_healthyChildren_iff hT).mp hv).1.isAncestor
      (hT.isAncestor_trans (healthyFoot_mem_children hT
        ((mem_healthyChildren_iff hT).mp hv).2).isAncestor (hT.self_mem_sector r _))
  have hu_not : u ∉ feet := fun hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨v, hv, hveq⟩
    have hmem := (healthyFoot_mem_children hT ((mem_healthyChildren_iff hT).mp hv).2).isAncestor
    exact hT.notMem_sector_of_isChild ((mem_healthyChildren_iff hT).mp hv).1 (hveq ▸ hmem)
  refine ⟨Finset.card_image_of_injOn hfeet_inj, hfeet_sec, hu_not, fun x hx hxu hxf ↦ ?_,
    fun hb0 x hx hxu hxf ↦ ?_⟩
  · obtain ⟨c, ⟨huc, hxc⟩, -⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := x)).mp ⟨hx, hxu⟩
    rcases (hpart c).mp huc with hcH | hcW
    · obtain ⟨_, _, hsec, _⟩ := hhealthy c hcH
      exact (hsec ▸ hxc : x ∈ ({c, healthyFoot hT r c} : Set V)).elim
        (fun h ↦ (h ▸ huc).adj.symm)
        fun h ↦ absurd (h ▸ Finset.mem_image_of_mem _ hcH) hxf
    · obtain ⟨_, hsec, _⟩ := hwounded c hcW
      exact ((hsec ▸ hxc : x ∈ ({c} : Set V)) ▸ huc).adj.symm
  · obtain ⟨c, ⟨huc, hxc⟩, -⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := x)).mp ⟨hx, hxu⟩
    rcases (hpart c).mp huc with hcH | hcW
    · obtain ⟨_, _, hsec, _, _, h2, _⟩ := hhealthy c hcH
      have hcx : c = x := (hsec ▸ hxc : x ∈ ({c, healthyFoot hT r c} : Set V)).elim
        (·.symm) fun h ↦ absurd (h ▸ Finset.mem_image_of_mem _ hcH) hxf
      exact ⟨healthyFoot hT r c, Finset.mem_image_of_mem _ hcH, hcx ▸ h2⟩
    · have : 0 < (woundedChildren hT r u).card := Finset.card_pos.mpr ⟨c, hcW⟩; omega

private theorem spider_sector_upper_le [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) {k : ℕ} (hk : 2 ≤ k) [Fintype (hT.sector r u)] :
    let T' := T.induce (hT.sector r u)
    let a' := (healthyChildren hT r u).card
    let b := (woundedChildren hT r u).card
    (T'.strongRomanDominationNumber k ≤ k + a' * ((k + 1) / 2) ∧
      (b = 0 → Odd k → T'.strongRomanDominationNumber k ≤ (a' + 1) * ((k + 1) / 2))) ∧
    (T'.romanKDominationNumber k ≤ k + a' * ((k + 1) / 2) ∧
      (b = 0 → T'.romanKDominationNumber k ≤ (a' + 1) * ((k + 1) / 2))) := by
  classical
  intro T' a' b
  obtain ⟨hfc, hfs, hu_not, hcov1_raw, hcov2_raw⟩ :=
    spider_sector_feet_props hT hdiam hr huv hvw hmax hdeg
  let feetV := (healthyChildren hT r u).image (healthyFoot hT r)
  let feet : Finset (hT.sector r u) := Finset.univ.filter fun x ↦ x.1 ∈ feetV
  have hfeet_card : feet.card = a' := by
    dsimp only [a']; rw [← hfc]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦
      ⟨⟨z, hfs z hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  have hu_not_f : ⟨u, hT.self_mem_sector r u⟩ ∉ feet := fun hu ↦
    hu_not (Finset.mem_filter.mp hu).2
  have hcov1 : ∀ x : hT.sector r u, x ≠ ⟨u, hT.self_mem_sector r u⟩ → x ∉ feet →
      T'.Adj x ⟨u, hT.self_mem_sector r u⟩ := fun x hxu hxf ↦
    hcov1_raw x.1 x.2 (fun h ↦ hxu (Subtype.ext h))
      (fun h ↦ hxf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have h1 := dom_upper_of_hub_cover k hk ⟨u, hT.self_mem_sector r u⟩ feet hu_not_f hcov1
  rw [hfeet_card] at h1
  by_cases hb0 : b = 0
  · have hcov2 : ∀ x : hT.sector r u, x ≠ ⟨u, hT.self_mem_sector r u⟩ → x ∉ feet →
        ∃ y ∈ feet, T'.Adj x y := fun x hxu hxf ↦ by
      obtain ⟨y, hy, hxy⟩ := hcov2_raw hb0 x.1 x.2 (fun h ↦ hxu (Subtype.ext h))
        (fun h ↦ hxf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      exact ⟨⟨y, hfs y hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hxy⟩
    have h2 := dom_upper_of_double_cover k ⟨u, hT.self_mem_sector r u⟩ feet hu_not_f hcov1 hcov2
    rw [hfeet_card] at h2
    exact ⟨⟨h1.1, fun _ ↦ h2.1⟩, ⟨h1.2, fun _ ↦ h2.2⟩⟩
  · exact ⟨⟨h1.1, fun h ↦ absurd h hb0⟩, ⟨h1.2, fun h ↦ absurd h hb0⟩⟩

private theorem full_spider_upper_le [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) {k : ℕ} (hk : 2 ≤ k) [Fintype ((hT.sector r u)ᶜ : Set V)]
    (hcompl : Fintype.card ((hT.sector r u)ᶜ : Set V) ≤ 2) :
    let a' := (healthyChildren hT r u).card
    let b := (woundedChildren hT r u).card
    (T.strongRomanDominationNumber k ≤ k + (a' + 1) * ((k + 1) / 2) ∧
      (b = 0 → Odd k → T.strongRomanDominationNumber k ≤ (a' + 2) * ((k + 1) / 2))) ∧
    (T.romanKDominationNumber k ≤ k + (a' + 1) * ((k + 1) / 2) ∧
      (b = 0 → T.romanKDominationNumber k ≤ (a' + 2) * ((k + 1) / 2))) := by
  classical
  intro a' b
  have hu_dist : T.dist r u = T.diam - 2 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp huv).2
    have := (hT.isChild_iff_adj_and_dist_eq.mp hvw).2; omega
  obtain ⟨_, _, hset_c, _, hnb_r, hnb_p⟩ :=
    compl_sector_eq_pair_of_card_le_two hT (by omega : 2 ≤ T.dist r u) hcompl
  obtain ⟨hfc, hfs, hu_not, hcov1_raw, hcov2_raw⟩ :=
    spider_sector_feet_props hT hdiam hr huv hvw hmax hdeg
  let p := hT.treeParent r u
  let feet := (healthyChildren hT r u).image (healthyFoot hT r)
  let feet' := insert r feet
  have hr_c : r ∈ ((hT.sector r u)ᶜ : Set V) := hset_c ▸ Or.inl rfl
  have hr_not : r ∉ feet := fun h ↦ hr_c (hfs r h)
  have hfeet'_card : feet'.card = a' + 1 := by
    rw [Finset.card_insert_of_notMem hr_not, hfc]
  have hur : u ≠ r := fun h ↦ hr_c (h ▸ hT.self_mem_sector r u)
  have hu_not' : u ∉ feet' := fun h ↦ (Finset.mem_insert.mp h).elim hur hu_not
  have hpu_adj : T.Adj p u := by change u ∈ T.neighborSet p; rw [hnb_p]; exact Or.inr rfl
  have hrp_adj : T.Adj r p := by change p ∈ T.neighborSet r; rw [hnb_r, Set.mem_singleton_iff]
  have hcov1 : ∀ x : V, x ≠ u → x ∉ feet' → T.Adj x u := fun x hxu hxf ↦ by
    by_cases hxsec : x ∈ hT.sector r u
    · exact hcov1_raw x hxsec hxu (fun h ↦ hxf (Finset.mem_insert_of_mem h))
    · have hxp : x = p := (hset_c ▸ hxsec : x ∈ ({r, p} : Set V)).resolve_left fun h ↦
        hxf (h ▸ Finset.mem_insert_self r feet)
      exact hxp ▸ hpu_adj
  have h1 := dom_upper_of_hub_cover k hk u feet' hu_not' hcov1
  rw [hfeet'_card] at h1
  by_cases hb0 : b = 0
  · have hcov2 : ∀ x : V, x ≠ u → x ∉ feet' → ∃ y ∈ feet', T.Adj x y := fun x hxu hxf ↦ by
      by_cases hxsec : x ∈ hT.sector r u
      · obtain ⟨y, hy, hxy⟩ :=
          hcov2_raw hb0 x hxsec hxu (fun h ↦ hxf (Finset.mem_insert_of_mem h))
        exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
      · have hxp : x = p := (hset_c ▸ hxsec : x ∈ ({r, p} : Set V)).resolve_left fun h ↦
          hxf (h ▸ Finset.mem_insert_self r feet)
        exact ⟨r, Finset.mem_insert_self r feet, hxp ▸ hrp_adj.symm⟩
    have h2 := dom_upper_of_double_cover k u feet' hu_not' hcov1 hcov2
    rw [hfeet'_card] at h2
    exact ⟨⟨h1.1, fun _ ↦ h2.1⟩, ⟨h1.2, fun _ ↦ h2.2⟩⟩
  · exact ⟨⟨h1.1, fun h ↦ absurd h hb0⟩, ⟨h1.2, fun h ↦ absurd h hb0⟩⟩

private theorem spider_num_lt_roman {A b k γ : ℕ} (hA : 1 ≤ A) (hk : 2 ≤ k)
    (hne1 : ¬ (A = 1 ∧ b ≤ 1)) (hne2 : ¬ (A = 2 ∧ b = 0))
    (h1 : γ ≤ k + A * ((k + 1) / 2))
    (h2 : b = 0 → Odd k → γ ≤ (A + 1) * ((k + 1) / 2)) :
    8 * γ < romanUpperNum k * (1 + 2 * A + b) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv] at h1; rw [romanUpperNum_of_even (even_two_mul m)]
    rcases (by omega : (A = 1 ∧ 2 ≤ b) ∨ (A = 2 ∧ 1 ≤ b) ∨ 3 ≤ A) with
      ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | hA3
    · have : 6 * m * 5 ≤ 6 * m * (1 + 2 * 1 + b) := Nat.mul_le_mul_left _ (by omega); nlinarith
    · have : 6 * m * 6 ≤ 6 * m * (1 + 2 * 2 + b) := Nat.mul_le_mul_left _ (by omega); nlinarith
    · have : 6 * m * (1 + 2 * A) ≤ 6 * m * (1 + 2 * A + b) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
  · have hm : 1 ≤ m := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv] at h1 h2; rw [romanUpperNum_of_odd (odd_two_mul_add_one m)]
    rcases (by omega : (A = 1 ∧ 2 ≤ b) ∨ (A = 2 ∧ 1 ≤ b) ∨ (3 ≤ A ∧ b = 0) ∨ (3 ≤ A ∧ 1 ≤ b))
      with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨hA3, rfl⟩ | ⟨hA3, hb⟩
    · have : (3 * (2 * m + 1) + 1) * 5 ≤ (3 * (2 * m + 1) + 1) * (1 + 2 * 1 + b) :=
        Nat.mul_le_mul_left _ (by omega); nlinarith
    · have : (3 * (2 * m + 1) + 1) * 6 ≤ (3 * (2 * m + 1) + 1) * (1 + 2 * 2 + b) :=
        Nat.mul_le_mul_left _ (by omega); nlinarith
    · have := h2 rfl (odd_two_mul_add_one m); nlinarith
    · have : (3 * (2 * m + 1) + 1) * (2 + 2 * A) ≤ (3 * (2 * m + 1) + 1) * (1 + 2 * A + b) :=
        Nat.mul_le_mul_left _ (by omega); nlinarith

private theorem spider_num_lt_strong {A b k γ : ℕ} (hA : 1 ≤ A) (hk : 2 ≤ k)
    (hne1 : ¬ (A = 1 ∧ b ≤ 1)) (hne2 : ¬ (A = 2 ∧ b = 0))
    (h1 : γ ≤ k + A * ((k + 1) / 2))
    (h2 : b = 0 → Odd k → γ ≤ (A + 1) * ((k + 1) / 2)) :
    strongRomanDen k * γ < strongRomanNumer k * (1 + 2 * A + b) := by
  by_cases h246 : k = 2 ∨ k = 4 ∨ k = 6
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six h246
    obtain ⟨m, rfl, hm⟩ : ∃ m, k = 2 * m ∧ 1 ≤ m := by
      rcases h246 with rfl | rfl | rfl <;> [exact ⟨1, rfl, by omega⟩;
        exact ⟨2, rfl, by omega⟩; exact ⟨3, rfl, by omega⟩]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv] at h1; rw [hnum, hden]
    rcases (by omega : (A = 1 ∧ 2 ≤ b) ∨ (A = 2 ∧ 1 ≤ b) ∨ 3 ≤ A) with
      ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | hA3
    · have : 4 * m * 5 ≤ 4 * m * (1 + 2 * 1 + b) := Nat.mul_le_mul_left _ (by omega); nlinarith
    · have : 4 * m * 6 ≤ 4 * m * (1 + 2 * 2 + b) := Nat.mul_le_mul_left _ (by omega); nlinarith
    · have : 4 * m * (1 + 2 * A) ≤ 4 * m * (1 + 2 * A + b) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
  · push Not at h246
    obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six h246
    rw [hnum, hden]; exact spider_num_lt_roman hA hk hne1 hne2 h1 h2

private theorem p3_sector_le [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) {k : ℕ} (hk : 2 ≤ k) [Fintype (hT.sector r u)]
    (hH : (healthyChildren hT r u).card = 1) (hW : (woundedChildren hT r u).card = 0) :
    (T.induce (hT.sector r u)).strongRomanDominationNumber k ≤ k := by
  classical
  obtain ⟨hv₀_mem, hpart, hhealthy, _⟩ := spider_sector_props hT hdiam hr huv hvw hmax hdeg
  obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hH
  have hv₀_eq : v₀ = v₁ := Finset.mem_singleton.mp (hv₁_eq ▸ hv₀_mem)
  subst hv₀_eq
  obtain ⟨_, _, hsec_v₀, _, huv₀, hv₀w₁, _⟩ := hhealthy v₀ hv₀_mem
  let f : hT.sector r u → ℕ := fun x ↦ if x.1 = v₀ then k else 0
  have hf : (T.induce (hT.sector r u)).IsStrongRomanDomFunc k f :=
    isStrongRomanDomFunc_of_single_dom (fun x ↦ by dsimp [f]; split_ifs <;> omega) fun x ↦ by
      by_cases hxv : x.1 = v₀
      · left; simp [f, hxv]; omega
      · right; refine ⟨⟨v₀, huv.isAncestor⟩, ?_, by simp [f]; omega, by simp [f]⟩
        change T.Adj x.1 v₀
        by_cases hxu : x.1 = u
        · rw [hxu]; exact huv₀
        · obtain ⟨c, ⟨huc, hxc⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := x.1)).mp ⟨x.2, hxu⟩
          rcases (hpart c).mp huc with hcH | hcW
          · have hcv : c = v₀ := Finset.mem_singleton.mp (hv₁_eq ▸ hcH)
            have hmem : x.1 ∈ ({v₀, healthyFoot hT r v₀} : Set V) := by
              rw [← hsec_v₀, ← hcv]; exact hxc
            have hxw : x.1 = healthyFoot hT r v₀ := hmem.resolve_left hxv
            rw [hxw]; exact hv₀w₁.symm
          · have : 0 < (woundedChildren hT r u).card := Finset.card_pos.mpr ⟨c, hcW⟩; omega
  refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
  rw [Finset.sum_eq_single ⟨v₀, huv.isAncestor⟩]
  · simp [f]
  · intro y _ hy; simp [f, Subtype.ext_iff.not.mp hy]
  · simp

private theorem pathGraph_five_strongRoman_2468 {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    (pathGraph 5).strongRomanDominationNumber k = if k = 8 then 15 else 2 * k := by
  rcases hk with rfl | rfl | rfl | rfl
  · exact (strongRomanDominationNumber_pathGraph_five_eq_two_mul (Or.inl rfl)).trans (by simp)
  · exact (strongRomanDominationNumber_pathGraph_five_eq_two_mul
      (Or.inr (Or.inl rfl))).trans (by simp)
  · exact (strongRomanDominationNumber_pathGraph_five_eq_two_mul
      (Or.inr (Or.inr rfl))).trans (by simp)
  · exact strongRomanDominationNumber_pathGraph_five_eight

private theorem even_ge10_or_odd_ge3 {k : ℕ} (hk : 2 ≤ k)
    (h : ¬ (k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8)) : (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left; exact ⟨even_two_mul m, by omega⟩
  · right; exact ⟨odd_two_mul_add_one m, by omega⟩

/-- Strong Roman spider-sector bound (`T' = T.induce (hT.sector r u)`): either strict inequality,
or `P_4` (`a' = 1, b = 1`), or `P_5` (`a' = 2, b = 0`, `k ∈ {2, 4, 6, 8}`). -/
theorem strongRoman_spider_sector_bound [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) {k : ℕ} (hk : 2 ≤ k) [Fintype (hT.sector r u)] :
    strongRomanDen k * (T.induce (hT.sector r u)).strongRomanDominationNumber k <
        strongRomanNumer k * Fintype.card (hT.sector r u) ∨
      ((healthyChildren hT r u).card = 1 ∧ (woundedChildren hT r u).card = 1 ∧
        ((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8) ∧
        (T.induce (hT.sector r u)).strongRomanDominationNumber k = (3 * k + 1) / 2 ∧
        ∃ e : T.induce (hT.sector r u) ≃g pathGraph 4, e ⟨u, hT.self_mem_sector r u⟩ = 1) ∨
      ((healthyChildren hT r u).card = 2 ∧ (woundedChildren hT r u).card = 0 ∧
        (k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) ∧
        (T.induce (hT.sector r u)).strongRomanDominationNumber k =
          (if k = 8 then 15 else 2 * k) ∧
        ∃ e : T.induce (hT.sector r u) ≃g pathGraph 5, e ⟨u, hT.self_mem_sector r u⟩ = 2) := by
  obtain ⟨_, h1a, hcard_sec⟩ := card_sector_eq_of_degree_eq_two hT hdiam hr huv hvw hmax hdeg
  set a' := (healthyChildren hT r u).card; set b := (woundedChildren hT r u).card
  by_cases ha1b0 : a' = 1 ∧ b = 0
  · left; rw [hcard_sec, ha1b0.1, ha1b0.2]
    have hle := Nat.mul_le_mul_left (strongRomanDen k)
      (p3_sector_le hT hdiam hr huv hvw hmax hdeg hk ha1b0.1 ha1b0.2)
    have hlt := strongRomanDen_mul_lt_numer_mul_three hk; omega
  · by_cases ha1b1 : a' = 1 ∧ b = 1
    · obtain ⟨e, heu⟩ :=
        iso_pathGraph_four_of_spider_sector hT hdiam hr huv hvw hmax hdeg ha1b1.1 ha1b1.2
      have hval :=
        (e.strongRomanDominationNumber_eq k).trans (strongRomanDominationNumber_pathGraph_four hk)
      by_cases h246 : k = 2 ∨ k = 4 ∨ k = 6
      · left; rw [hcard_sec, ha1b1.1, ha1b1.2, hval]
        obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six h246; rw [hnum, hden]
        rcases h246 with rfl | rfl | rfl <;> omega
      · right; left; refine ⟨ha1b1.1, ha1b1.2, ?_, hval, e, heu⟩
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · by_cases h8 : 2 * m = 8
          · exact Or.inr (Or.inr h8)
          · left; exact ⟨even_two_mul m, by omega⟩
        · right; left; exact ⟨odd_two_mul_add_one m, by omega⟩
    · by_cases ha2b0 : a' = 2 ∧ b = 0
      · obtain ⟨e, heu⟩ :=
          iso_pathGraph_five_of_spider_sector hT hdiam hr huv hvw hmax hdeg ha2b0.1 ha2b0.2
        by_cases h2468 : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8
        · right; right
          exact ⟨ha2b0.1, ha2b0.2, h2468,
            (e.strongRomanDominationNumber_eq k).trans (pathGraph_five_strongRoman_2468 h2468),
            e, heu⟩
        · left
          rw [hcard_sec, ha2b0.1, ha2b0.2, e.strongRomanDominationNumber_eq k]
          exact strongRomanDominationNumber_pathGraph_five_lt (even_ge10_or_odd_ge3 hk h2468)
      · left
        obtain ⟨⟨h1s, h2s⟩, _⟩ := spider_sector_upper_le hT hdiam hr huv hvw hmax hdeg hk
        rw [hcard_sec]; exact spider_num_lt_strong h1a hk (by omega) ha2b0 h1s h2s

/-- Roman spider-sector bound (`T' = T.induce (hT.sector r u)`): strictly less than the upper
bound except when `a' = 1 ∧ b = 1` (`P_4`). -/
theorem roman_spider_sector_bound [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) {k : ℕ} (hk : 2 ≤ k) [Fintype (hT.sector r u)] :
    8 * (T.induce (hT.sector r u)).romanKDominationNumber k <
        romanUpperNum k * Fintype.card (hT.sector r u) ∨
      ((healthyChildren hT r u).card = 1 ∧ (woundedChildren hT r u).card = 1 ∧
        (T.induce (hT.sector r u)).romanKDominationNumber k = (3 * k + 1) / 2 ∧
        ∃ e : T.induce (hT.sector r u) ≃g pathGraph 4, e ⟨u, hT.self_mem_sector r u⟩ = 1) := by
  obtain ⟨_, h1a, hcard_sec⟩ := card_sector_eq_of_degree_eq_two hT hdiam hr huv hvw hmax hdeg
  set a' := (healthyChildren hT r u).card; set b := (woundedChildren hT r u).card
  by_cases ha1b0 : a' = 1 ∧ b = 0
  · left; rw [hcard_sec, ha1b0.1, ha1b0.2]
    have hle := ((T.induce (hT.sector r u)).romanKDominationNumber_le_strongRomanDominationNumber
      k).trans (p3_sector_le hT hdiam hr huv hvw hmax hdeg hk ha1b0.1 ha1b0.2)
    have hlt := eight_mul_lt_romanUpperNum_mul_three hk; omega
  · by_cases ha1b1 : a' = 1 ∧ b = 1
    · right
      obtain ⟨e, heu⟩ :=
        iso_pathGraph_four_of_spider_sector hT hdiam hr huv hvw hmax hdeg ha1b1.1 ha1b1.2
      exact ⟨ha1b1.1, ha1b1.2,
        (e.romanKDominationNumber_eq k).trans (romanDominationNumber_pathGraph_four hk), e, heu⟩
    · by_cases ha2b0 : a' = 2 ∧ b = 0
      · left
        obtain ⟨e, _⟩ :=
          iso_pathGraph_five_of_spider_sector hT hdiam hr huv hvw hmax hdeg ha2b0.1 ha2b0.2
        rw [hcard_sec, ha2b0.1, ha2b0.2, e.romanKDominationNumber_eq k]
        exact romanDominationNumber_pathGraph_five_lt hk
      · left
        obtain ⟨_, ⟨h1r, h2r⟩⟩ := spider_sector_upper_le hT hdiam hr huv hvw hmax hdeg hk
        rw [hcard_sec]; exact spider_num_lt_roman h1a hk (by omega) ha2b0 h1r (fun hb _ ↦ h2r hb)

private theorem card_eq_of_compl_le_two [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) [Fintype ((hT.sector r u)ᶜ : Set V)]
    (hcompl : Fintype.card ((hT.sector r u)ᶜ : Set V) ≤ 2) :
    1 ≤ (healthyChildren hT r u).card ∧
      Fintype.card V =
        1 + 2 * ((healthyChildren hT r u).card + 1) + (woundedChildren hT r u).card := by
  classical
  have hu_dist : T.dist r u = T.diam - 2 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp huv).2
    have := (hT.isChild_iff_adj_and_dist_eq.mp hvw).2; omega
  obtain ⟨hcard_c, _⟩ := compl_sector_eq_pair_of_card_le_two hT (by omega : 2 ≤ T.dist r u) hcompl
  obtain ⟨_, h1a, hcard_sec⟩ := card_sector_eq_of_degree_eq_two hT hdiam hr huv hvw hmax hdeg
  have hsum := @Fintype.card_sum (hT.sector r u) ((hT.sector r u)ᶜ : Set V) _ _
  rw [Fintype.card_congr (Equiv.Set.sumCompl (hT.sector r u)), hcard_sec, hcard_c] at hsum
  exact ⟨h1a, by omega⟩

/-- Strong Roman full-spider bound (`Fintype.card (hT.sector r u)ᶜ ≤ 2`): strictly less than the
upper bound except when `T ≃g pathGraph 5` (`a' = 1, b = 0`) and `k ∈ {2, 4, 6, 8}`. -/
theorem strongRoman_full_spider_bound [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) {k : ℕ} (hk : 2 ≤ k)
    [Fintype ((hT.sector r u)ᶜ : Set V)]
    (hcompl : Fintype.card ((hT.sector r u)ᶜ : Set V) ≤ 2) :
    strongRomanDen k * T.strongRomanDominationNumber k < strongRomanNumer k * Fintype.card V ∨
      ((healthyChildren hT r u).card = 1 ∧ (woundedChildren hT r u).card = 0 ∧
        (k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) ∧
        T.strongRomanDominationNumber k = (if k = 8 then 15 else 2 * k) ∧
        Nonempty (T ≃g pathGraph 5)) := by
  obtain ⟨h1a, hcardV⟩ := card_eq_of_compl_le_two hT hdiam hr huv hvw hmax hdeg hcompl
  set a' := (healthyChildren hT r u).card; set b := (woundedChildren hT r u).card
  by_cases ha1b0 : a' = 1 ∧ b = 0
  · obtain ⟨e⟩ :=
      iso_pathGraph_five_of_full_spider hT hdiam hr huv hvw hmax hdeg hcompl ha1b0.1 ha1b0.2
    by_cases h2468 : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8
    · right
      exact ⟨ha1b0.1, ha1b0.2, h2468,
        (e.strongRomanDominationNumber_eq k).trans (pathGraph_five_strongRoman_2468 h2468), ⟨e⟩⟩
    · left
      rw [hcardV, ha1b0.1, ha1b0.2, e.strongRomanDominationNumber_eq k]
      exact strongRomanDominationNumber_pathGraph_five_lt (even_ge10_or_odd_ge3 hk h2468)
  · left
    obtain ⟨⟨h1s, h2s⟩, _⟩ := full_spider_upper_le hT hdiam hr huv hvw hmax hdeg hk hcompl
    rw [hcardV]; exact spider_num_lt_strong (by omega) hk (by omega) (by omega) h1s h2s

/-- Roman full-spider bound (`Fintype.card (hT.sector r u)ᶜ ≤ 2`): always strictly less than the
upper bound. -/
theorem roman_full_spider_bound [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) {r u v₀ w₀ : V} (hr : T.dist r w₀ = T.diam)
    (huv : hT.IsChild r u v₀) (hvw : hT.IsChild r v₀ w₀)
    (hmax : ∀ r' w' : V, T.dist r' w' = T.diam → T.degree (hT.treeParent r' w') ≤ T.degree v₀)
    (hdeg : T.degree v₀ = 2) {k : ℕ} (hk : 2 ≤ k)
    [Fintype ((hT.sector r u)ᶜ : Set V)]
    (hcompl : Fintype.card ((hT.sector r u)ᶜ : Set V) ≤ 2) :
    8 * T.romanKDominationNumber k < romanUpperNum k * Fintype.card V := by
  obtain ⟨h1a, hcardV⟩ := card_eq_of_compl_le_two hT hdiam hr huv hvw hmax hdeg hcompl
  set a' := (healthyChildren hT r u).card; set b := (woundedChildren hT r u).card
  by_cases ha1b0 : a' = 1 ∧ b = 0
  · obtain ⟨e⟩ :=
      iso_pathGraph_five_of_full_spider hT hdiam hr huv hvw hmax hdeg hcompl ha1b0.1 ha1b0.2
    rw [hcardV, ha1b0.1, ha1b0.2, e.romanKDominationNumber_eq k]
    exact romanDominationNumber_pathGraph_five_lt hk
  · obtain ⟨_, ⟨h1r, h2r⟩⟩ := full_spider_upper_le hT hdiam hr huv hvw hmax hdeg hk hcompl
    rw [hcardV]
    exact spider_num_lt_roman (by omega) hk (by omega) (by omega) h1r (fun hb _ ↦ h2r hb)

end SpiderSector

end Papers.arxiv_2604_06818
