module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Krishna
   Kalathur, "Polynomial-time Stable Matching in Network Hypergraphs", arXiv:2608.24728 (v1),
   https://arxiv.org/abs/2608.24728. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2608_24728.DEGraphs
public import Papers.arxiv_2608_24728.StableMatchingKernel
/-!
# Polynomial-Time Digraph Kernel Algorithm for Clique-Acyclic Super-Orientations of DE Graphs

This module formalizes the Pass-Lanneau, Igarashi, and Meunier (2020) kernel theorem and
constructive polynomial-time kernel algorithm (`computeDEGraphKernel`) for clique-acyclic
super-orientations of directed-edge (DE) graphs from Section 3 of Chandrasekaran and Kalathur,
*Polynomial-time Stable Matching in Network Hypergraphs* (`arXiv:2608.24728v1`), proved
unconditionally under standard Lean axioms.
-/
public section
noncomputable section
namespace Papers.arxiv_2608_24728
open Finset Relation SimpleGraph Function
local notation "DTP" => DirectedTreePath
local notation "CASO" => IsCliqueAcyclicSuperOrientation
local notation "aIG" => arcIntersectionGraph
/-! ### Part 1: Clique-Arc Linear Orders from a Clique-Acyclic Super-Orientation -/
section ArcLinearOrders
variable {U V : Type*} {T : Digraph U}
/-- The set of vertices `v : V` whose directed tree path `P v` traverses the tree arc `a`. -/
def arcClique (P : V → DTP T) (a : U × U) : Set V := {v : V | a ∈ (P v).arcSet}
/-- For every tree arc `a : U × U`, `arcClique P a` is a clique in `arcIntersectionGraph T P`. -/
theorem isClique_arcClique (P : V → DTP T) (a : U × U) : (aIG T P).IsClique (arcClique P a) := fun _
    hu _ hw hne ↦ ⟨hne, a, hu, hw⟩
/-- The spanning subdigraph of `strictSubdigraph D` on `V` restricted to `arcClique P a`. -/
def arcStrictDigraph (P : V → DTP T) (D : Digraph V) (a : U × U) : Digraph V where
  Adj u w := a ∈ (P u).arcSet ∧ a ∈ (P w).arcSet ∧ (strictSubdigraph D).Adj u w
private lemma transGen_lift {P : V → DTP T} {D : Digraph V} {a : U × U} {u w : V} (ht : TransGen
    (arcStrictDigraph P D a).Adj u w) : ∃ (hu : u ∈ arcClique P a) (hw : w ∈ arcClique P a),
    TransGen ((strictSubdigraph D).induce (arcClique P a)).Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
  induction ht with
  | single hadj => exact ⟨hadj.1, hadj.2.1, .single (Digraph.induce_adj.mpr hadj.2.2)⟩
  | tail _ hadj ih =>
    obtain ⟨hu, _, htz⟩ := ih; exact ⟨hu, hadj.2.1, htz.tail (Digraph.induce_adj.mpr hadj.2.2)⟩
/-- If `D` is a clique-acyclic super-orientation of `G`, `arcStrictDigraph P D a` is acyclic. -/
theorem isAcyclic_arcStrictDigraph {P : V → DTP T} {G : SimpleGraph V} {D : Digraph V} (hG : G = aIG
    T P) (hD : CASO D G) (a : U × U) : (arcStrictDigraph P D a).IsAcyclic := fun v hvv ↦ (let ⟨hv,
    _, htv⟩ := (transGen_lift hvv); hD.2 (arcClique P a) (hG ▸ isClique_arcClique P a) ⟨v, hv⟩ htv)
/-- A topological linear order on `V` extending the acyclic subdigraph `arcStrictDigraph P D a`. -/
@[instance_reducible]
def arcLinearOrder {P : V → DTP T} {G : SimpleGraph V} {D : Digraph V} (hG : G = aIG T P) (hD : CASO
    D G) (a : U × U) : LinearOrder V := Classical.choose
    (Digraph.isAcyclic_iff_exists_linearOrder.mp (isAcyclic_arcStrictDigraph hG hD a))
/-- **Dominance along clique-arc linear orders**: `u < w` on shared arc `a` gives `D.Adj u w`. -/
theorem adj_of_arcLinearOrder_lt {P : V → DTP T} {G : SimpleGraph V} {D : Digraph V} (hG : G = aIG T
    P) (hD : CASO D G) {a : U × U} {u w : V} (hu : a ∈ (P u).arcSet) (hw : a ∈ (P w).arcSet) (hlt :
    @LT.lt V (arcLinearOrder hG hD a).toLT u w) : D.Adj u w := (let _ : LinearOrder V :=
    (arcLinearOrder hG hD a); Classical.byContradiction fun hnot ↦ lt_asymm hlt
    (Classical.choose_spec (Digraph.isAcyclic_iff_exists_linearOrder.mp (isAcyclic_arcStrictDigraph
    hG hD a)) ⟨hw, hu, (hD.1.adj_or_adj_of_adj (hG ▸ ⟨ne_of_lt hlt, a, hu, hw⟩)).resolve_left hnot,
    hnot⟩))
end ArcLinearOrders
local notation "aLO" => arcLinearOrder
/-! ### Part 2: Monotone Fixed-Point Gale-Shapley Operator on a Bipartite Star `A ⊔ B` -/
section BipartiteStarOperator
variable {U V : Type*} [DecidableEq U]
/-- The local arc-clique `{u ∈ Vl : c ∈ E u}` of local vertices whose arc set contains `c`. -/
def locClique (Vl : Finset V) (E : V → Finset (U × U)) (c : U × U) : Finset V := Vl.filter fun u ↦ c
    ∈ E u
private abbrev lC := locClique (U := U) (V := V)
@[simp] private lemma mem_loc {Vl : Finset V} {E : V → Finset (U × U)} {c : U × U} {u : V} : u ∈ lC
    Vl E c ↔ u ∈ Vl ∧ c ∈ E u := mem_filter
/-- The subset of local vertices `u ∈ Vl` whose arc set `E u` is disjoint from `B`. -/
def aOnlyVertices (Vl : Finset V) (E : V → Finset (U × U)) (B : Finset (U × U)) : Finset V :=
    Vl.filter fun u ↦ E u ∩ B = ∅
private abbrev aO := aOnlyVertices (U := U) (V := V)
@[simp] private lemma mem_aOnly_iff {Vl : Finset V} {E : V → Finset (U × U)} {B : Finset (U × U)} {u
    : V} : u ∈ aO Vl E B ↔ u ∈ Vl ∧ E u ∩ B = ∅ := mem_filter
/-- The cutoff initial rejection finset `{u ∈ locClique Vl E b* : u <_{l b*} v*}` on `b* ∈ B`. -/
def cutoffRejectInit (Vl : Finset V) (E : V → Finset (U × U)) (bs : U × U) (l : (U × U) →
    LinearOrder V) (vs : V) : Finset V := by classical exact ((locClique Vl E bs).filter fun u ↦ (l
    bs).lt u vs)
private abbrev cI := cutoffRejectInit (U := U) (V := V)
@[simp] private lemma mem_cutoff_iff {Vl : Finset V} {E : V → Finset (U × U)} {bs : U × U} {l : (U ×
    U) → LinearOrder V} {vs u : V} : u ∈ cI Vl E bs l vs ↔ u ∈ lC Vl E bs ∧ (l bs).lt u vs := by
    classical simp [cI, cutoffRejectInit]
private lemma disj_cutoff {Vl : Finset V} {E : V → Finset (U × U)} {B : Finset (U × U)} {bs : U × U}
    (hbs : bs ∈ B) (l : (U × U) → LinearOrder V) (vs : V) : Disjoint (cI Vl E bs l vs) (aO Vl E B)
    := Finset.disjoint_left.mpr fun _ hu ha ↦ notMem_empty bs ((mem_aOnly_iff.mp ha).2 ▸
    mem_inter.mpr ⟨(mem_loc.mp (mem_cutoff_iff.mp hu).1).2, hbs⟩)
private lemma ex_max (lo : LinearOrder V) {S : Finset V} (hS : S.Nonempty) : ∃ w ∈ S, ∀ z ∈ S, lo.lt
    w z → False := (let _ : LinearOrder V := (lo); ⟨S.max' hS, max'_mem S hS, fun z hz ↦
    not_lt_of_ge (le_max' S z hz)⟩)
variable [DecidableEq V]
/-- Local vertices `u` on `b ∈ B` whose `l b`-larger neighbors in `locClique Vl E b` lie in `R`. -/
def everProposed (Vl : Finset V) (E : V → Finset (U × U)) (B : Finset (U × U)) (l : (U × U) →
    LinearOrder V) (R : Finset V) : Finset V := by classical exact (B.biUnion fun b ↦ (locClique Vl
    E b).filter fun u ↦ ∀ w ∈ locClique Vl E b, (l b).lt u w → w ∈ R)
private abbrev eP := everProposed (U := U) (V := V)
@[simp] private lemma mem_ever_iff {Vl : Finset V} {E : V → Finset (U × U)} {B : Finset (U × U)} {l
    : (U × U) → LinearOrder V} {R : Finset V} {u : V} : u ∈ eP Vl E B l R ↔ ∃ b ∈ B, u ∈ lC Vl E b ∧
    ∀ w ∈ lC Vl E b, (l b).lt u w → w ∈ R := by classical simp [eP, everProposed]
/-- The active candidate pool `(everProposed Vl E B l R \ Ri) ∪ aOnlyVertices Vl E B`. -/
def activeCandidates (Vl : Finset V) (E : V → Finset (U × U)) (B : Finset (U × U)) (l : (U × U) →
    LinearOrder V) (Ri R : Finset V) : Finset V := (everProposed Vl E B l R \ Ri) ∪ aOnlyVertices Vl
    E B
/-- One step of the monotone bipartite rejection operator on `Vl`. -/
def bipartiteRejectStep (Vl : Finset V) (E : V → Finset (U × U)) (A B : Finset (U × U)) (l : (U × U)
    → LinearOrder V) (Ri R : Finset V) : Finset V := by classical exact ((Ri ∩ Vl) ∪ A.biUnion fun a
    ↦ (locClique Vl E a).filter fun u ↦ ∃ w ∈ locClique Vl E a ∩ activeCandidates Vl E B l Ri R, (l
    a).lt u w)
private abbrev aC := activeCandidates (U := U) (V := V)
@[simp] private lemma mem_step_iff {Vl : Finset V} {E : V → Finset (U × U)} {A B : Finset (U × U)}
    {l : (U × U) → LinearOrder V} {Ri R : Finset V} {u : V} : u ∈ bipartiteRejectStep Vl E A B l Ri
    R ↔ u ∈ Ri ∩ Vl ∨ ∃ a ∈ A, u ∈ lC Vl E a ∧ ∃ w ∈ lC Vl E a ∩ aC Vl E B l Ri R, (l a).lt u w :=
    by
  classical simp [bipartiteRejectStep, aC, lC]
/-- The least fixed point of `bipartiteRejectStep Vl E A B l Ri` in `Vl.card` steps from `∅`. -/
def bipartiteLfp (Vl : Finset V) (E : V → Finset (U × U)) (A B : Finset (U × U)) (l : (U × U) →
    LinearOrder V) (Ri : Finset V) : Finset V := (bipartiteRejectStep Vl E A B l Ri)^[Vl.card] ∅
/-- The local matching on `Vl` produced by the fixed point `bipartiteLfp`. -/
def bipartiteLocalMatching (Vl : Finset V) (E : V → Finset (U × U)) (A B : Finset (U × U)) (l : (U ×
    U) → LinearOrder V) (Ri : Finset V) : Finset V := activeCandidates Vl E B l Ri (bipartiteLfp Vl
    E A B l Ri) \ bipartiteLfp Vl E A B l Ri
private abbrev bM := bipartiteLocalMatching (U := U) (V := V)
variable {Vl : Finset V} {E : V → Finset (U × U)} {A B : Finset (U × U)} {l : (U × U) → LinearOrder
    V} {Ri R R₁ R₂ : Finset V}
private lemma ever_mono (h : R₁ ⊆ R₂) : eP Vl E B l R₁ ⊆ eP Vl E B l R₂ := fun _ hu ↦ (let ⟨b, hb,
    hub, hprop⟩ := (mem_ever_iff.mp hu); mem_ever_iff.mpr ⟨b, hb, hub, fun w hw hlt ↦ h (hprop w hw
    hlt)⟩)
private lemma step_sdiff {I₁ I₂ S₁ S₂ : Finset V} {a : U × U} {u w : V} (h : eP Vl E B l S₁ \ I₁ ⊆
    eP Vl E B l S₂ \ I₂) (ha : a ∈ A) (hua : u ∈ lC Vl E a) (hw : w ∈ lC Vl E a ∩ aC Vl E B l I₁ S₁)
    (hlt : (l a).lt u w) : u ∈ bipartiteRejectStep Vl E A B l I₂ S₂ := mem_step_iff.mpr (.inr ⟨a,
    ha, hua, w, mem_inter.mpr ⟨(mem_inter.mp hw).1, union_subset_union_left h (mem_inter.mp hw).2⟩,
    hlt⟩)
/-- Monotonicity of `bipartiteRejectStep` in the rejected set `R`. -/
theorem bipartiteRejectStep_mono (h : R₁ ⊆ R₂) : bipartiteRejectStep Vl E A B l Ri R₁ ⊆
    bipartiteRejectStep Vl E A B l Ri R₂ := fun _ hu ↦ (mem_step_iff.mp hu).elim (fun hi ↦
    mem_step_iff.mpr (.inl hi)) (fun ⟨_, ha, hua, _, hw, hlt⟩ ↦ step_sdiff (sdiff_subset_sdiff
    (ever_mono h) Subset.rfl) ha hua hw hlt)
/-- Every output of `bipartiteRejectStep Vl E A B l Ri R` is a subset of `Vl`. -/
theorem bipartiteRejectStep_subset : bipartiteRejectStep Vl E A B l Ri R ⊆ Vl := fun _ hu ↦
    (mem_step_iff.mp hu).elim (fun h ↦ (mem_inter.mp h).2) (fun ⟨_, _, hua, _⟩ ↦ (mem_loc.mp hua).1)
private lemma act_sub : aC Vl E B l Ri R ⊆ Vl := fun _ hu ↦ (mem_union.mp hu).elim (fun hp ↦
    (mem_loc.mp (mem_ever_iff.mp (mem_sdiff.mp hp).1).choose_spec.2.1).1) (fun ha ↦
    (mem_aOnly_iff.mp ha).1)
private lemma match_sub : bM Vl E A B l Ri ⊆ Vl := sdiff_subset.trans act_sub
private lemma iter_sub_succ (k : ℕ) : (bipartiteRejectStep Vl E A B l Ri)^[k] ∅ ⊆
    (bipartiteRejectStep Vl E A B l Ri)^[k + 1] ∅ := by
  induction k with
  | zero => exact empty_subset _
  | succ k ih => simpa only [iterate_succ_apply'] using bipartiteRejectStep_mono ih
private lemma iter_sub_loc (k : ℕ) : (bipartiteRejectStep Vl E A B l Ri)^[k] ∅ ⊆ Vl := Nat.casesOn k
    (empty_subset _) fun k ↦ (iterate_succ_apply' (bipartiteRejectStep Vl E A B l Ri) k ∅).symm ▸
    bipartiteRejectStep_subset
private lemma iter_eq_or_card (k : ℕ) : (bipartiteRejectStep Vl E A B l Ri)^[k] ∅ =
    (bipartiteRejectStep Vl E A B l Ri)^[k + 1] ∅ ∨ k + 1 ≤ ((bipartiteRejectStep Vl E A B l Ri)^[k
    + 1] ∅).card := by
  induction k with
  | zero =>
    by_cases h : (∅ : Finset V) = (bipartiteRejectStep Vl E A B l Ri)^[1] ∅; exacts [.inl h, .inr
      (Nonempty.card_pos (nonempty_iff_ne_empty.mpr (Ne.symm h)))]
  | succ k ih =>
    rcases ih with heq | hcard
    · have h1 := iterate_succ_apply' (bipartiteRejectStep Vl E A B l Ri) k ∅; have h2 := (
        iterate_succ_apply' (bipartiteRejectStep Vl E A B l Ri) (k + 1) ∅); exact .inl (h1.trans
        ((congrArg (bipartiteRejectStep Vl E A B l Ri) heq).trans h2.symm))
    · by_cases h : (bipartiteRejectStep Vl E A B l Ri)^[k + 1] ∅ = (bipartiteRejectStep Vl E A B l
        Ri)^[k + 2] ∅
      · exact .inl h
      · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨iter_sub_succ (k + 1), h⟩)
        exact .inr (by omega)
/-- `bipartiteLfp Vl E A B l Ri` is a fixed point of `bipartiteRejectStep`. -/
theorem bipartiteLfp_fixed : bipartiteRejectStep Vl E A B l Ri (bipartiteLfp Vl E A B l Ri) =
    bipartiteLfp Vl E A B l Ri := by
  rcases iter_eq_or_card (Vl := Vl) (E := E) (A := A) (B := B) (l := l) (Ri := Ri) Vl.card with heq
    | hcard
  · rw [bipartiteLfp, ← iterate_succ_apply' (bipartiteRejectStep Vl E A B l Ri) Vl.card ∅, ← heq]
  · have hle := card_le_card (iter_sub_loc (Vl := Vl) (E := E) (A := A) (B := B) (l := l) (Ri := Ri)
      (Vl.card + 1)); omega
private lemma inter_sub_lfp : Ri ∩ Vl ⊆ bipartiteLfp Vl E A B l Ri := (@bipartiteLfp_fixed U V _ _
    Vl E A B l Ri) ▸ fun _ hu ↦ mem_step_iff.mpr (.inl hu)
/-- **Least post-fixed point property**: `bipartiteRejectStep Vl E A B l Ri S ⊆ S` bounds `lfp`. -/
theorem bipartiteLfp_le_of_postFixed {S : Finset V} (hS : bipartiteRejectStep Vl E A B l Ri S ⊆ S) :
    bipartiteLfp Vl E A B l Ri ⊆ S := Nat.rec (motive := fun k ↦ (bipartiteRejectStep Vl E A B l
    Ri)^[k] ∅ ⊆ S) (empty_subset S) (fun k ih ↦ (iterate_succ_apply' (bipartiteRejectStep Vl E A B l
    Ri) k ∅).symm ▸ (bipartiteRejectStep_mono ih).trans hS) Vl.card
/-- **Matching validity on `A ∪ B`**: each `c ∈ A ∪ B` meets `bipartiteLocalMatching` in `≤ 1`. -/
theorem bipartiteLocalMatching_subsingleton_locClique (hE_B : ∀ u ∈ Vl, (E u ∩ B).card ≤ 1) {c : U ×
    U} (hc : c ∈ A ∪ B) {u₁ u₂ : V} (hu₁ : u₁ ∈ locClique Vl E c ∩ bipartiteLocalMatching Vl E A B l
    Ri) (hu₂ : u₂ ∈ locClique Vl E c ∩ bipartiteLocalMatching Vl E A B l Ri) : u₁ = u₂ := by
  obtain ⟨hu₁c, hu₁M⟩ := mem_inter.mp hu₁; obtain ⟨hu₂c, hu₂M⟩ := mem_inter.mp hu₂; obtain ⟨hu1a,
    hu1R⟩ := mem_sdiff.mp hu₁M; obtain ⟨hu2a, hu2R⟩ := mem_sdiff.mp hu₂M
  let _ : LinearOrder V := l c
  have hlt_f : ∀ {u w : V}, u ∈ lC Vl E c → u ∈ aC Vl E B l Ri (bipartiteLfp Vl E A B l Ri) → u ∉
    bipartiteLfp Vl E A B l Ri → w ∈ lC Vl E c → w ∈ aC Vl E B l Ri (bipartiteLfp Vl E A B l Ri) → w
    ∉ bipartiteLfp Vl E A B l Ri → (l c).lt u w → False := fun huc hua huR hwc hwa hwR hlt ↦
    (mem_union.mp hc).elim (fun hcA ↦ huR ((@bipartiteLfp_fixed U V _ _ Vl E A B l Ri) ▸
    mem_step_iff.mpr (.inr ⟨c, hcA, huc, _, mem_inter.mpr ⟨hwc, hwa⟩, hlt⟩))) (fun hcB ↦ let ⟨b,
    hbB, hub, hbw⟩ := (mem_ever_iff.mp (mem_sdiff.mp ((mem_union.mp hua).resolve_right fun ha ↦
    notMem_empty c ((mem_aOnly_iff.mp ha).2 ▸ mem_inter.mpr ⟨(mem_loc.mp huc).2, hcB⟩))).1); hwR
    ((card_le_one.mp (hE_B _ (mem_loc.mp huc).1) b (mem_inter.mpr ⟨(mem_loc.mp hub).2, hbB⟩) c
    (mem_inter.mpr ⟨(mem_loc.mp huc).2, hcB⟩) ▸ hbw) _ hwc hlt)); by_contra hne
  rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt; exacts [hlt_f hu₁c hu1a hu1R hu₂c hu2a hu2R hlt,
    hne heq, hlt_f hu₂c hu2a hu2R hu₁c hu1a hu1R hgt]
private lemma ex_ever_le {b : U × U} (hbB : b ∈ B) {u : V} (hub : u ∈ lC Vl E b) (huR : u ∉ R) : ∃ w
    ∈ lC Vl E b, w ∈ eP Vl E B l R ∧ w ∉ R ∧ (l b).le u w := by
  classical
  let _ : LinearOrder V := l b; obtain ⟨w, hwm, hwx⟩ := ex_max (l b) (S := (lC Vl E b \ R).filter
    fun w ↦ (l b).le u w) ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hub, huR⟩, le_rfl⟩⟩; obtain ⟨hws, huwl⟩
    := mem_filter.mp hwm; obtain ⟨hwb, hwR⟩ := mem_sdiff.mp hws; refine ⟨w, hwb, mem_ever_iff.mpr
    ⟨b, hbB, hwb, fun z hzb hwzt ↦ ?_⟩, hwR, huwl⟩; by_contra hzR; exact hwx z (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hzb, hzR⟩, le_of_lt (lt_of_le_of_lt huwl hwzt)⟩) hwzt
/-- **Local absorption on `A ∪ B`**: every `u ∈ Vl \ (M ∪ Ri)` is dominated on a shared arc `c`. -/
theorem bipartiteLocalMatching_absorbs (hE_A : ∀ u ∈ Vl, (E u ∩ A).card ≤ 1) (hRi : Disjoint Ri
    (aOnlyVertices Vl E B)) {u : V} (hul : u ∈ Vl) (huM : u ∉ bipartiteLocalMatching Vl E A B l Ri)
    (huI : u ∉ Ri) : ∃ w ∈ bipartiteLocalMatching Vl E A B l Ri, ∃ c ∈ E u ∩ E w, @LT.lt V (l
    c).toLT u w := by
  classical
  let Rs := bipartiteLfp Vl E A B l Ri; by_cases hua' : u ∈ aC Vl E B l Ri Rs
  · have hu_R : u ∈ bipartiteRejectStep Vl E A B l Ri Rs := (@bipartiteLfp_fixed U V _ _ Vl E A B l
      Ri).symm ▸ Classical.byContradiction fun hnotR ↦ huM (mem_sdiff.mpr ⟨hua', hnotR⟩); obtain ⟨a,
      haA, hua, w₀, hw₀, hlt₀⟩ := (mem_step_iff.mp hu_R).resolve_left fun h ↦ huI (mem_inter.mp h).1
    obtain ⟨w, hwm, hwx⟩ := ex_max (l a) ⟨w₀, mem_filter.mpr ⟨hw₀, hlt₀⟩⟩; obtain ⟨hwi, huwt⟩ :=
      mem_filter.mp hwm; obtain ⟨hwa, hwa'⟩ := mem_inter.mp hwi
    have hwR : w ∉ Rs := fun hwR ↦ by
      have hwR' : w ∈ bipartiteRejectStep Vl E A B l Ri Rs := (@bipartiteLfp_fixed U V _ _ Vl E A B
        l Ri).symm ▸ hwR; have hwI := (show w ∉ Ri ∩ Vl from fun hwi ↦ (mem_union.mp hwa').elim (fun
        hp ↦ (mem_sdiff.mp hp).2 (mem_inter.mp hwi).1) (fun ha ↦ Finset.disjoint_left.mp hRi
        (mem_inter.mp hwi).1 ha)); obtain ⟨a', ha'A, hwa', z, hzi, hwzt⟩ := (mem_step_iff.mp
        hwR').resolve_left hwI; have ha_eq := (show a' = a from card_le_one.mp (hE_A w (mem_loc.mp
        hwa).1) a' (mem_inter.mpr ⟨(mem_loc.mp hwa').2, ha'A⟩) a (mem_inter.mpr ⟨(mem_loc.mp hwa).2,
        haA⟩)); subst ha_eq; let _ : LinearOrder V := l a'; exact hwx z (mem_filter.mpr ⟨hzi,
        lt_trans huwt hwzt⟩) hwzt
    exact ⟨w, mem_sdiff.mpr ⟨hwa', hwR⟩, a, mem_inter.mpr ⟨(mem_loc.mp hua).2, (mem_loc.mp hwa).2⟩,
      huwt⟩
  · obtain ⟨b, hbi⟩ := nonempty_iff_ne_empty.mpr fun hemp ↦ hua' (mem_union_right _
      (mem_aOnly_iff.mpr ⟨hul, hemp⟩)); obtain ⟨hbu, hbB⟩ := mem_inter.mp hbi; have hub := (
      mem_loc.mpr ⟨hul, hbu⟩); have hex_w := (show ∃ w₀ ∈ lC Vl E b, (l b).lt u w₀ ∧ w₀ ∉ Rs from
      of_not_not fun hno ↦ hua' (mem_union_left _ (mem_sdiff.mpr ⟨mem_ever_iff.mpr ⟨b, hbB, hub, fun
      w hw hlt ↦ of_not_not fun hwR ↦ hno ⟨w, hw, hlt, hwR⟩⟩, huI⟩))); obtain ⟨w₀, hw₀b, hlt₀, hw0R⟩
      := hex_w; obtain ⟨w, hwb, hwe, hwR, hw0w⟩ := ex_ever_le hbB hw₀b hw0R; have hwI := (show w ∉
      Ri from fun hwi ↦ hwR (inter_sub_lfp (mem_inter.mpr ⟨hwi, (mem_loc.mp hwb).1⟩)))
    let _ : LinearOrder V := l b; exact ⟨w, mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨hwe,
      hwI⟩), hwR⟩, b, mem_inter.mpr ⟨hbu, (mem_loc.mp hwb).2⟩, lt_of_lt_of_le hlt₀ hw0w⟩
/-- **Cutoff monotonicity & free-arc theorem**: `cutoffRejectInit` frees `bs` and improves `b`. -/
theorem bipartiteLocalMatching_cutoff (hE_B : ∀ u ∈ Vl, (E u ∩ B).card ≤ 1) {bs : U × U} (hbs : bs ∈
    B) {vs : V} (hvs : ∀ u ∈ locClique Vl E bs ∩ bipartiteLocalMatching Vl E A B l ∅, @LT.lt V (l
    bs).toLT u vs) : (let Ri := (cutoffRejectInit Vl E bs l vs); let R₀ := (bipartiteLfp Vl E A B l
    ∅); let R₁ := (bipartiteLfp Vl E A B l Ri); let M₀ := (bipartiteLocalMatching Vl E A B l ∅); let
    M₁ := (bipartiteLocalMatching Vl E A B l Ri); R₁ ⊆ R₀ ∪ Ri ∧ locClique Vl E bs ∩ M₁ = ∅ ∧ ∀ b ∈
    B, b ≠ bs → ∀ u₀ ∈ locClique Vl E b ∩ M₀, ∃ u₁ ∈ locClique Vl E b ∩ M₁, @LE.le V (l b).toLE u₀
    u₁) := by
  classical
  intro Ri R₀ R₁ M₀ M₁; have hbeq := (show ∀ {z : V} {b : U × U}, z ∈ lC Vl E b → b ∈ B → z ∈ Ri → b
    = bs from fun hzb hbB hzI ↦ card_le_one.mp (hE_B _ (mem_loc.mp hzb).1) _ (mem_inter.mpr
    ⟨(mem_loc.mp hzb).2, hbB⟩) bs (mem_inter.mpr ⟨(mem_loc.mp (mem_cutoff_iff.mp hzI).1).2, hbs⟩))
  have hR1s : R₁ ⊆ R₀ ∪ Ri := bipartiteLfp_le_of_postFixed fun u hu ↦ by
    rcases mem_step_iff.mp hu with hinit | ⟨a, haA, hua, w₀, hw₀, hlt₀⟩
    · exact mem_union_right _ (mem_inter.mp hinit).1
    · refine mem_union_left _ ?_; change u ∈ bipartiteLfp Vl E A B l ∅; rw [← bipartiteLfp_fixed]
      refine step_sdiff (fun w hw ↦ ?_) haA hua hw₀ hlt₀; obtain ⟨hwe, hwI⟩ := mem_sdiff.mp hw
      obtain ⟨b, hbB, hwb, hbw⟩ := mem_ever_iff.mp hwe; refine mem_sdiff.mpr ⟨mem_ever_iff.mpr ⟨b,
        hbB, hwb, fun z hzb hwzt ↦ (mem_union.mp (hbw z hzb hwzt)).resolve_right fun hzInit ↦ ?_⟩,
        notMem_empty w⟩; have hbb := hbeq hzb hbB hzInit; subst hbb; exact hwI (mem_cutoff_iff.mpr
        ⟨hwb, @lt_trans V (l b).toPreorder _ _ _ hwzt (mem_cutoff_iff.mp hzInit).2⟩)
  have hbsR1 : lC Vl E bs ⊆ R₁ := fun us hus ↦ by
    by_contra husR1; have husI := (show us ∉ Ri from fun h ↦ husR1 (inter_sub_lfp (mem_inter.mpr ⟨h,
      (mem_loc.mp hus).1⟩)))
    have husR0 : us ∈ R₀ := by
      by_contra huR0; obtain ⟨w, hwb, hwe, hwR0, huwl⟩ := ex_ever_le hbs hus huR0; have hw_M₀ := (
        show w ∈ M₀ from mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨hwe, notMem_empty w⟩),
        hwR0⟩); exact husI (mem_cutoff_iff.mpr ⟨hus, @lt_of_le_of_lt V (l bs).toPreorder _ _ _ huwl
        (hvs w (mem_inter.mpr ⟨hwb, hw_M₀⟩))⟩)
    have hv_us : (l bs).le vs us := @le_of_not_gt V (l bs) _ _ fun hlt ↦ husI (mem_cutoff_iff.mpr
      ⟨hus, hlt⟩)
    have hR01 : R₀ ⊆ R₁ := bipartiteLfp_le_of_postFixed fun u hu ↦ by
      obtain ⟨a, haA, hua, w₀, hw₀, hlt₀⟩ := (mem_step_iff.mp hu).resolve_left fun hinit ↦
        notMem_empty u (mem_inter.mp hinit).1; change u ∈ bipartiteLfp Vl E A B l Ri; rw [←
        bipartiteLfp_fixed]; refine step_sdiff (fun w hw ↦ ?_) haA hua hw₀ hlt₀; have hwe := (
        (mem_sdiff.mp hw).1); refine mem_sdiff.mpr ⟨hwe, fun hwInit ↦ ?_⟩; obtain ⟨b, hbB, hwb, hbw⟩
        := mem_ever_iff.mp hwe; have hbb := hbeq hwb hbB hwInit; subst hbb; exact husR1 (hbw us hus
        (@lt_of_lt_of_le V (l b).toPreorder _ _ _ (mem_cutoff_iff.mp hwInit).2 hv_us))
    exact husR1 (hR01 husR0)
  refine ⟨hR1s, eq_empty_iff_forall_notMem.mpr fun u hu ↦ (mem_sdiff.mp (mem_inter.mp hu).2).2
    (hbsR1 (mem_inter.mp hu).1), fun b hbB hbne u₀ hu₀ ↦ ?_⟩; obtain ⟨hu₀b, hu₀M₀⟩ := mem_inter.mp
    hu₀; have hd_bi : ∀ w ∈ lC Vl E b, w ∉ Ri := fun _ hwb hwInit ↦ hbne (hbeq hwb hbB hwInit)
  have hu0R : u₀ ∉ R₁ := fun hR₁ ↦ (mem_union.mp (hR1s hR₁)).elim (mem_sdiff.mp hu₀M₀).2 (hd_bi u₀
    hu₀b); obtain ⟨u₁, hu₁b, hu1e, hu1R, hu01⟩ := ex_ever_le hbB hu₀b hu0R; exact ⟨u₁, mem_inter.mpr
    ⟨hu₁b, mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨hu1e, hd_bi u₁ hu₁b⟩), hu1R⟩⟩, hu01⟩
end BipartiteStarOperator
/-! ### Part 3: Tree-Star Peeling Recursion on `W : Finset U` and Main Kernel Theorem -/
section TreeStarPeeling
variable {U V : Type*} {T : Digraph U} {hT : T.IsOrientedTree} {P : V → DTP T} {W : Finset U} {r x :
    U}
/-- A finite subset `W : Finset U` induces a subtree of `T` if nonempty and path-closed. -/
def IsSubtreeFinset (hT : T.IsOrientedTree) (W : Finset U) : Prop := W.Nonempty ∧ ∀ u ∈ W, ∀ w ∈ W,
    ∀ z ∈ (hT.2.uniquePath u w).support, z ∈ W
/-- The active arc finset of a path `P v` inside a vertex subset `W : Finset U`. -/
def activePathArcs [DecidableEq U] (P : V → DTP T) (W : Finset U) (v : V) : Finset (U × U) := (P
    v).arcFinset.filter fun a ↦ a.1 ∈ W ∧ a.2 ∈ W
@[simp] private lemma mem_active_iff [DecidableEq U] {v : V} {a : U × U} : a ∈ activePathArcs P W v
    ↔ a ∈ (P v).arcSet ∧ a.1 ∈ W ∧ a.2 ∈ W := by simp [activePathArcs]
@[simp] private lemma activePathArcs_univ [Fintype U] [DecidableEq U] (P : V → DTP T) (v : V) :
    activePathArcs P univ v = (P v).arcFinset := filter_true_of_mem fun _ _ ↦ ⟨mem_univ _, mem_univ
    _⟩
private def intN (hT : T.IsOrientedTree) (W : Finset U) (r : U) : Finset U := by classical exact
    (W.filter fun u ↦ ∃ y ∈ W, hT.2.IsChild r u y)
@[simp] private lemma mem_internal_iff {u : U} : u ∈ intN hT W r ↔ u ∈ W ∧ ∃ y ∈ W, hT.2.IsChild r u
    y := by classical simp [intN]
private def lvs (hT : T.IsOrientedTree) (W : Finset U) (r x : U) : Finset U := by classical exact
    (W.filter fun y ↦ hT.2.IsChild r x y)
@[simp] private lemma mem_lvs_iff {y : U} : y ∈ lvs hT W r x ↔ y ∈ W ∧ hT.2.IsChild r x y := by
    classical simp [lvs]
private lemma internal_ne (hW : IsSubtreeFinset hT W) (hcard : 2 ≤ W.card) (hr : r ∈ W) : (intN hT W
    r).Nonempty := by
  classical
  obtain ⟨y, hy⟩ : (W.erase r).Nonempty := card_pos.mp ((card_erase_of_mem hr).symm ▸
    Nat.sub_pos_of_lt hcard); exact ⟨hT.2.treeParent r y, mem_internal_iff.mpr ⟨hW.2 r hr y
    (mem_of_mem_erase hy) (hT.2.treeParent r y) (hT.2.treeParent_isAncestor (ne_of_mem_erase hy)),
    y, mem_of_mem_erase hy, hT.2.isChild_treeParent (ne_of_mem_erase hy)⟩⟩
private lemma sdiff_leaves_lt [DecidableEq U] (hx : x ∈ intN hT W r) : (W \ lvs hT W r x).card <
    W.card := (let ⟨_, _, hyW, hyx⟩ := (mem_internal_iff.mp hx); card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h.symm ▸ hyW)).2
    (mem_lvs_iff.mpr ⟨hyW, hyx⟩)⟩))
private def pRt (hW : IsSubtreeFinset hT W) : U := Classical.choose hW.1
private def MaxD (hT : T.IsOrientedTree) (W : Finset U) (r x : U) : Prop := ∀ x' ∈ intN hT W r,
    T.toSimpleGraphInclusive.dist r x' ≤ T.toSimpleGraphInclusive.dist r x
private lemma ex_pNd (hW : IsSubtreeFinset hT W) (hcard : 2 ≤ W.card) : ∃ x ∈ intN hT W (pRt hW),
    MaxD hT W (pRt hW) x := exists_max_image _ _ (internal_ne hW hcard (Classical.choose_spec hW.1))
private def pNd (hW : IsSubtreeFinset hT W) (hcard : 2 ≤ W.card) : U := Classical.choose (ex_pNd hW
    hcard)
private lemma pNd_mem (hW : IsSubtreeFinset hT W) (hcard : 2 ≤ W.card) : pNd hW hcard ∈ intN hT W
    (pRt hW) ∧ MaxD hT W (pRt hW) (pNd hW hcard) := Classical.choose_spec (ex_pNd hW hcard)
private def pArc (hT : T.IsOrientedTree) (r x : U) : U × U := by classical exact (if T.Adj
    (hT.2.treeParent r x) x then (hT.2.treeParent r x, x) else (x, hT.2.treeParent r x))
private lemma pArc_adj (h : T.Adj (hT.2.treeParent r x) x) : pArc hT r x = (hT.2.treeParent r x, x)
    := ite_eq_left_of_eq_true _ _ (eq_true h)
private lemma pArc_nadj (h : ¬ T.Adj (hT.2.treeParent r x) x) : pArc hT r x = (x, hT.2.treeParent r
    x) := ite_eq_right_of_eq_false _ _ (eq_false h)
private lemma eq_of_leaf_adj (hmax : MaxD hT W r x) {y z : U} (hy : y ∈ lvs hT W r x) (hz : z ∈ W)
    (hadj : T.toSimpleGraphInclusive.Adj y z) : z = x := ((hT.2.adj_iff_isChild_or_isChild (o :=
    r)).mp hadj).elim (fun hyz ↦ False.elim (not_lt_of_ge (hmax y (mem_internal_iff.mpr
    ⟨(mem_lvs_iff.mp hy).1, z, hz, hyz⟩)) ((hT.2.isChild_iff_adj_and_dist_eq.mp (mem_lvs_iff.mp
    hy).2).2 ▸ Nat.lt_succ_self _))) (fun hzy ↦ hzy.unique_parent (mem_lvs_iff.mp hy).2)
private lemma snd_mem_tail {G : SimpleGraph U} {a b : U} (p : G.Walk a b) (h : ¬ p.Nil) : p.snd ∈
    p.support.tail := by cases p with | nil => exact (h Walk.Nil.nil).elim | cons _ _ => simp
private lemma fst_snd_edge {G : SimpleGraph U} {a b : U} (p : G.Walk a b) (h : ¬ p.Nil) : s(a,
    p.snd) ∈ p.edges := by cases p with | nil => exact (h Walk.Nil.nil).elim | cons _ _ => simp
variable [DecidableEq U]
local notation "SubT" => IsSubtreeFinset
private abbrev pA := activePathArcs (U := U) (V := V) (T := T)
private def inLA (hT : T.IsOrientedTree) (W : Finset U) (r x : U) : Finset (U × U) := (lvs hT W r
    x).image fun y ↦ (y, x)
private def outLA (hT : T.IsOrientedTree) (W : Finset U) (r x : U) : Finset (U × U) := (lvs hT W r
    x).image fun y ↦ (x, y)
private def starA (hT : T.IsOrientedTree) (W : Finset U) (r x : U) : Finset (U × U) := by classical
    exact (if x ≠ r ∧ T.Adj (hT.2.treeParent r x) x then inLA hT W r x else outLA hT W r x)
private def starB (hT : T.IsOrientedTree) (W : Finset U) (r x : U) : Finset (U × U) := by classical
    exact (if x ≠ r ∧ T.Adj (hT.2.treeParent r x) x then outLA hT W r x else inLA hT W r x)
private lemma isSubtree_sdiff (hW : SubT hT W) (hx : x ∈ intN hT W r) (hmax : MaxD hT W r x) : SubT
    hT (W \ lvs hT W r x) := by
  refine ⟨⟨x, mem_sdiff.mpr ⟨(mem_internal_iff.mp hx).1, fun h ↦ (mem_lvs_iff.mp h).2.ne rfl⟩⟩, fun
    u hu w hw z hz ↦ ?_⟩; obtain ⟨huW, huL⟩ := mem_sdiff.mp hu; obtain ⟨hwW, hwL⟩ := mem_sdiff.mp hw
  have hzW := hW.2 u huW w hwW z hz; refine mem_sdiff.mpr ⟨hzW, fun hzL ↦ ?_⟩; let p₁ := (
    hT.2.uniquePath z u); let p₂ := hT.2.uniquePath z w; have hnil₁ := (show ¬ p₁.Nil from
    Walk.not_nil_of_ne fun h ↦ huL (h ▸ hzL)); have hnil₂ := (show ¬ p₂.Nil from Walk.not_nil_of_ne
    fun h ↦ hwL (h ▸ hzL)); have hs1 := (eq_of_leaf_adj hmax hzL (hW.2 z hzW u huW p₁.snd
    (p₁.getVert_mem_support 1)) (p₁.adj_snd hnil₁)); have hs2 := (eq_of_leaf_adj hmax hzL (hW.2 z
    hzW w hwW p₂.snd (p₂.getVert_mem_support 1)) (p₂.adj_snd hnil₂)); have hx_p₁ := (show x ∈
    (hT.2.uniquePath u z).support from hT.2.uniquePath_reverse z u ▸ (Walk.support_reverse _).symm ▸
    List.mem_reverse.mpr (hs1 ▸ p₁.getVert_mem_support 1)); have hx_p₂ := (show x ∈ (hT.2.uniquePath
    z w).support.tail from hs2 ▸ snd_mem_tail p₂ hnil₂); have hnd := ((hT.2.uniquePath_isPath u
    w).support_nodup); rw [← hT.2.uniquePath_append_of_mem_support hz, Walk.support_append] at hnd
  exact (List.nodup_append.mp hnd).2.2 x hx_p₁ x hx_p₂ rfl
private lemma mem_inLA_iff {a : U × U} : a ∈ inLA hT W r x ↔ a.1 ∈ lvs hT W r x ∧ a.2 = x := ⟨fun h
    ↦ let ⟨_, hy, heq⟩ := (mem_image.mp h); ⟨(Prod.mk.injEq _ _ _ _).mp heq |>.1 ▸ hy,
    (Prod.mk.injEq _ _ _ _).mp heq |>.2.symm⟩, fun ⟨h1, h2⟩ ↦ mem_image.mpr ⟨a.1, h1, Prod.ext rfl
    h2.symm⟩⟩
private lemma mem_outLA_iff {a : U × U} : a ∈ outLA hT W r x ↔ a.1 = x ∧ a.2 ∈ lvs hT W r x := ⟨fun
    h ↦ let ⟨_, hy, heq⟩ := (mem_image.mp h); ⟨(Prod.mk.injEq _ _ _ _).mp heq |>.1.symm,
    (Prod.mk.injEq _ _ _ _).mp heq |>.2 ▸ hy⟩, fun ⟨h1, h2⟩ ↦ mem_image.mpr ⟨a.2, h2, Prod.ext
    h1.symm rfl⟩⟩
private lemma sA_u_sB (hT : T.IsOrientedTree) (W : Finset U) (r x : U) : starA hT W r x ∪ starB hT W
    r x = inLA hT W r x ∪ outLA hT W r x := by
  dsimp only [starA, starB]; split_ifs <;> [rfl; exact union_comm _ _]
private lemma mem_LA_sdiff (hmax : MaxD hT W r x) {v : V} {a : U × U} (ha : a ∈ pA P W v) (ha' : a ∉
    pA P (W \ lvs hT W r x) v) : a ∈ inLA hT W r x ∪ outLA hT W r x := by
  obtain ⟨haP, ha1W, ha2W⟩ := mem_active_iff.mp ha; have hadjT := (P v).adj_of_mem_arcSet haP
  have hadjG : T.toSimpleGraphInclusive.Adj a.1 a.2 := ⟨hT.1.isLoopless.ne_of_adj hadjT, .inl hadjT⟩
  by_cases ha1L : a.1 ∈ lvs hT W r x; exacts [mem_union_left _ (mem_inLA_iff.mpr ⟨ha1L,
    eq_of_leaf_adj hmax ha1L ha2W hadjG⟩), let ha2L := (of_not_not fun ha2L ↦ ha'
    (mem_active_iff.mpr ⟨haP, mem_sdiff.mpr ⟨ha1W, ha1L⟩, mem_sdiff.mpr ⟨ha2W, ha2L⟩⟩));
    mem_union_right _ (mem_outLA_iff.mpr ⟨eq_of_leaf_adj hmax ha2L ha1W hadjG.symm, ha2L⟩)]
private lemma disj_LA (v : V) : Disjoint (pA P (W \ lvs hT W r x) v) (inLA hT W r x ∪ outLA hT W r
    x) := (Finset.disjoint_left.mpr fun _ ha hleaf ↦ let ⟨_, ha1, ha2⟩ := (mem_active_iff.mp ha);
    (mem_union.mp hleaf).elim (fun hin ↦ (mem_sdiff.mp ha1).2 (mem_inLA_iff.mp hin).1) (fun hout ↦
    (mem_sdiff.mp ha2).2 (mem_outLA_iff.mp hout).2))
private lemma card_inLA (v : V) : (pA P W v ∩ inLA hT W r x).card ≤ 1 := card_le_one.mpr fun _ ha₁ _
    ha₂ ↦ (P v).in_arc_unique (mem_active_iff.mp (mem_inter.mp ha₁).1).1 (mem_active_iff.mp
    (mem_inter.mp ha₂).1).1 ((mem_inLA_iff.mp (mem_inter.mp ha₁).2).2.trans (mem_inLA_iff.mp
    (mem_inter.mp ha₂).2).2.symm)
private lemma card_outLA (v : V) : (pA P W v ∩ outLA hT W r x).card ≤ 1 := card_le_one.mpr fun _ ha₁
    _ ha₂ ↦ (P v).out_arc_unique (mem_active_iff.mp (mem_inter.mp ha₁).1).1 (mem_active_iff.mp
    (mem_inter.mp ha₂).1).1 ((mem_outLA_iff.mp (mem_inter.mp ha₁).2).1.trans (mem_outLA_iff.mp
    (mem_inter.mp ha₂).2).1.symm)
private lemma card_sA (v : V) : (pA P W v ∩ starA hT W r x).card ≤ 1 := by
  dsimp only [starA]; split_ifs; exacts [card_inLA v, card_outLA v]
private lemma card_sB (v : V) : (pA P W v ∩ starB hT W r x).card ≤ 1 := by
  dsimp only [starB]; split_ifs; exacts [card_outLA v, card_inLA v]
private lemma ex_pArc (hW : SubT hT W) (hx : x ∈ intN hT W r) (hmax : MaxD hT W r x) {v : V} (hne' :
    (pA P (W \ lvs hT W r x) v).Nonempty) {b : U × U} (hbP : b ∈ pA P W v) (hbL : b ∈ inLA hT W r x
    ∪ outLA hT W r x) : x ≠ r ∧ pArc hT r x ∈ pA P (W \ lvs hT W r x) v := by
  classical
  let W' := W \ lvs hT W r x; have hW' := isSubtree_sdiff hW hx hmax; have hxW' := (show x ∈ W' from
    mem_sdiff.mpr ⟨(mem_internal_iff.mp hx).1, fun h ↦ (mem_lvs_iff.mp h).2.ne rfl⟩)
  have hx_mem := (mem_union.mp hbL).elim (fun hin ↦ (mem_inLA_iff.mp hin).2 ▸ (P
    v).snd_mem_vertexSet_of_mem_arcSet (mem_active_iff.mp hbP).1) (fun hout ↦ (mem_outLA_iff.mp
    hout).1 ▸ (P v).fst_mem_vertexSet_of_mem_arcSet (mem_active_iff.mp hbP).1); obtain ⟨a', ha'⟩ :=
    hne'; obtain ⟨ha'P, ha'1, ha'2⟩ := mem_active_iff.mp ha'; have ha'ne := (
    hT.1.isLoopless.ne_of_adj ((P v).adj_of_mem_arcSet ha'P)); obtain ⟨u', hxu', hu'W', hu'P⟩ : ∃
    u', x ≠ u' ∧ u' ∈ W' ∧ u' ∈ (P v).vertexSet :=
    if h1 : a'.1 = x then ⟨a'.2, h1 ▸ ha'ne, ha'2, (P v).snd_mem_vertexSet_of_mem_arcSet ha'P⟩
    else ⟨a'.1, Ne.symm h1, ha'1, (P v).fst_mem_vertexSet_of_mem_arcSet ha'P⟩
  let p := hT.2.uniquePath x u'; have hnil : ¬ p.Nil := Walk.not_nil_of_ne hxu'; let z := p.snd
  have hzW' := hW'.2 x hxW' u' hu'W' z (p.getVert_mem_support 1); have hzx_c := (
    ((hT.2.adj_iff_isChild_or_isChild (o := r)).mp (p.adj_snd hnil)).resolve_left fun hxz ↦
    (mem_sdiff.mp hzW').2 (mem_lvs_iff.mpr ⟨(mem_sdiff.mp hzW').1, hxz⟩)); have hz_eq := (show
    hT.2.treeParent r x = z from hT.2.isAncestor_treeParent_of_isChild hzx_c); obtain ⟨ap, hapP,
    hapsym⟩ := (P v).exists_mem_arcSet_of_mem_uniquePath_edges hT hx_mem hu'P (s(x, z))
    (fst_snd_edge p hnil); have hapT := (P v).adj_of_mem_arcSet hapP; have hap_m := (show ap ∈ pA P
    W' v ∧ ap = pArc hT r x from (Sym2.eq_iff.mp hapsym).elim (fun ⟨h1, h2⟩ ↦ ⟨mem_active_iff.mpr
    ⟨hapP, Eq.ndrec (motive := (· ∈ W')) hxW' h1.symm, Eq.ndrec (motive := (· ∈ W')) hzW' h2.symm⟩,
    (pArc_nadj fun hzx ↦ hT.1 (h1 ▸ h2 ▸ hapT) (hz_eq ▸ hzx)).symm ▸ hz_eq.symm ▸ Prod.ext h1 h2⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨mem_active_iff.mpr ⟨hapP, Eq.ndrec (motive := (· ∈ W')) hzW' h1.symm, Eq.ndrec
    (motive := (· ∈ W')) hxW' h2.symm⟩, (pArc_adj (hz_eq.symm ▸ h1 ▸ h2 ▸ hapT)).symm ▸ hz_eq.symm ▸
    Prod.ext h1 h2⟩)); exact ⟨hzx_c.ne_root, hap_m.2 ▸ hap_m.1⟩
private lemma disj_sA (hW : SubT hT W) (hx : x ∈ intN hT W r) (hmax : MaxD hT W r x) {v : V} (hne' :
    (pA P (W \ lvs hT W r x) v).Nonempty) : pA P W v ∩ starA hT W r x = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]; intro b hb; obtain ⟨hbP, hbA⟩ := mem_inter.mp hb; have hbL := (
    show b ∈ inLA hT W r x ∪ outLA hT W r x from sA_u_sB hT W r x ▸ mem_union_left _ hbA)
  obtain ⟨hxr, hapW'⟩ := ex_pArc hW hx hmax hne' hbP hbL; have hne_ab := (show pArc hT r x ≠ b from
    fun h ↦ Finset.disjoint_left.mp (disj_LA v) (h ▸ hapW') hbL); dsimp only [starA] at hbA
  split_ifs at hbA with hcond
  · exact hne_ab ((P v).in_arc_unique (mem_active_iff.mp hapW').1 (mem_active_iff.mp hbP).1
      ((congrArg Prod.snd (pArc_adj hcond.2)).trans (mem_inLA_iff.mp hbA).2.symm))
  · exact hne_ab ((P v).out_arc_unique (mem_active_iff.mp hapW').1 (mem_active_iff.mp hbP).1
      ((congrArg Prod.fst (pArc_nadj fun h ↦ hcond ⟨hxr, h⟩)).trans (mem_outLA_iff.mp hbA).1.symm))
private lemma mem_pArc_of_starB (hW : SubT hT W) (hx : x ∈ intN hT W r) (hmax : MaxD hT W r x) {v :
    V} (hne' : (pA P (W \ lvs hT W r x) v).Nonempty) (hB : (pA P W v ∩ starB hT W r x).Nonempty) :
    pArc hT r x ∈ pA P (W \ lvs hT W r x) v := (let ⟨_, hb⟩ := (hB); (ex_pArc hW hx hmax hne'
    (mem_inter.mp hb).1 (sA_u_sB hT W r x ▸ mem_union_right _ (mem_inter.mp hb).2)).2)
private def pLoc (hT : T.IsOrientedTree) (P : V → DTP T) (W : Finset U) (r x : U) (S : Finset V) :
    Finset V := S.filter fun v ↦ pA P (W \ lvs hT W r x) v = ∅
private def pRst (hT : T.IsOrientedTree) (P : V → DTP T) (W : Finset U) (r x : U) (S : Finset V) :
    Finset V := S.filter fun v ↦ (pA P (W \ lvs hT W r x) v).Nonempty
private lemma act_emp_le1 (hT : T.IsOrientedTree) (hcard : W.card ≤ 1) (v : V) : pA P W v = ∅ :=
    (eq_empty_iff_forall_notMem.mpr fun a ha ↦ let ⟨haP, ha1, ha2⟩ := (mem_active_iff.mp ha);
    (hT.1.isLoopless.ne_of_adj ((P v).adj_of_mem_arcSet haP)) (card_le_one.mp hcard a.1 ha1 a.2
    ha2))
variable [DecidableEq V]
private def pM0 (hT : T.IsOrientedTree) (P : V → DTP T) (l : (U × U) → LinearOrder V) (W : Finset U)
    (r x : U) (S : Finset V) : Finset V := bM (pLoc hT P W r x S) (pA P W) (starA hT W r x) (starB
    hT W r x) l ∅
private def pNxt (hT : T.IsOrientedTree) (P : V → DTP T) (l : (U × U) → LinearOrder V) (W : Finset
    U) (r x : U) (S : Finset V) : Finset V := by classical exact ((pRst hT P W r x S).filter fun v ↦
    ∀ b ∈ pA P W v ∩ starB hT W r x, ∀ u₀ ∈ lC (pLoc hT P W r x S) (pA P W) b ∩ pM0 hT P l W r x S,
    (l b).lt u₀ v)
private def pRI (hT : T.IsOrientedTree) (P : V → DTP T) (l : (U × U) → LinearOrder V) (W : Finset U)
    (r x : U) (S K' : Finset V) : Finset V := by classical exact (let K'_B := (K'.filter fun v ↦ (pA
    P W v ∩ starB hT W r x).Nonempty); if hKB : K'_B.Nonempty then let vs := (Classical.choose hKB);
    let bs := (Classical.choose (mem_filter.mp (Classical.choose_spec hKB)).2); cI (pLoc hT P W r x
    S) (pA P W) bs l vs else ∅)
private def pCmb (hT : T.IsOrientedTree) (P : V → DTP T) (l : (U × U) → LinearOrder V) (W : Finset
    U) (r x : U) (S : Finset V) (rr : Finset V × ℕ) : Finset V × ℕ := by classical exact ((rr.1 ∪ bM
    (pLoc hT P W r x S) (pA P W) (starA hT W r x) (starB hT W r x) l (pRI hT P l W r x S rr.1), if
    (rr.1.filter fun v ↦ (pA P W v ∩ starB hT W r x).Nonempty).Nonempty then rr.2 + 2 * (pLoc hT P W
    r x S).card else rr.2 + (pLoc hT P W r x S).card))
private def IsPeelK (P : V → DTP T) (l : (U × U) → LinearOrder V) (W : Finset U) (S K : Finset V) :
    Prop := K ⊆ S ∧ (∀ v₁ ∈ K, ∀ v₂ ∈ K, v₁ ≠ v₂ → Disjoint (pA P W v₁) (pA P W v₂)) ∧ ∀ u ∈ S, u ∉
    K → ∃ w ∈ K, ∃ c ∈ pA P W u ∩ pA P W w, (l c).lt u w
private lemma pCmb_spec {l : (U × U) → LinearOrder V} (hWs : SubT hT W) (hx : x ∈ intN hT W r) (hmax
    : MaxD hT W r x) {S : Finset V} {rr : Finset V × ℕ} (hK' : IsPeelK P l (W \ lvs hT W r x) (pNxt
    hT P l W r x S) rr.1) : IsPeelK P l W S (pCmb hT P l W r x S rr).1 := by
  classical
  obtain ⟨hKs, hKd, hKa⟩ := hK'; let K := (pCmb hT P l W r x S rr).1; let W' := W \ lvs hT W r x
  let Vl := pLoc hT P W r x S; let E := pA P W; let A := starA hT W r x; let B := starB hT W r x
  let Ri := pRI hT P l W r x S rr.1; let M := bM Vl E A B l Ri; have hEl := (show ∀ u ∈ Vl, E u ⊆ A
    ∪ B from fun u hu a ha ↦ sA_u_sB hT W r x ▸ mem_LA_sdiff hmax ha ((mem_filter.mp hu).2 ▸
    notMem_empty a)); have hE_A : ∀ u ∈ Vl, (E u ∩ A).card ≤ 1 := fun u _ ↦ card_sA u
  have hE_B : ∀ u ∈ Vl, (E u ∩ B).card ≤ 1 := fun u _ ↦ card_sB u; have hEr := (show ∀ v ∈ pRst hT P
    W r x S, ∀ c ∈ E v, c ∈ pA P W' v ∨ c ∈ E v ∩ B from fun v hv c hc ↦ or_iff_not_imp_left.mpr fun
    hcW' ↦ mem_inter.mpr ⟨hc, (mem_union.mp (sA_u_sB hT W r x ▸ mem_LA_sdiff hmax hc
    hcW')).resolve_left fun hcA ↦ notMem_empty c (disj_sA hWs hx hmax (mem_filter.mp hv).2 ▸
    mem_inter.mpr ⟨hc, hcA⟩)⟩); let K'_B := rr.1.filter fun v ↦ (E v ∩ B).Nonempty; have hKB1 := (
    show ∀ v₁ ∈ K'_B, ∀ v₂ ∈ K'_B, v₁ = v₂ from fun v₁ hv₁ v₂ hv₂ ↦ of_not_not fun hne ↦
    Finset.disjoint_left.mp (hKd v₁ (mem_filter.mp hv₁).1 v₂ (mem_filter.mp hv₂).1 hne)
    (mem_pArc_of_starB hWs hx hmax (mem_filter.mp (mem_filter.mp (hKs (mem_filter.mp hv₁).1)).1).2
    (mem_filter.mp hv₁).2) (mem_pArc_of_starB hWs hx hmax (mem_filter.mp (mem_filter.mp (hKs
    (mem_filter.mp hv₂).1)).1).2 (mem_filter.mp hv₂).2)); have hK'_S := (hKs.trans ((filter_subset _
    _).trans (filter_subset _ _))); have hsub_W' := (show ∀ v, pA P W' v ⊆ E v from fun _ _ ha ↦
    mem_active_iff.mpr ⟨(mem_active_iff.mp ha).1, (mem_sdiff.mp (mem_active_iff.mp ha).2.1).1,
    (mem_sdiff.mp (mem_active_iff.mp ha).2.2).1⟩)
  have hM_spec : Disjoint Ri (aO Vl E B) ∧ (∀ w₁ ∈ rr.1, ∀ c ∈ E w₁ ∩ B, ∀ w₂ ∈ M, c ∉ E w₂) ∧ (∀ u
    ∈ Ri, ∃ w ∈ K, ∃ c ∈ E u ∩ E w, (l c).lt u w) ∧ ∀ b, ∀ u₀ ∈ lC Vl E b ∩ pM0 hT P l W r x S, b ∈
    B → ∃ w ∈ K, b ∈ E w ∧ (l b).le u₀ w := by
    dsimp only [K, pCmb, M, Ri, pRI]; split_ifs with hKB
    · let vs := Classical.choose hKB; have hvm := Classical.choose_spec hKB; let bs := (
        Classical.choose (mem_filter.mp hvm).2); have hbm := (Classical.choose_spec (mem_filter.mp
        hvm).2); obtain ⟨hbEv, hbB'⟩ := mem_inter.mp hbm; have hvK' := (mem_filter.mp hvm).1
      have hvd := (mem_filter.mp (hKs hvK')).2 bs hbm; obtain ⟨_, hbf, hcm⟩ :=
        bipartiteLocalMatching_cutoff hE_B hbB' hvd; refine ⟨disj_cutoff hbB' l vs, fun w₁ hw₁ c hcB
        w₂ hw₂ hcw₂ ↦ eq_empty_iff_forall_notMem.mp hbf w₂ (mem_inter.mpr ⟨mem_loc.mpr ⟨match_sub
        hw₂, Eq.ndrec (motive := (· ∈ E w₂)) hcw₂ (card_le_one.mp (card_sB vs) c (hKB1 w₁
        (mem_filter.mpr ⟨hw₁, ⟨c, hcB⟩⟩) vs hvm ▸ hcB) bs hbm)⟩, hw₂⟩), fun u huInit ↦ ⟨vs,
        mem_union_left _ hvK', bs, mem_inter.mpr ⟨(mem_loc.mp (mem_cutoff_iff.mp huInit).1).2,
        hbEv⟩, (mem_cutoff_iff.mp huInit).2⟩, fun b u₀ hu₀ hbB ↦ ?_⟩; by_cases hbb : b = bs
      exacts [⟨vs, mem_union_left _ hvK', hbb.symm ▸ hbEv, hbb.symm ▸ @le_of_lt V (l bs).toPreorder
        _ _ (hvd u₀ (hbb ▸ hu₀))⟩, let ⟨u₁, hu₁, hle⟩ := (hcm b hbB hbb u₀ hu₀); ⟨u₁,
        mem_union_right _ (mem_inter.mp hu₁).2, (mem_loc.mp (mem_inter.mp hu₁).1).2, hle⟩]
    · exact ⟨disjoint_empty_left _, fun w₁ hw₁ c hcB _ _ _ ↦ hKB ⟨w₁, mem_filter.mpr ⟨hw₁, ⟨c,
        hcB⟩⟩⟩, fun u hu ↦ (notMem_empty u hu).elim, fun b u₀ hu₀ _ ↦ ⟨u₀, mem_union_right _
        (mem_inter.mp hu₀).2, (mem_loc.mp (mem_inter.mp hu₀).1).2, @le_refl V (l b).toPreorder _⟩⟩
  obtain ⟨hdI, hnoB, hIa, hM0_le⟩ := hM_spec; refine ⟨union_subset hK'_S (match_sub.trans
    (filter_subset _ _)), fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, fun u huS huK ↦ ?_⟩
  · rw [Finset.disjoint_left]; intro c hc₁ hc₂; have hcr := (show ∀ {w₁ w₂ : V}, w₁ ∈ rr.1 → w₂ ∈ M
      → c ∈ E w₁ → c ∈ E w₂ → False from fun hw₁ hw₂ hcw₁ hcw₂ ↦ (hEr _ (mem_filter.mp (hKs hw₁)).1
      c hcw₁).elim (fun hcW' ↦ Finset.disjoint_left.mp (disj_LA _) hcW' (sA_u_sB hT W r x ▸ hEl _
      (match_sub hw₂) hcw₂)) (fun hcB ↦ hnoB _ hw₁ c hcB _ hw₂ hcw₂)); rcases mem_union.mp hv₁ with
      hv₁K' | hv₁M <;> rcases mem_union.mp hv₂ with hv₂K' | hv₂M
    · rcases hEr v₁ (mem_filter.mp (hKs hv₁K')).1 c hc₁ with hc₁W' | hc₁B <;>
        rcases hEr v₂ (mem_filter.mp (hKs hv₂K')).1 c hc₂ with hc₂W' | hc₂B
      exacts [Finset.disjoint_left.mp (hKd v₁ hv₁K' v₂ hv₂K' hne) hc₁W' hc₂W',
        Finset.disjoint_left.mp (disj_LA v₁) hc₁W' (sA_u_sB hT W r x ▸ mem_union_right _
        (mem_inter.mp hc₂B).2), Finset.disjoint_left.mp (disj_LA v₂) hc₂W' (sA_u_sB hT W r x ▸
        mem_union_right _ (mem_inter.mp hc₁B).2), hne (hKB1 v₁ (mem_filter.mpr ⟨hv₁K', ⟨c, hc₁B⟩⟩)
        v₂ (mem_filter.mpr ⟨hv₂K', ⟨c, hc₂B⟩⟩))]
    exacts [hcr hv₁K' hv₂M hc₁ hc₂, hcr hv₂K' hv₁M hc₂ hc₁, hne
      (bipartiteLocalMatching_subsingleton_locClique hE_B (hEl v₁ (match_sub hv₁M) hc₁)
      (mem_inter.mpr ⟨mem_loc.mpr ⟨match_sub hv₁M, hc₁⟩, hv₁M⟩) (mem_inter.mpr ⟨mem_loc.mpr
      ⟨match_sub hv₂M, hc₂⟩, hv₂M⟩))]
  · have huK' : u ∉ rr.1 := fun h ↦ huK (mem_union_left _ h); have huM := (show u ∉ M from fun h ↦
      huK (mem_union_right _ h)); by_cases hu_W' : (pA P W' u).Nonempty
    · have hur : u ∈ pRst hT P W r x S := mem_filter.mpr ⟨huS, hu_W'⟩; by_cases hu_S' : u ∈ pNxt hT
        P l W r x S
      · obtain ⟨w, hwK', c, hc, hlt⟩ := hKa u hu_S' huK'; exact ⟨w, mem_union_left _ hwK', c,
          mem_inter.mpr ⟨hsub_W' u (mem_inter.mp hc).1, hsub_W' w (mem_inter.mp hc).2⟩, hlt⟩
      · have hex_b : ∃ b ∈ E u ∩ B, ∃ u₀ ∈ lC Vl E b ∩ pM0 hT P l W r x S, ¬ (l b).lt u₀ u :=
          of_not_not fun hno ↦ hu_S' (mem_filter.mpr ⟨hur, fun b hb u₀ hu₀ ↦ of_not_not fun hnlt ↦
          hno ⟨b, hb, u₀, hu₀, hnlt⟩⟩); obtain ⟨b, hb_u, u₀, hu₀, hnlt⟩ := hex_b; obtain ⟨hbu, hbB⟩
          := mem_inter.mp hb_u; have hune0 := (show u ≠ u₀ from fun h ↦ not_nonempty_empty
          ((mem_filter.mp (mem_loc.mp (mem_inter.mp hu₀).1).1).2 ▸ h ▸ hu_W'))
        let _ : LinearOrder V := l b; have hult0 := lt_of_le_of_ne (le_of_not_gt hnlt) hune0
        obtain ⟨w, hwK, hbw, hu₀w_le⟩ := hM0_le b u₀ hu₀ hbB; exact ⟨w, hwK, b, mem_inter.mpr ⟨hbu,
          hbw⟩, lt_of_lt_of_le hult0 hu₀w_le⟩
    · have hul : u ∈ Vl := mem_filter.mpr ⟨huS, not_nonempty_iff_eq_empty.mp hu_W'⟩
      by_cases hu_Init : u ∈ Ri; exacts [hIa u hu_Init, let ⟨w, hwM, c, hc, hlt⟩ :=
        (bipartiteLocalMatching_absorbs hE_A hdI hul huM hu_Init); ⟨w, mem_union_right _ hwM, c, hc,
        hlt⟩]
/-- Recursive tree-star peeling algorithm returning a kernel `K` and its step count on `W`. -/
def treePeelKernelAux (hT : T.IsOrientedTree) (P : V → DTP T) (l : (U × U) → LinearOrder V) (W :
    Finset U) (S : Finset V) : Finset V × ℕ := by classical exact (if hW : SubT hT W ∧ 2 ≤ W.card
    then pCmb hT P l W (pRt hW.1) (pNd hW.1 hW.2) S (treePeelKernelAux hT P l (W \ lvs hT W (pRt
    hW.1) (pNd hW.1 hW.2)) (pNxt hT P l W (pRt hW.1) (pNd hW.1 hW.2) S)) else (∅, 0))
termination_by W.card
decreasing_by exact sdiff_leaves_lt ((pNd_mem hW.1 hW.2).1)
private abbrev tPK := treePeelKernelAux (U := U) (V := V) (T := T)
/-- The reject-step iteration count of `treePeelKernelAux` is `≤ 2 * W.card * Fintype.card V`. -/
theorem treePeelKernelAux_steps_le [Fintype V] (hT : T.IsOrientedTree) (P : V → DTP T) (l : (U × U)
    → LinearOrder V) (W : Finset U) (S : Finset V) : (treePeelKernelAux hT P l W S).2 ≤ 2 * W.card *
    Fintype.card V := by
  classical
  induction hcard : W.card using Nat.strong_induction_on generalizing W S with
  | ind k ih =>
    rw [treePeelKernelAux]; split_ifs with hW
    · let r := pRt hW.1; let x := pNd hW.1 hW.2; let W' := W \ lvs hT W r x; let S' := (pNxt hT P l
        W r x S); have hlt : W'.card < k := hcard ▸ sdiff_leaves_lt ((pNd_mem hW.1 hW.2).1)
      have hrec := ih W'.card hlt W' S' rfl; have hv := card_le_univ (pLoc hT P W r x S)
      have hstep : (pCmb hT P l W r x S (tPK hT P l W' S')).2 ≤ (tPK hT P l W' S').2 + 2 *
        Fintype.card V := by dsimp only [pCmb]; split_ifs <;> omega
      have hmul : 2 * W'.card * Fintype.card V + 2 * Fintype.card V ≤ 2 * k * Fintype.card V :=
        (Nat.add_mul (2 * W'.card) 2 (Fintype.card V)).symm ▸ Nat.mul_le_mul_right _ (by omega)
      exact hstep.trans ((Nat.add_le_add_right hrec _).trans hmul)
    · simp
/-- Invariant of `treePeelKernelAux`: `K ⊆ S` is pairwise arc-disjoint and absorbing on `W`. -/
theorem treePeelKernelAux_spec (hT : T.IsOrientedTree) (P : V → DTP T) (l : (U × U) → LinearOrder V)
    (hWs : SubT hT W) {S : Finset V} (hS : ∀ v ∈ S, (activePathArcs P W v).Nonempty) : (let K :=
    ((treePeelKernelAux hT P l W S).1); K ⊆ S ∧ (∀ v₁ ∈ K, ∀ v₂ ∈ K, v₁ ≠ v₂ → Disjoint
    (activePathArcs P W v₁) (activePathArcs P W v₂)) ∧ ∀ u ∈ S, u ∉ K → ∃ w ∈ K, ∃ c ∈
    activePathArcs P W u ∩ activePathArcs P W w, @LT.lt V (l c).toLT u w) := by
  classical
  induction hcard : W.card using Nat.strong_induction_on generalizing W S with
  | ind k ih =>
    intro K; dsimp only [K]; rw [treePeelKernelAux]; split_ifs with hW
    · let r := pRt hW.1; let x := pNd hW.1 hW.2; let W' := W \ lvs hT W r x; let S' := (pNxt hT P l
        W r x S); have hlt : W'.card < k := hcard ▸ sdiff_leaves_lt ((pNd_mem hW.1 hW.2).1)
      have hW's := isSubtree_sdiff hWs ((pNd_mem hW.1 hW.2).1) ((pNd_mem hW.1 hW.2).2)
      have hS'n : ∀ v ∈ S', (pA P W' v).Nonempty := fun v hv ↦ (mem_filter.mp (mem_filter.mp
        hv).1).2; exact pCmb_spec hWs ((pNd_mem hW.1 hW.2).1) ((pNd_mem hW.1 hW.2).2) (ih W'.card
        hlt hW's hS'n rfl)
    · have hcard1 : W.card ≤ 1 := Nat.le_of_not_lt fun h2 ↦ hW ⟨hWs, h2⟩; have hS_emp := (show S = ∅
        from eq_empty_iff_forall_notMem.mpr fun v hv ↦ (hS v hv).elim fun a ha ↦ notMem_empty a
        (act_emp_le1 hT hcard1 v ▸ ha)); exact ⟨empty_subset S, fun _ h ↦ (notMem_empty _ h).elim,
        fun u hu _ ↦ (notMem_empty u (hS_emp ▸ hu)).elim⟩
/-- Constructive polynomial-time kernel algorithm for a clique-acyclic super-orientation `D`. -/
def computeDEGraphKernel [Fintype U] [Fintype V] (hT : T.IsOrientedTree) (P : V → DTP T) {G :
    SimpleGraph V} {D : Digraph V} (hG : G = aIG T P) (hD : CASO D G) : Finset V := (univ.filter fun
    v ↦ (P v).arcFinset = ∅) ∪ (tPK hT P (aLO hG hD) univ (univ.filter fun v ↦ (P
    v).arcFinset.Nonempty)).1
/-- The total number of fixed-point reject-step iterations executed by `computeDEGraphKernel`. -/
def deGraphKernelSteps [Fintype U] [Fintype V] (hT : T.IsOrientedTree) (P : V → DTP T) {G :
    SimpleGraph V} {D : Digraph V} (hG : G = aIG T P) (hD : CASO D G) : ℕ := (tPK hT P (aLO hG hD)
    univ (univ.filter fun v ↦ (P v).arcFinset.Nonempty)).2
/-- The reject-step count of `computeDEGraphKernel` is `≤ 2 * Fintype.card U * Fintype.card V`. -/
theorem deGraphKernelSteps_le [Fintype U] [Fintype V] (hT : T.IsOrientedTree) (P : V → DTP T) {G :
    SimpleGraph V} {D : Digraph V} (hG : G = aIG T P) (hD : CASO D G) : deGraphKernelSteps hT P hG
    hD ≤ 2 * Fintype.card U * Fintype.card V := treePeelKernelAux_steps_le hT P (aLO hG hD) univ
    (univ.filter fun v ↦ (P v).arcFinset.Nonempty)
/-- The subset `computeDEGraphKernel hT P hG hD` is a kernel (`IsDigraphKernel`) of `D`. -/
theorem isDigraphKernel_computeDEGraphKernel [Fintype U] [Fintype V] (hT : T.IsOrientedTree) (P : V
    → DTP T) {G : SimpleGraph V} {D : Digraph V} (hG : G = aIG T P) (hD : CASO D G) :
    IsDigraphKernel D (computeDEGraphKernel hT P hG hD : Set V) := by
  have hU_sub : SubT hT (univ : Finset U) := ⟨univ_nonempty_iff.mpr hT.2.connected.nonempty, fun _ _
    _ _ _ _ ↦ mem_univ _⟩; let S₀ : Finset V := univ.filter fun v ↦ (P v).arcFinset.Nonempty
  have hS₀ : ∀ v ∈ S₀, (activePathArcs P univ v).Nonempty := fun v hv ↦ activePathArcs_univ P v ▸
    (mem_filter.mp hv).2; obtain ⟨_, hK_disj, hK_abs⟩ := treePeelKernelAux_spec hT P (aLO hG hD)
    hU_sub hS₀; let K₀ := (tPK hT P (aLO hG hD) univ S₀).1; refine ⟨?_, ?_⟩
  · rw [isUndirectedStableSet_iff, hD.1.2]; intro v₁ hv₁ v₂ hv₂ hne hadj; rw [hG] at hadj
    obtain ⟨_, a, ha₁, ha₂⟩ := hadj; have ha₁F := (P v₁).mem_arcFinset_iff.mpr ha₁; have ha₂F := ((P
      v₂).mem_arcFinset_iff.mpr ha₂); have hv₁K₀ := ((mem_union.mp hv₁).resolve_left fun hiso ↦
      notMem_empty a ((mem_filter.mp hiso).2 ▸ ha₁F)); have hv₂K₀ := ((mem_union.mp
      hv₂).resolve_left fun hiso ↦ notMem_empty a ((mem_filter.mp hiso).2 ▸ ha₂F))
    exact Finset.disjoint_left.mp (activePathArcs_univ P v₁ ▸ activePathArcs_univ P v₂ ▸ hK_disj v₁
      hv₁K₀ v₂ hv₂K₀ hne) ha₁F ha₂F
  · intro u huK; have hu_ni := (nonempty_iff_ne_empty.mpr fun hemp ↦ huK (mem_coe.mpr
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ u, hemp⟩)))); have hu_S₀ := (show u ∈ S₀ from
      mem_filter.mpr ⟨mem_univ u, hu_ni⟩); have huK0 := (show u ∉ K₀ from fun h ↦ huK (mem_coe.mpr
      (mem_union_right _ h))); obtain ⟨w, hwK₀, c, hc, hlt⟩ := hK_abs u hu_S₀ huK0
    rw [activePathArcs_univ, activePathArcs_univ, mem_inter, DirectedTreePath.mem_arcFinset_iff,
      DirectedTreePath.mem_arcFinset_iff] at hc; exact ⟨w, mem_coe.mpr (mem_union_right _ hwK₀),
      adj_of_arcLinearOrder_lt hG hD hc.1 hc.2 hlt⟩
/-- The subset `computeDEGraphKernel hT P hG hD` satisfies `D.IsKernelSet`. -/
theorem isKernelSet_computeDEGraphKernel [Fintype U] [Fintype V] (hT : T.IsOrientedTree) (P : V →
    DTP T) {G : SimpleGraph V} {D : Digraph V} (hG : G = aIG T P) (hD : CASO D G) : D.IsKernelSet
    (computeDEGraphKernel hT P hG hD : Set V) := (isDigraphKernel_iff_isKernelSet hD.1.1).mp
    (isDigraphKernel_computeDEGraphKernel hT P hG hD)
/-- **Pass-Lanneau, Igarashi, and Meunier Kernel Theorem**. -/
theorem exists_polyTime_kernel_of_isCliqueAcyclicSuperOrientation_of_isDEGraphOf [Fintype U]
    [Fintype V] {G : SimpleGraph V} {D : Digraph V} (hDE : IsDEGraphOf G T P) (hD : CASO D G) :
    D.IsKernelSet (computeDEGraphKernel hDE.1 P hDE.2 hD : Set V) ∧ IsDigraphKernel D
    (computeDEGraphKernel hDE.1 P hDE.2 hD : Set V) ∧ deGraphKernelSteps hDE.1 P hDE.2 hD ≤ 2 *
    Fintype.card U * Fintype.card V := ⟨isKernelSet_computeDEGraphKernel hDE.1 P hDE.2 hD,
    isDigraphKernel_computeDEGraphKernel hDE.1 P hDE.2 hD, deGraphKernelSteps_le hDE.1 P hDE.2 hD⟩
end TreeStarPeeling
/-- **Pass-Lanneau, Igarashi, and Meunier Kernel Theorem**. -/
theorem exists_polyTime_kernel_of_isCliqueAcyclicSuperOrientation_of_isDEGraph.{u} {V : Type u}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : Digraph V} (hG : IsDEGraph G) (hD : CASO D
    G) : ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U) (T : Digraph U) (hT : T.IsOrientedTree)
    (P : V → DTP T) (hGP : G = aIG T P), D.IsKernelSet (computeDEGraphKernel hT P hGP hD : Set V) ∧
    IsDigraphKernel D (computeDEGraphKernel hT P hGP hD : Set V) ∧ deGraphKernelSteps hT P hGP hD ≤
    2 * Fintype.card U * Fintype.card V := (let ⟨U, hfinU, T, hT, P, hGP⟩ := (hG); let _ := (hfinU);
    let _ := (Classical.typeDecidableEq U); ⟨U, hfinU, inferInstance, T, hT, P, hGP,
    isKernelSet_computeDEGraphKernel hT P hGP hD, isDigraphKernel_computeDEGraphKernel hT P hGP hD,
    deGraphKernelSteps_le hT P hGP hD⟩)
/-- Every clique-acyclic super-orientation `D` of a finite DE graph `G` admits a kernel. -/
theorem exists_isKernelSet_of_isCliqueAcyclicSuperOrientation_of_isDEGraph.{u} {V : Type u} [Finite
    V] {G : SimpleGraph V} {D : Digraph V} (hG : IsDEGraph G) (hD : CASO D G) : ∃ K : Set V,
    D.IsKernelSet K ∧ IsDigraphKernel D K := (let _ := (Fintype.ofFinite V); let _ :=
    (Classical.typeDecidableEq V); let ⟨_, _, _, _, hT, P, hGP, hK₁, hK₂, _⟩ :=
    (exists_polyTime_kernel_of_isCliqueAcyclicSuperOrientation_of_isDEGraph hG hD);
    ⟨(computeDEGraphKernel hT P hGP hD : Set V), hK₁, hK₂⟩)
end Papers.arxiv_2608_24728
