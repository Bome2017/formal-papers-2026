module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2607_06968.Geometry
public import Papers.arxiv_2607_06968.Layering

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith

/-!
# Linear Layouts, Crossing Counts, Markov Decomposition, and Arc Diagrams (Styles 2 and 4)

This module develops the shared crossing-counting infrastructure and formalizes layer-respecting
arc diagrams (Styles 2 and 4) from Sections 2.2 and 3.1 of Chiu, Eppstein, Goodrich, and Liu,
*Layer-Respecting Linear Graph Layouts* (`arXiv:2607.06968`,
`main.tex`).

## Main definitions

- `unorderedPairCount`, `withinPairCount`, `betweenPairCount`: unordered and cross-layer pair
  counters for symmetric relations.
- `IsLayerRespecting`, `LayerOrdering`, `linearLayoutOfLayerOrdering`, `inducedLayerOrdering`:
  bijection between layer-respecting linear layouts and per-layer vertex permutations.
- `Layering.edgeMaxLayer`, `Layering.edgeMinLayer`, `Layering.edgeIsIntralayer`,
  `Layering.layerEdgeFinset`: layer-indexed edge partition.
- `geomEdgeCrosses`, `geometricCrossingCount`, `arcCombCrosses`, `arcCombCrossings`,
  `layeredCombCrosses`, `layeredCombCrossings`, `cylindricCombCrosses`, `cylindricCombCrossings`:
  geometric and combinatorial crossing predicates and counts for all five drawing styles.
- `Style2Drawing`, `Style4Drawing`, `mkStyle2Drawing`, `mkStyle4Drawing`: layer-respecting arc
  diagrams with arcs above the line (Style 2) or above and below the line (Style 4).

## Main results

- `unorderedPairCount_markov_decomp`: exact layer-by-layer additive decomposition for any
  symmetric irreflexive relation with layer-distance locality `≤ 1`.
- `Layering.card_layerEdgeFinset_le`: at most `w.choose 2 + w^2` edges are introduced at each layer.
- `Style2Drawing.crossings_eq_comb`, `Style4Drawing.crossings_eq_comb`: geometric crossing counts
  for Styles 2 and 4 equal their combinatorial crossing counts (via Lemma 3).
-/

public section

namespace Papers.arxiv_2607_06968

/-! ### Unordered pair counting and Markov layer decomposition -/

section UnorderedPairCount

/-- Count of unordered pairs `{a, b}` of elements of `α` satisfying a symmetric relation `R`. -/
noncomputable def unorderedPairCount {α : Type*} [Fintype α]
    (R : α → α → Prop) (hsymm : Std.Symm R) : ℕ := by
  classical
  exact (Finset.univ.filter (Sym2.lift ⟨R, fun a b ↦
    propext ⟨fun h ↦ hsymm.symm _ _ h, fun h ↦ hsymm.symm _ _ h⟩⟩)).card

/-- Ordered-pair count `2 * unorderedPairCount R` equals the number of ordered pairs `(a, b)`
satisfying an irreflexive symmetric relation `R`. -/
theorem two_mul_unorderedPairCount {α : Type*} [Fintype α]
    (R : α → α → Prop) (hsymm : Std.Symm R) (hirr : Std.Irrefl R) :
    2 * unorderedPairCount R hsymm =
      by
        classical
        exact ((Finset.univ : Finset (α × α)).filter (fun p ↦ R p.1 p.2)).card := by
  classical
  unfold unorderedPairCount
  let P : Sym2 α → Prop := Sym2.lift ⟨R, fun a b ↦
    propext ⟨fun h ↦ hsymm.symm _ _ h, fun h ↦ hsymm.symm _ _ h⟩⟩
  let S : Finset (Sym2 α) := Finset.univ.filter P
  let T : Finset (α × α) := Finset.univ.filter (fun p ↦ R p.1 p.2)
  have hfiber : ∀ e ∈ S, (T.filter (fun p ↦ s(p.1, p.2) = e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : R a b := by
        simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk] at he
        exact he
      have hne : a ≠ b := fun h ↦ by subst h; exact hirr.irrefl a hab
      have heq : T.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hsymm.symm _ _ hab, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq, Finset.card_pair]
      intro hpair
      exact hne (Prod.mk.inj hpair).1
  have hmaps : ∀ p ∈ T, s(p.1, p.2) ∈ S := by
    intro ⟨a, b⟩ hp
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk]
    exact hp
  have hcard := Finset.card_eq_sum_card_fiberwise (f := fun p : α × α ↦ s(p.1, p.2)) hmaps
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hcard
  exact hcard.symm

/-- Congruence of `unorderedPairCount` under pointwise equivalence of relations. -/
theorem unorderedPairCount_congr {α : Type*} [Fintype α]
    {R₁ R₂ : α → α → Prop} (h₁ : Std.Symm R₁) (h₂ : Std.Symm R₂)
    (heq : ∀ a b, R₁ a b ↔ R₂ a b) :
    unorderedPairCount R₁ h₁ = unorderedPairCount R₂ h₂ := by
  classical
  unfold unorderedPairCount
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b => simp [heq a b]

/-- Within-layer unordered pair count on a subset `s : Finset α`. -/
noncomputable def withinPairCount {α : Type*} [Fintype α]
    (s : Finset α) (R : α → α → Prop) (hsymm : Std.Symm R) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Sym2 α ↦
    Sym2.lift ⟨fun a b ↦ a ∈ s ∧ b ∈ s ∧ R a b, fun a b ↦ propext ⟨fun ⟨ha, hb, hr⟩ ↦
      ⟨hb, ha, hsymm.symm _ _ hr⟩, fun ⟨hb, ha, hr⟩ ↦ ⟨ha, hb, hsymm.symm _ _ hr⟩⟩⟩ e)).card

/-- Between-layer ordered pair count across two subsets `s₁, s₂ : Finset α`. -/
noncomputable def betweenPairCount {α : Type*} (s₁ s₂ : Finset α) (R : α → α → Prop) : ℕ := by
  classical
  exact ((s₁ ×ˢ s₂).filter (fun p ↦ R p.1 p.2)).card

theorem two_mul_withinPairCount {α : Type*} [Fintype α]
    (s : Finset α) (R : α → α → Prop) (hsymm : Std.Symm R) (hirr : Std.Irrefl R) :
    2 * withinPairCount s R hsymm =
      by
        classical
        exact ((s ×ˢ s).filter (fun p ↦ R p.1 p.2)).card := by
  classical
  have hsymm' : Std.Symm (fun a b ↦ a ∈ s ∧ b ∈ s ∧ R a b) :=
    ⟨fun _ _ ⟨ha, hb, hr⟩ ↦ ⟨hb, ha, hsymm.symm _ _ hr⟩⟩
  have hirr' : Std.Irrefl (fun a b ↦ a ∈ s ∧ b ∈ s ∧ R a b) :=
    ⟨fun a ⟨_, _, hr⟩ ↦ hirr.irrefl a hr⟩
  have h := two_mul_unorderedPairCount (fun a b ↦ a ∈ s ∧ b ∈ s ∧ R a b) hsymm' hirr'
  have hsame : withinPairCount s R hsymm =
      unorderedPairCount (fun a b ↦ a ∈ s ∧ b ∈ s ∧ R a b) hsymm' := rfl
  rw [hsame, h]
  congr 1
  ext ⟨a, b⟩
  simp [Finset.mem_product, and_assoc]

theorem withinPairCount_congr {α : Type*} [Fintype α] (s : Finset α)
    {R₁ R₂ : α → α → Prop} (h₁ : Std.Symm R₁) (h₂ : Std.Symm R₂)
    (heq : ∀ a ∈ s, ∀ b ∈ s, R₁ a b ↔ R₂ a b) :
    withinPairCount s R₁ h₁ = withinPairCount s R₂ h₂ := by
  classical
  unfold withinPairCount
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk]
      constructor
      · rintro ⟨ha, hb, h⟩; exact ⟨ha, hb, (heq a ha b hb).mp h⟩
      · rintro ⟨ha, hb, h⟩; exact ⟨ha, hb, (heq a ha b hb).mpr h⟩

theorem betweenPairCount_congr {α : Type*} (s₁ s₂ : Finset α)
    {R₁ R₂ : α → α → Prop} (heq : ∀ a ∈ s₁, ∀ b ∈ s₂, R₁ a b ↔ R₂ a b) :
    betweenPairCount s₁ s₂ R₁ = betweenPairCount s₁ s₂ R₂ := by
  classical
  unfold betweenPairCount
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨⟨ha, hb⟩, (heq a ha b hb).mp h⟩
  · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨⟨ha, hb⟩, (heq a ha b hb).mpr h⟩

theorem withinPairCount_empty {α : Type*} [Fintype α]
    (R : α → α → Prop) (hsymm : Std.Symm R) :
    withinPairCount (∅ : Finset α) R hsymm = 0 := by
  classical
  unfold withinPairCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with
  | _ a b => simp at he

theorem withinPairCount_insert {α : Type*} [Fintype α] [DecidableEq α]
    {a : α} {s : Finset α} (ha : a ∉ s) (R : α → α → Prop)
    (hsymm : Std.Symm R) (hirr : Std.Irrefl R) [DecidableRel R] :
    withinPairCount (insert a s) R hsymm =
      withinPairCount s R hsymm + (s.filter (fun b ↦ R a b)).card := by
  classical
  suffices h2 : 2 * withinPairCount (insert a s) R hsymm =
      2 * (withinPairCount s R hsymm + (s.filter (fun b ↦ R a b)).card) by omega
  rw [two_mul_withinPairCount (insert a s) R hsymm hirr, mul_add,
    two_mul_withinPairCount s R hsymm hirr]
  let A : Finset (α × α) := (s ×ˢ s).filter (fun p ↦ R p.1 p.2)
  let B : Finset (α × α) := (({a} : Finset α) ×ˢ s).filter (fun p ↦ R p.1 p.2)
  let C : Finset (α × α) := (s ×ˢ ({a} : Finset α)).filter (fun p ↦ R p.1 p.2)
  have hpart : ((insert a s ×ˢ insert a s).filter (fun p ↦ R p.1 p.2)) = A ∪ (B ∪ C) := by
    ext ⟨x, y⟩
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨rfl | hx, rfl | hy⟩, hr⟩
      · exact False.elim (hirr.irrefl _ hr)
      · exact Or.inr (Or.inl ⟨⟨rfl, hy⟩, hr⟩)
      · exact Or.inr (Or.inr ⟨⟨hx, rfl⟩, hr⟩)
      · exact Or.inl ⟨⟨hx, hy⟩, hr⟩
    · rintro (⟨⟨hx, hy⟩, hr⟩ | ⟨⟨rfl, hy⟩, hr⟩ | ⟨⟨hx, rfl⟩, hr⟩)
      · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hr⟩
      · exact ⟨⟨Or.inl rfl, Or.inr hy⟩, hr⟩
      · exact ⟨⟨Or.inr hx, Or.inl rfl⟩, hr⟩
  have hdisj1 : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hA hBC
    simp only [A, Finset.mem_filter, Finset.mem_product] at hA
    simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_singleton] at hBC
    rcases hBC with ⟨⟨rfl, _⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩
    · exact ha hA.1.1
    · exact ha hA.1.2
  have hdisj2 : Disjoint B C := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hB hC
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hB
    simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hC
    exact ha (hB.1.1 ▸ hC.1.1)
  have hB : B.card = (s.filter (fun b ↦ R a b)).card := by
    refine Finset.card_nbij (fun p ↦ p.2) ?_ ?_ ?_
    · rintro ⟨x, y⟩ h; simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_singleton] at h; rcases h with ⟨⟨rfl, hy⟩, hr⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy, hr⟩)
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_singleton] at h₁ h₂
      exact Prod.ext (h₁.1.1.trans h₂.1.1.symm) heq
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy
      exact ⟨(a, y), Finset.mem_coe.mpr (by simp [B, hy.1, hy.2]), rfl⟩
  have hC : C.card = (s.filter (fun b ↦ R a b)).card := by
    refine Finset.card_nbij (fun p ↦ p.1) ?_ ?_ ?_
    · rintro ⟨x, y⟩ h; simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_singleton] at h; rcases h with ⟨⟨hx, rfl⟩, hr⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx, hsymm.symm _ _ hr⟩)
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_singleton] at h₁ h₂
      exact Prod.ext heq (h₁.1.2.trans h₂.1.2.symm)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx
      exact ⟨(x, a), Finset.mem_coe.mpr (by simp [C, hx.1, hsymm.symm _ _ hx.2]), rfl⟩
  have hcard_lhs : ((insert a s ×ˢ insert a s).filter (fun p ↦ R p.1 p.2)).card =
      A.card + (B.card + C.card) := by
    rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
  trans A.card + (B.card + C.card)
  · rw [← hcard_lhs]
    congr 1; ext ⟨x, y⟩; simp
  · rw [hB, hC, ← two_mul]
    congr 2; ext ⟨x, y⟩; simp [A]

theorem betweenPairCount_eq_sum_card_filter {α : Type*}
    (s₁ s₂ : Finset α) (R : α → α → Prop) [DecidableRel R] :
    betweenPairCount s₁ s₂ R = ∑ a ∈ s₁, (s₂.filter (fun b ↦ R a b)).card := by
  classical
  unfold betweenPairCount
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [Finset.card_filter]
  congr!

theorem withinPairCount_image {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (s : Finset β) (f : β → α) (hf : Set.InjOn f s)
    (Q : β → β → Prop) (hQs : Std.Symm Q) (hQi : Std.Irrefl Q)
    (R : α → α → Prop) (hRs : Std.Symm R) (hRi : Std.Irrefl R)
    (hiff : ∀ x ∈ s, ∀ y ∈ s, Q x y ↔ R (f x) (f y)) :
    withinPairCount s Q hQs = withinPairCount (s.image f) R hRs := by
  classical
  suffices h2 : 2 * withinPairCount s Q hQs = 2 * withinPairCount (s.image f) R hRs by omega
  rw [two_mul_withinPairCount s Q hQs hQi, two_mul_withinPairCount (s.image f) R hRs hRi]
  refine Finset.card_nbij (fun p ↦ (f p.1, f p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨Finset.mem_image_of_mem f hp.1.1, Finset.mem_image_of_mem f hp.1.2⟩,
      (hiff x hp.1.1 y hp.1.2).mp hp.2⟩
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases Prod.mk.inj heq with ⟨hx, hy⟩
    exact Prod.ext (hf hp₁.1.1 hp₂.1.1 hx) (hf hp₁.1.2 hp₂.1.2 hy)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
    rcases hp with ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hr⟩
    exact ⟨(x, y), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩,
      (hiff x hx y hy).mpr hr⟩), rfl⟩

theorem betweenPairCount_image {α β : Type*} [DecidableEq α]
    (s₁ s₂ : Finset β) (f : β → α) (hf₁ : Set.InjOn f s₁) (hf₂ : Set.InjOn f s₂)
    (Q : β → β → Prop) (R : α → α → Prop)
    (hiff : ∀ x ∈ s₁, ∀ y ∈ s₂, Q x y ↔ R (f x) (f y)) :
    betweenPairCount s₁ s₂ Q = betweenPairCount (s₁.image f) (s₂.image f) R := by
  classical
  unfold betweenPairCount
  refine Finset.card_nbij (fun p ↦ (f p.1, f p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨Finset.mem_image_of_mem f hp.1.1, Finset.mem_image_of_mem f hp.1.2⟩,
      (hiff x hp.1.1 y hp.1.2).mp hp.2⟩
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases Prod.mk.inj heq with ⟨hx, hy⟩
    exact Prod.ext (hf₁ hp₁.1.1 hp₂.1.1 hx) (hf₂ hp₁.1.2 hp₂.1.2 hy)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
    rcases hp with ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hr⟩
    exact ⟨(x, y), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩,
      (hiff x hx y hy).mpr hr⟩), rfl⟩

/-- **Exact Markov Additive Layer Decomposition**: for any symmetric irreflexive relation `R` on a
finite type `α` equipped with a layer index `idx : α → Fin H` (`0 < H`) such that `R a b` implies
`Nat.dist (idx a) (idx b) ≤ 1`, the total unordered pair count decomposes into the layer-0 base
count plus the sum over consecutive layers `i = 1, ..., H - 1` of the new within-layer and
adjacent-layer pairs. -/
theorem unorderedPairCount_markov_decomp {α : Type*} [Fintype α] {H : ℕ} (hH : 0 < H)
    (idx : α → Fin H) (R : α → α → Prop) (hsymm : Std.Symm R) (hirr : Std.Irrefl R)
    (hloc : ∀ a b, R a b → Nat.dist (idx a).val (idx b).val ≤ 1) :
    unorderedPairCount R hsymm =
      withinPairCount (by classical exact Finset.univ.filter (fun a ↦ idx a = ⟨0, hH⟩)) R hsymm +
      ∑ i : Fin (H - 1),
        (withinPairCount
            (by classical exact Finset.univ.filter (fun a ↦ idx a = ⟨i.val + 1, by omega⟩))
            R hsymm +
          betweenPairCount
            (by classical exact Finset.univ.filter (fun a ↦ idx a = ⟨i.val, by omega⟩))
            (by classical exact Finset.univ.filter (fun a ↦ idx a = ⟨i.val + 1, by omega⟩))
            R) := by
  classical
  let layerS : Fin H → Finset α := fun j ↦ Finset.univ.filter (fun a ↦ idx a = j)
  suffices h2 : 2 * unorderedPairCount R hsymm =
      2 * (withinPairCount (layerS ⟨0, hH⟩) R hsymm +
        ∑ i : Fin (H - 1),
          (withinPairCount (layerS ⟨i.val + 1, by omega⟩) R hsymm +
            betweenPairCount (layerS ⟨i.val, by omega⟩) (layerS ⟨i.val + 1, by omega⟩) R)) by
    dsimp only [layerS] at h2
    omega
  rw [two_mul_unorderedPairCount R hsymm hirr]
  let T : Finset (α × α) := Finset.univ.filter (fun p ↦ R p.1 p.2)
  let pairCount : Fin H → Fin H → ℕ := fun i j ↦
    ((layerS i ×ˢ layerS j).filter (fun p ↦ R p.1 p.2)).card
  have hpart : T.card = ∑ i : Fin H, ∑ j : Fin H, pairCount i j := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin H × Fin H)))
        (fun ij : Fin H × Fin H ↦ (layerS ij.1 ×ˢ layerS ij.2).filter (fun p ↦ R p.1 p.2)) := by
      intro ij₁ _ ij₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [layerS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      exact hne (Prod.ext (h1.1.1.symm.trans h2.1.1) (h1.1.2.symm.trans h2.1.2))
    have hunion : Finset.univ.biUnion
        (fun ij : Fin H × Fin H ↦ (layerS ij.1 ×ˢ layerS ij.2).filter (fun p ↦ R p.1 p.2)) =
        T := by
      ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_product, layerS, T, Prod.exists]
      constructor
      · rintro ⟨_, _, ⟨_, _⟩, hr⟩; exact hr
      · intro hr; exact ⟨idx a, idx b, ⟨rfl, rfl⟩, hr⟩
    rw [← hunion, Finset.card_biUnion hdisj, Fintype.sum_prod_type]
  have hzero : ∀ i j : Fin H, 1 < Nat.dist i.val j.val → pairCount i j = 0 := by
    intro i j hfar
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ hp
    simp only [layerS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have := hloc a b hp.2
    rw [hp.1.1, hp.1.2] at this
    omega
  have hsymm_pc : ∀ i j : Fin H, pairCount i j = pairCount j i := by
    intro i j
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hsymm.symm _ _ hp.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(b, a), by simp [Finset.mem_filter, Finset.mem_product, hp.1.1, hp.1.2,
        hsymm.symm _ _ hp.2], rfl⟩
  have hrow : ∀ i : Fin H, ∑ j : Fin H, pairCount i j =
      pairCount i i +
      (if h : 0 < i.val then pairCount i ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val + 1 < H then pairCount i ⟨i.val + 1, h⟩ else 0) := by
    intro i
    have hsub : ∀ j ∈ (Finset.univ : Finset (Fin H)),
        j ≠ i →
        (∀ h : 0 < i.val, j ≠ ⟨i.val - 1, by omega⟩) →
        (∀ h : i.val + 1 < H, j ≠ ⟨i.val + 1, h⟩) →
        pairCount i j = 0 := by
      intro j _ h1 h2 h3
      apply hzero
      rw [Nat.dist]
      by_contra hle
      have hcases : j.val = i.val ∨ j.val + 1 = i.val ∨ j.val = i.val + 1 := by omega
      rcases hcases with heq | hlt | hgt
      · exact h1 (Fin.ext heq)
      · exact h2 (by omega) (Fin.ext (by dsimp only; omega))
      · exact h3 (by have := j.isLt; omega) (Fin.ext hgt)
    have hsplit : ∑ j : Fin H, pairCount i j =
        pairCount i i + ∑ j ∈ Finset.univ.erase i, pairCount i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hsplit]
    have hrem : ∑ j ∈ Finset.univ.erase i, pairCount i j =
        (if h : 0 < i.val then pairCount i ⟨i.val - 1, by omega⟩ else 0) +
        (if h : i.val + 1 < H then pairCount i ⟨i.val + 1, h⟩ else 0) := by
      by_cases hlt : 0 < i.val <;> by_cases hgt : i.val + 1 < H
      · simp only [hlt, hgt, ↓reduceDIte]
        have hj₁_mem : (⟨i.val - 1, by omega⟩ : Fin H) ∈ Finset.univ.erase i := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hj₂_mem : (⟨i.val + 1, hgt⟩ : Fin H) ∈
            (Finset.univ.erase i).erase ⟨i.val - 1, by omega⟩ := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [← Finset.add_sum_erase _ _ hj₁_mem, ← Finset.add_sum_erase _ _ hj₂_mem]
        have h0 : ∑ j ∈ ((Finset.univ.erase i).erase ⟨i.val - 1, by omega⟩).erase
            ⟨i.val + 1, hgt⟩, pairCount i j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          exact hsub j (Finset.mem_univ j) hj.2.2 (fun _ ↦ hj.2.1) (fun _ ↦ hj.1)
        omega
      · simp only [hlt, hgt, ↓reduceDIte, add_zero]
        have hj₁_mem : (⟨i.val - 1, by omega⟩ : Fin H) ∈ Finset.univ.erase i := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [← Finset.add_sum_erase _ _ hj₁_mem]
        have h0 : ∑ j ∈ (Finset.univ.erase i).erase ⟨i.val - 1, by omega⟩, pairCount i j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          exact hsub j (Finset.mem_univ j) hj.2 (fun _ ↦ hj.1) (fun h ↦ (hgt h).elim)
        omega
      · simp only [hlt, hgt, ↓reduceDIte, zero_add]
        have hj₂_mem : (⟨i.val + 1, hgt⟩ : Fin H) ∈ Finset.univ.erase i := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [← Finset.add_sum_erase _ _ hj₂_mem]
        have h0 : ∑ j ∈ (Finset.univ.erase i).erase ⟨i.val + 1, hgt⟩, pairCount i j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          exact hsub j (Finset.mem_univ j) hj.2 (fun h ↦ (hlt h).elim) (fun _ ↦ hj.1)
        omega
      · simp only [hlt, hgt, ↓reduceDIte, add_zero]
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        exact hsub j (Finset.mem_univ j) hj (fun h ↦ (hlt h).elim) (fun h ↦ (hgt h).elim)
    omega
  rw [hpart]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hH_eq : H = (H - 1) + 1 := by omega
  have hdiag : ∑ i : Fin H, pairCount i i =
      pairCount ⟨0, hH⟩ ⟨0, hH⟩ +
      ∑ i : Fin (H - 1), pairCount ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ := by
    have hbij : ∑ i : Fin H, pairCount i i =
        ∑ k : Fin ((H - 1) + 1), pairCount ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr hH_eq) _ _ (fun _ ↦ rfl)
    rw [hbij, Fin.sum_univ_succ]
    rfl
  have hprev : ∑ i : Fin H, (if h : 0 < i.val then pairCount i ⟨i.val - 1, by omega⟩ else 0) =
      ∑ i : Fin (H - 1), pairCount ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
    have hbij : ∑ i : Fin H,
        (if h : 0 < i.val then pairCount i ⟨i.val - 1, by omega⟩ else 0) =
        ∑ k : Fin ((H - 1) + 1),
          (if h : 0 < k.val then pairCount ⟨k.val, by omega⟩ ⟨k.val - 1, by omega⟩ else 0) :=
      Fintype.sum_equiv (finCongr hH_eq) _ _ (fun _ ↦ rfl)
    rw [hbij, Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.succ_pos, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl (fun k _ ↦ hsymm_pc _ _)
  have hnext : ∑ i : Fin H, (if h : i.val + 1 < H then pairCount i ⟨i.val + 1, h⟩ else 0) =
      ∑ i : Fin (H - 1), pairCount ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
    have hbij : ∑ i : Fin H,
        (if h : i.val + 1 < H then pairCount i ⟨i.val + 1, h⟩ else 0) =
        ∑ k : Fin ((H - 1) + 1),
          (if h : k.val + 1 < H then pairCount ⟨k.val, by omega⟩ ⟨k.val + 1, h⟩ else 0) :=
      Fintype.sum_equiv (finCongr hH_eq) _ _ (fun _ ↦ rfl)
    rw [hbij, Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last (H - 1)).val + 1 < H := by rw [Fin.val_last]; omega
    simp only [hlast, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hk : k.val + 1 < H := by omega
    simp only [Fin.val_castSucc, hk, ↓reduceDIte]
  rw [hdiag, hprev, hnext]
  have hw0 : pairCount ⟨0, hH⟩ ⟨0, hH⟩ = 2 * withinPairCount (layerS ⟨0, hH⟩) R hsymm :=
    (two_mul_withinPairCount (layerS ⟨0, hH⟩) R hsymm hirr).symm
  have hwi : ∀ i : Fin (H - 1),
      pairCount ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ =
        2 * withinPairCount (layerS ⟨i.val + 1, by omega⟩) R hsymm :=
    fun i ↦ (two_mul_withinPairCount (layerS ⟨i.val + 1, by omega⟩) R hsymm hirr).symm
  have hbet : ∀ i : Fin (H - 1),
      pairCount ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ =
        betweenPairCount (layerS ⟨i.val, by omega⟩) (layerS ⟨i.val + 1, by omega⟩) R :=
    fun _ ↦ rfl
  rw [hw0]
  simp only [hwi, hbet, ← Finset.mul_sum]
  ring

end UnorderedPairCount

/-! ### Layer-respecting linear layouts and per-layer permutations -/

section LinearLayouts

variable {V : Type*} {G : SimpleGraph V}

/-- A linear layout `σ : V ≃ Fin |V|` is *layer-respecting* with respect to `L` (`main.tex:352`)
if vertices in earlier layers precede all vertices in later layers. -/
def IsLayerRespecting [Fintype V] (L : Layering G) (σ : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ u v : V, L.layer u < L.layer v → σ u < σ v

theorem isLayerRespecting_iff [Fintype V] (L : Layering G) (σ : V ≃ Fin (Fintype.card V)) :
    IsLayerRespecting L σ ↔ ∀ u v : V, L.layer u < L.layer v → σ u < σ v :=
  Iff.rfl

theorem IsLayerRespecting.lt_of_layer_lt [Fintype V] {L : Layering G}
    {σ : V ≃ Fin (Fintype.card V)} (h : IsLayerRespecting L σ) {u v : V}
    (hl : L.layer u < L.layer v) : σ u < σ v :=
  h u v hl

/-- A per-layer ordering assigns to each layer `i` a bijection from the vertices of layer `i` to
`Fin |L_i|`. -/
abbrev LayerOrdering [Fintype V] (L : Layering G) : Type _ :=
  ∀ i : Fin L.height, {v : V // L.layer v = i} ≃ Fin (L.layerFinset i).card

/-- Evaluating a `LayerOrdering` along an equality of layer indices gives the same `Fin.val`. -/
theorem layerOrdering_apply_val_eq [Fintype V] {L : Layering G} (π : LayerOrdering L)
    {u : V} {i : Fin L.height} (h : L.layer u = i) :
    (π (L.layer u) ⟨u, rfl⟩).val = (π i ⟨u, h⟩).val := by
  cases h
  rfl

/-- Prefix sum of cardinalities of layers strictly preceding layer `i`. -/
noncomputable def Layering.prefixCard [Fintype V] (L : Layering G) (i : Fin L.height) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), (L.layerFinset j).card

theorem Layering.prefixCard_add_lt_card [Fintype V] (L : Layering G) (i : Fin L.height)
    {k : ℕ} (hk : k < (L.layerFinset i).card) :
    L.prefixCard i + k < Fintype.card V := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin L.height ↦ (L.layerFinset j).card) hsub
  rw [Finset.sum_insert hnot, L.sum_card_layerFinset] at hle
  unfold Layering.prefixCard
  omega

theorem Layering.prefixCard_add_card_le_prefixCard [Fintype V] (L : Layering G)
    {i j : Fin L.height} (hij : i < j) :
    L.prefixCard i + (L.layerFinset i).card ≤ L.prefixCard j := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hki
    · exact hij
    · exact hki.trans hij
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin L.height ↦ (L.layerFinset k).card) hsub
  rw [Finset.sum_insert hnot] at hle
  unfold Layering.prefixCard
  omega

/-- Construct the unique layer-respecting linear layout `V ≃ Fin |V|` induced by a per-layer
ordering `π`. -/
noncomputable def linearLayoutOfLayerOrdering [Fintype V] (L : Layering G)
    (π : LayerOrdering L) : V ≃ Fin (Fintype.card V) := by
  let f : V → Fin (Fintype.card V) := fun v ↦
    ⟨L.prefixCard (L.layer v) + (π (L.layer v) ⟨v, rfl⟩).val,
      L.prefixCard_add_lt_card (L.layer v) (π (L.layer v) ⟨v, rfl⟩).isLt⟩
  have hf_inj : Function.Injective f := by
    intro u v heq
    have hval : L.prefixCard (L.layer u) + (π (L.layer u) ⟨u, rfl⟩).val =
        L.prefixCard (L.layer v) + (π (L.layer v) ⟨v, rfl⟩).val :=
      congrArg Fin.val heq
    rcases lt_trichotomy (L.layer u) (L.layer v) with huv | huv | hvu
    · have := L.prefixCard_add_card_le_prefixCard huv
      have := (π (L.layer u) ⟨u, rfl⟩).isLt
      omega
    · have hsub : (⟨u, huv⟩ : {w : V // L.layer w = L.layer v}) = ⟨v, rfl⟩ := by
        apply (π (L.layer v)).injective
        apply Fin.ext
        have hpref : L.prefixCard (L.layer u) = L.prefixCard (L.layer v) :=
          congrArg L.prefixCard huv
        have hcast := layerOrdering_apply_val_eq π huv
        omega
      exact congrArg Subtype.val hsub
    · have := L.prefixCard_add_card_le_prefixCard hvu
      have := (π (L.layer v) ⟨v, rfl⟩).isLt
      omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by simp⟩)

theorem linearLayoutOfLayerOrdering_val [Fintype V] (L : Layering G) (π : LayerOrdering L) (v : V) :
    (linearLayoutOfLayerOrdering L π v).val =
      L.prefixCard (L.layer v) + (π (L.layer v) ⟨v, rfl⟩).val := by
  rfl

theorem isLayerRespecting_linearLayoutOfLayerOrdering [Fintype V] (L : Layering G)
    (π : LayerOrdering L) :
    IsLayerRespecting L (linearLayoutOfLayerOrdering L π) := by
  intro u v huv
  change (linearLayoutOfLayerOrdering L π u).val < (linearLayoutOfLayerOrdering L π v).val
  rw [linearLayoutOfLayerOrdering_val, linearLayoutOfLayerOrdering_val]
  have := L.prefixCard_add_card_le_prefixCard huv
  have := (π (L.layer u) ⟨u, rfl⟩).isLt
  omega

theorem linearLayoutOfLayerOrdering_lt_iff_same_layer [Fintype V] (L : Layering G)
    (π : LayerOrdering L) {u v : V} (huv : L.layer u = L.layer v) :
    linearLayoutOfLayerOrdering L π u < linearLayoutOfLayerOrdering L π v ↔
      (π (L.layer u) ⟨u, rfl⟩).val < (π (L.layer v) ⟨v, rfl⟩).val := by
  change (linearLayoutOfLayerOrdering L π u).val < (linearLayoutOfLayerOrdering L π v).val ↔ _
  rw [linearLayoutOfLayerOrdering_val, linearLayoutOfLayerOrdering_val]
  have hpref : L.prefixCard (L.layer u) = L.prefixCard (L.layer v) := congrArg L.prefixCard huv
  omega

/-- Extract the per-layer ordering induced by any function `xCoord : V → ℝ` that is injective on
each layer, preserving `<` within every layer. -/
noncomputable def inducedLayerOrdering [Fintype V] (L : Layering G) (xCoord : V → ℝ)
    (hinj : ∀ u v, L.layer u = L.layer v → xCoord u = xCoord v → u = v) :
    LayerOrdering L := fun i ↦ by
  classical
  let rank : {v : V // L.layer v = i} → Fin (L.layerFinset i).card := fun v ↦
    ⟨((L.layerFinset i).filter (fun w ↦ xCoord w < xCoord v.1)).card, by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have hv : v.1 ∈ L.layerFinset i := (L.mem_layerFinset_iff i v.1).mpr v.2
      rw [← heq, Finset.mem_filter] at hv
      exact lt_irrefl _ hv.2⟩
  have hmono : ∀ a b : {v : V // L.layer v = i}, xCoord a.1 < xCoord b.1 → rank a < rank b := by
    intro a b hab
    change (rank a).val < (rank b).val
    dsimp only [rank]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a.1, Finset.mem_filter.mpr ⟨(L.mem_layerFinset_iff i a.1).mpr a.2, hab⟩, ?_⟩
      simp
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hab⟩
  have hrank_inj : Function.Injective rank := by
    intro a b heq
    rcases lt_trichotomy (xCoord a.1) (xCoord b.1) with hlt | hval | hgt
    · exact ((hmono a b hlt).ne heq).elim
    · exact Subtype.ext (hinj a.1 b.1 (a.2.trans b.2.symm) hval)
    · exact ((hmono b a hgt).ne heq.symm).elim
  have hcard : Fintype.card {v : V // L.layer v = i} = (L.layerFinset i).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L.mem_layerFinset_iff]
  exact Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card rank).mpr
    ⟨hrank_inj, by rw [hcard, Fintype.card_fin]⟩)

theorem inducedLayerOrdering_lt_iff [Fintype V] (L : Layering G) (xCoord : V → ℝ)
    (hinj : ∀ u v, L.layer u = L.layer v → xCoord u = xCoord v → u = v)
    (i : Fin L.height) (a b : {v : V // L.layer v = i}) :
    inducedLayerOrdering L xCoord hinj i a < inducedLayerOrdering L xCoord hinj i b ↔
      xCoord a.1 < xCoord b.1 := by
  classical
  have hfwd : ∀ x y : {v : V // L.layer v = i}, xCoord x.1 < xCoord y.1 →
      inducedLayerOrdering L xCoord hinj i x < inducedLayerOrdering L xCoord hinj i y := by
    intro x y hxy
    change ((L.layerFinset i).filter (fun w ↦ xCoord w < xCoord x.1)).card <
      ((L.layerFinset i).filter (fun w ↦ xCoord w < xCoord y.1)).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x.1, Finset.mem_filter.mpr ⟨(L.mem_layerFinset_iff i x.1).mpr x.2, hxy⟩, ?_⟩
      simp
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hxy⟩
  constructor
  · intro hlt
    rcases lt_trichotomy (xCoord a.1) (xCoord b.1) with h | h | h
    · exact h
    · exfalso
      have hab : a = b := Subtype.ext (hinj a.1 b.1 (a.2.trans b.2.symm) h)
      subst hab
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_asymm hlt (hfwd b a h)
  · exact hfwd a b

/-- Recovering the layer ordering from a layer-respecting linear layout `σ` and rebuilding the
linear layout returns `σ` itself. -/
theorem linearLayoutOfLayerOrdering_induced_eq [Fintype V] (L : Layering G)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : IsLayerRespecting L σ) :
    linearLayoutOfLayerOrdering L (inducedLayerOrdering L (fun v ↦ ((σ v).val : ℝ))
      (fun _ _ _ heq ↦ σ.injective (Fin.ext (Nat.cast_injective heq)))) = σ := by
  classical
  set π := inducedLayerOrdering L (fun v ↦ ((σ v).val : ℝ)) (fun _ _ _ heq ↦
    σ.injective (Fin.ext (Nat.cast_injective heq)))
  have hlt : ∀ u v : V, linearLayoutOfLayerOrdering L π u < linearLayoutOfLayerOrdering L π v ↔
      σ u < σ v := by
    intro u v
    rcases lt_trichotomy (L.layer u) (L.layer v) with huv | huv | hvu
    · exact iff_of_true (isLayerRespecting_linearLayoutOfLayerOrdering L π u v huv) (hσ u v huv)
    · rw [linearLayoutOfLayerOrdering_lt_iff_same_layer L π huv]
      rw [layerOrdering_apply_val_eq π huv]
      have hiff := inducedLayerOrdering_lt_iff L (fun v ↦ ((σ v).val : ℝ))
        (fun _ _ _ heq ↦ σ.injective (Fin.ext (Nat.cast_injective heq)))
        (L.layer v) ⟨u, huv⟩ ⟨v, rfl⟩
      change (π (L.layer v) ⟨u, huv⟩) < (π (L.layer v) ⟨v, rfl⟩) ↔ σ u < σ v
      rw [hiff]
      exact Nat.cast_lt
    · exact iff_of_false
        (lt_asymm (isLayerRespecting_linearLayoutOfLayerOrdering L π v u hvu))
        (lt_asymm (hσ v u hvu))
  ext v
  have hcard_eq : ∀ f : V ≃ Fin (Fintype.card V),
      (f v).val = (Finset.univ.filter (fun u : V ↦ f u < f v)).card := by
    intro f
    have hbij : (Finset.univ.filter (fun u : V ↦ f u < f v)).card =
        (Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ k < f v)).card := by
      refine Finset.card_bij (fun u _ ↦ f u) ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
      · intro u₁ _ u₂ _ h; exact f.injective h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨f.symm k, by simp [hk], f.apply_symm_apply k⟩
    rw [hbij]
    have hfin : Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ k < f v) =
        Finset.Iio (f v) := by
      ext k; simp
    rw [hfin, Fin.card_Iio]
  rw [hcard_eq (linearLayoutOfLayerOrdering L π), hcard_eq σ]
  congr 1
  ext u
  simp [hlt u v]

end LinearLayouts

/-! ### Edge classification with respect to a layering -/

section EdgeLayering

variable {V : Type*} {G : SimpleGraph V}

/-- Maximum layer index of the two endpoints of an edge `e : G.edgeSet`. -/
def Layering.edgeMaxLayer (L : Layering G) (e : G.edgeSet) : Fin L.height :=
  Sym2.lift ⟨fun u v ↦ max (L.layer u) (L.layer v), fun _ _ ↦ max_comm _ _⟩ e.1

@[simp]
theorem Layering.edgeMaxLayer_mk (L : Layering G) {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    L.edgeMaxLayer ⟨s(u, v), h⟩ = max (L.layer u) (L.layer v) := by
  rfl

/-- Minimum layer index of the two endpoints of an edge `e : G.edgeSet`. -/
def Layering.edgeMinLayer (L : Layering G) (e : G.edgeSet) : Fin L.height :=
  Sym2.lift ⟨fun u v ↦ min (L.layer u) (L.layer v), fun _ _ ↦ min_comm _ _⟩ e.1

@[simp]
theorem Layering.edgeMinLayer_mk (L : Layering G) {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    L.edgeMinLayer ⟨s(u, v), h⟩ = min (L.layer u) (L.layer v) := by
  rfl

/-- An edge is intralayer if both endpoints lie in the same layer. -/
def Layering.edgeIsIntralayer (L : Layering G) (e : G.edgeSet) : Prop :=
  L.edgeMinLayer e = L.edgeMaxLayer e

instance Layering.instDecidableEdgeIsIntralayer (L : Layering G) :
    DecidablePred L.edgeIsIntralayer :=
  fun e ↦ inferInstanceAs (Decidable (L.edgeMinLayer e = L.edgeMaxLayer e))

theorem Layering.edgeIsIntralayer_mk (L : Layering G) {u v : V} (h : G.Adj u v) :
    L.edgeIsIntralayer ⟨s(u, v), h⟩ ↔ L.layer u = L.layer v := by
  unfold Layering.edgeIsIntralayer Layering.edgeMinLayer Layering.edgeMaxLayer
  simp only [Sym2.lift_mk]
  constructor
  · intro heq
    have h1 : min (L.layer u) (L.layer v) ≤ L.layer u := min_le_left _ _
    have h2 : L.layer u ≤ max (L.layer u) (L.layer v) := le_max_left _ _
    have h3 : min (L.layer u) (L.layer v) ≤ L.layer v := min_le_right _ _
    have h4 : L.layer v ≤ max (L.layer u) (L.layer v) := le_max_right _ _
    exact le_antisymm (h2.trans (heq.symm.le.trans h3)) (h4.trans (heq.symm.le.trans h1))
  · intro heq; simp [heq]

theorem Layering.edgeMaxLayer_eq_add_one_of_not_intralayer (L : Layering G) {e : G.edgeSet}
    (h : ¬ L.edgeIsIntralayer e) :
    (L.edgeMaxLayer e).val = (L.edgeMinLayer e).val + 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    have hspan : Nat.dist (L.layer u).val (L.layer v).val ≤ 1 := L.span_le_one hadj
    rw [Nat.dist] at hspan
    have hne : L.layer u ≠ L.layer v := (L.edgeIsIntralayer_mk hadj).not.mp h
    have hne' : (L.layer u).val ≠ (L.layer v).val := fun hval ↦ hne (Fin.ext hval)
    unfold Layering.edgeMaxLayer Layering.edgeMinLayer
    simp only [Sym2.lift_mk]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hlt' : L.layer u < L.layer v := hlt
      rw [max_eq_right hlt'.le, min_eq_left hlt'.le]; omega
    · have hgt' : L.layer v < L.layer u := hgt
      rw [max_eq_left hgt'.le, min_eq_right hgt'.le]; omega

/-- Value of a vertex function `f` at the upper (smaller-layer-index) endpoint of an edge `e`.
For an interlayer edge this is the unique endpoint in the upper layer. -/
def Layering.edgeTopVal {β : Type*} [LinearOrder β] (L : Layering G) (f : V → β)
    (e : G.edgeSet) : β :=
  Sym2.lift ⟨fun u v ↦
      if L.layer u < L.layer v then f u
      else if L.layer v < L.layer u then f v
      else min (f u) (f v),
    fun u v ↦ by
      by_cases h1 : L.layer u < L.layer v
      · have h2 : ¬ L.layer v < L.layer u := lt_asymm h1
        simp [h1, h2]
      · by_cases h2 : L.layer v < L.layer u
        · simp [h1, h2]
        · simp [h1, h2, min_comm]⟩ e.1

/-- Value of a vertex function `f` at the lower (larger-layer-index) endpoint of an edge `e`.
For an interlayer edge this is the unique endpoint in the lower layer. -/
def Layering.edgeBotVal {β : Type*} [LinearOrder β] (L : Layering G) (f : V → β)
    (e : G.edgeSet) : β :=
  Sym2.lift ⟨fun u v ↦
      if L.layer u < L.layer v then f v
      else if L.layer v < L.layer u then f u
      else max (f u) (f v),
    fun u v ↦ by
      by_cases h1 : L.layer u < L.layer v
      · have h2 : ¬ L.layer v < L.layer u := lt_asymm h1
        simp [h1, h2]
      · by_cases h2 : L.layer v < L.layer u
        · simp [h1, h2]
        · simp [h1, h2, max_comm]⟩ e.1

theorem Layering.edgeTopVal_mk {β : Type*} [LinearOrder β] (L : Layering G) (f : V → β)
    {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    L.edgeTopVal f ⟨s(u, v), h⟩ =
      if L.layer u < L.layer v then f u
      else if L.layer v < L.layer u then f v
      else min (f u) (f v) := by
  rfl

theorem Layering.edgeBotVal_mk {β : Type*} [LinearOrder β] (L : Layering G) (f : V → β)
    {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    L.edgeBotVal f ⟨s(u, v), h⟩ =
      if L.layer u < L.layer v then f v
      else if L.layer v < L.layer u then f u
      else max (f u) (f v) := by
  rfl

theorem Layering.edgeTopVal_comp_strictMono {β γ : Type*} [LinearOrder β] [LinearOrder γ]
    (L : Layering G) (f : V → β) {g : β → γ} (hg : StrictMono g) (e : G.edgeSet) :
    L.edgeTopVal (g ∘ f) e = g (L.edgeTopVal f e) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    unfold Layering.edgeTopVal
    simp only [Sym2.lift_mk, Function.comp_apply]
    split_ifs <;> simp [hg.monotone.map_min]

theorem Layering.edgeBotVal_comp_strictMono {β γ : Type*} [LinearOrder β] [LinearOrder γ]
    (L : Layering G) (f : V → β) {g : β → γ} (hg : StrictMono g) (e : G.edgeSet) :
    L.edgeBotVal (g ∘ f) e = g (L.edgeBotVal f e) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    unfold Layering.edgeBotVal
    simp only [Sym2.lift_mk, Function.comp_apply]
    split_ifs <;> simp [hg.monotone.map_max]

/-- Set of edges introduced at layer `i` (`L.edgeMaxLayer e = i`). -/
noncomputable def Layering.layerEdgeFinset [Fintype V] (L : Layering G)
    (i : Fin L.height) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e : G.edgeSet ↦ L.edgeMaxLayer e = i)

theorem Layering.mem_layerEdgeFinset_iff [Fintype V] (L : Layering G)
    (i : Fin L.height) (e : G.edgeSet) :
    e ∈ L.layerEdgeFinset i ↔ L.edgeMaxLayer e = i := by
  classical
  simp [Layering.layerEdgeFinset]

/-- The number of edges introduced at layer `i` is at most `w.choose 2 + w^2` (`main.tex:583`). -/
theorem Layering.card_layerEdgeFinset_le [Fintype V] (L : Layering G) (i : Fin L.height) :
    (L.layerEdgeFinset i).card ≤ L.width.choose 2 + L.width ^ 2 := by
  classical
  let E_intra := (L.layerEdgeFinset i).filter (fun e ↦ L.edgeIsIntralayer e)
  let E_inter := (L.layerEdgeFinset i).filter (fun e ↦ ¬ L.edgeIsIntralayer e)
  have hsplit : (L.layerEdgeFinset i).card = E_intra.card + E_inter.card :=
    (Finset.card_filter_add_card_filter_not (s := L.layerEdgeFinset i)
      (p := fun e ↦ L.edgeIsIntralayer e)).symm
  have hintra_le : E_intra.card ≤ L.width.choose 2 := by
    let pairs := (L.layerFinset i).powersetCard 2
    have hcard_pairs : pairs.card = (L.layerFinset i).card.choose 2 := Finset.card_powersetCard _ _
    have hinj : E_intra.card ≤ pairs.card := by
      refine Finset.card_le_card_of_injOn (fun e ↦ e.1.toFinset) ?_ ?_
      · intro ⟨e, he⟩ hm
        have hm' : ⟨e, he⟩ ∈ L.layerEdgeFinset i ∧ L.edgeIsIntralayer ⟨e, he⟩ :=
          Finset.mem_filter.mp hm
        have hmax0 : L.edgeMaxLayer ⟨e, he⟩ = i := (L.mem_layerEdgeFinset_iff i _).mp hm'.1
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := he
          have hne : u ≠ v := G.ne_of_adj hadj
          have hsame : L.layer u = L.layer v := (L.edgeIsIntralayer_mk hadj).mp hm'.2
          have hmax : L.layer u = i := by
            unfold Layering.edgeMaxLayer at hmax0
            simp only [Sym2.lift_mk, hsame, max_self] at hmax0
            exact hsame.trans hmax0
          have hmem : ({u, v} : Finset V) ∈ pairs := by
            rw [Finset.mem_powersetCard]
            refine ⟨?_, Finset.card_pair hne⟩
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [L.mem_layerFinset_iff]
            rcases hx with rfl | rfl
            · exact hmax
            · exact hsame.symm.trans hmax
          simpa [Sym2.toFinset_mk_eq] using hmem
      · intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq
        apply Subtype.ext
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have hne₁ : u₁ ≠ v₁ := G.ne_of_adj he₁
            simp only [Sym2.toFinset_mk_eq] at heq
            have h1 : u₁ ∈ ({u₂, v₂} : Finset V) := by rw [← heq]; simp
            have h2 : v₁ ∈ ({u₂, v₂} : Finset V) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (hne₁ rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hne₁ rfl).elim
    calc E_intra.card ≤ (L.layerFinset i).card.choose 2 := by omega
      _ ≤ L.width.choose 2 := Nat.choose_le_choose 2 (L.card_layerFinset_le_width i)
  have hinter_le : E_inter.card ≤ L.width ^ 2 := by
    by_cases hi : 0 < i.val
    · let prev : Fin L.height := ⟨i.val - 1, by omega⟩
      have hinj : E_inter.card ≤ (L.layerFinset prev ×ˢ L.layerFinset i).card := by
        let toPair : G.edgeSet → V × V := fun e ↦
          if h : ∃ u ∈ L.layerFinset prev, ∃ v ∈ L.layerFinset i, e.1 = s(u, v) then
            (h.choose, h.choose_spec.2.choose)
          else ((L.layerFinset_nonempty prev).choose, (L.layerFinset_nonempty i).choose)
        have hmem_pair : ∀ e ∈ E_inter,
            ∃ u ∈ L.layerFinset prev, ∃ v ∈ L.layerFinset i, e.1 = s(u, v) := by
          intro ⟨e, he⟩ hm
          have hm' : ⟨e, he⟩ ∈ L.layerEdgeFinset i ∧ ¬ L.edgeIsIntralayer ⟨e, he⟩ :=
            Finset.mem_filter.mp hm
          have hmax0 : L.edgeMaxLayer ⟨e, he⟩ = i := (L.mem_layerEdgeFinset_iff i _).mp hm'.1
          have hmin : (L.edgeMinLayer ⟨e, he⟩) = prev := by
            have h1 := L.edgeMaxLayer_eq_add_one_of_not_intralayer hm'.2
            rw [hmax0] at h1
            apply Fin.ext
            dsimp only [prev]; omega
          induction e using Sym2.ind with
          | _ u v =>
            have hmax' : max (L.layer u) (L.layer v) = i := hmax0
            have hmin' : min (L.layer u) (L.layer v) = prev := hmin
            rcases le_total (L.layer u) (L.layer v) with huv | hvu
            · rw [min_eq_left huv] at hmin'
              rw [max_eq_right huv] at hmax'
              exact ⟨u, (L.mem_layerFinset_iff _ _).mpr hmin',
                v, (L.mem_layerFinset_iff _ _).mpr hmax', rfl⟩
            · rw [min_eq_right hvu] at hmin'
              rw [max_eq_left hvu] at hmax'
              exact ⟨v, (L.mem_layerFinset_iff _ _).mpr hmin',
                u, (L.mem_layerFinset_iff _ _).mpr hmax', Sym2.eq_swap⟩
        refine Finset.card_le_card_of_injOn toPair ?_ ?_
        · intro e hm
          have h := hmem_pair e hm
          dsimp only [toPair]
          simp only [h, ↓reduceDIte]
          exact Finset.mem_product.mpr ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1⟩
        · intro e₁ hm₁ e₂ hm₂ heq
          have h₁ := hmem_pair e₁ hm₁
          have h₂ := hmem_pair e₂ hm₂
          dsimp only [toPair] at heq
          simp only [h₁, h₂, ↓reduceDIte] at heq
          rcases Prod.mk.inj heq with ⟨hu, hv⟩
          apply Subtype.ext
          rw [h₁.choose_spec.2.choose_spec.2, h₂.choose_spec.2.choose_spec.2]
          exact congrArg₂ (fun a b ↦ s(a, b)) hu hv
      calc E_inter.card ≤ (L.layerFinset prev).card * (L.layerFinset i).card := by
            rwa [Finset.card_product] at hinj
        _ ≤ L.width * L.width :=
            Nat.mul_le_mul (L.card_layerFinset_le_width prev) (L.card_layerFinset_le_width i)
        _ = L.width ^ 2 := (sq L.width).symm
    · have hempty : E_inter = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e hm
        have hm' : e ∈ L.layerEdgeFinset i ∧ ¬ L.edgeIsIntralayer e := Finset.mem_filter.mp hm
        have hmax0 : L.edgeMaxLayer e = i := (L.mem_layerEdgeFinset_iff i _).mp hm'.1
        have h1 := L.edgeMaxLayer_eq_add_one_of_not_intralayer hm'.2
        rw [hmax0] at h1
        omega
      simp [hempty]
  omega

end EdgeLayering

/-! ### Crossing predicates and counts for all five styles -/

section CrossingPredicates

variable {V : Type*} {G : SimpleGraph V}

/-- Two distinct edges geometrically cross if their open curves in `ℝ × ℝ` intersect. -/
def geomEdgeCrosses (curve : G.edgeSet → Set (ℝ × ℝ)) (e₁ e₂ : G.edgeSet) : Prop :=
  e₁ ≠ e₂ ∧ ¬ Disjoint (curve e₁) (curve e₂)

theorem geomEdgeCrosses_iff (curve : G.edgeSet → Set (ℝ × ℝ)) (e₁ e₂ : G.edgeSet) :
    geomEdgeCrosses curve e₁ e₂ ↔ e₁ ≠ e₂ ∧ ¬ Disjoint (curve e₁) (curve e₂) :=
  Iff.rfl

theorem geomEdgeCrosses_symm (curve : G.edgeSet → Set (ℝ × ℝ)) :
    Std.Symm (geomEdgeCrosses curve) :=
  ⟨fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun h ↦ hnd h.symm⟩⟩

theorem geomEdgeCrosses_irrefl (curve : G.edgeSet → Set (ℝ × ℝ)) :
    Std.Irrefl (geomEdgeCrosses curve) :=
  ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Geometric crossing count of a drawing: number of unordered pairs of distinct edges whose
open plane curves intersect. -/
noncomputable def geometricCrossingCount [Fintype V] (G : SimpleGraph V)
    (curve : G.edgeSet → Set (ℝ × ℝ)) : ℕ := by
  classical
  exact unorderedPairCount (geomEdgeCrosses curve) (geomEdgeCrosses_symm curve)

theorem geometricCrossingCount_eq_unorderedPairCount [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (curve : G.edgeSet → Set (ℝ × ℝ)) :
    geometricCrossingCount G curve =
      unorderedPairCount (geomEdgeCrosses curve) (geomEdgeCrosses_symm curve) := by
  classical
  unfold geometricCrossingCount
  convert rfl

/-- Combinatorial arc-diagram crossing predicate (`main.tex:397-404`): two edges cross iff they
are on the same side of the horizontal line and their endpoints interleave under `pos`. -/
def arcCombCrosses {α : Type*} [LinearOrder α] (pos : V → α) (side : G.edgeSet → ArcSide)
    (e₁ e₂ : G.edgeSet) : Prop :=
  side e₁ = side e₂ ∧ IsChordCrossing pos e₁.1 e₂.1

theorem arcCombCrosses_iff {α : Type*} [LinearOrder α] (pos : V → α)
    (side : G.edgeSet → ArcSide) (e₁ e₂ : G.edgeSet) :
    arcCombCrosses pos side e₁ e₂ ↔ side e₁ = side e₂ ∧ IsChordCrossing pos e₁.1 e₂.1 :=
  Iff.rfl

theorem arcCombCrosses_symm {α : Type*} [LinearOrder α] (pos : V → α)
    (side : G.edgeSet → ArcSide) : Std.Symm (arcCombCrosses pos side) :=
  ⟨fun _ _ ⟨hs, hc⟩ ↦ ⟨hs.symm, isChordCrossing_symm hc⟩⟩

theorem arcCombCrosses_irrefl {α : Type*} [LinearOrder α] (pos : V → α)
    (side : G.edgeSet → ArcSide) : Std.Irrefl (arcCombCrosses pos side) :=
  ⟨fun _ ⟨_, hc⟩ ↦ isChordCrossing_irrefl pos _ hc⟩

/-- Combinatorial crossing count of an arc diagram. -/
noncomputable def arcCombCrossings [Fintype V] (G : SimpleGraph V) {α : Type*} [LinearOrder α]
    (pos : V → α) (side : G.edgeSet → ArcSide) : ℕ := by
  classical
  exact unorderedPairCount (arcCombCrosses pos side) (arcCombCrosses_symm pos side)

theorem arcCombCrossings_eq_unorderedPairCount [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {α : Type*} [LinearOrder α] (pos : V → α) (side : G.edgeSet → ArcSide) :
    arcCombCrossings G pos side =
      unorderedPairCount (arcCombCrosses pos side) (arcCombCrosses_symm pos side) := by
  classical
  unfold arcCombCrossings
  convert rfl

/-- Combinatorial crossing predicate for layered drawings (Styles 1 and 3) given any vertex rank
function `pos : V → α` (injective on each layer) and intralayer side assignment `side`. -/
def layeredCombCrosses {α : Type*} [LinearOrder α] (L : Layering G) (pos : V → α)
    (side : G.edgeSet → ArcSide) (e₁ e₂ : G.edgeSet) : Prop :=
  if L.edgeIsIntralayer e₁ then
    if L.edgeIsIntralayer e₂ then
      L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧ side e₁ = side e₂ ∧
        IsChordCrossing pos e₁.1 e₂.1
    else
      (L.edgeMaxLayer e₁ = L.edgeMinLayer e₂ ∧ side e₁ = .below ∧
        chordLo pos e₁.1 < L.edgeTopVal pos e₂ ∧ L.edgeTopVal pos e₂ < chordHi pos e₁.1) ∨
      (L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧ side e₁ = .above ∧
        chordLo pos e₁.1 < L.edgeBotVal pos e₂ ∧ L.edgeBotVal pos e₂ < chordHi pos e₁.1)
  else
    if L.edgeIsIntralayer e₂ then
      (L.edgeMaxLayer e₂ = L.edgeMinLayer e₁ ∧ side e₂ = .below ∧
        chordLo pos e₂.1 < L.edgeTopVal pos e₁ ∧ L.edgeTopVal pos e₁ < chordHi pos e₂.1) ∨
      (L.edgeMaxLayer e₂ = L.edgeMaxLayer e₁ ∧ side e₂ = .above ∧
        chordLo pos e₂.1 < L.edgeBotVal pos e₁ ∧ L.edgeBotVal pos e₁ < chordHi pos e₂.1)
    else
      L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧
        ((L.edgeTopVal pos e₁ < L.edgeTopVal pos e₂ ∧ L.edgeBotVal pos e₂ < L.edgeBotVal pos e₁) ∨
         (L.edgeTopVal pos e₂ < L.edgeTopVal pos e₁ ∧ L.edgeBotVal pos e₁ < L.edgeBotVal pos e₂))

theorem layeredCombCrosses_iff {α : Type*} [LinearOrder α] (L : Layering G) (pos : V → α)
    (side : G.edgeSet → ArcSide) (e₁ e₂ : G.edgeSet) :
    layeredCombCrosses L pos side e₁ e₂ ↔
      if L.edgeIsIntralayer e₁ then
        if L.edgeIsIntralayer e₂ then
          L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧ side e₁ = side e₂ ∧
            IsChordCrossing pos e₁.1 e₂.1
        else
          (L.edgeMaxLayer e₁ = L.edgeMinLayer e₂ ∧ side e₁ = .below ∧
            chordLo pos e₁.1 < L.edgeTopVal pos e₂ ∧ L.edgeTopVal pos e₂ < chordHi pos e₁.1) ∨
          (L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧ side e₁ = .above ∧
            chordLo pos e₁.1 < L.edgeBotVal pos e₂ ∧ L.edgeBotVal pos e₂ < chordHi pos e₁.1)
      else
        if L.edgeIsIntralayer e₂ then
          (L.edgeMaxLayer e₂ = L.edgeMinLayer e₁ ∧ side e₂ = .below ∧
            chordLo pos e₂.1 < L.edgeTopVal pos e₁ ∧ L.edgeTopVal pos e₁ < chordHi pos e₂.1) ∨
          (L.edgeMaxLayer e₂ = L.edgeMaxLayer e₁ ∧ side e₂ = .above ∧
            chordLo pos e₂.1 < L.edgeBotVal pos e₁ ∧ L.edgeBotVal pos e₁ < chordHi pos e₂.1)
        else
          L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧
            ((L.edgeTopVal pos e₁ < L.edgeTopVal pos e₂ ∧
                L.edgeBotVal pos e₂ < L.edgeBotVal pos e₁) ∨
             (L.edgeTopVal pos e₂ < L.edgeTopVal pos e₁ ∧
                L.edgeBotVal pos e₁ < L.edgeBotVal pos e₂)) :=
  Iff.rfl

theorem layeredCombCrosses_symm {α : Type*} [LinearOrder α] (L : Layering G) (pos : V → α)
    (side : G.edgeSet → ArcSide) : Std.Symm (layeredCombCrosses L pos side) := by
  refine ⟨fun e₁ e₂ h ↦ ?_⟩
  unfold layeredCombCrosses at h ⊢
  split_ifs at h ⊢
  · exact ⟨h.1.symm, h.2.1.symm, isChordCrossing_symm h.2.2⟩
  · exact h
  · exact h
  · exact ⟨h.1.symm, h.2.symm⟩

theorem layeredCombCrosses_irrefl {α : Type*} [LinearOrder α] (L : Layering G) (pos : V → α)
    (side : G.edgeSet → ArcSide) : Std.Irrefl (layeredCombCrosses L pos side) := by
  refine ⟨fun e h ↦ ?_⟩
  unfold layeredCombCrosses at h
  split_ifs at h
  · exact isChordCrossing_irrefl pos _ h.2.2
  · rcases h.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl _ h1

/-- Combinatorial crossing count of a layered drawing. -/
noncomputable def layeredCombCrossings [Fintype V] (G : SimpleGraph V) {α : Type*} [LinearOrder α]
    (L : Layering G) (pos : V → α) (side : G.edgeSet → ArcSide) : ℕ := by
  classical
  exact unorderedPairCount (layeredCombCrosses L pos side) (layeredCombCrosses_symm L pos side)

theorem layeredCombCrossings_eq_unorderedPairCount [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {α : Type*} [LinearOrder α] (L : Layering G) (pos : V → α)
    (side : G.edgeSet → ArcSide) :
    layeredCombCrossings G L pos side =
      unorderedPairCount (layeredCombCrosses L pos side) (layeredCombCrosses_symm L pos side) := by
  classical
  unfold layeredCombCrossings
  convert rfl

/-- Top-line endpoint coordinate for a straight-line mode in Style 5 (`hi` for `straightUp`,
`lo` for `straightDown`). -/
def cylTopPos {α : Type*} [LinearOrder α] (pos : V → α) (m : CylindricEdgeMode) (e : Sym2 V) : α :=
  match m with
  | .straightUp => chordHi pos e
  | _ => chordLo pos e

theorem cylTopPos_straightUp {α : Type*} [LinearOrder α] (pos : V → α) (e : Sym2 V) :
    cylTopPos pos .straightUp e = chordHi pos e := by
  rfl

theorem cylTopPos_straightDown {α : Type*} [LinearOrder α] (pos : V → α) (e : Sym2 V) :
    cylTopPos pos .straightDown e = chordLo pos e := by
  rfl

/-- Bottom-line endpoint coordinate for a straight-line mode in Style 5 (`lo` for `straightUp`,
`hi` for `straightDown`). -/
def cylBotPos {α : Type*} [LinearOrder α] (pos : V → α) (m : CylindricEdgeMode) (e : Sym2 V) : α :=
  match m with
  | .straightUp => chordLo pos e
  | _ => chordHi pos e

theorem cylBotPos_straightUp {α : Type*} [LinearOrder α] (pos : V → α) (e : Sym2 V) :
    cylBotPos pos .straightUp e = chordLo pos e := by
  rfl

theorem cylBotPos_straightDown {α : Type*} [LinearOrder α] (pos : V → α) (e : Sym2 V) :
    cylBotPos pos .straightDown e = chordHi pos e := by
  rfl

/-- Combinatorial crossing predicate for Style 5 linear cylindric drawings (Lemmas 3, 4, and 5). -/
def cylindricCombCrosses {α : Type*} [LinearOrder α] (pos : V → α)
    (mode : G.edgeSet → CylindricEdgeMode) (e₁ e₂ : G.edgeSet) : Prop :=
  match mode e₁, mode e₂ with
  | .arcBelowTop, .arcBelowTop => IsChordCrossing pos e₁.1 e₂.1
  | .arcAboveBot, .arcAboveBot => IsChordCrossing pos e₁.1 e₂.1
  | .arcBelowTop, .arcAboveBot => False
  | .arcAboveBot, .arcBelowTop => False
  | .arcBelowTop, .straightUp =>
      chordLo pos e₁.1 < chordHi pos e₂.1 ∧ chordHi pos e₂.1 < chordHi pos e₁.1
  | .arcBelowTop, .straightDown =>
      chordLo pos e₁.1 < chordLo pos e₂.1 ∧ chordLo pos e₂.1 < chordHi pos e₁.1
  | .arcAboveBot, .straightUp =>
      chordLo pos e₁.1 < chordLo pos e₂.1 ∧ chordLo pos e₂.1 < chordHi pos e₁.1
  | .arcAboveBot, .straightDown =>
      chordLo pos e₁.1 < chordHi pos e₂.1 ∧ chordHi pos e₂.1 < chordHi pos e₁.1
  | .straightUp, .arcBelowTop =>
      chordLo pos e₂.1 < chordHi pos e₁.1 ∧ chordHi pos e₁.1 < chordHi pos e₂.1
  | .straightDown, .arcBelowTop =>
      chordLo pos e₂.1 < chordLo pos e₁.1 ∧ chordLo pos e₁.1 < chordHi pos e₂.1
  | .straightUp, .arcAboveBot =>
      chordLo pos e₂.1 < chordLo pos e₁.1 ∧ chordLo pos e₁.1 < chordHi pos e₂.1
  | .straightDown, .arcAboveBot =>
      chordLo pos e₂.1 < chordHi pos e₁.1 ∧ chordHi pos e₁.1 < chordHi pos e₂.1
  | m₁, m₂ =>
      (cylTopPos pos m₁ e₁.1 < cylTopPos pos m₂ e₂.1 ∧
        cylBotPos pos m₂ e₂.1 < cylBotPos pos m₁ e₁.1) ∨
      (cylTopPos pos m₂ e₂.1 < cylTopPos pos m₁ e₁.1 ∧
        cylBotPos pos m₁ e₁.1 < cylBotPos pos m₂ e₂.1)

theorem cylindricCombCrosses_iff {α : Type*} [LinearOrder α] (pos : V → α)
    (mode : G.edgeSet → CylindricEdgeMode) (e₁ e₂ : G.edgeSet) :
    cylindricCombCrosses pos mode e₁ e₂ ↔
      match mode e₁, mode e₂ with
      | .arcBelowTop, .arcBelowTop => IsChordCrossing pos e₁.1 e₂.1
      | .arcAboveBot, .arcAboveBot => IsChordCrossing pos e₁.1 e₂.1
      | .arcBelowTop, .arcAboveBot => False
      | .arcAboveBot, .arcBelowTop => False
      | .arcBelowTop, .straightUp =>
          chordLo pos e₁.1 < chordHi pos e₂.1 ∧ chordHi pos e₂.1 < chordHi pos e₁.1
      | .arcBelowTop, .straightDown =>
          chordLo pos e₁.1 < chordLo pos e₂.1 ∧ chordLo pos e₂.1 < chordHi pos e₁.1
      | .arcAboveBot, .straightUp =>
          chordLo pos e₁.1 < chordLo pos e₂.1 ∧ chordLo pos e₂.1 < chordHi pos e₁.1
      | .arcAboveBot, .straightDown =>
          chordLo pos e₁.1 < chordHi pos e₂.1 ∧ chordHi pos e₂.1 < chordHi pos e₁.1
      | .straightUp, .arcBelowTop =>
          chordLo pos e₂.1 < chordHi pos e₁.1 ∧ chordHi pos e₁.1 < chordHi pos e₂.1
      | .straightDown, .arcBelowTop =>
          chordLo pos e₂.1 < chordLo pos e₁.1 ∧ chordLo pos e₁.1 < chordHi pos e₂.1
      | .straightUp, .arcAboveBot =>
          chordLo pos e₂.1 < chordLo pos e₁.1 ∧ chordLo pos e₁.1 < chordHi pos e₂.1
      | .straightDown, .arcAboveBot =>
          chordLo pos e₂.1 < chordHi pos e₁.1 ∧ chordHi pos e₁.1 < chordHi pos e₂.1
      | m₁, m₂ =>
          (cylTopPos pos m₁ e₁.1 < cylTopPos pos m₂ e₂.1 ∧
            cylBotPos pos m₂ e₂.1 < cylBotPos pos m₁ e₁.1) ∨
          (cylTopPos pos m₂ e₂.1 < cylTopPos pos m₁ e₁.1 ∧
            cylBotPos pos m₁ e₁.1 < cylBotPos pos m₂ e₂.1) :=
  Iff.rfl

theorem cylindricCombCrosses_symm {α : Type*} [LinearOrder α] (pos : V → α)
    (mode : G.edgeSet → CylindricEdgeMode) : Std.Symm (cylindricCombCrosses pos mode) := by
  refine ⟨fun e₁ e₂ h ↦ ?_⟩
  unfold cylindricCombCrosses at h ⊢
  cases hm₁ : mode e₁ <;> cases hm₂ : mode e₂ <;> simp only [hm₁, hm₂] at h ⊢
  all_goals first | exact h | exact isChordCrossing_symm h | exact h.symm

theorem cylindricCombCrosses_irrefl {α : Type*} [LinearOrder α] (pos : V → α)
    (mode : G.edgeSet → CylindricEdgeMode) : Std.Irrefl (cylindricCombCrosses pos mode) := by
  refine ⟨fun e h ↦ ?_⟩
  unfold cylindricCombCrosses at h
  cases hm : mode e <;> simp only [hm] at h
  · exact isChordCrossing_irrefl pos _ h
  · exact isChordCrossing_irrefl pos _ h
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl _ h1
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl _ h1

/-- Combinatorial crossing count of a Style 5 drawing. -/
noncomputable def cylindricCombCrossings [Fintype V] (G : SimpleGraph V) {α : Type*} [LinearOrder α]
    (pos : V → α) (mode : G.edgeSet → CylindricEdgeMode) : ℕ := by
  classical
  exact unorderedPairCount (cylindricCombCrosses pos mode) (cylindricCombCrosses_symm pos mode)

theorem cylindricCombCrossings_eq_unorderedPairCount [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {α : Type*} [LinearOrder α] (pos : V → α)
    (mode : G.edgeSet → CylindricEdgeMode) :
    cylindricCombCrossings G pos mode =
      unorderedPairCount (cylindricCombCrosses pos mode) (cylindricCombCrosses_symm pos mode) := by
  classical
  unfold cylindricCombCrossings
  convert rfl

end CrossingPredicates

/-! ### Styles 2 and 4: Layer-respecting arc diagrams -/

section ArcDiagramStyles

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Style 4 drawing** (layer-respecting arc diagram with arcs above or below the horizontal
line, `main.tex:234-248`, `394-413`). -/
@[ext]
structure Style4Drawing (G : SimpleGraph V) (L : Layering G) where
  /-- Bijective horizontal placement `σ : V ≃ Fin |V|`. -/
  layout : V ≃ Fin (Fintype.card V)
  /-- Vertices of earlier layers appear strictly to the left of later layers. -/
  layerRespecting : IsLayerRespecting L layout
  /-- Choice of side (`above` or `below`) for each edge. -/
  edgeSide : G.edgeSet → ArcSide

/-- Open semicircular arc in `ℝ × ℝ` representing an edge in a Style 4 drawing. -/
noncomputable def Style4Drawing.edgeCurve {L : Layering G} (D : Style4Drawing G L)
    (e : G.edgeSet) : Set (ℝ × ℝ) :=
  openSemicircleArc
    (chordLo (fun v ↦ ((D.layout v).val : ℝ)) e.1)
    (chordHi (fun v ↦ ((D.layout v).val : ℝ)) e.1)
    0 (D.edgeSide e)

/-- Geometric crossing count of a Style 4 drawing. -/
noncomputable def Style4Drawing.crossings {L : Layering G} (D : Style4Drawing G L) : ℕ :=
  geometricCrossingCount G D.edgeCurve

/-- Exact geometric-to-combinatorial crossing equivalence for Style 4 (from Lemma 3). -/
theorem Style4Drawing.crossings_eq_comb {L : Layering G} (D : Style4Drawing G L) :
    D.crossings = arcCombCrossings G (fun v ↦ (D.layout v).val) D.edgeSide := by
  classical
  unfold Style4Drawing.crossings geometricCrossingCount arcCombCrossings
  refine unorderedPairCount_congr _ _ (fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ?_)
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have huv₁ : u₁ ≠ v₁ := G.ne_of_adj he₁
      have huv₂ : u₂ ≠ v₂ := G.ne_of_adj he₂
      have hinj : Function.Injective (fun v : V ↦ ((D.layout v).val : ℝ)) :=
        fun a b h ↦ D.layout.injective (Fin.ext (Nat.cast_injective h))
      unfold geomEdgeCrosses arcCombCrosses Style4Drawing.edgeCurve
      by_cases hside : D.edgeSide ⟨s(u₁, v₁), he₁⟩ = D.edgeSide ⟨s(u₂, v₂), he₂⟩
      · by_cases heq : s(u₁, v₁) = s(u₂, v₂)
        · have hsub : (⟨s(u₁, v₁), he₁⟩ : G.edgeSet) = ⟨s(u₂, v₂), he₂⟩ := Subtype.ext heq
          simp only [hsub, ne_eq, not_true_eq_false, false_and, false_iff, not_and]
          intro _; rw [heq]; exact isChordCrossing_irrefl (fun v ↦ (D.layout v).val) _
        · have hsub : (⟨s(u₁, v₁), he₁⟩ : G.edgeSet) ≠ ⟨s(u₂, v₂), he₂⟩ :=
            fun h ↦ heq (congrArg Subtype.val h)
          rw [hside]
          have hlem := openSemicircleArc_disjoint_iff_not_isChordCrossing
            (fun v ↦ ((D.layout v).val : ℝ)) hinj huv₁ huv₂ heq 0 (D.edgeSide ⟨s(u₂, v₂), he₂⟩)
          have hreal : IsChordCrossing (fun v ↦ ((D.layout v).val : ℝ)) s(u₁, v₁) s(u₂, v₂) ↔
              IsChordCrossing (fun v ↦ (D.layout v).val) s(u₁, v₁) s(u₂, v₂) :=
            isChordCrossing_comp_strictMono_iff (fun v ↦ (D.layout v).val)
              Nat.strictMono_cast s(u₁, v₁) s(u₂, v₂)
          simp only [hsub, ne_eq, not_false_eq_true, true_and, hlem, not_not, hreal]
      · simp only [hside, false_and, iff_false, not_and, not_not]
        intro _
        rw [Set.disjoint_left]
        intro p hp₁ hp₂
        rw [mem_openSemicircleArc_iff] at hp₁ hp₂
        rcases hp₁ with ⟨ha₁, hb₁, hy₁⟩
        rcases hp₂ with ⟨ha₂, hb₂, hy₂⟩
        have hpos₁ : 0 < semicircleHeight _ _ p.1 := semicircleHeight_pos ha₁ hb₁
        have hpos₂ : 0 < semicircleHeight _ _ p.1 := semicircleHeight_pos ha₂ hb₂
        cases hs₁ : D.edgeSide ⟨s(u₁, v₁), he₁⟩ <;> cases hs₂ : D.edgeSide ⟨s(u₂, v₂), he₂⟩
        · exact hside (hs₁.trans hs₂.symm)
        · simp only [hs₁, hs₂, ArcSide.sign_above, ArcSide.sign_below, zero_add, one_mul,
            neg_mul] at hy₁ hy₂
          linarith
        · simp only [hs₁, hs₂, ArcSide.sign_above, ArcSide.sign_below, zero_add, one_mul,
            neg_mul] at hy₁ hy₂
          linarith
        · exact hside (hs₁.trans hs₂.symm)

/-- **Style 2 drawing** (layer-respecting arc diagram with all arcs drawn above the horizontal
line, `main.tex:234-248`, `394-413`). -/
@[ext]
structure Style2Drawing (G : SimpleGraph V) (L : Layering G) where
  /-- Bijective horizontal placement `σ : V ≃ Fin |V|`. -/
  layout : V ≃ Fin (Fintype.card V)
  /-- Vertices of earlier layers appear strictly to the left of later layers. -/
  layerRespecting : IsLayerRespecting L layout

/-- Embed a Style 2 drawing into Style 4 with all edges drawn above the line. -/
def Style2Drawing.toStyle4 {L : Layering G} (D : Style2Drawing G L) : Style4Drawing G L where
  layout := D.layout
  layerRespecting := D.layerRespecting
  edgeSide _ := .above

/-- Open semicircular arc representing an edge in a Style 2 drawing. -/
noncomputable def Style2Drawing.edgeCurve {L : Layering G} (D : Style2Drawing G L)
    (e : G.edgeSet) : Set (ℝ × ℝ) :=
  D.toStyle4.edgeCurve e

/-- Geometric crossing count of a Style 2 drawing. -/
noncomputable def Style2Drawing.crossings {L : Layering G} (D : Style2Drawing G L) : ℕ :=
  geometricCrossingCount G D.edgeCurve

/-- Exact geometric-to-combinatorial crossing equivalence for Style 2 (from Lemma 3). -/
theorem Style2Drawing.crossings_eq_comb {L : Layering G} (D : Style2Drawing G L) :
    D.crossings = arcCombCrossings G (fun v ↦ (D.layout v).val) (fun _ ↦ .above) :=
  D.toStyle4.crossings_eq_comb

/-- Construct a concrete Style 2 geometric drawing from any per-layer ordering `π`. -/
noncomputable def mkStyle2Drawing {L : Layering G} (π : LayerOrdering L) : Style2Drawing G L where
  layout := linearLayoutOfLayerOrdering L π
  layerRespecting := isLayerRespecting_linearLayoutOfLayerOrdering L π

theorem mkStyle2Drawing_crossings {L : Layering G} (π : LayerOrdering L) :
    (mkStyle2Drawing π).crossings =
      arcCombCrossings G (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) (fun _ ↦ .above) :=
  (mkStyle2Drawing π).crossings_eq_comb

/-- Construct a concrete Style 4 geometric drawing from any per-layer ordering `π` and side
assignment `edgeSide`. -/
noncomputable def mkStyle4Drawing {L : Layering G} (π : LayerOrdering L)
    (edgeSide : G.edgeSet → ArcSide) : Style4Drawing G L where
  layout := linearLayoutOfLayerOrdering L π
  layerRespecting := isLayerRespecting_linearLayoutOfLayerOrdering L π
  edgeSide := edgeSide

theorem mkStyle4Drawing_crossings {L : Layering G} (π : LayerOrdering L)
    (edgeSide : G.edgeSet → ArcSide) :
    (mkStyle4Drawing π edgeSide).crossings =
      arcCombCrossings G (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) edgeSide :=
  (mkStyle4Drawing π edgeSide).crossings_eq_comb

end ArcDiagramStyles

end Papers.arxiv_2607_06968
