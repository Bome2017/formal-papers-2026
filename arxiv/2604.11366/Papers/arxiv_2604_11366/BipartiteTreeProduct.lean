/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin
   Győri, Casey Tompkins, Yichen Wang, "The Turán number of the Cartesian product of a star and an
   edge", arXiv:2604.11366v1, https://arxiv.org/abs/2604.11366. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteTuran
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2604_11366.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Turán Number of $K_2 \mathbin{\square} T$ and Constructed Bipartite Graphs

This module formalizes Section 4 and Theorem 1.3 of `arXiv:2604.11366v1` under standard Lean
axioms:
* `IsConstructedBipartiteGraph` and the general codegree embedding lemma
  (`isContained_of_isConstructedBipartiteGraph`), instantiated on $K_2 \mathbin{\square} T$ for
  every finite tree $T$ (`isConstructedBipartiteGraph_boxProd_of_isTree`,
  `isContained_boxProd_of_isTree`) and on $K_{2, t}$ for $t \ge 2$
  (`isConstructedBipartiteGraph_completeBipartiteGraph_two`).
* The Type-1 / Type-2 deletion and triple-recording procedure (`exists_recordedTriples_of_free`,
  `sum_choose_degree_sub_le_of_free_isConstructedBipartiteGraph`,
  `sq_sub_div_le_recordedTriples_of_free`).
* Asymptotic upper bounds on $\mathrm{ex}_{\mathrm{bip}}(n, F)$,
  $\mathrm{ex}_{\mathrm{bip}}(n, K_2 \mathbin{\square} T)$, and $\mathrm{ex}_{\mathrm{bip}}(n, B_t)$
  (`eventually_bipartiteExtremalNumber_le_of_isConstructedBipartiteGraph`,
  `eventually_bipartiteExtremalNumber_boxProd_tree_le`,
  `eventually_bipartiteExtremalNumber_bookCycleGraph_le`).
-/

public section

open Filter Finset
open scoped SimpleGraph Topology

namespace Papers.arxiv_2604_11366

/-! ### Constructed Bipartite Graphs and Structural API -/

section ConstructedFamily

universe u

/-- Inductive family of bipartite graphs $(F, A, B)$ built from a single edge by repeatedly
selecting an edge $ab$ ($a \in A$, $b \in B$), adding $c \notin A \cup B$ to $A$ and a nonempty
finite set $D$ to $B$, and adding edge $bc$ plus edges $au, cu$ for $u \in D$. -/
inductive IsConstructedBipartiteGraph :
    ∀ {W : Type u}, SimpleGraph W → Set W → Set W → Prop
  | singleEdge {W : Type u} (a b : W) (hab : a ≠ b) (hspan : ({a} : Set W) ∪ {b} = Set.univ) :
      IsConstructedBipartiteGraph (SimpleGraph.fromEdgeSet {s(a, b)}) {a} {b}
  | step {W₀ W : Type u} {F₀ : SimpleGraph W₀} {A₀ B₀ : Set W₀}
      (h₀ : IsConstructedBipartiteGraph F₀ A₀ B₀) (ι : W₀ ↪ W) {a b : W₀}
      (hab : F₀.Adj a b) (ha : a ∈ A₀) (hb : b ∈ B₀) (c : W) (hc : c ∉ Set.range ι)
      (D : Finset W) (hD_ne : D.Nonempty) (hD_disj : Disjoint (D : Set W) (Set.range ι))
      (hcD : c ∉ D) (hspan : insert c (ι '' A₀) ∪ (ι '' B₀ ∪ (D : Set W)) = Set.univ) :
      IsConstructedBipartiteGraph
        (F₀.map ι ⊔ SimpleGraph.fromEdgeSet
          ({s(ι b, c)} ∪ (D : Set W).image (fun u ↦ s(ι a, u)) ∪
            (D : Set W).image (fun u ↦ s(c, u))))
        (insert c (ι '' A₀)) (ι '' B₀ ∪ (D : Set W))
  | ofIso {W₁ W₂ : Type u} {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
      {A₁ B₁ : Set W₁} {A₂ B₂ : Set W₂} (h₁ : IsConstructedBipartiteGraph F₁ A₁ B₁)
      (e : F₁ ≃g F₂) (hA : e '' A₁ = A₂) (hB : e '' B₁ = B₂) :
      IsConstructedBipartiteGraph F₂ A₂ B₂

/-- The parts $A$ and $B$ of any constructed bipartite graph cover the entire vertex type. -/
theorem IsConstructedBipartiteGraph.union_eq_univ {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (h : IsConstructedBipartiteGraph F A B) : A ∪ B = Set.univ := by
  induction h with
  | singleEdge _ _ _ hspan => exact hspan
  | step _ _ _ _ _ _ _ _ _ _ _ hspan => exact hspan
  | ofIso _ e hA hB ih =>
    rw [← hA, ← hB, ← Set.image_union, ih]
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨e.symm x, Set.mem_univ _, e.apply_symm_apply x⟩⟩

/-- Every constructed bipartite graph $(F, A, B)$ has bipartition $(A, B)$. -/
theorem IsConstructedBipartiteGraph.isBipartiteWith {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (h : IsConstructedBipartiteGraph F A B) : F.IsBipartiteWith A B := by
  induction h with
  | singleEdge a b hab _ =>
    refine ⟨Set.disjoint_singleton.mpr hab, fun _ _ hxy ↦ ?_⟩
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  | step _ ι _ ha hb c hc D _ hD_disj hcD _ ih =>
    refine ⟨Set.disjoint_left.mpr ?_, fun _ _ hxy ↦ ?_⟩
    · rintro w (rfl | ⟨u, huA, rfl⟩) (⟨v, hvB, hv⟩ | hwD)
      · exact hc ⟨v, hv⟩
      · exact hcD (Finset.mem_coe.mp hwD)
      · exact Set.disjoint_left.mp ih.disjoint huA (ι.injective hv ▸ hvB)
      · exact Set.disjoint_left.mp hD_disj hwD ⟨u, rfl⟩
    · rw [SimpleGraph.sup_adj] at hxy
      rcases hxy with hmap | hnew
      · rw [SimpleGraph.map_adj] at hmap
        obtain ⟨u, v, huv, rfl, rfl⟩ := hmap
        rcases ih.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact Or.inl ⟨Or.inr ⟨u, huA, rfl⟩, Or.inl ⟨v, hvB, rfl⟩⟩
        · exact Or.inr ⟨Or.inl ⟨u, huB, rfl⟩, Or.inr ⟨v, hvA, rfl⟩⟩
      · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_image, Finset.mem_coe, Sym2.eq_iff] at hnew
        rcases hnew.1 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨u, huD, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
            ⟨u, huD, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨Or.inl ⟨_, hb, rfl⟩, Or.inl rfl⟩
        · exact Or.inl ⟨Or.inl rfl, Or.inl ⟨_, hb, rfl⟩⟩
        · exact Or.inl ⟨Or.inr ⟨_, ha, rfl⟩, Or.inr huD⟩
        · exact Or.inr ⟨Or.inr huD, Or.inr ⟨_, ha, rfl⟩⟩
        · exact Or.inl ⟨Or.inl rfl, Or.inr huD⟩
        · exact Or.inr ⟨Or.inr huD, Or.inl rfl⟩
  | ofIso _ e hA hB ih =>
    subst hA; subst hB
    refine ⟨Set.disjoint_left.mpr ?_, fun x y hxy ↦ ?_⟩
    · rintro _ ⟨u, huA, rfl⟩ ⟨v, hvB, hv⟩
      exact Set.disjoint_left.mp ih.disjoint huA (e.injective hv ▸ hvB)
    rcases ih.mem_of_adj ((e.symm.map_adj_iff).mpr hxy) with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · exact Or.inl ⟨⟨e.symm x, huA, e.apply_symm_apply x⟩, ⟨e.symm y, hvB, e.apply_symm_apply y⟩⟩
    · exact Or.inr ⟨⟨e.symm x, huB, e.apply_symm_apply x⟩, ⟨e.symm y, hvA, e.apply_symm_apply y⟩⟩

/-- Every constructed bipartite graph is bipartite. -/
theorem IsConstructedBipartiteGraph.isBipartite {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (h : IsConstructedBipartiteGraph F A B) : F.IsBipartite :=
  h.isBipartiteWith.isBipartite

/-- The vertex type of any constructed bipartite graph is finite. -/
theorem IsConstructedBipartiteGraph.finite {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (h : IsConstructedBipartiteGraph F A B) : Finite W := by
  induction h with
  | singleEdge a b _ hspan =>
    exact Set.finite_univ_iff.mp (hspan ▸ (Set.finite_singleton a).union (Set.finite_singleton b))
  | step _ ι _ _ _ c _ D _ _ _ hspan ih =>
    apply Set.finite_univ_iff.mp; rw [← hspan]
    exact ((Set.toFinite (ι '' _)).insert c).union ((Set.toFinite (ι '' _)).union D.finite_toSet)
  | ofIso _ e _ _ ih => exact Finite.of_equiv _ e.toEquiv

/-- Both parts $A$ and $B$ of a constructed bipartite graph are finite sets. -/
theorem IsConstructedBipartiteGraph.finite_parts {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (h : IsConstructedBipartiteGraph F A B) : A.Finite ∧ B.Finite := by
  have := h.finite; exact ⟨Set.toFinite A, Set.toFinite B⟩

private lemma card_union_image_finset_eq {W₀ W : Type u} [Finite W₀] (ι : W₀ ↪ W) (B₀ : Set W₀)
    (D : Finset W) (hD_disj : Disjoint (D : Set W) (Set.range ι)) :
    Nat.card ↑(ι '' B₀ ∪ (D : Set W)) = Nat.card B₀ + D.card := by
  classical
  have eB : B₀ ⊕ D ≃ ↑(ι '' B₀ ∪ (D : Set W)) :=
    { toFun := fun | .inl u => ⟨ι u.1, Or.inl ⟨u.1, u.2, rfl⟩⟩ | .inr d => ⟨d.1, Or.inr d.2⟩
      invFun := fun w ↦
        if hwD : w.1 ∈ D then .inr ⟨w.1, hwD⟩
        else .inl ⟨(w.2.resolve_right (Finset.mem_coe.not.mpr hwD)).choose,
          (w.2.resolve_right (Finset.mem_coe.not.mpr hwD)).choose_spec.1⟩
      left_inv := fun
        | .inl u => by
            have hnotD : ι u.1 ∉ D :=
              fun h ↦ Set.disjoint_left.mp hD_disj (Finset.mem_coe.mpr h) ⟨u.1, rfl⟩
            simp only [hnotD, ↓reduceDIte, Sum.inl.injEq]
            exact Subtype.ext (ι.injective ((Or.inl ⟨u.1, u.2, rfl⟩ :
              ι u.1 ∈ ι '' B₀ ∪ (D : Set W)).resolve_right
                (Finset.mem_coe.not.mpr hnotD)).choose_spec.2)
        | .inr d => by simp [d.2]
      right_inv := fun ⟨w, hw⟩ ↦ by
        by_cases hwD : w ∈ D
        · simp [hwD]
        · simp only [hwD, ↓reduceDIte]
          exact Subtype.ext (hw.resolve_right (Finset.mem_coe.not.mpr hwD)).choose_spec.2 }
  have hD_card : Nat.card D = D.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe D)
  rw [Nat.card_congr eB.symm, Nat.card_sum, hD_card]

private lemma card_insert_image_eq {W₀ W : Type u} [Finite W₀] (ι : W₀ ↪ W) (A₀ : Set W₀)
    {c : W} (hc : c ∉ Set.range ι) :
    Nat.card ↑(insert c (ι '' A₀)) = Nat.card A₀ + 1 := by
  classical
  have hdisj : Disjoint (({c} : Finset W) : Set W) (Set.range ι) := by
    rw [Finset.coe_singleton, Set.disjoint_singleton_left]; exact hc
  have heq : insert c (ι '' A₀) = ι '' A₀ ∪ (({c} : Finset W) : Set W) := by
    simp [Set.union_comm]
  rw [heq, card_union_image_finset_eq ι A₀ {c} hdisj, Finset.card_singleton]

private lemma natCard_parts_props {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (h : IsConstructedBipartiteGraph F A B) :
    1 ≤ Nat.card A ∧ 1 ≤ Nat.card B ∧ Nat.card A ≤ Nat.card B := by
  induction h with
  | singleEdge _ _ _ _ => simp
  | step h₀ ι _ _ _ c hc D hD_ne hD_disj _ _ ih =>
    have := h₀.finite
    rw [card_insert_image_eq ι _ hc, card_union_image_finset_eq ι _ D hD_disj]
    have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr hD_ne
    omega
  | ofIso _ e hA hB ih =>
    subst hA; subst hB
    rw [Nat.card_congr (Equiv.Set.image e _ e.injective).symm,
      Nat.card_congr (Equiv.Set.image e _ e.injective).symm]
    exact ih

/-- The right part $B$ of any constructed bipartite graph has size at least $1$. -/
theorem IsConstructedBipartiteGraph.one_le_card_right {W : Type u} {F : SimpleGraph W}
    {A B : Set W} (h : IsConstructedBipartiteGraph F A B) : 1 ≤ Nat.card B :=
  (natCard_parts_props h).2.1

/-- In any constructed bipartite graph $(F, A, B)$, $|A| \le |B|$. -/
theorem IsConstructedBipartiteGraph.card_left_le_card_right {W : Type u} {F : SimpleGraph W}
    {A B : Set W} (h : IsConstructedBipartiteGraph F A B) : Nat.card A ≤ Nat.card B :=
  (natCard_parts_props h).2.2

/-- Every constructed bipartite graph has at least one edge ($F \ne \bot$). -/
theorem IsConstructedBipartiteGraph.ne_bot {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (h : IsConstructedBipartiteGraph F A B) : F ≠ ⊥ := by
  induction h with
  | singleEdge a b hab _ =>
    intro hbot; have hadj : (SimpleGraph.fromEdgeSet {s(a, b)}).Adj a b := by simp [hab]
    rw [hbot] at hadj; exact hadj
  | @step W₀ W F₀ _ _ _ ι a b _ _ _ c hc D _ _ _ _ _ =>
    intro hbot
    have hadj : (SimpleGraph.fromEdgeSet
        ({s(ι b, c)} ∪ (D : Set W).image (fun u ↦ s(ι a, u)) ∪
          (D : Set W).image (fun u ↦ s(c, u)))).Adj (ι b) c := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Or.inl (Or.inl rfl), fun heq ↦ hc ⟨b, heq⟩⟩
    have hsup : (F₀.map ι ⊔ SimpleGraph.fromEdgeSet
        ({s(ι b, c)} ∪ (D : Set W).image (fun u ↦ s(ι a, u)) ∪
          (D : Set W).image (fun u ↦ s(c, u)))).Adj (ι b) c := Or.inr hadj
    rw [hbot] at hsup; exact hsup
  | ofIso _ e _ _ ih =>
    intro hbot; apply ih; ext x y; simpa [hbot] using e.map_adj_iff.symm

/-- Every constructed bipartite graph $(F, A, B)$ with $|B| \le t$ embeds into $K_{t, t}$. -/
theorem IsConstructedBipartiteGraph.isContained_completeBipartiteGraph {W : Type u}
    {F : SimpleGraph W} {A B : Set W} (h : IsConstructedBipartiteGraph F A B)
    {t : ℕ} (ht : Nat.card B ≤ t) : F ⊑ completeBipartiteGraph (Fin t) (Fin t) := by
  classical
  have := h.finite
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hAB_le : Fintype.card A ≤ t := by
    rw [← Nat.card_eq_fintype_card]; exact h.card_left_le_card_right.trans ht
  have hB_le : Fintype.card B ≤ t := by rwa [← Nat.card_eq_fintype_card]
  let embA : A ↪ Fin t := (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb hAB_le)
  let embB : B ↪ Fin t := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb hB_le)
  have hmemB {w : W} (hwA : w ∉ A) : w ∈ B :=
    (h.union_eq_univ.symm ▸ Set.mem_univ w).resolve_left hwA
  let f : W → Fin t ⊕ Fin t := fun w ↦
    if hw : w ∈ A then Sum.inl (embA ⟨w, hw⟩) else Sum.inr (embB ⟨w, hmemB hw⟩)
  refine ⟨{
    toHom := {
      toFun := f
      map_rel' := fun {x y} hxy ↦ by
        rcases h.isBipartiteWith.mem_of_adj hxy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
        · have hyA : y ∉ A := fun hA ↦ Set.disjoint_left.mp h.isBipartiteWith.disjoint hA hyB
          simp [f, hxA, hyA]
        · have hxA : x ∉ A := fun hA ↦ Set.disjoint_left.mp h.isBipartiteWith.disjoint hA hxB
          simp [f, hxA, hyA] }
    injective' := fun x y hxy ↦ by
      change f x = f y at hxy
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;>
        simp only [f, hxA, hyA, ↓reduceDIte] at hxy
      · exact congrArg Subtype.val (embA.injective (Sum.inl.inj hxy))
      · nomatch hxy
      · nomatch hxy
      · exact congrArg Subtype.val (embB.injective (Sum.inr.inj hxy)) }⟩

end ConstructedFamily

/-! ### Codegree Embedding Theorem (`generallemma`) -/

section CodegreeEmbedding

universe u

private lemma card_filter_univ_eq_natCard {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] : (Finset.univ.filter (· ∈ S)).card = Nat.card S := by
  have e : {x // x ∈ Finset.univ.filter (· ∈ S)} ≃ S :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
     fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]

/-- Inductive strengthening of the codegree embedding theorem: if $(F, A, B)$ is constructed with
$|B| \le t$ and every edge $xy$ ($x \in X$, $y \in Y$) of a nonempty bipartite graph $G$ has at
least $t$ neighbors $z \in N_G(y)$ satisfying $d_G(\{x, z\}) \ge t$, then $F$ embeds into $G$
via an injective graph homomorphism mapping $A$ into $X$ and $B$ into $Y$. -/
theorem exists_injHom_of_isConstructedBipartiteGraph
    {W : Type u} {F : SimpleGraph W} {A B : Set W} (hF : IsConstructedBipartiteGraph F A B)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} (hbip : G.IsBipartiteWith X Y) (hne : 1 ≤ #G.edgeFinset)
    {t : ℕ} (ht : Nat.card B ≤ t)
    (hcodeg : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ X → y ∈ Y →
      t ≤ #((G.neighborFinset y).filter fun z ↦ t ≤ codegree G {x, z})) :
    ∃ φ : F →g G, Function.Injective φ ∧ (∀ a ∈ A, φ a ∈ X) ∧ (∀ b ∈ B, φ b ∈ Y) := by
  induction hF with
  | singleEdge a b hab hspan =>
    classical
    obtain ⟨e, he⟩ := Finset.card_pos.mp hne
    obtain ⟨x₀, y₀, hx₀, hy₀, hadj₀⟩ : ∃ x₀ y₀, x₀ ∈ X ∧ y₀ ∈ Y ∧ G.Adj x₀ y₀ := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        rcases hbip.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
        · exact ⟨u, v, huX, hvY, huv⟩
        · exact ⟨v, u, hvX, huY, huv.symm⟩
    let φ_fun : _ → V := fun w ↦ if w = a then x₀ else y₀
    refine ⟨{
      toFun := φ_fun
      map_rel' := fun {w₁ w₂} hw ↦ by
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hw
        rcases hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [φ_fun, hab.symm, hadj₀, hadj₀.symm] }, ?_, ?_, ?_⟩
    · intro w₁ w₂ hEq
      change φ_fun w₁ = φ_fun w₂ at hEq
      rcases hspan.symm ▸ Set.mem_univ w₁ with rfl | rfl <;>
        rcases hspan.symm ▸ Set.mem_univ w₂ with rfl | rfl
      · rfl
      · simp [φ_fun, hab.symm, hadj₀.ne] at hEq
      · simp [φ_fun, hab.symm, hadj₀.ne.symm] at hEq
      · rfl
    · intro w hw; rw [Set.mem_singleton_iff.mp hw]; simp [φ_fun, hx₀]
    · intro w hw; rw [Set.mem_singleton_iff.mp hw]; simp [φ_fun, hab.symm, hy₀]
  | @step W₀ W F₀ A₀ B₀ h₀ ι a b hab ha hb c hc D hD_ne hD_disj hcD hspan ih =>
    classical
    have := h₀.finite
    let _ : Fintype W₀ := Fintype.ofFinite W₀
    have hcardB : Nat.card ↑(ι '' B₀ ∪ (D : Set W)) = Nat.card B₀ + D.card :=
      card_union_image_finset_eq ι B₀ D hD_disj
    have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr hD_ne
    obtain ⟨φ₀, hφ₀_inj, hφ₀A, hφ₀B⟩ := ih (by omega)
    let A₀f : Finset W₀ := Finset.univ.filter (· ∈ A₀)
    let B₀f : Finset W₀ := Finset.univ.filter (· ∈ B₀)
    have hA₀f_card : A₀f.card = Nat.card A₀ := card_filter_univ_eq_natCard A₀
    have hB₀f_card : B₀f.card = Nat.card B₀ := card_filter_univ_eq_natCard B₀
    have hAB₀ : A₀f.card ≤ B₀f.card := by
      rw [hA₀f_card, hB₀f_card]; exact h₀.card_left_le_card_right
    have hxX : φ₀ a ∈ X := hφ₀A a ha
    have hyY : φ₀ b ∈ Y := hφ₀B b hb
    let Z : Finset V := (G.neighborFinset (φ₀ b)).filter fun z ↦ t ≤ codegree G {φ₀ a, z}
    have hZ_card : t ≤ Z.card := hcodeg (φ₀.map_adj hab) hxX hyY
    have hZ_sdiff_pos : 0 < (Z \ A₀f.image φ₀).card := by
      have := Finset.card_image_le (f := φ₀) (s := A₀f)
      have := Finset.le_card_sdiff (A₀f.image φ₀) Z
      omega
    obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hZ_sdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz_mem
    rcases hz_mem with ⟨⟨hby_z, hz_codeg⟩, hz_not_A₀⟩
    have hzX : z ∈ X := by
      rcases hbip.mem_of_adj hby_z with ⟨hY1, _⟩ | ⟨_, hX2⟩
      · exact absurd hyY (Set.disjoint_left.mp hbip.disjoint hY1)
      · exact hX2
    have hz_not_range (u : W₀) : z ≠ φ₀ u := fun heq ↦ by
      rcases (h₀.union_eq_univ.symm ▸ Set.mem_univ u : u ∈ A₀ ∪ B₀) with huA | huB
      · exact hz_not_A₀ (Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huA⟩, heq.symm⟩)
      · exact Set.disjoint_left.mp hbip.disjoint hzX (heq ▸ hφ₀B u huB)
    let N : Finset V := commonNeighborsFinset G {φ₀ a, z}
    have hN_card : t ≤ N.card := by rwa [codegree_def] at hz_codeg
    have hN_sub_Y : ∀ v ∈ N, v ∈ Y := fun v hv ↦
      hbip.mem_of_mem_adj hxX ((mem_commonNeighborsFinset.mp hv) (φ₀ a) (by simp))
    let M : Finset V := N \ B₀f.image φ₀
    have hDM : D.card ≤ M.card := by
      dsimp only [M]
      have := Finset.le_card_sdiff (B₀f.image φ₀) N
      have := Finset.card_image_le (f := φ₀) (s := B₀f)
      omega
    let ψ : D ↪ M :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe D)).toEmbedding.trans
        ((Fin.castLEEmb hDM).trans
          (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm.toEmbedding)
    have hψ_N (d : D) : (ψ d).1 ∈ N := (Finset.mem_sdiff.mp (ψ d).2).1
    have hψ_Y (d : D) : (ψ d).1 ∈ Y := hN_sub_Y _ (hψ_N d)
    have hψ_not_range (d : D) (u : W₀) : (ψ d).1 ≠ φ₀ u := fun heq ↦ by
      rcases (h₀.union_eq_univ.symm ▸ Set.mem_univ u : u ∈ A₀ ∪ B₀) with huA | huB
      · exact Set.disjoint_left.mp hbip.disjoint (hφ₀A u huA) (heq ▸ hψ_Y d)
      · exact (Finset.mem_sdiff.mp (ψ d).2).2
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huB⟩, heq.symm⟩)
    have hψ_ne_z (d : D) : (ψ d).1 ≠ z :=
      fun heq ↦ Set.disjoint_left.mp hbip.disjoint hzX (heq ▸ hψ_Y d)
    let φ_fun : W → V := fun w ↦
      if w = c then z
      else if hwD : w ∈ D then (ψ ⟨w, hwD⟩).1
      else if hwι : ∃ u : W₀, ι u = w then φ₀ hwι.choose
      else z
    have hφ_c : φ_fun c = z := by simp [φ_fun]
    have hφ_D {u : W} (hu : u ∈ D) : φ_fun u = (ψ ⟨u, hu⟩).1 := by
      simp [φ_fun, show u ≠ c from fun h ↦ hcD (h ▸ hu), hu]
    have hφ_ι (u : W₀) : φ_fun (ι u) = φ₀ u := by
      have huc : ι u ≠ c := fun h ↦ hc ⟨u, h⟩
      have huD : ι u ∉ D := fun h ↦ Set.disjoint_left.mp hD_disj (Finset.mem_coe.mpr h) ⟨u, rfl⟩
      simp only [φ_fun, huc, huD, ↓reduceIte, ↓reduceDIte]
      split_ifs with hmem
      · exact congrArg φ₀ (ι.injective hmem.choose_spec)
      · exact absurd ⟨u, rfl⟩ hmem
    clear_value φ_fun
    have hw_cases (w : W) : w = c ∨ w ∈ D ∨ ∃ u : W₀, ι u = w := by
      rcases (hspan.symm ▸ Set.mem_univ w :
          w ∈ insert c (ι '' A₀) ∪ (ι '' B₀ ∪ (D : Set W))) with
        (hwc | ⟨u, _, rfl⟩) | (⟨u, _, rfl⟩ | hwD)
      · exact Or.inl hwc
      · exact Or.inr (Or.inr ⟨u, rfl⟩)
      · exact Or.inr (Or.inr ⟨u, rfl⟩)
      · exact Or.inr (Or.inl (Finset.mem_coe.mp hwD))
    refine ⟨{
      toFun := φ_fun
      map_rel' := fun {w₁ w₂} hw ↦ by
        rw [SimpleGraph.sup_adj] at hw
        rcases hw with hmap | hnew
        · rw [SimpleGraph.map_adj] at hmap
          obtain ⟨u₁, u₂, hu₁₂, rfl, rfl⟩ := hmap
          rw [hφ_ι, hφ_ι]; exact φ₀.map_adj hu₁₂
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_singleton_iff,
            Set.mem_image, Finset.mem_coe, Sym2.eq_iff] at hnew
          rcases hnew.1 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨u, huD, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
              ⟨u, huD, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · rw [hφ_ι, hφ_c]; exact hby_z
          · rw [hφ_c, hφ_ι]; exact hby_z.symm
          · rw [hφ_ι, hφ_D huD]; exact (mem_commonNeighborsFinset.mp (hψ_N ⟨u, huD⟩)) (φ₀ a)
              (by simp)
          · rw [hφ_D huD, hφ_ι]; exact ((mem_commonNeighborsFinset.mp (hψ_N ⟨u, huD⟩)) (φ₀ a)
              (by simp)).symm
          · rw [hφ_c, hφ_D huD]; exact (mem_commonNeighborsFinset.mp (hψ_N ⟨u, huD⟩)) z (by simp)
          · rw [hφ_D huD, hφ_c]; exact ((mem_commonNeighborsFinset.mp (hψ_N ⟨u, huD⟩)) z
              (by simp)).symm }, ?_, ?_, ?_⟩
    · intro w₁ w₂ hEq
      change φ_fun w₁ = φ_fun w₂ at hEq
      rcases hw_cases w₁ with hw₁c | hw₁D | ⟨u₁, rfl⟩ <;>
        rcases hw_cases w₂ with hw₂c | hw₂D | ⟨u₂, rfl⟩
      · exact hw₁c.trans hw₂c.symm
      · rw [hw₁c, hφ_c, hφ_D hw₂D] at hEq; exact absurd hEq.symm (hψ_ne_z _)
      · rw [hw₁c, hφ_c, hφ_ι] at hEq; exact absurd hEq (hz_not_range u₂)
      · rw [hw₂c, hφ_D hw₁D, hφ_c] at hEq; exact absurd hEq (hψ_ne_z _)
      · rw [hφ_D hw₁D, hφ_D hw₂D] at hEq
        exact congrArg Subtype.val (ψ.injective (Subtype.ext hEq))
      · rw [hφ_D hw₁D, hφ_ι] at hEq; exact absurd hEq (hψ_not_range _ u₂)
      · rw [hw₂c, hφ_ι, hφ_c] at hEq; exact absurd hEq.symm (hz_not_range u₁)
      · rw [hφ_ι, hφ_D hw₂D] at hEq; exact absurd hEq.symm (hψ_not_range _ u₁)
      · rw [hφ_ι, hφ_ι] at hEq; exact congrArg ι (hφ₀_inj hEq)
    · rintro w (hwc | ⟨u, huA, rfl⟩)
      · change φ_fun w ∈ X; rw [hwc, hφ_c]; exact hzX
      · change φ_fun (ι u) ∈ X; rw [hφ_ι]; exact hφ₀A u huA
    · rintro w (⟨u, huB, rfl⟩ | hwD)
      · change φ_fun (ι u) ∈ Y; rw [hφ_ι]; exact hφ₀B u huB
      · change φ_fun w ∈ Y; rw [hφ_D (Finset.mem_coe.mp hwD)]; exact hψ_Y _
  | ofIso _ e hA hB ih =>
    subst hA; subst hB
    rw [Nat.card_congr (Equiv.Set.image e _ e.injective).symm] at ht
    obtain ⟨φ₁, hφ₁_inj, hφ₁A, hφ₁B⟩ := ih ht
    refine ⟨φ₁.comp e.symm.toHom, hφ₁_inj.comp e.symm.injective, ?_, ?_⟩
    · rintro _ ⟨u, huA, rfl⟩; simpa using hφ₁A u huA
    · rintro _ ⟨u, huB, rfl⟩; simpa using hφ₁B u huB

/-- General codegree embedding theorem: if $(F, A, B)$ is constructed with $|B| = t$ and $G$ is a
bipartite graph with parts $(X, Y)$ and at least one edge such that for every edge $xy$ ($x \in X$,
$y \in Y$), at least $t$ neighbors $z \in N_G(y)$ satisfy $d_G(\{x, z\}) \ge t$, then
$F \sqsubseteq G$. -/
theorem isContained_of_isConstructedBipartiteGraph
    {W : Type u} {F : SimpleGraph W} {A B : Set W} (hF : IsConstructedBipartiteGraph F A B)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} (hbip : G.IsBipartiteWith X Y) (hne : 1 ≤ #G.edgeFinset)
    {t : ℕ} (ht : Nat.card B = t)
    (hcodeg : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ X → y ∈ Y →
      t ≤ #((G.neighborFinset y).filter fun z ↦ t ≤ codegree G {x, z})) : F ⊑ G := by
  obtain ⟨φ, hφ_inj, _, _⟩ :=
    exists_injHom_of_isConstructedBipartiteGraph hF hbip hne ht.le hcodeg
  exact ⟨⟨φ, hφ_inj⟩⟩

end CodegreeEmbedding

/-! ### Instantiations: $K_2 \mathbin{\square} T$ for Trees and $K_{2, t}$ -/

section ConcreteInstantiations

universe u

private lemma fin_two_sub_self_ne (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide

private lemma fin_two_eq_one_sub_of_ne {i j : Fin 2} (h : i ≠ j) : i = 1 - j := by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma card_treeBoxPart_eq {U : Type u} [Fintype U] (f : U → Fin 2) :
    Nat.card {p : Fin 2 × U | p.1 = f p.2} = Fintype.card U ∧
      Nat.card {p : Fin 2 × U | p.1 ≠ f p.2} = Fintype.card U := by
  have eL : U ≃ {p : Fin 2 × U | p.1 = f p.2} :=
    ⟨fun u ↦ ⟨(f u, u), rfl⟩, fun p ↦ p.1.2, fun _ ↦ rfl,
      fun ⟨⟨_, _⟩, hi⟩ ↦ Subtype.ext (Prod.ext hi.symm rfl)⟩
  have eR : U ≃ {p : Fin 2 × U | p.1 ≠ f p.2} :=
    ⟨fun u ↦ ⟨(1 - f u, u), fin_two_sub_self_ne (f u)⟩, fun p ↦ p.1.2, fun _ ↦ rfl,
      fun ⟨⟨_, _⟩, hi⟩ ↦ Subtype.ext (Prod.ext (fin_two_eq_one_sub_of_ne hi).symm rfl)⟩
  exact ⟨(Nat.card_congr eL.symm).trans Nat.card_eq_fintype_card,
    (Nat.card_congr eR.symm).trans Nat.card_eq_fintype_card⟩

private lemma isConstructedBipartiteGraph_boxProd_aux :
    ∀ (n : ℕ) {U : Type u} [Fintype U] {T : SimpleGraph U},
      Fintype.card U = n → T.IsTree → ∀ (col : T.Coloring (Fin 2)),
      IsConstructedBipartiteGraph ((⊤ : SimpleGraph (Fin 2)) □ T)
        {p : Fin 2 × U | p.1 = col p.2} {p : Fin 2 × U | p.1 ≠ col p.2}
  | 0, U, _, T, hcard, hT, _ => by
      have : Nonempty U := hT.connected.nonempty
      exact absurd hcard (Nat.ne_of_gt Fintype.card_pos)
  | n + 1, U, _, T, hcard, hT, col => by
      classical
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        let u₀ : U := hT.connected.nonempty.some
        have hu_eq (u : U) : u = u₀ := Subsingleton.elim u u₀
        let a : Fin 2 × U := (col u₀, u₀)
        let b : Fin 2 × U := (1 - col u₀, u₀)
        have hab : a ≠ b := fun h ↦ fin_two_sub_self_ne (col u₀) (Prod.ext_iff.mp h).1.symm
        have hA_eq : {p : Fin 2 × U | p.1 = col p.2} = {a} := by
          ext ⟨i, u⟩; rw [hu_eq u]; change i = col u₀ ↔ (i, u₀) = (col u₀, u₀); simp
        have hB_eq : {p : Fin 2 × U | p.1 ≠ col p.2} = {b} := by
          ext ⟨i, u⟩; rw [hu_eq u]; change i ≠ col u₀ ↔ (i, u₀) = (1 - col u₀, u₀)
          simp only [Prod.mk.injEq, and_true]
          generalize col u₀ = c₀; fin_cases i <;> fin_cases c₀ <;> decide
        have hspan : ({a} : Set (Fin 2 × U)) ∪ {b} = Set.univ := by
          rw [← hA_eq, ← hB_eq]; ext ⟨i, u⟩; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ em (i = col u)⟩
        have hG_eq : (⊤ : SimpleGraph (Fin 2)) □ T = SimpleGraph.fromEdgeSet {s(a, b)} := by
          ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
          rw [hu_eq u₁, hu_eq u₂, SimpleGraph.boxProd_adj, SimpleGraph.top_adj,
            SimpleGraph.fromEdgeSet_adj]
          simp only [T.loopless.irrefl u₀, false_and, or_false, and_true, Set.mem_singleton_iff,
            Sym2.eq_iff, a, b, Prod.mk.injEq, ne_eq]
          generalize col u₀ = c₀; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases c₀ <;> decide
        rw [hG_eq, hA_eq, hB_eq]
        exact IsConstructedBipartiteGraph.singleEdge a b hab hspan
      · have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v, hv_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
        obtain ⟨u, hvu, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_deg
        have huv : T.Adj u v := hvu.symm
        have hu_ne_v : u ≠ v := huv.ne
        let S₀ : Set U := {v}ᶜ
        let T₀ : SimpleGraph S₀ := T.induce S₀
        have hT₀ : T₀.IsTree :=
          ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv_deg, hT.isAcyclic.induce S₀⟩
        have hcard₀ : Fintype.card S₀ = n := by
          have e : S₀ ≃ {w // w ∈ Finset.univ.erase v} :=
            ⟨fun w ↦ ⟨w.1, Finset.mem_erase.mpr
              ⟨Set.mem_compl_singleton_iff.mp w.2, Finset.mem_univ w.1⟩⟩,
             fun w ↦ ⟨w.1, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp w.2).1⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [Fintype.card_congr e, Fintype.card_coe,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]; omega
        let col₀ : T₀.Coloring (Fin 2) :=
          SimpleGraph.Coloring.mk (fun w ↦ col w.1) fun h ↦ col.valid h
        have ih := isConstructedBipartiteGraph_boxProd_aux n hcard₀ hT₀ col₀
        let ι : (Fin 2 × S₀) ↪ (Fin 2 × U) :=
          ⟨fun p ↦ (p.1, p.2.1), fun _ _ h ↦
            Prod.ext (Prod.ext_iff.mp h).1 (Subtype.ext (Prod.ext_iff.mp h).2)⟩
        let u₀ : S₀ := ⟨u, Set.mem_compl_singleton_iff.mpr hu_ne_v⟩
        let a₀ : Fin 2 × S₀ := (col u, u₀)
        let b₀ : Fin 2 × S₀ := (1 - col u, u₀)
        have hab₀ : ((⊤ : SimpleGraph (Fin 2)) □ T₀).Adj a₀ b₀ :=
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨(fin_two_sub_self_ne (col u)).symm, rfl⟩)
        let c_new : Fin 2 × U := (col v, v)
        let d_new : Fin 2 × U := (1 - col v, v)
        have hc_range : c_new ∉ Set.range ι :=
          fun ⟨⟨_, _, hw⟩, heq⟩ ↦ Set.mem_compl_singleton_iff.mp hw (Prod.ext_iff.mp heq).2
        have hd_range : Disjoint (({d_new} : Finset (Fin 2 × U)) : Set (Fin 2 × U))
            (Set.range ι) := by
          rw [Finset.coe_singleton, Set.disjoint_singleton_left]
          exact fun ⟨⟨_, _, hw⟩, heq⟩ ↦ Set.mem_compl_singleton_iff.mp hw (Prod.ext_iff.mp heq).2
        have hcd_ne : c_new ∉ ({d_new} : Finset (Fin 2 × U)) := fun heq ↦
          fin_two_sub_self_ne (col v) (Prod.ext_iff.mp (Finset.mem_singleton.mp heq)).1.symm
        have hcv_eq : col v = 1 - col u := fin_two_eq_one_sub_of_ne (col.valid huv).symm
        have h1cu : 1 - (1 - col u) = col u := by generalize col u = cu; fin_cases cu <;> decide
        have hA_eq : insert c_new (ι '' {p : Fin 2 × S₀ | p.1 = col₀ p.2}) =
            {p : Fin 2 × U | p.1 = col p.2} := by
          ext ⟨i, w⟩
          change ((i, w) = (col v, v) ∨ ∃ p : Fin 2 × S₀, p.1 = col p.2.1 ∧ ι p = (i, w)) ↔
            i = col w
          refine ⟨fun h ↦ ?_, fun hi ↦ ?_⟩
          · rcases h with h | ⟨⟨_, _, _⟩, hj, hι⟩
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
            · rcases Prod.mk.inj hι with ⟨rfl, rfl⟩; exact hj
          · by_cases hw : w = v
            · exact Or.inl (Prod.ext (hw ▸ hi) hw)
            · exact Or.inr ⟨(i, ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩), hi, rfl⟩
        have hB_eq : ι '' {p : Fin 2 × S₀ | p.1 ≠ col₀ p.2} ∪
            (({d_new} : Finset (Fin 2 × U)) : Set (Fin 2 × U)) =
            {p : Fin 2 × U | p.1 ≠ col p.2} := by
          rw [Finset.coe_singleton]; ext ⟨i, w⟩
          change ((∃ p : Fin 2 × S₀, p.1 ≠ col p.2.1 ∧ ι p = (i, w)) ∨
            (i, w) = (1 - col v, v)) ↔ i ≠ col w
          refine ⟨fun h ↦ ?_, fun hi ↦ ?_⟩
          · rcases h with ⟨⟨_, _, _⟩, hj, hι⟩ | h
            · rcases Prod.mk.inj hι with ⟨rfl, rfl⟩; exact hj
            · rcases Prod.mk.inj h with ⟨rfl, hwv⟩; rw [hwv]; exact fin_two_sub_self_ne (col v)
          · by_cases hw : w = v
            · exact Or.inr (Prod.ext (fin_two_eq_one_sub_of_ne (hw ▸ hi)) hw)
            · exact Or.inl ⟨(i, ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩), hi, rfl⟩
        have hspan : insert c_new (ι '' {p : Fin 2 × S₀ | p.1 = col₀ p.2}) ∪
            (ι '' {p : Fin 2 × S₀ | p.1 ≠ col₀ p.2} ∪
              (({d_new} : Finset (Fin 2 × U)) : Set (Fin 2 × U))) = Set.univ := by
          rw [hA_eq, hB_eq]; ext ⟨i, w⟩; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ em (i = col w)⟩
        have hstep := IsConstructedBipartiteGraph.step ih ι hab₀ rfl (fin_two_sub_self_ne (col u))
          c_new hc_range {d_new} (Finset.singleton_nonempty d_new) hd_range hcd_ne hspan
        rw [hA_eq, hB_eq] at hstep
        let E₃ : Set (Sym2 (Fin 2 × U)) :=
          {s((1 - col u, u), (1 - col u, v)), s((col u, u), (col u, v)),
            s((1 - col u, v), (col u, v))}
        have hE_raw : ({s(ι b₀, c_new)} ∪
            (({d_new} : Finset (Fin 2 × U)) : Set (Fin 2 × U)).image (fun x ↦ s(ι a₀, x)) ∪
            (({d_new} : Finset (Fin 2 × U)) : Set (Fin 2 × U)).image (fun x ↦ s(c_new, x))) =
            E₃ := by
          simp only [Finset.coe_singleton, Set.image_singleton, ι, a₀, b₀, u₀, c_new, d_new,
            hcv_eq, h1cu, E₃]
          ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hE₃_adj (i₁ i₂ : Fin 2) (w₁ w₂ : U) :
            (SimpleGraph.fromEdgeSet E₃).Adj (i₁, w₁) (i₂, w₂) ↔
              (w₁ = v ∧ w₂ = v ∧ i₁ ≠ i₂) ∨ (w₁ = u ∧ w₂ = v ∧ i₁ = i₂) ∨
              (w₁ = v ∧ w₂ = u ∧ i₁ = i₂) := by
          rw [SimpleGraph.fromEdgeSet_adj]
          simp only [E₃, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Prod.mk.injEq,
            ne_eq]
          by_cases hw₁v : w₁ = v
          · rw [hw₁v]
            by_cases hw₂v : w₂ = v
            · rw [hw₂v]
              simp only [hu_ne_v.symm, false_and, and_false, and_true, true_and, or_false,
                false_or]
              generalize col u = cu; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases cu <;> decide
            · by_cases hw₂u : w₂ = u
              · rw [hw₂u]
                simp only [hu_ne_v, hu_ne_v.symm, false_and, and_false, and_true, true_and,
                  or_false, false_or, not_false_eq_true]
                generalize col u = cu; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases cu <;> decide
              · simp [hw₂v, hw₂u, hu_ne_v.symm]
          · by_cases hw₁u : w₁ = u
            · rw [hw₁u]
              by_cases hw₂v : w₂ = v
              · rw [hw₂v]
                simp only [hu_ne_v, hu_ne_v.symm, false_and, and_false, and_true, true_and,
                  or_false, false_or, not_false_eq_true]
                generalize col u = cu; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases cu <;> decide
              · simp [hw₂v, hu_ne_v]
            · simp [hw₁v, hw₁u]
        have hmap_adj (i₁ i₂ : Fin 2) (w₁ w₂ : U) :
            (((⊤ : SimpleGraph (Fin 2)) □ T₀).map ι).Adj (i₁, w₁) (i₂, w₂) ↔
              w₁ ≠ v ∧ w₂ ≠ v ∧ ((⊤ : SimpleGraph (Fin 2)) □ T).Adj (i₁, w₁) (i₂, w₂) := by
          rw [SimpleGraph.map_adj]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨j₁, x₁, hx₁⟩, ⟨j₂, x₂, hx₂⟩, hadj, h1, h2⟩
            rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            rw [SimpleGraph.boxProd_adj] at hadj ⊢
            refine ⟨Set.mem_compl_singleton_iff.mp hx₁, Set.mem_compl_singleton_iff.mp hx₂, ?_⟩
            rcases hadj with ⟨hij, hxx⟩ | ⟨ht₀, hij⟩
            · exact Or.inl ⟨hij, congrArg Subtype.val hxx⟩
            · exact Or.inr ⟨ht₀, hij⟩
          · rintro ⟨hw₁, hw₂, hadj⟩
            refine ⟨(i₁, ⟨w₁, Set.mem_compl_singleton_iff.mpr hw₁⟩),
              (i₂, ⟨w₂, Set.mem_compl_singleton_iff.mpr hw₂⟩), ?_, rfl, rfl⟩
            rw [SimpleGraph.boxProd_adj] at hadj ⊢
            rcases hadj with ⟨hij, hww⟩ | ⟨ht, hij⟩
            · exact Or.inl ⟨hij, Subtype.ext hww⟩
            · exact Or.inr ⟨ht, hij⟩
        have hG_eq : ((⊤ : SimpleGraph (Fin 2)) □ T₀).map ι ⊔
            SimpleGraph.fromEdgeSet ({s(ι b₀, c_new)} ∪
              (({d_new} : Finset (Fin 2 × U)) : Set (Fin 2 × U)).image (fun x ↦ s(ι a₀, x)) ∪
              (({d_new} : Finset (Fin 2 × U)) : Set (Fin 2 × U)).image (fun x ↦ s(c_new, x))) =
            (⊤ : SimpleGraph (Fin 2)) □ T := by
          rw [hE_raw]; ext ⟨i₁, w₁⟩ ⟨i₂, w₂⟩
          rw [SimpleGraph.sup_adj, hmap_adj, hE₃_adj]
          by_cases hw₁ : w₁ = v <;> by_cases hw₂ : w₂ = v
          · rw [hw₁, hw₂]; simp [SimpleGraph.boxProd_adj, hu_ne_v.symm]
          · rw [hw₁]; have hT_vw₂ : T.Adj v w₂ ↔ w₂ = u := ⟨hu_uniq w₂, fun h ↦ h ▸ hvu⟩
            simp [SimpleGraph.boxProd_adj, hw₂, Ne.symm hw₂, hu_ne_v.symm, hT_vw₂]
          · rw [hw₂]; have hT_w₁v : T.Adj w₁ v ↔ w₁ = u :=
              ⟨fun h ↦ hu_uniq w₁ h.symm, fun h ↦ h ▸ huv⟩
            simp [SimpleGraph.boxProd_adj, hw₁, hu_ne_v.symm, hT_w₁v]
          · simp [hw₁, hw₂]
        rwa [hG_eq] at hstep

/-- For every finite tree $T$ and every $2$-coloring $c$ of $T$, the Cartesian product
$K_2 \mathbin{\square} T$ belongs to `IsConstructedBipartiteGraph` with canonical bipartition
$\{(i, u) \mid i = c(u)\}$ and $\{(i, u) \mid i \ne c(u)\}$ of equal size $|V(T)|$. -/
theorem isConstructedBipartiteGraph_boxProd_of_isTree_coloring
    {U : Type u} [Finite U] {T : SimpleGraph U} (hT : T.IsTree) (col : T.Coloring (Fin 2)) :
    IsConstructedBipartiteGraph ((⊤ : SimpleGraph (Fin 2)) □ T)
      {p : Fin 2 × U | p.1 = col p.2} {p : Fin 2 × U | p.1 ≠ col p.2} := by
  let _ : Fintype U := Fintype.ofFinite U
  exact isConstructedBipartiteGraph_boxProd_aux (Fintype.card U) rfl hT col

/-- Every finite tree $T$ on $t = |V(T)|$ vertices yields a constructed bipartite graph
$K_2 \mathbin{\square} T$ whose two parts each have cardinality $|V(T)|$. -/
theorem isConstructedBipartiteGraph_boxProd_of_isTree
    {U : Type u} [Fintype U] {T : SimpleGraph U} (hT : T.IsTree) :
    IsConstructedBipartiteGraph ((⊤ : SimpleGraph (Fin 2)) □ T)
      {p : Fin 2 × U | p.1 = hT.coloringTwo p.2}
      {p : Fin 2 × U | p.1 ≠ hT.coloringTwo p.2} ∧
      Nat.card {p : Fin 2 × U | p.1 = hT.coloringTwo p.2} = Fintype.card U ∧
      Nat.card {p : Fin 2 × U | p.1 ≠ hT.coloringTwo p.2} = Fintype.card U :=
  ⟨isConstructedBipartiteGraph_boxProd_of_isTree_coloring hT hT.coloringTwo,
    card_treeBoxPart_eq hT.coloringTwo⟩

/-- Tree-product codegree embedding lemma: if $T$ is a tree on $t = |V(T)|$ vertices and $G$ is a
bipartite graph with parts $(X, Y)$ and at least one edge such that for every edge $xy$ ($x \in X$,
$y \in Y$), at least $t$ neighbors $z \in N_G(y)$ satisfy $d_G(\{x, z\}) \ge t$, then $G$ contains
$K_2 \mathbin{\square} T$ as a subgraph. -/
theorem isContained_boxProd_of_isTree
    {U : Type u} [Fintype U] {T : SimpleGraph U} (hT : T.IsTree)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} (hbip : G.IsBipartiteWith X Y) (hne : 1 ≤ #G.edgeFinset)
    {t : ℕ} (ht : Fintype.card U = t)
    (hcodeg : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ X → y ∈ Y →
      t ≤ #((G.neighborFinset y).filter fun z ↦ t ≤ codegree G {x, z})) :
    ((⊤ : SimpleGraph (Fin 2)) □ T) ⊑ G := by
  obtain ⟨hF, _, hcardB⟩ := isConstructedBipartiteGraph_boxProd_of_isTree hT
  exact isContained_of_isConstructedBipartiteGraph hF hbip hne (hcardB.trans ht) hcodeg

/-- For every $t \ge 2$, the complete bipartite graph $K_{2, t}$ belongs to
`IsConstructedBipartiteGraph` with parts of sizes $2$ and $t$ (constructed in one step from a
single edge). -/
theorem isConstructedBipartiteGraph_completeBipartiteGraph_two {t : ℕ} (ht : 2 ≤ t) :
    IsConstructedBipartiteGraph (completeBipartiteGraph (Fin 2) (Fin t))
      (Set.range Sum.inl) (Set.range Sum.inr) := by
  have fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have h0 : IsConstructedBipartiteGraph
      (SimpleGraph.fromEdgeSet {s((0 : Fin 2), 1)}) {(0 : Fin 2)} {1} := by
    refine IsConstructedBipartiteGraph.singleEdge 0 1 (by decide) ?_
    ext i; rcases fin2_cases i with rfl | rfl <;> simp
  let z0 : Fin t := ⟨0, by omega⟩
  let z1 : Fin t := ⟨1, by omega⟩
  let ι : Fin 2 ↪ Fin 2 ⊕ Fin t :=
    ⟨fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr z0, fun i j hij ↦ by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp at hij ⊢⟩
  have hι0 : ι 0 = Sum.inl 0 := rfl
  have hι1 : ι 1 = Sum.inr z0 := rfl
  let c : Fin 2 ⊕ Fin t := Sum.inl 1
  let D : Finset (Fin 2 ⊕ Fin t) := (Finset.univ.erase z0).map ⟨Sum.inr, Sum.inr_injective⟩
  have hD_ne : D.Nonempty := ⟨Sum.inr z1, Finset.mem_map.mpr
    ⟨z1, Finset.mem_erase.mpr ⟨by simp [z0, z1, Fin.ext_iff], Finset.mem_univ z1⟩, rfl⟩⟩
  have hc_range : c ∉ Set.range ι := by
    rintro ⟨i, hi⟩
    rcases fin2_cases i with rfl | rfl <;> [rw [hι0] at hi; rw [hι1] at hi] <;> simp [c] at hi
  have hD_disj : Disjoint (D : Set (Fin 2 ⊕ Fin t)) (Set.range ι) := by
    rw [Set.disjoint_left]
    rintro _ hD ⟨i, rfl⟩
    obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hD)
    rcases fin2_cases i with rfl | rfl
    · rw [hι0] at hEq; nomatch hEq
    · rw [hι1] at hEq; exact (Finset.mem_erase.mp hj).1 (Sum.inr.inj hEq)
  have hcD : c ∉ D := fun hm ↦ by obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hm; nomatch hEq
  have hA_eq : insert c (ι '' {(0 : Fin 2)}) = Set.range Sum.inl := by
    ext (i | j)
    · rcases fin2_cases i with rfl | rfl <;> simp [hι0, c]
    · simp [hι0, c]
  have hB_eq : ι '' {(1 : Fin 2)} ∪ (D : Set (Fin 2 ⊕ Fin t)) = Set.range Sum.inr := by
    ext (i | j)
    · simp [hι1, D]
    · simp only [Set.mem_union, Set.image_singleton, Finset.mem_coe, Finset.mem_map,
        Finset.mem_erase, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk, Sum.inr.injEq,
        exists_eq_right, Set.mem_range, exists_apply_eq_apply, iff_true, hι1, D]
      exact (em (j = z0)).imp (fun h ↦ congrArg Sum.inr h) id
  have hspan : insert c (ι '' {(0 : Fin 2)}) ∪
      (ι '' {(1 : Fin 2)} ∪ (D : Set (Fin 2 ⊕ Fin t))) = Set.univ := by
    rw [hA_eq, hB_eq]; ext (_ | _) <;> simp
  have hab : (SimpleGraph.fromEdgeSet {s((0 : Fin 2), 1)}).Adj 0 1 := by simp
  have hstep := IsConstructedBipartiteGraph.step h0 ι hab rfl rfl c hc_range D hD_ne
    hD_disj hcD hspan
  rw [hA_eq, hB_eq] at hstep
  let G_step := (SimpleGraph.fromEdgeSet {s((0 : Fin 2), 1)}).map ι ⊔
      SimpleGraph.fromEdgeSet ({s(ι 1, c)} ∪
        (D : Set (Fin 2 ⊕ Fin t)).image (fun u ↦ s(ι 0, u)) ∪
        (D : Set (Fin 2 ⊕ Fin t)).image (fun u ↦ s(c, u)))
  change IsConstructedBipartiteGraph G_step _ _ at hstep
  have hstep_bip : G_step.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    hstep.isBipartiteWith
  have hcross (i : Fin 2) (j : Fin t) : G_step.Adj (Sum.inl i) (Sum.inr j) := by
    have hD_mem : Sum.inr j ∈ D ↔ j ≠ z0 := by simp [D]
    rw [SimpleGraph.sup_adj]
    rcases fin2_cases i with rfl | rfl
    · by_cases hj : j = z0
      · subst hj; rw [SimpleGraph.map_adj]; exact Or.inl ⟨0, 1, hab, hι0, hι1⟩
      · refine Or.inr ?_; rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨Or.inl (Or.inr ⟨Sum.inr j, hD_mem.mpr hj, by rw [hι0]⟩), by simp⟩
    · by_cases hj : j = z0
      · subst hj; refine Or.inr ?_; rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨Or.inl (Or.inl (by rw [hι1]; exact Sym2.eq_swap)), by simp⟩
      · refine Or.inr ?_; rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨Or.inr ⟨Sum.inr j, hD_mem.mpr hj, rfl⟩, by simp⟩
  have hG_eq : G_step = completeBipartiteGraph (Fin 2) (Fin t) := by
    ext (i₁ | j₁) (i₂ | j₂)
    · suffices ¬ G_step.Adj (Sum.inl i₁) (Sum.inl i₂) by simp [this]
      intro hadj
      rcases hstep_bip.mem_of_adj hadj with ⟨_, ⟨_, hj⟩⟩ | ⟨⟨_, hj⟩, _⟩ <;> nomatch hj
    · simp [hcross i₁ j₂]
    · simp [SimpleGraph.adj_comm, hcross i₂ j₁]
    · suffices ¬ G_step.Adj (Sum.inr j₁) (Sum.inr j₂) by simp [this]
      intro hadj
      rcases hstep_bip.mem_of_adj hadj with ⟨⟨_, hi⟩, _⟩ | ⟨_, ⟨_, hi⟩⟩ <;> nomatch hi
  rwa [hG_eq] at hstep

end ConcreteInstantiations

/-! ### Type-1 / Type-2 Deletion Procedure and Recorded Triple Bounds -/

section DeletionProcedure

universe u

private def deleteVertexEdges {V : Type*} (H : SimpleGraph V) (y₀ : V) : SimpleGraph V where
  Adj p q := H.Adj p q ∧ p ≠ y₀ ∧ q ≠ y₀
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩⟩
  loopless := ⟨fun p ⟨h, _⟩ ↦ H.loopless.irrefl p h⟩

private lemma deleteVertexEdges_spec {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Set V} (hbip : H.IsBipartiteWith X Y)
    {y₀ : V} (hy₀ : y₀ ∈ Y) [DecidableRel (deleteVertexEdges H y₀).Adj] :
    deleteVertexEdges H y₀ ≤ H ∧ (deleteVertexEdges H y₀).IsBipartiteWith X Y ∧
    (deleteVertexEdges H y₀).degree y₀ = 0 ∧
    (∀ y ∈ Y, y ≠ y₀ → (deleteVertexEdges H y₀).degree y = H.degree y) ∧
    (1 ≤ H.degree y₀ → #(deleteVertexEdges H y₀).edgeFinset < #H.edgeFinset) := by
  classical
  have hle : deleteVertexEdges H y₀ ≤ H := fun _ _ h ↦ h.1
  refine ⟨hle, ⟨hbip.disjoint, fun _ _ h ↦ hbip.mem_of_adj h.1⟩, ?_, ?_, ?_⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hempty : (deleteVertexEdges H y₀).neighborFinset y₀ = ∅ := by
      ext w; simp only [Finset.notMem_empty, iff_false, SimpleGraph.mem_neighborFinset]
      exact fun h ↦ h.2.1 rfl
    rw [hempty, Finset.card_empty]
  · intro y hyY hy_ne
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, hy_ne, ?_⟩⟩
    rintro rfl
    rcases hbip.mem_of_adj hadj with ⟨hX, _⟩ | ⟨_, hX⟩
    · exact Set.disjoint_left.mp hbip.disjoint hX hyY
    · exact Set.disjoint_left.mp hbip.disjoint hX hy₀
  · intro hdeg
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg
    have hadj : H.Adj y₀ w := (H.mem_neighborFinset y₀ w).mp hw
    refine Finset.card_lt_card ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he)), fun hsub ↦ ?_⟩
    have hmem := hsub (SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hadj))
    exact ((deleteVertexEdges H y₀).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hmem)).2.1 rfl

private lemma deleteSingleEdge_spec {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Set V} (hbip : H.IsBipartiteWith X Y)
    {x₀ y₀ : V} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) (hadj₀ : H.Adj x₀ y₀)
    [DecidableRel (H.deleteEdges {s(x₀, y₀)}).Adj] :
    H.deleteEdges {s(x₀, y₀)} ≤ H ∧ (H.deleteEdges {s(x₀, y₀)}).IsBipartiteWith X Y ∧
    ¬ (H.deleteEdges {s(x₀, y₀)}).Adj x₀ y₀ ∧
    #(H.deleteEdges {s(x₀, y₀)}).edgeFinset < #H.edgeFinset ∧
    (H.deleteEdges {s(x₀, y₀)}).degree y₀ = H.degree y₀ - 1 ∧
    (∀ y ∈ Y, y ≠ y₀ → (H.deleteEdges {s(x₀, y₀)}).degree y = H.degree y) ∧
    (∀ z ∈ H.neighborFinset y₀, z ≠ x₀ →
      codegree (H.deleteEdges {s(x₀, y₀)}) {x₀, z} + 1 ≤ codegree H {x₀, z}) := by
  have hle : H.deleteEdges {s(x₀, y₀)} ≤ H := SimpleGraph.deleteEdges_le _
  have hnot_adj : ¬ (H.deleteEdges {s(x₀, y₀)}).Adj x₀ y₀ := by simp [SimpleGraph.deleteEdges_adj]
  refine ⟨hle, ⟨hbip.disjoint, fun _ _ h ↦ hbip.mem_of_adj (hle h)⟩, hnot_adj, ?_, ?_, ?_, ?_⟩
  · refine Finset.card_lt_card ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he)), fun hsub ↦ ?_⟩
    have hm := hsub (SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hadj₀))
    exact hnot_adj ((H.deleteEdges {s(x₀, y₀)}).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hm))
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (H.deleteEdges {s(x₀, y₀)}).neighborFinset y₀ =
        (H.neighborFinset y₀).erase x₀ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, true_and]
      refine ⟨fun ⟨hw, hne⟩ ↦ ⟨fun hwx ↦ hne (Or.inr hwx), hw⟩, fun ⟨hwx, hw⟩ ↦ ⟨hw, ?_⟩⟩
      rintro (⟨hyx, _⟩ | hwx')
      · exact hadj₀.ne hyx.symm
      · exact hwx hwx'
    rw [hnb, Finset.card_erase_of_mem ((H.mem_neighborFinset y₀ x₀).mpr hadj₀.symm)]
  · intro y hyY hy_ne
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, ?_⟩⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Set.disjoint_left.mp hbip.disjoint hx₀ hyY
    · exact hy_ne rfl
  · intro z hz hzx
    rw [codegree_def, codegree_def]
    have hy₀_mem : y₀ ∈ commonNeighborsFinset H {x₀, z} := by
      rw [mem_commonNeighborsFinset]; intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hadj₀
      · rw [Finset.mem_singleton.mp hu']; exact ((H.mem_neighborFinset y₀ z).mp hz).symm
    have hsub : commonNeighborsFinset (H.deleteEdges {s(x₀, y₀)}) {x₀, z} ⊆
        (commonNeighborsFinset H {x₀, z}).erase y₀ := fun w hw ↦ by
      rw [Finset.mem_erase, mem_commonNeighborsFinset]; rw [mem_commonNeighborsFinset] at hw
      exact ⟨fun hwy ↦ hnot_adj (hwy ▸ hw x₀ (by simp)), fun u hu ↦ hle (hw u hu)⟩
    have := Finset.card_le_card hsub
    have := Finset.card_erase_of_mem hy₀_mem
    have : 1 ≤ #(commonNeighborsFinset H {x₀, z}) := Finset.card_pos.mpr ⟨y₀, hy₀_mem⟩
    omega

private lemma exists_deletion_triples_aux
    {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (hF : IsConstructedBipartiteGraph F A B) {t : ℕ} (ht : Nat.card B = t) :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] {X Y : Finset V},
      H.IsBipartiteWith (X : Set V) (Y : Set V) → F.Free H → #H.edgeFinset ≤ m →
      ∃ S : Finset (V × V × V),
        (∀ q ∈ S, q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.1 ≠ q.2.1 ∧ q.2.2 ∈ Y ∧
          H.Adj q.1 q.2.2 ∧ H.Adj q.2.1 q.2.2) ∧
        (∀ u ∈ X, ∀ w ∈ X, u ≠ w →
          #(S.filter fun q ↦ (q.1 = u ∧ q.2.1 = w) ∨ (q.1 = w ∧ q.2.1 = u)) ≤
            min (t - 1) (codegree H {u, w})) ∧
        (∑ y ∈ Y, (H.degree y - (t - 1)).choose 2 ≤ #S)
  | 0, V, _, _, H, _, X, Y, _, _, hm => by
      have hempty : #H.edgeFinset = 0 := Nat.eq_zero_of_le_zero hm
      refine ⟨∅, by simp, fun _ _ _ _ _ ↦ by simp, ?_⟩
      have hzero : ∀ y ∈ Y, (H.degree y - (t - 1)).choose 2 = 0 := fun y _ ↦ by
        have hdeg0 : H.degree y = 0 := by
          by_contra hne
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hne
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
          have he : s(y, x) ∈ H.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr ((H.mem_neighborFinset y x).mp hx))
          exact absurd (Finset.card_pos.mpr ⟨_, he⟩) (by omega)
        simp [hdeg0]
      simp [Finset.sum_congr rfl hzero]
  | m + 1, V, _, _, H, _, X, Y, hbip, hfree, hm => by
      classical
      have ht_pos : 1 ≤ t := ht ▸ hF.one_le_card_right
      rcases Nat.eq_zero_or_pos #H.edgeFinset with h0 | hedges_pos
      · exact exists_deletion_triples_aux hF ht 0 H hbip hfree (by omega)
      · by_cases htype1 : ∃ y₀ ∈ Y, 1 ≤ H.degree y₀ ∧ H.degree y₀ ≤ t - 1
        · obtain ⟨y₀, hy₀Y, hdeg1, hdeg_le⟩ := htype1
          obtain ⟨hle, hbip', _, hdeg'_other, hlt_edges⟩ :=
            deleteVertexEdges_spec H hbip (Finset.mem_coe.mpr hy₀Y)
          have hlt := hlt_edges hdeg1
          have hfree' : F.Free (deleteVertexEdges H y₀) := fun hc ↦ hfree (hc.mono_right hle)
          obtain ⟨S', hS'_mem, hS'_pair, hS'_sum⟩ :=
            exists_deletion_triples_aux hF ht m (deleteVertexEdges H y₀) hbip' hfree' (by omega)
          refine ⟨S', fun q hq ↦ ?_, fun u hu w hw huw ↦ ?_, ?_⟩
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS'_mem q hq
            exact ⟨h1, h2, h3, h4, hle h5, hle h6⟩
          · have hcodeg_mono : codegree (deleteVertexEdges H y₀) {u, w} ≤ codegree H {u, w} := by
              rw [codegree_def, codegree_def]
              exact Finset.card_le_card fun v hv ↦ mem_commonNeighborsFinset.mpr
                fun x hx ↦ hle ((mem_commonNeighborsFinset.mp hv) x hx)
            exact (hS'_pair u hu w hw huw).trans (min_le_min_left (t - 1) hcodeg_mono)
          · refine le_trans (Finset.sum_le_sum fun y hy ↦ ?_) hS'_sum
            by_cases hy_eq : y = y₀
            · subst hy_eq; simp [show H.degree y - (t - 1) = 0 by omega]
            · rw [hdeg'_other y (Finset.mem_coe.mpr hy) hy_eq]
        · by_cases htype2 : ∃ x₀ ∈ X, ∃ y₀ ∈ Y, H.Adj x₀ y₀ ∧
              #((H.neighborFinset y₀).filter fun z ↦ t ≤ codegree H {x₀, z}) ≤ t - 1
          · obtain ⟨x₀, hx₀X, y₀, hy₀Y, hadj₀, hbad⟩ := htype2
            have hd_ge_t : t ≤ H.degree y₀ := by
              have hd_pos : 1 ≤ H.degree y₀ := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨x₀, (H.mem_neighborFinset y₀ x₀).mpr hadj₀.symm⟩
              by_contra hlt_t; exact htype1 ⟨y₀, hy₀Y, hd_pos, by omega⟩
            obtain ⟨hle, hbip', hnot_adj, hlt_edges, hdeg'_y₀, hdeg'_other, hcodeg_drop⟩ :=
              deleteSingleEdge_spec H hbip (Finset.mem_coe.mpr hx₀X)
                (Finset.mem_coe.mpr hy₀Y) hadj₀
            have hfree' : F.Free (H.deleteEdges {s(x₀, y₀)}) := fun hc ↦ hfree (hc.mono_right hle)
            obtain ⟨S', hS'_mem, hS'_pair, hS'_sum⟩ :=
              exists_deletion_triples_aux hF ht m (H.deleteEdges {s(x₀, y₀)}) hbip' hfree'
                (by omega)
            let Z₀ : Finset V :=
              ((H.neighborFinset y₀).erase x₀).filter fun z ↦ codegree H {x₀, z} ≤ t - 1
            let Δ : Finset (V × V × V) := Z₀.image fun z ↦ (x₀, z, y₀)
            have hZ₀_card : H.degree y₀ - t ≤ Z₀.card := by
              have hpart := Finset.card_filter_add_card_filter_not
                (s := (H.neighborFinset y₀).erase x₀) (p := fun z ↦ t ≤ codegree H {x₀, z})
              have herase_card : ((H.neighborFinset y₀).erase x₀).card = H.degree y₀ - 1 := by
                rw [Finset.card_erase_of_mem ((H.mem_neighborFinset y₀ x₀).mpr hadj₀.symm),
                  SimpleGraph.card_neighborFinset_eq_degree]
              have hgood_le : (((H.neighborFinset y₀).erase x₀).filter
                  fun z ↦ t ≤ codegree H {x₀, z}).card ≤ t - 1 :=
                (Finset.card_le_card
                  (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans hbad
              have hZ₀_eq : (((H.neighborFinset y₀).erase x₀).filter
                  fun z ↦ ¬ t ≤ codegree H {x₀, z}) = Z₀ := by
                ext z; simp only [Z₀, Finset.mem_filter, and_congr_right_iff]; intro _; omega
              rw [hZ₀_eq, herase_card] at hpart; omega
            have hdisj : Disjoint Δ S' := by
              rw [Finset.disjoint_left]; intro q hqΔ hqS'
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hqΔ
              exact hnot_adj (hS'_mem _ hqS').2.2.2.2.1
            refine ⟨Δ ∪ S', fun q hq ↦ ?_, fun u hu w hw huw ↦ ?_, ?_⟩
            · rcases Finset.mem_union.mp hq with hqΔ | hqS'
              · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hqΔ
                have hz_er := (Finset.mem_filter.mp hz).1
                have hyz : H.Adj y₀ z :=
                  (H.mem_neighborFinset y₀ z).mp (Finset.mem_erase.mp hz_er).2
                have hzX : z ∈ X := by
                  rcases hbip.mem_of_adj hyz with ⟨hY1, _⟩ | ⟨_, hX2⟩
                  · exact absurd (Finset.mem_coe.mpr hy₀Y)
                      (Set.disjoint_left.mp hbip.disjoint hY1)
                  · exact Finset.mem_coe.mp hX2
                exact ⟨hx₀X, hzX, (Finset.mem_erase.mp hz_er).1.symm, hy₀Y, hadj₀, hyz.symm⟩
              · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS'_mem q hqS'
                exact ⟨h1, h2, h3, h4, hle h5, hle h6⟩
            · rw [Finset.filter_union, Finset.card_union_of_disjoint
                (Finset.disjoint_filter_filter hdisj)]
              have hcodeg_mono :
                  codegree (H.deleteEdges {s(x₀, y₀)}) {u, w} ≤ codegree H {u, w} := by
                rw [codegree_def, codegree_def]
                exact Finset.card_le_card fun v hv ↦ mem_commonNeighborsFinset.mpr
                  fun x hx ↦ hle ((mem_commonNeighborsFinset.mp hv) x hx)
              by_cases hhit : ∃ q ∈ Δ, (q.1 = u ∧ q.2.1 = w) ∨ (q.1 = w ∧ q.2.1 = u)
              · obtain ⟨_, hqΔ, hq_uw⟩ := hhit
                obtain ⟨z, hzZ₀, rfl⟩ := Finset.mem_image.mp hqΔ
                dsimp only at hq_uw
                have hz_er := (Finset.mem_filter.mp hzZ₀).1
                have hzx : z ≠ x₀ := (Finset.mem_erase.mp hz_er).1
                have hz_nb : z ∈ H.neighborFinset y₀ := (Finset.mem_erase.mp hz_er).2
                have hz_le : codegree H {x₀, z} ≤ t - 1 := (Finset.mem_filter.mp hzZ₀).2
                have hΔ_one : (Δ.filter fun q ↦
                    (q.1 = u ∧ q.2.1 = w) ∨ (q.1 = w ∧ q.2.1 = u)) = {(x₀, z, y₀)} := by
                  ext q'; simp only [Finset.mem_filter, Finset.mem_singleton]
                  refine ⟨fun ⟨hq'Δ, hq'uw⟩ ↦ ?_, ?_⟩
                  · obtain ⟨z', _, rfl⟩ := Finset.mem_image.mp hq'Δ
                    dsimp only at hq'uw
                    have hzz' : z' = z := by
                      rcases hq_uw with ⟨hu1, hw1⟩ | ⟨hw1, hu1⟩ <;>
                        rcases hq'uw with ⟨hu2, hw2⟩ | ⟨hw2, hu2⟩
                      · exact hw2.trans hw1.symm
                      · exact absurd (hw1.trans hw2.symm) hzx
                      · exact absurd (hu1.trans hu2.symm) hzx
                      · exact hu2.trans hu1.symm
                    rw [hzz']
                  · rintro rfl; exact ⟨Finset.mem_image.mpr ⟨z, hzZ₀, rfl⟩, hq_uw⟩
                rw [hΔ_one, Finset.card_singleton]
                have hpair_eq : ({u, w} : Finset V) = {x₀, z} := by
                  rcases hq_uw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact Finset.pair_comm z x₀
                have hdrop := hcodeg_drop z hz_nb hzx
                have hS'_le := (hS'_pair u hu w hw huw).trans (min_le_right _ _)
                rw [hpair_eq] at hS'_le ⊢; rw [le_min_iff]; omega
              · have hΔ_empty : (Δ.filter fun q ↦
                    (q.1 = u ∧ q.2.1 = w) ∨ (q.1 = w ∧ q.2.1 = u)) = ∅ :=
                  Finset.filter_eq_empty_iff.mpr fun q hq hcond ↦ hhit ⟨q, hq, hcond⟩
                rw [hΔ_empty, Finset.card_empty, zero_add]
                exact (hS'_pair u hu w hw huw).trans (min_le_min_left (t - 1) hcodeg_mono)
            · rw [Finset.card_union_of_disjoint hdisj]
              have hΔ_card : Δ.card = Z₀.card :=
                Finset.card_image_of_injective Z₀ fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1
              have hsum_split := (Finset.add_sum_erase Y
                (fun y ↦ (H.degree y - (t - 1)).choose 2) hy₀Y).symm
              have hsum'_split := (Finset.add_sum_erase Y
                (fun y ↦ ((H.deleteEdges {s(x₀, y₀)}).degree y - (t - 1)).choose 2) hy₀Y).symm
              have herase_eq : ∑ y ∈ Y.erase y₀, (H.degree y - (t - 1)).choose 2 =
                  ∑ y ∈ Y.erase y₀,
                    ((H.deleteEdges {s(x₀, y₀)}).degree y - (t - 1)).choose 2 :=
                Finset.sum_congr rfl fun y hy ↦ by
                  rw [hdeg'_other y (Finset.mem_coe.mpr (Finset.mem_erase.mp hy).2)
                    (Finset.mem_erase.mp hy).1]
              have hchoose_step : (H.degree y₀ - (t - 1)).choose 2 =
                  ((H.deleteEdges {s(x₀, y₀)}).degree y₀ - (t - 1)).choose 2 +
                    (H.degree y₀ - t) := by
                rw [hdeg'_y₀, show H.degree y₀ - (t - 1) = (H.degree y₀ - t) + 1 by omega,
                  show H.degree y₀ - 1 - (t - 1) = H.degree y₀ - t by omega,
                  Nat.choose_succ_succ (H.degree y₀ - t) 1, Nat.choose_one_right, Nat.add_comm]
              rw [hsum_split, hchoose_step, herase_eq, hΔ_card]; omega
          · exfalso; apply hfree
            refine isContained_of_isConstructedBipartiteGraph hF hbip hedges_pos ht
              fun x y hxy hxX hyY ↦ ?_
            by_contra hlt_codeg
            exact htype2 ⟨x, Finset.mem_coe.mp hxX, y, Finset.mem_coe.mp hyY, hxy, by omega⟩

/-- Triple-recording theorem for the Type-1 / Type-2 deletion procedure: for every finite $F$-free
bipartite graph $G$ with parts $(X, Y)$ where $(F, A, B)$ is constructed with $|B| = t$, there
exists a finite set $\mathcal{S}$ of recorded triples $(x, z, y) \in X \times X \times Y$
satisfying both $|\mathcal{S}| \le (t - 1)\binom{|X|}{2}$ and
$\sum_{y \in Y} \binom{\max\{d_G(y) - t + 1, 0\}}{2} \le |\mathcal{S}|$. -/
theorem exists_recordedTriples_of_free
    {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (hF : IsConstructedBipartiteGraph F A B) {t : ℕ} (ht : Nat.card B = t)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hfree : F.Free G) :
    ∃ S : Finset (V × V × V),
      #S ≤ (t - 1) * (#X).choose 2 ∧ ∑ y ∈ Y, (G.degree y - (t - 1)).choose 2 ≤ #S := by
  classical
  obtain ⟨S, hS_mem, hS_pair, hS_lo⟩ :=
    exists_deletion_triples_aux hF ht #G.edgeFinset G hbip hfree le_rfl
  refine ⟨S, ?_, hS_lo⟩
  let P2 : Finset (Finset V) := X.powersetCard 2
  have hbiU : S = P2.biUnion (fun P ↦ S.filter fun q ↦ ({q.1, q.2.1} : Finset V) = P) := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, P2, Finset.mem_powersetCard]
    refine ⟨fun hq ↦ ?_, fun ⟨_, _, hq, _⟩ ↦ hq⟩
    obtain ⟨hx, hz, hne, _⟩ := hS_mem q hq
    refine ⟨{q.1, q.2.1}, ⟨fun v hv ↦ ?_, Finset.card_pair hne⟩, hq, rfl⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hx
    · exact Finset.mem_singleton.mp hv' ▸ hz
  have hcard_biU : #S ≤ ∑ P ∈ P2, #(S.filter fun q ↦ ({q.1, q.2.1} : Finset V) = P) := by
    conv_lhs => rw [hbiU]
    exact Finset.card_biUnion_le
  have hfib_le : ∀ P ∈ P2, #(S.filter fun q ↦ ({q.1, q.2.1} : Finset V) = P) ≤ t - 1 := by
    intro P hP; rw [Finset.mem_powersetCard] at hP
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hP.2
    have hfilt_eq : (S.filter fun q ↦ ({q.1, q.2.1} : Finset V) = {u, w}) =
        S.filter fun q ↦ (q.1 = u ∧ q.2.1 = w) ∨ (q.1 = w ∧ q.2.1 = u) := by
      ext q; simp only [Finset.mem_filter, and_congr_right_iff]; intro hq
      have hne : q.1 ≠ q.2.1 := (hS_mem q hq).2.2.1
      refine ⟨fun hEq ↦ ?_, ?_⟩
      · have h1 : q.1 ∈ ({u, w} : Finset V) := hEq ▸ by simp
        have h2 : q.2.1 ∈ ({u, w} : Finset V) := hEq ▸ by simp
        rcases Finset.mem_insert.mp h1 with hq1 | h1' <;>
          rcases Finset.mem_insert.mp h2 with hq2 | h2'
        · exact absurd (hq1.trans hq2.symm) hne
        · exact Or.inl ⟨hq1, Finset.mem_singleton.mp h2'⟩
        · exact Or.inr ⟨Finset.mem_singleton.mp h1', hq2⟩
        · exact absurd ((Finset.mem_singleton.mp h1').trans
            (Finset.mem_singleton.mp h2').symm) hne
      · rintro (⟨hq1, hq2⟩ | ⟨hq1, hq2⟩) <;> [rw [hq1, hq2]; rw [hq1, hq2, Finset.pair_comm]]
    rw [hfilt_eq]
    exact (hS_pair u (hP.1 (by simp)) w (hP.1 (by simp)) huw).trans (min_le_left _ _)
  calc #S ≤ ∑ P ∈ P2, #(S.filter fun q ↦ ({q.1, q.2.1} : Finset V) = P) := hcard_biU
    _ ≤ ∑ _P ∈ P2, (t - 1) := Finset.sum_le_sum hfib_le
    _ = #P2 * (t - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (t - 1) * (#X).choose 2 := by rw [Finset.card_powersetCard, mul_comm]

/-- Combined degree-binomial bound for $F$-free bipartite graphs:
$\sum_{y \in Y} \binom{d_G(y) - (t - 1)}{2} \le (t - 1) \binom{|X|}{2}$. -/
theorem sum_choose_degree_sub_le_of_free_isConstructedBipartiteGraph
    {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (hF : IsConstructedBipartiteGraph F A B) {t : ℕ} (ht : Nat.card B = t)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hfree : F.Free G) :
    ∑ y ∈ Y, (G.degree y - (t - 1)).choose 2 ≤ (t - 1) * (#X).choose 2 := by
  obtain ⟨S, hhi, hlo⟩ := exists_recordedTriples_of_free hF ht hbip hfree
  exact hlo.trans hhi

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2) =
      2 * (s.card : ℝ) * (∑ x ∈ s, f x ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have hinner (x : α) : (∑ y ∈ s, (f x - f y) ^ 2) =
        (s.card : ℝ) * f x ^ 2 + (∑ y ∈ s, f y ^ 2) - (2 * f x) * (∑ y ∈ s, f y) := by
      have hterm (y : α) : (f x - f y) ^ 2 = f x ^ 2 + f y ^ 2 - (2 * f x) * f y := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma nat_choose_two_cast_eq (k : ℕ) :
    ((k.choose 2 : ℕ) : ℝ) = ((k : ℝ) ^ 2 - (k : ℝ)) / 2 := by
  rcases k with _ | k
  · simp
  · have h2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) :=
      congrArg Nat.cast h2
    push_cast at hcast ⊢; linarith

/-- Cauchy–Schwarz lower estimate on $|\mathcal{S}|$: when $m = e(G) > (t - 1)|Y|$, the recorded
triple bound gives $\frac{(m - (t - 1)|Y|)^2}{2|Y|} - \frac{m}{2} \le (t - 1)\binom{|X|}{2}$. -/
theorem sq_sub_div_le_recordedTriples_of_free
    {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (hF : IsConstructedBipartiteGraph F A B) {t : ℕ} (ht : Nat.card B = t)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hfree : F.Free G)
    (hm_gt : ((t - 1 : ℕ) : ℝ) * (#Y : ℝ) < (#G.edgeFinset : ℝ)) :
    (((#G.edgeFinset : ℝ) - ((t - 1 : ℕ) : ℝ) * (#Y : ℝ)) ^ 2) / (2 * (#Y : ℝ)) -
      (#G.edgeFinset : ℝ) / 2 ≤ ((t - 1 : ℕ) : ℝ) * (((#X).choose 2 : ℕ) : ℝ) := by
  have hchoose := sum_choose_degree_sub_le_of_free_isConstructedBipartiteGraph hF ht hbip hfree
  have hsum_deg : ∑ y ∈ Y, G.degree y = #G.edgeFinset :=
    SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbip
  let a : V → ℝ := fun y ↦ ((G.degree y - (t - 1) : ℕ) : ℝ)
  have hchooseR : (∑ y ∈ Y, (a y ^ 2 - a y) / 2) ≤
      ((t - 1 : ℕ) : ℝ) * (((#X).choose 2 : ℕ) : ℝ) := by
    have hcast : ((∑ y ∈ Y, (G.degree y - (t - 1)).choose 2 : ℕ) : ℝ) ≤
        (((t - 1) * (#X).choose 2 : ℕ) : ℝ) := Nat.cast_le.mpr hchoose
    rw [Nat.cast_sum, Nat.cast_mul] at hcast
    simpa only [nat_choose_two_cast_eq, a] using hcast
  have hA_hi : ∑ y ∈ Y, a y ≤ (#G.edgeFinset : ℝ) := by
    rw [← hsum_deg, Nat.cast_sum]
    exact Finset.sum_le_sum fun y _ ↦ Nat.cast_le.mpr (Nat.sub_le _ _)
  have hA_lo : (#G.edgeFinset : ℝ) - ((t - 1 : ℕ) : ℝ) * (#Y : ℝ) ≤ ∑ y ∈ Y, a y := by
    have hnat : #G.edgeFinset ≤ (∑ y ∈ Y, (G.degree y - (t - 1))) + (t - 1) * #Y :=
      calc #G.edgeFinset = ∑ y ∈ Y, G.degree y := hsum_deg.symm
        _ ≤ ∑ y ∈ Y, ((G.degree y - (t - 1)) + (t - 1)) := Finset.sum_le_sum fun _ _ ↦ by omega
        _ = (∑ y ∈ Y, (G.degree y - (t - 1))) + (t - 1) * #Y := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
    have hcast : (#G.edgeFinset : ℝ) ≤
        ((∑ y ∈ Y, (G.degree y - (t - 1)) + (t - 1) * #Y : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hcast; linarith
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := by
    rcases Nat.eq_zero_or_pos #Y with hy0 | hpos
    · have hm0 : #G.edgeFinset = 0 := by
        rw [← hsum_deg, Finset.card_eq_zero.mp hy0, Finset.sum_empty]
      simp [hy0, hm0] at hm_gt
    · exact Nat.cast_pos.mpr hpos
  have hcs := sq_sum_le_card_mul_sum_sq Y a
  have hsq_mono : ((#G.edgeFinset : ℝ) - ((t - 1 : ℕ) : ℝ) * (#Y : ℝ)) ^ 2 ≤ (∑ y ∈ Y, a y) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hA_lo 2
  have hdiv_cs : (((#G.edgeFinset : ℝ) - ((t - 1 : ℕ) : ℝ) * (#Y : ℝ)) ^ 2) / (2 * (#Y : ℝ)) ≤
      (∑ y ∈ Y, a y ^ 2) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsum_split : 2 * ∑ y ∈ Y, (a y ^ 2 - a y) / 2 = (∑ y ∈ Y, a y ^ 2) - ∑ y ∈ Y, a y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Finitary polynomial edge bound for any $n$-vertex $F$-free bipartite graph $G$ where
$(F, A, B)$ is constructed with $|B| = t$:
$$e(G)^2 \le \frac{t - 1}{8} n^3 + (2t - 1) n \, e(G) + (t - 1)^2 n^2.$$ -/
theorem sq_card_edgeFinset_le_of_isBipartite_free_isConstructedBipartiteGraph
    {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (hF : IsConstructedBipartiteGraph F A B) {t : ℕ} (ht : Nat.card B = t)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hfree : F.Free G) :
    (#G.edgeFinset : ℝ) ^ 2 ≤
      ((t : ℝ) - 1) / 8 * (Fintype.card V : ℝ) ^ 3 +
        (2 * (t : ℝ) - 1) * (Fintype.card V : ℝ) * (#G.edgeFinset : ℝ) +
        ((t : ℝ) - 1) ^ 2 * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have ht1 : 1 ≤ t := ht ▸ hF.one_le_card_right
  have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
  have ht_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
  obtain ⟨s₀, t₀, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  let U₀ : Finset V := s₀.toFinset; let W₀ : Finset V := t₀.toFinset
  have hU₀W₀ : G.IsBipartiteWith (U₀ : Set V) (W₀ : Set V) := by simpa [U₀, W₀] using hst
  obtain ⟨X, Y, hXY, hXY_le⟩ : ∃ X Y : Finset V,
      G.IsBipartiteWith (X : Set V) (Y : Set V) ∧ #X ≤ #Y := by
    by_cases hle : #U₀ ≤ #W₀
    · exact ⟨U₀, W₀, hU₀W₀, hle⟩
    · exact ⟨W₀, U₀, hU₀W₀.symm, by omega⟩
  have hsum_card : #X + #Y ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hXY.disjoint)]
    exact Finset.card_le_univ _
  set m : ℝ := (#G.edgeFinset : ℝ); set x : ℝ := (#X : ℝ)
  set y : ℝ := (#Y : ℝ); set n : ℝ := (Fintype.card V : ℝ)
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hx_nn : 0 ≤ x := Nat.cast_nonneg _
  have hy_nn : 0 ≤ y := Nat.cast_nonneg _
  have hxyR : x ≤ y := Nat.cast_le.mpr hXY_le
  have hxy_sum : x + y ≤ n := by dsimp only [x, y, n]; exact_mod_cast hsum_card
  have hy_le_n : y ≤ n := by linarith
  by_cases hm_case : ((t - 1 : ℕ) : ℝ) * y < m
  · have hlow := sq_sub_div_le_recordedTriples_of_free hF ht hXY hfree hm_case
    have hy_pos : 0 < y := by
      rcases Nat.eq_zero_or_pos #Y with hY0 | hpos
      · have hm0 : #G.edgeFinset = 0 := by
          rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hXY,
            Finset.card_eq_zero.mp hY0, Finset.sum_empty]
        simp [y, m, hY0, hm0] at hm_case
      · exact Nat.cast_pos.mpr hpos
    have hch_x : (((#X).choose 2 : ℕ) : ℝ) ≤ x ^ 2 / 2 := by
      rw [nat_choose_two_cast_eq]; dsimp only [x]; linarith
    rw [ht_sub] at hlow
    have hmul_y : (m - ((t : ℝ) - 1) * y) ^ 2 - y * m ≤ ((t : ℝ) - 1) * y * x ^ 2 := by
      have h1 : (m - ((t : ℝ) - 1) * y) ^ 2 / (2 * y) - m / 2 ≤ ((t : ℝ) - 1) * (x ^ 2 / 2) :=
        hlow.trans (mul_le_mul_of_nonneg_left hch_x (by linarith))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * y)
      have hrew : 2 * y * ((m - ((t : ℝ) - 1) * y) ^ 2 / (2 * y) - m / 2) =
          (m - ((t : ℝ) - 1) * y) ^ 2 - y * m := by field_simp [hy_pos.ne']
      rw [hrew] at h2; linarith
    have hyx2 : y * x ^ 2 ≤ n ^ 3 / 8 := by
      have hid : (x + y) ^ 3 - 8 * y * x ^ 2 = (y - x) * ((y - x) * (y + x) + 4 * x * y) := by ring
      have h1 : 0 ≤ (x + y) ^ 3 - 8 * y * x ^ 2 := by
        rw [hid]; exact mul_nonneg (by linarith)
          (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
      have h2 : (x + y) ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ (by positivity) hxy_sum 3
      linarith
    have hsq_t : 0 ≤ (((t : ℝ) - 1) * y) ^ 2 := sq_nonneg _
    have hterm1 : ((t : ℝ) - 1) * (y * x ^ 2) ≤ ((t : ℝ) - 1) / 8 * n ^ 3 := by
      have := mul_le_mul_of_nonneg_left hyx2 (by linarith : 0 ≤ (t : ℝ) - 1); linarith
    have hterm2 : (2 * (t : ℝ) - 1) * y * m ≤ (2 * (t : ℝ) - 1) * n * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le_n (by linarith)) hm_nn
    have hterm3 : 0 ≤ ((t : ℝ) - 1) ^ 2 * n ^ 2 := by positivity
    linarith
  · push Not at hm_case; rw [ht_sub] at hm_case
    have hm_le : m ≤ ((t : ℝ) - 1) * n :=
      hm_case.trans (mul_le_mul_of_nonneg_left hy_le_n (by linarith))
    have hm_sq : m ^ 2 ≤ ((t : ℝ) - 1) ^ 2 * n ^ 2 :=
      calc m ^ 2 ≤ (((t : ℝ) - 1) * n) ^ 2 := pow_le_pow_left₀ hm_nn hm_le 2
        _ = ((t : ℝ) - 1) ^ 2 * n ^ 2 := by ring
    have hn_nn : 0 ≤ n := by linarith
    have h1 : 0 ≤ ((t : ℝ) - 1) / 8 * n ^ 3 := by
      have : 0 ≤ (t : ℝ) - 1 := by linarith
      positivity
    have h2 : 0 ≤ (2 * (t : ℝ) - 1) * n * m := by
      have : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
      positivity
    linarith

end DeletionProcedure

/-! ### Asymptotic Bipartite Turán Upper Bounds (`generalversion` & Theorem 1.3) -/

section MainTheorems

universe u

/-- Additive-error asymptotic upper bound on $\mathrm{ex}_{\mathrm{bip}}(n, F)$ for any constructed
bipartite graph $(F, A, B)$ with $|B| = t$: for every $\varepsilon > 0$,
$\mathrm{ex}_{\mathrm{bip}}(n, F) \le
  \left(\frac{\sqrt{t - 1}}{2\sqrt{2}} + \varepsilon\right) n^{3/2}$ eventually. -/
theorem eventually_bipartiteExtremalNumber_le_add_of_isConstructedBipartiteGraph
    {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (hF : IsConstructedBipartiteGraph F A B) {t : ℕ} (ht : Nat.card B = t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.bipartiteExtremalNumber n F : ℝ) ≤
        (Real.sqrt ((t : ℝ) - 1) / (2 * Real.sqrt 2) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (ht ▸ hF.one_le_card_right)
  have h2t_pos : 0 < 2 * (t : ℝ) - 1 := by linarith
  let η : ℝ := ε ^ 2 / (2 * (2 * (t : ℝ) - 1))
  obtain ⟨n₀, hn₀⟩ := SimpleGraph.erdos_stone_completeBipartiteGraph t (by positivity : 0 < η)
  have hF_emb : F ⊑ completeBipartiteGraph (Fin t) (Fin t) :=
    hF.isContained_completeBipartiteGraph ht.le
  let N₁ : ℕ := ⌈2 * ((t : ℝ) - 1) ^ 2 / ε ^ 2⌉₊
  filter_upwards [eventually_ge_atTop (max 1 (max n₀ N₁))] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_n₀ : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_N₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set c : ℝ := Real.sqrt ((t : ℝ) - 1) / (2 * Real.sqrt 2)
  have hc_nn : 0 ≤ c := by
    have : 0 ≤ (t : ℝ) - 1 := by linarith
    dsimp only [c]; positivity
  have hc_sq : c ^ 2 = ((t : ℝ) - 1) / 8 := by
    dsimp only [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]; ring
  set Bnd : ℝ := (c + ε) * (n : ℝ) ^ ((3 : ℝ) / 2)
  have hBnd_nn : 0 ≤ Bnd := by dsimp only [Bnd]; positivity
  suffices hnat : SimpleGraph.bipartiteExtremalNumber n F ≤ ⌊Bnd⌋₊ by
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hBnd_nn)
  rw [SimpleGraph.bipartiteExtremalNumber_le_iff]; intro G _ hbip hfree; refine Nat.le_floor ?_
  have hfree_Ktt : (completeBipartiteGraph (Fin t) (Fin t)).Free G :=
    fun hc ↦ hfree (hF_emb.trans hc)
  have hm_lt_η : (#G.edgeFinset : ℝ) < η * (n : ℝ) ^ 2 := by
    by_contra hge; push Not at hge
    exact hfree_Ktt (hn₀ G (by simpa using hn_n₀) (by simpa using hge))
  have hquad := sq_card_edgeFinset_le_of_isBipartite_free_isConstructedBipartiteGraph
    hF ht hbip hfree
  simp only [Fintype.card_fin] at hquad
  have hterm_η : (2 * (t : ℝ) - 1) * (n : ℝ) * (#G.edgeFinset : ℝ) ≤
      (ε ^ 2 / 2) * (n : ℝ) ^ 3 :=
    calc (2 * (t : ℝ) - 1) * (n : ℝ) * (#G.edgeFinset : ℝ)
        ≤ (2 * (t : ℝ) - 1) * (n : ℝ) * (η * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hm_lt_η.le (by positivity)
      _ = (ε ^ 2 / 2) * (n : ℝ) ^ 3 := by dsimp only [η]; field_simp [h2t_pos.ne']
  have hterm_n2 : ((t : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 ≤ (ε ^ 2 / 2) * (n : ℝ) ^ 3 := by
    have hN₁_le : 2 * ((t : ℝ) - 1) ^ 2 / ε ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_N₁)
    have hmul := mul_le_mul_of_nonneg_right hN₁_le (by positivity : 0 ≤ (ε ^ 2 / 2) * (n : ℝ) ^ 2)
    have hrew : (2 * ((t : ℝ) - 1) ^ 2 / ε ^ 2) * ((ε ^ 2 / 2) * (n : ℝ) ^ 2) =
        ((t : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 := by field_simp [hε.ne']
    rw [hrew] at hmul; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow_sq : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      show ((3 : ℝ) / 2) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hBnd_sq : (#G.edgeFinset : ℝ) ^ 2 ≤ Bnd ^ 2 := by
    have hcε_sq : ((t : ℝ) - 1) / 8 + ε ^ 2 ≤ (c + ε) ^ 2 := by rw [← hc_sq]; nlinarith
    calc (#G.edgeFinset : ℝ) ^ 2 ≤ (((t : ℝ) - 1) / 8 + ε ^ 2) * (n : ℝ) ^ 3 := by linarith
      _ ≤ (c + ε) ^ 2 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hcε_sq (by positivity)
      _ = Bnd ^ 2 := by dsimp only [Bnd]; rw [mul_pow, hrpow_sq]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hBnd_nn hBnd_sq

private lemma bipartiteExtremalNumber_eq_zero_of_card_right_eq_one
    {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (hF : IsConstructedBipartiteGraph F A B) (ht : Nat.card B = 1) (n : ℕ) :
    SimpleGraph.bipartiteExtremalNumber n F = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [SimpleGraph.bipartiteExtremalNumber_le_iff]; intro G _ hbip hfree
  by_contra hne
  obtain ⟨X, Y, hXY⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  refine hfree (isContained_of_isConstructedBipartiteGraph hF hXY (by omega) ht
    fun x y hxy _ _ ↦ Finset.card_pos.mpr ⟨x, ?_⟩)
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  refine ⟨hxy.symm, ?_⟩
  rw [Finset.pair_eq_singleton, codegree_singleton, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩

/-- Asymptotic upper bound on $\mathrm{ex}_{\mathrm{bip}}(n, F)$ for any constructed bipartite
graph $(F, A, B)$ with $|B| = t$: for every $\varepsilon > 0$,
$\mathrm{ex}_{\mathrm{bip}}(n, F) \le
  \frac{\sqrt{t - 1}}{2\sqrt{2}} (1 + \varepsilon) n^{3/2}$ eventually. -/
theorem eventually_bipartiteExtremalNumber_le_of_isConstructedBipartiteGraph
    {W : Type u} {F : SimpleGraph W} {A B : Set W}
    (hF : IsConstructedBipartiteGraph F A B) {t : ℕ} (ht : Nat.card B = t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.bipartiteExtremalNumber n F : ℝ) ≤
        (Real.sqrt ((t : ℝ) - 1) / (2 * Real.sqrt 2)) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le (ht ▸ hF.one_le_card_right : 1 ≤ t) with rfl | ht2
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [bipartiteExtremalNumber_eq_zero_of_card_right_eq_one hF ht n]; simp
  · set c : ℝ := Real.sqrt ((t : ℝ) - 1) / (2 * Real.sqrt 2)
    have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht2
    have hc_pos : 0 < c := by
      have : 0 < (t : ℝ) - 1 := by linarith
      dsimp only [c]; positivity
    filter_upwards [eventually_bipartiteExtremalNumber_le_add_of_isConstructedBipartiteGraph
      hF ht (mul_pos hc_pos hε)] with n hn
    rwa [← show (c + c * ε) * (n : ℝ) ^ ((3 : ℝ) / 2) = c * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2)
      by ring]

/-- Additive-error asymptotic upper bound on
$\mathrm{ex}_{\mathrm{bip}}(n, K_2 \mathbin{\square} T)$ for any finite tree $T$ on $t = |V(T)|$
vertices. -/
theorem eventually_bipartiteExtremalNumber_boxProd_tree_le_add
    {U : Type u} [Fintype U] {T : SimpleGraph U} (hT : T.IsTree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.bipartiteExtremalNumber n ((⊤ : SimpleGraph (Fin 2)) □ T) : ℝ) ≤
        (Real.sqrt ((Fintype.card U : ℝ) - 1) / (2 * Real.sqrt 2) + ε) *
          (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨hF, _, hcardB⟩ := isConstructedBipartiteGraph_boxProd_of_isTree hT
  exact eventually_bipartiteExtremalNumber_le_add_of_isConstructedBipartiteGraph hF hcardB hε

/-- Asymptotic upper bound on $\mathrm{ex}_{\mathrm{bip}}(n, K_2 \mathbin{\square} T)$ for any
finite tree $T$ on $t = |V(T)|$ vertices: for every $\varepsilon > 0$,
$\mathrm{ex}_{\mathrm{bip}}(n, K_2 \mathbin{\square} T) \le
  \frac{\sqrt{t - 1}}{2\sqrt{2}} (1 + \varepsilon) n^{3/2}$ eventually. -/
theorem eventually_bipartiteExtremalNumber_boxProd_tree_le
    {U : Type u} [Fintype U] {T : SimpleGraph U} (hT : T.IsTree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.bipartiteExtremalNumber n ((⊤ : SimpleGraph (Fin 2)) □ T) : ℝ) ≤
        (Real.sqrt ((Fintype.card U : ℝ) - 1) / (2 * Real.sqrt 2)) * (1 + ε) *
          (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨hF, _, hcardB⟩ := isConstructedBipartiteGraph_boxProd_of_isTree hT
  exact eventually_bipartiteExtremalNumber_le_of_isConstructedBipartiteGraph hF hcardB hε

/-- Additive-error asymptotic upper bound on $\mathrm{ex}_{\mathrm{bip}}(n, B_t)$ obtained by
specializing $K_2 \mathbin{\square} T$ to the $(t + 1)$-vertex star $T = S_t$. -/
theorem eventually_bipartiteExtremalNumber_bookCycleGraph_le_add
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) ≤
        (Real.sqrt (t : ℝ) / (2 * Real.sqrt 2) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [bookCycleGraph_def]
  simpa [Fintype.card_fin] using eventually_bipartiteExtremalNumber_boxProd_tree_le_add
    (SimpleGraph.isTree_starGraph (0 : Fin (t + 1))) hε

/-- Asymptotic upper bound on $\mathrm{ex}_{\mathrm{bip}}(n, B_t)$ obtained by specializing
$K_2 \mathbin{\square} T$ to the $(t + 1)$-vertex star $T = S_t$: for every $t \in \mathbb{N}$
and $\varepsilon > 0$,
$\mathrm{ex}_{\mathrm{bip}}(n, B_t) \le \frac{\sqrt{t}}{2\sqrt{2}} (1 + \varepsilon) n^{3/2}$
eventually. -/
theorem eventually_bipartiteExtremalNumber_bookCycleGraph_le
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) ≤
        (Real.sqrt (t : ℝ) / (2 * Real.sqrt 2)) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [bookCycleGraph_def]
  simpa [Fintype.card_fin] using eventually_bipartiteExtremalNumber_boxProd_tree_le
    (SimpleGraph.isTree_starGraph (0 : Fin (t + 1))) hε

end MainTheorems

end Papers.arxiv_2604_11366
