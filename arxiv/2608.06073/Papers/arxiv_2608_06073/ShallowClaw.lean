module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.Defs
public import Papers.arxiv_2608_06073.MaxRootClaw

import PaperLib.Combinatorics.Digraph.RobustExpander
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Two-Fifths Shallow Spanning Claw Theorem (`arXiv:2608.06073`)

Formalizes the main structural lower-bound ingredient from Section 3 of Jiangdong Ai and Yongxin
Lan, *Improved Bounds for Unavoidable Claws in
Tournaments* (`final3__2_.tex`, `arXiv:2608.06073`): every
`(N + 1)`-vertex tournament (`1 ≤ N`) contains a spanning claw `C(μ)` with all branch lengths in
`{1, 2, 3}`, at most `N / 5` branches of length `3`, and at least `2 * (N + 1) / 5` branches.

## Main declarations

- `Papers.arxiv_2608_06073.exists_spanning_shallow_claw_two_fifths`: existence of a shallow
  spanning claw `C(μ)` in any `(N + 1)`-vertex tournament (`1 ≤ N`) with parts at most `3`,
  `μ.parts.count 3 ≤ N / 5`, and `(2 * (N + 1)) / 5 ≤ μ.parts.card`.
- `Papers.arxiv_2608_06073.exists_spanning_shallow_claw_two_fifths_fin`: specialized version on
  `Fin (N + 1)`.

## Source correspondence

- `final3__2_.tex`:
  - Section 1 (, lines 71–73) and Section 3 (,
    lines 148–205): `exists_spanning_shallow_claw_two_fifths`,
    `exists_spanning_shallow_claw_two_fifths_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06073

open Finset

/-! ### 1. Tournament Arc-Count and Branch-Order Helpers -/

private lemma arcCountBetween_union_right {V : Type*} [DecidableEq V] (D : Digraph V)
    (A : Finset V) {B₁ B₂ : Finset V} (h : Disjoint B₁ B₂) :
    D.arcCountBetween A (B₁ ∪ B₂) = D.arcCountBetween A B₁ + D.arcCountBetween A B₂ := by
  simp only [Digraph.arcCountBetween_eq_sum_inNeighbor, Finset.sum_union h]

private lemma arcCountBetween_eq_mul_of_forall_adj {V : Type*} {D : Digraph V} {A B : Finset V}
    (h : ∀ u ∈ A, ∀ v ∈ B, D.Adj u v) : D.arcCountBetween A B = A.card * B.card := by
  classical
  rw [Digraph.arcCountBetween_eq_card_filter, Finset.filter_true_of_mem]
  · exact Finset.card_product A B
  · intro p hp; rw [Finset.mem_product] at hp; exact h p.1 hp.1 p.2 hp.2

private lemma two_mul_arcCountBetween_self_eq {V : Type*} {T : Digraph V}
    (hT : T.IsTournament) (A : Finset V) :
    2 * T.arcCountBetween A A = A.card * (A.card - 1) := by
  classical
  rw [two_mul]
  conv_lhs => rhs; rw [(Digraph.arcCountBetween_reverse T A A).symm]
  rw [Digraph.arcCountBetween_eq_card_filter, Digraph.arcCountBetween_eq_card_filter]
  have hdisj : Disjoint ((A ×ˢ A).filter fun p ↦ T.Adj p.1 p.2)
      ((A ×ˢ A).filter fun p ↦ T.reverse.Adj p.1 p.2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hT.isOriented.not_adj_symm h1 h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have heq : ((A ×ˢ A).filter fun p ↦ T.Adj p.1 p.2) ∪
      ((A ×ˢ A).filter fun p ↦ T.reverse.Adj p.1 p.2) = A.offDiag := by
    ext p; simp only [mem_union, mem_filter, mem_product, mem_offDiag, Digraph.reverse_adj]
    refine ⟨?_, fun ⟨h1, h2, hne⟩ ↦ (hT.adj_or_adj hne).elim
      (fun h ↦ .inl ⟨⟨h1, h2⟩, h⟩) (fun h ↦ .inr ⟨⟨h1, h2⟩, h⟩)⟩
    rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
    · exact ⟨h1, h2, hT.isLoopless.ne_of_adj h⟩
    · exact ⟨h1, h2, (hT.isLoopless.ne_of_adj h).symm⟩
  rw [heq, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private lemma arcCountBetween_add_symm_eq_mul {V : Type*} {T : Digraph V}
    (hT : T.IsTournament) {A B : Finset V} (hAB : Disjoint A B) :
    T.arcCountBetween A B + T.arcCountBetween B A = A.card * B.card := by
  classical
  rw [← Digraph.arcCountBetween_reverse T A B, Digraph.arcCountBetween_eq_card_filter,
    Digraph.arcCountBetween_eq_card_filter]
  have hdisj : Disjoint ((A ×ˢ B).filter fun p ↦ T.Adj p.1 p.2)
      ((A ×ˢ B).filter fun p ↦ T.reverse.Adj p.1 p.2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hT.isOriented.not_adj_symm h1 h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have heq : ((A ×ˢ B).filter fun p ↦ T.Adj p.1 p.2) ∪
      ((A ×ˢ B).filter fun p ↦ T.reverse.Adj p.1 p.2) = A ×ˢ B := by
    ext p; simp only [mem_union, mem_filter, mem_product, Digraph.reverse_adj]
    refine ⟨fun h ↦ h.elim And.left And.left, fun ⟨h1, h2⟩ ↦ ?_⟩
    exact (hT.adj_or_adj fun heq ↦ Finset.disjoint_left.mp hAB (heq ▸ h1) h2).elim
      (fun h ↦ .inl ⟨⟨h1, h2⟩, h⟩) (fun h ↦ .inr ⟨⟨h1, h2⟩, h⟩)
  rw [heq, Finset.card_product]

private lemma sum_le_two_mul_card_add_count_three (m : Multiset ℕ)
    (hm : ∀ a ∈ m, a ≤ 3) : m.sum ≤ 2 * m.card + m.count 3 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hm a (Multiset.mem_cons_self a s)
    have ih' := ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    by_cases ha3 : a = 3
    · subst ha3; simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons_self]; omega
    · simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons_of_ne (Ne.symm ha3)]
      omega

private noncomputable def orderList {V : Type*} (T : Digraph V) : List V → List V
  | [] => []
  | [a] => [a]
  | [a, b] => by classical exact if T.Adj a b then [a, b] else [b, a]
  | l => l

private lemma length_orderList {V : Type*} (T : Digraph V) (l : List V) :
    (orderList T l).length = l.length := by
  classical
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · rfl
  · rfl
  · dsimp [orderList]; split_ifs <;> simp
  · rfl

private lemma mem_orderList_iff {V : Type*} (T : Digraph V) (l : List V) (x : V) :
    x ∈ orderList T l ↔ x ∈ l := by
  classical
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> dsimp [orderList]
  · rfl
  · rfl
  · split_ifs <;> simp [or_comm]
  · rfl

private lemma nodup_orderList {V : Type*} (T : Digraph V) {l : List V} (hl : l.Nodup) :
    (orderList T l).Nodup := by
  classical
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · exact hl
  · exact hl
  · have hab : a ≠ b := fun heq ↦ by subst heq; simp at hl
    dsimp [orderList]; split_ifs
    · exact List.nodup_cons.mpr ⟨by simp [hab], List.nodup_singleton b⟩
    · exact List.nodup_cons.mpr ⟨by simp [hab.symm], List.nodup_singleton a⟩
  · exact hl

private lemma isChain_cons_orderList {V : Type*} {T : Digraph V} (hT : T.IsTournament)
    {u : V} {l : List V} (hl_len : l.length ≤ 2) (hl_nd : l.Nodup)
    (h : (u :: l).IsChain T.Adj ∨ ∀ x ∈ l, T.Adj u x) :
    (u :: orderList T l).IsChain T.Adj := by
  classical
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · exact List.isChain_singleton u
  · exact List.isChain_cons_cons.mpr ⟨h.elim (fun hch ↦ (List.isChain_cons_cons.mp hch).1)
      (fun hall ↦ hall a List.mem_cons_self), List.isChain_singleton a⟩
  · have hab : a ≠ b := fun heq ↦ by subst heq; simp at hl_nd
    rcases h with hch | hall
    · obtain ⟨hua, hch'⟩ := List.isChain_cons_cons.mp hch
      obtain ⟨hab_adj, _⟩ := List.isChain_cons_cons.mp hch'
      simp only [orderList, hab_adj, ↓reduceIte]
      exact List.isChain_cons_cons.mpr
        ⟨hua, List.isChain_cons_cons.mpr ⟨hab_adj, List.isChain_singleton b⟩⟩
    · have hua := hall a List.mem_cons_self
      have hub := hall b (List.mem_cons_of_mem a List.mem_cons_self)
      dsimp only [orderList]; split_ifs with hadj
      · exact List.isChain_cons_cons.mpr
          ⟨hua, List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton b⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨hub, List.isChain_cons_cons.mpr
          ⟨(hT.adj_iff_not_adj hab.symm).mpr hadj, List.isChain_singleton a⟩⟩
  · simp at hl_len

/-! ### 2. Witness Density, Hall Matching, and Induced-Subtournament Bounds -/

private lemma adj_of_mem_sdiff_rootParents {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} (hT : T.IsTournament) {x : V} {Y : Finset V} (hY : Y ⊆ rootInFinset T x)
    {u v : V} (hu : u ∈ Y) (hv : v ∈ rootOutFinset T x \ rootParents T x Y) :
    T.Adj u v := by
  have hv_out := Finset.sdiff_subset hv
  have hdisj := disjoint_rootOutFinset_rootInFinset hT.isOriented x
  have hne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj hv_out (heq ▸ hY hu)
  exact (hT.adj_iff_not_adj hne).mpr fun hvu ↦
    (Finset.mem_sdiff.mp hv).2 (mem_rootParents.mpr ⟨mem_rootOutFinset.mp hv_out, u, hu, hvu⟩)

private lemma witness_arc_ineq {V : Type*} [Fintype V] [DecidableEq V] {T : Digraph V}
    (hT : T.IsTournament) {x : V} (hx : ∀ u : V, T.outDegree u ≤ T.outDegree x)
    {Y A B : Finset V} (hY : Y ⊆ rootInFinset T x)
    (hA : A = rootParents T x Y) (hB : B = rootOutFinset T x \ A)
    (hd : 1 ≤ Y.card - A.card) :
    Y.card * (Y.card + 1) ≤ 2 * T.arcCountBetween A Y ∧
    (Y.card - A.card) + 1 ≤ A.card ∧
    2 * A.card * (Y.card - A.card) + (Y.card - A.card) * ((Y.card - A.card) + 1) ≤
      2 * A.card * B.card := by
  subst hA hB
  set A := rootParents T x Y
  set B := rootOutFinset T x \ A
  set d := Y.card - A.card
  have hy_eq : A.card + d = Y.card := by dsimp [d]; omega
  have hy_pos : 1 ≤ Y.card := by omega
  have hA_sub := rootParents_subset_rootOutFinset T x Y
  have hAB_card : A.card + B.card = T.outDegree x := by
    have h := Finset.card_sdiff_add_card_eq_card hA_sub
    rw [card_rootOutFinset] at h; exact (add_comm _ _).trans h
  have hdisj_PQ := disjoint_rootOutFinset_rootInFinset hT.isOriented x
  have hdisj_AY := hdisj_PQ.mono hA_sub hY
  have hdisj_BY : Disjoint B Y := hdisj_PQ.mono (Finset.sdiff_subset (t := A)) hY
  have hx_notP := notMem_rootOutFinset_self hT.isLoopless x
  have hx_notQ := notMem_rootInFinset_self hT.isLoopless x
  have hsum_Y_upper : T.arcCountBetween Y univ ≤ Y.card * (A.card + B.card) := by
    rw [Digraph.arcCountBetween_univ_right]
    exact (Finset.sum_le_sum fun u _ ↦ hx u).trans_eq (by simp [hAB_card])
  have hsplit : T.arcCountBetween Y ({x} ∪ B ∪ Y ∪ A) =
      T.arcCountBetween Y {x} + T.arcCountBetween Y B +
      T.arcCountBetween Y Y + T.arcCountBetween Y A := by
    have h1 : Disjoint ({x} ∪ B ∪ Y) A := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_singleton_left.mpr fun h ↦ hx_notP (hA_sub h),
          disjoint_sdiff_self_right.symm⟩,
        hdisj_AY.symm⟩
    have h2 : Disjoint ({x} ∪ B) Y := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_singleton_left.mpr fun h ↦ hx_notQ (hY h), hdisj_BY⟩
    rw [arcCountBetween_union_right T Y h1, arcCountBetween_union_right T Y h2,
      arcCountBetween_union_right T Y
        (Finset.disjoint_singleton_left.mpr fun h ↦ hx_notP (Finset.sdiff_subset h))]
  have heYx : T.arcCountBetween Y {x} = Y.card := by
    simpa using arcCountBetween_eq_mul_of_forall_adj (D := T) (A := Y) (B := {x})
      fun u hu v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact mem_rootInFinset.mp (hY hu)
  have heYB : T.arcCountBetween Y B = Y.card * B.card :=
    arcCountBetween_eq_mul_of_forall_adj fun u hu v hv ↦ adj_of_mem_sdiff_rootParents hT hY hu hv
  have heYY := two_mul_arcCountBetween_self_eq hT Y
  have heAY_symm := arcCountBetween_add_symm_eq_mul hT hdisj_AY
  have hY_lower := Digraph.arcCountBetween_mono_right T Y (Finset.subset_univ ({x} ∪ B ∪ Y ∪ A))
  have h2g_ge : Y.card * (Y.card + 1) ≤ 2 * T.arcCountBetween A Y := by
    have hsub : Y.card * (Y.card - 1) + Y.card = Y.card * Y.card := by
      cases hYc : Y.card with | zero => omega | succ k => simp; ring
    nlinarith only [hsum_Y_upper, hsplit, heYx, heYB, heYY, heAY_symm, hY_lower, hsub]
  have h_a_bd : d + 1 ≤ A.card := by
    have hmul : Y.card * (Y.card + 1) ≤ Y.card * (2 * A.card) := by
      nlinarith only [h2g_ge, heAY_symm]
    have := Nat.le_of_mul_le_mul_left hmul hy_pos
    omega
  have hbasic : 2 * A.card * d + d * (d + 1) ≤ 2 * A.card * B.card := by
    have hsum_A_upper : T.arcCountBetween A univ ≤ A.card * (A.card + B.card) := by
      rw [Digraph.arcCountBetween_univ_right]
      exact (Finset.sum_le_sum fun u _ ↦ hx u).trans_eq (by simp [hAB_card])
    have hA_lower : T.arcCountBetween A A + T.arcCountBetween A Y ≤ T.arcCountBetween A univ := by
      rw [← arcCountBetween_union_right T A hdisj_AY]
      exact Digraph.arcCountBetween_mono_right T A (Finset.subset_univ _)
    have heAA := two_mul_arcCountBetween_self_eq hT A
    have ha_sub : A.card * (A.card - 1) + A.card = A.card * A.card := by
      cases hAc : A.card with | zero => omega | succ k => simp; ring
    nlinarith only [hsum_A_upper, hA_lower, heAA, ha_sub, h2g_ge, hy_eq]
  exact ⟨h2g_ge, h_a_bd, hbasic⟩

private lemma exists_hall_matching_compl {V : Type*} [Fintype V] [DecidableEq V] {T : Digraph V}
    {x : V} {Y A B C : Finset V} (hY : Y ⊆ rootInFinset T x)
    (hA : A = rootParents T x Y) (hB : B = rootOutFinset T x \ A)
    (hC : C = rootInFinset T x \ Y) (hYw : Y.card - A.card = rootDeficiency T x)
    (hAY_le : A.card ≤ Y.card) :
    ∃ φ : C → B, Function.Injective φ ∧ ∀ z, T.Adj (φ z).1 z.1 := by
  classical
  subst hA hB hC
  let nbrB : ↥(rootInFinset T x \ Y) → Finset ↥(rootOutFinset T x \ rootParents T x Y) :=
    fun z ↦ Finset.univ.filter fun u ↦ T.Adj u.1 z.1
  have hHall : ∀ C₀ : Finset ↥(rootInFinset T x \ Y), C₀.card ≤ (C₀.biUnion nbrB).card := by
    intro C₀
    let C₀V : Finset V := C₀.image Subtype.val
    let BV : Finset V := (C₀.biUnion nbrB).image Subtype.val
    have hC₀_sub : C₀V ⊆ rootInFinset T x := fun _ hv ↦ by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact Finset.sdiff_subset z.2
    have hdisj_YC₀ : Disjoint Y C₀V := Finset.disjoint_left.mpr fun _ hvY hvC₀ ↦ by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hvC₀; exact (Finset.mem_sdiff.mp z.2).2 hvY
    have hA_cover : ∀ p : V, T.Adj x p → (∃ y ∈ Y ∪ C₀V, T.Adj p y) →
        p ∈ rootParents T x Y ∪ BV := by
      intro p hxp ⟨y, hy, hpy⟩
      rcases Finset.mem_union.mp hy with hyY | hyC₀
      · exact Finset.mem_union_left _ (mem_rootParents.mpr ⟨hxp, y, hyY, hpy⟩)
      · by_cases hpA : p ∈ rootParents T x Y
        · exact Finset.mem_union_left _ hpA
        · obtain ⟨z, hzC₀, rfl⟩ := Finset.mem_image.mp hyC₀
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨p, Finset.mem_sdiff.mpr ⟨mem_rootOutFinset.mpr hxp, hpA⟩⟩,
              Finset.mem_biUnion.mpr ⟨z, hzC₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpy⟩⟩,
              rfl⟩)
    have hdef : (Y ∪ C₀V).card - (rootParents T x Y ∪ BV).card ≤
        Y.card - (rootParents T x Y).card := by
      simpa [hYw] using le_rootDeficiency_of_finset T x (Finset.union_subset hY hC₀_sub) hA_cover
    have hC₀_card : C₀V.card = C₀.card := Finset.card_image_of_injective C₀ Subtype.val_injective
    have hBV_card : BV.card = (C₀.biUnion nbrB).card :=
      Finset.card_image_of_injective (C₀.biUnion nbrB) Subtype.val_injective
    have hcard_union : (Y ∪ C₀V).card = Y.card + C₀.card := by
      rw [Finset.card_union_of_disjoint hdisj_YC₀, hC₀_card]
    have hcard_ABV := Finset.card_union_le (rootParents T x Y) BV
    rw [hBV_card] at hcard_ABV
    omega
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbrB).mp hHall
  exact ⟨φ, hφ_inj, fun z ↦ (Finset.mem_filter.mp (hφ_mem z)).2⟩

private lemma induced_subtournament_root {V : Type*} [Fintype V] [DecidableEq V] {T : Digraph V}
    (hT : T.IsTournament) {x : V} (hx : ∀ u : V, T.outDegree u ≤ T.outDegree x)
    {Y A B AY : Finset V} (hY : Y ⊆ rootInFinset T x)
    (hA : A = rootParents T x Y) (hB : B = rootOutFinset T x \ A) (hAY : AY = A ∪ Y)
    (hd1 : 1 ≤ Y.card - A.card) (h2g : Y.card * (Y.card + 1) ≤ 2 * T.arcCountBetween A Y)
    (ha_bd : (Y.card - A.card) + 1 ≤ A.card) :
    ∃ w : (AY : Set V),
      (∀ z, (T.induce (AY : Set V)).outDegree z ≤ (T.induce (AY : Set V)).outDegree w) ∧
      w.1 ∈ A ∧
      2 * A.card ^ 2 + 2 * A.card * (Y.card - A.card) +
        (Y.card - A.card) * ((Y.card - A.card) + 1) ≤
        2 * A.card * (T.induce (AY : Set V)).outDegree w ∧
      (T.induce (AY : Set V)).outDegree w + (T.induce (AY : Set V)).inDegree w =
        2 * A.card + (Y.card - A.card) - 1 ∧
      (T.induce (AY : Set V)).outDegree w + 1 ≤
        A.card + ((rootOutFinset (T.induce (AY : Set V)) w).filter fun z ↦ z.1 ∈ Y).card := by
  classical
  subst hA hB hAY
  set A := rootParents T x Y
  set B := rootOutFinset T x \ A
  set d := Y.card - A.card
  let U : Digraph ((A ∪ Y : Finset V) : Set V) := T.induce ((A ∪ Y : Finset V) : Set V)
  have hA_sub : A ⊆ rootOutFinset T x := rootParents_subset_rootOutFinset T x Y
  have hdisj_PQ := disjoint_rootOutFinset_rootInFinset hT.isOriented x
  have hdisj_AY := hdisj_PQ.mono hA_sub hY
  have hy_eq : A.card + d = Y.card := by dsimp [d]; omega
  have hcard_U : Fintype.card ((A ∪ Y : Finset V) : Set V) = 2 * A.card + d :=
    (Fintype.card_coe (A ∪ Y)).trans (by rw [Finset.card_union_of_disjoint hdisj_AY]; omega)
  have : Nonempty ((A ∪ Y : Finset V) : Set V) := Fintype.card_pos_iff.mp (by omega)
  have hAB_card : A.card + B.card = T.outDegree x := by
    have h := Finset.card_sdiff_add_card_eq_card hA_sub
    rw [card_rootOutFinset] at h; exact (add_comm _ _).trans h
  have hdisj_B_AY : Disjoint B (A ∪ Y) := Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right.symm, hdisj_PQ.mono Finset.sdiff_subset hY⟩
  have hx_notP := notMem_rootOutFinset_self hT.isLoopless x
  have hx_notQ := notMem_rootInFinset_self hT.isLoopless x
  have hx_notAY : x ∉ A ∪ Y := fun h ↦
    (Finset.mem_union.mp h).elim (fun hA ↦ hx_notP (hA_sub hA)) (fun hY' ↦ hx_notQ (hY hY'))
  have hdeg_Y : ∀ u : ((A ∪ Y : Finset V) : Set V), u.1 ∈ Y → U.outDegree u + 1 ≤ A.card := by
    intro u huY
    let S_u : Finset V := (rootOutFinset U u).image Subtype.val
    have hS_sub : S_u ⊆ rootOutFinset T u.1 := fun _ hv ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      exact mem_rootOutFinset.mpr (Digraph.induce_adj.mp (mem_rootOutFinset.mp hz))
    have hS_AY : S_u ⊆ A ∪ Y := fun _ hv ↦ by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_coe.mp z.2
    have hsub_all : S_u ∪ insert x B ⊆ rootOutFinset T u.1 := Finset.union_subset hS_sub
      (Finset.insert_subset (mem_rootOutFinset.mpr (mem_rootInFinset.mp (hY huY)))
        fun _ hv ↦ mem_rootOutFinset.mpr (adj_of_mem_sdiff_rootParents hT hY huY hv))
    have hdisj_SB : Disjoint S_u (insert x B) := Finset.disjoint_insert_right.mpr
      ⟨fun hxS ↦ hx_notAY (hS_AY hxS), hdisj_B_AY.symm.mono_left hS_AY⟩
    have hcard_le := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj_SB,
      Finset.card_insert_of_notMem fun h ↦ hx_notP (Finset.sdiff_subset h),
      Finset.card_image_of_injective _ Subtype.val_injective, card_rootOutFinset,
      card_rootOutFinset] at hcard_le
    dsimp only [B] at hAB_card
    have := hx u.1; omega
  have hcard_filter : ∀ (S : Finset V) (_ : S ⊆ A ∪ Y) (u : ((A ∪ Y : Finset V) : Set V)),
      ((rootOutFinset U u).filter fun z ↦ z.1 ∈ S).card = #{v ∈ S | T.Adj u.1 v} := by
    intro S hS u
    refine Finset.card_bij (fun z _ ↦ z.1)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2,
        Digraph.induce_adj.mp (mem_rootOutFinset.mp (Finset.mem_filter.mp hz).1)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, Finset.mem_coe.mpr (hS (Finset.mem_filter.mp hv).1)⟩,
        Finset.mem_filter.mpr ⟨mem_rootOutFinset.mpr
          (Digraph.induce_adj.mpr (Finset.mem_filter.mp hv).2),
          (Finset.mem_filter.mp hv).1⟩, rfl⟩)
  have hpart_U : ∀ u : ((A ∪ Y : Finset V) : Set V),
      U.outDegree u = ((rootOutFinset U u).filter fun z ↦ z.1 ∈ A).card +
        ((rootOutFinset U u).filter fun z ↦ z.1 ∈ Y).card := by
    intro u; rw [← card_rootOutFinset U u]
    have hpart : rootOutFinset U u =
        ((rootOutFinset U u).filter fun z ↦ z.1 ∈ A) ∪
        ((rootOutFinset U u).filter fun z ↦ z.1 ∈ Y) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hz ↦ (Finset.mem_union.mp (Finset.mem_coe.mp z.2)).elim
        (fun hA ↦ .inl ⟨hz, hA⟩) (fun hY' ↦ .inr ⟨hz, hY'⟩), ?_⟩
      rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj_u : Disjoint ((rootOutFinset U u).filter fun z ↦ z.1 ∈ A)
        ((rootOutFinset U u).filter fun z ↦ z.1 ∈ Y) :=
      Finset.disjoint_filter.mpr fun _ _ hzA hzY ↦ Finset.disjoint_left.mp hdisj_AY hzA hzY
    conv_lhs => rw [hpart, Finset.card_union_of_disjoint hdisj_u]
  let A_U : Finset ((A ∪ Y : Finset V) : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ A
  have hA_U_img : A_U.image Subtype.val = A := by
    ext v; simp only [A_U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ hz,
      fun hv ↦ ⟨⟨v, Finset.mem_coe.mpr (Finset.mem_union_left Y hv)⟩, hv, rfl⟩⟩
  have hsum_AU : ∑ u ∈ A_U, U.outDegree u = T.arcCountBetween A A + T.arcCountBetween A Y := by
    have hdeg_A : ∀ u : ((A ∪ Y : Finset V) : Set V),
        U.outDegree u = #{v ∈ A | T.Adj u.1 v} + #{v ∈ Y | T.Adj u.1 v} := fun u ↦ by
      rw [hpart_U u, hcard_filter A Finset.subset_union_left u,
        hcard_filter Y Finset.subset_union_right u]
    simp_rw [hdeg_A, Finset.sum_add_distrib]
    have hbijA : ∀ S : Finset V, ∑ u ∈ A_U, #{v ∈ S | T.Adj u.1 v} = T.arcCountBetween A S := by
      intro S; rw [Digraph.arcCountBetween_eq_sum_outNeighbor]
      have hnc : ∀ u : V, (T.outNeighborSet u ∩ (S : Set V)).ncard = #{v ∈ S | T.Adj u v} :=
        fun u ↦ by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [and_comm]
      simp_rw [hnc]
      calc ∑ u ∈ A_U, #{v ∈ S | T.Adj u.1 v}
        _ = ∑ x ∈ A_U.image Subtype.val, #{v ∈ S | T.Adj x v} :=
          (Finset.sum_image (f := fun x ↦ #{v ∈ S | T.Adj x v}) fun _ _ _ _ h ↦ Subtype.ext h).symm
        _ = ∑ x ∈ A, #{v ∈ S | T.Adj x v} := by rw [hA_U_img]
    rw [hbijA A, hbijA Y]
  obtain ⟨w, hw⟩ := exists_maxOutDegree U
  have hsum_le : ∑ u ∈ A_U, U.outDegree u ≤ A.card * U.outDegree w :=
    (Finset.sum_le_sum fun u _ ↦ hw u).trans_eq (by
      simp [← hA_U_img, Finset.card_image_of_injective _ Subtype.val_injective])
  have heAA := two_mul_arcCountBetween_self_eq hT A
  have ha_sub : A.card * (A.card - 1) + A.card = A.card * A.card := by
    cases hAc : A.card with | zero => omega | succ k => simp; ring
  have hw_lower : 2 * A.card ^ 2 + 2 * A.card * d + d * (d + 1) ≤ 2 * A.card * U.outDegree w :=
    by nlinarith only [hsum_AU, hsum_le, heAA, ha_sub, h2g, hy_eq]
  have hw_gt : A.card - 1 < U.outDegree w := by
    by_contra hle; have h1 : U.outDegree w + 1 ≤ A.card := by omega
    nlinarith only [hw_lower, h1, hd1, ha_bd]
  have hwA : w.1 ∈ A := (Finset.mem_union.mp (Finset.mem_coe.mp w.2)).elim id
    fun hwY ↦ False.elim (by have := hdeg_Y w hwY; omega)
  have hU := hT.induce ((A ∪ Y : Finset V) : Set V)
  have hA_filt : ((rootOutFinset U w).filter fun z ↦ z.1 ∈ A).card ≤ A.card - 1 := by
    rw [hcard_filter A Finset.subset_union_left w]
    have hsub : {v ∈ A | T.Adj w.1 v} ⊆ A.erase w.1 := fun _ hv ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ hT.isLoopless.not_adj_self w.1 (heq ▸ (Finset.mem_filter.mp hv).2),
        (Finset.mem_filter.mp hv).1⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hwA)
  refine ⟨w, hw, hwA, hw_lower, ?_, ?_⟩
  · rw [hU.outDegree_add_inDegree w, hcard_U]
  · dsimp only [U] at hpart_U hA_filt; rw [hpart_U w]; omega

private lemma pure_integer_slack_bounds {a b c d N p' q' s δ' : ℕ}
    (hd : 1 ≤ d) (had : d + 1 ≤ a) (hN5 : N + 1 ≤ 5 * d)
    (hN : N = 2 * a + b + d + c) (hb : 2 * a * d + d * (d + 1) ≤ 2 * a * b)
    (hp' : 2 * a ^ 2 + 2 * a * d + d * (d + 1) ≤ 2 * a * p')
    (hpq : p' + q' = 2 * a + d - 1) (hps : p' + 1 ≤ a + s) (hδ' : δ' ≤ q') :
    q' + c + 2 ≤ s ∧ b + c + 1 + q' ≤ 2 * s ∧
    ∀ t : ℕ, t ≤ c + max δ' (b + 1 + q' - s) → 5 * t < N := by
  have hpq_eq : (p' : ℤ) + q' + 1 = 2 * a + d := by omega
  have hq'_nn : (0 : ℤ) ≤ q' := Nat.cast_nonneg _
  zify at hd had hN5 hN hb hp' hps hδ' ⊢
  set eta2a : ℤ := 2 * a * b - 2 * a * d - d * (d + 1)
  set xi2a : ℤ := eta2a + 2 * a * c
  have heta : 0 ≤ eta2a := by dsimp [eta2a]; linarith
  have h2a_pos : (0 : ℤ) < 2 * a := by linarith
  have h2a_nn : (0 : ℤ) ≤ 2 * a := le_of_lt h2a_pos
  have h2aN : (2 : ℤ) * a * N = 4 * a ^ 2 + 4 * a * d + d * (d + 1) + xi2a := by
    dsimp [xi2a, eta2a]; rw [hN]; ring
  have h2aN_le : (2 : ℤ) * a * N + 2 * a ≤ 10 * a * d := by
    have := Int.mul_le_mul_of_nonneg_left hN5 h2a_nn; linarith
  have hsq1 : (0 : ℤ) ≤ (2 * a - 2 * d) ^ 2 := sq_nonneg _
  have hd_sq : (4 : ℤ) ≤ d ^ 2 + 3 * d := by nlinarith only [hd]
  have hxi_upper : xi2a + 2 * a ^ 2 + 2 * a + 4 ≤ 2 * a * d + 2 * d * (d + 1) := by
    linarith [h2aN, h2aN_le, hsq1, hd_sq]
  have hs_lower : (2 : ℤ) * a * d + d * (d + 1) + 2 * a ≤ 2 * a * s := by
    have := Int.mul_le_mul_of_nonneg_left hps h2a_nn; linarith [hp']
  have hq_upper : (2 : ℤ) * a * q' + 2 * a + d * (d + 1) ≤ 2 * a ^ 2 := by
    have := Int.mul_le_mul_of_nonneg_left hpq_eq.le h2a_nn; linarith [hp']
  have h_sum2 : xi2a + 2 * a * q' + 6 * a + 4 ≤ 2 * a * s := by
    linarith [hxi_upper, hs_lower, hq_upper]
  have h_qcs : (q' : ℤ) + c + 2 ≤ s := by
    have hmul : (2 : ℤ) * a * (q' + c + 2) ≤ 2 * a * s := by
      dsimp [xi2a] at h_sum2; linarith [heta, had, hd]
    exact le_of_mul_le_mul_left hmul h2a_pos
  have hbc_eq : (2 : ℤ) * a * b + 2 * a * c = 2 * a * d + d * (d + 1) + xi2a := by
    dsimp [xi2a, eta2a]; ring
  have h_bcqs : (b : ℤ) + c + 1 + q' ≤ 2 * s := by
    have hmul : (2 : ℤ) * a * (b + c + 1 + q') ≤ 2 * a * (2 * s) := by
      linarith [h_sum2, hs_lower, hbc_eq, had, hd]
    exact le_of_mul_le_mul_left hmul h2a_pos
  refine ⟨h_qcs, h_bcqs, fun t ht ↦ ?_⟩
  have h2aq' : (0 : ℤ) ≤ 2 * a * q' := mul_nonneg h2a_nn hq'_nn
  have ht_bound : (2 : ℤ) * a * t + 2 * a + d * (d + 1) ≤ xi2a + 2 * a ^ 2 := by
    by_cases hmax : δ' ≤ b + 1 + q' - s
    · have ht' : t ≤ c + (b + 1 + q' - s) := by omega
      by_cases hsub : s ≤ b + 1 + q'
      · have := Int.mul_le_mul_of_nonneg_left (by omega : (t : ℤ) + s ≤ c + b + 1 + q') h2a_nn
        linarith [hs_lower, hq_upper, hbc_eq]
      · have hzero : b + 1 + q' - s = 0 := by omega
        rw [hzero] at ht'
        have := Int.mul_le_mul_of_nonneg_left (by omega : (t : ℤ) ≤ c) h2a_nn
        dsimp [xi2a]; linarith [heta, hq_upper, h2aq']
    · have ht' : t ≤ c + δ' := by omega
      have := Int.mul_le_mul_of_nonneg_left (by omega : (t : ℤ) ≤ c + q') h2a_nn
      dsimp [xi2a]; linarith [heta, hq_upper]
  have hsq2 : (0 : ℤ) ≤ (a - d : ℤ) ^ 2 := sq_nonneg _
  have h8aN := Int.mul_le_mul_of_nonneg_left hN5 (by linarith : (0 : ℤ) ≤ 8 * a)
  have h5_strict : (2 : ℤ) * a * (5 * t) < 2 * a * N := by
    linarith [h2aN, ht_bound, hsq2, h8aN, hd, had]
  exact lt_of_mul_lt_mul_left h5_strict h2a_nn

/-! ### 3. External Assignment Maps and Large-Deficiency Spanning Claw -/

private lemma exists_capacityTwo_R_map {α V : Type*} [DecidableEq α]
    {U₀ S₁ : Finset α} {R : Finset V} (hdisj : Disjoint U₀ S₁)
    (hcap : R.card ≤ 2 * U₀.card + S₁.card) :
    ∃ g : R → α,
      (∀ r, g r ∈ U₀ ∪ S₁) ∧
      (∀ u ∈ U₀, (Finset.univ.filter fun r : R ↦ g r = u).card ≤ 2) ∧
      (∀ u ∈ S₁, (Finset.univ.filter fun r : R ↦ g r = u).card ≤ 1) ∧
      ((U₀.filter fun u ↦ (Finset.univ.filter fun r : R ↦ g r = u).card = 2) ∪
        (S₁.filter fun u ↦ (Finset.univ.filter fun r : R ↦ g r = u).card = 1)).card ≤
          R.card - U₀.card := by
  classical
  let eR : R ≃ Fin R.card := (Fintype.equivFin R).trans (finCongr (Fintype.card_coe R))
  let eU₀ : U₀ ≃ Fin U₀.card := (Fintype.equivFin U₀).trans (finCongr (Fintype.card_coe U₀))
  let eS₁ : S₁ ≃ Fin S₁.card := (Fintype.equivFin S₁).trans (finCongr (Fintype.card_coe S₁))
  let slot : R → U₀ ⊕ (U₀ ⊕ S₁) := fun r ↦
    if h1 : (eR r).1 < U₀.card then .inl (eU₀.symm ⟨(eR r).1, h1⟩)
    else if h2 : (eR r).1 - U₀.card < U₀.card then .inr (.inl (eU₀.symm ⟨(eR r).1 - U₀.card, h2⟩))
    else .inr (.inr (eS₁.symm ⟨(eR r).1 - 2 * U₀.card, by have := (eR r).2; omega⟩))
  have hslot_inj : Function.Injective slot := fun r₁ r₂ h ↦ by
    dsimp [slot] at h
    split_ifs at h with h1a h2a h1b h2b <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact eR.injective (Fin.ext (by simpa using congrArg Fin.val (eU₀.symm.injective h)))
    · have := congrArg Fin.val (eU₀.symm.injective h)
      exact eR.injective (Fin.ext (by dsimp at this; omega))
    · have := congrArg Fin.val (eS₁.symm.injective h)
      exact eR.injective (Fin.ext (by dsimp at this; omega))
  let g : R → α := fun r ↦ match slot r with
    | .inl u => u.1 | .inr (.inl u) => u.1 | .inr (.inr u) => u.1
  have hg_mem : ∀ r, g r ∈ U₀ ∪ S₁ := fun r ↦ by
    dsimp [g]; rcases slot r with u | (u | u)
    · exact Finset.mem_union_left _ u.2
    · exact Finset.mem_union_left _ u.2
    · exact Finset.mem_union_right _ u.2
  have hg_U₀ : ∀ u ∈ U₀, (Finset.univ.filter fun r : R ↦ g r = u).card ≤ 2 := fun u hu ↦ by
    have hsub : (Finset.univ.filter fun r : R ↦ g r = u).image slot ⊆
        ({Sum.inl ⟨u, hu⟩, Sum.inr (Sum.inl ⟨u, hu⟩)} : Finset (U₀ ⊕ (U₀ ⊕ S₁))) := fun z hz ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      have hgr := (Finset.mem_filter.mp hr).2
      dsimp [g] at hgr; rcases hsr : slot r with v | (v | v) <;> rw [hsr] at hgr <;> dsimp at hgr
      · have hv : v = ⟨u, hu⟩ := Subtype.ext hgr; subst hv; simp
      · have hv : v = ⟨u, hu⟩ := Subtype.ext hgr; subst hv; simp
      · exact False.elim (Finset.disjoint_left.mp hdisj hu (hgr ▸ v.2))
    rw [← Finset.card_image_of_injective _ hslot_inj]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hg_S₁ : ∀ u ∈ S₁, (Finset.univ.filter fun r : R ↦ g r = u).card ≤ 1 := fun u hu ↦ by
    have hsub : (Finset.univ.filter fun r : R ↦ g r = u).image slot ⊆
        ({Sum.inr (Sum.inr ⟨u, hu⟩)} : Finset (U₀ ⊕ (U₀ ⊕ S₁))) := fun z hz ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      have hgr := (Finset.mem_filter.mp hr).2
      dsimp [g] at hgr; rcases hsr : slot r with v | (v | v) <;> rw [hsr] at hgr <;> dsimp at hgr
      · exact False.elim (Finset.disjoint_left.mp hdisj (hgr ▸ v.2) hu)
      · exact False.elim (Finset.disjoint_left.mp hdisj (hgr ▸ v.2) hu)
      · have hv : v = ⟨u, hu⟩ := Subtype.ext hgr; subst hv; simp
    rw [← Finset.card_image_of_injective _ hslot_inj]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hexcess : ((U₀.filter fun u ↦ (Finset.univ.filter fun r : R ↦ g r = u).card = 2) ∪
      (S₁.filter fun u ↦ (Finset.univ.filter fun r : R ↦ g r = u).card = 1)).card ≤
      R.card - U₀.card := by
    let R_hi : Finset R := Finset.univ.filter fun r : R ↦ U₀.card ≤ (eR r).1
    have hsub : (U₀.filter fun u ↦ (Finset.univ.filter fun r : R ↦ g r = u).card = 2) ∪
        (S₁.filter fun u ↦ (Finset.univ.filter fun r : R ↦ g r = u).card = 1) ⊆ R_hi.image g := by
      intro u hu
      rcases Finset.mem_union.mp hu with huU | huS
      · obtain ⟨huU₀, hcard2⟩ := Finset.mem_filter.mp huU
        let F := Finset.univ.filter fun r : R ↦ g r = u
        have hF_inl : (F.filter fun r : R ↦ (eR r).1 < U₀.card).card ≤ 1 :=
          Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ hslot_inj (by
            have hlt1 := (Finset.mem_filter.mp hr₁).2
            have hlt2 := (Finset.mem_filter.mp hr₂).2
            have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2
            have hg2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).2
            dsimp [g, slot] at hg1 hg2 ⊢
            simp only [hlt1, hlt2, ↓reduceDIte] at hg1 hg2 ⊢
            exact congrArg Sum.inl (Subtype.ext (hg1.trans hg2.symm)))
        have hsplit := F.card_filter_add_card_filter_not (fun r : R ↦ (eR r).1 < U₀.card)
        rw [show F.card = 2 from hcard2] at hsplit
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega :
          0 < (F.filter fun r : R ↦ ¬ (eR r).1 < U₀.card).card)
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.le_of_not_lt (Finset.mem_filter.mp hr).2⟩,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2⟩
      · obtain ⟨huS₁, hcard1⟩ := Finset.mem_filter.mp huS
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (by
          rw [hcard1]; exact Nat.one_pos : 0 < (Finset.univ.filter fun r : R ↦ g r = u).card)
        have hge : U₀.card ≤ (eR r).1 := by
          by_contra hlt
          have hgr := (Finset.mem_filter.mp hr).2
          dsimp [g, slot] at hgr; simp only [Nat.lt_of_not_le hlt, ↓reduceDIte] at hgr
          exact Finset.disjoint_left.mp hdisj (hgr ▸ (eU₀.symm _).2) huS₁
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩,
          (Finset.mem_filter.mp hr).2⟩
    have hR_hi_card : R_hi.card ≤ R.card - U₀.card := by
      have hinj : Set.InjOn (fun r : R ↦ (eR r).1 - U₀.card) ↑R_hi := fun r₁ hr₁ r₂ hr₂ heq ↦
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        eR.injective (Fin.ext (by dsimp at heq; omega))
      refine (Finset.card_le_card_of_injOn (fun r : R ↦ (eR r).1 - U₀.card) (fun r hr ↦ ?_)
        hinj).trans_eq (Finset.card_range _)
      exact Finset.mem_range.mpr (by
        dsimp; have hlt := (eR r).isLt; have hge := (Finset.mem_filter.mp hr).2; omega)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hR_hi_card)
  exact ⟨g, hg_mem, hg_U₀, hg_S₁, hexcess⟩

private lemma partition_S_U_cards {V : Type*} [Fintype V] {U : Digraph V} (w : V)
    (S_U : Finset (rootOutFinset U w)) (f : rootInFinset U w → rootOutFinset U w)
    (hf_load : ∀ u, (rootFiber f u).card ≤ 2) (hf_used :
      (@Finset.filter (rootOutFinset U w) (fun u ↦ (rootFiber f u).Nonempty)
        (Classical.decPred _) Finset.univ).card = (rootInFinset U w).card - rootDeficiency U w) :
    let Z₀ := S_U.filter fun u ↦ ¬ (rootFiber f u).Nonempty
    let S₁ := S_U.filter fun u ↦ (rootFiber f u).card = 1
    let S₂ := S_U.filter fun u ↦ (rootFiber f u).card = 2
    S_U.card + rootDeficiency U w ≤ Z₀.card + U.inDegree w ∧
    Z₀.card + S₁.card + S₂.card = S_U.card ∧
    S₁.card + 2 * S₂.card ≤ U.inDegree w := by
  classical
  intro Z₀ S₁ S₂
  have hf_used' : (Finset.univ.filter fun u : rootOutFinset U w ↦
      (rootFiber f u).Nonempty).card = U.inDegree w - rootDeficiency U w := by
    rw [← card_rootInFinset U w]; convert hf_used
  have hdef_le : rootDeficiency U w ≤ U.inDegree w := by
    rw [← card_rootInFinset U w]
    simpa using rootDeficiency_le_card_sdiff_matching U w (Finset.empty_subset _)
      (fun q : (∅ : Finset V) ↦ False.elim (Finset.notMem_empty q.1 q.2))
      (fun q ↦ False.elim (Finset.notMem_empty q.1 q.2))
      (fun q ↦ False.elim (Finset.notMem_empty q.1 q.2))
  have hZ₀ : S_U.card + rootDeficiency U w ≤ Z₀.card + U.inDegree w := by
    have hsub := Finset.card_le_card (s := S_U \ Z₀)
      (t := Finset.univ.filter fun u : rootOutFinset U w ↦ (rootFiber f u).Nonempty) fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by_contra fun hn ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hn⟩)⟩
    have hsdiff := Finset.card_sdiff_add_card_inter S_U Z₀
    have hinter : S_U ∩ Z₀ = Z₀ := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter] at hsdiff
    omega
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hS_split : Z₀.card + S₁.card + S₂.card = S_U.card := by
    have h012 : Disjoint Z₀ (S₁ ∪ S₂) := Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ h0 (Finset.card_pos.mp (by omega)),
       Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ h0 (Finset.card_pos.mp (by omega))⟩
    have hall : S_U = Z₀ ∪ (S₁ ∪ S₂) := by
      ext u; simp only [Z₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, ← Finset.card_pos]
      have := hf_load u
      by_cases hu : u ∈ S_U <;> simp [hu, ← Finset.card_eq_zero]; omega
    conv_rhs => rw [hall, Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h12]
    omega
  have hfib_sum : S₁.card + 2 * S₂.card ≤ U.inDegree w := by
    have hsum_le := Finset.sum_le_sum_of_subset (Finset.subset_univ (S₁ ∪ S₂))
      (f := fun u : rootOutFinset U w ↦ (rootFiber f u).card)
    have hsum_all : ∑ u : rootOutFinset U w, (rootFiber f u).card = U.inDegree w := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := f)
        (s := (Finset.univ : Finset (rootInFinset U w)))
        (t := (Finset.univ : Finset (rootOutFinset U w))) fun q _ ↦ Finset.mem_univ (f q)
      rw [Finset.card_univ, Fintype.card_coe, card_rootInFinset] at hcard
      have hfib : ∀ u, rootFiber f u = Finset.univ.filter fun q ↦ f q = u := fun u ↦ by
        ext q; simp
      simp_rw [hfib]
      exact hcard.symm
    have hsum_12 : ∑ u ∈ S₁ ∪ S₂, (rootFiber f u).card = S₁.card + 2 * S₂.card := by
      rw [Finset.sum_union h12]
      have hs1 : ∑ u ∈ S₁, (rootFiber f u).card = S₁.card := by
        dsimp only [S₁]
        rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2]
        simp
      have hs2 : ∑ u ∈ S₂, (rootFiber f u).card = 2 * S₂.card := by
        dsimp only [S₂]
        rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2]
        simp [mul_comm]
      rw [hs1, hs2]
    omega
  exact ⟨hZ₀, hS_split, hfib_sum⟩

private lemma build_extended_claw {V : Type*} [Fintype V] [DecidableEq V] {T : Digraph V}
    (hT : T.IsTournament) {N : ℕ} (hcard : Fintype.card V = N + 1)
    {x : V} {Y A B C AY : Finset V} (hY : Y ⊆ rootInFinset T x)
    (hA : A = rootParents T x Y) (hB : B = rootOutFinset T x \ A)
    (hC : C = rootInFinset T x \ Y) (hAY : AY = A ∪ Y)
    (w : (AY : Set V))
    (f : rootInFinset (T.induce (AY : Set V)) w → rootOutFinset (T.induce (AY : Set V)) w)
    (hf_adj : ∀ q, (T.induce (AY : Set V)).Adj (f q).1 q.1)
    (hf_load : ∀ u, (rootFiber f u).card ≤ 2)
    (φ : C → B) (hφ_inj : Function.Injective φ) (hφ_adj : ∀ z, T.Adj (φ z).1 z.1)
    {S_U Z₀ S₁ C_parents U₀ : Finset (rootOutFinset (T.induce (AY : Set V)) w)}
    {B_phi R : Finset V}
    (hS_U : S_U = Finset.univ.filter fun z ↦ z.1.1 ∈ Y)
    (hZ₀ : Z₀ = S_U.filter fun u ↦ ¬ (rootFiber f u).Nonempty)
    (hS₁ : S₁ = S_U.filter fun u ↦ (rootFiber f u).card = 1)
    (hC_sub : C_parents ⊆ Z₀) (hU₀ : U₀ = Z₀ \ C_parents)
    (gC : C → rootOutFinset (T.induce (AY : Set V)) w)
    (hgC_inj : Function.Injective gC) (hC_img : C_parents = Finset.univ.image gC)
    (hB_phi : B_phi = Finset.univ.image fun z ↦ (φ z).1)
    (hR : R = insert x (B \ B_phi))
    (gR : R → rootOutFinset (T.induce (AY : Set V)) w)
    (hgR_mem : ∀ r, gR r ∈ U₀ ∪ S₁)
    (hgR_U₀ : ∀ u ∈ U₀, (Finset.univ.filter fun r : R ↦ gR r = u).card ≤ 2)
    (hgR_S₁ : ∀ u ∈ S₁, (Finset.univ.filter fun r : R ↦ gR r = u).card ≤ 1) :
    ∃ (μ : Nat.Partition N) (_ : (clawDigraph μ).Copy T),
      (∀ a ∈ μ.parts, a ≤ 3) ∧
      μ.parts.count 3 ≤
        (@Finset.filter (rootOutFinset (T.induce (AY : Set V)) w)
          (fun u ↦ (rootFiber f u).card = 2) (Classical.decPred _) Finset.univ).card +
        C_parents.card +
        ((U₀.filter fun u ↦ (Finset.univ.filter fun r : R ↦ gR r = u).card = 2) ∪
          (S₁.filter fun u ↦ (Finset.univ.filter fun r : R ↦ gR r = u).card = 1)).card ∧
      μ.parts.card = (T.induce (AY : Set V)).outDegree w := by
  classical
  let U := T.induce (AY : Set V)
  have hU := hT.induce (AY : Set V)
  have hA_sub : A ⊆ rootOutFinset T x := hA ▸ rootParents_subset_rootOutFinset T x Y
  have hdisj_PQ := disjoint_rootOutFinset_rootInFinset hT.isOriented x
  have hdisj_AY_B : Disjoint AY B := by
    rw [hAY, hB]
    exact Finset.disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,
      hdisj_PQ.symm.mono hY Finset.sdiff_subset⟩
  have hdisj_AY_C : Disjoint AY C := by
    rw [hAY, hC]
    exact Finset.disjoint_union_left.mpr ⟨hdisj_PQ.mono hA_sub Finset.sdiff_subset,
      disjoint_sdiff_self_right⟩
  have hdisj_BC : Disjoint B C := by
    rw [hB, hC]; exact hdisj_PQ.mono Finset.sdiff_subset Finset.sdiff_subset
  have hx_notP := notMem_rootOutFinset_self hT.isLoopless x
  have hx_notQ := notMem_rootInFinset_self hT.isLoopless x
  have hx_notAY : x ∉ AY := fun h ↦ by
    rw [hAY] at h
    exact (Finset.mem_union.mp h).elim (fun hA' ↦ hx_notP (hA_sub hA')) (fun hY' ↦ hx_notQ (hY hY'))
  have hB_phi_sub : B_phi ⊆ B := by
    rw [hB_phi]; intro _ hv; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact (φ z).2
  have hdisj_AY_R : Disjoint AY R := by
    rw [hR]
    exact Finset.disjoint_insert_right.mpr ⟨hx_notAY, hdisj_AY_B.mono_right Finset.sdiff_subset⟩
  have hdisj_Bphi_R : Disjoint B_phi R := by
    rw [hR]
    exact Finset.disjoint_insert_right.mpr ⟨fun h ↦ hx_notP (by
      have := hB_phi_sub h; rw [hB] at this; exact Finset.sdiff_subset this),
      disjoint_sdiff_self_right⟩
  have hdisj_C_R : Disjoint C R := by
    rw [hR]
    exact Finset.disjoint_insert_right.mpr ⟨fun h ↦ hx_notQ (by
      rw [hC] at h; exact Finset.sdiff_subset h), hdisj_BC.symm.mono_right Finset.sdiff_subset⟩
  let uCh : rootOutFinset U w → List V := fun u ↦ (rootFiber f u).toList.map fun q ↦ q.1.1
  let cCh : rootOutFinset U w → List V := fun u ↦
    if h : ∃ z : C, gC z = u then [(φ (Classical.choose h)).1, (Classical.choose h).1] else []
  let rCh : rootOutFinset U w → List V := fun u ↦
    (Finset.univ.filter fun r : R ↦ gR r = u).toList.map Subtype.val
  let raw : rootOutFinset U w → List V := fun u ↦ uCh u ++ cCh u ++ rCh u
  have hu_mem : ∀ {u v}, v ∈ uCh u ↔ ∃ q ∈ rootFiber f u, q.1.1 = v := fun {u v} ↦ by
    simp only [uCh, List.mem_map, Finset.mem_toList]
  have hc_mem : ∀ {u v}, v ∈ cCh u ↔ ∃ z : C, gC z = u ∧ (v = (φ z).1 ∨ v = z.1) := fun {u v} ↦ by
    dsimp [cCh]; split_ifs with h
    · refine ⟨fun hv ↦ ⟨_, Classical.choose_spec h, by simpa using hv⟩, fun ⟨z, hgz, hv⟩ ↦ ?_⟩
      rw [hgC_inj ((Classical.choose_spec h).trans hgz.symm)]; simpa using hv
    · exact ⟨by simp, fun ⟨z, hgz, _⟩ ↦ (h ⟨z, hgz⟩).elim⟩
  have hr_mem : ∀ {u v}, v ∈ rCh u ↔ ∃ r : R, gR r = u ∧ r.1 = v := fun {u v} ↦ by
    simp only [rCh, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  have hc_nil : ∀ {u}, u ∉ C_parents → cCh u = [] := fun hu ↦ by
    dsimp [cCh]; split_ifs with h
    · obtain ⟨z, rfl⟩ := h
      exact False.elim (hu (hC_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z)))
    · rfl
  have hr_nil : ∀ {u}, u ∉ U₀ → u ∉ S₁ → rCh u = [] := fun huU huS ↦
    List.eq_nil_iff_forall_not_mem.mpr fun _ hv ↦ by
      obtain ⟨r, rfl, _⟩ := hr_mem.mp hv; exact (Finset.mem_union.mp (hgR_mem r)).elim huU huS
  have hu_AY : ∀ {u v}, v ∈ uCh u → v ∈ AY := fun hv ↦ by
    obtain ⟨q, _, rfl⟩ := hu_mem.mp hv; exact Finset.mem_coe.mp q.1.2
  have hc_BC : ∀ {u v}, v ∈ cCh u → v ∈ B_phi ∨ v ∈ C := fun hv ↦ by
    obtain ⟨z, _, rfl | rfl⟩ := hc_mem.mp hv
    · exact .inl (hB_phi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z))
    · exact .inr z.2
  have hr_R : ∀ {u v}, v ∈ rCh u → v ∈ R := fun hv ↦ by
    obtain ⟨r, _, rfl⟩ := hr_mem.mp hv; exact r.2
  have hBC_notR : ∀ {u v}, v ∈ cCh u → v ∉ R := fun hv hvR ↦
    (hc_BC hv).elim (fun h ↦ Finset.disjoint_left.mp hdisj_Bphi_R h hvR)
      (fun h ↦ Finset.disjoint_left.mp hdisj_C_R h hvR)
  have hBC_notAY : ∀ {u v}, v ∈ cCh u → v ∉ AY := fun hv hvAY ↦
    (hc_BC hv).elim (fun h ↦ Finset.disjoint_left.mp hdisj_AY_B hvAY (hB_phi_sub h))
      (fun h ↦ Finset.disjoint_left.mp hdisj_AY_C hvAY h)
  have hu0_of_Z₀ : ∀ {u}, u ∈ Z₀ → uCh u = [] := fun huZ ↦ by
    rw [hZ₀] at huZ
    simp [uCh, Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp huZ).2]
  have hraw_len : ∀ u, (raw u).length ≤ 2 := fun u ↦ by
    have hu_len : (uCh u).length = (rootFiber f u).card := by simp [uCh, Finset.length_toList]
    have hr_len : (rCh u).length = (Finset.univ.filter fun r : R ↦ gR r = u).card := by
      simp [rCh, Finset.length_toList]
    by_cases huC : u ∈ C_parents
    · have huZ := hC_sub huC
      have huU : u ∉ U₀ := fun h ↦ by rw [hU₀] at h; exact (Finset.mem_sdiff.mp h).2 huC
      have huS₁ : u ∉ S₁ := fun h ↦ by
        rw [hZ₀] at huZ; rw [hS₁] at h
        exact (Finset.mem_filter.mp huZ).2
          (Finset.card_pos.mp (by have := (Finset.mem_filter.mp h).2; omega))
      have hc_len : (cCh u).length ≤ 2 := by dsimp [cCh]; split_ifs <;> simp
      simp only [raw, List.length_append, hu0_of_Z₀ huZ, hr_nil huU huS₁, List.length_nil]; omega
    · by_cases huU : u ∈ U₀
      · have huZ : u ∈ Z₀ := by rw [hU₀] at huU; exact Finset.sdiff_subset huU
        have hr2 := hgR_U₀ u huU
        simp only [raw, List.length_append, hu0_of_Z₀ huZ, hc_nil huC, List.length_nil]; omega
      · by_cases huS₁ : u ∈ S₁
        · have hu1 : (rootFiber f u).card = 1 := by
            rw [hS₁] at huS₁; exact (Finset.mem_filter.mp huS₁).2
          have hr1 := hgR_S₁ u huS₁
          simp only [raw, List.length_append, hu_len, hu1, hc_nil huC, hr_len, List.length_nil]
          omega
        · have hle := hf_load u
          simp only [raw, List.length_append, hu_len, hc_nil huC, hr_nil huU huS₁, List.length_nil]
          omega
  have hraw_nd : ∀ u, (raw u).Nodup := fun u ↦ by
    have hu_nd : (uCh u).Nodup :=
      List.Nodup.map (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) (Finset.nodup_toList _)
    have hr_nd : (rCh u).Nodup :=
      List.Nodup.map (fun _ _ h ↦ Subtype.ext h) (Finset.nodup_toList _)
    have hc_nd : (cCh u).Nodup := by
      dsimp [cCh]; split_ifs with h
      · exact List.nodup_cons.mpr ⟨List.mem_singleton.not.mpr fun heq ↦
          Finset.disjoint_left.mp hdisj_BC (φ _).2 (heq ▸ (Classical.choose h).2),
          List.nodup_singleton _⟩
      · exact List.nodup_nil
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hu_nd, hc_nd, fun _ hvU _ hvC heq ↦
      hBC_notAY (heq ▸ hvC) (hu_AY hvU)⟩, hr_nd, fun _ hvUC _ hvR heq ↦ ?_⟩
    exact (List.mem_append.mp hvUC).elim
      (fun hvU ↦ Finset.disjoint_left.mp hdisj_AY_R (hu_AY hvU) (heq ▸ hr_R hvR))
      (fun hvC ↦ hBC_notR hvC (heq ▸ hr_R hvR))
  let P₀ : Finset V := (rootOutFinset U w).image Subtype.val
  have hmem_AY_P₀ : ∀ p : P₀, ∃ h : p.1 ∈ AY, ⟨p.1, h⟩ ∈ rootOutFinset U w := fun p ↦ by
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp p.2
    have hp : p.1 ∈ AY := heq ▸ Finset.mem_coe.mp z.2
    exact ⟨hp, (Subtype.ext heq : z = ⟨p.1, hp⟩) ▸ hz⟩
  let uOfP₀ : P₀ → rootOutFinset U w := fun p ↦ ⟨⟨p.1, (hmem_AY_P₀ p).1⟩, (hmem_AY_P₀ p).2⟩
  let toP₀ : rootOutFinset U w → P₀ := fun u ↦ ⟨u.1.1, Finset.mem_image_of_mem _ u.2⟩
  have huOfP₀_inj : Function.Injective uOfP₀ := fun _ _ h ↦
    Subtype.ext (congrArg (fun u : rootOutFinset U w ↦ u.1.1) h)
  have hP₀_card : P₀.card = U.outDegree w := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, card_rootOutFinset]
  let children : P₀ → List V := fun p ↦ orderList T (raw (uOfP₀ p))
  have hw_out : ∀ p ∈ P₀, T.Adj w.1 p := fun _ hp ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact Digraph.induce_adj.mp (mem_rootOutFinset.mp hz)
  have hw_notMem : w.1 ∉ P₀ := fun hwP ↦ by
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hwP
    exact notMem_rootOutFinset_self hU.isLoopless w (Subtype.ext heq ▸ hz)
  have hchain : ∀ p : P₀, (p.1 :: children p).IsChain T.Adj := fun p ↦ by
    let u := uOfP₀ p
    change (u.1.1 :: orderList T (raw u)).IsChain T.Adj
    refine isChain_cons_orderList hT (hraw_len u) (hraw_nd u) ?_
    by_cases huC : u ∈ C_parents
    · left
      have huZ := hC_sub huC
      have huY : u.1.1 ∈ Y := by
        rw [hZ₀, hS_U] at huZ; exact (Finset.mem_filter.mp (Finset.mem_filter.mp huZ).1).2
      have huU : u ∉ U₀ := fun h ↦ by rw [hU₀] at h; exact (Finset.mem_sdiff.mp h).2 huC
      have huS₁ : u ∉ S₁ := fun h ↦ by
        rw [hZ₀] at huZ; rw [hS₁] at h
        exact (Finset.mem_filter.mp huZ).2
          (Finset.card_pos.mp (by have := (Finset.mem_filter.mp h).2; omega))
      rw [hC_img] at huC; obtain ⟨z, _, hzu⟩ := Finset.mem_image.mp huC
      have hch_eq : cCh u = [(φ z).1, z.1] := by
        have h : ∃ z', gC z' = u := ⟨z, hzu⟩
        dsimp [cCh]; split_ifs with h'
        · rw [hgC_inj ((Classical.choose_spec h').trans hzu.symm)]
        · exact (h' h).elim
      rw [show raw u = [(φ z).1, z.1] by
        simp [raw, hu0_of_Z₀ huZ, hch_eq, hr_nil huU huS₁]]
      exact List.isChain_cons_cons.mpr ⟨adj_of_mem_sdiff_rootParents hT hY huY (hA ▸ hB ▸ (φ z).2),
        List.isChain_cons_cons.mpr ⟨hφ_adj z, List.isChain_singleton z.1⟩⟩
    · right; intro v hv
      simp only [raw, hc_nil huC, List.append_nil, List.mem_append] at hv
      rcases hv with hvU | hvR
      · obtain ⟨q, hq, rfl⟩ := hu_mem.mp hvU
        exact Digraph.induce_adj.mp ((mem_rootFiber f u q).mp hq ▸ hf_adj q)
      · obtain ⟨r, hru, rfl⟩ := hr_mem.mp hvR
        have huS : u ∈ S_U := hru ▸ (Finset.mem_union.mp (hgR_mem r)).elim
          (fun h ↦ by
            rw [hU₀] at h; rw [hZ₀] at h; exact Finset.filter_subset _ _ (Finset.sdiff_subset h))
          (fun h ↦ by rw [hS₁] at h; exact Finset.filter_subset _ _ h)
        have huY : u.1.1 ∈ Y := by rw [hS_U] at huS; exact (Finset.mem_filter.mp huS).2
        have hr_memR : (r : V) ∈ insert x (B \ B_phi) := hR ▸ r.2
        rcases Finset.mem_insert.mp hr_memR with hrx | hrB
        · rw [hrx]; exact mem_rootInFinset.mp (hY huY)
        · exact adj_of_mem_sdiff_rootParents hT hY huY (hA ▸ hB ▸ Finset.sdiff_subset hrB)
  have hmem_ch : ∀ u v, v ∈ orderList T (raw u) ↔ v ∈ raw u := fun u v ↦ mem_orderList_iff T _ v
  have hraw_AY : ∀ u {v}, v ∈ AY → (v ∈ raw u ↔ v ∈ uCh u) := fun u v hvAY ↦ by
    simp only [raw, List.mem_append]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim id fun hC' ↦ (hBC_notAY hC' hvAY).elim)
      fun hR' ↦ (Finset.disjoint_left.mp hdisj_AY_R hvAY (hr_R hR')).elim,
      fun h ↦ .inl (.inl h)⟩
  have hdisj_root : ∀ p : P₀, w.1 ∉ children p := fun p hw_mem ↦ by
    rw [hmem_ch, hraw_AY _ (Finset.mem_coe.mp w.2)] at hw_mem
    obtain ⟨q, _, hq⟩ := hu_mem.mp hw_mem
    have hqw : q.1 = w := Subtype.ext hq
    exact notMem_rootInFinset_self hU.isLoopless w (by simpa [hqw] using q.2)
  have hdisj_P₀ : ∀ p : P₀, ∀ q ∈ P₀, q ∉ children p := fun p q hqP hq_mem ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hqP
    rw [hmem_ch, hraw_AY _ (Finset.mem_coe.mp z.2)] at hq_mem
    obtain ⟨r, _, hr⟩ := hu_mem.mp hq_mem
    exact Finset.disjoint_left.mp (disjoint_rootOutFinset_rootInFinset hU.isOriented w) hz
      ((Subtype.ext hr : r.1 = z) ▸ r.2)
  have hdisj_pair : ∀ p₁ p₂ : P₀, p₁ ≠ p₂ → ∀ v, v ∈ children p₁ → v ∉ children p₂ := by
    intro p₁ p₂ hp12 v hv1 hv2
    have hu12 : uOfP₀ p₁ ≠ uOfP₀ p₂ := fun h ↦ hp12 (huOfP₀_inj h)
    rw [hmem_ch] at hv1 hv2
    by_cases hvAY : v ∈ AY
    · rw [hraw_AY _ hvAY] at hv1 hv2
      obtain ⟨q₁, hq₁, rfl⟩ := hu_mem.mp hv1; obtain ⟨q₂, hq₂, hqeq⟩ := hu_mem.mp hv2
      rw [← (mem_rootFiber f (uOfP₀ p₁) q₁).mp hq₁,
        ← (mem_rootFiber f (uOfP₀ p₂) q₂).mp hq₂, Subtype.ext (Subtype.ext hqeq)] at hu12
      exact hu12 rfl
    · simp only [raw, List.mem_append] at hv1 hv2
      by_cases hvR : v ∈ R
      · have h1 : v ∈ rCh (uOfP₀ p₁) := hv1.elim (fun h ↦ h.elim (fun hu ↦ (hvAY (hu_AY hu)).elim)
          (fun hc ↦ (hBC_notR hc hvR).elim)) id
        have h2 : v ∈ rCh (uOfP₀ p₂) := hv2.elim (fun h ↦ h.elim (fun hu ↦ (hvAY (hu_AY hu)).elim)
          (fun hc ↦ (hBC_notR hc hvR).elim)) id
        obtain ⟨r₁, hr₁, hrv₁⟩ := hr_mem.mp h1; obtain ⟨r₂, hr₂, hrv₂⟩ := hr_mem.mp h2
        exact hu12 (hr₁.symm.trans (congrArg gR (Subtype.ext (hrv₁.trans hrv₂.symm)) ▸ hr₂))
      · have h1 : v ∈ cCh (uOfP₀ p₁) := hv1.elim (fun h ↦ h.elim (fun hu ↦ (hvAY (hu_AY hu)).elim)
          id) (fun hr ↦ (hvR (hr_R hr)).elim)
        have h2 : v ∈ cCh (uOfP₀ p₂) := hv2.elim (fun h ↦ h.elim (fun hu ↦ (hvAY (hu_AY hu)).elim)
          id) (fun hr ↦ (hvR (hr_R hr)).elim)
        obtain ⟨z₁, hz₁, hvz₁⟩ := hc_mem.mp h1; obtain ⟨z₂, hz₂, hvz₂⟩ := hc_mem.mp h2
        have hz12 : z₁ = z₂ := by
          rcases hvz₁ with rfl | rfl <;> rcases hvz₂ with heq | heq
          · exact hφ_inj (Subtype.ext heq)
          · exact False.elim (Finset.disjoint_left.mp hdisj_BC (φ z₁).2 (heq ▸ z₂.2))
          · exact False.elim (Finset.disjoint_left.mp hdisj_BC (φ z₂).2 (heq ▸ z₁.2))
          · exact Subtype.ext heq
        exact hu12 (hz₁.symm.trans (hz12 ▸ hz₂))
  have hcover : ∀ v : V, v = w.1 ∨ v ∈ P₀ ∨ ∃ p : P₀, v ∈ children p := fun v ↦ by
    have hcov_U : ∀ u : rootOutFinset U w, v ∈ raw u → ∃ p : P₀, v ∈ children p :=
      fun u hvu ↦ ⟨toP₀ u, (hmem_ch _ v).mpr (by
        have hsub : uOfP₀ (toP₀ u) = u := Subtype.ext (Subtype.ext rfl)
        simpa [hsub] using hvu)⟩
    by_cases hvAY : v ∈ AY
    · let vU : (AY : Set V) := ⟨v, hvAY⟩
      by_cases hvw : vU = w
      · exact .inl (congrArg Subtype.val hvw)
      · rcases mem_rootOutFinset_or_mem_rootInFinset hU hvw with hvOut | hvIn
        · exact .inr (.inl (Finset.mem_image.mpr ⟨vU, hvOut, rfl⟩))
        · exact .inr (.inr (hcov_U (f ⟨vU, hvIn⟩) ((hraw_AY _ hvAY).mpr
            (hu_mem.mpr ⟨⟨vU, hvIn⟩, (mem_rootFiber _ _ _).mpr rfl, rfl⟩))))
    · by_cases hvx : v = x
      · exact .inr (.inr (hcov_U (gR ⟨v, by rw [hR, hvx]; exact Finset.mem_insert_self _ _⟩)
          (List.mem_append.mpr (.inr (hr_mem.mpr ⟨_, rfl, rfl⟩)))))
      · rcases mem_rootOutFinset_or_mem_rootInFinset hT hvx with hvP | hvQ
        · have hvB : v ∈ B := by rw [hB]; exact Finset.mem_sdiff.mpr ⟨hvP,
            fun h ↦ hvAY (by rw [hAY]; exact Finset.mem_union_left _ h)⟩
          by_cases hvBp : v ∈ B_phi
          · rw [hB_phi] at hvBp; obtain ⟨z, _, hzv⟩ := Finset.mem_image.mp hvBp
            exact .inr (.inr (hcov_U (gC z) (List.mem_append.mpr (.inl (List.mem_append.mpr
              (.inr (hc_mem.mpr ⟨z, rfl, .inl hzv.symm⟩)))))))
          · exact .inr (.inr (hcov_U (gR ⟨v, hR ▸ Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mpr ⟨hvB, hvBp⟩)⟩)
              (List.mem_append.mpr (.inr (hr_mem.mpr ⟨_, rfl, rfl⟩)))))
        · have hvC : v ∈ C := by rw [hC]; exact Finset.mem_sdiff.mpr ⟨hvQ,
            fun h ↦ hvAY (by rw [hAY]; exact Finset.mem_union_right _ h)⟩
          exact .inr (.inr (hcov_U (gC ⟨v, hvC⟩) (List.mem_append.mpr (.inl (List.mem_append.mpr
            (.inr (hc_mem.mpr ⟨⟨v, hvC⟩, rfl, .inr rfl⟩)))))))
  obtain ⟨μ, g, _, hparts, hcard_parts⟩ :=
    clawOfBranchTails hcard w.1 P₀ hw_out children hw_notMem hchain
      (fun p ↦ nodup_orderList T (hraw_nd (uOfP₀ p))) hdisj_root hdisj_P₀ hdisj_pair hcover
  have hle3 : ∀ a ∈ μ.parts, a ≤ 3 := fun a ha ↦ by
    rw [hparts, Multiset.mem_map] at ha; obtain ⟨p, _, rfl⟩ := ha
    change 1 + (orderList T (raw (uOfP₀ p))).length ≤ 3
    rw [length_orderList]; have := hraw_len (uOfP₀ p); omega
  refine ⟨μ, g, hle3, ?_, hcard_parts.trans hP₀_card⟩
  let F₂ := (@Finset.filter (rootOutFinset U w) (fun u ↦ (rootFiber f u).card = 2)
    (Classical.decPred _) Finset.univ)
  let E₂ := (U₀.filter fun u ↦ (Finset.univ.filter fun r : R ↦ gR r = u).card = 2) ∪
    (S₁.filter fun u ↦ (Finset.univ.filter fun r : R ↦ gR r = u).card = 1)
  change μ.parts.count 3 ≤ F₂.card + C_parents.card + E₂.card
  have hcnt_eq : μ.parts.count 3 =
      (Finset.univ.filter fun p : P₀ ↦ (raw (uOfP₀ p)).length = 2).card := by
    rw [hparts, Multiset.count_map]
    have hfin : (Finset.univ : Finset P₀).filter (fun p : P₀ ↦ 3 = 1 + (children p).length) =
        Finset.univ.filter fun p : P₀ ↦ (raw (uOfP₀ p)).length = 2 := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change 3 = 1 + (orderList T (raw (uOfP₀ p))).length ↔ _; rw [length_orderList]; omega
    change (Multiset.filter (fun p : P₀ ↦ 3 = 1 + (children p).length)
      (Finset.univ : Finset P₀).val).card = _
    rw [← Finset.filter_val]; exact congrArg Finset.card hfin
  have hcnt_img : (Finset.univ.filter fun p : P₀ ↦ (raw (uOfP₀ p)).length = 2).card ≤
      (Finset.univ.filter fun u : rootOutFinset U w ↦ (raw u).length = 2).card := by
    rw [← Finset.card_image_of_injective _ huOfP₀_inj]
    exact Finset.card_le_card fun _ hu ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hsub_u : (Finset.univ.filter fun u : rootOutFinset U w ↦ (raw u).length = 2) ⊆
      F₂ ∪ C_parents ∪ E₂ := fun u hu ↦ by
    have hlen2 : (raw u).length = 2 := (Finset.mem_filter.mp hu).2
    have hu_len : (uCh u).length = (rootFiber f u).card := by simp [uCh, Finset.length_toList]
    have hr_len : (rCh u).length = (Finset.univ.filter fun r : R ↦ gR r = u).card := by
      simp [rCh, Finset.length_toList]
    by_cases huC : u ∈ C_parents
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ huC)
    · by_cases huU : u ∈ U₀
      · have huZ : u ∈ Z₀ := by rw [hU₀] at huU; exact Finset.sdiff_subset huU
        have h2 : (Finset.univ.filter fun r : R ↦ gR r = u).card = 2 := by
          simp only [raw, List.length_append, hu0_of_Z₀ huZ, hc_nil huC, hr_len,
            List.length_nil] at hlen2
          omega
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huU, h2⟩))
      · by_cases huS₁ : u ∈ S₁
        · have hu1 : (rootFiber f u).card = 1 := by
            rw [hS₁] at huS₁; exact (Finset.mem_filter.mp huS₁).2
          have h1 : (Finset.univ.filter fun r : R ↦ gR r = u).card = 1 := by
            simp only [raw, List.length_append, hu_len, hu1, hc_nil huC, hr_len,
              List.length_nil] at hlen2
            omega
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨huS₁, h1⟩))
        · have h2 : (rootFiber f u).card = 2 := by
            simp only [raw, List.length_append, hu_len, hc_nil huC, hr_nil huU huS₁,
              List.length_nil] at hlen2
            omega
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [F₂, h2]))
  have h1 := Finset.card_union_le (F₂ ∪ C_parents) E₂
  have h2 := Finset.card_union_le F₂ C_parents
  have hcard_u := Finset.card_le_card hsub_u
  omega

private lemma exists_spanning_shallow_claw_large_deficiency {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) {N : ℕ} (hcard : Fintype.card V = N + 1)
    {x : V} (hx : ∀ u : V, T.outDegree u ≤ T.outDegree x)
    (hNd : N / 5 < rootDeficiency T x) :
    ∃ μ : Nat.Partition N,
      (∀ a ∈ μ.parts, a ≤ 3) ∧
      μ.parts.count 3 ≤ N / 5 ∧
      (2 * (N + 1)) / 5 ≤ μ.parts.card ∧
      (clawDigraph μ).ContainsCopy T := by
  classical
  set d := rootDeficiency T x
  have hd1 : 1 ≤ d := by omega
  have hN5d : N + 1 ≤ 5 * d := by omega
  obtain ⟨Y, hY, hYw⟩ := exists_finset_witness_rootDeficiency T x
  let A := rootParents T x Y
  let B := rootOutFinset T x \ A
  let C := rootInFinset T x \ Y
  let AY := A ∪ Y
  have hd_eq : Y.card - A.card = d := hYw
  have hd1' : 1 ≤ Y.card - A.card := by omega
  obtain ⟨h2g, ha_bd, hbasic⟩ := witness_arc_ineq hT hx hY rfl rfl hd1'
  obtain ⟨φ, hφ_inj, hφ_adj⟩ := exists_hall_matching_compl hY rfl rfl rfl hYw (by omega)
  have hN_eq : N = 2 * A.card + B.card + d + C.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (rootParents_subset_rootOutFinset T x Y)
    have h2 := Finset.card_sdiff_add_card_eq_card hY
    have hdeg := hT.outDegree_add_inDegree x
    rw [card_rootOutFinset] at h1; rw [card_rootInFinset] at h2; rw [hcard] at hdeg
    dsimp only [A, B, C]
    have : N = 2 * (rootParents T x Y).card + (rootOutFinset T x \ rootParents T x Y).card +
        (Y.card - (rootParents T x Y).card) + (rootInFinset T x \ Y).card := by omega
    exact this.trans (by rw [hd_eq])
  obtain ⟨w, hw, hwA, hp'_lower, hpq_U, hps_U⟩ :=
    induced_subtournament_root hT hx hY rfl rfl rfl hd1' h2g ha_bd
  let U := T.induce (AY : Set V)
  have hU := hT.induce (AY : Set V)
  change ∀ z, U.outDegree z ≤ U.outDegree w at hw
  change 2 * A.card ^ 2 + 2 * A.card * (Y.card - A.card) +
    (Y.card - A.card) * ((Y.card - A.card) + 1) ≤ 2 * A.card * U.outDegree w at hp'_lower
  change U.outDegree w + U.inDegree w = 2 * A.card + (Y.card - A.card) - 1 at hpq_U
  change U.outDegree w + 1 ≤
    A.card + ((rootOutFinset U w).filter fun z ↦ z.1 ∈ Y).card at hps_U
  rw [hd_eq] at ha_bd hbasic hp'_lower hpq_U
  let S_U : Finset (rootOutFinset U w) := Finset.univ.filter fun z ↦ z.1.1 ∈ Y
  have hS_U_eq : S_U.card = ((rootOutFinset U w).filter fun z ↦ z.1 ∈ Y).card :=
    Finset.card_bij (fun z _ ↦ z.1)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨z.2, (Finset.mem_filter.mp hz).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
  rw [← hS_U_eq] at hps_U
  obtain ⟨f, hf_adj, hf_load, hf_cnt2, hf_used⟩ := exists_capacityTwo_map_at_root U w
    (forall_card_le_two_mul_rootParents_of_maxOutDegree hU hw)
  set δ' := rootDeficiency U w
  have hδ'_le : δ' ≤ U.inDegree w := by
    rw [← card_rootInFinset U w]
    simpa using rootDeficiency_le_card_sdiff_matching U w (Finset.empty_subset _)
      (fun q : (∅ : Finset (AY : Set V)) ↦ False.elim (Finset.notMem_empty q.1 q.2))
      (fun q ↦ False.elim (Finset.notMem_empty q.1 q.2))
      (fun q ↦ False.elim (Finset.notMem_empty q.1 q.2))
  obtain ⟨h_qcs, h_bcqs, h5t⟩ := pure_integer_slack_bounds hd1 ha_bd hN5d hN_eq hbasic
    hp'_lower hpq_U hps_U hδ'_le
  obtain ⟨hZ₀_ge, hS_split, hfib_sum⟩ := partition_S_U_cards w S_U f hf_load hf_used
  let Z₀ : Finset (rootOutFinset U w) := S_U.filter fun u ↦ ¬ (rootFiber f u).Nonempty
  let S₁ : Finset (rootOutFinset U w) := S_U.filter fun u ↦ (rootFiber f u).card = 1
  let S₂ : Finset (rootOutFinset U w) := S_U.filter fun u ↦ (rootFiber f u).card = 2
  change S_U.card + rootDeficiency U w ≤ Z₀.card + U.inDegree w at hZ₀_ge
  change Z₀.card + S₁.card + S₂.card = S_U.card at hS_split
  change S₁.card + 2 * S₂.card ≤ U.inDegree w at hfib_sum
  have hc_le_Z₀ : C.card ≤ Z₀.card := by omega
  let eC : C ≃ Fin C.card := (Fintype.equivFin C).trans (finCongr (Fintype.card_coe C))
  let eZ : Z₀ ≃ Fin Z₀.card := (Fintype.equivFin Z₀).trans (finCongr (Fintype.card_coe Z₀))
  let gC : C → rootOutFinset U w := fun z ↦
    (eZ.symm ⟨(eC z).1, Nat.lt_of_lt_of_le (eC z).2 hc_le_Z₀⟩).1
  have hgC_inj : Function.Injective gC := fun z₁ z₂ h ↦ eC.injective (Fin.ext (by
    have := congrArg Fin.val (eZ.symm.injective (Subtype.ext h)); simpa using this))
  let C_parents : Finset (rootOutFinset U w) := Finset.univ.image gC
  have hC_sub : C_parents ⊆ Z₀ := fun _ hu ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hu; exact (eZ.symm _).2
  have hC_card : C_parents.card = C.card := by
    simpa [C_parents] using Finset.card_image_of_injective (Finset.univ : Finset C) hgC_inj
  let U₀ : Finset (rootOutFinset U w) := Z₀ \ C_parents
  have hU₀_card : U₀.card = Z₀.card - C.card := by
    have := Finset.card_sdiff_add_card_eq_card hC_sub
    dsimp only [U₀] at this ⊢; rw [hC_card] at this; omega
  let B_phi : Finset V := Finset.univ.image fun z : C ↦ (φ z).1
  have hB_phi_sub : B_phi ⊆ B := fun _ hv ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact (φ z).2
  have hB_phi_card : B_phi.card = C.card := by
    simpa [B_phi] using Finset.card_image_of_injective (Finset.univ : Finset C)
      fun _ _ h ↦ hφ_inj (Subtype.ext h)
  let R : Finset V := insert x (B \ B_phi)
  have hx_notB : x ∉ B := fun h ↦ notMem_rootOutFinset_self hT.isLoopless x (Finset.sdiff_subset h)
  have hR_card : R.card = B.card - C.card + 1 := by
    have hdiff := Finset.card_sdiff_add_card_eq_card hB_phi_sub
    rw [Finset.card_insert_of_notMem fun h ↦ hx_notB (Finset.sdiff_subset h)]
    omega
  have hU₀S₁_disj : Disjoint U₀ S₁ := Finset.disjoint_left.mpr fun u huU huS ↦
    (Finset.mem_filter.mp (Finset.sdiff_subset huU)).2
      (Finset.card_pos.mp (by have := (Finset.mem_filter.mp huS).2; omega))
  obtain ⟨gR, hgR_mem, hgR_U₀, hgR_S₁, hgR_excess⟩ :=
    exists_capacityTwo_R_map hU₀S₁_disj (by omega : R.card ≤ 2 * U₀.card + S₁.card)
  obtain ⟨μ, g, hle3, hcnt3_le, hparts_card⟩ :=
    build_extended_claw hT hcard hY rfl rfl rfl rfl w f hf_adj hf_load φ hφ_inj hφ_adj
      rfl rfl rfl hC_sub rfl gC hgC_inj rfl rfl rfl gR hgR_mem hgR_U₀ hgR_S₁
  have ht_bound :
      μ.parts.count 3 ≤ C.card + max δ' (B.card + 1 + U.inDegree w - S_U.card) := by
    have hcnt3_le' : μ.parts.count 3 ≤
        (@Finset.filter (rootOutFinset U w) (fun u ↦ (rootFiber f u).card = 2)
          (Classical.decPred _) Finset.univ).card + C_parents.card +
        ((U₀.filter fun u ↦ (Finset.univ.filter fun r : R ↦ gR r = u).card = 2) ∪
          (S₁.filter fun u ↦ (Finset.univ.filter fun r : R ↦ gR r = u).card = 1)).card :=
      hcnt3_le
    rw [hf_cnt2, hC_card] at hcnt3_le'
    omega
  have h5t_lt : 5 * μ.parts.count 3 < N := h5t _ ht_bound
  have hparts_card' : μ.parts.card = U.outDegree w := hparts_card
  have hsum_N : N ≤ 2 * U.outDegree w + μ.parts.count 3 := by
    have hsum_le := sum_le_two_mul_card_add_count_three μ.parts hle3
    rwa [μ.parts_sum, hparts_card'] at hsum_le
  refine ⟨μ, hle3, by omega, ?_, (Digraph.containsCopy_iff).mpr ⟨g⟩⟩
  rw [hparts_card']; omega

/-! ### 4. Main Structural Theorem -/

/-- **Theorem**: Every `(N + 1)`-vertex tournament (`1 ≤ N`) contains a
spanning claw `C(μ)` whose branch lengths are all at most `3`, with at most `N / 5` branches of
length `3` and at least `2 * (N + 1) / 5` branches in total. -/
theorem exists_spanning_shallow_claw_two_fifths {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {N : ℕ} (hN : 1 ≤ N) (hcard : Fintype.card V = N + 1) :
    ∃ μ : Nat.Partition N,
      (∀ a ∈ μ.parts, a ≤ 3) ∧
      μ.parts.count 3 ≤ N / 5 ∧
      (2 * (N + 1)) / 5 ≤ μ.parts.card ∧
      (clawDigraph μ).ContainsCopy T := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx⟩ := exists_maxOutDegree T
  by_cases hNd : rootDeficiency T x ≤ N / 5
  · obtain ⟨μ, g, _, hle3, hcnt3, hcard_parts⟩ :=
      exists_spanning_shallow_claw_at_maxOutDegree hT hcard hx
    have hdeg := two_mul_outDegree_ge_of_maxOutDegree hT hcard hx
    refine ⟨μ, hle3, hcnt3.symm ▸ hNd, ?_, (Digraph.containsCopy_iff).mpr ⟨g⟩⟩
    omega
  · push Not at hNd
    exact exists_spanning_shallow_claw_large_deficiency hT hcard hx hNd

/-- Specialization of `exists_spanning_shallow_claw_two_fifths` to `Fin (N + 1)`. -/
theorem exists_spanning_shallow_claw_two_fifths_fin {N : ℕ} (hN : 1 ≤ N)
    {T : Digraph (Fin (N + 1))} (hT : T.IsTournament) :
    ∃ μ : Nat.Partition N,
      (∀ a ∈ μ.parts, a ≤ 3) ∧
      μ.parts.count 3 ≤ N / 5 ∧
      (2 * (N + 1)) / 5 ≤ μ.parts.card ∧
      (clawDigraph μ).ContainsCopy T :=
  exists_spanning_shallow_claw_two_fifths hT hN (Fintype.card_fin (N + 1))

end Papers.arxiv_2608_06073
