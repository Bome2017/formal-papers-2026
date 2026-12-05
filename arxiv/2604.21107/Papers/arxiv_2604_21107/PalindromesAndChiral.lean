module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody Baker, Moshe Cohen, Henry Dam, Rebecca
   Felber, Neal Madras, Ritvik Saha, Daisy Thackrah, "A central limit theorem for the signatures
   of 2-bridge knots", arXiv:2604.21107, https://arxiv.org/abs/2604.21107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21107.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Finite.Basic

/-!
# Palindrome Jacobsthal Counts, Chiral Quotients, and Absolute Signature Bridges

This module establishes the combinatorial enumeration of palindromic even continued fractions and
the exact and asymptotic counting bridges between `T(c)`, `T_p(c)`, the unoriented quotient
`K(c)`, and the chiral quotient `K_chiral(c)`, proved entirely under standard Lean axioms:

1. Half-word enumeration and Jacobsthal counts `|T_p(2 m)| = J(m - 1)`,
   `|T_p(2 m + 1)| = J(m)`, and `|T_p(c)| = J((c - 1) / 2)` for `c ≥ 3`, together with the
   exact and cumulative signature counts of even-crossing palindromes.
2. Chiral quotient counting and signature bridges: for even `c`, a signature-preserving bijection
   `T(c) ≃ K_chiral(c)`; for odd `c`, the decomposition `|K_chiral(c)| = 2 |K(c)|`, the exact
   signature identity, and two-sided cumulative sandwich bounds.
3. Absolute signature bridges on `K(c)`: vanishing for negative thresholds, exact Burnside sum
   identity, and two-sided cumulative sandwich bounds.
-/

public section

namespace Papers.arxiv_2604_21107

open KnotTheory.TwoBridge

/-! ### 1. Half-Word Enumeration and Palindrome Jacobsthal Counts -/

private theorem eq_nil_or_append_singleton {α : Type*} (L : List α) :
    L = [] ∨ ∃ p z, L = p ++ [z] := by
  rcases List.eq_nil_or_concat L with rfl | ⟨p, z, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p, z, List.concat_eq_append⟩

private theorem head_eq_of_eq {L₁ L₂ : List ℤ} (h : L₁ = L₂) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    L₁.head h₁ = L₂.head h₂ := by
  subst h; rfl

private theorem getLast_eq_of_eq {L₁ L₂ : List ℤ} (h : L₁ = L₂) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    L₁.getLast h₁ = L₂.getLast h₂ := by
  subst h; rfl

private theorem getLastD_eq_getLast {L : List ℤ} (h : L ≠ []) :
    L.getLastD 0 = L.getLast h := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  rfl

private theorem sign_ne_zero {z : ℤ} (hz : z ≠ 0) : Int.sign z ≠ 0 := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; decide
  · rw [Int.sign_eq_one_of_pos h]; decide

private theorem natAbs_sign_eq_one {z : ℤ} (hz : z ≠ 0) : (Int.sign z).natAbs = 1 := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; decide
  · rw [Int.sign_eq_one_of_pos h]; decide

private theorem sign_sign_eq {z : ℤ} (hz : z ≠ 0) : Int.sign (Int.sign z) = Int.sign z := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; decide
  · rw [Int.sign_eq_one_of_pos h]; decide

private theorem sign_neg_ne_self {z : ℤ} (hz : z ≠ 0) : Int.sign z ≠ Int.sign (-z) := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_one_of_pos (by omega)]; decide
  · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_neg_one_of_neg (by omega)]; decide

private theorem evenCFSameSignAdj_append {L₁ L₂ : List ℤ} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    evenCFSameSignAdj (L₁ ++ L₂) =
      evenCFSameSignAdj L₁ + evenCFSameSignAdj L₂ +
        (if Int.sign (L₁.getLast h₁) = Int.sign (L₂.head h₂) then 1 else 0) := by
  induction L₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl h₂
      | cons b u =>
        simp only [List.singleton_append, evenCFSameSignAdj_cons_cons,
          evenCFSameSignAdj_singleton, List.getLast_singleton, List.head_cons]
        by_cases h : Int.sign a = Int.sign b <;> simp [h, add_comm]
    | cons b u =>
      have hbu : b :: u ≠ [] := List.cons_ne_nil b u
      have hrec := ih hbu
      simp only [List.cons_append, evenCFSameSignAdj_cons_cons] at hrec ⊢
      rw [hrec, List.getLast_cons hbu]
      split_ifs <;> omega

private theorem evenCFCrossing_append {L₁ L₂ : List ℤ}
    (h₁ : L₁ ≠ []) (h₁0 : ∀ x ∈ L₁, x ≠ 0) (h₂ : L₂ ≠ []) (h₂0 : ∀ x ∈ L₂, x ≠ 0) :
    evenCFCrossing (L₁ ++ L₂) =
      evenCFCrossing L₁ + evenCFCrossing L₂ -
        (if Int.sign (L₁.getLast h₁) = Int.sign (L₂.head h₂) then 1 else 0) := by
  rw [evenCFCrossing_def, evenCFCrossing_def, evenCFCrossing_def,
    List.map_append, List.sum_append, evenCFSameSignAdj_append h₁ h₂]
  have hlt1 := evenCFSameSignAdj_lt_sum_two_natAbs h₁ h₁0
  have hlt2 := evenCFSameSignAdj_lt_sum_two_natAbs h₂ h₂0
  split_ifs <;> omega

private theorem drop_reverse_of_length_eq_add {α : Type*} {w : List α} {g : ℕ}
    (hw : w.length = g + g) :
    w.reverse.drop g = (w.take g).reverse := by
  have hsplit : w = w.take g ++ w.drop g := (List.take_append_drop g w).symm
  have hlen : (w.drop g).reverse.length = g := by simp [List.length_drop, hw]
  conv_lhs => rw [hsplit]
  rw [List.reverse_append, List.drop_append]
  simp [hlen]

private def IsHalfWord (L : List ℤ) : Prop :=
  L ≠ [] ∧ (∀ x ∈ L, x ≠ 0) ∧ ∃ h : L ≠ [], 0 < L.head h

private def evenPalList (L : List ℤ) : List ℤ :=
  L ++ (L.map (- ·)).reverse

private def oddPalList (L : List ℤ) : List ℤ :=
  L ++ L.reverse

private theorem evenPalList_injective : Function.Injective evenPalList := by
  intro L₁ L₂ h
  have hlen : L₁.length = L₂.length := by
    have := congrArg List.length h
    simp only [evenPalList, List.length_append, List.length_reverse, List.length_map] at this
    omega
  simpa [evenPalList, hlen] using congrArg (List.take L₁.length) h

private theorem oddPalList_injective : Function.Injective oddPalList := by
  intro L₁ L₂ h
  have hlen : L₁.length = L₂.length := by
    have := congrArg List.length h
    simp only [oddPalList, List.length_append, List.length_reverse] at this
    omega
  simpa [oddPalList, hlen] using congrArg (List.take L₁.length) h

private theorem isPosHeadEvenCF_evenPalList {L : List ℤ} (hL : IsHalfWord L) :
    IsPosHeadEvenCF (evenPalList L) := by
  rcases hL with ⟨hne, hnz, _, hhead⟩
  rw [isPosHeadEvenCF_def, isNonzeroEvenCF_iff]
  have hne' : evenPalList L ≠ [] := by simp [evenPalList, hne]
  refine ⟨⟨⟨L.length, by simp [evenPalList]⟩, hne', ?_⟩, hne', ?_⟩
  · intro x hx
    simp only [evenPalList, List.mem_append, List.mem_reverse, List.mem_map] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact hnz x hx
    · exact neg_ne_zero.mpr (hnz y hy)
  · simpa only [evenPalList, List.head_append_of_ne_nil hne] using hhead

private theorem evenCFCrossing_evenPalList {L : List ℤ} (hL : IsHalfWord L) :
    evenCFCrossing (evenPalList L) = 2 * evenCFCrossing L := by
  rcases hL with ⟨hne, hnz, _, _⟩
  have hne2 : (L.map (- ·)).reverse ≠ [] := by simp [hne]
  have hnz2 : ∀ x ∈ (L.map (- ·)).reverse, x ≠ 0 := by
    intro x hx
    simp only [List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact neg_ne_zero.mpr (hnz y hy)
  have hhead2 : (L.map (- ·)).reverse.head hne2 = -(L.getLast hne) := by
    rw [List.head_reverse, List.getLast_map]
  have hsign : Int.sign (L.getLast hne) ≠ Int.sign ((L.map (- ·)).reverse.head hne2) := by
    rw [hhead2]
    exact sign_neg_ne_self (hnz _ (List.getLast_mem hne))
  rw [evenPalList, evenCFCrossing_append hne hnz hne2 hnz2,
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' hsign),
    evenCFCrossing_reverse, evenCFCrossing_map_neg]
  omega

private theorem evenCFRev_evenPalList {L : List ℤ} (hL : IsHalfWord L) :
    evenCFRev (evenPalList L) = evenPalList L := by
  rcases hL with ⟨hne, _, _, hhead⟩
  have hne2 : (L.map (- ·)).reverse ≠ [] := by simp [hne]
  have hne' : evenPalList L ≠ [] := by simp [evenPalList, hne]
  have hlast : (evenPalList L).getLast hne' = -(L.head hne) := by
    simp only [evenPalList, List.getLast_append_of_ne_nil _ hne2, List.getLast_reverse,
      List.head_map]
  rw [evenCFRev_def, getLastD_eq_getLast hne', hlast,
    ite_eq_right_iff.mpr (fun h' ↦ by omega)]
  simp [evenPalList, List.map_reverse, List.map_map]

private theorem isPosHeadEvenCF_oddPalList {L : List ℤ} (hL : IsHalfWord L) :
    IsPosHeadEvenCF (oddPalList L) := by
  rcases hL with ⟨hne, hnz, _, hhead⟩
  rw [isPosHeadEvenCF_def, isNonzeroEvenCF_iff]
  have hne' : oddPalList L ≠ [] := by simp [oddPalList, hne]
  refine ⟨⟨⟨L.length, by simp [oddPalList]⟩, hne', ?_⟩, hne', ?_⟩
  · intro x hx
    simp only [oddPalList, List.mem_append, List.mem_reverse] at hx
    rcases hx with hx | hx <;> exact hnz x hx
  · simpa only [oddPalList, List.head_append_of_ne_nil hne] using hhead

private theorem evenCFCrossing_oddPalList {L : List ℤ} (hL : IsHalfWord L) :
    evenCFCrossing (oddPalList L) = 2 * evenCFCrossing L - 1 := by
  rcases hL with ⟨hne, hnz, _, _⟩
  have hne2 : L.reverse ≠ [] := by simp [hne]
  have hnz2 : ∀ x ∈ L.reverse, x ≠ 0 := fun x hx ↦ hnz x (List.mem_reverse.mp hx)
  have hhead2 : L.reverse.head hne2 = L.getLast hne := List.head_reverse hne2
  rw [oddPalList, evenCFCrossing_append hne hnz hne2 hnz2, hhead2,
    ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), evenCFCrossing_reverse]
  omega

private theorem evenCFRev_oddPalList {L : List ℤ} (hL : IsHalfWord L) :
    evenCFRev (oddPalList L) = oddPalList L := by
  rcases hL with ⟨hne, _, _, hhead⟩
  have hne2 : L.reverse ≠ [] := by simp [hne]
  have hne' : oddPalList L ≠ [] := by simp [oddPalList, hne]
  have hlast : (oddPalList L).getLast hne' = L.head hne := by
    simp only [oddPalList, List.getLast_append_of_ne_nil _ hne2, List.getLast_reverse]
  rw [evenCFRev_def, getLastD_eq_getLast hne', hlast,
    ite_eq_left_iff.mpr (fun h' ↦ absurd hhead h')]
  simp [oddPalList]

private theorem finite_halfWordSet_set (m : ℕ) :
    { L : List ℤ | IsHalfWord L ∧ evenCFCrossing L = m }.Finite := by
  have hfin : (Subtype.val ''
      { b : PosHeadEvenCF | evenCFCrossing b.val = 2 * m }).Finite :=
    (finite_twoBridgeSet_set (2 * m)).image Subtype.val
  refine Set.Finite.of_finite_image (f := evenPalList) ?_ evenPalList_injective.injOn
  refine hfin.subset ?_
  rintro _ ⟨L, ⟨hL, hcross⟩, rfl⟩
  refine ⟨⟨evenPalList L, isPosHeadEvenCF_evenPalList hL⟩, ?_, rfl⟩
  change evenCFCrossing (evenPalList L) = 2 * m
  rw [evenCFCrossing_evenPalList hL, hcross]

private noncomputable def halfWordSet (m : ℕ) : Finset (List ℤ) :=
  (finite_halfWordSet_set m).toFinset

private theorem mem_halfWordSet_iff {m : ℕ} {L : List ℤ} :
    L ∈ halfWordSet m ↔ IsHalfWord L ∧ evenCFCrossing L = m := by
  simp [halfWordSet]

private theorem halfWordSet_one : halfWordSet 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro L hL
  rcases mem_halfWordSet_iff.mp hL with ⟨⟨hne, hnz, _, _⟩, hcross⟩
  have hlen := length_add_one_le_evenCFCrossing hne hnz
  have hpos : 1 ≤ L.length := List.length_pos_of_ne_nil hne
  omega

private theorem halfWordSet_two : halfWordSet 2 = {[1]} := by
  ext L
  simp only [mem_halfWordSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hne, hnz, _, hhead⟩, hcross⟩
    have hlen := length_add_one_le_evenCFCrossing hne hnz
    cases L with
    | nil => exact absurd rfl hne
    | cons a t =>
      cases t with
      | nil =>
        rw [evenCFCrossing_singleton] at hcross
        simp only [List.head_cons] at hhead
        have ha : a = 1 := by omega
        rw [ha]
      | cons b u =>
        simp only [List.length_cons] at hlen
        omega
  · rintro rfl
    refine ⟨⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [evenCFCrossing_singleton]
    rfl

private theorem add_sign_ne_zero {z : ℤ} (hz : z ≠ 0) : z + Int.sign z ≠ 0 := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

private theorem sign_add_sign {z : ℤ} (hz : z ≠ 0) : Int.sign (z + Int.sign z) = Int.sign z := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos (by omega)]

private theorem natAbs_add_sign {z : ℤ} (hz : z ≠ 0) :
    (z + Int.sign z).natAbs = z.natAbs + 1 := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

private theorem add_sign_inj {z₁ z₂ : ℤ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0)
    (heq : z₁ + Int.sign z₁ = z₂ + Int.sign z₂) : z₁ = z₂ := by
  rcases lt_or_gt_of_ne h₁ with h1 | h1 <;> rcases lt_or_gt_of_ne h₂ with h2 | h2
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2] at heq; omega
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_one_of_pos h2] at heq; omega
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_neg_one_of_neg h2] at heq; omega
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2] at heq; omega

private theorem sub_sign_ne_zero {z : ℤ} (hz : 2 ≤ z.natAbs) : z - Int.sign z ≠ 0 := by
  rcases lt_or_gt_of_ne (show z ≠ 0 by omega) with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

private theorem sign_sub_sign {z : ℤ} (hz : 2 ≤ z.natAbs) :
    Int.sign (z - Int.sign z) = Int.sign z := by
  rcases lt_or_gt_of_ne (show z ≠ 0 by omega) with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos (by omega)]

private theorem natAbs_sub_sign {z : ℤ} (hz : 2 ≤ z.natAbs) :
    (z - Int.sign z).natAbs = z.natAbs - 1 := by
  rcases lt_or_gt_of_ne (show z ≠ 0 by omega) with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

private def extendSame (L : List ℤ) : List ℤ :=
  L ++ [Int.sign (L.getLastD 0)]

private def extendOpp (L : List ℤ) : List ℤ :=
  L ++ [-Int.sign (L.getLastD 0)]

private def extendInc (L : List ℤ) : List ℤ :=
  match L.reverse with
  | [] => []
  | z :: r => r.reverse ++ [z + Int.sign z]

private theorem extendInc_append_singleton (p : List ℤ) (z : ℤ) :
    extendInc (p ++ [z]) = p ++ [z + Int.sign z] := by
  simp [extendInc]

private theorem extendSame_injective : Function.Injective extendSame := by
  intro L₁ L₂ h
  simpa [extendSame] using congrArg List.dropLast h

private theorem extendOpp_injective : Function.Injective extendOpp := by
  intro L₁ L₂ h
  simpa [extendOpp] using congrArg List.dropLast h

private theorem extendInc_injOn (m : ℕ) :
    Set.InjOn extendInc (halfWordSet m : Set (List ℤ)) := by
  intro L₁ h₁ L₂ h₂ heq
  rcases mem_halfWordSet_iff.mp h₁ with ⟨⟨hne₁, hnz₁, _, _⟩, _⟩
  rcases mem_halfWordSet_iff.mp h₂ with ⟨⟨hne₂, hnz₂, _, _⟩, _⟩
  rcases eq_nil_or_append_singleton L₁ with rfl | ⟨p₁, z₁, rfl⟩
  · exact absurd rfl hne₁
  rcases eq_nil_or_append_singleton L₂ with rfl | ⟨p₂, z₂, rfl⟩
  · exact absurd rfl hne₂
  rw [extendInc_append_singleton, extendInc_append_singleton] at heq
  rcases List.append_inj' heq rfl with ⟨hp, hz⟩
  have hz_eq := add_sign_inj (hnz₁ z₁ (by simp)) (hnz₂ z₂ (by simp)) (List.singleton_injective hz)
  rw [hp, hz_eq]

private theorem extendSame_mem_halfWordSet {m : ℕ} {L : List ℤ}
    (hL : L ∈ halfWordSet m) : extendSame L ∈ halfWordSet (m + 1) := by
  rcases mem_halfWordSet_iff.mp hL with ⟨⟨hne, hnz, _, hhead⟩, hcross⟩
  have hlast_ne : L.getLast hne ≠ 0 := hnz _ (List.getLast_mem hne)
  have hs_ne : Int.sign (L.getLast hne) ≠ 0 := sign_ne_zero hlast_ne
  rw [mem_halfWordSet_iff, extendSame, getLastD_eq_getLast hne]
  refine ⟨⟨by simp, ?_, by simp, by simpa [List.head_append_of_ne_nil hne] using hhead⟩, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hnz x hx
    · exact hs_ne
  · rw [evenCFCrossing_append_singleton hne hnz hs_ne, natAbs_sign_eq_one hlast_ne,
      sign_sign_eq hlast_ne, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), hcross]
    omega

private theorem extendOpp_mem_halfWordSet {m : ℕ} {L : List ℤ}
    (hL : L ∈ halfWordSet m) : extendOpp L ∈ halfWordSet (m + 2) := by
  rcases mem_halfWordSet_iff.mp hL with ⟨⟨hne, hnz, _, hhead⟩, hcross⟩
  have hlast_ne : L.getLast hne ≠ 0 := hnz _ (List.getLast_mem hne)
  have hs_ne : -Int.sign (L.getLast hne) ≠ 0 := neg_ne_zero.mpr (sign_ne_zero hlast_ne)
  have hs_sign : Int.sign (L.getLast hne) ≠ Int.sign (-Int.sign (L.getLast hne)) := by
    rw [Int.sign_neg, sign_sign_eq hlast_ne]
    exact fun h ↦ sign_ne_zero hlast_ne (by omega)
  rw [mem_halfWordSet_iff, extendOpp, getLastD_eq_getLast hne]
  refine ⟨⟨by simp, ?_, by simp, by simpa [List.head_append_of_ne_nil hne] using hhead⟩, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hnz x hx
    · exact hs_ne
  · rw [evenCFCrossing_append_singleton hne hnz hs_ne, Int.natAbs_neg,
      natAbs_sign_eq_one hlast_ne, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hs_sign), hcross]
    omega

private theorem extendInc_mem_halfWordSet {m : ℕ} {L : List ℤ}
    (hL : L ∈ halfWordSet m) : extendInc L ∈ halfWordSet (m + 2) := by
  rcases mem_halfWordSet_iff.mp hL with ⟨⟨hne, hnz, _, hhead⟩, hcross⟩
  rcases eq_nil_or_append_singleton L with rfl | ⟨p, z, rfl⟩
  · exact absurd rfl hne
  have hz : z ≠ 0 := hnz z (by simp)
  have hz' : z + Int.sign z ≠ 0 := add_sign_ne_zero hz
  rw [mem_halfWordSet_iff, extendInc_append_singleton]
  refine ⟨⟨by simp, ?_, by simp, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hnz x (by simp [hx])
    · exact hz'
  · cases p with
    | nil =>
      simp only [List.nil_append, List.head_cons] at hhead ⊢
      rw [Int.sign_eq_one_of_pos hhead]
      omega
    | cons a t =>
      simpa only [List.cons_append, List.head_cons] using hhead
  · cases p with
    | nil =>
      simp only [List.nil_append] at hcross ⊢
      rw [evenCFCrossing_singleton] at hcross ⊢
      rw [natAbs_add_sign hz]
      omega
    | cons a t =>
      have hpne : a :: t ≠ [] := List.cons_ne_nil a t
      have hpnz : ∀ x ∈ a :: t, x ≠ 0 := fun x hx ↦ hnz x (List.mem_append_left [z] hx)
      rw [evenCFCrossing_append_singleton hpne hpnz hz] at hcross
      rw [evenCFCrossing_append_singleton hpne hpnz hz', natAbs_add_sign hz, sign_add_sign hz]
      have hpos := length_add_one_le_evenCFCrossing hpne hpnz
      split_ifs at hcross ⊢ <;> omega

private theorem card_halfWordSet_rec {m : ℕ} (hm : 3 ≤ m) :
    (halfWordSet m).card =
      (halfWordSet (m - 1)).card + 2 * (halfWordSet (m - 2)).card := by
  set S₁ : Finset (List ℤ) := (halfWordSet (m - 1)).image extendSame
  set S₂ : Finset (List ℤ) := (halfWordSet (m - 2)).image extendInc
  set S₃ : Finset (List ℤ) := (halfWordSet (m - 2)).image extendOpp
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    rcases Finset.mem_image.mp hL1 with ⟨L₁, hL₁, rfl⟩
    rcases Finset.mem_image.mp hL2 with ⟨L₂, hL₂, heq⟩
    rcases mem_halfWordSet_iff.mp hL₁ with ⟨⟨hne₁, hnz₁, _, _⟩, _⟩
    rcases mem_halfWordSet_iff.mp hL₂ with ⟨⟨hne₂, hnz₂, _, _⟩, _⟩
    rcases eq_nil_or_append_singleton L₂ with rfl | ⟨p₂, z₂, rfl⟩
    · exact absurd rfl hne₂
    rw [extendInc_append_singleton, extendSame, getLastD_eq_getLast hne₁] at heq
    have hz_eq := List.singleton_injective (List.append_inj_right' heq rfl)
    have h1 := natAbs_sign_eq_one (hnz₁ _ (List.getLast_mem hne₁))
    have hz2 : z₂ ≠ 0 := hnz₂ z₂ (by simp)
    have h2 : 2 ≤ (z₂ + Int.sign z₂).natAbs := by
      rw [natAbs_add_sign hz2]; have := Int.natAbs_pos.mpr hz2; omega
    rw [hz_eq] at h2
    omega
  have hdisj13 : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]
    intro L hL1 hL3
    rcases Finset.mem_image.mp hL1 with ⟨L₁, hL₁, rfl⟩
    rcases Finset.mem_image.mp hL3 with ⟨L₃, hL₃, heq⟩
    rcases mem_halfWordSet_iff.mp hL₁ with ⟨⟨hne₁, hnz₁, _, _⟩, _⟩
    rcases mem_halfWordSet_iff.mp hL₃ with ⟨⟨hne₃, _, _, _⟩, _⟩
    rw [extendSame, extendOpp, getLastD_eq_getLast hne₁, getLastD_eq_getLast hne₃] at heq
    rcases List.append_inj' heq rfl with ⟨rfl, hz⟩
    have hz_eq := List.singleton_injective hz
    exact sign_ne_zero (hnz₁ _ (List.getLast_mem hne₁)) (by omega)
  have hdisj23 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro L hL2 hL3
    rcases Finset.mem_image.mp hL2 with ⟨L₂, hL₂, rfl⟩
    rcases Finset.mem_image.mp hL3 with ⟨L₃, hL₃, heq⟩
    rcases mem_halfWordSet_iff.mp hL₂ with ⟨⟨hne₂, hnz₂, _, _⟩, _⟩
    rcases mem_halfWordSet_iff.mp hL₃ with ⟨⟨hne₃, hnz₃, _, _⟩, _⟩
    rcases eq_nil_or_append_singleton L₂ with rfl | ⟨p₂, z₂, rfl⟩
    · exact absurd rfl hne₂
    rw [extendInc_append_singleton, extendOpp, getLastD_eq_getLast hne₃] at heq
    have hz_eq := List.singleton_injective (List.append_inj_right' heq rfl)
    have h1 : (-Int.sign (L₃.getLast hne₃)).natAbs = 1 := by
      rw [Int.natAbs_neg]; exact natAbs_sign_eq_one (hnz₃ _ (List.getLast_mem hne₃))
    have hz2 : z₂ ≠ 0 := hnz₂ z₂ (by simp)
    have h2 : 2 ≤ (z₂ + Int.sign z₂).natAbs := by
      rw [natAbs_add_sign hz2]; have := Int.natAbs_pos.mpr hz2; omega
    rw [← hz_eq] at h2
    omega
  have hunion : halfWordSet m = S₁ ∪ (S₂ ∪ S₃) := by
    ext L
    simp only [Finset.mem_union]
    constructor
    · intro hL
      rcases mem_halfWordSet_iff.mp hL with ⟨⟨hne, hnz, _, hhead⟩, hcross⟩
      rcases eq_nil_or_append_singleton L with rfl | ⟨p, z, rfl⟩
      · exact absurd rfl hne
      have hz : z ≠ 0 := hnz z (by simp)
      by_cases hge2 : 2 ≤ z.natAbs
      · right; left
        refine Finset.mem_image.mpr ⟨p ++ [z - Int.sign z], ?_, ?_⟩
        · rw [mem_halfWordSet_iff]
          have hz' : z - Int.sign z ≠ 0 := sub_sign_ne_zero hge2
          refine ⟨⟨by simp, ?_, by simp, ?_⟩, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hnz x (by simp [hx])
            · exact hz'
          · cases p with
            | nil =>
              simp only [List.nil_append, List.head_cons] at hhead ⊢
              rw [Int.sign_eq_one_of_pos hhead]
              omega
            | cons a t =>
              simpa only [List.cons_append, List.head_cons] using hhead
          · cases p with
            | nil =>
              simp only [List.nil_append] at hcross ⊢
              rw [evenCFCrossing_singleton] at hcross ⊢
              rw [natAbs_sub_sign hge2]
              omega
            | cons a t =>
              have hpne : a :: t ≠ [] := List.cons_ne_nil a t
              have hpnz : ∀ x ∈ a :: t, x ≠ 0 := fun x hx ↦ hnz x (List.mem_append_left [z] hx)
              rw [evenCFCrossing_append_singleton hpne hpnz hz] at hcross
              rw [evenCFCrossing_append_singleton hpne hpnz hz', natAbs_sub_sign hge2,
                sign_sub_sign hge2]
              split_ifs at hcross ⊢ <;> omega
        · rw [extendInc_append_singleton, sign_sub_sign hge2]
          simp
      · have hzabs : z.natAbs = 1 := by have := Int.natAbs_pos.mpr hz; omega
        cases p with
        | nil =>
          simp only [List.nil_append, evenCFCrossing_singleton] at hcross
          omega
        | cons a t =>
          have hpne : a :: t ≠ [] := List.cons_ne_nil a t
          have hpnz : ∀ x ∈ a :: t, x ≠ 0 := fun x hx ↦ hnz x (List.mem_append_left [z] hx)
          have hphead : 0 < (a :: t).head hpne := by
            simpa only [List.cons_append, List.head_cons] using hhead
          have hlast_ne : (a :: t).getLast hpne ≠ 0 := hpnz _ (List.getLast_mem hpne)
          rw [evenCFCrossing_append_singleton hpne hpnz hz, hzabs] at hcross
          by_cases hsame : Int.sign ((a :: t).getLast hpne) = Int.sign z
          · left
            refine Finset.mem_image.mpr ⟨a :: t, ?_, ?_⟩
            · rw [mem_halfWordSet_iff]
              refine ⟨⟨hpne, hpnz, hpne, hphead⟩, ?_⟩
              rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hsame h')] at hcross
              omega
            · rw [extendSame, getLastD_eq_getLast hpne, hsame]
              congr 2
              rcases lt_or_gt_of_ne hz with h | h
              · rw [Int.sign_eq_neg_one_of_neg h]; omega
              · rw [Int.sign_eq_one_of_pos h]; omega
          · right; right
            refine Finset.mem_image.mpr ⟨a :: t, ?_, ?_⟩
            · rw [mem_halfWordSet_iff]
              refine ⟨⟨hpne, hpnz, hpne, hphead⟩, ?_⟩
              rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hsame)] at hcross
              omega
            · rw [extendOpp, getLastD_eq_getLast hpne]
              congr 2
              rcases lt_or_gt_of_ne hlast_ne with hy | hy <;>
                rcases lt_or_gt_of_ne hz with h | h
              · exact absurd (by rw [Int.sign_eq_neg_one_of_neg hy,
                  Int.sign_eq_neg_one_of_neg h]) hsame
              · rw [Int.sign_eq_neg_one_of_neg hy]; omega
              · rw [Int.sign_eq_one_of_pos hy]; omega
              · exact absurd (by rw [Int.sign_eq_one_of_pos hy,
                  Int.sign_eq_one_of_pos h]) hsame
    · rintro (h | h | h)
      · rcases Finset.mem_image.mp h with ⟨L', hL', rfl⟩
        have hmem := extendSame_mem_halfWordSet hL'
        rwa [show m - 1 + 1 = m by omega] at hmem
      · rcases Finset.mem_image.mp h with ⟨L', hL', rfl⟩
        have hmem := extendInc_mem_halfWordSet hL'
        rwa [show m - 2 + 2 = m by omega] at hmem
      · rcases Finset.mem_image.mp h with ⟨L', hL', rfl⟩
        have hmem := extendOpp_mem_halfWordSet hL'
        rwa [show m - 2 + 2 = m by omega] at hmem
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
    Finset.card_union_of_disjoint hdisj23,
    Finset.card_image_of_injective _ extendSame_injective,
    Finset.card_image_of_injOn (extendInc_injOn (m - 2)),
    Finset.card_image_of_injective _ extendOpp_injective]
  omega

private theorem card_halfWordSet_succ (n : ℕ) :
    (halfWordSet (n + 1)).card = jacobsthal n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [halfWordSet_one, Finset.card_empty, jacobsthal_zero]
  | one => rw [halfWordSet_two, Finset.card_singleton, jacobsthal_one]
  | more n ih0 ih1 =>
    rw [card_halfWordSet_rec (by omega), show n + 2 + 1 - 1 = n + 2 by omega,
      show n + 2 + 1 - 2 = n + 1 by omega, ih1, ih0, jacobsthal_add_two]

private theorem take_half_isHalfWord (b : PosHeadEvenCF) {g : ℕ} (hg : b.val.length = g + g) :
    IsHalfWord (b.val.take g) := by
  have hg_pos : 0 < g := by have := List.length_pos_of_ne_nil b.property.ne_nil; omega
  have hL_ne : b.val.take g ≠ [] := by
    intro h0
    have hlen : (b.val.take g).length = g := by simp [List.length_take, hg]
    rw [h0] at hlen
    simp at hlen
    omega
  have hL_nz : ∀ x ∈ b.val.take g, x ≠ 0 :=
    fun x hx ↦ b.property.mem_ne_zero (List.mem_of_mem_take hx)
  have hL_head : 0 < (b.val.take g).head hL_ne := by
    have htake : b.val.take g ++ b.val.drop g = b.val := List.take_append_drop g b.val
    have hhead_eq : (b.val.take g).head hL_ne = b.val.head b.property.ne_nil := by
      calc
        (b.val.take g).head hL_ne =
            (b.val.take g ++ b.val.drop g).head (List.append_ne_nil_of_left_ne_nil hL_ne _) :=
          (List.head_append_of_ne_nil hL_ne).symm
        _ = b.val.head b.property.ne_nil := head_eq_of_eq htake _ _
    rw [hhead_eq]
    exact b.property.head_pos
  exact ⟨hL_ne, hL_nz, hL_ne, hL_head⟩

private theorem card_twoBridgePalindromes_even_eq_halfWordSet (m : ℕ) :
    (twoBridgePalindromes (2 * m)).card = (halfWordSet m).card := by
  symm
  refine Finset.card_bij (fun L hL ↦ ⟨evenPalList L,
      isPosHeadEvenCF_evenPalList (mem_halfWordSet_iff.mp hL).1⟩) ?_ ?_ ?_
  · intro L hL
    rcases mem_halfWordSet_iff.mp hL with ⟨hHW, hcross⟩
    rw [mem_twoBridgePalindromes_iff]
    refine ⟨by rw [evenCFCrossing_evenPalList hHW, hcross], ?_⟩
    apply Subtype.ext
    rw [revInv_val]
    exact evenCFRev_evenPalList hHW
  · intro L₁ _ L₂ _ heq
    exact evenPalList_injective (congrArg Subtype.val heq)
  · intro b hb
    rcases mem_twoBridgePalindromes_iff.mp hb with ⟨hcross, hpal⟩
    rcases b.property.even_length with ⟨g, hg⟩
    have hHW : IsHalfWord (b.val.take g) := take_half_isHalfWord b hg
    have hneg_last : b.val.getLast b.property.ne_nil < 0 :=
      (even_evenCFCrossing_iff_getLast_neg b.property).mp ⟨m, by omega⟩
    have hrev_eq : (b.val.map (- ·)).reverse = b.val := by
      have h := congrArg Subtype.val hpal
      rw [revInv_val, evenCFRev_def, getLastD_eq_getLast b.property.ne_nil,
        ite_eq_right_iff.mpr (fun h' ↦ by omega)] at h
      exact h
    have hb_eq : b.val = evenPalList (b.val.take g) := by
      have hlen_map : (b.val.map (- ·)).length = g + g := by simp [hg]
      have hdrop : b.val.drop g = ((b.val.take g).map (- ·)).reverse := by
        conv_lhs => rw [← hrev_eq]
        rw [drop_reverse_of_length_eq_add hlen_map, ← List.map_take]
      calc
        b.val = b.val.take g ++ b.val.drop g := (List.take_append_drop g b.val).symm
        _ = evenPalList (b.val.take g) := by rw [hdrop]; rfl
    have hL_cross : evenCFCrossing (b.val.take g) = m := by
      have h2 := evenCFCrossing_evenPalList hHW
      rw [← hb_eq, hcross] at h2
      omega
    exact ⟨b.val.take g, mem_halfWordSet_iff.mpr ⟨hHW, hL_cross⟩, Subtype.ext hb_eq.symm⟩

private theorem card_twoBridgePalindromes_odd_eq_halfWordSet (m : ℕ) :
    (twoBridgePalindromes (2 * m + 1)).card = (halfWordSet (m + 1)).card := by
  symm
  refine Finset.card_bij (fun L hL ↦ ⟨oddPalList L,
      isPosHeadEvenCF_oddPalList (mem_halfWordSet_iff.mp hL).1⟩) ?_ ?_ ?_
  · intro L hL
    rcases mem_halfWordSet_iff.mp hL with ⟨hHW, hcross⟩
    rw [mem_twoBridgePalindromes_iff]
    refine ⟨by rw [evenCFCrossing_oddPalList hHW, hcross]; omega, ?_⟩
    apply Subtype.ext
    rw [revInv_val]
    exact evenCFRev_oddPalList hHW
  · intro L₁ _ L₂ _ heq
    exact oddPalList_injective (congrArg Subtype.val heq)
  · intro b hb
    rcases mem_twoBridgePalindromes_iff.mp hb with ⟨hcross, hpal⟩
    rcases b.property.even_length with ⟨g, hg⟩
    have hHW : IsHalfWord (b.val.take g) := take_half_isHalfWord b hg
    have hpos_last : 0 < b.val.getLast b.property.ne_nil :=
      (odd_evenCFCrossing_iff_getLast_pos b.property).mp ⟨m, by omega⟩
    have hrev_eq : b.val.reverse = b.val := by
      have h := congrArg Subtype.val hpal
      rw [revInv_val, evenCFRev_def, getLastD_eq_getLast b.property.ne_nil,
        ite_eq_left_iff.mpr (fun h' ↦ absurd hpos_last h')] at h
      exact h
    have hb_eq : b.val = oddPalList (b.val.take g) := by
      have hdrop : b.val.drop g = (b.val.take g).reverse := by
        conv_lhs => rw [← hrev_eq]
        exact drop_reverse_of_length_eq_add hg
      calc
        b.val = b.val.take g ++ b.val.drop g := (List.take_append_drop g b.val).symm
        _ = oddPalList (b.val.take g) := by rw [hdrop]; rfl
    have hL_cross : evenCFCrossing (b.val.take g) = m + 1 := by
      have h2 := evenCFCrossing_oddPalList hHW
      have hge := length_add_one_le_evenCFCrossing hHW.1 hHW.2.1
      rw [← hb_eq, hcross] at h2
      omega
    exact ⟨b.val.take g, mem_halfWordSet_iff.mpr ⟨hHW, hL_cross⟩, Subtype.ext hb_eq.symm⟩

/-- For even crossing number `2 m` (`m ≥ 1`), the number of palindromic 2-bridge words equals the
Jacobsthal number `J(m - 1)`. -/
theorem card_twoBridgePalindromes_even {m : ℕ} (hm : 1 ≤ m) :
    (twoBridgePalindromes (2 * m)).card = jacobsthal (m - 1) := by
  rw [card_twoBridgePalindromes_even_eq_halfWordSet]
  have h := card_halfWordSet_succ (m - 1)
  rwa [show m - 1 + 1 = m by omega] at h

/-- For odd crossing number `2 m + 1`, the number of palindromic 2-bridge words equals the
Jacobsthal number `J(m)`. -/
theorem card_twoBridgePalindromes_odd (m : ℕ) :
    (twoBridgePalindromes (2 * m + 1)).card = jacobsthal m := by
  rw [card_twoBridgePalindromes_odd_eq_halfWordSet, card_halfWordSet_succ]

/-- Unified Jacobsthal formula `|T_p(c)| = J((c - 1) / 2)` for all crossing numbers `c ≥ 3`. -/
theorem card_twoBridgePalindromes_eq_jacobsthal {c : ℕ} (hc : 3 ≤ c) :
    (twoBridgePalindromes c).card = jacobsthal ((c - 1) / 2) := by
  rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, card_twoBridgePalindromes_even (by omega),
      show (2 * m - 1) / 2 = m - 1 by omega]
  · rw [card_twoBridgePalindromes_odd, show (2 * m + 1 - 1) / 2 = m by omega]

/-- For even crossing number `c`, all palindromes have signature `0`, so `palSigCount c σ` equals
`|T_p(c)|` at `σ = 0` and `0` otherwise. -/
theorem palSigCount_of_even {c : ℕ} (hc : Even c) (σ : ℤ) :
    palSigCount c σ = if σ = 0 then (twoBridgePalindromes c).card else 0 := by
  rw [palSigCount_def]
  split_ifs with hσ
  · subst hσ
    congr 1
    rw [Finset.filter_true_of_mem]
    intro b hb
    rcases mem_twoBridgePalindromes_iff.mp hb with ⟨hcross, hpal⟩
    exact knotSig_eq_zero_of_pal_of_even (hcross.symm ▸ hc) hpal
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb heq
    rcases mem_twoBridgePalindromes_iff.mp hb with ⟨hcross, hpal⟩
    exact hσ (heq.symm.trans (knotSig_eq_zero_of_pal_of_even (hcross.symm ▸ hc) hpal))

/-- For even crossing number `c`, all palindromes have signature `0`, so `palCumSigCount c x`
equals `|T_p(c)|` for `x ≥ 0` and `0` for `x < 0`. -/
theorem palCumSigCount_of_even {c : ℕ} (hc : Even c) (x : ℝ) :
    palCumSigCount c x = if (0 : ℝ) ≤ x then (twoBridgePalindromes c).card else 0 := by
  classical
  rw [palCumSigCount_def]
  split_ifs with hx
  · congr 1
    rw [Finset.filter_true_of_mem]
    intro b hb
    rcases mem_twoBridgePalindromes_iff.mp hb with ⟨hcross, hpal⟩
    have h0 : knotSig b = 0 := knotSig_eq_zero_of_pal_of_even (hcross.symm ▸ hc) hpal
    simpa [h0] using hx
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hle
    rcases mem_twoBridgePalindromes_iff.mp hb with ⟨hcross, hpal⟩
    have h0 : knotSig b = 0 := knotSig_eq_zero_of_pal_of_even (hcross.symm ▸ hc) hpal
    rw [h0, Int.cast_zero] at hle
    exact hx hle

/-! ### 2. Chiral Quotient Counting and Signature Bridges -/

private theorem two_mul_burnside_filter {α : Type*} [DecidableEq α]
    (c : ℕ) (g : PosHeadEvenCF → α) (P : α → Prop) (Q : PosHeadEvenCF → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hg : ∀ {b₁ b₂ : PosHeadEvenCF}, b₂ ∈ twoBridgeSet c →
      (g b₁ = g b₂ ↔ b₁ = b₂ ∨ b₁ = revInv b₂))
    (hQ : ∀ b ∈ twoBridgeSet c, Q b ↔ P (g b)) :
    2 * (((twoBridgeSet c).image g).filter P).card =
      ((twoBridgeSet c).filter Q).card + ((twoBridgePalindromes c).filter Q).card := by
  set KF := ((twoBridgeSet c).image g).filter P
  have hT : ((twoBridgeSet c).filter Q).card = ∑ K ∈ KF,
      (((twoBridgeSet c).filter Q).filter (fun b ↦ g b = K)).card :=
    Finset.card_eq_sum_card_fiberwise fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbT, hbQ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g hbT, (hQ b hbT).mp hbQ⟩
  have hP : ((twoBridgePalindromes c).filter Q).card = ∑ K ∈ KF,
      (((twoBridgePalindromes c).filter Q).filter (fun b ↦ g b = K)).card :=
    Finset.card_eq_sum_card_fiberwise fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbP, hbQ⟩
      have hbT := twoBridgePalindromes_subset c hbP
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g hbT, (hQ b hbT).mp hbQ⟩
  rw [hT, hP, ← Finset.sum_add_distrib]
  have hterm : ∀ K ∈ KF,
      (((twoBridgeSet c).filter Q).filter (fun b ↦ g b = K)).card +
      (((twoBridgePalindromes c).filter Q).filter (fun b ↦ g b = K)).card = 2 := by
    intro K hK
    rcases Finset.mem_filter.mp hK with ⟨hKim, hKP⟩
    rcases Finset.mem_image.mp hKim with ⟨b₀, hb₀, rfl⟩
    have hb₀Q : Q b₀ := (hQ b₀ hb₀).mpr hKP
    have hrev_mem : revInv b₀ ∈ twoBridgeSet c := revInv_mem_twoBridgeSet_iff.mpr hb₀
    have hrev_g : g (revInv b₀) = g b₀ := (hg hb₀).mpr (Or.inr rfl)
    have hrevQ : Q (revInv b₀) := (hQ (revInv b₀) hrev_mem).mpr (hrev_g.symm ▸ hKP)
    have hfibT : ((twoBridgeSet c).filter Q).filter (fun b ↦ g b = g b₀) = {b₀, revInv b₀} := by
      ext b
      simp only [Finset.mem_filter, hg hb₀, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rcases h with rfl | rfl
      · exact ⟨hb₀, hb₀Q⟩
      · exact ⟨hrev_mem, hrevQ⟩
    rw [hfibT]
    by_cases hfix : revInv b₀ = b₀
    · have hpair : ({b₀, revInv b₀} : Finset PosHeadEvenCF) = {b₀} := by simp [hfix]
      have hfibP : ((twoBridgePalindromes c).filter Q).filter (fun b ↦ g b = g b₀) = {b₀} := by
        ext b
        simp only [Finset.mem_filter, mem_twoBridgePalindromes_iff, hg hb₀,
          Finset.mem_singleton, hfix, or_self]
        exact ⟨fun h ↦ h.2,
          fun h ↦ ⟨⟨⟨h ▸ mem_twoBridgeSet_iff.mp hb₀, h ▸ hfix⟩, h ▸ hb₀Q⟩, h⟩⟩
      rw [hpair, hfibP]
      simp
    · have hne : b₀ ≠ revInv b₀ := fun h ↦ hfix h.symm
      have hfibP : ((twoBridgePalindromes c).filter Q).filter (fun b ↦ g b = g b₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb hgb
        have hbfix : revInv b = b :=
          (mem_twoBridgePalindromes_iff.mp (Finset.mem_filter.mp hb).1).2
        rcases (hg hb₀).mp hgb with rfl | rfl
        · exact hfix hbfix
        · exact hne (by simpa using hbfix)
      rw [hfibP, Finset.card_pair hne, Finset.card_empty]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

private def posToSigned (b : PosHeadEvenCF) : SignedEvenCF :=
  ⟨b.val, (isPosHeadEvenCF_def b.val ▸ b.property).1⟩

private theorem posToSigned_injective : Function.Injective posToSigned := by
  intro b₁ b₂ h
  exact Subtype.ext (congrArg (Subtype.val : SignedEvenCF → List ℤ) h)

private def negSigned (s : SignedEvenCF) : SignedEvenCF :=
  ⟨s.val.map (- ·), by
    rcases isNonzeroEvenCF_iff.mp s.property with ⟨heven, hne, hnz⟩
    rw [isNonzeroEvenCF_iff]
    refine ⟨by simpa using heven, by simp [hne], ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact neg_ne_zero.mpr (hnz y hy)⟩

private theorem negSigned_negSigned (s : SignedEvenCF) : negSigned (negSigned s) = s := by
  apply Subtype.ext
  simp [negSigned, List.map_map]

private theorem negSigned_injective : Function.Injective negSigned :=
  Function.Involutive.injective negSigned_negSigned

private theorem signedRev_negSigned (s : SignedEvenCF) :
    signedRev (negSigned s) = negSigned (signedRev s) := by
  apply Subtype.ext
  rw [signedRev_val]
  change (s.val.map (- ·)).reverse = (signedRev s).val.map (- ·)
  rw [signedRev_val, List.map_reverse]

private theorem evenCFCrossing_negSigned (s : SignedEvenCF) :
    evenCFCrossing (negSigned s).val = evenCFCrossing s.val :=
  evenCFCrossing_map_neg s.val

private theorem signedKnotSig_posToSigned (b : PosHeadEvenCF) :
    signedKnotSig (posToSigned b) = knotSig b := by
  rw [signedKnotSig_eq_evenCFSignature, knotSig_eq_evenCFSignature]
  rfl

private theorem signedKnotSig_negSigned (s : SignedEvenCF) :
    signedKnotSig (negSigned s) = -signedKnotSig s := by
  rw [signedKnotSig_eq_evenCFSignature, signedKnotSig_eq_evenCFSignature]
  exact evenCFSignature_map_neg s.val

private theorem signed_head_lt_zero_getLast_pos_of_even {s : SignedEvenCF}
    (heven : Even (evenCFCrossing s.val))
    (hhead : s.val.head (isNonzeroEvenCF_iff.mp s.property).2.1 < 0) :
    0 < s.val.getLast (isNonzeroEvenCF_iff.mp s.property).2.1 := by
  have hne := (isNonzeroEvenCF_iff.mp s.property).2.1
  have hneg_ne : (negSigned s).val ≠ [] := (isNonzeroEvenCF_iff.mp (negSigned s).property).2.1
  have hneg_pos : IsPosHeadEvenCF (negSigned s).val := by
    rw [isPosHeadEvenCF_def]
    refine ⟨(negSigned s).property, hneg_ne, ?_⟩
    have h1 : (negSigned s).val.head hneg_ne = -(s.val.head hne) := List.head_map hneg_ne
    omega
  have hlast_neg := (even_evenCFCrossing_iff_getLast_neg hneg_pos).mp
    (by rwa [evenCFCrossing_negSigned])
  have h2 : (negSigned s).val.getLast hneg_pos.ne_nil = -(s.val.getLast hne) :=
    List.getLast_map hneg_pos.ne_nil
  omega

private theorem chiral_filter_eq_image_of_even {c : ℕ} (hc : Even c) (P : ℤ → Prop)
    [DecidablePred P] :
    ((twoBridgeChiralK c).filter (fun K ↦ P (chiralKnotSig K))).card =
      ((twoBridgeSet c).filter (fun b ↦ P (knotSig b))).card := by
  let f : PosHeadEvenCF → ChiralTwoBridgeKnot := fun b ↦ Quotient.mk chiralSetoid (posToSigned b)
  symm
  refine Finset.card_bij (fun b _ ↦ f b) ?_ ?_ ?_
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbT, hP⟩
    rw [Finset.mem_filter, mem_twoBridgeChiralK_iff]
    refine ⟨⟨posToSigned b, mem_signedTwoBridgeSet_iff.mpr (mem_twoBridgeSet_iff.mp hbT), rfl⟩,
      ?_⟩
    simpa only [f, chiralKnotSig_mk, signedKnotSig_posToSigned] using hP
  · intro b₁ hb₁ b₂ hb₂ heq
    rcases chiralTwoBridgeKnot_mk_eq_iff.mp heq with h | h
    · exact posToSigned_injective h
    · exfalso
      have hb₂_cross : evenCFCrossing b₂.val = c :=
        mem_twoBridgeSet_iff.mp (Finset.mem_filter.mp hb₂).1
      have hlast2 : b₂.val.getLast b₂.property.ne_nil < 0 :=
        (even_evenCFCrossing_iff_getLast_neg b₂.property).mp (hb₂_cross.symm ▸ hc)
      have hval : b₁.val = b₂.val.reverse := by
        have hv := congrArg Subtype.val h
        rw [signedRev_val] at hv
        exact hv
      have hhead1 : 0 < b₁.val.head b₁.property.ne_nil := b₁.property.head_pos
      have hrev_ne : b₂.val.reverse ≠ [] := by simp [b₂.property.ne_nil]
      have hhead_eq : b₁.val.head b₁.property.ne_nil = b₂.val.getLast b₂.property.ne_nil :=
        (head_eq_of_eq hval b₁.property.ne_nil hrev_ne).trans (List.head_reverse hrev_ne)
      omega
  · intro K hK
    rcases Finset.mem_filter.mp hK with ⟨hKT, hPK⟩
    rcases mem_twoBridgeChiralK_iff.mp hKT with ⟨s, hsT, rfl⟩
    have hscross : evenCFCrossing s.val = c := mem_signedTwoBridgeSet_iff.mp hsT
    have hne := (isNonzeroEvenCF_iff.mp s.property).2.1
    have hnz := (isNonzeroEvenCF_iff.mp s.property).2.2
    have hhead_ne : s.val.head hne ≠ 0 := hnz _ (List.head_mem hne)
    rcases lt_or_gt_of_ne hhead_ne with hneg | hpos
    · have hlast_pos : 0 < s.val.getLast hne :=
        signed_head_lt_zero_getLast_pos_of_even (hscross.symm ▸ hc) hneg
      have hrev_pos : IsPosHeadEvenCF (signedRev s).val := by
        rw [isPosHeadEvenCF_def]
        refine ⟨(signedRev s).property, (isNonzeroEvenCF_iff.mp (signedRev s).property).2.1, ?_⟩
        simpa only [signedRev_val, List.head_reverse] using hlast_pos
      let b : PosHeadEvenCF := ⟨(signedRev s).val, hrev_pos⟩
      have hbT : b ∈ twoBridgeSet c := by
        rw [mem_twoBridgeSet_iff]
        exact (evenCFCrossing_signedRev s).trans hscross
      have hpb : posToSigned b = signedRev s := Subtype.ext rfl
      have hf : f b = Quotient.mk chiralSetoid s := by
        rw [chiralTwoBridgeKnot_mk_eq_iff]
        exact Or.inr hpb
      refine ⟨b, Finset.mem_filter.mpr ⟨hbT, ?_⟩, hf⟩
      rw [chiralKnotSig_mk] at hPK
      rw [← signedKnotSig_posToSigned b, hpb, signedKnotSig_signedRev]
      exact hPK
    · have hs_pos : IsPosHeadEvenCF s.val :=
        (isPosHeadEvenCF_def s.val).mpr ⟨s.property, hne, hpos⟩
      let b : PosHeadEvenCF := ⟨s.val, hs_pos⟩
      have hbT : b ∈ twoBridgeSet c := mem_twoBridgeSet_iff.mpr hscross
      have hpb : posToSigned b = s := Subtype.ext rfl
      refine ⟨b, Finset.mem_filter.mpr ⟨hbT, ?_⟩, by dsimp only [f]; rw [hpb]⟩
      rw [chiralKnotSig_mk] at hPK
      rw [← signedKnotSig_posToSigned b, hpb]
      exact hPK

/-- For even crossing number `c`, `|K_chiral(c)| = |T(c)|`. -/
theorem card_twoBridgeChiralK_of_even {c : ℕ} (hc : Even c) :
    (twoBridgeChiralK c).card = (twoBridgeSet c).card := by
  simpa using chiral_filter_eq_image_of_even hc (fun _ ↦ True)

/-- For even crossing number `c`, chiral and `T(c)` exact signature counts coincide. -/
theorem chiralKnotSigCount_of_even {c : ℕ} (hc : Even c) (σ : ℤ) :
    chiralKnotSigCount c σ = sigCount c σ := by
  rw [chiralKnotSigCount_def, sigCount_def]
  exact chiral_filter_eq_image_of_even hc (fun s ↦ s = σ)

/-- For even crossing number `c`, chiral and `T(c)` cumulative signature counts coincide. -/
theorem chiralKnotCumSigCount_of_even {c : ℕ} (hc : Even c) (x : ℝ) :
    chiralKnotCumSigCount c x = cumSigCount c x := by
  classical
  rw [chiralKnotCumSigCount_def, cumSigCount_def]
  exact chiral_filter_eq_image_of_even hc (fun s ↦ (s : ℝ) ≤ x)

private theorem posToSigned_revInv_of_odd {b : PosHeadEvenCF}
    (hodd : Odd (evenCFCrossing b.val)) :
    posToSigned (revInv b) = signedRev (posToSigned b) := by
  apply Subtype.ext
  have hpos : 0 < b.val.getLast b.property.ne_nil :=
    (odd_evenCFCrossing_iff_getLast_pos b.property).mp hodd
  change (revInv b).val = (signedRev (posToSigned b)).val
  rw [revInv_val, signedRev_val, evenCFRev_def, getLastD_eq_getLast b.property.ne_nil,
    ite_eq_left_iff.mpr (fun h' ↦ absurd hpos h')]
  rfl

private theorem two_mul_chiral_filter_of_odd {c : ℕ} (hc : Odd c) (P : ℤ → Prop)
    [DecidablePred P] :
    2 * ((twoBridgeChiralK c).filter (fun K ↦ P (chiralKnotSig K))).card =
      (((twoBridgeSet c).filter (fun b ↦ P (knotSig b))).card +
        ((twoBridgePalindromes c).filter (fun b ↦ P (knotSig b))).card) +
      (((twoBridgeSet c).filter (fun b ↦ P (-knotSig b))).card +
        ((twoBridgePalindromes c).filter (fun b ↦ P (-knotSig b))).card) := by
  let fPos : PosHeadEvenCF → ChiralTwoBridgeKnot :=
    fun b ↦ Quotient.mk chiralSetoid (posToSigned b)
  let fNeg : PosHeadEvenCF → ChiralTwoBridgeKnot :=
    fun b ↦ Quotient.mk chiralSetoid (negSigned (posToSigned b))
  set KPos : Finset ChiralTwoBridgeKnot := (twoBridgeSet c).image fPos
  set KNeg : Finset ChiralTwoBridgeKnot := (twoBridgeSet c).image fNeg
  have hdisj : Disjoint KPos KNeg := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    rcases Finset.mem_image.mp h1 with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b₂, hb₂, heq⟩
    have hb₂_odd : Odd (evenCFCrossing b₂.val) := (mem_twoBridgeSet_iff.mp hb₂).symm ▸ hc
    have hne_map : b₂.val.map (- ·) ≠ [] := by simp [b₂.property.ne_nil]
    rcases chiralTwoBridgeKnot_mk_eq_iff.mp heq with h | h
    · have hval : b₂.val.map (- ·) = b₁.val := congrArg Subtype.val h
      have hhead : -(b₂.val.head b₂.property.ne_nil) = b₁.val.head b₁.property.ne_nil :=
        (List.head_map hne_map).symm.trans (head_eq_of_eq hval hne_map b₁.property.ne_nil)
      have h1pos := b₁.property.head_pos
      have h2pos := b₂.property.head_pos
      omega
    · have hval : b₂.val.map (- ·) = b₁.val.reverse := by
        have hv := congrArg Subtype.val h
        rw [signedRev_val] at hv
        exact hv
      have hne_rev : b₁.val.reverse ≠ [] := by simp [b₁.property.ne_nil]
      have hlast : -(b₂.val.getLast b₂.property.ne_nil) = b₁.val.head b₁.property.ne_nil :=
        (List.getLast_map hne_map).symm.trans
          ((getLast_eq_of_eq hval hne_map hne_rev).trans (List.getLast_reverse hne_rev))
      have h1pos := b₁.property.head_pos
      have hlast2 := (odd_evenCFCrossing_iff_getLast_pos b₂.property).mp hb₂_odd
      omega
  have hunion : twoBridgeChiralK c = KPos ∪ KNeg := by
    ext K
    simp only [Finset.mem_union, mem_twoBridgeChiralK_iff, KPos, KNeg, Finset.mem_image]
    constructor
    · rintro ⟨s, hsT, rfl⟩
      have hscross : evenCFCrossing s.val = c := mem_signedTwoBridgeSet_iff.mp hsT
      have hne := (isNonzeroEvenCF_iff.mp s.property).2.1
      have hnz := (isNonzeroEvenCF_iff.mp s.property).2.2
      have hhead_ne : s.val.head hne ≠ 0 := hnz _ (List.head_mem hne)
      rcases lt_or_gt_of_ne hhead_ne with hneg | hpos
      · right
        have hneg_ne : (negSigned s).val ≠ [] :=
          (isNonzeroEvenCF_iff.mp (negSigned s).property).2.1
        have hpos_neg : IsPosHeadEvenCF (negSigned s).val := by
          rw [isPosHeadEvenCF_def]
          refine ⟨(negSigned s).property, hneg_ne, ?_⟩
          have h1 : (negSigned s).val.head hneg_ne = -(s.val.head hne) := List.head_map hneg_ne
          omega
        let b : PosHeadEvenCF := ⟨(negSigned s).val, hpos_neg⟩
        refine ⟨b, mem_twoBridgeSet_iff.mpr ((evenCFCrossing_negSigned s).trans hscross), ?_⟩
        change Quotient.mk chiralSetoid (negSigned (negSigned s)) = Quotient.mk chiralSetoid s
        rw [negSigned_negSigned]
      · left
        have hs_pos : IsPosHeadEvenCF s.val :=
          (isPosHeadEvenCF_def s.val).mpr ⟨s.property, hne, hpos⟩
        exact ⟨⟨s.val, hs_pos⟩, mem_twoBridgeSet_iff.mpr hscross, rfl⟩
    · rintro (⟨b, hbT, rfl⟩ | ⟨b, hbT, rfl⟩)
      · exact ⟨posToSigned b, mem_signedTwoBridgeSet_iff.mpr (mem_twoBridgeSet_iff.mp hbT), rfl⟩
      · exact ⟨negSigned (posToSigned b),
          mem_signedTwoBridgeSet_iff.mpr
            ((evenCFCrossing_negSigned _).trans (mem_twoBridgeSet_iff.mp hbT)), rfl⟩
  have hfPos_eq : ∀ {b₁ b₂ : PosHeadEvenCF}, b₂ ∈ twoBridgeSet c →
      (fPos b₁ = fPos b₂ ↔ b₁ = b₂ ∨ b₁ = revInv b₂) := by
    intro b₁ b₂ hb₂
    have hb₂_odd : Odd (evenCFCrossing b₂.val) := (mem_twoBridgeSet_iff.mp hb₂).symm ▸ hc
    rw [chiralTwoBridgeKnot_mk_eq_iff, ← posToSigned_revInv_of_odd hb₂_odd]
    exact or_congr posToSigned_injective.eq_iff posToSigned_injective.eq_iff
  have hfNeg_eq : ∀ {b₁ b₂ : PosHeadEvenCF}, b₂ ∈ twoBridgeSet c →
      (fNeg b₁ = fNeg b₂ ↔ b₁ = b₂ ∨ b₁ = revInv b₂) := by
    intro b₁ b₂ hb₂
    have hb₂_odd : Odd (evenCFCrossing b₂.val) := (mem_twoBridgeSet_iff.mp hb₂).symm ▸ hc
    rw [chiralTwoBridgeKnot_mk_eq_iff, signedRev_negSigned, ← posToSigned_revInv_of_odd hb₂_odd]
    exact or_congr (negSigned_injective.comp posToSigned_injective).eq_iff
      (negSigned_injective.comp posToSigned_injective).eq_iff
  have hpos := two_mul_burnside_filter c fPos (fun K ↦ P (chiralKnotSig K))
    (fun b ↦ P (knotSig b)) hfPos_eq fun b _ ↦ by
      simp [fPos, signedKnotSig_posToSigned]
  have hneg := two_mul_burnside_filter c fNeg (fun K ↦ P (chiralKnotSig K))
    (fun b ↦ P (-knotSig b)) hfNeg_eq fun b _ ↦ by
      simp [fNeg, signedKnotSig_negSigned, signedKnotSig_posToSigned]
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    mul_add, hpos, hneg]

/-- For odd crossing number `c`, `|K_chiral(c)| = 2 |K(c)|`. -/
theorem card_twoBridgeChiralK_of_odd {c : ℕ} (hc : Odd c) :
    (twoBridgeChiralK c).card = 2 * (twoBridgeK c).card := by
  have h := two_mul_chiral_filter_of_odd hc (fun _ ↦ True)
  simp only [Finset.filter_true] at h
  have hK := two_mul_card_twoBridgeK c
  omega

/-- For odd crossing number `c`, `2 |K_chiral(c, σ)| = (s(c, σ) + s_p(c, σ)) +
(s(c, -σ) + s_p(c, -σ))`. -/
theorem two_mul_chiralKnotSigCount_of_odd {c : ℕ} (hc : Odd c) (σ : ℤ) :
    2 * chiralKnotSigCount c σ =
      (sigCount c σ + palSigCount c σ) + (sigCount c (-σ) + palSigCount c (-σ)) := by
  rw [chiralKnotSigCount_def, sigCount_def, palSigCount_def, sigCount_def, palSigCount_def]
  have h := two_mul_chiral_filter_of_odd hc (fun s ↦ s = σ)
  have hneg_eq : ∀ s : ℤ, (-s = σ) ↔ (s = -σ) := fun _ ↦ neg_eq_iff_eq_neg
  simpa only [hneg_eq] using h

/-- Exact summation identity for `2 * chiralKnotCumSigCount c x` when `c` is odd. -/
theorem two_mul_chiralKnotCumSigCount_of_odd_eq_sum {c : ℕ} (hc : Odd c) (x : ℝ) :
    2 * chiralKnotCumSigCount c x =
      ∑ σ ∈ Finset.Icc (-(c : ℤ)) (min (c : ℤ) ⌊x⌋),
        ((sigCount c σ + palSigCount c σ) + (sigCount c (-σ) + palSigCount c (-σ))) := by
  classical
  have hbound : ∀ K ∈ twoBridgeChiralK c,
      chiralKnotSig K ∈ Finset.Icc (-(c : ℤ)) (c : ℤ) := by
    intro K hK
    rcases mem_twoBridgeChiralK_iff.mp hK with ⟨s, hs, rfl⟩
    rw [chiralKnotSig_mk, signedKnotSig_eq_evenCFSignature, Finset.mem_Icc]
    have hcross : evenCFCrossing s.val = c := mem_signedTwoBridgeSet_iff.mp hs
    rcases isNonzeroEvenCF_iff.mp s.property with ⟨_, hne, hnz⟩
    have hlen := length_add_one_le_evenCFCrossing hne hnz
    have habs : (evenCFSignature s.val).natAbs ≤ s.val.length := by
      rw [evenCFSignature_def]
      induction s.val with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hs1 : (Int.sign a).natAbs ≤ 1 := by
          rcases lt_trichotomy a 0 with h | rfl | h
          · rw [Int.sign_eq_neg_one_of_neg h]; decide
          · rw [Int.sign_zero]; decide
          · rw [Int.sign_eq_one_of_pos h]; decide
        have htri := Int.natAbs_add_le (Int.sign a) (t.map Int.sign).sum
        omega
    have hleZ : ((evenCFSignature s.val).natAbs : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr (by omega)
    exact ⟨by omega, by omega⟩
  rw [chiralKnotCumSigCount_def]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := chiralKnotSig)
    (s := (twoBridgeChiralK c).filter (fun K ↦ (chiralKnotSig K : ℝ) ≤ x))
    (t := Finset.Icc (-(c : ℤ)) (min (c : ℤ) ⌊x⌋))
    (fun K hK ↦ by
      rcases Finset.mem_filter.mp hK with ⟨hKT, hKx⟩
      have hIcc := Finset.mem_Icc.mp (hbound K hKT)
      rw [Finset.mem_coe, Finset.mem_Icc, le_min_iff]
      exact ⟨hIcc.1, hIcc.2, Int.le_floor.mpr hKx⟩)
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← two_mul_chiralKnotSigCount_of_odd hc σ, chiralKnotSigCount_def]
  congr 2
  ext K
  simp only [Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
  rw [h.2]
  exact Int.le_floor.mp (le_trans (Finset.mem_Icc.mp hσ).2 (min_le_right _ _))

/-- Lower sandwich bound for `2 * chiralKnotCumSigCount c x` when `c` is odd. -/
theorem chiralKnotCumSigCount_of_odd_ge {c : ℕ} (hc : Odd c) (x : ℝ) :
    cumSigCount c x + ((twoBridgeSet c).card - cumSigCount c (-x)) ≤
      2 * chiralKnotCumSigCount c x := by
  classical
  have h := two_mul_chiral_filter_of_odd hc (fun s ↦ (s : ℝ) ≤ x)
  rw [← chiralKnotCumSigCount_def, ← cumSigCount_def, ← palCumSigCount_def] at h
  have hcov : twoBridgeSet c ⊆
      (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ -x) ∪
      (twoBridgeSet c).filter (fun b ↦ ((-knotSig b : ℤ) : ℝ) ≤ x) := by
    intro b hb
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hle : (knotSig b : ℝ) ≤ -x
    · exact Or.inl ⟨hb, hle⟩
    · refine Or.inr ⟨hb, ?_⟩
      push_cast
      linarith
  have hcard := Finset.card_le_card hcov
  have hunion := Finset.card_union_le
    ((twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ -x))
    ((twoBridgeSet c).filter (fun b ↦ ((-knotSig b : ℤ) : ℝ) ≤ x))
  rw [← cumSigCount_def] at hunion
  omega

/-- Upper sandwich bound for `2 * chiralKnotCumSigCount c x` when `c` is odd and `ε > 0`. -/
theorem chiralKnotCumSigCount_of_odd_le {c : ℕ} (hc : Odd c) (x ε : ℝ) (hε : 0 < ε) :
    2 * chiralKnotCumSigCount c x ≤
      cumSigCount c x + (twoBridgeSet c).card - cumSigCount c (-x - ε) +
        2 * (twoBridgePalindromes c).card := by
  classical
  have h := two_mul_chiral_filter_of_odd hc (fun s ↦ (s : ℝ) ≤ x)
  rw [← chiralKnotCumSigCount_def, ← cumSigCount_def, ← palCumSigCount_def] at h
  set A := (twoBridgeSet c).filter (fun b ↦ ((-knotSig b : ℤ) : ℝ) ≤ x)
  set B := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ -x - ε)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hbA hbB
    have h1 := (Finset.mem_filter.mp hbA).2
    have h2 := (Finset.mem_filter.mp hbB).2
    push_cast at h1
    linarith
  have hAB : A.card + B.card ≤ (twoBridgeSet c).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hB : B.card = cumSigCount c (-x - ε) := (cumSigCount_def c (-x - ε)).symm
  have hpal1 : palCumSigCount c x ≤ (twoBridgePalindromes c).card := palCumSigCount_le_card c x
  have hpal2 : ((twoBridgePalindromes c).filter (fun b ↦ ((-knotSig b : ℤ) : ℝ) ≤ x)).card ≤
      (twoBridgePalindromes c).card := Finset.card_filter_le _ _
  omega

/-! ### 3. Absolute Signature Burnside Identity and Sandwich Bridges -/

private theorem cast_natAbs_eq_abs (σ : ℤ) : ((σ.natAbs : ℕ) : ℝ) = |(σ : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem two_mul_abs_filter (c : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    2 * ((twoBridgeK c).filter (fun K ↦ P (absKnotSig K))).card =
      ((twoBridgeSet c).filter (fun b ↦ P (knotSig b).natAbs)).card +
      ((twoBridgePalindromes c).filter (fun b ↦ P (knotSig b).natAbs)).card := by
  rw [twoBridgeK_def]
  exact two_mul_burnside_filter c (Quotient.mk twoBridgeSetoid) (fun K ↦ P (absKnotSig K))
    (fun b ↦ P (knotSig b).natAbs) (fun _ ↦ twoBridgeKnot_mk_eq_iff) (fun _ _ ↦ by simp)

/-- For negative thresholds `x < 0`, no knot has absolute signature at most `x`. -/
theorem absKnotCumSigCount_eq_zero_of_neg {c : ℕ} {x : ℝ} (hx : x < 0) :
    absKnotCumSigCount c x = 0 := by
  classical
  rw [absKnotCumSigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro K _ hle
  have hnn : (0 : ℝ) ≤ (absKnotSig K : ℝ) := Nat.cast_nonneg _
  linarith

private theorem card_filter_natAbs_le_eq_sum {c : ℕ} {S : Finset PosHeadEvenCF}
    (hS : S ⊆ twoBridgeSet c) (x : ℝ) :
    (@Finset.filter _ (fun b ↦ ((knotSig b).natAbs : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
        S).card =
      ∑ σ ∈ Finset.Icc (max (-(c : ℤ)) ⌈-x⌉) (min (c : ℤ) ⌊x⌋),
        (S.filter (fun b ↦ knotSig b = σ)).card := by
  classical
  have habs_iff : ∀ σ : ℤ, ((σ.natAbs : ℕ) : ℝ) ≤ x ↔ ⌈-x⌉ ≤ σ ∧ σ ≤ ⌊x⌋ := by
    intro σ
    rw [cast_natAbs_eq_abs, abs_le, Int.ceil_le, Int.le_floor]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := knotSig)
    (s := S.filter (fun b ↦ ((knotSig b).natAbs : ℝ) ≤ x))
    (t := Finset.Icc (max (-(c : ℤ)) ⌈-x⌉) (min (c : ℤ) ⌊x⌋))
    (fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbS, hbx⟩
      have hle : (knotSig b).natAbs ≤ c := by
        simpa [mem_twoBridgeSet_iff.mp (hS hbS)] using natAbs_knotSig_le_crossing b
      have hleZ : ((knotSig b).natAbs : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr hle
      have hbx' := (habs_iff (knotSig b)).mp hbx
      rw [Finset.mem_coe, Finset.mem_Icc, max_le_iff, le_min_iff]
      exact ⟨⟨by omega, hbx'.1⟩, ⟨by omega, hbx'.2⟩⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  congr 1
  ext b
  simp only [Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
  rw [h.2, habs_iff]
  have hIcc := Finset.mem_Icc.mp hσ
  exact ⟨le_trans (le_max_right _ _) hIcc.1, le_trans hIcc.2 (min_le_right _ _)⟩

/-- Exact Burnside summation identity for `2 * absKnotCumSigCount c x`. -/
theorem two_mul_absKnotCumSigCount_eq_sum (c : ℕ) (x : ℝ) :
    2 * absKnotCumSigCount c x =
      ∑ σ ∈ Finset.Icc (max (-(c : ℤ)) ⌈-x⌉) (min (c : ℤ) ⌊x⌋),
        (sigCount c σ + palSigCount c σ) := by
  classical
  have h := two_mul_abs_filter c (fun n ↦ (n : ℝ) ≤ x)
  rw [← absKnotCumSigCount_def] at h
  rw [h, Finset.sum_add_distrib,
    card_filter_natAbs_le_eq_sum (Finset.Subset.refl _) x,
    card_filter_natAbs_le_eq_sum (twoBridgePalindromes_subset c) x]
  simp only [sigCount_def, palSigCount_def]

/-- Lower sandwich bound for `2 * absKnotCumSigCount c x` at nonnegative thresholds `x ≥ 0`. -/
theorem two_mul_absKnotCumSigCount_ge {c : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    cumSigCount c x - cumSigCount c (-x) ≤ 2 * absKnotCumSigCount c x := by
  classical
  have h := two_mul_abs_filter c (fun n ↦ (n : ℝ) ≤ x)
  rw [← absKnotCumSigCount_def] at h
  set A := (twoBridgeSet c).filter (fun b ↦ ((knotSig b).natAbs : ℝ) ≤ x)
  set B := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ -x)
  set C := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ x)
  have hBC : B ⊆ C := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbT, hbx⟩
    exact Finset.mem_filter.mpr ⟨hbT, by linarith⟩
  have hsdiff : C \ B ⊆ A := by
    intro b hb
    rcases Finset.mem_sdiff.mp hb with ⟨hbC, hbB⟩
    rcases Finset.mem_filter.mp hbC with ⟨hbT, hle⟩
    have hgt : -x < (knotSig b : ℝ) := by
      by_contra h'
      exact hbB (Finset.mem_filter.mpr ⟨hbT, not_lt.mp h'⟩)
    refine Finset.mem_filter.mpr ⟨hbT, ?_⟩
    rw [cast_natAbs_eq_abs, abs_le]
    exact ⟨le_of_lt hgt, hle⟩
  have hcard : C.card - B.card ≤ A.card := by
    rw [← Finset.card_sdiff_of_subset hBC]
    exact Finset.card_le_card hsdiff
  have hB : B.card = cumSigCount c (-x) := (cumSigCount_def c (-x)).symm
  have hC : C.card = cumSigCount c x := (cumSigCount_def c x).symm
  omega

/-- Upper sandwich bound for `2 * absKnotCumSigCount c x` at `x ≥ 0` and `ε > 0`. -/
theorem two_mul_absKnotCumSigCount_le {c : ℕ} {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    2 * absKnotCumSigCount c x ≤
      cumSigCount c x - cumSigCount c (-x - ε) + (twoBridgePalindromes c).card := by
  classical
  have h := two_mul_abs_filter c (fun n ↦ (n : ℝ) ≤ x)
  rw [← absKnotCumSigCount_def] at h
  set A := (twoBridgeSet c).filter (fun b ↦ ((knotSig b).natAbs : ℝ) ≤ x)
  set B := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ -x - ε)
  set C := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hbA hbB
    have h1 := (Finset.mem_filter.mp hbA).2
    have h2 := (Finset.mem_filter.mp hbB).2
    rw [cast_natAbs_eq_abs, abs_le] at h1
    linarith
  have hsub : A ∪ B ⊆ C := by
    intro b hb
    rcases Finset.mem_union.mp hb with hbA | hbB
    · rcases Finset.mem_filter.mp hbA with ⟨hbT, h1⟩
      rw [cast_natAbs_eq_abs, abs_le] at h1
      exact Finset.mem_filter.mpr ⟨hbT, h1.2⟩
    · rcases Finset.mem_filter.mp hbB with ⟨hbT, h2⟩
      exact Finset.mem_filter.mpr ⟨hbT, by linarith⟩
  have hAB : A.card + B.card ≤ C.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hB : B.card = cumSigCount c (-x - ε) := (cumSigCount_def c (-x - ε)).symm
  have hC : C.card = cumSigCount c x := (cumSigCount_def c x).symm
  have hpal : ((twoBridgePalindromes c).filter (fun b ↦ ((knotSig b).natAbs : ℝ) ≤ x)).card ≤
      (twoBridgePalindromes c).card := Finset.card_filter_le _ _
  omega

end Papers.arxiv_2604_21107
