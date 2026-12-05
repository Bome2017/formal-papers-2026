module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elie Feinsilber, "Regular Graphs Without
   Isomorphic Bisections", arXiv:2610.35274, https://arxiv.org/abs/2610.35274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35274.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Dense Gadget Graph and Non-Bisectability Criterion

This module defines the odd-order dense gadget graph `W_d` (`gadgetGraph d`) as the complement
of a triangle-free maximum-degree-`2` graph `F` (`gadgetForbiddenGraph d`), establishes its
degree and connectivity properties, and proves the non-bisectability criterion
`not_isBisectable_of_gadget` (`lem:gadget`) from Elie Feinsilber's *Regular Graphs Without
Isomorphic Bisections* (`arXiv:2610.35274`).

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2610.35274».gadgetOrder`: vertex count `d + 1` (even `d`) or `d + 2` (odd `d`),
  always odd (`odd_gadgetOrder`).
* `Papers.«arxiv-2610.35274».gadgetForbiddenGraph`: complement edges `F` removed from `K_{|W_d|}`.
* `Papers.«arxiv-2610.35274».gadgetGraph`: the dense gadget `W_d = Fᶜ`, with distinguished
  vertices `gadgetDistinguished` (`u`/`p`) and `gadgetSecond` (`v`/`q`).
* `Papers.«arxiv-2610.35274».gadgetGraph_connected`: `W_d` is connected for `5 ≤ d`.
* `Papers.«arxiv-2610.35274».not_isBisectable_of_gadget`: `lem:gadget`.

## Source correspondence

Corresponds to `main.tex` lines 65–160 (`W_d` and Lemma
`lem:gadget`).
-/

public section

namespace Papers.arxiv_2610_35274

open SimpleGraph

section GadgetDefs

/-- Vertex count of `W_d`: `d + 1` when `d` is even and `d + 2` when `d` is odd. -/
@[expose] def gadgetOrder (d : ℕ) : ℕ :=
  if Even d then d + 1 else d + 2

/-- Definitional expansion of `gadgetOrder`. -/
theorem gadgetOrder_def (d : ℕ) :
    gadgetOrder d = if Even d then d + 1 else d + 2 := rfl

/-- When `d` is even, `gadgetOrder d = d + 1`. -/
@[simp]
theorem gadgetOrder_of_even {d : ℕ} (hd : Even d) : gadgetOrder d = d + 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hd h

/-- When `d` is odd, `gadgetOrder d = d + 2`. -/
@[simp]
theorem gadgetOrder_of_odd {d : ℕ} (hd : Odd d) : gadgetOrder d = d + 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hd (Nat.not_odd_iff_even.mpr h)

/-- The order of the gadget `W_d` is always odd. -/
theorem odd_gadgetOrder (d : ℕ) : Odd (gadgetOrder d) := by
  by_cases hd : Even d
  · rw [gadgetOrder_of_even hd]
    exact hd.add_one
  · have ho : Odd d := Nat.not_even_iff_odd.mp hd
    rw [gadgetOrder_of_odd ho]
    exact ho.add_even even_two

/-- The gadget order is always strictly positive. -/
theorem gadgetOrder_pos (d : ℕ) : 0 < gadgetOrder d := by
  by_cases hd : Even d <;> simp [gadgetOrder, hd]

/-- For `2 ≤ d`, the gadget has at least `3` vertices. -/
theorem two_lt_gadgetOrder {d : ℕ} (hd : 2 ≤ d) : 2 < gadgetOrder d := by
  by_cases he : Even d
  · rw [gadgetOrder_of_even he]
    omega
  · rw [gadgetOrder_of_odd (Nat.not_even_iff_odd.mp he)]
    omega

/-- The forbidden edge graph `F` on `Fin (gadgetOrder d)`:
for even `d`, the single edge `{0, 1}`; for odd `d`, the path `1 - 0 - 2` union the matching
`{3, 4}, {5, 6}, ...` on vertices `≥ 3`. -/
@[expose] def gadgetForbiddenGraph (d : ℕ) : SimpleGraph (Fin (gadgetOrder d)) where
  Adj x y :=
    if Even d then
      (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)
    else
      ((x.val = 0 ∧ (y.val = 1 ∨ y.val = 2)) ∨
        (y.val = 0 ∧ (x.val = 1 ∨ x.val = 2))) ∨
      (3 ≤ x.val ∧ 3 ≤ y.val ∧
        ((x.val % 2 = 1 ∧ y.val = x.val + 1) ∨
          (y.val % 2 = 1 ∧ x.val = y.val + 1)))
  symm := ⟨fun x y h ↦ by
    split_ifs at h ⊢
    · tauto
    · rcases h with (⟨hx, hy⟩ | ⟨hy, hx⟩) | ⟨hx3, hy3, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · exact Or.inl (Or.inr ⟨hx, hy⟩)
      · exact Or.inl (Or.inl ⟨hy, hx⟩)
      · exact Or.inr ⟨hy3, hx3, Or.inr ⟨h1, h2⟩⟩
      · exact Or.inr ⟨hy3, hx3, Or.inl ⟨h1, h2⟩⟩⟩
  loopless := ⟨fun x h ↦ by split_ifs at h <;> omega⟩

/-- Adjacency characterization for `gadgetForbiddenGraph d`. -/
theorem gadgetForbiddenGraph_adj_iff (d : ℕ) (x y : Fin (gadgetOrder d)) :
    (gadgetForbiddenGraph d).Adj x y ↔
      if Even d then
        (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)
      else
        ((x.val = 0 ∧ (y.val = 1 ∨ y.val = 2)) ∨
          (y.val = 0 ∧ (x.val = 1 ∨ x.val = 2))) ∨
        (3 ≤ x.val ∧ 3 ≤ y.val ∧
          ((x.val % 2 = 1 ∧ y.val = x.val + 1) ∨
            (y.val % 2 = 1 ∧ x.val = y.val + 1))) :=
  Iff.rfl

instance (d : ℕ) : DecidableRel (gadgetForbiddenGraph d).Adj :=
  fun x y ↦ decidable_of_iff' _ (gadgetForbiddenGraph_adj_iff d x y)

/-- The dense gadget graph `W_d` on `Fin (gadgetOrder d)`, defined as
`(gadgetForbiddenGraph d)ᶜ`. -/
@[expose] def gadgetGraph (d : ℕ) : SimpleGraph (Fin (gadgetOrder d)) :=
  (gadgetForbiddenGraph d)ᶜ

/-- Definitional expansion of `gadgetGraph`. -/
theorem gadgetGraph_def (d : ℕ) : gadgetGraph d = (gadgetForbiddenGraph d)ᶜ := rfl

/-- Adjacency characterization for `gadgetGraph d`. -/
theorem gadgetGraph_adj_iff {d : ℕ} {x y : Fin (gadgetOrder d)} :
    (gadgetGraph d).Adj x y ↔ x ≠ y ∧ ¬ (gadgetForbiddenGraph d).Adj x y :=
  Iff.rfl

instance (d : ℕ) : DecidableRel (gadgetGraph d).Adj :=
  fun _ _ ↦ decidable_of_iff' _ gadgetGraph_adj_iff

/-- The distinguished vertex `0` of `W_d` (`u` for even `d`, `p` for odd `d`). -/
@[expose] def gadgetDistinguished (d : ℕ) : Fin (gadgetOrder d) :=
  ⟨0, gadgetOrder_pos d⟩

/-- Value of `gadgetDistinguished d`. -/
@[simp]
theorem gadgetDistinguished_val (d : ℕ) : (gadgetDistinguished d).val = 0 := rfl

/-- The second vertex `1` of `W_d` (`v` for even `d`, `q` for odd `d`), used when `2 ≤ d`. -/
@[expose] def gadgetSecond (d : ℕ) (hd : 2 ≤ d) : Fin (gadgetOrder d) :=
  ⟨1, lt_trans one_lt_two (two_lt_gadgetOrder hd)⟩

/-- Value of `gadgetSecond d hd`. -/
@[simp]
theorem gadgetSecond_val (d : ℕ) (hd : 2 ≤ d) : (gadgetSecond d hd).val = 1 := rfl

/-- The vertices `gadgetSecond d hd` and `gadgetDistinguished d` are distinct. -/
theorem gadgetSecond_ne_distinguished (d : ℕ) (hd : 2 ≤ d) :
    gadgetSecond d hd ≠ gadgetDistinguished d := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

end GadgetDefs

section GadgetAPI

/-- Adjacency characterization for `gadgetForbiddenGraph d` when `d` is even. -/
theorem gadgetForbiddenGraph_adj_of_even {d : ℕ} (he : Even d)
    {x y : Fin (gadgetOrder d)} :
    (gadgetForbiddenGraph d).Adj x y ↔
      (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) := by
  rw [gadgetForbiddenGraph_adj_iff, ite_eq_left_iff.mpr fun h ↦ absurd he h]

/-- Adjacency characterization for `gadgetForbiddenGraph d` when `d` is odd. -/
theorem gadgetForbiddenGraph_adj_of_odd {d : ℕ} (ho : Odd d)
    {x y : Fin (gadgetOrder d)} :
    (gadgetForbiddenGraph d).Adj x y ↔
      ((x.val = 0 ∧ (y.val = 1 ∨ y.val = 2)) ∨
        (y.val = 0 ∧ (x.val = 1 ∨ x.val = 2))) ∨
      (3 ≤ x.val ∧ 3 ≤ y.val ∧
        ((x.val % 2 = 1 ∧ y.val = x.val + 1) ∨
          (y.val % 2 = 1 ∧ x.val = y.val + 1))) := by
  rw [gadgetForbiddenGraph_adj_iff,
    ite_eq_right_iff.mpr fun h ↦ absurd ho (Nat.not_odd_iff_even.mpr h)]

/-- The distinguished vertices `0` and `1` are non-adjacent in `W_d`. -/
theorem not_gadgetGraph_adj_distinguished_second {d : ℕ} (hd : 2 ≤ d) :
    ¬ (gadgetGraph d).Adj (gadgetDistinguished d) (gadgetSecond d hd) := by
  rw [gadgetGraph_adj_iff, not_and, not_not]
  intro _
  by_cases he : Even d
  · rw [gadgetForbiddenGraph_adj_of_even he]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [gadgetForbiddenGraph_adj_of_odd (Nat.not_even_iff_odd.mp he)]
    exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)

/-- The forbidden graph `F` is triangle-free. -/
theorem gadgetForbiddenGraph_cliqueFree_three (d : ℕ) :
    (gadgetForbiddenGraph d).CliqueFree 3 := by
  intro t ht
  obtain ⟨hclique, hcard⟩ := ht
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
  have h1 : (gadgetForbiddenGraph d).Adj a b := hclique (by simp) (by simp) hab
  have h2 : (gadgetForbiddenGraph d).Adj b c := hclique (by simp) (by simp) hbc
  have h3 : (gadgetForbiddenGraph d).Adj c a := hclique (by simp) (by simp) hac.symm
  have h1v : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have h2v : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  have h3v : c.val ≠ a.val := Fin.val_ne_of_ne hac.symm
  by_cases he : Even d
  · rw [gadgetForbiddenGraph_adj_of_even he] at h1 h2 h3
    omega
  · rw [gadgetForbiddenGraph_adj_of_odd (Nat.not_even_iff_odd.mp he)] at h1 h2 h3
    omega

private lemma neighborFinset_forbidden_even_zero {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    (gadgetForbiddenGraph d).neighborFinset (gadgetDistinguished d) =
      {gadgetSecond d hd} := by
  ext y
  rw [mem_neighborFinset, Finset.mem_singleton, gadgetForbiddenGraph_adj_of_even he,
    gadgetDistinguished_val, Fin.ext_iff, gadgetSecond_val]
  omega

private lemma neighborFinset_forbidden_even_one {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    (gadgetForbiddenGraph d).neighborFinset (gadgetSecond d hd) =
      {gadgetDistinguished d} := by
  ext y
  rw [mem_neighborFinset, Finset.mem_singleton, gadgetForbiddenGraph_adj_of_even he,
    gadgetSecond_val, Fin.ext_iff, gadgetDistinguished_val]
  omega

private lemma neighborFinset_forbidden_even_ne {d : ℕ} (hd : 2 ≤ d) (he : Even d)
    {x : Fin (gadgetOrder d)} (hx0 : x ≠ gadgetDistinguished d)
    (hx1 : x ≠ gadgetSecond d hd) :
    (gadgetForbiddenGraph d).neighborFinset x = ∅ := by
  ext y
  rw [mem_neighborFinset, gadgetForbiddenGraph_adj_of_even he]
  have h0 : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
  have h1 : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h)
  simp only [Finset.notMem_empty, iff_false]
  omega

private lemma odd_ge_one {d : ℕ} (ho : Odd d) : 1 ≤ d := by
  obtain ⟨k, rfl⟩ := ho
  omega

private lemma neighborFinset_forbidden_odd_zero {d : ℕ} (ho : Odd d) :
    (gadgetForbiddenGraph d).neighborFinset (gadgetDistinguished d) =
      {⟨1, lt_of_lt_of_eq (by have := odd_ge_one ho; omega) (gadgetOrder_of_odd ho).symm⟩,
       ⟨2, lt_of_lt_of_eq (by have := odd_ge_one ho; omega) (gadgetOrder_of_odd ho).symm⟩} := by
  ext y
  rw [mem_neighborFinset, gadgetForbiddenGraph_adj_of_odd ho, gadgetDistinguished_val,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
  dsimp
  omega

private lemma gadgetForbiddenGraph_degree_of_odd_ne {d : ℕ} (ho : Odd d)
    {x : Fin (gadgetOrder d)} (hx0 : x ≠ gadgetDistinguished d) :
    (gadgetForbiddenGraph d).degree x = 1 := by
  have hx0v : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
  by_cases hx12 : x.val = 1 ∨ x.val = 2
  · have hnf : (gadgetForbiddenGraph d).neighborFinset x = {gadgetDistinguished d} := by
      ext y
      rw [mem_neighborFinset, Finset.mem_singleton, gadgetForbiddenGraph_adj_of_odd ho,
        Fin.ext_iff, gadgetDistinguished_val]
      omega
    rw [degree, hnf, Finset.card_singleton]
  · have hx3 : 3 ≤ x.val := by omega
    by_cases hpar : x.val % 2 = 1
    · have hlt : x.val + 1 < gadgetOrder d := by
        have hxlt : x.val < d + 2 := lt_of_lt_of_eq x.isLt (gadgetOrder_of_odd ho)
        have hodd : (d + 2) % 2 = 1 := by
          have := Nat.odd_iff.mp ho
          omega
        exact lt_of_lt_of_eq (by omega) (gadgetOrder_of_odd ho).symm
      let y : Fin (gadgetOrder d) := ⟨x.val + 1, hlt⟩
      have hnf : (gadgetForbiddenGraph d).neighborFinset x = {y} := by
        ext z
        rw [mem_neighborFinset, Finset.mem_singleton, gadgetForbiddenGraph_adj_of_odd ho,
          Fin.ext_iff]
        dsimp [y]
        omega
      rw [degree, hnf, Finset.card_singleton]
    · have hlt : x.val - 1 < gadgetOrder d := by omega
      let y : Fin (gadgetOrder d) := ⟨x.val - 1, hlt⟩
      have hnf : (gadgetForbiddenGraph d).neighborFinset x = {y} := by
        ext z
        rw [mem_neighborFinset, Finset.mem_singleton, gadgetForbiddenGraph_adj_of_odd ho,
          Fin.ext_iff]
        dsimp [y]
        omega
      rw [degree, hnf, Finset.card_singleton]

/-- Every vertex of the forbidden graph `F` has degree at most `2`. -/
theorem gadgetForbiddenGraph_degree_le_two (d : ℕ) (x : Fin (gadgetOrder d)) :
    (gadgetForbiddenGraph d).degree x ≤ 2 := by
  by_cases he : Even d
  · have hle1 : (gadgetForbiddenGraph d).degree x ≤ 1 := by
      rw [degree, Finset.card_le_one]
      intro a ha b hb
      rw [mem_neighborFinset, gadgetForbiddenGraph_adj_of_even he] at ha hb
      exact Fin.ext (by omega)
    omega
  · have ho : Odd d := Nat.not_even_iff_odd.mp he
    by_cases hx0 : x = gadgetDistinguished d
    · subst hx0
      rw [degree, neighborFinset_forbidden_odd_zero ho]
      exact Finset.card_le_two
    · rw [gadgetForbiddenGraph_degree_of_odd_ne ho hx0]
      omega

private lemma degree_gadgetGraph_eq (d : ℕ) (x : Fin (gadgetOrder d)) :
    (gadgetGraph d).degree x = gadgetOrder d - 1 - (gadgetForbiddenGraph d).degree x := by
  have h : (gadgetGraph d).degree x = ((gadgetForbiddenGraph d)ᶜ).degree x := by
    simp only [← card_neighborSet_eq_degree]
    exact Fintype.card_congr
      (Equiv.refl ((gadgetGraph d).neighborSet x) :
        (gadgetGraph d).neighborSet x ≃ ((gadgetForbiddenGraph d)ᶜ).neighborSet x)
  rw [h, degree_compl, Fintype.card_fin]

/-- The distinguished vertex `0` has degree `d - 1` in `W_d` whenever `2 ≤ d`. -/
theorem degree_gadgetGraph_distinguished {d : ℕ} (hd : 2 ≤ d) :
    (gadgetGraph d).degree (gadgetDistinguished d) = d - 1 := by
  rw [degree_gadgetGraph_eq]
  by_cases he : Even d
  · have hord := gadgetOrder_of_even he
    have hdeg : (gadgetForbiddenGraph d).degree (gadgetDistinguished d) = 1 := by
      rw [degree, neighborFinset_forbidden_even_zero hd he, Finset.card_singleton]
    omega
  · have ho : Odd d := Nat.not_even_iff_odd.mp he
    have hord := gadgetOrder_of_odd ho
    have hdeg : (gadgetForbiddenGraph d).degree (gadgetDistinguished d) = 2 := by
      rw [degree, neighborFinset_forbidden_odd_zero ho, Finset.card_pair (by simp [Fin.ext_iff])]
    omega

/-- For even `d ≥ 2`, the second distinguished vertex `1` has degree `d - 1` in `W_d`. -/
theorem degree_gadgetGraph_second_of_even {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    (gadgetGraph d).degree (gadgetSecond d hd) = d - 1 := by
  rw [degree_gadgetGraph_eq]
  have hord := gadgetOrder_of_even he
  have hdeg : (gadgetForbiddenGraph d).degree (gadgetSecond d hd) = 1 := by
    rw [degree, neighborFinset_forbidden_even_one hd he, Finset.card_singleton]
  omega

/-- For even `d ≥ 2`, every vertex of `W_d` distinct from `0` and `1` has degree `d`. -/
theorem degree_gadgetGraph_eq_of_even {d : ℕ} (hd : 2 ≤ d) (he : Even d)
    {x : Fin (gadgetOrder d)} (hx0 : x ≠ gadgetDistinguished d)
    (hx1 : x ≠ gadgetSecond d hd) :
    (gadgetGraph d).degree x = d := by
  rw [degree_gadgetGraph_eq]
  have hord := gadgetOrder_of_even he
  have hdeg : (gadgetForbiddenGraph d).degree x = 0 := by
    rw [degree, neighborFinset_forbidden_even_ne hd he hx0 hx1, Finset.card_empty]
  omega

/-- For odd `d ≥ 3`, every vertex of `W_d` distinct from `0` has degree `d`. -/
theorem degree_gadgetGraph_eq_of_odd {d : ℕ} (hd : 3 ≤ d) (ho : Odd d)
    {x : Fin (gadgetOrder d)} (hx0 : x ≠ gadgetDistinguished d) :
    (gadgetGraph d).degree x = d := by
  rw [degree_gadgetGraph_eq]
  have hord := gadgetOrder_of_odd ho
  have hdeg := gadgetForbiddenGraph_degree_of_odd_ne ho hx0
  omega

/-- For every `d ≥ 5`, the dense gadget graph `W_d` is connected. -/
theorem gadgetGraph_connected {d : ℕ} (hd : 5 ≤ d) : (gadgetGraph d).Connected := by
  have : Nonempty (Fin (gadgetOrder d)) := ⟨gadgetDistinguished d⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    rfl
  by_cases hadj : (gadgetGraph d).Adj u v
  · exact hadj.reachable
  have hforb : (gadgetForbiddenGraph d).Adj u v := by
    rw [gadgetGraph_adj_iff, not_and, not_not] at hadj
    exact hadj huv
  let bad : Finset (Fin (gadgetOrder d)) :=
    (gadgetForbiddenGraph d).neighborFinset u ∪
      (gadgetForbiddenGraph d).neighborFinset v
  have hbad_card : bad.card ≤ 4 := by
    calc
      bad.card ≤ ((gadgetForbiddenGraph d).neighborFinset u).card +
          ((gadgetForbiddenGraph d).neighborFinset v).card :=
        Finset.card_union_le _ _
      _ = (gadgetForbiddenGraph d).degree u + (gadgetForbiddenGraph d).degree v := rfl
      _ ≤ 2 + 2 :=
        Nat.add_le_add (gadgetForbiddenGraph_degree_le_two d u)
          (gadgetForbiddenGraph_degree_le_two d v)
      _ = 4 := rfl
  have horder : 6 ≤ gadgetOrder d := by
    by_cases he : Even d
    · rw [gadgetOrder_of_even he]
      omega
    · rw [gadgetOrder_of_odd (Nat.not_even_iff_odd.mp he)]
      omega
  have hpos : 0 < (Finset.univ \ bad).card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (gadgetOrder d))) bad
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hw_not : w ∉ bad := (Finset.mem_sdiff.mp hw).2
  have hwu : ¬ (gadgetForbiddenGraph d).Adj u w := fun h ↦
    hw_not (Finset.mem_union_left _ ((mem_neighborFinset _ _ _).mpr h))
  have hwv : ¬ (gadgetForbiddenGraph d).Adj w v := fun h ↦
    hw_not (Finset.mem_union_right _ ((mem_neighborFinset _ _ _).mpr h.symm))
  have hne_uw : u ≠ w := by
    rintro rfl
    exact hw_not (Finset.mem_union_right _ ((mem_neighborFinset _ _ _).mpr hforb.symm))
  have hne_wv : w ≠ v := by
    rintro rfl
    exact hw_not (Finset.mem_union_left _ ((mem_neighborFinset _ _ _).mpr hforb))
  exact (gadgetGraph_adj_iff.mpr ⟨hne_uw, hwu⟩).reachable.trans
    (gadgetGraph_adj_iff.mpr ⟨hne_wv, hwv⟩).reachable

end GadgetAPI

section GadgetLemma

private lemma fin_gadgetOrder_card_even {d : ℕ} (he : Even d) :
    (Finset.univ : Finset (Fin (gadgetOrder d))).card = d + 1 :=
  (Finset.card_univ.trans (Fintype.card_fin _)).trans (gadgetOrder_of_even he)

private lemma fin_gadgetOrder_card_odd {d : ℕ} (ho : Odd d) :
    (Finset.univ : Finset (Fin (gadgetOrder d))).card = d + 2 :=
  (Finset.card_univ.trans (Fintype.card_fin _)).trans (gadgetOrder_of_odd ho)

private lemma ncard_inter_eq_finset_card {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {W A : Set V} {e : G.induce W ≃g gadgetGraph d} {S : Finset (Fin (gadgetOrder d))}
    (hSA : ∀ u : Fin (gadgetOrder d), u ∈ S ↔ (e.symm u : V) ∈ A) :
    (A ∩ W).ncard = S.card := by
  classical
  rw [← Set.ncard_coe_finset S]
  refine Set.ncard_congr (fun v hv ↦ e ⟨v, hv.2⟩) (fun v hv ↦ ?_)
    (fun u v hu hv h ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_coe, hSA]
    rw [e.symm_apply_apply]
    exact hv.1
  · exact congrArg Subtype.val (e.injective h)
  · exact ⟨(e.symm u : V), ⟨(hSA u).mp hu, (e.symm u).prop⟩, e.apply_symm_apply u⟩

private lemma ncard_triangleVertices_inter_eq {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {W A : Set V} (e : G.induce W ≃g gadgetGraph d) {S : Finset (Fin (gadgetOrder d))}
    (hSA : ∀ u : Fin (gadgetOrder d), u ∈ S ↔ (e.symm u : V) ∈ A) :
    (triangleVertices G (A ∩ W)).ncard =
      (triangleVertices (gadgetGraph d) (S : Set (Fin (gadgetOrder d)))).ncard := by
  refine Set.ncard_congr (fun v hv ↦ e ⟨v, hv.1.2⟩) (fun v hv ↦ ?_)
    (fun u v hu hv h ↦ ?_) (fun u hu ↦ ?_)
  · obtain ⟨⟨hvA, hvW⟩, x, ⟨hxA, hxW⟩, y, ⟨hyA, hyW⟩, hvx, hxy, hyv⟩ := hv
    refine ⟨?_, e ⟨x, hxW⟩, ?_, e ⟨y, hyW⟩, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_coe, hSA]
      change (e.symm (e ⟨v, hvW⟩) : V) ∈ A
      rw [e.symm_apply_apply]
      exact hvA
    · simp only [Finset.mem_coe, hSA]
      rw [e.symm_apply_apply]
      exact hxA
    · simp only [Finset.mem_coe, hSA]
      rw [e.symm_apply_apply]
      exact hyA
    · exact (e.map_adj_iff (v := ⟨v, hvW⟩) (w := ⟨x, hxW⟩)).mpr hvx
    · exact (e.map_adj_iff (v := ⟨x, hxW⟩) (w := ⟨y, hyW⟩)).mpr hxy
    · exact (e.map_adj_iff (v := ⟨y, hyW⟩) (w := ⟨v, hvW⟩)).mpr hyv
  · exact congrArg Subtype.val (e.injective h)
  · obtain ⟨huS, x, hxS, y, hyS, hux, hxy, hyu⟩ := hu
    refine ⟨(e.symm u : V), ?_, e.apply_symm_apply u⟩
    refine ⟨⟨(hSA u).mp huS, (e.symm u).prop⟩, (e.symm x : V),
      ⟨(hSA x).mp hxS, (e.symm x).prop⟩, (e.symm y : V),
      ⟨(hSA y).mp hyS, (e.symm y).prop⟩, ?_, ?_, ?_⟩
    · exact (e.symm.map_adj_iff (v := u) (w := x)).mpr hux
    · exact (e.symm.map_adj_iff (v := x) (w := y)).mpr hxy
    · exact (e.symm.map_adj_iff (v := y) (w := u)).mpr hyu

private lemma exists_adj_of_three_mem {d : ℕ} {N : Finset (Fin (gadgetOrder d))}
    (hcard : 3 ≤ N.card) :
    ∃ x ∈ N, ∃ y ∈ N, (gadgetGraph d).Adj x y := by
  obtain ⟨t, htN, ht3⟩ := Finset.exists_subset_card_eq hcard
  rw [Finset.card_eq_three] at ht3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := ht3
  have hx : x ∈ N := htN (by simp)
  have hy : y ∈ N := htN (by simp)
  have hz : z ∈ N := htN (by simp)
  by_cases h1 : ¬ (gadgetForbiddenGraph d).Adj x y
  · exact ⟨x, hx, y, hy, gadgetGraph_adj_iff.mpr ⟨hxy, h1⟩⟩
  by_cases h2 : ¬ (gadgetForbiddenGraph d).Adj y z
  · exact ⟨y, hy, z, hz, gadgetGraph_adj_iff.mpr ⟨hyz, h2⟩⟩
  by_cases h3 : ¬ (gadgetForbiddenGraph d).Adj z x
  · exact ⟨z, hz, x, hx, gadgetGraph_adj_iff.mpr ⟨hxz.symm, h3⟩⟩
  rw [not_not] at h1 h2 h3
  exfalso
  refine gadgetForbiddenGraph_cliqueFree_three d {x, y, z} ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact h1
    · exact h3.symm
    · exact h1.symm
    · exact absurd rfl hab
    · exact h2
    · exact h3
    · exact h2.symm
    · exact absurd rfl hab
  · rw [Finset.card_eq_three]
    exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩

private lemma mem_triangleVertices_of_three_le_filter {d : ℕ}
    {S : Finset (Fin (gadgetOrder d))} {v : Fin (gadgetOrder d)} (hv : v ∈ S)
    (hN : 3 ≤ (S.filter (fun w ↦ (gadgetGraph d).Adj v w)).card) :
    v ∈ triangleVertices (gadgetGraph d) (S : Set (Fin (gadgetOrder d))) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_of_three_mem hN
  rw [Finset.mem_filter] at hx hy
  exact ⟨hv, x, hx.1, y, hy.1, hx.2, hxy, hy.2.symm⟩

private lemma sdiff_filter_adj_subset {d : ℕ} (S : Finset (Fin (gadgetOrder d)))
    (v : Fin (gadgetOrder d)) :
    S \ S.filter (fun w ↦ (gadgetGraph d).Adj v w) ⊆
      insert v ((gadgetForbiddenGraph d).neighborFinset v) := by
  intro w hw
  rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hw
  rw [Finset.mem_insert, mem_neighborFinset]
  by_cases hvw : w = v
  · exact Or.inl hvw
  · exact Or.inr (by
      have h := gadgetGraph_adj_iff.not.mp (hw.2 hw.1)
      push Not at h
      exact h (Ne.symm hvw))

private lemma card_filter_adj_ge {d : ℕ} (S : Finset (Fin (gadgetOrder d)))
    (v : Fin (gadgetOrder d)) :
    S.card ≤ (S.filter (fun w ↦ (gadgetGraph d).Adj v w)).card +
      (gadgetForbiddenGraph d).degree v + 1 := by
  have hsdiff :
      (S \ S.filter (fun w ↦ (gadgetGraph d).Adj v w)).card ≤
        (gadgetForbiddenGraph d).degree v + 1 :=
    (Finset.card_le_card (sdiff_filter_adj_subset S v)).trans (Finset.card_insert_le _ _)
  have hsplit := Finset.card_sdiff_add_card_inter S (S.filter (fun w ↦ (gadgetGraph d).Adj v w))
  rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hsplit
  omega

private lemma triangleVertices_eq_of_six_le {d : ℕ} {S : Finset (Fin (gadgetOrder d))}
    (hS : 6 ≤ S.card) :
    triangleVertices (gadgetGraph d) (S : Set (Fin (gadgetOrder d))) =
      (S : Set (Fin (gadgetOrder d))) := by
  refine Set.Subset.antisymm (triangleVertices_subset _ _) fun v hv ↦ ?_
  have h1 := card_filter_adj_ge S v
  have h2 := gadgetForbiddenGraph_degree_le_two d v
  exact mem_triangleVertices_of_three_le_filter hv (by omega)

private lemma triangleVertices_eq_of_even_four_le {d : ℕ} (he : Even d)
    {S : Finset (Fin (gadgetOrder d))} (hS : 4 ≤ S.card) :
    triangleVertices (gadgetGraph d) (S : Set (Fin (gadgetOrder d))) =
      (S : Set (Fin (gadgetOrder d))) := by
  refine Set.Subset.antisymm (triangleVertices_subset _ _) fun v hv ↦ ?_
  let N := S.filter (fun w ↦ (gadgetGraph d).Adj v w)
  by_cases hv01 : v.val = 0 ∨ v.val = 1
  · have hdeg1 : (gadgetForbiddenGraph d).degree v ≤ 1 := by
      rw [degree, Finset.card_le_one]
      intro a ha b hb
      rw [mem_neighborFinset, gadgetForbiddenGraph_adj_of_even he] at ha hb
      exact Fin.ext (by omega)
    have h1 := card_filter_adj_ge S v
    have hN_gt : 1 < N.card := by
      dsimp [N]
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hN_gt
    rw [Finset.mem_filter] at hx hy
    have hnforb : ¬ (gadgetForbiddenGraph d).Adj x y := by
      have hxnf := (gadgetGraph_adj_iff.mp hx.2).2
      have hynf := (gadgetGraph_adj_iff.mp hy.2).2
      have hxv : x.val ≠ v.val := Fin.val_ne_of_ne hx.2.ne.symm
      have hyv : y.val ≠ v.val := Fin.val_ne_of_ne hy.2.ne.symm
      rw [gadgetForbiddenGraph_adj_of_even he] at hxnf hynf ⊢
      omega
    exact ⟨hv, x, hx.1, y, hy.1, hx.2, gadgetGraph_adj_iff.mpr ⟨hxy, hnforb⟩, hy.2.symm⟩
  · have hN_eq : N = S.erase v := by
      ext w
      rw [Finset.mem_filter, Finset.mem_erase, gadgetGraph_adj_iff]
      refine ⟨fun ⟨hwS, hvw, _⟩ ↦ ⟨hvw.symm, hwS⟩, fun ⟨hwv, hwS⟩ ↦ ⟨hwS, hwv.symm, ?_⟩⟩
      rw [gadgetForbiddenGraph_adj_of_even he]
      omega
    have hN_card : 3 ≤ N.card := by
      rw [hN_eq, Finset.card_erase_of_mem hv]
      omega
    exact mem_triangleVertices_of_three_le_filter hv hN_card

private lemma not_gadgetGraph_adj_of_div2 {d : ℕ} (ho : Odd d)
    {a b : Fin (gadgetOrder d)} (ha : 3 ≤ a.val) (hb : 3 ≤ b.val) (hab : a ≠ b)
    (hdiv : (a.val - 3) / 2 = (b.val - 3) / 2) :
    ¬ (gadgetGraph d).Adj a b := by
  rw [gadgetGraph_adj_iff, not_and, not_not, gadgetForbiddenGraph_adj_of_odd ho]
  intro _
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
  exact Or.inr ⟨ha, hb, by omega⟩

private lemma triangleVertices_empty_of_ge3_ne {d : ℕ} (ho : Odd d)
    (T : Finset (Fin (gadgetOrder d))) (k₀ : ℕ) (hk₀ : k₀ < 3)
    (hT : ∀ x ∈ T, 3 ≤ x.val ∧ (x.val - 3) / 2 < 3 ∧ (x.val - 3) / 2 ≠ k₀) :
    triangleVertices (gadgetGraph d) (T : Set (Fin (gadgetOrder d))) = ∅ := by
  ext a
  simp only [mem_triangleVertices_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro haT ⟨b, hbT, c, hcT, hab, hbc, hca⟩
  obtain ⟨ha3, ha_lt, ha_ne⟩ := hT a haT
  obtain ⟨hb3, hb_lt, hb_ne⟩ := hT b hbT
  obtain ⟨hc3, hc_lt, hc_ne⟩ := hT c hcT
  set ka := (a.val - 3) / 2
  set kb := (b.val - 3) / 2
  set kc := (c.val - 3) / 2
  have hpair : ka = kb ∨ kb = kc ∨ kc = ka := by omega
  rcases hpair with h1 | h2 | h3
  · exact not_gadgetGraph_adj_of_div2 ho ha3 hb3 hab.ne h1 hab
  · exact not_gadgetGraph_adj_of_div2 ho hb3 hc3 hbc.ne h2 hbc
  · exact not_gadgetGraph_adj_of_div2 ho hc3 ha3 hca.ne h3 hca

private lemma adj_gadgetGraph_of_val_one_two {d : ℕ} (ho : Odd d)
    {x y : Fin (gadgetOrder d)} (hx : x.val = 1 ∨ x.val = 2) (hy : 1 ≤ y.val)
    (hxy : x ≠ y) :
    (gadgetGraph d).Adj x y := by
  rw [gadgetGraph_adj_iff, gadgetForbiddenGraph_adj_of_odd ho]
  exact ⟨hxy, by omega⟩

private lemma contradiction_d7_five {S : Finset (Fin (gadgetOrder 7))}
    (hS_card : S.card = 5)
    (htri_eq : (triangleVertices (gadgetGraph 7) (S : Set (Fin (gadgetOrder 7)))).ncard =
      (triangleVertices (gadgetGraph 7)
        ((Finset.univ \ S : Finset (Fin (gadgetOrder 7))) : Set (Fin (gadgetOrder 7)))).ncard) :
    False := by
  let T := Finset.univ \ S
  have huniv9 := fin_gadgetOrder_card_odd (by decide : Odd 7)
  have hT_card : T.card = 4 := by
    have h := Finset.card_sdiff_add_card_inter Finset.univ S
    rw [Finset.univ_inter, huniv9, hS_card] at h
    dsimp [T]
    omega
  have htau_lt : ∃ v ∈ S,
      v ∉ triangleVertices (gadgetGraph 7) (S : Set (Fin (gadgetOrder 7))) := by
    by_contra h
    push Not at h
    have h5 : 5 ≤ (triangleVertices (gadgetGraph 7) (S : Set (Fin (gadgetOrder 7)))).ncard := by
      rw [← hS_card, ← Set.ncard_coe_finset S]
      exact Set.ncard_le_ncard h ((Finset.finite_toSet S).subset (triangleVertices_subset _ _))
    have h4 : (triangleVertices (gadgetGraph 7) (T : Set (Fin (gadgetOrder 7)))).ncard ≤ 4 := by
      rw [← hT_card, ← Set.ncard_coe_finset T]
      exact Set.ncard_le_ncard (triangleVertices_subset _ _) (Finset.finite_toSet T)
    dsimp [T] at h4
    omega
  obtain ⟨v, hvS, hv_not⟩ := htau_lt
  let N := S.filter (fun w ↦ (gadgetGraph 7).Adj v w)
  have hN_lt : N.card < 3 := by
    by_contra h
    dsimp [N] at h
    exact hv_not (mem_triangleVertices_of_three_le_filter hvS (by omega))
  have hN_ge := card_filter_adj_ge S v
  have hdeg_le2 := gadgetForbiddenGraph_degree_le_two 7 v
  have hdeg2 : (gadgetForbiddenGraph 7).degree v = 2 := by
    dsimp [N] at hN_lt
    omega
  have hv0 : v = gadgetDistinguished 7 := by
    by_contra hne
    have := gadgetForbiddenGraph_degree_of_odd_ne (by decide : Odd 7) hne
    omega
  have hsub := sdiff_filter_adj_subset S v
  have hsdiff_card : (S \ N).card = 3 := by
    have hsplit := Finset.card_sdiff_add_card_inter S N
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hsplit
    dsimp [N] at hN_lt
    omega
  have hfn_sub : (gadgetForbiddenGraph 7).neighborFinset v ⊆ S := by
    have hcard_ins : (insert v ((gadgetForbiddenGraph 7).neighborFinset v)).card = 3 := by
      rw [Finset.card_insert_of_notMem (notMem_neighborFinset_self _ _), ← degree, hdeg2]
    have heq : S \ N = insert v ((gadgetForbiddenGraph 7).neighborFinset v) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro w hw
    have hw_ins : w ∈ insert v ((gadgetForbiddenGraph 7).neighborFinset v) :=
      Finset.mem_insert_of_mem hw
    rw [← heq, Finset.mem_sdiff] at hw_ins
    exact hw_ins.1
  let v1 : Fin (gadgetOrder 7) :=
    ⟨1, lt_of_lt_of_eq (by omega) (gadgetOrder_of_odd (by decide : Odd 7)).symm⟩
  let v2 : Fin (gadgetOrder 7) :=
    ⟨2, lt_of_lt_of_eq (by omega) (gadgetOrder_of_odd (by decide : Odd 7)).symm⟩
  have h1S : v1 ∈ S :=
    hfn_sub (by rw [hv0, neighborFinset_forbidden_odd_zero (by decide)]; simp [v1])
  have h2S : v2 ∈ S :=
    hfn_sub (by rw [hv0, neighborFinset_forbidden_odd_zero (by decide)]; simp [v2])
  have hN_gt : 1 < N.card := by
    dsimp [N] at hN_lt ⊢
    omega
  obtain ⟨r, hrN, r', hr'N, hrr'⟩ := Finset.one_lt_card.mp hN_gt
  have hrS : r ∈ S := (Finset.mem_filter.mp hrN).1
  have hr'S : r' ∈ S := (Finset.mem_filter.mp hr'N).1
  have hr_forb : (gadgetForbiddenGraph 7).Adj r r' := by
    by_contra hnf
    exact hv_not ⟨hvS, r, hrS, r', hr'S, (Finset.mem_filter.mp hrN).2,
      gadgetGraph_adj_iff.mpr ⟨hrr', hnf⟩, (Finset.mem_filter.mp hr'N).2.symm⟩
  have hr_ge3 : 3 ≤ r.val := by
    have hvr := (Finset.mem_filter.mp hrN).2
    rw [hv0, gadgetGraph_adj_iff, gadgetForbiddenGraph_adj_of_odd (by decide : Odd 7)] at hvr
    have hne : r.val ≠ 0 := fun h ↦ hvr.1 (Fin.ext h.symm)
    dsimp [gadgetDistinguished] at hvr
    omega
  have hr'_ge3 : 3 ≤ r'.val := by
    have hvr' := (Finset.mem_filter.mp hr'N).2
    rw [hv0, gadgetGraph_adj_iff, gadgetForbiddenGraph_adj_of_odd (by decide : Odd 7)] at hvr'
    have hne : r'.val ≠ 0 := fun h ↦ hvr'.1 (Fin.ext h.symm)
    dsimp [gadgetDistinguished] at hvr'
    omega
  have h12 : (gadgetGraph 7).Adj v1 v2 :=
    adj_gadgetGraph_of_val_one_two (by decide) (Or.inl rfl) (by dsimp [v2]; omega)
      (Fin.ne_of_val_ne (by dsimp [v1, v2]; omega))
  have h1r : (gadgetGraph 7).Adj v1 r :=
    adj_gadgetGraph_of_val_one_two (by decide) (Or.inl rfl) (by omega)
      (Fin.ne_of_val_ne (by dsimp [v1]; omega))
  have h2r : (gadgetGraph 7).Adj v2 r :=
    adj_gadgetGraph_of_val_one_two (by decide) (Or.inr rfl) (by omega)
      (Fin.ne_of_val_ne (by dsimp [v2]; omega))
  have h1r' : (gadgetGraph 7).Adj v1 r' :=
    adj_gadgetGraph_of_val_one_two (by decide) (Or.inl rfl) (by omega)
      (Fin.ne_of_val_ne (by dsimp [v1]; omega))
  have h2r' : (gadgetGraph 7).Adj v2 r' :=
    adj_gadgetGraph_of_val_one_two (by decide) (Or.inr rfl) (by omega)
      (Fin.ne_of_val_ne (by dsimp [v2]; omega))
  have hsub_tau : (({v1, v2, r, r'} : Finset (Fin (gadgetOrder 7))) : Set _) ⊆
      triangleVertices (gadgetGraph 7) (S : Set (Fin (gadgetOrder 7))) := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨h1S, v2, h2S, r, hrS, h12, h2r, h1r.symm⟩
    · exact ⟨h2S, r, hrS, v1, h1S, h2r, h1r.symm, h12⟩
    · exact ⟨hrS, v1, h1S, v2, h2S, h1r.symm, h12, h2r⟩
    · exact ⟨hr'S, v1, h1S, v2, h2S, h1r'.symm, h12, h2r'⟩
  have hcard4 : ({v1, v2, r, r'} : Finset (Fin (gadgetOrder 7))).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hrr']
    · simp [h2r.ne, h2r'.ne]
    · simp [h1r.ne, h1r'.ne, h12.ne]
  have htau_S_ge4 :
      4 ≤ (triangleVertices (gadgetGraph 7) (S : Set (Fin (gadgetOrder 7)))).ncard := by
    rw [← hcard4, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub_tau
  have htau_T_empty :
      triangleVertices (gadgetGraph 7) (T : Set (Fin (gadgetOrder 7))) = ∅ := by
    have hr_lt9 : r.val < 9 := lt_of_lt_of_eq r.isLt (gadgetOrder_of_odd (by decide : Odd 7))
    refine triangleVertices_empty_of_ge3_ne (by decide : Odd 7) T ((r.val - 3) / 2)
      (by omega) fun x hxT ↦ ?_
    have hx_not : x ∉ S := (Finset.mem_sdiff.mp hxT).2
    have hx_lt9 : x.val < 9 := lt_of_lt_of_eq x.isLt (gadgetOrder_of_odd (by decide : Odd 7))
    have hx_ge3 : 3 ≤ x.val := by
      by_contra hlt
      have : x = gadgetDistinguished 7 ∨ x = v1 ∨ x = v2 := by
        rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
        dsimp [gadgetDistinguished, v1, v2]
        omega
      rcases this with rfl | rfl | rfl
      · exact hx_not (hv0 ▸ hvS)
      · exact hx_not h1S
      · exact hx_not h2S
    have hx_ne : (x.val - 3) / 2 ≠ (r.val - 3) / 2 := by
      intro heq
      rw [gadgetForbiddenGraph_adj_of_odd (by decide : Odd 7)] at hr_forb
      have hxr : x = r ∨ x = r' := by
        rw [Fin.ext_iff, Fin.ext_iff]
        omega
      rcases hxr with rfl | rfl <;> contradiction
    exact ⟨hx_ge3, by omega, hx_ne⟩
  rw [htau_T_empty, Set.ncard_empty] at htri_eq
  omega

private lemma contradiction_d5_five {S : Finset (Fin (gadgetOrder 5))}
    (hS_card : S.card = 5)
    (htri_empty :
      triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5))) = ∅) :
    False := by
  classical
  let H : SimpleGraph S := (gadgetGraph 5).induce (S : Set (Fin (gadgetOrder 5)))
  let F : SimpleGraph S := (gadgetForbiddenGraph 5).induce (S : Set (Fin (gadgetOrder 5)))
  have hcf : H.CliqueFree 3 := by
    intro t ht
    obtain ⟨hcl, hcard3⟩ := ht
    rw [Finset.card_eq_three] at hcard3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard3
    have hmem : a.1 ∈ triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5))) :=
      ⟨a.2, b.1, b.2, c.1, c.2, hcl (by simp) (by simp) hab,
        hcl (by simp) (by simp) hbc, hcl (by simp) (by simp) hac.symm⟩
    rw [htri_empty] at hmem
    exact hmem
  have hm_le : H.edgeFinset.card ≤ 6 := by
    have hle := hcf.card_edgeFinset_le
    rw [Fintype.card_coe, hS_card, turanNumber_two] at hle
    have h6 : (5 : ℕ) ^ 2 / 4 = 6 := rfl
    omega
  have hF5_deg_pos : ∀ u : Fin (gadgetOrder 5), 0 < (gadgetForbiddenGraph 5).degree u := by
    intro u
    by_cases hu0 : u = gadgetDistinguished 5
    · subst hu0
      rw [degree, neighborFinset_forbidden_odd_zero (by decide : Odd 5),
        Finset.card_pair (by simp [Fin.ext_iff])]
      omega
    · rw [gadgetForbiddenGraph_degree_of_odd_ne (by decide : Odd 5) hu0]
      omega
  have huniv7 := fin_gadgetOrder_card_odd (by decide : Odd 5)
  have hF5_edges : (gadgetForbiddenGraph 5).edgeFinset.card = 4 := by
    have hsum := sum_degrees_eq_twice_card_edges (gadgetForbiddenGraph 5)
    have hsum8 : ∑ u : Fin (gadgetOrder 5), (gadgetForbiddenGraph 5).degree u = 8 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (gadgetDistinguished 5))]
      have hd0 : (gadgetForbiddenGraph 5).degree (gadgetDistinguished 5) = 2 := by
        rw [degree, neighborFinset_forbidden_odd_zero (by decide : Odd 5),
          Finset.card_pair (by simp [Fin.ext_iff])]
      have hconst : ∑ u ∈ Finset.univ.erase (gadgetDistinguished 5),
          (gadgetForbiddenGraph 5).degree u = 6 := by
        rw [Finset.sum_congr rfl fun u hu ↦
          gadgetForbiddenGraph_degree_of_odd_ne (by decide : Odd 5) (Finset.mem_erase.mp hu).1,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), huniv7]
        rfl
      omega
    omega
  let T := Finset.univ \ S
  have hT_nonempty : T.Nonempty := by
    rw [← Finset.card_pos]
    have h := Finset.card_sdiff_add_card_inter Finset.univ S
    rw [Finset.univ_inter, huniv7, hS_card] at h
    dsimp [T]
    omega
  obtain ⟨t, htT⟩ := hT_nonempty
  obtain ⟨u, hu_adj⟩ :=
    (degree_pos_iff_exists_adj (gadgetForbiddenGraph 5) t).mp (hF5_deg_pos t)
  have hF_edges : F.edgeFinset.card ≤ 3 := by
    let φ : Sym2 S → Sym2 (Fin (gadgetOrder 5)) := Sym2.map Subtype.val
    have hφ_inj : Function.Injective φ := by
      intro e₁ e₂ heq
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
          change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Sym2.eq_iff]
            exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have himg_sub : F.edgeFinset.image φ ⊆
        (gadgetForbiddenGraph 5).edgeFinset.erase s(t, u) := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨e', he', rfl⟩ := he
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro heq
        have hmem_t : t ∈ φ e' := heq ▸ Sym2.mem_mk_left t u
        rw [Sym2.mem_map] at hmem_t
        obtain ⟨⟨x, hxS⟩, _, rfl⟩ := hmem_t
        exact (Finset.mem_sdiff.mp htT).2 hxS
      · induction e' using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset] at he' ⊢
          exact he'
    have hle := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ hφ_inj,
      Finset.card_erase_of_mem (mem_edgeFinset.mpr hu_adj), hF5_edges] at hle
    exact hle
  have hsum10 : H.edgeFinset.card + F.edgeFinset.card = 10 := by
    have hdisj : Disjoint H.edgeFinset F.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e heH heF
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset] at heH heF
        exact (gadgetGraph_adj_iff.mp heH).2 heF
    have hunion : H.edgeFinset ∪ F.edgeFinset = (⊤ : SimpleGraph S).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset, mem_edgeFinset]
        constructor
        · rintro (hH | hF)
          · exact fun h ↦ (gadgetGraph_adj_iff.mp hH).1 (congrArg Subtype.val h)
          · exact fun h ↦ (gadgetForbiddenGraph 5).ne_of_adj hF (congrArg Subtype.val h)
        · intro hne
          by_cases hforb : (gadgetForbiddenGraph 5).Adj x.1 y.1
          · exact Or.inr hforb
          · exact Or.inl (gadgetGraph_adj_iff.mpr ⟨fun h ↦ hne (Subtype.ext h), hforb⟩)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_coe, hS_card]
    rfl
  omega

private lemma contradiction_d5_four_pendant {S : Finset (Fin (gadgetOrder 5))}
    (hS_card : S.card = 4)
    (h0 : gadgetDistinguished 5 ∈ S)
    (h1 : (⟨1, lt_of_lt_of_eq (by omega)
      (gadgetOrder_of_odd (by decide : Odd 5)).symm⟩ : Fin (gadgetOrder 5)) ∈ S)
    (h2 : (⟨2, lt_of_lt_of_eq (by omega)
      (gadgetOrder_of_odd (by decide : Odd 5)).symm⟩ : Fin (gadgetOrder 5)) ∈ S)
    (htri_eq : (triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5)))).ncard =
      (triangleVertices (gadgetGraph 5)
        ((Finset.univ \ S : Finset (Fin (gadgetOrder 5))) : Set (Fin (gadgetOrder 5)))).ncard) :
    False := by
  let v1 : Fin (gadgetOrder 5) :=
    ⟨1, lt_of_lt_of_eq (by omega) (gadgetOrder_of_odd (by decide : Odd 5)).symm⟩
  let v2 : Fin (gadgetOrder 5) :=
    ⟨2, lt_of_lt_of_eq (by omega) (gadgetOrder_of_odd (by decide : Odd 5)).symm⟩
  have h01 : gadgetDistinguished 5 ≠ v1 := Fin.ne_of_val_ne (by simp [v1])
  have h02 : gadgetDistinguished 5 ≠ v2 := Fin.ne_of_val_ne (by simp [v2])
  have h12 : v1 ≠ v2 := Fin.ne_of_val_ne (by simp [v1, v2])
  have h3sub : ({gadgetDistinguished 5, v1, v2} : Finset (Fin (gadgetOrder 5))) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3card : ({gadgetDistinguished 5, v1, v2} : Finset (Fin (gadgetOrder 5))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hS_sdiff : (S \ {gadgetDistinguished 5, v1, v2}).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter S {gadgetDistinguished 5, v1, v2}
    rw [Finset.inter_eq_right.mpr h3sub, hS_card, h3card] at h
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS_sdiff
  have hxS : x ∈ S := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
  have hx_not : x ∉ ({gadgetDistinguished 5, v1, v2} : Finset (Fin (gadgetOrder 5))) :=
    (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
  have hx_ge3 : 3 ≤ x.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, gadgetDistinguished_val,
      not_or] at hx_not
    dsimp [v1, v2] at hx_not
    omega
  have hadj12 : (gadgetGraph 5).Adj v1 v2 :=
    adj_gadgetGraph_of_val_one_two (by decide) (Or.inl rfl) (by dsimp [v2]; omega) h12
  have hadj1x : (gadgetGraph 5).Adj v1 x :=
    adj_gadgetGraph_of_val_one_two (by decide) (Or.inl rfl) (by omega)
      (Fin.ne_of_val_ne (by dsimp [v1]; omega))
  have hadj2x : (gadgetGraph 5).Adj v2 x :=
    adj_gadgetGraph_of_val_one_two (by decide) (Or.inr rfl) (by omega)
      (Fin.ne_of_val_ne (by dsimp [v2]; omega))
  have htri_S : (({v1, v2, x} : Finset (Fin (gadgetOrder 5))) : Set _) ⊆
      triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5))) := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨h1, v2, h2, x, hxS, hadj12, hadj2x, hadj1x.symm⟩
    · exact ⟨h2, x, hxS, v1, h1, hadj2x, hadj1x.symm, hadj12⟩
    · exact ⟨hxS, v1, h1, v2, h2, hadj1x.symm, hadj12, hadj2x⟩
  have h3S : 3 ≤ (triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5)))).ncard := by
    have hcard : ({v1, v2, x} : Finset (Fin (gadgetOrder 5))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hadj2x.ne]
      simp [h12, hadj1x.ne]
    rw [← hcard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard htri_S
  have htau_T_empty :
      triangleVertices (gadgetGraph 5)
        ((Finset.univ \ S : Finset (Fin (gadgetOrder 5))) : Set (Fin (gadgetOrder 5))) = ∅ := by
    refine triangleVertices_empty_of_ge3_ne (by decide : Odd 5) (Finset.univ \ S) 2
      (by omega) fun a haT ↦ ?_
    have ha_not : a ∉ S := (Finset.mem_sdiff.mp haT).2
    have ha_lt7 : a.val < 7 := lt_of_lt_of_eq a.isLt (gadgetOrder_of_odd (by decide : Odd 5))
    have ha_ge3 : 3 ≤ a.val := by
      by_contra hlt
      have : a = gadgetDistinguished 5 ∨ a = v1 ∨ a = v2 := by
        rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
        dsimp [gadgetDistinguished, v1, v2]
        omega
      rcases this with rfl | rfl | rfl <;> contradiction
    exact ⟨ha_ge3, by omega, by omega⟩
  rw [htau_T_empty, Set.ncard_empty] at htri_eq
  omega

private lemma contradiction_d5_four_matching {V : Type*} {G : SimpleGraph V}
    (b : IsomorphicBisection G) {W : Set V} (hfinW : W.Finite) (e : G.induce W ≃g gadgetGraph 5)
    (hc4 : ∀ f : cycleGraph 4 ↪g G, Set.range f ⊆ W)
    {S : Finset (Fin (gadgetOrder 5))}
    (hS_fst : ∀ u : Fin (gadgetOrder 5), u ∈ S ↔ (e.symm u : V) ∈ b.fst)
    (hS_card : S.card = 4)
    (hb_snd_card : (b.snd ∩ W).ncard = 3)
    (huniq : ∀ u ∈ S, ∃! w ∈ S, (gadgetForbiddenGraph 5).Adj u w) :
    False := by
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨c, ⟨hcS, hac_forb⟩, hc_uniq⟩ := huniq a haS
  have hac_ne : a ≠ c := (gadgetForbiddenGraph 5).ne_of_adj hac_forb
  have hca_uniq : ∀ z ∈ S, (gadgetForbiddenGraph 5).Adj c z → z = a := by
    obtain ⟨a', ⟨_, hca'⟩, hc_u⟩ := huniq c hcS
    intro z hz hcz
    exact (hc_u z ⟨hz, hcz⟩).trans (hc_u a ⟨haS, hac_forb.symm⟩).symm
  have hS_sub_card : (S \ {a, c}).card = 2 := by
    have h := Finset.card_sdiff_add_card_inter S {a, c}
    have hsub : {a, c} ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_pair hac_ne, hS_card] at h
    omega
  obtain ⟨b0, hb0_mem⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {a, c}).card)
  have hb0S : b0 ∈ S := (Finset.mem_sdiff.mp hb0_mem).1
  have hb0_ne_ac : b0 ≠ a ∧ b0 ≠ c := by
    have hnot := (Finset.mem_sdiff.mp hb0_mem).2
    simpa [Finset.mem_insert, Finset.mem_singleton] using hnot
  obtain ⟨e0, ⟨he0S, hbe0_forb⟩, _⟩ := huniq b0 hb0S
  have hbe0_ne : b0 ≠ e0 := (gadgetForbiddenGraph 5).ne_of_adj hbe0_forb
  have he0_ne_a : e0 ≠ a := by
    intro heq
    exact hb0_ne_ac.2 (hc_uniq b0 ⟨hb0S, heq ▸ hbe0_forb.symm⟩)
  have he0_ne_c : e0 ≠ c := by
    intro heq
    exact hb0_ne_ac.1 (hca_uniq b0 hb0S (heq ▸ hbe0_forb.symm))
  have hpair_disj : a ≠ b0 ∧ a ≠ c ∧ a ≠ e0 ∧ b0 ≠ c ∧ b0 ≠ e0 ∧ c ≠ e0 :=
    ⟨hb0_ne_ac.1.symm, hac_ne, he0_ne_a.symm, hb0_ne_ac.2, hbe0_ne, he0_ne_c.symm⟩
  have hno_ab0 : ¬ (gadgetForbiddenGraph 5).Adj a b0 := fun h ↦
    hb0_ne_ac.2 (hc_uniq b0 ⟨hb0S, h⟩)
  have hno_b0c : ¬ (gadgetForbiddenGraph 5).Adj b0 c := fun h ↦
    hb0_ne_ac.1 (hca_uniq b0 hb0S h.symm)
  have hno_ce0 : ¬ (gadgetForbiddenGraph 5).Adj c e0 := fun h ↦
    he0_ne_a (hca_uniq e0 he0S h)
  have hno_e0a : ¬ (gadgetForbiddenGraph 5).Adj e0 a := fun h ↦
    he0_ne_c (hc_uniq e0 ⟨he0S, h.symm⟩)
  have hno_b0a : ¬ (gadgetForbiddenGraph 5).Adj b0 a := fun h ↦ hno_ab0 h.symm
  have hno_cb0 : ¬ (gadgetForbiddenGraph 5).Adj c b0 := fun h ↦ hno_b0c h.symm
  have hno_e0c : ¬ (gadgetForbiddenGraph 5).Adj e0 c := fun h ↦ hno_ce0 h.symm
  have hno_ae0 : ¬ (gadgetForbiddenGraph 5).Adj a e0 := fun h ↦ hno_e0a h.symm
  let seq : Fin 4 → Fin (gadgetOrder 5) := ![a, b0, c, e0]
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (dsimp [seq] at hij; simp [hpair_disj, Ne.symm] at hij)
  have hseq_mem : ∀ i : Fin 4, seq i ∈ S := by
    intro i
    fin_cases i <;> simp [seq, haS, hb0S, hcS, he0S]
  let fW : cycleGraph 4 ↪g gadgetGraph 5 :=
    ⟨⟨seq, hseq_inj⟩, by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
        | (rw [eq_false (by decide : ¬ (cycleGraph 4).Adj _ _), iff_false];
           simp [seq, gadgetGraph_adj_iff, hac_forb, hac_forb.symm,
             hbe0_forb, hbe0_forb.symm])
        | (rw [eq_true (by decide : (cycleGraph 4).Adj _ _), iff_true];
           simp [seq, gadgetGraph_adj_iff, hpair_disj, Ne.symm, hno_ab0, hno_b0c,
             hno_ce0, hno_e0a, hno_b0a, hno_cb0, hno_e0c, hno_ae0])⟩
  let fG : cycleGraph 4 ↪g G :=
    (SimpleGraph.Embedding.induce W).comp (e.symm.toEmbedding.comp fW)
  have hfG_fst : Set.range fG ⊆ b.fst := by
    rintro _ ⟨i, rfl⟩
    exact (hS_fst (fW i)).mp (hseq_mem i)
  obtain ⟨g, hg_snd⟩ := b.exists_cycleGraph_four_embedding_snd fG hfG_fst
  have hg_sub : Set.range g ⊆ b.snd ∩ W := Set.subset_inter hg_snd (hc4 g)
  have hcard4 : (Set.range g).ncard = 4 := by
    rw [Set.ncard_range_of_injective g.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle : 4 ≤ (b.snd ∩ W).ncard := by
    rw [← hcard4]
    exact Set.ncard_le_ncard hg_sub (hfinW.subset Set.inter_subset_right)
  omega

private lemma contradiction_d5_four {V : Type*} {G : SimpleGraph V}
    (b : IsomorphicBisection G) {W : Set V} (hfinW : W.Finite) (e : G.induce W ≃g gadgetGraph 5)
    (hc4 : ∀ f : cycleGraph 4 ↪g G, Set.range f ⊆ W)
    {S : Finset (Fin (gadgetOrder 5))}
    (hS_fst : ∀ u : Fin (gadgetOrder 5), u ∈ S ↔ (e.symm u : V) ∈ b.fst)
    (hS_card : S.card = 4)
    (hb_snd_card : (b.snd ∩ W).ncard = 3)
    (htri_eq : (triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5)))).ncard =
      (triangleVertices (gadgetGraph 5)
        ((Finset.univ \ S : Finset (Fin (gadgetOrder 5))) : Set (Fin (gadgetOrder 5)))).ncard) :
    False := by
  let v1 : Fin (gadgetOrder 5) :=
    ⟨1, lt_of_lt_of_eq (by omega) (gadgetOrder_of_odd (by decide : Odd 5)).symm⟩
  let v2 : Fin (gadgetOrder 5) :=
    ⟨2, lt_of_lt_of_eq (by omega) (gadgetOrder_of_odd (by decide : Odd 5)).symm⟩
  by_cases hpqz : gadgetDistinguished 5 ∈ S ∧ v1 ∈ S ∧ v2 ∈ S
  · exact contradiction_d5_four_pendant hS_card hpqz.1 hpqz.2.1 hpqz.2.2 htri_eq
  · classical
    let F : SimpleGraph S := (gadgetForbiddenGraph 5).induce (S : Set (Fin (gadgetOrder 5)))
    have hF_deg_le1 : ∀ x : S, F.degree x ≤ 1 := by
      intro x
      rw [degree, Finset.card_le_one]
      intro y hy z hz
      rw [mem_neighborFinset] at hy hz
      change (gadgetForbiddenGraph 5).Adj x.1 y.1 at hy
      change (gadgetForbiddenGraph 5).Adj x.1 z.1 at hz
      by_cases hx0 : x.1 = gadgetDistinguished 5
      · rw [hx0, gadgetForbiddenGraph_adj_of_odd (by decide : Odd 5), gadgetDistinguished_val]
          at hy hz
        have hy12 : y.1 = v1 ∨ y.1 = v2 := by
          rw [Fin.ext_iff, Fin.ext_iff]
          dsimp [v1, v2]
          omega
        have hz12 : z.1 = v1 ∨ z.1 = v2 := by
          rw [Fin.ext_iff, Fin.ext_iff]
          dsimp [v1, v2]
          omega
        have hxS : gadgetDistinguished 5 ∈ S := hx0 ▸ x.2
        rcases hy12 with hy1 | hy2 <;> rcases hz12 with hz1 | hz2
        · exact Subtype.ext (hy1.trans hz1.symm)
        · exact absurd ⟨hxS, hy1 ▸ y.2, hz2 ▸ z.2⟩ hpqz
        · exact absurd ⟨hxS, hz1 ▸ z.2, hy2 ▸ y.2⟩ hpqz
        · exact Subtype.ext (hy2.trans hz2.symm)
      · have hne1 := gadgetForbiddenGraph_degree_of_odd_ne (by decide : Odd 5) hx0
        have hy_nf := (mem_neighborFinset (gadgetForbiddenGraph 5) x.1 y.1).mpr hy
        have hz_nf := (mem_neighborFinset (gadgetForbiddenGraph 5) x.1 z.1).mpr hz
        rw [degree, Finset.card_eq_one] at hne1
        obtain ⟨w, hw⟩ := hne1
        rw [hw, Finset.mem_singleton] at hy_nf hz_nf
        exact Subtype.ext (hy_nf.trans hz_nf.symm)
    by_cases he : F.edgeFinset.card ≤ 1
    · have htau_S_eq :
          triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5))) =
            (S : Set (Fin (gadgetOrder 5))) := by
        refine Set.Subset.antisymm (triangleVertices_subset _ _) fun v hv ↦ ?_
        let M := S.erase v
        let N := S.filter (fun w ↦ (gadgetGraph 5).Adj v w)
        have hM_card : M.card = 3 := by rw [Finset.card_erase_of_mem hv, hS_card]
        have hN_sub : N ⊆ M := fun w hw ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, (Finset.mem_filter.mp hw).1⟩
        have hM_sdiff : (M \ N).card = F.degree ⟨v, hv⟩ := by
          have h_eq : (M \ N).image (fun w ↦ if hw : w ∈ S then (⟨w, hw⟩ : S) else ⟨v, hv⟩) =
              F.neighborFinset ⟨v, hv⟩ := by
            ext ⟨w, hwS⟩
            simp only [Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨w', hw', hval⟩
              rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, not_and] at hw'
              simp only [hw'.1.2, ↓reduceDIte] at hval
              obtain rfl := congrArg Subtype.val hval
              have hnot := gadgetGraph_adj_iff.not.mp (hw'.2 hw'.1.2)
              push Not at hnot
              exact hnot hw'.1.1.symm
            · intro hforb
              refine ⟨w, ?_, by simp [hwS]⟩
              rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
              exact ⟨⟨((gadgetForbiddenGraph 5).ne_of_adj hforb).symm, hwS⟩,
                fun ⟨_, hadj⟩ ↦ (gadgetGraph_adj_iff.mp hadj).2 hforb⟩
          rw [← card_neighborFinset_eq_degree, ← h_eq, Finset.card_image_of_injOn]
          intro a ha b hb hab
          have haS : a ∈ S := (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2
          have hbS : b ∈ S := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).2
          simp only [haS, hbS, ↓reduceDIte] at hab
          exact congrArg Subtype.val hab
        have hdeg_le := hF_deg_le1 ⟨v, hv⟩
        have hsplit := Finset.card_sdiff_add_card_inter M N
        rw [Finset.inter_eq_right.mpr hN_sub, hM_card, hM_sdiff] at hsplit
        by_cases hdeg0 : F.degree ⟨v, hv⟩ = 0
        · have hN3 : 3 ≤ N.card := by omega
          exact mem_triangleVertices_of_three_le_filter hv hN3
        · have hN_gt : 1 < N.card := by omega
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hN_gt
          rw [Finset.mem_filter] at hx hy
          obtain ⟨u, hu⟩ := (degree_pos_iff_exists_adj F ⟨v, hv⟩).mp (by omega)
          have hnforb_xy : ¬ (gadgetForbiddenGraph 5).Adj x y := by
            intro hxy_forb
            have hne_edges : s((⟨v, hv⟩ : S), u) ≠ s((⟨x, hx.1⟩ : S), (⟨y, hy.1⟩ : S)) := by
              intro h
              have hvmem : (⟨v, hv⟩ : S) ∈ s((⟨x, hx.1⟩ : S), (⟨y, hy.1⟩ : S)) :=
                h ▸ Sym2.mem_mk_left _ _
              rcases Sym2.mem_iff.mp hvmem with hvx | hvy
              · exact hx.2.ne (congrArg Subtype.val hvx)
              · exact hy.2.ne (congrArg Subtype.val hvy)
            have h2le : 2 ≤ F.edgeFinset.card := Finset.one_lt_card.mpr
              ⟨_, mem_edgeFinset.mpr hu, _, mem_edgeFinset.mpr hxy_forb, hne_edges⟩
            omega
          exact ⟨hv, x, hx.1, y, hy.1, hx.2,
            gadgetGraph_adj_iff.mpr ⟨hxy, hnforb_xy⟩, hy.2.symm⟩
      have h4 : (triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5)))).ncard = 4 := by
        rw [htau_S_eq, Set.ncard_coe_finset, hS_card]
      have huniv7 := fin_gadgetOrder_card_odd (by decide : Odd 5)
      have h3 : (triangleVertices (gadgetGraph 5)
          ((Finset.univ \ S : Finset (Fin (gadgetOrder 5))) :
            Set (Fin (gadgetOrder 5)))).ncard ≤ 3 := by
        have hT_card : (Finset.univ \ S : Finset (Fin (gadgetOrder 5))).card = 3 := by
          have h := Finset.card_sdiff_add_card_inter Finset.univ S
          rw [Finset.univ_inter, huniv7, hS_card] at h
          omega
        rw [← hT_card, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (triangleVertices_subset _ _) (Finset.finite_toSet _)
      omega
    · have hsum_le : ∑ x : S, F.degree x ≤ 4 := by
        calc
          ∑ x : S, F.degree x ≤ ∑ _x : S, 1 := Finset.sum_le_sum fun x _ ↦ hF_deg_le1 x
          _ = 4 := by simp [hS_card]
      have hsum_eq := sum_degrees_eq_twice_card_edges F
      have hall1 : ∀ x : S, F.degree x = 1 := by
        by_contra h
        push Not at h
        obtain ⟨x0, hx0⟩ := h
        have hlt : ∑ x : S, F.degree x < ∑ _x : S, 1 := by
          refine Finset.sum_lt_sum (fun x _ ↦ hF_deg_le1 x) ⟨x0, Finset.mem_univ _, ?_⟩
          have := hF_deg_le1 x0
          omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS_card, smul_eq_mul,
          mul_one] at hlt
        omega
      refine contradiction_d5_four_matching b hfinW e hc4 hS_fst hS_card hb_snd_card ?_
      intro u huS
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hall1 ⟨u, huS⟩)
      refine ⟨w.1, ⟨w.2, ?_⟩, fun z ⟨hzS, huz⟩ ↦ ?_⟩
      · exact (mem_neighborFinset F ⟨u, huS⟩ w).mp (hw ▸ Finset.mem_singleton_self w)
      · have hmem := (mem_neighborFinset F ⟨u, huS⟩ ⟨z, hzS⟩).mpr huz
        rw [hw, Finset.mem_singleton] at hmem
        exact congrArg Subtype.val hmem

private lemma not_isBisectable_of_gadget_lt {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hd : 5 ≤ d) (b : IsomorphicBisection G) {W : Set V}
    (e : G.induce W ≃g gadgetGraph d)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → a ∈ W ∧ b ∈ W ∧ c ∈ W)
    (hc4 : d = 5 → ∀ f : cycleGraph 4 ↪g G, Set.range f ⊆ W)
    (hlt : (b.snd ∩ W).ncard < (b.fst ∩ W).ncard) :
    False := by
  classical
  have hfinW : W.Finite := by
    have : Finite W := Finite.of_equiv _ e.toEquiv.symm
    exact Set.toFinite W
  let S : Finset (Fin (gadgetOrder d)) := Finset.univ.filter (fun u ↦ (e.symm u : V) ∈ b.fst)
  have hS_fst : ∀ u, u ∈ S ↔ (e.symm u : V) ∈ b.fst := fun u ↦ by simp [S]
  have hS_snd : ∀ u, u ∈ Finset.univ \ S ↔ (e.symm u : V) ∈ b.snd := fun u ↦ by
    simp [S, b.mem_snd_iff_notMem_fst]
  have hcard_fst : (b.fst ∩ W).ncard = S.card := ncard_inter_eq_finset_card hS_fst
  have hcard_snd : (b.snd ∩ W).ncard = (Finset.univ \ S).card :=
    ncard_inter_eq_finset_card hS_snd
  have hcard_sum : S.card + (Finset.univ \ S).card = gadgetOrder d := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (gadgetOrder d))) S
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
    omega
  have htri_eq : (triangleVertices (gadgetGraph d) (S : Set (Fin (gadgetOrder d)))).ncard =
      (triangleVertices (gadgetGraph d)
        ((Finset.univ \ S : Finset (Fin (gadgetOrder d))) : Set (Fin (gadgetOrder d)))).ncard := by
    rw [← ncard_triangleVertices_inter_eq e hS_fst,
      ← ncard_triangleVertices_inter_eq e hS_snd,
      triangleVertices_inter_eq_of_triangles_subset htri,
      triangleVertices_inter_eq_of_triangles_subset htri]
    exact b.ncard_triangleVertices_eq
  have hcontra_all :
      triangleVertices (gadgetGraph d) (S : Set (Fin (gadgetOrder d))) =
        (S : Set (Fin (gadgetOrder d))) → False := by
    intro hall
    have hle1 : S.card ≤
        (triangleVertices (gadgetGraph d) (S : Set (Fin (gadgetOrder d)))).ncard := by
      rw [hall, Set.ncard_coe_finset]
    have hle2 : (triangleVertices (gadgetGraph d)
        ((Finset.univ \ S : Finset (Fin (gadgetOrder d))) :
          Set (Fin (gadgetOrder d)))).ncard ≤ (Finset.univ \ S).card := by
      rw [← Set.ncard_coe_finset (Finset.univ \ S)]
      exact Set.ncard_le_ncard (triangleVertices_subset _ _) (Finset.finite_toSet _)
    omega
  by_cases h6 : 6 ≤ S.card
  · exact hcontra_all (triangleVertices_eq_of_six_le h6)
  by_cases he : Even d
  · have hsum_even : S.card + (Finset.univ \ S).card = d + 1 :=
      hcard_sum.trans (gadgetOrder_of_even he)
    exact hcontra_all (triangleVertices_eq_of_even_four_le he (by omega))
  have ho : Odd d := Nat.not_even_iff_odd.mp he
  have hsum_odd : S.card + (Finset.univ \ S).card = d + 2 :=
    hcard_sum.trans (gadgetOrder_of_odd ho)
  have hlt_9 : d < 9 := by omega
  have hd57 : d = 5 ∨ d = 7 := by
    obtain ⟨k, rfl⟩ := ho
    omega
  rcases hd57 with rfl | rfl
  · have h45 : S.card = 4 ∨ S.card = 5 := by omega
    rcases h45 with h4 | h5
    · exact contradiction_d5_four b hfinW e (hc4 rfl) hS_fst h4 (by omega) htri_eq
    · have hsnd2 : (b.snd ∩ W).ncard = 2 := by omega
      have hT_empty : triangleVertices G (b.snd ∩ W) = ∅ :=
        triangleVertices_eq_empty_of_ncard_le_two (hfinW.subset Set.inter_subset_right) (by omega)
      have hS_empty :
          triangleVertices (gadgetGraph 5) (S : Set (Fin (gadgetOrder 5))) = ∅ := by
        have hnc0 : (triangleVertices (gadgetGraph 5)
            (S : Set (Fin (gadgetOrder 5)))).ncard = 0 := by
          rw [← ncard_triangleVertices_inter_eq e hS_fst,
            triangleVertices_inter_eq_of_triangles_subset htri,
            b.ncard_triangleVertices_eq,
            ← triangleVertices_inter_eq_of_triangles_subset htri,
            hT_empty, Set.ncard_empty]
        exact (Set.ncard_eq_zero ((Finset.finite_toSet S).subset
          (triangleVertices_subset _ _))).mp hnc0
      exact contradiction_d5_five h5 hS_empty
  · exact contradiction_d7_five (by omega) htri_eq

/-- If `d ≥ 5` and a simple graph `G` contains an induced copy of `W_d`
(`G.induce W ≃g gadgetGraph d`) that contains every triangle of `G` (and, when `d = 5`, every
induced `4`-cycle of `G`), then `G` is not bisectable. -/
theorem not_isBisectable_of_gadget
    {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hd : 5 ≤ d) {W : Set V} (hW : Nonempty (G.induce W ≃g gadgetGraph d))
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → a ∈ W ∧ b ∈ W ∧ c ∈ W)
    (hc4 : d = 5 → ∀ f : cycleGraph 4 ↪g G, Set.range f ⊆ W) :
    ¬ IsBisectable G := by
  intro hbis
  obtain ⟨b⟩ := (isBisectable_iff_nonempty_isomorphicBisection G).mp hbis
  obtain ⟨e⟩ := hW
  have hfinW : W.Finite := by
    have : Finite W := Finite.of_equiv _ e.toEquiv.symm
    exact Set.toFinite W
  have hdisj : Disjoint (b.fst ∩ W) (b.snd ∩ W) :=
    b.disjoint.mono Set.inter_subset_left Set.inter_subset_left
  have hunion : (b.fst ∩ W) ∪ (b.snd ∩ W) = W := by
    rw [← Set.union_inter_distrib_right, b.union_eq_univ, Set.univ_inter]
  have hsum : (b.fst ∩ W).ncard + (b.snd ∩ W).ncard = gadgetOrder d := by
    rw [← Set.ncard_union_eq hdisj (hfinW.subset Set.inter_subset_right)
      (hfinW.subset Set.inter_subset_right), hunion, ← Nat.card_coe_set_eq W,
      Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hne : (b.fst ∩ W).ncard ≠ (b.snd ∩ W).ncard := by
    intro heq
    have heven : Even (gadgetOrder d) := ⟨(b.fst ∩ W).ncard, by omega⟩
    exact Nat.not_even_iff_odd.mpr (odd_gadgetOrder d) heven
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_isBisectable_of_gadget_lt hd b.symm e htri hc4 hlt
  · exact not_isBisectable_of_gadget_lt hd b e htri hc4 hgt

end GadgetLemma

end Papers.arxiv_2610_35274
