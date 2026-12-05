module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03825.BetaLeN

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Case 1 Discrepancy Witness Counterexample for `arXiv:2605.03825`

This module constructs an explicit `201`-vertex simple graph witness (`n = 100`, `ℓ = 3`)
refuting the reversed inequality implication in Section 4 Case 1
(`main.tex` L866, `arXiv:2605.03825`), as recorded in
`Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`):

* `sec4Case1Witness`: satisfies `|V| = 2n + 1 = 201`, `G.degree u = G.maxDegree = 198`,
  `maxDupDegree G = 9 ≤ n`, `#(betaA G ℓ n u) = 99 < n`, `#(betaC G ℓ n u) = 0`,
  `Δ > (6ℓ + 4n + 1) / 3`, and `(4n - Δ - c - 2ℓ) / 2 ≤ n`, yet violates both
  `3Δ - 6ℓ - 4n - 1 < 0` and `c ≥ 2n / 3 - 4ℓ - 1`.

## Main declarations

* `Papers.arxiv_2605_03825.sec4Case1Witness`,
  `Papers.arxiv_2605_03825.sec4Case1Witness_counterexample`

## Source correspondence

Witness for `Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`) corresponding to
`main.tex` (`arXiv:2605.03825`):
* L866 (Case 1 inequality-direction discrepancy): `sec4Case1Witness_counterexample`.

## Formalization notes

Documents and constructs the Section 4 Case 1 witness listed in
`Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_03825

open Finset

section Sec4Case1Witness

/-- Underlying asymmetric relation defining `sec4Case1Witness` on `Unit ⊕ Fin 99 ⊕ Fin 101`. -/
def sec4Case1Rel : Unit ⊕ Fin 99 ⊕ Fin 101 → Unit ⊕ Fin 99 ⊕ Fin 101 → Prop
  | Sum.inl (), Sum.inr (Sum.inl i) => i.1 < 97
  | Sum.inl (), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr j), Sum.inr (Sum.inr k) =>
      (j.1 + 101 - k.1) % 101 = 1 ∨ (j.1 + 101 - k.1) % 101 = 2
  | Sum.inr (Sum.inr j), Sum.inr (Sum.inl i) =>
      if j.1 < 99 then (i.1 + 99 - j.1) % 99 < 4
      else if j.1 = 99 then i.1 < 4
      else 4 ≤ i.1 ∧ i.1 < 8
  | _, _ => False

/-- Local decidable instance for `sec4Case1Rel`. -/
local instance instDecidableRelSec4Case1Rel : DecidableRel sec4Case1Rel
  | Sum.inl (), Sum.inl () => inferInstanceAs (Decidable False)
  | Sum.inl (), Sum.inr (Sum.inl i) => inferInstanceAs (Decidable (i.1 < 97))
  | Sum.inl (), Sum.inr (Sum.inr _) => inferInstanceAs (Decidable True)
  | Sum.inr (Sum.inl _), _ => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr _), Sum.inl () => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr j), Sum.inr (Sum.inl i) =>
      inferInstanceAs (Decidable (if j.1 < 99 then (i.1 + 99 - j.1) % 99 < 4
        else if j.1 = 99 then i.1 < 4 else 4 ≤ i.1 ∧ i.1 < 8))
  | Sum.inr (Sum.inr j), Sum.inr (Sum.inr k) =>
      inferInstanceAs (Decidable ((j.1 + 101 - k.1) % 101 = 1 ∨ (j.1 + 101 - k.1) % 101 = 2))

/-- Vertex type `Unit ⊕ Fin 99 ⊕ Fin 101` for the Section 4 Case 1 witness (`n = 100`, `ℓ = 3`).
* `Sum.inl ()` is the maximum-degree vertex `u` (`Δ = 198`);
* `Sum.inr (Sum.inl i)` (`i < 99`) forms `A`, split into `A₁` (`i < 97`) and `A₂` (`i ∈ {97, 98}`);
* `Sum.inr (Sum.inr j)` (`j < 101`) forms `B` with a `4`-regular circulant on `B` and `4` edges
  per `B`-vertex into `A`. -/
def sec4Case1Witness : SimpleGraph (Unit ⊕ Fin 99 ⊕ Fin 101) :=
  SimpleGraph.fromRel sec4Case1Rel

/-- Local decidable adjacency instance for `sec4Case1Witness`. -/
local instance instDecidableRelSec4Case1Witness :
    DecidableRel sec4Case1Witness.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (sec4Case1Rel x y ∨ sec4Case1Rel y x)))

private lemma sec4Case1_circ_symm {j k : Fin 101} :
    ((j.1 + 101 - k.1) % 101 = 1 ∨ (j.1 + 101 - k.1) % 101 = 2 ∨
      (k.1 + 101 - j.1) % 101 = 1 ∨ (k.1 + 101 - j.1) % 101 = 2) ↔
      ((j.1 + 101 - k.1) % 101 = 1 ∨ (j.1 + 101 - k.1) % 101 = 2 ∨
        (j.1 + 101 - k.1) % 101 = 99 ∨ (j.1 + 101 - k.1) % 101 = 100) := by
  omega

private lemma sec4Case1_B_adj_B (j k : Fin 101) :
    sec4Case1Witness.Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr k)) ↔
      (j.1 + 101 - k.1) % 101 = 1 ∨ (j.1 + 101 - k.1) % 101 = 2 ∨
        (j.1 + 101 - k.1) % 101 = 99 ∨ (j.1 + 101 - k.1) % 101 = 100 := by
  have hsym := sec4Case1_circ_symm (j := j) (k := k)
  simp only [sec4Case1Witness, SimpleGraph.fromRel_adj, sec4Case1Rel]
  constructor
  · rintro ⟨_, h | h⟩ <;> exact hsym.mp (by tauto)
  · intro h
    refine ⟨?_, ?_⟩
    · intro heq
      have hjk : j = k := Sum.inr.inj (Sum.inr.inj heq)
      subst hjk
      have h0 : (j.1 + 101 - j.1) % 101 = 0 := by omega
      omega
    · have h' := hsym.mpr h
      rcases h' with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)

private lemma sec4Case1_B_adj_A (j : Fin 101) (i : Fin 99) :
    sec4Case1Witness.Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) ↔
      if j.1 < 99 then (i.1 + 99 - j.1) % 99 < 4
      else if j.1 = 99 then i.1 < 4
      else 4 ≤ i.1 ∧ i.1 < 8 := by
  simp [sec4Case1Witness, sec4Case1Rel]

private lemma sec4Case1_A_adj_B (i : Fin 99) (j : Fin 101) :
    sec4Case1Witness.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) ↔
      if j.1 < 99 then (i.1 + 99 - j.1) % 99 < 4
      else if j.1 = 99 then i.1 < 4
      else 4 ≤ i.1 ∧ i.1 < 8 := by
  rw [SimpleGraph.adj_comm, sec4Case1_B_adj_A]

private lemma sec4Case1_u_adj_A (i : Fin 99) :
    sec4Case1Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inl i)) ↔ i.1 < 97 := by
  simp [sec4Case1Witness, sec4Case1Rel]

private lemma sec4Case1_u_adj_B (j : Fin 101) :
    sec4Case1Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inr j)) := by
  simp [sec4Case1Witness, sec4Case1Rel]

private lemma sec4Case1_A_not_adj (i₁ i₂ : Fin 99) :
    ¬ sec4Case1Witness.Adj (Sum.inr (Sum.inl i₁)) (Sum.inr (Sum.inl i₂)) := by
  simp [sec4Case1Witness, sec4Case1Rel]

private lemma sec4Case1_deg_u :
    sec4Case1Witness.degree (Sum.inl ()) = 198 := by
  have h1 : ((Finset.univ : Finset (Fin 99)).filter fun i ↦ i.1 < 97).card = 97 := by decide
  let embA : Fin 99 ↪ Unit ⊕ Fin 99 ⊕ Fin 101 :=
    ⟨fun i ↦ Sum.inr (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let embB : Fin 101 ↪ Unit ⊕ Fin 99 ⊕ Fin 101 :=
    ⟨fun j ↦ Sum.inr (Sum.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  have hnbr : sec4Case1Witness.neighborFinset (Sum.inl ()) =
      ((Finset.univ.filter fun i : Fin 99 ↦ i.1 < 97).map embA) ∪
        ((Finset.univ : Finset (Fin 101)).map embB) := by
    ext x
    rcases x with ⟨⟩ | (i | j)
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, embA, embB]
      constructor
      · intro h; exact absurd h (sec4Case1Witness.loopless.irrefl _)
      · rintro (⟨a, _, ha⟩ | ⟨b, _, hb⟩)
        simp at ha
    · simp only [SimpleGraph.mem_neighborFinset, sec4Case1_u_adj_A, Finset.mem_union,
        Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embA, embB]
      constructor
      · intro hi; left; exact ⟨i, hi, rfl⟩
      · rintro (⟨i', hi', heq⟩ | ⟨j', _, heq⟩)
        obtain rfl : i' = i := Sum.inl.inj (Sum.inr.inj heq)
        exact hi'
    · simp only [SimpleGraph.mem_neighborFinset, sec4Case1_u_adj_B, Finset.mem_union,
        Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embA, embB, true_iff]
      right; exact ⟨j, rfl⟩
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin 99 ↦ i.1 < 97).map embA)
      ((Finset.univ : Finset (Fin 101)).map embB) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨j, _, heq⟩
    have : Sum.inr (Sum.inr j) = Sum.inr (Sum.inl i) := heq
    simp at this
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, h1, Finset.card_univ, Fintype.card_fin]

private lemma sec4Case1_deg_A (i : Fin 99) :
    (i.1 < 97 → sec4Case1Witness.degree (Sum.inr (Sum.inl i)) = 5 ∨
      sec4Case1Witness.degree (Sum.inr (Sum.inl i)) = 6 ∨
      sec4Case1Witness.degree (Sum.inr (Sum.inl i)) = 7) ∧
    (97 ≤ i.1 → sec4Case1Witness.degree (Sum.inr (Sum.inl i)) = 4) := by
  let S_B : Finset (Fin 101) := Finset.univ.filter fun j ↦
    if j.1 < 99 then (i.1 + 99 - j.1) % 99 < 4
    else if j.1 = 99 then i.1 < 4
    else 4 ≤ i.1 ∧ i.1 < 8
  have hSB_card : #S_B =
      4 + (if i.1 < 4 then 1 else 0) + (if 4 ≤ i.1 ∧ i.1 < 8 then 1 else 0) := by
    have hsplit : S_B =
        (S_B.filter fun j : Fin 101 ↦ j.1 < 99) ∪
          (S_B.filter fun j : Fin 101 ↦ j.1 = 99) ∪
          (S_B.filter fun j : Fin 101 ↦ j.1 = 100) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      have hj : j.1 < 101 := j.2
      constructor
      · intro hjS
        by_cases h99 : j.1 < 99
        · exact Or.inl (Or.inl ⟨hjS, h99⟩)
        · by_cases heq99 : j.1 = 99
          · exact Or.inl (Or.inr ⟨hjS, heq99⟩)
          · exact Or.inr ⟨hjS, by omega⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint (S_B.filter fun j : Fin 101 ↦ j.1 < 99)
        (S_B.filter fun j : Fin 101 ↦ j.1 = 99) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hd2 : Disjoint ((S_B.filter fun j : Fin 101 ↦ j.1 < 99) ∪
        (S_B.filter fun j : Fin 101 ↦ j.1 = 99))
        (S_B.filter fun j : Fin 101 ↦ j.1 = 100) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have b := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1' | h1' <;>
        have a := (Finset.mem_filter.mp h1').2 <;> omega
    have hlow : (S_B.filter fun j : Fin 101 ↦ j.1 < 99).card = 4 := by
      let f : Fin 4 → Fin 101 := fun t ↦ ⟨(i.1 + 99 - t.1) % 99, by omega⟩
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        have hv := congrArg Fin.val hab
        dsimp only [f] at hv
        ext; omega
      have hcard4 : #(Finset.univ.map ⟨f, hf_inj⟩) = 4 := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [← hcard4]
      congr 1
      ext j
      simp only [Finset.mem_filter, S_B, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hcond, hj99⟩
        simp only [hj99, ↓reduceIte] at hcond
        refine ⟨⟨(i.1 + 99 - j.1) % 99, hcond⟩, ?_⟩
        ext; dsimp only [f]; omega
      · rintro ⟨t, rfl⟩
        have hf99 : (f t).1 < 99 := by dsimp only [f]; omega
        refine ⟨?_, hf99⟩
        simp only [hf99, ↓reduceIte]
        dsimp only [f]
        omega
    have h99 : (S_B.filter fun j : Fin 101 ↦ j.1 = 99).card = if i.1 < 4 then 1 else 0 := by
      by_cases hi : i.1 < 4
      · simp only [hi, ↓reduceIte]
        have heq : (S_B.filter fun j : Fin 101 ↦ j.1 = 99) = {⟨99, by decide⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, S_B]
          constructor
          · rintro ⟨_, hj⟩; exact hj
          · intro hj; refine ⟨?_, hj⟩; simp [hj, hi]
        rw [heq, Finset.card_singleton]
      · simp only [hi, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have h1 := (Finset.mem_filter.mp hj).1
        have h2 := (Finset.mem_filter.mp hj).2
        simp [S_B, h2, hi] at h1
    have h100 : (S_B.filter fun j : Fin 101 ↦ j.1 = 100).card =
        if 4 ≤ i.1 ∧ i.1 < 8 then 1 else 0 := by
      by_cases hi : 4 ≤ i.1 ∧ i.1 < 8
      · simp only [hi.1, hi.2, and_self, ↓reduceIte]
        have heq : (S_B.filter fun j : Fin 101 ↦ j.1 = 100) = {⟨100, by decide⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, S_B]
          constructor
          · rintro ⟨_, hj⟩; exact hj
          · intro hj; refine ⟨?_, hj⟩; simp [hj, hi]
        rw [heq, Finset.card_singleton]
      · simp only [hi, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have h1 := (Finset.mem_filter.mp hj).1
        have h2 := (Finset.mem_filter.mp hj).2
        simp [S_B, h2, hi] at h1
    rw [hsplit, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hlow, h99,
      h100]
  let embB : Fin 101 ↪ Unit ⊕ Fin 99 ⊕ Fin 101 :=
    ⟨fun j ↦ Sum.inr (Sum.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  let Bset := S_B.map embB
  have hBset : #Bset = #S_B := Finset.card_map _
  by_cases hi97 : i.1 < 97
  · have hnbr : sec4Case1Witness.neighborFinset (Sum.inr (Sum.inl i)) =
        insert (Sum.inl ()) Bset := by
      ext x
      rcases x with ⟨⟩ | (a | j)
      · have hua : sec4Case1Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inl i)) :=
          (sec4Case1_u_adj_A i).mpr hi97
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, Finset.mem_insert,
          true_iff, hua]
        left; trivial
      · simp only [SimpleGraph.mem_neighborFinset, sec4Case1_A_not_adj, Finset.mem_insert,
          false_iff, not_or]
        refine ⟨by simp, ?_⟩
        simp only [Bset, Finset.mem_map, embB, not_exists, not_and]
        intro j _ heq
        have : Sum.inr (Sum.inr j) = Sum.inr (Sum.inl a) := heq
        simp at this
      · simp only [SimpleGraph.mem_neighborFinset, sec4Case1_A_adj_B, Finset.mem_insert,
          Bset, Finset.mem_map, embB, S_B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (hc | ⟨j', hj', heq⟩)
          · simp at hc
          · obtain rfl : j' = j := Sum.inr.inj (Sum.inr.inj heq)
            exact hj'
    have hnot : Sum.inl () ∉ Bset := by
      simp only [Bset, Finset.mem_map, embB, not_exists, not_and]
      intro j _ heq; simp at heq
    have hdeg : sec4Case1Witness.degree (Sum.inr (Sum.inl i)) = 1 + #S_B := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot,
        hBset]
      omega
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd hi97 (by omega)⟩
    rw [hdeg, hSB_card]
    split_ifs <;> omega
  · have hnbr : sec4Case1Witness.neighborFinset (Sum.inr (Sum.inl i)) = Bset := by
      ext x
      rcases x with ⟨⟩ | (a | j)
      · have hnotu : ¬ sec4Case1Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inl i)) := by
          rw [sec4Case1_u_adj_A]; exact hi97
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, hnotu, Bset,
          Finset.mem_map, embB, false_iff, not_exists, not_and]
        intro j _ heq; simp at heq
      · simp only [SimpleGraph.mem_neighborFinset, sec4Case1_A_not_adj, Bset, Finset.mem_map,
          embB, false_iff, not_exists, not_and]
        intro j _ heq
        have : Sum.inr (Sum.inr j) = Sum.inr (Sum.inl a) := heq
        simp at this
      · simp only [SimpleGraph.mem_neighborFinset, sec4Case1_A_adj_B,
          Bset, Finset.mem_map, embB, S_B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; exact ⟨j, hj, rfl⟩
        · rintro ⟨j', hj', heq⟩
          obtain rfl : j' = j := Sum.inr.inj (Sum.inr.inj heq)
          exact hj'
    have hdeg : sec4Case1Witness.degree (Sum.inr (Sum.inl i)) = #S_B := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, hBset]
    have hi8 : ¬ i.1 < 4 ∧ ¬ (4 ≤ i.1 ∧ i.1 < 8) := by omega
    refine ⟨fun h ↦ absurd h hi97, fun _ ↦ ?_⟩
    simp only [hdeg, hSB_card, hi8.1, ↓reduceIte, hi8.2]

private lemma sec4Case1_deg_B (j : Fin 101) :
    sec4Case1Witness.degree (Sum.inr (Sum.inr j)) = 9 := by
  let S_B : Finset (Fin 101) := Finset.univ.filter fun k ↦
    (j.1 + 101 - k.1) % 101 = 1 ∨ (j.1 + 101 - k.1) % 101 = 2 ∨
      (j.1 + 101 - k.1) % 101 = 99 ∨ (j.1 + 101 - k.1) % 101 = 100
  let S_A : Finset (Fin 99) := Finset.univ.filter fun i ↦
    if j.1 < 99 then (i.1 + 99 - j.1) % 99 < 4
    else if j.1 = 99 then i.1 < 4
    else 4 ≤ i.1 ∧ i.1 < 8
  have hSB : #S_B = 4 := by
    let offs : Fin 4 → Fin 101 := fun t ↦
      match t with
      | 0 => ⟨(j.1 + 100) % 101, by omega⟩
      | 1 => ⟨(j.1 + 99) % 101, by omega⟩
      | 2 => ⟨(j.1 + 2) % 101, by omega⟩
      | 3 => ⟨(j.1 + 1) % 101, by omega⟩
    have hoff_inj : Function.Injective offs := by
      intro a b hab
      have hv := congrArg Fin.val hab
      fin_cases a <;> fin_cases b <;> dsimp only [offs] at hv <;> first | rfl | omega
    have h4 : #(Finset.univ.map ⟨offs, hoff_inj⟩) = 4 := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← h4]
    congr 1
    ext k
    simp only [Finset.mem_filter, S_B, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_univ,
      true_and]
    constructor
    · rintro (h | h | h | h)
      · exact ⟨0, by ext; dsimp only [offs]; omega⟩
      · exact ⟨1, by ext; dsimp only [offs]; omega⟩
      · exact ⟨2, by ext; dsimp only [offs]; omega⟩
      · exact ⟨3, by ext; dsimp only [offs]; omega⟩
    · rintro ⟨t, rfl⟩
      fin_cases t <;> dsimp only [offs] <;> omega
  have hSA : #S_A = 4 := by
    by_cases hj99 : j.1 < 99
    · let f : Fin 4 → Fin 99 := fun t ↦ ⟨(j.1 + t.1) % 99, by omega⟩
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        have hv := congrArg Fin.val hab
        ext; dsimp only [f] at hv; omega
      have h4 : #(Finset.univ.map ⟨f, hf_inj⟩) = 4 := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [← h4]
      congr 1
      ext i
      simp only [Finset.mem_filter, S_A, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_univ, true_and, hj99, ↓reduceIte]
      constructor
      · intro hi
        refine ⟨⟨(i.1 + 99 - j.1) % 99, hi⟩, ?_⟩
        ext; dsimp only [f]; omega
      · rintro ⟨t, rfl⟩; dsimp only [f]; omega
    · by_cases hjeq : j.1 = 99
      · have heq : S_A = Finset.univ.filter fun i : Fin 99 ↦ i.1 < 4 := by
          ext i; simp [S_A, hjeq]
        rw [heq]; decide
      · have heq : S_A = Finset.univ.filter fun i : Fin 99 ↦ 4 ≤ i.1 ∧ i.1 < 8 := by
          ext i; simp [S_A, hj99, hjeq]
        rw [heq]; decide
  let embA : Fin 99 ↪ Unit ⊕ Fin 99 ⊕ Fin 101 :=
    ⟨fun i ↦ Sum.inr (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let embB : Fin 101 ↪ Unit ⊕ Fin 99 ⊕ Fin 101 :=
    ⟨fun k ↦ Sum.inr (Sum.inr k), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  have hnbr : sec4Case1Witness.neighborFinset (Sum.inr (Sum.inr j)) =
      insert (Sum.inl ()) (S_A.map embA ∪ S_B.map embB) := by
    ext x
    rcases x with ⟨⟩ | (i | k)
    · have huB := sec4Case1_u_adj_B j
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, huB, Finset.mem_insert,
        true_iff]
      left; trivial
    · simp only [SimpleGraph.mem_neighborFinset, sec4Case1_B_adj_A, Finset.mem_insert,
        Finset.mem_union, Finset.mem_map, reduceCtorEq, false_or, Finset.mem_filter,
        Finset.mem_univ, true_and, S_A, embA, embB]
      constructor
      · intro hi; left; exact ⟨i, hi, rfl⟩
      · rintro (⟨i', hi', heq⟩ | ⟨k', _, heq⟩)
        · obtain rfl : i' = i := embA.injective heq
          exact hi'
        · exfalso
          have : Sum.inr (Sum.inr k') = Sum.inr (Sum.inl i) := heq
          simp at this
    · simp only [SimpleGraph.mem_neighborFinset, sec4Case1_B_adj_B, Finset.mem_insert,
        Finset.mem_union, Finset.mem_map, reduceCtorEq, false_or, Finset.mem_filter,
        Finset.mem_univ, true_and, S_B, embA, embB]
      constructor
      · intro hk; right; exact ⟨k, hk, rfl⟩
      · rintro (⟨i', _, heq⟩ | ⟨k', hk', heq⟩)
        · exfalso
          have : Sum.inr (Sum.inl i') = Sum.inr (Sum.inr k) := heq
          simp at this
        · obtain rfl : k' = k := embB.injective heq
          exact hk'
  have hnot_u : Sum.inl () ∉ S_A.map embA ∪ S_B.map embB := by simp [embA, embB]
  have hdisj : Disjoint (S_A.map embA) (S_B.map embB) := by
    rw [Finset.disjoint_left]
    rintro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨k, _, heq⟩
    have : Sum.inr (Sum.inl i) = Sum.inr (Sum.inr k) := heq.symm
    simp at this
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot_u,
    Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hSA, hSB]

/-- **Section 4 Case 1 inequality-direction witness (`main.tex` L866)**: for `n = 100`, `ℓ = 3`,
`G = sec4Case1Witness` on `201` vertices and `u = Sum.inl ()` satisfy `|V| = 2n + 1`,
`deg u = maxDegree G = 198`, `maxDupDegree G = 9 ≤ n`, `#(betaA G ℓ n u) = 99 < n`,
`#(betaC G ℓ n u) = 0`, `Δ > (6ℓ + 4n + 1) / 3`, and `(4n - Δ - c - 2ℓ) / 2 ≤ n`, yet
neither `3Δ - 6ℓ - 4n - 1 < 0` nor `#betaC ≥ 2n / 3 - 4ℓ - 1` holds. -/
theorem sec4Case1Witness_counterexample :
    let G := sec4Case1Witness
    let u : Unit ⊕ Fin 99 ⊕ Fin 101 := Sum.inl ()
    let n : ℕ := 100
    let ℓ : ℕ := 3
    let Δ := G.maxDegree
    let a := #(betaA G ℓ n u)
    let b := #(betaB G ℓ n u)
    let c := #(betaC G ℓ n u)
    Fintype.card (Unit ⊕ Fin 99 ⊕ Fin 101) = 2 * n + 1 ∧
      G.degree u = Δ ∧ Δ = 198 ∧
      maxDupDegree G ≤ n ∧
      a = 99 ∧ a < n ∧ b = 101 ∧ c = 0 ∧
      ((6 * (ℓ : ℝ) + 4 * (n : ℝ) + 1) / 3 < (Δ : ℝ)) ∧
      ((4 * (n : ℝ) - (Δ : ℝ) - (c : ℝ) - 2 * (ℓ : ℝ)) / 2 ≤ (n : ℝ)) ∧
      ¬ ((3 : ℝ) * (Δ : ℝ) - 6 * (ℓ : ℝ) - 4 * (n : ℝ) - 1 < 0) ∧
      ((c : ℝ) < 2 / 3 * (n : ℝ) - 4 * (ℓ : ℝ) - 1) := by
  intro G u n ℓ Δ a b c
  have hVcard : Fintype.card (Unit ⊕ Fin 99 ⊕ Fin 101) = 2 * n + 1 := by
    simp [n]
  have hdeg_le : ∀ v : Unit ⊕ Fin 99 ⊕ Fin 101, G.degree v ≤ 198 := by
    rintro (⟨⟩ | (i | j))
    · rw [sec4Case1_deg_u]
    · by_cases h : i.1 < 97
      · rcases (sec4Case1_deg_A i).1 h with h5 | h6 | h7
        · rw [h5]; decide
        · rw [h6]; decide
        · rw [h7]; decide
      · rw [(sec4Case1_deg_A i).2 (by omega)]; decide
    · rw [sec4Case1_deg_B]; decide
  have hmax : Δ = 198 := by
    refine le_antisymm ?_ ?_
    · have : Nonempty (Unit ⊕ Fin 99 ⊕ Fin 101) := ⟨u⟩
      obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
      dsimp only [Δ]; rw [hw]; exact hdeg_le w
    · calc 198 = G.degree u := sec4Case1_deg_u.symm
        _ ≤ G.maxDegree := G.degree_le_maxDegree u
  have hdu : G.degree u = Δ := sec4Case1_deg_u.trans hmax.symm
  have hdeg_small : ∀ v : Unit ⊕ Fin 99 ⊕ Fin 101, v ≠ Sum.inl () → G.degree v ≤ 9 := by
    rintro (⟨⟩ | (i | j)) hv
    · exact absurd rfl hv
    · by_cases h : i.1 < 97
      · rcases (sec4Case1_deg_A i).1 h with h5 | h6 | h7
        · rw [h5]; decide
        · rw [h6]; decide
        · rw [h7]; decide
      · rw [(sec4Case1_deg_A i).2 (by omega)]; decide
    · rw [sec4Case1_deg_B]
  have hmaxDup : maxDupDegree G ≤ n := by
    have hne : (dupDegrees G).Nonempty := dupDegrees_nonempty (by omega : 1 ≤ n) hVcard
    rw [maxDupDegree_def, dite_eq_left_of_eq_true (eq_true hne)]
    refine Finset.max'_le _ _ _ fun k hk ↦ ?_
    have hk2 := (mem_dupDegrees_iff.mp hk).2
    have h1lt : 1 < (Finset.univ.filter fun v : Unit ⊕ Fin 99 ⊕ Fin 101 ↦ G.degree v = k).card := by
      omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp h1lt
    have hv1_k := (Finset.mem_filter.mp hv₁).2
    have hv2_k := (Finset.mem_filter.mp hv₂).2
    by_cases h1 : v₁ = Sum.inl ()
    · have h2 : v₂ ≠ Sum.inl () := fun h ↦ hvne (h1.trans h.symm)
      have := hdeg_small v₂ h2
      omega
    · have := hdeg_small v₁ h1
      omega
  let embA : Fin 99 ↪ Unit ⊕ Fin 99 ⊕ Fin 101 :=
    ⟨fun i ↦ Sum.inr (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let embB : Fin 101 ↪ Unit ⊕ Fin 99 ⊕ Fin 101 :=
    ⟨fun j ↦ Sum.inr (Sum.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  have hA_eq : betaA G ℓ n u = Finset.univ.map embA := by
    ext v
    rcases v with ⟨⟩ | (i | j)
    · simp only [Finset.mem_map, embA, reduceCtorEq, and_false, exists_false, iff_false]
      exact u_notMem_betaA G ℓ n u
    · constructor
      · intro _
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · intro _
        simp only [mem_betaA_iff, mem_betaA1_iff, mem_betaA2_iff, mem_betaS1_iff, mem_betaS2_iff]
        by_cases hi : i.1 < 97
        · left
          have hadj : G.Adj u (Sum.inr (Sum.inl i)) := by
            simpa [G, u] using (sec4Case1_u_adj_A i).mpr hi
          have hdeg : G.degree (Sum.inr (Sum.inl i)) ≤ 2 * n - G.maxDegree + 2 * ℓ := by
            change G.degree (Sum.inr (Sum.inl i)) ≤ 2 * n - Δ + 2 * ℓ
            rw [hmax]
            rcases (sec4Case1_deg_A i).1 hi with h5 | h6 | h7
            · rw [h5]; decide
            · rw [h6]; decide
            · rw [h7]; decide
          exact ⟨hadj, hdeg⟩
        · right
          have hne : Sum.inr (Sum.inl i) ≠ u := by simp [u]
          have hnadj : ¬ G.Adj u (Sum.inr (Sum.inl i)) := by
            simpa [G, u] using fun h ↦ hi ((sec4Case1_u_adj_A i).mp h)
          have hdeg : G.degree (Sum.inr (Sum.inl i)) ≤ 2 * n - G.maxDegree + 2 * ℓ - 1 := by
            change G.degree (Sum.inr (Sum.inl i)) ≤ 2 * n - Δ + 2 * ℓ - 1
            rw [hmax, (sec4Case1_deg_A i).2 (by omega)]
            decide
          exact ⟨⟨hne, hnadj⟩, hdeg⟩
    · simp only [mem_betaA_iff, mem_betaA1_iff, mem_betaA2_iff, mem_betaS1_iff, mem_betaS2_iff,
        Finset.mem_map, embA]
      have hdegB : G.degree (Sum.inr (Sum.inr j)) = 9 := sec4Case1_deg_B j
      change (G.Adj u (Sum.inr (Sum.inr j)) ∧
          G.degree (Sum.inr (Sum.inr j)) ≤ 2 * n - Δ + 2 * ℓ ∨
        (Sum.inr (Sum.inr j) ≠ u ∧ ¬ G.Adj u (Sum.inr (Sum.inr j))) ∧
          G.degree (Sum.inr (Sum.inr j)) ≤ 2 * n - Δ + 2 * ℓ - 1) ↔
        ∃ a ∈ Finset.univ, Sum.inr (Sum.inl a) = Sum.inr (Sum.inr j)
      constructor
      · intro h
        exfalso
        rcases h with ⟨_, hle⟩ | ⟨_, hle⟩
        · have : 2 * n - Δ + 2 * ℓ = 8 := by rw [hmax]; decide
          omega
        · have : 2 * n - Δ + 2 * ℓ - 1 = 7 := by rw [hmax]; decide
          omega
      · rintro ⟨a, _, heq⟩
        simp at heq
  have ha_eq : a = 99 := by
    dsimp only [a]; rw [hA_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hV1_eq : betaV1 G ℓ n u = Finset.univ.map embB := by
    ext v
    rcases v with ⟨⟩ | (i | j)
    · simp only [mem_betaV1_iff, ne_eq, not_true_eq_false, and_false, u, Finset.mem_map, embB,
        false_iff, not_exists, not_and]
      intro j _ heq; simp at heq
    · have hm : Sum.inr (Sum.inl i) ∈ betaA G ℓ n u := by
        rw [hA_eq]; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [mem_betaV1_iff, hm, not_true_eq_false, false_and, Finset.mem_map, embB,
        false_iff, not_exists, not_and]
      intro j _ heq
      have : Sum.inr (Sum.inr j) = Sum.inr (Sum.inl i) := heq
      simp at this
    · have hm : Sum.inr (Sum.inr j) ∉ betaA G ℓ n u := by
        rw [hA_eq, Finset.mem_map]
        rintro ⟨i, _, heq⟩
        have : Sum.inr (Sum.inl i) = Sum.inr (Sum.inr j) := heq
        simp at this
      simp only [mem_betaV1_iff, hm, not_false_eq_true, ne_eq, reduceCtorEq, and_self, u,
        Finset.mem_map, embB, true_iff]
      exact ⟨j, Finset.mem_univ _, rfl⟩
  have hdeg_ind : ∀ w : (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101)),
      (G.induce (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101))).degree w = 4 := by
    intro ⟨w, hw⟩
    have hwB : ∃ j : Fin 101, w = Sum.inr (Sum.inr j) := by
      rw [hV1_eq] at hw
      rcases Finset.mem_map.mp hw with ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
    rcases hwB with ⟨j, rfl⟩
    let emb : Fin 101 ↪ (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101)) :=
      ⟨fun k ↦ ⟨Sum.inr (Sum.inr k),
          by rw [hV1_eq]; exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩,
        fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))⟩
    let S_B : Finset (Fin 101) := Finset.univ.filter fun k ↦
      (j.1 + 101 - k.1) % 101 = 1 ∨ (j.1 + 101 - k.1) % 101 = 2 ∨
        (j.1 + 101 - k.1) % 101 = 99 ∨ (j.1 + 101 - k.1) % 101 = 100
    have hSB : #S_B = 4 := by
      let offs : Fin 4 → Fin 101 := fun t ↦
        match t with
        | 0 => ⟨(j.1 + 100) % 101, by omega⟩
        | 1 => ⟨(j.1 + 99) % 101, by omega⟩
        | 2 => ⟨(j.1 + 2) % 101, by omega⟩
        | 3 => ⟨(j.1 + 1) % 101, by omega⟩
      have hoff_inj : Function.Injective offs := by
        intro a b hab
        have hv := congrArg Fin.val hab
        fin_cases a <;> fin_cases b <;> dsimp only [offs] at hv <;> first | rfl | omega
      have h4 : #(Finset.univ.map ⟨offs, hoff_inj⟩) = 4 := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hSB_eq : S_B = Finset.univ.map ⟨offs, hoff_inj⟩ := by
        ext k
        simp only [Finset.mem_filter, S_B, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_univ, true_and]
        constructor
        · rintro (h | h | h | h)
          · exact ⟨0, by ext; dsimp only [offs]; omega⟩
          · exact ⟨1, by ext; dsimp only [offs]; omega⟩
          · exact ⟨2, by ext; dsimp only [offs]; omega⟩
          · exact ⟨3, by ext; dsimp only [offs]; omega⟩
        · rintro ⟨t, rfl⟩
          fin_cases t <;> dsimp only [offs] <;> omega
      rw [hSB_eq, h4]
    have hnbr : (G.induce (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101))).neighborFinset
          ⟨Sum.inr (Sum.inr j), hw⟩ =
        S_B.map emb := by
      ext ⟨z, hz⟩
      have hzB : ∃ k : Fin 101, z = Sum.inr (Sum.inr k) := by
        rw [hV1_eq] at hz
        rcases Finset.mem_map.mp hz with ⟨k, _, rfl⟩
        exact ⟨k, rfl⟩
      rcases hzB with ⟨k, rfl⟩
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, Finset.mem_map,
        emb, S_B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show G.Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr k)) ↔ _ from sec4Case1_B_adj_B j k]
      constructor
      · intro hk; exact ⟨k, hk, rfl⟩
      · rintro ⟨k', hk', heq⟩
        obtain rfl : k' = k := Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val heq))
        exact hk'
    have hdeg_eq : (G.induce (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101))).degree
          ⟨Sum.inr (Sum.inr j), hw⟩ =
        #(S_B.map emb) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]
    rw [hdeg_eq, Finset.card_map, hSB]
  have hC_emp : betaC G ℓ n u = ∅ := by
    have hcore_emp : betaCore1 G ℓ n u = ∅ := by
      rw [betaCore1_def]
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      have hmin := (G.induce
        (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101))).le_card_filter_adj_kCoreVerts
        (2 * ℓ) w hw
      have hle_deg : #(((G.induce (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101))).kCoreVerts
            (2 * ℓ)).filter
          ((G.induce (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101))).Adj w)) ≤
          (G.induce (betaV1 G ℓ n u : Set (Unit ⊕ Fin 99 ⊕ Fin 101))).degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card fun z hz ↦ ?_
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hz).2
      have hdegw := hdeg_ind w
      omega
    ext x
    simp [mem_betaC_iff, hcore_emp]
  have hc_eq : c = 0 := by dsimp only [c]; rw [hC_emp, Finset.card_empty]
  have habc := card_betaA_add_betaB_add_betaC (G := G) (ℓ := ℓ) (n := n) (u := u) hVcard
  have hb_eq : b = 101 := by
    have ha_val : #(betaA G ℓ n u) = 99 := ha_eq
    have hc_val : #(betaC G ℓ n u) = 0 := hc_eq
    change #(betaB G ℓ n u) = 101
    omega
  refine ⟨hVcard, hdu, hmax, hmaxDup, ha_eq, by omega, hb_eq, hc_eq, ?_, ?_, ?_, ?_⟩
  · rw [show Δ = 198 from hmax]; norm_num [n, ℓ]
  · rw [show Δ = 198 from hmax, show c = 0 from hc_eq]; norm_num [n, ℓ]
  · rw [show Δ = 198 from hmax]; norm_num [n, ℓ]
  · rw [show c = 0 from hc_eq]; norm_num [n, ℓ]

end Sec4Case1Witness

end Papers.arxiv_2605_03825
