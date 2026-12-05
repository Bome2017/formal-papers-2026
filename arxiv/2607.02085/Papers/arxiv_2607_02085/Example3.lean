module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Papers.arxiv_2607_02085.Defs

import Mathlib.Tactic.NormNum

/-!
# Block-Shape Decompositions and 5-Snail Race with Ties of Size at Least 3 (Section 2, Example 4)

Formalization of Example 4 (`\label{mwt}`, `SnailRaceProblem_with_author_details.tex:132–145`)
of Yu Chen and Wenxiang Zhu, *A Snail Race Problem* (`arXiv:2607.02085`), built on the canonical
carriers `Combinatorics.OrderedSetPartition` and `Combinatorics.posCompositions`. Proves the
general multinomial formula for ordered set partitions of fixed block-size shape `s`, enumerates
`Combinatorics.posCompositions 5`, verifies the binomial and factorial expressions in Example 4,
and decomposes the outcomes of a 5-snail race with `k = 0` or `k = 1` tie of size at least `3`
into disjoint shape classes (`r_3(5, 0) = 90 + 240 + 120 = 450` and
`r_3(5, 1) = 20 + 60 + 10 + 1 = 91`).

## Main declarations

- `Papers.arxiv_2607_02085.orderedPartitionsOfShape`,
  `Papers.arxiv_2607_02085.orderedPartitionsOfShape_def`,
  `Papers.arxiv_2607_02085.mem_orderedPartitionsOfShape_iff`: finite set of
  `Combinatorics.OrderedSetPartition S` values whose block sizes equal `s`.
- `Papers.arxiv_2607_02085.card_orderedPartitionsOfShape_mul`,
  `Papers.arxiv_2607_02085.card_orderedPartitionsOfShape_div`: multinomial count formulas
  `#(orderedPartitionsOfShape S s) * ∏ a ∈ s, a! = (#S)!` and
  `#(orderedPartitionsOfShape S s) = (#S)! / ∏ a ∈ s, a!`.
- `Papers.arxiv_2607_02085.posCompositions_five`: explicit enumeration of all 16 positive
  compositions in `Combinatorics.posCompositions 5`.
- `Papers.arxiv_2607_02085.example4_binomial_formulas`: verification of the exact binomial and
  factorial expressions in Example 4(1)–(2).
- `Papers.arxiv_2607_02085.example3_part1_cases`,
  `Papers.arxiv_2607_02085.snailRaceCount_three_five_zero`: Example 4(1) (`r_3(5, 0) = 450`).
- `Papers.arxiv_2607_02085.example3_part2_cases`,
  `Papers.arxiv_2607_02085.snailRaceCount_three_five_one`: Example 4(2) (`r_3(5, 1) = 91`).

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - Example 4 (`\label{mwt}`, `lines 132–145`): `example4_binomial_formulas`,
    `example3_part1_cases`, `snailRaceCount_three_five_zero`, `example3_part2_cases`,
    `snailRaceCount_three_five_one`.

## Formalization notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2607_02085

/-! ### Ordered partitions of fixed block-size shape -/

/-- The finite set of ordered set partitions of `S` whose block sizes equal `s`. -/
def orderedPartitionsOfShape {α : Type*} [DecidableEq α] (S : Finset α) (s : List ℕ) :
    Finset (Combinatorics.OrderedSetPartition S) :=
  Finset.univ.filter fun P ↦ P.blockSizes = s

/-- Unfolding lemma for `orderedPartitionsOfShape`. -/
theorem orderedPartitionsOfShape_def {α : Type*} [DecidableEq α]
    (S : Finset α) (s : List ℕ) :
    orderedPartitionsOfShape S s = Finset.univ.filter fun P ↦ P.blockSizes = s := by
  rw [orderedPartitionsOfShape]

/-- Membership characterization for `orderedPartitionsOfShape`. -/
@[simp, grind =]
theorem mem_orderedPartitionsOfShape_iff {α : Type*} [DecidableEq α]
    {S : Finset α} {s : List ℕ} {P : Combinatorics.OrderedSetPartition S} :
    P ∈ orderedPartitionsOfShape S s ↔ P.blockSizes = s := by
  simp [orderedPartitionsOfShape_def]

/-- Multinomial count of ordered set partitions of `S` of shape `s`: if every part in `s` has
size at least `1` and `s.sum = #S`, then `#(orderedPartitionsOfShape S s) * ∏ a ∈ s, a! = (#S)!`. -/
theorem card_orderedPartitionsOfShape_mul {α : Type*} [DecidableEq α] (s : List ℕ)
    (S : Finset α) (hs : ∀ a ∈ s, 1 ≤ a) (hsum : s.sum = #S) :
    #(orderedPartitionsOfShape S s) * (s.map Nat.factorial).prod = (#S).factorial := by
  rw [orderedPartitionsOfShape_def]
  exact Combinatorics.OrderedSetPartition.card_filter_blockSizes_eq S
    (Combinatorics.mem_posCompositions_iff.mpr ⟨hs, hsum⟩)

/-- Exact integer division form of the multinomial count of ordered set partitions of `S` of
shape `s`: `#(orderedPartitionsOfShape S s) = (#S)! / ∏ a ∈ s, a!`. -/
theorem card_orderedPartitionsOfShape_div {α : Type*} [DecidableEq α] (s : List ℕ)
    (S : Finset α) (hs : ∀ a ∈ s, 1 ≤ a) (hsum : s.sum = #S) :
    #(orderedPartitionsOfShape S s) = (#S).factorial / (s.map Nat.factorial).prod := by
  rw [orderedPartitionsOfShape_def]
  exact Combinatorics.OrderedSetPartition.card_filter_blockSizes_eq_div S
    (Combinatorics.mem_posCompositions_iff.mpr ⟨hs, hsum⟩)

/-! ### Positive compositions of 5 and block-size filtering -/

private lemma posCompositions_four :
    Combinatorics.posCompositions 4 =
      {[4], [3, 1], [1, 3], [2, 2], [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]} := by
  rw [Combinatorics.posCompositions_eq_biUnion_cons (by decide : 1 ≤ 4)]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.biUnion_insert]
  rw [Finset.singleton_biUnion]
  have h41 : 4 - 1 = 3 := rfl
  have h42 : 4 - 2 = 2 := rfl
  have h43 : 4 - 3 = 1 := rfl
  have h44 : 4 - 4 = 0 := rfl
  rw [h41, h42, h43, h44, Combinatorics.posCompositions_three, Combinatorics.posCompositions_two,
    Combinatorics.posCompositions_one, Combinatorics.posCompositions_zero]
  decide

/-- Explicit enumeration of all $2^4 = 16$ positive compositions in
`Combinatorics.posCompositions 5`. -/
theorem posCompositions_five :
    Combinatorics.posCompositions 5 =
      {[5], [4, 1], [1, 4], [3, 2], [2, 3], [3, 1, 1], [1, 3, 1], [1, 1, 3],
       [2, 2, 1], [2, 1, 2], [1, 2, 2], [2, 1, 1, 1], [1, 2, 1, 1], [1, 1, 2, 1],
       [1, 1, 1, 2], [1, 1, 1, 1, 1]} := by
  rw [Combinatorics.posCompositions_eq_biUnion_cons (by decide : 1 ≤ 5)]
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.biUnion_insert]
  rw [Finset.singleton_biUnion]
  have h51 : 5 - 1 = 4 := rfl
  have h52 : 5 - 2 = 3 := rfl
  have h53 : 5 - 3 = 2 := rfl
  have h54 : 5 - 4 = 1 := rfl
  have h55 : 5 - 5 = 0 := rfl
  rw [h51, h52, h53, h54, h55, posCompositions_four, Combinatorics.posCompositions_three,
    Combinatorics.posCompositions_two, Combinatorics.posCompositions_one,
    Combinatorics.posCompositions_zero]
  decide

private lemma length_blocks_filter_eq {α : Type*} [DecidableEq α] {S : Finset α}
    (p : ℕ → Bool) (P : Combinatorics.OrderedSetPartition S) :
    (P.blocks.filter (fun B ↦ p (#B))).length = (P.blockSizes.filter p).length := by
  rw [Combinatorics.OrderedSetPartition.blockSizes_def, List.filter_map, List.length_map]
  rfl

private lemma snailRaceOutcomes_eq_biUnion_shapes {α : Type*} [DecidableEq α] (S : Finset α)
    (m k : ℕ) (T : Finset (List ℕ))
    (hT : ∀ s ∈ T, (s.filter (fun a ↦ decide (m ≤ a))).length = k)
    (hcov : ∀ P ∈ snailRaceOutcomes m S k, P.blockSizes ∈ T) :
    snailRaceOutcomes m S k = T.biUnion (orderedPartitionsOfShape S) := by
  ext P
  rw [mem_snailRaceOutcomes_iff, Finset.mem_biUnion,
    length_blocks_filter_eq (fun a ↦ decide (m ≤ a)) P]
  constructor
  · intro hP
    exact ⟨P.blockSizes, hcov P (mem_snailRaceOutcomes_iff.mpr
      ((length_blocks_filter_eq (fun a ↦ decide (m ≤ a)) P).trans hP)),
      mem_orderedPartitionsOfShape_iff.mpr rfl⟩
  · rintro ⟨s, hsT, hsP⟩
    rw [mem_orderedPartitionsOfShape_iff] at hsP
    rw [hsP]
    exact hT s hsT

private lemma filter_biUnion_shapes {α : Type*} [DecidableEq α] (S : Finset α)
    (T : Finset (List ℕ)) (p : List ℕ → Prop) [DecidablePred p] :
    (T.biUnion (orderedPartitionsOfShape S)).filter (fun P ↦ p P.blockSizes) =
      (T.filter p).biUnion (orderedPartitionsOfShape S) := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_biUnion, mem_orderedPartitionsOfShape_iff]
  constructor
  · rintro ⟨⟨s, hsT, hs⟩, hp⟩
    exact ⟨s, ⟨hsT, hs ▸ hp⟩, hs⟩
  · rintro ⟨s, ⟨hsT, hp⟩, hs⟩
    exact ⟨⟨s, hsT, hs⟩, hs.symm ▸ hp⟩

private lemma card_biUnion_orderedPartitionsOfShape {α : Type*} [DecidableEq α] (S : Finset α)
    (T : Finset (List ℕ)) :
    #(T.biUnion (orderedPartitionsOfShape S)) =
      ∑ s ∈ T, #(orderedPartitionsOfShape S s) := by
  refine Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ ?_
  rw [Function.onFun, Finset.disjoint_left]
  intro P h1 h2
  rw [mem_orderedPartitionsOfShape_iff] at h1 h2
  exact hne (h1.symm.trans h2)

private lemma filter_union_three {β : Type*} [DecidableEq β] (out : Finset β) (f : β → ℕ)
    (hcov : ∀ x ∈ out, f x = 2 ∨ f x = 1 ∨ f x = 0) :
    out = (out.filter fun x ↦ f x = 2) ∪
          (out.filter fun x ↦ f x = 1) ∪
          (out.filter fun x ↦ f x = 0) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hx
    rcases hcov x hx with h | h | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

private lemma filter_union_four {β : Type*} [DecidableEq β] (out : Finset β)
    (p₁ p₂ p₃ p₄ : β → Prop) [DecidablePred p₁] [DecidablePred p₂]
    [DecidablePred p₃] [DecidablePred p₄]
    (hcov : ∀ x ∈ out, p₁ x ∨ p₂ x ∨ p₃ x ∨ p₄ x) :
    out = out.filter p₁ ∪ out.filter p₂ ∪ out.filter p₃ ∪ out.filter p₄ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hx
    rcases hcov x hx with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hx, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hx, h⟩))
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
  · rintro (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

/-! ### Five-Snail Race Decompositions (Example 4) -/

/-- Exact binomial and factorial arithmetic expressions for the cases in Example 4(1)–(2):
- (1)(i) $\frac{1}{2!}\binom{5}{2}\binom{3}{2}(3!) = 90$,
- (1)(ii) $\binom{5}{2}(4!) = 240$,
- (1)(iii) $5! = 120$,
- (2)(i) $\binom{5}{3}(2!) = 20$,
- (2)(ii) $\binom{5}{3}(3!) = 60$,
- (2)(iii) $\binom{5}{4}(2!) = 10$. -/
theorem example4_binomial_formulas :
    (Nat.choose 5 2 * Nat.choose 3 2 * Nat.factorial 3) / Nat.factorial 2 = 90 ∧
      Nat.choose 5 2 * Nat.factorial 4 = 240 ∧
      Nat.factorial 5 = 120 ∧
      Nat.choose 5 3 * Nat.factorial 2 = 20 ∧
      Nat.choose 5 3 * Nat.factorial 3 = 60 ∧
      Nat.choose 5 4 * Nat.factorial 2 = 10 := by
  decide

private lemma example3_part1_cases_of_card {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : #S = 5) :
    let out := snailRaceOutcomes 3 S 0
    let c2 (P : Combinatorics.OrderedSetPartition S) : ℕ :=
      (P.blocks.filter (fun B ↦ decide (#B = 2))).length
    #(out.filter fun P ↦ c2 P = 2) = 90 ∧
      #(out.filter fun P ↦ c2 P = 1) = 240 ∧
      #(out.filter fun P ↦ c2 P = 0) = 120 ∧
      out = (out.filter fun P ↦ c2 P = 2) ∪
            (out.filter fun P ↦ c2 P = 1) ∪
            (out.filter fun P ↦ c2 P = 0) := by
  intro out c2
  let T1 : Finset (List ℕ) := {[2, 2, 1], [2, 1, 2], [1, 2, 2], [2, 1, 1, 1], [1, 2, 1, 1],
    [1, 1, 2, 1], [1, 1, 1, 2], [1, 1, 1, 1, 1]}
  have hout : out = T1.biUnion (orderedPartitionsOfShape S) := by
    refine snailRaceOutcomes_eq_biUnion_shapes S 3 0 T1 (by decide) fun P hP ↦ ?_
    rw [mem_snailRaceOutcomes_iff, length_blocks_filter_eq (fun a ↦ decide (3 ≤ a)) P] at hP
    have hcomp : P.blockSizes ∈ Combinatorics.posCompositions 5 := by
      simpa [hS] using P.blockSizes_mem_posCompositions
    rw [posCompositions_five] at hcomp
    have hmem_T1 : ∀ s ∈ ({[5], [4, 1], [1, 4], [3, 2], [2, 3], [3, 1, 1], [1, 3, 1],
        [1, 1, 3], [2, 2, 1], [2, 1, 2], [1, 2, 2], [2, 1, 1, 1], [1, 2, 1, 1], [1, 1, 2, 1],
        [1, 1, 1, 2], [1, 1, 1, 1, 1]} : Finset (List ℕ)),
        (s.filter (fun a ↦ decide (3 ≤ a))).length = 0 → s ∈ T1 := by decide
    exact hmem_T1 P.blockSizes hcomp hP
  have hfilt_eq : ∀ k : ℕ,
      out.filter (fun P ↦ c2 P = k) =
        (T1.filter fun s ↦ (s.filter fun a ↦ decide (a = 2)).length = k).biUnion
          (orderedPartitionsOfShape S) := fun k ↦ by
    have hcongr : out.filter (fun P ↦ c2 P = k) =
        out.filter (fun P ↦ (P.blockSizes.filter fun a ↦ decide (a = 2)).length = k) :=
      Finset.filter_congr fun P _ ↦ by
        simp only [c2, length_blocks_filter_eq (fun a ↦ decide (a = 2)) P]
    rw [hcongr, hout]
    exact filter_biUnion_shapes S T1 (fun s ↦ (s.filter fun a ↦ decide (a = 2)).length = k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfilt_eq 2, (by decide : T1.filter (fun s ↦ (s.filter fun a ↦ decide (a = 2)).length = 2) =
        {[2, 2, 1], [2, 1, 2], [1, 2, 2]}), card_biUnion_orderedPartitionsOfShape S]
    have c1 : #(orderedPartitionsOfShape S [2, 2, 1]) = 30 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have c2' : #(orderedPartitionsOfShape S [2, 1, 2]) = 30 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have c3 : #(orderedPartitionsOfShape S [1, 2, 2]) = 30 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      c1, c2', c3]
    norm_num
  · rw [hfilt_eq 1, (by decide : T1.filter (fun s ↦ (s.filter fun a ↦ decide (a = 2)).length = 1) =
        {[2, 1, 1, 1], [1, 2, 1, 1], [1, 1, 2, 1], [1, 1, 1, 2]}),
      card_biUnion_orderedPartitionsOfShape S]
    have c1 : #(orderedPartitionsOfShape S [2, 1, 1, 1]) = 60 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have c2' : #(orderedPartitionsOfShape S [1, 2, 1, 1]) = 60 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have c3 : #(orderedPartitionsOfShape S [1, 1, 2, 1]) = 60 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have c4 : #(orderedPartitionsOfShape S [1, 1, 1, 2]) = 60 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, c1, c2', c3, c4]
    norm_num
  · rw [hfilt_eq 0, (by decide : T1.filter (fun s ↦ (s.filter fun a ↦ decide (a = 2)).length = 0) =
        {[1, 1, 1, 1, 1]}), card_biUnion_orderedPartitionsOfShape S, Finset.sum_singleton]
    rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
  · refine filter_union_three out c2 fun P hP ↦ ?_
    have hmem : P.blockSizes ∈ T1 := by
      rw [hout, Finset.mem_biUnion] at hP
      rcases hP with ⟨s, hsT, hsP⟩
      rw [mem_orderedPartitionsOfShape_iff.mp hsP]
      exact hsT
    simp only [c2, length_blocks_filter_eq (fun a ↦ decide (a = 2)) P]
    have hcases : ∀ s ∈ T1,
        (s.filter (fun a ↦ decide (a = 2))).length = 2 ∨
        (s.filter (fun a ↦ decide (a = 2))).length = 1 ∨
        (s.filter (fun a ↦ decide (a = 2))).length = 0 := by decide
    exact hcases P.blockSizes hmem

/-- Partition of the 5-participant race outcomes with no ties of size at least $3$ by the number of
size-2 ties into three disjoint classes of cardinalities $90$, $240$, and $120$. -/
theorem example3_part1_cases :
    let S : Finset (Fin 5) := Finset.univ
    let out := snailRaceOutcomes 3 S 0
    let c2 (P : Combinatorics.OrderedSetPartition S) : ℕ :=
      (P.blocks.filter (fun B ↦ decide (#B = 2))).length
    #(out.filter fun P ↦ c2 P = 2) = 90 ∧
      #(out.filter fun P ↦ c2 P = 1) = 240 ∧
      #(out.filter fun P ↦ c2 P = 0) = 120 ∧
      out = (out.filter fun P ↦ c2 P = 2) ∪
            (out.filter fun P ↦ c2 P = 1) ∪
            (out.filter fun P ↦ c2 P = 0) :=
  example3_part1_cases_of_card (Finset.univ : Finset (Fin 5)) (Finset.card_fin 5)

/-- Evaluation of $r_3(5, 0)$ by summing the three tie-shape classes:
$r_3(5, 0) = 90 + 240 + 120 = 450$. -/
theorem snailRaceCount_three_five_zero : snailRaceCount 3 5 0 = 450 := by
  let S : Finset (Fin 5) := Finset.univ
  let out := snailRaceOutcomes 3 S 0
  let c2 (P : Combinatorics.OrderedSetPartition S) : ℕ :=
    (P.blocks.filter (fun B ↦ decide (#B = 2))).length
  obtain ⟨h90, h240, h120, hunion⟩ := example3_part1_cases
  have hdisj12 : Disjoint (out.filter fun P ↦ c2 P = 2) (out.filter fun P ↦ c2 P = 1) := by
    rw [Finset.disjoint_left]; intro P h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hdisj12_0 : Disjoint
      ((out.filter fun P ↦ c2 P = 2) ∪ (out.filter fun P ↦ c2 P = 1))
      (out.filter fun P ↦ c2 P = 0) := by
    rw [Finset.disjoint_left]; intro P h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  rw [snailRaceCount_def]
  change #out = 450
  have hunion' : out = (out.filter fun P ↦ c2 P = 2) ∪ (out.filter fun P ↦ c2 P = 1) ∪
      (out.filter fun P ↦ c2 P = 0) := hunion
  rw [hunion', Finset.card_union_of_disjoint hdisj12_0, Finset.card_union_of_disjoint hdisj12]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h90 h240) h120

private lemma example3_part2_cases_of_card {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : #S = 5) :
    let out := snailRaceOutcomes 3 S 1
    let c32 := out.filter fun P ↦ P.blockSizes = [3, 2] ∨ P.blockSizes = [2, 3]
    let c311 := out.filter fun P ↦
      P.blockSizes = [3, 1, 1] ∨ P.blockSizes = [1, 3, 1] ∨ P.blockSizes = [1, 1, 3]
    let c41 := out.filter fun P ↦ P.blockSizes = [4, 1] ∨ P.blockSizes = [1, 4]
    let c5 := out.filter fun P ↦ P.blockSizes = [5]
    #c32 = 20 ∧ #c311 = 60 ∧ #c41 = 10 ∧ #c5 = 1 ∧ out = c32 ∪ c311 ∪ c41 ∪ c5 := by
  intro out c32 c311 c41 c5
  let T2 : Finset (List ℕ) :=
    {[3, 2], [2, 3], [3, 1, 1], [1, 3, 1], [1, 1, 3], [4, 1], [1, 4], [5]}
  have hout : out = T2.biUnion (orderedPartitionsOfShape S) := by
    refine snailRaceOutcomes_eq_biUnion_shapes S 3 1 T2 (by decide) fun P hP ↦ ?_
    rw [mem_snailRaceOutcomes_iff, length_blocks_filter_eq (fun a ↦ decide (3 ≤ a)) P] at hP
    have hcomp : P.blockSizes ∈ Combinatorics.posCompositions 5 := by
      simpa [hS] using P.blockSizes_mem_posCompositions
    rw [posCompositions_five] at hcomp
    have hmem_T2 : ∀ s ∈ ({[5], [4, 1], [1, 4], [3, 2], [2, 3], [3, 1, 1], [1, 3, 1],
        [1, 1, 3], [2, 2, 1], [2, 1, 2], [1, 2, 2], [2, 1, 1, 1], [1, 2, 1, 1], [1, 1, 2, 1],
        [1, 1, 1, 2], [1, 1, 1, 1, 1]} : Finset (List ℕ)),
        (s.filter (fun a ↦ decide (3 ≤ a))).length = 1 → s ∈ T2 := by decide
    exact hmem_T2 P.blockSizes hcomp hP
  have hfilt_eq : ∀ (p : List ℕ → Prop) [DecidablePred p],
      out.filter (fun P ↦ p P.blockSizes) =
        (T2.filter p).biUnion (orderedPartitionsOfShape S) := fun p _ ↦ by
    rw [hout]
    exact filter_biUnion_shapes S T2 p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [c32]
    rw [hfilt_eq (fun s ↦ s = [3, 2] ∨ s = [2, 3]),
      (by decide : T2.filter (fun s ↦ s = [3, 2] ∨ s = [2, 3]) = {[3, 2], [2, 3]}),
      card_biUnion_orderedPartitionsOfShape S, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have a1 : #(orderedPartitionsOfShape S [3, 2]) = 10 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have a2 : #(orderedPartitionsOfShape S [2, 3]) = 10 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    rw [a1, a2]
  · dsimp only [c311]
    rw [hfilt_eq (fun s ↦ s = [3, 1, 1] ∨ s = [1, 3, 1] ∨ s = [1, 1, 3]),
      (by decide : T2.filter (fun s ↦ s = [3, 1, 1] ∨ s = [1, 3, 1] ∨ s = [1, 1, 3]) =
        {[3, 1, 1], [1, 3, 1], [1, 1, 3]}),
      card_biUnion_orderedPartitionsOfShape S, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have a1 : #(orderedPartitionsOfShape S [3, 1, 1]) = 20 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have a2 : #(orderedPartitionsOfShape S [1, 3, 1]) = 20 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have a3 : #(orderedPartitionsOfShape S [1, 1, 3]) = 20 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    rw [a1, a2, a3]
    norm_num
  · dsimp only [c41]
    rw [hfilt_eq (fun s ↦ s = [4, 1] ∨ s = [1, 4]),
      (by decide : T2.filter (fun s ↦ s = [4, 1] ∨ s = [1, 4]) = {[4, 1], [1, 4]}),
      card_biUnion_orderedPartitionsOfShape S, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have a1 : #(orderedPartitionsOfShape S [4, 1]) = 5 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    have a2 : #(orderedPartitionsOfShape S [1, 4]) = 5 := by
      rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
    rw [a1, a2]
  · dsimp only [c5]
    rw [hfilt_eq (fun s ↦ s = [5]),
      (by decide : T2.filter (fun s ↦ s = [5]) = {[5]}),
      card_biUnion_orderedPartitionsOfShape S, Finset.sum_singleton]
    rw [card_orderedPartitionsOfShape_div _ S (by decide) (by simp [hS]), hS]; decide
  · refine filter_union_four out _ _ _ _ fun P hP ↦ ?_
    have hmem : P.blockSizes ∈ T2 := by
      rw [hout, Finset.mem_biUnion] at hP
      rcases hP with ⟨s, hsT, hsP⟩
      rw [mem_orderedPartitionsOfShape_iff.mp hsP]
      exact hsT
    simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr h))

/-- Partition of the 5-participant race outcomes with exactly one tie of size at least $3$ into
four disjoint classes by the shape of their ties, of cardinalities $20$, $60$, $10$, and $1$. -/
theorem example3_part2_cases :
    let S : Finset (Fin 5) := Finset.univ
    let out := snailRaceOutcomes 3 S 1
    let c32 := out.filter fun P ↦ P.blockSizes = [3, 2] ∨ P.blockSizes = [2, 3]
    let c311 := out.filter fun P ↦
      P.blockSizes = [3, 1, 1] ∨ P.blockSizes = [1, 3, 1] ∨ P.blockSizes = [1, 1, 3]
    let c41 := out.filter fun P ↦ P.blockSizes = [4, 1] ∨ P.blockSizes = [1, 4]
    let c5 := out.filter fun P ↦ P.blockSizes = [5]
    #c32 = 20 ∧ #c311 = 60 ∧ #c41 = 10 ∧ #c5 = 1 ∧ out = c32 ∪ c311 ∪ c41 ∪ c5 :=
  example3_part2_cases_of_card (Finset.univ : Finset (Fin 5)) (Finset.card_fin 5)

/-- Evaluation of $r_3(5, 1)$ by summing the four tie-shape classes:
$r_3(5, 1) = 20 + 60 + 10 + 1 = 91$. -/
theorem snailRaceCount_three_five_one : snailRaceCount 3 5 1 = 91 := by
  have h := example3_part2_cases
  dsimp only at h
  generalize hc32 :
      (snailRaceOutcomes 3 (Finset.univ : Finset (Fin 5)) 1).filter
        (fun P ↦ P.blockSizes = [3, 2] ∨ P.blockSizes = [2, 3]) = c32 at h
  obtain ⟨h20, h60, h10, h1, hunion⟩ := h
  rw [snailRaceCount_def, hunion, Finset.card_union_of_disjoint ?_,
    Finset.card_union_of_disjoint ?_, Finset.card_union_of_disjoint ?_,
    h20, h60, h10, h1]
  · rw [← hc32, Finset.disjoint_left]; intro P h1' h2'
    simp only [Finset.mem_filter] at h1' h2'
    rcases h1'.2 with e1 | e1 <;> rcases h2'.2 with e2 | e2 | e2 <;>
      rw [e1] at e2 <;> simp at e2
  · rw [← hc32, Finset.disjoint_left]; intro P h1' h2'
    simp only [Finset.mem_union, Finset.mem_filter] at h1' h2'
    rcases h1' with ⟨_, hA⟩ | ⟨_, hB⟩
    · rcases hA with e1 | e1 <;> rcases h2'.2 with e2 | e2 <;> rw [e1] at e2 <;> simp at e2
    · rcases hB with e1 | e1 | e1 <;> rcases h2'.2 with e2 | e2 <;> rw [e1] at e2 <;> simp at e2
  · rw [← hc32, Finset.disjoint_left]; intro P h1' h2'
    simp only [Finset.mem_union, Finset.mem_filter] at h1' h2'
    have h5 : P.blockSizes = [5] := h2'.2
    rcases h1' with (⟨_, hA⟩ | ⟨_, hB⟩) | ⟨_, hC⟩
    · rcases hA with e1 | e1 <;> rw [h5] at e1 <;> simp at e1
    · rcases hB with e1 | e1 | e1 <;> rw [h5] at e1 <;> simp at e1
    · rcases hC with e1 | e1 <;> rw [h5] at e1 <;> simp at e1

end Papers.arxiv_2607_02085
