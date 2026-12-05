module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "A Lean-Certified Proof of
   $K_8(4, 2) = 23$", arXiv:2606.16688 (v1), https://arxiv.org/abs/2606.16688v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod

/-!
# Auxiliary 7-ary Lower Bound $K_7(3, 1) \ge 22$

Coordinate deletion, length-3 symbol fibers, missing tail symbol sets, the forced tail-pair
inclusion lemma, and the counting proof of the 7-ary covering lower bound $K_7(3, 1) \ge 22$,
bridged to `TauCeti.minCoveringCard`.

## Main declarations
* `Papers.arxiv_2606_16688.coordDeleteThree`,
  `Papers.arxiv_2606_16688.coordDeleteThree_def`,
  `Papers.arxiv_2606_16688.coordDeleteThree_apply`,
  `Papers.arxiv_2606_16688.coordDeleteThree_zero_zero`,
  `Papers.arxiv_2606_16688.coordDeleteThree_zero_one`,
  `Papers.arxiv_2606_16688.hammingDist_eq_ite_add_coordDeleteThree`,
  `Papers.arxiv_2606_16688.hammingDist_coordDeleteThree_le`,
  `Papers.arxiv_2606_16688.hammingDist_eq_coordDeleteThree_of_eq`,
  `Papers.arxiv_2606_16688.hammingDist_eq_one_add_coordDeleteThree_of_ne`,
  `Papers.arxiv_2606_16688.coordDeleteThree_eq_of_ne_of_hammingDist_le_one`,
  `Papers.arxiv_2606_16688.two_le_hammingDist_of_coordDeleteThree_ne`.
* `Papers.arxiv_2606_16688.fiberThree`,
  `Papers.arxiv_2606_16688.fiberThree_def`,
  `Papers.arxiv_2606_16688.mem_fiberThree`,
  `Papers.arxiv_2606_16688.fiberThree_subset`,
  `Papers.arxiv_2606_16688.sum_card_fiberThree_eq`.
* `Papers.arxiv_2606_16688.missingTailZero`,
  `Papers.arxiv_2606_16688.missingTailOne`,
  `Papers.arxiv_2606_16688.missingTailZero_def`,
  `Papers.arxiv_2606_16688.missingTailOne_def`,
  `Papers.arxiv_2606_16688.mem_missingTailZero`,
  `Papers.arxiv_2606_16688.mem_missingTailOne`,
  `Papers.arxiv_2606_16688.card_le_card_missingTailZero_add_card_fiberThree`,
  `Papers.arxiv_2606_16688.sub_card_fiberThree_le_card_missingTailZero`,
  `Papers.arxiv_2606_16688.card_le_card_missingTailOne_add_card_fiberThree`,
  `Papers.arxiv_2606_16688.sub_card_fiberThree_le_card_missingTailOne`.
* `Papers.arxiv_2606_16688.exists_mem_coordDeleteThree_eq_of_mem_missingTail`,
  `Papers.arxiv_2606_16688.forced_tail_pair_subset_of_fiber_cover`,
  `Papers.arxiv_2606_16688.forced_tail_pair_subset_of_fiber_cover_seven`.
* `Papers.arxiv_2606_16688.twenty_two_le_card_of_cover_seven_three_one`,
  `Papers.arxiv_2606_16688.le_minCoveringCard_of_forall_cover`,
  `Papers.arxiv_2606_16688.twenty_two_le_minCoveringCard_seven_three_one`.

## Source correspondence
* `K8_4_2_exact23_draft.tex` (`arXiv:2606.16688v1`):
  * `\label{lem:k731-forced-pair}`:
    `Papers.arxiv_2606_16688.exists_mem_coordDeleteThree_eq_of_mem_missingTail`,
    `Papers.arxiv_2606_16688.forced_tail_pair_subset_of_fiber_cover`,
    `Papers.arxiv_2606_16688.forced_tail_pair_subset_of_fiber_cover_seven`.
  * `\label{lem:k731-lower}`:
    `Papers.arxiv_2606_16688.twenty_two_le_card_of_cover_seven_three_one`,
    `Papers.arxiv_2606_16688.twenty_two_le_minCoveringCard_seven_three_one`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_16688

open Finset

section CoordinateDeletion

/-- Delete coordinate `j : Fin 3` from a length-3 word `x : Fin 3 → α`, preserving the order of
the remaining two coordinates. -/
def coordDeleteThree {α : Type*} (j : Fin 3) (x : Fin 3 → α) : Fin 2 → α :=
  fun k ↦ x (j.succAbove k)

/-- Definitional expansion of `coordDeleteThree`. -/
theorem coordDeleteThree_def {α : Type*} (j : Fin 3) (x : Fin 3 → α) :
    coordDeleteThree j x = fun k ↦ x (j.succAbove k) := by rfl

/-- Evaluation of `coordDeleteThree j x` at coordinate `k : Fin 2`. -/
@[simp, grind =]
theorem coordDeleteThree_apply {α : Type*} (j : Fin 3) (x : Fin 3 → α) (k : Fin 2) :
    coordDeleteThree j x k = x (j.succAbove k) := by rfl

/-- Deleting coordinate `0` sends index `0` of the tail to coordinate `1`. -/
theorem coordDeleteThree_zero_zero {α : Type*} (x : Fin 3 → α) :
    coordDeleteThree 0 x 0 = x 1 := by rfl

/-- Deleting coordinate `0` sends index `1` of the tail to coordinate `2`. -/
theorem coordDeleteThree_zero_one {α : Type*} (x : Fin 3 → α) :
    coordDeleteThree 0 x 1 = x 2 := by rfl

/-- Exact Hamming distance decomposition along coordinate `j : Fin 3` and the 2-coordinate tail
`coordDeleteThree j`. -/
theorem hammingDist_eq_ite_add_coordDeleteThree {α : Type*} [DecidableEq α] (j : Fin 3)
    (x y : Fin 3 → α) :
    hammingDist x y =
      (if x j ≠ y j then 1 else 0) + hammingDist (coordDeleteThree j x) (coordDeleteThree j y) := by
  simp only [hammingDist, Finset.card_filter, coordDeleteThree_apply]
  exact Fin.sum_univ_succAbove (fun i : Fin 3 ↦ if x i ≠ y i then 1 else 0) j

/-- Deleting coordinate `j : Fin 3` does not increase Hamming distance. -/
theorem hammingDist_coordDeleteThree_le {α : Type*} [DecidableEq α] (j : Fin 3)
    (x y : Fin 3 → α) :
    hammingDist (coordDeleteThree j x) (coordDeleteThree j y) ≤ hammingDist x y := by
  rw [hammingDist_eq_ite_add_coordDeleteThree j x y]
  exact Nat.le_add_left _ _

/-- When `x` and `y` agree in coordinate `j`, their Hamming distance equals that of their
`coordDeleteThree j` projections. -/
theorem hammingDist_eq_coordDeleteThree_of_eq {α : Type*} [DecidableEq α] {j : Fin 3}
    {x y : Fin 3 → α} (heq : x j = y j) :
    hammingDist x y = hammingDist (coordDeleteThree j x) (coordDeleteThree j y) := by
  rw [hammingDist_eq_ite_add_coordDeleteThree j x y,
    ite_eq_right_iff.mpr (fun h ↦ absurd heq h), zero_add]

/-- When `x` and `y` differ in coordinate `j`, their Hamming distance is one plus the Hamming
distance of their `coordDeleteThree j` projections. -/
theorem hammingDist_eq_one_add_coordDeleteThree_of_ne {α : Type*} [DecidableEq α] {j : Fin 3}
    {x y : Fin 3 → α} (hne : x j ≠ y j) :
    hammingDist x y = 1 + hammingDist (coordDeleteThree j x) (coordDeleteThree j y) := by
  rw [hammingDist_eq_ite_add_coordDeleteThree j x y, ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]

/-- If two length-3 words differ at coordinate `j` and are within Hamming distance `1`, then their
projections deleting coordinate `j` are equal. -/
theorem coordDeleteThree_eq_of_ne_of_hammingDist_le_one {α : Type*} [DecidableEq α] {j : Fin 3}
    {x y : Fin 3 → α} (hne : x j ≠ y j) (hle : hammingDist x y ≤ 1) :
    coordDeleteThree j x = coordDeleteThree j y := by
  rw [hammingDist_eq_one_add_coordDeleteThree_of_ne hne] at hle
  exact eq_of_hammingDist_eq_zero (by omega)

/-- If two length-3 words differ in both remaining coordinates after deleting `j`, then their
Hamming distance is at least `2`. -/
theorem two_le_hammingDist_of_coordDeleteThree_ne {α : Type*} [DecidableEq α] {j : Fin 3}
    {x y : Fin 3 → α}
    (h0 : coordDeleteThree j x 0 ≠ coordDeleteThree j y 0)
    (h1 : coordDeleteThree j x 1 ≠ coordDeleteThree j y 1) :
    2 ≤ hammingDist x y := by
  refine le_trans ?_ (hammingDist_coordDeleteThree_le j x y)
  have h0' : ¬ x (j.succAbove 0) = y (j.succAbove 0) := by simpa [coordDeleteThree_apply] using h0
  have h1' : ¬ x (j.succAbove 1) = y (j.succAbove 1) := by simpa [coordDeleteThree_apply] using h1
  have h2 : hammingDist (coordDeleteThree j x) (coordDeleteThree j y) = 2 := by
    simp [hammingDist, Finset.card_filter, Fin.sum_univ_two, h0', h1']
  omega

end CoordinateDeletion

section FibersAndMissingTails

/-- The fiber of `C : Finset (Fin 3 → α)` over coordinate `j : Fin 3` and symbol `a : α`. -/
def fiberThree {α : Type*} [DecidableEq α] (C : Finset (Fin 3 → α)) (j : Fin 3) (a : α) :
    Finset (Fin 3 → α) :=
  C.filter fun c ↦ c j = a

/-- Definitional expansion of `fiberThree`. -/
theorem fiberThree_def {α : Type*} [DecidableEq α] (C : Finset (Fin 3 → α)) (j : Fin 3)
    (a : α) : fiberThree C j a = C.filter fun c ↦ c j = a := by rfl

/-- Membership characterization of `fiberThree C j a`. -/
@[simp, grind =]
theorem mem_fiberThree {α : Type*} [DecidableEq α] {C : Finset (Fin 3 → α)} {j : Fin 3} {a : α}
    {c : Fin 3 → α} : c ∈ fiberThree C j a ↔ c ∈ C ∧ c j = a := by
  simp [fiberThree_def]

/-- A subset inclusion: every word in `fiberThree C j a` belongs to `C`. -/
theorem fiberThree_subset {α : Type*} [DecidableEq α] (C : Finset (Fin 3 → α)) (j : Fin 3)
    (a : α) : fiberThree C j a ⊆ C :=
  Finset.filter_subset _ C

/-- For each fixed coordinate `j : Fin 3`, the fibers `fiberThree C j a` partition `C` and their
cardinalities sum to `C.card`. -/
theorem sum_card_fiberThree_eq {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin 3 → α)) (j : Fin 3) :
    ∑ a : α, (fiberThree C j a).card = C.card := by
  symm
  simpa [fiberThree_def] using
    Finset.card_eq_sum_card_fiberwise (s := C) (t := Finset.univ) (f := fun c ↦ c j)
      (fun _ _ ↦ Finset.mem_univ _)

/-- Symbols missing from the zeroth remaining coordinate of `coordDeleteThree j` on the fiber
`fiberThree C j a`. -/
def missingTailZero {α : Type*} [Fintype α] [DecidableEq α] (C : Finset (Fin 3 → α))
    (j : Fin 3) (a : α) : Finset α :=
  Finset.univ.filter fun b ↦ ∀ c ∈ fiberThree C j a, coordDeleteThree j c 0 ≠ b

/-- Symbols missing from the first remaining coordinate of `coordDeleteThree j` on the fiber
`fiberThree C j a`. -/
def missingTailOne {α : Type*} [Fintype α] [DecidableEq α] (C : Finset (Fin 3 → α))
    (j : Fin 3) (a : α) : Finset α :=
  Finset.univ.filter fun b ↦ ∀ c ∈ fiberThree C j a, coordDeleteThree j c 1 ≠ b

/-- Definitional expansion of `missingTailZero`. -/
theorem missingTailZero_def {α : Type*} [Fintype α] [DecidableEq α] (C : Finset (Fin 3 → α))
    (j : Fin 3) (a : α) :
    missingTailZero C j a =
      Finset.univ.filter fun b ↦ ∀ c ∈ fiberThree C j a, coordDeleteThree j c 0 ≠ b := by rfl

/-- Definitional expansion of `missingTailOne`. -/
theorem missingTailOne_def {α : Type*} [Fintype α] [DecidableEq α] (C : Finset (Fin 3 → α))
    (j : Fin 3) (a : α) :
    missingTailOne C j a =
      Finset.univ.filter fun b ↦ ∀ c ∈ fiberThree C j a, coordDeleteThree j c 1 ≠ b := by rfl

/-- Membership characterization of `missingTailZero C j a`. -/
@[simp, grind =]
theorem mem_missingTailZero {α : Type*} [Fintype α] [DecidableEq α] {C : Finset (Fin 3 → α)}
    {j : Fin 3} {a b : α} :
    b ∈ missingTailZero C j a ↔ ∀ c ∈ fiberThree C j a, coordDeleteThree j c 0 ≠ b := by
  simp [missingTailZero_def]

/-- Membership characterization of `missingTailOne C j a`. -/
@[simp, grind =]
theorem mem_missingTailOne {α : Type*} [Fintype α] [DecidableEq α] {C : Finset (Fin 3 → α)}
    {j : Fin 3} {a b : α} :
    b ∈ missingTailOne C j a ↔ ∀ c ∈ fiberThree C j a, coordDeleteThree j c 1 ≠ b := by
  simp [missingTailOne_def]

/-- Sum lower bound on `missingTailZero C j a`: the number of missing zeroth tail symbols plus the
fiber size is at least the alphabet cardinality. -/
theorem card_le_card_missingTailZero_add_card_fiberThree {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin 3 → α)) (j : Fin 3) (a : α) :
    Fintype.card α ≤ (missingTailZero C j a).card + (fiberThree C j a).card := by
  let img := (fiberThree C j a).image fun c ↦ coordDeleteThree j c 0
  have huniv : (Finset.univ : Finset α) ⊆ missingTailZero C j a ∪ img := by
    intro b _
    by_cases hb : b ∈ missingTailZero C j a
    · exact Finset.mem_union_left _ hb
    · rw [mem_missingTailZero] at hb
      push Not at hb
      exact Finset.mem_union_right _ (Finset.mem_image.mpr hb)
  have hle : Fintype.card α ≤ (missingTailZero C j a).card + img.card := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card huniv).trans (Finset.card_union_le _ _)
  exact hle.trans (Nat.add_le_add_left Finset.card_image_le _)

/-- Lower bound on the cardinality of `missingTailZero C j a` in terms of the alphabet size and
the fiber cardinality. -/
theorem sub_card_fiberThree_le_card_missingTailZero {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin 3 → α)) (j : Fin 3) (a : α) :
    Fintype.card α - (fiberThree C j a).card ≤ (missingTailZero C j a).card := by
  have h := card_le_card_missingTailZero_add_card_fiberThree C j a
  omega

/-- Sum lower bound on `missingTailOne C j a`: the number of missing first tail symbols plus the
fiber size is at least the alphabet cardinality. -/
theorem card_le_card_missingTailOne_add_card_fiberThree {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin 3 → α)) (j : Fin 3) (a : α) :
    Fintype.card α ≤ (missingTailOne C j a).card + (fiberThree C j a).card := by
  let img := (fiberThree C j a).image fun c ↦ coordDeleteThree j c 1
  have huniv : (Finset.univ : Finset α) ⊆ missingTailOne C j a ∪ img := by
    intro b _
    by_cases hb : b ∈ missingTailOne C j a
    · exact Finset.mem_union_left _ hb
    · rw [mem_missingTailOne] at hb
      push Not at hb
      exact Finset.mem_union_right _ (Finset.mem_image.mpr hb)
  have hle : Fintype.card α ≤ (missingTailOne C j a).card + img.card := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card huniv).trans (Finset.card_union_le _ _)
  exact hle.trans (Nat.add_le_add_left Finset.card_image_le _)

/-- Lower bound on the cardinality of `missingTailOne C j a` in terms of the alphabet size and
the fiber cardinality. -/
theorem sub_card_fiberThree_le_card_missingTailOne {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin 3 → α)) (j : Fin 3) (a : α) :
    Fintype.card α - (fiberThree C j a).card ≤ (missingTailOne C j a).card := by
  have h := card_le_card_missingTailOne_add_card_fiberThree C j a
  omega

end FibersAndMissingTails

section ForcedTailPairs

/-- Pointwise forced tail-pair lemma: in any radius-1 cover `C` of `Fin 3 → α`, every pair
`(b₀, b₁)` whose components are missing from the two remaining coordinates on `fiberThree C j a`
must appear as `coordDeleteThree j e` for some codeword `e ∈ C`. -/
theorem exists_mem_coordDeleteThree_eq_of_mem_missingTail {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (Fin 3 → α)} (hcov : ∀ x : Fin 3 → α, ∃ c ∈ C, hammingDist x c ≤ 1)
    (j : Fin 3) (a : α) :
    ∀ b₀ ∈ missingTailZero C j a, ∀ b₁ ∈ missingTailOne C j a,
      ∃ e ∈ C, coordDeleteThree j e 0 = b₀ ∧ coordDeleteThree j e 1 = b₁ := by
  intro b₀ hb₀ b₁ hb₁
  let tail : Fin 2 → α := fun k ↦ if k = 0 then b₀ else b₁
  let x : Fin 3 → α := j.insertNth a tail
  have hxj : x j = a := by simp [x]
  have hx0 : coordDeleteThree j x 0 = b₀ := by
    simp [x, tail, coordDeleteThree_apply]
  have hx1 : coordDeleteThree j x 1 = b₁ := by
    simp [x, tail, coordDeleteThree_apply]
  obtain ⟨e, heC, hdist⟩ := hcov x
  have he_ne : e j ≠ a := by
    intro he_eq
    have he_fib : e ∈ fiberThree C j a := mem_fiberThree.mpr ⟨heC, he_eq⟩
    have h0 : coordDeleteThree j x 0 ≠ coordDeleteThree j e 0 := by
      rw [hx0]
      exact (mem_missingTailZero.mp hb₀ e he_fib).symm
    have h1 : coordDeleteThree j x 1 ≠ coordDeleteThree j e 1 := by
      rw [hx1]
      exact (mem_missingTailOne.mp hb₁ e he_fib).symm
    have h2 : 2 ≤ hammingDist x e := two_le_hammingDist_of_coordDeleteThree_ne h0 h1
    omega
  have hproj : coordDeleteThree j x = coordDeleteThree j e :=
    coordDeleteThree_eq_of_ne_of_hammingDist_le_one (by rw [hxj]; exact he_ne.symm) hdist
  refine ⟨e, heC, ?_, ?_⟩
  · rw [← hx0, hproj]
  · rw [← hx1, hproj]

/-- Product-subset forced tail-pair lemma: `missingTailZero C j a ×ˢ missingTailOne C j a` is
contained in the `coordDeleteThree j`-image of any radius-1 cover `C` of `Fin 3 → α`. -/
theorem forced_tail_pair_subset_of_fiber_cover {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (Fin 3 → α)} (hcov : ∀ x : Fin 3 → α, ∃ c ∈ C, hammingDist x c ≤ 1)
    (j : Fin 3) (a : α) :
    missingTailZero C j a ×ˢ missingTailOne C j a ⊆
      C.image fun e ↦ (coordDeleteThree j e 0, coordDeleteThree j e 1) := by
  rintro ⟨b₀, b₁⟩ hmem
  rw [Finset.mem_product] at hmem
  obtain ⟨e, heC, he0, he1⟩ :=
    exists_mem_coordDeleteThree_eq_of_mem_missingTail hcov j a b₀ hmem.1 b₁ hmem.2
  exact Finset.mem_image.mpr ⟨e, heC, Prod.ext he0 he1⟩

/-- Specialization of `forced_tail_pair_subset_of_fiber_cover` to the 7-ary alphabet `Fin 7`. -/
theorem forced_tail_pair_subset_of_fiber_cover_seven
    {C : Finset (Fin 3 → Fin 7)} (hcov : ∀ x : Fin 3 → Fin 7, ∃ c ∈ C, hammingDist x c ≤ 1)
    (j : Fin 3) (a : Fin 7) :
    missingTailZero C j a ×ˢ missingTailOne C j a ⊆
      C.image fun e ↦ (coordDeleteThree j e 0, coordDeleteThree j e 1) :=
  forced_tail_pair_subset_of_fiber_cover hcov j a

end ForcedTailPairs

section SevenAryLowerBound

private lemma three_le_card_fiberThree_of_cover_le_twenty_one
    {C : Finset (Fin 3 → Fin 7)} (hcov : ∀ x : Fin 3 → Fin 7, ∃ c ∈ C, hammingDist x c ≤ 1)
    (hcard : C.card ≤ 21) (j : Fin 3) (a : Fin 7) :
    3 ≤ (fiberThree C j a).card := by
  by_contra hlt
  push Not at hlt
  have hfib : (fiberThree C j a).card ≤ 2 := by omega
  have h0 : 5 ≤ (missingTailZero C j a).card := by
    have := sub_card_fiberThree_le_card_missingTailZero C j a
    simp only [Fintype.card_fin] at this
    omega
  have h1 : 5 ≤ (missingTailOne C j a).card := by
    have := sub_card_fiberThree_le_card_missingTailOne C j a
    simp only [Fintype.card_fin] at this
    omega
  have hprod : 25 ≤ (missingTailZero C j a ×ˢ missingTailOne C j a).card := by
    rw [Finset.card_product]
    exact le_trans (by decide : 25 ≤ 5 * 5) (Nat.mul_le_mul h0 h1)
  have himg : (missingTailZero C j a ×ˢ missingTailOne C j a).card ≤ C.card := by
    exact (Finset.card_le_card (forced_tail_pair_subset_of_fiber_cover hcov j a)).trans
      Finset.card_image_le
  omega

private lemma card_fiberThree_eq_three_of_cover_le_twenty_one
    {C : Finset (Fin 3 → Fin 7)} (hcov : ∀ x : Fin 3 → Fin 7, ∃ c ∈ C, hammingDist x c ≤ 1)
    (hcard : C.card ≤ 21) (j : Fin 3) (a : Fin 7) :
    (fiberThree C j a).card = 3 := by
  have hge : ∀ x : Fin 7, 3 ≤ (fiberThree C j x).card :=
    three_le_card_fiberThree_of_cover_le_twenty_one hcov hcard j
  by_contra hne
  have hlt : 3 < (fiberThree C j a).card := lt_of_le_of_ne (hge a) (Ne.symm hne)
  have hsum_lt : ∑ _x : Fin 7, 3 < ∑ x : Fin 7, (fiberThree C j x).card :=
    Finset.sum_lt_sum (fun x _ ↦ hge x) ⟨a, Finset.mem_univ a, hlt⟩
  rw [sum_card_fiberThree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum_lt
  omega

/-- Any radius-1 covering code `C ⊆ Fin 3 → Fin 7` has cardinality at least `22`. -/
theorem twenty_two_le_card_of_cover_seven_three_one {C : Finset (Fin 3 → Fin 7)}
    (hcov : ∀ x : Fin 3 → Fin 7, ∃ c ∈ C, hammingDist x c ≤ 1) :
    22 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  have hcard : C.card ≤ 21 := by omega
  have hfib : ∀ j : Fin 3, ∀ a : Fin 7, (fiberThree C j a).card = 3 :=
    card_fiberThree_eq_three_of_cover_le_twenty_one hcov hcard
  let img : Finset (Fin 7 × Fin 7) :=
    C.image fun e ↦ (coordDeleteThree 0 e 0, coordDeleteThree 0 e 1)
  have huniv_sub : (Finset.univ : Finset (Fin 7 × Fin 7)) ⊆ img := by
    rintro ⟨b, c⟩ _
    let S₁ : Finset (Fin 7) := (fiberThree C 1 b).image fun e ↦ e 0
    let S₂ : Finset (Fin 7) := (fiberThree C 2 c).image fun e ↦ e 0
    have hS₁ : S₁.card ≤ 3 :=
      (Finset.card_image_le).trans_eq (hfib 1 b)
    have hS₂ : S₂.card ≤ 3 :=
      (Finset.card_image_le).trans_eq (hfib 2 c)
    have hunion : (S₁ ∪ S₂).card < (Finset.univ : Finset (Fin 7)).card := by
      have hle : (S₁ ∪ S₂).card ≤ 6 := (Finset.card_union_le S₁ S₂).trans (by omega)
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
    have ha₁ : a ∉ S₁ := fun h ↦ ha_not (Finset.mem_union_left S₂ h)
    have ha₂ : a ∉ S₂ := fun h ↦ ha_not (Finset.mem_union_right S₁ h)
    have hb : b ∈ missingTailZero C 0 a := by
      rw [mem_missingTailZero]
      intro e he h0
      rw [mem_fiberThree] at he
      rw [coordDeleteThree_zero_zero] at h0
      exact ha₁ (Finset.mem_image.mpr ⟨e, mem_fiberThree.mpr ⟨he.1, h0⟩, he.2⟩)
    have hc : c ∈ missingTailOne C 0 a := by
      rw [mem_missingTailOne]
      intro e he h1
      rw [mem_fiberThree] at he
      rw [coordDeleteThree_zero_one] at h1
      exact ha₂ (Finset.mem_image.mpr ⟨e, mem_fiberThree.mpr ⟨he.1, h1⟩, he.2⟩)
    exact forced_tail_pair_subset_of_fiber_cover hcov 0 a (Finset.mem_product.mpr ⟨hb, hc⟩)
  have h49 : 49 ≤ C.card := by
    have hcard_univ : (Finset.univ : Finset (Fin 7 × Fin 7)).card = 49 := by decide
    have hle := (Finset.card_le_card huniv_sub).trans (Finset.card_image_le (f := fun e ↦
      (coordDeleteThree 0 e 0, coordDeleteThree 0 e 1)))
    omega
  omega

/-- General bridge converting a `Finset`-based radius-`r` covering lower bound on
`Fin n → Fin q` into a lower bound on `TauCeti.minCoveringCard q n r`. -/
theorem le_minCoveringCard_of_forall_cover {q : ℕ} (hq : 1 ≤ q) (n r m : ℕ)
    (hlb : ∀ C : Finset (Fin n → Fin q),
      (∀ x : Fin n → Fin q, ∃ c ∈ C, hammingDist x c ≤ r) → m ≤ C.card) :
    m ≤ TauCeti.minCoveringCard q n r := by
  obtain ⟨C, hCne, hCcard, hCcov⟩ := TauCeti.exists_code_of_minCoveringCard hq n r
  have hcov_set := (TauCeti.coveringRadius_le_iff hCne).mp hCcov
  classical
  let Cfin : Finset (Fin n → Fin q) := C.toFinset
  have hcov_fin : ∀ x : Fin n → Fin q, ∃ c ∈ Cfin, hammingDist x c ≤ r := by
    intro x
    obtain ⟨c, hc, hball⟩ := hcov_set x
    refine ⟨c, Set.mem_toFinset.mpr hc, ?_⟩
    rw [TauCeti.mem_hammingBall] at hball
    simpa [hammingDist_comm] using hball
  have hfin_card : Cfin.card = Nat.card C := by
    simp [Cfin, Set.toFinset_card, Nat.card_eq_fintype_card]
  exact ((hlb Cfin hcov_fin).trans_eq hfin_card).trans_eq hCcard

/-- Lower bound $K_7(3, 1) \ge 22$ on the minimal 7-ary covering cardinality. -/
theorem twenty_two_le_minCoveringCard_seven_three_one :
    22 ≤ TauCeti.minCoveringCard 7 3 1 :=
  le_minCoveringCard_of_forall_cover (by decide) 3 1 22
    fun _ hcov ↦ twenty_two_le_card_of_cover_seven_three_one hcov

end SevenAryLowerBound

end Papers.arxiv_2606_16688
