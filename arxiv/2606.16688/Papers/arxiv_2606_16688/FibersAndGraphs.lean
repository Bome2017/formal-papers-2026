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

public import Papers.arxiv_2606_16688.SevenAryLower

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

/-!
# Fibers, Missing-Pair Graphs, and Excluding ≤ 21-Word Covers

Length-`4` coordinate deletion, coordinate slices and fibers, the baseline fiber lower bound
`2 ≤ (fiber C i a).card` for covers of size at most `22`, fiber excess, missing-pair graphs and
their row/column degree bounds, the missing-pair four-partite clique obstruction, exclusion of
radius-`2` covers of `Fin 4 → Fin 8` with at most `21` words (yielding `22 ≤ K_8(4, 2)`), and the
balanced `(0, 1)`-excess characterization of hypothetical `22`-word covers.

## Main declarations
* `Papers.arxiv_2606_16688.coordDeleteFour`,
  `Papers.arxiv_2606_16688.coordDeleteFour_def`,
  `Papers.arxiv_2606_16688.coordDeleteFour_apply`,
  `Papers.arxiv_2606_16688.coordDeleteFour_insertNth`,
  `Papers.arxiv_2606_16688.hammingDist_eq_ite_add_coordDeleteFour`,
  `Papers.arxiv_2606_16688.hammingDist_coordDeleteFour_le`,
  `Papers.arxiv_2606_16688.hammingDist_eq_coordDeleteFour_of_eq`,
  `Papers.arxiv_2606_16688.hammingDist_eq_one_add_coordDeleteFour_of_ne`,
  `Papers.arxiv_2606_16688.hammingDist_coordDeleteFour_le_one_of_ne_of_hammingDist_le_two`.
* `Papers.arxiv_2606_16688.fiber`,
  `Papers.arxiv_2606_16688.fiber_def`,
  `Papers.arxiv_2606_16688.mem_fiber`,
  `Papers.arxiv_2606_16688.fiber_subset`,
  `Papers.arxiv_2606_16688.sum_card_fiber_eq`,
  `Papers.arxiv_2606_16688.slice`,
  `Papers.arxiv_2606_16688.slice_def`,
  `Papers.arxiv_2606_16688.mem_slice`.
* `Papers.arxiv_2606_16688.fiber_nonempty_of_cover_le_twenty_two`,
  `Papers.arxiv_2606_16688.fiber_card_ne_one_of_cover_le_twenty_two`,
  `Papers.arxiv_2606_16688.two_le_card_fiber_of_cover_le_twenty_two`.
* `Papers.arxiv_2606_16688.fiberExcess`,
  `Papers.arxiv_2606_16688.fiberExcess_def`,
  `Papers.arxiv_2606_16688.two_add_fiberExcess_eq_card_fiber`,
  `Papers.arxiv_2606_16688.sixteen_le_card_of_two_le_card_fiber`,
  `Papers.arxiv_2606_16688.sum_fiberExcess_eq`,
  `Papers.arxiv_2606_16688.sum_fiberExcess_eq_of_cover_le_twenty_two`.
* `Papers.arxiv_2606_16688.missingPairGraph`,
  `Papers.arxiv_2606_16688.missingPairGraph_def`,
  `Papers.arxiv_2606_16688.mem_missingPairGraph`,
  `Papers.arxiv_2606_16688.missingRightNeighbors`,
  `Papers.arxiv_2606_16688.missingRightNeighbors_def`,
  `Papers.arxiv_2606_16688.mem_missingRightNeighbors`,
  `Papers.arxiv_2606_16688.missingLeftNeighbors`,
  `Papers.arxiv_2606_16688.missingLeftNeighbors_def`,
  `Papers.arxiv_2606_16688.mem_missingLeftNeighbors`,
  `Papers.arxiv_2606_16688.eight_le_card_missingRightNeighbors_add_card_fiber`,
  `Papers.arxiv_2606_16688.six_le_card_missingRightNeighbors_add_fiberExcess`,
  `Papers.arxiv_2606_16688.sub_fiberExcess_le_card_missingRightNeighbors`,
  `Papers.arxiv_2606_16688.eight_le_card_missingLeftNeighbors_add_card_fiber`,
  `Papers.arxiv_2606_16688.six_le_card_missingLeftNeighbors_add_fiberExcess`,
  `Papers.arxiv_2606_16688.sub_fiberExcess_le_card_missingLeftNeighbors`.
* `Papers.arxiv_2606_16688.exists_pair_lt_eq_of_hammingDist_le_two`,
  `Papers.arxiv_2606_16688.no_missingPair_four_clique_of_cover`.
* `Papers.arxiv_2606_16688.not_card_le_twenty_one_of_cover`,
  `Papers.arxiv_2606_16688.twenty_two_le_card_of_cover_eight_four_two`,
  `Papers.arxiv_2606_16688.twenty_two_le_minCoveringCard_eight_four_two`.
* `Papers.arxiv_2606_16688.not_card_filter_pos_fiberExcess_le_five_of_cover_le_twenty_two`,
  `Papers.arxiv_2606_16688.sum_fiberExcess_eq_six_of_cover_card_eq_twenty_two`,
  `Papers.arxiv_2606_16688.card_filter_pos_fiberExcess_eq_six_of_cover_card_eq_twenty_two`,
  `Papers.arxiv_2606_16688.fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two`,
  `Papers.arxiv_2606_16688.card_filter_fiberExcess_eq_one_of_cover_card_eq_twenty_two`,
  `Papers.arxiv_2606_16688.card_filter_fiberExcess_eq_zero_of_cover_card_eq_twenty_two`,
  `Papers.arxiv_2606_16688.five_le_card_missingRightNeighbors_of_cover_card_eq_twenty_two`,
  `Papers.arxiv_2606_16688.six_le_card_missingRightNeighbors_of_fiberExcess_eq_zero`,
  `Papers.arxiv_2606_16688.five_le_card_missingLeftNeighbors_of_cover_card_eq_twenty_two`,
  `Papers.arxiv_2606_16688.six_le_card_missingLeftNeighbors_of_fiberExcess_eq_zero`.

## Source correspondence
* `K8_4_2_exact23_draft.tex` (`arXiv:2606.16688v1`), §§5.1–5.4:
  * `\label{subsec:fibers-baseline}`: `coordDeleteFour`, `fiber`, `slice`, and distance bounds.
  * `\label{lem:fiber-lower}`: `fiber_nonempty_of_cover_le_twenty_two`,
    `fiber_card_ne_one_of_cover_le_twenty_two`, `two_le_card_fiber_of_cover_le_twenty_two`.
  * `\label{def:fiber-excess}`: `fiberExcess`, `sum_fiberExcess_eq`.
  * `\label{def:missing-profile}` and `\label{eq:missing-neighbor-row-bound}`:
    `missingPairGraph`, `missingRightNeighbors`, `missingLeftNeighbors`, and row/column bounds.
  * `\label{lem:missing-clique}`: `no_missingPair_four_clique_of_cover`.
  * `\label{prop:no-five-excess}`: `not_card_le_twenty_one_of_cover`,
    `twenty_two_le_card_of_cover_eight_four_two`, `twenty_two_le_minCoveringCard_eight_four_two`.
  * `\label{subsec:profile-classifier}` (balanced excess characterization):
    `sum_fiberExcess_eq_six_of_cover_card_eq_twenty_two`,
    `card_filter_pos_fiberExcess_eq_six_of_cover_card_eq_twenty_two`,
    `fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two`,
    `card_filter_fiberExcess_eq_one_of_cover_card_eq_twenty_two`,
    `card_filter_fiberExcess_eq_zero_of_cover_card_eq_twenty_two`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_16688

open Finset

section CoordinateDeletionFour

/-- Delete coordinate `i : Fin 4` from a length-`4` word `x : Fin 4 → α`, preserving the order
of the remaining three coordinates. -/
def coordDeleteFour {α : Type*} (i : Fin 4) (x : Fin 4 → α) : Fin 3 → α :=
  fun k ↦ x (i.succAbove k)

/-- Definitional expansion of `coordDeleteFour`. -/
theorem coordDeleteFour_def {α : Type*} (i : Fin 4) (x : Fin 4 → α) :
    coordDeleteFour i x = fun k ↦ x (i.succAbove k) := by rfl

/-- Evaluation of `coordDeleteFour i x` at coordinate `k : Fin 3`. -/
@[simp, grind =]
theorem coordDeleteFour_apply {α : Type*} (i : Fin 4) (x : Fin 4 → α) (k : Fin 3) :
    coordDeleteFour i x k = x (i.succAbove k) := by rfl

/-- Deleting coordinate `i` after inserting `a` at coordinate `i` recovers the tail `y`. -/
theorem coordDeleteFour_insertNth {α : Type*} (i : Fin 4) (a : α) (y : Fin 3 → α) :
    coordDeleteFour i (i.insertNth a y) = y := by
  ext k
  simp [coordDeleteFour_apply]

/-- Exact Hamming distance decomposition along coordinate `i : Fin 4` and the `3`-coordinate tail
`coordDeleteFour i`. -/
theorem hammingDist_eq_ite_add_coordDeleteFour {α : Type*} [DecidableEq α] (i : Fin 4)
    (x y : Fin 4 → α) :
    hammingDist x y =
      (if x i ≠ y i then 1 else 0) +
        hammingDist (coordDeleteFour i x) (coordDeleteFour i y) := by
  simp only [hammingDist, Finset.card_filter, coordDeleteFour_apply]
  exact Fin.sum_univ_succAbove (fun j : Fin 4 ↦ if x j ≠ y j then 1 else 0) i

/-- Deleting coordinate `i : Fin 4` does not increase Hamming distance. -/
theorem hammingDist_coordDeleteFour_le {α : Type*} [DecidableEq α] (i : Fin 4)
    (x y : Fin 4 → α) :
    hammingDist (coordDeleteFour i x) (coordDeleteFour i y) ≤ hammingDist x y := by
  rw [hammingDist_eq_ite_add_coordDeleteFour i x y]
  exact Nat.le_add_left _ _

/-- When `x` and `y` agree in coordinate `i`, their Hamming distance equals that of their
`coordDeleteFour i` projections. -/
theorem hammingDist_eq_coordDeleteFour_of_eq {α : Type*} [DecidableEq α] {i : Fin 4}
    {x y : Fin 4 → α} (heq : x i = y i) :
    hammingDist x y = hammingDist (coordDeleteFour i x) (coordDeleteFour i y) := by
  rw [hammingDist_eq_ite_add_coordDeleteFour i x y,
    ite_eq_right_iff.mpr (fun h ↦ absurd heq h), zero_add]

/-- When `x` and `y` differ in coordinate `i`, their Hamming distance is one plus the Hamming
distance of their `coordDeleteFour i` projections. -/
theorem hammingDist_eq_one_add_coordDeleteFour_of_ne {α : Type*} [DecidableEq α] {i : Fin 4}
    {x y : Fin 4 → α} (hne : x i ≠ y i) :
    hammingDist x y = 1 + hammingDist (coordDeleteFour i x) (coordDeleteFour i y) := by
  rw [hammingDist_eq_ite_add_coordDeleteFour i x y,
    ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]

/-- If two length-`4` words differ at coordinate `i` and lie within Hamming distance `2`, then
their `coordDeleteFour i` projections lie within Hamming distance `1`. -/
theorem hammingDist_coordDeleteFour_le_one_of_ne_of_hammingDist_le_two {α : Type*} [DecidableEq α]
    {i : Fin 4} {x y : Fin 4 → α} (hne : x i ≠ y i) (hle : hammingDist x y ≤ 2) :
    hammingDist (coordDeleteFour i x) (coordDeleteFour i y) ≤ 1 := by
  rw [hammingDist_eq_one_add_coordDeleteFour_of_ne hne] at hle
  omega

end CoordinateDeletionFour

section FibersAndSlices

/-- The fiber of `C : Finset (Fin 4 → Fin 8)` over coordinate `i : Fin 4` and symbol `a : Fin 8`. -/
def fiber (C : Finset (Fin 4 → Fin 8)) (i : Fin 4) (a : Fin 8) : Finset (Fin 4 → Fin 8) :=
  C.filter fun c ↦ c i = a

/-- Definitional expansion of `fiber`. -/
theorem fiber_def (C : Finset (Fin 4 → Fin 8)) (i : Fin 4) (a : Fin 8) :
    fiber C i a = C.filter fun c ↦ c i = a := by rfl

/-- Membership characterization of `fiber C i a`. -/
@[simp, grind =]
theorem mem_fiber {C : Finset (Fin 4 → Fin 8)} {i : Fin 4} {a : Fin 8} {c : Fin 4 → Fin 8} :
    c ∈ fiber C i a ↔ c ∈ C ∧ c i = a := by
  simp [fiber_def]

/-- Every word in `fiber C i a` belongs to `C`. -/
theorem fiber_subset (C : Finset (Fin 4 → Fin 8)) (i : Fin 4) (a : Fin 8) :
    fiber C i a ⊆ C :=
  Finset.filter_subset _ C

/-- For each fixed coordinate `i : Fin 4`, the eight fibers `fiber C i a` partition `C` and their
cardinalities sum to `C.card`. -/
theorem sum_card_fiber_eq (C : Finset (Fin 4 → Fin 8)) (i : Fin 4) :
    ∑ a : Fin 8, (fiber C i a).card = C.card := by
  symm
  simpa [fiber_def] using
    Finset.card_eq_sum_card_fiberwise (s := C) (t := Finset.univ) (f := fun c ↦ c i)
      (fun _ _ ↦ Finset.mem_univ _)

/-- The ambient coordinate slice of `Fin 4 → Fin 8` where coordinate `i` equals `a`. -/
def slice (i : Fin 4) (a : Fin 8) : Finset (Fin 4 → Fin 8) :=
  Finset.univ.filter fun x ↦ x i = a

/-- Definitional expansion of `slice`. -/
theorem slice_def (i : Fin 4) (a : Fin 8) :
    slice i a = Finset.univ.filter fun x ↦ x i = a := by rfl

/-- Membership characterization of `slice i a`. -/
@[simp, grind =]
theorem mem_slice {i : Fin 4} {a : Fin 8} {x : Fin 4 → Fin 8} :
    x ∈ slice i a ↔ x i = a := by
  simp [slice_def]

end FibersAndSlices

section FiberLowerBound

/-- Every fiber `fiber C i a` of a radius-`2` cover `C ⊆ Fin 4 → Fin 8` with `C.card ≤ 22` is
nonempty. -/
theorem fiber_nonempty_of_cover_le_twenty_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card ≤ 22)
    (i : Fin 4) (a : Fin 8) :
    (fiber C i a).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  let Cproj : Finset (Fin 3 → Fin 8) := C.image (coordDeleteFour i)
  have hC_ne : C.Nonempty := by
    obtain ⟨c, hc, -⟩ := hcov (fun _ ↦ a)
    exact ⟨c, hc⟩
  have hCproj_ne : (Cproj : Set (Fin 3 → Fin 8)).Nonempty :=
    Finset.coe_nonempty.mpr (hC_ne.image _)
  have hcov_proj : ∀ y : Fin 3 → Fin 8, ∃ d ∈ Cproj, hammingDist y d ≤ 1 := by
    intro y
    let x : Fin 4 → Fin 8 := i.insertNth a y
    obtain ⟨c, hcC, hdist⟩ := hcov x
    have hci_ne : c i ≠ a := by
      intro hci
      have hmem : c ∈ fiber C i a := mem_fiber.mpr ⟨hcC, hci⟩
      rw [hne] at hmem
      exact Finset.notMem_empty c hmem
    have hxi_ne : x i ≠ c i := by
      simpa [x] using hci_ne.symm
    have hproj_dist := hammingDist_coordDeleteFour_le_one_of_ne_of_hammingDist_le_two hxi_ne hdist
    rw [coordDeleteFour_insertNth] at hproj_dist
    exact ⟨coordDeleteFour i c, Finset.mem_image_of_mem _ hcC, hproj_dist⟩
  have hrad : TauCeti.coveringRadius (Cproj : Set (Fin 3 → Fin 8)) ≤ 1 := by
    rw [TauCeti.coveringRadius_le_iff hCproj_ne]
    intro y
    obtain ⟨d, hd, hdist⟩ := hcov_proj y
    refine ⟨d, hd, TauCeti.mem_hammingBall.mpr ?_⟩
    simpa [hammingDist_comm] using hdist
  have hvol_bnd := TauCeti.pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hCproj_ne hrad
  simp only [Fintype.card_fin] at hvol_bnd
  have hball : TauCeti.hammingBallVolume 8 3 1 = 22 := by
    rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
      TauCeti.hammingSphereVolume_def]
    decide
  have hcard_proj : Nat.card (Cproj : Set (Fin 3 → Fin 8)) ≤ 22 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans hcard
  rw [hball] at hvol_bnd
  have hmul : Nat.card (Cproj : Set (Fin 3 → Fin 8)) * 22 ≤ 22 * 22 :=
    Nat.mul_le_mul_right 22 hcard_proj
  omega

/-- No fiber `fiber C i a` of a radius-`2` cover `C ⊆ Fin 4 → Fin 8` with `C.card ≤ 22` can have
cardinality `1`. -/
theorem fiber_card_ne_one_of_cover_le_twenty_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card ≤ 22)
    (i : Fin 4) (a : Fin 8) :
    (fiber C i a).card ≠ 1 := by
  intro h1
  obtain ⟨c, hfib⟩ := Finset.card_eq_one.mp h1
  have hc_fib : c ∈ fiber C i a := by rw [hfib]; exact Finset.mem_singleton_self c
  obtain ⟨hcC, hci⟩ := mem_fiber.mp hc_fib
  let b : Fin 3 → Fin 8 := coordDeleteFour i c
  classical
  let inv (p z : Fin 8) : Fin 7 :=
    if h : z = p then 0 else (Fin.exists_succAbove_eq h).choose
  have hinv : ∀ p y, inv p (p.succAbove y) = y := by
    intro p y
    dsimp only [inv]
    split_ifs with h
    · exact absurd h (Fin.succAbove_ne p y)
    · exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq h).choose_spec
  let embed (y : Fin 3 → Fin 7) : Fin 3 → Fin 8 := fun k ↦ (b k).succAbove (y k)
  let project (z : Fin 3 → Fin 8) : Fin 3 → Fin 7 := fun k ↦ inv (b k) (z k)
  have hproj_dist : ∀ z y, hammingDist (project z) y ≤ hammingDist z (embed y) := by
    intro z y
    refine Finset.card_le_card fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hk ⊢
    intro heq
    apply hk
    dsimp only [project]
    rw [heq]
    exact hinv (b k) (y k)
  let C7 : Finset (Fin 3 → Fin 7) := (C.erase c).image fun d ↦ project (coordDeleteFour i d)
  have hcov7 : ∀ y : Fin 3 → Fin 7, ∃ e ∈ C7, hammingDist y e ≤ 1 := by
    intro y
    let x : Fin 4 → Fin 8 := i.insertNth a (embed y)
    have hxc : hammingDist x c = 3 := by
      have hxi : x i = c i := by simp [x, hci]
      rw [hammingDist_eq_coordDeleteFour_of_eq hxi, coordDeleteFour_insertNth]
      have hall : ∀ k : Fin 3, embed y k ≠ coordDeleteFour i c k := fun k ↦
        Fin.succAbove_ne (b k) (y k)
      have hfilt :
          (Finset.univ.filter fun k : Fin 3 ↦ embed y k ≠ coordDeleteFour i c k) = Finset.univ :=
        Finset.filter_eq_self.mpr fun k _ ↦ hall k
      rw [hammingDist, hfilt, Finset.card_univ, Fintype.card_fin]
    obtain ⟨d, hdC, hd_dist⟩ := hcov x
    have hdc : d ≠ c := by
      intro heq
      rw [heq, hxc] at hd_dist
      omega
    have hd_erase : d ∈ C.erase c := Finset.mem_erase.mpr ⟨hdc, hdC⟩
    have hdi_ne : d i ≠ a := by
      intro hdi
      have hd_fib : d ∈ fiber C i a := mem_fiber.mpr ⟨hdC, hdi⟩
      rw [hfib, Finset.mem_singleton] at hd_fib
      exact hdc hd_fib
    have hxi_ne : x i ≠ d i := by simpa [x] using hdi_ne.symm
    have hdist_tail := hammingDist_coordDeleteFour_le_one_of_ne_of_hammingDist_le_two hxi_ne hd_dist
    rw [coordDeleteFour_insertNth, hammingDist_comm] at hdist_tail
    refine ⟨project (coordDeleteFour i d), Finset.mem_image_of_mem _ hd_erase, ?_⟩
    rw [hammingDist_comm]
    exact (hproj_dist (coordDeleteFour i d) y).trans hdist_tail
  have h22 := twenty_two_le_card_of_cover_seven_three_one hcov7
  have hC7_le : C7.card ≤ 21 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem hcC]
    omega
  omega

/-- Every fiber `fiber C i a` of a radius-`2` cover `C ⊆ Fin 4 → Fin 8` with `C.card ≤ 22` has
cardinality at least `2`. -/
theorem two_le_card_fiber_of_cover_le_twenty_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card ≤ 22)
    (i : Fin 4) (a : Fin 8) :
    2 ≤ (fiber C i a).card := by
  have hpos : 0 < (fiber C i a).card :=
    Finset.card_pos.mpr (fiber_nonempty_of_cover_le_twenty_two hcov hcard i a)
  have hne1 : (fiber C i a).card ≠ 1 :=
    fiber_card_ne_one_of_cover_le_twenty_two hcov hcard i a
  omega

end FiberLowerBound

section FiberExcess

/-- Fiber excess of `C` over the two-word baseline at coordinate `i` and symbol `a`. -/
def fiberExcess (C : Finset (Fin 4 → Fin 8)) (i : Fin 4) (a : Fin 8) : ℕ :=
  (fiber C i a).card - 2

/-- Definitional expansion of `fiberExcess`. -/
theorem fiberExcess_def (C : Finset (Fin 4 → Fin 8)) (i : Fin 4) (a : Fin 8) :
    fiberExcess C i a = (fiber C i a).card - 2 := by rfl

/-- When a fiber has cardinality at least `2`, its size decomposes as `2 + fiberExcess C i a`. -/
theorem two_add_fiberExcess_eq_card_fiber {C : Finset (Fin 4 → Fin 8)} {i : Fin 4} {a : Fin 8}
    (hfib : 2 ≤ (fiber C i a).card) :
    2 + fiberExcess C i a = (fiber C i a).card := by
  rw [fiberExcess_def]
  omega

/-- If every fiber in coordinate `i` has cardinality at least `2`, then `16 ≤ C.card`. -/
theorem sixteen_le_card_of_two_le_card_fiber {C : Finset (Fin 4 → Fin 8)} {i : Fin 4}
    (hfib : ∀ a : Fin 8, 2 ≤ (fiber C i a).card) :
    16 ≤ C.card := by
  calc
    16 = ∑ _a : Fin 8, 2 := by simp
    _ ≤ ∑ a : Fin 8, (fiber C i a).card := Finset.sum_le_sum fun a _ ↦ hfib a
    _ = C.card := sum_card_fiber_eq C i

/-- When every fiber in coordinate `i` has size at least `2`, the fiber excesses in coordinate `i`
sum to `C.card - 16`. -/
theorem sum_fiberExcess_eq {C : Finset (Fin 4 → Fin 8)} {i : Fin 4}
    (hfib : ∀ a : Fin 8, 2 ≤ (fiber C i a).card) :
    ∑ a : Fin 8, fiberExcess C i a = C.card - 16 := by
  have h16 : 16 ≤ C.card := sixteen_le_card_of_two_le_card_fiber hfib
  have hsum : ∑ a : Fin 8, (2 + fiberExcess C i a) = C.card := by
    calc
      ∑ a : Fin 8, (2 + fiberExcess C i a) = ∑ a : Fin 8, (fiber C i a).card :=
        Finset.sum_congr rfl fun a _ ↦ two_add_fiberExcess_eq_card_fiber (hfib a)
      _ = C.card := sum_card_fiber_eq C i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- For any radius-`2` cover `C ⊆ Fin 4 → Fin 8` with `C.card ≤ 22` and any coordinate `i`, the
fiber excesses sum to `C.card - 16`. -/
theorem sum_fiberExcess_eq_of_cover_le_twenty_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card ≤ 22)
    (i : Fin 4) :
    ∑ a : Fin 8, fiberExcess C i a = C.card - 16 :=
  sum_fiberExcess_eq (two_le_card_fiber_of_cover_le_twenty_two hcov hcard i)

end FiberExcess

section MissingPairGraphs

/-- The bipartite missing-pair graph on `Fin 8 × Fin 8` for coordinate pair `(i, j)`: pairs
`(a, b)` such that no codeword `c ∈ C` has `c i = a` and `c j = b`. -/
def missingPairGraph (C : Finset (Fin 4 → Fin 8)) (i j : Fin 4) : Finset (Fin 8 × Fin 8) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ ¬ ∃ c ∈ C, c i = p.1 ∧ c j = p.2

/-- Definitional expansion of `missingPairGraph`. -/
theorem missingPairGraph_def (C : Finset (Fin 4 → Fin 8)) (i j : Fin 4) :
    missingPairGraph C i j =
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ ¬ ∃ c ∈ C, c i = p.1 ∧ c j = p.2 := by rfl

/-- Membership characterization of `missingPairGraph C i j`. -/
@[simp, grind =]
theorem mem_missingPairGraph {C : Finset (Fin 4 → Fin 8)} {i j : Fin 4} {p : Fin 8 × Fin 8} :
    p ∈ missingPairGraph C i j ↔ ¬ ∃ c ∈ C, c i = p.1 ∧ c j = p.2 := by
  simp [missingPairGraph_def]

/-- Right neighbors of symbol `u` in `missingPairGraph C i j`, i.e., symbols `v` in coordinate `j`
forming a missing pair `(u, v)`. -/
def missingRightNeighbors (C : Finset (Fin 4 → Fin 8)) (i j : Fin 4) (u : Fin 8) :
    Finset (Fin 8) :=
  Finset.univ.filter fun v ↦ (u, v) ∈ missingPairGraph C i j

/-- Definitional expansion of `missingRightNeighbors`. -/
theorem missingRightNeighbors_def (C : Finset (Fin 4 → Fin 8)) (i j : Fin 4) (u : Fin 8) :
    missingRightNeighbors C i j u =
      Finset.univ.filter fun v ↦ (u, v) ∈ missingPairGraph C i j := by rfl

/-- Membership characterization of `missingRightNeighbors C i j u`. -/
@[simp, grind =]
theorem mem_missingRightNeighbors {C : Finset (Fin 4 → Fin 8)} {i j : Fin 4} {u v : Fin 8} :
    v ∈ missingRightNeighbors C i j u ↔ (u, v) ∈ missingPairGraph C i j := by
  simp [missingRightNeighbors_def]

/-- Left neighbors of symbol `v` in `missingPairGraph C i j`, i.e., symbols `u` in coordinate `i`
forming a missing pair `(u, v)`. -/
def missingLeftNeighbors (C : Finset (Fin 4 → Fin 8)) (i j : Fin 4) (v : Fin 8) :
    Finset (Fin 8) :=
  Finset.univ.filter fun u ↦ (u, v) ∈ missingPairGraph C i j

/-- Definitional expansion of `missingLeftNeighbors`. -/
theorem missingLeftNeighbors_def (C : Finset (Fin 4 → Fin 8)) (i j : Fin 4) (v : Fin 8) :
    missingLeftNeighbors C i j v =
      Finset.univ.filter fun u ↦ (u, v) ∈ missingPairGraph C i j := by rfl

/-- Membership characterization of `missingLeftNeighbors C i j v`. -/
@[simp, grind =]
theorem mem_missingLeftNeighbors {C : Finset (Fin 4 → Fin 8)} {i j : Fin 4} {u v : Fin 8} :
    u ∈ missingLeftNeighbors C i j v ↔ (u, v) ∈ missingPairGraph C i j := by
  simp [missingLeftNeighbors_def]

/-- Row sum bound for `missingRightNeighbors`: missing right neighbors plus fiber cardinality is at
least `8`. -/
theorem eight_le_card_missingRightNeighbors_add_card_fiber (C : Finset (Fin 4 → Fin 8))
    (i j : Fin 4) (u : Fin 8) :
    8 ≤ (missingRightNeighbors C i j u).card + (fiber C i u).card := by
  let img : Finset (Fin 8) := (fiber C i u).image fun c ↦ c j
  have huniv : (Finset.univ : Finset (Fin 8)) ⊆ missingRightNeighbors C i j u ∪ img := by
    intro v _
    by_cases hv : v ∈ missingRightNeighbors C i j u
    · exact Finset.mem_union_left _ hv
    · rw [mem_missingRightNeighbors, mem_missingPairGraph] at hv
      push Not at hv
      obtain ⟨c, hcC, hci, hcj⟩ := hv
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, mem_fiber.mpr ⟨hcC, hci⟩, hcj⟩)
  have h8 : 8 ≤ (missingRightNeighbors C i j u).card + img.card := by
    calc
      8 = (Finset.univ : Finset (Fin 8)).card := by decide
      _ ≤ (missingRightNeighbors C i j u ∪ img).card := Finset.card_le_card huniv
      _ ≤ (missingRightNeighbors C i j u).card + img.card := Finset.card_union_le _ _
  exact h8.trans (Nat.add_le_add_left Finset.card_image_le _)

/-- Row degree sum bound in terms of `fiberExcess` when the fiber has size at least `2`. -/
theorem six_le_card_missingRightNeighbors_add_fiberExcess {C : Finset (Fin 4 → Fin 8)}
    {i j : Fin 4} {u : Fin 8} (hfib : 2 ≤ (fiber C i u).card) :
    6 ≤ (missingRightNeighbors C i j u).card + fiberExcess C i u := by
  have h8 := eight_le_card_missingRightNeighbors_add_card_fiber C i j u
  rw [← two_add_fiberExcess_eq_card_fiber hfib] at h8
  omega

/-- Row degree lower bound `6 - fiberExcess C i u ≤ (missingRightNeighbors C i j u).card` when the
fiber has size at least `2`. -/
theorem sub_fiberExcess_le_card_missingRightNeighbors {C : Finset (Fin 4 → Fin 8)}
    {i j : Fin 4} {u : Fin 8} (hfib : 2 ≤ (fiber C i u).card) :
    6 - fiberExcess C i u ≤ (missingRightNeighbors C i j u).card := by
  have h6 := six_le_card_missingRightNeighbors_add_fiberExcess (j := j) hfib
  omega

/-- Column sum bound for `missingLeftNeighbors`: missing left neighbors plus fiber cardinality is
at least `8`. -/
theorem eight_le_card_missingLeftNeighbors_add_card_fiber (C : Finset (Fin 4 → Fin 8))
    (i j : Fin 4) (v : Fin 8) :
    8 ≤ (missingLeftNeighbors C i j v).card + (fiber C j v).card := by
  let img : Finset (Fin 8) := (fiber C j v).image fun c ↦ c i
  have huniv : (Finset.univ : Finset (Fin 8)) ⊆ missingLeftNeighbors C i j v ∪ img := by
    intro u _
    by_cases hu : u ∈ missingLeftNeighbors C i j v
    · exact Finset.mem_union_left _ hu
    · rw [mem_missingLeftNeighbors, mem_missingPairGraph] at hu
      push Not at hu
      obtain ⟨c, hcC, hci, hcj⟩ := hu
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, mem_fiber.mpr ⟨hcC, hcj⟩, hci⟩)
  have h8 : 8 ≤ (missingLeftNeighbors C i j v).card + img.card := by
    calc
      8 = (Finset.univ : Finset (Fin 8)).card := by decide
      _ ≤ (missingLeftNeighbors C i j v ∪ img).card := Finset.card_le_card huniv
      _ ≤ (missingLeftNeighbors C i j v).card + img.card := Finset.card_union_le _ _
  exact h8.trans (Nat.add_le_add_left Finset.card_image_le _)

/-- Column degree sum bound in terms of `fiberExcess` when the fiber has size at least `2`. -/
theorem six_le_card_missingLeftNeighbors_add_fiberExcess {C : Finset (Fin 4 → Fin 8)}
    {i j : Fin 4} {v : Fin 8} (hfib : 2 ≤ (fiber C j v).card) :
    6 ≤ (missingLeftNeighbors C i j v).card + fiberExcess C j v := by
  have h8 := eight_le_card_missingLeftNeighbors_add_card_fiber C i j v
  rw [← two_add_fiberExcess_eq_card_fiber hfib] at h8
  omega

/-- Column degree lower bound `6 - fiberExcess C j v ≤ (missingLeftNeighbors C i j v).card` when
the fiber has size at least `2`. -/
theorem sub_fiberExcess_le_card_missingLeftNeighbors {C : Finset (Fin 4 → Fin 8)}
    {i j : Fin 4} {v : Fin 8} (hfib : 2 ≤ (fiber C j v).card) :
    6 - fiberExcess C j v ≤ (missingLeftNeighbors C i j v).card := by
  have h6 := six_le_card_missingLeftNeighbors_add_fiberExcess (i := i) hfib
  omega

end MissingPairGraphs

section MissingPairClique

/-- Two length-`4` words at Hamming distance at most `2` agree on at least one pair of coordinates
`i < j`. -/
theorem exists_pair_lt_eq_of_hammingDist_le_two {α : Type*} [DecidableEq α]
    {x y : Fin 4 → α} (hdist : hammingDist x y ≤ 2) :
    ∃ i j : Fin 4, i < j ∧ x i = y i ∧ x j = y j := by
  let eqs : Finset (Fin 4) := Finset.univ.filter fun k ↦ x k = y k
  let diffs : Finset (Fin 4) := Finset.univ.filter fun k ↦ x k ≠ y k
  have hdiffs_eq : diffs = Finset.univ \ eqs := by
    ext k
    simp [diffs, eqs]
  have hdiff : diffs.card ≤ 2 := by
    simpa [diffs, hammingDist] using hdist
  have heqs_le : eqs.card ≤ 4 :=
    (Finset.card_le_univ eqs).trans_eq (Fintype.card_fin 4)
  rw [hdiffs_eq, Finset.card_sdiff_of_subset (Finset.subset_univ eqs), Finset.card_univ,
    Fintype.card_fin] at hdiff
  have heq_card : 1 < eqs.card := by omega
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp heq_card
  simp only [eqs, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, hi, hj⟩
  · exact ⟨j, i, hji, hj, hi⟩

/-- The six missing-pair graphs of any radius-`2` cover `C ⊆ Fin 4 → Fin 8` contain no
simultaneous four-partite clique. -/
theorem no_missingPair_four_clique_of_cover {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (a b c d : Fin 8) :
    ¬ ((a, b) ∈ missingPairGraph C 0 1 ∧ (a, c) ∈ missingPairGraph C 0 2 ∧
      (a, d) ∈ missingPairGraph C 0 3 ∧ (b, c) ∈ missingPairGraph C 1 2 ∧
      (b, d) ∈ missingPairGraph C 1 3 ∧ (c, d) ∈ missingPairGraph C 2 3) := by
  rintro ⟨hab, hac, had, hbc, hbd, hcd⟩
  let x : Fin 4 → Fin 8 := fun k ↦ match k with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  obtain ⟨e, heC, hdist⟩ := hcov x
  obtain ⟨i, j, hij, hi, hj⟩ := exists_pair_lt_eq_of_hammingDist_le_two hdist
  fin_cases i <;> fin_cases j <;> simp only [x] at hi hj
  all_goals first
    | exact absurd hij (by decide)
    | exact (mem_missingPairGraph.mp hab) ⟨e, heC, hi.symm, hj.symm⟩
    | exact (mem_missingPairGraph.mp hac) ⟨e, heC, hi.symm, hj.symm⟩
    | exact (mem_missingPairGraph.mp had) ⟨e, heC, hi.symm, hj.symm⟩
    | exact (mem_missingPairGraph.mp hbc) ⟨e, heC, hi.symm, hj.symm⟩
    | exact (mem_missingPairGraph.mp hbd) ⟨e, heC, hi.symm, hj.symm⟩
    | exact (mem_missingPairGraph.mp hcd) ⟨e, heC, hi.symm, hj.symm⟩

end MissingPairClique

section ExcludingSmallCoversAndBalancedExcess

private lemma card_add_le_card_inter_add_eight (A B : Finset (Fin 8)) :
    A.card + B.card ≤ (A ∩ B).card + 8 := by
  have h := Finset.card_inter_add_card_union A B
  have hu : (A ∪ B).card ≤ 8 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
  omega

private lemma exists_fiberExcess_eq_zero_of_sum_le_six {C : Finset (Fin 4 → Fin 8)} {i : Fin 4}
    (hsum : ∑ x : Fin 8, fiberExcess C i x ≤ 6) :
    ∃ x : Fin 8, fiberExcess C i x = 0 := by
  by_contra h
  push Not at h
  have hge : ∀ x : Fin 8, 1 ≤ fiberExcess C i x := fun x ↦ Nat.pos_of_ne_zero (h x)
  have h8 : 8 ≤ ∑ x : Fin 8, fiberExcess C i x := by
    calc
      8 = ∑ _x : Fin 8, 1 := by simp
      _ ≤ ∑ x : Fin 8, fiberExcess C i x := Finset.sum_le_sum fun x _ ↦ hge x
  omega

private lemma exists_mem_fiberExcess_le_one_of_sum_le_six {C : Finset (Fin 4 → Fin 8)} {i : Fin 4}
    {S : Finset (Fin 8)} (hS : 4 ≤ S.card) (hsum : ∑ x : Fin 8, fiberExcess C i x ≤ 6) :
    ∃ x ∈ S, fiberExcess C i x ≤ 1 := by
  by_contra h
  push Not at h
  have hsumS : 8 ≤ ∑ x ∈ S, fiberExcess C i x := by
    calc
      8 ≤ S.card * 2 := by omega
      _ = ∑ _x ∈ S, 2 := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, fiberExcess C i x := Finset.sum_le_sum fun x hx ↦ h x hx
  have hle : ∑ x ∈ S, fiberExcess C i x ≤ ∑ x : Fin 8, fiberExcess C i x :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  omega

private lemma exists_mem_fiberExcess_eq_zero_of_filter_pos_le_five {C : Finset (Fin 4 → Fin 8)}
    {i : Fin 4} {S : Finset (Fin 8)} (hS : 6 ≤ S.card)
    (hpos : (Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C i a).card ≤ 5) :
    ∃ a ∈ S, fiberExcess C i a = 0 := by
  let P : Finset (Fin 8) := Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C i a
  have hP_le : P.card ≤ 5 := hpos
  have hnot : ¬ S ⊆ P := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨a, haS, haP⟩ := Finset.not_subset.mp hnot
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at haP
  exact ⟨a, haS, haP⟩

private lemma false_of_cover_le_twenty_two_of_filter_pos_card_le_five
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card ≤ 22)
    (h0 : (Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C 0 a).card ≤ 5) :
    False := by
  have hfib := two_le_card_fiber_of_cover_le_twenty_two hcov hcard
  have hsum : ∀ k : Fin 4, ∑ x : Fin 8, fiberExcess C k x ≤ 6 := fun k ↦ by
    rw [sum_fiberExcess_eq (hfib k)]
    omega
  obtain ⟨b, hb⟩ := exists_fiberExcess_eq_zero_of_sum_le_six (hsum 1)
  have hN01_col : 6 ≤ (missingLeftNeighbors C 0 1 b).card := by
    have := sub_fiberExcess_le_card_missingLeftNeighbors (i := 0) (hfib 1 b)
    omega
  obtain ⟨a, haN, ha⟩ := exists_mem_fiberExcess_eq_zero_of_filter_pos_le_five hN01_col h0
  have hab : (a, b) ∈ missingPairGraph C 0 1 := mem_missingLeftNeighbors.mp haN
  have h02 : 6 ≤ (missingRightNeighbors C 0 2 a).card := by
    have := sub_fiberExcess_le_card_missingRightNeighbors (j := 2) (hfib 0 a)
    omega
  have h12 : 6 ≤ (missingRightNeighbors C 1 2 b).card := by
    have := sub_fiberExcess_le_card_missingRightNeighbors (j := 2) (hfib 1 b)
    omega
  have h012 : 4 ≤ (missingRightNeighbors C 0 2 a ∩ missingRightNeighbors C 1 2 b).card := by
    have := card_add_le_card_inter_add_eight
      (missingRightNeighbors C 0 2 a) (missingRightNeighbors C 1 2 b)
    omega
  obtain ⟨c, hcN, hc⟩ := exists_mem_fiberExcess_le_one_of_sum_le_six h012 (hsum 2)
  rw [Finset.mem_inter, mem_missingRightNeighbors, mem_missingRightNeighbors] at hcN
  have h23 : 5 ≤ (missingRightNeighbors C 2 3 c).card := by
    have := sub_fiberExcess_le_card_missingRightNeighbors (j := 3) (hfib 2 c)
    omega
  have h03 : 6 ≤ (missingRightNeighbors C 0 3 a).card := by
    have := sub_fiberExcess_le_card_missingRightNeighbors (j := 3) (hfib 0 a)
    omega
  have h13 : 6 ≤ (missingRightNeighbors C 1 3 b).card := by
    have := sub_fiberExcess_le_card_missingRightNeighbors (j := 3) (hfib 1 b)
    omega
  have h013 : 4 ≤ (missingRightNeighbors C 0 3 a ∩ missingRightNeighbors C 1 3 b).card := by
    have := card_add_le_card_inter_add_eight
      (missingRightNeighbors C 0 3 a) (missingRightNeighbors C 1 3 b)
    omega
  have h0123 : 1 ≤ ((missingRightNeighbors C 0 3 a ∩ missingRightNeighbors C 1 3 b) ∩
      missingRightNeighbors C 2 3 c).card := by
    have := card_add_le_card_inter_add_eight
      (missingRightNeighbors C 0 3 a ∩ missingRightNeighbors C 1 3 b)
      (missingRightNeighbors C 2 3 c)
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp h0123
  rw [Finset.mem_inter, Finset.mem_inter, mem_missingRightNeighbors,
    mem_missingRightNeighbors, mem_missingRightNeighbors] at hd
  exact no_missingPair_four_clique_of_cover hcov a b c d
    ⟨hab, hcN.1, hd.1.1, hcN.2, hd.1.2, hd.2⟩

/-- No radius-`2` covering code `C ⊆ Fin 4 → Fin 8` has cardinality at most `21`. -/
theorem not_card_le_twenty_one_of_cover {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) :
    ¬ C.card ≤ 21 := by
  intro hle
  have hcard : C.card ≤ 22 := by omega
  have hsum0 : ∑ a : Fin 8, fiberExcess C 0 a ≤ 5 := by
    rw [sum_fiberExcess_eq_of_cover_le_twenty_two hcov hcard 0]
    omega
  let P : Finset (Fin 8) := Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C 0 a
  have hP : P.card ≤ 5 := by
    have h1 : P.card ≤ ∑ a ∈ P, fiberExcess C 0 a := by
      calc
        P.card = ∑ _a ∈ P, 1 := by simp
        _ ≤ ∑ a ∈ P, fiberExcess C 0 a := Finset.sum_le_sum fun a ha ↦
          (Finset.mem_filter.mp ha).2
    have h2 : ∑ a ∈ P, fiberExcess C 0 a ≤ ∑ a : Fin 8, fiberExcess C 0 a :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ P)
    omega
  exact false_of_cover_le_twenty_two_of_filter_pos_card_le_five hcov hcard hP

/-- Any radius-`2` covering code `C ⊆ Fin 4 → Fin 8` has cardinality at least `22`. -/
theorem twenty_two_le_card_of_cover_eight_four_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) :
    22 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  exact not_card_le_twenty_one_of_cover hcov (by omega)

/-- Lower bound `22 ≤ TauCeti.minCoveringCard 8 4 2` on the minimal octonary covering
cardinality. -/
theorem twenty_two_le_minCoveringCard_eight_four_two :
    22 ≤ TauCeti.minCoveringCard 8 4 2 :=
  le_minCoveringCard_of_forall_cover (by decide) 4 2 22
    fun _ hcov ↦ twenty_two_le_card_of_cover_eight_four_two hcov

/-- In any radius-`2` cover `C ⊆ Fin 4 → Fin 8` with `C.card ≤ 22`, every coordinate `i : Fin 4`
has strictly more than `5` symbols of positive fiber excess. -/
theorem not_card_filter_pos_fiberExcess_le_five_of_cover_le_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card ≤ 22) (i : Fin 4) :
    ¬ (Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C i a).card ≤ 5 := by
  intro hi
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let f : (Fin 4 → Fin 8) → (Fin 4 → Fin 8) := fun c k ↦ c (σ k)
  let C' : Finset (Fin 4 → Fin 8) := C.image f
  have hcard' : C'.card ≤ 22 := Finset.card_image_le.trans hcard
  have hcov' : ∀ x : Fin 4 → Fin 8, ∃ c' ∈ C', hammingDist x c' ≤ 2 := by
    intro x
    obtain ⟨c, hcC, hdist⟩ := hcov (fun k ↦ x (σ⁻¹ k))
    refine ⟨f c, Finset.mem_image_of_mem f hcC, ?_⟩
    have hdist_eq : hammingDist x (f c) = hammingDist (fun k ↦ x (σ⁻¹ k)) c := by
      simp only [hammingDist, Finset.card_filter, f]
      exact Fintype.sum_equiv σ (fun j ↦ if x j ≠ c (σ j) then 1 else 0)
        (fun j ↦ if x (σ⁻¹ j) ≠ c j then 1 else 0) fun j ↦ by simp
    omega
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    funext k
    have hk := congrFun h (σ⁻¹ k)
    simpa [f] using hk
  have hfib_card : ∀ a : Fin 8, (fiber C' 0 a).card = (fiber C i a).card := by
    intro a
    have hfib_eq : fiber C' 0 a = (fiber C i a).image f := by
      ext c'
      simp only [mem_fiber, Finset.mem_image, C']
      constructor
      · rintro ⟨⟨c, hcC, rfl⟩, hc0⟩
        refine ⟨c, ⟨hcC, ?_⟩, rfl⟩
        simpa [f, σ] using hc0
      · rintro ⟨c, ⟨hcC, hci⟩, rfl⟩
        refine ⟨⟨c, hcC, rfl⟩, ?_⟩
        simpa [f, σ] using hci
    rw [hfib_eq, Finset.card_image_of_injective _ hf_inj]
  have hex_eq : ∀ a : Fin 8, fiberExcess C' 0 a = fiberExcess C i a := fun a ↦ by
    simp [fiberExcess_def, hfib_card a]
  have h0 : (Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C' 0 a).card ≤ 5 := by
    simpa [hex_eq] using hi
  exact false_of_cover_le_twenty_two_of_filter_pos_card_le_five hcov' hcard' h0

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, the fiber excesses in each coordinate sum
to `6`. -/
theorem sum_fiberExcess_eq_six_of_cover_card_eq_twenty_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    (i : Fin 4) :
    ∑ a : Fin 8, fiberExcess C i a = 6 := by
  rw [sum_fiberExcess_eq_of_cover_le_twenty_two hcov hcard.le i, hcard]

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, every coordinate has exactly `6`
symbols of strictly positive fiber excess. -/
theorem card_filter_pos_fiberExcess_eq_six_of_cover_card_eq_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card = 22) (i : Fin 4) :
    (Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C i a).card = 6 := by
  let P : Finset (Fin 8) := Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C i a
  have hgt5 : ¬ P.card ≤ 5 :=
    not_card_filter_pos_fiberExcess_le_five_of_cover_le_twenty_two hcov hcard.le i
  have h6le : 6 ≤ P.card := by omega
  have hle6 : P.card ≤ 6 := by
    have h1 : P.card ≤ ∑ a ∈ P, fiberExcess C i a := by
      calc
        P.card = ∑ _a ∈ P, 1 := by simp
        _ ≤ ∑ a ∈ P, fiberExcess C i a := Finset.sum_le_sum fun a ha ↦
          (Finset.mem_filter.mp ha).2
    have h2 : ∑ a ∈ P, fiberExcess C i a ≤ ∑ a : Fin 8, fiberExcess C i a :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ P)
    have hsum := sum_fiberExcess_eq_six_of_cover_card_eq_twenty_two hcov hcard i
    omega
  change P.card = 6
  omega

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, every fiber excess value is `0` or
`1`. -/
theorem fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    (i : Fin 4) (a : Fin 8) :
    fiberExcess C i a = 0 ∨ fiberExcess C i a = 1 := by
  by_contra h
  have h2 : 2 ≤ fiberExcess C i a := by omega
  let P : Finset (Fin 8) := Finset.univ.filter fun b : Fin 8 ↦ 0 < fiberExcess C i b
  have hP6 : P.card = 6 :=
    card_filter_pos_fiberExcess_eq_six_of_cover_card_eq_twenty_two hcov hcard i
  have haP : a ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩
  have hsplit := Finset.add_sum_erase P (fun b ↦ fiberExcess C i b) haP
  have herase_card : (P.erase a).card = 5 := by
    rw [Finset.card_erase_of_mem haP, hP6]
  have herase_sum : 5 ≤ ∑ b ∈ P.erase a, fiberExcess C i b := by
    calc
      5 = ∑ _b ∈ P.erase a, 1 := by simp [herase_card]
      _ ≤ ∑ b ∈ P.erase a, fiberExcess C i b := Finset.sum_le_sum fun b hb ↦
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
  have hP_sum : ∑ b ∈ P, fiberExcess C i b ≤ ∑ b : Fin 8, fiberExcess C i b :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ P)
  have hsum := sum_fiberExcess_eq_six_of_cover_card_eq_twenty_two hcov hcard i
  omega

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, every coordinate has exactly `6`
symbols of fiber excess `1`. -/
theorem card_filter_fiberExcess_eq_one_of_cover_card_eq_twenty_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    (i : Fin 4) :
    (Finset.univ.filter fun a : Fin 8 ↦ fiberExcess C i a = 1).card = 6 := by
  have hfilt : (Finset.univ.filter fun a : Fin 8 ↦ fiberExcess C i a = 1) =
      Finset.univ.filter fun a : Fin 8 ↦ 0 < fiberExcess C i a := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two hcov hcard i a with h0 | h1 <;>
      omega
  rw [hfilt]
  exact card_filter_pos_fiberExcess_eq_six_of_cover_card_eq_twenty_two hcov hcard i

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, every coordinate has exactly `2`
symbols of fiber excess `0`. -/
theorem card_filter_fiberExcess_eq_zero_of_cover_card_eq_twenty_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    (i : Fin 4) :
    (Finset.univ.filter fun a : Fin 8 ↦ fiberExcess C i a = 0).card = 2 := by
  let S0 : Finset (Fin 8) := Finset.univ.filter fun a : Fin 8 ↦ fiberExcess C i a = 0
  let S1 : Finset (Fin 8) := Finset.univ.filter fun a : Fin 8 ↦ fiberExcess C i a = 1
  have hS0_eq : S0 = Finset.univ \ S1 := by
    ext a
    simp only [S0, S1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two hcov hcard i a with h0 | h1 <;>
      omega
  have hS1 : S1.card = 6 :=
    card_filter_fiberExcess_eq_one_of_cover_card_eq_twenty_two hcov hcard i
  change S0.card = 2
  rw [hS0_eq, Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_univ,
    Fintype.card_fin, hS1]

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, every row of `missingPairGraph C i j`
has at least `5` missing right neighbors. -/
theorem five_le_card_missingRightNeighbors_of_cover_card_eq_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card = 22) (i j : Fin 4) (u : Fin 8) :
    5 ≤ (missingRightNeighbors C i j u).card := by
  have hfib := two_le_card_fiber_of_cover_le_twenty_two hcov hcard.le i u
  have hsub := sub_fiberExcess_le_card_missingRightNeighbors (j := j) hfib
  rcases fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two hcov hcard i u with h0 | h1 <;>
    omega

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, every zero-excess row of
`missingPairGraph C i j` has at least `6` missing right neighbors. -/
theorem six_le_card_missingRightNeighbors_of_fiberExcess_eq_zero {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    {i : Fin 4} {u : Fin 8} (hu : fiberExcess C i u = 0) (j : Fin 4) :
    6 ≤ (missingRightNeighbors C i j u).card := by
  have hfib := two_le_card_fiber_of_cover_le_twenty_two hcov hcard.le i u
  have hsub := sub_fiberExcess_le_card_missingRightNeighbors (j := j) hfib
  omega

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, every column of `missingPairGraph C i j`
has at least `5` missing left neighbors. -/
theorem five_le_card_missingLeftNeighbors_of_cover_card_eq_twenty_two
    {C : Finset (Fin 4 → Fin 8)} (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2)
    (hcard : C.card = 22) (i j : Fin 4) (v : Fin 8) :
    5 ≤ (missingLeftNeighbors C i j v).card := by
  have hfib := two_le_card_fiber_of_cover_le_twenty_two hcov hcard.le j v
  have hsub := sub_fiberExcess_le_card_missingLeftNeighbors (i := i) hfib
  rcases fiberExcess_eq_zero_or_one_of_cover_card_eq_twenty_two hcov hcard j v with h0 | h1 <;>
    omega

/-- In any `22`-word radius-`2` cover `C ⊆ Fin 4 → Fin 8`, every zero-excess column of
`missingPairGraph C i j` has at least `6` missing left neighbors. -/
theorem six_le_card_missingLeftNeighbors_of_fiberExcess_eq_zero {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) (hcard : C.card = 22)
    {j : Fin 4} {v : Fin 8} (hv : fiberExcess C j v = 0) (i : Fin 4) :
    6 ≤ (missingLeftNeighbors C i j v).card := by
  have hfib := two_le_card_fiber_of_cover_le_twenty_two hcov hcard.le j v
  have hsub := sub_fiberExcess_le_card_missingLeftNeighbors (i := i) hfib
  omega

end ExcludingSmallCoversAndBalancedExcess

end Papers.arxiv_2606_16688
