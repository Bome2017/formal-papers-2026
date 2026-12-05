module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kai Wang and Guodong Zhou, "A Symmetric Counterexample to
the Snashall--Solberg Conjecture", arXiv:2608.17706 (2026-08-18),
https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 Kai Wang
and Guodong Zhou, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2608_17706/README.md. -/

public import PaperLib.RingTheory.HochschildCohomology.Cohomology
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2608_17706.XuSnashallAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Bar-Complex Shuffle Evaluation and Cocycle Constraints on the Xu--Snashall Algebra

This module develops the signed `(a, b)`-shuffle functional on the Hochschild cochain complex of
`XuSnashallAlgebra K` over an arbitrary commutative ring `K` and establishes the coboundary,
parity, support, cup-product, and radical nilpotence properties used in the bar-to-Koszul
comparison.

## Main definitions

* `Papers.arxiv_2608_17706.ABWord`, `Papers.arxiv_2608_17706.abTuple`: binary words in
  `{a, b}^n` and their evaluation as tuples in `XuSnashallAlgebra K`.
* `Papers.arxiv_2608_17706.countA`, `Papers.arxiv_2608_17706.countB`,
  `Papers.arxiv_2608_17706.wordInv`: letter counts and `(b, a)`-inversion number.
* `Papers.arxiv_2608_17706.appendABWord`, `Papers.arxiv_2608_17706.swapAdj`: concatenation and
  adjacent transposition of binary words.
* `Papers.arxiv_2608_17706.shuffles`, `Papers.arxiv_2608_17706.shuffleSum`,
  `Papers.arxiv_2608_17706.shuffleCoeff`: `(p, q)`-shuffle finset, signed shuffle sum in
  `XuSnashallAlgebra K`, and its vertex-`1` projection in `K`.
* `Papers.arxiv_2608_17706.aPowCTuple`: the `(n + 1)`-tuple `(a, …, a, c)`.

## Main results

* `Papers.arxiv_2608_17706.wordInv_cons_false`, `Papers.arxiv_2608_17706.wordInv_cons_true`,
  `Papers.arxiv_2608_17706.wordInv_snoc_false`, `Papers.arxiv_2608_17706.wordInv_snoc_true`,
  `Papers.arxiv_2608_17706.wordInv_appendABWord`,
  `Papers.arxiv_2608_17706.negOnePow_wordInv_swapAdj`: inversion formulas for `(a, b)`-words.
* `Papers.arxiv_2608_17706.sum_shuffles_contractNth_eq_zero`,
  `Papers.arxiv_2608_17706.shuffleSum_hochschildCoboundaryDeg`: characteristic-free interior
  cancellation and fundamental shuffle-coboundary identity.
* `Papers.arxiv_2608_17706.shuffleCoeff_eq_zero_of_mem_coboundariesDeg`,
  `Papers.arxiv_2608_17706.two_mul_shuffleCoeff_of_odd_left`,
  `Papers.arxiv_2608_17706.two_mul_shuffleCoeff_of_odd_right`,
  `Papers.arxiv_2608_17706.shuffleCoeff_zero_right_of_cocycle`: coboundary vanishing and
  cocycle constraints.
* `Papers.arxiv_2608_17706.shuffleCoeff_cupProduct`,
  `Papers.arxiv_2608_17706.shuffleCoeff_cupProduct_of_cocycle`: signed and cocycle sign-free
  cup-product formulas for `shuffleCoeff`.
* `Papers.arxiv_2608_17706.isNilpotent_mkDeg_of_mem_xuSnashallRad`,
  `Papers.arxiv_2608_17706.mem_xuSnashallRad_of_mem_center_of_vertexOneProj_eq_zero`:
  cube-zero nilpotence of radical-valued cocycles and degree-`0` center characterization.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
via the bar-to-Koszul shuffle comparison on `XuSnashallAlgebra K`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open RingTheory

/-! ### 1. Binary `(a, b)`-words and inversions -/

section Words

/-- Binary word of length `n` over `{a, b}`, where `false` encodes `a` and `true` encodes `b`. -/
abbrev ABWord (n : ℕ) : Type := Fin n → Bool

/-- Evaluate a binary `(a, b)`-word `w` as an `n`-tuple in `XuSnashallAlgebra K`. -/
noncomputable def abTuple (K : Type*) [CommRing K] {n : ℕ} (w : ABWord n) :
    Fin n → XuSnashallAlgebra K :=
  fun i ↦ if w i then XuSnashallAlgebra.b else XuSnashallAlgebra.a

/-- Definitional unfolding of `abTuple`. -/
theorem abTuple_def (K : Type*) [CommRing K] {n : ℕ} (w : ABWord n) :
    abTuple K w = fun i ↦ if w i then XuSnashallAlgebra.b else XuSnashallAlgebra.a := by
  rfl

@[simp]
theorem abTuple_apply (K : Type*) [CommRing K] {n : ℕ} (w : ABWord n) (i : Fin n) :
    abTuple K w i = if w i then XuSnashallAlgebra.b else XuSnashallAlgebra.a := by
  rfl

/-- `abTuple` commutes with `Fin.tail`. -/
theorem abTuple_tail (K : Type*) [CommRing K] {n : ℕ} (w : ABWord (n + 1)) :
    Fin.tail (abTuple K w) = abTuple K (Fin.tail w) := by
  funext i; rfl

/-- `abTuple` commutes with `Fin.init`. -/
theorem abTuple_init (K : Type*) [CommRing K] {n : ℕ} (w : ABWord (n + 1)) :
    Fin.init (abTuple K w) = abTuple K (Fin.init w) := by
  funext i; rfl

/-- `abTuple` on the all-`false` word is the constant `a`-tuple. -/
theorem abTuple_const_false (K : Type*) [CommRing K] (n : ℕ) :
    abTuple K (fun _ : Fin n ↦ false) = fun _ ↦ XuSnashallAlgebra.a := by
  funext i; simp

/-- `abTuple` commutes with `Fin.castAdd`. -/
theorem abTuple_comp_castAdd (K : Type*) [CommRing K] {m n : ℕ} (w : ABWord (m + n)) :
    abTuple K w ∘ Fin.castAdd n = abTuple K (w ∘ Fin.castAdd n) := by
  rfl

/-- `abTuple` commutes with `Fin.natAdd`. -/
theorem abTuple_comp_natAdd (K : Type*) [CommRing K] {m n : ℕ} (w : ABWord (m + n)) :
    abTuple K w ∘ Fin.natAdd m = abTuple K (w ∘ Fin.natAdd m) := by
  rfl

/-- Number of `a` (`false`) letters in `w`. -/
def countA {n : ℕ} (w : ABWord n) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = false).card

/-- Number of `b` (`true`) letters in `w`. -/
def countB {n : ℕ} (w : ABWord n) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = true).card

/-- Definitional unfolding of `countA`. -/
theorem countA_def {n : ℕ} (w : ABWord n) :
    countA w = (Finset.univ.filter fun i ↦ w i = false).card := by
  rfl

/-- Definitional unfolding of `countB`. -/
theorem countB_def {n : ℕ} (w : ABWord n) :
    countB w = (Finset.univ.filter fun i ↦ w i = true).card := by
  rfl

private theorem countA_eq_sum {n : ℕ} (w : ABWord n) :
    countA w = ∑ i : Fin n, if w i = false then 1 else 0 := by
  rw [countA_def, Finset.card_filter]

private theorem countB_eq_sum {n : ℕ} (w : ABWord n) :
    countB w = ∑ i : Fin n, if w i = true then 1 else 0 := by
  rw [countB_def, Finset.card_filter]

/-- The `a`-count and `b`-count of an `n`-letter word sum to `n`. -/
theorem countA_add_countB {n : ℕ} (w : ABWord n) : countA w + countB w = n := by
  rw [countA_eq_sum, countB_eq_sum, ← Finset.sum_add_distrib]
  calc
    ∑ i : Fin n, ((if w i = false then 1 else 0) + if w i = true then 1 else 0)
      = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ ↦ by cases w i <;> simp
    _ = n := by simp

/-- Any length-`0` word has `countA = 0`. -/
theorem countA_zero (w : ABWord 0) : countA w = 0 := by simp [countA_def]

/-- Any length-`0` word has `countB = 0`. -/
theorem countB_zero (w : ABWord 0) : countB w = 0 := by simp [countB_def]

/-- The all-`false` word of length `n` has `countA = n`. -/
theorem countA_const_false (n : ℕ) : countA (fun _ : Fin n ↦ false) = n := by
  simp [countA_def]

/-- The all-`false` word of length `n` has `countB = 0`. -/
theorem countB_const_false (n : ℕ) : countB (fun _ : Fin n ↦ false) = 0 := by
  simp [countB_def]

@[simp]
theorem countA_cons_false {n : ℕ} (u : ABWord n) :
    countA (Fin.cons false u) = countA u + 1 := by
  rw [countA_eq_sum, countA_eq_sum, Fin.sum_univ_succ]; simp [add_comm]

@[simp]
theorem countA_cons_true {n : ℕ} (u : ABWord n) :
    countA (Fin.cons true u) = countA u := by
  rw [countA_eq_sum, countA_eq_sum, Fin.sum_univ_succ]; simp

@[simp]
theorem countB_cons_false {n : ℕ} (u : ABWord n) :
    countB (Fin.cons false u) = countB u := by
  rw [countB_eq_sum, countB_eq_sum, Fin.sum_univ_succ]; simp

@[simp]
theorem countB_cons_true {n : ℕ} (u : ABWord n) :
    countB (Fin.cons true u) = countB u + 1 := by
  rw [countB_eq_sum, countB_eq_sum, Fin.sum_univ_succ]; simp [add_comm]

@[simp]
theorem countA_snoc_false {n : ℕ} (u : ABWord n) :
    countA (Fin.snoc u false) = countA u + 1 := by
  rw [countA_eq_sum, countA_eq_sum, Fin.sum_univ_castSucc]; simp

@[simp]
theorem countA_snoc_true {n : ℕ} (u : ABWord n) :
    countA (Fin.snoc u true) = countA u := by
  rw [countA_eq_sum, countA_eq_sum, Fin.sum_univ_castSucc]; simp

@[simp]
theorem countB_snoc_false {n : ℕ} (u : ABWord n) :
    countB (Fin.snoc u false) = countB u := by
  rw [countB_eq_sum, countB_eq_sum, Fin.sum_univ_castSucc]; simp

@[simp]
theorem countB_snoc_true {n : ℕ} (u : ABWord n) :
    countB (Fin.snoc u true) = countB u + 1 := by
  rw [countB_eq_sum, countB_eq_sum, Fin.sum_univ_castSucc]; simp

/-- Concatenation of binary `(a, b)`-words. -/
def appendABWord {m n : ℕ} (u : ABWord m) (v : ABWord n) : ABWord (m + n) :=
  Fin.append u v

/-- Definitional unfolding of `appendABWord`. -/
theorem appendABWord_def {m n : ℕ} (u : ABWord m) (v : ABWord n) :
    appendABWord u v = Fin.append u v := by
  rfl

@[simp]
theorem appendABWord_castAdd {m n : ℕ} (u : ABWord m) (v : ABWord n) (i : Fin m) :
    appendABWord u v (Fin.castAdd n i) = u i :=
  Fin.append_left u v i

@[simp]
theorem appendABWord_natAdd {m n : ℕ} (u : ABWord m) (v : ABWord n) (j : Fin n) :
    appendABWord u v (Fin.natAdd m j) = v j :=
  Fin.append_right u v j

@[simp]
theorem appendABWord_comp_castAdd {m n : ℕ} (u : ABWord m) (v : ABWord n) :
    appendABWord u v ∘ Fin.castAdd n = u :=
  funext (appendABWord_castAdd u v)

@[simp]
theorem appendABWord_comp_natAdd {m n : ℕ} (u : ABWord m) (v : ABWord n) :
    appendABWord u v ∘ Fin.natAdd m = v :=
  funext (appendABWord_natAdd u v)

/-- Every `(m + n)`-letter word decomposes via `appendABWord` into its left and right halves. -/
theorem appendABWord_castAdd_natAdd {m n : ℕ} (w : ABWord (m + n)) :
    appendABWord (w ∘ Fin.castAdd n) (w ∘ Fin.natAdd m) = w := by
  funext i; cases i using Fin.addCases <;> simp

/-- `countA` is additive under word concatenation. -/
theorem countA_appendABWord {m n : ℕ} (u : ABWord m) (v : ABWord n) :
    countA (appendABWord u v) = countA u + countA v := by
  rw [countA_eq_sum, countA_eq_sum, countA_eq_sum, Fin.sum_univ_add]; simp

/-- `countB` is additive under word concatenation. -/
theorem countB_appendABWord {m n : ℕ} (u : ABWord m) (v : ABWord n) :
    countB (appendABWord u v) = countB u + countB v := by
  rw [countB_eq_sum, countB_eq_sum, countB_eq_sum, Fin.sum_univ_add]; simp

/-- Swap the adjacent entries at positions `j.castSucc` and `j.succ` of an `(n + 1)`-word. -/
def swapAdj {n : ℕ} (j : Fin n) (w : ABWord (n + 1)) : ABWord (n + 1) :=
  w ∘ Equiv.swap j.castSucc j.succ

/-- Definitional unfolding of `swapAdj`. -/
theorem swapAdj_def {n : ℕ} (j : Fin n) (w : ABWord (n + 1)) :
    swapAdj j w = w ∘ Equiv.swap j.castSucc j.succ := by
  rfl

@[simp]
theorem swapAdj_apply_castSucc {n : ℕ} (j : Fin n) (w : ABWord (n + 1)) :
    swapAdj j w j.castSucc = w j.succ := by
  simp [swapAdj_def]

@[simp]
theorem swapAdj_apply_succ {n : ℕ} (j : Fin n) (w : ABWord (n + 1)) :
    swapAdj j w j.succ = w j.castSucc := by
  simp [swapAdj_def]

/-- `swapAdj j` leaves positions outside `{j.castSucc, j.succ}` unchanged. -/
theorem swapAdj_apply_of_ne {n : ℕ} (j : Fin n) (w : ABWord (n + 1)) {i : Fin (n + 1)}
    (hi1 : i ≠ j.castSucc) (hi2 : i ≠ j.succ) : swapAdj j w i = w i := by
  simp [swapAdj_def, Equiv.swap_apply_of_ne_of_ne hi1 hi2]

@[simp]
theorem swapAdj_swapAdj {n : ℕ} (j : Fin n) (w : ABWord (n + 1)) :
    swapAdj j (swapAdj j w) = w := by
  funext i; simp [swapAdj_def]

/-- `swapAdj j` is an involution on `ABWord (n + 1)`. -/
theorem swapAdj_involutive {n : ℕ} (j : Fin n) : Function.Involutive (swapAdj j) :=
  swapAdj_swapAdj j

@[simp]
theorem countA_swapAdj {n : ℕ} (j : Fin n) (w : ABWord (n + 1)) :
    countA (swapAdj j w) = countA w := by
  rw [countA_eq_sum, countA_eq_sum, swapAdj_def]
  exact Fintype.sum_equiv (Equiv.swap j.castSucc j.succ) _ _ fun _ ↦ rfl

@[simp]
theorem countB_swapAdj {n : ℕ} (j : Fin n) (w : ABWord (n + 1)) :
    countB (swapAdj j w) = countB w := by
  rw [countB_eq_sum, countB_eq_sum, swapAdj_def]
  exact Fintype.sum_equiv (Equiv.swap j.castSucc j.succ) _ _ fun _ ↦ rfl

private theorem swapAdj_zero_cons_cons {n : ℕ} (x y : Bool) (v : ABWord n) :
    swapAdj (0 : Fin (n + 1)) (Fin.cons x (Fin.cons y v) : ABWord (n + 2)) =
      (Fin.cons y (Fin.cons x v) : ABWord (n + 2)) := by
  funext k
  cases k using Fin.cases with
  | zero => simp [swapAdj_def]
  | succ k' =>
    cases k' using Fin.cases with
    | zero =>
      change (Fin.cons x (Fin.cons y v) : ABWord (n + 2))
        (Equiv.swap 0 1 (1 : Fin (n + 2))) = _
      simp
    | succ k'' =>
      have hk1 : k''.succ.succ ≠ (0 : Fin (n + 1)).castSucc := by simp [Fin.ext_iff]
      have hk2 : k''.succ.succ ≠ (0 : Fin (n + 1)).succ := by simp [Fin.ext_iff]
      rw [swapAdj_apply_of_ne _ _ hk1 hk2]; rfl

private theorem swapAdj_succ_cons {n : ℕ} (j : Fin n) (x : Bool) (u : ABWord (n + 1)) :
    swapAdj j.succ (Fin.cons x u : ABWord (n + 2)) =
      (Fin.cons x (swapAdj j u) : ABWord (n + 2)) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    have h1 : (0 : Fin (n + 2)) ≠ j.succ.castSucc := by simp [Fin.ext_iff]
    have h2 : (0 : Fin (n + 2)) ≠ j.succ.succ := by simp [Fin.ext_iff]
    rw [swapAdj_apply_of_ne _ _ h1 h2]; rfl
  | succ k' =>
    rcases eq_or_ne k' j.castSucc with rfl | h1
    · change (Fin.cons x u : ABWord (n + 2))
        (Equiv.swap j.succ.castSucc j.succ.succ j.castSucc.succ) = _
      rw [Fin.succ_castSucc, Equiv.swap_apply_left]; simp
    · rcases eq_or_ne k' j.succ with rfl | h2
      · change (Fin.cons x u : ABWord (n + 2))
          (Equiv.swap j.succ.castSucc j.succ.succ j.succ.succ) = _
        rw [Equiv.swap_apply_right, ← Fin.succ_castSucc]; simp
      · have hk1 : k'.succ ≠ j.succ.castSucc :=
          fun h ↦ h1 (Fin.ext (by simpa [Fin.ext_iff] using h))
        have hk2 : k'.succ ≠ j.succ.succ :=
          fun h ↦ h2 (Fin.ext (by simpa [Fin.ext_iff] using h))
        rw [swapAdj_apply_of_ne _ _ hk1 hk2]
        simp [swapAdj_apply_of_ne _ _ h1 h2]

/-- Inversion number of `w : ABWord n`, counting pairs `i < j` with `w i = b` and `w j = a`. -/
def wordInv {n : ℕ} (w : ABWord n) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 < ij.2 ∧ w ij.1 = true ∧ w ij.2 = false).card

/-- Definitional unfolding of `wordInv`. -/
theorem wordInv_def {n : ℕ} (w : ABWord n) :
    wordInv w =
      (Finset.univ.filter fun ij : Fin n × Fin n ↦
        ij.1 < ij.2 ∧ w ij.1 = true ∧ w ij.2 = false).card := by
  rfl

private theorem wordInv_eq_sum {n : ℕ} (w : ABWord n) :
    wordInv w =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ w i = true ∧ w j = false then 1 else 0 := by
  rw [wordInv_def, Finset.card_filter, Fintype.sum_prod_type]

/-- Any length-`0` word has zero inversions. -/
theorem wordInv_zero (w : ABWord 0) : wordInv w = 0 := by simp [wordInv_def]

/-- The all-`false` word of length `n` has zero inversions. -/
theorem wordInv_const_false (n : ℕ) : wordInv (fun _ : Fin n ↦ false) = 0 := by
  simp [wordInv_def]

/-- Prepending `a` (`false`) creates no new inversions. -/
theorem wordInv_cons_false {n : ℕ} (u : ABWord n) :
    wordInv (Fin.cons false u) = wordInv u := by
  rw [wordInv_eq_sum, wordInv_eq_sum, Fin.sum_univ_succ]
  have h0 :
      (∑ j : Fin (n + 1),
        if (0 : Fin (n + 1)) < j ∧ (Fin.cons false u : ABWord (n + 1)) 0 = true ∧
            (Fin.cons false u : ABWord (n + 1)) j = false
          then 1 else 0) = 0 := by
    simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp [not_lt_of_ge (Fin.zero_le _), Fin.succ_lt_succ_iff]

/-- Prepending `b` (`true`) adds one inversion for each `a` (`false`) in `u`. -/
theorem wordInv_cons_true {n : ℕ} (u : ABWord n) :
    wordInv (Fin.cons true u) = countA u + wordInv u := by
  rw [wordInv_eq_sum, countA_eq_sum, wordInv_eq_sum, Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]; simp [Fin.succ_pos]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    simp [not_lt_of_ge (Fin.zero_le _), Fin.succ_lt_succ_iff]

/-- Appending `a` (`false`) at the end adds one inversion for each `b` (`true`) in `u`. -/
theorem wordInv_snoc_false {n : ℕ} (u : ABWord n) :
    wordInv (Fin.snoc u false) = countB u + wordInv u := by
  rw [wordInv_eq_sum, countB_eq_sum, wordInv_eq_sum, Fin.sum_univ_castSucc]
  have hlast :
      (∑ j : Fin (n + 1),
        if Fin.last n < j ∧ (Fin.snoc u false : ABWord (n + 1)) (Fin.last n) = true ∧
            (Fin.snoc u false : ABWord (n + 1)) j = false
          then 1 else 0) = 0 := by
    simp
  rw [hlast, add_zero]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin (n + 1),
        if i.castSucc < j ∧ (Fin.snoc u false : ABWord (n + 1)) i.castSucc = true ∧
            (Fin.snoc u false : ABWord (n + 1)) j = false
          then 1 else 0) =
        ∑ i : Fin n, ((∑ j : Fin n, if i < j ∧ u i = true ∧ u j = false then 1 else 0) +
          (if u i = true then 1 else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]
  rw [hsplit, Finset.sum_add_distrib, add_comm]

/-- Appending `b` (`true`) at the end creates no new inversions. -/
theorem wordInv_snoc_true {n : ℕ} (u : ABWord n) :
    wordInv (Fin.snoc u true) = wordInv u := by
  rw [wordInv_eq_sum, wordInv_eq_sum, Fin.sum_univ_castSucc]
  have hlast :
      (∑ j : Fin (n + 1),
        if Fin.last n < j ∧ (Fin.snoc u true : ABWord (n + 1)) (Fin.last n) = true ∧
            (Fin.snoc u true : ABWord (n + 1)) j = false
          then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [not_lt_of_ge (Fin.le_last j)]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]; simp [Fin.castSucc_lt_castSucc_iff]

/-- Inversion count of a concatenation `appendABWord u v`. -/
theorem wordInv_appendABWord {m n : ℕ} (u : ABWord m) (v : ABWord n) :
    wordInv (appendABWord u v) = wordInv u + wordInv v + countB u * countA v := by
  rw [wordInv_eq_sum, wordInv_eq_sum, wordInv_eq_sum, countB_eq_sum, countA_eq_sum,
    Fin.sum_univ_add]
  have hleft :
      (∑ i : Fin m, ∑ j : Fin (m + n),
        if Fin.castAdd n i < j ∧ appendABWord u v (Fin.castAdd n i) = true ∧
            appendABWord u v j = false
          then 1 else 0) =
        (∑ i : Fin m, ∑ j : Fin m, if i < j ∧ u i = true ∧ u j = false then 1 else 0) +
          (∑ i : Fin m, if u i = true then 1 else 0) *
            ∑ j : Fin n, if v j = false then 1 else 0 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.lt_def, Fin.val_castAdd, appendABWord_castAdd]
    · simp only [appendABWord_castAdd, appendABWord_natAdd]
      have hlt : ∀ j : Fin n, Fin.castAdd n i < Fin.natAdd m j := fun j ↦ by
        rw [Fin.lt_def]; simp; omega
      by_cases hui : u i = true <;> simp [hui, hlt]
  have hright :
      (∑ i : Fin n, ∑ j : Fin (m + n),
        if Fin.natAdd m i < j ∧ appendABWord u v (Fin.natAdd m i) = true ∧
            appendABWord u v j = false
          then 1 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ v i = true ∧ v j = false then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    have h0 :
        (∑ j : Fin m,
          if Fin.natAdd m i < Fin.castAdd n j ∧ appendABWord u v (Fin.natAdd m i) = true ∧
              appendABWord u v (Fin.castAdd n j) = false
            then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ Fin.natAdd m i < Fin.castAdd n j := by rw [Fin.lt_def]; simp; omega
      simp [hnot]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.natAdd_lt_natAdd_iff]
  rw [hleft, hright]; omega

/-- Swapping two distinct adjacent letters changes the parity of `wordInv` by `-1`. -/
theorem negOnePow_wordInv_swapAdj {n : ℕ} :
    ∀ (j : Fin n) {w : ABWord (n + 1)}, w j.castSucc ≠ w j.succ →
      (-1 : ℤ) ^ wordInv (swapAdj j w) = -((-1 : ℤ) ^ wordInv w) := by
  induction n with
  | zero => intro j; exact j.elim0
  | @succ n ih =>
    intro j w hw
    cases j using Fin.cases with
    | zero =>
      let v : ABWord n := Fin.tail (Fin.tail w)
      have hw_eq : w = (Fin.cons (w 0) (Fin.cons (w 1) v) : ABWord (n + 2)) := by
        rw [← Fin.cons_self_tail w]; congr 1; exact (Fin.cons_self_tail (Fin.tail w)).symm
      have hne : w 0 ≠ w 1 := by simpa using hw
      rw [hw_eq, swapAdj_zero_cons_cons]
      cases h0 : w 0 <;> cases h1 : w 1
      · exact absurd (h0.trans h1.symm) hne
      · rw [wordInv_cons_true, wordInv_cons_false, wordInv_cons_false, wordInv_cons_true,
          countA_cons_false, show countA v + 1 + wordInv v = (countA v + wordInv v) + 1 by omega,
          pow_succ, mul_neg_one]
      · rw [wordInv_cons_false, wordInv_cons_true, wordInv_cons_true, wordInv_cons_false,
          countA_cons_false, show countA v + 1 + wordInv v = (countA v + wordInv v) + 1 by omega,
          pow_succ, mul_neg_one, neg_neg]
      · exact absurd (h0.trans h1.symm) hne
    | succ j' =>
      let u : ABWord (n + 1) := Fin.tail w
      have hw_eq : w = (Fin.cons (w 0) u : ABWord (n + 2)) := (Fin.cons_self_tail w).symm
      have hu : u j'.castSucc ≠ u j'.succ := by
        change w j'.castSucc.succ ≠ w j'.succ.succ
        rw [Fin.succ_castSucc]
        exact hw
      have hih := ih j' hu
      rw [hw_eq, swapAdj_succ_cons]
      cases hx : w 0
      · rw [wordInv_cons_false, wordInv_cons_false, hih]
      · rw [wordInv_cons_true, wordInv_cons_true, countA_swapAdj, pow_add, pow_add, hih, mul_neg]

end Words

/-! ### 2. Signed shuffle evaluation and fundamental coboundary formula -/

section ShuffleCoboundary

/-- The finset of binary words of length `n` having `p` `a`-letters and `q` `b`-letters. -/
def shuffles (n p q : ℕ) : Finset (ABWord n) :=
  Finset.univ.filter fun w ↦ countA w = p ∧ countB w = q

/-- Definitional unfolding of `shuffles`. -/
theorem shuffles_def (n p q : ℕ) :
    shuffles n p q = Finset.univ.filter fun w ↦ countA w = p ∧ countB w = q := by
  rfl

@[simp]
theorem mem_shuffles_iff {n p q : ℕ} {w : ABWord n} :
    w ∈ shuffles n p q ↔ countA w = p ∧ countB w = q := by
  simp [shuffles_def]

/-- There are no `(p, q)`-shuffles of length `n` when `p + q ≠ n`. -/
theorem shuffles_eq_empty_of_add_ne {n p q : ℕ} (h : p + q ≠ n) :
    shuffles n p q = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
  obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hw
  exact h (by rw [← hp, ← hq, countA_add_countB])

/-- In degree `0`, `shuffles 0 0 0` is `{fun i ↦ i.elim0}`. -/
theorem shuffles_zero_zero :
    shuffles 0 0 0 = {fun i ↦ i.elim0} := by
  ext w; simp [countA_zero, countB_zero, Subsingleton.elim w (fun i ↦ i.elim0)]

/-- For any `n`, `shuffles n n 0` is `{fun _ ↦ false}`. -/
theorem shuffles_self_zero (n : ℕ) :
    shuffles n n 0 = {fun _ ↦ false} := by
  ext w
  rw [mem_shuffles_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hb⟩
    funext i
    have hnot : i ∉ Finset.univ.filter fun k ↦ w k = true := by
      rw [countB_def, Finset.card_eq_zero] at hb; simp [hb]
    simpa using hnot
  · rintro rfl; exact ⟨countA_const_false n, countB_const_false n⟩

/-- Signed sum of a Hochschild `n`-cochain `f` over all `(p, q)`-shuffles. -/
noncomputable def shuffleSum {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) : XuSnashallAlgebra K :=
  ∑ w ∈ shuffles n p q, (-1 : ℤ) ^ wordInv w • f (abTuple K w)

/-- Definitional unfolding of `shuffleSum`. -/
theorem shuffleSum_def {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSum p q f = ∑ w ∈ shuffles n p q, (-1 : ℤ) ^ wordInv w • f (abTuple K w) := by
  rfl

/-- `shuffleSum p q f = 0` whenever `p + q ≠ n`. -/
theorem shuffleSum_eq_zero_of_add_ne {K : Type*} [CommRing K] {n p q : ℕ} (h : p + q ≠ n)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) : shuffleSum p q f = 0 := by
  rw [shuffleSum_def, shuffles_eq_empty_of_add_ne h, Finset.sum_empty]

/-- For `q = 0`, `shuffleSum n 0 f` evaluates `f` on the all-`a` tuple. -/
theorem shuffleSum_self_zero {K : Type*} [CommRing K] {n : ℕ}
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSum n 0 f = f (fun _ ↦ XuSnashallAlgebra.a) := by
  rw [shuffleSum_def, shuffles_self_zero, Finset.sum_singleton, wordInv_const_false, pow_zero,
    one_smul, abTuple_const_false]

@[simp]
theorem shuffleSum_zero {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ) :
    shuffleSum p q (0 : HochschildCochain K (XuSnashallAlgebra K) n) = 0 := by
  simp [shuffleSum_def]

/-- `shuffleSum p q` is additive in the cochain. -/
theorem shuffleSum_add {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f g : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSum p q (f + g) = shuffleSum p q f + shuffleSum p q g := by
  simp only [shuffleSum_def, HochschildCochain.add_apply, smul_add, Finset.sum_add_distrib]

/-- `shuffleSum p q` is `K`-homogeneous in the cochain. -/
theorem shuffleSum_smul {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ) (r : K)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSum p q (r • f) = r • shuffleSum p q f := by
  simp only [shuffleSum_def, HochschildCochain.smul_apply, smul_comm _ r, Finset.smul_sum]

/-- `shuffleSum p q` preserves negation. -/
theorem shuffleSum_neg {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSum p q (-f) = -shuffleSum p q f := by
  simp [shuffleSum_def]

/-- `shuffleSum p q` preserves subtraction. -/
theorem shuffleSum_sub {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f g : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSum p q (f - g) = shuffleSum p q f - shuffleSum p q g := by
  simp only [shuffleSum_def, HochschildCochain.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- `shuffleSum p q` is `ℤ`-homogeneous in the cochain. -/
theorem shuffleSum_zsmul {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ) (k : ℤ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSum p q (k • f) = k • shuffleSum p q f := by
  simp only [shuffleSum_def, HochschildCochain.zsmul_apply, smul_comm _ k, Finset.smul_sum]

/-- Bundled `K`-linear map `shuffleSum p q`. -/
noncomputable def shuffleSumHom (K : Type*) [CommRing K] (n p q : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) n →ₗ[K] XuSnashallAlgebra K where
  toFun := shuffleSum p q
  map_add' := shuffleSum_add p q
  map_smul' := shuffleSum_smul p q

@[simp]
theorem shuffleSumHom_apply {K : Type*} [CommRing K] (n p q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSumHom K n p q f = shuffleSum p q f := by
  rfl

private theorem contractNth_abTuple_swapAdj {K : Type*} [CommRing K] {n : ℕ}
    (j : Fin n) {w : ABWord (n + 1)} (hw : w j.castSucc ≠ w j.succ) :
    Fin.contractNth j.castSucc (· * ·) (abTuple K (swapAdj j w)) =
      Fin.contractNth j.castSucc (· * ·) (abTuple K w) := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h]
    have hk1 : k.castSucc ≠ j.castSucc :=
      fun h' ↦ h.ne (by simpa [Fin.ext_iff] using h')
    have hk2 : k.castSucc ≠ j.succ := fun h' ↦ by
      have : (k : ℕ) = (j : ℕ) + 1 := by simpa [Fin.ext_iff] using h'
      omega
    simp [swapAdj_apply_of_ne j w hk1 hk2]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h, Fin.contractNth_apply_of_eq _ _ _ _ h]
    rcases Fin.ext h with rfl
    simp only [abTuple_apply, swapAdj_apply_castSucc, swapAdj_apply_succ]
    cases hw0 : w k.castSucc <;> cases hw1 : w k.succ
    · exact absurd (hw0.trans hw1.symm) hw
    · simp
    · simp
    · exact absurd (hw0.trans hw1.symm) hw
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h]
    have hk1 : k.succ ≠ j.castSucc := fun h' ↦ by
      have : (k : ℕ) + 1 = j := by simpa [Fin.ext_iff] using h'
      omega
    have hk2 : k.succ ≠ j.succ := fun h' ↦ by
      have : (k : ℕ) + 1 = (j : ℕ) + 1 := by simpa [Fin.ext_iff] using h'
      omega
    simp [swapAdj_apply_of_ne j w hk1 hk2]

/-- Interior Hochschild contractions cancel over `(p, q)`-shuffles in every commutative ring `K`
(including characteristic `2`). -/
theorem sum_shuffles_contractNth_eq_zero {K : Type*} [CommRing K] {n : ℕ} (j : Fin n)
    (p q : ℕ) (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    ∑ w ∈ shuffles (n + 1) p q,
      (-1 : ℤ) ^ wordInv w • f (Fin.contractNth j.castSucc (· * ·) (abTuple K w)) = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not (shuffles (n + 1) p q)
    (fun w ↦ w j.castSucc = w j.succ)]
  have hzero :
      ∑ w ∈ (shuffles (n + 1) p q).filter (fun w ↦ w j.castSucc = w j.succ),
        (-1 : ℤ) ^ wordInv w • f (Fin.contractNth j.castSucc (· * ·) (abTuple K w)) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hweq : w j.castSucc = w j.succ := (Finset.mem_filter.mp hw).2
    have hcoord : Fin.contractNth j.castSucc (· * ·) (abTuple K w) j = 0 := by
      rw [Fin.contractNth_apply_of_eq _ _ _ j rfl, abTuple_apply, abTuple_apply, hweq]
      cases w j.succ <;> simp
    have hf0 : f (Fin.contractNth j.castSucc (· * ·) (abTuple K w)) = 0 := by
      rw [← HochschildCochain.coe_toMultilinearMap]
      exact f.toMultilinearMap.map_coord_zero j hcoord
    rw [hf0, smul_zero]
  rw [hzero, zero_add]
  let S := (shuffles (n + 1) p q).filter (fun w ↦ ¬ w j.castSucc = w j.succ)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ w j.castSucc = false)]
  have hbij :
      ∑ w ∈ S.filter (fun w ↦ ¬ w j.castSucc = false),
        (-1 : ℤ) ^ wordInv w • f (Fin.contractNth j.castSucc (· * ·) (abTuple K w)) =
      ∑ w ∈ S.filter (fun w ↦ w j.castSucc = false),
        -((-1 : ℤ) ^ wordInv w • f (Fin.contractNth j.castSucc (· * ·) (abTuple K w))) := by
    refine Finset.sum_bij (fun w _ ↦ swapAdj j w) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [S, Finset.mem_filter, mem_shuffles_iff] at hw ⊢
      refine ⟨⟨⟨by simpa using hw.1.1.1, by simpa using hw.1.1.2⟩, ?_⟩, ?_⟩
      · simp only [swapAdj_apply_castSucc, swapAdj_apply_succ]; exact Ne.symm hw.1.2
      · simp only [swapAdj_apply_castSucc]
        have htrue : w j.castSucc = true := Bool.eq_true_of_not_eq_false hw.2
        cases h : w j.succ
        · rfl
        · exact absurd (htrue.trans h.symm) hw.1.2
    · intro w₁ _ w₂ _ h; simpa using congrArg (swapAdj j) h
    · intro v hv
      refine ⟨swapAdj j v, ?_, swapAdj_swapAdj j v⟩
      simp only [S, Finset.mem_filter, mem_shuffles_iff] at hv ⊢
      refine ⟨⟨⟨by simpa using hv.1.1.1, by simpa using hv.1.1.2⟩, ?_⟩, ?_⟩
      · simp only [swapAdj_apply_castSucc, swapAdj_apply_succ]; exact Ne.symm hv.1.2
      · simp only [swapAdj_apply_castSucc]
        cases h : v j.succ
        · exact absurd (hv.2.trans h.symm) hv.1.2
        · simp
    · intro w hw
      have hne : w j.castSucc ≠ w j.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      rw [contractNth_abTuple_swapAdj j hne, negOnePow_wordInv_swapAdj j hne, neg_smul, neg_neg]
  rw [hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun w _ ↦ add_neg_cancel _

private theorem sum_shuffles_cons_false {M : Type*} [AddCommMonoid M] {n : ℕ} (P Q : ℕ)
    (G : ABWord (n + 1) → M) :
    ∑ w ∈ (shuffles (n + 1) P Q).filter (fun w ↦ w 0 = false), G w =
      if P = 0 then 0 else ∑ u ∈ shuffles n (P - 1) Q, G (Fin.cons false u) := by
  cases P with
  | zero =>
    have hempty : (shuffles (n + 1) 0 Q).filter (fun w ↦ w 0 = false) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      have hmem := Finset.mem_filter.mp hw
      have hc := (mem_shuffles_iff.mp hmem.1).1
      rw [← Fin.cons_self_tail w, hmem.2, countA_cons_false] at hc; omega
    rw [hempty, Finset.sum_empty]; simp
  | succ P' =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero P')), Nat.succ_sub_one]
    refine (Finset.sum_bij (fun u _ ↦ (Fin.cons false u : ABWord (n + 1))) ?_ ?_ ?_ ?_).symm
    · intro u hu; obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hu; simp [hp, hq]
    · intro u₁ _ u₂ _ h; funext i; simpa using congrArg (fun g : ABWord (n + 1) ↦ g i.succ) h
    · intro w hw
      have hmem := Finset.mem_filter.mp hw
      obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hmem.1
      refine ⟨Fin.tail w, ?_, ?_⟩
      · rw [← Fin.cons_self_tail w, hmem.2] at hp hq
        simp only [countA_cons_false, countB_cons_false] at hp hq
        exact mem_shuffles_iff.mpr ⟨by omega, hq⟩
      · rw [← hmem.2, Fin.cons_self_tail]
    · intro u _; rfl

private theorem sum_shuffles_cons_true {M : Type*} [AddCommMonoid M] {n : ℕ} (P Q : ℕ)
    (G : ABWord (n + 1) → M) :
    ∑ w ∈ (shuffles (n + 1) P Q).filter (fun w ↦ ¬ w 0 = false), G w =
      if Q = 0 then 0 else ∑ u ∈ shuffles n P (Q - 1), G (Fin.cons true u) := by
  cases Q with
  | zero =>
    have hempty : (shuffles (n + 1) P 0).filter (fun w ↦ ¬ w 0 = false) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      have hmem := Finset.mem_filter.mp hw
      have hc := (mem_shuffles_iff.mp hmem.1).2
      have hw0 : w 0 = true := Bool.eq_true_of_not_eq_false hmem.2
      rw [← Fin.cons_self_tail w, hw0, countB_cons_true] at hc; omega
    rw [hempty, Finset.sum_empty]; simp
  | succ Q' =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero Q')), Nat.succ_sub_one]
    refine (Finset.sum_bij (fun u _ ↦ (Fin.cons true u : ABWord (n + 1))) ?_ ?_ ?_ ?_).symm
    · intro u hu; obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hu; simp [hp, hq]
    · intro u₁ _ u₂ _ h; funext i; simpa using congrArg (fun g : ABWord (n + 1) ↦ g i.succ) h
    · intro w hw
      have hmem := Finset.mem_filter.mp hw
      obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hmem.1
      have hw0 : w 0 = true := Bool.eq_true_of_not_eq_false hmem.2
      refine ⟨Fin.tail w, ?_, ?_⟩
      · rw [← Fin.cons_self_tail w, hw0] at hp hq
        simp only [countA_cons_true, countB_cons_true] at hp hq
        exact mem_shuffles_iff.mpr ⟨hp, by omega⟩
      · rw [← hw0, Fin.cons_self_tail]
    · intro u _; rfl

private theorem sum_shuffles_snoc_false {M : Type*} [AddCommMonoid M] {n : ℕ} (P Q : ℕ)
    (G : ABWord (n + 1) → M) :
    ∑ w ∈ (shuffles (n + 1) P Q).filter (fun w ↦ w (Fin.last n) = false), G w =
      if P = 0 then 0 else ∑ u ∈ shuffles n (P - 1) Q, G (Fin.snoc u false) := by
  cases P with
  | zero =>
    have hempty : (shuffles (n + 1) 0 Q).filter (fun w ↦ w (Fin.last n) = false) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      have hmem := Finset.mem_filter.mp hw
      have hc := (mem_shuffles_iff.mp hmem.1).1
      rw [← Fin.snoc_init_self w, hmem.2, countA_snoc_false] at hc; omega
    rw [hempty, Finset.sum_empty]; simp
  | succ P' =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero P')), Nat.succ_sub_one]
    refine (Finset.sum_bij (fun u _ ↦ (Fin.snoc u false : ABWord (n + 1))) ?_ ?_ ?_ ?_).symm
    · intro u hu; obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hu; simp [hp, hq]
    · intro u₁ _ u₂ _ h; funext i; simpa using congrArg (fun g : ABWord (n + 1) ↦ g i.castSucc) h
    · intro w hw
      have hmem := Finset.mem_filter.mp hw
      obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hmem.1
      refine ⟨Fin.init w, ?_, ?_⟩
      · rw [← Fin.snoc_init_self w, hmem.2] at hp hq
        simp only [countA_snoc_false, countB_snoc_false] at hp hq
        exact mem_shuffles_iff.mpr ⟨by omega, hq⟩
      · rw [← hmem.2, Fin.snoc_init_self]
    · intro u _; rfl

private theorem sum_shuffles_snoc_true {M : Type*} [AddCommMonoid M] {n : ℕ} (P Q : ℕ)
    (G : ABWord (n + 1) → M) :
    ∑ w ∈ (shuffles (n + 1) P Q).filter (fun w ↦ ¬ w (Fin.last n) = false), G w =
      if Q = 0 then 0 else ∑ u ∈ shuffles n P (Q - 1), G (Fin.snoc u true) := by
  cases Q with
  | zero =>
    have hempty : (shuffles (n + 1) P 0).filter (fun w ↦ ¬ w (Fin.last n) = false) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      have hmem := Finset.mem_filter.mp hw
      have hc := (mem_shuffles_iff.mp hmem.1).2
      have hwl : w (Fin.last n) = true := Bool.eq_true_of_not_eq_false hmem.2
      rw [← Fin.snoc_init_self w, hwl, countB_snoc_true] at hc; omega
    rw [hempty, Finset.sum_empty]; simp
  | succ Q' =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero Q')), Nat.succ_sub_one]
    refine (Finset.sum_bij (fun u _ ↦ (Fin.snoc u true : ABWord (n + 1))) ?_ ?_ ?_ ?_).symm
    · intro u hu; obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hu; simp [hp, hq]
    · intro u₁ _ u₂ _ h; funext i; simpa using congrArg (fun g : ABWord (n + 1) ↦ g i.castSucc) h
    · intro w hw
      have hmem := Finset.mem_filter.mp hw
      obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hmem.1
      have hwl : w (Fin.last n) = true := Bool.eq_true_of_not_eq_false hmem.2
      refine ⟨Fin.init w, ?_, ?_⟩
      · rw [← Fin.snoc_init_self w, hwl] at hp hq
        simp only [countA_snoc_true, countB_snoc_true] at hp hq
        exact mem_shuffles_iff.mpr ⟨hp, by omega⟩
      · rw [← hwl, Fin.snoc_init_self]
    · intro u _; rfl

/-- **Fundamental shuffle-coboundary identity** on `XuSnashallAlgebra K`. -/
theorem shuffleSum_hochschildCoboundaryDeg {K : Type*} [CommRing K] {n : ℕ} (P Q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleSum P Q (hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f) =
      (if P = 0 then 0 else
        (-1 : ℤ) ^ (n + 1) • (XuSnashallAlgebra.a * shuffleSum (P - 1) Q f) +
          (-1 : ℤ) ^ Q • (shuffleSum (P - 1) Q f * XuSnashallAlgebra.a)) +
      (if Q = 0 then 0 else
        (-1 : ℤ) ^ (n + 1 + P) • (XuSnashallAlgebra.b * shuffleSum P (Q - 1) f) +
          shuffleSum P (Q - 1) f * XuSnashallAlgebra.b) := by
  rw [shuffleSum_def]
  simp only [hochschildCoboundaryDeg_apply, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  have hmid :
      (∑ w ∈ shuffles (n + 1) P Q, ∑ j : Fin n,
        (-1 : ℤ) ^ wordInv w • ((-1 : ℤ) ^ (n - (j : ℕ)) •
          f (Fin.contractNth j.castSucc (· * ·) (abTuple K w)))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hswap :
        (∑ w ∈ shuffles (n + 1) P Q,
          (-1 : ℤ) ^ wordInv w • ((-1 : ℤ) ^ (n - (j : ℕ)) •
            f (Fin.contractNth j.castSucc (· * ·) (abTuple K w)))) =
          (-1 : ℤ) ^ (n - (j : ℕ)) • ∑ w ∈ shuffles (n + 1) P Q,
            (-1 : ℤ) ^ wordInv w • f (Fin.contractNth j.castSucc (· * ·) (abTuple K w)) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ ↦ smul_comm _ _ _
    rw [hswap, sum_shuffles_contractNth_eq_zero j P Q f, smul_zero]
  have hhead :
      (∑ w ∈ shuffles (n + 1) P Q,
        (-1 : ℤ) ^ wordInv w •
          ((-1 : ℤ) ^ (n + 1) • (abTuple K w 0 * f (Fin.tail (abTuple K w))))) =
        (if P = 0 then 0 else
          (-1 : ℤ) ^ (n + 1) • (XuSnashallAlgebra.a * shuffleSum (P - 1) Q f)) +
        (if Q = 0 then 0 else
          (-1 : ℤ) ^ (n + 1 + P) • (XuSnashallAlgebra.b * shuffleSum P (Q - 1) f)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (shuffles (n + 1) P Q) (fun w ↦ w 0 = false),
      sum_shuffles_cons_false, sum_shuffles_cons_true]
    congr 1
    · split_ifs
      · rfl
      · rw [shuffleSum_def, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [wordInv_cons_false, abTuple_tail, Fin.tail_cons, abTuple_apply, Fin.cons_zero]
        simp only [Bool.false_eq_true, ite_false, mul_smul_comm,
          smul_comm ((-1 : ℤ) ^ wordInv u)]
    · split_ifs
      · rfl
      · rw [shuffleSum_def, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hc : countA u = P := (mem_shuffles_iff.mp hu).1
        rw [wordInv_cons_true, hc, abTuple_tail, Fin.tail_cons, abTuple_apply, Fin.cons_zero]
        simp only [ite_true, mul_smul_comm, smul_smul, ← pow_add]
        congr 2; ring
  have hlast :
      (∑ w ∈ shuffles (n + 1) P Q,
        (-1 : ℤ) ^ wordInv w • (f (Fin.init (abTuple K w)) * abTuple K w (Fin.last n))) =
        (if P = 0 then 0 else (-1 : ℤ) ^ Q • (shuffleSum (P - 1) Q f * XuSnashallAlgebra.a)) +
        (if Q = 0 then 0 else shuffleSum P (Q - 1) f * XuSnashallAlgebra.b) := by
    rw [← Finset.sum_filter_add_sum_filter_not (shuffles (n + 1) P Q)
        (fun w ↦ w (Fin.last n) = false),
      sum_shuffles_snoc_false, sum_shuffles_snoc_true]
    congr 1
    · split_ifs
      · rfl
      · rw [shuffleSum_def, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hq : countB u = Q := (mem_shuffles_iff.mp hu).2
        rw [wordInv_snoc_false, hq, abTuple_init, Fin.init_snoc, abTuple_apply, Fin.snoc_last]
        simp only [Bool.false_eq_true, ite_false, smul_mul_assoc, smul_smul, ← pow_add,
          add_comm Q]
    · split_ifs
      · rfl
      · rw [shuffleSum_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [wordInv_snoc_true, abTuple_init, Fin.init_snoc, abTuple_apply, Fin.snoc_last]
        simp only [ite_true, smul_mul_assoc]
  rw [hmid, add_zero, hhead, hlast]
  split_ifs <;> abel

end ShuffleCoboundary

/-! ### 3. `shuffleCoeff`, coboundary vanishing, and cocycle constraints -/

section ShuffleCoeff

/-- Vertex-`1` scalar coefficient of `shuffleSum p q f` in `K`. -/
noncomputable def shuffleCoeff {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) : K :=
  vertexOneProj K (shuffleSum p q f)

/-- Definitional unfolding of `shuffleCoeff`. -/
theorem shuffleCoeff_def {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeff p q f = vertexOneProj K (shuffleSum p q f) := by
  rfl

/-- `shuffleCoeff p q f = 0` whenever `p + q ≠ n`. -/
theorem shuffleCoeff_eq_zero_of_add_ne {K : Type*} [CommRing K] {n p q : ℕ} (h : p + q ≠ n)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) : shuffleCoeff p q f = 0 := by
  rw [shuffleCoeff_def, shuffleSum_eq_zero_of_add_ne h, map_zero]

/-- For `q = 0`, `shuffleCoeff n 0 f` is the `e₁`-coordinate of `f (a, …, a)`. -/
theorem shuffleCoeff_self_zero {K : Type*} [CommRing K] {n : ℕ}
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeff n 0 f = vertexOneProj K (f (fun _ ↦ XuSnashallAlgebra.a)) := by
  rw [shuffleCoeff_def, shuffleSum_self_zero]

@[simp]
theorem shuffleCoeff_zero {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ) :
    shuffleCoeff p q (0 : HochschildCochain K (XuSnashallAlgebra K) n) = 0 := by
  simp [shuffleCoeff_def]

/-- `shuffleCoeff p q` is additive in the cochain. -/
theorem shuffleCoeff_add {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f g : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeff p q (f + g) = shuffleCoeff p q f + shuffleCoeff p q g := by
  rw [shuffleCoeff_def, shuffleSum_add, map_add]; rfl

/-- `shuffleCoeff p q` is `K`-homogeneous in the cochain. -/
theorem shuffleCoeff_smul {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ) (r : K)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeff p q (r • f) = r • shuffleCoeff p q f := by
  rw [shuffleCoeff_def, shuffleSum_smul, map_smul]; rfl

/-- `shuffleCoeff p q` preserves negation. -/
theorem shuffleCoeff_neg {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeff p q (-f) = -shuffleCoeff p q f := by
  rw [shuffleCoeff_def, shuffleSum_neg, map_neg]; rfl

/-- `shuffleCoeff p q` preserves subtraction. -/
theorem shuffleCoeff_sub {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    (f g : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeff p q (f - g) = shuffleCoeff p q f - shuffleCoeff p q g := by
  rw [shuffleCoeff_def, shuffleSum_sub, map_sub]; rfl

/-- `shuffleCoeff p q` is `ℤ`-homogeneous in the cochain. -/
theorem shuffleCoeff_zsmul {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ) (k : ℤ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeff p q (k • f) = k • shuffleCoeff p q f := by
  rw [shuffleCoeff_def, shuffleSum_zsmul, map_zsmul]; rfl

/-- Bundled `K`-linear map `shuffleCoeff p q`. -/
noncomputable def shuffleCoeffHom (K : Type*) [CommRing K] (n p q : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) n →ₗ[K] K where
  toFun := shuffleCoeff p q
  map_add' := shuffleCoeff_add p q
  map_smul' := shuffleCoeff_smul p q

@[simp]
theorem shuffleCoeffHom_apply {K : Type*} [CommRing K] (n p q : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeffHom K n p q f = shuffleCoeff p q f := by
  rfl

/-- Every Hochschild coboundary has vanishing `(P, Q)`-shuffle coefficient. -/
theorem shuffleCoeff_hochschildCoboundaryDeg {K : Type*} [CommRing K] {n : ℕ} (P Q : ℕ)
    (g : HochschildCochain K (XuSnashallAlgebra K) n) :
    shuffleCoeff P Q (hochschildCoboundaryDeg K (XuSnashallAlgebra K) n g) = 0 := by
  rw [shuffleCoeff_def, shuffleSum_hochschildCoboundaryDeg]
  split_ifs <;> simp

/-- Every element of `hochschildCoboundariesDeg` has vanishing `(p, q)`-shuffle coefficient. -/
theorem shuffleCoeff_eq_zero_of_mem_coboundariesDeg {K : Type*} [CommRing K] {n : ℕ}
    (p q : ℕ) {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : f ∈ hochschildCoboundariesDeg K (XuSnashallAlgebra K) n) :
    shuffleCoeff p q f = 0 := by
  cases n with
  | zero =>
    simp only [hochschildCoboundariesDeg_zero, Submodule.mem_bot] at hf
    subst hf; simp
  | succ m =>
    obtain ⟨g, rfl⟩ := (mem_hochschildCoboundariesDeg_succ).1 hf
    exact shuffleCoeff_hochschildCoboundaryDeg p q g

/-- Cocycle parity constraint from testing `δ f = 0` against `(p + 1, q)`-shuffles. -/
theorem negOnePow_add_negOnePow_zsmul_shuffleCoeff_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    (p q : ℕ) {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    ((-1 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ q) • shuffleCoeff p q f = 0 := by
  have h0 : shuffleSum (p + 1) q (hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f) = 0 := by
    rw [hf, shuffleSum_zero]
  rw [shuffleSum_hochschildCoboundaryDeg,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero p)), Nat.succ_sub_one] at h0
  have ha := congrArg (fun x ↦ (xuSnashallModelEquiv K x).a) h0
  have hQ :
      (xuSnashallModelEquiv K
        (if q = 0 then 0 else
          (-1 : ℤ) ^ (n + 1 + (p + 1)) • (XuSnashallAlgebra.b * shuffleSum (p + 1) (q - 1) f) +
            shuffleSum (p + 1) (q - 1) f * XuSnashallAlgebra.b)).a = 0 := by
    split_ifs <;> simp [XuSnashallModel.a_mul]
  rw [map_add, XuSnashallModel.a_add, hQ, add_zero] at ha
  simp only [map_add, map_zsmul, map_mul, map_zero, XuSnashallModel.a_add,
    XuSnashallModel.a_smul, XuSnashallModel.a_mul, XuSnashallModel.a_zero, xuSnashallModelEquiv_a,
    XuSnashallModel.e1_ma, XuSnashallModel.a_ma, zero_mul, mul_zero, one_mul, mul_one, zero_add,
    add_zero, ← vertexOneProj_apply, ← shuffleCoeff_def] at ha
  rw [add_smul]; exact ha

/-- For any cocycle `f` and odd `p`, `2 * shuffleCoeff p q f = 0` in `K`. -/
theorem two_mul_shuffleCoeff_of_odd_left {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) (hp : Odd p) :
    (2 : K) * shuffleCoeff p q f = 0 := by
  by_cases hpq : p + q = n
  · have h := negOnePow_add_negOnePow_zsmul_shuffleCoeff_eq_zero p q hf
    obtain ⟨k, rfl⟩ := hp
    have hpow : (-1 : ℤ) ^ (n + 1) = (-1 : ℤ) ^ q := by
      rw [← hpq, show 2 * k + 1 + q + 1 = q + 2 * (k + 1) by omega, pow_add,
        show (-1 : ℤ) ^ (2 * (k + 1)) = 1 by rw [pow_mul]; norm_num, mul_one]
    rw [hpow] at h
    rcases Nat.even_or_odd q with hq | hq
    · rw [hq.neg_one_pow, show (1 : ℤ) + 1 = 2 by rfl] at h; simpa using h
    · rw [hq.neg_one_pow, show (-1 : ℤ) + -1 = -(2 : ℤ) by rfl, neg_smul, neg_eq_zero] at h
      simpa using h
  · rw [shuffleCoeff_eq_zero_of_add_ne hpq, mul_zero]

/-- In `[IsCancelMulZero K]` with `(2 : K) ≠ 0`, every cocycle has `shuffleCoeff p q f = 0` for
odd `p`. -/
theorem shuffleCoeff_eq_zero_of_odd_left {K : Type*} [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) {n : ℕ} (p q : ℕ)
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) (hp : Odd p) :
    shuffleCoeff p q f = 0 :=
  mul_left_cancel₀ h2 (by simpa using two_mul_shuffleCoeff_of_odd_left p q hf hp)

/-- Cocycle parity constraint from testing `δ f = 0` against `(p, q + 1)`-shuffles. -/
theorem negOnePow_succ_add_one_zsmul_shuffleCoeff_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    (p q : ℕ) {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    ((-1 : ℤ) ^ (n + 1 + p) + 1) • shuffleCoeff p q f = 0 := by
  have h0 : shuffleSum p (q + 1) (hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f) = 0 := by
    rw [hf, shuffleSum_zero]
  rw [shuffleSum_hochschildCoboundaryDeg,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero q)), Nat.succ_sub_one] at h0
  have hb := congrArg (fun x ↦ (xuSnashallModelEquiv K x).b) h0
  have hP :
      (xuSnashallModelEquiv K
        (if p = 0 then 0 else
          (-1 : ℤ) ^ (n + 1) • (XuSnashallAlgebra.a * shuffleSum (p - 1) (q + 1) f) +
            (-1 : ℤ) ^ (q + 1) •
              (shuffleSum (p - 1) (q + 1) f * XuSnashallAlgebra.a))).b = 0 := by
    split_ifs <;> simp [XuSnashallModel.b_mul]
  rw [map_add, XuSnashallModel.b_add, hP, zero_add] at hb
  simp only [map_add, map_zsmul, map_mul, map_zero, XuSnashallModel.b_add,
    XuSnashallModel.b_smul, XuSnashallModel.b_mul, XuSnashallModel.b_zero, xuSnashallModelEquiv_b,
    XuSnashallModel.e1_mb, XuSnashallModel.b_mb, zero_mul, mul_zero, one_mul, mul_one, zero_add,
    add_zero, ← vertexOneProj_apply, ← shuffleCoeff_def] at hb
  rw [add_smul, one_smul]; exact hb

/-- For any cocycle `f` and odd `q`, `2 * shuffleCoeff p q f = 0` in `K`. -/
theorem two_mul_shuffleCoeff_of_odd_right {K : Type*} [CommRing K] {n : ℕ} (p q : ℕ)
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) (hq : Odd q) :
    (2 : K) * shuffleCoeff p q f = 0 := by
  by_cases hpq : p + q = n
  · have h := negOnePow_succ_add_one_zsmul_shuffleCoeff_eq_zero p q hf
    obtain ⟨k, rfl⟩ := hq
    have hpow : (-1 : ℤ) ^ (n + 1 + p) = 1 := by
      rw [← hpq, show p + (2 * k + 1) + 1 + p = 2 * (p + k + 1) by omega, pow_mul]; norm_num
    rw [hpow, show (1 : ℤ) + 1 = 2 by rfl] at h
    simpa using h
  · rw [shuffleCoeff_eq_zero_of_add_ne hpq, mul_zero]

/-- In `[IsCancelMulZero K]` with `(2 : K) ≠ 0`, every cocycle has `shuffleCoeff p q f = 0` for
odd `q`. -/
theorem shuffleCoeff_eq_zero_of_odd_right {K : Type*} [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) {n : ℕ} (p q : ℕ)
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) (hq : Odd q) :
    shuffleCoeff p q f = 0 :=
  mul_left_cancel₀ h2 (by simpa using two_mul_shuffleCoeff_of_odd_right p q hf hq)

/-- The `(n + 1)`-tuple `(a, …, a, c)` in `XuSnashallAlgebra K`. -/
noncomputable def aPowCTuple (K : Type*) [CommRing K] (n : ℕ) :
    Fin (n + 1) → XuSnashallAlgebra K :=
  Fin.snoc (fun _ : Fin n ↦ XuSnashallAlgebra.a) XuSnashallAlgebra.c

/-- Definitional unfolding of `aPowCTuple`. -/
theorem aPowCTuple_def (K : Type*) [CommRing K] (n : ℕ) :
    aPowCTuple K n = Fin.snoc (fun _ : Fin n ↦ XuSnashallAlgebra.a) XuSnashallAlgebra.c := by
  rfl

@[simp]
theorem aPowCTuple_castSucc (K : Type*) [CommRing K] (n : ℕ) (i : Fin n) :
    aPowCTuple K n i.castSucc = XuSnashallAlgebra.a :=
  Fin.snoc_castSucc _ _ i

@[simp]
theorem aPowCTuple_last (K : Type*) [CommRing K] (n : ℕ) :
    aPowCTuple K n (Fin.last n) = XuSnashallAlgebra.c :=
  Fin.snoc_last _ _

/-- For every commutative ring `K` and degree `n ≥ 1`, any cocycle `f` satisfies
`shuffleCoeff p 0 f = 0`. -/
theorem shuffleCoeff_zero_right_of_cocycle {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n)
    (p : ℕ) {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0) :
    shuffleCoeff p 0 f = 0 := by
  by_cases hp : p = n
  · subst hp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h0 := DFunLike.congr_fun hf (aPowCTuple K (m + 1))
    rw [hochschildCoboundaryDeg_apply, HochschildCochain.zero_apply] at h0
    have hsum :
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ (m + 1 - (j : ℕ)) •
          f (Fin.contractNth j.castSucc (· * ·) (aPowCTuple K (m + 1))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hcoord : Fin.contractNth j.castSucc (· * ·) (aPowCTuple K (m + 1)) j = 0 := by
        rw [Fin.contractNth_apply_of_eq _ _ _ j rfl, aPowCTuple_castSucc]
        cases j.succ using Fin.lastCases with
        | cast k => rw [aPowCTuple_castSucc, XuSnashallAlgebra.a_mul_a]
        | last => rw [aPowCTuple_last, XuSnashallAlgebra.a_mul_c]
      have hf0 : f (Fin.contractNth j.castSucc (· * ·) (aPowCTuple K (m + 1))) = 0 := by
        rw [← HochschildCochain.coe_toMultilinearMap]
        exact f.toMultilinearMap.map_coord_zero j hcoord
      rw [hf0, smul_zero]
    have ha0 : aPowCTuple K (m + 1) 0 = XuSnashallAlgebra.a := by
      simpa using aPowCTuple_castSucc K (m + 1) 0
    have hinit : Fin.init (aPowCTuple K (m + 1)) = fun _ ↦ XuSnashallAlgebra.a := by
      funext i; simp [Fin.init]
    rw [hsum, add_zero, ha0, hinit, aPowCTuple_last] at h0
    have hc := congrArg (fun x ↦ (xuSnashallModelEquiv K x).c) h0
    simp only [map_add, map_zsmul, map_mul, map_zero, XuSnashallModel.c_add,
      XuSnashallModel.c_smul, XuSnashallModel.c_mul, XuSnashallModel.c_zero,
      xuSnashallModelEquiv_a, xuSnashallModelEquiv_c, XuSnashallModel.e1_ma, XuSnashallModel.c_ma,
      XuSnashallModel.c_mc, XuSnashallModel.e2_mc, zero_mul, mul_one, mul_zero, zero_add,
      add_zero, smul_zero, ← vertexOneProj_apply] at hc
    simpa [shuffleCoeff_self_zero] using hc
  · exact shuffleCoeff_eq_zero_of_add_ne (by simpa using hp) f

end ShuffleCoeff

/-! ### 4. Cup product, radical cube-zero, and degree-0 center -/

section CupAndRadical

/-- General signed shuffle formula for `shuffleCoeff P Q (f.cupProduct g)`. -/
theorem shuffleCoeff_cupProduct {K : Type*} [CommRing K] {m n : ℕ}
    (f : HochschildCochain K (XuSnashallAlgebra K) m)
    (g : HochschildCochain K (XuSnashallAlgebra K) n) (P Q : ℕ) :
    shuffleCoeff P Q (f.cupProduct g) =
      ∑ uv ∈ Finset.antidiagonal P ×ˢ Finset.antidiagonal Q,
        (-1 : ℤ) ^ (m * n + uv.2.1 * uv.1.2) •
          (shuffleCoeff uv.1.1 uv.2.1 f * shuffleCoeff uv.1.2 uv.2.2 g) := by
  let S : Finset ((uv : (ℕ × ℕ) × (ℕ × ℕ)) × (ABWord m × ABWord n)) :=
    (Finset.antidiagonal P ×ˢ Finset.antidiagonal Q).sigma fun uv ↦
      shuffles m uv.1.1 uv.2.1 ×ˢ shuffles n uv.1.2 uv.2.2
  have hbij :
      shuffleSum P Q (f.cupProduct g) =
        ∑ x ∈ S,
          (-1 : ℤ) ^ (m * n + x.1.2.1 * x.1.1.2) •
            (((-1 : ℤ) ^ wordInv x.2.1 • f (abTuple K x.2.1)) *
              ((-1 : ℤ) ^ wordInv x.2.2 • g (abTuple K x.2.2))) := by
    rw [shuffleSum_def]
    refine (Finset.sum_bij (fun x _ ↦ appendABWord x.2.1 x.2.2) ?_ ?_ ?_ ?_).symm
    · rintro ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨u, v⟩⟩ hx
      simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal,
        mem_shuffles_iff] at hx
      rw [mem_shuffles_iff, countA_appendABWord, countB_appendABWord,
        hx.2.1.1, hx.2.2.1, hx.2.1.2, hx.2.2.2]
      exact ⟨hx.1.1, hx.1.2⟩
    · rintro ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨u₁, v₁⟩⟩ hx₁
        ⟨⟨⟨p₁', p₂'⟩, ⟨q₁', q₂'⟩⟩, ⟨u₂, v₂⟩⟩ hx₂ h
      have hu : u₁ = u₂ := by
        simpa using congrArg (fun w : ABWord (m + n) ↦ w ∘ Fin.castAdd n) h
      have hv : v₁ = v₂ := by
        simpa using congrArg (fun w : ABWord (m + n) ↦ w ∘ Fin.natAdd m) h
      subst hu; subst hv
      simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal,
        mem_shuffles_iff] at hx₁ hx₂
      have hp₁ : p₁ = p₁' := hx₁.2.1.1.symm.trans hx₂.2.1.1
      have hq₁ : q₁ = q₁' := hx₁.2.1.2.symm.trans hx₂.2.1.2
      have hp₂ : p₂ = p₂' := hx₁.2.2.1.symm.trans hx₂.2.2.1
      have hq₂ : q₂ = q₂' := hx₁.2.2.2.symm.trans hx₂.2.2.2
      subst hp₁; subst hq₁; subst hp₂; subst hq₂; rfl
    · intro w hw
      obtain ⟨hp, hq⟩ := mem_shuffles_iff.mp hw
      let u : ABWord m := w ∘ Fin.castAdd n
      let v : ABWord n := w ∘ Fin.natAdd m
      refine ⟨⟨⟨(countA u, countA v), (countB u, countB v)⟩, (u, v)⟩, ?_,
        appendABWord_castAdd_natAdd w⟩
      refine Finset.mem_sigma.mpr
        ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · rw [Finset.mem_antidiagonal, ← countA_appendABWord, appendABWord_castAdd_natAdd, hp]
      · rw [Finset.mem_antidiagonal, ← countB_appendABWord, appendABWord_castAdd_natAdd, hq]
      · exact mem_shuffles_iff.mpr ⟨rfl, rfl⟩
      · exact mem_shuffles_iff.mpr ⟨rfl, rfl⟩
    · rintro ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨u, v⟩⟩ hx
      dsimp only
      simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal,
        mem_shuffles_iff] at hx
      rw [HochschildCochain.cupProduct_apply, abTuple_comp_castAdd, abTuple_comp_natAdd,
        appendABWord_comp_castAdd, appendABWord_comp_natAdd, wordInv_appendABWord,
        hx.2.1.2, hx.2.2.1, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
      congr 1
      rw [← pow_add, ← pow_add, ← pow_add]
      ring_nf
  have hsum :
      shuffleSum P Q (f.cupProduct g) =
        ∑ uv ∈ Finset.antidiagonal P ×ˢ Finset.antidiagonal Q,
          (-1 : ℤ) ^ (m * n + uv.2.1 * uv.1.2) •
            (shuffleSum uv.1.1 uv.2.1 f * shuffleSum uv.1.2 uv.2.2 g) := by
    rw [hbij]; dsimp only [S]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    dsimp only
    rw [← Finset.smul_sum, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, ← shuffleSum_def, ← shuffleSum_def]
  rw [shuffleCoeff_def, hsum, map_sum]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  rw [map_zsmul, map_mul, ← shuffleCoeff_def, ← shuffleCoeff_def]

/-- Sign-free cup-product formula for `shuffleCoeff` when the left factor `f` is a cocycle over
any `[CommRing K]` with `[IsCancelMulZero K]` (in particular, over any field `K`). -/
theorem shuffleCoeff_cupProduct_of_cocycle {K : Type*} [CommRing K] [IsCancelMulZero K]
    {m n : ℕ} {f : HochschildCochain K (XuSnashallAlgebra K) m}
    (g : HochschildCochain K (XuSnashallAlgebra K) n)
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) m f = 0) (P Q : ℕ) :
    shuffleCoeff P Q (f.cupProduct g) =
      ∑ uv ∈ Finset.antidiagonal P ×ˢ Finset.antidiagonal Q,
        shuffleCoeff uv.1.1 uv.2.1 f * shuffleCoeff uv.1.2 uv.2.2 g := by
  rw [shuffleCoeff_cupProduct]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  by_cases h2 : (2 : K) = 0
  · have hneg : (-1 : K) = 1 := by linear_combination -h2
    rcases Nat.even_or_odd (m * n + uv.2.1 * uv.1.2) with h | h
    · rw [h.neg_one_pow, one_smul]
    · rw [h.neg_one_pow, neg_one_smul, ← neg_one_mul, hneg, one_mul]
  · by_cases hprod : shuffleCoeff uv.1.1 uv.2.1 f * shuffleCoeff uv.1.2 uv.2.2 g = 0
    · rw [hprod, smul_zero]
    · have hf0 : shuffleCoeff uv.1.1 uv.2.1 f ≠ 0 := left_ne_zero_of_mul hprod
      have hm : uv.1.1 + uv.2.1 = m := by
        by_contra hne; exact hf0 (shuffleCoeff_eq_zero_of_add_ne hne f)
      have hp1 : Even uv.1.1 := Nat.not_odd_iff_even.mp fun hodd ↦
        hf0 (shuffleCoeff_eq_zero_of_odd_left h2 uv.1.1 uv.2.1 hf hodd)
      have hq1 : Even uv.2.1 := Nat.not_odd_iff_even.mp fun hodd ↦
        hf0 (shuffleCoeff_eq_zero_of_odd_right h2 uv.1.1 uv.2.1 hf hodd)
      have heven_exp : Even (m * n + uv.2.1 * uv.1.2) :=
        ((hm ▸ hp1.add hq1).mul_right n).add (hq1.mul_right uv.1.2)
      rw [heven_exp.neg_one_pow, one_smul]

/-- Any cup product of three cochains taking values in `xuSnashallRad K` vanishes. -/
theorem cupProduct_cupProduct_eq_zero_of_mem_xuSnashallRad {K : Type*} [CommRing K]
    {n₁ n₂ n₃ : ℕ}
    {f₁ : HochschildCochain K (XuSnashallAlgebra K) n₁}
    {f₂ : HochschildCochain K (XuSnashallAlgebra K) n₂}
    {f₃ : HochschildCochain K (XuSnashallAlgebra K) n₃}
    (hf₁ : ∀ x, f₁ x ∈ xuSnashallRad K) (hf₂ : ∀ x, f₂ x ∈ xuSnashallRad K)
    (hf₃ : ∀ x, f₃ x ∈ xuSnashallRad K) :
    (f₁.cupProduct f₂).cupProduct f₃ = 0 := by
  ext a
  simp only [HochschildCochain.cupProduct_apply, HochschildCochain.zero_apply, smul_mul_assoc,
    smul_smul]
  rw [xuSnashallRad_mul_three (hf₁ _) (hf₂ _) (hf₃ _), smul_zero]

/-- Any cohomology class represented by a cocycle taking values in `xuSnashallRad K` has cube
zero in `HochschildCohomology K (XuSnashallAlgebra K)`. -/
theorem mkDeg_pow_three_eq_zero_of_mem_xuSnashallRad {K : Type*} [CommRing K] {n : ℕ}
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0)
    (hrad : ∀ x, f x ∈ xuSnashallRad K) :
    (HochschildCohomology.mkDeg n f hf) ^ 3 = 0 := by
  rw [pow_succ, pow_two, ← HochschildCohomology.mkDeg_cupProduct hf hf,
    ← HochschildCohomology.mkDeg_cupProduct _ hf]
  refine (HochschildCohomology.mkDeg_eq_zero_iff _ _ _).mpr ?_
  rw [cupProduct_cupProduct_eq_zero_of_mem_xuSnashallRad hrad hrad hrad]
  exact Submodule.zero_mem _

/-- Any cohomology class represented by a cocycle taking values in `xuSnashallRad K` is
nilpotent in `HochschildCohomology K (XuSnashallAlgebra K)`. -/
theorem isNilpotent_mkDeg_of_mem_xuSnashallRad {K : Type*} [CommRing K] {n : ℕ}
    {f : HochschildCochain K (XuSnashallAlgebra K) n}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) n f = 0)
    (hrad : ∀ x, f x ∈ xuSnashallRad K) :
    IsNilpotent (HochschildCohomology.mkDeg n f hf) :=
  ⟨3, mkDeg_pow_three_eq_zero_of_mem_xuSnashallRad hf hrad⟩

/-- A central element of `XuSnashallAlgebra K` whose vertex-`1` projection vanishes belongs to
`xuSnashallRad K`. -/
theorem mem_xuSnashallRad_of_mem_center_of_vertexOneProj_eq_zero {K : Type*} [CommRing K]
    {z : XuSnashallAlgebra K} (hz : z ∈ Subalgebra.center K (XuSnashallAlgebra K))
    (h1 : vertexOneProj K z = 0) : z ∈ xuSnashallRad K := by
  rw [mem_xuSnashallRad_iff]
  have he1 : (xuSnashallModelEquiv K z).e1 = 0 := by rw [← vertexOneProj_apply]; exact h1
  have hcomm : XuSnashallAlgebra.c * z = z * XuSnashallAlgebra.c :=
    Subalgebra.mem_center_iff.mp hz XuSnashallAlgebra.c
  have hc := congrArg (fun x ↦ (xuSnashallModelEquiv K x).c) hcomm
  simp only [map_mul, XuSnashallModel.c_mul, xuSnashallModelEquiv_c, XuSnashallModel.e1_mc,
    XuSnashallModel.c_mc, XuSnashallModel.e2_mc, zero_mul, one_mul, zero_add, mul_zero, add_zero,
    he1] at hc
  exact ⟨he1, hc⟩

end CupAndRadical

end Papers.arxiv_2608_17706
