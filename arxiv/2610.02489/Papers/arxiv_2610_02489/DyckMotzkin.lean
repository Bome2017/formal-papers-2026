module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Robert Laudone, "Pattern
   restricted parking functions with limited preferences", arXiv:2610.02489,
   https://arxiv.org/abs/2610.02489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02489.Defs
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.RecursiveTree.OrderedTree

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Dyck Paths, Motzkin Paths, Ordered Trees, and Limited-Preference Parking Functions

Formalizes Section 3 (`\label{sec: limited-pref}`) of Archer and Laudone (`arXiv:2610.02489`):
Yan's bijection (`weaklyIncreasingParkingEquivDyckWord`, `limitedWeaklyIncreasingEquivDyckWord`),
the finite multinomial formula from Theorem `\ref{thm:Pell}` (`avoidingCount_patOnes_eq_sum`,
`avoidingCount_patOnes_div_factorial_eq_sum`), and Remark `\ref{rem: motzkin}`
(`motzkinEquivDyckWordNoTripleU`, `dyckDoubleCount_eq_choose_mul_catalan`,
`orderedTreeEquivDyckWord`, `boundedOrderedTreeEquivDyckWord`).

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 3, lines 145–146 (`\cite{Yan2015}`), lines 174–178 (`\ref{thm:Pell}`), and
  Remark `\ref{rem: motzkin}` (lines 202–208).
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics DyckStep

/-! ### Shared private utilities -/

section Helpers

private theorem count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ}
    (g : Fin n → α) (a : α) :
    (List.ofFn g).count a = (Finset.univ.filter fun j : Fin n ↦ g j = a).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    simp only [beq_iff_eq]; omega

private theorem count_filter_pos_of_pos {l : List ℕ} {i : ℕ} (hi : 1 ≤ i) :
    (l.filter fun r ↦ decide (0 < r)).count i = l.count i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : 0 < a
    · simp only [List.filter_cons, ha, decide_true, ↓reduceIte, List.count_cons, ih]
    · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.count_cons_of_ne (show a ≠ i by omega), ih]

private def subtypeAndEquiv {α β : Type*} {P : α → Prop} {Q : β → Prop}
    {R : α → Prop} {S : β → Prop} (e : { a : α // P a } ≃ { b : β // Q b })
    (hiff : ∀ a (ha : P a), R a ↔ S (e ⟨a, ha⟩).1) :
    { a : α // P a ∧ R a } ≃ { b : β // Q b ∧ S b } where
  toFun a := ⟨(e ⟨a.1, a.2.1⟩).1, (e ⟨a.1, a.2.1⟩).2, (hiff a.1 a.2.1).mp a.2.2⟩
  invFun b :=
    let a := e.symm ⟨b.1, b.2.1⟩
    have ha : (e a).1 = b.1 := congrArg (@Subtype.val _ Q) (e.apply_symm_apply ⟨b.1, b.2.1⟩)
    ⟨a.1, a.2, (hiff a.1 a.2).mpr (ha ▸ b.2.2)⟩
  left_inv a := Subtype.ext (congrArg (@Subtype.val _ P) (e.symm_apply_apply ⟨a.1, a.2.1⟩))
  right_inv b := Subtype.ext (congrArg (@Subtype.val _ Q) (e.apply_symm_apply ⟨b.1, b.2.1⟩))

end Helpers

/-! ### Weakly increasing parking functions and Dyck words -/

section WeaklyIncreasingDyck

private def listOfCounts {n : ℕ} (c : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun j ↦ List.replicate (c j) j

private theorem length_listOfCounts {n : ℕ} (c : Fin n → ℕ) :
    (listOfCounts c).length = ∑ j : Fin n, c j := by
  rw [listOfCounts, List.length_flatMap]
  simp only [List.length_replicate, ← List.ofFn_eq_map, List.sum_ofFn]

private theorem count_flatMap_replicate {α : Type*} [DecidableEq α]
    (c : α → ℕ) (l : List α) (hl : l.Nodup) (k : α) :
    (l.flatMap fun j ↦ List.replicate (c j) j).count k = if k ∈ l then c k else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
    by_cases hak : a = k
    · subst hak; simp [hl.1]
    · simp [hak, Ne.symm hak]

private theorem count_listOfCounts {n : ℕ} (c : Fin n → ℕ) (k : Fin n) :
    (listOfCounts c).count k = c k := by
  rw [listOfCounts, count_flatMap_replicate c _ (List.nodup_finRange n) k]
  simp [List.mem_finRange]

private theorem pairwise_flatMap_replicate {n : ℕ} (c : Fin n → ℕ) (l : List (Fin n))
    (hl : l.Pairwise (· ≤ ·)) :
    (l.flatMap fun j ↦ List.replicate (c j) j).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate_of_refl, ih hl.tail, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_replicate, List.mem_flatMap] at hx hy
    obtain ⟨b, hb, hyb⟩ := hy
    rw [hx.2, hyb.2]; exact List.rel_of_pairwise_cons hl hb

private theorem pairwise_listOfCounts {n : ℕ} (c : Fin n → ℕ) :
    (listOfCounts c).Pairwise (· ≤ ·) :=
  pairwise_flatMap_replicate c _ (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦
    Fin.le_def.mpr (by simpa using Nat.le_of_lt h))

private def weaklyIncreasingOfCount {n : ℕ} (c : Fin n →₀ ℕ) (hc : c.degree = n) :
    Fin n → Fin n := fun i ↦
  (listOfCounts c)[i.1]'(by
    have hsum : ∑ j : Fin n, c j = n := by simpa [Finsupp.degree_eq_sum] using hc
    rw [length_listOfCounts, hsum]; exact i.isLt)

private theorem ofFn_weaklyIncreasingOfCount {n : ℕ} (c : Fin n →₀ ℕ) (hc : c.degree = n) :
    List.ofFn (weaklyIncreasingOfCount c hc) = listOfCounts c := by
  have hsum : ∑ j : Fin n, c j = n := by simpa [Finsupp.degree_eq_sum] using hc
  exact List.ext_getElem (by simp [length_listOfCounts, hsum]) fun _ _ _ ↦ by
    simp [weaklyIncreasingOfCount]

private theorem weaklyIncreasingOfCount_monotone {n : ℕ} (c : Fin n →₀ ℕ)
    (hc : c.degree = n) : Monotone (weaklyIncreasingOfCount c hc) :=
  List.SortedLE.monotone
    (ofFn_weaklyIncreasingOfCount c hc ▸ (pairwise_listOfCounts c).sortedLE)

private theorem occupationCount_weaklyIncreasingOfCount {n : ℕ} (c : Fin n →₀ ℕ)
    (hc : c.degree = n) : occupationCount (weaklyIncreasingOfCount c hc) = c := by
  ext j
  rw [occupationCount_apply, ← count_ofFn_eq_card_filter, ofFn_weaklyIncreasingOfCount,
    count_listOfCounts]

private theorem eq_of_monotone_of_occupationCount_eq {n : ℕ} {x y : Fin n → Fin n}
    (hx : Monotone x) (hy : Monotone y) (hocc : occupationCount x = occupationCount y) :
    x = y :=
  List.ofFn_injective <| List.Perm.eq_of_pairwise' hx.sortedLE_ofFn.pairwise
    hy.sortedLE_ofFn.pairwise (List.perm_iff_count.mpr fun j ↦ by
      rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter, ← occupationCount_apply,
        ← occupationCount_apply, hocc])

private theorem sum_take_ofFn_eq {n : ℕ} (c : Fin n → ℕ) (m : ℕ) :
    ((List.ofFn c).take m).sum =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m), c k := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [List.ofFn_succ, List.take_succ_cons, List.sum_cons, ih _ m',
        Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp

private theorem sum_take_ofFn_succ {n : ℕ} (c : Fin n → ℕ) (j : Fin n) :
    ((List.ofFn c).take (j.1 + 1)).sum = ∑ k ∈ Finset.univ.filter (· ≤ j), c k := by
  rw [sum_take_ofFn_eq]
  refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]

private def dyckPrefOK (acc : ℕ) (l : List DyckStep) : Prop :=
  ∀ i, (l.take i).count D ≤ acc + (l.take i).count U

private def dyckListOfList : List ℕ → List DyckStep
  | [] => []
  | m :: ms => List.replicate m U ++ D :: dyckListOfList ms

private theorem dyckListOfList_count_U (xs : List ℕ) : (dyckListOfList xs).count U = xs.sum := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    rw [dyckListOfList, List.count_append, List.count_cons_of_ne (by decide), ih, List.sum_cons]
    simp

private theorem dyckListOfList_count_D (xs : List ℕ) :
    (dyckListOfList xs).count D = xs.length := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    rw [dyckListOfList, List.count_append, List.count_cons_self, ih, List.length_cons]
    simp [List.count_replicate]

private theorem take_replicate_U_cons_D (m : ℕ) (rest : List DyckStep) (i : ℕ) :
    (List.replicate m U ++ D :: rest).take (m + 1 + i) =
      List.replicate m U ++ D :: rest.take i := by
  rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_replicate,
    show m + 1 + i - m = i + 1 by omega, List.take_succ_cons]

private theorem dyckPrefOK_replicate_U_cons_D (acc m : ℕ) (rest : List DyckStep) :
    dyckPrefOK acc (List.replicate m U ++ D :: rest) ↔
      1 ≤ acc + m ∧ dyckPrefOK (acc + m - 1) rest := by
  refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨h0, hrest⟩ i ↦ ?_⟩
  · have hi := h (m + 1)
    rw [← add_zero (m + 1), take_replicate_U_cons_D] at hi
    simpa [List.count_replicate] using hi
  · have hi := h (m + 1 + i)
    rw [take_replicate_U_cons_D] at hi
    simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      List.count_cons, beq_self_eq_true, zero_add] at hi
    omega
  · by_cases hi : i ≤ m
    · rw [List.take_append_of_le_length (by simp; omega), List.take_replicate]
      simp [List.count_replicate]
    · obtain ⟨k, rfl⟩ : ∃ k, i = m + 1 + k := ⟨i - (m + 1), by omega⟩
      have hk := hrest k
      rw [take_replicate_U_cons_D]
      simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        List.count_cons, beq_self_eq_true, zero_add]
      omega

private theorem dyckListOfList_prefix_iff (xs : List ℕ) (acc : ℕ) :
    dyckPrefOK acc (dyckListOfList xs) ↔
      ∀ k, k < xs.length → k + 1 ≤ acc + (xs.take (k + 1)).sum := by
  induction xs generalizing acc with
  | nil => simp [dyckListOfList, dyckPrefOK]
  | cons m ms ih =>
    rw [dyckListOfList, dyckPrefOK_replicate_U_cons_D, ih (acc + m - 1)]
    refine ⟨fun ⟨h0, hrest⟩ k hk ↦ ?_, fun h ↦ ⟨by simpa using h 0 (by simp), fun k hk ↦ ?_⟩⟩
    · cases k with
      | zero => simpa using h0
      | succ k' =>
        have := hrest k' (by simp at hk; omega)
        simp only [List.take_succ_cons, List.sum_cons] at this ⊢; omega
    · have := h (k + 1) (by simp; omega)
      simp only [List.take_succ_cons, List.sum_cons] at this; omega

private theorem dyckListOfList_ofFn_prefix_iff {n : ℕ} (c : Fin n → ℕ) :
    dyckPrefOK 0 (dyckListOfList (List.ofFn c)) ↔
      ∀ j : Fin n, j.1 + 1 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), c k := by
  rw [dyckListOfList_prefix_iff, List.length_ofFn]
  simp only [zero_add]
  exact ⟨fun h j ↦ sum_take_ofFn_succ c j ▸ h j.1 j.isLt,
    fun h k hk ↦ sum_take_ofFn_succ c ⟨k, hk⟩ ▸ h ⟨k, hk⟩⟩

private theorem uRuns_dyckListOfList (xs : List ℕ) :
    uRuns (dyckListOfList xs) = xs.filter (fun r ↦ decide (0 < r)) := by
  induction xs with
  | nil => simp [dyckListOfList]
  | cons m ms ih =>
    rw [dyckListOfList, List.filter_cons]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [List.replicate_zero, List.nil_append, lt_self_iff_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [uRuns_def, uRunsAux_D]; simp only [↓reduceIte]; rw [← uRuns_def, ih]
    · simp only [hm, decide_true, ↓reduceIte]; rw [uRuns_replicate_U_cons_D m hm, ih]

private def uCountsAux (acc : ℕ) : List DyckStep → List ℕ
  | [] => []
  | U :: l => uCountsAux (acc + 1) l
  | D :: l => acc :: uCountsAux 0 l

private theorem length_uCountsAux (acc : ℕ) (l : List DyckStep) :
    (uCountsAux acc l).length = l.count D := by
  induction l generalizing acc with
  | nil => rfl
  | cons s rest ih => cases s <;> simp [uCountsAux, ih]

private theorem uCountsAux_replicate_U_cons_D (acc m : ℕ) (l : List DyckStep) :
    uCountsAux acc (List.replicate m U ++ D :: l) = (acc + m) :: uCountsAux 0 l := by
  induction m generalizing acc with
  | zero => simp [uCountsAux]
  | succ m ih => simp only [List.replicate_succ, List.cons_append, uCountsAux, ih]; congr 1; omega

private theorem uCountsAux_dyckListOfList (xs : List ℕ) :
    uCountsAux 0 (dyckListOfList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons m ms ih => rw [dyckListOfList, uCountsAux_replicate_U_cons_D, zero_add, ih]

private theorem dyckListOfList_uCountsAux (acc : ℕ) (l : List DyckStep)
    (hl : (l = [] ∧ acc = 0) ∨ ∃ h : l ≠ [], l.getLast h = D) :
    dyckListOfList (uCountsAux acc l) = List.replicate acc U ++ l := by
  induction l generalizing acc with
  | nil => rcases hl with ⟨_, rfl⟩ | ⟨h, _⟩ <;> [rfl; exact absurd rfl h]
  | cons s rest ih =>
    have hlast : ∀ h : rest ≠ [], rest.getLast h = D := fun h ↦ by
      rcases hl with ⟨hc, _⟩ | ⟨_, hl⟩
      · cases hc
      · simpa [List.getLast_cons h] using hl
    cases s with
    | U =>
      have hne : rest ≠ [] := by rintro rfl; rcases hl with ⟨hc, _⟩ | ⟨_, hl⟩ <;> simp_all
      rw [uCountsAux, ih (acc + 1) (Or.inr ⟨hne, hlast hne⟩), List.replicate_succ',
        List.append_assoc, List.singleton_append]
    | D =>
      have hrest : (rest = [] ∧ 0 = 0) ∨ ∃ h : rest ≠ [], rest.getLast h = D := by
        cases rest with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons _ _ => exact Or.inr ⟨List.cons_ne_nil _ _, hlast _⟩
      rw [uCountsAux, dyckListOfList, ih 0 hrest, List.replicate_zero, List.nil_append]

private theorem dyckListOfList_uCountsAux_dyckWord (p : DyckWord) :
    dyckListOfList (uCountsAux 0 p.toList) = p.toList := by
  refine (dyckListOfList_uCountsAux 0 p.toList ?_).trans (List.nil_append _)
  by_cases hp0 : p = 0
  · exact Or.inl ⟨DyckWord.toList_eq_nil.mpr hp0, rfl⟩
  · have hne := DyckWord.toList_ne_nil.mpr hp0; exact Or.inr ⟨hne, p.getLast_eq_D hne⟩

private def dyckToCountFun {n : ℕ} (p : { p : DyckWord // p.semilength = n }) : Fin n → ℕ :=
  fun j ↦ (uCountsAux 0 p.1.toList)[j.1]'(by
    rw [length_uCountsAux, ← p.1.semilength_eq_count_D, p.2]; exact j.isLt)

private theorem ofFn_dyckToCountFun {n : ℕ} (p : { p : DyckWord // p.semilength = n }) :
    List.ofFn (dyckToCountFun p) = uCountsAux 0 p.1.toList :=
  List.ext_getElem (by simp [length_uCountsAux, ← p.1.semilength_eq_count_D, p.2])
    fun _ _ _ ↦ by simp [dyckToCountFun]

private noncomputable def dyckToFinsupp {n : ℕ} (p : { p : DyckWord // p.semilength = n }) :
    Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (dyckToCountFun p) (fun _ _ ↦ Finset.mem_univ _)

private theorem degree_dyckToFinsupp {n : ℕ} (p : { p : DyckWord // p.semilength = n }) :
    (dyckToFinsupp p).degree = n := by
  rw [Finsupp.degree_eq_sum]
  change ∑ k : Fin n, dyckToCountFun p k = n
  rw [← List.sum_ofFn, ← dyckListOfList_count_U, ofFn_dyckToCountFun,
    dyckListOfList_uCountsAux_dyckWord]
  exact p.2

/-- Bijection between weakly increasing parking functions of length `n` and Dyck words of
semilength `n` (`\cite{Yan2015}`, Section 3). The `i`-th maximal `U`-block in the Dyck word
equals the multiplicity of slot `i` in the parking function. -/
noncomputable def weaklyIncreasingParkingEquivDyckWord (n : ℕ) :
    { x // x ∈ weaklyIncreasingParkingFunctions n } ≃ { p : DyckWord // p.semilength = n } where
  toFun x :=
    let hx := (isParkingCount_iff).mp ((isParkingFunction_iff_isParkingCount x.1).mp
      (mem_weaklyIncreasingParkingFunctions.mp x.2).1)
    let c : Fin n → ℕ := fun j ↦ occupationCount x.1 j
    ⟨⟨dyckListOfList (List.ofFn c),
      by rw [dyckListOfList_count_U, dyckListOfList_count_D, List.sum_ofFn, List.length_ofFn]
         exact sum_occupationCount x.1,
      fun i ↦ by simpa [dyckPrefOK] using (dyckListOfList_ofFn_prefix_iff c).mpr hx.2 i⟩,
      by rw [DyckWord.semilength_eq_count_D]; exact (dyckListOfList_count_D _).trans (by simp)⟩
  invFun p :=
    have hlist : dyckListOfList (List.ofFn (dyckToCountFun p)) = p.1.toList := by
      rw [ofFn_dyckToCountFun, dyckListOfList_uCountsAux_dyckWord]
    have hc : IsParkingCount (dyckToFinsupp p) := (isParkingCount_iff).mpr
      ⟨degree_dyckToFinsupp p, fun j ↦ by
        have hp := (dyckListOfList_ofFn_prefix_iff (dyckToCountFun p)).mp (fun i ↦ by
          rw [hlist]; simpa [dyckPrefOK] using p.1.count_D_le_count_U i) j
        simpa [dyckToFinsupp] using hp⟩
    let x := weaklyIncreasingOfCount (dyckToFinsupp p) (degree_dyckToFinsupp p)
    ⟨x, mem_weaklyIncreasingParkingFunctions.mpr
      ⟨(isParkingFunction_iff_isParkingCount x).mpr
        (by rw [occupationCount_weaklyIncreasingOfCount]; exact hc),
        weaklyIncreasingOfCount_monotone _ _⟩⟩
  left_inv x := by
    ext1; dsimp only
    refine eq_of_monotone_of_occupationCount_eq (weaklyIncreasingOfCount_monotone _ _)
      (mem_weaklyIncreasingParkingFunctions.mp x.2).2 ?_
    rw [occupationCount_weaklyIncreasingOfCount]; ext j
    change dyckToCountFun _ j = occupationCount x.1 j
    simp [dyckToCountFun, uCountsAux_dyckListOfList]
  right_inv p := by
    ext1; apply DyckWord.ext; dsimp only
    have heq : (fun k : Fin n ↦ occupationCount
        (weaklyIncreasingOfCount (dyckToFinsupp p) (degree_dyckToFinsupp p)) k) =
        dyckToCountFun p := by
      funext k; rw [occupationCount_weaklyIncreasingOfCount]; simp [dyckToFinsupp]
    rw [heq, ofFn_dyckToCountFun, dyckListOfList_uCountsAux_dyckWord]

/-- Under `weaklyIncreasingParkingEquivDyckWord`, `uRuns` equals the positive slot
multiplicities of the weakly increasing parking function. -/
theorem uRuns_weaklyIncreasingParkingEquivDyckWord (n : ℕ)
    (x : { x // x ∈ weaklyIncreasingParkingFunctions n }) :
    uRuns (weaklyIncreasingParkingEquivDyckWord n x).1.toList =
      (List.ofFn (fun j : Fin n ↦ occupationCount x.1 j)).filter (fun r ↦ decide (0 < r)) :=
  uRuns_dyckListOfList _

/-- For every `i ≥ 1`, the count of `i` in `uRuns` equals the number of slots with
multiplicity `i`. -/
theorem count_uRuns_weaklyIncreasingParkingEquivDyckWord (n : ℕ)
    (x : { x // x ∈ weaklyIncreasingParkingFunctions n }) {i : ℕ} (hi : 1 ≤ i) :
    (uRuns (weaklyIncreasingParkingEquivDyckWord n x).1.toList).count i =
      (Finset.univ.filter fun j : Fin n ↦ occupationCount x.1 j = i).card := by
  rw [uRuns_weaklyIncreasingParkingEquivDyckWord, count_filter_pos_of_pos hi,
    count_ofFn_eq_card_filter]

/-- A weakly increasing parking function has `l`-limited preferences iff every maximal `U`-run
of the corresponding Dyck word has length at most `l`. -/
theorem hasLimitedPreferences_iff_forall_mem_uRuns_le (l n : ℕ)
    (x : { x // x ∈ weaklyIncreasingParkingFunctions n }) :
    HasLimitedPreferences l x.1 ↔
      ∀ r ∈ uRuns (weaklyIncreasingParkingEquivDyckWord n x).1.toList, r ≤ l := by
  rw [hasLimitedPreferences_def, uRuns_weaklyIncreasingParkingEquivDyckWord]
  simp only [List.mem_filter, List.mem_ofFn, decide_eq_true_eq, and_imp, forall_exists_index]
  refine ⟨fun h r j hj _ ↦ hj ▸ h j, fun h j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (occupationCount x.1 j) with hz | hpos
  · omega
  · exact h _ j rfl hpos

/-- A weakly increasing parking function has `l`-limited preferences iff the corresponding
Dyck word avoids `U^{l+1}` as a contiguous infix. -/
theorem hasLimitedPreferences_iff_not_infix_replicate_U (l n : ℕ)
    (x : { x // x ∈ weaklyIncreasingParkingFunctions n }) :
    HasLimitedPreferences l x.1 ↔
      ¬ List.replicate (l + 1) U <:+: (weaklyIncreasingParkingEquivDyckWord n x).1.toList := by
  rw [hasLimitedPreferences_iff_forall_mem_uRuns_le, forall_mem_uRuns_le_iff_not_infix_replicate]

/-- Restriction of the Yan bijection to `l`-limited weakly increasing parking functions and
`U^{l+1}`-avoiding Dyck words. -/
noncomputable def limitedWeaklyIncreasingEquivDyckWord (l n : ℕ) :
    { x : Fin n → Fin n // x ∈ weaklyIncreasingParkingFunctions n ∧ HasLimitedPreferences l x } ≃
      { p : DyckWord // p.semilength = n ∧ ¬ List.replicate (l + 1) U <:+: p.toList } :=
  subtypeAndEquiv (weaklyIncreasingParkingEquivDyckWord n) fun x hx ↦
    hasLimitedPreferences_iff_not_infix_replicate_U l n ⟨x, hx⟩

/-- The number of weakly increasing parking functions of length `n` is the `n`-th Catalan
number (`\cite{Yan2015}`). -/
theorem weaklyIncreasingParkingFunctions_card (n : ℕ) :
    (weaklyIncreasingParkingFunctions n).card = catalan n := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan n, ← Fintype.card_coe]
  exact Fintype.card_congr (weaklyIncreasingParkingEquivDyckWord n)

end WeaklyIncreasingDyck

/-! ### Finite multinomial formula for `p_n(1^{l+1})` (Theorem `\ref{thm:Pell}`) -/

section MultinomialFormula

/-- The finite index set $\mathcal{J}_n = \{(k_2, \dots, k_\ell) \in \mathbb{Z}_{\ge 0}^{\ell-1}
: \sum_{j=2}^\ell j k_j \le n\}$, represented as functions `k : ℕ → ℕ` supported on
`Finset.Icc 2 l`. -/
noncomputable def dyckRunTuples (l n : ℕ) : Finset (ℕ → ℕ) := by
  classical
  exact ((Fintype.piFinset fun _ : Finset.Icc 2 l ↦ Finset.range (n + 1)).image
    (fun (f : Finset.Icc 2 l → ℕ) (i : ℕ) ↦
      if h : i ∈ Finset.Icc 2 l then f ⟨i, h⟩ else 0)).filter
    fun k ↦ ∑ i ∈ Finset.Icc 2 l, i * k i ≤ n

@[simp, grind =]
theorem mem_dyckRunTuples {l n : ℕ} {k : ℕ → ℕ} :
    k ∈ dyckRunTuples l n ↔
      (∀ i ∉ Finset.Icc 2 l, k i = 0) ∧ ∑ i ∈ Finset.Icc 2 l, i * k i ≤ n := by
  classical
  rw [dyckRunTuples]
  simp only [Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hsum⟩; exact ⟨fun i hi ↦ by simp [hi], hsum⟩
  · rintro ⟨hsupp, hsum⟩
    refine ⟨⟨fun i ↦ k i.1, fun i ↦ ?_, funext fun i ↦ ?_⟩, hsum⟩
    · have hi2 : 2 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
      have hterm : i.1 * k i.1 ≤ ∑ j ∈ Finset.Icc 2 l, j * k j :=
        Finset.single_le_sum (f := fun j ↦ j * k j) (fun _ _ ↦ Nat.zero_le _) i.2
      have hle : k i.1 ≤ i.1 * k i.1 := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only; omega
    · by_cases hi : i ∈ Finset.Icc 2 l <;> simp [hi, hsupp]

private def runCountTuple (l : ℕ) (p : DyckWord) (i : ℕ) : ℕ :=
  if i ∈ Finset.Icc 2 l then (uRuns p.toList).count i else 0

private theorem sum_range_mul_count (xs : List ℕ) (M : ℕ) (hM : ∀ r ∈ xs, r < M) :
    ∑ i ∈ Finset.range M, i * xs.count i = xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ Finset.range M := Finset.mem_range.mpr (hM a List.mem_cons_self)
    rw [List.sum_cons, ← ih fun r hr ↦ hM r (List.mem_cons_of_mem a hr)]
    have hcons : ∀ i ∈ Finset.range M,
        i * (a :: t).count i = (if i = a then a else 0) + i * t.count i := fun i _ ↦ by
      rw [List.count_cons]; split_ifs with h1 h2 <;> simp_all [mul_add, add_comm]
    rw [Finset.sum_congr rfl hcons, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [ha]

private theorem runCountTuple_mem_dyckRunTuples (l n : ℕ) (p : DyckWord) (hp : p.semilength = n) :
    runCountTuple l p ∈ dyckRunTuples l n := by
  rw [mem_dyckRunTuples]
  refine ⟨fun i hi ↦ by simp [runCountTuple, hi], ?_⟩
  have hsum : (uRuns p.toList).sum = n := by rw [sum_uRuns]; exact hp
  have hmem : ∀ r ∈ uRuns p.toList, r < n + 1 := fun r hr ↦
    Nat.lt_succ_of_le (hsum ▸ List.le_sum_of_mem hr)
  have h1 : ∑ i ∈ Finset.Icc 2 l, i * runCountTuple l p i =
      ∑ i ∈ Finset.Icc 2 l, i * (uRuns p.toList).count i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [runCountTuple, hi]
  have hsub : ∑ i ∈ Finset.Icc 2 l, i * (uRuns p.toList).count i =
      ∑ i ∈ Finset.Icc 2 l ∩ Finset.range (n + 1), i * (uRuns p.toList).count i := by
    refine (Finset.sum_subset Finset.inter_subset_left fun i hi hnot ↦ ?_).symm
    have hnotin : i ∉ uRuns p.toList := fun hm ↦
      hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_range.mpr (hmem i hm)⟩)
    simp [List.count_eq_zero.mpr hnotin]
  rw [h1, hsub]
  exact ((Finset.sum_le_sum_of_subset Finset.inter_subset_right).trans
    (sum_range_mul_count _ _ hmem).le).trans hsum.le

private theorem prod_factorial_occupationCount_eq {n l : ℕ} {c : Fin n →₀ ℕ}
    (hl_bound : ∀ j : Fin n, c j ≤ l) (p : DyckWord)
    (hp : uRuns p.toList = (List.ofFn (fun j : Fin n ↦ c j)).filter (fun r ↦ decide (0 < r))) :
    (c.prod fun _ m ↦ m.factorial) =
      ∏ i ∈ Finset.Icc 2 l, (i.factorial) ^ ((uRuns p.toList).count i) := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
    ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 0 l)
      (g := fun j : Fin n ↦ c j) (f := fun j : Fin n ↦ (c j).factorial)
      fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hl_bound j⟩]
  have hconst : ∀ i ∈ Finset.Icc 0 l, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ c j = i),
        (c j).factorial = (i.factorial) ^ (Finset.univ.filter fun j : Fin n ↦ c j = i).card :=
    fun i _ ↦ by
      rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]
  have h01 : ∏ i ∈ Finset.Icc 2 l,
        (i.factorial) ^ (Finset.univ.filter fun j : Fin n ↦ c j = i).card =
      ∏ i ∈ Finset.Icc 0 l,
        (i.factorial) ^ (Finset.univ.filter fun j : Fin n ↦ c j = i).card :=
    Finset.prod_subset (Finset.Icc_subset_Icc_left (by omega)) fun i hi hnot ↦ by
      rw [Finset.mem_Icc] at hi hnot
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  rw [Finset.prod_congr rfl hconst, ← h01]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hp, count_filter_pos_of_pos (le_trans (by omega) (Finset.mem_Icc.mp hi).1),
    count_ofFn_eq_card_filter]

private theorem dyckRunCount_eq_card_fiber [DecidableEq (ℕ → ℕ)] (l n : ℕ) {k : ℕ → ℕ}
    (hk : ∀ i ∉ Finset.Icc 2 l, k i = 0) :
    dyckRunCount l n k =
      ((Finset.univ.filter fun p : { p : DyckWord // p.semilength = n } ↦
          ∀ r ∈ uRuns p.1.toList, r ≤ l).filter
        fun p : { p : DyckWord // p.semilength = n } ↦ runCountTuple l p.1 = k).card := by
  classical
  rw [dyckRunCount_eq_card_filter]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hp1, hp2⟩ ↦ ⟨hp1, funext fun i ↦ ?_⟩,
    fun ⟨hp1, hp2⟩ ↦ ⟨hp1, fun i hi ↦ by simpa [runCountTuple, hi] using congrFun hp2 i⟩⟩
  by_cases hi : i ∈ Finset.Icc 2 l <;> simp [runCountTuple, hi, hp2, hk]

/-- Finite multinomial formula from the proof of Theorem `\ref{thm:Pell}`:
$p_n(1^{\ell+1}) = \sum_{(k_2, \dots, k_\ell) \in \mathcal{J}_n}
a_{n, k_2, \dots, k_\ell} \cdot \frac{n!}{(2!)^{k_2}\cdots(\ell!)^{k_\ell}}$. -/
theorem avoidingCount_patOnes_eq_sum (l n : ℕ) :
    avoidingCount n {patOnes l} =
      ∑ k ∈ dyckRunTuples l n,
        dyckRunCount l n k * (n.factorial / ∏ i ∈ Finset.Icc 2 l, (i.factorial) ^ (k i)) := by
  classical
  let A := avoidingParkingFunctions n {patOnes l}
  let C := A.image occupationCount
  have hpat (x : Fin n → Fin n) : AvoidsList x (patOnes l) ↔ HasLimitedPreferences l x :=
    (hasLimitedPreferences_iff_avoidsList_replicate l x).symm
  have hC_mem : ∀ c : Fin n →₀ ℕ, c ∈ C ↔ IsParkingCount c ∧ ∀ j : Fin n, c j ≤ l := fun c ↦ by
    simp only [C, Finset.mem_image, A, mem_avoidingParkingFunctions, Set.mem_singleton_iff,
      forall_eq, hpat, hasLimitedPreferences_def, isParkingFunction_iff_isParkingCount]
    refine ⟨fun ⟨x, hx, hocc⟩ ↦ hocc ▸ hx, fun ⟨hc1, hc2⟩ ↦ ?_⟩
    have hdeg := ((isParkingCount_iff).mp hc1).1
    exact ⟨weaklyIncreasingOfCount c hdeg, ⟨by rwa [occupationCount_weaklyIncreasingOfCount],
      fun j ↦ by rw [occupationCount_weaklyIncreasingOfCount]; exact hc2 j⟩,
      occupationCount_weaklyIncreasingOfCount c hdeg⟩
  have hA_card : avoidingCount n {patOnes l} =
      ∑ c ∈ C, n.factorial / (c.prod fun _ m ↦ m.factorial) := by
    rw [avoidingCount_def, Finset.card_eq_sum_card_fiberwise (s := A) (t := C) fun x hx ↦
      Finset.mem_image_of_mem _ hx]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨hc1, hc2⟩ := (hC_mem c).mp hc
    have heq : A.filter (fun x ↦ occupationCount x = c) =
        Finset.univ.filter fun x : Fin n → Fin n ↦ occupationCount x = c := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A,
        mem_avoidingParkingFunctions, Set.mem_singleton_iff, forall_eq, hpat,
        hasLimitedPreferences_def, isParkingFunction_iff_isParkingCount]
      exact ⟨fun h ↦ h.2, fun h ↦ by rw [h]; exact ⟨⟨hc1, hc2⟩, rfl⟩⟩
    rw [heq]; exact card_filter_occupationCount_eq_div c ((isParkingCount_iff).mp hc1).1
  let W_l := (weaklyIncreasingParkingFunctions n).filter (HasLimitedPreferences l)
  have hC_eq_W : ∑ c ∈ C, n.factorial / (c.prod fun _ m ↦ m.factorial) =
      ∑ w ∈ W_l, n.factorial / ((occupationCount w).prod fun _ m ↦ m.factorial) := by
    symm; refine Finset.sum_bij (fun w _ ↦ occupationCount w) (fun w hw ↦ ?_)
      (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter, mem_weaklyIncreasingParkingFunctions] at hw
      exact (hC_mem _).mpr ⟨(isParkingFunction_iff_isParkingCount w).mp hw.1.1,
        fun j ↦ (hasLimitedPreferences_def l w ▸ hw.2) j⟩
    · rw [Finset.mem_filter, mem_weaklyIncreasingParkingFunctions] at hw₁ hw₂
      exact eq_of_monotone_of_occupationCount_eq hw₁.1.2 hw₂.1.2 h
    · obtain ⟨hc1, hc2⟩ := (hC_mem c).mp hc
      have hdeg := ((isParkingCount_iff).mp hc1).1
      let w := weaklyIncreasingOfCount c hdeg
      refine ⟨w, Finset.mem_filter.mpr ⟨mem_weaklyIncreasingParkingFunctions.mpr
        ⟨(isParkingFunction_iff_isParkingCount w).mpr
          (by rw [occupationCount_weaklyIncreasingOfCount]; exact hc1),
          weaklyIncreasingOfCount_monotone c hdeg⟩,
        (hasLimitedPreferences_def l w).mpr fun j ↦ by
          rw [occupationCount_weaklyIncreasingOfCount]; exact hc2 j⟩,
        occupationCount_weaklyIncreasingOfCount c hdeg⟩
  let D_l : Finset { p : DyckWord // p.semilength = n } :=
    Finset.univ.filter fun p ↦ ∀ r ∈ uRuns p.1.toList, r ≤ l
  have hW_eq_D : ∑ w ∈ W_l, n.factorial / ((occupationCount w).prod fun _ m ↦ m.factorial) =
      ∑ p ∈ D_l,
        n.factorial / ∏ i ∈ Finset.Icc 2 l, (i.factorial) ^ ((uRuns p.1.toList).count i) := by
    refine Finset.sum_bij (fun w hw ↦
        weaklyIncreasingParkingEquivDyckWord n ⟨w, (Finset.mem_filter.mp hw).1⟩)
      (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val
        ((weaklyIncreasingParkingEquivDyckWord n).injective h)) (fun p hp ↦ ?_) (fun w hw ↦ ?_)
    · rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _,
        (hasLimitedPreferences_iff_forall_mem_uRuns_le l n ⟨w, hw.1⟩).mp hw.2⟩
    · let w := (weaklyIncreasingParkingEquivDyckWord n).symm p
      have hw2 : HasLimitedPreferences l w.1 := by
        rw [hasLimitedPreferences_iff_forall_mem_uRuns_le l n w,
          congrArg Subtype.val ((weaklyIncreasingParkingEquivDyckWord n).apply_symm_apply p)]
        exact (Finset.mem_filter.mp hp).2
      exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw2⟩,
        (weaklyIncreasingParkingEquivDyckWord n).apply_symm_apply p⟩
    · rw [Finset.mem_filter] at hw
      rw [prod_factorial_occupationCount_eq (fun j ↦ (hasLimitedPreferences_def l w ▸ hw.2) j) _
        (uRuns_weaklyIncreasingParkingEquivDyckWord n ⟨w, hw.1⟩)]
  rw [hA_card, hC_eq_W, hW_eq_D,
    ← Finset.sum_fiberwise_of_maps_to (s := D_l) (t := dyckRunTuples l n)
      (g := fun p ↦ runCountTuple l p.1) (fun p _ ↦ runCountTuple_mem_dyckRunTuples l n p.1 p.2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hconst : ∀ p ∈ D_l.filter (fun p ↦ runCountTuple l p.1 = k),
      n.factorial / ∏ i ∈ Finset.Icc 2 l, (i.factorial) ^ ((uRuns p.1.toList).count i) =
        n.factorial / ∏ i ∈ Finset.Icc 2 l, (i.factorial) ^ (k i) := fun p hp ↦ by
    congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
    simpa [runCountTuple, hi] using congrArg (fun m ↦ (i.factorial) ^ m)
      (congrFun (Finset.mem_filter.mp hp).2 i)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  dsimp only [D_l]; rw [dyckRunCount_eq_card_fiber l n (mem_dyckRunTuples.mp hk).1]

/-- Divided-by-`n!` version of the finite multinomial formula from Theorem `\ref{thm:Pell}`,
using `Combinatorics.card_filter_occupationCount_eq`. -/
theorem avoidingCount_patOnes_div_factorial_eq_sum {R : Type*} [Field R] [CharZero R]
    (l n : ℕ) :
    (avoidingCount n {patOnes l} : R) / (n.factorial : R) =
      ∑ k ∈ dyckRunTuples l n,
        (dyckRunCount l n k : R) / ∏ i ∈ Finset.Icc 2 l, ((i.factorial : R) ^ (k i)) := by
  classical
  rw [avoidingCount_patOnes_eq_sum]; push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hn_ne : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let D : ℕ := ∏ i ∈ Finset.Icc 2 l, (i.factorial) ^ (k i)
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ pow_pos (Nat.factorial_pos i) _
  have hD_ne : (D : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD_pos)
  have hD_cast : (∏ i ∈ Finset.Icc 2 l, ((i.factorial : R) ^ (k i))) = (D : R) := by
    push_cast [D]; rfl
  rw [hD_cast]
  by_cases hcnt : dyckRunCount l n k = 0
  · simp [hcnt]
  · rw [dyckRunCount_eq_card_filter] at hcnt
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcnt)
    rw [Finset.mem_filter] at hp
    let x := (weaklyIncreasingParkingEquivDyckWord n).symm p
    let c := occupationCount x.1
    have hpx : (weaklyIncreasingParkingEquivDyckWord n x).1 = p.1 :=
      congrArg Subtype.val ((weaklyIncreasingParkingEquivDyckWord n).apply_symm_apply p)
    have hbound : ∀ j : Fin n, c j ≤ l := fun j ↦
      (hasLimitedPreferences_def l x.1 ▸
        (hasLimitedPreferences_iff_forall_mem_uRuns_le l n x).mpr (hpx ▸ hp.2.1)) j
    have hprod : (c.prod fun _ m ↦ m.factorial) = D := by
      rw [prod_factorial_occupationCount_eq hbound p.1
        (hpx ▸ uRuns_weaklyIncreasingParkingEquivDyckWord n x)]
      exact Finset.prod_congr rfl fun i hi ↦ by rw [hp.2.2 i hi]
    have hmul : (Finset.univ.filter fun y : Fin n → Fin n ↦ occupationCount y = c).card * D =
        n.factorial := hprod ▸ card_filter_occupationCount_eq c (degree_occupationCount x.1)
    have hdiv_cast : ((n.factorial / D : ℕ) : R) = (n.factorial : R) / (D : R) := by
      rw [← hmul, Nat.mul_div_cancel _ hD_pos]; push_cast; field_simp
    rw [hdiv_cast]; field_simp

end MultinomialFormula

/-! ### Motzkin paths and `dyckDoubleCount` (Remark `\ref{rem: motzkin}`) -/

section MotzkinBijection

private def motzkinStepToCount : MotzkinStep → ℕ
  | .up => 2
  | .level => 1
  | .down => 0

private def motzkinStepOfCount : ℕ → MotzkinStep
  | 2 => .up
  | 1 => .level
  | _ => .down

private def motzkinPrefOK (acc : ℕ) (ms : List MotzkinStep) : Prop :=
  ∀ i, (ms.take i).count .down ≤ acc + (ms.take i).count .up

private theorem motzkinPrefOK_cons (acc : ℕ) (s : MotzkinStep) (t : List MotzkinStep) :
    motzkinPrefOK acc (s :: t) ↔ match s with
      | .up => motzkinPrefOK (acc + 1) t
      | .level => motzkinPrefOK acc t
      | .down => 1 ≤ acc ∧ motzkinPrefOK (acc - 1) t := by
  cases s with
  | up => refine ⟨fun h i ↦ by have := h (i + 1); simp at this; omega,
      fun h i ↦ by cases i with | zero => simp | succ i' => have := h i'; simp; omega⟩
  | level => refine ⟨fun h i ↦ by simpa using h (i + 1),
      fun h i ↦ by cases i with | zero => simp | succ i' => simpa using h i'⟩
  | down => exact ⟨fun h ↦ ⟨by simpa using h 1, fun i ↦ by have := h (i + 1); simp at this; omega⟩,
      fun ⟨_, h⟩ i ↦ by cases i with | zero => simp | succ i' => have := h i'; simp; omega⟩

private theorem dyckPrefOK_cons_U (acc : ℕ) (t : List DyckStep) :
    dyckPrefOK acc (U :: t) ↔ dyckPrefOK (acc + 1) t :=
  ⟨fun h i ↦ by have := h (i + 1); simp at this; omega,
    fun h i ↦ by cases i with | zero => simp | succ i' => have := h i'; simp; omega⟩

private theorem dyckPrefOK_cons_D (acc : ℕ) (t : List DyckStep) :
    dyckPrefOK acc (D :: t) ↔ 1 ≤ acc ∧ dyckPrefOK (acc - 1) t :=
  ⟨fun h ↦ ⟨by simpa using h 1, fun i ↦ by have := h (i + 1); simp at this; omega⟩,
    fun ⟨_, h⟩ i ↦ by cases i with | zero => simp | succ i' => have := h i'; simp; omega⟩

private def listOfMotzkinPath : ∀ {p j l : ℕ}, MotzkinPath p j l → List MotzkinStep
  | _, _, _, .nil _ => []
  | _, _, _, .cons s _ tail => s :: listOfMotzkinPath tail

private theorem listOfMotzkinPath_eq_ofFn :
    ∀ {p j l : ℕ} (ω : MotzkinPath p j l), listOfMotzkinPath ω = List.ofFn ω.step
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ _ tail => by
    rw [listOfMotzkinPath, listOfMotzkinPath_eq_ofFn tail, List.ofFn_succ]; rfl

private theorem listOfMotzkinPath_invariants :
    ∀ {p j l : ℕ} (ω : MotzkinPath p j l),
      motzkinPrefOK j (listOfMotzkinPath ω) ∧
        j + (listOfMotzkinPath ω).count .up = (listOfMotzkinPath ω).count .down + l
  | _, j, _, .nil _ => ⟨fun _ ↦ by simp [listOfMotzkinPath], by simp [listOfMotzkinPath]⟩
  | _, j, l, .cons s hs tail => by
    obtain ⟨h1, h2⟩ := listOfMotzkinPath_invariants tail
    rw [listOfMotzkinPath, motzkinPrefOK_cons]
    cases s with
    | up => rw [MotzkinStep.nextHeight?_up] at hs; obtain rfl := Option.some.inj hs
            exact ⟨h1, by simp; omega⟩
    | level => rw [MotzkinStep.nextHeight?_level] at hs; obtain rfl := Option.some.inj hs
               exact ⟨h1, by simp; omega⟩
    | down => cases j with
      | zero => rw [MotzkinStep.nextHeight?_down_zero] at hs; cases hs
      | succ j' => rw [MotzkinStep.nextHeight?_down_succ] at hs; obtain rfl := Option.some.inj hs
                   exact ⟨⟨by omega, by simpa using h1⟩, by simp; omega⟩

private def motzkinPathOfList :
    ∀ (ms : List MotzkinStep) (j l : ℕ),
      motzkinPrefOK j ms → j + ms.count .up = ms.count .down + l → MotzkinPath ms.length j l
  | [], j, l, _, htot => (show j = l by simpa using htot) ▸ MotzkinPath.nil j
  | .up :: rest, j, l, hpref, htot => MotzkinPath.cons .up (MotzkinStep.nextHeight?_up j)
      (motzkinPathOfList rest (j + 1) l ((motzkinPrefOK_cons j .up rest).mp hpref)
        (by simp at htot; omega))
  | .level :: rest, j, l, hpref, htot => MotzkinPath.cons .level (MotzkinStep.nextHeight?_level j)
      (motzkinPathOfList rest j l ((motzkinPrefOK_cons j .level rest).mp hpref)
        (by simpa using htot))
  | .down :: rest, 0, _, hpref, _ =>
    False.elim (by have := ((motzkinPrefOK_cons 0 .down rest).mp hpref).1; omega)
  | .down :: rest, j' + 1, l, hpref, htot =>
    MotzkinPath.cons .down (MotzkinStep.nextHeight?_down_succ j')
      (motzkinPathOfList rest j' l ((motzkinPrefOK_cons (j' + 1) .down rest).mp hpref).2
        (by simp at htot; omega))

private theorem listOfMotzkinPath_motzkinPathOfList :
    ∀ (ms : List MotzkinStep) (j l : ℕ) h1 h2,
      listOfMotzkinPath (motzkinPathOfList ms j l h1 h2) = ms
  | [], j, l, _, h2 => by obtain rfl : j = l := (by simpa using h2); rfl
  | .up :: rest, j, l, h1, h2 => by
    simp [motzkinPathOfList, listOfMotzkinPath, listOfMotzkinPath_motzkinPathOfList]
  | .level :: rest, j, l, h1, h2 => by
    simp [motzkinPathOfList, listOfMotzkinPath, listOfMotzkinPath_motzkinPathOfList]
  | .down :: rest, 0, _, h1, _ =>
    False.elim (by have := ((motzkinPrefOK_cons 0 .down rest).mp h1).1; omega)
  | .down :: rest, j' + 1, l, h1, h2 => by
    simp [motzkinPathOfList, listOfMotzkinPath, listOfMotzkinPath_motzkinPathOfList]

private theorem motzkin_step_cast {m n j l : ℕ} (hm : m = n) (ω : MotzkinPath m j l) (i : Fin n) :
    (hm ▸ ω).step i = ω.step (i.cast hm.symm) := by subst hm; rfl

private theorem listOfMotzkinPath_cast {m n j l : ℕ} (hm : m = n) (ω : MotzkinPath m j l) :
    listOfMotzkinPath (hm ▸ ω) = listOfMotzkinPath ω := by subst hm; rfl

private def motzkinPathEquivList (n : ℕ) :
    MotzkinPath n 0 0 ≃
      { ms : List MotzkinStep // ms.length = n ∧ ms.count .up = ms.count .down ∧
        motzkinPrefOK 0 ms } where
  toFun ω :=
    let h := listOfMotzkinPath_invariants ω
    ⟨listOfMotzkinPath ω, by simp [listOfMotzkinPath_eq_ofFn], by simpa using h.2, h.1⟩
  invFun ms := ms.2.1 ▸ motzkinPathOfList ms.1 0 0 ms.2.2.2 (by simpa using ms.2.2.1)
  left_inv ω := by
    apply MotzkinPath.step_injective; funext i
    have hlen : (listOfMotzkinPath ω).length = n := by simp [listOfMotzkinPath_eq_ofFn]
    rw [motzkin_step_cast]
    have hl := congrArg (fun l : List MotzkinStep ↦ l[i.1]?) (listOfMotzkinPath_motzkinPathOfList
      (listOfMotzkinPath ω) 0 0 (listOfMotzkinPath_invariants ω).1
      (by simpa using (listOfMotzkinPath_invariants ω).2))
    conv_lhs at hl => rw [listOfMotzkinPath_eq_ofFn]
    conv_rhs at hl => rw [listOfMotzkinPath_eq_ofFn]
    simpa [hlen] using hl
  right_inv ms := by
    ext1; dsimp only; rw [listOfMotzkinPath_cast, listOfMotzkinPath_motzkinPathOfList]

private theorem sum_motzkinStepToCount_add_down (xs : List MotzkinStep) :
    (xs.map motzkinStepToCount).sum + xs.count .down = xs.length + xs.count .up := by
  induction xs with
  | nil => simp
  | cons s t ih => cases s <;> simp [motzkinStepToCount] <;> omega

private theorem motzkinStep_map_roundtrip {xs : List ℕ} (h : ∀ r ∈ xs, r ≤ 2) :
    (xs.map motzkinStepOfCount).map motzkinStepToCount = xs := by
  rw [List.map_map]; refine (List.map_congr_left fun r hr ↦ ?_).trans (List.map_id xs)
  have := h r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> rfl

private theorem uCountsAux_le_two_of_not_infix {p : DyckWord}
    (hp : ¬ [U, U, U] <:+: p.toList) : ∀ r ∈ uCountsAux 0 p.toList, r ≤ 2 := fun r hr ↦ by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · omega
  · refine (forall_mem_uRuns_le_iff_not_infix_replicate p.toList 2).mpr hp r ?_
    rw [← dyckListOfList_uCountsAux_dyckWord p, uRuns_dyckListOfList, List.mem_filter]
    exact ⟨hr, decide_eq_true hpos⟩

/-- Bijection between Motzkin paths of length `n` starting and ending at height `0` and Dyck
words of semilength `n` avoiding `UUU` (`Remark \ref{rem: motzkin}`), defined by
`F ↦ UD`, `U ↦ UUD`, `D ↦ D`. -/
def motzkinEquivDyckWordNoTripleU (n : ℕ) :
    MotzkinPath n 0 0 ≃
      { p : DyckWord // p.semilength = n ∧ ¬ [U, U, U] <:+: p.toList } :=
  (motzkinPathEquivList n).trans
    { toFun := fun ms ↦
        let xs := ms.1.map motzkinStepToCount
        have hlen : xs.length = n := by simpa [xs] using ms.2.1
        have hsum : xs.sum = n := by
          have := sum_motzkinStepToCount_add_down ms.1; dsimp only [xs]; omega
        have hpref : dyckPrefOK 0 (dyckListOfList xs) :=
          (dyckListOfList_prefix_iff xs 0).mpr fun k hk ↦ by
            have ht := sum_motzkinStepToCount_add_down (ms.1.take (k + 1))
            have hle := ms.2.2.2 (k + 1)
            have htk : (ms.1.take (k + 1)).length = k + 1 := by
              rw [List.length_take, min_eq_left (by simp [xs] at hk; omega)]
            simp only [xs, List.map_take] at ht ⊢; omega
        ⟨⟨dyckListOfList xs, by rw [dyckListOfList_count_U, dyckListOfList_count_D, hsum, hlen],
          fun i ↦ by simpa [dyckPrefOK] using hpref i⟩,
          by rw [DyckWord.semilength_eq_count_D, dyckListOfList_count_D, hlen],
          by change ¬ List.replicate (2 + 1) U <:+: dyckListOfList xs
             rw [← forall_mem_uRuns_le_iff_not_infix_replicate, uRuns_dyckListOfList]
             rintro r hr; rw [List.mem_filter, List.mem_map] at hr
             rcases hr with ⟨⟨s, _, rfl⟩, _⟩; cases s <;> decide⟩
      invFun p :=
        let xs := uCountsAux 0 p.1.toList
        have hlist : dyckListOfList xs = p.1.toList := dyckListOfList_uCountsAux_dyckWord p.1
        let ms := xs.map motzkinStepOfCount
        have hmap : ms.map motzkinStepToCount = xs :=
          motzkinStep_map_roundtrip (uCountsAux_le_two_of_not_infix p.2.2)
        have hsum : (ms.map motzkinStepToCount).sum = n := by
          rw [hmap, ← dyckListOfList_count_U, hlist]; exact p.2.1
        have htot := sum_motzkinStepToCount_add_down ms
        have hms_len : ms.length = n := by
          rw [List.length_map, length_uCountsAux, ← p.1.semilength_eq_count_D, p.2.1]
        have hpref : motzkinPrefOK 0 ms := fun i ↦ by
          have ht := sum_motzkinStepToCount_add_down (ms.take i)
          rcases lt_or_ge i ms.length with hi | hi
          · cases i with
            | zero => simp
            | succ k =>
              have hlen_tk : (ms.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
              have hk' := (dyckListOfList_prefix_iff xs 0).mp
                (fun m ↦ by simpa [dyckPrefOK, hlist] using p.1.count_D_le_count_U m)
                k (by simp [ms] at hi; omega)
              rw [zero_add, ← hmap, ← List.map_take] at hk'; omega
          · rw [List.take_of_length_le hi]; omega
        ⟨ms, hms_len, by omega, hpref⟩
      left_inv ms := by
        ext1; dsimp only; rw [uCountsAux_dyckListOfList, List.map_map]
        exact (List.map_congr_left fun s _ ↦ by cases s <;> rfl).trans (List.map_id ms.1)
      right_inv p := by
        ext1; apply DyckWord.ext; dsimp only
        rw [motzkinStep_map_roundtrip (uCountsAux_le_two_of_not_infix p.2.2),
          dyckListOfList_uCountsAux_dyckWord] }

/-- Explicit step-by-step description of `motzkinEquivDyckWordNoTripleU`:
`F ↦ UD`, `U ↦ UUD`, `D ↦ D`. -/
theorem toList_motzkinEquivDyckWordNoTripleU (n : ℕ) (ω : MotzkinPath n 0 0) :
    (motzkinEquivDyckWordNoTripleU n ω).1.toList =
      (List.ofFn fun t : Fin n ↦
        match ω.step t with
        | .up => [U, U, D]
        | .level => [U, D]
        | .down => [D]).flatten := by
  change dyckListOfList ((listOfMotzkinPath ω).map motzkinStepToCount) = _
  rw [listOfMotzkinPath_eq_ofFn, List.map_ofFn]
  have h : ∀ {m : ℕ} (g : Fin m → MotzkinStep),
      dyckListOfList (List.ofFn (motzkinStepToCount ∘ g)) =
        (List.ofFn fun t : Fin m ↦
          match g t with | .up => [U, U, D] | .level => [U, D] | .down => [D]).flatten := by
    intro m g; induction m with
    | zero => simp [dyckListOfList]
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, dyckListOfList]
      change _ ++ _ :: dyckListOfList (List.ofFn (motzkinStepToCount ∘ fun i ↦ g i.succ)) = _
      rw [ih (fun i ↦ g i.succ)]; cases hs : g 0 <;> simp [motzkinStepToCount, hs]
  exact h ω.step

/-- Under `motzkinEquivDyckWordNoTripleU`, occurrences of `UU` correspond to `.up` steps. -/
theorem count_two_uRuns_motzkinEquiv (n : ℕ) (ω : MotzkinPath n 0 0) :
    (uRuns (motzkinEquivDyckWordNoTripleU n ω).1.toList).count 2 =
      (Finset.univ.filter fun t : Fin n ↦ ω.step t = .up).card := by
  change (uRuns (dyckListOfList ((listOfMotzkinPath ω).map motzkinStepToCount))).count 2 = _
  rw [uRuns_dyckListOfList, count_filter_pos_of_pos (by omega), listOfMotzkinPath_eq_ofFn,
    List.map_ofFn, count_ofFn_eq_card_filter]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  cases ω.step t <;> decide

/-- Example from Remark `\ref{rem: motzkin}`: `UFUDD` maps to `UUDUDUUDDD`. -/
theorem witness_motzkin_UFUDD :
    let ω : MotzkinPath 5 0 0 :=
      .cons .up rfl (.cons .level rfl (.cons .up rfl (.cons .down rfl (.cons .down rfl (.nil 0)))))
    (motzkinEquivDyckWordNoTripleU 5 ω).1.toList = [U, U, D, U, D, U, U, D, D, D] := by
  intro ω; rw [toList_motzkinEquivDyckWordNoTripleU]; decide

/-- The count `dyckDoubleCount n k` equals the number of length-`n` Motzkin paths with `k` `.up`
steps. -/
theorem dyckDoubleCount_eq_card_motzkin (n k : ℕ) :
    dyckDoubleCount n k =
      (Finset.univ.filter fun ω : MotzkinPath n 0 0 ↦
        (Finset.univ.filter fun t : Fin n ↦ ω.step t = .up).card = k).card := by
  classical
  rw [dyckDoubleCount_def]; symm
  refine Finset.card_bij
    (fun ω _ ↦ ⟨(motzkinEquivDyckWordNoTripleU n ω).1, (motzkinEquivDyckWordNoTripleU n ω).2.1⟩)
    (fun ω hω ↦ ?_) (fun _ _ _ _ h ↦ (motzkinEquivDyckWordNoTripleU n).injective
      (Subtype.ext (congrArg (@Subtype.val _ fun p : DyckWord ↦ p.semilength = n) h)))
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact ⟨(forall_mem_uRuns_le_iff_not_infix_replicate _ 2).mpr
      (motzkinEquivDyckWordNoTripleU n ω).2.2, by rw [count_two_uRuns_motzkinEquiv, hω]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hnot := (forall_mem_uRuns_le_iff_not_infix_replicate p.1.toList 2).mp hp.1
    let ω := (motzkinEquivDyckWordNoTripleU n).symm ⟨p.1, p.2, hnot⟩
    have hω_eq : (motzkinEquivDyckWordNoTripleU n ω).1 = p.1 :=
      congrArg Subtype.val ((motzkinEquivDyckWordNoTripleU n).apply_symm_apply ⟨p.1, p.2, hnot⟩)
    exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← count_two_uRuns_motzkinEquiv, hω_eq, hp.2]⟩, Subtype.ext hω_eq⟩

private def maskStep : MotzkinStep → Bool
  | .level => false
  | _ => true

private def dyckStepsOfMotzkin : List MotzkinStep → List DyckStep
  | [] => []
  | .level :: ms => dyckStepsOfMotzkin ms
  | .up :: ms => U :: dyckStepsOfMotzkin ms
  | .down :: ms => D :: dyckStepsOfMotzkin ms

private def mergeSteps : List Bool → List DyckStep → List MotzkinStep
  | [], _ => []
  | false :: bs, q => .level :: mergeSteps bs q
  | true :: bs, U :: q => .up :: mergeSteps bs q
  | true :: bs, D :: q => .down :: mergeSteps bs q
  | true :: _, [] => []

private theorem mask_mergeSteps (bs : List Bool) (q : List DyckStep)
    (h : bs.count true = q.length) : (mergeSteps bs q).map maskStep = bs := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rw [List.count_cons_of_ne (by decide)] at h; simp [mergeSteps, maskStep, ih q h]
    | true => cases q with
      | nil => simp at h
      | cons s q' =>
        rw [List.count_cons_self, List.length_cons] at h
        cases s <;> simp [mergeSteps, maskStep, ih q' (by omega)]

private theorem dyckStepsOfMotzkin_mergeSteps (bs : List Bool) (q : List DyckStep)
    (h : bs.count true = q.length) : dyckStepsOfMotzkin (mergeSteps bs q) = q := by
  induction bs generalizing q with
  | nil => cases q with | nil => rfl | cons _ _ => simp at h
  | cons b bs ih =>
    cases b with
    | false =>
      rw [List.count_cons_of_ne (by decide)] at h; simp [mergeSteps, dyckStepsOfMotzkin, ih q h]
    | true => cases q with
      | nil => simp at h
      | cons s q' =>
        rw [List.count_cons_self, List.length_cons] at h
        cases s <;> simp [mergeSteps, dyckStepsOfMotzkin, ih q' (by omega)]

private theorem mergeSteps_mask (ms : List MotzkinStep) :
    mergeSteps (ms.map maskStep) (dyckStepsOfMotzkin ms) = ms := by
  induction ms with
  | nil => rfl
  | cons s t ih => cases s <;> simp [maskStep, dyckStepsOfMotzkin, mergeSteps, ih]

private theorem dyckStepsOfMotzkin_counts (ms : List MotzkinStep) :
    (dyckStepsOfMotzkin ms).count U = ms.count .up ∧
      (dyckStepsOfMotzkin ms).count D = ms.count .down ∧
      (ms.map maskStep).count true = ms.count .up + ms.count .down := by
  induction ms with
  | nil => simp [dyckStepsOfMotzkin]
  | cons s t ih => cases s <;> simp [dyckStepsOfMotzkin, maskStep] <;> omega

private theorem dyckStepsOfMotzkin_prefix_iff (ms : List MotzkinStep) (acc : ℕ) :
    motzkinPrefOK acc ms ↔ dyckPrefOK acc (dyckStepsOfMotzkin ms) := by
  induction ms generalizing acc with
  | nil => simp [motzkinPrefOK, dyckPrefOK, dyckStepsOfMotzkin]
  | cons s t ih =>
    cases s <;> simp [motzkinPrefOK_cons, dyckPrefOK_cons_U, dyckPrefOK_cons_D,
      dyckStepsOfMotzkin, ih]

private def boolListEquivFinset (n m : ℕ) :
    { bs : List Bool // bs.length = n ∧ bs.count true = m } ≃
      { S : Finset (Fin n) // S.card = m } where
  toFun bs :=
    have hofFn : List.ofFn (fun i : Fin n ↦ bs.1[i.1]'(by rw [bs.2.1]; exact i.isLt)) = bs.1 :=
      List.ext_getElem (by simp [bs.2.1]) fun _ _ _ ↦ by simp
    ⟨Finset.univ.filter fun i : Fin n ↦ bs.1[i.1]'(by rw [bs.2.1]; exact i.isLt) = true, by
      rw [← count_ofFn_eq_card_filter, hofFn, bs.2.2]⟩
  invFun S := ⟨List.ofFn fun i : Fin n ↦ decide (i ∈ S.1), by simp, by
    rw [count_ofFn_eq_card_filter]; convert S.2 using 2; ext i; simp⟩
  left_inv bs := Subtype.ext (List.ext_getElem (by simp [bs.2.1]) fun _ _ _ ↦ by simp)
  right_inv S := Subtype.ext (Finset.ext fun i ↦ by simp)

private def motzkinListUpEquiv (n k : ℕ) :
    { ms : List MotzkinStep // ms.length = n ∧ ms.count .up = ms.count .down ∧
        motzkinPrefOK 0 ms ∧ ms.count .up = k } ≃
      { S : Finset (Fin n) // S.card = 2 * k } × { q : DyckWord // q.semilength = k } :=
  let e1 : { ms : List MotzkinStep // ms.length = n ∧ ms.count .up = ms.count .down ∧
        motzkinPrefOK 0 ms ∧ ms.count .up = k } ≃
      { bs : List Bool // bs.length = n ∧ bs.count true = 2 * k } ×
        { q : DyckWord // q.semilength = k } :=
    { toFun := fun ms ↦
        have hcnt := dyckStepsOfMotzkin_counts ms.1
        have hU : (dyckStepsOfMotzkin ms.1).count U = k := by rw [hcnt.1]; exact ms.2.2.2.2
        have hD : (dyckStepsOfMotzkin ms.1).count D = k := by
          rw [hcnt.2.1, ← ms.2.2.1]; exact ms.2.2.2.2
        have hpref := (dyckStepsOfMotzkin_prefix_iff ms.1 0).mp ms.2.2.2.1
        (⟨ms.1.map maskStep, by simp [ms.2.1], by omega⟩,
          ⟨⟨dyckStepsOfMotzkin ms.1, hU.trans hD.symm, by simpa [dyckPrefOK] using hpref⟩, hU⟩)
      invFun := fun p ↦
        have hlen : p.1.1.count true = p.2.1.toList.length := by
          rw [p.1.2.2, ← DyckWord.two_mul_semilength_eq_length, p.2.2]
        let ms := mergeSteps p.1.1 p.2.1.toList
        have hmask := mask_mergeSteps p.1.1 p.2.1.toList hlen
        have hdyck := dyckStepsOfMotzkin_mergeSteps p.1.1 p.2.1.toList hlen
        have hcnt := dyckStepsOfMotzkin_counts ms
        have hqU : (dyckStepsOfMotzkin ms).count U = k := by rw [hdyck]; exact p.2.2
        have hqD : (dyckStepsOfMotzkin ms).count D = k := by
          rw [hdyck, ← p.2.1.count_U_eq_count_D]; exact p.2.2
        have hpref : motzkinPrefOK 0 ms := (dyckStepsOfMotzkin_prefix_iff ms 0).mpr
          (by rw [hdyck]; simpa [dyckPrefOK] using p.2.1.count_D_le_count_U)
        ⟨ms, by rw [← List.length_map (f := maskStep), hmask, p.1.2.1],
          by omega, hpref, by omega⟩
      left_inv := fun ms ↦ Subtype.ext (mergeSteps_mask ms.1)
      right_inv := fun p ↦ by
        have hlen : p.1.1.count true = p.2.1.toList.length := by
          rw [p.1.2.2, ← DyckWord.two_mul_semilength_eq_length, p.2.2]
        exact Prod.ext (Subtype.ext (mask_mergeSteps p.1.1 p.2.1.toList hlen))
          (Subtype.ext (DyckWord.ext (dyckStepsOfMotzkin_mergeSteps p.1.1 p.2.1.toList hlen))) }
  e1.trans (Equiv.prodCongr (boolListEquivFinset n (2 * k)) (Equiv.refl _))

/-- Equation `\eqref{eq: ank}` of Remark `\ref{rem: motzkin}`:
$a_{n, k} = \binom{n}{2k} C_k$. -/
theorem dyckDoubleCount_eq_choose_mul_catalan (n k : ℕ) :
    dyckDoubleCount n k = n.choose (2 * k) * catalan k := by
  rw [dyckDoubleCount_eq_card_motzkin, ← Fintype.card_subtype]
  let e : { ω : MotzkinPath n 0 0 //
        (Finset.univ.filter fun t : Fin n ↦ ω.step t = .up).card = k } ≃
      { ms : List MotzkinStep // ms.length = n ∧ ms.count .up = ms.count .down ∧
        motzkinPrefOK 0 ms ∧ ms.count .up = k } :=
    { toFun := fun ω ↦
        let m := motzkinPathEquivList n ω.1
        have hup : m.1.count .up = (Finset.univ.filter fun t : Fin n ↦ ω.1.step t = .up).card := by
          change (listOfMotzkinPath ω.1).count .up = _
          rw [listOfMotzkinPath_eq_ofFn, count_ofFn_eq_card_filter]
        ⟨m.1, m.2.1, m.2.2.1, m.2.2.2, hup.trans ω.2⟩
      invFun := fun ms ↦
        let ω := (motzkinPathEquivList n).symm ⟨ms.1, ms.2.1, ms.2.2.1, ms.2.2.2.1⟩
        have hm := congrArg Subtype.val
          ((motzkinPathEquivList n).apply_symm_apply ⟨ms.1, ms.2.1, ms.2.2.1, ms.2.2.2.1⟩)
        have hup : (Finset.univ.filter fun t : Fin n ↦ ω.step t = .up).card =
            (motzkinPathEquivList n ω).1.count .up := by
          change _ = (listOfMotzkinPath ω).count .up
          rw [listOfMotzkinPath_eq_ofFn, count_ofFn_eq_card_filter]
        ⟨ω, by rw [hup, hm, ms.2.2.2.2]⟩
      left_inv := fun ω ↦ Subtype.ext ((motzkinPathEquivList n).symm_apply_apply ω.1)
      right_inv := fun ms ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val
          ((motzkinPathEquivList n).apply_symm_apply ⟨ms.1, ms.2.1, ms.2.2.1, ms.2.2.2.1⟩)) }
  rw [Fintype.card_congr (e.trans (motzkinListUpEquiv n k)), Fintype.card_prod,
    DyckWord.card_dyckWord_semilength_eq_catalan k]
  congr 1
  have hcard : Fintype.card { S : Finset (Fin n) // S.card = 2 * k } =
      (Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr
      { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
        invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The `n`-th Motzkin number equals $\sum_{k=0}^{\lfloor n/2 \rfloor} a_{n,k}$. -/
theorem motzkin_eq_sum_dyckDoubleCount (n : ℕ) :
    Nat.motzkin n = ∑ k ∈ Finset.range (n / 2 + 1), dyckDoubleCount n k := by
  rw [Nat.motzkin_eq_sum_choose_mul_catalan]
  exact Finset.sum_congr rfl fun k _ ↦ (dyckDoubleCount_eq_choose_mul_catalan n k).symm

/-- The number of length-`n` Motzkin paths starting and ending at height `0` equals
`Nat.motzkin n`. -/
theorem card_motzkinPath_eq_motzkin (n : ℕ) :
    Fintype.card (MotzkinPath n 0 0) = Nat.motzkin n := by
  rw [motzkin_eq_sum_dyckDoubleCount]
  have hmaps : ∀ ω ∈ (Finset.univ : Finset (MotzkinPath n 0 0)),
      (Finset.univ.filter fun t : Fin n ↦ ω.step t = .up).card ∈ Finset.range (n / 2 + 1) := by
    intro ω _; rw [Finset.mem_range]
    have hms := (listOfMotzkinPath_invariants ω).2
    have hcnt := (dyckStepsOfMotzkin_counts (listOfMotzkinPath ω)).2.2
    have hl : ((listOfMotzkinPath ω).map maskStep).length = n := by
      simp [listOfMotzkinPath_eq_ofFn]
    have hsum : ((listOfMotzkinPath ω).map maskStep).count true ≤ n :=
      List.count_le_length.trans hl.le
    have hup : (Finset.univ.filter fun t : Fin n ↦ ω.step t = .up).card =
        (listOfMotzkinPath ω).count .up := by
      rw [listOfMotzkinPath_eq_ofFn, count_ofFn_eq_card_filter]
    omega
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun k _ ↦ (dyckDoubleCount_eq_card_motzkin n k).symm

end MotzkinBijection

/-! ### Ordered trees and Dyck paths (Remark `\ref{rem: motzkin}`) -/

section OrderedTreeBijection

/-- Every vertex of an ordered tree `t` has at most `l` children. -/
def HasBoundedChildren {α : Type*} (l : ℕ) : OrderedTree α → Prop
  | .node _ cs => cs.length ≤ l ∧ ∀ c ∈ cs, HasBoundedChildren l c

theorem hasBoundedChildren_def {α : Type*} (l : ℕ) (a : α) (cs : List (OrderedTree α)) :
    HasBoundedChildren l (.node a cs) = (cs.length ≤ l ∧ ∀ c ∈ cs, HasBoundedChildren l c) := by
  rw [HasBoundedChildren]

@[simp, grind =]
theorem hasBoundedChildren_node_iff {α : Type*} (l : ℕ) (a : α) (cs : List (OrderedTree α)) :
    HasBoundedChildren l (.node a cs) ↔ cs.length ≤ l ∧ ∀ c ∈ cs, HasBoundedChildren l c := by
  rw [HasBoundedChildren]

theorem hasBoundedChildren_leaf {α : Type*} (l : ℕ) (a : α) :
    HasBoundedChildren l (.node a []) := by
  rw [hasBoundedChildren_node_iff]; exact ⟨Nat.zero_le l, fun _ h ↦ nomatch h⟩

mutual
private def treeChildCountsAux {α : Type*} : OrderedTree α → List ℕ
  | .node _ cs => cs.length :: treeChildCountsListAux cs

private def treeChildCountsListAux {α : Type*} : List (OrderedTree α) → List ℕ
  | [] => []
  | c :: cs => treeChildCountsAux c ++ treeChildCountsListAux cs
end

private theorem treeChildCountsListAux_eq {α : Type*} (cs : List (OrderedTree α)) :
    treeChildCountsListAux cs = (cs.map treeChildCountsAux).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [treeChildCountsListAux, ih]

/-- Pre-order list of vertex child counts of an ordered tree. -/
def treeChildCounts {α : Type*} (t : OrderedTree α) : List ℕ :=
  treeChildCountsAux t

@[simp, grind =]
theorem treeChildCounts_node {α : Type*} (a : α) (cs : List (OrderedTree α)) :
    treeChildCounts (.node a cs) = cs.length :: (cs.map treeChildCounts).flatten := by
  simp only [treeChildCounts, treeChildCountsAux, treeChildCountsListAux_eq]; rfl

theorem treeChildCounts_leaf {α : Type*} (a : α) :
    treeChildCounts (.node a []) = [0] := by
  simp [treeChildCounts_node]

theorem hasBoundedChildren_iff_forall_mem_treeChildCounts {α : Type*} (l : ℕ)
    (t : OrderedTree α) :
    HasBoundedChildren l t ↔ ∀ d ∈ treeChildCounts t, d ≤ l := by
  induction t with
  | node a cs ih =>
    rw [hasBoundedChildren_node_iff, treeChildCounts_node]
    simp only [List.mem_cons, forall_eq_or_imp, List.mem_flatten, List.mem_map]
    refine ⟨fun ⟨hlen, hcs⟩ ↦ ⟨hlen, fun d ⟨_, ⟨c, hc, rfl⟩, hd⟩ ↦
        (ih c hc).mp (hcs c hc) d hd⟩,
      fun ⟨hlen, hcs⟩ ↦ ⟨hlen, fun c hc ↦
        (ih c hc).mpr fun d hd ↦ hcs d ⟨treeChildCounts c, ⟨c, hc, rfl⟩, hd⟩⟩⟩

private def dyckWordToChildren (p : DyckWord) : List (OrderedTree Unit) :=
  if h : p = 0 then []
  else dyckWordToChildren p.insidePart ++ [.node () (dyckWordToChildren p.outsidePart)]
termination_by p.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt h
  · exact DyckWord.semilength_outsidePart_lt h

private theorem dyckWordToChildren_zero : dyckWordToChildren 0 = [] := by
  rw [dyckWordToChildren]; simp

private theorem dyckWordToChildren_ne_zero {p : DyckWord} (hp : p ≠ 0) :
    dyckWordToChildren p =
      dyckWordToChildren p.insidePart ++ [.node () (dyckWordToChildren p.outsidePart)] := by
  conv_lhs => rw [dyckWordToChildren]; simp [hp]

private def dyckWordToOrderedTree (p : DyckWord) : OrderedTree Unit :=
  .node () (dyckWordToChildren p)

mutual
private def orderedTreeToDyckAux : OrderedTree Unit → DyckWord
  | .node _ cs => childrenToDyckAux 0 cs

private def childrenToDyckAux (acc : DyckWord) : List (OrderedTree Unit) → DyckWord
  | [] => acc
  | c :: cs => childrenToDyckAux (acc.nest + orderedTreeToDyckAux c) cs
end

private theorem childrenToDyckAux_append (acc : DyckWord) (cs₁ cs₂ : List (OrderedTree Unit)) :
    childrenToDyckAux acc (cs₁ ++ cs₂) = childrenToDyckAux (childrenToDyckAux acc cs₁) cs₂ := by
  induction cs₁ generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp [childrenToDyckAux, ih]

private theorem childrenToDyckAux_dyckWordToChildren (p : DyckWord) :
    childrenToDyckAux 0 (dyckWordToChildren p) = p := by
  by_cases hp : p = 0
  · subst hp; rw [dyckWordToChildren_zero]; rfl
  · rw [dyckWordToChildren_ne_zero hp, childrenToDyckAux_append,
      childrenToDyckAux_dyckWordToChildren p.insidePart, childrenToDyckAux, childrenToDyckAux]
    change p.insidePart.nest + childrenToDyckAux 0 (dyckWordToChildren p.outsidePart) = p
    rw [childrenToDyckAux_dyckWordToChildren p.outsidePart]
    exact DyckWord.nest_insidePart_add_outsidePart hp
termination_by p.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt hp
  · exact DyckWord.semilength_outsidePart_lt hp

private theorem dyckWordToChildren_childrenToDyckAux :
    ∀ (cs : List (OrderedTree Unit)) (acc : DyckWord),
      (∀ c ∈ cs, dyckWordToOrderedTree (orderedTreeToDyckAux c) = c) →
      dyckWordToChildren (childrenToDyckAux acc cs) = dyckWordToChildren acc ++ cs
  | [], _, _ => by simp [childrenToDyckAux]
  | c :: cs, acc, hcs => by
    rw [childrenToDyckAux, dyckWordToChildren_childrenToDyckAux cs _
      fun d hd ↦ hcs d (List.mem_cons_of_mem c hd)]
    have hne : acc.nest + orderedTreeToDyckAux c ≠ 0 := fun h0 ↦ by
      have hlen := congrArg DyckWord.semilength h0
      simp only [DyckWord.semilength_add, DyckWord.semilength_nest,
        DyckWord.semilength_zero] at hlen; omega
    rw [dyckWordToChildren_ne_zero hne, DyckWord.insidePart_add DyckWord.nest_ne_zero,
      DyckWord.insidePart_nest, DyckWord.outsidePart_add DyckWord.nest_ne_zero,
      DyckWord.outsidePart_nest, zero_add]
    have hc : OrderedTree.node () (dyckWordToChildren (orderedTreeToDyckAux c)) = c :=
      hcs c List.mem_cons_self
    rw [hc, List.append_assoc, List.singleton_append]

private theorem dyckWordToOrderedTree_orderedTreeToDyckAux (t : OrderedTree Unit) :
    dyckWordToOrderedTree (orderedTreeToDyckAux t) = t := by
  induction t with
  | node a cs ih =>
    cases a; rw [dyckWordToOrderedTree, orderedTreeToDyckAux,
      dyckWordToChildren_childrenToDyckAux cs 0 ih, dyckWordToChildren_zero, List.nil_append]

private theorem orderedTreeToDyckAux_dyckWordToOrderedTree (p : DyckWord) :
    orderedTreeToDyckAux (dyckWordToOrderedTree p) = p := by
  rw [dyckWordToOrderedTree, orderedTreeToDyckAux, childrenToDyckAux_dyckWordToChildren]

private theorem semilength_childrenToDyckAux (acc : DyckWord) (cs : List (OrderedTree Unit)) :
    (childrenToDyckAux acc cs).semilength =
      acc.semilength + cs.length + (cs.map fun c ↦ (orderedTreeToDyckAux c).semilength).sum := by
  induction cs generalizing acc with
  | nil => simp [childrenToDyckAux]
  | cons c cs ih =>
    rw [childrenToDyckAux, ih, DyckWord.semilength_add, DyckWord.semilength_nest]
    simp [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem semilength_orderedTreeToDyckAux (t : OrderedTree Unit) :
    (orderedTreeToDyckAux t).semilength + 1 = t.nodeCount := by
  induction t with
  | node a cs ih =>
    rw [orderedTreeToDyckAux, semilength_childrenToDyckAux, DyckWord.semilength_zero, zero_add,
      OrderedTree.nodeCount_node, List.map_congr_left fun c hc ↦ (ih c hc).symm,
      List.sum_map_add]
    have h1 : (cs.map fun _ ↦ (1 : ℕ)).sum = cs.length := by simp
    omega

private theorem uRunsAux_succ_of_pos {m : ℕ} (hm : 1 ≤ m) (l : List DyckStep) :
    uRunsAux (m + 1) l =
      match uRunsAux m l with | [] => [] | a :: t => (a + 1) :: t := by
  induction l generalizing m with
  | nil => rw [uRunsAux_nil, uRunsAux_nil, ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  | cons s rest ih => cases s with
    | U => rw [uRunsAux_U, uRunsAux_U]; exact ih (by omega)
    | D => rw [uRunsAux_D, uRunsAux_D, ite_eq_right_iff.mpr (fun _ ↦ by omega),
        ite_eq_right_iff.mpr (fun _ ↦ by omega)]

private theorem uRuns_nest_add (acc B : DyckWord) :
    uRuns (acc.nest + B).toList =
      match uRuns acc.toList with
      | [] => 1 :: uRuns B.toList
      | k :: r => (k + 1) :: (r ++ uRuns B.toList) := by
  change uRuns (acc.nest.toList ++ B.toList) = _
  rw [uRuns_dyckWord_append]
  by_cases hacc : acc = 0
  · subst hacc
    have hnil : (0 : DyckWord).toList = [] := rfl
    have hnest : (0 : DyckWord).nest.toList = [U, D] := rfl
    have hr : uRuns [U, D] = [1] := by
      rw [uRuns_def, uRunsAux_U, uRunsAux_D, uRunsAux_nil]; rfl
    simp [hnil, hnest, hr]
  · have hne : acc.toList ≠ [] := DyckWord.toList_ne_nil.mpr hacc
    have hhead : acc.toList.head hne = U := acc.head_eq_U hne
    have hlast : acc.toList.getLast hne = D := acc.getLast_eq_D hne
    obtain ⟨rest, hrest⟩ : ∃ rest, acc.toList = U :: rest := by
      cases h : acc.toList with
      | nil => exact absurd h hne
      | cons s t => simp only [h, List.head_cons] at hhead; exact ⟨t, by rw [hhead]⟩
    have hdrop : rest ≠ [] := fun hr ↦ by
      simp only [hrest, hr, List.getLast_singleton] at hlast; cases hlast
    have hrest_last : rest = rest.dropLast ++ [D] := by
      have hrl : rest.getLast hdrop = D := by simpa [hrest, List.getLast_cons hdrop] using hlast
      conv_lhs => rw [← List.dropLast_append_getLast hdrop, hrl]
    have hnest_list : acc.nest.toList = ((U :: U :: rest.dropLast) ++ [D]) ++ [D] := by
      change [U] ++ acc.toList ++ [D] = _; rw [hrest, hrest_last]; simp [List.append_assoc]
    have hu_acc : uRuns acc.toList = uRunsAux 1 rest := by rw [uRuns_def, hrest, uRunsAux_U]
    have hu_nest : uRuns acc.nest.toList = uRunsAux 2 rest := by
      rw [uRuns_def, hnest_list, uRunsAux_append_snoc_D]
      have hdd : uRunsAux 0 [D] = [] := by simp [uRunsAux_D, uRunsAux_nil]
      rw [hdd, List.append_nil]; simp only [List.cons_append, uRunsAux_U]; rw [← hrest_last]
    rw [hu_acc, hu_nest, uRunsAux_succ_of_pos (m := 1) le_rfl rest]
    cases hu : uRunsAux 1 rest with
    | nil => exfalso; have hsum := sum_uRunsAux 1 rest; rw [hu] at hsum; simp at hsum; omega
    | cons k r => simp

private theorem uRuns_childrenToDyckAux (cs : List (OrderedTree Unit)) (acc : DyckWord) :
    (acc = 0 → uRuns (childrenToDyckAux 0 cs).toList =
      if cs = [] then []
      else cs.length :: (cs.map fun c ↦ uRuns (orderedTreeToDyckAux c).toList).flatten) ∧
    (∀ k r, uRuns acc.toList = k :: r →
      uRuns (childrenToDyckAux acc cs).toList =
        (k + cs.length) ::
          (r ++ (cs.map fun c ↦ uRuns (orderedTreeToDyckAux c).toList).flatten)) := by
  induction cs generalizing acc with
  | nil =>
    have hnil : (0 : DyckWord).toList = [] := rfl
    exact ⟨fun _ ↦ by simp [childrenToDyckAux, hnil],
      fun k r hkr ↦ by simp [childrenToDyckAux, hkr]⟩
  | cons c cs ih =>
    let acc' := acc.nest + orderedTreeToDyckAux c
    have hih := (ih acc').2
    constructor
    · rintro rfl; rw [childrenToDyckAux]
      have hnil : (0 : DyckWord).toList = [] := rfl
      have hu : uRuns acc'.toList = 1 :: uRuns (orderedTreeToDyckAux c).toList := by
        change uRuns ((0 : DyckWord).nest + orderedTreeToDyckAux c).toList = _
        rw [uRuns_nest_add, hnil, uRuns_nil]
      rw [hih 1 _ hu]; simp [List.length_cons, List.map_cons, List.flatten_cons, Nat.add_comm]
    · intro k r hkr; rw [childrenToDyckAux]
      have hu : uRuns acc'.toList = (k + 1) :: (r ++ uRuns (orderedTreeToDyckAux c).toList) := by
        change uRuns (acc.nest + orderedTreeToDyckAux c).toList = _; rw [uRuns_nest_add, hkr]
      rw [hih (k + 1) _ hu]
      simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
        Nat.add_assoc, Nat.add_comm 1 cs.length]

private theorem uRuns_orderedTreeToDyckAux (t : OrderedTree Unit) :
    uRuns (orderedTreeToDyckAux t).toList =
      (treeChildCounts t).filter (fun r ↦ decide (0 < r)) := by
  induction t with
  | node a cs ih =>
    rw [orderedTreeToDyckAux, (uRuns_childrenToDyckAux cs 0).1 rfl, treeChildCounts_node,
      List.filter_cons]
    cases cs with
    | nil => simp
    | cons c cs' =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, Nat.succ_pos, decide_true,
        List.filter_flatten, List.map_map]
      congr 1; rw [List.map_congr_left fun x hx ↦ ih x hx]; simp [Function.comp_def]

/-- Bijection between `(n + 1)`-vertex ordered trees and Dyck words of semilength `n`
(Remark `\ref{rem: motzkin}`), constructed via `DyckWord.nest`, `DyckWord.insidePart`,
`DyckWord.outsidePart`, and `DyckWord.nest_insidePart_add_outsidePart`. -/
def orderedTreeEquivDyckWord (n : ℕ) :
    { t : OrderedTree Unit // t.nodeCount = n + 1 } ≃ { p : DyckWord // p.semilength = n } where
  toFun t := ⟨orderedTreeToDyckAux t.1, by
    have h := semilength_orderedTreeToDyckAux t.1; rw [t.2] at h; omega⟩
  invFun p := ⟨dyckWordToOrderedTree p.1, by
    have h := semilength_orderedTreeToDyckAux (dyckWordToOrderedTree p.1)
    rw [orderedTreeToDyckAux_dyckWordToOrderedTree, p.2] at h; exact h.symm⟩
  left_inv t := Subtype.ext (dyckWordToOrderedTree_orderedTreeToDyckAux t.1)
  right_inv p := Subtype.ext (orderedTreeToDyckAux_dyckWordToOrderedTree p.1)

/-- Under `orderedTreeEquivDyckWord`, `uRuns` of the Dyck word equals the positive vertex child
counts of the ordered tree. -/
theorem uRuns_orderedTreeEquivDyckWord (n : ℕ)
    (t : { t : OrderedTree Unit // t.nodeCount = n + 1 }) :
    uRuns (orderedTreeEquivDyckWord n t).1.toList =
      (treeChildCounts t.1).filter (fun r ↦ decide (0 < r)) :=
  uRuns_orderedTreeToDyckAux t.1

/-- Every vertex of `t` has at most `l` children iff the corresponding Dyck word avoids
`U^{l+1}` (`Remark \ref{rem: motzkin}`). -/
theorem hasBoundedChildren_iff_not_infix_replicate_U (l n : ℕ)
    (t : { t : OrderedTree Unit // t.nodeCount = n + 1 }) :
    HasBoundedChildren l t.1 ↔
      ¬ List.replicate (l + 1) U <:+: (orderedTreeEquivDyckWord n t).1.toList := by
  rw [← forall_mem_uRuns_le_iff_not_infix_replicate, uRuns_orderedTreeEquivDyckWord,
    hasBoundedChildren_iff_forall_mem_treeChildCounts]
  simp only [List.mem_filter, decide_eq_true_eq, and_imp]
  refine ⟨fun h r hr _ ↦ h r hr, fun h d hd ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · exact Nat.zero_le l
  · exact h d hd hpos

/-- Restricted bijection between `(n + 1)`-vertex ordered trees with out-degree `≤ l` and
`U^{l+1}`-avoiding Dyck words of semilength `n`. -/
def boundedOrderedTreeEquivDyckWord (l n : ℕ) :
    { t : OrderedTree Unit // t.nodeCount = n + 1 ∧ HasBoundedChildren l t } ≃
      { p : DyckWord // p.semilength = n ∧ ¬ List.replicate (l + 1) U <:+: p.toList } :=
  subtypeAndEquiv (orderedTreeEquivDyckWord n) fun t ht ↦
    hasBoundedChildren_iff_not_infix_replicate_U l n ⟨t, ht⟩

/-- The number of `(n + 1)`-vertex ordered trees in which every vertex has at most `l` children
equals the number of `U^{l+1}`-avoiding Dyck words of semilength `n`. -/
theorem natCard_boundedOrderedTrees_eq_sum_dyckRunCount (l n : ℕ) :
    Nat.card { t : OrderedTree Unit // t.nodeCount = n + 1 ∧ HasBoundedChildren l t } =
      ∑ k ∈ dyckRunTuples l n, dyckRunCount l n k := by
  classical
  have h1 := Nat.card_congr (boundedOrderedTreeEquivDyckWord l n)
  let e : { p : DyckWord // p.semilength = n ∧ ¬ List.replicate (l + 1) U <:+: p.toList } ≃
      { p : { p : DyckWord // p.semilength = n } //
        ¬ List.replicate (l + 1) U <:+: p.1.toList } :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩, invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let D_l : Finset { p : DyckWord // p.semilength = n } :=
    Finset.univ.filter fun p ↦ ∀ r ∈ uRuns p.1.toList, r ≤ l
  have h2 : Nat.card
      { p : DyckWord // p.semilength = n ∧ ¬ List.replicate (l + 1) U <:+: p.toList } =
      D_l.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext p; simp [D_l, forall_mem_uRuns_le_iff_not_infix_replicate]
  rw [h1, h2, Finset.card_eq_sum_card_fiberwise (f := fun p ↦ runCountTuple l p.1)
    (t := dyckRunTuples l n) fun p _ ↦ runCountTuple_mem_dyckRunTuples l n p.1 p.2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  dsimp only [D_l]; rw [dyckRunCount_eq_card_fiber l n (mem_dyckRunTuples.mp hk).1]

end OrderedTreeBijection

end Papers.arxiv_2610_02489
