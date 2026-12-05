module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Signotopes, Sign Sequences, Contraction, and Block Partitions

This module formalizes sign sequences, $r$-signotopes, contraction, ordered block partitions,
block signotopes, and basic opposite/4-tuple monotonicity properties from Sections 2 and 3 of
Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.signChanges`, `Papers.arxiv_2604_04097.IsMonotoneSignSeq`:
  adjacent sign-change count and monotonicity, plus the 8-pattern 4-tuple characterization.
* `Papers.arxiv_2604_04097.sortedList`, `Papers.arxiv_2604_04097.omitNth`:
  increasing enumeration and $A^{\lfloor i \rfloor}$.
* `Papers.arxiv_2604_04097.signSeq`, `Papers.arxiv_2604_04097.IsSignotope`:
  sign sequence $\chi(A)$ and $r$-signotopes.
* `Papers.arxiv_2604_04097.contractSignotope`, `Papers.arxiv_2604_04097.IsSignotope.contract`:
  signotope contraction $\chi_{\downarrow F}$.
* `Papers.arxiv_2604_04097.BlockPartition`, `Papers.arxiv_2604_04097.BlockSignotope`,
  `Papers.arxiv_2604_04097.BlockSignotope.opposite`: ordered block partitions and block
  signotopes of rank $r + 1$.

## Source correspondence

* Section 2, lines 118–127: `omitNth`, `signSeq`, `IsSignotope`, `isMonotoneSignSeq_four_iff`.
* Section 3, lines 202 and 241–245: `BlockPartition`, `exampleBlockPartition`,
  `BlockSignotope`, `contractSignotope`, `IsSignotope.contract`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-! ### Sign sequences and monotonicity -/

/-- The number of adjacent sign changes in a list of booleans (`true` representing $+$ and
`false` representing $-$). -/
def signChanges : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a != b then 1 else 0) + signChanges (b :: rest)

@[simp, grind =]
lemma signChanges_nil : signChanges [] = 0 := rfl

@[simp, grind =]
lemma signChanges_singleton (a : Bool) : signChanges [a] = 0 := rfl

@[simp, grind =]
lemma signChanges_cons_cons (a b : Bool) (rest : List Bool) :
    signChanges (a :: b :: rest) = (if a != b then 1 else 0) + signChanges (b :: rest) := rfl

lemma signChanges_cons_same (a : Bool) (rest : List Bool) :
    signChanges (a :: a :: rest) = signChanges (a :: rest) := by
  simp [signChanges]

/-- Prepending a single element never decreases the number of sign changes. -/
lemma signChanges_le_cons (a : Bool) (l : List Bool) :
    signChanges l ≤ signChanges (a :: l) := by
  cases l with
  | nil => simp
  | cons b rest => simp [Nat.le_add_left]

/-- Inserting an element after the head never decreases the number of sign changes. -/
lemma signChanges_cons_le_cons_cons (a b : Bool) (l : List Bool) :
    signChanges (a :: l) ≤ signChanges (a :: b :: l) := by
  cases l with
  | nil => simp
  | cons c rest =>
    simp only [signChanges_cons_cons]
    have htri :
        (if a != c then 1 else 0) ≤ (if a != b then 1 else 0) + (if b != c then 1 else 0) := by
      revert a b c
      decide
    omega

private lemma signChanges_sublist_aux {l₁ l₂ : List Bool} (h : l₁.Sublist l₂) :
    signChanges l₁ ≤ signChanges l₂ ∧
      ∀ a : Bool, signChanges (a :: l₁) ≤ signChanges (a :: l₂) := by
  induction h with
  | slnil => exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  | @cons l₁ l₂ b _ ih =>
    exact ⟨ih.1.trans (signChanges_le_cons b l₂),
      fun a ↦ (ih.2 a).trans (signChanges_cons_le_cons_cons a b l₂)⟩
  | @cons_cons l₁ l₂ b _ ih =>
    refine ⟨ih.2 b, fun a ↦ ?_⟩
    simp only [signChanges_cons_cons]
    exact Nat.add_le_add_left (ih.2 b) _

/-- The number of sign changes is monotone under `List.Sublist`. -/
theorem signChanges_sublist {l₁ l₂ : List Bool} (h : l₁.Sublist l₂) :
    signChanges l₁ ≤ signChanges l₂ :=
  (signChanges_sublist_aux h).1

/-- A boolean sign sequence is monotone if it contains at most one sign change. -/
def IsMonotoneSignSeq (l : List Bool) : Prop :=
  signChanges l ≤ 1

/-- Decidability of `IsMonotoneSignSeq`. -/
instance instDecidableIsMonotoneSignSeq (l : List Bool) : Decidable (IsMonotoneSignSeq l) :=
  inferInstanceAs (Decidable (signChanges l ≤ 1))

/-- Unfolding characterization of `IsMonotoneSignSeq`. -/
@[simp, grind =]
lemma isMonotoneSignSeq_iff (l : List Bool) :
    IsMonotoneSignSeq l ↔ signChanges l ≤ 1 := Iff.rfl

lemma isMonotoneSignSeq_def (l : List Bool) :
    IsMonotoneSignSeq l ↔ signChanges l ≤ 1 := Iff.rfl

lemma isMonotoneSignSeq_nil : IsMonotoneSignSeq [] := by simp [IsMonotoneSignSeq]

lemma isMonotoneSignSeq_singleton (a : Bool) : IsMonotoneSignSeq [a] := by simp [IsMonotoneSignSeq]

lemma isMonotoneSignSeq_pair (a b : Bool) : IsMonotoneSignSeq [a, b] := by revert a b; decide

/-- Constant boolean sequences of any length have zero sign changes. -/
@[simp]
lemma signChanges_replicate (n : ℕ) (b : Bool) :
    signChanges (List.replicate n b) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change signChanges (b :: b :: List.replicate m b) = 0
      rw [signChanges_cons_same]
      exact ih

/-- Any constant boolean sequence is monotone. -/
lemma isMonotoneSignSeq_replicate (n : ℕ) (b : Bool) :
    IsMonotoneSignSeq (List.replicate n b) := by simp [IsMonotoneSignSeq]

/-- Monotonicity of sign sequences is preserved under taking sublists. -/
theorem IsMonotoneSignSeq.sublist {l₁ l₂ : List Bool} (h : l₁.Sublist l₂)
    (hl₂ : IsMonotoneSignSeq l₂) : IsMonotoneSignSeq l₁ :=
  (signChanges_sublist h).trans hl₂

/-- An alternating triple `[a, b, a]` with `a ≠ b` has exactly two sign changes. -/
lemma signChanges_alt_triple {a b : Bool} (hab : a ≠ b) :
    signChanges [a, b, a] = 2 := by revert a b; decide

/-- Any boolean sequence containing an alternating triple `[a, b, a]` (`a ≠ b`) as a sublist is not
monotone. -/
theorem not_isMonotoneSignSeq_of_sublist_alt {a b : Bool} (hab : a ≠ b) {l : List Bool}
    (hsub : [a, b, a].Sublist l) : ¬IsMonotoneSignSeq l := by
  intro hmono
  have h2 : 2 ≤ signChanges l := signChanges_alt_triple hab ▸ signChanges_sublist hsub
  have h1 : signChanges l ≤ 1 := hmono
  omega

private lemma drop_sublist_drop {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    (l.drop j).Sublist (l.drop i) := by
  have h : l.drop j = (l.drop i).drop (j - i) := by rw [List.drop_drop, Nat.add_sub_of_le hij]
  exact h ▸ List.drop_sublist _ _

private lemma cons_getElem_sublist_drop {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length)
    {t : List α} (ht : t.Sublist (l.drop (i + 1))) :
    (l[i] :: t).Sublist (l.drop i) := by
  rw [List.drop_eq_getElem_cons hi]; exact ht.cons_cons _

/-- Three elements at strictly increasing indices `i₁ < i₂ < i₃ < l.length` form a sublist of
`l`. -/
lemma sublist_triple_of_lt_lt {α : Type*} {l : List α} {i₁ i₂ i₃ : ℕ}
    (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) (h₃ : i₃ < l.length) :
    [l[i₁]'(by omega), l[i₂]'(by omega), l[i₃]'h₃].Sublist l := by
  have h3 : [l[i₃]'h₃].Sublist (l.drop i₃) :=
    cons_getElem_sublist_drop h₃ (List.nil_sublist _)
  have h2 : [l[i₂]'(by omega), l[i₃]'h₃].Sublist (l.drop i₂) :=
    cons_getElem_sublist_drop (by omega) (h3.trans (drop_sublist_drop l h₂₃))
  have h1 : [l[i₁]'(by omega), l[i₂]'(by omega), l[i₃]'h₃].Sublist (l.drop i₁) :=
    cons_getElem_sublist_drop (by omega) (h2.trans (drop_sublist_drop l h₁₂))
  exact h1.trans (List.drop_sublist i₁ l)

/-- If a boolean sequence has indices `i₁ < i₂ < i₃` with `l[i₁] ≠ l[i₂]` and `l[i₂] ≠ l[i₃]`,
then it is not a monotone sign sequence. -/
theorem not_isMonotoneSignSeq_of_lt_lt {l : List Bool} {i₁ i₂ i₃ : ℕ}
    (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) (h₃ : i₃ < l.length)
    (hne₁ : l[i₁]'(by omega) ≠ l[i₂]'(by omega))
    (hne₂ : l[i₂]'(by omega) ≠ l[i₃]'h₃) :
    ¬IsMonotoneSignSeq l := by
  have heq : l[i₃]'h₃ = l[i₁]'(by omega) := by
    generalize l[i₁]'(by omega) = a at hne₁
    generalize l[i₂]'(by omega) = b at hne₁ hne₂
    generalize l[i₃]'h₃ = c at hne₂
    revert a b c
    decide
  have hsub := sublist_triple_of_lt_lt h₁₂ h₂₃ h₃
  rw [heq] at hsub
  exact not_isMonotoneSignSeq_of_sublist_alt hne₁ hsub

/-- Characterization of length-4 monotone sign sequences (Section 2, 3-signotope monotonicity
patterns): a sequence `[s₁, s₂, s₃, s₄]` has at most one sign change if and only if
`(s₁, s₂, s₃, s₄)` is one of the 8 valid sign patterns. -/
theorem isMonotoneSignSeq_four_iff (s₁ s₂ s₃ s₄ : Bool) :
    IsMonotoneSignSeq [s₁, s₂, s₃, s₄] ↔
      (s₁, s₂, s₃, s₄) ∈
        ({(false, false, false, false), (false, false, false, true),
          (false, false, true, true), (false, true, true, true),
          (true, true, true, true), (true, true, true, false),
          (true, true, false, false), (true, false, false, false)} :
          Finset (Bool × Bool × Bool × Bool)) := by
  revert s₁ s₂ s₃ s₄
  decide

/-! ### Increasing enumeration and omitting the $i$-th element ($A^{\lfloor i \rfloor}$) -/

/-- The elements of a finite set of natural numbers listed in strictly increasing order. -/
def sortedList (A : Finset ℕ) : List ℕ :=
  A.sort (· ≤ ·)

@[simp, grind =]
lemma length_sortedList (A : Finset ℕ) : (sortedList A).length = #A :=
  Finset.length_sort (· ≤ ·)

@[simp, grind =]
lemma mem_sortedList {A : Finset ℕ} {x : ℕ} : x ∈ sortedList A ↔ x ∈ A :=
  Finset.mem_sort (· ≤ ·)

@[simp]
lemma sortedList_nodup (A : Finset ℕ) : (sortedList A).Nodup :=
  Finset.sort_nodup A (· ≤ ·)

@[simp]
lemma sortedList_toFinset (A : Finset ℕ) : (sortedList A).toFinset = A :=
  Finset.sort_toFinset A (· ≤ ·)

@[simp]
lemma sortedList_empty : sortedList ∅ = [] :=
  Finset.sort_empty (· ≤ ·)

@[simp]
lemma sortedList_singleton (a : ℕ) : sortedList {a} = [a] :=
  Finset.sort_singleton (· ≤ ·) a

/-- The sorted list of `A` is strictly increasing (`List.Pairwise (· < ·)`). -/
lemma pairwise_lt_sortedList (A : Finset ℕ) : (sortedList A).Pairwise (· < ·) :=
  (Finset.sortedLT_sort A).pairwise

/-- Inserting an element strictly smaller than all elements of `A` prepends it to `sortedList A`. -/
lemma sortedList_insert_of_lt {a : ℕ} {A : Finset ℕ} (h : ∀ b ∈ A, a < b) :
    sortedList (insert a A) = a :: sortedList A := by
  have hle : ∀ b ∈ A, a ≤ b := fun b hb ↦ (h b hb).le
  have hnotmem : a ∉ A := fun ha ↦ (h a ha).false
  exact Finset.sort_insert (· ≤ ·) hle hnotmem

/-- Strictly increasing lists whose elements are contained in one another satisfy `List.Sublist`. -/
lemma pairwise_lt_sublist_of_subset {l₁ l₂ : List ℕ}
    (hl₁ : l₁.Pairwise (· < ·)) (hl₂ : l₂.Pairwise (· < ·))
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.Sublist l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact List.Sublist.slnil
    | cons a rest => exact False.elim (List.not_mem_nil (hsub a List.mem_cons_self))
  | cons b l₂' ih =>
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a l₁' =>
      have hl₁_cons := List.pairwise_cons.mp hl₁
      have hl₂_cons := List.pairwise_cons.mp hl₂
      have hab : a = b ∨ a ∈ l₂' := List.mem_cons.mp (hsub a List.mem_cons_self)
      rcases hab with h_eq | ha'
      · subst h_eq
        apply List.Sublist.cons_cons
        refine ih hl₁_cons.2 hl₂_cons.2 (fun x hx ↦ ?_)
        have hax : a < x := hl₁_cons.1 x hx
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with h_xa | hx'
        · exact False.elim (lt_irrefl a (h_xa ▸ hax))
        · exact hx'
      · apply List.Sublist.cons
        refine ih hl₁ hl₂_cons.2 (fun x hx ↦ ?_)
        have hba : b < a := hl₂_cons.1 a ha'
        rcases List.mem_cons.mp hx with h_xa | hx'
        · exact h_xa ▸ ha'
        · have hax : a < x := hl₁_cons.1 x hx'
          rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx')) with h_xb | hx''
          · exact False.elim (lt_asymm hba (h_xb ▸ hax))
          · exact hx''

/-- If `A ⊆ B`, then `sortedList A` is a sublist of `sortedList B`. -/
theorem sortedList_sublist_of_subset {A B : Finset ℕ} (h : A ⊆ B) :
    (sortedList A).Sublist (sortedList B) := by
  refine pairwise_lt_sublist_of_subset (pairwise_lt_sortedList A) (pairwise_lt_sortedList B) ?_
  intro x hx
  rw [mem_sortedList] at hx ⊢
  exact h hx

/-- Explicit formula for `sortedList` on a 2-element set `{a₁, a₂}` with `a₁ < a₂`. -/
lemma sortedList_pair {a₁ a₂ : ℕ} (h₁₂ : a₁ < a₂) :
    sortedList {a₁, a₂} = [a₁, a₂] := by
  rw [sortedList_insert_of_lt, sortedList_singleton]
  simp [h₁₂]

/-- Explicit formula for `sortedList` on a 3-element set `{a₁, a₂, a₃}` with `a₁ < a₂ < a₃`. -/
lemma sortedList_triple {a₁ a₂ a₃ : ℕ} (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) :
    sortedList {a₁, a₂, a₃} = [a₁, a₂, a₃] := by
  rw [sortedList_insert_of_lt, sortedList_pair h₂₃]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨h₁₂, h₁₂.trans h₂₃⟩

/-- Explicit formula for `sortedList` on a 4-element set `{a₁, a₂, a₃, a₄}` with
`a₁ < a₂ < a₃ < a₄`. -/
lemma sortedList_quad {a₁ a₂ a₃ a₄ : ℕ} (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) :
    sortedList {a₁, a₂, a₃, a₄} = [a₁, a₂, a₃, a₄] := by
  rw [sortedList_insert_of_lt, sortedList_triple h₂₃ h₃₄]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨h₁₂, h₁₂.trans h₂₃, (h₁₂.trans h₂₃).trans h₃₄⟩

/-- Explicit formula for `sortedList` on a 5-element set `{a₁, a₂, a₃, a₄, a₅}` with
`a₁ < a₂ < a₃ < a₄ < a₅`. -/
lemma sortedList_quint {a₁ a₂ a₃ a₄ a₅ : ℕ}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) (h₄₅ : a₄ < a₅) :
    sortedList {a₁, a₂, a₃, a₄, a₅} = [a₁, a₂, a₃, a₄, a₅] := by
  rw [sortedList_insert_of_lt, sortedList_quad h₂₃ h₃₄ h₄₅]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨h₁₂, h₁₂.trans h₂₃, (h₁₂.trans h₂₃).trans h₃₄, ((h₁₂.trans h₂₃).trans h₃₄).trans h₄₅⟩

/-- The subset $A^{\lfloor i \rfloor}$ obtained from $A$ by omitting the $i$-th element in
increasing order (0-indexed). -/
def omitNth (A : Finset ℕ) (i : ℕ) : Finset ℕ :=
  ((sortedList A).eraseIdx i).toFinset

lemma omitNth_def (A : Finset ℕ) (i : ℕ) :
    omitNth A i = ((sortedList A).eraseIdx i).toFinset := rfl

private lemma toFinset_eraseIdx_of_nodup {l : List ℕ} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    (l.eraseIdx i).toFinset = l.toFinset.erase (l[i]'hi) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    cases i with
    | zero =>
      simp only [List.eraseIdx_zero, List.toFinset_cons, List.getElem_cons_zero]
      exact (Finset.erase_insert (List.mem_toFinset.not.mpr hl.1)).symm
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.eraseIdx_cons_succ, List.toFinset_cons, List.getElem_cons_succ]
      rw [ih hl.2 hj]
      have hne : a ≠ rest[j]'hj := fun h ↦ hl.1 (h ▸ List.getElem_mem hj)
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
      grind

/-- When `i < #A`, omitting the `i`-th element in increasing order equals erasing
`(sortedList A)[i]` from `A`. -/
lemma omitNth_eq_erase {A : Finset ℕ} {i : ℕ} (hi : i < #A) :
    omitNth A i = A.erase ((sortedList A)[i]'(by simpa using hi)) := by
  rw [omitNth, toFinset_eraseIdx_of_nodup (sortedList_nodup A) (by simpa using hi),
    sortedList_toFinset]

/-- Omitting the $i$-th element always produces a subset of $A$. -/
@[simp]
lemma omitNth_subset (A : Finset ℕ) (i : ℕ) : omitNth A i ⊆ A := by
  intro x hx
  rw [omitNth, List.mem_toFinset] at hx
  have hmem : x ∈ sortedList A := List.mem_of_mem_eraseIdx hx
  rwa [mem_sortedList] at hmem

/-- When `i < #A`, omitting the `i`-th element reduces the cardinality by 1. -/
@[simp]
lemma card_omitNth {A : Finset ℕ} {i : ℕ} (hi : i < #A) :
    #(omitNth A i) = #A - 1 := by
  rw [omitNth_eq_erase hi, Finset.card_erase_of_mem]
  rw [← mem_sortedList]
  exact List.getElem_mem (by simpa using hi)

/-- Concrete example from Section 2, line 118: $\{2, 5, 7, 8\}^{\lfloor 2 \rfloor} = \{2, 7, 8\}$
(where 1-indexed $\lfloor 2 \rfloor$ corresponds to 0-indexed `1`). -/
lemma omitNth_example :
    omitNth ({2, 5, 7, 8} : Finset ℕ) 1 = {2, 7, 8} := by
  have hsort : sortedList ({2, 5, 7, 8} : Finset ℕ) = [2, 5, 7, 8] :=
    sortedList_quad (by decide) (by decide) (by decide)
  rw [omitNth, hsort]
  decide

/-- Explicit evaluations of `omitNth` on a 4-element set `{a₁, a₂, a₃, a₄}` with
`a₁ < a₂ < a₃ < a₄`. -/
lemma omitNth_quad {a₁ a₂ a₃ a₄ : ℕ} (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) :
    omitNth {a₁, a₂, a₃, a₄} 0 = {a₂, a₃, a₄} ∧
    omitNth {a₁, a₂, a₃, a₄} 1 = {a₁, a₃, a₄} ∧
    omitNth {a₁, a₂, a₃, a₄} 2 = {a₁, a₂, a₄} ∧
    omitNth {a₁, a₂, a₃, a₄} 3 = {a₁, a₂, a₃} := by
  have hsort := sortedList_quad h₁₂ h₂₃ h₃₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [omitNth, hsort]

/-- Explicit evaluations of `omitNth` on a 5-element set `{a₁, a₂, a₃, a₄, a₅}` with
`a₁ < a₂ < a₃ < a₄ < a₅`. -/
lemma omitNth_quint {a₁ a₂ a₃ a₄ a₅ : ℕ}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) (h₄₅ : a₄ < a₅) :
    omitNth {a₁, a₂, a₃, a₄, a₅} 0 = {a₂, a₃, a₄, a₅} ∧
    omitNth {a₁, a₂, a₃, a₄, a₅} 1 = {a₁, a₃, a₄, a₅} ∧
    omitNth {a₁, a₂, a₃, a₄, a₅} 2 = {a₁, a₂, a₄, a₅} ∧
    omitNth {a₁, a₂, a₃, a₄, a₅} 3 = {a₁, a₂, a₃, a₅} ∧
    omitNth {a₁, a₂, a₃, a₄, a₅} 4 = {a₁, a₂, a₃, a₄} := by
  have hsort := sortedList_quint h₁₂ h₂₃ h₃₄ h₄₅
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [omitNth, hsort]

/-! ### $r$-Signotopes, restriction, and contraction -/

/-- The sign sequence
$\chi(A) = (\chi(A^{\lfloor 1 \rfloor}), \dots, \chi(A^{\lfloor |A| \rfloor}))$ obtained by
successively omitting each element of $A$ in increasing order and applying $\chi$. -/
def signSeq (χ : Finset ℕ → Bool) (A : Finset ℕ) : List Bool :=
  (List.range #A).map (fun i ↦ χ (omitNth A i))

lemma signSeq_def (χ : Finset ℕ → Bool) (A : Finset ℕ) :
    signSeq χ A = (List.range #A).map (fun i ↦ χ (omitNth A i)) := rfl

@[simp, grind =]
lemma length_signSeq (χ : Finset ℕ → Bool) (A : Finset ℕ) :
    (signSeq χ A).length = #A := by
  simp [signSeq]

/-- The sign sequence `signSeq χ A` equals `(sortedList A).map (fun x ↦ χ (A.erase x))`. -/
theorem signSeq_eq_map_sortedList (χ : Finset ℕ → Bool) (A : Finset ℕ) :
    signSeq χ A = (sortedList A).map (fun x ↦ χ (A.erase x)) := by
  apply List.ext_getElem
  · simp [signSeq]
  · intro i h₁ h₂
    simp only [signSeq, List.getElem_map, List.getElem_range]
    have hi : i < #A := by simpa [signSeq] using h₁
    rw [omitNth_eq_erase hi]

/-- Explicit formula for `signSeq` on a 3-element set `{a₁, a₂, a₃}` with `a₁ < a₂ < a₃`. -/
lemma signSeq_triple (χ : Finset ℕ → Bool) {a₁ a₂ a₃ : ℕ} (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) :
    signSeq χ {a₁, a₂, a₃} = [χ {a₂, a₃}, χ {a₁, a₃}, χ {a₁, a₂}] := by
  have hcard : #({a₁, a₂, a₃} : Finset ℕ) = 3 := by
    rw [← length_sortedList, sortedList_triple h₁₂ h₂₃]; rfl
  rw [signSeq, hcard]
  change [χ (omitNth {a₁, a₂, a₃} 0), χ (omitNth {a₁, a₂, a₃} 1),
    χ (omitNth {a₁, a₂, a₃} 2)] = _
  simp [omitNth, sortedList_triple h₁₂ h₂₃]

/-- Explicit formula for `signSeq` on a 4-element set `{a₁, a₂, a₃, a₄}` with
`a₁ < a₂ < a₃ < a₄`. -/
lemma signSeq_quad (χ : Finset ℕ → Bool) {a₁ a₂ a₃ a₄ : ℕ}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) :
    signSeq χ {a₁, a₂, a₃, a₄} =
      [χ {a₂, a₃, a₄}, χ {a₁, a₃, a₄}, χ {a₁, a₂, a₄}, χ {a₁, a₂, a₃}] := by
  have hcard : #({a₁, a₂, a₃, a₄} : Finset ℕ) = 4 := by
    rw [← length_sortedList, sortedList_quad h₁₂ h₂₃ h₃₄]; rfl
  obtain ⟨h0, h1, h2, h3⟩ := omitNth_quad h₁₂ h₂₃ h₃₄
  rw [signSeq, hcard]
  change [χ (omitNth {a₁, a₂, a₃, a₄} 0), χ (omitNth {a₁, a₂, a₃, a₄} 1),
    χ (omitNth {a₁, a₂, a₃, a₄} 2), χ (omitNth {a₁, a₂, a₃, a₄} 3)] = _
  rw [h0, h1, h2, h3]

/-- Explicit formula for `signSeq` on a 5-element set `{a₁, a₂, a₃, a₄, a₅}` with
`a₁ < a₂ < a₃ < a₄ < a₅`. -/
lemma signSeq_quint (χ : Finset ℕ → Bool) {a₁ a₂ a₃ a₄ a₅ : ℕ}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) (h₄₅ : a₄ < a₅) :
    signSeq χ {a₁, a₂, a₃, a₄, a₅} =
      [χ {a₂, a₃, a₄, a₅}, χ {a₁, a₃, a₄, a₅}, χ {a₁, a₂, a₄, a₅},
       χ {a₁, a₂, a₃, a₅}, χ {a₁, a₂, a₃, a₄}] := by
  have hcard : #({a₁, a₂, a₃, a₄, a₅} : Finset ℕ) = 5 := by
    rw [← length_sortedList, sortedList_quint h₁₂ h₂₃ h₃₄ h₄₅]; rfl
  obtain ⟨h0, h1, h2, h3, h4⟩ := omitNth_quint h₁₂ h₂₃ h₃₄ h₄₅
  rw [signSeq, hcard]
  change [χ (omitNth {a₁, a₂, a₃, a₄, a₅} 0), χ (omitNth {a₁, a₂, a₃, a₄, a₅} 1),
    χ (omitNth {a₁, a₂, a₃, a₄, a₅} 2), χ (omitNth {a₁, a₂, a₃, a₄, a₅} 3),
    χ (omitNth {a₁, a₂, a₃, a₄, a₅} 4)] = _
  rw [h0, h1, h2, h3, h4]

/-- An $r$-signotope on a ground set $U \subseteq \mathbb{N}$ is a sign map
$\chi : \mathrm{Finset}\ \mathbb{N} \to \mathrm{Bool}$ such that for every $(r + 1)$-subset
$A \subseteq U$, the sign sequence $\chi(A)$ has at most one sign change. -/
def IsSignotope (r : ℕ) (U : Finset ℕ) (χ : Finset ℕ → Bool) : Prop :=
  ∀ A ⊆ U, #A = r + 1 → IsMonotoneSignSeq (signSeq χ A)

lemma isSignotope_def (r : ℕ) (U : Finset ℕ) (χ : Finset ℕ → Bool) :
    IsSignotope r U χ ↔ ∀ A ⊆ U, #A = r + 1 → IsMonotoneSignSeq (signSeq χ A) := Iff.rfl

/-- A constant boolean function on subsets is an $r$-signotope on any ground set $U$. -/
lemma isSignotope_const (r : ℕ) (U : Finset ℕ) (b : Bool) :
    IsSignotope r U (fun _ ↦ b) := by
  intro A _ _
  have hrep : signSeq (fun _ ↦ b) A = List.replicate #A b := by
    simp [signSeq, List.map_const']
  rw [hrep]
  exact isMonotoneSignSeq_replicate #A b

/-- Restriction of a signotope to a subset $U' \subseteq U$ of the ground set remains an
$r$-signotope. -/
theorem IsSignotope.mono {r : ℕ} {U' U : Finset ℕ} {χ : Finset ℕ → Bool}
    (hU : U' ⊆ U) (hχ : IsSignotope r U χ) : IsSignotope r U' χ :=
  fun A hAU' hcard ↦ hχ A (hAU'.trans hU) hcard

/-- Contraction $\chi_{\downarrow F}(M) = \chi(M \cup F)$ of a sign map along a fixed subset $F$
(Section 3, lines 241–245). -/
def contractSignotope (χ : Finset ℕ → Bool) (F : Finset ℕ) (M : Finset ℕ) : Bool :=
  χ (M ∪ F)

@[simp, grind =]
lemma contractSignotope_apply (χ : Finset ℕ → Bool) (F M : Finset ℕ) :
    contractSignotope χ F M = χ (M ∪ F) := rfl

/-- When $A$ and $F$ are disjoint, the sign sequence of the contracted sign map
`contractSignotope χ F` on $A$ is a sublist of the sign sequence of $\chi$ on $A \cup F$. -/
theorem signSeq_contractSignotope_sublist (χ : Finset ℕ → Bool) {A F : Finset ℕ}
    (hdisj : Disjoint A F) :
    (signSeq (contractSignotope χ F) A).Sublist (signSeq χ (A ∪ F)) := by
  rw [signSeq_eq_map_sortedList, signSeq_eq_map_sortedList]
  have heq : (sortedList A).map (fun x ↦ contractSignotope χ F (A.erase x)) =
      (sortedList A).map (fun x ↦ χ ((A ∪ F).erase x)) := by
    apply List.map_congr_left
    intro x hx
    rw [mem_sortedList] at hx
    have hxF : x ∉ F := Finset.disjoint_left.mp hdisj hx
    simp only [contractSignotope_apply]
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxF]
  rw [heq]
  exact (sortedList_sublist_of_subset Finset.subset_union_left).map _

/-- Contracting an $(r + |F|)$-signotope on $U$ along $F \subseteq U$ yields an $r$-signotope on any
subset $U' \subseteq U$ disjoint from $F$ (Section 3, Lemma 4 proof, lines 241–245). -/
theorem IsSignotope.contract {r : ℕ} {U U' F : Finset ℕ} {χ : Finset ℕ → Bool}
    (hχ : IsSignotope (r + #F) U χ) (hFU : F ⊆ U) (hU' : U' ⊆ U) (hdisj : Disjoint U' F) :
    IsSignotope r U' (contractSignotope χ F) := by
  intro A hAU' hcard
  have hAF : Disjoint A F := Disjoint.mono_left hAU' hdisj
  have hAUF : A ∪ F ⊆ U := Finset.union_subset (hAU'.trans hU') hFU
  have hcardUF : #(A ∪ F) = r + #F + 1 := by
    rw [Finset.card_union_of_disjoint hAF, hcard]
    omega
  exact IsMonotoneSignSeq.sublist (signSeq_contractSignotope_sublist χ hAF)
    (hχ (A ∪ F) hAUF hcardUF)

/-! ### Block partitions and block signotopes -/

/-- An ordered block partition $C_1 \dot{\cup} \cdots \dot{\cup} C_r$ of a finite subset of
$\mathbb{N}$ into $r$ nonempty blocks such that $c < c'$ for all $c \in C_i$ and $c' \in C_j$
whenever $i < j$ (Section 3, line 202). -/
@[ext]
structure BlockPartition (r : ℕ) where
  /-- The blocks $C_1, \dots, C_r$ of the partition. -/
  blocks : Fin r → Finset ℕ
  /-- Each block is nonempty. -/
  nonempty : ∀ i : Fin r, (blocks i).Nonempty
  /-- Elements of earlier blocks are strictly less than elements of later blocks. -/
  block_lt : ∀ {i j : Fin r}, i < j → ∀ c ∈ blocks i, ∀ c' ∈ blocks j, c < c'

/-- Distinct blocks of a `BlockPartition` are disjoint. -/
theorem BlockPartition.disjoint {r : ℕ} (P : BlockPartition r) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (P.blocks i) (P.blocks j) := by
  rw [Finset.disjoint_left]
  intro c hci hcj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact lt_irrefl c (P.block_lt hlt c hci c hcj)
  · exact hij rfl
  · exact lt_irrefl c (P.block_lt hgt c hcj c hci)

/-- The blocks of a `BlockPartition` are pairwise disjoint. -/
theorem BlockPartition.pairwiseDisjoint {r : ℕ} (P : BlockPartition r) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) P.blocks :=
  fun _ _ _ _ hij ↦ P.disjoint hij

/-- The ground set $C_1 \cup \cdots \cup C_r$ of a block partition. -/
def BlockPartition.groundSet {r : ℕ} (P : BlockPartition r) : Finset ℕ :=
  Finset.univ.biUnion P.blocks

@[simp, grind =]
lemma BlockPartition.mem_groundSet {r : ℕ} (P : BlockPartition r) {x : ℕ} :
    x ∈ P.groundSet ↔ ∃ i : Fin r, x ∈ P.blocks i := by
  simp [BlockPartition.groundSet]

lemma BlockPartition.subset_groundSet {r : ℕ} (P : BlockPartition r) (i : Fin r) :
    P.blocks i ⊆ P.groundSet :=
  Finset.subset_biUnion_of_mem P.blocks (Finset.mem_univ i)

/-- The cardinality of the ground set of a block partition is the sum of the block sizes. -/
lemma BlockPartition.card_groundSet {r : ℕ} (P : BlockPartition r) :
    #P.groundSet = ∑ i : Fin r, #(P.blocks i) :=
  Finset.card_biUnion (fun _ _ _ _ hij ↦ P.disjoint hij)

/-- The concrete block partition $(\{1, 2\}, \{3, 4, 5\}, \{6, 7\})$ of $\{1, \dots, 7\}$ from
Section 3, line 202. -/
def exampleBlockPartition : BlockPartition 3 where
  blocks := fun
    | ⟨0, _⟩ => {1, 2}
    | ⟨1, _⟩ => {3, 4, 5}
    | ⟨2, _⟩ => {6, 7}
  nonempty := by decide
  block_lt := by decide

@[simp]
lemma exampleBlockPartition_groundSet :
    exampleBlockPartition.groundSet = {1, 2, 3, 4, 5, 6, 7} := by
  ext x
  simp only [BlockPartition.mem_groundSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, hx⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ => simp [exampleBlockPartition] at hx; omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    <;> first
      | exact ⟨⟨0, by decide⟩, by decide⟩
      | exact ⟨⟨1, by decide⟩, by decide⟩
      | exact ⟨⟨2, by decide⟩, by decide⟩

/-- A block signotope of rank $r + 1$ consists of a block partition $C_1 \dot{\cup} \cdots
\dot{\cup} C_r$ together with an $(r + 1)$-signotope $\chi$ on its ground set
$C_1 \cup \cdots \cup C_r$ (Section 3, line 202). -/
@[ext]
structure BlockSignotope (r : ℕ) extends BlockPartition r where
  /-- The sign map on $(r + 1)$-subsets. -/
  chi : Finset ℕ → Bool
  /-- The sign map is an $(r + 1)$-signotope on the ground set $C_1 \cup \cdots \cup C_r$. -/
  isSignotope : IsSignotope (r + 1) toBlockPartition.groundSet chi

/-- Constant block signotope on any block partition $P$, with constant sign $b$. -/
def constBlockSignotope {r : ℕ} (P : BlockPartition r) (b : Bool) : BlockSignotope r where
  toBlockPartition := P
  chi := fun _ ↦ b
  isSignotope := isSignotope_const (r + 1) P.groundSet b

@[simp, grind =]
lemma constBlockSignotope_chi {r : ℕ} (P : BlockPartition r) (b : Bool) (A : Finset ℕ) :
    (constBlockSignotope P b).chi A = b := rfl


/-! ### Opposite signotopes, rank-3 block signotopes, and Section 2 arrangement signotopes -/

/-- Negating a boolean sign sequence preserves the number of adjacent sign changes. -/
@[simp] theorem signChanges_map_not (l : List Bool) :
    signChanges (l.map Bool.not) = signChanges l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      change (if ((!a) != (!b)) then 1 else 0) + signChanges ((b :: tail).map Bool.not) =
        (if (a != b) then 1 else 0) + signChanges (b :: tail)
      rw [ih]; cases a <;> cases b <;> rfl

/-- Negating all signs of an $r$-signotope $\chi$ yields the opposite $r$-signotope $!\chi$. -/
theorem IsSignotope.not {r : ℕ} {U : Finset ℕ} {χ : Finset ℕ → Bool}
    (hχ : IsSignotope r U χ) : IsSignotope r U (fun A ↦ !χ A) := by
  intro A hAU hcard
  have hmap : signSeq (fun S ↦ !χ S) A = (signSeq χ A).map Bool.not := by
    simp [signSeq, List.map_map]
  rw [isMonotoneSignSeq_iff, hmap, signChanges_map_not]; exact hχ A hAU hcard

/-- The opposite block signotope $B.\mathrm{opposite}$ obtained by negating all signs of $B.\chi$.
-/
def BlockSignotope.opposite {r : ℕ} (B : BlockSignotope r) : BlockSignotope r where
  toBlockPartition := B.toBlockPartition
  chi A := !B.chi A
  isSignotope := B.isSignotope.not

@[simp] theorem BlockSignotope.opposite_chi {r : ℕ} (B : BlockSignotope r) (A : Finset ℕ) :
    B.opposite.chi A = !B.chi A := rfl

@[simp] theorem BlockSignotope.opposite_blocks {r : ℕ} (B : BlockSignotope r) (i : Fin r) :
    B.opposite.blocks i = B.blocks i := rfl

private lemma set3_perm_102 (a b c : ℕ) : ({b, a, c} : Finset ℕ) = {a, b, c} :=
  Finset.insert_comm b a {c}
private lemma set3_perm_021 (a b c : ℕ) : ({a, c, b} : Finset ℕ) = {a, b, c} := by
  ext x; simp; tauto
private lemma set3_perm_201 (a b c : ℕ) : ({c, a, b} : Finset ℕ) = {a, b, c} := by
  ext x; simp; tauto
private lemma set3_perm_210 (a b c : ℕ) : ({c, b, a} : Finset ℕ) = {a, b, c} := by
  ext x; simp; tauto

theorem quad_mono_of_blockSignotope (B : BlockSignotope 2) {a₁ a₂ a₃ a₄ : ℕ}
    (h₁ : a₁ ∈ B.groundSet) (h₂ : a₂ ∈ B.groundSet)
    (h₃ : a₃ ∈ B.groundSet) (h₄ : a₄ ∈ B.groundSet)
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) :
    IsMonotoneSignSeq [B.chi {a₂, a₃, a₄}, B.chi {a₁, a₃, a₄},
      B.chi {a₁, a₂, a₄}, B.chi {a₁, a₂, a₃}] := by
  have hsub : ({a₁, a₂, a₃, a₄} : Finset ℕ) ⊆ B.groundSet := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : #({a₁, a₂, a₃, a₄} : Finset ℕ) = 4 := by
    rw [← length_sortedList, sortedList_quad h₁₂ h₂₃ h₃₄]; rfl
  have hmono := B.isSignotope {a₁, a₂, a₃, a₄} hsub hcard
  rwa [signSeq_quad B.chi h₁₂ h₂₃ h₃₄] at hmono

private lemma chi_pair_of_col_row_lt (B : BlockSignotope 2) {i₀ i₁ : Fin 2}
    {x₀ x₁ b c : ℕ} (hx₀ : x₀ ∈ B.blocks i₀) (hx₁B : x₁ ∈ B.blocks i₀)
    (hb : b ∈ B.blocks i₁) (hc : c ∈ B.blocks i₁) (hxlt : x₀ < x₁) (hbc_ne : b ≠ c)
    (hchi_x₀ : B.chi {x₀, b, c} = decide (b < c))
    (hchi_x₁ : B.chi {x₁, b, c} = decide (b < c))
    (hne_chi : B.chi {x₀, x₁, b} ≠ B.chi {x₀, x₁, c}) :
    if i₀ < i₁ then (B.chi {x₀, x₁, b} = false ∧ B.chi {x₀, x₁, c} = true)
    else (i₁ < i₀ → B.chi {x₀, x₁, b} = true ∧ B.chi {x₀, x₁, c} = false) := by
  have hx₀U : x₀ ∈ B.groundSet := B.subset_groundSet i₀ hx₀
  have hx₁U : x₁ ∈ B.groundSet := B.subset_groundSet i₀ hx₁B
  have hbU : b ∈ B.groundSet := B.subset_groundSet i₁ hb
  have hcU : c ∈ B.groundSet := B.subset_groundSet i₁ hc
  split_ifs with hij
  · rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
    · have hmono := quad_mono_of_blockSignotope B hx₀U hx₁U hbU hcU
        hxlt (B.block_lt hij x₁ hx₁B b hb) hbc
      rw [hchi_x₁, hchi_x₀, decide_eq_true hbc] at hmono
      generalize B.chi {x₀, x₁, b} = sb at hmono hne_chi
      generalize B.chi {x₀, x₁, c} = sc at hmono hne_chi
      revert sb sc hmono hne_chi; decide
    · have hmono := quad_mono_of_blockSignotope B hx₀U hx₁U hcU hbU
        hxlt (B.block_lt hij x₁ hx₁B c hc) hcb
      rw [set3_perm_021 x₁ b c, set3_perm_021 x₀ b c, hchi_x₁, hchi_x₀,
        decide_eq_false (not_lt_of_gt hcb)] at hmono
      generalize B.chi {x₀, x₁, b} = sb at hmono hne_chi
      generalize B.chi {x₀, x₁, c} = sc at hmono hne_chi
      revert sb sc hmono hne_chi; decide
  · intro hji; rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
    · have hmono := quad_mono_of_blockSignotope B hbU hcU hx₀U hx₁U
        hbc (B.block_lt hji c hc x₀ hx₀) hxlt
      rw [set3_perm_201 x₀ x₁ c, set3_perm_201 x₀ x₁ b,
        ← set3_perm_201 b c x₁, ← set3_perm_201 b c x₀, hchi_x₁, hchi_x₀,
        decide_eq_true hbc] at hmono
      generalize B.chi {x₀, x₁, b} = sb at hmono hne_chi
      generalize B.chi {x₀, x₁, c} = sc at hmono hne_chi
      revert sb sc hmono hne_chi; decide
    · have hmono := quad_mono_of_blockSignotope B hcU hbU hx₀U hx₁U
        hcb (B.block_lt hji b hb x₀ hx₀) hxlt
      rw [set3_perm_201 x₀ x₁ b, set3_perm_201 x₀ x₁ c,
        set3_perm_210 x₁ b c, set3_perm_210 x₀ b c, hchi_x₁, hchi_x₀,
        decide_eq_false (not_lt_of_gt hcb)] at hmono
      generalize B.chi {x₀, x₁, b} = sb at hmono hne_chi
      generalize B.chi {x₀, x₁, c} = sc at hmono hne_chi
      revert sb sc hmono hne_chi; decide

theorem chi_pair_of_col_row (B : BlockSignotope 2) {i₀ i₁ : Fin 2}
    {x₀ x₁ b c : ℕ} (hx₀ : x₀ ∈ B.blocks i₀) (hx₁ : x₁ ∈ B.blocks i₀)
    (hb : b ∈ B.blocks i₁) (hc : c ∈ B.blocks i₁) (hx_ne : x₀ ≠ x₁) (hbc_ne : b ≠ c)
    (hchi_x₀ : B.chi {x₀, b, c} = decide (b < c))
    (hchi_x₁ : B.chi {x₁, b, c} = decide (b < c))
    (hne_chi : B.chi {x₀, x₁, b} ≠ B.chi {x₀, x₁, c}) :
    if i₀ < i₁ then (B.chi {x₀, x₁, b} = false ∧ B.chi {x₀, x₁, c} = true)
    else (i₁ < i₀ → B.chi {x₀, x₁, b} = true ∧ B.chi {x₀, x₁, c} = false) := by
  rcases lt_or_gt_of_ne hx_ne with hxlt | hxgt
  · exact chi_pair_of_col_row_lt B hx₀ hx₁ hb hc hxlt hbc_ne hchi_x₀ hchi_x₁ hne_chi
  · have h := chi_pair_of_col_row_lt B hx₁ hx₀ hb hc hxgt hbc_ne hchi_x₁ hchi_x₀
      (by rwa [set3_perm_102 x₀ x₁ b, set3_perm_102 x₀ x₁ c])
    rwa [set3_perm_102 x₀ x₁ b, set3_perm_102 x₀ x₁ c] at h

end Papers.arxiv_2604_04097
