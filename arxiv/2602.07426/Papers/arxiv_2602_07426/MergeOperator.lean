module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Maximally probable tree topologies with $r$-furcation", arXiv:2602.07426,
   https://arxiv.org/abs/2602.07426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $r$-Merge Operator, Normal Sequences, and Base-$r$ Decomposition

This module formalizes Sections 5.1–5.3 (through Lemma 13) of Emily H. Dickey and Noah A.
Rosenberg, *"Maximally probable tree topologies with $r$-furcation"* (`arXiv:2602.07426`),
together with pointwise monotonicity lemmas for the $r$-merge operator, in Lean with standard
axioms.

## Main declarations

- `insertSorted`, `sortNat`, `mergeStep`, `mergeIter`: the $r$-merge operator $M_r$ and its
  iterates $M_r^i$.
- `IsNormalSeq` (Definition 10): normal sequences of positive integers with respect to $r$.
- `normalSeq_replicate_one`, `IsNormalSeq.mergeStep`, `isNormalSeq_mergeIter_replicate_one`,
  `IsNormalSeq.first_r_props` (Lemma 11).
- `decompK`, `decompJ`, `existsUnique_decomp` (Lemma 12), `existsUnique_decomp_base2`.
- `mergeStep_eq_pow_succ_imp` (Lemma 13).
- `sortNat_sublist_ge`, `sortNat_sublist_le_drop`, `insertSorted_mono_pointwise`,
  `mergeStep_mono_pointwise`, `mergeIter_mono_pointwise`: pointwise monotonicity of sorted weight
  lists under $r$-merges and sub-multiset deletions.

## Source correspondence

- `appendix_paper.tex`:
  - Section 5.1: `mergeStep`, `mergeIter`.
  - Section 5.2: `IsNormalSeq` (Definition 10, `\label{def:normal_seq}`), Lemma 11
    (`\label{lemma:merge_op}`).
  - Section 5.3: Lemma 12 (`\label{lem:10decomp}`), Lemma 13 (`\label{lemma:r_k_only}`).

## Formalization notes

In the remark following Lemma 12 (line 307 of `appendix_paper.tex`), the paper states
$s = \lfloor (r^{p+1} - n)/(r^p - r^{p-1}) \rfloor$ instead of the ceiling
$\lceil (r^{p+1} - n)/(r^p - r^{p-1}) \rceil$ (see also `README.md#formalization-notes`).
None of the formal statements in this module use the erroneous floor formula.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2602_07426

/-! ### 1. Sorted Insertion, Sorting, and the $r$-Merge Operator $M_r$ -/

/-- Insert `x : ℕ` into a list `l : List ℕ` before the first element `≥ x`. -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: insertSorted x l

@[simp] theorem insertSorted_nil (x : ℕ) : insertSorted x [] = [x] := rfl
@[simp] theorem insertSorted_length (x : ℕ) (l : List ℕ) :
    (insertSorted x l).length = l.length + 1 := by
  induction l with | nil => rfl | cons y l ih => dsimp [insertSorted]; split_ifs <;> simp [ih]
@[simp] theorem insertSorted_sum (x : ℕ) (l : List ℕ) :
    (insertSorted x l).sum = x + l.sum := by
  induction l with
  | nil => simp [insertSorted]
  | cons y l ih => dsimp [insertSorted]; split_ifs <;> simp [ih]; ring
@[simp] theorem mem_insertSorted {x y : ℕ} {l : List ℕ} :
    y ∈ insertSorted x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons z l ih =>
    dsimp [insertSorted]; split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

theorem insertSorted_perm (x : ℕ) (l : List ℕ) : (insertSorted x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y l ih =>
    dsimp [insertSorted]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y l)

theorem insertSorted_sorted {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSorted x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y l ih =>
    dsimp [insertSorted]; split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, hl⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans ((List.pairwise_cons.mp hl).1 z hz)
    · rw [List.pairwise_cons]; refine ⟨fun z hz ↦ ?_, ih (List.pairwise_cons.mp hl).2⟩
      rcases mem_insertSorted.mp hz with rfl | hz
      · omega
      · exact (List.pairwise_cons.mp hl).1 z hz

/-- Non-decreasing rearrangement of a list of natural numbers via `List.mergeSort`. -/
def sortNat (l : List ℕ) : List ℕ := l.mergeSort (· ≤ ·)

theorem sortNat_def (l : List ℕ) : sortNat l = l.mergeSort (· ≤ ·) := rfl
@[simp] theorem sortNat_perm (l : List ℕ) : (sortNat l).Perm l := List.mergeSort_perm l _
theorem sortNat_sorted (l : List ℕ) : (sortNat l).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) l
@[simp] theorem sortNat_length (l : List ℕ) : (sortNat l).length = l.length :=
  (sortNat_perm l).length_eq
@[simp] theorem sortNat_sum (l : List ℕ) : (sortNat l).sum = l.sum := (sortNat_perm l).sum_eq
@[simp] theorem mem_sortNat {x : ℕ} {l : List ℕ} : x ∈ sortNat l ↔ x ∈ l :=
  (sortNat_perm l).mem_iff

theorem sortNat_eq_of_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : sortNat l₁ = sortNat l₂ :=
  ((sortNat_perm l₁).trans (h.trans (sortNat_perm l₂).symm)).eq_of_pairwise'
    (sortNat_sorted l₁) (sortNat_sorted l₂)

theorem sortNat_eq_self {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) : sortNat l = l :=
  (sortNat_perm l).eq_of_pairwise' (sortNat_sorted l) hl

theorem insertSorted_eq_sortNat {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    insertSorted x l = sortNat (x :: l) :=
  ((insertSorted_perm x l).trans (sortNat_perm (x :: l)).symm).eq_of_pairwise'
    (insertSorted_sorted hl) (sortNat_sorted _)

theorem take_eq_take_of_min_split {M R : List ℕ} (hMR : ∀ x ∈ M, ∀ y ∈ R, x ≤ y) :
    ((sortNat (M ++ R)).take M.length) = sortNat M ∧
      ((sortNat (M ++ R)).drop M.length) = sortNat R := by
  set S := sortNat M ++ sortNat R
  have hp : (sortNat (M ++ R)).Perm S :=
    (sortNat_perm (M ++ R)).trans ((sortNat_perm M).symm.append (sortNat_perm R).symm)
  have hsort : S.Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨sortNat_sorted M, sortNat_sorted R, fun x hx y hy ↦ ?_⟩
    rw [mem_sortNat] at hx hy
    exact hMR x hx y hy
  have hS : sortNat (M ++ R) = S := hp.eq_of_pairwise' (sortNat_sorted _) hsort
  rw [hS, List.take_left' (sortNat_length M), List.drop_left' (sortNat_length M)]
  exact ⟨rfl, rfl⟩

/-- Single step of the $r$-merge operator $M_r$: replace the first $r$ elements of `σ` by their
sum inserted in non-decreasing order. -/
def mergeStep (r : ℕ) (σ : List ℕ) : List ℕ :=
  insertSorted (σ.take r).sum (σ.drop r)

theorem mergeStep_def (r : ℕ) (σ : List ℕ) :
    mergeStep r σ = insertSorted (σ.take r).sum (σ.drop r) := rfl
@[simp] theorem mergeStep_sum (r : ℕ) (σ : List ℕ) : (mergeStep r σ).sum = σ.sum := by
  rw [mergeStep_def, insertSorted_sum, List.sum_take_add_sum_drop]
@[simp] theorem mergeStep_length (r : ℕ) (σ : List ℕ) :
    (mergeStep r σ).length = σ.length - r + 1 := by
  rw [mergeStep_def, insertSorted_length, List.length_drop]
@[simp] theorem mem_mergeStep {r : ℕ} {σ : List ℕ} {y : ℕ} :
    y ∈ mergeStep r σ ↔ y = (σ.take r).sum ∨ y ∈ σ.drop r := by
  rw [mergeStep_def, mem_insertSorted]
theorem mergeStep_sorted {r : ℕ} {σ : List ℕ} (hσ : σ.Pairwise (· ≤ ·)) :
    (mergeStep r σ).Pairwise (· ≤ ·) :=
  insertSorted_sorted hσ.drop

/-- $i$-fold iterate $M_r^i(\sigma)$ of the $r$-merge operator. -/
def mergeIter (r : ℕ) : ℕ → List ℕ → List ℕ
  | 0, σ => σ
  | i + 1, σ => mergeStep r (mergeIter r i σ)

@[simp] theorem mergeIter_zero (r : ℕ) (σ : List ℕ) : mergeIter r 0 σ = σ := rfl
@[simp] theorem mergeIter_succ (r i : ℕ) (σ : List ℕ) :
    mergeIter r (i + 1) σ = mergeStep r (mergeIter r i σ) := rfl
@[simp] theorem mergeIter_sum (r i : ℕ) (σ : List ℕ) : (mergeIter r i σ).sum = σ.sum := by
  induction i with | zero => rfl | succ i ih => rw [mergeIter_succ, mergeStep_sum, ih]
theorem mergeIter_sorted {r i : ℕ} {σ : List ℕ} (hσ : σ.Pairwise (· ≤ ·)) :
    (mergeIter r i σ).Pairwise (· ≤ ·) := by
  induction i with | zero => exact hσ | succ i ih => exact mergeStep_sorted ih

theorem mergeIter_length {r w i : ℕ} (hr : 1 ≤ r) (hi : i ≤ w) (σ : List ℕ)
    (hσ : σ.length = w * (r - 1) + 1) :
    (mergeIter r i σ).length = (w - i) * (r - 1) + 1 := by
  induction i with
  | zero => simpa using hσ
  | succ i ih =>
    have hiw : i ≤ w := by omega
    have hlen := ih hiw
    rw [mergeIter_succ, mergeStep_length, hlen]
    have hwsub : w - i = (w - (i + 1)) + 1 := by omega
    have h1 : ((w - (i + 1)) + 1) * (r - 1) + 1 = (w - (i + 1)) * (r - 1) + r := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hwsub, h1, Nat.add_sub_cancel]

/-! ### 2. Normal Sequences (Definition 10) and Lemma 11 -/

/-- Boolean decision procedure checking whether `x` is a natural-number power of `r`. -/
noncomputable def isPowOf (r x : ℕ) : Bool := by
  classical exact decide (∃ m : ℕ, x = r ^ m)

@[simp] theorem isPowOf_pow (r m : ℕ) : isPowOf r (r ^ m) = true := by
  classical
  simp only [isPowOf, decide_eq_true_eq]
  exact ⟨m, rfl⟩

theorem isPowOf_def (r x : ℕ) :
    isPowOf r x = @decide (∃ m : ℕ, x = r ^ m) (Classical.propDecidable _) := rfl

theorem isPowOf_eq_true_iff {r x : ℕ} : isPowOf r x = true ↔ ∃ m : ℕ, x = r ^ m := by
  classical
  simp only [isPowOf, decide_eq_true_eq]

theorem isPowOf_eq_false_iff {r x : ℕ} : isPowOf r x = false ↔ ¬ ∃ m : ℕ, x = r ^ m := by
  classical
  simp only [isPowOf, decide_eq_false_iff_not]

theorem not_isPowOf_eq_true_iff {r x : ℕ} :
    ((!isPowOf r x : Bool)) = true ↔ ¬ ∃ m : ℕ, x = r ^ m := by
  have hiff := isPowOf_eq_false_iff (r := r) (x := x)
  cases h : isPowOf r x <;> simp [h] at hiff <;> simp [hiff]

private theorem not_isPowOf_strictBetween {r k x : ℕ} (hk1 : r ^ k < x) (hk2 : x < r ^ (k + 1)) :
    !isPowOf r x = true := by
  refine not_isPowOf_eq_true_iff.mpr ?_
  rintro ⟨m, rfl⟩
  have hr : 1 < r := by
    by_contra h
    have hr1 : r ≤ 1 := by omega
    have hp : r ^ (k + 1) ≤ r ^ k := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with rfl | rfl <;> simp
    omega
  rcases le_or_gt m k with hmk | hmk
  · exact absurd (hk1.trans_le (Nat.pow_le_pow_right (by omega : 0 < r) hmk)) (lt_irrefl _)
  · exact absurd ((Nat.pow_le_pow_right (by omega : 0 < r) hmk).trans_lt hk2) (lt_irrefl _)

/-- Definition 10 (`\label{def:normal_seq}`): a finite non-decreasing list `σ : List ℕ` of
positive integers is *normal* with respect to `r` if there exists `k : ℕ` such that all entries
lie in `[r ^ k, r ^ (k + 1)]` and at most one entry is not a power of `r`. -/
def IsNormalSeq (r : ℕ) (σ : List ℕ) : Prop :=
  σ.Pairwise (· ≤ ·) ∧
    ∃ k : ℕ, (∀ x ∈ σ, r ^ k ≤ x ∧ x ≤ r ^ (k + 1)) ∧
      (σ.filter fun x ↦ !isPowOf r x).length ≤ 1

theorem isNormalSeq_def (r : ℕ) (σ : List ℕ) :
    IsNormalSeq r σ ↔
      σ.Pairwise (· ≤ ·) ∧
        ∃ k : ℕ, (∀ x ∈ σ, r ^ k ≤ x ∧ x ≤ r ^ (k + 1)) ∧
          (σ.filter fun x ↦ !isPowOf r x).length ≤ 1 := Iff.rfl

/-- Lemma 11(1): for any `n` and `r ≥ 2`, the uniform sequence of `n` ones is normal. -/
theorem normalSeq_replicate_one {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    IsNormalSeq r (List.replicate n 1) := by
  refine ⟨List.pairwise_replicate.mpr (by omega), 0, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    simp; omega
  · have hfilt : ((List.replicate n 1).filter fun x ↦ !isPowOf r x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
      have h1 : isPowOf r 1 = true := by simpa using isPowOf_pow r 0
      simp [h1]
    simp only [hfilt, List.length_nil, zero_le]

theorem pairwise_rel_of_take_drop {γ : Type*} {R : γ → γ → Prop} {l : List γ}
    (hl : l.Pairwise R) (r : ℕ) {x y : γ} (hx : x ∈ l.take r) (hy : y ∈ l.drop r) : R x y := by
  have h1 : (l.take r ++ l.drop r).Pairwise R := by rwa [List.take_append_drop]
  exact (List.pairwise_append.mp h1).2.2 x hx y hy

private theorem length_filter_insertSorted {p : ℕ → Bool} (x : ℕ) (l : List ℕ) :
    ((insertSorted x l).filter p).length =
      (if p x then 1 else 0) + (l.filter p).length := by
  rw [(insertSorted_perm x l).filter p |>.length_eq, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private theorem length_filter_drop_le {p : ℕ → Bool} (r : ℕ) (l : List ℕ) :
    ((l.drop r).filter p).length ≤ (l.filter p).length := by
  have h1 : (l.filter p).length = ((l.take r).filter p).length + ((l.drop r).filter p).length := by
    conv_lhs => rw [← List.take_append_drop r l, List.filter_append, List.length_append]
  omega

private theorem two_nonPow_contradiction {σ : List ℕ} {r x y : ℕ}
    (hfilt : (σ.filter fun z ↦ !isPowOf r z).length ≤ 1)
    (hx : x ∈ σ.take r) (hx_np : !isPowOf r x = true)
    (hy : y ∈ σ.drop r) (hy_np : !isPowOf r y = true) : False := by
  have hsplit : (σ.filter fun z ↦ !isPowOf r z).length =
      ((σ.take r).filter fun z ↦ !isPowOf r z).length +
        ((σ.drop r).filter fun z ↦ !isPowOf r z).length := by
    conv_lhs => rw [← List.take_append_drop r σ, List.filter_append, List.length_append]
  have h1 : 1 ≤ ((σ.take r).filter fun z ↦ !isPowOf r z).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, hx_np⟩))
  have h2 : 1 ≤ ((σ.drop r).filter fun z ↦ !isPowOf r z).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hy, hy_np⟩))
  omega

private theorem mem_drop_eq_pow_succ_of_exists_gt {r k : ℕ} {σ : List ℕ}
    (hσ : σ.Pairwise (· ≤ ·))
    (hbound : ∀ x ∈ σ, r ^ k ≤ x ∧ x ≤ r ^ (k + 1))
    (hfilt : (σ.filter fun x ↦ !isPowOf r x).length ≤ 1)
    {x₀ : ℕ} (hx₀_mem : x₀ ∈ σ.take r) (hx₀_gt : r ^ k < x₀)
    {y : ℕ} (hy : y ∈ σ.drop r) : y = r ^ (k + 1) := by
  have hy_mem : y ∈ σ := List.mem_of_mem_drop hy
  have hy_ub : y ≤ r ^ (k + 1) := (hbound y hy_mem).2
  have hx₀_ub : x₀ ≤ r ^ (k + 1) := (hbound x₀ (List.mem_of_mem_take hx₀_mem)).2
  have hxy : x₀ ≤ y := pairwise_rel_of_take_drop hσ r hx₀_mem hy
  by_contra hy_ne
  have hy_lt : y < r ^ (k + 1) := lt_of_le_of_ne hy_ub hy_ne
  have hy_gt : r ^ k < y := lt_of_lt_of_le hx₀_gt hxy
  have hy_np : !isPowOf r y = true := not_isPowOf_strictBetween hy_gt hy_lt
  rcases eq_or_lt_of_le hx₀_ub with rfl | hx₀_lt
  · exact absurd (lt_of_le_of_lt hxy hy_lt) (lt_irrefl _)
  · exact two_nonPow_contradiction hfilt hx₀_mem (not_isPowOf_strictBetween hx₀_gt hx₀_lt) hy hy_np

private theorem sum_take_all_eq {n c : ℕ} :
    ∀ (l : List ℕ), l.length = n → (∀ x ∈ l, x = c) → l.sum = n * c
  | [], hlen, _ => by
    simp only [List.length_nil] at hlen
    subst hlen
    simp
  | x :: l, hlen, hall => by
    simp only [List.length_cons] at hlen
    have hx : x = c := hall x (by simp)
    have hl : ∀ y ∈ l, y = c := fun y hy ↦ hall y (by simp [hy])
    rw [List.sum_cons, sum_take_all_eq l rfl hl, ← hlen, hx, Nat.succ_mul]
    ring

theorem exists_perm_cons_of_mem {γ : Type*} {x : γ} :
    ∀ {l : List γ}, x ∈ l → ∃ u : List γ, l.Perm (x :: u)
  | [], h => absurd h List.not_mem_nil
  | y :: l, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · exact ⟨l, List.Perm.refl _⟩
    · obtain ⟨u, hu⟩ := exists_perm_cons_of_mem hx
      exact ⟨y :: u, (hu.cons y).trans (List.Perm.swap x y u)⟩

private theorem sum_lt_mul_of_exists_lt {b : ℕ} :
    ∀ (l : List ℕ), (∀ x ∈ l, x ≤ b) → (∃ x ∈ l, x < b) → l.sum < l.length * b
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | z :: l, hle, ⟨x, hx, hx_lt⟩ => by
    have hz : z ≤ b := hle z (by simp)
    have hl : ∀ w ∈ l, w ≤ b := fun w hw ↦ hle w (by simp [hw])
    have hsum_le : ∀ m : List ℕ, (∀ w ∈ m, w ≤ b) → m.sum ≤ m.length * b := by
      intro m hm
      induction m with
      | nil => simp
      | cons a m ihm =>
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hm a (by simp)
        have := ihm (fun w hw ↦ hm w (by simp [hw]))
        omega
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.mp hx with rfl | hxl
    · have := hsum_le l hl; omega
    · have := sum_lt_mul_of_exists_lt l hl ⟨x, hxl, hx_lt⟩; omega

private theorem mul_lt_sum_of_exists_gt {a : ℕ} :
    ∀ (l : List ℕ), (∀ x ∈ l, a ≤ x) → (∃ x ∈ l, a < x) → l.length * a < l.sum
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | z :: l, hge, ⟨x, hx, hx_gt⟩ => by
    have hz : a ≤ z := hge z (by simp)
    have hl : ∀ w ∈ l, a ≤ w := fun w hw ↦ hge w (by simp [hw])
    have hsum_ge : ∀ m : List ℕ, (∀ w ∈ m, a ≤ w) → m.length * a ≤ m.sum := by
      intro m hm
      induction m with
      | nil => simp
      | cons u m ihm =>
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hm u (by simp)
        have := ihm (fun w hw ↦ hm w (by simp [hw]))
        omega
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.mp hx with rfl | hxl
    · have := hsum_ge l hl; omega
    · have := mul_lt_sum_of_exists_gt l hl ⟨x, hxl, hx_gt⟩; omega

private theorem sum_take_strict_between {n a b : ℕ} {l : List ℕ}
    (hlen : l.length = n) (hbound : ∀ x ∈ l, a ≤ x ∧ x ≤ b)
    (hlt : ∃ x ∈ l, x < b) (hgt : ∃ y ∈ l, a < y) : n * a < l.sum ∧ l.sum < n * b := by
  rw [← hlen]
  exact ⟨mul_lt_sum_of_exists_gt l (fun x hx ↦ (hbound x hx).1) hgt,
    sum_lt_mul_of_exists_lt l (fun x hx ↦ (hbound x hx).2) hlt⟩

/-- Lemma 11(2): if `σ` is normal with respect to `r` and `r ≤ σ.length`, then `mergeStep r σ`
is also normal with respect to `r`. -/
theorem IsNormalSeq.mergeStep {r : ℕ} {σ : List ℕ} (hr : 2 ≤ r)
    (hσ : IsNormalSeq r σ) (hlen : r ≤ σ.length) :
    IsNormalSeq r (mergeStep r σ) := by
  refine ⟨mergeStep_sorted hσ.1, ?_⟩
  rcases hσ with ⟨hsort, k, hbound, hfilt⟩
  have htake_len : (σ.take r).length = r := List.length_take_of_le hlen
  have htake_bound : ∀ x ∈ σ.take r, r ^ k ≤ x ∧ x ≤ r ^ (k + 1) :=
    fun x hx ↦ hbound x (List.mem_of_mem_take hx)
  by_cases h_all_low : ∀ x ∈ σ.take r, x = r ^ k
  · refine ⟨k, fun y hy ↦ ?_, ?_⟩
    · rcases mem_mergeStep.mp hy with rfl | hy
      · rw [sum_take_all_eq _ htake_len h_all_low, ← pow_succ']
        exact ⟨Nat.pow_le_pow_right (by omega) (Nat.le_succ k), le_rfl⟩
      · exact hbound y (List.mem_of_mem_drop hy)
    · have hsum_pow : (σ.take r).sum = r ^ (k + 1) := by
        rw [sum_take_all_eq _ htake_len h_all_low, ← pow_succ']
      rw [mergeStep_def, length_filter_insertSorted, hsum_pow, isPowOf_pow]
      have hdrop_le := (length_filter_drop_le r σ).trans hfilt
      simpa using hdrop_le
  · push Not at h_all_low
    rcases h_all_low with ⟨x₀, hx₀_mem, hx₀_ne⟩
    have hx₀_gt : r ^ k < x₀ := lt_of_le_of_ne (htake_bound x₀ hx₀_mem).1 hx₀_ne.symm
    have hdrop_eq : ∀ y ∈ σ.drop r, y = r ^ (k + 1) :=
      fun y hy ↦ mem_drop_eq_pow_succ_of_exists_gt hsort hbound hfilt hx₀_mem hx₀_gt hy
    by_cases h_all_high : ∀ x ∈ σ.take r, x = r ^ (k + 1)
    · refine ⟨k + 1, fun y hy ↦ ?_, ?_⟩
      · rcases mem_mergeStep.mp hy with rfl | hy
        · rw [sum_take_all_eq _ htake_len h_all_high, ← pow_succ']
          exact ⟨Nat.pow_le_pow_right (by omega) (Nat.le_succ (k + 1)), le_rfl⟩
        · rw [hdrop_eq y hy]
          exact ⟨le_rfl, Nat.pow_le_pow_right (by omega) (Nat.le_succ (k + 1))⟩
      · have hsum_pow : (σ.take r).sum = r ^ (k + 2) := by
          rw [sum_take_all_eq _ htake_len h_all_high, ← pow_succ']
        rw [mergeStep_def, length_filter_insertSorted, hsum_pow]
        have hdrop_nil : ((σ.drop r).filter fun z ↦ !isPowOf r z) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          rw [hdrop_eq y hy]
          simp [isPowOf_pow]
        simp [hdrop_nil, isPowOf_pow]
    · push Not at h_all_high
      rcases h_all_high with ⟨x₁, hx₁_mem, hx₁_ne⟩
      have hx₁_lt : x₁ < r ^ (k + 1) := lt_of_le_of_ne (htake_bound x₁ hx₁_mem).2 hx₁_ne
      obtain ⟨hs_gt, hs_lt⟩ := sum_take_strict_between htake_len htake_bound
        ⟨x₁, hx₁_mem, hx₁_lt⟩ ⟨x₀, hx₀_mem, hx₀_gt⟩
      have hs_gt' : r ^ (k + 1) < (σ.take r).sum := by rwa [← pow_succ'] at hs_gt
      have hs_lt' : (σ.take r).sum < r ^ (k + 2) := by rwa [← pow_succ'] at hs_lt
      refine ⟨k + 1, fun y hy ↦ ?_, ?_⟩
      · rcases mem_mergeStep.mp hy with rfl | hy
        · exact ⟨le_of_lt hs_gt', le_of_lt hs_lt'⟩
        · rw [hdrop_eq y hy]
          exact ⟨le_rfl, Nat.pow_le_pow_right (by omega) (Nat.le_succ (k + 1))⟩
      · rw [mergeStep_def, length_filter_insertSorted]
        have hdrop_nil : ((σ.drop r).filter fun z ↦ !isPowOf r z) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          rw [hdrop_eq y hy]
          simp [isPowOf_pow]
        rw [hdrop_nil, List.length_nil, add_zero]
        split_ifs <;> omega

theorem isNormalSeq_mergeIter_replicate_one {r w i : ℕ} (hr : 2 ≤ r) (hi : i ≤ w) :
    IsNormalSeq r (mergeIter r i (List.replicate (w * (r - 1) + 1) 1)) := by
  induction i with
  | zero => exact normalSeq_replicate_one hr (w * (r - 1) + 1)
  | succ i ih =>
    have hiw : i ≤ w := by omega
    have hlen : (mergeIter r i (List.replicate (w * (r - 1) + 1) 1)).length =
        (w - i) * (r - 1) + 1 :=
      mergeIter_length (by omega) hiw _ (List.length_replicate)
    have hrlen : r ≤ (mergeIter r i (List.replicate (w * (r - 1) + 1) 1)).length := by
      have : 1 ≤ w - i := by omega
      calc r = 1 * (r - 1) + 1 := by omega
        _ ≤ (w - i) * (r - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right (r - 1) this) 1
        _ = _ := hlen.symm
    exact (ih hiw).mergeStep hr hrlen

/-- Lemma 11(3): for any normal sequence `σ` of length `≥ r` with `r ≥ 2`, at most one of its
first `r` entries is not a power of `r`, and its `r`-th entry is at most `r` times its first
entry. -/
theorem IsNormalSeq.first_r_props {r : ℕ} {σ : List ℕ} (hr : 2 ≤ r)
    (hσ : IsNormalSeq r σ) (hlen : r ≤ σ.length) :
    ((σ.take r).filter fun x ↦ !isPowOf r x).length ≤ 1 ∧
      σ[r - 1]'(by omega) ≤ r * σ[0]'(by omega) := by
  rcases hσ with ⟨_, k, hbound, hfilt⟩
  refine ⟨?_, ?_⟩
  · have h1 : (σ.filter fun x ↦ !isPowOf r x).length =
        ((σ.take r).filter fun x ↦ !isPowOf r x).length +
          ((σ.drop r).filter fun x ↦ !isPowOf r x).length := by
      conv_lhs => rw [← List.take_append_drop r σ, List.filter_append, List.length_append]
    omega
  · have h0 := (hbound (σ[0]'(by omega)) (List.getElem_mem _)).1
    have hr1 := (hbound (σ[r - 1]'(by omega)) (List.getElem_mem _)).2
    calc σ[r - 1]'(by omega) ≤ r ^ (k + 1) := hr1
      _ = r * r ^ k := pow_succ' r k
      _ ≤ r * σ[0]'(by omega) := Nat.mul_le_mul_left r h0

/-- At least `r - 1` of the first `r` entries of a normal sequence `σ` (`r ≤ σ.length`) are
powers of `r`. -/
theorem IsNormalSeq.first_r_pow_count_ge {r : ℕ} {σ : List ℕ} (hr : 2 ≤ r)
    (hσ : IsNormalSeq r σ) (hlen : r ≤ σ.length) :
    r - 1 ≤ ((σ.take r).filter (isPowOf r)).length := by
  have h1 := (hσ.first_r_props hr hlen).1
  have hlen_sum : ((σ.take r).filter (isPowOf r)).length +
      ((σ.take r).filter fun x ↦ !isPowOf r x).length = (σ.take r).length := by
    induction (σ.take r) with
    | nil => simp
    | cons a l ih =>
      by_cases ha : isPowOf r a = true
      · simp [ha]; omega
      · have hfa : isPowOf r a = false := Bool.eq_false_iff.mpr ha
        simp [hfa]; omega
  rw [List.length_take_of_le hlen] at hlen_sum
  omega

/-! ### 3. Base-$r$ Decomposition (Lemma 12) and Pure-Power Merges (Lemma 13) -/

/-- Sequence $k_0 = 0$, $k_p = (q - 1) r^{p - 1}$ ($p \ge 1$) of Lemma 12. -/
def decompK (q r : ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => (q - 1) * r ^ p

/-- Interval width sequence $j_p = k_{p + 1} - k_p$ of Lemma 12. -/
def decompJ (q r p : ℕ) : ℕ :=
  decompK q r (p + 1) - decompK q r p

@[simp] theorem decompK_zero (q r : ℕ) : decompK q r 0 = 0 := rfl
@[simp] theorem decompK_succ (q r p : ℕ) : decompK q r (p + 1) = (q - 1) * r ^ p := rfl

theorem decompJ_zero (q r : ℕ) : decompJ q r 0 = q - 1 := by simp [decompJ]
theorem decompJ_succ (q r p : ℕ) :
    decompJ q r (p + 1) = (q - 1) * r ^ (p + 1) - (q - 1) * r ^ p := rfl

theorem decompK_lt_succ {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (p : ℕ) :
    decompK q r p < decompK q r (p + 1) := by
  cases p with
  | zero => simp; omega
  | succ p =>
    simp only [decompK_succ, pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right (by positivity) (by omega)) (by omega)

theorem decompJ_pos {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (p : ℕ) : 0 < decompJ q r p :=
  Nat.sub_pos_of_lt (decompK_lt_succ hq hr p)

private theorem decomp_identity {q r p s b : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (hsr : s ≤ r) :
    s * decompK q r p + (r - s) * decompK q r (p + 1) + b =
      r * decompK q r p + (r - s) * decompJ q r p + b := by
  have hk : decompK q r p ≤ decompK q r (p + 1) := (decompK_lt_succ hq hr p).le
  have h1 : s * decompK q r p + (r - s) * decompK q r p = r * decompK q r p := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hsr]
  have h2 : (r - s) * decompK q r (p + 1) =
      (r - s) * decompK q r p + (r - s) * decompJ q r p := by
    rw [← Nat.mul_add, decompJ, Nat.add_sub_cancel' hk]
  omega

private theorem decompK_mono {q r a b : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (hab : a ≤ b) :
    decompK q r a ≤ decompK q r b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (decompK_lt_succ hq hr m).le

private theorem exists_interval_decomp {q r n : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    ∃ p : ℕ, r * decompK q r p ≤ n ∧ n < r * decompK q r (p + 1) := by
  induction n with
  | zero => exact ⟨0, by simp [decompK], by simp [decompK]; omega⟩
  | succ n ih =>
    rcases ih with ⟨p, hp1, hp2⟩
    rcases lt_or_ge (n + 1) (r * decompK q r (p + 1)) with hlt | hge
    · exact ⟨p, by omega, hlt⟩
    · refine ⟨p + 1, by omega, ?_⟩
      have hlt' := decompK_lt_succ hq hr (p + 1)
      have := Nat.mul_lt_mul_of_pos_left hlt' (by omega : 0 < r)
      omega

private theorem existsUnique_decomp_unique {q r n p s b p' s' b' : ℕ}
    (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hp_lo : r * decompK q r p ≤ n) (hp_hi : n < r * decompK q r (p + 1))
    (hsr : s ≤ r) (hb : b < decompJ q r p)
    (heq : n = s * decompK q r p + (r - s) * decompK q r (p + 1) + b)
    (hs'1 : 1 ≤ s') (hs'r : s' ≤ r) (hb' : b' < decompJ q r p')
    (heq' : n = s' * decompK q r p' + (r - s') * decompK q r (p' + 1) + b') :
    (p', s', b') = (p, s, b) := by
  have hj_pos : 0 < decompJ q r p := decompJ_pos hq hr p
  have hid := decomp_identity hq hr hs'r (p := p') (b := b')
  have hk' : decompK q r p' ≤ decompK q r (p' + 1) := (decompK_lt_succ hq hr p').le
  have hmul' : r * decompK q r p' + r * decompJ q r p' = r * decompK q r (p' + 1) := by
    rw [← Nat.mul_add, decompJ, Nat.add_sub_cancel' hk']
  have h1 : (r - s') * decompJ q r p' ≤ (r - 1) * decompJ q r p' :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (r - 1) * decompJ q r p' + 1 * decompJ q r p' = r * decompJ q r p' := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  rw [one_mul] at h2
  have hp'_lo : r * decompK q r p' ≤ n := by omega
  have hp'_hi : n < r * decompK q r (p' + 1) := by omega
  have hp'_eq : p' = p := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := decompK_mono hq hr (by omega : p' + 1 ≤ p)
      have := Nat.mul_le_mul_left r hle
      omega
    · have hle := decompK_mono hq hr (by omega : p + 1 ≤ p')
      have := Nat.mul_le_mul_left r hle
      omega
  rcases hp'_eq.symm with rfl
  have hid_s := decomp_identity hq hr hsr (p := p) (b := b)
  have hrem1 : b + decompJ q r p * (r - s) = n - r * decompK q r p := by
    rw [Nat.mul_comm, add_comm]; omega
  have hrem2 : b' + decompJ q r p * (r - s') = n - r * decompK q r p := by
    rw [Nat.mul_comm, add_comm]; omega
  have hdiv1 := (Nat.div_mod_unique hj_pos).mpr ⟨hrem1, hb⟩
  have hdiv2 := (Nat.div_mod_unique hj_pos).mpr ⟨hrem2, hb'⟩
  have hrs_eq : r - s' = r - s := hdiv2.1.symm.trans hdiv1.1
  have hs'_eq : s' = s := by omega
  have hb'_eq : b' = b := hdiv2.2.symm.trans hdiv1.2
  exact Prod.ext rfl (Prod.ext hs'_eq hb'_eq)

/-- Lemma 12 (`\label{lem:10decomp}`): for integers $q, r \ge 2$, every integer $n$ (in particular
$n \ge q$) has a unique decomposition $n = s k_p + (r - s) k_{p + 1} + b$ with $1 \le s \le r$,
$p \ge 0$, and $0 \le b < j_p$. -/
theorem existsUnique_decomp {q r n : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    ∃! triple : ℕ × ℕ × ℕ,
      1 ≤ triple.2.1 ∧ triple.2.1 ≤ r ∧ triple.2.2 < decompJ q r triple.1 ∧
        n = triple.2.1 * decompK q r triple.1 +
          (r - triple.2.1) * decompK q r (triple.1 + 1) + triple.2.2 := by
  obtain ⟨p, hp_lo, hp_hi⟩ := exists_interval_decomp hq hr (n := n)
  have hj_pos : 0 < decompJ q r p := decompJ_pos hq hr p
  have hk_le : decompK q r p ≤ decompK q r (p + 1) := (decompK_lt_succ hq hr p).le
  have hmul : r * decompK q r p + r * decompJ q r p = r * decompK q r (p + 1) := by
    rw [← Nat.mul_add, decompJ, Nat.add_sub_cancel' hk_le]
  have hrem_lt : n - r * decompK q r p < r * decompJ q r p := by omega
  set d := (n - r * decompK q r p) / decompJ q r p
  set b := (n - r * decompK q r p) % decompJ q r p
  have hd_lt : d < r := by
    rw [Nat.div_lt_iff_lt_mul hj_pos]
    simpa [Nat.mul_comm r (decompJ q r p)] using hrem_lt
  have hb_lt : b < decompJ q r p := Nat.mod_lt _ hj_pos
  set s := r - d
  have hs_le : s ≤ r := Nat.sub_le r d
  have hs_ge : 1 ≤ s := by omega
  have hrs_eq : r - s = d := by omega
  have hdm : d * decompJ q r p + b = n - r * decompK q r p := by
    have := Nat.div_add_mod (n - r * decompK q r p) (decompJ q r p)
    rw [Nat.mul_comm] at this
    exact this
  have hne : n = s * decompK q r p + (r - s) * decompK q r (p + 1) + b := by
    rw [decomp_identity hq hr hs_le, hrs_eq, add_assoc, hdm, Nat.add_sub_cancel' hp_lo]
  refine ⟨⟨p, s, b⟩, ⟨hs_ge, hs_le, hb_lt, hne⟩, ?_⟩
  rintro ⟨p', s', b'⟩ ⟨hs'1, hs'r, hb'lt, heq'⟩
  exact existsUnique_decomp_unique hq hr hp_lo hp_hi hs_le hb_lt
    hne hs'1 hs'r hb'lt heq'

/-- Specialization of Lemma 12 to $q = 2$ and $n \ge r$: $n$ has a unique decomposition
$n = s r^{p - 1} + (r - s) r^p + b$ with $p \ge 1$, $1 \le s \le r$, and
$0 \le b < r^p - r^{p - 1}$. -/
theorem existsUnique_decomp_base2 {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    ∃! triple : ℕ × ℕ × ℕ,
      1 ≤ triple.1 ∧ 1 ≤ triple.2.1 ∧ triple.2.1 ≤ r ∧
        triple.2.2 < r ^ triple.1 - r ^ (triple.1 - 1) ∧
        n = triple.2.1 * r ^ (triple.1 - 1) +
          (r - triple.2.1) * r ^ triple.1 + triple.2.2 := by
  obtain ⟨⟨p, s, b⟩, hprop, huniq⟩ :=
    existsUnique_decomp (q := 2) (r := r) (n := n) le_rfl hr
  have hp_pos : 1 ≤ p := by
    by_cases hp0 : p = 0
    · subst hp0
      rcases hprop with ⟨hs1, hsr, hblt, heq⟩
      dsimp only at hs1 hsr hblt heq
      simp only [decompK_zero, decompK_succ, Nat.zero_add, pow_zero, mul_one,
        decompJ_zero] at hblt heq
      have hsub1 : (2 - 1 : ℕ) = 1 := rfl
      rw [hsub1] at hblt heq
      have hb0 : b = 0 := by omega
      subst hb0
      have hmul1 : (r - s) * 1 = r - s := Nat.mul_one _
      rw [hmul1] at heq
      omega
    · omega
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hprop' : 1 ≤ p' + 1 ∧ 1 ≤ s ∧ s ≤ r ∧
      b < r ^ (p' + 1) - r ^ ((p' + 1) - 1) ∧
      n = s * r ^ ((p' + 1) - 1) + (r - s) * r ^ (p' + 1) + b := by
    rcases hprop with ⟨hs1, hsr, hblt, heq⟩
    simp only [Nat.add_sub_cancel]
    refine ⟨by omega, hs1, hsr, ?_, ?_⟩
    · simpa [decompJ, decompK] using hblt
    · simpa [decompK] using heq
  refine ⟨⟨p' + 1, s, b⟩, hprop', ?_⟩
  rintro ⟨q, s', b'⟩ ⟨hq1, hs'1, hs'r, hb'lt, heq'⟩
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hsubq : (q' + 1) - 1 = q' := Nat.add_sub_cancel q' 1
  rw [hsubq] at hb'lt heq'
  have hqprop : 1 ≤ s' ∧ s' ≤ r ∧ b' < decompJ 2 r (q' + 1) ∧
      n = s' * decompK 2 r (q' + 1) + (r - s') * decompK 2 r ((q' + 1) + 1) + b' := by
    refine ⟨hs'1, hs'r, ?_, ?_⟩
    · simpa [decompJ, decompK] using hb'lt
    · simpa [decompK] using heq'
  exact huniq ⟨q' + 1, s', b'⟩ hqprop

/-- Lemma 13 (`\label{lemma:r_k_only}`): in a normal sequence `σ` with `r ≥ 2` and
`r ≤ σ.length`, if the `r` smallest elements sum to `r ^ (k + 1)`, then every one of those `r`
elements equals `r ^ k`. -/
theorem mergeStep_eq_pow_succ_imp {r k : ℕ} {σ : List ℕ} (hr : 2 ≤ r)
    (hσ : IsNormalSeq r σ) (hlen : r ≤ σ.length)
    (hsum : (σ.take r).sum = r ^ (k + 1)) :
    ∀ x ∈ σ.take r, x = r ^ k := by
  rcases hσ with ⟨hsort, p, hbound, hfilt⟩
  have htake_len : (σ.take r).length = r := List.length_take_of_le hlen
  have htake_bound : ∀ x ∈ σ.take r, r ^ p ≤ x ∧ x ≤ r ^ (p + 1) :=
    fun x hx ↦ hbound x (List.mem_of_mem_take hx)
  by_cases h_all_low : ∀ x ∈ σ.take r, x = r ^ p
  · have hpk : r ^ (p + 1) = r ^ (k + 1) := by
      rw [← hsum, sum_take_all_eq _ htake_len h_all_low, ← pow_succ']
    have hp_eq : p = k := by
      have hp1 : p + 1 = k + 1 := (Nat.pow_right_injective (by omega : 1 < r)) hpk
      omega
    subst hp_eq
    exact h_all_low
  · push Not at h_all_low
    rcases h_all_low with ⟨x₀, hx₀_mem, hx₀_ne⟩
    have hx₀_gt : r ^ p < x₀ := lt_of_le_of_ne (htake_bound x₀ hx₀_mem).1 hx₀_ne.symm
    by_cases h_all_high : ∀ x ∈ σ.take r, x = r ^ (p + 1)
    · have hpk : r ^ (p + 2) = r ^ (k + 1) := by
        rw [← hsum, sum_take_all_eq _ htake_len h_all_high, ← pow_succ']
      have hp_eq : p + 1 = k := by
        have hp2 : p + 2 = k + 1 := (Nat.pow_right_injective (by omega : 1 < r)) hpk
        omega
      subst hp_eq
      exact h_all_high
    · push Not at h_all_high
      rcases h_all_high with ⟨x₁, hx₁_mem, hx₁_ne⟩
      have hx₁_lt : x₁ < r ^ (p + 1) := lt_of_le_of_ne (htake_bound x₁ hx₁_mem).2 hx₁_ne
      obtain ⟨hs_gt, hs_lt⟩ := sum_take_strict_between htake_len htake_bound
        ⟨x₁, hx₁_mem, hx₁_lt⟩ ⟨x₀, hx₀_mem, hx₀_gt⟩
      rw [← pow_succ'] at hs_gt hs_lt
      rw [hsum] at hs_gt hs_lt
      have hs_lt'' : r ^ (k + 1) < r ^ (p + 2) := by
        simpa [Nat.add_assoc] using hs_lt
      exfalso
      rcases le_or_gt k p with hkp | hkp
      · have : r ^ (k + 1) ≤ r ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have : r ^ (p + 2) ≤ r ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega

/-! ### 4. Pointwise Monotonicity of Sorted Merge Iterates -/

private theorem insert_right_mono :
    ∀ {A B : List ℕ}, B.Pairwise (· ≤ ·) → List.Forall₂ (· ≤ ·) A B →
      ∀ {x y b : ℕ}, x ≤ y → (∀ z ∈ B, y ≤ z) → y < b →
      List.Forall₂ (· ≤ ·) (x :: A) (insertSorted b B)
  | [], [], _, _, _, _, b, hxy, _, hyb => List.Forall₂.cons (hxy.trans hyb.le) List.Forall₂.nil
  | x₁ :: A₁, y₁ :: B₁, hB, List.Forall₂.cons hxy₁ hAB₁, x, y, b, hxy, hyB, hyb => by
    have hB₁ : B₁.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hB).2
    have hyy₁ : y ≤ y₁ := hyB y₁ (by simp)
    dsimp [insertSorted]
    split_ifs with hby₁
    · exact List.Forall₂.cons (hxy.trans hyb.le) (List.Forall₂.cons hxy₁ hAB₁)
    · exact List.Forall₂.cons (hxy.trans hyy₁)
        (insert_right_mono hB₁ hAB₁ hxy₁ (fun z hz ↦ (List.pairwise_cons.mp hB).1 z hz) (by omega))

private theorem insert_left_mono :
    ∀ {A B : List ℕ}, A.Pairwise (· ≤ ·) → B.Pairwise (· ≤ ·) →
      List.Forall₂ (· ≤ ·) A B → ∀ {a y : ℕ}, a ≤ y → (∀ z ∈ B, y ≤ z) →
      List.Forall₂ (· ≤ ·) (insertSorted a A) (y :: B)
  | [], [], _, _, _, a, y, hay, _ => List.Forall₂.cons hay List.Forall₂.nil
  | x₁ :: A₁, y₁ :: B₁, hA, hB, List.Forall₂.cons hx₁y₁ hAB₁, a, y, hay, hyB => by
    have hA₁ : A₁.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hA).2
    have hB₁ : B₁.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hB).2
    have hyy₁ : y ≤ y₁ := hyB y₁ List.mem_cons_self
    dsimp [insertSorted]
    split_ifs with hax₁
    · exact List.Forall₂.cons hay (List.Forall₂.cons hx₁y₁ hAB₁)
    · exact List.Forall₂.cons (by omega)
        (insert_left_mono hA₁ hB₁ hAB₁ (hay.trans hyy₁) (List.pairwise_cons.mp hB).1)

theorem insertSorted_mono_pointwise :
    ∀ {A B : List ℕ}, A.Pairwise (· ≤ ·) → B.Pairwise (· ≤ ·) →
      List.Forall₂ (· ≤ ·) A B → ∀ {a b : ℕ}, a ≤ b →
      List.Forall₂ (· ≤ ·) (insertSorted a A) (insertSorted b B)
  | [], [], _, _, _, a, b, hab => List.Forall₂.cons hab List.Forall₂.nil
  | x :: A', y :: B', hA, hB, List.Forall₂.cons hxy hAB', a, b, hab => by
    have hA' : A'.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hA).2
    have hB' : B'.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hB).2
    dsimp [insertSorted]
    split_ifs with hax hby hby
    · exact List.Forall₂.cons hab (List.Forall₂.cons hxy hAB')
    · exact List.Forall₂.cons (hax.trans hxy)
        (insert_right_mono hB' hAB' hxy (List.pairwise_cons.mp hB).1 (by omega))
    · exact List.Forall₂.cons (by omega)
        (insert_left_mono hA' hB' hAB' (by omega) (List.pairwise_cons.mp hB).1)
    · exact List.Forall₂.cons hxy (insertSorted_mono_pointwise hA' hB' hAB' hab)

private theorem count_le_ge_of_getElem :
    ∀ {A : List ℕ}, A.Pairwise (· ≤ ·) → ∀ (k : ℕ) (hk : k < A.length),
      k + 1 ≤ (A.filter (fun z ↦ decide (z ≤ A[k]'hk))).length
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | a :: l, hA, 0, _ => by
    simp only [List.getElem_cons_zero]
    rw [List.filter_cons_of_pos (by simp), List.length_cons]
    omega
  | a :: l, hA, k + 1, hk => by
    simp only [List.getElem_cons_succ]
    have hkl : k < l.length := by simpa using hk
    have hal : a ≤ l[k] := List.rel_of_pairwise_cons hA (List.getElem_mem hkl)
    rw [List.filter_cons_of_pos (by simp [hal]), List.length_cons]
    have ih := count_le_ge_of_getElem (List.pairwise_cons.mp hA).2 k hkl
    omega

private theorem getElem_le_of_lt_count_le :
    ∀ {D : List ℕ}, D.Pairwise (· ≤ ·) → ∀ (k y : ℕ),
      k < (D.filter (fun z ↦ decide (z ≤ y))).length →
      ∃ h : k < D.length, D[k]'h ≤ y
  | [], _, k, y, hk => by simp at hk
  | d :: l, hD, k, y, hk => by
    by_cases hdy : d ≤ y
    · cases k with
      | zero => exact ⟨by simp, hdy⟩
      | succ k =>
        rw [List.filter_cons_of_pos (by simp [hdy]), List.length_cons] at hk
        obtain ⟨hkl, hle⟩ :=
          getElem_le_of_lt_count_le (List.pairwise_cons.mp hD).2 k y (by omega)
        exact ⟨Nat.succ_lt_succ hkl, hle⟩
    · have hnil : l.filter (fun z ↦ decide (z ≤ y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        have hdz := List.rel_of_pairwise_cons hD hz
        simp; omega
      rw [List.filter_cons_of_neg (by simpa using hdy), hnil] at hk
      simp at hk

theorem sortNat_sublist_ge {A rem B : List ℕ}
    (hA : A.Pairwise (· ≤ ·)) (hperm : A.Perm (rem ++ B)) :
    List.Forall₂ (· ≤ ·) (A.take B.length) (sortNat B) := by
  have hlen_eq : (A.take B.length).length = (sortNat B).length := by
    have hBA : B.length ≤ A.length := by rw [hperm.length_eq, List.length_append]; omega
    rw [List.length_take_of_le hBA, sortNat_length]
  rw [List.forall₂_iff_get]
  refine ⟨hlen_eq, fun t h1 h2 ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_take]
  have htD : t < (sortNat B).length := h2
  set y := (sortNat B)[t]
  have hcD : t + 1 ≤ ((sortNat B).filter (fun z ↦ decide (z ≤ y))).length :=
    count_le_ge_of_getElem (sortNat_sorted B) t htD
  have hc_perm : (A.filter (fun z ↦ decide (z ≤ y))).length =
      (rem.filter (fun z ↦ decide (z ≤ y))).length +
        ((sortNat B).filter (fun z ↦ decide (z ≤ y))).length := by
    rw [(hperm.filter _).length_eq, List.filter_append, List.length_append,
      ((sortNat_perm B).filter _).length_eq]
  obtain ⟨_, hle⟩ := getElem_le_of_lt_count_le hA t y (by omega)
  exact hle

theorem sortNat_mono_of_erase {r : ℕ} {A removed B : List ℕ}
    (hA : A.Pairwise (· ≤ ·)) (hlen : removed.length = r)
    (hperm : A.Perm (removed ++ B)) :
    List.Forall₂ (· ≤ ·) (sortNat B) (A.drop r) := by
  have hlen_eq : (sortNat B).length = (A.drop r).length := by
    rw [sortNat_length, List.length_drop, hperm.length_eq, List.length_append, hlen]
    omega
  rw [List.forall₂_iff_get]
  refine ⟨hlen_eq, fun t h1 h2 ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_drop]
  have htD : t < (sortNat B).length := h1
  have hrtA : r + t < A.length := by
    rw [hperm.length_eq, List.length_append, hlen]
    rw [sortNat_length] at htD
    omega
  set x := A[r + t]
  have hcA : r + t + 1 ≤ (A.filter (fun z ↦ decide (z ≤ x))).length :=
    count_le_ge_of_getElem hA (r + t) hrtA
  have hc_perm : (A.filter (fun z ↦ decide (z ≤ x))).length =
      (removed.filter (fun z ↦ decide (z ≤ x))).length +
        ((sortNat B).filter (fun z ↦ decide (z ≤ x))).length := by
    rw [(hperm.filter _).length_eq, List.filter_append, List.length_append,
      ((sortNat_perm B).filter _).length_eq]
  have hc_rem : (removed.filter (fun z ↦ decide (z ≤ x))).length ≤ r := by
    rw [← hlen]; exact List.length_filter_le _ _
  obtain ⟨_, hle⟩ := getElem_le_of_lt_count_le (sortNat_sorted B) t x (by omega)
  exact hle

private theorem forall₂_take {γ : Type*} {R : γ → γ → Prop} {A B : List γ}
    (h : List.Forall₂ R A B) (n : ℕ) : List.Forall₂ R (A.take n) (B.take n) := by
  induction h generalizing n with
  | nil => simp
  | @cons a b A B hab _ ih =>
    cases n with
    | zero => simp
    | succ n => exact List.Forall₂.cons hab (ih n)

private theorem forall₂_drop {γ : Type*} {R : γ → γ → Prop} {A B : List γ}
    (h : List.Forall₂ R A B) (n : ℕ) : List.Forall₂ R (A.drop n) (B.drop n) := by
  induction h generalizing n with
  | nil => simp
  | @cons a b A B hab hAB ih =>
    cases n with
    | zero => exact List.Forall₂.cons hab hAB
    | succ n => exact ih n

theorem mergeStep_mono_pointwise (r : ℕ) {A B : List ℕ}
    (hA : A.Pairwise (· ≤ ·)) (hB : B.Pairwise (· ≤ ·))
    (hAB : List.Forall₂ (· ≤ ·) A B) :
    (A.take r).sum ≤ (B.take r).sum ∧
      List.Forall₂ (· ≤ ·) (mergeStep r A) (mergeStep r B) := by
  have hsum : (A.take r).sum ≤ (B.take r).sum := List.Forall₂.sum_le_sum (forall₂_take hAB r)
  exact ⟨hsum, insertSorted_mono_pointwise hA.drop hB.drop (forall₂_drop hAB r) hsum⟩

theorem mergeIter_mono_pointwise (r i : ℕ) {A B : List ℕ}
    (hA : A.Pairwise (· ≤ ·)) (hB : B.Pairwise (· ≤ ·))
    (hAB : List.Forall₂ (· ≤ ·) A B) :
    List.Forall₂ (· ≤ ·) (mergeIter r i A) (mergeIter r i B) ∧
      ((mergeIter r i A).take r).sum ≤ ((mergeIter r i B).take r).sum := by
  induction i with
  | zero => exact ⟨hAB, List.Forall₂.sum_le_sum (forall₂_take hAB r)⟩
  | succ i ih =>
    have hnext : List.Forall₂ (· ≤ ·) (mergeIter r (i + 1) A) (mergeIter r (i + 1) B) := by
      rw [mergeIter_succ, mergeIter_succ]
      exact (mergeStep_mono_pointwise r (mergeIter_sorted hA) (mergeIter_sorted hB) ih.1).2
    exact ⟨hnext, List.Forall₂.sum_le_sum (forall₂_take hnext r)⟩

end Papers.arxiv_2602_07426
