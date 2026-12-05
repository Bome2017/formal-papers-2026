module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, "Approximate Envy-Freeness and Pareto Optimality Beyond Additivity",
   arXiv:2607.18220, https://arxiv.org/abs/2607.18220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2607_18220.Defs
import Mathlib.Data.List.Perm.Basic

/-!
# Existence of EF1 and Pareto Optimal Allocations for Identical Monotone Submodular Valuations

Formalization of Appendix A (`sec:identical`, Theorem 4: `thm:identical-submodular-ef1-po`) of
`arXiv:2607.18220` (*Approximate Envy-Freeness and Pareto Optimality Beyond Additivity*): when all
`n > 0` agents share the same monotone submodular valuation `v`, every leximin complete allocation
is simultaneously `EF1` and `PO`, and in particular an `EF1 + PO` allocation always exists.

## Main definitions

* `Papers.arxiv_2607_18220.identicalValuation`: the `n`-agent `MonotoneValuation` in which every
  agent has the same monotone valuation `v`.
* `Papers.arxiv_2607_18220.sortedUtilities`: the nondecreasingly sorted utility vector
  `sort(v(X₁), ..., v(Xₙ))`.
* `Papers.arxiv_2607_18220.IsLeximin`: leximin optimality among complete allocations.

## Main results

* `Papers.arxiv_2607_18220.transferability_of_monotone_submodular`: transferability lemma for
  monotone submodular valuations (Benabbou, Chakraborty, Igarashi, and Zick 2021, Lemma 3.5).
* `Papers.arxiv_2607_18220.exists_isLeximin`: existence of a leximin complete allocation for any
  `0 < n` agents.
* `Papers.arxiv_2607_18220.IsLeximin.isParetoOptimal`: every leximin allocation is Pareto
  optimal.
* `Papers.arxiv_2607_18220.IsLeximin.isEF1`: for identical monotone submodular valuations, every
  leximin allocation is `EF1`.
* `Papers.arxiv_2607_18220.identical_submodular_leximin_ef1_po` and
  `Papers.arxiv_2607_18220.exists_ef1_po_identical_submodular` (Theorem 4,
  `thm:identical-submodular-ef1-po`): every leximin allocation is `EF1 + PO` and an `EF1 + PO`
  allocation exists.
-/

public section

namespace Papers.arxiv_2607_18220

open Cslib.Algorithms.Lean.Submodular
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Identical valuation profile and transferability lemma -/

/-- The `n`-agent monotone valuation profile in which every agent shares the same monotone
valuation `v`. -/
@[expose] def identicalValuation (n : ℕ) {m : ℕ} {R : Type*} [Preorder R]
    (v : Finset (Fin m) → R) (hmono : Monotone v) : MonotoneValuation n m R where
  val _ S := v S
  mono _ _ _ hST := hmono hST

@[simp] theorem identicalValuation_val {n m : ℕ} {R : Type*} [Preorder R]
    (v : Finset (Fin m) → R) (hmono : Monotone v) (i : Fin n) (S : Finset (Fin m)) :
    (identicalValuation n v hmono).val i S = v S := rfl

private lemma val_union_le_of_forall_insert_le {α R : Type*} [DecidableEq α]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : Finset α → R} (hmono : Monotone v) (hsub : IsSubmodular v) {S : Finset α} :
    ∀ {D : Finset α}, (∀ g ∈ D, v (insert g S) ≤ v S) → v (S ∪ D) ≤ v S := by
  intro D
  induction D using Finset.induction with
  | empty => intro _; simp
  | insert g D' _ ih =>
    intro h
    have hD' : v (S ∪ D') ≤ v S := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    have hg : v (insert g S) ≤ v S := h g (Finset.mem_insert_self g D')
    have hdim := hsub.insert_add_le_of_monotone hmono g
      (Finset.subset_union_left (s₁ := S) (s₂ := D'))
    rw [Finset.union_insert]
    exact le_of_add_le_add_right (a := v S) (hdim.trans (add_le_add hD' hg))

/-- **Transferability property for monotone submodular valuations** (Benabbou, Chakraborty,
Igarashi, and Zick 2021, Lemma 3.5): if `v` is monotone and submodular and `v S < v T`, then there
exists `g ∈ T \ S` such that `v S < v (insert g S)`. -/
theorem transferability_of_monotone_submodular {α R : Type*} [DecidableEq α]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : Finset α → R} (hmono : Monotone v) (hsub : IsSubmodular v)
    {S T : Finset α} (hST : v S < v T) :
    ∃ g ∈ T \ S, v S < v (insert g S) := by
  by_contra h
  push Not at h
  have hle : v (S ∪ (T \ S)) ≤ v S := val_union_le_of_forall_insert_le hmono hsub h
  have hTsub : T ⊆ S ∪ (T \ S) := by
    rw [Finset.union_sdiff_self_eq_union]
    exact Finset.subset_union_right
  exact not_le_of_gt hST ((hmono hTsub).trans hle)

/-! ### Sorted utility vectors and leximin optimality -/

/-- Nondecreasingly sorted utility vector `sort(v(A₁), ..., v(Aₙ))` of length `n`. -/
@[expose] def sortedUtilities {n m : ℕ} {R : Type*} [LinearOrder R]
    (v : Finset (Fin m) → R) (A : BundleAllocation n m) : List R :=
  ((List.finRange n).map fun i ↦ v (A.bundle i)).mergeSort (fun a b ↦ decide (a ≤ b))

/-- `sortedUtilities v A` is a permutation of the unsorted utility list. -/
theorem sortedUtilities_perm {n m : ℕ} {R : Type*} [LinearOrder R]
    (v : Finset (Fin m) → R) (A : BundleAllocation n m) :
    List.Perm (sortedUtilities v A) ((List.finRange n).map fun i ↦ v (A.bundle i)) :=
  List.mergeSort_perm _ _

/-- `sortedUtilities v A` has length `n`. -/
@[simp] theorem length_sortedUtilities {n m : ℕ} {R : Type*} [LinearOrder R]
    (v : Finset (Fin m) → R) (A : BundleAllocation n m) :
    (sortedUtilities v A).length = n := by
  simp [sortedUtilities]

/-- `sortedUtilities v A` is sorted in nondecreasing order. -/
theorem pairwise_sortedUtilities {n m : ℕ} {R : Type*} [LinearOrder R]
    (v : Finset (Fin m) → R) (A : BundleAllocation n m) :
    (sortedUtilities v A).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : R ↦ decide (a ≤ b))
    (fun a b c h1 h2 ↦ by
      rw [decide_eq_true_iff] at h1 h2 ⊢
      exact le_trans h1 h2)
    (fun a b ↦ by
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      exact le_total a b)
    ((List.finRange n).map fun i ↦ v (A.bundle i))
  exact h.imp fun {a b} hab ↦ by rwa [decide_eq_true_iff] at hab

/-- A complete allocation `A` is **leximin** for identical valuation `v` if no complete allocation
`B` produces a lexicographically strictly larger sorted utility vector. -/
@[expose] def IsLeximin {n m : ℕ} {R : Type*} [LinearOrder R]
    (v : Finset (Fin m) → R) (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧
    ∀ B : BundleAllocation n m, B.IsComplete →
      ¬ List.Lex (· < ·) (sortedUtilities v A) (sortedUtilities v B)

private lemma list_lex_irrefl {R : Type*} [LinearOrder R] :
    ∀ l : List R, ¬ List.Lex (· < ·) l l
  | [], h => nomatch h
  | _ :: _, .rel h => lt_irrefl _ h
  | _ :: xs, .cons h => list_lex_irrefl xs h

private lemma list_lex_trans {R : Type*} [LinearOrder R] :
    ∀ {l₁ l₂ l₃ : List R},
      List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ → List.Lex (· < ·) l₁ l₃
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .rel h1, .rel h2 => .rel (lt_trans h1 h2)
  | _, _, _, .rel h1, .cons _ => .rel h1
  | _, _, _, .cons _, .rel h2 => .rel h2
  | _, _, _, .cons h1, .cons h2 => .cons (list_lex_trans h1 h2)

private lemma exists_lex_max_in_list {α R : Type*} [LinearOrder R] {n : ℕ}
    (f : α → List R) (hlen : ∀ a, (f a).length = n) :
    ∀ L : List α, L ≠ [] → ∃ a ∈ L, ∀ b ∈ L, ¬ List.Lex (· < ·) (f a) (f b)
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, by simp, fun b hb ↦ by
      simp only [List.mem_singleton] at hb
      subst hb
      exact list_lex_irrefl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm_mem, hm_max⟩ := exists_lex_max_in_list f hlen (b :: rest) (by simp)
    by_cases hma : List.Lex (· < ·) (f m) (f a)
    · refine ⟨a, List.mem_cons_self, fun c hc hab ↦ ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact list_lex_irrefl _ hab
      · exact hm_max c hc' (list_lex_trans hma hab)
    · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun c hc hmc ↦ ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact hma hmc
      · exact hm_max c hc' hmc

/-- For any positive number of agents `0 < n` and any valuation `v`, a leximin complete allocation
exists. -/
theorem exists_isLeximin {n m : ℕ} {R : Type*} [LinearOrder R] (hn : 0 < n)
    (v : Finset (Fin m) → R) : ∃ A : BundleAllocation n m, IsLeximin v A := by
  have hne : BundleAllocation.completeAllocationList n m ≠ [] := by
    intro hEmpty
    have hmem : BundleAllocation.ofAssignment (fun _ : Fin m ↦ (⟨0, hn⟩ : Fin n)) ∈
        BundleAllocation.completeAllocationList n m :=
      BundleAllocation.mem_completeAllocationList_iff.2 (BundleAllocation.isComplete_ofAssignment _)
    rw [hEmpty] at hmem
    exact nomatch hmem
  obtain ⟨A, hA_mem, hA_max⟩ := exists_lex_max_in_list (sortedUtilities v)
    (length_sortedUtilities v) (BundleAllocation.completeAllocationList n m) hne
  exact ⟨A, BundleAllocation.mem_completeAllocationList_iff.1 hA_mem,
    fun B hB ↦ hA_max B (BundleAllocation.mem_completeAllocationList_iff.2 hB)⟩

/-- Core sorted-list comparison lemma: if `l₁` and `l₂` are equal-length nondecreasing lists, `l₂`
has no more entries `≤ x` than `l₁` for every `x < r`, and `l₂` has strictly fewer entries `≤ r`
than `l₁`, then `l₁ <ₗₑₓ l₂`. -/
private lemma lex_of_sorted_countP_le_lt {R : Type*} [LinearOrder R] {r : R} :
    ∀ {l₁ l₂ : List R},
      l₁.length = l₂.length →
      l₁.Pairwise (· ≤ ·) →
      l₂.Pairwise (· ≤ ·) →
      (∀ x < r, l₂.countP (fun y ↦ decide (y ≤ x)) ≤ l₁.countP (fun y ↦ decide (y ≤ x))) →
      l₂.countP (fun y ↦ decide (y ≤ r)) < l₁.countP (fun y ↦ decide (y ≤ r)) →
      List.Lex (· < ·) l₁ l₂
  | [], [], _, _, _, _, hlt => by simp at hlt
  | a :: as, b :: bs, hlen, hp1, hp2, hle, hlt => by
    rw [List.pairwise_cons] at hp1 hp2
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact .rel hab
    · refine .cons (lex_of_sorted_countP_le_lt (r := r) (Nat.succ.inj hlen) hp1.2 hp2.2 ?_ ?_)
      · intro x hx
        have h := hle x hx
        simp only [List.countP_cons] at h
        omega
      · simp only [List.countP_cons] at hlt
        omega
    · exfalso
      by_cases hbr : b < r
      · have h := hle b hbr
        have hzero : (a :: as).countP (fun y ↦ decide (y ≤ b)) = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          simp only [decide_eq_true_eq, not_le]
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact hba
          · exact lt_of_lt_of_le hba (hp1.1 y hy')
        have hpos : 0 < (b :: bs).countP (fun y ↦ decide (y ≤ b)) := by
          simp
        omega
      · have hra : r < a := lt_of_le_of_lt (not_lt.1 hbr) hba
        have hzero : (a :: as).countP (fun y ↦ decide (y ≤ r)) = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          simp only [decide_eq_true_eq, not_le]
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact hra
          · exact lt_of_lt_of_le hra (hp1.1 y hy')
        omega

private lemma countP_map_le_of_imp {α : Type*} {p q : α → Bool} :
    ∀ l : List α, (∀ a ∈ l, p a = true → q a = true) → l.countP p ≤ l.countP q
  | [], _ => le_rfl
  | a :: as, h => by
    simp only [List.countP_cons]
    have ih := countP_map_le_of_imp as fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    by_cases hpa : p a = true
    · have hqa : q a = true := h a List.mem_cons_self hpa
      simp only [hpa, hqa, ↓reduceIte]
      omega
    · simp only [Bool.not_eq_true] at hpa
      simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega

private lemma countP_map_lt_of_imp_and_exists {α : Type*} {p q : α → Bool} :
    ∀ l : List α, (∀ a ∈ l, p a = true → q a = true) →
      (∃ a ∈ l, q a = true ∧ p a = false) → l.countP p < l.countP q
  | [], _, ⟨_, ha, _⟩ => nomatch ha
  | a :: as, h, ⟨x, hx, hqx, hpx⟩ => by
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · have ih := countP_map_le_of_imp as fun y hy ↦ h y (List.mem_cons_of_mem x hy)
      simp only [hpx, hqx, Bool.false_eq_true, ↓reduceIte]
      omega
    · have ih := countP_map_lt_of_imp_and_exists as
        (fun y hy ↦ h y (List.mem_cons_of_mem a hy)) ⟨x, hx', hqx, hpx⟩
      by_cases hpa : p a = true
      · have hqa : q a = true := h a List.mem_cons_self hpa
        simp only [hpa, hqa, ↓reduceIte]
        omega
      · simp only [Bool.not_eq_true] at hpa
        simp only [hpa, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega

/-- Every leximin allocation is Pareto optimal for identical valuations. -/
theorem IsLeximin.isParetoOptimal {n m : ℕ} {R : Type*} [LinearOrder R]
    {v : Finset (Fin m) → R} (hmono : Monotone v) {A : BundleAllocation n m}
    (hlex : IsLeximin v A) :
    (identicalValuation n v hmono).IsParetoOptimal A := by
  refine ⟨hlex.1, ?_⟩
  rintro ⟨B, hB, hle, i₀, hlt⟩
  apply hlex.2 B hB
  refine lex_of_sorted_countP_le_lt (r := v (A.bundle i₀))
    (by simp) (pairwise_sortedUtilities v A) (pairwise_sortedUtilities v B) ?_ ?_
  · intro x _
    rw [(sortedUtilities_perm v B).countP_eq, (sortedUtilities_perm v A).countP_eq,
      List.countP_map, List.countP_map]
    refine countP_map_le_of_imp (List.finRange n) fun i _ hi ↦ ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at hi ⊢
    exact (hle i).trans hi
  · rw [(sortedUtilities_perm v B).countP_eq, (sortedUtilities_perm v A).countP_eq,
      List.countP_map, List.countP_map]
    refine countP_map_lt_of_imp_and_exists (List.finRange n) (fun i _ hi ↦ ?_)
      ⟨i₀, List.mem_finRange i₀, ?_, ?_⟩
    · simp only [Function.comp_apply, decide_eq_true_eq] at hi ⊢
      exact (hle i).trans hi
    · simp only [Function.comp_apply, decide_eq_true_eq]; exact le_rfl
    · simp only [Function.comp_apply, decide_eq_false_iff_not, not_le]; exact hlt

/-- For identical monotone submodular valuations, every leximin allocation is `EF1`. -/
theorem IsLeximin.isEF1 {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : Finset (Fin m) → R} (hmono : Monotone v) (hsub : IsSubmodular v)
    {A : BundleAllocation n m} (hlex : IsLeximin v A) :
    (identicalValuation n v hmono).IsEF1 A := by
  by_contra hnotEF1
  unfold MonotoneValuation.IsEF1 at hnotEF1
  push Not at hnotEF1
  obtain ⟨i, j, hij_lt, hnoErase⟩ := hnotEF1
  simp only [identicalValuation_val] at hij_lt hnoErase
  have hij_ne : j ≠ i := fun h ↦ lt_irrefl _ (h ▸ hij_lt)
  obtain ⟨g, hg_sdiff, hg_gain⟩ := transferability_of_monotone_submodular hmono hsub hij_lt
  have hg : g ∈ A.bundle j := (Finset.mem_sdiff.1 hg_sdiff).1
  let B : BundleAllocation n m := A.transferGood j i g hg
  have hB : B.IsComplete := BundleAllocation.isComplete_transferGood j i g hg hlex.1
  have hBi : v (A.bundle i) < v (B.bundle i) := by
    simpa only [B, BundleAllocation.transferGood_bundle_target] using hg_gain
  have hBj : v (A.bundle i) < v (B.bundle j) := by
    simpa only [B, BundleAllocation.transferGood_bundle_source A g hg hij_ne] using hnoErase g hg
  have hBk : ∀ k : Fin n, k ≠ i → k ≠ j → v (B.bundle k) = v (A.bundle k) := fun k hki hkj ↦ by
    rw [BundleAllocation.transferGood_bundle_other A g hg hki hkj]
  apply hlex.2 B hB
  refine lex_of_sorted_countP_le_lt (r := v (A.bundle i))
    (by simp) (pairwise_sortedUtilities v A) (pairwise_sortedUtilities v B) ?_ ?_
  · intro x hx
    rw [(sortedUtilities_perm v B).countP_eq, (sortedUtilities_perm v A).countP_eq,
      List.countP_map, List.countP_map]
    refine countP_map_le_of_imp (List.finRange n) fun k _ hk ↦ ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at hk ⊢
    by_cases hki : k = i
    · subst hki; exact absurd (hk.trans hx.le) (not_le_of_gt hBi)
    · by_cases hkj : k = j
      · subst hkj; exact absurd (hk.trans hx.le) (not_le_of_gt hBj)
      · rwa [hBk k hki hkj] at hk
  · rw [(sortedUtilities_perm v B).countP_eq, (sortedUtilities_perm v A).countP_eq,
      List.countP_map, List.countP_map]
    refine countP_map_lt_of_imp_and_exists (List.finRange n) (fun k _ hk ↦ ?_)
      ⟨i, List.mem_finRange i, ?_, ?_⟩
    · simp only [Function.comp_apply, decide_eq_true_eq] at hk ⊢
      by_cases hki : k = i
      · subst hki; exact absurd hk (not_le_of_gt hBi)
      · by_cases hkj : k = j
        · subst hkj; exact absurd hk (not_le_of_gt hBj)
        · rwa [hBk k hki hkj] at hk
    · simp only [Function.comp_apply, decide_eq_true_eq]; exact le_rfl
    · simp only [Function.comp_apply, decide_eq_false_iff_not, not_le]; exact hBi

/-- **Theorem 4 (`thm:identical-submodular-ef1-po`, leximin part, `main.tex:358-363`)**: when all
agents share the same monotone submodular valuation `v`, every leximin allocation is both `EF1`
and `PO`. -/
theorem identical_submodular_leximin_ef1_po {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : Finset (Fin m) → R} (hmono : Monotone v) (hsub : IsSubmodular v)
    {A : BundleAllocation n m} (hlex : IsLeximin v A) :
    (identicalValuation n v hmono).IsEF1 A ∧ (identicalValuation n v hmono).IsParetoOptimal A :=
  ⟨hlex.isEF1 hmono hsub, hlex.isParetoOptimal hmono⟩

/-- **Theorem 4 (`thm:identical-submodular-ef1-po`, existence part, `main.tex:358-363`)**: for any
positive number of agents `0 < n` sharing the same monotone submodular valuation `v`, an
`EF1 + PO` allocation exists. -/
theorem exists_ef1_po_identical_submodular {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hn : 0 < n) {v : Finset (Fin m) → R} (hmono : Monotone v) (hsub : IsSubmodular v) :
    ∃ A : BundleAllocation n m,
      (identicalValuation n v hmono).IsEF1 A ∧
      (identicalValuation n v hmono).IsParetoOptimal A := by
  obtain ⟨A, hlex⟩ := exists_isLeximin hn v
  exact ⟨A, identical_submodular_leximin_ef1_po hmono hsub hlex⟩

/-- Non-vacuity witness for Theorem 4: a non-additive unweighted coverage valuation over `4` goods
shared by `3` agents admits a leximin (hence `EF1 + PO`) allocation. -/
theorem identical_submodular_nonvacuity_witness :
    ∃ (v : Finset (Fin 4) → ℕ) (hmono : Monotone v),
      v ∅ = 0 ∧ IsSubmodular v ∧
      (∃ S T : Finset (Fin 4), v (S ∪ T) + v (S ∩ T) < v S + v T) ∧
      ∃ A : BundleAllocation 3 4,
        IsLeximin v A ∧
        (identicalValuation 3 v hmono).IsEF1 A ∧
        (identicalValuation 3 v hmono).IsParetoOptimal A := by
  let cover : Fin 4 → Finset (Fin 3)
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
    | 3 => {0, 1, 2}
  let v : Finset (Fin 4) → ℕ := unweightedCoverage cover
  have hmono : Monotone v := monotone_unweightedCoverage cover
  have hsub : IsSubmodular v := isSubmodular_unweightedCoverage cover
  obtain ⟨A, hlex⟩ := exists_isLeximin (n := 3) (by decide) v
  refine ⟨v, hmono, unweightedCoverage_empty cover, hsub, ⟨{0}, {1}, by decide⟩,
    A, hlex, identical_submodular_leximin_ef1_po hmono hsub hlex⟩

end Papers.arxiv_2607_18220
