module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StickyInsdel
public import Papers.arxiv_2602_16406.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion Error Balls, Output Space, and Levenshtein Bounds

Formalization of the foundational setup, Levenshtein deletion-ball bounds (`Lemma 4.4`), and the
generalized sphere-packing inequality `(14)` from Section 4.2 of *Bounds and Constructions of Codes
for Ordered Composite DNA Sequences* (`arXiv:2602.16406v1`):
1. Ambient deletion ball sizes (`card_delTupleBall_eq`), output space $\mathcal{V}_{q,k,n}$
   (`delOutputSpace`), and run-count characterizations via `List.numRuns` and `List.collapse`.
2. Levenshtein deletion-ball bounds (`Lemma 4.4`):
   $\binom{r(\mathbf{x}) - t + 1}{t} \le |\mathcal{D}_t(\mathbf{x})| \le
   \binom{r(\mathbf{x}) + t - 1}{t}$ for $t \le r(\mathbf{x})$, and $|\mathcal{D}_1(\mathbf{x})| =
   r(\mathbf{x})$.
3. Generalized sphere-packing inequality `(14)` (`eq_GSPB`) in $\mathcal{V}_{2,k,n}$.

## Main declarations

* `firstDelVec`, `delOutputSpace`, `delOutputEquiv`, `card_delTupleBall_eq`: first-channel unit
  deletion pattern `(1, 0, ..., 0)` and the ambient deletion output space $\mathcal{V}_{q,k,n}$.
* `sublist_collapse_of_sublist`, `numRuns_le_of_isSubseqOf`, `numRuns_ofFn_eq_one_add_card_adj_ne`,
  `one_le_numRuns_ofFn`, `numRuns_ofFn_le_two_mul_hammingNorm_add_one`: run-count identities and
  subsequence monotonicity.
* `card_delBall_one_eq_numRuns`, `choose_sub_le_card_delBall`, `card_delBall_le_choose_add`,
  `card_delBall_bounds`: exact single-deletion ball size and Levenshtein deletion-ball bounds
  (`Lemma 4.4`).
* `maxDelCodeCard_two_le_sum_inv_numRuns`, `maxDelCodeCard_two_le_sum_inv_numRuns'`: display
  `(14)` (`eq_GSPB`) for $q = 2$.

## Source correspondence

* `main.tex`, Section 4.2 (`\label{eq_delball}`, `\label{eq_GSPB}`,
  `\label{lem_lowerbounddelball}`, lines 684–702 and 764–767).

## Formalization notes

* Eq. `(17)` (`eq_GSPB`, line 699) writes $A_{q,k}^D(n; (1,0,\ldots,0))$ on the
  left-hand side while summing over $\mathcal{V}_{2,k,n}$ on the right-hand side; this is a typo
  for $A_{2,k}^D(n; (1,0,\ldots,0))$ (and tacitly assumes $n \ge 2$, $k \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Deletion tuple balls, output space, and run-count basics -/

section OutputSpaceAndRuns

/-- First-channel unit deletion tuple `(1, 0, ..., 0)` of length `k`. -/
def firstDelVec (k : ℕ) : Fin k → ℕ :=
  fun i ↦ if i.val = 0 then 1 else 0

theorem firstDelVec_def (k : ℕ) : firstDelVec k = fun i ↦ if i.val = 0 then 1 else 0 :=
  rfl

@[simp]
theorem firstDelVec_apply (k : ℕ) (i : Fin k) :
    firstDelVec k i = if i.val = 0 then 1 else 0 :=
  rfl

theorem firstDelVec_eq_ite_zero (k : ℕ) [NeZero k] :
    firstDelVec k = fun i : Fin k ↦ if i = 0 then 1 else 0 := by
  ext i
  by_cases h : i = 0
  · subst h; simp
  · have hv : i.val ≠ 0 := fun hv ↦ h (Fin.ext hv)
    simp [h, hv]

/-- Exact product cardinality $|\mathcal{B}_{(e_1,\dots,e_k)}^D(\mathbf{s})| =
\prod_{i=1}^k |\mathcal{D}_{e_i}(\mathbf{s}_i)|$. -/
theorem card_delTupleBall_eq {q k n : ℕ} (e : Fin k → ℕ) (s : OrderedSeq q k n) :
    (delTupleBall e s).card = ∏ i : Fin k, (delBall (e i) (seqRow s i)).card := by
  classical
  have hpi : delTupleBall e s = Fintype.piFinset fun i : Fin k ↦ delBall (e i) (seqRow s i) := by
    ext y
    simp [mem_delTupleBall_iff, Fintype.mem_piFinset, mem_delBall_iff]
  rw [hpi, Fintype.card_piFinset]

/-- Ambient output space $\mathcal{V}_{q,k,n} = \bigcup_{\mathbf{s} \in \Phi_{q,k}^n}
\mathcal{B}_{(1,0,\ldots,0)}^D(\mathbf{s})$. -/
noncomputable def delOutputSpace (q k n : ℕ) :
    Finset ((i : Fin k) → Fin (n - firstDelVec k i) → Fin q) :=
  Finset.univ.biUnion (delTupleBall (firstDelVec k))

theorem delOutputSpace_def (q k n : ℕ) :
    delOutputSpace q k n = Finset.univ.biUnion (delTupleBall (firstDelVec k)) :=
  rfl

@[simp, grind =]
theorem mem_delOutputSpace_iff {q k n : ℕ}
    {v : (i : Fin k) → Fin (n - firstDelVec k i) → Fin q} :
    v ∈ delOutputSpace q k n ↔ ∃ s : OrderedSeq q k n, v ∈ delTupleBall (firstDelVec k) s := by
  rw [delOutputSpace_def, Finset.mem_biUnion]
  simp

/-- Equivalent product view separating the first deleted row `Fin (n - 1) → Fin q` from the
remaining `k - 1` intact rows `Fin (k - 1) → Fin n → Fin q`. -/
def delOutputEquiv {q k n : ℕ} (hk : 1 ≤ k) :
    ((i : Fin k) → Fin (n - firstDelVec k i) → Fin q) ≃
      (Fin (n - 1) → Fin q) × (Fin (k - 1) → Fin n → Fin q) where
  toFun v :=
    (fun j ↦ v ⟨0, hk⟩ (j.cast (by simp)),
      fun i j ↦ v ⟨i.val + 1, by omega⟩ (j.cast (by simp)))
  invFun p i :=
    if hi : i.val = 0 then
      fun j ↦ p.1 (j.cast (by simp [hi]))
    else
      fun j ↦ p.2 ⟨i.val - 1, by omega⟩ (j.cast (by simp [hi]))
  left_inv v := by
    funext i j
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]
      have hieq : (⟨0, hk⟩ : Fin k) = i := Fin.ext hi.symm
      subst hieq
      rfl
    · simp only [hi, ↓reduceDIte]
      have hieq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      have hcast : ∀ (k1 k2 : Fin k) (_ : k1 = k2) (h1 : n - firstDelVec k k1 = n)
          (h2 : n - firstDelVec k k2 = n) (j' : Fin (n - firstDelVec k k2)),
          v k1 ((j'.cast h2).cast h1.symm) = v k2 j' := by
        rintro k1 _ rfl _ _ _
        rfl
      exact hcast ⟨i.val - 1 + 1, by omega⟩ i hieq (by simp) (by simp [hi]) j
  right_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rfl

theorem delOutputEquiv_apply_fst {q k n : ℕ} (hk : 1 ≤ k)
    (v : (i : Fin k) → Fin (n - firstDelVec k i) → Fin q) :
    (delOutputEquiv hk v).1 = fun j ↦ v ⟨0, hk⟩ (j.cast (by simp)) :=
  rfl

theorem delOutputEquiv_apply_snd {q k n : ℕ} (hk : 1 ≤ k)
    (v : (i : Fin k) → Fin (n - firstDelVec k i) → Fin q) (i : Fin (k - 1)) :
    (delOutputEquiv hk v).2 i =
      fun j ↦ v ⟨i.val + 1, by omega⟩ (j.cast (by simp)) :=
  rfl

theorem isSubseqOf_same_length_iff {n : ℕ} {α : Type*} {x y : Fin n → α} :
    IsSubseqOf x y ↔ y = x := by
  rw [isSubseqOf_iff_sublist]
  constructor
  · intro h
    have heq : List.ofFn y = List.ofFn x :=
      h.eq_of_length_le (by simp)
    exact List.ofFn_injective heq
  · rintro rfl
    exact List.Sublist.refl _

private lemma head?_collapse_cons {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    (x :: xs).collapse.head? = some x := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [List.collapse_cons_cons]
    split_ifs with h
    · subst h; exact ih x
    · simp

/-- Collapsing commutes monotonically with `List.Sublist`. -/
theorem sublist_collapse_of_sublist {α : Type*} [DecidableEq α] {u v : List α}
    (h : List.Sublist u v) : List.Sublist u.collapse v.collapse := by
  induction v using List.twoStepInduction generalizing u with
  | nil =>
    cases List.sublist_nil.mp h
    simp
  | singleton a =>
    rcases List.sublist_cons_iff.mp h with hu | ⟨u', rfl, hu'⟩
    · cases List.sublist_nil.mp hu
      simp
    · cases List.sublist_nil.mp hu'
      simp
  | cons_cons a b t _ ihb =>
    rcases List.sublist_cons_iff.mp h with hu | ⟨u', rfl, hu'⟩
    · have hsub := ihb b hu
      rw [List.collapse_cons_cons]
      split_ifs
      · exact hsub
      · exact hsub.trans (List.sublist_cons_self _ _)
    · have hsub := ihb b hu'
      cases u' with
      | nil =>
        rw [List.collapse_singleton]
        have hmem : a ∈ (a :: b :: t).collapse := (List.mem_collapse_iff a _).mpr (by simp)
        exact List.singleton_sublist.mpr hmem
      | cons c w =>
        conv_lhs => rw [List.collapse_cons_cons]
        conv_rhs => rw [List.collapse_cons_cons]
        by_cases hac : a = c
        · conv_lhs => simp only [hac, ↓reduceIte]
          by_cases hab : a = b
          · conv_rhs => simp only [hab, ↓reduceIte]
            exact hsub
          · conv_rhs => simp only [hab, ↓reduceIte]
            exact hsub.trans (List.sublist_cons_self _ _)
        · conv_lhs => simp only [hac, ↓reduceIte]
          by_cases hab : a = b
          · conv_rhs => simp only [hab, ↓reduceIte]
            subst hab
            have hhead_bt : (a :: t).collapse.head? = some a := by simp
            have htail : List.Sublist (c :: w).collapse (a :: t).collapse.tail := by
              cases hcol : (a :: t).collapse with
              | nil => simp [hcol] at hhead_bt
              | cons d ds =>
                rw [hcol, List.head?_cons, Option.some.injEq] at hhead_bt
                subst hhead_bt
                rw [hcol] at hsub
                rcases List.sublist_cons_iff.mp hsub with h1 | ⟨r, hr, _⟩
                · exact h1
                · exfalso
                  have hhd := congrArg List.head? hr
                  rw [head?_collapse_cons, List.head?_cons, Option.some.injEq] at hhd
                  exact hac hhd.symm
            refine (htail.cons_cons a).trans ?_
            cases hcol : (a :: t).collapse with
            | nil => simp [hcol] at hhead_bt
            | cons d ds =>
              rw [hcol, List.head?_cons, Option.some.injEq] at hhead_bt
              subst hhead_bt
              exact List.Sublist.refl _
          · conv_rhs => simp only [hab, ↓reduceIte]
            exact hsub.cons_cons a

/-- Taking a subsequence never increases the number of runs. -/
theorem numRuns_le_of_isSubseqOf {n m : ℕ} {α : Type*} [DecidableEq α] {x : Fin n → α}
    {y : Fin m → α} (h : IsSubseqOf x y) :
    (List.ofFn y).numRuns ≤ (List.ofFn x).numRuns := by
  rw [isSubseqOf_iff_sublist] at h
  rw [List.numRuns_def, List.numRuns_def]
  exact (sublist_collapse_of_sublist h).length_le

private lemma numRuns_cons_ofFn_aux {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (x : Fin (m + 1) → α),
      (List.ofFn x).numRuns =
        1 + (Finset.univ.filter fun i : Fin m ↦ x i.castSucc ≠ x i.succ).card
  | 0, x => by
    have hof : List.ofFn x = [x 0] := by simp [List.ofFn_succ]
    rw [hof, List.numRuns_singleton]
    simp
  | m + 1, x => by
    have ih := numRuns_cons_ofFn_aux m (fun i ↦ x i.succ)
    have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun i ↦ Fin.ext rfl
    simp_rw [hcs] at ih
    have hsplit :
        (Finset.univ.filter fun i : Fin (m + 1) ↦ x i.castSucc ≠ x i.succ).card =
          (if x 0 ≠ x 1 then 1 else 0) +
            (Finset.univ.filter fun i : Fin m ↦
              x i.succ.castSucc ≠ x i.succ.succ).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rfl
    have hof : List.ofFn x =
        x 0 :: x 1 :: List.ofFn (fun i : Fin m ↦ x i.succ.succ) := by
      rw [List.ofFn_succ, List.ofFn_succ]
      rfl
    have htail : List.ofFn (fun i : Fin (m + 1) ↦ x i.succ) =
        x 1 :: List.ofFn (fun i : Fin m ↦ x i.succ.succ) := by
      rw [List.ofFn_succ]
      rfl
    rw [hof, List.numRuns_def, List.collapse_cons_cons]
    by_cases heq : x 0 = x 1
    · simp only [heq, ↓reduceIte]
      rw [← htail, ← List.numRuns_def, ih, hsplit]
      simp [heq]
    · simp only [heq, ↓reduceIte]
      rw [List.length_cons, ← htail, ← List.numRuns_def, ih, hsplit]
      simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
      omega

/-- Number of runs of `List.ofFn x` (`1 ≤ n`) equals `1` plus the count of adjacent transitions. -/
theorem numRuns_ofFn_eq_one_add_card_adj_ne {n : ℕ} {α : Type*} [DecidableEq α] (hn : 1 ≤ n)
    (x : Fin n → α) :
    (List.ofFn x).numRuns =
      1 + (Finset.univ.filter fun i : Fin (n - 1) ↦
        x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [numRuns_cons_ofFn_aux m x]
  rfl

/-- Every nonempty word has at least `1` run. -/
theorem one_le_numRuns_ofFn {n : ℕ} {α : Type*} [DecidableEq α] (hn : 1 ≤ n) (x : Fin n → α) :
    1 ≤ (List.ofFn x).numRuns := by
  rw [numRuns_ofFn_eq_one_add_card_adj_ne hn x]
  omega

/-- A binary word of length `n ≥ 1` and Hamming weight `w` has at most `2 * w + 1` runs. -/
theorem numRuns_ofFn_le_two_mul_hammingNorm_add_one {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin 2) :
    (List.ofFn x).numRuns ≤ 2 * hammingNorm x + 1 := by
  rw [numRuns_ofFn_eq_one_add_card_adj_ne hn x]
  let S : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i ↦ x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩
  let S₁ : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ x ⟨i.val, by omega⟩ = 1
  let S₂ : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ x ⟨i.val + 1, by omega⟩ = 1
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by intro b; fin_cases b <;> simp
    rcases h01 (x ⟨i.val, by omega⟩) with h0 | h1
    · rcases h01 (x ⟨i.val + 1, by omega⟩) with h0' | h1'
      · exfalso; exact hne (h0.trans h0'.symm)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
  have h1 : S₁.card ≤ hammingNorm x := by
    rw [hammingNorm]
    refine Finset.card_le_card_of_injOn (fun i ↦ ⟨i.val, by omega⟩) ?_ ?_
    · intro i hi
      have hxi := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxi]⟩
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
  have h2 : S₂.card ≤ hammingNorm x := by
    rw [hammingNorm]
    refine Finset.card_le_card_of_injOn (fun i ↦ ⟨i.val + 1, by omega⟩) ?_ ?_
    · intro i hi
      have hxi := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxi]⟩
    · intro a _ b _ hab
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
  have hcard : S.card ≤ S₁.card + S₂.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  change 1 + S.card ≤ 2 * hammingNorm x + 1
  omega

end OutputSpaceAndRuns

/-! ### 2. Levenshtein deletion ball bounds (Lemma 4.4) -/

section LevenshteinBounds

private lemma deleteAt_eq_deleteAt_iff {m : ℕ} {α : Type*} (x : Fin (m + 1) → α)
    {a b : Fin (m + 1)} (hab : a ≤ b) :
    TauCeti.deleteAt x a = TauCeti.deleteAt x b ↔
      ∀ k : Fin m, a.val ≤ k.val → k.val < b.val → x k.castSucc = x k.succ := by
  constructor
  · intro heq k hak hkb
    have hk := congrFun heq k
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hk
    have ha_le : a ≤ k.castSucc := Fin.le_def.mpr hak
    have hk_lt : k.castSucc < b := Fin.lt_def.mpr hkb
    rw [Fin.succAbove_of_le_castSucc a k ha_le, Fin.succAbove_of_castSucc_lt b k hk_lt] at hk
    exact hk.symm
  · intro hconst
    ext k
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ]
    by_cases h1 : k.castSucc < a
    · have h2 : k.castSucc < b := lt_of_lt_of_le h1 hab
      rw [Fin.succAbove_of_castSucc_lt a k h1, Fin.succAbove_of_castSucc_lt b k h2]
    · have ha_le : a ≤ k.castSucc := not_lt.mp h1
      by_cases h2 : k.castSucc < b
      · rw [Fin.succAbove_of_le_castSucc a k ha_le, Fin.succAbove_of_castSucc_lt b k h2]
        exact (hconst k ha_le h2).symm
      · have hb_le : b ≤ k.castSucc := not_lt.mp h2
        rw [Fin.succAbove_of_le_castSucc a k ha_le, Fin.succAbove_of_le_castSucc b k hb_le]

/-- Single-deletion ball cardinality equals the run count: $|\mathcal{D}_1(\mathbf{x})| =
r(\mathbf{x})$ for every nonempty word `x`. -/
theorem card_delBall_one_eq_numRuns {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 1 ≤ n) (x : Fin n → α) :
    (delBall 1 x).card = (List.ofFn x).numRuns := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let R : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun d ↦
      d.val = 0 ∨ ∃ k : Fin m, d = k.succ ∧ x k.castSucc ≠ x k.succ
  have hR_card : R.card = (List.ofFn x).numRuns := by
    rw [numRuns_cons_ofFn_aux m x]
    let S : Finset (Fin m) :=
      Finset.univ.filter fun k ↦ x k.castSucc ≠ x k.succ
    have hR_eq : R = insert 0 (S.image Fin.succ) := by
      ext d
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, S]
      constructor
      · rintro (hd0 | ⟨k, rfl, hne⟩)
        · exact Or.inl (Fin.ext hd0)
        · exact Or.inr ⟨k, hne, rfl⟩
      · rintro (rfl | ⟨k, hne, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨k, rfl, hne⟩
    have hnot0 : (0 : Fin (m + 1)) ∉ S.image Fin.succ := by
      simp [Finset.mem_image]
    rw [hR_eq, Finset.card_insert_of_notMem hnot0,
      Finset.card_image_of_injective _ (Fin.succ_injective (n := m))]
    dsimp only [S]
    omega
  rw [← hR_card]
  symm
  refine Finset.card_bij (fun d _ ↦ TauCeti.deleteAt x d) ?_ ?_ ?_
  · intro d _
    rw [mem_delBall_iff, isSubseqOf_one_iff_deleteAt (Nat.succ_pos m)]
    exact ⟨d, rfl⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · exfalso
      have hne0 : d₂.val ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt)
      rcases (Finset.mem_filter.mp hd₂).2 with h0 | ⟨k, rfl, hne⟩
      · exact hne0 h0
      · have hconst := (deleteAt_eq_deleteAt_iff x hlt.le).mp heq k
          (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self k.val)
        exact hne hconst
    · rfl
    · exfalso
      have hne0 : d₁.val ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hgt)
      rcases (Finset.mem_filter.mp hd₁).2 with h0 | ⟨k, rfl, hne⟩
      · exact hne0 h0
      · have hconst := (deleteAt_eq_deleteAt_iff x hgt.le).mp heq.symm k
          (Nat.le_of_lt_succ hgt) (Nat.lt_succ_self k.val)
        exact hne hconst
  · intro y hy
    rw [mem_delBall_iff, isSubseqOf_one_iff_deleteAt (Nat.succ_pos m)] at hy
    rcases hy with ⟨d, rfl⟩
    let C : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun u ↦
        u ≤ d ∧ ∀ k : Fin m, u.val ≤ k.val → k.val < d.val → x k.castSucc = x k.succ
    have hCne : C.Nonempty :=
      ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun _ h1 h2 ↦ by omega⟩⟩
    let d₀ := C.min' hCne
    have hd₀_mem := Finset.mem_filter.mp (Finset.min'_mem C hCne)
    refine ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · by_cases h0 : d₀.val = 0
      · exact Or.inl h0
      · obtain ⟨k, hk⟩ : ∃ k : Fin m, d₀ = k.succ :=
          ⟨⟨d₀.val - 1, by have := d₀.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
        refine Or.inr ⟨k, hk, ?_⟩
        intro heqk
        have hlt_kd : k.castSucc < d₀ := by rw [hk]; exact Fin.castSucc_lt_succ
        have hnot : k.castSucc ∉ C := fun hmem ↦
          not_lt_of_ge (Finset.min'_le C k.castSucc hmem) hlt_kd
        apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j hj1 hj2 ↦ ?_⟩
        · exact hlt_kd.le.trans hd₀_mem.2.1
        · have hkd₀ : k.val + 1 = d₀.val := (congrArg Fin.val hk).symm
          by_cases hjk : j.val = k.val
          · exact (Fin.ext hjk) ▸ heqk
          · exact hd₀_mem.2.2 j (by change k.val ≤ j.val at hj1; omega) hj2
    · exact (deleteAt_eq_deleteAt_iff x hd₀_mem.2.1).mpr hd₀_mem.2.2

private lemma expandRuns_sublist_of_le {α : Type*} (c : List α) {ρ₁ ρ₂ : Fin c.length → ℕ}
    (hle : ∀ i, ρ₁ i ≤ ρ₂ i) :
    List.Sublist (List.expandRuns c ρ₁) (List.expandRuns c ρ₂) := by
  induction c with
  | nil => simp
  | cons a c ih =>
    rw [List.expandRuns_cons, List.expandRuns_cons]
    exact ((List.replicate_sublist_replicate a).mpr (hle 0)).append (ih fun i ↦ hle i.succ)

private lemma exists_expandRuns_of_sublist_expandRuns {α : Type*} :
    ∀ (c : List α) (ρ : Fin c.length → ℕ) (w : List α),
      List.Sublist w (List.expandRuns c ρ) →
      ∃ ρ' : Fin c.length → ℕ, (∀ i, ρ' i ≤ ρ i) ∧ w = List.expandRuns c ρ'
  | [], _, w, hw => by
    rw [List.expandRuns_nil, List.sublist_nil] at hw
    subst hw
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  | a :: c, ρ, w, hw => by
    rw [List.expandRuns_cons, List.sublist_append_iff] at hw
    rcases hw with ⟨w₁, w₂, rfl, hw₁, hw₂⟩
    rw [List.sublist_replicate_iff] at hw₁
    rcases hw₁ with ⟨k₁, hk₁, rfl⟩
    obtain ⟨ρ₂, hle₂, rfl⟩ :=
      exists_expandRuns_of_sublist_expandRuns c (fun i ↦ ρ i.succ) w₂ hw₂
    refine ⟨Fin.cons k₁ ρ₂, fun i ↦ Fin.cases hk₁ hle₂ i, ?_⟩
    rw [List.expandRuns_cons]
    simp

private lemma length_expandRuns_eq_sum {α : Type*} (c : List α) (ρ : Fin c.length → ℕ) :
    (List.expandRuns c ρ).length = ∑ i : Fin c.length, ρ i := by
  induction c with
  | nil => simp
  | cons a c ih =>
    rw [List.expandRuns_cons, List.length_append, List.length_replicate, ih]
    change _ + _ = ∑ i : Fin (c.length + 1), ρ i
    rw [Fin.sum_univ_succ]

private lemma expandRuns_sub_one_injective {α : Type*} :
    ∀ (c : List α), c.IsChain (· ≠ ·) → ∀ (ρ : Fin c.length → ℕ), (∀ i, 1 ≤ ρ i) →
      ∀ (S₁ S₂ : Finset (Fin c.length)), S₁.card = S₂.card →
      (∀ i ∈ S₁, ∀ j ∈ S₁, i < j → i.val + 1 < j.val) →
      (∀ i ∈ S₂, ∀ j ∈ S₂, i < j → i.val + 1 < j.val) →
      List.expandRuns c (fun i ↦ if i ∈ S₁ then ρ i - 1 else ρ i) =
        List.expandRuns c (fun i ↦ if i ∈ S₂ then ρ i - 1 else ρ i) →
      S₁ = S₂
  | [], _, _, _, S₁, S₂, _, _, _, _ => by
    ext i; exact Fin.elim0 i
  | [a], _, ρ, _, S₁, S₂, hcard, _, _, _ => by
    by_cases h1 : (0 : Fin 1) ∈ S₁ <;> by_cases h2 : (0 : Fin 1) ∈ S₂
    · ext i; fin_cases i; exact iff_of_true h1 h2
    · exfalso
      have hs1 : S₁ = {0} := by ext i; fin_cases i; simp [h1]
      have hs2 : S₂ = ∅ := by ext i; fin_cases i; simp [h2]
      rw [hs1, hs2] at hcard; simp at hcard
    · exfalso
      have hs1 : S₁ = ∅ := by ext i; fin_cases i; simp [h1]
      have hs2 : S₂ = {0} := by ext i; fin_cases i; simp [h2]
      rw [hs1, hs2] at hcard; simp at hcard
    · ext i; fin_cases i; exact iff_of_false h1 h2
  | a :: b :: c, hc, ρ, hρ, S₁, S₂, hcard, hn1, hn2, heq => by
    rcases List.isChain_cons_cons.mp hc with ⟨hab, hbc⟩
    have hcontra : ∀ (A B : Finset (Fin (c.length + 2))),
        (0 : Fin (c.length + 2)) ∈ A → (0 : Fin (c.length + 2)) ∉ B →
        (∀ i ∈ A, ∀ j ∈ A, i < j → i.val + 1 < j.val) →
        List.expandRuns (a :: b :: c) (fun i ↦ if i ∈ A then ρ i - 1 else ρ i) =
          List.expandRuns (a :: b :: c) (fun i ↦ if i ∈ B then ρ i - 1 else ρ i) → False := by
      intro A B hA0 hB0 hnA hL
      have hA1 : (1 : Fin (c.length + 2)) ∉ A := fun h1 ↦ by
        have h1_val : (1 : Fin (c.length + 2)).val = 1 := by simp
        have hlt01 : (0 : Fin (c.length + 2)) < 1 := Fin.lt_def.mpr (by rw [h1_val]; simp)
        have hgap := hnA 0 hA0 1 h1 hlt01
        change 0 + 1 < (1 : Fin (c.length + 2)).val at hgap
        rw [h1_val] at hgap
        omega
      let L₁ := List.expandRuns (a :: b :: c) (fun i ↦ if i ∈ A then ρ i - 1 else ρ i)
      let L₂ := List.expandRuns (a :: b :: c) (fun i ↦ if i ∈ B then ρ i - 1 else ρ i)
      have hL₁_eq : L₁ = List.replicate (ρ 0 - 1) a ++ (List.replicate (ρ 1) b ++
          List.expandRuns c
            (fun j ↦ if j.succ.succ ∈ A then ρ j.succ.succ - 1 else ρ j.succ.succ)) := by
        dsimp [L₁]
        rw [List.expandRuns_cons, List.expandRuns_cons]
        have hsucc0 : (Fin.succ 0 : Fin (c.length + 2)) = 1 := Fin.ext (by simp)
        simp [hA0, hsucc0, hA1]
      have hL₂_eq : L₂ = List.replicate (ρ 0) a ++
          List.expandRuns (b :: c) (fun j ↦ if j.succ ∈ B then ρ j.succ - 1 else ρ j.succ) := by
        dsimp [L₂]
        rw [List.expandRuns_cons]
        simp [hB0]
      have hρ0 : 1 ≤ ρ 0 := hρ 0
      have hρ1 : 1 ≤ ρ 1 := hρ 1
      have hidx_lt1 : ρ 0 - 1 < L₁.length := by
        rw [hL₁_eq, List.length_append, List.length_append, List.length_replicate,
          List.length_replicate]
        omega
      have hidx_lt2 : ρ 0 - 1 < L₂.length := by
        rw [hL₂_eq, List.length_append, List.length_replicate]
        omega
      have hget1 : L₁[ρ 0 - 1]'hidx_lt1 = b := by
        simp_rw [hL₁_eq]
        rw [List.getElem_append_right (by simp), List.getElem_append_left (by
          simp only [List.length_replicate, Nat.sub_self]
          exact hρ1)]
        simp
      have hget2 : L₂[ρ 0 - 1]'hidx_lt2 = a := by
        simp_rw [hL₂_eq]
        rw [List.getElem_append_left (by simp only [List.length_replicate]; omega)]
        simp
      have hget_eq : L₁[ρ 0 - 1]'hidx_lt1 = L₂[ρ 0 - 1]'hidx_lt2 := by congr 1
      rw [hget1, hget2] at hget_eq
      exact hab hget_eq.symm
    by_cases h10 : (0 : Fin (c.length + 2)) ∈ S₁ <;>
      by_cases h20 : (0 : Fin (c.length + 2)) ∈ S₂
    · have htail_eq :
          List.expandRuns (b :: c) (fun j ↦ if j.succ ∈ S₁ then ρ j.succ - 1 else ρ j.succ) =
            List.expandRuns (b :: c)
              (fun j ↦ if j.succ ∈ S₂ then ρ j.succ - 1 else ρ j.succ) := by
        conv_lhs at heq => rw [List.expandRuns_cons]
        conv_rhs at heq => rw [List.expandRuns_cons]
        simp only [h10, h20, ↓reduceIte] at heq
        exact List.append_cancel_left heq
      let S₁' : Finset (Fin (c.length + 1)) := Finset.univ.filter fun j ↦ j.succ ∈ S₁
      let S₂' : Finset (Fin (c.length + 1)) := Finset.univ.filter fun j ↦ j.succ ∈ S₂
      have hS1_eq : S₁ = insert 0 (S₁'.image Fin.succ) := by
        ext i; refine Fin.cases (by simp [h10]) (fun j ↦ ?_) i
        simp [S₁', Finset.mem_image]
      have hS2_eq : S₂ = insert 0 (S₂'.image Fin.succ) := by
        ext i; refine Fin.cases (by simp [h20]) (fun j ↦ ?_) i
        simp [S₂', Finset.mem_image]
      have hcard' : S₁'.card = S₂'.card := by
        have hc1 := congrArg Finset.card hS1_eq
        have hc2 := congrArg Finset.card hS2_eq
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (Fin.succ_injective (n := c.length + 1))] at hc1 hc2
        omega
      have hsub_eq := expandRuns_sub_one_injective (b :: c) hbc (fun j ↦ ρ j.succ)
        (fun j ↦ hρ j.succ) S₁' S₂' hcard'
        (fun i hi j hj hij ↦ by
          have := hn1 i.succ (Finset.mem_filter.mp hi).2 j.succ (Finset.mem_filter.mp hj).2
            (Fin.succ_lt_succ_iff.mpr hij)
          simpa using this)
        (fun i hi j hj hij ↦ by
          have := hn2 i.succ (Finset.mem_filter.mp hi).2 j.succ (Finset.mem_filter.mp hj).2
            (Fin.succ_lt_succ_iff.mpr hij)
          simpa using this)
        (by simpa [S₁', S₂'] using htail_eq)
      rw [hS1_eq, hS2_eq, hsub_eq]
    · exact False.elim (hcontra S₁ S₂ h10 h20 hn1 heq)
    · exact False.elim (hcontra S₂ S₁ h20 h10 hn2 heq.symm)
    · have htail_eq :
          List.expandRuns (b :: c) (fun j ↦ if j.succ ∈ S₁ then ρ j.succ - 1 else ρ j.succ) =
            List.expandRuns (b :: c)
              (fun j ↦ if j.succ ∈ S₂ then ρ j.succ - 1 else ρ j.succ) := by
        conv_lhs at heq => rw [List.expandRuns_cons]
        conv_rhs at heq => rw [List.expandRuns_cons]
        simp only [h10, h20, ↓reduceIte] at heq
        exact List.append_cancel_left heq
      let S₁' : Finset (Fin (c.length + 1)) := Finset.univ.filter fun j ↦ j.succ ∈ S₁
      let S₂' : Finset (Fin (c.length + 1)) := Finset.univ.filter fun j ↦ j.succ ∈ S₂
      have hS1_eq : S₁ = S₁'.image Fin.succ := by
        ext i; refine Fin.cases (by simp [h10]) (fun j ↦ ?_) i
        simp [S₁', Finset.mem_image]
      have hS2_eq : S₂ = S₂'.image Fin.succ := by
        ext i; refine Fin.cases (by simp [h20]) (fun j ↦ ?_) i
        simp [S₂', Finset.mem_image]
      have hcard' : S₁'.card = S₂'.card := by
        have hc1 := congrArg Finset.card hS1_eq
        have hc2 := congrArg Finset.card hS2_eq
        rw [Finset.card_image_of_injective _ (Fin.succ_injective (n := c.length + 1))] at hc1 hc2
        omega
      have hsub_eq := expandRuns_sub_one_injective (b :: c) hbc (fun j ↦ ρ j.succ)
        (fun j ↦ hρ j.succ) S₁' S₂' hcard'
        (fun i hi j hj hij ↦ by
          have := hn1 i.succ (Finset.mem_filter.mp hi).2 j.succ (Finset.mem_filter.mp hj).2
            (Fin.succ_lt_succ_iff.mpr hij)
          simpa using this)
        (fun i hi j hj hij ↦ by
          have := hn2 i.succ (Finset.mem_filter.mp hi).2 j.succ (Finset.mem_filter.mp hj).2
            (Fin.succ_lt_succ_iff.mpr hij)
          simpa using this)
        (by simpa [S₁', S₂'] using htail_eq)
      rw [hS1_eq, hS2_eq, hsub_eq]

private lemma card_nonAdjSubsets (r t : ℕ) (ht : t ≤ r) :
    ((Finset.univ.powersetCard t).filter fun S : Finset (Fin r) ↦
      ∀ i ∈ S, ∀ j ∈ S, i < j → i.val + 1 < j.val).card = (r - t + 1).choose t := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    have hfilt : (Finset.univ.powersetCard 0).filter (fun S : Finset (Fin r) ↦
        ∀ i ∈ S, ∀ j ∈ S, i < j → i.val + 1 < j.val) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.card_eq_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦
        ⟨h, fun i hi ↦ by rw [h] at hi; exact False.elim (Finset.notMem_empty i hi)⟩⟩
    rw [hfilt, Finset.card_singleton, Nat.choose_zero_right]
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
  let target : Finset (Finset (Fin (r - t + 1))) := Finset.univ.powersetCard t
  have htarget_card : target.card = (r - t + 1).choose t := by
    simp [target, Finset.card_powersetCard]
  rw [← htarget_card]
  symm
  refine Finset.card_bij
    (fun A hA ↦ (Finset.range t).attach.image fun j ↦
      let e := A.orderEmbOfFin (Finset.mem_powersetCard.mp hA).2
      ⟨(e ⟨j.1, Finset.mem_range.mp j.2⟩).val + j.1, by
        have hlt := (e ⟨j.1, Finset.mem_range.mp j.2⟩).isLt
        have hj := Finset.mem_range.mp j.2
        omega⟩) ?_ ?_ ?_
  · intro A hA
    let e := A.orderEmbOfFin (Finset.mem_powersetCard.mp hA).2
    let f : Fin t → Fin r :=
      fun j ↦ ⟨(e j).val + j.val, by have := (e j).isLt; have := j.isLt; omega⟩
    have hf_strict : StrictMono f := fun a b hab ↦ by
      have he := e.strictMono hab
      exact Fin.lt_def.mpr (by dsimp [f]; omega)
    have himg_eq : ((Finset.range t).attach.image fun j ↦ f ⟨j.1, Finset.mem_range.mp j.2⟩) =
        Finset.univ.image f := by
      ext x
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
        Finset.mem_univ]
      exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩, fun ⟨j, h⟩ ↦ ⟨j.1, j.2, h⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [himg_eq, Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ,
        Fintype.card_fin]
    · intro x hx y hy hxy
      rw [himg_eq] at hx hy
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      have hab : a < b := hf_strict.lt_iff_lt.mp hxy
      have he := e.strictMono hab
      dsimp [f]
      omega
  · intro A₁ h₁ A₂ h₂ heq
    let e₁ := A₁.orderEmbOfFin (Finset.mem_powersetCard.mp h₁).2
    let e₂ := A₂.orderEmbOfFin (Finset.mem_powersetCard.mp h₂).2
    let f₁ : Fin t → Fin r :=
      fun j ↦ ⟨(e₁ j).val + j.val, by have := (e₁ j).isLt; have := j.isLt; omega⟩
    let f₂ : Fin t → Fin r :=
      fun j ↦ ⟨(e₂ j).val + j.val, by have := (e₂ j).isLt; have := j.isLt; omega⟩
    have hf₁ : StrictMono f₁ := fun a b hab ↦ by
      have := e₁.strictMono hab; exact Fin.lt_def.mpr (by dsimp [f₁]; omega)
    have hf₂ : StrictMono f₂ := fun a b hab ↦ by
      have := e₂.strictMono hab; exact Fin.lt_def.mpr (by dsimp [f₂]; omega)
    have hset_eq : Finset.univ.image f₁ = Finset.univ.image f₂ := by
      have himg_eq : ∀ (f : Fin t → Fin r),
          ((Finset.range t).attach.image fun j ↦ f ⟨j.1, Finset.mem_range.mp j.2⟩) =
            Finset.univ.image f := by
        intro f
        ext x
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_range, Finset.mem_univ]
        exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩, fun ⟨j, h⟩ ↦ ⟨j.1, j.2, h⟩⟩
      rw [← himg_eq f₁, ← himg_eq f₂]
      exact heq
    have hcard1 : (Finset.univ.image f₁).card = t := by
      rw [Finset.card_image_of_injective _ hf₁.injective, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.image f₂).card = t := by
      rw [Finset.card_image_of_injective _ hf₂.injective, Finset.card_univ, Fintype.card_fin]
    have h1 : f₁ = (Finset.univ.image f₁).orderEmbOfFin hcard1 :=
      Finset.orderEmbOfFin_unique hcard1 (fun x ↦ Finset.mem_image_of_mem f₁ (Finset.mem_univ x))
        hf₁
    have h2 : f₂ = (Finset.univ.image f₂).orderEmbOfFin hcard2 :=
      Finset.orderEmbOfFin_unique hcard2 (fun x ↦ Finset.mem_image_of_mem f₂ (Finset.mem_univ x))
        hf₂
    have hord_aux : ∀ (s₁ s₂ : Finset (Fin r)) (_ : s₁ = s₂)
        (h₁ : s₁.card = t) (h₂ : s₂.card = t),
        s₁.orderEmbOfFin h₁ = s₂.orderEmbOfFin h₂ := by
      rintro s₁ _ rfl _ _
      rfl
    have hord := hord_aux (Finset.univ.image f₁) (Finset.univ.image f₂) hset_eq hcard1 hcard2
    have he_eq : ∀ j : Fin t, e₁ j = e₂ j := fun j ↦ by
      have hfun := h1.trans (congrArg DFunLike.coe hord) |>.trans h2.symm
      have hfj := congrArg Fin.val (congrFun hfun j)
      dsimp [f₁, f₂] at hfj
      exact Fin.ext (by omega)
    have himg1 : Finset.univ.image e₁ = A₁ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem A₁ _ j, fun hx ↦ by
        let iso := A₁.orderIsoOfFin (Finset.mem_powersetCard.mp h₁).2
        exact ⟨iso.symm ⟨x, hx⟩, by simp [e₁, Finset.orderEmbOfFin, iso]⟩⟩
    have himg2 : Finset.univ.image e₂ = A₂ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem A₂ _ j, fun hx ↦ by
        let iso := A₂.orderIsoOfFin (Finset.mem_powersetCard.mp h₂).2
        exact ⟨iso.symm ⟨x, hx⟩, by simp [e₂, Finset.orderEmbOfFin, iso]⟩⟩
    rw [← himg1, ← himg2]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (he_eq j).symm.trans hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, (he_eq j).trans hj⟩⟩
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSc, hSna⟩
    have hcardS : S.card = t := (Finset.mem_powersetCard.mp hSc).2
    let f := S.orderEmbOfFin hcardS
    have hge_idx : ∀ j : Fin t, j.val ≤ (f j).val := fun j ↦ by
      induction hjv : j.val generalizing j with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        let j' : Fin t := ⟨k, by omega⟩
        have hji : j' < j := Fin.lt_def.mpr (by simp [j', hjv])
        have hf_lt := f.strictMono hji
        have hk := ih j' rfl
        omega
    have hle_top : ∀ j : Fin t, (f j).val + (t - 1 - j.val) ≤ (f ⟨t - 1, by omega⟩).val := by
      intro j
      suffices ∀ d : ℕ, ∀ j : Fin t, t - 1 - j.val = d →
          (f j).val + d ≤ (f ⟨t - 1, by omega⟩).val from this (t - 1 - j.val) j rfl
      intro d
      induction d with
      | zero =>
        intro j hj
        have hjeq : j = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq, add_zero]
      | succ d ih =>
        intro j hj
        let j' : Fin t := ⟨j.val + 1, by omega⟩
        have hij : j < j' := Fin.lt_def.mpr (by simp [j'])
        have hih := ih j' (by simp [j']; omega)
        have hf_lt : (f j).val < (f j').val := f.strictMono hij
        omega
    let g : Fin t → Fin (r - t + 1) := fun j ↦ ⟨(f j).val - j.val, by
      have hlt := (f ⟨t - 1, by omega⟩).isLt
      have htop := hle_top j
      have hj := j.isLt
      omega⟩
    have hg_strict : StrictMono g := fun a b hab ↦ by
      suffices ∀ d : ℕ, ∀ a b : Fin t, b.val - a.val = d → a < b → (g a).val < (g b).val from
        this (b.val - a.val) a b rfl hab
      intro d
      induction d with
      | zero => intro a b hd hab; exfalso; have : a.val < b.val := hab; omega
      | succ d ih =>
        intro a b hd hab
        by_cases hd0 : d = 0
        · subst hd0
          have hna' := hSna (f a) (Finset.orderEmbOfFin_mem S hcardS a)
            (f b) (Finset.orderEmbOfFin_mem S hcardS b) (f.strictMono hab)
          have h1 := hge_idx a
          have h2 := hge_idx b
          have ha : a.val < b.val := hab
          dsimp [g]; omega
        · let m : Fin t := ⟨a.val + 1, by omega⟩
          have hm_val : m.val = a.val + 1 := rfl
          have ham : a < m := Fin.lt_def.mpr (by simp [m])
          have hmb : m < b := Fin.lt_def.mpr (by simp [m]; omega)
          have h1' := hSna (f a) (Finset.orderEmbOfFin_mem S hcardS a)
            (f m) (Finset.orderEmbOfFin_mem S hcardS m) (f.strictMono ham)
          have h2' := ih m b (by simp [m]; omega) hmb
          have h1 := hge_idx a
          have h3 := hge_idx m
          dsimp [g] at h2' ⊢
          rw [hm_val] at h2' h3
          omega
    let A : Finset (Fin (r - t + 1)) := Finset.univ.image g
    have hA_card : A.card = t := by
      rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA_card⟩, ?_⟩
    have he_eq : g = A.orderEmbOfFin hA_card :=
      Finset.orderEmbOfFin_unique hA_card
        (fun x ↦ Finset.mem_image_of_mem g (Finset.mem_univ x)) hg_strict
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hej : (f ⟨j, hj⟩).val - j = (A.orderEmbOfFin hA_card ⟨j, hj⟩).val := by
        simpa [g] using congrArg Fin.val (congrFun he_eq ⟨j, hj⟩)
      have hge : j ≤ (f ⟨j, hj⟩).val := hge_idx ⟨j, hj⟩
      have hxeq : (⟨(A.orderEmbOfFin hA_card ⟨j, hj⟩).val + j, by
          have := (A.orderEmbOfFin hA_card ⟨j, hj⟩).isLt; omega⟩ : Fin r) = f ⟨j, hj⟩ := by
        ext; change (A.orderEmbOfFin hA_card ⟨j, hj⟩).val + j = (f ⟨j, hj⟩).val; omega
      rw [hxeq]
      exact Finset.orderEmbOfFin_mem S hcardS ⟨j, hj⟩
    · intro hx
      let iso := S.orderIsoOfFin hcardS
      let j : Fin t := iso.symm ⟨x, hx⟩
      have hfj : f j = x := by simp [f, Finset.orderEmbOfFin, iso, j]
      refine ⟨j.1, j.isLt, ?_⟩
      have hej : (f j).val - j.val = (A.orderEmbOfFin hA_card j).val := by
        simpa [g] using congrArg Fin.val (congrFun he_eq j)
      have hge := hge_idx j
      rw [← hfj]
      ext
      change (A.orderEmbOfFin hA_card ⟨j.1, j.2⟩).val + j.1 = (f j).val
      have hjeq : (⟨j.1, j.2⟩ : Fin t) = j := rfl
      rw [hjeq]
      omega

/-- Levenshtein lower bound: $\binom{r(\mathbf{x}) - t + 1}{t} \le |\mathcal{D}_t(\mathbf{x})|$
for any `t ≤ r(x)`. -/
theorem choose_sub_le_card_delBall {n t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (ht : t ≤ (List.ofFn x).numRuns) :
    ((List.ofFn x).numRuns - t + 1).choose t ≤ (delBall t x).card := by
  classical
  let l := List.ofFn x
  let c := l.collapse
  let ρ := (List.runTupleOfWord l).1
  let r := l.numRuns
  change (r - t + 1).choose t ≤ (delBall t x).card
  change t ≤ r at ht
  have hc_len : c.length = r := rfl
  have hρ_pos : ∀ i : Fin c.length, 1 ≤ ρ i := (List.runTupleOfWord l).2
  have hsum_ρ : ∑ i : Fin c.length, ρ i = n := by
    rw [← length_expandRuns_eq_sum c ρ, List.expandRuns_runTupleOfWord]
    simp [l]
  let nonAdj := (Finset.univ.powersetCard t).filter fun S : Finset (Fin c.length) ↦
    ∀ i ∈ S, ∀ j ∈ S, i < j → i.val + 1 < j.val
  have hnonAdj_card : nonAdj.card = (r - t + 1).choose t := by
    simpa [nonAdj, hc_len] using card_nonAdjSubsets c.length t (hc_len ▸ ht)
  rw [← hnonAdj_card, ← Finset.card_attach]
  have hsub_len : ∀ S ∈ nonAdj,
      (List.expandRuns c (fun i ↦ if i ∈ S then ρ i - 1 else ρ i)).length = n - t := by
    intro S hS
    have hcardS : S.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rw [length_expandRuns_eq_sum]
    have hsplit : ∑ i : Fin c.length, (if i ∈ S then ρ i - 1 else ρ i) +
        ∑ i : Fin c.length, (if i ∈ S then 1 else 0) = ∑ i : Fin c.length, ρ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hρ_pos i
      split_ifs <;> omega
    have hS_sum : (∑ i : Fin c.length, if i ∈ S then 1 else 0) = S.card := by simp
    omega
  refine Finset.card_le_card_of_injOn
    (fun S j ↦ (List.expandRuns c (fun i ↦ if i ∈ S.1 then ρ i - 1 else ρ i))[j.1]'(by
      rw [hsub_len S.1 S.2]; exact j.isLt)) ?_ ?_
  · intro S _
    rw [Finset.mem_coe, mem_delBall_iff, isSubseqOf_iff_sublist]
    have hof : List.ofFn (fun j : Fin (n - t) ↦
        (List.expandRuns c (fun i ↦ if i ∈ S.1 then ρ i - 1 else ρ i))[j.1]'(by
          rw [hsub_len S.1 S.2]; exact j.isLt)) =
        List.expandRuns c (fun i ↦ if i ∈ S.1 then ρ i - 1 else ρ i) := by
      refine List.ext_getElem (by simp [hsub_len S.1 S.2]) fun j hj1 hj2 ↦ by simp
    rw [hof]
    have hexp : List.ofFn x = List.expandRuns c ρ := (List.expandRuns_runTupleOfWord l).symm
    rw [hexp]
    refine expandRuns_sublist_of_le c fun i ↦ ?_
    split_ifs <;> omega
  · intro S₁ _ S₂ _ heq
    have hof : ∀ (S : {S : Finset (Fin c.length) // S ∈ nonAdj}),
        List.ofFn (fun j : Fin (n - t) ↦
          (List.expandRuns c (fun i ↦ if i ∈ S.1 then ρ i - 1 else ρ i))[j.1]'(by
            rw [hsub_len S.1 S.2]; exact j.isLt)) =
          List.expandRuns c (fun i ↦ if i ∈ S.1 then ρ i - 1 else ρ i) := fun S ↦
      List.ext_getElem (by simp [hsub_len S.1 S.2]) fun j hj1 hj2 ↦ by simp
    have hlist_eq : List.expandRuns c (fun i ↦ if i ∈ S₁.1 then ρ i - 1 else ρ i) =
        List.expandRuns c (fun i ↦ if i ∈ S₂.1 then ρ i - 1 else ρ i) := by
      dsimp only at heq
      rw [← hof S₁, ← hof S₂, heq]
    exact Subtype.ext (expandRuns_sub_one_injective c (List.isChain_ne_collapse l) ρ hρ_pos
      S₁.1 S₂.1
      ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp S₁.2).1).2.trans
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S₂.2).1).2.symm)
      (Finset.mem_filter.mp S₁.2).2 (Finset.mem_filter.mp S₂.2).2 hlist_eq)

/-- Levenshtein upper bound: $|\mathcal{D}_t(\mathbf{x})| \le \binom{r(\mathbf{x}) + t - 1}{t}$
for any `t ≤ r(x)`. -/
theorem card_delBall_le_choose_add {n t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (ht : t ≤ (List.ofFn x).numRuns) :
    (delBall t x).card ≤ ((List.ofFn x).numRuns + t - 1).choose t := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    have hsub : delBall 0 x ⊆ {x} := by
      intro y hy
      rw [mem_delBall_iff, isSubseqOf_same_length_iff] at hy
      exact Finset.mem_singleton.mpr hy
    exact (Finset.card_le_card hsub).trans (by simp)
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
  let l := List.ofFn x
  let c := l.collapse
  let ρ := (List.runTupleOfWord l).1
  let r := l.numRuns
  have hr_pos : 1 ≤ r := ht_pos.trans ht
  have hc_len : c.length = r := rfl
  have hsum_ρ : ∑ i : Fin c.length, ρ i = n := by
    rw [← length_expandRuns_eq_sum c ρ, List.expandRuns_runTupleOfWord]
    simp [l]
  have hcomp_card : (Combinatorics.posCompositionsOfLength c.length (t + c.length)).card =
      (r + t - 1).choose t := by
    rw [Combinatorics.card_posCompositionsOfLength_of_one_le (hc_len ▸ hr_pos) (by omega), hc_len]
    have hsym : (r + t - 1).choose t = (r + t - 1).choose (r - 1) := by
      rw [← Nat.choose_symm (by omega : t ≤ r + t - 1)]
      congr 1
      omega
    rw [hsym]
    congr 1
    omega
  rw [← hcomp_card, ← Finset.card_attach]
  have hex : ∀ y ∈ delBall t x,
      ∃ d : {d : List ℕ // d ∈ Combinatorics.posCompositionsOfLength c.length (t + c.length)},
        List.ofFn y = List.expandRuns c fun i ↦ ρ i - (d.1.getD i.1 1 - 1) := by
    intro y hy
    rw [mem_delBall_iff, isSubseqOf_iff_sublist] at hy
    have hexp : l = List.expandRuns c ρ := (List.expandRuns_runTupleOfWord l).symm
    rw [show List.ofFn x = l from rfl, hexp] at hy
    obtain ⟨ρ', hle, hy_eq⟩ := exists_expandRuns_of_sublist_expandRuns c ρ (List.ofFn y) hy
    have hlen_y : ∑ i : Fin c.length, ρ' i = n - t := by
      have hlen := congrArg List.length hy_eq
      rw [List.length_ofFn, length_expandRuns_eq_sum] at hlen
      exact hlen.symm
    have hle_tn : t ≤ n := ht.trans (by simpa [r, l] using List.numRuns_le_length l)
    have hsum_diff : ∑ i : Fin c.length, (ρ i - ρ' i) = t := by
      have hadd : ∑ i : Fin c.length, (ρ i - ρ' i) + ∑ i : Fin c.length, ρ' i =
          ∑ i : Fin c.length, ρ i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      omega
    let d : List ℕ := List.ofFn fun i : Fin c.length ↦ (ρ i - ρ' i) + 1
    have hd_mem : d ∈ Combinatorics.posCompositionsOfLength c.length (t + c.length) := by
      rw [Combinatorics.mem_posCompositionsOfLength_iff]
      refine ⟨by simp [d], fun k hk ↦ ?_, ?_⟩
      · rcases List.mem_ofFn.mp hk with ⟨i, rfl⟩; omega
      · rw [List.sum_ofFn, Finset.sum_add_distrib, hsum_diff]
        simp
    refine ⟨⟨d, hd_mem⟩, ?_⟩
    rw [hy_eq]
    congr 1
    funext i
    simp only [d, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some, Nat.add_sub_cancel]
    exact (Nat.sub_sub_self (hle i)).symm
  refine Finset.card_le_card_of_injOn
    (fun y ↦ (Classical.choose (hex y.1 y.2)).1) ?_ ?_
  · intro y _
    exact (Classical.choose (hex y.1 y.2)).2
  · intro y₁ _ y₂ _ heq
    have h1 := Classical.choose_spec (hex y₁.1 y₁.2)
    have h2 := Classical.choose_spec (hex y₂.1 y₂.2)
    have hof_eq : List.ofFn y₁.1 = List.ofFn y₂.1 := by
      dsimp only at heq
      rw [h1, h2, heq]
    exact Subtype.ext (List.ofFn_injective hof_eq)

/-- Lemma 4.4 (`lem_lowerbounddelball`): Levenshtein deletion-ball bounds
$\binom{r(\mathbf{x}) - t + 1}{t} \le |\mathcal{D}_t(\mathbf{x})| \le
\binom{r(\mathbf{x}) + t - 1}{t}$ for `t ≤ r(x)`. -/
theorem card_delBall_bounds {n t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (ht : t ≤ (List.ofFn x).numRuns) :
    ((List.ofFn x).numRuns - t + 1).choose t ≤ (delBall t x).card ∧
      (delBall t x).card ≤ ((List.ofFn x).numRuns + t - 1).choose t :=
  ⟨choose_sub_le_card_delBall x ht, card_delBall_le_choose_add x ht⟩

end LevenshteinBounds

/-! ### 3. Display (14): Generalized sphere-packing bound in $\mathcal{V}_{2,k,n}$ -/

section Display14

/-- Display `(14)` (`eq_GSPB`, for $q = 2$, $k \ge 1$, $n \ge 2$):
$A_{2,k}^D(n; (1,0,\ldots,0)) \le \sum_{v \in \mathcal{V}_{2,k,n}} \frac{1}{r(\mathbf{y}_1)}$. -/
theorem maxDelCodeCard_two_le_sum_inv_numRuns {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (maxDelCodeCard 2 k n (firstDelVec k) : ℝ) ≤
      ∑ v ∈ delOutputSpace 2 k n,
        (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) := by
  obtain ⟨C, hC, hC_card⟩ := exists_card_eq_maxDelCodeCard 2 k n (firstDelVec k)
  rw [← hC_card]
  have hdisj := isDelCDCC_iff_pairwiseDisjoint.mp hC
  have hball_ge : ∀ s ∈ C,
      (1 : ℝ) ≤ ∑ v ∈ delTupleBall (firstDelVec k) s,
        (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) := by
    intro s _
    have hcard_ball : (delTupleBall (firstDelVec k) s).card =
        (List.ofFn (seqRow s ⟨0, hk⟩)).numRuns := by
      rw [card_delTupleBall_eq]
      have h0 : (delBall (firstDelVec k ⟨0, hk⟩) (seqRow s ⟨0, hk⟩)).card =
          (List.ofFn (seqRow s ⟨0, hk⟩)).numRuns := by
        simpa using card_delBall_one_eq_numRuns (by omega : 1 ≤ n) (seqRow s ⟨0, hk⟩)
      have hrest : ∀ i : Fin k, i ≠ ⟨0, hk⟩ →
          (delBall (firstDelVec k i) (seqRow s i)).card = 1 := by
        intro i hi
        have hival : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
        have hf0 : firstDelVec k i = 0 := by simp [hival]
        rw [hf0]
        have hsingleton : delBall 0 (seqRow s i) = {seqRow s i} := by
          ext y
          rw [mem_delBall_iff, isSubseqOf_same_length_iff, Finset.mem_singleton]
        rw [hsingleton, Finset.card_singleton]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hk⟩)]
      rw [h0, Finset.prod_eq_one (fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1), mul_one]
    have hterm_ge : ∀ v ∈ delTupleBall (firstDelVec k) s,
        (1 : ℝ) / ((List.ofFn (seqRow s ⟨0, hk⟩)).numRuns : ℝ) ≤
          (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) := by
      intro v hv
      have hsub : IsSubseqOf (seqRow s ⟨0, hk⟩) (v ⟨0, hk⟩) :=
        (mem_delTupleBall_iff.mp hv) ⟨0, hk⟩
      have hle : (List.ofFn (v ⟨0, hk⟩)).numRuns ≤ (List.ofFn (seqRow s ⟨0, hk⟩)).numRuns :=
        numRuns_le_of_isSubseqOf hsub
      have hn_len : 1 ≤ n - firstDelVec k ⟨0, hk⟩ := by simp; omega
      have hv_pos : 0 < (List.ofFn (v ⟨0, hk⟩)).numRuns :=
        one_le_numRuns_ofFn hn_len (v ⟨0, hk⟩)
      have hle_r : ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) ≤
          ((List.ofFn (seqRow s ⟨0, hk⟩)).numRuns : ℝ) := by exact_mod_cast hle
      exact one_div_le_one_div_of_le (by exact_mod_cast hv_pos) hle_r
    have hr_pos : (0 : ℝ) < ((List.ofFn (seqRow s ⟨0, hk⟩)).numRuns : ℝ) := by
      exact_mod_cast one_le_numRuns_ofFn (by omega) (seqRow s ⟨0, hk⟩)
    calc (1 : ℝ)
        = ((delTupleBall (firstDelVec k) s).card : ℝ) *
            ((1 : ℝ) / ((List.ofFn (seqRow s ⟨0, hk⟩)).numRuns : ℝ)) := by
          rw [hcard_ball]; field_simp
      _ = ∑ _v ∈ delTupleBall (firstDelVec k) s,
            (1 : ℝ) / ((List.ofFn (seqRow s ⟨0, hk⟩)).numRuns : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ delTupleBall (firstDelVec k) s,
            (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) :=
          Finset.sum_le_sum hterm_ge
  have hsum_bi :
      ∑ s ∈ C, ∑ v ∈ delTupleBall (firstDelVec k) s,
          (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) =
        ∑ v ∈ C.biUnion (delTupleBall (firstDelVec k)),
          (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) :=
    (Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ hdisj hc₁ hc₂ hne)).symm
  calc (C.card : ℝ)
      = ∑ _s ∈ C, (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ C, ∑ v ∈ delTupleBall (firstDelVec k) s,
          (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) := Finset.sum_le_sum hball_ge
    _ = ∑ v ∈ C.biUnion (delTupleBall (firstDelVec k)),
          (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) := hsum_bi
    _ ≤ ∑ v ∈ delOutputSpace 2 k n,
          (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨s, _, hvs⟩
        exact mem_delOutputSpace_iff.mpr ⟨s, hvs⟩

/-- Variant of display `(14)` using `(fun i ↦ if i = 0 then 1 else 0)` under `[NeZero k]`. -/
theorem maxDelCodeCard_two_le_sum_inv_numRuns' {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (maxDelCodeCard 2 k n (fun i ↦ if i = 0 then 1 else 0) : ℝ) ≤
      ∑ v ∈ delOutputSpace 2 k n,
        (1 : ℝ) / ((List.ofFn (v ⟨0, NeZero.pos k⟩)).numRuns : ℝ) := by
  simpa [firstDelVec_eq_ite_zero k] using
    maxDelCodeCard_two_le_sum_inv_numRuns (NeZero.pos k) hn

end Display14

end Papers.arxiv_2602_16406
