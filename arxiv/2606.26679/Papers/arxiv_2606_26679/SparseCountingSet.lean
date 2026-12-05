module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.CountingSet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse Counting-Sets, Sparsity Invariant, Size Bounds, and Merge Cost

This module formalizes Definition 9, Lemma 1 (`lemma:ineq-ell`), Lemma 2 (`lemma:sparseness`),
and Proposition 2 (`prop:merge-cost`) of Martin Berglund, Brink van der Merwe, and Sicheol Sung,
*Efficient Regex Matching with Sparse Counting-Sets* (`arXiv:2606.26679`, `main.tex:999-1116`).

## Main definitions

- `CountingSet.ListIsSparse`, `CountingSet.IsSparse`: triple-gap sparsity invariant
  `ℓ_i - ℓ_{i+2} > k` (`main.tex:1040-1043`).
- `CountingSet.sparseAddOne`, `CountingSet.sparsifyFull`, `CountingSet.sparsifyNaiveM`,
  `CountingSet.sparsifySmartM`, `CountingSet.sparseMergeOrderedM`, `CountingSet.sparseMergeM`,
  `CountingSet.sparseMerge`: sparse counting-set operations (`main.tex:1012-1035`).
- `CountingSet.ReachableSparse`: inductive closure under Algorithm 1 sparse operations.
- `CountingSet.ceilDiv`, `CountingSet.sparseBound` (`H'(l, h)`), `CountingSet.mergeWindowBound`.

## Main results

- `CountingSet.lemma_ineq_ell`: Lemma 1 (`main.tex:1040-1059`).
- `CountingSet.lemma_sparseness`: Lemma 2 (`main.tex:1066-1091`).
- `CountingSet.prop_merge_cost_active_elements`, `CountingSet.prop_merge_cost_smart_triples`,
  `CountingSet.prop_merge_cost_literal_triples`,
  `CountingSet.literal_sparseMerge_exceeds_prop2_bound`:
  Proposition 2 (`main.tex:1100-1102`) plus the compiling boundary witness for the literal
  Definition 9 stopping rule.
- `CountingSet.sparseMergeM_time_le_min_offset`, `CountingSet.sparseMergeM_time_le_size`:
  amortized and worst-case `TimeM ℕ` cost bounds for `sparseMergeM`.
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib.Algorithms.Lean

namespace CountingSet

/-! ### Sparse Operations and Sparsification (`main.tex:1012-1035`) -/

/-- Triple-gap sparsity predicate on a list of offsets: `l[i] - l[i + 2] > k` for all valid `i`
(`main.tex:1040-1043`). -/
@[expose]
def ListIsSparse (k : ℕ∞) (l : List ℕ) : Prop :=
  ∀ i : ℕ, (hi : i + 2 < l.length) → k < ((l[i] - l[i + 2] : ℕ) : ℕ∞)

/-- Sparsity invariant for a counting-set `s` (`main.tex:1040-1043`). -/
@[expose]
def IsSparse (s : CountingSet) : Prop :=
  ListIsSparse (gap s.low s.high) s.list

/-- Sparse `add₁` operation (`main.tex:1021-1025`). -/
@[expose]
def sparseAddOne (s : CountingSet) : CountingSet :=
  let s' := s.addOne
  let k := gap s.low s.high
  let l'' :=
    match s'.list with
    | a :: b :: c :: rest => if ((a - c : ℕ) : ℕ∞) ≤ k then a :: c :: rest else a :: b :: c :: rest
    | xs => xs
  ⟨s'.offset, l'', s'.low, s'.high⟩

@[simp] theorem sparseAddOne_offset (s : CountingSet) : s.sparseAddOne.offset = s.offset := rfl
@[simp] theorem sparseAddOne_low (s : CountingSet) : s.sparseAddOne.low = s.low := rfl
@[simp] theorem sparseAddOne_high (s : CountingSet) : s.sparseAddOne.high = s.high := rfl
theorem sparseAddOne_list_eq (s : CountingSet) :
    s.sparseAddOne.list =
      match s.addOne.list with
      | a :: b :: c :: rest =>
        if ((a - c : ℕ) : ℕ∞) ≤ gap s.low s.high then a :: c :: rest else a :: b :: c :: rest
      | xs => xs := rfl

/-- Full left-to-right greedy triple sparsification. -/
@[expose]
def sparsifyFull (k : ℕ∞) : List ℕ → List ℕ
  | a :: b :: c :: rest =>
    if ((a - c : ℕ) : ℕ∞) ≤ k then sparsifyFull k (a :: c :: rest)
    else a :: sparsifyFull k (b :: c :: rest)
  | xs => xs
termination_by xs => xs.length

/-- Literal Definition 9 (`main.tex:1029-1033`) triple sparsification stopping when
`ℓ'_{i-1} < thresh`, charging `1` tick per triple investigated. -/
@[expose]
def sparsifyNaiveM (k : ℕ∞) (thresh : ℕ) : List ℕ → TimeM ℕ (List ℕ)
  | a :: b :: c :: rest =>
    if a < thresh then pure (a :: b :: c :: rest)
    else if ((a - c : ℕ) : ℕ∞) ≤ k then do
      TimeM.tick 1
      sparsifyNaiveM k thresh (a :: c :: rest)
    else do
      TimeM.tick 1
      let tail ← sparsifyNaiveM k thresh (b :: c :: rest)
      pure (a :: tail)
  | xs => pure xs
termination_by xs => xs.length

/-- Tightened early-stop triple sparsification: stops when `a < thresh`, and also stops
immediately after removing an element `b < thresh` (valid because the `< thresh` suffix of `ℓ¹`
is already sparse, so `a - d > b - d > k` holds automatically). -/
@[expose]
def sparsifySmartM (k : ℕ∞) (thresh : ℕ) : List ℕ → TimeM ℕ (List ℕ)
  | a :: b :: c :: rest =>
    if a < thresh then pure (a :: b :: c :: rest)
    else if ((a - c : ℕ) : ℕ∞) ≤ k then
      if b < thresh then do
        TimeM.tick 1
        pure (a :: c :: rest)
      else do
        TimeM.tick 1
        sparsifySmartM k thresh (a :: c :: rest)
    else do
      TimeM.tick 1
      let tail ← sparsifySmartM k thresh (b :: c :: rest)
      pure (a :: tail)
  | xs => pure xs
termination_by xs => xs.length

/-- Ordered sparse merge (`s₂.offset ≤ s₁.offset`) using tightened early stopping. -/
@[expose]
def sparseMergeOrderedM (s₁ s₂ : CountingSet) : TimeM ℕ CountingSet := do
  let m ← mergeOrderedM s₁ s₂
  let l'' ← sparsifySmartM (gap s₁.low s₁.high) (s₁.offset - s₂.offset) m.list
  pure ⟨m.offset, l'', m.low, m.high⟩

/-- Symmetric timed sparse merge (`main.tex:1027-1033`). -/
@[expose]
def sparseMergeM (s₁ s₂ : CountingSet) : TimeM ℕ CountingSet :=
  if s₂.offset ≤ s₁.offset then sparseMergeOrderedM s₁ s₂ else sparseMergeOrderedM s₂ s₁

/-- Pure sparse merge `sparseMerge(s₁, s₂)`. -/
@[expose]
def sparseMerge (s₁ s₂ : CountingSet) : CountingSet :=
  (sparseMergeM s₁ s₂).ret

theorem sparseMerge_of_le {s₁ s₂ : CountingSet} (ho : s₂.offset ≤ s₁.offset) :
    sparseMerge s₁ s₂ = (sparseMergeOrderedM s₁ s₂).ret := by simp [sparseMerge, sparseMergeM, ho]
theorem sparseMerge_of_gt {s₁ s₂ : CountingSet} (ho : ¬ s₂.offset ≤ s₁.offset) :
    sparseMerge s₁ s₂ = (sparseMergeOrderedM s₂ s₁).ret := by simp [sparseMerge, sparseMergeM, ho]

/-- Ordered sparse merge with the literal Definition 9 stopping rule (`main.tex:1032`). -/
@[expose]
def sparseMergeLiteralOrderedM (s₁ s₂ : CountingSet) : TimeM ℕ CountingSet := do
  let m ← mergeOrderedM s₁ s₂
  let l'' ← sparsifyNaiveM (gap s₁.low s₁.high) (s₁.offset - s₂.offset) m.list
  pure ⟨m.offset, l'', m.low, m.high⟩

theorem listIsSparse_cons_iff {k : ℕ∞} {a : ℕ} {xs : List ℕ} :
    ListIsSparse k (a :: xs) ↔
      ListIsSparse k xs ∧
      ∀ (b c : ℕ) (rest : List ℕ), xs = b :: c :: rest → k < ((a - c : ℕ) : ℕ∞) := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun b c rest heq ↦ ?_⟩
    · have := h (i + 1) (by simp only [List.length_cons]; omega)
      simpa using this
    · subst heq
      have := h 0 (by simp)
      simpa using this
  · rintro ⟨hxs, hhead⟩ i hi
    cases i with
    | zero =>
      cases xs with
      | nil => simp at hi
      | cons b tl =>
        cases tl with
        | nil => simp at hi
        | cons c rest => simpa using hhead b c rest rfl
    | succ i' => simpa using hxs i' (by simp only [List.length_cons] at hi; omega)

theorem sparsifyFull_sublist (k : ℕ∞) (xs : List ℕ) :
    (sparsifyFull k xs).Sublist xs := by
  fun_induction sparsifyFull k xs with
  | case1 a b c rest hle ih =>
    exact ih.trans (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl _)))
  | case2 a b c rest _ ih => exact List.Sublist.cons_cons a ih
  | case3 xs _ => exact List.Sublist.refl _

theorem sparsifyFull_head? (k : ℕ∞) (xs : List ℕ) :
    (sparsifyFull k xs).head? = xs.head? := by
  fun_induction sparsifyFull k xs with
  | case1 a b c rest hle ih => simpa using ih
  | case2 a b c rest _ _ => rfl
  | case3 xs _ => rfl

theorem sparsifyFull_isChain {k : ℕ∞} {xs : List ℕ} (hc : xs.IsChain (· > ·)) :
    (sparsifyFull k xs).IsChain (· > ·) := by
  rw [List.isChain_iff_pairwise] at hc ⊢
  exact hc.sublist (sparsifyFull_sublist k xs)

theorem sparsifyFull_isSparse {k : ℕ∞} {xs : List ℕ} (hc : xs.IsChain (· > ·)) :
    ListIsSparse k (sparsifyFull k xs) := by
  fun_induction sparsifyFull k xs with
  | case1 a b c rest hle ih =>
    have hc' : (a :: c :: rest).IsChain (· > ·) := by
      rw [List.isChain_iff_pairwise] at hc ⊢
      exact hc.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl _)))
    exact ih hc'
  | case2 a b c rest hgt ih =>
    rw [listIsSparse_cons_iff]
    refine ⟨ih hc.tail, fun b' c' rest' heq ↦ ?_⟩
    have hsub := sparsifyFull_sublist k (b :: c :: rest)
    rw [heq] at hsub
    have hhd := sparsifyFull_head? k (b :: c :: rest)
    rw [heq] at hhd
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hc'_mem : c' ∈ c :: rest := by
      have hsub_tail : (c' :: rest').Sublist (c :: rest) := by
        cases hsub with
        | cons _ hsub' =>
          have hb_mem : b' ∈ c :: rest := hsub'.subset (by simp)
          have hlt := head_ge_of_isChain hc.tail hb_mem
          omega
        | cons_cons _ hsub' => exact hsub'
      exact hsub_tail.subset (by simp)
    have hc'_le : c' ≤ c := by
      rcases List.mem_cons.mp hc'_mem with rfl | hc'_mem
      · exact le_rfl
      · exact Nat.le_of_lt (head_ge_of_isChain hc.tail.tail hc'_mem)
    have hgt' : k < ((a - c : ℕ) : ℕ∞) := lt_of_not_ge hgt
    have hca : c ≤ a := by
      have hab : b' < a := head_ge_of_isChain hc List.mem_cons_self
      have hbc : c < b' := head_ge_of_isChain hc.tail List.mem_cons_self
      omega
    exact lt_of_lt_of_le hgt' (by exact_mod_cast (show a - c ≤ a - c' by omega))
  | case3 xs h =>
    intro i hi
    match xs with
    | [] | [_] | [_, _] => simp at hi
    | a :: b :: c :: rest => exact (h a b c rest rfl).elim

theorem sparsifyFull_of_isSparse {k : ℕ∞} {xs : List ℕ} (hs : ListIsSparse k xs) :
    sparsifyFull k xs = xs := by
  fun_induction sparsifyFull k xs with
  | case1 a b c rest hle _ =>
    have hgt := hs 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hgt
    exact absurd hle (not_le_of_gt hgt)
  | case2 a b c rest _ ih => rw [ih ((listIsSparse_cons_iff.mp hs).1)]
  | case3 xs _ => rfl

private theorem hsuf_drop_second {k : ℕ∞} {thresh a b c : ℕ} {rest : List ℕ}
    (hge : ¬ a < thresh)
    (hsuf : ∀ ys : List ℕ, ys.IsSuffix (a :: b :: c :: rest) →
      (∀ y ∈ ys, y < thresh) → ListIsSparse k ys) :
    ∀ ys : List ℕ, ys.IsSuffix (a :: c :: rest) →
      (∀ y ∈ ys, y < thresh) → ListIsSparse k ys := by
  intro ys hys hall
  cases ys with
  | nil => intro i hi; simp at hi
  | cons z zs =>
    have hza : z < a := by have := hall z (by simp); omega
    have hmem_rest : (z :: zs).IsSuffix (c :: rest) := by
      obtain ⟨pre, hpre⟩ := hys
      cases pre with
      | nil => injection hpre with h1 _; omega
      | cons _ ps => injection hpre with _ htail; exact ⟨ps, htail⟩
    exact hsuf (z :: zs) (hmem_rest.trans ((List.suffix_cons b _).trans (List.suffix_cons a _)))
      hall

/-- When the `< thresh` suffix of a strictly decreasing list is already sparse, both
`sparsifyNaiveM` and `sparsifySmartM` compute the exact same list as `sparsifyFull`. -/
theorem sparsifyNaiveM_ret_eq {k : ℕ∞} {thresh : ℕ} {xs : List ℕ}
    (hc : xs.IsChain (· > ·))
    (hsuf : ∀ ys : List ℕ, ys.IsSuffix xs → (∀ y ∈ ys, y < thresh) → ListIsSparse k ys) :
    (sparsifyNaiveM k thresh xs).ret = sparsifyFull k xs := by
  fun_induction sparsifyNaiveM k thresh xs with
  | case1 a b c rest hlt =>
    have hall : ∀ y ∈ a :: b :: c :: rest, y < thresh := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · exact lt_trans (head_ge_of_isChain hc hy) hlt
    simp [sparsifyFull_of_isSparse (hsuf (a :: b :: c :: rest) (List.suffix_refl _) hall)]
  | case2 a b c rest hge hle ih =>
    have hc' : (a :: c :: rest).IsChain (· > ·) := by
      rw [List.isChain_iff_pairwise] at hc ⊢
      exact hc.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl _)))
    have hstep := ih hc' (hsuf_drop_second hge hsuf)
    simp only [TimeM.ret_bind, sparsifyFull, hle, ↓reduceIte]
    exact hstep
  | case3 a b c rest hge hgt ih =>
    have hsuf' : ∀ ys, ys.IsSuffix (b :: c :: rest) → (∀ y ∈ ys, y < thresh) →
        ListIsSparse k ys :=
      fun ys hys hall ↦ hsuf ys (hys.trans (List.suffix_cons a _)) hall
    have hstep := ih hc.tail hsuf'
    simp only [TimeM.ret_bind, TimeM.ret_pure, sparsifyFull, hgt, ↓reduceIte]
    exact congrArg (List.cons a) hstep
  | case4 xs h =>
    match xs with
    | [] | [_] | [_, _] => simp [sparsifyFull]
    | a :: b :: c :: rest => exact (h a b c rest rfl).elim

theorem sparsifySmartM_ret_eq {k : ℕ∞} {thresh : ℕ} {xs : List ℕ}
    (hc : xs.IsChain (· > ·))
    (hsuf : ∀ ys : List ℕ, ys.IsSuffix xs → (∀ y ∈ ys, y < thresh) → ListIsSparse k ys) :
    (sparsifySmartM k thresh xs).ret = sparsifyFull k xs := by
  fun_induction sparsifySmartM k thresh xs with
  | case1 a b c rest hlt =>
    have hall : ∀ y ∈ a :: b :: c :: rest, y < thresh := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · exact lt_trans (head_ge_of_isChain hc hy) hlt
    simp [sparsifyFull_of_isSparse (hsuf (a :: b :: c :: rest) (List.suffix_refl _) hall)]
  | case2 a b c rest hge hle hblt =>
    have hall : ∀ y ∈ b :: c :: rest, y < thresh := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hblt
      · exact lt_trans (head_ge_of_isChain hc.tail hy) hblt
    have hsp_b : ListIsSparse k (b :: c :: rest) :=
      hsuf (b :: c :: rest) (List.suffix_cons a _) hall
    have hsp_a : ListIsSparse k (a :: c :: rest) := by
      rw [listIsSparse_cons_iff]
      refine ⟨(listIsSparse_cons_iff.mp hsp_b).1, fun c' d rest' heq ↦ ?_⟩
      injection heq with hc' hrest; subst hc'; subst hrest
      have hbd : k < ((b - d : ℕ) : ℕ∞) := by simpa using hsp_b 0 (by simp)
      have hab : b < a := head_ge_of_isChain hc (by simp)
      exact lt_of_lt_of_le hbd (by exact_mod_cast (show b - d ≤ a - d by omega))
    simp only [TimeM.ret_bind, TimeM.ret_pure, sparsifyFull, hle, ↓reduceIte]
    exact (sparsifyFull_of_isSparse hsp_a).symm
  | case3 a b c rest hge hle hbge ih =>
    have hc' : (a :: c :: rest).IsChain (· > ·) := by
      rw [List.isChain_iff_pairwise] at hc ⊢
      exact hc.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl _)))
    simp only [TimeM.ret_bind, sparsifyFull, hle, ↓reduceIte]
    exact ih hc' (hsuf_drop_second hge hsuf)
  | case4 a b c rest hge hgt ih =>
    have hsuf' : ∀ ys, ys.IsSuffix (b :: c :: rest) → (∀ y ∈ ys, y < thresh) →
        ListIsSparse k ys :=
      fun ys hys hall ↦ hsuf ys (hys.trans (List.suffix_cons a _)) hall
    simp only [TimeM.ret_bind, TimeM.ret_pure, sparsifyFull, hgt, ↓reduceIte]
    exact congrArg (List.cons a) (ih hc.tail hsuf')
  | case5 xs h =>
    match xs with
    | [] | [_] | [_, _] => simp [sparsifyFull]
    | a :: b :: c :: rest => exact (h a b c rest rfl).elim

/-- Exact triple-inspection bound for `sparsifySmartM`: at most the number of elements `≥ thresh`
(matches Proposition 2 verbatim). -/
theorem sparsifySmartM_time_le (k : ℕ∞) (thresh : ℕ) (xs : List ℕ) :
    (sparsifySmartM k thresh xs).time ≤ (xs.takeWhile (fun x ↦ decide (thresh ≤ x))).length := by
  fun_induction sparsifySmartM k thresh xs with
  | case1 _ _ _ _ _ => simp
  | case2 a b c rest hge _ _ =>
    have ha : thresh ≤ a := Nat.le_of_not_lt hge
    simp [List.takeWhile_cons, ha]
  | case3 a b c rest hge _ hbge ih =>
    have ha : thresh ≤ a := Nat.le_of_not_lt hge
    have hb : thresh ≤ b := Nat.le_of_not_lt hbge
    simp only [TimeM.time_bind, TimeM.time_tick, List.takeWhile_cons, decide_eq_true_eq, ha, hb,
      ↓reduceIte, List.length_cons] at ih ⊢
    omega
  | case4 a b c rest hge _ ih =>
    have ha : thresh ≤ a := Nat.le_of_not_lt hge
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.takeWhile_cons,
      decide_eq_true_eq, ha, ↓reduceIte, List.length_cons] at ih ⊢
    omega
  | case5 _ _ => simp

/-- Exact triple-inspection bound for literal Definition 9 `sparsifyNaiveM`: at most
`#{x ≥ thresh} + 1` (assuming the `< thresh` suffix is already sparse). -/
theorem sparsifyNaiveM_time_le {k : ℕ∞} {thresh : ℕ} {xs : List ℕ}
    (hc : xs.IsChain (· > ·))
    (hsuf : ∀ ys : List ℕ, ys.IsSuffix xs → (∀ y ∈ ys, y < thresh) → ListIsSparse k ys) :
    (sparsifyNaiveM k thresh xs).time ≤
      (xs.takeWhile (fun x ↦ decide (thresh ≤ x))).length + 1 := by
  fun_induction sparsifyNaiveM k thresh xs with
  | case1 _ _ _ _ _ => simp
  | case2 a b c rest hge hle ih =>
    have ha : thresh ≤ a := Nat.le_of_not_lt hge
    by_cases hblt : b < thresh
    · have hall : ∀ y ∈ b :: c :: rest, y < thresh := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hblt
        · exact lt_trans (head_ge_of_isChain hc.tail hy) hblt
      have hsp_b : ListIsSparse k (b :: c :: rest) :=
        hsuf (b :: c :: rest) (List.suffix_cons a _) hall
      have hstep_le : (sparsifyNaiveM k thresh (a :: c :: rest)).time ≤ 1 := by
        cases rest with
        | nil => simp [sparsifyNaiveM]
        | cons d ds =>
          unfold sparsifyNaiveM
          have hgt_ad : ¬ (((a - d : ℕ) : ℕ∞) ≤ k) := by
            have hbd : k < ((b - d : ℕ) : ℕ∞) := by simpa using hsp_b 0 (by simp)
            have hab : b < a := head_ge_of_isChain hc (by simp)
            exact not_le_of_gt
              (lt_of_lt_of_le hbd (by exact_mod_cast (show b - d ≤ a - d by omega)))
          have hclt : c < thresh := hall c (by simp)
          simp only [hge, ↓reduceIte, hgt_ad, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
          cases ds with
          | nil => simp [sparsifyNaiveM]
          | cons e es => simp [sparsifyNaiveM, hclt]
      simp only [TimeM.time_bind, TimeM.time_tick, List.takeWhile_cons, decide_eq_true_eq, ha,
        ↓reduceIte, List.length_cons]
      omega
    · have hb : thresh ≤ b := Nat.le_of_not_lt hblt
      have hc' : (a :: c :: rest).IsChain (· > ·) := by
        rw [List.isChain_iff_pairwise] at hc ⊢
        exact hc.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl _)))
      have hrec := ih hc' (hsuf_drop_second hge hsuf)
      simp only [TimeM.time_bind, TimeM.time_tick, List.takeWhile_cons, decide_eq_true_eq, ha, hb,
        ↓reduceIte, List.length_cons] at hrec ⊢
      omega
  | case3 a b c rest hge _ ih =>
    have ha : thresh ≤ a := Nat.le_of_not_lt hge
    have hsuf' : ∀ ys, ys.IsSuffix (b :: c :: rest) → (∀ y ∈ ys, y < thresh) →
        ListIsSparse k ys :=
      fun ys hys hall ↦ hsuf ys (hys.trans (List.suffix_cons a _)) hall
    have hrec := ih hc.tail hsuf'
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.takeWhile_cons,
      decide_eq_true_eq, ha, ↓reduceIte, List.length_cons] at hrec ⊢
    omega
  | case4 _ _ => simp

/-! ### Lemma 1 (`lemma:ineq-ell`, `main.tex:1040-1059`) -/

theorem init_isSparse (l : ℕ) (h : ℕ∞) : (init l h).IsSparse := by
  intro i hi; simp [init_list] at hi

theorem inc_isSparse {s : CountingSet} (hs : s.IsSparse) : s.inc.IsSparse := by
  rw [IsSparse, inc_low, inc_high, inc_list_eq]
  cases hlast : s.list.getLast? with
  | none => intro i hi; simp at hi
  | some x =>
    dsimp only
    split_ifs
    · exact hs
    · intro i hi
      have hi' : i + 2 < s.list.length - 1 := by simpa [List.length_dropLast] using hi
      rw [List.getElem_dropLast, List.getElem_dropLast]
      exact hs i (by omega)

theorem sparseAddOne_wellFormed {s : CountingSet} (hwf : s.WellFormed) (hpos : s.PosValues)
    (h1 : (1 : ℕ∞) ≤ s.high) : s.sparseAddOne.WellFormed := by
  have hwf' := addOne_wellFormed hwf hpos h1
  rw [wellFormed_iff, sparseAddOne_low, sparseAddOne_high, sparseAddOne_offset,
    sparseAddOne_list_eq]
  cases hl : s.addOne.list with
  | nil =>
    have h := hwf'; rw [wellFormed_iff, addOne_offset, addOne_low, addOne_high, hl] at h; exact h
  | cons a tl =>
    cases tl with
    | nil =>
      have h := hwf'; rw [wellFormed_iff, addOne_offset, addOne_low, addOne_high, hl] at h; exact h
    | cons b tl2 =>
      cases tl2 with
      | nil =>
        have h := hwf'; rw [wellFormed_iff, addOne_offset, addOne_low, addOne_high, hl] at h
        exact h
      | cons c rest =>
        dsimp only
        split_ifs
        · refine ⟨hwf'.1, ?_, fun y hy ↦ hwf'.2.2 y ?_⟩
          · have hc : (a :: b :: c :: rest).IsChain (· > ·) := hl ▸ hwf'.2.1
            rw [List.isChain_iff_pairwise] at hc ⊢
            exact hc.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl _)))
          · rw [hl]
            rcases List.mem_cons.mp hy with rfl | hy
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
        · have h := hwf'; rw [wellFormed_iff, addOne_offset, addOne_low, addOne_high, hl] at h
          exact h

theorem sparseAddOne_posValues {s : CountingSet} (hpos : s.PosValues) :
    s.sparseAddOne.PosValues := by
  have hpos' := addOne_posValues hpos
  rw [posValues_iff, sparseAddOne_offset, sparseAddOne_list_eq]
  cases hl : s.addOne.list with
  | nil => have h := hpos'; rw [posValues_iff, addOne_offset, hl] at h; exact h
  | cons a tl =>
    cases tl with
    | nil => have h := hpos'; rw [posValues_iff, addOne_offset, hl] at h; exact h
    | cons b tl2 =>
      cases tl2 with
      | nil => have h := hpos'; rw [posValues_iff, addOne_offset, hl] at h; exact h
      | cons c rest =>
        dsimp only
        split_ifs
        · refine ⟨hpos'.1, fun y hy ↦ hpos'.2 y ?_⟩
          rw [hl]
          rcases List.mem_cons.mp hy with rfl | hy
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
        · have h := hpos'; rw [posValues_iff, addOne_offset, hl] at h; exact h

theorem sparseAddOne_isSparse {s : CountingSet} (hpos : s.PosValues) (hs : s.IsSparse) :
    s.sparseAddOne.IsSparse := by
  dsimp only [sparseAddOne, IsSparse]
  have hlow : s.addOne.low = s.low := rfl
  have hhigh : s.addOne.high = s.high := rfl
  rw [hlow, hhigh]
  cases hl : s.list with
  | nil =>
    have ha : s.addOne.list = [s.offset - 1] := addOne_list_nil s hl
    rw [ha]; intro i hi; simp at hi
  | cons x xs =>
    by_cases heq : x = s.offset - 1
    · have ha : s.addOne.list = x :: xs := by simp [addOne_list_cons s hl, heq]
      rw [ha]
      cases xs with
      | nil => intro i hi; simp at hi
      | cons b tl =>
        cases tl with
        | nil => intro i hi; simp at hi
        | cons c rest =>
          have hgt : gap s.low s.high < ((x - c : ℕ) : ℕ∞) := by
            have := hs 0 (by simp [hl])
            simpa [hl] using this
          simp only [not_le_of_gt hgt, ↓reduceIte]
          simpa only [IsSparse, hl] using hs
    · have ha : s.addOne.list = (s.offset - 1) :: x :: xs := by
        simp [addOne_list_cons s hl, heq]
      rw [ha]
      cases xs with
      | nil => intro i hi; simp at hi
      | cons c rest =>
        dsimp only
        split_ifs with hle
        · rw [listIsSparse_cons_iff]
          have hs_tl : ListIsSparse (gap s.low s.high) (c :: rest) := by
            have h' : ListIsSparse (gap s.low s.high) (x :: c :: rest) := by
              simpa only [IsSparse, hl] using hs
            exact (listIsSparse_cons_iff.mp h').1
          refine ⟨hs_tl, fun c' d rest' hcr ↦ ?_⟩
          injection hcr with hc' hr; subst hc'; subst hr
          have hxd : gap s.low s.high < ((x - d : ℕ) : ℕ∞) := by
            have := hs 0 (by simp [hl])
            simpa [hl] using this
          have hx_lt : x < s.offset := hpos.2 x (by simp [hl])
          exact lt_of_lt_of_le hxd (by exact_mod_cast (show x - d ≤ (s.offset - 1) - d by omega))
        · rw [listIsSparse_cons_iff]
          refine ⟨by simpa only [IsSparse, hl] using hs, fun b' c' rest' hcr ↦ ?_⟩
          injection hcr with hb' hcr'; injection hcr' with hc' _; subst hc'
          exact lt_of_not_ge hle

theorem listIsSparse_suffix {k : ℕ∞} {xs ys : List ℕ}
    (hs : ListIsSparse k xs) (hsuf : ys.IsSuffix xs) : ListIsSparse k ys := by
  obtain ⟨pre, rfl⟩ := hsuf
  intro i hi
  have h := hs (pre.length + i) (by simp only [List.length_append]; omega)
  have hidx : pre.length + i + 2 = pre.length + (i + 2) := by omega
  simp only [hidx] at h
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at h
  simpa using h

theorem sparseMergeOrderedM_eq_full {s₁ s₂ : CountingSet}
    (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed) (hsp₁ : s₁.IsSparse) :
    (sparseMergeOrderedM s₁ s₂).ret =
      ⟨s₁.offset, sparsifyFull (gap s₁.low s₁.high) (mergeOrderedM s₁ s₂).ret.list,
       s₁.low, s₁.high⟩ := by
  simp only [sparseMergeOrderedM, TimeM.ret_bind, TimeM.ret_pure]
  have hm_chain : (mergeOrderedM s₁ s₂).ret.list.IsChain (· > ·) := by
    rw [mergeOrderedM_ret_list]
    exact mergeDescM_isChain h₁.2.1 (isChain_map_add _ h₂.2.1)
  have hm_suf : ∀ ys, ys.IsSuffix (mergeOrderedM s₁ s₂).ret.list →
      (∀ y ∈ ys, y < s₁.offset - s₂.offset) → ListIsSparse (gap s₁.low s₁.high) ys := by
    intro ys hys hlt
    have hsuf₁ : ys.IsSuffix s₁.list := by
      rw [mergeOrderedM_ret_list] at hys
      exact mergeDescM_suffix_of_lt h₁.2.1 (isChain_map_add _ h₂.2.1)
        (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega) hys hlt
    exact listIsSparse_suffix hsp₁ hsuf₁
  have hret := sparsifySmartM_ret_eq hm_chain hm_suf
  exact CountingSet.ext (mergeOrderedM_ret_offset s₁ s₂) hret
    (mergeOrderedM_ret_low s₁ s₂) (mergeOrderedM_ret_high s₁ s₂)

theorem sparseMergeM_isSparse {s₁ s₂ : CountingSet}
    (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hsp₁ : s₁.IsSparse) (hsp₂ : s₂.IsSparse)
    (hh : s₁.high = s₂.high) :
    (sparseMergeM s₁ s₂).ret.IsSparse := by
  unfold sparseMergeM
  split_ifs with ho
  · rw [sparseMergeOrderedM_eq_full h₁ h₂ hsp₁]
    exact sparsifyFull_isSparse (mergeOrderedM_wellFormed h₁ h₂ hh ho).2.1
  · rw [sparseMergeOrderedM_eq_full h₂ h₁ hsp₂]
    exact sparsifyFull_isSparse (mergeOrderedM_wellFormed h₂ h₁ hh.symm (by omega)).2.1

theorem sparseMergeM_wellFormed {s₁ s₂ : CountingSet}
    (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hsp₁ : s₁.IsSparse) (hsp₂ : s₂.IsSparse)
    (hh : s₁.high = s₂.high) :
    (sparseMergeM s₁ s₂).ret.WellFormed := by
  unfold sparseMergeM
  split_ifs with ho
  · rw [sparseMergeOrderedM_eq_full h₁ h₂ hsp₁]
    have hmwf := mergeOrderedM_wellFormed h₁ h₂ hh ho
    have hsub := sparsifyFull_sublist (gap s₁.low s₁.high) (mergeOrderedM s₁ s₂).ret.list
    refine ⟨hmwf.1, sparsifyFull_isChain hmwf.2.1, fun x hx ↦ hmwf.2.2 x (hsub.subset hx)⟩
  · rw [sparseMergeOrderedM_eq_full h₂ h₁ hsp₂]
    have hmwf := mergeOrderedM_wellFormed h₂ h₁ hh.symm (by omega)
    have hsub := sparsifyFull_sublist (gap s₂.low s₂.high) (mergeOrderedM s₂ s₁).ret.list
    refine ⟨hmwf.1, sparsifyFull_isChain hmwf.2.1, fun x hx ↦ hmwf.2.2 x (hsub.subset hx)⟩

theorem sparseMergeM_posValues {s₁ s₂ : CountingSet}
    (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hp₁ : s₁.PosValues) (hp₂ : s₂.PosValues)
    (hsp₁ : s₁.IsSparse) (hsp₂ : s₂.IsSparse) :
    (sparseMergeM s₁ s₂).ret.PosValues := by
  unfold sparseMergeM
  split_ifs with ho
  · rw [sparseMergeOrderedM_eq_full h₁ h₂ hsp₁]
    have hmp := mergeOrderedM_posValues hp₁ hp₂ ho
    have hsub := sparsifyFull_sublist (gap s₁.low s₁.high) (mergeOrderedM s₁ s₂).ret.list
    exact ⟨hmp.1, fun x hx ↦ hmp.2 x (hsub.subset hx)⟩
  · rw [sparseMergeOrderedM_eq_full h₂ h₁ hsp₂]
    have hmp := mergeOrderedM_posValues hp₂ hp₁ (by omega)
    have hsub := sparsifyFull_sublist (gap s₂.low s₂.high) (mergeOrderedM s₂ s₁).ret.list
    exact ⟨hmp.1, fun x hx ↦ hmp.2 x (hsub.subset hx)⟩

theorem sparseMergeM_offset (s₁ s₂ : CountingSet) :
    (sparseMergeM s₁ s₂).ret.offset = max s₁.offset s₂.offset := by
  unfold sparseMergeM sparseMergeOrderedM
  split_ifs with ho <;> simp <;> omega

theorem sparseMergeM_low {s₁ s₂ : CountingSet} (hl : s₁.low = s₂.low) :
    (sparseMergeM s₁ s₂).ret.low = s₁.low := by
  unfold sparseMergeM sparseMergeOrderedM
  split_ifs <;> simp [hl]

theorem sparseMergeM_high {s₁ s₂ : CountingSet} (hh : s₁.high = s₂.high) :
    (sparseMergeM s₁ s₂).ret.high = s₁.high := by
  unfold sparseMergeM sparseMergeOrderedM
  split_ifs <;> simp [hh]

/-- Inductive class of Algorithm-1-reachable sparse counting-sets for fixed bounds `(l, h)`
(`main.tex:1012-1019`, `1061-1065`). -/
inductive ReachableSparse (l : ℕ) (h : ℕ∞) : CountingSet → Prop where
  | init : ReachableSparse l h (init l h)
  | inc {s} : ReachableSparse l h s → ReachableSparse l h s.inc
  | sparseAddOne {s} : ReachableSparse l h s → s.PosValues → ReachableSparse l h s.sparseAddOne
  | sparseMerge {s₁ s₂} : ReachableSparse l h s₁ → ReachableSparse l h s₂ →
      ReachableSparse l h (sparseMerge s₁ s₂)

/-- **Lemma 1** (`lemma:ineq-ell`, `main.tex:1040-1059`): every reachable sparse counting-set
satisfies `ℓ_i - ℓ_{i+2} > k` for every index `i` with `i + 2 < |ℓ|`. -/
theorem lemma_ineq_ell {l : ℕ} {h : ℕ∞} (hlh : (l : ℕ∞) ≤ h) (h1 : (1 : ℕ∞) ≤ h)
    {s : CountingSet} (hr : ReachableSparse l h s) :
    s.WellFormed ∧ s.low = l ∧ s.high = h ∧ s.IsSparse := by
  induction hr with
  | init => exact ⟨init_wellFormed hlh, rfl, rfl, init_isSparse l h⟩
  | inc _ ih =>
    exact ⟨inc_wellFormed ih.1, ih.2.1, ih.2.2.1, inc_isSparse ih.2.2.2⟩
  | sparseAddOne _ hpos ih =>
    refine ⟨sparseAddOne_wellFormed ih.1 hpos (ih.2.2.1 ▸ h1), ih.2.1, ih.2.2.1,
      sparseAddOne_isSparse hpos ih.2.2.2⟩
  | sparseMerge _ _ ih₁ ih₂ =>
    have hlow : _ = _ := ih₁.2.1.trans ih₂.2.1.symm
    have hhigh : _ = _ := ih₁.2.2.1.trans ih₂.2.2.1.symm
    refine ⟨sparseMergeM_wellFormed ih₁.1 ih₂.1 ih₁.2.2.2 ih₂.2.2.2 hhigh,
      (sparseMergeM_low hlow).trans ih₁.2.1,
      (sparseMergeM_high hhigh).trans ih₁.2.2.1,
      sparseMergeM_isSparse ih₁.1 ih₂.1 ih₁.2.2.2 ih₂.2.2.2 hhigh⟩

/-! ### Lemma 2 (`lemma:sparseness`, `main.tex:1066-1091`) and Proposition 2 -/

private theorem pred_of_mem_takeWhile {p : ℕ → Bool} {l : List ℕ} {x : ℕ}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    split_ifs at hx with ha
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact ih hx'
    · cases hx

/-- Ceiling division `⌈n / d⌉ = (n + d - 1) / d` for `d ≥ 1`. -/
@[expose]
def ceilDiv (n d : ℕ) : ℕ :=
  (n + (d - 1)) / d

/-- Universal property of `ceilDiv n d` for `d ≥ 1`: `⌈n / d⌉ ≤ m ↔ n ≤ m * d`. -/
theorem ceilDiv_le_iff {n d m : ℕ} (hd : 1 ≤ d) : ceilDiv n d ≤ m ↔ n ≤ m * d := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have hcomm : d * m = m * d := Nat.mul_comm d m
  omega

/-- The sparse counting-set size bound `H'(l, h)` from Lemma 2 (`main.tex:1069-1073`):
`2 ⌈h / (k + 1)⌉` when `h` is finite (with `k = h - l + 1`), and `2` when `h = ∞`. -/
@[expose]
def sparseBound (l : ℕ) (h : ℕ∞) : ℕ :=
  match h with
  | none => 2
  | some n => 2 * ceilDiv n (n - l + 2)

@[simp] theorem sparseBound_top (l : ℕ) : sparseBound l ⊤ = 2 := rfl
@[simp] theorem sparseBound_coe (l n : ℕ) :
    sparseBound l (n : ℕ∞) = 2 * ceilDiv n (n - l + 2) := rfl

/-- `H'(l, h)` is monotone in `l`: lowering `l` to `0` (as happens for nullable counted bodies)
only decreases or preserves `H'(l, h)`. -/
theorem sparseBound_mono_low {l₁ l₂ : ℕ} {h : ℕ∞} (hle : l₁ ≤ l₂) :
    sparseBound l₁ h ≤ sparseBound l₂ h := by
  cases h with
  | top => exact le_rfl
  | coe n =>
    simp only [sparseBound]
    have hd : n - l₂ + 2 ≤ n - l₁ + 2 := by omega
    have hcd : ceilDiv n (n - l₁ + 2) ≤ ceilDiv n (n - l₂ + 2) := by
      rw [ceilDiv_le_iff (by omega)]
      have h2 : n ≤ ceilDiv n (n - l₂ + 2) * (n - l₂ + 2) :=
        (ceilDiv_le_iff (by omega)).mp le_rfl
      exact le_trans h2 (Nat.mul_le_mul_left _ hd)
    omega

/-- Merge-window sparsity bound for offset `o₂` under bounds `(l, h)`: `2 ⌈o₂ / (k + 1)⌉` when
`h` is finite (with `k = h - l + 1`), and `2` when `h = ∞` (`main.tex:1100-1102`). -/
@[expose]
def mergeWindowBound (l : ℕ) (h : ℕ∞) (o₂ : ℕ) : ℕ :=
  match h with
  | none => 2
  | some n => 2 * ceilDiv o₂ (n - l + 2)

/-- Auxiliary gap-indexed window bound `2` (for `k = ∞`) or `2 ⌈M / (k + 1)⌉` (for finite `k`). -/
@[expose]
def gapWindowBound (k : ℕ∞) (M : ℕ) : ℕ :=
  match k with
  | none => 2
  | some k₀ => 2 * ceilDiv M (k₀ + 1)

theorem gapWindowBound_gap_eq_mergeWindowBound (l : ℕ) (h : ℕ∞) (M : ℕ) :
    gapWindowBound (gap l h) M = mergeWindowBound l h M := by
  cases h with
  | top => rfl
  | coe n => rfl

theorem gapWindowBound_gap_eq_sparseBound (l : ℕ) (n : ℕ) :
    gapWindowBound (gap l (n : ℕ∞)) n = sparseBound l (n : ℕ∞) :=
  rfl

/-- Core length bound for any `k`-sparse list whose offset differences `o - x` lie in `[1, M]`
(proves both Lemma 2 and Proposition 2). -/
theorem sparse_list_length_le_window {xs : List ℕ} {o M : ℕ} {k : ℕ∞}
    (hsp : ListIsSparse k xs)
    (hbound : ∀ x ∈ xs, x < o ∧ o - x ≤ M) :
    xs.length ≤ gapWindowBound k M := by
  cases k with
  | top =>
    change xs.length ≤ 2
    by_contra hgt
    have h3 : 2 < xs.length := by omega
    exact not_lt_of_ge le_top (hsp 0 h3)
  | coe k₀ =>
    change xs.length ≤ 2 * ceilDiv M (k₀ + 1)
    by_cases hn0 : xs.length = 0
    · omega
    have hstep : ∀ (start r : ℕ), (hr : start + 2 * r < xs.length) →
        r * (k₀ + 1) + (o - xs[start]'(by omega)) ≤ o - xs[start + 2 * r] := by
      intro start r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hgap := hsp (start + 2 * r) (by omega)
        have hgap_nat : k₀ < xs[start + 2 * r] - xs[start + 2 * r + 2] := by exact_mod_cast hgap
        have hlt_o1 : xs[start + 2 * r] < o := (hbound _ (List.getElem_mem _)).1
        have hlt_o2 : xs[start + 2 * r + 2] < o := (hbound _ (List.getElem_mem _)).1
        have hidx : start + 2 * (r + 1) = start + 2 * r + 2 := by omega
        simp only [hidx]
        have : (r + 1) * (k₀ + 1) = r * (k₀ + 1) + (k₀ + 1) := by ring
        omega
    set j := (xs.length + 1) / 2
    have hj_pos : 1 ≤ j := by omega
    have hj_idx : 0 + 2 * (j - 1) < xs.length := by omega
    have hodd := hstep 0 (j - 1) hj_idx
    have hv0 : 1 ≤ o - xs[0]'(by omega) := by
      have h0 : xs[0]'(by omega) < o := (hbound (xs[0]'(by omega)) (List.getElem_mem (by omega))).1
      omega
    have hvj : o - xs[0 + 2 * (j - 1)] ≤ M := (hbound _ (List.getElem_mem _)).2
    have hj_mul : (j - 1) * (k₀ + 1) + 1 ≤ M := by omega
    have hj_le : j ≤ ceilDiv M (k₀ + 1) := by
      unfold ceilDiv
      rw [Nat.le_div_iff_mul_le (by omega)]
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hmul : j * (k₀ + 1) = (j - 1) * (k₀ + 1) + (k₀ + 1) := by
        rw [hj', Nat.succ_sub_one, Nat.succ_mul]
      omega
    omega

/-- **Lemma 2** (`lemma:sparseness`, `main.tex:1066-1091`): every sparse counting-set
`s = (o, ℓ, l, h)` with `h ≥ 1` arising during Algorithm 1 satisfies `|ℓ| ≤ H'(l, h)`. -/
theorem lemma_sparseness {s : CountingSet} (hwf : s.WellFormed) (hpos : s.PosValues)
    (hsp : s.IsSparse) :
    s.list.length ≤ sparseBound s.low s.high := by
  cases hh : s.high with
  | top =>
    have hbound : ∀ x ∈ s.list, x < s.offset ∧ s.offset - x ≤ s.offset :=
      fun x hx ↦ ⟨hpos.2 x hx, by omega⟩
    have hres := sparse_list_length_le_window (M := s.offset) hsp hbound
    rw [gapWindowBound_gap_eq_mergeWindowBound, hh] at hres
    exact hres
  | coe n =>
    have hbound : ∀ x ∈ s.list, x < s.offset ∧ s.offset - x ≤ n := by
      intro x hx
      refine ⟨hpos.2 x hx, ?_⟩
      have hhi := (hwf.2.2 x hx).2
      rw [hh] at hhi
      exact_mod_cast hhi
    have hres := sparse_list_length_le_window (M := n) hsp hbound
    rw [hh, gapWindowBound_gap_eq_sparseBound] at hres
    exact hres

/-- **Proposition 2 (Part 1)** (`prop:merge-cost`, `main.tex:1100-1102`): for sparse counting-sets
`s₁, s₂` arising during Algorithm 1 with `s₂.offset ≤ s₁.offset`, the active prefix of `s₁`
(`≥ o₁ - o₂`) and the entire list `s₂` each contain at most `mergeWindowBound l h o₂` elements
(`2 ⌈o₂ / (k + 1)⌉` for finite `h`, `2` for `h = ∞`). -/
theorem prop_merge_cost_active_elements {s₁ s₂ : CountingSet}
    (hp₁ : s₁.PosValues) (hp₂ : s₂.PosValues)
    (hsp₁ : s₁.IsSparse) (hsp₂ : s₂.IsSparse)
    (hl : s₁.low = s₂.low) (hh : s₁.high = s₂.high) :
    (s₁.list.takeWhile (fun x ↦ decide (s₁.offset - s₂.offset ≤ x))).length ≤
      mergeWindowBound s₁.low s₁.high s₂.offset ∧
    s₂.list.length ≤ mergeWindowBound s₁.low s₁.high s₂.offset := by
  constructor
  · let pre := s₁.list.takeWhile (fun x ↦ decide (s₁.offset - s₂.offset ≤ x))
    have hpre_sub : pre.Sublist s₁.list := List.takeWhile_sublist _
    have hpre_sp : ListIsSparse (gap s₁.low s₁.high) pre := by
      intro i hi
      have hlen_le : pre.length ≤ s₁.list.length := hpre_sub.length_le
      obtain ⟨tl, htl⟩ := List.takeWhile_prefix (p := fun x ↦ decide (s₁.offset - s₂.offset ≤ x))
        (l := s₁.list)
      have hget : ∀ (j : ℕ) (hj : j < pre.length), pre[j] = s₁.list[j]'(by omega) := by
        intro j hj
        have hq : pre[j]? = s₁.list[j]? := by
          rw [← htl, List.getElem?_append_left hj]
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      rw [hget i (by omega), hget (i + 2) hi]
      exact hsp₁ i (by omega)
    have hbound : ∀ x ∈ pre, x < s₁.offset ∧ s₁.offset - x ≤ s₂.offset := fun x hx ↦
      ⟨hp₁.2 x (hpre_sub.subset hx),
       by have := of_decide_eq_true (pred_of_mem_takeWhile hx); omega⟩
    have hres := sparse_list_length_le_window (M := s₂.offset) hpre_sp hbound
    rwa [gapWindowBound_gap_eq_mergeWindowBound] at hres
  · have hbound : ∀ x ∈ s₂.list, x < s₂.offset ∧ s₂.offset - x ≤ s₂.offset := fun x hx ↦
      ⟨hp₂.2 x hx, by omega⟩
    have hres := sparse_list_length_le_window (M := s₂.offset) hsp₂ hbound
    rw [gapWindowBound_gap_eq_mergeWindowBound, ← hl, ← hh] at hres
    exact hres

/-- **Proposition 2 (Part 2, tightened early-stop)** (`prop:merge-cost`, `main.tex:1100-1102`):
with tightened early stopping (`sparsifySmartM`), restoring sparsity investigates at most
`2 · mergeWindowBound l h o₂` triples (`2 · 2 ⌈o₂ / (k + 1)⌉` for finite `h`). -/
theorem prop_merge_cost_smart_triples {s₁ s₂ : CountingSet}
    (hp₁ : s₁.PosValues) (hp₂ : s₂.PosValues)
    (hsp₁ : s₁.IsSparse) (hsp₂ : s₂.IsSparse)
    (hl : s₁.low = s₂.low) (hh : s₁.high = s₂.high) :
    (sparsifySmartM (gap s₁.low s₁.high) (s₁.offset - s₂.offset)
      (mergeOrderedM s₁ s₂).ret.list).time ≤
      2 * mergeWindowBound s₁.low s₁.high s₂.offset := by
  have hact := prop_merge_cost_active_elements hp₁ hp₂ hsp₁ hsp₂ hl hh
  have htw := mergeDescM_takeWhile_length_le (l₁ := s₁.list)
    (l₂ := s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y)) (thresh := s₁.offset - s₂.offset)
    (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
  have hsm := sparsifySmartM_time_le (gap s₁.low s₁.high) (s₁.offset - s₂.offset)
    (mergeOrderedM s₁ s₂).ret.list
  rw [mergeOrderedM_ret_list] at hsm ⊢
  rw [List.length_map] at htw
  omega

/-- **Proposition 2 (Part 2, literal Definition 9 early-stop)**: with the literal stopping rule
`ℓ'_{i-1} < o₁ - o₂` (`sparsifyNaiveM`), restoring sparsity investigates at most
`2 · mergeWindowBound l h o₂ + 1` triples. -/
theorem prop_merge_cost_literal_triples {s₁ s₂ : CountingSet}
    (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hp₁ : s₁.PosValues) (hp₂ : s₂.PosValues)
    (hsp₁ : s₁.IsSparse) (hsp₂ : s₂.IsSparse)
    (hl : s₁.low = s₂.low) (hh : s₁.high = s₂.high) (ho : s₂.offset ≤ s₁.offset) :
    (sparsifyNaiveM (gap s₁.low s₁.high) (s₁.offset - s₂.offset)
      (mergeOrderedM s₁ s₂).ret.list).time ≤
      2 * mergeWindowBound s₁.low s₁.high s₂.offset + 1 := by
  have hact := prop_merge_cost_active_elements hp₁ hp₂ hsp₁ hsp₂ hl hh
  have htw := mergeDescM_takeWhile_length_le (l₁ := s₁.list)
    (l₂ := s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y)) (thresh := s₁.offset - s₂.offset)
    (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
  have hm_chain := (mergeOrderedM_wellFormed h₁ h₂ hh ho).2.1
  have hm_suf : ∀ ys, ys.IsSuffix (mergeOrderedM s₁ s₂).ret.list →
      (∀ y ∈ ys, y < s₁.offset - s₂.offset) → ListIsSparse (gap s₁.low s₁.high) ys := by
    intro ys hys hlt
    rw [mergeOrderedM_ret_list] at hys
    exact listIsSparse_suffix hsp₁ (mergeDescM_suffix_of_lt h₁.2.1 (isChain_map_add _ h₂.2.1)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega) hys hlt)
  have hnv := sparsifyNaiveM_time_le hm_chain hm_suf
  rw [mergeOrderedM_ret_list] at hnv ⊢
  rw [List.length_map] at htw
  omega

/-- Compiling witness for the `## Formalization Notes` remark on Proposition 2
(`main.tex:1100-1102`) under the literal Definition 9 early-stop rule (`main.tex:1032`): for
reachable Algorithm-1 sparse counting-sets `s₁ = (10, ⟨9, 8, 5, 4, 0⟩, 8, 10)` and
`s₂ = (4, ⟨1, 0⟩, 8, 10)` (`k = 3`, `o₁ = 10`, `o₂ = 4`), `2 · 2 ⌈o₂ / (k + 1)⌉ = 4`, yet
`sparsifyNaiveM` investigates `5` triples, whereas `sparsifySmartM` produces the identical result
in `4` triples. -/
theorem literal_sparseMerge_exceeds_prop2_bound :
    ∃ s₁ s₂ : CountingSet,
      ReachableSparse 8 (10 : ℕ∞) s₁ ∧ ReachableSparse 8 (10 : ℕ∞) s₂ ∧
      s₁.PosValues ∧ s₂.PosValues ∧ s₂.offset ≤ s₁.offset ∧
      (sparsifyNaiveM (gap 8 (10 : ℕ∞)) (s₁.offset - s₂.offset)
        (mergeOrderedM s₁ s₂).ret.list).time = 5 ∧
      2 * mergeWindowBound 8 (10 : ℕ∞) s₂.offset = 4 ∧
      (sparsifySmartM (gap 8 (10 : ℕ∞)) (s₁.offset - s₂.offset)
        (mergeOrderedM s₁ s₂).ret.list).time = 4 := by
  let s0 := (init 8 (10 : ℕ∞)).inc
  let a1 := s0.inc.inc.inc.inc
  let a2 := a1.sparseAddOne
  let a3 := a2.inc
  let a4 := a3.sparseAddOne
  let a5 := a4.inc.inc.inc
  let a6 := a5.sparseAddOne
  let a7 := a6.inc
  let s₁ := a7.sparseAddOne
  let b1 := s0.inc
  let b2 := b1.sparseAddOne
  let s₂ := b2.inc.inc
  have hs0 : ReachableSparse 8 (10 : ℕ∞) s0 := .inc .init
  have hs1 : ReachableSparse 8 (10 : ℕ∞) s₁ :=
    .sparseAddOne (.inc (.sparseAddOne (.inc (.inc (.inc (.sparseAddOne (.inc
      (.sparseAddOne (.inc (.inc (.inc (.inc hs0)))) (by decide))) (by decide)))))
      (by decide))) (by decide)
  have hs2 : ReachableSparse 8 (10 : ℕ∞) s₂ :=
    .inc (.inc (.sparseAddOne (.inc hs0) (by decide)))
  have hs₁_eq : s₁ = ⟨10, [9, 8, 5, 4, 0], 8, (10 : ℕ∞)⟩ := by
    apply CountingSet.ext <;> decide
  have hs₂_eq : s₂ = ⟨4, [1, 0], 8, (10 : ℕ∞)⟩ := by
    apply CountingSet.ext <;> decide
  have hm_list : (mergeOrderedM s₁ s₂).ret.list = [9, 8, 7, 6, 5, 4, 0] := by
    rw [mergeOrderedM_ret_list, hs₁_eq, hs₂_eq]
    simp [mergeDescM_cons_cons, mergeDescM_nil_right]
  have hgap_val : gap 8 (10 : ℕ∞) = ((3 : ℕ) : ℕ∞) := gap_coe 8 10
  have hnaive :
      (sparsifyNaiveM (gap 8 (10 : ℕ∞)) (s₁.offset - s₂.offset)
        (mergeOrderedM s₁ s₂).ret.list).time = 5 := by
    rw [hm_list, hs₁_eq, hs₂_eq, hgap_val]
    simp only [sparsifyNaiveM, Nat.reduceSub]
    decide
  have hsmart :
      (sparsifySmartM (gap 8 (10 : ℕ∞)) (s₁.offset - s₂.offset)
        (mergeOrderedM s₁ s₂).ret.list).time = 4 := by
    rw [hm_list, hs₁_eq, hs₂_eq, hgap_val]
    simp only [sparsifySmartM, Nat.reduceSub]
    decide
  exact ⟨s₁, s₂, hs1, hs2, by decide, by decide, by decide, hnaive, by decide, hsmart⟩

/-! ### Amortized and Worst-Case Time Bounds for `sparseMergeM` -/

theorem sparseMergeM_time_le_min_offset {s₁ s₂ : CountingSet}
    (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hp₁ : s₁.PosValues) (hp₂ : s₂.PosValues) :
    (sparseMergeM s₁ s₂).time ≤ 5 * min s₁.offset s₂.offset + 1 := by
  unfold sparseMergeM
  split_ifs with ho
  · rw [min_eq_right ho]
    have hm := mergeOrderedM_time_le_offset h₁ h₂ hp₁ hp₂
    have hsp := sparsifySmartM_time_le (gap s₁.low s₁.high) (s₁.offset - s₂.offset)
      (mergeOrderedM s₁ s₂).ret.list
    have htw := mergeDescM_takeWhile_length_le (l₁ := s₁.list)
      (l₂ := s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y)) (thresh := s₁.offset - s₂.offset)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
    have hpre := takeWhile_ge_length_le_offset (o₂ := s₂.offset) h₁ hp₁
    have hlen₂ := length_le_offset h₂ hp₂
    have hlist := mergeOrderedM_ret_list s₁ s₂
    simp only [sparseMergeOrderedM, TimeM.time_bind, TimeM.time_pure]
    rw [hlist] at hsp ⊢
    rw [List.length_map] at htw
    omega
  · rw [min_eq_left (by omega)]
    have hm := mergeOrderedM_time_le_offset h₂ h₁ hp₂ hp₁
    have hsp := sparsifySmartM_time_le (gap s₂.low s₂.high) (s₂.offset - s₁.offset)
      (mergeOrderedM s₂ s₁).ret.list
    have htw := mergeDescM_takeWhile_length_le (l₁ := s₂.list)
      (l₂ := s₁.list.map (fun y ↦ (s₂.offset - s₁.offset) + y)) (thresh := s₂.offset - s₁.offset)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
    have hpre := takeWhile_ge_length_le_offset (o₂ := s₁.offset) h₂ hp₂
    have hlen₁ := length_le_offset h₁ hp₁
    have hlist := mergeOrderedM_ret_list s₂ s₁
    simp only [sparseMergeOrderedM, TimeM.time_bind, TimeM.time_pure]
    rw [hlist] at hsp ⊢
    rw [List.length_map] at htw
    omega

theorem sparseMergeM_time_le_size {s₁ s₂ : CountingSet} {B : ℕ}
    (hlen₁ : s₁.list.length ≤ B) (hlen₂ : s₂.list.length ≤ B) :
    (sparseMergeM s₁ s₂).time ≤ 5 * B + 1 := by
  unfold sparseMergeM
  split_ifs with ho
  · have hm := mergeDescM_time_le s₁.list (s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y))
      (s₁.offset - s₂.offset)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
    have hsp := sparsifySmartM_time_le (gap s₁.low s₁.high) (s₁.offset - s₂.offset)
      (mergeOrderedM s₁ s₂).ret.list
    have htw := mergeDescM_takeWhile_length_le (l₁ := s₁.list)
      (l₂ := s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y)) (thresh := s₁.offset - s₂.offset)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
    have htw1 :=
      (List.takeWhile_sublist (p := fun x ↦ decide (s₁.offset - s₂.offset ≤ x))
        (l := s₁.list)).length_le
    simp only [sparseMergeOrderedM, TimeM.time_bind, TimeM.time_pure]
    rw [mergeOrderedM_time]
    rw [mergeOrderedM_ret_list] at hsp ⊢
    rw [List.length_map] at hm htw
    omega
  · have hm := mergeDescM_time_le s₂.list (s₁.list.map (fun y ↦ (s₂.offset - s₁.offset) + y))
      (s₂.offset - s₁.offset)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
    have hsp := sparsifySmartM_time_le (gap s₂.low s₂.high) (s₂.offset - s₁.offset)
      (mergeOrderedM s₂ s₁).ret.list
    have htw := mergeDescM_takeWhile_length_le (l₁ := s₂.list)
      (l₂ := s₁.list.map (fun y ↦ (s₂.offset - s₁.offset) + y)) (thresh := s₂.offset - s₁.offset)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
    have htw2 :=
      (List.takeWhile_sublist (p := fun x ↦ decide (s₂.offset - s₁.offset ≤ x))
        (l := s₂.list)).length_le
    simp only [sparseMergeOrderedM, TimeM.time_bind, TimeM.time_pure]
    rw [mergeOrderedM_time]
    rw [mergeOrderedM_ret_list] at hsp ⊢
    rw [List.length_map] at hm htw
    omega

end CountingSet

end Papers.arxiv_2606_26679
