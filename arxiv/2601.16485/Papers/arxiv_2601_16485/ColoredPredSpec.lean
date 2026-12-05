module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Colored Predecessor Problem Specification (Section 2.3)

This module formalizes the abstract specification of the colored predecessor problem
(`Section 2.3`, `main.tex:597-629`):

- **List helpers** (`insertAfterList`, `listPred`, `listSucc`) and their index characterizations
  (`listPred_eq_none_iff`, `listPred_eq_some_iff`, `listSucc_eq_none_iff`, `listSucc_eq_some_iff`).
- **Fully dynamic 6-operation specification** (`ColoredListState`, `ColoredPredOp`,
  `coloredPredValid`, `coloredPredStepFn`, `coloredPredecessorSpec`): `Insert`, `Delete`, `Color`,
  `Uncolor`, `Pred`, `Succ`.
- **Incremental 4-operation specification** (`IncrColoredPredOp`, `incrColoredPredecessorSpec`):
  `Insert`, `Color`, `Pred`, `Succ`.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section ListHelpers

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]

/-- Sum of `f` over `L.toFinset` equals `(L.map f).sum` when `L.Nodup`. -/
theorem list_toFinset_sum_eq_map_sum {α : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) (f : α → ℕ) :
    L.toFinset.sum f = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), List.map_cons, List.sum_cons,
      ih hnd.2]

/-- Erasing from a `Nodup` list commutes with `List.toFinset`. -/
theorem list_toFinset_erase_of_nodup {α : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) (a : α) :
    (L.erase a).toFinset = L.toFinset.erase a := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_erase]
  constructor
  · intro hx
    have hne : x ≠ a := fun h ↦ by subst h; exact List.Nodup.not_mem_erase hnd hx
    exact ⟨hne, List.mem_of_mem_erase hx⟩
  · rintro ⟨hne, hx⟩
    exact (List.mem_erase_of_ne hne).mpr hx

/-- Insert `new` into list `L` immediately after `prev` (or at the front if `prev = none`). -/
@[expose] def insertAfterList : Option ι → ι → List ι → List ι
  | none, new, L => new :: L
  | some _, _, [] => []
  | some p, new, x :: xs =>
    if x = p then x :: new :: xs else x :: insertAfterList (some p) new xs

/-- `insertAfterList` at the front (`prev = none`). -/
@[simp] theorem insertAfterList_none (new : ι) (L : List ι) :
    insertAfterList none new L = new :: L := by
  cases L <;> rfl

/-- `insertAfterList` after `some p` in an empty list. -/
@[simp] theorem insertAfterList_some_nil (p new : ι) :
    insertAfterList (some p) new [] = [] := rfl

/-- `insertAfterList` after `some p` in a non-empty list. -/
@[simp] theorem insertAfterList_some_cons (p new x : ι) (xs : List ι) :
    insertAfterList (some p) new (x :: xs) =
      if x = p then x :: new :: xs else x :: insertAfterList (some p) new xs := rfl

/-- Membership in `insertAfterList` when `prev` is present (or `none`). -/
theorem mem_insertAfterList_iff {prev : Option ι} {new : ι} {L : List ι}
    (hprev : ∀ p, prev = some p → p ∈ L) {x : ι} :
    x ∈ insertAfterList prev new L ↔ x = new ∨ x ∈ L := by
  cases prev with
  | none => simp
  | some p =>
    have hp : p ∈ L := hprev p rfl
    induction L with
    | nil => simp at hp
    | cons hd tl ih =>
      simp only [insertAfterList]
      by_cases hxp : hd = p
      · subst hxp
        simp only [↓reduceIte, List.mem_cons]
        tauto
      · simp only [hxp, ↓reduceIte, List.mem_cons]
        have hptl : p ∈ tl := (List.mem_cons.mp hp).resolve_left (Ne.symm hxp)
        have hih := ih (fun _ h ↦ Option.some.inj h ▸ hptl) hptl
        tauto

/-- `insertAfterList` preserves `Nodup` when `new ∉ L`. -/
theorem nodup_insertAfterList {prev : Option ι} {new : ι} {L : List ι}
    (hnd : L.Nodup) (hfresh : new ∉ L) :
    (insertAfterList prev new L).Nodup := by
  cases prev with
  | none => simpa using List.nodup_cons.mpr ⟨hfresh, hnd⟩
  | some p =>
    induction L with
    | nil => simp
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons, not_or] at hfresh
      simp only [insertAfterList]
      split_ifs with hxp
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨fun h ↦ ?_, hfresh.2, hnd.2⟩
        rcases List.mem_cons.mp h with rfl | htl
        · exact hfresh.1 rfl
        · exact hnd.1 htl
      · rw [List.nodup_cons]
        refine ⟨?_, ih hnd.2 hfresh.2⟩
        intro hmem
        by_cases hp : p ∈ tl
        · rcases (mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hp)).mp hmem with
            rfl | htl
          · exact hfresh.1 rfl
          · exact hnd.1 htl
        · have hunch : insertAfterList (some p) new tl = tl := by
            clear ih hnd hfresh hxp hmem
            induction tl with
            | nil => rfl
            | cons y ys ihy =>
              simp only [List.mem_cons, not_or] at hp
              simp [Ne.symm hp.1, ihy hp.2]
          rw [hunch] at hmem
          exact hnd.1 hmem

/-- `insertAfterList` splits `L` around `p`: if `L = pre ++ p :: post` with `p ∉ pre`, then
`insertAfterList (some p) new L = pre ++ p :: new :: post`. -/
theorem insertAfterList_append {p new : ι} {pre post : List ι} (hp : p ∉ pre) :
    insertAfterList (some p) new (pre ++ p :: post) = pre ++ p :: new :: post := by
  induction pre with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hp
    simp [Ne.symm hp.1, ih hp.2]

/-- Closest element strictly before `e` in `L` carrying color `c`. -/
@[expose] def listPred (L : List ι) (colors : ι → Finset σ) (e : ι) (c : σ) : Option ι :=
  ((L.takeWhile (fun x ↦ decide (x ≠ e))).filter (fun x ↦ decide (c ∈ colors x))).getLast?

/-- Filter-`getLast?` formula for `listPred`. -/
theorem listPred_eq_getLast? (L : List ι) (colors : ι → Finset σ) (e : ι) (c : σ) :
    listPred L colors e c =
      ((L.takeWhile (fun x ↦ decide (x ≠ e))).filter (fun x ↦ decide (c ∈ colors x))).getLast? :=
  rfl

/-- Closest element strictly after `e` in `L` carrying color `c`. -/
@[expose] def listSucc (L : List ι) (colors : ι → Finset σ) (e : ι) (c : σ) : Option ι :=
  ((L.dropWhile (fun x ↦ decide (x ≠ e))).tail.filter (fun x ↦ decide (c ∈ colors x))).head?

/-- Filter-`head?` formula for `listSucc`. -/
theorem listSucc_eq_head? (L : List ι) (colors : ι → Finset σ) (e : ι) (c : σ) :
    listSucc L colors e c =
      ((L.dropWhile (fun x ↦ decide (x ≠ e))).tail.filter (fun x ↦ decide (c ∈ colors x))).head? :=
  rfl

/-- Helper: splitting a `Nodup` list at `e ∈ L` gives `pre ++ e :: post` with `e ∉ pre` and
`e ∉ post`, and `takeWhile (· ≠ e) = pre`, `(dropWhile (· ≠ e)).tail = post`. -/
theorem takeWhile_dropWhile_of_nodup_append {L pre post : List ι} {e : ι}
    (hL : L = pre ++ e :: post) (hnd : L.Nodup) :
    L.takeWhile (fun x ↦ decide (x ≠ e)) = pre ∧
    (L.dropWhile (fun x ↦ decide (x ≠ e))).tail = post := by
  subst hL
  have hne : ∀ x ∈ pre, x ≠ e := by
    intro x hx heq
    subst heq
    exact (List.nodup_append.mp hnd).2.2 x hx x List.mem_cons_self rfl
  constructor
  · induction pre with
    | nil => simp
    | cons x xs ih =>
      have hxe : x ≠ e := hne x List.mem_cons_self
      rw [List.cons_append, List.takeWhile_cons_of_pos (by simp [hxe])]
      congr 1
      exact ih (List.nodup_cons.mp hnd).2 (fun y hy ↦ hne y (List.mem_cons_of_mem _ hy))
  · induction pre with
    | nil => simp
    | cons x xs ih =>
      have hxe : x ≠ e := hne x List.mem_cons_self
      rw [List.cons_append, List.dropWhile_cons_of_pos (by simp [hxe])]
      exact ih (List.nodup_cons.mp hnd).2 (fun y hy ↦ hne y (List.mem_cons_of_mem _ hy))

/-- Index characterization of `listPred = none`. -/
theorem listPred_eq_none_iff {L : List ι} (hnd : L.Nodup) {idx : ℕ} (hidx : idx < L.length)
    (colors : ι → Finset σ) (c : σ) :
    listPred L colors L[idx] c = none ↔
      ∀ j, ∀ hj : j < idx, c ∉ colors (L[j]'(by omega)) := by
  have hsplit : L = L.take idx ++ L[idx] :: L.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have htw := (takeWhile_dropWhile_of_nodup_append hsplit hnd).1
  simp only [listPred, htw, List.getLast?_eq_none_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h j hj
    exact h L[j] (by
      rw [List.mem_iff_getElem]
      exact ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩)
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.length_take] at hj
    rw [List.getElem_take]
    exact h j (by omega)

/-- Index characterization of `listPred = some a`. -/
theorem listPred_eq_some_iff {L : List ι} (hnd : L.Nodup) {idx : ℕ} (hidx : idx < L.length)
    (colors : ι → Finset σ) (c : σ) (a : ι) :
    listPred L colors L[idx] c = some a ↔
      ∃ j, ∃ hj : j < idx, L[j]'(by omega) = a ∧ c ∈ colors a ∧
        ∀ k, ∀ hk : k < idx, c ∈ colors (L[k]'(by omega)) → k ≤ j := by
  have hsplit : L = L.take idx ++ L[idx] :: L.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have htw := (takeWhile_dropWhile_of_nodup_append hsplit hnd).1
  simp only [listPred, htw]
  set f := (L.take idx).filter (fun x ↦ decide (c ∈ colors x))
  constructor
  · intro hgl
    have hmem_f : a ∈ f := List.mem_of_getLast? hgl
    obtain ⟨ha_take, ha_col⟩ := List.mem_filter.mp hmem_f
    rw [decide_eq_true_eq] at ha_col
    obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha_take
    rw [List.length_take] at hj
    rw [List.getElem_take] at hja
    refine ⟨j, by omega, hja, ha_col, fun k hk hkc ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have htk : L.take idx = L.take (j + 1) ++ (L.take idx).drop (j + 1) := by
      have h1 := (List.take_append_drop (j + 1) (L.take idx)).symm
      rw [List.take_take, min_eq_left (by omega)] at h1
      exact h1
    have hlast_drop : ((L.take idx).drop (j + 1)).filter (fun x ↦ decide (c ∈ colors x)) ≠ [] := by
      intro hemp
      have hmem_k : L[k]'(by omega) ∈ (L.take idx).drop (j + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨k - (j + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop, List.getElem_take]
        congr 1; omega
      have hmem_filt : L[k]'(by omega) ∈
          ((L.take idx).drop (j + 1)).filter (fun x ↦ decide (c ∈ colors x)) :=
        List.mem_filter.mpr ⟨hmem_k, by simp [hkc]⟩
      rw [hemp] at hmem_filt
      exact List.not_mem_nil hmem_filt
    have hgl' : f.getLast? =
        (((L.take idx).drop (j + 1)).filter (fun x ↦ decide (c ∈ colors x))).getLast? := by
      change ((L.take idx).filter _).getLast? = _
      conv_lhs => rw [htk]
      rw [List.filter_append, List.getLast?_append_of_ne_nil _ hlast_drop]
    rw [hgl'] at hgl
    have ha_in_drop : a ∈ (L.take idx).drop (j + 1) :=
      (List.mem_filter.mp (List.mem_of_getLast? hgl)).1
    obtain ⟨r, hr, hra⟩ := List.getElem_of_mem ha_in_drop
    rw [List.getElem_drop, List.getElem_take] at hra
    rw [List.length_drop, List.length_take] at hr
    have hneq := (List.pairwise_iff_getElem.mp hnd) j (j + 1 + r) (by omega) (by omega) (by omega)
    exact hneq (hja.trans hra.symm)
  · rintro ⟨j, hj, rfl, hjc, hmax⟩
    have htk : L.take idx = L.take j ++ L[j] :: (L.take idx).drop (j + 1) := by
      have h1 := (List.take_append_drop j (L.take idx)).symm
      rw [List.take_take, min_eq_left (by omega)] at h1
      have h2 : (L.take idx).drop j = L[j] :: (L.take idx).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take]
      rw [← h2]; exact h1
    have hnil : ((L.take idx).drop (j + 1)).filter (fun x ↦ decide (c ∈ colors x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop, List.length_take] at hr
      rw [List.getElem_drop, List.getElem_take]
      simp only [decide_eq_true_eq]
      intro hc
      have := hmax (j + 1 + r) (by omega) hc
      omega
    change ((L.take idx).filter _).getLast? = some L[j]
    rw [htk, List.filter_append, List.filter_cons]
    simp only [decide_eq_true hjc, ↓reduceIte, hnil]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

/-- Index characterization of `listSucc = none`. -/
theorem listSucc_eq_none_iff {L : List ι} (hnd : L.Nodup) {idx : ℕ} (hidx : idx < L.length)
    (colors : ι → Finset σ) (c : σ) :
    listSucc L colors L[idx] c = none ↔
      ∀ j, ∀ hj : j < L.length, idx < j → c ∉ colors L[j] := by
  have hsplit : L = L.take idx ++ L[idx] :: L.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have hdw := (takeWhile_dropWhile_of_nodup_append hsplit hnd).2
  simp only [listSucc, hdw, List.head?_eq_none_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h j hj hlt
    exact h L[j] (by
      rw [List.mem_iff_getElem]
      refine ⟨j - (idx + 1), by simp; omega, ?_⟩
      rw [List.getElem_drop]; congr 1; omega)
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_drop] at hr
    rw [List.getElem_drop]
    exact h (idx + 1 + r) (by omega) (by omega)

/-- Index characterization of `listSucc = some a`. -/
theorem listSucc_eq_some_iff {L : List ι} (hnd : L.Nodup) {idx : ℕ} (hidx : idx < L.length)
    (colors : ι → Finset σ) (c : σ) (a : ι) :
    listSucc L colors L[idx] c = some a ↔
      ∃ j, ∃ hj : j < L.length, idx < j ∧ L[j] = a ∧ c ∈ colors a ∧
        ∀ k, ∀ hk : k < L.length, idx < k → c ∈ colors L[k] → j ≤ k := by
  have hsplit : L = L.take idx ++ L[idx] :: L.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have hdw := (takeWhile_dropWhile_of_nodup_append hsplit hnd).2
  simp only [listSucc, hdw]
  set f := (L.drop (idx + 1)).filter (fun x ↦ decide (c ∈ colors x))
  constructor
  · intro hhd
    have hmem_f : a ∈ f := List.mem_of_head? hhd
    obtain ⟨ha_drop, ha_col⟩ := List.mem_filter.mp hmem_f
    rw [decide_eq_true_eq] at ha_col
    obtain ⟨r, hr, hra⟩ := List.getElem_of_mem ha_drop
    rw [List.length_drop] at hr
    rw [List.getElem_drop] at hra
    refine ⟨idx + 1 + r, by omega, by omega, hra, ha_col, fun k hk hlt hkc ↦ ?_⟩
    by_contra hlt'
    push Not at hlt'
    have hsp : L.drop (idx + 1) = (L.drop (idx + 1)).take r ++ L.drop (idx + 1 + r) := by
      have h1 := (List.take_append_drop r (L.drop (idx + 1))).symm
      rw [List.drop_drop] at h1
      exact h1
    have hne_pre : ((L.drop (idx + 1)).take r).filter (fun x ↦ decide (c ∈ colors x)) ≠ [] := by
      intro hemp
      have hmem_k : L[k] ∈ (L.drop (idx + 1)).take r := by
        rw [List.mem_iff_getElem]
        refine ⟨k - (idx + 1), by simp; omega, ?_⟩
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      have hf' : L[k] ∈ ((L.drop (idx + 1)).take r).filter (fun x ↦ decide (c ∈ colors x)) :=
        List.mem_filter.mpr ⟨hmem_k, by simp [hkc]⟩
      rw [hemp] at hf'
      exact List.not_mem_nil hf'
    have hhd' : f.head? =
        (((L.drop (idx + 1)).take r).filter (fun x ↦ decide (c ∈ colors x))).head? := by
      change ((L.drop (idx + 1)).filter _).head? = _
      conv_lhs => rw [hsp]
      rw [List.filter_append, List.head?_append_of_ne_nil _ hne_pre]
    rw [hhd'] at hhd
    have ha_pre : a ∈ (L.drop (idx + 1)).take r := (List.mem_filter.mp (List.mem_of_head? hhd)).1
    obtain ⟨m, hm, hma⟩ := List.getElem_of_mem ha_pre
    rw [List.length_take, List.length_drop] at hm
    rw [List.getElem_take, List.getElem_drop] at hma
    have hneq := (List.pairwise_iff_getElem.mp hnd) (idx + 1 + m) (idx + 1 + r)
      (by omega) (by omega) (by omega)
    exact hneq (hma.trans hra.symm)
  · rintro ⟨j, hj, hlt, rfl, hjc, hmin⟩
    have hsp : L.drop (idx + 1) =
        (L.drop (idx + 1)).take (j - (idx + 1)) ++ L[j] :: L.drop (j + 1) := by
      have h1 := (List.take_append_drop (j - (idx + 1)) (L.drop (idx + 1))).symm
      rw [List.drop_drop, show idx + 1 + (j - (idx + 1)) = j by omega,
        List.drop_eq_getElem_cons hj] at h1
      exact h1
    have hnil : ((L.drop (idx + 1)).take (j - (idx + 1))).filter
        (fun x ↦ decide (c ∈ colors x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_take, List.length_drop] at hm
      rw [List.getElem_take, List.getElem_drop]
      simp only [decide_eq_true_eq]
      intro hc
      have := hmin (idx + 1 + m) (by omega) (by omega) hc
      omega
    change ((L.drop (idx + 1)).filter _).head? = some L[j]
    rw [hsp, List.filter_append, hnil, List.nil_append, List.filter_cons]
    simp only [decide_eq_true hjc, ↓reduceIte]
    rfl

end ListHelpers

section ColoredPredecessorSpec

/-- Abstract state of a colored ordered list (`Section 2.3`, `main.tex:598-609`). -/
structure ColoredListState (ι σ : Type) where
  /-- Distinct elements in list order. -/
  elems : List ι
  /-- All elements in `elems` are distinct. -/
  nodup : elems.Nodup
  /-- Finite color set `C(e) ⊆ σ` assigned to each element `e`. -/
  colors : ι → Finset σ
  /-- Elements outside `elems` carry no colors. -/
  colors_outside : ∀ e, e ∉ elems → colors e = ∅

/-- Empty colored ordered list. -/
@[expose, simps] def ColoredListState.empty {ι σ : Type} : ColoredListState ι σ where
  elems := []
  nodup := List.nodup_nil
  colors := fun _ ↦ ∅
  colors_outside _ _ := rfl

/-- Total size `m = |L| + ∑_{e ∈ L} |C(e)|` governing Lemma 5's `O(log m)` time and `O(m)` space
bounds (`main.tex:624-626`). -/
@[expose] def ColoredListState.totalSize {ι σ : Type} (s : ColoredListState ι σ) : ℕ :=
  s.elems.length + (s.elems.map fun e ↦ (s.colors e).card).sum

/-- Additive formula for `ColoredListState.totalSize`. -/
theorem ColoredListState.totalSize_eq_add {ι σ : Type} (s : ColoredListState ι σ) :
    s.totalSize = s.elems.length + (s.elems.map fun e ↦ (s.colors e).card).sum := rfl

/-- The empty colored list has total size `0`. -/
@[simp] theorem ColoredListState.totalSize_empty {ι σ : Type} :
    (ColoredListState.empty (ι := ι) (σ := σ)).totalSize = 0 := rfl

/-- Full six-operation signature for the dynamic colored predecessor problem
(`main.tex:601-608`). -/
inductive ColoredPredOp (ι σ : Type)
  /-- Insert fresh element `new` immediately after `prev` (or at front if `prev = none`). -/
  | insertAfter (prev : Option ι) (new : ι)
  /-- Delete element `e` from the list (clearing its colors). -/
  | delete (e : ι)
  /-- Add color `c` to `C(e)`. -/
  | color (e : ι) (c : σ)
  /-- Remove color `c` from `C(e)`. -/
  | uncolor (e : ι) (c : σ)
  /-- Closest element strictly before `e` carrying color `c`. -/
  | pred (e : ι) (c : σ)
  /-- Closest element strictly after `e` carrying color `c`. -/
  | succ (e : ι) (c : σ)

/-- Result type for each `ColoredPredOp`. -/
abbrev ColoredPredOp.Result {ι σ : Type} : ColoredPredOp ι σ → Type
  | .insertAfter _ _ => Unit
  | .delete _ => Unit
  | .color _ _ => Unit
  | .uncolor _ _ => Unit
  | .pred _ _ => Option ι
  | .succ _ _ => Option ι

/-- Validity predicate for `ColoredPredOp`. -/
@[expose] def coloredPredValid {ι σ : Type} (s : ColoredListState ι σ) :
    ColoredPredOp ι σ → Prop
  | .insertAfter prev new => new ∉ s.elems ∧ ∀ p, prev = some p → p ∈ s.elems
  | .delete e => e ∈ s.elems
  | .color e _ => e ∈ s.elems
  | .uncolor e _ => e ∈ s.elems
  | .pred e _ => e ∈ s.elems
  | .succ e _ => e ∈ s.elems

/-- Validity of `.insertAfter` in `coloredPredValid`. -/
theorem coloredPredValid_insertAfter {ι σ : Type} (s : ColoredListState ι σ)
    (prev : Option ι) (new : ι) :
    coloredPredValid s (.insertAfter prev new) ↔
      new ∉ s.elems ∧ ∀ p, prev = some p → p ∈ s.elems := Iff.rfl

/-- Validity of `.delete` in `coloredPredValid`. -/
@[simp] theorem coloredPredValid_delete {ι σ : Type} (s : ColoredListState ι σ) (e : ι) :
    coloredPredValid s (.delete e) ↔ e ∈ s.elems := Iff.rfl

/-- Validity of `.color` in `coloredPredValid`. -/
@[simp] theorem coloredPredValid_color {ι σ : Type} (s : ColoredListState ι σ) (e : ι) (c : σ) :
    coloredPredValid s (.color e c) ↔ e ∈ s.elems := Iff.rfl

/-- Validity of `.uncolor` in `coloredPredValid`. -/
@[simp] theorem coloredPredValid_uncolor {ι σ : Type} (s : ColoredListState ι σ) (e : ι) (c : σ) :
    coloredPredValid s (.uncolor e c) ↔ e ∈ s.elems := Iff.rfl

/-- Validity of `.pred` in `coloredPredValid`. -/
@[simp] theorem coloredPredValid_pred {ι σ : Type} (s : ColoredListState ι σ) (e : ι) (c : σ) :
    coloredPredValid s (.pred e c) ↔ e ∈ s.elems := Iff.rfl

/-- Validity of `.succ` in `coloredPredValid`. -/
@[simp] theorem coloredPredValid_succ {ι σ : Type} (s : ColoredListState ι σ) (e : ι) (c : σ) :
    coloredPredValid s (.succ e c) ↔ e ∈ s.elems := Iff.rfl

/-- Pure transition function for `ColoredPredOp`. -/
@[expose] def coloredPredStepFn {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    (s : ColoredListState ι σ) : (o : ColoredPredOp ι σ) → ColoredListState ι σ × o.Result
  | .insertAfter prev new =>
    if h : new ∉ s.elems ∧ ∀ p, prev = some p → p ∈ s.elems then
      (⟨insertAfterList prev new s.elems, nodup_insertAfterList s.nodup h.1, s.colors,
        fun e he ↦ s.colors_outside e fun he' ↦
          he ((mem_insertAfterList_iff h.2).mpr (Or.inr he'))⟩,
       ())
    else (s, ())
  | .delete e =>
    (⟨s.elems.erase e, s.nodup.erase e, Function.update s.colors e ∅, fun x hx ↦ by
      by_cases hxe : x = e
      · subst hxe; simp
      · simp only [Function.update_of_ne hxe]
        exact s.colors_outside x fun hx' ↦ hx ((List.mem_erase_of_ne hxe).mpr hx')⟩,
     ())
  | .color e c =>
    if he : e ∈ s.elems then
      (⟨s.elems, s.nodup, Function.update s.colors e (insert c (s.colors e)), fun x hx ↦ by
        have hne : x ≠ e := fun h ↦ hx (h ▸ he)
        simp only [Function.update_of_ne hne]
        exact s.colors_outside x hx⟩,
       ())
    else (s, ())
  | .uncolor e c =>
    (⟨s.elems, s.nodup, Function.update s.colors e ((s.colors e).erase c), fun x hx ↦ by
      by_cases hxe : x = e
      · subst hxe; simp [s.colors_outside x hx]
      · simp only [Function.update_of_ne hxe]
        exact s.colors_outside x hx⟩,
     ())
  | .pred e c => (s, listPred s.elems s.colors e c)
  | .succ e c => (s, listSucc s.elems s.colors e c)

/-- Transition equation of `coloredPredStepFn` on `.insertAfter`. -/
@[simp] theorem coloredPredStepFn_insertAfter {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    (s : ColoredListState ι σ) (prev : Option ι) (new : ι) :
    coloredPredStepFn s (.insertAfter prev new) =
      if h : new ∉ s.elems ∧ ∀ p, prev = some p → p ∈ s.elems then
        (⟨insertAfterList prev new s.elems, nodup_insertAfterList s.nodup h.1, s.colors,
          fun e he ↦ s.colors_outside e fun he' ↦
            he ((mem_insertAfterList_iff h.2).mpr (Or.inr he'))⟩,
         ())
      else (s, ()) := rfl

/-- Transition equation of `coloredPredStepFn` on `.delete`. -/
@[simp] theorem coloredPredStepFn_delete {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    (s : ColoredListState ι σ) (e : ι) :
    coloredPredStepFn s (.delete e) =
      (⟨s.elems.erase e, s.nodup.erase e, Function.update s.colors e ∅, fun x hx ↦ by
        by_cases hxe : x = e
        · subst hxe; simp
        · simp only [Function.update_of_ne hxe]
          exact s.colors_outside x fun hx' ↦ hx ((List.mem_erase_of_ne hxe).mpr hx')⟩,
       ()) := rfl

/-- Transition equation of `coloredPredStepFn` on `.color`. -/
@[simp] theorem coloredPredStepFn_color {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    (s : ColoredListState ι σ) (e : ι) (c : σ) :
    coloredPredStepFn s (.color e c) =
      if he : e ∈ s.elems then
        (⟨s.elems, s.nodup, Function.update s.colors e (insert c (s.colors e)), fun x hx ↦ by
          have hne : x ≠ e := fun h ↦ hx (h ▸ he)
          simp only [Function.update_of_ne hne]
          exact s.colors_outside x hx⟩,
         ())
      else (s, ()) := rfl

/-- Transition equation of `coloredPredStepFn` on `.uncolor`. -/
@[simp] theorem coloredPredStepFn_uncolor {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    (s : ColoredListState ι σ) (e : ι) (c : σ) :
    coloredPredStepFn s (.uncolor e c) =
      (⟨s.elems, s.nodup, Function.update s.colors e ((s.colors e).erase c), fun x hx ↦ by
        by_cases hxe : x = e
        · subst hxe; simp [s.colors_outside x hx]
        · simp only [Function.update_of_ne hxe]
          exact s.colors_outside x hx⟩,
       ()) := rfl

/-- Transition equation of `coloredPredStepFn` on `.pred`. -/
@[simp] theorem coloredPredStepFn_pred {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    (s : ColoredListState ι σ) (e : ι) (c : σ) :
    coloredPredStepFn s (.pred e c) = (s, listPred s.elems s.colors e c) := rfl

/-- Transition equation of `coloredPredStepFn` on `.succ`. -/
@[simp] theorem coloredPredStepFn_succ {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    (s : ColoredListState ι σ) (e : ι) (c : σ) :
    coloredPredStepFn s (.succ e c) = (s, listSucc s.elems s.colors e c) := rfl

/-- Abstract `Cslib.DataStructure.StateTransitionSpec` for the fully dynamic colored predecessor
problem (`Section 2.3`, `main.tex:597-629`). -/
abbrev coloredPredecessorSpec (ι σ : Type) [DecidableEq ι] [DecidableEq σ] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (coloredPredStepFn (ι := ι) (σ := σ))
    (coloredPredValid (ι := ι) (σ := σ))

/-- Incremental four-operation signature for the colored predecessor problem (`Insert`, `Color`,
`Pred`, `Succ`, `main.tex:620, 626`). -/
inductive IncrColoredPredOp (ι σ : Type)
  /-- Insert fresh element `new` immediately after `prev` (or at front if `prev = none`). -/
  | insertAfter (prev : Option ι) (new : ι)
  /-- Add color `c` to `C(e)`. -/
  | color (e : ι) (c : σ)
  /-- Closest element strictly before `e` carrying color `c`. -/
  | pred (e : ι) (c : σ)
  /-- Closest element strictly after `e` carrying color `c`. -/
  | succ (e : ι) (c : σ)

/-- Embed an incremental op into `ColoredPredOp`. -/
@[expose] def IncrColoredPredOp.toFull {ι σ : Type} : IncrColoredPredOp ι σ → ColoredPredOp ι σ
  | .insertAfter prev new => .insertAfter prev new
  | .color e c => .color e c
  | .pred e c => .pred e c
  | .succ e c => .succ e c

/-- Embedding of `.insertAfter` into `ColoredPredOp`. -/
@[simp] theorem IncrColoredPredOp.toFull_insertAfter {ι σ : Type} (prev : Option ι) (new : ι) :
    (IncrColoredPredOp.insertAfter (σ := σ) prev new).toFull = .insertAfter prev new := rfl

/-- Embedding of `.color` into `ColoredPredOp`. -/
@[simp] theorem IncrColoredPredOp.toFull_color {ι σ : Type} (e : ι) (c : σ) :
    (IncrColoredPredOp.color e c).toFull = .color e c := rfl

/-- Embedding of `.pred` into `ColoredPredOp`. -/
@[simp] theorem IncrColoredPredOp.toFull_pred {ι σ : Type} (e : ι) (c : σ) :
    (IncrColoredPredOp.pred e c).toFull = .pred e c := rfl

/-- Embedding of `.succ` into `ColoredPredOp`. -/
@[simp] theorem IncrColoredPredOp.toFull_succ {ι σ : Type} (e : ι) (c : σ) :
    (IncrColoredPredOp.succ e c).toFull = .succ e c := rfl

/-- Result type for `IncrColoredPredOp`. -/
abbrev IncrColoredPredOp.Result {ι σ : Type} (o : IncrColoredPredOp ι σ) : Type :=
  o.toFull.Result

/-- Abstract `Cslib.DataStructure.StateTransitionSpec` for the incremental colored predecessor
problem (`main.tex:620, 626`). -/
abbrev incrColoredPredecessorSpec (ι σ : Type) [DecidableEq ι] [DecidableEq σ] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (fun s (o : IncrColoredPredOp ι σ) ↦ coloredPredStepFn s o.toFull)
    (fun s (o : IncrColoredPredOp ι σ) ↦ coloredPredValid s o.toFull)

end ColoredPredecessorSpec

end Papers.arxiv_2601_16485
