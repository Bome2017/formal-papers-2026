module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Data.List.Permutation
import Mathlib.Data.List.TakeWhile

/-!
# Permutation Carriers, Statistics, and Classes for Jacobi Permutations (`arXiv:2608.11771`)

Foundational definitions, guarded statistics, bridges to `Equiv.Perm (Fin n)` and Euler zigzag
numbers, and computable instances for Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan,
*Bijective proofs of several conjectures on Jacobi permutations*
(`Jacobi-V0804.tex`, Section 1, lines 250–450).

## Main declarations

- **Carrier**: `IsPermOf`, `permFinset`, `mem_permFinset_iff`, `card_permFinset`, `PermOf`,
  `posRange`, `permFinsetN`, `permFinsetN_eq_permutations'`, `oneBasedWordEquivPerm`.
- **Statistics & split**: `firstLetter`, `lastLetter`, `first?`, `first?_def`, `last?`,
  `last?_def`, `cpen`, `cpen?`, `ascbot`, `desbot`, `asc`, `des`, `asc_eq_ascentCount`,
  `des_eq_descentCount`, `splitMin`, `splitMin_eq_iff`.
- **Alternating & Entringer**: `IsAltWord`, `altPerms`, `altPermsEquivUpDownPerms`, `card_altPerms`,
  `entringer`, `entringer_eq_card_altPerms`, `entringer_nonpos`, `entringer_gt`,
  `sum_entringer_eq_eulerZigzag`.
- **Jacobi, André I/II, Simsun**: `rightLargerBlock`, `IsJacobiDirect`, `IsJacobiRec`,
  `isJacobiDirect_iff_isJacobiRec`, `IsJacobiPerm`, `jacobiPerms`, `jacobiPermsN`, `IsAndreWith`,
  `IsAndreIPerm`, `andreIPerms`, `andreIPermsN`, `IsAndreIIPerm`, `andreIIPerms`, `andreIIPermsN`,
  `hasNoDoubleDescent`, `IsSimsunPerm`, `simsunPerms`.
- **Counting & polynomials**: `jLast`, `jCpen`, `jCpenLast`, `jAsc`, `jAscLast`, `aDes`,
  `aDesFirst`, `jacobiAscPoly`, `jacobiLastAscPoly`, and concrete `decide` checks.

## Source correspondence

Section 1 of `Jacobi-V0804.tex` (lines 250–450):
- Lines 259–269 ($\mathfrak{S}_S$, $\mathrm{Alt}_n$, $E_n$, $E_{n,k}$): `IsPermOf`, `permFinset`,
  `PermOf`, `posRange`, `permFinsetN`, `oneBasedWordEquivPerm`, `IsAltWord`, `altPerms`,
  `card_altPerms`, `entringer`, `entringer_eq_card_altPerms`, `sum_entringer_eq_eulerZigzag`.
- Lines 277–299 ($\rho_x$, $\mathcal{J}_S$, $\mathcal{A}^{\mathrm{I}}_S$,
  $\mathcal{A}^{\mathrm{II}}_S$, $n = 4$): `rightLargerBlock`, `IsJacobiDirect`, `IsJacobiRec`,
  `isJacobiDirect_iff_isJacobiRec`, `IsJacobiPerm`, `jacobiPerms`, `jacobiPermsN`,
  `IsAndreIPerm`, `andreIPerms`, `andreIPermsN`, `IsAndreIIPerm`, `andreIIPerms`, `andreIIPermsN`,
  `jacobiPermsN_four`, `andreIPermsN_four`, `andreIIPermsN_four`.
- Lines 301–340, 390, 419–426 ($\mathcal{RS}_n$, stats, counts, $D_n$, $J_{n,k}$):
  `hasNoDoubleDescent`, `IsSimsunPerm`, `simsunPerms`, `simsunPerms_three`,
  `mem_simsunPerms_nine_witness`, `firstLetter`, `lastLetter`, `first?`, `last?`, `cpen`, `cpen?`,
  `ascbot`, `desbot`, `asc`, `des`, `jLast`, `jCpen`, `jCpenLast`, `jAsc`, `jAscLast`, `aDes`,
  `aDesFirst`, `jacobiAscPoly`, `jacobiLastAscPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11771

/-! ### 1. Canonical permutation-of-`S` carrier on `List ℕ` -/

section PermCarrier

/-- A list `w : List ℕ` is a permutation of `S : Finset ℕ` iff `w.Nodup` and `w.toFinset = S`. -/
def IsPermOf (S : Finset ℕ) (w : List ℕ) : Prop := w.Nodup ∧ w.toFinset = S
theorem isPermOf_def (S : Finset ℕ) (w : List ℕ) :
    IsPermOf S w ↔ w.Nodup ∧ w.toFinset = S := Iff.rfl
/-- Computable decidability of `IsPermOf S`. -/
instance instDecidablePredIsPermOf (S : Finset ℕ) : DecidablePred (IsPermOf S) := fun w ↦
  inferInstanceAs (Decidable (w.Nodup ∧ w.toFinset = S))
@[simp, grind =] theorem isPermOf_nil_iff {S : Finset ℕ} : IsPermOf S [] ↔ S = ∅ := by
  simp [isPermOf_def, eq_comm]
theorem IsPermOf.mem_iff {S : Finset ℕ} {w : List ℕ} (hw : IsPermOf S w) (x : ℕ) :
    x ∈ w ↔ x ∈ S := by rw [← hw.2, List.mem_toFinset]
theorem IsPermOf.length_eq {S : Finset ℕ} {w : List ℕ} (hw : IsPermOf S w) :
    w.length = S.card := by rw [← hw.2, List.toFinset_card_of_nodup hw.1]
theorem IsPermOf.ne_nil_of_nonempty {S : Finset ℕ} {w : List ℕ} (hw : IsPermOf S w)
    (hS : S.Nonempty) : w ≠ [] := by
  rintro rfl; obtain ⟨x, hx⟩ := hS; have hE := isPermOf_nil_iff.mp hw; simp [hE] at hx
theorem IsPermOf.nodup {S : Finset ℕ} {w : List ℕ} (hw : IsPermOf S w) : w.Nodup := hw.1
theorem IsPermOf.toFinset_eq {S : Finset ℕ} {w : List ℕ} (hw : IsPermOf S w) :
    w.toFinset = S := hw.2
theorem isPermOf_append_singleton_append {A B : Finset ℕ} {α β : List ℕ} {m : ℕ}
    (hα : IsPermOf A α) (hβ : IsPermOf B β) (hdisj : Disjoint A B)
    (hmA : m ∉ A) (hmB : m ∉ B) :
    IsPermOf (insert m (A ∪ B)) (α ++ [m] ++ β) := by
  refine ⟨?_, ?_⟩
  · rw [List.append_assoc, List.singleton_append, List.nodup_append]
    refine ⟨hα.1, List.nodup_cons.mpr ⟨fun hm ↦ hmB ((hβ.mem_iff m).mp hm), hβ.1⟩, ?_⟩
    rintro a ha b hb rfl
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hmA ((hα.mem_iff a).mp ha)
    · exact Finset.disjoint_left.mp hdisj ((hα.mem_iff a).mp ha) ((hβ.mem_iff a).mp hb')
  · ext x; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert,
      Finset.mem_union, hα.mem_iff, hβ.mem_iff]; tauto
/-- The finset of all list permutations of `S : Finset ℕ`. -/
def permFinset (S : Finset ℕ) : Finset (List ℕ) := (S.sort (· ≤ ·)).permutations.toFinset
theorem permFinset_def (S : Finset ℕ) :
    permFinset S = (S.sort (· ≤ ·)).permutations.toFinset := rfl
/-- Membership in `permFinset S` is equivalent to `IsPermOf S w`. -/
@[simp, grind =] theorem mem_permFinset_iff {S : Finset ℕ} {w : List ℕ} :
    w ∈ permFinset S ↔ IsPermOf S w := by
  rw [permFinset_def, List.mem_toFinset, List.mem_permutations, isPermOf_def]
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  refine ⟨fun hp ↦ ⟨hp.nodup_iff.mpr hnd, by ext x; rw [List.mem_toFinset, hp.mem_iff,
    Finset.mem_sort]⟩, fun ⟨hw_nd, hw_set⟩ ↦ (List.perm_ext_iff_of_nodup hw_nd hnd).mpr fun x ↦ by
      rw [← List.mem_toFinset, hw_set, Finset.mem_sort]⟩
/-- The cardinality of `permFinset S` equals `S.card.factorial`. -/
@[simp, grind =] theorem card_permFinset (S : Finset ℕ) :
    (permFinset S).card = S.card.factorial := by
  rw [permFinset_def, List.toFinset_card_of_nodup (List.nodup_permutations _ (S.sort_nodup _)),
    List.length_permutations, Finset.length_sort]
/-- The subtype of list permutations of a finite set `S : Finset ℕ`. -/
abbrev PermOf (S : Finset ℕ) : Type := { w : List ℕ // IsPermOf S w }
/-- Computable `Fintype` instance on `PermOf S`. -/
instance PermOf.instFintype (S : Finset ℕ) : Fintype (PermOf S) :=
  Fintype.subtype (permFinset S) fun _ ↦ mem_permFinset_iff
/-- The cardinality of `PermOf S` equals `S.card.factorial`. -/
@[simp] theorem card_permOf (S : Finset ℕ) : Fintype.card (PermOf S) = S.card.factorial := by
  rw [Fintype.card_of_subtype (permFinset S) (fun _ ↦ mem_permFinset_iff), card_permFinset]
/-- The positive integer interval `{1, ..., n}` as a `Finset ℕ`. -/
def posRange (n : ℕ) : Finset ℕ := Finset.Icc 1 n
theorem posRange_def (n : ℕ) : posRange n = Finset.Icc 1 n := rfl
@[simp, grind =] theorem mem_posRange_iff {n x : ℕ} : x ∈ posRange n ↔ 1 ≤ x ∧ x ≤ n :=
  Finset.mem_Icc
@[simp, grind =] theorem card_posRange (n : ℕ) : (posRange n).card = n := by
  rw [posRange_def, Nat.card_Icc]; omega
/-- The finset of one-line permutations of `{1, ..., n}` on `List ℕ`. -/
def permFinsetN (n : ℕ) : Finset (List ℕ) := permFinset (posRange n)
theorem permFinsetN_def (n : ℕ) : permFinsetN n = permFinset (posRange n) := rfl
@[simp, grind =] theorem mem_permFinsetN_iff {n : ℕ} {w : List ℕ} :
    w ∈ permFinsetN n ↔ IsPermOf (posRange n) w := mem_permFinset_iff
@[simp, grind =] theorem card_permFinsetN (n : ℕ) : (permFinsetN n).card = n.factorial := by
  rw [permFinsetN_def, card_permFinset, card_posRange]
/-- Computable presentation of `permFinsetN n` via `(List.range' 1 n).permutations'.toFinset`. -/
theorem permFinsetN_eq_permutations' (n : ℕ) :
    permFinsetN n = (List.range' 1 n).permutations'.toFinset := by
  ext w; rw [mem_permFinsetN_iff, isPermOf_def, List.mem_toFinset, List.mem_permutations']
  have hnd : (List.range' 1 n).Nodup := List.nodup_range'
  refine ⟨fun ⟨hw_nd, hw_set⟩ ↦ (List.perm_ext_iff_of_nodup hw_nd hnd).mpr fun x ↦ ?_,
    fun hp ↦ ⟨hp.nodup_iff.mpr hnd, by ext x; rw [List.mem_toFinset, hp.mem_iff,
      List.mem_range'_1, mem_posRange_iff]; omega⟩⟩
  rw [← List.mem_toFinset, hw_set, mem_posRange_iff, List.mem_range'_1]; omega

/-- Canonical bijection between 1-based permutations in `PermOf (posRange n)` and
`Equiv.Perm (Fin n)` via `Equiv.Perm.toWord`. -/
def oneBasedWordEquivPerm (n : ℕ) : PermOf (posRange n) ≃ Equiv.Perm (Fin n) where
  toFun := fun w ↦
    let f : (x : ℕ) → x ∈ w.1 → Fin n := fun x hx ↦
      ⟨x - 1, by have hm := mem_posRange_iff.mp ((w.2.mem_iff x).mp hx); omega⟩
    let l : List (Fin n) := w.1.pmap f fun _ hx ↦ hx
    have hnd : l.Nodup := List.Nodup.pmap (fun a ha b hb heq ↦ by
      have ha1 := (mem_posRange_iff.mp ((w.2.mem_iff a).mp ha)).1
      have hb1 := (mem_posRange_iff.mp ((w.2.mem_iff b).mp hb)).1
      have hval := congrArg Fin.val heq; dsimp only [f] at hval; omega) w.2.1
    Equiv.Perm.ofWord l ((List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun i ↦ by
      simp only [List.mem_finRange, iff_true, l, List.mem_pmap]
      exact ⟨i.val + 1, (w.2.mem_iff (i.val + 1)).mpr (mem_posRange_iff.mpr (by omega)),
        Fin.ext (by dsimp only [f]; omega)⟩)
  invFun := fun σ ↦ ⟨σ.toWord.map (fun i : Fin n ↦ i.val + 1),
    ⟨σ.nodup_toWord.map fun i j h ↦ Fin.ext (by omega), by
      ext x; simp only [List.mem_toFinset, List.mem_map, σ.mem_toWord, true_and, mem_posRange_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; exact ⟨Nat.succ_pos _, i.isLt⟩,
        fun ⟨hx1, hxn⟩ ↦ ⟨⟨x - 1, by omega⟩, by dsimp only; omega⟩⟩⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    dsimp only; rw [Equiv.Perm.toWord_ofWord]
    refine List.ext_getElem (by simp [List.length_pmap]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_pmap]
    have hm := mem_posRange_iff.mp ((w.2.mem_iff w.1[i]).mp (List.getElem_mem _)); omega
  right_inv := fun σ ↦ by
    dsimp only; refine Equiv.Perm.toWord_injective ?_; rw [Equiv.Perm.toWord_ofWord]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_pmap, List.getElem_map]; exact Fin.ext (by dsimp only; omega)

@[simp, grind =] theorem oneBasedWordEquivPerm_symm_val (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((oneBasedWordEquivPerm n).symm σ).1 = σ.toWord.map (fun i : Fin n ↦ i.val + 1) := rfl

theorem oneBasedWordEquivPerm_apply_val_add_one (n : ℕ) (w : PermOf (posRange n)) (i : Fin n) :
    ((oneBasedWordEquivPerm n w) i).val + 1 =
      w.1[i.val]'(by rw [w.2.length_eq, card_posRange]; exact i.isLt) := by
  dsimp only [oneBasedWordEquivPerm, Equiv.coe_fn_mk]; rw [Equiv.Perm.ofWord_apply]
  simp only [List.getElem_pmap]
  have hlt : i.val < w.1.length := by rw [w.2.length_eq, card_posRange]; exact i.isLt
  have hm := mem_posRange_iff.mp ((w.2.mem_iff w.1[i.val]).mp (List.getElem_mem hlt)); omega

theorem getElem_oneBasedWordEquivPerm_symm (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((oneBasedWordEquivPerm n).symm σ).1[i.val]'(by simp) = (σ i).val + 1 := by
  simp [Equiv.Perm.getElem_toWord]

theorem oneBasedWordEquivPerm_apply_lt_iff (n : ℕ) (w : PermOf (posRange n)) (i j : Fin n) :
    oneBasedWordEquivPerm n w i < oneBasedWordEquivPerm n w j ↔
      w.1[i.val]'(by rw [w.2.length_eq, card_posRange]; exact i.isLt) <
        w.1[j.val]'(by rw [w.2.length_eq, card_posRange]; exact j.isLt) := by
  rw [← oneBasedWordEquivPerm_apply_val_add_one n w i,
    ← oneBasedWordEquivPerm_apply_val_add_one n w j, Fin.lt_def]; omega

end PermCarrier

/-! ### 2. Guarded permutation statistics and minimum splitting -/

section GuardedStatistics

/-- The first letter of a nonempty list `w : List ℕ`. -/
def firstLetter (w : List ℕ) (hw : w ≠ []) : ℕ := w.head hw
theorem firstLetter_def (w : List ℕ) (hw : w ≠ []) : firstLetter w hw = w.head hw := rfl
theorem firstLetter_eq_getElem_zero (w : List ℕ) (hw : w ≠ []) :
    firstLetter w hw = w[0]'(List.length_pos_of_ne_nil hw) := List.head_eq_getElem hw
@[simp, grind =] theorem firstLetter_cons (a : ℕ) (t : List ℕ) :
    firstLetter (a :: t) (List.cons_ne_nil a t) = a := rfl
/-- The last letter of a nonempty list `w : List ℕ`. -/
def lastLetter (w : List ℕ) (hw : w ≠ []) : ℕ := w.getLast hw
theorem lastLetter_def (w : List ℕ) (hw : w ≠ []) : lastLetter w hw = w.getLast hw := rfl
theorem lastLetter_eq_getElem (w : List ℕ) (hw : w ≠ []) :
    lastLetter w hw = w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw) Nat.one_pos) :=
  List.getLast_eq_getElem hw
@[simp, grind =] theorem lastLetter_singleton (a : ℕ) :
    lastLetter [a] (List.cons_ne_nil a []) = a := rfl
/-- Safe optional first letter of `w : List ℕ`. -/
def first? (w : List ℕ) : Option ℕ := w.head?
theorem first?_def (w : List ℕ) : first? w = w.head? := rfl
@[simp, grind =] theorem first?_nil : first? [] = none := rfl
@[simp, grind =] theorem first?_cons (a : ℕ) (t : List ℕ) : first? (a :: t) = some a := rfl
theorem first?_eq_some_iff {w : List ℕ} {k : ℕ} :
    first? w = some k ↔ ∃ hw : w ≠ [], firstLetter w hw = k := by cases w <;> simp
/-- Safe optional last letter of `w : List ℕ`. -/
def last? (w : List ℕ) : Option ℕ := w.getLast?
theorem last?_def (w : List ℕ) : last? w = w.getLast? := rfl
@[simp, grind =] theorem last?_nil : last? [] = none := rfl
@[simp, grind =] theorem last?_singleton (a : ℕ) : last? [a] = some a := rfl
theorem last?_eq_some_iff {w : List ℕ} {k : ℕ} :
    last? w = some k ↔ ∃ hw : w ≠ [], lastLetter w hw = k := by
  cases w with | nil => simp | cons a t =>
    rw [last?_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a t), Option.some.injEq]
    exact ⟨fun h ↦ ⟨List.cons_ne_nil a t, h⟩, fun ⟨_, h⟩ ↦ h⟩
/-- Complement of the penultimate letter `n + 1 - w[w.length - 2]` for `2 ≤ w.length`. -/
def cpen (n : ℕ) (w : List ℕ) (hw : 2 ≤ w.length) : ℕ := n + 1 - w[w.length - 2]'(by omega)
theorem cpen_def (n : ℕ) (w : List ℕ) (hw : 2 ≤ w.length) :
    cpen n w hw = n + 1 - w[w.length - 2]'(by omega) := rfl
/-- Safe optional complement of the penultimate letter (`none` when `w.length < 2`). -/
def cpen? (n : ℕ) (w : List ℕ) : Option ℕ :=
  if h : 2 ≤ w.length then some (cpen n w h) else none
theorem cpen?_def (n : ℕ) (w : List ℕ) :
    cpen? n w = if h : 2 ≤ w.length then some (cpen n w h) else none := rfl
theorem cpen?_eq_none_of_length_lt {n : ℕ} {w : List ℕ} (hw : w.length < 2) :
    cpen? n w = none := by simp [cpen?_def, Nat.not_le.mpr hw]
theorem cpen?_eq_some_iff {n : ℕ} {w : List ℕ} {k : ℕ} :
    cpen? n w = some k ↔ ∃ hw : 2 ≤ w.length, cpen n w hw = k := by
  by_cases hw : 2 ≤ w.length <;> simp [cpen?_def, hw]
/-- The finset of ascent bottoms `{w[i] | w[i] < w[i + 1]}` of `w : List ℕ`. -/
def ascbot : List ℕ → Finset ℕ
  | [] | [_] => ∅
  | a :: b :: rest => if a < b then insert a (ascbot (b :: rest)) else ascbot (b :: rest)
@[simp, grind =] theorem ascbot_nil : ascbot [] = ∅ := rfl
@[simp, grind =] theorem ascbot_singleton (a : ℕ) : ascbot [a] = ∅ := rfl
/-- The finset of descent bottoms `{w[i + 1] | w[i + 1] < w[i]}` of `w : List ℕ`. -/
def desbot : List ℕ → Finset ℕ
  | [] | [_] => ∅
  | a :: b :: rest => if b < a then insert b (desbot (b :: rest)) else desbot (b :: rest)
@[simp, grind =] theorem desbot_nil : desbot [] = ∅ := rfl
@[simp, grind =] theorem desbot_singleton (a : ℕ) : desbot [a] = ∅ := rfl

/-- Membership in `ascbot w` holds iff `x = w[i] < w[i + 1]` for some index `i`. -/
@[simp, grind =] theorem mem_ascbot_iff (w : List ℕ) (x : ℕ) :
    x ∈ ascbot w ↔ ∃ (i : ℕ) (h : i + 1 < w.length), w[i] = x ∧ w[i] < w[i + 1] := by
  match w with
  | [] | [_] => simp
  | a :: b :: r =>
    dsimp only [ascbot]; split_ifs with hab <;> simp only [Finset.mem_insert,
      mem_ascbot_iff (b :: r) x]
    · exact ⟨fun h ↦ h.elim (fun e ↦ ⟨0, by simp, e.symm, hab⟩) fun ⟨i, hi, hx, hlt⟩ ↦
        ⟨i + 1, by simpa using hi, hx, hlt⟩, fun ⟨i, h, hx, hlt⟩ ↦ by cases i with
        | zero => exact Or.inl hx.symm | succ j => exact Or.inr ⟨j, by simpa using h, hx, hlt⟩⟩
    · exact ⟨fun ⟨i, hi, hx, hlt⟩ ↦ ⟨i + 1, by simpa using hi, hx, hlt⟩, fun ⟨i, h, hx, hlt⟩ ↦
        by cases i with | zero => exact absurd hlt hab | succ j =>
          exact ⟨j, by simpa using h, hx, hlt⟩⟩

/-- Membership in `desbot w` holds iff `x = w[i + 1] < w[i]` for some index `i`. -/
@[simp, grind =] theorem mem_desbot_iff (w : List ℕ) (x : ℕ) :
    x ∈ desbot w ↔ ∃ (i : ℕ) (h : i + 1 < w.length), w[i + 1] = x ∧ w[i + 1] < w[i] := by
  match w with
  | [] | [_] => simp
  | a :: b :: r =>
    dsimp only [desbot]; split_ifs with hba <;> simp only [Finset.mem_insert,
      mem_desbot_iff (b :: r) x]
    · exact ⟨fun h ↦ h.elim (fun e ↦ ⟨0, by simp, e.symm, hba⟩) fun ⟨i, hi, hx, hlt⟩ ↦
        ⟨i + 1, by simpa using hi, hx, hlt⟩, fun ⟨i, h, hx, hlt⟩ ↦ by cases i with
        | zero => exact Or.inl hx.symm | succ j => exact Or.inr ⟨j, by simpa using h, hx, hlt⟩⟩
    · exact ⟨fun ⟨i, hi, hx, hlt⟩ ↦ ⟨i + 1, by simpa using hi, hx, hlt⟩, fun ⟨i, h, hx, hlt⟩ ↦
        by cases i with | zero => exact absurd hlt hba | succ j =>
          exact ⟨j, by simpa using h, hx, hlt⟩⟩

/-- The ascent count `|ascbot w|` of a word `w : List ℕ`. -/
def asc (w : List ℕ) : ℕ := (ascbot w).card
theorem asc_def (w : List ℕ) : asc w = (ascbot w).card := rfl
@[simp, grind =] theorem asc_nil : asc [] = 0 := rfl
@[simp, grind =] theorem asc_singleton (a : ℕ) : asc [a] = 0 := rfl

/-- The descent count `|desbot w|` of a word `w : List ℕ`. -/
def des (w : List ℕ) : ℕ := (desbot w).card
theorem des_def (w : List ℕ) : des w = (desbot w).card := rfl
@[simp, grind =] theorem des_nil : des [] = 0 := rfl
@[simp, grind =] theorem des_singleton (a : ℕ) : des [a] = 0 := rfl

/-- Under `oneBasedWordEquivPerm n`, `asc w.1` equals `Equiv.Perm.ascentCount`. -/
theorem asc_eq_ascentCount (n : ℕ) (w : PermOf (posRange n)) :
    asc w.1 = (oneBasedWordEquivPerm n w).ascentCount := by
  let σ := oneBasedWordEquivPerm n w
  have hlen : w.1.length = n := by rw [w.2.length_eq, card_posRange]
  rw [asc_def, Equiv.Perm.ascentCount_def]; symm
  refine Finset.card_bij (fun i _ ↦ (σ i).val + 1) ?_
    (fun _ _ _ _ h ↦ σ.injective (Fin.ext (by omega))) ?_
  · intro i hi
    obtain ⟨h, hlt⟩ := (Equiv.Perm.isAscentAt_iff σ i).mp ((Equiv.Perm.mem_ascentSet_iff σ i).mp hi)
    rw [mem_ascbot_iff]
    refine ⟨i.val, by omega, (oneBasedWordEquivPerm_apply_val_add_one n w i).symm, ?_⟩
    rw [← oneBasedWordEquivPerm_apply_val_add_one n w i,
      ← oneBasedWordEquivPerm_apply_val_add_one n w ⟨i.val + 1, h⟩]
    exact Nat.add_lt_add_right hlt 1
  · intro x hx; obtain ⟨k, hk, hxk, hlt⟩ := (mem_ascbot_iff w.1 x).mp hx
    let i : Fin n := ⟨k, by omega⟩
    exact ⟨i, (Equiv.Perm.mem_ascentSet_iff σ i).mpr ⟨by dsimp only [i]; omega,
      (oneBasedWordEquivPerm_apply_lt_iff n w i ⟨k + 1, by omega⟩).mpr hlt⟩,
      (oneBasedWordEquivPerm_apply_val_add_one n w i).trans hxk⟩

/-- Under `oneBasedWordEquivPerm n`, `des w.1` equals `Equiv.Perm.descentCount`. -/
theorem des_eq_descentCount (n : ℕ) (w : PermOf (posRange n)) :
    des w.1 = (oneBasedWordEquivPerm n w).descentCount := by
  cases n with
  | zero => simp [List.eq_nil_of_length_eq_zero (by rw [w.2.length_eq, card_posRange]),
      Equiv.Perm.descentCount_zero]
  | succ m =>
    let σ := oneBasedWordEquivPerm (m + 1) w
    have hlen : w.1.length = m + 1 := by rw [w.2.length_eq, card_posRange]
    rw [des_def, Equiv.Perm.descentCount_succ_eq_card_filter]; symm
    refine Finset.card_bij (fun (j : Fin m) _ ↦ (σ j.succ).val + 1) ?_
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp (σ.injective (Fin.ext (by omega)))) ?_
    · intro j hj; have hlt := (Finset.mem_filter.mp hj).2; rw [mem_desbot_iff]
      have h1 := oneBasedWordEquivPerm_apply_val_add_one (m + 1) w j.succ
      have h2 := oneBasedWordEquivPerm_apply_val_add_one (m + 1) w j.castSucc
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
      refine ⟨j.val, by omega, h1.symm, ?_⟩; rw [← h1, ← h2]; exact Nat.add_lt_add_right hlt 1
    · intro x hx; obtain ⟨k, hk, hxk, hlt⟩ := (mem_desbot_iff w.1 x).mp hx
      let j : Fin m := ⟨k, by omega⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (oneBasedWordEquivPerm_apply_lt_iff (m + 1) w j.succ j.castSucc).mpr hlt⟩,
        (oneBasedWordEquivPerm_apply_val_add_one (m + 1) w j.succ).trans hxk⟩

/-- Split a nonempty list `w : List ℕ` at its minimum element `m`, returning `(α, m, β)` with
`w = α ++ [m] ++ β`, all elements of `α` strictly greater than `m`, and all elements of `β` at
least `m`. -/
def splitMin : (w : List ℕ) → w ≠ [] → List ℕ × ℕ × List ℕ
  | [], hw => absurd rfl hw
  | [x], _ => ([], x, [])
  | x :: y :: xs, _ =>
    let p := splitMin (y :: xs) (List.cons_ne_nil y xs)
    if x ≤ p.2.1 then ([], x, y :: xs) else (x :: p.1, p.2.1, p.2.2)
@[simp, grind =] theorem splitMin_singleton (x : ℕ) :
    splitMin [x] (List.cons_ne_nil x []) = ([], x, []) := rfl
/-- Concatenating `(splitMin w hw)` reconstructs `w`. -/
theorem splitMin_append (w : List ℕ) (hw : w ≠ []) :
    (splitMin w hw).1 ++ [(splitMin w hw).2.1] ++ (splitMin w hw).2.2 = w := by
  match w with
  | [] => exact absurd rfl hw
  | [_] => simp
  | x :: y :: rest =>
    dsimp only [splitMin]; split_ifs
    · simp
    · simp only [List.cons_append]; exact congrArg (x :: ·) (splitMin_append (y :: rest) _)
theorem splitMin_min_mem (w : List ℕ) (hw : w ≠ []) : (splitMin w hw).2.1 ∈ w := by
  have hm : (splitMin w hw).2.1 ∈
      (splitMin w hw).1 ++ [(splitMin w hw).2.1] ++ (splitMin w hw).2.2 := by simp
  rwa [splitMin_append w hw] at hm
theorem splitMin_le_of_mem {w : List ℕ} (hw : w ≠ []) {x : ℕ} (hx : x ∈ w) :
    (splitMin w hw).2.1 ≤ x := by
  match w with
  | [] => exact absurd rfl hw
  | [_] => simp only [List.mem_singleton] at hx; subst hx; simp
  | _ :: b :: rest =>
    dsimp only [splitMin]; split_ifs with hle <;> rcases List.mem_cons.mp hx with rfl | hm
    · exact le_rfl
    · exact hle.trans (splitMin_le_of_mem (List.cons_ne_nil b rest) hm)
    · exact Nat.le_of_lt (Nat.lt_of_not_ge hle)
    · exact splitMin_le_of_mem (List.cons_ne_nil b rest) hm
theorem splitMin_lt_left {w : List ℕ} (hw : w ≠ []) {a : ℕ} (ha : a ∈ (splitMin w hw).1) :
    (splitMin w hw).2.1 < a := by
  match w with
  | [] => exact absurd rfl hw
  | [_] => simp at ha
  | _ :: y :: rest =>
    dsimp only [splitMin] at ha ⊢; split_ifs at ha ⊢ with hle
    · simp at ha
    · rcases List.mem_cons.mp ha with rfl | hm
      · exact Nat.lt_of_not_ge hle
      · exact splitMin_lt_left (List.cons_ne_nil y rest) hm
theorem splitMin_lt_right {w : List ℕ} (hw : w ≠ []) (hnodup : w.Nodup) {b : ℕ}
    (hb : b ∈ (splitMin w hw).2.2) : (splitMin w hw).2.1 < b := by
  have hnd := hnodup; rw [← splitMin_append w hw, List.append_assoc, List.singleton_append] at hnd
  have hne : (splitMin w hw).2.1 ≠ b := fun e ↦
    (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (e ▸ hb)
  exact lt_of_le_of_ne (splitMin_le_of_mem hw (by rw [← splitMin_append w hw]; simp [hb])) hne
theorem splitMin_length_left_lt (w : List ℕ) (hw : w ≠ []) :
    (splitMin w hw).1.length < w.length := by
  have h := congrArg List.length (splitMin_append w hw); simp at h; omega
theorem splitMin_length_right_lt (w : List ℕ) (hw : w ≠ []) :
    (splitMin w hw).2.2.length < w.length := by
  have h := congrArg List.length (splitMin_append w hw); simp at h; omega
theorem splitMin_nodup_left {w : List ℕ} (hw : w ≠ []) (hnodup : w.Nodup) :
    (splitMin w hw).1.Nodup := by
  have h := hnodup; rw [← splitMin_append w hw] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
theorem splitMin_nodup_right {w : List ℕ} (hw : w ≠ []) (hnodup : w.Nodup) :
    (splitMin w hw).2.2.Nodup := by
  have h := hnodup; rw [← splitMin_append w hw] at h; exact (List.nodup_append.mp h).2.1
private lemma append_eq_append_of_notMem_left {α β α' β' : List ℕ} {m : ℕ}
    (hm1 : m ∉ α) (hm2 : m ∉ α') (h : α ++ m :: β = α' ++ m :: β') : α = α' ∧ β = β' := by
  match α, α' with
  | [], [] => simp_all
  | [], _ :: _ => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
                  exact absurd h.1.symm fun e ↦ hm2 (e ▸ List.mem_cons_self)
  | _ :: _, [] => simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
                  exact absurd h.1 fun e ↦ hm1 (e ▸ List.mem_cons_self)
  | a :: as, _ :: as' =>
    simp only [List.cons_append, List.cons.injEq] at h
    have hr := append_eq_append_of_notMem_left (fun hm ↦ hm1 (List.mem_cons_of_mem _ hm))
      (fun hm ↦ hm2 (List.mem_cons_of_mem _ hm)) h.2
    exact ⟨congrArg (a :: ·) hr.1 |>.trans (h.1 ▸ rfl), hr.2⟩
/-- Uniqueness characterization of `splitMin` for duplicate-free lists. -/
theorem splitMin_eq_iff {w : List ℕ} (hw : w ≠ []) (hnodup : w.Nodup)
    {α : List ℕ} {m : ℕ} {β : List ℕ} :
    splitMin w hw = (α, m, β) ↔
      w = α ++ [m] ++ β ∧ (∀ a ∈ α, m < a) ∧ (∀ b ∈ β, m < b) := by
  constructor
  · intro h; rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨(splitMin_append w hw).symm,
      fun a ha ↦ splitMin_lt_left hw ha, fun b hb ↦ splitMin_lt_right hw hnodup hb⟩
  · rintro ⟨happ, ha, hb⟩; let p := splitMin w hw
    have hm_le_p : m ≤ p.2.1 := by
      have hmem : p.2.1 ∈ α ++ [m] ++ β := happ ▸ splitMin_min_mem w hw
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (h1 | rfl) | h2
      · exact (ha _ h1).le
      · exact le_rfl
      · exact (hb _ h2).le
    have hm_eq : p.2.1 = m := le_antisymm (splitMin_le_of_mem hw (by rw [happ]; simp)) hm_le_p
    have hm_not_p1 : m ∉ p.1 := fun hm ↦ by
      have hlt := splitMin_lt_left hw hm; rw [hm_eq] at hlt; exact lt_irrefl m hlt
    have hsplit_eq : p.1 ++ m :: p.2.2 = α ++ m :: β := by
      have h1 : p.1 ++ [p.2.1] ++ p.2.2 = α ++ [m] ++ β := (splitMin_append w hw).trans happ
      simpa only [List.append_assoc, List.singleton_append, hm_eq] using h1
    obtain ⟨hα, hβ⟩ := append_eq_append_of_notMem_left hm_not_p1
      (fun hm ↦ lt_irrefl m (ha m hm)) hsplit_eq
    exact Prod.ext hα (Prod.ext hm_eq hβ)

private lemma mem_ascbot_append_singleton_append {α β : List ℕ} {m x : ℕ}
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    x ∈ ascbot (α ++ [m] ++ β) ↔
      x ∈ ascbot α ∨ x ∈ ascbot β ∨ (β ≠ [] ∧ x = m) := by
  have h1 := mem_ascbot_iff (α ++ [m] ++ β) x
  have h2 := mem_ascbot_iff α x
  have h3 := mem_ascbot_iff β x
  rw [h1, h2, h3]
  have happ : α ++ [m] ++ β = α ++ m :: β := by simp
  have hlen : (α ++ [m] ++ β).length = α.length + 1 + β.length := by simp; omega
  constructor
  · rintro ⟨i, hi, hix, hlt⟩
    have hilen : i + 1 < α.length + 1 + β.length := hlen ▸ hi
    by_cases h1lt : i + 1 < α.length
    · refine Or.inl ⟨i, h1lt, ?_, ?_⟩
      · simpa [happ, List.getElem_append_left (by omega : i < α.length)] using hix
      · simpa [happ, List.getElem_append_left (by omega : i < α.length),
          List.getElem_append_left h1lt] using hlt
    · by_cases h1eq : i + 1 = α.length
      · have hi_lt : i < α.length := by omega
        have hga : (α ++ [m] ++ β)[i]'(by omega) = α[i]'hi_lt := by
          simp [happ, List.getElem_append_left hi_lt]
        have hgm : (α ++ [m] ++ β)[i + 1]'hi = m := by
          simp [happ, h1eq]
        rw [hga, hgm] at hlt
        exact absurd (ha _ (List.getElem_mem hi_lt)) (not_lt_of_gt hlt)
      · by_cases hieq : i = α.length
        · subst hieq
          have hβne : β ≠ [] := by intro h; simp [h] at hilen
          have hgm : (α ++ [m] ++ β)[α.length]'(by omega) = m := by
            simp [happ, List.getElem_append_right le_rfl]
          rw [hgm] at hix
          exact Or.inr (Or.inr ⟨hβne, hix.symm⟩)
        · have hjpos : i - (α.length + 1) + 1 < β.length := by omega
          have hi1 : (α ++ [m] ++ β)[i]'(by omega) = β[i - (α.length + 1)]'(by omega) := by
            have hd : α.length ≤ i := by omega
            simp only [happ, List.getElem_append_right hd]
            have hs : i - α.length = (i - (α.length + 1)) + 1 := by omega
            simp [hs]
          have hi2 : (α ++ [m] ++ β)[i + 1]'hi = β[i - (α.length + 1) + 1]'hjpos := by
            have hd : α.length ≤ i + 1 := by omega
            simp only [happ, List.getElem_append_right hd]
            have hs : i + 1 - α.length = (i - (α.length + 1) + 1) + 1 := by omega
            simp [hs]
          rw [hi1] at hix hlt; rw [hi2] at hlt
          exact Or.inr (Or.inl ⟨i - (α.length + 1), hjpos, hix, hlt⟩)
  · rintro (⟨i, hi, hix, hlt⟩ | ⟨j, hj, hjx, hlt⟩ | ⟨hβne, hxm⟩)
    · refine ⟨i, by rw [hlen]; omega, ?_, ?_⟩
      · simpa [happ, List.getElem_append_left (by omega : i < α.length)] using hix
      · simpa [happ, List.getElem_append_left (by omega : i < α.length),
          List.getElem_append_left hi] using hlt
    · have hi1 : (α ++ [m] ++ β)[α.length + 1 + j]'(by rw [hlen]; omega) = β[j] := by
        simp [happ, List.getElem_append_right (by omega : α.length ≤ α.length + 1 + j),
          show α.length + 1 + j - α.length = j + 1 by omega]
      have hi2 : (α ++ [m] ++ β)[α.length + 1 + j + 1]'(by rw [hlen]; omega) = β[j + 1] := by
        simp [happ, List.getElem_append_right (by omega : α.length ≤ α.length + 1 + j + 1),
          show α.length + 1 + j + 1 - α.length = (j + 1) + 1 by omega]
      refine ⟨α.length + 1 + j, by rw [hlen]; omega, ?_, ?_⟩
      · rwa [hi1]
      · rwa [hi1, hi2]
    · subst x
      have hβpos : 0 < β.length := List.length_pos_of_ne_nil hβne
      have hi1 : (α ++ [m] ++ β)[α.length]'(by rw [hlen]; omega) = m := by simp
      have hi2 : (α ++ [m] ++ β)[α.length + 1]'(by rw [hlen]; omega) = β[0]'hβpos := by simp
      refine ⟨α.length, by rw [hlen]; omega, hi1, ?_⟩
      rw [hi1, hi2]; exact hb _ (List.getElem_mem hβpos)

private lemma mem_desbot_append_singleton_append {α β : List ℕ} {m x : ℕ}
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    x ∈ desbot (α ++ [m] ++ β) ↔
      x ∈ desbot α ∨ x ∈ desbot β ∨ (α ≠ [] ∧ x = m) := by
  have h1 := mem_desbot_iff (α ++ [m] ++ β) x
  have h2 := mem_desbot_iff α x
  have h3 := mem_desbot_iff β x
  rw [h1, h2, h3]
  have happ : α ++ [m] ++ β = α ++ m :: β := by simp
  have hlen : (α ++ [m] ++ β).length = α.length + 1 + β.length := by simp; omega
  constructor
  · rintro ⟨i, hi, hix, hlt⟩
    have hilen : i + 1 < α.length + 1 + β.length := hlen ▸ hi
    by_cases h1lt : i + 1 < α.length
    · refine Or.inl ⟨i, h1lt, ?_, ?_⟩
      · simpa [happ, List.getElem_append_left h1lt] using hix
      · simpa [happ, List.getElem_append_left (by omega : i < α.length),
          List.getElem_append_left h1lt] using hlt
    · by_cases h1eq : i + 1 = α.length
      · have hαne : α ≠ [] := by intro h; simp [h] at h1eq
        have hgm : (α ++ [m] ++ β)[i + 1]'hi = m := by
          simp [happ, h1eq]
        rw [hgm] at hix
        exact Or.inr (Or.inr ⟨hαne, hix.symm⟩)
      · by_cases hieq : i = α.length
        · subst hieq
          have hβpos : 0 < β.length := by omega
          have hgm : (α ++ [m] ++ β)[α.length]'(by omega) = m := by
            simp [happ, List.getElem_append_right le_rfl]
          have hgb : (α ++ [m] ++ β)[α.length + 1]'hi = β[0]'hβpos := by
            simp [happ, List.getElem_append_right (by omega : α.length ≤ α.length + 1)]
          rw [hgm, hgb] at hlt
          exact absurd (hb _ (List.getElem_mem hβpos)) (not_lt_of_gt hlt)
        · have hjpos : i - (α.length + 1) + 1 < β.length := by omega
          have hi1 : (α ++ [m] ++ β)[i]'(by omega) = β[i - (α.length + 1)]'(by omega) := by
            have hd : α.length ≤ i := by omega
            simp only [happ, List.getElem_append_right hd]
            have hs : i - α.length = (i - (α.length + 1)) + 1 := by omega
            simp [hs]
          have hi2 : (α ++ [m] ++ β)[i + 1]'hi = β[i - (α.length + 1) + 1]'hjpos := by
            have hd : α.length ≤ i + 1 := by omega
            simp only [happ, List.getElem_append_right hd]
            have hs : i + 1 - α.length = (i - (α.length + 1) + 1) + 1 := by omega
            simp [hs]
          rw [hi1] at hlt; rw [hi2] at hix hlt
          exact Or.inr (Or.inl ⟨i - (α.length + 1), hjpos, hix, hlt⟩)
  · rintro (⟨i, hi, hix, hlt⟩ | ⟨j, hj, hjx, hlt⟩ | ⟨hαne, hxm⟩)
    · refine ⟨i, by rw [hlen]; omega, ?_, ?_⟩
      · simpa [happ, List.getElem_append_left hi] using hix
      · simpa [happ, List.getElem_append_left (by omega : i < α.length),
          List.getElem_append_left hi] using hlt
    · have hi1 : (α ++ [m] ++ β)[α.length + 1 + j]'(by rw [hlen]; omega) = β[j] := by
        simp [happ, List.getElem_append_right (by omega : α.length ≤ α.length + 1 + j),
          show α.length + 1 + j - α.length = j + 1 by omega]
      have hi2 : (α ++ [m] ++ β)[α.length + 1 + j + 1]'(by rw [hlen]; omega) = β[j + 1] := by
        simp [happ, List.getElem_append_right (by omega : α.length ≤ α.length + 1 + j + 1),
          show α.length + 1 + j + 1 - α.length = (j + 1) + 1 by omega]
      refine ⟨α.length + 1 + j, by rw [hlen]; omega, ?_, ?_⟩
      · rwa [hi2]
      · rwa [hi1, hi2]
    · subst x
      have hαpos : 0 < α.length := List.length_pos_of_ne_nil hαne
      have hi1 : (α ++ [m] ++ β)[α.length - 1]'(by rw [hlen]; omega) =
          α[α.length - 1]'(by omega) := by
        simp [List.getElem_append_left (by omega : α.length - 1 < α.length)]
      have hi2 : (α ++ [m] ++ β)[α.length - 1 + 1]'(by rw [hlen]; omega) = m := by
        simp [show α.length - 1 + 1 = α.length by omega]
      refine ⟨α.length - 1, by rw [hlen]; omega, hi2, ?_⟩
      rw [hi1, hi2]; exact ha _ (List.getElem_mem (by omega))

/-- Minimum-split decomposition of `ascbot` on `(α, m, β)`. -/
theorem ascbot_split_min {α β : List ℕ} {m : ℕ}
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    ascbot (α ++ [m] ++ β) =
      ascbot α ∪ ascbot β ∪ (if β = [] then ∅ else {m}) := by
  ext x
  simp only [mem_ascbot_append_singleton_append ha hb, Finset.mem_union]
  by_cases hβ : β = [] <;> simp [hβ, or_assoc]

/-- Minimum-split decomposition of `desbot` on `(α, m, β)`. -/
theorem desbot_split_min {α β : List ℕ} {m : ℕ}
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    desbot (α ++ [m] ++ β) =
      desbot α ∪ desbot β ∪ (if α = [] then ∅ else {m}) := by
  ext x
  simp only [mem_desbot_append_singleton_append ha hb, Finset.mem_union]
  by_cases hα : α = [] <;> simp [hα, or_assoc]

/-- Minimum-split decomposition of `asc` on `(α, m, β)`. -/
theorem asc_split_min {α β : List ℕ} {m : ℕ} (hnodup : (α ++ [m] ++ β).Nodup)
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    asc (α ++ [m] ++ β) = asc α + asc β + if β = [] then 0 else 1 := by
  have hdisj : Disjoint (ascbot α) (ascbot β) := Finset.disjoint_left.mpr fun x hxα hxβ ↦ by
    obtain ⟨i, hi, hix, _⟩ := (mem_ascbot_iff α x).mp hxα
    obtain ⟨j, hj, hjx, _⟩ := (mem_ascbot_iff β x).mp hxβ
    rw [List.append_assoc, List.singleton_append] at hnodup
    exact (List.nodup_append.mp hnodup).2.2 _ (List.getElem_mem _) _
      (List.mem_cons_of_mem m (List.getElem_mem _)) (hix.trans hjx.symm)
  have hmα : m ∉ ascbot α := fun hm ↦ by
    obtain ⟨i, hi, hix, _⟩ := (mem_ascbot_iff α m).mp hm
    have hlt := ha α[i] (List.getElem_mem (by omega))
    rw [hix] at hlt; exact lt_irrefl m hlt
  have hmβ : m ∉ ascbot β := fun hm ↦ by
    obtain ⟨j, hj, hjx, _⟩ := (mem_ascbot_iff β m).mp hm
    have hlt := hb β[j] (List.getElem_mem (by omega))
    rw [hjx] at hlt; exact lt_irrefl m hlt
  rw [asc_def, asc_def, asc_def, ascbot_split_min ha hb]
  by_cases hβ : β = []
  · subst hβ; simp
  · simp only [hβ, ↓reduceIte]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    exact Finset.disjoint_singleton_right.mpr (by simp [hmα, hmβ])

/-- Minimum-split decomposition of `des` on `(α, m, β)`. -/
theorem des_split_min {α β : List ℕ} {m : ℕ} (hnodup : (α ++ [m] ++ β).Nodup)
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    des (α ++ [m] ++ β) = des α + des β + if α = [] then 0 else 1 := by
  have hdisj : Disjoint (desbot α) (desbot β) := Finset.disjoint_left.mpr fun x hxα hxβ ↦ by
    obtain ⟨i, hi, hix, _⟩ := (mem_desbot_iff α x).mp hxα
    obtain ⟨j, hj, hjx, _⟩ := (mem_desbot_iff β x).mp hxβ
    rw [List.append_assoc, List.singleton_append] at hnodup
    exact (List.nodup_append.mp hnodup).2.2 _ (List.getElem_mem _) _
      (List.mem_cons_of_mem m (List.getElem_mem _)) (hix.trans hjx.symm)
  have hmα : m ∉ desbot α := fun hm ↦ by
    obtain ⟨i, hi, hix, _⟩ := (mem_desbot_iff α m).mp hm
    have hlt := ha α[i + 1] (List.getElem_mem (by omega))
    rw [hix] at hlt; exact lt_irrefl m hlt
  have hmβ : m ∉ desbot β := fun hm ↦ by
    obtain ⟨j, hj, hjx, _⟩ := (mem_desbot_iff β m).mp hm
    have hlt := hb β[j + 1] (List.getElem_mem (by omega))
    rw [hjx] at hlt; exact lt_irrefl m hlt
  rw [des_def, des_def, des_def, desbot_split_min ha hb]
  by_cases hα : α = []
  · subst hα; simp
  · simp only [hα, ↓reduceIte]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    exact Finset.disjoint_singleton_right.mpr (by simp [hmα, hmβ])

theorem first?_eq_some_firstLetter {w : List ℕ} (hw : w ≠ []) :
    first? w = some (firstLetter w hw) := first?_eq_some_iff.mpr ⟨hw, rfl⟩
theorem last?_eq_some_lastLetter {w : List ℕ} (hw : w ≠ []) :
    last? w = some (lastLetter w hw) := last?_eq_some_iff.mpr ⟨hw, rfl⟩
theorem first?_append_singleton_append (α : List ℕ) (m : ℕ) (β : List ℕ) :
    first? (α ++ [m] ++ β) = if α = [] then some m else first? α := by
  cases α <;> simp [first?_def]
theorem last?_append_singleton_append (α : List ℕ) (m : ℕ) (β : List ℕ) :
    last? (α ++ [m] ++ β) = if β = [] then some m else last? β := by
  cases β with
  | nil => simp [last?_def]
  | cons b bs =>
    simp [last?_def, List.append_assoc, List.getLast?_eq_some_getLast]
theorem IsPermOf.splitMin_mem_min {S : Finset ℕ} {w : List ℕ} (hS : IsPermOf S w)
    (hw : w ≠ []) : (splitMin w hw).2.1 ∈ S :=
  (hS.mem_iff _).mp (splitMin_min_mem w hw)
theorem IsPermOf.splitMin_left {S : Finset ℕ} {w : List ℕ} (hS : IsPermOf S w)
    (hw : w ≠ []) : IsPermOf (splitMin w hw).1.toFinset (splitMin w hw).1 :=
  ⟨splitMin_nodup_left hw hS.1, rfl⟩
theorem IsPermOf.splitMin_right {S : Finset ℕ} {w : List ℕ} (hS : IsPermOf S w)
    (hw : w ≠ []) : IsPermOf (splitMin w hw).2.2.toFinset (splitMin w hw).2.2 :=
  ⟨splitMin_nodup_right hw hS.1, rfl⟩
theorem IsPermOf.splitMin_disjoint {S : Finset ℕ} {w : List ℕ} (hS : IsPermOf S w)
    (hw : w ≠ []) : Disjoint (splitMin w hw).1.toFinset (splitMin w hw).2.2.toFinset := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  have hnd := hS.1
  rw [← splitMin_append w hw, List.append_assoc, List.singleton_append, List.nodup_append] at hnd
  exact hnd.2.2 x (List.mem_toFinset.mp hx1) x
    (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx2)) rfl
theorem IsPermOf.splitMin_toFinset_union {S : Finset ℕ} {w : List ℕ} (hS : IsPermOf S w)
    (hw : w ≠ []) :
    (splitMin w hw).1.toFinset ∪ (splitMin w hw).2.2.toFinset = S.erase (splitMin w hw).2.1 := by
  ext x; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_erase, ← hS.mem_iff]
  have happ := splitMin_append w hw
  have h1 : x ∈ (splitMin w hw).1 → x ≠ (splitMin w hw).2.1 := fun hx hxm ↦
    lt_irrefl _ (hxm ▸ splitMin_lt_left hw hx)
  have h2 : x ∈ (splitMin w hw).2.2 → x ≠ (splitMin w hw).2.1 := fun hx hxm ↦
    lt_irrefl _ (hxm ▸ splitMin_lt_right hw hS.1 hx)
  constructor
  · rintro (hx | hx)
    · exact ⟨h1 hx, by rw [← happ]; simp [hx]⟩
    · exact ⟨h2 hx, by rw [← happ]; simp [hx]⟩
  · rintro ⟨hne, hxw⟩
    rw [← happ] at hxw; simp only [List.mem_append, List.mem_singleton] at hxw
    rcases hxw with (hx | rfl) | hx
    · exact Or.inl hx
    · exact absurd rfl hne
    · exact Or.inr hx

end GuardedStatistics

/-! ### 3. Alternating permutations and Entringer numbers -/

section AlternatingAndEntringer

/-- A word `w : List ℕ` is (up-down) alternating when `w[0] < w[1] > w[2] < w[3] > ⋯`. -/
def IsAltWord (w : List ℕ) : Prop :=
  ∀ j : ℕ, (hj : j + 1 < w.length) → if Even j then w[j] < w[j + 1] else w[j + 1] < w[j]
theorem isAltWord_def (w : List ℕ) :
    IsAltWord w ↔ ∀ j : ℕ, (hj : j + 1 < w.length) →
      if Even j then w[j] < w[j + 1] else w[j + 1] < w[j] := Iff.rfl

/-- Computable decidability of `IsAltWord`. -/
instance instDecidablePredIsAltWord : DecidablePred IsAltWord := fun w ↦
  decidable_of_iff
    (∀ j : Fin (w.length - 1),
      if Even j.val then w[j.val] < w[j.val + 1] else w[j.val + 1] < w[j.val])
    ⟨fun h j hj ↦ h ⟨j, by omega⟩, fun h j ↦ h j.val (by omega)⟩

@[simp] theorem isAltWord_nil : IsAltWord [] := fun _ hj ↦ by simp at hj
@[simp] theorem isAltWord_singleton (a : ℕ) : IsAltWord [a] := fun _ hj ↦ by simp at hj

/-- On 1-based permutations of `{1, ..., n}`, `IsAltWord w.1` agrees with `Equiv.Perm.IsUpDown`. -/
theorem isAltWord_iff_isUpDown (n : ℕ) (w : PermOf (posRange n)) :
    IsAltWord w.1 ↔ (oneBasedWordEquivPerm n w).IsUpDown := by
  have hlen : w.1.length = n := by rw [w.2.length_eq, card_posRange]
  rw [isAltWord_def, Equiv.Perm.isUpDown_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have hw := h j (by omega); by_cases hev : Even j <;> simp only [hev, ↓reduceIte] at hw ⊢
    · exact (oneBasedWordEquivPerm_apply_lt_iff n w ⟨j, by omega⟩ ⟨j + 1, hj⟩).mpr hw
    · exact (oneBasedWordEquivPerm_apply_lt_iff n w ⟨j + 1, hj⟩ ⟨j, by omega⟩).mpr hw
  · have hp := h j (by omega); by_cases hev : Even j <;> simp only [hev, ↓reduceIte] at hp ⊢
    · exact (oneBasedWordEquivPerm_apply_lt_iff n w ⟨j, by omega⟩ ⟨j + 1, by omega⟩).mp hp
    · exact (oneBasedWordEquivPerm_apply_lt_iff n w ⟨j + 1, by omega⟩ ⟨j, by omega⟩).mp hp

/-- The finset of 1-based alternating (up-down) permutations of `{1, ..., n}`. -/
def altPerms (n : ℕ) : Finset (List ℕ) := (permFinsetN n).filter IsAltWord
theorem altPerms_def (n : ℕ) : altPerms n = (permFinsetN n).filter IsAltWord := rfl
@[simp, grind =] theorem mem_altPerms_iff {n : ℕ} {w : List ℕ} :
    w ∈ altPerms n ↔ IsPermOf (posRange n) w ∧ IsAltWord w := by simp [altPerms_def]

/-- Explicit bijection between `altPerms n` and `Equiv.Perm.upDownPerms n`. -/
def altPermsEquivUpDownPerms (n : ℕ) :
    { w : List ℕ // w ∈ altPerms n } ≃
      { σ : Equiv.Perm (Fin n) // σ ∈ Equiv.Perm.upDownPerms n } where
  toFun := fun x ↦ let h := mem_altPerms_iff.mp x.2; ⟨oneBasedWordEquivPerm n ⟨x.1, h.1⟩,
    Equiv.Perm.mem_upDownPerms_iff.mpr ((isAltWord_iff_isUpDown n ⟨x.1, h.1⟩).mp h.2)⟩
  invFun := fun y ↦ ⟨((oneBasedWordEquivPerm n).symm y.1).1,
    mem_altPerms_iff.mpr ⟨((oneBasedWordEquivPerm n).symm y.1).2, by
      have h := isAltWord_iff_isUpDown n ((oneBasedWordEquivPerm n).symm y.1)
      rw [Equiv.apply_symm_apply] at h; exact h.mpr (Equiv.Perm.mem_upDownPerms_iff.mp y.2)⟩⟩
  left_inv := fun x ↦ Subtype.ext <| by
    simpa only [Subtype.coe_eta] using
      congrArg Subtype.val ((oneBasedWordEquivPerm n).symm_apply_apply ⟨x.1, _⟩)
  right_inv := fun y ↦ Subtype.ext <| by
    dsimp only; exact (oneBasedWordEquivPerm n).apply_symm_apply y.1
@[simp] theorem altPermsEquivUpDownPerms_apply_coe (n : ℕ) (w : { w : List ℕ // w ∈ altPerms n }) :
    (altPermsEquivUpDownPerms n w).1 =
      oneBasedWordEquivPerm n ⟨w.1, (mem_altPerms_iff.mp w.2).1⟩ := rfl
@[simp] theorem altPermsEquivUpDownPerms_symm_apply_coe (n : ℕ)
    (σ : { σ : Equiv.Perm (Fin n) // σ ∈ Equiv.Perm.upDownPerms n }) :
    ((altPermsEquivUpDownPerms n).symm σ).1 = ((oneBasedWordEquivPerm n).symm σ.1).1 := rfl
/-- The cardinality of `altPerms n` equals `Nat.eulerZigzag n`. -/
theorem card_altPerms (n : ℕ) : (altPerms n).card = Nat.eulerZigzag n := by
  rw [← Fintype.card_coe, Fintype.card_congr (altPermsEquivUpDownPerms n), Fintype.card_coe,
    Nat.eulerZigzag_def]
/-- Computable decidability for matching the 1-based first value of `σ : Equiv.Perm (Fin n)`
against `k : ℤ`. -/
instance instDecidableFirstValEq (n : ℕ) (k : ℤ) :
    DecidablePred (fun σ : Equiv.Perm (Fin n) ↦ ∃ h : 0 < n, (σ ⟨0, h⟩ : ℤ) + 1 = k) :=
  fun σ ↦ if h : 0 < n then
    decidable_of_iff ((σ ⟨0, h⟩ : ℤ) + 1 = k) ⟨fun heq ↦ ⟨h, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩
  else isFalse fun ⟨h', _⟩ ↦ h h'
/-- The Entringer number `E_{n,k}`, counting up-down permutations of `{1, ..., n}` with first
entry `k`. -/
def entringer (n : ℕ) (k : ℤ) : ℕ :=
  (Equiv.Perm.upDownPerms n |>.filter fun σ ↦ ∃ h : 0 < n, (σ ⟨0, h⟩ : ℤ) + 1 = k).card
theorem entringer_def (n : ℕ) (k : ℤ) : entringer n k =
    (Equiv.Perm.upDownPerms n |>.filter fun σ ↦ ∃ h : 0 < n, (σ ⟨0, h⟩ : ℤ) + 1 = k).card := rfl
/-- Computable decidability for matching `firstLetter w hw` against `k : ℤ`. -/
instance instDecidableFirstLetterIntEq (k : ℤ) :
    DecidablePred (fun w : List ℕ ↦ ∃ hw : w ≠ [], (firstLetter w hw : ℤ) = k) :=
  fun w ↦ match w with
    | [] => isFalse fun ⟨hw, _⟩ ↦ hw rfl
    | a :: t => decidable_of_iff ((a : ℤ) = k)
      ⟨fun heq ↦ ⟨List.cons_ne_nil a t, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩
/-- Word-level characterization of `entringer n k` via `altPerms n`. -/
theorem entringer_eq_card_altPerms (n : ℕ) (k : ℤ) :
    entringer n k =
      ((altPerms n).filter fun w ↦ ∃ hw : w ≠ [], (firstLetter w hw : ℤ) = k).card := by
  rw [entringer_def]
  refine Finset.card_bij (fun σ _ ↦ ((oneBasedWordEquivPerm n).symm σ).1) ?_
    (fun _ _ _ _ h ↦ (oneBasedWordEquivPerm n).symm.injective (Subtype.ext h)) ?_
  · intro σ hσ; obtain ⟨hup, hn, h0⟩ := Finset.mem_filter.mp hσ
    have his := (isAltWord_iff_isUpDown n ((oneBasedWordEquivPerm n).symm σ)).mpr
      (by simpa using Equiv.Perm.mem_upDownPerms_iff.mp hup)
    refine Finset.mem_filter.mpr ⟨mem_altPerms_iff.mpr ⟨((oneBasedWordEquivPerm n).symm σ).2, his⟩,
      ((oneBasedWordEquivPerm n).symm σ).2.ne_nil_of_nonempty
        ⟨1, mem_posRange_iff.mpr ⟨le_rfl, hn⟩⟩, ?_⟩
    rw [firstLetter_eq_getElem_zero, getElem_oneBasedWordEquivPerm_symm n σ ⟨0, hn⟩]
    exact_mod_cast h0
  · intro w hw; obtain ⟨halt, hw_ne, hfirst⟩ := Finset.mem_filter.mp hw
    have hw_perm := (mem_altPerms_iff.mp halt).1
    have hn : 0 < n := by
      have hl := hw_perm.length_eq; rw [card_posRange] at hl
      exact hl ▸ List.length_pos_of_ne_nil hw_ne
    refine ⟨oneBasedWordEquivPerm n ⟨w, hw_perm⟩, Finset.mem_filter.mpr
      ⟨Equiv.Perm.mem_upDownPerms_iff.mpr ((isAltWord_iff_isUpDown n ⟨w, hw_perm⟩).mp
        (mem_altPerms_iff.mp halt).2), hn, ?_⟩,
      congrArg Subtype.val ((oneBasedWordEquivPerm n).symm_apply_apply ⟨w, hw_perm⟩)⟩
    have h0 := oneBasedWordEquivPerm_apply_val_add_one n ⟨w, hw_perm⟩ ⟨0, hn⟩
    rw [← firstLetter_eq_getElem_zero w hw_ne] at h0; rw [← hfirst]; exact_mod_cast h0
theorem entringer_nonpos {n : ℕ} {k : ℤ} (hk : k ≤ 0) : entringer n k = 0 := by
  rw [entringer_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro σ _ ⟨h, heq⟩; omega
theorem entringer_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : entringer n k = 0 := by
  rw [entringer_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro σ _ ⟨h, heq⟩; have hlt := (σ ⟨0, h⟩).isLt; omega
@[simp, grind =] theorem entringer_zero (k : ℤ) : entringer 0 k = 0 := by
  rw [entringer_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro σ _ ⟨h, _⟩; exact absurd h (Nat.lt_irrefl 0)
/-- Summing `entringer n k` over `1 ≤ k ≤ n` yields `Nat.eulerZigzag n` whenever `0 < n`. -/
theorem sum_entringer_eq_eulerZigzag {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc (1 : ℤ) n, entringer n k = Nat.eulerZigzag n := by
  rw [Nat.eulerZigzag_def]; symm
  refine (Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦
    (σ ⟨0, hn⟩ : ℤ) + 1) (t := Finset.Icc (1 : ℤ) n) fun σ _ ↦ ?_).trans ?_
  · rw [Finset.mem_coe, Finset.mem_Icc]; dsimp only; have hlt := (σ ⟨0, hn⟩).isLt; omega
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [entringer_def]; congr 1; ext σ
    simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨hn, h⟩, fun ⟨_, h⟩ ↦ h⟩

end AlternatingAndEntringer

/-! ### 4. Jacobi permutations -/

section JacobiPerms

/-- Maximal contiguous block immediately to the right of `x` in `w` of letters strictly larger
than `x` (`[]` if `x ∉ w`). -/
def rightLargerBlock (w : List ℕ) (x : ℕ) : List ℕ :=
  if x ∈ w then (w.drop (w.idxOf x + 1)).takeWhile (fun y ↦ decide (x < y)) else []
theorem rightLargerBlock_def (w : List ℕ) (x : ℕ) :
    rightLargerBlock w x =
      if x ∈ w then (w.drop (w.idxOf x + 1)).takeWhile (fun y ↦ decide (x < y)) else [] := rfl
theorem rightLargerBlock_of_notMem {w : List ℕ} {x : ℕ} (hx : x ∉ w) :
    rightLargerBlock w x = [] := by simp [rightLargerBlock_def, hx]
theorem rightLargerBlock_of_mem {w : List ℕ} {x : ℕ} (hx : x ∈ w) :
    rightLargerBlock w x = (w.drop (w.idxOf x + 1)).takeWhile (fun y ↦ decide (x < y)) := by
  simp [rightLargerBlock_def, hx]

private lemma takeWhile_append_cons_of_neg (p : ℕ → Bool) (l₁ l₂ : List ℕ) {m : ℕ} (hm : ¬ p m) :
    (l₁ ++ m :: l₂).takeWhile p = l₁.takeWhile p := by
  match l₁ with | [] => simp [hm] | a :: as => by_cases hpa : p a <;>
    simp [hpa, takeWhile_append_cons_of_neg p as l₂ hm]
private lemma rightLargerBlock_split_min {α β : List ℕ} {m : ℕ}
    (hm_not_α : m ∉ α) (hb : ∀ b ∈ β, m < b) : rightLargerBlock (α ++ [m] ++ β) m = β := by
  rw [rightLargerBlock_of_mem (by simp), List.append_assoc, List.singleton_append,
    List.idxOf_append_of_notMem hm_not_α, List.idxOf_cons_self, Nat.add_zero, List.drop_append,
    List.drop_of_length_le (by omega), show α.length + 1 - α.length = 1 by omega]
  change List.takeWhile (fun y ↦ decide (m < y)) ([] ++ β) = β
  rw [List.nil_append, List.takeWhile_eq_self_iff]; exact fun y hy ↦ decide_eq_true (hb y hy)
private lemma rightLargerBlock_split_left {α β : List ℕ} {m x : ℕ} (hx : x ∈ α) (hmx : m < x) :
    rightLargerBlock (α ++ [m] ++ β) x = rightLargerBlock α x := by
  rw [rightLargerBlock_of_mem (by simp [hx]), rightLargerBlock_of_mem hx, List.append_assoc,
    List.singleton_append, List.idxOf_append_of_mem hx, List.drop_append]
  have hlt : α.idxOf x + 1 ≤ α.length := List.idxOf_lt_length_iff.mpr hx
  rw [show α.idxOf x + 1 - α.length = 0 by omega, List.drop_zero]
  exact takeWhile_append_cons_of_neg (fun y ↦ decide (x < y)) _ _ (by simp; omega)
private lemma rightLargerBlock_split_right {α β : List ℕ} {m x : ℕ}
    (hx_not_α : x ∉ α) (hx : x ∈ β) (hxm : x ≠ m) :
    rightLargerBlock (α ++ [m] ++ β) x = rightLargerBlock β x := by
  rw [rightLargerBlock_of_mem (by simp [hx]), rightLargerBlock_of_mem hx, List.append_assoc,
    List.singleton_append, List.idxOf_append_of_notMem hx_not_α, List.idxOf_cons_ne _ hxm.symm,
    List.drop_append, List.drop_of_length_le (by omega),
    show α.length + (β.idxOf x + 1) + 1 - α.length = (β.idxOf x + 1) + 1 by omega]; rfl
/-- Direct characterization of Jacobi words: duplicate-free with even-length right larger blocks. -/
def IsJacobiDirect (w : List ℕ) : Prop :=
  w.Nodup ∧ ∀ x ∈ w, Even (rightLargerBlock w x).length
theorem isJacobiDirect_def (w : List ℕ) :
    IsJacobiDirect w ↔ w.Nodup ∧ ∀ x ∈ w, Even (rightLargerBlock w x).length := Iff.rfl
/-- Computable decidability of `IsJacobiDirect`. -/
instance instDecidablePredIsJacobiDirect : DecidablePred IsJacobiDirect := fun w ↦
  inferInstanceAs (Decidable (w.Nodup ∧ ∀ x ∈ w, Even (rightLargerBlock w x).length))
@[simp] theorem isJacobiDirect_nil : IsJacobiDirect [] := ⟨List.nodup_nil, by simp⟩
/-- Recursive characterization of Jacobi words via minimum splitting `splitMin`. -/
def IsJacobiRec (w : List ℕ) : Prop :=
  if hw : w = [] then True
  else w.Nodup ∧ let p := splitMin w hw; IsJacobiRec p.1 ∧ IsJacobiRec p.2.2 ∧ Even p.2.2.length
termination_by w.length
decreasing_by · exact splitMin_length_left_lt w hw
              · exact splitMin_length_right_lt w hw
@[simp] theorem isJacobiRec_nil : IsJacobiRec [] := by rw [IsJacobiRec]; simp
theorem isJacobiRec_ne_nil_iff {w : List ℕ} (hw : w ≠ []) :
    IsJacobiRec w ↔ w.Nodup ∧
      let p := splitMin w hw; IsJacobiRec p.1 ∧ IsJacobiRec p.2.2 ∧ Even p.2.2.length := by
  conv_lhs => rw [IsJacobiRec]; simp [hw]
theorem isJacobiRec_iff (w : List ℕ) :
    IsJacobiRec w ↔ w = [] ∨ ∃ hw : w ≠ [], w.Nodup ∧
      let (α, _, β) := splitMin w hw; IsJacobiRec α ∧ IsJacobiRec β ∧ Even β.length := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [isJacobiRec_ne_nil_iff hw]
    exact ⟨fun h ↦ Or.inr ⟨hw, h⟩, fun h ↦ h.elim (fun h0 ↦ absurd h0 hw) (fun ⟨_, h1⟩ ↦ h1)⟩
@[simp] theorem isJacobiRec_singleton (a : ℕ) : IsJacobiRec [a] := by
  rw [isJacobiRec_ne_nil_iff (List.cons_ne_nil a [])]; simp

/-- Equivalence between `IsJacobiDirect` and `IsJacobiRec`. -/
theorem isJacobiDirect_iff_isJacobiRec (w : List ℕ) :
    IsJacobiDirect w ↔ IsJacobiRec w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    subst hn; by_cases hw : w = []
    · subst hw; simp
    · rw [isJacobiDirect_def, isJacobiRec_ne_nil_iff hw]
      by_cases hnd : w.Nodup
      · let p := splitMin w hw; let α := p.1; let m := p.2.1; let β := p.2.2
        have happ : w = α ++ [m] ++ β := (splitMin_append w hw).symm
        have hmα : m ∉ α := fun hm ↦ lt_irrefl m (splitMin_lt_left hw hm)
        have hmβ : m ∉ β := fun hm ↦ lt_irrefl m (splitMin_lt_right hw hnd hm)
        have hdisj : ∀ x ∈ β, x ∉ α := fun x hx hxa ↦ by
          have h2 := hnd; rw [happ, List.append_assoc, List.singleton_append] at h2
          exact (List.nodup_append.mp h2).2.2 x hxa x (List.mem_cons_of_mem m hx) rfl
        have hα : ∀ a ∈ α, m < a := fun a ha ↦ splitMin_lt_left hw ha
        have hβ : ∀ b ∈ β, m < b := fun b hb ↦ splitMin_lt_right hw hnd hb
        have hev : (∀ x ∈ w, Even (rightLargerBlock w x).length) ↔
            (∀ x ∈ α, Even (rightLargerBlock α x).length) ∧
              (∀ x ∈ β, Even (rightLargerBlock β x).length) ∧ Even β.length := by
          refine ⟨fun hall ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩, fun ⟨h1, h2, h3⟩ x hx ↦ ?_⟩
          · have r := rightLargerBlock_split_left (β := β) hx (hα x hx)
            rw [← happ] at r; simpa only [r] using hall x (by rw [happ]; simp [hx])
          · have hxm : x ≠ m := fun e ↦ hmβ (e ▸ hx)
            have r := rightLargerBlock_split_right (hdisj x hx) hx hxm
            rw [← happ] at r; simpa only [r] using hall x (by rw [happ]; simp [hx])
          · have r := rightLargerBlock_split_min hmα hβ
            rw [← happ] at r; simpa only [r] using hall m (splitMin_min_mem w hw)
          · rw [happ] at hx; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (hxα | rfl) | hxβ
            · rw [happ, rightLargerBlock_split_left hxα (hα x hxα)]; exact h1 x hxα
            · rw [happ, rightLargerBlock_split_min hmα hβ]; exact h3
            · have hxm : x ≠ m := fun e ↦ hmβ (e ▸ hxβ)
              rw [happ, rightLargerBlock_split_right (hdisj x hxβ) hxβ hxm]; exact h2 x hxβ
        dsimp only; change (w.Nodup ∧ _) ↔ (w.Nodup ∧ IsJacobiRec α ∧ IsJacobiRec β ∧
          Even β.length)
        rw [← ih α.length (splitMin_length_left_lt w hw) α rfl,
          ← ih β.length (splitMin_length_right_lt w hw) β rfl, isJacobiDirect_def,
          isJacobiDirect_def]
        exact ⟨fun ⟨_, hall⟩ ↦ let ⟨h1, h2, h3⟩ := hev.mp hall;
            ⟨hnd, ⟨splitMin_nodup_left hw hnd, h1⟩, ⟨splitMin_nodup_right hw hnd, h2⟩, h3⟩,
          fun ⟨_, ⟨_, h1⟩, ⟨_, h2⟩, h3⟩ ↦ ⟨hnd, hev.mpr ⟨h1, h2, h3⟩⟩⟩
      · simp [hnd]
/-- Predicate characterizing Jacobi permutations on `List ℕ`. -/
def IsJacobiPerm (w : List ℕ) : Prop := IsJacobiRec w
theorem isJacobiPerm_def (w : List ℕ) : IsJacobiPerm w ↔ IsJacobiRec w := Iff.rfl
@[simp] theorem isJacobiPerm_nil : IsJacobiPerm [] := isJacobiRec_nil
@[simp] theorem isJacobiPerm_singleton (a : ℕ) : IsJacobiPerm [a] := isJacobiRec_singleton a
theorem isJacobiPerm_ne_nil_iff {w : List ℕ} (hw : w ≠ []) :
    IsJacobiPerm w ↔ w.Nodup ∧
      let p := splitMin w hw; IsJacobiPerm p.1 ∧ IsJacobiPerm p.2.2 ∧ Even p.2.2.length :=
  isJacobiRec_ne_nil_iff hw
theorem isJacobiPerm_iff (w : List ℕ) :
    IsJacobiPerm w ↔ w = [] ∨ ∃ hw : w ≠ [], w.Nodup ∧
      let (α, _, β) := splitMin w hw; IsJacobiPerm α ∧ IsJacobiPerm β ∧ Even β.length :=
  isJacobiRec_iff w
theorem isJacobiPerm_split_iff {w α β : List ℕ} {m : ℕ} (hw : w ≠ []) (hnodup : w.Nodup)
    (happ : w = α ++ [m] ++ β) (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    IsJacobiPerm w ↔ IsJacobiPerm α ∧ IsJacobiPerm β ∧ Even β.length := by
  rw [isJacobiPerm_ne_nil_iff hw, (splitMin_eq_iff hw hnodup).mpr ⟨happ, ha, hb⟩]
  simp [hnodup]
/-- Computable decidability of `IsJacobiPerm` via `IsJacobiDirect`. -/
instance instDecidablePredIsJacobiPerm : DecidablePred IsJacobiPerm := fun w ↦
  decidable_of_iff (IsJacobiDirect w) (isJacobiDirect_iff_isJacobiRec w)
/-- The finset of Jacobi permutations of `S : Finset ℕ`. -/
def jacobiPerms (S : Finset ℕ) : Finset (List ℕ) := (permFinset S).filter IsJacobiPerm
theorem jacobiPerms_def (S : Finset ℕ) : jacobiPerms S = (permFinset S).filter IsJacobiPerm := rfl
@[simp, grind =] theorem mem_jacobiPerms_iff {S : Finset ℕ} {w : List ℕ} :
    w ∈ jacobiPerms S ↔ IsPermOf S w ∧ IsJacobiPerm w := by simp [jacobiPerms_def]
/-- The finset of Jacobi permutations of `{1, ..., n}`. -/
def jacobiPermsN (n : ℕ) : Finset (List ℕ) := jacobiPerms (posRange n)
theorem jacobiPermsN_def (n : ℕ) : jacobiPermsN n = jacobiPerms (posRange n) := rfl
@[simp, grind =] theorem mem_jacobiPermsN_iff {n : ℕ} {w : List ℕ} :
    w ∈ jacobiPermsN n ↔ IsPermOf (posRange n) w ∧ IsJacobiPerm w := by simp [jacobiPermsN_def]
end JacobiPerms

/-! ### 5. André I, André II, and Simsun permutations -/
section AndreAndSimsun
/-- Parametric recursive predicate for André-type words: length `≤ 1`, or minimum split
`(α, m, β)` has `β ≠ []`, both `α` and `β` satisfying the predicate, and
`∀ a ∈ α, ∃ b ∈ β, rel a b`. -/
def IsAndreWith (rel : ℕ → ℕ → Prop) (w : List ℕ) : Prop :=
  if h : w.length ≤ 1 then True
  else
    have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    let p := splitMin w hw
    IsAndreWith rel p.1 ∧ IsAndreWith rel p.2.2 ∧ p.2.2 ≠ [] ∧ ∀ a ∈ p.1, ∃ b ∈ p.2.2, rel a b
termination_by w.length
decreasing_by · exact splitMin_length_left_lt w hw
              · exact splitMin_length_right_lt w hw
theorem isAndreWith_of_length_le_one (rel : ℕ → ℕ → Prop) {w : List ℕ} (h : w.length ≤ 1) :
    IsAndreWith rel w := by rw [IsAndreWith]; simp [h]
theorem isAndreWith_iff_of_two_le (rel : ℕ → ℕ → Prop) {w : List ℕ} (h : 2 ≤ w.length) :
    IsAndreWith rel w ↔ have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      let p := splitMin w hw; IsAndreWith rel p.1 ∧ IsAndreWith rel p.2.2 ∧ p.2.2 ≠ [] ∧
        ∀ a ∈ p.1, ∃ b ∈ p.2.2, rel a b := by
  conv_lhs => rw [IsAndreWith]
  split_ifs with h1
  · omega
  · rfl
theorem isAndreWith_iff (rel : ℕ → ℕ → Prop) (w : List ℕ) :
    IsAndreWith rel w ↔ w.length ≤ 1 ∨ ∃ hw : w ≠ [], let p := splitMin w hw
      IsAndreWith rel p.1 ∧ IsAndreWith rel p.2.2 ∧ p.2.2 ≠ [] ∧
        ∀ a ∈ p.1, ∃ b ∈ p.2.2, rel a b := by
  by_cases h : w.length ≤ 1
  · simp [isAndreWith_of_length_le_one _ h, h]
  · rw [isAndreWith_iff_of_two_le _ (by omega)]
    exact ⟨fun hr ↦ Or.inr ⟨List.ne_nil_of_length_pos (by omega), hr⟩,
      fun hd ↦ hd.elim (fun h1 ↦ absurd h1 h) (fun ⟨_, hr⟩ ↦ hr)⟩
theorem isAndreWith_split_iff (rel : ℕ → ℕ → Prop) {w α β : List ℕ} {m : ℕ}
    (hw2 : 2 ≤ w.length) (hnodup : w.Nodup) (happ : w = α ++ [m] ++ β)
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    IsAndreWith rel w ↔
      IsAndreWith rel α ∧ IsAndreWith rel β ∧ β ≠ [] ∧ ∀ a ∈ α, ∃ b ∈ β, rel a b := by
  have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [isAndreWith_iff_of_two_le _ hw2]; dsimp only
  rw [(splitMin_eq_iff hw hnodup).mpr ⟨happ, ha, hb⟩]

/-- Computable fuel-bounded decision procedure for `IsAndreWith`. -/
def andreBoolWith (cmp : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, w => decide (w.length ≤ 1)
  | fuel + 1, w =>
    if h : w.length ≤ 1 then true
    else let p := splitMin w (List.ne_nil_of_length_pos (by omega))
      andreBoolWith cmp fuel p.1 && andreBoolWith cmp fuel p.2.2 && !p.2.2.isEmpty &&
        p.1.all (fun a ↦ p.2.2.any (fun b ↦ cmp a b))

theorem andreBoolWith_eq_true_iff (rel : ℕ → ℕ → Prop) (cmp : ℕ → ℕ → Bool)
    (hcmp : ∀ a b, cmp a b = true ↔ rel a b) (fuel : ℕ) :
    ∀ w : List ℕ, w.length ≤ fuel → (andreBoolWith cmp fuel w = true ↔ IsAndreWith rel w) := by
  induction fuel with
  | zero => intro w hw; have h0 : w.length ≤ 1 := by omega
            simp [andreBoolWith, h0, isAndreWith_of_length_le_one rel h0]
  | succ k ih =>
    intro w hw; rw [andreBoolWith]; split_ifs with h1
    · simp [isAndreWith_of_length_le_one rel h1]
    · have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl1 : (splitMin w hne).1.length ≤ k := by have := splitMin_length_left_lt w hne; omega
      have hl2 : (splitMin w hne).2.2.length ≤ k := by
        have := splitMin_length_right_lt w hne; omega
      rw [isAndreWith_iff_of_two_le rel (by omega)]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
        List.any_eq_true, hcmp, ih _ hl1, ih _ hl2, and_assoc]

/-- Predicate characterizing André I words (`max(αβ) = max(β)` at each minimum split). -/
def IsAndreIPerm (w : List ℕ) : Prop := IsAndreWith (· < ·) w
theorem isAndreIPerm_def (w : List ℕ) : IsAndreIPerm w ↔ IsAndreWith (· < ·) w := Iff.rfl
@[simp] theorem isAndreIPerm_nil : IsAndreIPerm [] := isAndreWith_of_length_le_one _ (by simp)
@[simp] theorem isAndreIPerm_singleton (a : ℕ) : IsAndreIPerm [a] :=
  isAndreWith_of_length_le_one _ (by simp)
theorem isAndreIPerm_iff (w : List ℕ) :
    IsAndreIPerm w ↔ w.length ≤ 1 ∨ ∃ hw : w ≠ [], let p := splitMin w hw
      IsAndreIPerm p.1 ∧ IsAndreIPerm p.2.2 ∧ p.2.2 ≠ [] ∧ ∀ a ∈ p.1, ∃ b ∈ p.2.2, a < b :=
  isAndreWith_iff (· < ·) w
theorem isAndreIPerm_split_iff {w α β : List ℕ} {m : ℕ} (hw2 : 2 ≤ w.length) (hnodup : w.Nodup)
    (happ : w = α ++ [m] ++ β) (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    IsAndreIPerm w ↔ IsAndreIPerm α ∧ IsAndreIPerm β ∧ β ≠ [] ∧ ∀ a ∈ α, ∃ b ∈ β, a < b :=
  isAndreWith_split_iff (· < ·) hw2 hnodup happ ha hb
/-- Computable decidability of `IsAndreIPerm`. -/
instance instDecidablePredIsAndreIPerm : DecidablePred IsAndreIPerm := fun w ↦
  decidable_of_iff (andreBoolWith (fun a b ↦ decide (a < b)) w.length w = true)
    (andreBoolWith_eq_true_iff (· < ·) (fun a b ↦ decide (a < b))
      (fun _ _ ↦ decide_eq_true_iff) w.length w le_rfl)
/-- The finset of André I permutations of `S : Finset ℕ`. -/
def andreIPerms (S : Finset ℕ) : Finset (List ℕ) := (permFinset S).filter IsAndreIPerm
theorem andreIPerms_def (S : Finset ℕ) :
    andreIPerms S = (permFinset S).filter IsAndreIPerm := rfl
@[simp, grind =] theorem mem_andreIPerms_iff {S : Finset ℕ} {w : List ℕ} :
    w ∈ andreIPerms S ↔ IsPermOf S w ∧ IsAndreIPerm w := by simp [andreIPerms_def]
/-- The finset of André I permutations of `{1, ..., n}`. -/
def andreIPermsN (n : ℕ) : Finset (List ℕ) := andreIPerms (posRange n)
theorem andreIPermsN_def (n : ℕ) : andreIPermsN n = andreIPerms (posRange n) := rfl
@[simp, grind =] theorem mem_andreIPermsN_iff {n : ℕ} {w : List ℕ} :
    w ∈ andreIPermsN n ↔ IsPermOf (posRange n) w ∧ IsAndreIPerm w := by simp [andreIPermsN_def]
/-- Predicate characterizing André II words (`min(αβ) = min(β)` at each minimum split). -/
def IsAndreIIPerm (w : List ℕ) : Prop := IsAndreWith (fun a b ↦ b < a) w
theorem isAndreIIPerm_def (w : List ℕ) :
    IsAndreIIPerm w ↔ IsAndreWith (fun a b ↦ b < a) w := Iff.rfl
@[simp] theorem isAndreIIPerm_nil : IsAndreIIPerm [] := isAndreWith_of_length_le_one _ (by simp)
@[simp] theorem isAndreIIPerm_singleton (a : ℕ) : IsAndreIIPerm [a] :=
  isAndreWith_of_length_le_one _ (by simp)
theorem isAndreIIPerm_iff (w : List ℕ) :
    IsAndreIIPerm w ↔ w.length ≤ 1 ∨ ∃ hw : w ≠ [], let p := splitMin w hw
      IsAndreIIPerm p.1 ∧ IsAndreIIPerm p.2.2 ∧ p.2.2 ≠ [] ∧ ∀ a ∈ p.1, ∃ b ∈ p.2.2, b < a :=
  isAndreWith_iff (fun a b ↦ b < a) w
theorem isAndreIIPerm_split_iff {w α β : List ℕ} {m : ℕ} (hw2 : 2 ≤ w.length) (hnodup : w.Nodup)
    (happ : w = α ++ [m] ++ β) (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    IsAndreIIPerm w ↔ IsAndreIIPerm α ∧ IsAndreIIPerm β ∧ β ≠ [] ∧ ∀ a ∈ α, ∃ b ∈ β, b < a :=
  isAndreWith_split_iff (fun a b ↦ b < a) hw2 hnodup happ ha hb
/-- Computable decidability of `IsAndreIIPerm`. -/
instance instDecidablePredIsAndreIIPerm : DecidablePred IsAndreIIPerm := fun w ↦
  decidable_of_iff (andreBoolWith (fun a b ↦ decide (b < a)) w.length w = true)
    (andreBoolWith_eq_true_iff (fun a b ↦ b < a) (fun a b ↦ decide (b < a))
      (fun _ _ ↦ decide_eq_true_iff) w.length w le_rfl)
/-- The finset of André II permutations of `S : Finset ℕ`. -/
def andreIIPerms (S : Finset ℕ) : Finset (List ℕ) := (permFinset S).filter IsAndreIIPerm
theorem andreIIPerms_def (S : Finset ℕ) :
    andreIIPerms S = (permFinset S).filter IsAndreIIPerm := rfl
@[simp, grind =] theorem mem_andreIIPerms_iff {S : Finset ℕ} {w : List ℕ} :
    w ∈ andreIIPerms S ↔ IsPermOf S w ∧ IsAndreIIPerm w := by simp [andreIIPerms_def]
/-- The finset of André II permutations of `{1, ..., n}`. -/
def andreIIPermsN (n : ℕ) : Finset (List ℕ) := andreIIPerms (posRange n)
theorem andreIIPermsN_def (n : ℕ) : andreIIPermsN n = andreIIPerms (posRange n) := rfl
@[simp, grind =] theorem mem_andreIIPermsN_iff {n : ℕ} {w : List ℕ} :
    w ∈ andreIIPermsN n ↔ IsPermOf (posRange n) w ∧ IsAndreIIPerm w := by simp [andreIIPermsN_def]
/-- Predicate holding when `w : List ℕ` has no double descents `w[i] > w[i + 1] > w[i + 2]`. -/
def hasNoDoubleDescent : List ℕ → Prop
  | [] | [_] | [_, _] => True
  | a :: b :: c :: rest => ¬ (b < a ∧ c < b) ∧ hasNoDoubleDescent (b :: c :: rest)
@[simp] theorem hasNoDoubleDescent_nil : hasNoDoubleDescent [] := trivial
@[simp] theorem hasNoDoubleDescent_singleton (a : ℕ) : hasNoDoubleDescent [a] := trivial
@[simp] theorem hasNoDoubleDescent_pair (a b : ℕ) : hasNoDoubleDescent [a, b] := trivial
/-- Index-wise characterization of `hasNoDoubleDescent`. -/
theorem hasNoDoubleDescent_iff_forall (w : List ℕ) :
    hasNoDoubleDescent w ↔
      ∀ i : ℕ, (hi : i + 2 < w.length) → ¬ (w[i + 1] < w[i] ∧ w[i + 2] < w[i + 1]) := by
  match w with
  | [] | [_] | [_, _] => simp
  | a :: b :: c :: rest =>
    dsimp only [hasNoDoubleDescent]; rw [hasNoDoubleDescent_iff_forall (b :: c :: rest)]
    refine ⟨fun ⟨h0, ht⟩ i hi ↦ ?_, fun hall ↦ ⟨hall 0 (by simp), fun j hj ↦ hall (j + 1)
      (by simpa using hj)⟩⟩
    cases i with | zero => exact h0 | succ j => exact ht j (by simpa using hi)
/-- Computable decidability of `hasNoDoubleDescent`. -/
instance instDecidablePredHasNoDoubleDescent : DecidablePred hasNoDoubleDescent
  | [] | [_] | [_, _] => isTrue trivial
  | a :: b :: c :: rest =>
    let _ := instDecidablePredHasNoDoubleDescent (b :: c :: rest)
    inferInstanceAs (Decidable (¬ (b < a ∧ c < b) ∧ hasNoDoubleDescent (b :: c :: rest)))
/-- A word `w : List ℕ` is a Simsun permutation of `{1, ..., n}` when `IsPermOf (posRange n) w`
and every prefix-value restriction `w.filter (· ≤ k)` (`1 ≤ k ≤ n`) has no double descent. -/
def IsSimsunPerm (n : ℕ) (w : List ℕ) : Prop :=
  IsPermOf (posRange n) w ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → hasNoDoubleDescent (w.filter (· ≤ k))
theorem isSimsunPerm_def (n : ℕ) (w : List ℕ) : IsSimsunPerm n w ↔
    IsPermOf (posRange n) w ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → hasNoDoubleDescent (w.filter (· ≤ k)) :=
  Iff.rfl
/-- Computable decidability of `IsSimsunPerm n`. -/
instance instDecidablePredIsSimsunPerm (n : ℕ) : DecidablePred (IsSimsunPerm n) := fun w ↦
  decidable_of_iff
    (IsPermOf (posRange n) w ∧ ∀ k : Fin n, hasNoDoubleDescent (w.filter (· ≤ k.val + 1)))
    ⟨fun ⟨hp, hall⟩ ↦ ⟨hp, fun k hk1 hkn ↦ by
        have hk_eq : k - 1 + 1 = k := by omega
        simpa only [hk_eq] using hall ⟨k - 1, by omega⟩⟩,
      fun ⟨hp, hall⟩ ↦ ⟨hp, fun k ↦ hall (k.val + 1) (Nat.succ_pos _) k.isLt⟩⟩
/-- The finset of Simsun permutations of `{1, ..., n}`. -/
def simsunPerms (n : ℕ) : Finset (List ℕ) := (permFinsetN n).filter (IsSimsunPerm n)
theorem simsunPerms_def (n : ℕ) : simsunPerms n = (permFinsetN n).filter (IsSimsunPerm n) := rfl
@[simp, grind =] theorem mem_simsunPerms_iff {n : ℕ} {w : List ℕ} :
    w ∈ simsunPerms n ↔ IsSimsunPerm n w := by
  simp only [simsunPerms_def, Finset.mem_filter, mem_permFinsetN_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
end AndreAndSimsun

/-! ### 6. Counting functions, polynomials, and concrete examples -/
section CountingAndPolynomials
/-- Number of Jacobi permutations in `jacobiPermsN n` with `last? w = some k`. -/
def jLast (n k : ℕ) : ℕ := ((jacobiPermsN n).filter fun w ↦ last? w = some k).card
theorem jLast_def (n k : ℕ) :
    jLast n k = ((jacobiPermsN n).filter fun w ↦ last? w = some k).card := rfl
/-- Number of Jacobi permutations in `jacobiPermsN n` with `cpen? n w = some k`. -/
def jCpen (n k : ℕ) : ℕ := ((jacobiPermsN n).filter fun w ↦ cpen? n w = some k).card
theorem jCpen_def (n k : ℕ) :
    jCpen n k = ((jacobiPermsN n).filter fun w ↦ cpen? n w = some k).card := rfl
/-- Number of Jacobi permutations in `jacobiPermsN n` with `cpen? n w = some i` and
`last? w = some k`. -/
def jCpenLast (n i k : ℕ) : ℕ :=
  ((jacobiPermsN n).filter fun w ↦ cpen? n w = some i ∧ last? w = some k).card
theorem jCpenLast_def (n i k : ℕ) :
    jCpenLast n i k =
      ((jacobiPermsN n).filter fun w ↦ cpen? n w = some i ∧ last? w = some k).card := rfl
/-- Number of Jacobi permutations in `jacobiPermsN n` with `asc w = k`. -/
def jAsc (n k : ℕ) : ℕ := ((jacobiPermsN n).filter fun w ↦ asc w = k).card
theorem jAsc_def (n k : ℕ) :
    jAsc n k = ((jacobiPermsN n).filter fun w ↦ asc w = k).card := rfl
/-- Number of Jacobi permutations in `jacobiPermsN n` with `asc w = i` and `last? w = some k`. -/
def jAscLast (n i k : ℕ) : ℕ :=
  ((jacobiPermsN n).filter fun w ↦ asc w = i ∧ last? w = some k).card
theorem jAscLast_def (n i k : ℕ) :
    jAscLast n i k =
      ((jacobiPermsN n).filter fun w ↦ asc w = i ∧ last? w = some k).card := rfl
/-- Number of André I permutations in `andreIPermsN n` with `des w = k`. -/
def aDes (n k : ℕ) : ℕ := ((andreIPermsN n).filter fun w ↦ des w = k).card
theorem aDes_def (n k : ℕ) :
    aDes n k = ((andreIPermsN n).filter fun w ↦ des w = k).card := rfl
/-- Number of André I permutations in `andreIPermsN n` with `des w = i` and
`first? w = some k`. -/
def aDesFirst (n i k : ℕ) : ℕ :=
  ((andreIPermsN n).filter fun w ↦ des w = i ∧ first? w = some k).card
theorem aDesFirst_def (n i k : ℕ) :
    aDesFirst n i k =
      ((andreIPermsN n).filter fun w ↦ des w = i ∧ first? w = some k).card := rfl
/-- The ascent polynomial `D_n(t) = ∑ w ∈ jacobiPermsN n, t ^ (asc w)` over `ℚ`. -/
noncomputable def jacobiAscPoly (n : ℕ) : Polynomial ℚ :=
  ∑ w ∈ jacobiPermsN n, Polynomial.X ^ asc w
theorem jacobiAscPoly_def (n : ℕ) :
    jacobiAscPoly n = ∑ w ∈ jacobiPermsN n, Polynomial.X ^ asc w := rfl
theorem jacobiPermsN_zero_eq : jacobiPermsN 0 = {[]} := by
  rw [jacobiPermsN_def, jacobiPerms_def, ← permFinsetN_def, permFinsetN_eq_permutations']; decide
@[simp, grind =] theorem jacobiAscPoly_zero : jacobiAscPoly 0 = 1 := by
  simp [jacobiAscPoly_def, jacobiPermsN_zero_eq]
/-- The refined polynomial `J_{n,k}(t) = ∑ w ∈ jacobiPermsN n (last? w = some k), t ^ (asc w)`
over `ℚ`. -/
noncomputable def jacobiLastAscPoly (n k : ℕ) : Polynomial ℚ :=
  ∑ w ∈ (jacobiPermsN n).filter fun w ↦ last? w = some k, Polynomial.X ^ asc w
theorem jacobiLastAscPoly_def (n k : ℕ) :
    jacobiLastAscPoly n k =
      ∑ w ∈ (jacobiPermsN n).filter fun w ↦ last? w = some k, Polynomial.X ^ asc w := rfl
@[simp, grind =] theorem jacobiLastAscPoly_zero (k : ℕ) : jacobiLastAscPoly 0 k = 0 := by
  rw [jacobiLastAscPoly_def, jacobiPermsN_zero_eq, Finset.filter_singleton]; simp
end CountingAndPolynomials

section ConcreteExamples
/-- Exact evaluations at `n = 0` and `n = 1` across permutation classes. -/
theorem base_perms_eval :
    jacobiPermsN 1 = {[1]} ∧ andreIPermsN 0 = {[]} ∧ andreIPermsN 1 = {[1]} ∧
      andreIIPermsN 0 = {[]} ∧ andreIIPermsN 1 = {[1]} ∧ simsunPerms 0 = {[]} := by
  simp only [jacobiPermsN_def, jacobiPerms_def, andreIPermsN_def, andreIPerms_def,
    andreIIPermsN_def, andreIIPerms_def, simsunPerms_def, ← permFinsetN_def,
    permFinsetN_eq_permutations']
  decide
/-- Exact evaluation of `jacobiPermsN 4`. -/
theorem jacobiPermsN_four : jacobiPermsN 4 =
    {[4, 3, 2, 1], [2, 4, 3, 1], [4, 1, 3, 2], [3, 1, 4, 2], [2, 1, 4, 3]} := by
  rw [jacobiPermsN_def, jacobiPerms_def, ← permFinsetN_def, permFinsetN_eq_permutations']; decide
/-- Exact evaluation of `andreIPermsN 4`. -/
theorem andreIPermsN_four : andreIPermsN 4 =
    {[1, 2, 3, 4], [1, 3, 2, 4], [2, 3, 1, 4], [2, 1, 3, 4], [3, 1, 2, 4]} := by
  rw [andreIPermsN_def, andreIPerms_def, ← permFinsetN_def, permFinsetN_eq_permutations']; decide
/-- Exact evaluation of `andreIIPermsN 4`. -/
theorem andreIIPermsN_four : andreIIPermsN 4 =
    {[1, 2, 3, 4], [1, 4, 2, 3], [3, 4, 1, 2], [4, 1, 2, 3], [3, 1, 2, 4]} := by
  rw [andreIIPermsN_def, andreIIPerms_def, ← permFinsetN_def, permFinsetN_eq_permutations']; decide
/-- Exact evaluation of `simsunPerms 3`. -/
theorem simsunPerms_three :
    simsunPerms 3 = {[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2]} := by
  rw [simsunPerms_def, permFinsetN_eq_permutations']; decide
/-- Exact evaluation of `altPerms 4`. -/
theorem altPerms_four : altPerms 4 =
    {[1, 4, 2, 3], [1, 3, 2, 4], [2, 3, 1, 4], [2, 4, 1, 3], [3, 4, 1, 2]} := by
  rw [altPerms_def, permFinsetN_eq_permutations']; decide
/-- Positive witness: `892714365` is a Simsun permutation of length `9`. -/
theorem mem_simsunPerms_nine_witness : [8, 9, 2, 7, 1, 4, 3, 6, 5] ∈ simsunPerms 9 := by
  rw [mem_simsunPerms_iff]; decide
/-- Negative membership witnesses across Jacobi, André I, André II, and Simsun classes. -/
theorem non_mem_witnesses :
    [3, 1, 2, 4] ∉ jacobiPermsN 4 ∧ [1, 4, 2, 3] ∉ andreIPermsN 4 ∧
      [2, 1, 3, 4] ∉ andreIIPermsN 4 ∧ [3, 2, 1] ∉ simsunPerms 3 := by
  simp only [mem_jacobiPermsN_iff, mem_andreIPermsN_iff, mem_andreIIPermsN_iff,
    mem_simsunPerms_iff]; decide
/-- Concrete evaluation of counting statistics and Entringer numbers at `n = 4`. -/
theorem counting_examples_four :
    jLast 4 1 = 2 ∧ jLast 4 2 = 2 ∧ jLast 4 3 = 1 ∧ jLast 4 4 = 0 ∧
      jCpen 4 1 = 2 ∧ jCpenLast 4 2 1 = 1 ∧ jAsc 4 1 = 4 ∧ jAscLast 4 1 1 = 1 ∧
      aDes 4 1 = 4 ∧ aDesFirst 4 1 1 = 1 ∧
      entringer 4 1 = 2 ∧ entringer 4 2 = 2 ∧ entringer 4 3 = 1 ∧ entringer 4 4 = 0 := by
  simp only [jLast, jCpen, jCpenLast, jAsc, jAscLast, aDes, aDesFirst,
    jacobiPermsN_four, andreIPermsN_four]
  decide
end ConcreteExamples

end Papers.arxiv_2608_11771
