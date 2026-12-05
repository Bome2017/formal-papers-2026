module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2603_07816.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Morse–Hedlund Theorem, Factor Complexity Examples, and Basic Sturmian Properties

This module formalizes Chapter 1, Sections 1–2 and Section 3.1 of Mélodie Andrieu's lecture notes
*Infinite Words with very Low Factor Complexity: an introduction to Combinatorics on Words*
(`arXiv:2603.07816`), covering empty-word complexity, concrete factor complexity examples including
the decimal Champernowne word, right- and left-extension fiber sum formulas, the Morse–Hedlund
theorem (`MH38`) and its local/eventual constancy remark (`rk:MH38`), the frequent-minimal
complexity characterization of Sturmian words, and basic structural properties of Sturmian words
(`prop:basics`) together with unique left-special factors.

## Main declarations

* Empty-word complexity and shift/factor basics: `oneSidedComplexity_zero`,
  `oneSidedWordFactors_shiftWord_subset`, `oneSidedWordFactors_shiftWord_eq_of_recurrent`,
  `oneSidedComplexity_mono`, `oneSidedComplexity_const_of_eq_succ`.
* Complexity examples (Example L234–244 and Exercise L242): `constOneWord`,
  `oneSidedComplexity_constOneWord`, `altTwoWord`, `oneSidedComplexity_altTwoWord`,
  `period1233Word`, `oneSidedComplexity_period1233Word_one`,
  `oneSidedComplexity_period1233Word_of_ge_two`, `base10Digits`, `champernownePrefix`,
  `champernowneWord`, `champernowneWord_concatStreamsTo`,
  `mem_oneSidedWordFactors_champernowneWord`, `oneSidedComplexity_champernowneWord`,
  `infSlice_champernowneWord_31`, `infSlice_champernowneWord_ne_02_of_lt`,
  `firstOccurrence_02_champernowneWord`.
* Extension sets and fiber sum formulas: `rightExtensions_nonempty`,
  `leftExtensions_nonempty_of_recurrent`, `oneSidedComplexity_succ_eq_sum_rightExtensions`,
  `oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one`,
  `oneSidedComplexity_sub_eq_ncard_rightSpecial`,
  `oneSidedComplexity_succ_eq_sum_leftExtensions`,
  `oneSidedComplexity_sub_eq_sum_leftExtensions_sub_one`,
  `oneSidedComplexity_sub_eq_ncard_leftSpecial`, `isRightSpecial_fin2_iff`,
  `isLeftSpecial_fin2_iff`.
* Morse–Hedlund theorem and consequences: `oneSidedComplexity_le_of_eventuallyPeriodic`,
  `morse_hedlund_tfae`, `complexity_ge_succ_of_not_eventuallyPeriodic`,
  `eventuallyPeriodic_iff_locally_const_iff_eventually_const`,
  `isSturmian_of_frequently_eq_succ`.
* Basic properties of Sturmian words: `IsSturmian.isDAry_two`, `IsSturmian.not_eventuallyPeriodic`,
  `IsSturmian.isRecurrent`, `IsSturmian.shiftWord`, `IsSturmian.existsUnique_rightSpecial`,
  `IsSturmian.existsUnique_leftSpecial`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` lines 212–337
(`arXiv:2603.07816`):
* Ch. 1 §1 (L229): `oneSidedComplexity_zero`.
* Ch. 1 §1, Example (i)–(iv) (L234–244) & Exercise (L242): `constOneWord`, `altTwoWord`,
  `period1233Word`, `champernowneWord`, `oneSidedComplexity_champernowneWord`,
  `firstOccurrence_02_champernowneWord`.
* Ch. 1 §2, Theorem `MH38` (L254–266): `oneSidedComplexity_le_of_eventuallyPeriodic`,
  `morse_hedlund_tfae`, `complexity_ge_succ_of_not_eventuallyPeriodic`.
* Ch. 1 §2, Remark `rk:MH38` (L269–271):
  `eventuallyPeriodic_iff_locally_const_iff_eventually_const`.
* Ch. 1 §2, Exercise (L300–302): `isSturmian_of_frequently_eq_succ`.
* Ch. 1 §3.1, Proposition `prop:basics` (L317–332): `IsSturmian.isDAry_two`,
  `IsSturmian.not_eventuallyPeriodic`, `IsSturmian.isRecurrent`, `IsSturmian.shiftWord`,
  `IsSturmian.existsUnique_rightSpecial`.
* Ch. 1 §3.1, Exercise (L334–336): `IsSturmian.existsUnique_leftSpecial`.

## Formalization Notes

None.
-/

public section

open InfiniteWord Set

namespace Papers.arxiv_2603_07816

/-! ### 1. Empty-Word Complexity, Factor Closure, and Shift Lemmas -/

section BasicComplexity

variable {α : Type*}

/-- Every infinite word has exactly one factor of length `0` (the empty word), so `p_w(0) = 1`. -/
theorem oneSidedComplexity_zero (w : ℕ → α) : InfiniteWord.oneSidedComplexity w 0 = 1 :=
  InfiniteWord.oneSidedComplexity_zero w

/-- Subword complexity of a one-sided infinite word over a finite alphabet is monotone. -/
theorem oneSidedComplexity_mono [Finite α] (w : ℕ → α) :
    Monotone (InfiniteWord.oneSidedComplexity w) :=
  InfiniteWord.oneSidedComplexity_mono w

/-- If `p_w(m + 1) = p_w(m)`, then `p_w(n) = p_w(m)` for all `n ≥ m`. -/
theorem oneSidedComplexity_const_of_eq_succ [Finite α] {w : ℕ → α} {m : ℕ}
    (h : InfiniteWord.oneSidedComplexity w (m + 1) = InfiniteWord.oneSidedComplexity w m) :
    ∀ n ≥ m, InfiniteWord.oneSidedComplexity w n = InfiniteWord.oneSidedComplexity w m :=
  InfiniteWord.oneSidedComplexity_eq_of_succ_eq w h

/-- Expansion of a length-`2` contiguous slice. -/
theorem infSlice_two (w : ℕ → α) (i : ℕ) :
    InfiniteWord.infSlice w i 2 = [w i, w (i + 1)] := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [InfiniteWord.length_infSlice] at hj
  rw [InfiniteWord.getElem_infSlice]
  interval_cases j <;> simp

/-- Membership in `oneSidedLanguageOfLength w n` equals membership in `oneSidedWordFactors w`
with length `n`. -/
theorem mem_oneSidedLanguageOfLength_iff_factors {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ InfiniteWord.oneSidedLanguageOfLength w n ↔
      u ∈ InfiniteWord.oneSidedWordFactors w ∧ u.length = n :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, by rw [← hi, InfiniteWord.length_infSlice]⟩,
      by rw [← hi, InfiniteWord.length_infSlice]⟩,
   fun ⟨⟨i, hi⟩, hlen⟩ ↦ ⟨i, hlen ▸ hi⟩⟩

/-- The factor language is closed under taking prefixes. -/
theorem mem_oneSidedWordFactors_of_append_right {w : ℕ → α} {u v : List α}
    (h : u ++ v ∈ InfiniteWord.oneSidedWordFactors w) :
    u ∈ InfiniteWord.oneSidedWordFactors w := by
  obtain ⟨i, hi⟩ := h
  have htake := congrArg (List.take u.length) hi
  rw [InfiniteWord.infSlice_take, List.length_append, Nat.min_eq_left (Nat.le_add_right _ _),
    List.take_left] at htake
  exact ⟨i, htake⟩

/-- The factor language is closed under taking suffixes. -/
theorem mem_oneSidedWordFactors_of_append_left {w : ℕ → α} {u v : List α}
    (h : u ++ v ∈ InfiniteWord.oneSidedWordFactors w) :
    v ∈ InfiniteWord.oneSidedWordFactors w := by
  obtain ⟨i, hi⟩ := h
  have hdrop := congrArg (List.drop u.length) hi
  rw [InfiniteWord.infSlice_drop, List.length_append, Nat.add_sub_cancel_left,
    List.drop_left] at hdrop
  exact ⟨i + u.length, hdrop⟩

/-- Every factor of a shifted word `shiftWord k w` is a factor of `w`. -/
theorem oneSidedWordFactors_shiftWord_subset (k : ℕ) (w : ℕ → α) :
    InfiniteWord.oneSidedWordFactors (shiftWord k w) ⊆ InfiniteWord.oneSidedWordFactors w :=
  fun _ ⟨i, hi⟩ ↦ ⟨i + k, by rwa [← infSlice_shiftWord]⟩

/-- Every length-`n` factor of `shiftWord k w` is a length-`n` factor of `w`. -/
theorem oneSidedLanguageOfLength_shiftWord_subset (k : ℕ) (w : ℕ → α) (n : ℕ) :
    InfiniteWord.oneSidedLanguageOfLength (shiftWord k w) n ⊆
      InfiniteWord.oneSidedLanguageOfLength w n :=
  fun _ ⟨i, hi⟩ ↦ ⟨i + k, by rwa [← infSlice_shiftWord]⟩

/-- Shifting a word does not increase its factor complexity. -/
theorem oneSidedComplexity_shiftWord_le [Finite α] (k : ℕ) (w : ℕ → α) (n : ℕ) :
    InfiniteWord.oneSidedComplexity (shiftWord k w) n ≤ InfiniteWord.oneSidedComplexity w n :=
  Set.ncard_le_ncard (oneSidedLanguageOfLength_shiftWord_subset k w n)
    (InfiniteWord.oneSidedLanguageOfLength_finite w n)

/-- Shifting a recurrent infinite word preserves its set of finite factors. -/
theorem oneSidedWordFactors_shiftWord_eq_of_recurrent {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) (k : ℕ) :
    InfiniteWord.oneSidedWordFactors (shiftWord k w) = InfiniteWord.oneSidedWordFactors w := by
  refine Set.Subset.antisymm (oneSidedWordFactors_shiftWord_subset k w) fun u hu ↦ ?_
  obtain ⟨i, hik, hi⟩ := hr u hu k
  exact ⟨i - k, by rw [infSlice_shiftWord, Nat.sub_add_cancel hik]; exact hi⟩

/-- Shifting a recurrent infinite word preserves its length-`n` factor language. -/
theorem oneSidedLanguageOfLength_shiftWord_eq_of_recurrent {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) (k n : ℕ) :
    InfiniteWord.oneSidedLanguageOfLength (shiftWord k w) n =
      InfiniteWord.oneSidedLanguageOfLength w n := by
  ext u
  simp only [mem_oneSidedLanguageOfLength_iff_factors,
    oneSidedWordFactors_shiftWord_eq_of_recurrent hr k]

/-- Shifting a recurrent infinite word preserves its factor complexity. -/
theorem oneSidedComplexity_shiftWord_eq_of_recurrent {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) (k n : ℕ) :
    InfiniteWord.oneSidedComplexity (shiftWord k w) n = InfiniteWord.oneSidedComplexity w n := by
  rw [InfiniteWord.oneSidedComplexity_def, InfiniteWord.oneSidedComplexity_def,
    oneSidedLanguageOfLength_shiftWord_eq_of_recurrent hr k n]

/-- Eventual periodicity is invariant under left shifts. -/
theorem isEventuallyPeriodic_shiftWord_iff (k : ℕ) (w : ℕ → α) :
    InfiniteWord.IsEventuallyPeriodicOneSided (shiftWord k w) ↔
      InfiniteWord.IsEventuallyPeriodicOneSided w := by
  constructor
  · rintro ⟨p, hp, N, hN⟩
    refine ⟨p, hp, N + k, fun i hi ↦ ?_⟩
    have h1 := hN (i - k) (by omega)
    simp only [shiftWord_apply] at h1
    rwa [show i - k + p + k = i + p by omega, show i - k + k = i by omega] at h1
  · rintro ⟨p, hp, N, hN⟩
    refine ⟨p, hp, N, fun i hi ↦ ?_⟩
    simp only [shiftWord_apply]
    rw [show i + p + k = (i + k) + p by omega]
    exact hN (i + k) (by omega)

end BasicComplexity

/-! ### 2. Factor Complexity Examples (Example L234–244 and Exercise L242) -/

section Examples

/-- Constant unary word `1^ω` encoded on `Fin 1`. -/
def constOneWord : ℕ → Fin 1 := fun _ ↦ 0

/-- Definitional expansion of `constOneWord`. -/
theorem constOneWord_def : constOneWord = fun _ ↦ (0 : Fin 1) := by rfl

@[simp]
theorem constOneWord_apply (n : ℕ) : constOneWord n = 0 := by rfl

/-- Example (i): the constant unary word `1^ω` has constant complexity `p(n) = 1`. -/
theorem oneSidedComplexity_constOneWord (n : ℕ) :
    InfiniteWord.oneSidedComplexity constOneWord n = 1 := by
  rw [InfiniteWord.oneSidedComplexity_def]
  have hlang : InfiniteWord.oneSidedLanguageOfLength constOneWord n =
      {List.replicate n (0 : Fin 1)} := by
    ext u
    have hslice : ∀ i : ℕ, InfiniteWord.infSlice constOneWord i n =
        List.replicate n (0 : Fin 1) := fun i ↦ List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    simp [InfiniteWord.mem_oneSidedLanguageOfLength_iff, hslice, eq_comm]
  rw [hlang, Set.ncard_singleton]

/-- Alternating periodic binary word `(12)^ω` encoded on `Fin 2`. -/
def altTwoWord : ℕ → Fin 2 := fun n ↦ if n % 2 = 0 then 0 else 1

/-- Definitional expansion of `altTwoWord`. -/
theorem altTwoWord_def : altTwoWord = fun n ↦ if n % 2 = 0 then (0 : Fin 2) else 1 := by rfl

@[simp]
theorem altTwoWord_apply (n : ℕ) : altTwoWord n = if n % 2 = 0 then 0 else 1 := by rfl

private lemma infSlice_altTwoWord_mod (i n : ℕ) :
    InfiniteWord.infSlice altTwoWord i n = InfiniteWord.infSlice altTwoWord (i % 2) n :=
  List.ext_getElem (by simp) fun j _ _ ↦ by
    simp only [InfiniteWord.getElem_infSlice, altTwoWord_apply]
    rw [show (i + j) % 2 = (i % 2 + j) % 2 by omega]

/-- Example (ii): the alternating word `(12)^ω` has complexity `p(n) = 2` for every `n ≥ 1`. -/
theorem oneSidedComplexity_altTwoWord {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.oneSidedComplexity altTwoWord n = 2 := by
  rw [InfiniteWord.oneSidedComplexity_def]
  have hlang : InfiniteWord.oneSidedLanguageOfLength altTwoWord n =
      {InfiniteWord.infSlice altTwoWord 0 n, InfiniteWord.infSlice altTwoWord 1 n} := by
    ext u
    simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rw [infSlice_altTwoWord_mod]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hne : InfiniteWord.infSlice altTwoWord 0 n ≠ InfiniteWord.infSlice altTwoWord 1 n := by
    intro heq
    have h0 := congrArg (·[0]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h0
    simp only [InfiniteWord.getElem_infSlice, Nat.add_zero, altTwoWord_apply,
      Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero, Option.some.injEq] at h0
    exact Fin.zero_ne_one h0
  rw [hlang, Set.ncard_pair hne]

/-- Period-`4` ternary word `(1233)^ω` encoded on `Fin 3` via `1 ↦ 0`, `2 ↦ 1`, `3 ↦ 2`. -/
def period1233Word (n : ℕ) : Fin 3 :=
  match n % 4 with
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- Definitional expansion of `period1233Word`. -/
theorem period1233Word_def (n : ℕ) :
    period1233Word n = match n % 4 with | 0 => 0 | 1 => 1 | _ => 2 := by rfl

private lemma infSlice_period1233Word_mod (i n : ℕ) :
    InfiniteWord.infSlice period1233Word i n = InfiniteWord.infSlice period1233Word (i % 4) n :=
  List.ext_getElem (by simp) fun j _ _ ↦ by
    simp only [InfiniteWord.getElem_infSlice, period1233Word_def]
    rw [show (i + j) % 4 = (i % 4 + j) % 4 by omega]

/-- Example (iii), `n = 1`: `(1233)^ω` uses `3` distinct letters, so `p(1) = 3`. -/
theorem oneSidedComplexity_period1233Word_one :
    InfiniteWord.oneSidedComplexity period1233Word 1 = 3 := by
  rw [InfiniteWord.oneSidedComplexity_def]
  have hlang : InfiniteWord.oneSidedLanguageOfLength period1233Word 1 =
      (fun a : Fin 3 ↦ [a]) '' Set.univ := by
    ext u
    simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, InfiniteWord.infSlice_one,
      Set.mem_image, Set.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨period1233Word i, hi⟩, fun ⟨a, ha⟩ ↦ ?_⟩
    subst ha
    fin_cases a
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  rw [hlang, Set.ncard_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Example (iii), `n ≥ 2`: every length-`n` factor of `(1233)^ω` is determined by its first two
letters (`12`, `23`, `33`, or `31`), so `p(n) = 4`. -/
theorem oneSidedComplexity_period1233Word_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    InfiniteWord.oneSidedComplexity period1233Word n = 4 := by
  rw [InfiniteWord.oneSidedComplexity_def]
  have hlang : InfiniteWord.oneSidedLanguageOfLength period1233Word n =
      (fun r : Fin 4 ↦ InfiniteWord.infSlice period1233Word r.val n) '' Set.univ := by
    ext u
    simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i % 4, Nat.mod_lt i (by decide)⟩,
        (infSlice_period1233Word_mod i n).symm.trans hi⟩, fun ⟨r, hr⟩ ↦ ⟨r.val, hr⟩⟩
  have hinj :
      Function.Injective (fun r : Fin 4 ↦ InfiniteWord.infSlice period1233Word r.val n) := by
    intro r₁ r₂ heq
    have h0 := congrArg (·[0]?) heq
    have h1 := congrArg (·[1]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h0
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h1
    simp only [InfiniteWord.getElem_infSlice, Option.some.injEq] at h0 h1
    fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (simp [period1233Word_def] at h0 h1)
  rw [hlang, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Base-10 digit expansion of `k : ℕ` in big-endian order, with `base10Digits 0 = [0]`. -/
def base10Digits (k : ℕ) : List (Fin 10) :=
  if k = 0 then [0]
  else ((Nat.digits 10 k).reverse).map fun d ↦ ⟨d % 10, Nat.mod_lt d (by decide)⟩

/-- Definitional expansion of `base10Digits`. -/
theorem base10Digits_def (k : ℕ) :
    base10Digits k =
      if k = 0 then [0]
      else ((Nat.digits 10 k).reverse).map fun d ↦ ⟨d % 10, Nat.mod_lt d (by decide)⟩ := by rfl

@[simp]
theorem base10Digits_zero : base10Digits 0 = [0] := by simp [base10Digits_def]

/-- Every natural number has a nonempty base-10 digit block. -/
theorem base10Digits_ne_nil (k : ℕ) : base10Digits k ≠ [] := by
  rw [base10Digits_def]
  split_ifs with hk
  · simp
  · simp [Nat.digits_ne_nil_iff_ne_zero.mpr hk]

private def base10Small (k : ℕ) : List (Fin 10) :=
  if k < 10 then [⟨k % 10, Nat.mod_lt k (by decide)⟩]
  else [⟨(k / 10) % 10, Nat.mod_lt _ (by decide)⟩, ⟨k % 10, Nat.mod_lt k (by decide)⟩]

private lemma base10Digits_eq_small {k : ℕ} (hk : k < 100) : base10Digits k = base10Small k := by
  rw [base10Digits_def, base10Small]
  by_cases h0 : k = 0
  · subst h0; decide
  · by_cases h10 : k < 10
    · simp only [h0, h10, ↓reduceIte, Nat.digits_of_lt 10 k h0 h10, List.reverse_singleton,
        List.map_singleton]
    · have hdiv_ne : k / 10 ≠ 0 := by omega
      have hdiv_lt : k / 10 < 10 := by omega
      have hmod_lt : k % 10 < 10 := Nat.mod_lt k (by decide)
      have hdig : Nat.digits 10 k = [k % 10, k / 10] := by
        conv_lhs => rw [show k = k % 10 + 10 * (k / 10) by omega]
        rw [Nat.digits_add 10 (by decide) (k % 10) (k / 10) hmod_lt (Or.inr hdiv_ne),
          Nat.digits_of_lt 10 (k / 10) hdiv_ne hdiv_lt]
      simp only [h0, h10, ↓reduceIte, hdig, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, Nat.mod_mod]

/-- Concatenation of the base-10 digit blocks of `0, 1, ..., M - 1`. -/
def champernownePrefix (M : ℕ) : List (Fin 10) := (List.range M).flatMap base10Digits

/-- Definitional expansion of `champernownePrefix`. -/
theorem champernownePrefix_def (M : ℕ) :
    champernownePrefix M = (List.range M).flatMap base10Digits := by rfl

@[simp]
theorem champernownePrefix_zero : champernownePrefix 0 = [] := by simp [champernownePrefix_def]

theorem champernownePrefix_succ (M : ℕ) :
    champernownePrefix (M + 1) = champernownePrefix M ++ base10Digits M := by
  simp [champernownePrefix_def, List.range_succ]

theorem le_length_champernownePrefix : ∀ M : ℕ, M ≤ (champernownePrefix M).length
  | 0 => Nat.zero_le _
  | M + 1 => by
    rw [champernownePrefix_succ, List.length_append]
    have hpos : 1 ≤ (base10Digits M).length := List.length_pos_iff.mpr (base10Digits_ne_nil M)
    have ih := le_length_champernownePrefix M
    omega

private lemma champernownePrefix_prefix {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    champernownePrefix M₁ <+: champernownePrefix M₂ := by
  induction M₂, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih => rw [champernownePrefix_succ]; exact ih.trans (List.prefix_append _ _)

/-- The decimal Champernowne word `012345678910111213...` obtained by concatenating the base-10
expansions of all natural numbers `0, 1, 2, ...`. -/
def champernowneWord (n : ℕ) : Fin 10 :=
  (champernownePrefix (n + 1))[n]'(by have := le_length_champernownePrefix (n + 1); omega)

/-- Definitional expansion of `champernowneWord`. -/
theorem champernowneWord_def (n : ℕ) :
    champernowneWord n =
      (champernownePrefix (n + 1))[n]'(by have := le_length_champernownePrefix (n + 1); omega) :=
  by rfl

/-- Any sufficiently long prefix `champernownePrefix M` computes `champernowneWord n`. -/
theorem champernowneWord_eq_getElem {M n : ℕ} (hn : n < (champernownePrefix M).length) :
    champernowneWord n = (champernownePrefix M)[n] := by
  rw [champernowneWord_def]
  rcases le_total M (n + 1) with hle | hle
  · exact (List.IsPrefix.getElem (champernownePrefix_prefix hle) hn).symm
  · exact List.IsPrefix.getElem (champernownePrefix_prefix hle) _

/-- The prefix of `champernowneWord` of length `(champernownePrefix M).length` equals
`champernownePrefix M`. -/
theorem prefixWord_champernowneWord (M : ℕ) :
    prefixWord champernowneWord (champernownePrefix M).length = champernownePrefix M :=
  List.ext_getElem (by rw [length_prefixWord]) fun j hj _ ↦ by
    rw [getElem_prefixWord]
    exact champernowneWord_eq_getElem (by rwa [length_prefixWord] at hj)

/-- `champernowneWord` is the infinite concatenation stream of the base-10 digit blocks
`base10Digits k`. -/
theorem champernowneWord_concatStreamsTo :
    InfiniteWord.ConcatStreamsTo base10Digits champernowneWord := by
  rw [InfiniteWord.concatStreamsTo_iff_of_ne_nil base10Digits_ne_nil]
  intro M
  rw [← champernownePrefix_def, ← prefixWord_eq_list_infPrefix, prefixWord_champernowneWord]

/-- The block `base10Digits k` occurs verbatim in `champernowneWord` starting at offset
`(champernownePrefix k).length`. -/
theorem infSlice_champernowneWord_block (k : ℕ) :
    InfiniteWord.infSlice champernowneWord (champernownePrefix k).length (base10Digits k).length =
      base10Digits k := by
  have h1 := prefixWord_champernowneWord (k + 1)
  rw [champernownePrefix_succ, List.length_append, prefixWord_def, InfiniteWord.infSlice_add,
    Nat.zero_add, ← prefixWord_def, prefixWord_champernowneWord] at h1
  exact List.append_cancel_left h1

/-- Every finite decimal word `u : List (Fin 10)` occurs as a factor of `champernowneWord`
(inside the base-10 expansion of `10 ^ u.length + fromDigits u`). -/
theorem mem_oneSidedWordFactors_champernowneWord (u : List (Fin 10)) :
    u ∈ InfiniteWord.oneSidedWordFactors champernowneWord := by
  let L : List ℕ := (u.map Fin.val).reverse ++ [1]
  let k : ℕ := Nat.ofDigits 10 L
  have hlt : ∀ d ∈ L, d < 10 := by
    intro d hd
    simp only [L, List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hd
    rcases hd with ⟨x, -, rfl⟩ | rfl
    · exact x.isLt
    · decide
  have hdig : Nat.digits 10 k = L := Nat.digits_ofDigits 10 (by decide) L hlt (by intro _; simp [L])
  have hk_ne : k ≠ 0 := by
    have hk_eq : k = Nat.ofDigits 10 (u.map Fin.val).reverse + 10 ^ u.length := by
      simp only [k, L, Nat.ofDigits_append, Nat.ofDigits_singleton, mul_one,
        List.length_reverse, List.length_map]
    have hpow : 0 < 10 ^ u.length := pow_pos (by decide) _
    omega
  have hblock : base10Digits k = (1 : Fin 10) :: u := by
    rw [base10Digits_def]
    simp only [hk_ne, ↓reduceIte, hdig, L, List.reverse_append, List.reverse_singleton,
      List.reverse_reverse, List.singleton_append, List.map_cons, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [List.getElem_map, Function.comp_apply]
    exact Fin.ext (Nat.mod_eq_of_lt (u[j]'(by simpa using hj)).isLt)
  have hslice := infSlice_champernowneWord_block k
  rw [hblock, List.length_cons] at hslice
  have hdrop := congrArg (List.drop 1) hslice
  rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero] at hdrop
  exact ⟨(champernownePrefix k).length + 1, hdrop⟩

/-- Example (iv): the decimal Champernowne word has maximal complexity `p(n) = 10 ^ n`. -/
theorem oneSidedComplexity_champernowneWord (n : ℕ) :
    InfiniteWord.oneSidedComplexity champernowneWord n = 10 ^ n := by
  rw [InfiniteWord.oneSidedComplexity_def]
  have hlang : InfiniteWord.oneSidedLanguageOfLength champernowneWord n =
      (List.ofFn : (Fin n → Fin 10) → List (Fin 10)) '' Set.univ := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff_factors, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨fun j : Fin u.length ↦ u[j], List.ofFn_getElem⟩
    · rintro ⟨f, rfl⟩
      exact ⟨mem_oneSidedWordFactors_champernowneWord _, List.length_ofFn⟩
  rw [hlang, Set.ncard_image_of_injective _ List.ofFn_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma champernownePrefix_22_eq :
    champernownePrefix 22 = (List.range 22).flatMap base10Small := by
  rw [champernownePrefix_def]
  refine List.flatMap_congr fun k hk ↦ base10Digits_eq_small ?_
  rw [List.mem_range] at hk
  omega

private lemma champernowneWord_eq_small {j : ℕ}
    (hj : j < ((List.range 22).flatMap base10Small).length) :
    champernowneWord j = ((List.range 22).flatMap base10Small)[j] := by
  have hlen : j < (champernownePrefix 22).length := by rwa [champernownePrefix_22_eq]
  rw [champernowneWord_eq_getElem hlen]
  simp only [champernownePrefix_22_eq]

/-- Exercise L242 (occurrence): `[0, 2]` occurs in `champernowneWord` at index `31`
(spanning the `0` of `20` and the `2` of `21`). -/
theorem infSlice_champernowneWord_31 :
    InfiniteWord.infSlice champernowneWord 31 2 = [0, 2] := by
  rw [infSlice_two, champernowneWord_eq_small (by decide), champernowneWord_eq_small (by decide)]
  decide

private lemma champernowneSmall_no_02 :
    ∀ j : Fin 31,
      ((List.range 22).flatMap base10Small)[j.1]? ≠ some 0 ∨
        ((List.range 22).flatMap base10Small)[j.1 + 1]? ≠ some 2 := by
  decide

/-- Exercise L242 (minimality): `[0, 2]` does not occur in `champernowneWord` before index `31`. -/
theorem infSlice_champernowneWord_ne_02_of_lt {i : ℕ} (hi : i < 31) :
    InfiniteWord.infSlice champernowneWord i 2 ≠ [0, 2] := by
  have hlen34 : ((List.range 22).flatMap base10Small).length = 34 := by decide
  have hi0 : i < ((List.range 22).flatMap base10Small).length := by omega
  have hi1 : i + 1 < ((List.range 22).flatMap base10Small).length := by omega
  rw [infSlice_two, champernowneWord_eq_small hi0, champernowneWord_eq_small hi1]
  intro heq
  have h0 : ((List.range 22).flatMap base10Small)[i] = 0 := (List.cons.inj heq).1
  have h1 : ((List.range 22).flatMap base10Small)[i + 1] = 2 :=
    (List.cons.inj (List.cons.inj heq).2).1
  rcases champernowneSmall_no_02 ⟨i, hi⟩ with hne | hne
  · exact hne (by rw [List.getElem?_eq_getElem hi0, h0])
  · exact hne (by rw [List.getElem?_eq_getElem hi1, h1])

/-- Exercise L242: the first occurrence of the factor `02` in `champernowneWord` is at index `31`.
-/
theorem firstOccurrence_02_champernowneWord :
    InfiniteWord.infSlice champernowneWord 31 2 = [0, 2] ∧
      ∀ i < 31, InfiniteWord.infSlice champernowneWord i 2 ≠ [0, 2] :=
  ⟨infSlice_champernowneWord_31, fun _ hi ↦ infSlice_champernowneWord_ne_02_of_lt hi⟩

end Examples

/-! ### 3. Extension Sets, Fiber Sum Formulas, and Special Factors -/

section Extensions

variable {α : Type*}

/-- Every factor of a right-infinite word admits at least one right extension. -/
theorem rightExtensions_nonempty (w : ℕ → α) {u : List α}
    (hu : u ∈ InfiniteWord.oneSidedWordFactors w) :
    (rightExtensions w u).Nonempty := by
  obtain ⟨i, hi⟩ := hu
  refine ⟨w (i + u.length), ?_⟩
  rw [mem_rightExtensions_iff, InfiniteWord.mem_oneSidedWordFactors_iff]
  exact ⟨i, by rw [List.length_append, List.length_singleton, InfiniteWord.infSlice_add,
    InfiniteWord.infSlice_one, hi]⟩

/-- Every factor of a recurrent right-infinite word admits at least one left extension. -/
theorem leftExtensions_nonempty_of_recurrent {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) {u : List α}
    (hu : u ∈ InfiniteWord.oneSidedWordFactors w) :
    (leftExtensions w u).Nonempty := by
  obtain ⟨i, hi1, hi⟩ := hr u hu 1
  refine ⟨w (i - 1), ?_⟩
  rw [mem_leftExtensions_iff, InfiniteWord.mem_oneSidedWordFactors_iff]
  exact ⟨i - 1, by rw [List.length_cons, Nat.add_comm u.length 1, InfiniteWord.infSlice_add,
    InfiniteWord.infSlice_one, Nat.sub_add_cancel hi1, hi, List.singleton_append]⟩

/-- Every right extension of any word belongs to `usedLetters w`. -/
theorem rightExtensions_subset_usedLetters (w : ℕ → α) (u : List α) :
    rightExtensions w u ⊆ usedLetters w := by
  intro b hb
  rw [mem_rightExtensions_iff] at hb
  obtain ⟨i, hi⟩ := hb
  rw [mem_usedLetters_iff]
  refine ⟨i + u.length, ?_⟩
  have hget := congrArg (·[u.length]?) hi
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
  simp only [InfiniteWord.getElem_infSlice, List.getElem_append_right (le_refl u.length),
    Nat.sub_self, List.getElem_cons_zero, Option.some.injEq] at hget
  exact hget

/-- Every left extension of any word belongs to `usedLetters w`. -/
theorem leftExtensions_subset_usedLetters (w : ℕ → α) (u : List α) :
    leftExtensions w u ⊆ usedLetters w := by
  intro a ha
  rw [mem_leftExtensions_iff] at ha
  obtain ⟨i, hi⟩ := ha
  rw [mem_usedLetters_iff]
  refine ⟨i, ?_⟩
  have hget := congrArg (·[0]?) hi
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
  simp only [InfiniteWord.getElem_infSlice, Nat.add_zero, List.getElem_cons_zero,
    Option.some.injEq] at hget
  exact hget

/-- A factor `u` is right-special iff it lies in `oneSidedWordFactors w` and has at least two
right extensions. -/
theorem isRightSpecial_iff_two_le_ncard [Finite α] {w : ℕ → α} {u : List α} :
    IsRightSpecial w u ↔
      u ∈ InfiniteWord.oneSidedWordFactors w ∧ 2 ≤ (rightExtensions w u).ncard := by
  rw [isRightSpecial_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [show (2 : ℕ) ≤ (rightExtensions w u).ncard ↔ 1 < (rightExtensions w u).ncard by omega,
    Set.one_lt_ncard (Set.toFinite _)]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, hab, ha, hb⟩⟩

/-- A factor `v` is left-special iff it lies in `oneSidedWordFactors w` and has at least two
left extensions. -/
theorem isLeftSpecial_iff_two_le_ncard [Finite α] {w : ℕ → α} {v : List α} :
    IsLeftSpecial w v ↔
      v ∈ InfiniteWord.oneSidedWordFactors w ∧ 2 ≤ (leftExtensions w v).ncard := by
  rw [isLeftSpecial_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [show (2 : ℕ) ≤ (leftExtensions w v).ncard ↔ 1 < (leftExtensions w v).ncard by omega,
    Set.one_lt_ncard (Set.toFinite _)]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, hab, ha, hb⟩⟩

/-- On `Fin 2`, a word `u` is right-special iff both `u ++ [0]` and `u ++ [1]` are factors of `w`.
-/
theorem isRightSpecial_fin2_iff {w : ℕ → Fin 2} {u : List (Fin 2)} :
    IsRightSpecial w u ↔
      u ++ [0] ∈ InfiniteWord.oneSidedWordFactors w ∧
        u ++ [1] ∈ InfiniteWord.oneSidedWordFactors w := by
  simp only [isRightSpecial_iff, mem_rightExtensions_iff]
  constructor
  · rintro ⟨-, a, b, hab, ha, hb⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
    · exact absurd rfl hab
  · rintro ⟨h0, h1⟩
    exact ⟨mem_oneSidedWordFactors_of_append_right h0, 0, 1, by decide, h0, h1⟩

/-- On `Fin 2`, a word `v` is left-special iff both `0 :: v` and `1 :: v` are factors of `w`. -/
theorem isLeftSpecial_fin2_iff {w : ℕ → Fin 2} {v : List (Fin 2)} :
    IsLeftSpecial w v ↔
      0 :: v ∈ InfiniteWord.oneSidedWordFactors w ∧
        1 :: v ∈ InfiniteWord.oneSidedWordFactors w := by
  simp only [isLeftSpecial_iff, mem_leftExtensions_iff]
  constructor
  · rintro ⟨-, a, b, hab, ha, hb⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
    · exact absurd rfl hab
  · rintro ⟨h0, h1⟩
    exact ⟨mem_oneSidedWordFactors_of_append_left (u := [(0 : Fin 2)]) (by simpa using h0),
      0, 1, by decide, h0, h1⟩

private lemma sum_sub_one_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) :
    (∑ x ∈ s, f x) - s.card = ∑ x ∈ s, (f x - 1) := by
  have hadd : ∑ x ∈ s, (f x - 1) + s.card = ∑ x ∈ s, f x := by
    have h1 : s.card = ∑ _x ∈ s, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have := hf x hx
    omega
  omega

private lemma sum_sub_one_eq_ncard_filter {ι : Type*} (s : Set ι) (hs : s.Finite)
    (f : ι → ℕ) (P : ι → Prop)
    (h1 : ∀ x ∈ s, 1 ≤ f x) (h2 : ∀ x ∈ s, f x ≤ 2) (hP : ∀ x ∈ s, P x ↔ 2 ≤ f x) :
    ∑ x ∈ hs.toFinset, (f x - 1) = {x ∈ s | P x}.ncard := by
  classical
  have hsub : {x ∈ s | P x}.Finite := hs.subset fun _ h ↦ h.1
  rw [Set.ncard_eq_toFinset_card _ hsub]
  have hfilt : hsub.toFinset = hs.toFinset.filter P := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter]
  rw [hfilt, Finset.card_filter]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Set.Finite.mem_toFinset] at hx
  have ha := h1 x hx
  have hb := h2 x hx
  have hc := hP x hx
  by_cases hp : P x
  · have := hc.mp hp; simp only [hp, ↓reduceIte]; omega
  · have := mt hc.mpr hp; simp only [hp, ↓reduceIte]; omega

/-- Fiber sum formula for `p_w(n + 1)` via right extensions:
`p_w(n + 1) = ∑_{u ∈ L_n(w)} |R_w(u)|`. -/
theorem oneSidedComplexity_succ_eq_sum_rightExtensions [Finite α] (w : ℕ → α) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) =
      ∑ u ∈ (InfiniteWord.oneSidedLanguageOfLength_finite w n).toFinset,
        (rightExtensions w u).ncard := by
  classical
  have hfin_n := InfiniteWord.oneSidedLanguageOfLength_finite w n
  have hfin_s := InfiniteWord.oneSidedLanguageOfLength_finite w (n + 1)
  rw [InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin_s]
  have hbiUnion : hfin_s.toFinset = hfin_n.toFinset.biUnion
      (fun u ↦ (Set.toFinite (rightExtensions w u)).toFinset.image (fun b ↦ u ++ [b])) := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_image,
      mem_rightExtensions_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨InfiniteWord.infSlice w i n, ⟨i, rfl⟩, w (i + n), ⟨i, ?_⟩, ?_⟩
      · rw [List.length_append, InfiniteWord.length_infSlice, List.length_singleton,
          InfiniteWord.infSlice_add, InfiniteWord.infSlice_one]
      · rw [InfiniteWord.infSlice_add, InfiniteWord.infSlice_one]
    · rintro ⟨u, hu, b, hb, rfl⟩
      have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu
      exact mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hb, by simp [hlen]⟩
  have hdisj : Set.PairwiseDisjoint (hfin_n.toFinset : Set (List α))
      (fun u ↦ (Set.toFinite (rightExtensions w u)).toFinset.image (fun b ↦ u ++ [b])) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_image] at hv₁ hv₂
    obtain ⟨b₁, -, rfl⟩ := hv₁
    obtain ⟨b₂, -, heq⟩ := hv₂
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hu₁ hu₂
    have hlen₁ := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₁
    have hlen₂ := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₂
    have htake := congrArg (List.take n) heq
    rw [← hlen₂, List.take_left, hlen₂, ← hlen₁, List.take_left] at htake
    exact hne htake.symm
  rw [hbiUnion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- Complexity increment formula via right extensions:
`p_w(n + 1) - p_w(n) = ∑_{u ∈ L_n(w)} (|R_w(u)| - 1)`. -/
theorem oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one [Finite α] (w : ℕ → α) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n =
      ∑ u ∈ (InfiniteWord.oneSidedLanguageOfLength_finite w n).toFinset,
        ((rightExtensions w u).ncard - 1) := by
  have hfin_n := InfiniteWord.oneSidedLanguageOfLength_finite w n
  rw [oneSidedComplexity_succ_eq_sum_rightExtensions, InfiniteWord.oneSidedComplexity_def,
    Set.ncard_eq_toFinset_card _ hfin_n]
  refine sum_sub_one_of_pos _ _ fun u hu ↦ ?_
  rw [Set.Finite.mem_toFinset] at hu
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
    (rightExtensions_nonempty w (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1))

/-- For any word using at most `2` letters (`p_w(1) ≤ 2`), the complexity increment equals the
number of right-special factors of length `n`. -/
theorem oneSidedComplexity_sub_eq_ncard_rightSpecial_of_le_two [Finite α] {w : ℕ → α}
    (h2 : InfiniteWord.oneSidedComplexity w 1 ≤ 2) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n =
      {u ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsRightSpecial w u}.ncard := by
  rw [oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one]
  refine sum_sub_one_eq_ncard_filter _ (InfiniteWord.oneSidedLanguageOfLength_finite w n)
    (fun u ↦ (rightExtensions w u).ncard) (IsRightSpecial w) ?_ ?_ ?_
  · intro u hu
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      (rightExtensions_nonempty w (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1))
  · intro u _
    exact (Set.ncard_le_ncard (rightExtensions_subset_usedLetters w u) (Set.toFinite _)).trans
      ((ncard_usedLetters_eq_complexity_one w).trans_le h2)
  · intro u hu
    rw [isRightSpecial_iff_two_le_ncard,
      and_iff_right (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1]

/-- For any binary (`IsDAry 2`) word, `p_w(n + 1) - p_w(n)` equals the number of right-special
factors of length `n`. -/
theorem oneSidedComplexity_sub_eq_ncard_rightSpecial [Finite α] {w : ℕ → α}
    (hw : IsDAry 2 w) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n =
      {u ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsRightSpecial w u}.ncard :=
  oneSidedComplexity_sub_eq_ncard_rightSpecial_of_le_two (isDAry_iff.mp hw).le n

/-- For any word `w : ℕ → Fin 2`, `p_w(n + 1) - p_w(n)` equals the number of right-special
factors of length `n`. -/
theorem oneSidedComplexity_sub_eq_ncard_rightSpecial_fin2 (w : ℕ → Fin 2) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n =
      {u ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsRightSpecial w u}.ncard :=
  oneSidedComplexity_sub_eq_ncard_rightSpecial_of_le_two
    (by simpa using InfiniteWord.oneSidedComplexity_le_card_pow w 1) n

/-- Fiber sum formula for `p_w(n + 1)` via left extensions:
`p_w(n + 1) = ∑_{v ∈ L_n(w)} |L_w(v)|`. -/
theorem oneSidedComplexity_succ_eq_sum_leftExtensions [Finite α] (w : ℕ → α) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) =
      ∑ v ∈ (InfiniteWord.oneSidedLanguageOfLength_finite w n).toFinset,
        (leftExtensions w v).ncard := by
  classical
  have hfin_n := InfiniteWord.oneSidedLanguageOfLength_finite w n
  have hfin_s := InfiniteWord.oneSidedLanguageOfLength_finite w (n + 1)
  rw [InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin_s]
  have hbiUnion : hfin_s.toFinset = hfin_n.toFinset.biUnion
      (fun v ↦ (Set.toFinite (leftExtensions w v)).toFinset.image (fun a ↦ a :: v)) := by
    ext u
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_image,
      mem_leftExtensions_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨InfiniteWord.infSlice w (i + 1) n, ⟨i + 1, rfl⟩, w i, ⟨i, ?_⟩, ?_⟩
      · rw [List.length_cons, InfiniteWord.length_infSlice, Nat.add_comm n 1,
          InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, List.singleton_append]
      · rw [Nat.add_comm n 1, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
          List.singleton_append]
    · rintro ⟨v, hv, a, ha, rfl⟩
      have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hv
      exact mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨ha, by simp [hlen]⟩
  have hdisj : Set.PairwiseDisjoint (hfin_n.toFinset : Set (List α))
      (fun v ↦ (Set.toFinite (leftExtensions w v)).toFinset.image (fun a ↦ a :: v)) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_image] at hu₁ hu₂
    obtain ⟨a₁, -, rfl⟩ := hu₁
    obtain ⟨a₂, -, heq⟩ := hu₂
    exact hne (List.cons.inj heq).2.symm
  rw [hbiUnion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- Complexity increment formula via left extensions for a recurrent word:
`p_w(n + 1) - p_w(n) = ∑_{v ∈ L_n(w)} (|L_w(v)| - 1)`. -/
theorem oneSidedComplexity_sub_eq_sum_leftExtensions_sub_one [Finite α] {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n =
      ∑ v ∈ (InfiniteWord.oneSidedLanguageOfLength_finite w n).toFinset,
        ((leftExtensions w v).ncard - 1) := by
  have hfin_n := InfiniteWord.oneSidedLanguageOfLength_finite w n
  rw [oneSidedComplexity_succ_eq_sum_leftExtensions, InfiniteWord.oneSidedComplexity_def,
    Set.ncard_eq_toFinset_card _ hfin_n]
  refine sum_sub_one_of_pos _ _ fun v hv ↦ ?_
  rw [Set.Finite.mem_toFinset] at hv
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
    (leftExtensions_nonempty_of_recurrent hr (mem_oneSidedLanguageOfLength_iff_factors.mp hv).1))

/-- For a recurrent word using at most `2` letters (`p_w(1) ≤ 2`), the complexity increment equals
the number of left-special factors of length `n`. -/
theorem oneSidedComplexity_sub_eq_ncard_leftSpecial_of_le_two [Finite α] {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w)
    (h2 : InfiniteWord.oneSidedComplexity w 1 ≤ 2) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n =
      {v ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsLeftSpecial w v}.ncard := by
  rw [oneSidedComplexity_sub_eq_sum_leftExtensions_sub_one hr]
  refine sum_sub_one_eq_ncard_filter _ (InfiniteWord.oneSidedLanguageOfLength_finite w n)
    (fun v ↦ (leftExtensions w v).ncard) (IsLeftSpecial w) ?_ ?_ ?_
  · intro v hv
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      (leftExtensions_nonempty_of_recurrent hr (mem_oneSidedLanguageOfLength_iff_factors.mp hv).1))
  · intro v _
    exact (Set.ncard_le_ncard (leftExtensions_subset_usedLetters w v) (Set.toFinite _)).trans
      ((ncard_usedLetters_eq_complexity_one w).trans_le h2)
  · intro v hv
    rw [isLeftSpecial_iff_two_le_ncard,
      and_iff_right (mem_oneSidedLanguageOfLength_iff_factors.mp hv).1]

/-- For a recurrent binary (`IsDAry 2`) word, `p_w(n + 1) - p_w(n)` equals the number of
left-special factors of length `n`. -/
theorem oneSidedComplexity_sub_eq_ncard_leftSpecial [Finite α] {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) (hw : IsDAry 2 w) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n =
      {v ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsLeftSpecial w v}.ncard :=
  oneSidedComplexity_sub_eq_ncard_leftSpecial_of_le_two hr (isDAry_iff.mp hw).le n

/-- For a recurrent word `w : ℕ → Fin 2`, `p_w(n + 1) - p_w(n)` equals the number of left-special
factors of length `n`. -/
theorem oneSidedComplexity_sub_eq_ncard_leftSpecial_fin2 {w : ℕ → Fin 2}
    (hr : InfiniteWord.IsRecurrentOneSided w) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n =
      {v ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsLeftSpecial w v}.ncard :=
  oneSidedComplexity_sub_eq_ncard_leftSpecial_of_le_two hr
    (by simpa using InfiniteWord.oneSidedComplexity_le_card_pow w 1) n

end Extensions

/-! ### 4. Morse–Hedlund Theorem (`MH38`), Remark `rk:MH38`, and Exercise L300 -/

section MorseHedlund

variable {α : Type*}

private lemma tfae_three {P Q R : Prop} (h12 : P → Q) (h23 : Q → R) (h31 : R → P) :
    [P, Q, R].TFAE := by
  refine List.tfae_of_forall (b := P) fun x hx ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun hq ↦ h31 (h23 hq), h12⟩
  · exact ⟨h31, fun hp ↦ h23 (h12 hp)⟩

private lemma eventuallyPeriodic_add_mul {w : ℕ → α} {N p : ℕ}
    (hper : ∀ i ≥ N, w (i + p) = w i) : ∀ k i : ℕ, N ≤ i → w (i + k * p) = w i
  | 0, _, _ => by simp
  | k + 1, i, hi => by
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hper (i + k * p) (by omega),
      eventuallyPeriodic_add_mul hper k i hi]

/-- Explicit complexity upper bound from the proof of Theorem `MH38` ((i) ⇒ (ii)):
if `w` has preperiod `N` and period `p > 0`, then `p_w(n) ≤ N + p` for all `n`. -/
theorem oneSidedComplexity_le_of_eventuallyPeriodic {w : ℕ → α} {N p : ℕ} (hp : 0 < p)
    (hper : ∀ i ≥ N, w (i + p) = w i) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w n ≤ N + p := by
  rw [InfiniteWord.oneSidedComplexity_def]
  have hsub : InfiniteWord.oneSidedLanguageOfLength w n ⊆
      (fun r : Fin (N + p) ↦ InfiniteWord.infSlice w r.val n) '' Set.univ := by
    rintro u ⟨i, rfl⟩
    by_cases hi : i < N
    · exact ⟨⟨i, by omega⟩, Set.mem_univ _, rfl⟩
    · let r : ℕ := (i - N) % p
      let q : ℕ := (i - N) / p
      have hr : r < p := Nat.mod_lt (i - N) hp
      have hdecomp : i = N + r + q * p := by
        have hmul : q * p + r = i - N := by rw [Nat.mul_comm]; exact Nat.div_add_mod (i - N) p
        omega
      refine ⟨⟨N + r, by omega⟩, Set.mem_univ _, List.ext_getElem (by simp) fun j _ _ ↦ ?_⟩
      simp only [InfiniteWord.getElem_infSlice]
      rw [hdecomp, show N + r + q * p + j = (N + r + j) + q * p by omega,
        eventuallyPeriodic_add_mul hper q (N + r + j) (by omega)]
  calc (InfiniteWord.oneSidedLanguageOfLength w n).ncard
      ≤ ((fun r : Fin (N + p) ↦ InfiniteWord.infSlice w r.val n) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set (Fin (N + p))).ncard := Set.ncard_image_le Set.finite_univ
    _ = N + p := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Theorem `MH38` (Morse–Hedlund, 1938): for an infinite word `w` over a finite alphabet,
the following are equivalent:
(i) `w` is eventually periodic;
(ii) `p_w` is bounded;
(iii) there exists `n : ℕ` with `p_w(n) ≤ n`. -/
theorem morse_hedlund_tfae [Finite α] (w : ℕ → α) :
    [InfiniteWord.IsEventuallyPeriodicOneSided w,
     ∃ M : ℕ, ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n ≤ M,
     ∃ n : ℕ, InfiniteWord.oneSidedComplexity w n ≤ n].TFAE :=
  tfae_three
    (fun ⟨p, hp, N, hper⟩ ↦ ⟨N + p, oneSidedComplexity_le_of_eventuallyPeriodic hp hper⟩)
    (fun ⟨M, hM⟩ ↦ ⟨M, hM M⟩)
    (fun h ↦ (InfiniteWord.morse_hedlund_oneSided w h).1)

/-- Contrapositive of Theorem `MH38`: every non-eventually-periodic word satisfies
`p_w(n) ≥ n + 1` for all `n : ℕ`. -/
theorem complexity_ge_succ_of_not_eventuallyPeriodic [Finite α] {w : ℕ → α}
    (h : ¬ InfiniteWord.IsEventuallyPeriodicOneSided w) (n : ℕ) :
    n + 1 ≤ InfiniteWord.oneSidedComplexity w n :=
  InfiniteWord.add_one_le_oneSidedComplexity_of_not_eventually_periodic w h n

/-- Remark `rk:MH38`: `w` is eventually periodic iff `p_w` is locally constant
(`∃ m, p_w(m + 1) = p_w(m)`) iff `p_w` is eventually constant (`∃ m, ∀ n ≥ m, p_w(n) = p_w(m)`). -/
theorem eventuallyPeriodic_iff_locally_const_iff_eventually_const [Finite α] (w : ℕ → α) :
    [InfiniteWord.IsEventuallyPeriodicOneSided w,
     ∃ m : ℕ, InfiniteWord.oneSidedComplexity w (m + 1) = InfiniteWord.oneSidedComplexity w m,
     ∃ m : ℕ, ∀ n ≥ m,
       InfiniteWord.oneSidedComplexity w n = InfiniteWord.oneSidedComplexity w m].TFAE := by
  refine tfae_three ?_ (fun ⟨m, hm⟩ ↦ ⟨m, oneSidedComplexity_const_of_eq_succ hm⟩)
    (fun ⟨m, hm⟩ ↦ InfiniteWord.eventually_periodic_of_oneSidedComplexity_succ_eq w
      (hm (m + 1) (Nat.le_succ m)))
  intro hev
  obtain ⟨n, hn⟩ := ((morse_hedlund_tfae w).out 1 3).mp hev
  by_contra! hne
  have hgrow : ∀ k ≤ n, k + 1 ≤ InfiniteWord.oneSidedComplexity w k := fun k ↦ by
    induction k with
    | zero => intro _; rw [oneSidedComplexity_zero]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := oneSidedComplexity_mono w (Nat.le_add_right k 1)
      have h3 := hne k
      omega
  have hcontra := hgrow n le_rfl
  omega

/-- A non-eventually-periodic word has strictly increasing factor complexity. -/
theorem oneSidedComplexity_strictMono_of_not_eventuallyPeriodic [Finite α] {w : ℕ → α}
    (h : ¬ InfiniteWord.IsEventuallyPeriodicOneSided w) :
    StrictMono (InfiniteWord.oneSidedComplexity w) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hle := oneSidedComplexity_mono w (Nat.le_add_right m 1)
  have hne : InfiniteWord.oneSidedComplexity w (m + 1) ≠ InfiniteWord.oneSidedComplexity w m := by
    intro heq
    exact h (InfiniteWord.eventually_periodic_of_oneSidedComplexity_succ_eq w heq)
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- Exercise L300–302: if `p_w(n) = n + 1` holds for infinitely many `n`, then `w` is Sturmian. -/
theorem isSturmian_of_frequently_eq_succ [Finite α] {w : ℕ → α}
    (h : ∀ N : ℕ, ∃ n ≥ N, InfiniteWord.oneSidedComplexity w n = n + 1) :
    IsSturmian w := by
  have hnotep : ¬ InfiniteWord.IsEventuallyPeriodicOneSided w := by
    intro hev
    obtain ⟨M, hM⟩ := ((morse_hedlund_tfae w).out 1 2).mp hev
    obtain ⟨n, hnM, hne⟩ := h M
    have hle := hM n
    omega
  have hstrict := oneSidedComplexity_strictMono_of_not_eventuallyPeriodic hnotep
  have hstep : ∀ d m : ℕ,
      InfiniteWord.oneSidedComplexity w m + d ≤ InfiniteWord.oneSidedComplexity w (m + d) := by
    intro d
    induction d with
    | zero => intro m; simp
    | succ d ih =>
      intro m
      have h1 := ih m
      have h2 : InfiniteWord.oneSidedComplexity w (m + d) <
          InfiniteWord.oneSidedComplexity w (m + (d + 1)) := hstrict (by omega)
      omega
  rw [isSturmian_iff]
  intro m
  have hge := complexity_ge_succ_of_not_eventuallyPeriodic hnotep m
  obtain ⟨n, hnm, hn⟩ := h m
  have hinc := hstep (n - m) m
  rw [Nat.add_sub_of_le hnm, hn] at hinc
  omega

end MorseHedlund

/-! ### 5. Basic Properties of Sturmian Words (Proposition `prop:basics` and Exercise L334) -/

section SturmianBasics

variable {α : Type*}

/-- Proposition `prop:basics` (i): every Sturmian word is binary (`p_w(1) = 2`). -/
theorem IsSturmian.isDAry_two {w : ℕ → α} (hw : IsSturmian w) : IsDAry 2 w :=
  isDAry_iff.mpr (isSturmian_iff.mp hw 1)

/-- Every Sturmian word is not eventually periodic. -/
theorem IsSturmian.not_eventuallyPeriodic [Finite α] {w : ℕ → α} (hw : IsSturmian w) :
    ¬ InfiniteWord.IsEventuallyPeriodicOneSided w := by
  intro hev
  obtain ⟨n, hn⟩ := ((morse_hedlund_tfae w).out 1 3).mp hev
  have hst := isSturmian_iff.mp hw n
  omega

/-- Proposition `prop:basics` (ii): every Sturmian word is recurrent. -/
theorem IsSturmian.isRecurrent [Finite α] {w : ℕ → α} (hw : IsSturmian w) :
    InfiniteWord.IsRecurrentOneSided w := by
  intro u hu N
  by_contra! hno
  let w' := shiftWord N w
  have huL : u ∈ InfiniteWord.oneSidedLanguageOfLength w u.length :=
    mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hu, rfl⟩
  have huNot : u ∉ InfiniteWord.oneSidedLanguageOfLength w' u.length := by
    rintro ⟨i, hi⟩
    rw [infSlice_shiftWord] at hi
    exact hno (i + N) (Nat.le_add_left N i) hi
  have hssub : InfiniteWord.oneSidedLanguageOfLength w' u.length ⊂
      InfiniteWord.oneSidedLanguageOfLength w u.length :=
    ⟨oneSidedLanguageOfLength_shiftWord_subset N w u.length, fun hsup ↦ huNot (hsup huL)⟩
  have hlt : InfiniteWord.oneSidedComplexity w' u.length <
      InfiniteWord.oneSidedComplexity w u.length :=
    Set.ncard_lt_ncard hssub (InfiniteWord.oneSidedLanguageOfLength_finite w u.length)
  have hle : InfiniteWord.oneSidedComplexity w' u.length ≤ u.length := by
    rw [isSturmian_iff.mp hw u.length] at hlt
    omega
  have hev' : InfiniteWord.IsEventuallyPeriodicOneSided w' :=
    (InfiniteWord.morse_hedlund_oneSided w' ⟨u.length, hle⟩).1
  exact hw.not_eventuallyPeriodic ((isEventuallyPeriodic_shiftWord_iff N w).mp hev')

/-- Proposition `prop:basics` (iii): every left shift `S^k(w)` of a Sturmian word is Sturmian. -/
theorem IsSturmian.shiftWord [Finite α] {w : ℕ → α} (hw : IsSturmian w) (k : ℕ) :
    IsSturmian (shiftWord k w) := by
  rw [isSturmian_iff]
  intro n
  rw [oneSidedComplexity_shiftWord_eq_of_recurrent hw.isRecurrent k n]
  exact isSturmian_iff.mp hw n

/-- Proposition `prop:basics` (iv): for every length `n`, a Sturmian word admits a unique
right-special factor of length `n`. -/
theorem IsSturmian.existsUnique_rightSpecial [Finite α] {w : ℕ → α} (hw : IsSturmian w) (n : ℕ) :
    ∃! u : List α, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsRightSpecial w u := by
  have hcard : {u ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsRightSpecial w u}.ncard = 1 := by
    rw [← oneSidedComplexity_sub_eq_ncard_rightSpecial hw.isDAry_two n,
      isSturmian_iff.mp hw (n + 1), isSturmian_iff.mp hw n]
    omega
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hcard
  refine ⟨u, ?_, fun v hv ↦ ?_⟩
  · have hmem : u ∈ ({u} : Set (List α)) := Set.mem_singleton u
    rw [← hu] at hmem
    exact hmem
  · have hmem : v ∈ {x ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsRightSpecial w x} := hv
    rw [hu, Set.mem_singleton_iff] at hmem
    exact hmem

/-- Exercise L334–336: for every length `n`, a Sturmian word admits a unique left-special factor
of length `n`. -/
theorem IsSturmian.existsUnique_leftSpecial [Finite α] {w : ℕ → α} (hw : IsSturmian w) (n : ℕ) :
    ∃! v : List α, v ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsLeftSpecial w v := by
  have hcard : {v ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsLeftSpecial w v}.ncard = 1 := by
    rw [← oneSidedComplexity_sub_eq_ncard_leftSpecial hw.isRecurrent hw.isDAry_two n,
      isSturmian_iff.mp hw (n + 1), isSturmian_iff.mp hw n]
    omega
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hcard
  refine ⟨v, ?_, fun u hu ↦ ?_⟩
  · have hmem : v ∈ ({v} : Set (List α)) := Set.mem_singleton v
    rw [← hv] at hmem
    exact hmem
  · have hmem : u ∈ {x ∈ InfiniteWord.oneSidedLanguageOfLength w n | IsLeftSpecial w x} := hu
    rw [hv, Set.mem_singleton_iff] at hmem
    exact hmem

end SturmianBasics

end Papers.arxiv_2603_07816
