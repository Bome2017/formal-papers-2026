module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Adiesha Liyanage, Braeden
   Sopp, Binhai Zhu, "Computing Maximal Repeating Subsequences in a String", arXiv:2601.12200,
   https://arxiv.org/abs/2601.12200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Count

/-!
# Core Definitions and Preliminaries for Maximal Repeating Subsequences

This module formalizes the foundational string definitions, subsequence operations, and preliminary
results from Section 2, Lemma 3.1, and Section 4.1 of Mingyang Gong, Adiesha Liyanage, Braeden
Sopp, and Binhai Zhu, *"Computing Maximal Repeating Subsequences in a String"* (`arXiv:2601.12200`).

## Main definitions

- `slice`: half-open substring `S[a, b)`.
- `repeatList`: `k`-fold concatenation `X^k`.
- `IsCommonSubseq`, `IsMaximalCommonSubseq`, `IsCommonSubseqFamily`, `IsMaximalCommonSubseqFamily`:
  common and maximal common subsequences for two strings and for a `k`-family of strings.
- `IsSquareSubseq`, `IsMaximalSquareSubseq`, `IsRightExtendable`, `IsLeftExtendable`,
  `IsInnerExtendable`: Section 2.2 square subsequence definitions (`def01`).
- `Alignment`: Definition 4.1 order-preserving character-matching injection.
- `IsKRepeating`, `IsMaximalKRepeating`: Definitions 4.2–4.3 (`def:krepsubsequence`,
  `def:maximalkrepsubsequence`).
- `occPositions`, `greedyMatchEnd`, `leftmostAnchor`, `nextPt`, `prevPt`: occurrence lists,
  leftmost anchors (`def02`), and `Next`/`Prev` pointers.
- `IsSigmaStart`, `IsSigmaSplitPoint`: Definitions 4.4–4.5 (`def:sigmastart`,
  `def:sigmasplitpoint`).

## Main results

- `observation_2_1_augment_commonSubseq`: Observation 2.1 (`obser00`).
- `isMaximalSquareSubseq_iff_not_extendable`: Section 2.2 characterization (L185).
- `observation_2_2_exists_maximalSquareSubseq_count`: Observation 2.2 (`obser01`).
- `lemma_3_1_sublist_double_iff`: Lemma 3.1 (`lemma01`) and its `k`-fold generalization
  `sublist_repeatList_iff`.
- `sublist_iff_nonempty_alignment`: Definition 4.1 equivalence.
- `observation_4_1_prefix_suffix_extend`: Observation 4.1 (`obs:prefix-suffix-extend`).
-/

public section

namespace Papers.arxiv_2601_12200

open scoped List

section SliceAndRepeat

variable {α : Type*}

/-- Half-open substring `S[a, b)` (0-indexed); empty when `b ≤ a`. -/
@[expose] def slice (S : List α) (a b : ℕ) : List α :=
  (S.drop a).take (b - a)

@[simp]
theorem slice_self (S : List α) (a : ℕ) : slice S a a = [] := by
  simp [slice]

theorem slice_eq_nil_of_le (S : List α) {a b : ℕ} (h : b ≤ a) : slice S a b = [] := by
  simp [slice, Nat.sub_eq_zero_of_le h]

theorem slice_zero_length (S : List α) : slice S 0 S.length = S := by
  simp [slice]

@[simp]
theorem slice_zero (S : List α) (b : ℕ) : slice S 0 b = S.take b := by
  simp [slice]

theorem slice_length_end (S : List α) (a : ℕ) : slice S a S.length = S.drop a := by
  simp [slice]

theorem length_slice (S : List α) (a b : ℕ) :
    (slice S a b).length = min (b - a) (S.length - a) := by
  simp [slice]

theorem length_slice_of_le (S : List α) {a b : ℕ} (hb : b ≤ S.length) :
    (slice S a b).length = b - a := by
  rw [length_slice]
  omega

theorem slice_append_slice (S : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    slice S a b ++ slice S b c = slice S a c := by
  unfold slice
  have h1 : S.drop b = (S.drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [h1]
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h2, List.take_add]

theorem slice_sublist_of_le (S : List α) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) : slice S a₂ b₂ <+ slice S a₁ b₁ := by
  by_cases h : b₂ ≤ a₂
  · rw [slice_eq_nil_of_le S h]
    exact List.nil_sublist _
  · have ha₂b₂ : a₂ ≤ b₂ := by omega
    have hsplit1 : slice S a₁ b₁ = slice S a₁ a₂ ++ slice S a₂ b₁ :=
      (slice_append_slice S ha (le_trans ha₂b₂ hb)).symm
    have hsplit2 : slice S a₂ b₁ = slice S a₂ b₂ ++ slice S b₂ b₁ :=
      (slice_append_slice S ha₂b₂ hb).symm
    rw [hsplit1, hsplit2]
    exact (List.sublist_append_left (slice S a₂ b₂) _).trans
      (List.sublist_append_right _ _)

theorem slice_sublist_self (S : List α) (a b : ℕ) : slice S a b <+ S := by
  have h1 : slice S a b <+ S.drop a := List.take_sublist _ _
  exact h1.trans (List.drop_sublist _ _)

theorem slice_succ_right (S : List α) {a b : ℕ} (hab : a ≤ b) (hb : b < S.length) :
    slice S a (b + 1) = slice S a b ++ [S[b]] := by
  rw [← slice_append_slice S hab (Nat.le_succ b)]
  congr 1
  unfold slice
  have h1 : b + 1 - b = 1 := by omega
  rw [h1]
  exact List.take_one_drop_eq_of_lt_length hb

theorem slice_cons_left (S : List α) {a b : ℕ} (hab : a < b) (ha : a < S.length) :
    slice S a b = S[a] :: slice S (a + 1) b := by
  have h : slice S a b = slice S a (a + 1) ++ slice S (a + 1) b :=
    (slice_append_slice S (Nat.le_succ a) hab).symm
  rw [h, slice_succ_right S le_rfl ha, slice_self, List.nil_append, List.singleton_append]

theorem getElem_slice (S : List α) {a b k : ℕ} (hk : k < (slice S a b).length) :
    (slice S a b)[k] = S[a + k]'(by rw [length_slice] at hk; omega) := by
  simp [slice]

theorem mem_slice_iff (S : List α) {a b : ℕ} {x : α} :
    x ∈ slice S a b ↔ ∃ i, a ≤ i ∧ i < b ∧ ∃ hi : i < S.length, S[i] = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [getElem_slice]
    rw [length_slice] at hk
    exact ⟨a + k, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, hai, hib, hi, rfl⟩
    refine ⟨i - a, ?_, ?_⟩
    · rw [length_slice]; omega
    · rw [getElem_slice]
      congr 1
      omega

theorem reverse_slice (S : List α) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ S.length) :
    (slice S a b).reverse = slice (S.take b).reverse 0 (b - a) := by
  rw [slice_zero]
  have h1 : S.take b = S.take a ++ slice S a b := by
    rw [← slice_zero, ← slice_zero, slice_append_slice S (Nat.zero_le a) hab]
  rw [h1, List.reverse_append]
  exact (List.take_left' (by rw [List.length_reverse, length_slice_of_le S hb])).symm

theorem slice_append_right (U V : List α) (a b : ℕ) :
    slice (U ++ V) (U.length + a) (U.length + b) = slice V a b := by
  unfold slice
  rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right U.length a), List.nil_append,
    Nat.add_sub_cancel_left]
  have hsub : U.length + b - (U.length + a) = b - a := by omega
  rw [hsub]

theorem slice_append_right_of_le (U V : List α) {a b : ℕ} (ha : U.length ≤ a) :
    slice (U ++ V) a b = slice V (a - U.length) (b - U.length) := by
  unfold slice
  rw [List.drop_append, List.drop_eq_nil_of_le ha, List.nil_append]
  have hsub : b - a = b - U.length - (a - U.length) := by omega
  rw [hsub]

theorem slice_append_left (U V : List α) {a b : ℕ} (hb : b ≤ U.length) :
    slice (U ++ V) a b = slice U a b := by
  unfold slice
  rw [List.drop_append]
  by_cases ha : a ≤ U.length
  · rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · rw [Nat.sub_eq_zero_of_le (by omega), List.take_zero, List.take_zero]

/-- `k`-fold concatenation `X^k` of a list `X`. -/
@[expose] def repeatList (k : ℕ) (X : List α) : List α :=
  (List.replicate k X).flatten

@[simp]
theorem repeatList_zero (X : List α) : repeatList 0 X = [] := rfl

theorem repeatList_one (X : List α) : repeatList 1 X = X := by
  simp [repeatList]

@[simp]
theorem repeatList_succ (k : ℕ) (X : List α) :
    repeatList (k + 1) X = X ++ repeatList k X := by
  simp [repeatList, List.replicate_succ]

theorem repeatList_two (X : List α) : repeatList 2 X = X ++ X := by
  simp [repeatList]

theorem repeatList_add (m n : ℕ) (X : List α) :
    repeatList (m + n) X = repeatList m X ++ repeatList n X := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih, List.append_assoc]

theorem repeatList_succ_right (m : ℕ) (X : List α) :
    repeatList (m + 1) X = repeatList m X ++ X := by
  rw [repeatList_add, repeatList_one]

theorem repeatList_nil (k : ℕ) : repeatList k ([] : List α) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatList_succ, List.nil_append, ih]

theorem repeatList_replicate (k r : ℕ) (σ : α) :
    repeatList k (List.replicate r σ) = List.replicate (k * r) σ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [repeatList_succ, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]

theorem count_repeatList [DecidableEq α] (m : ℕ) (X : List α) (σ : α) :
    (repeatList m X).count σ = m * X.count σ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [repeatList_succ, List.count_append, ih, Nat.succ_mul, Nat.add_comm]

@[simp]
theorem length_repeatList (k : ℕ) (X : List α) :
    (repeatList k X).length = k * X.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem repeatList_singleton (k : ℕ) (a : α) :
    repeatList k [a] = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, List.replicate_succ]

theorem repeatList_sublist_of_sublist {k : ℕ} {X Y : List α} (h : X <+ Y) :
    repeatList k X <+ repeatList k Y := by
  induction k with
  | zero => exact List.Sublist.slnil
  | succ k ih =>
    rw [repeatList_succ, repeatList_succ]
    exact h.append ih

theorem sublist_of_repeatList_sublist {k : ℕ} (hk : 0 < k) {X Y : List α}
    (h : repeatList k X <+ repeatList k Y) : X <+ Y := by
  have hgen : ∀ m : ℕ, 0 < m → ∀ L : List α, repeatList m X <+ L →
      L <+ repeatList m Y → X <+ Y := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ L hXL hLY
      rw [repeatList_succ] at hLY
      have hXY : repeatList (m + 1) X <+ Y ++ repeatList m Y := hXL.trans hLY
      rcases List.sublist_append_iff.mp hXY with ⟨U, V, hUV, hUY, hVm⟩
      by_cases hU : X.length ≤ U.length
      · have hXU : X <+ U := by
          have hpref : X <+: repeatList (m + 1) X := by
            rw [repeatList_succ]; exact List.prefix_append X _
          rw [hUV] at hpref
          rcases hpref with ⟨t, ht⟩
          have htake := congrArg (List.take X.length) ht
          rw [List.take_left, List.take_append_of_le_length hU] at htake
          rw [htake]
          exact List.take_sublist _ _
        exact hXU.trans hUY
      · have hlen : (repeatList (m + 1) X).length = U.length + V.length := by
          rw [← List.length_append, ← hUV]
        rw [length_repeatList] at hlen
        have hVlen : m * X.length ≤ V.length := by
          have : (m + 1) * X.length = X.length + m * X.length := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have h0 : X.length = U.length + V.length := by simpa using hlen
          have hVm0 : V = [] := by simpa using hVm
          rw [hVm0, List.length_nil] at h0
          omega
        · have hdrop : repeatList m X <+ V := by
            have h1 : (repeatList (m + 1) X).drop (U.length + V.length - m * X.length) =
                repeatList m X := by
              rw [← hlen]
              have hsub : (m + 1) * X.length - m * X.length = X.length := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hsub, repeatList_succ, List.drop_left]
            rw [← h1, hUV, List.drop_append]
            have hge : U.length ≤ U.length + V.length - m * X.length := by omega
            rw [List.drop_eq_nil_of_le hge, List.nil_append]
            exact List.drop_sublist _ _
          exact ih hm V hdrop hVm
  exact hgen k hk (repeatList k X) (List.Sublist.refl _) h

/-- Generalized Lemma 3.1: for `k > 0`, `X` is a subsequence of `Y` iff `X^k` is a subsequence
of `Y^k`. -/
theorem sublist_repeatList_iff {k : ℕ} (hk : 0 < k) (X Y : List α) :
    X <+ Y ↔ repeatList k X <+ repeatList k Y :=
  ⟨repeatList_sublist_of_sublist, sublist_of_repeatList_sublist hk⟩

/-- Lemma 3.1 (`lemma01`): `Y` is a subsequence of `Z` if and only if `YY` is a subsequence of
`ZZ`. -/
theorem lemma_3_1_sublist_double_iff (Y Z : List α) :
    Y <+ Z ↔ Y ++ Y <+ Z ++ Z := by
  simpa [repeatList_two] using sublist_repeatList_iff (k := 2) (by decide) Y Z

end SliceAndRepeat

section CommonAndSquareSubseq

variable {α : Type*}

/-- `C` is a common subsequence of two strings `S` and `T`. -/
@[expose] def IsCommonSubseq (S T C : List α) : Prop :=
  C <+ S ∧ C <+ T

/-- `C` is a maximal common subsequence of `S` and `T`. -/
@[expose] def IsMaximalCommonSubseq (S T C : List α) : Prop :=
  IsCommonSubseq S T C ∧ ∀ C', IsCommonSubseq S T C' → C <+ C' → C' = C

/-- `C` is a common subsequence of a `k`-tuple of strings `S`. -/
@[expose] def IsCommonSubseqFamily {k : ℕ} (S : Fin k → List α) (C : List α) : Prop :=
  ∀ j, C <+ S j

/-- `C` is a maximal common subsequence of a `k`-tuple of strings `S`. -/
@[expose] def IsMaximalCommonSubseqFamily {k : ℕ} (S : Fin k → List α) (C : List α) : Prop :=
  IsCommonSubseqFamily S C ∧ ∀ C', IsCommonSubseqFamily S C' → C <+ C' → C' = C

theorem isMaximalCommonSubseqFamily_fin2_iff (S T C : List α) :
    IsMaximalCommonSubseqFamily ![S, T] C ↔ IsMaximalCommonSubseq S T C := by
  constructor
  · rintro ⟨hC, hmax⟩
    refine ⟨⟨hC 0, hC 1⟩, fun C' hC' hCC' ↦ hmax C' (fun j ↦ ?_) hCC'⟩
    match j with
    | ⟨0, _⟩ => exact hC'.1
    | ⟨1, _⟩ => exact hC'.2
  · rintro ⟨⟨hCS, hCT⟩, hmax⟩
    refine ⟨fun j ↦ ?_, fun C' hC' hCC' ↦ hmax C' ⟨hC' 0, hC' 1⟩ hCC'⟩
    match j with
    | ⟨0, _⟩ => exact hCS
    | ⟨1, _⟩ => exact hCT

/-- Every common subsequence of a nonempty family of strings can be augmented into a maximal
common subsequence. -/
theorem exists_isMaximalCommonSubseqFamily_of_common {k : ℕ} (hk : 0 < k)
    (S : Fin k → List α) {C : List α} (hC : IsCommonSubseqFamily S C) :
    ∃ C', IsMaximalCommonSubseqFamily S C' ∧ C <+ C' := by
  classical
  have hlen : C.length ≤ (S ⟨0, hk⟩).length := (hC ⟨0, hk⟩).length_le
  suffices ∀ d : ℕ, ∀ X : List α, IsCommonSubseqFamily S X →
      (S ⟨0, hk⟩).length - X.length ≤ d →
      ∃ C', IsMaximalCommonSubseqFamily S C' ∧ X <+ C' from
    this ((S ⟨0, hk⟩).length - C.length) C hC le_rfl
  intro d
  induction d with
  | zero =>
    intro X hX hd
    refine ⟨X, ⟨hX, fun Y hY hXY ↦ ?_⟩, List.Sublist.refl _⟩
    have hYlen : Y.length ≤ (S ⟨0, hk⟩).length := (hY ⟨0, hk⟩).length_le
    have hXlen : (S ⟨0, hk⟩).length ≤ X.length := by omega
    exact (hXY.eq_of_length (le_antisymm hXY.length_le (le_trans hYlen hXlen))).symm
  | succ d ih =>
    intro X hX hd
    by_cases hmax : ∀ Y, IsCommonSubseqFamily S Y → X <+ Y → Y = X
    · exact ⟨X, ⟨hX, hmax⟩, List.Sublist.refl _⟩
    · push Not at hmax
      rcases hmax with ⟨Y, hY, hXY, hne⟩
      have hlt : X.length < Y.length := by
        rcases Nat.lt_or_eq_of_le hXY.length_le with h | h
        · exact h
        · exact absurd (hXY.eq_of_length h) (Ne.symm hne)
      have hYlen : Y.length ≤ (S ⟨0, hk⟩).length := (hY ⟨0, hk⟩).length_le
      rcases ih Y hY (by omega) with ⟨C', hC'max, hYC'⟩
      exact ⟨C', hC'max, hXY.trans hYC'⟩

/-- Observation 2.1 (`obser00`): any common subsequence `C` of `S` and `T` is either maximal or
can be augmented into a maximal common subsequence `C'` properly containing `C`. -/
theorem observation_2_1_augment_commonSubseq (S T C : List α) (hC : IsCommonSubseq S T C) :
    IsMaximalCommonSubseq S T C ∨
      ∃ C', IsMaximalCommonSubseq S T C' ∧ C <+ C' ∧ C ≠ C' := by
  have hfam : IsCommonSubseqFamily ![S, T] C := by
    intro j
    match j with
    | ⟨0, _⟩ => exact hC.1
    | ⟨1, _⟩ => exact hC.2
  rcases exists_isMaximalCommonSubseqFamily_of_common (k := 2) (by decide) ![S, T] hfam with
    ⟨C', hmax, hCC'⟩
  rw [isMaximalCommonSubseqFamily_fin2_iff] at hmax
  by_cases heq : C = C'
  · left; rwa [heq]
  · right; exact ⟨C', hmax, hCC', heq⟩

/-- Single-character insertion helper: if `X <+ Z` and `X ≠ Z`, then some single-character
insertion into `X` lies between `X` and `Z`. -/
theorem exists_single_insert_sublist {X Z : List α} (hXZ : X <+ Z) (hne : X ≠ Z) :
    ∃ (y : α) (X₁ X₂ : List α), X = X₁ ++ X₂ ∧ X₁ ++ [y] ++ X₂ <+ Z := by
  induction hXZ with
  | slnil => exact absurd rfl hne
  | @cons l₁ l₂ a h _ =>
    exact ⟨a, [], l₁, rfl, List.Sublist.cons_cons a h⟩
  | @cons_cons l₁ l₂ a h ih =>
    have hne' : l₁ ≠ l₂ := fun heq ↦ hne (heq ▸ rfl)
    rcases ih hne' with ⟨y, X₁, X₂, rfl, hsub⟩
    exact ⟨y, a :: X₁, X₂, rfl, List.Sublist.cons_cons a hsub⟩

/-- `X` is a square subsequence of `S` if `X = Y ++ Y` and `X <+ S`. -/
@[expose] def IsSquareSubseq (S X : List α) : Prop :=
  ∃ Y, X = Y ++ Y ∧ X <+ S

/-- `B` is a maximal square subsequence of `S`. -/
@[expose] def IsMaximalSquareSubseq (S B : List α) : Prop :=
  IsSquareSubseq S B ∧ ∀ C, IsSquareSubseq S C → B <+ C → C = B

/-- Definition 2.1 (`def01`): `Y ++ Y` is right-extendable in `S`. -/
@[expose] def IsRightExtendable (S Y : List α) : Prop :=
  ∃ y : α, (Y ++ [y]) ++ (Y ++ [y]) <+ S

/-- Definition 2.1 (`def01`): `Y ++ Y` is left-extendable in `S`. -/
@[expose] def IsLeftExtendable (S Y : List α) : Prop :=
  ∃ y : α, (y :: Y) ++ (y :: Y) <+ S

/-- Definition 2.1 (`def01`): `Y ++ Y` is inner-extendable in `S`. -/
@[expose] def IsInnerExtendable (S Y : List α) : Prop :=
  ∃ (y : α) (Y₁ Y₂ : List α),
    Y = Y₁ ++ Y₂ ∧ Y₁ ≠ [] ∧ Y₂ ≠ [] ∧
      (Y₁ ++ [y] ++ Y₂) ++ (Y₁ ++ [y] ++ Y₂) <+ S

/-- Section 2.2 characterization (L185): a square subsequence `Y ++ Y` of `S` is maximal if and
only if it is not right-, left-, or inner-extendable. -/
theorem isMaximalSquareSubseq_iff_not_extendable {S Y : List α} (hY : Y ++ Y <+ S) :
    IsMaximalSquareSubseq S (Y ++ Y) ↔
      ¬ IsRightExtendable S Y ∧ ¬ IsLeftExtendable S Y ∧ ¬ IsInnerExtendable S Y := by
  constructor
  · rintro ⟨_, hmax⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hsub : Y ++ Y <+ (Y ++ [y]) ++ (Y ++ [y]) :=
        (lemma_3_1_sublist_double_iff Y (Y ++ [y])).mp (List.sublist_append_left Y [y])
      have heq := hmax _ ⟨Y ++ [y], rfl, hy⟩ hsub
      have hlen := congrArg List.length heq
      simp at hlen
      omega
    · rintro ⟨y, hy⟩
      have hsub : Y ++ Y <+ (y :: Y) ++ (y :: Y) :=
        (lemma_3_1_sublist_double_iff Y (y :: Y)).mp (List.sublist_cons_self y Y)
      have heq := hmax _ ⟨y :: Y, rfl, hy⟩ hsub
      have hlen := congrArg List.length heq
      simp at hlen
      omega
    · rintro ⟨y, Y₁, Y₂, rfl, _, _, hy⟩
      have h1 : Y₁ ++ Y₂ <+ Y₁ ++ [y] ++ Y₂ := by
        rw [List.append_assoc]
        exact List.Sublist.append (List.Sublist.refl Y₁) (List.sublist_cons_self y Y₂)
      have hsub := (lemma_3_1_sublist_double_iff _ _).mp h1
      have heq := hmax _ ⟨Y₁ ++ [y] ++ Y₂, rfl, hy⟩ hsub
      have hlen := congrArg List.length heq
      simp at hlen
      omega
  · rintro ⟨hnr, hnl, hni⟩
    refine ⟨⟨Y, rfl, hY⟩, fun C hC hsub ↦ ?_⟩
    rcases hC with ⟨Z, rfl, hZS⟩
    have hYZ : Y <+ Z := (lemma_3_1_sublist_double_iff Y Z).mpr hsub
    by_cases heq : Y = Z
    · rw [heq]
    · exfalso
      rcases exists_single_insert_sublist hYZ heq with ⟨y, Y₁, Y₂, rfl, hins⟩
      have hsq : (Y₁ ++ [y] ++ Y₂) ++ (Y₁ ++ [y] ++ Y₂) <+ S :=
        ((lemma_3_1_sublist_double_iff _ _).mp hins).trans hZS
      by_cases h1 : Y₁ = []
      · subst h1
        exact hnl ⟨y, by simpa using hsq⟩
      · by_cases h2 : Y₂ = []
        · subst h2
          exact hnr ⟨y, by simpa using hsq⟩
        · exact hni ⟨y, Y₁, Y₂, rfl, h1, h2, hsq⟩

/-- Every square subsequence of `S` can be extended to a maximal square subsequence of `S`. -/
theorem exists_isMaximalSquareSubseq_of_square (S : List α) {X : List α}
    (hX : IsSquareSubseq S X) :
    ∃ B, IsMaximalSquareSubseq S B ∧ X <+ B := by
  classical
  suffices ∀ d : ℕ, ∀ A : List α, IsSquareSubseq S A → S.length - A.length ≤ d →
      ∃ B, IsMaximalSquareSubseq S B ∧ A <+ B from
    this (S.length - X.length) X hX le_rfl
  intro d
  induction d with
  | zero =>
    intro A hA hd
    refine ⟨A, ⟨hA, fun C hC hAC ↦ ?_⟩, List.Sublist.refl _⟩
    rcases hC with ⟨Z, rfl, hZS⟩
    have hClen : (Z ++ Z).length ≤ S.length := hZS.length_le
    have hAlen : S.length ≤ A.length := by omega
    exact (hAC.eq_of_length (le_antisymm hAC.length_le (le_trans hClen hAlen))).symm
  | succ d ih =>
    intro A hA hd
    by_cases hmax : ∀ C, IsSquareSubseq S C → A <+ C → C = A
    · exact ⟨A, ⟨hA, hmax⟩, List.Sublist.refl _⟩
    · push Not at hmax
      rcases hmax with ⟨C, hC, hAC, hne⟩
      have hlt : A.length < C.length := by
        rcases Nat.lt_or_eq_of_le hAC.length_le with h | h
        · exact h
        · exact absurd (hAC.eq_of_length h) (Ne.symm hne)
      rcases hC with ⟨Z, rfl, hZS⟩
      have hClen : (Z ++ Z).length ≤ S.length := hZS.length_le
      rcases ih (Z ++ Z) ⟨Z, rfl, hZS⟩ (by omega) with ⟨B, hBmax, hCB⟩
      exact ⟨B, hBmax, hAC.trans hCB⟩

theorem replicate_count_sublist [DecidableEq α] (S : List α) (σ : α) :
    List.replicate (S.count σ) σ <+ S := by
  induction S with
  | nil => simp
  | cons a S ih =>
    by_cases h : a = σ
    · subst h
      rw [List.count_cons_self, List.replicate_succ]
      exact List.Sublist.cons_cons a ih
    · rw [List.count_cons_of_ne h]
      exact List.Sublist.cons a ih

theorem replicate_sublist_iff_le_count [DecidableEq α] (S : List α) (σ : α) (m : ℕ) :
    List.replicate m σ <+ S ↔ m ≤ S.count σ := by
  constructor
  · intro h
    have hc := h.count_le σ
    simpa [List.count_replicate] using hc
  · intro hm
    exact (List.replicate_sublist_replicate σ |>.mpr hm).trans (replicate_count_sublist S σ)

/-- Observation 2.2 (`obser01`): if a letter `σ` appears `ℓ` times in `S`, then there exists a
maximal square subsequence of `S` containing `2 * (ℓ / 2)` copies of `σ`. -/
theorem observation_2_2_exists_maximalSquareSubseq_count [DecidableEq α]
    (S : List α) (σ : α) :
    ∃ X, IsMaximalSquareSubseq S X ∧
      List.replicate (2 * (S.count σ / 2)) σ <+ X ∧
      X.count σ = 2 * (S.count σ / 2) := by
  set e := S.count σ / 2
  have hrep : List.replicate (2 * e) σ <+ S :=
    (replicate_sublist_iff_le_count S σ (2 * e)).mpr (Nat.mul_div_le _ 2)
  have hsq : IsSquareSubseq S (List.replicate (2 * e) σ) := by
    refine ⟨List.replicate e σ, ?_, hrep⟩
    rw [← List.replicate_add, Nat.two_mul]
  rcases exists_isMaximalSquareSubseq_of_square S hsq with ⟨X, hXmax, hsub⟩
  refine ⟨X, hXmax, hsub, ?_⟩
  rcases hXmax.1 with ⟨Z, rfl, hZS⟩
  have h1 : 2 * e ≤ (Z ++ Z).count σ := (replicate_sublist_iff_le_count _ σ _).mp hsub
  have h2 : (Z ++ Z).count σ ≤ S.count σ := hZS.count_le σ
  rw [List.count_append] at h1 h2 ⊢
  omega

end CommonAndSquareSubseq

section KRepeatingAndAlignment

variable {α : Type*}

/-- Definition 4.1 (alignment): an order-preserving injection from indices of `A` to indices of
`S` matching characters. -/
@[ext]
structure Alignment (A S : List α) where
  /-- Strictly increasing map from indices of `A` to indices of `S`. -/
  toFun : Fin A.length → Fin S.length
  /-- Order preservation (which implies injectivity). -/
  strictMono : StrictMono toFun
  /-- Every index of `A` maps to an index of `S` holding the same character. -/
  char_eq : ∀ i : Fin A.length, A[i] = S[toFun i]

/-- Every alignment is one-to-one (injective). -/
theorem Alignment.injective {A S : List α} (φ : Alignment A S) :
    Function.Injective φ.toFun :=
  φ.strictMono.injective

/-- Definition 4.1 characterization: `A` is a subsequence of `S` if and only if there exists an
alignment of `A` on `S`. -/
theorem sublist_iff_nonempty_alignment (A S : List α) :
    A <+ S ↔ Nonempty (Alignment A S) := by
  constructor
  · intro h
    induction h with
    | slnil =>
      exact ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    | @cons a l₁ l₂ _ ih =>
      rcases ih with ⟨φ⟩
      refine ⟨⟨fun i ↦ (φ.toFun i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (φ.strictMono hij),
        fun i ↦ ?_⟩⟩
      simpa using φ.char_eq i
    | @cons_cons l₁ l₂ a _ ih =>
      rcases ih with ⟨φ⟩
      refine ⟨⟨Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun i ↦ (φ.toFun i).succ), ?_, ?_⟩⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun hij ↦ absurd hij (lt_irrefl _)) (fun j' _ ↦ Fin.succ_pos _) j
        · refine Fin.cases (fun hij ↦ absurd hij (not_lt_of_ge (Fin.zero_le _)))
            (fun j' hij ↦ Fin.succ_lt_succ_iff.mpr (φ.strictMono (Fin.succ_lt_succ_iff.mp hij))) j
      · intro i
        refine Fin.cases rfl (fun i' ↦ ?_) i
        simpa using φ.char_eq i'
  · rintro ⟨φ⟩
    have hcons_get : ∀ {x : α} {L : List α} {k : ℕ} (hk : k < L.length + 1) (hpos : 0 < k),
        (x :: L)[k] = L[k - 1]'(by omega) := by
      intro x L k hk hpos
      cases k with
      | zero => omega
      | succ n => rfl
    induction S generalizing A with
    | nil =>
      cases A with
      | nil => exact List.Sublist.slnil
      | cons a l => exact Fin.elim0 (φ.toFun ⟨0, Nat.zero_lt_succ _⟩)
    | cons s S ih =>
      cases A with
      | nil => exact List.nil_sublist _
      | cons a l =>
        by_cases h0 : (φ.toFun ⟨0, Nat.zero_lt_succ _⟩).val = 0
        · have has : a = s := by
            have h := φ.char_eq ⟨0, Nat.zero_lt_succ _⟩
            have hzero : ∀ {k : ℕ} (hk : k < (s :: S).length), k = 0 → (s :: S)[k] = s := by
              rintro _ _ rfl; rfl
            exact h.trans (hzero _ h0)
          subst has
          refine List.Sublist.cons_cons a
            (ih l ⟨fun i ↦ ⟨(φ.toFun i.succ).val - 1, ?_⟩, ?_, ?_⟩)
          · have hlt : (φ.toFun i.succ).val < S.length + 1 := (φ.toFun i.succ).isLt
            have hgt : 0 < (φ.toFun i.succ).val := by
              have h := φ.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (l.length + 1)) <
                i.succ from Fin.succ_pos i)
              exact lt_of_eq_of_lt h0.symm h
            omega
          · intro i j hij
            have h1 := φ.strictMono (Fin.succ_lt_succ_iff.mpr hij)
            have hgt : 0 < (φ.toFun i.succ).val := by
              have h := φ.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (l.length + 1)) <
                i.succ from Fin.succ_pos i)
              exact lt_of_eq_of_lt h0.symm h
            change (φ.toFun i.succ).val - 1 < (φ.toFun j.succ).val - 1
            omega
          · intro i
            have h := φ.char_eq i.succ
            have hltS : (φ.toFun i.succ).val < S.length + 1 := (φ.toFun i.succ).isLt
            have hgt : 0 < (φ.toFun i.succ).val := by
              have hlt := φ.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (l.length + 1)) <
                i.succ from Fin.succ_pos i)
              exact lt_of_eq_of_lt h0.symm hlt
            simpa [hcons_get hltS hgt] using h
        · refine List.Sublist.cons s
            (ih (a :: l) ⟨fun i ↦ ⟨(φ.toFun i).val - 1, ?_⟩, ?_, ?_⟩)
          · have hlt : (φ.toFun i).val < S.length + 1 := (φ.toFun i).isLt
            have hpos : 0 < (φ.toFun i).val := by
              have hle : (φ.toFun ⟨0, Nat.zero_lt_succ _⟩).val ≤ (φ.toFun i).val :=
                φ.strictMono.monotone (Fin.zero_le i)
              omega
            omega
          · intro i j hij
            have h1 := φ.strictMono hij
            have hpos : 0 < (φ.toFun i).val := by
              have hle : (φ.toFun ⟨0, Nat.zero_lt_succ _⟩).val ≤ (φ.toFun i).val :=
                φ.strictMono.monotone (Fin.zero_le i)
              omega
            change (φ.toFun i).val - 1 < (φ.toFun j).val - 1
            omega
          · intro i
            have h := φ.char_eq i
            have hltS : (φ.toFun i).val < S.length + 1 := (φ.toFun i).isLt
            have hpos : 0 < (φ.toFun i).val := by
              have hle : (φ.toFun ⟨0, Nat.zero_lt_succ _⟩).val ≤ (φ.toFun i).val :=
                φ.strictMono.monotone (Fin.zero_le i)
              omega
            simpa [hcons_get hltS hpos] using h

/-- Definition 4.2 (`def:krepsubsequence`): `X` is a `k`-repeating subsequence of `S`
(`X ∈ kRep(S)`). -/
@[expose] def IsKRepeating (k : ℕ) (S X : List α) : Prop :=
  X <+ S ∧ repeatList k X <+ S

theorem isKRepeating_iff_of_pos {k : ℕ} (hk : 0 < k) (S X : List α) :
    IsKRepeating k S X ↔ repeatList k X <+ S := by
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    cases k with
    | zero => omega
    | succ k' =>
      rw [repeatList_succ] at h
      exact (List.sublist_append_left X _).trans h

/-- Definition 4.3 (`def:maximalkrepsubsequence`): `X` is a maximal `k`-repeating subsequence of
`S` (`X ∈ MkRep(S)`). -/
@[expose] def IsMaximalKRepeating (k : ℕ) (S X : List α) : Prop :=
  IsKRepeating k S X ∧ ∀ Y, IsKRepeating k S Y → X <+ Y → Y = X

theorem isMaximalSquareSubseq_iff_isMaximalKRepeating_two (S Y : List α) :
    IsMaximalSquareSubseq S (Y ++ Y) ↔ IsMaximalKRepeating 2 S Y := by
  constructor
  · rintro ⟨⟨Y', hY', hYS⟩, hmax⟩
    have hYY : Y ++ Y <+ S := hY' ▸ hYS
    refine ⟨(isKRepeating_iff_of_pos (by decide) S Y).mpr (by simpa [repeatList_two] using hYY),
      fun Z hZ hYZ ↦ ?_⟩
    have hZZ : Z ++ Z <+ S := by simpa [repeatList_two] using hZ.2
    have hsub : Y ++ Y <+ Z ++ Z := (lemma_3_1_sublist_double_iff Y Z).mp hYZ
    have heq := hmax (Z ++ Z) ⟨Z, rfl, hZZ⟩ hsub
    have hlen : Z.length = Y.length := by
      have h := congrArg List.length heq
      simp at h
      omega
    exact (hYZ.eq_of_length hlen.symm).symm
  · rintro ⟨hY, hmax⟩
    have hYY : Y ++ Y <+ S := by simpa [repeatList_two] using hY.2
    refine ⟨⟨Y, rfl, hYY⟩, fun C hC hsub ↦ ?_⟩
    rcases hC with ⟨Z, rfl, hZS⟩
    have hYZ : Y <+ Z := (lemma_3_1_sublist_double_iff Y Z).mpr hsub
    have hZk : IsKRepeating 2 S Z :=
      (isKRepeating_iff_of_pos (by decide) S Z).mpr (by simpa [repeatList_two] using hZS)
    rw [hmax Z hZk hYZ]

/-- Splitting a sublist of the form `A ++ B <+ L` into `L = U ++ V` with `A <+ U` and `B <+ V`. -/
theorem append_sublist_split {A B L : List α} (h : A ++ B <+ L) :
    ∃ U V, L = U ++ V ∧ A <+ U ∧ B <+ V := by
  induction A generalizing L with
  | nil => exact ⟨[], L, rfl, List.Sublist.slnil, h⟩
  | cons a A ih =>
    have hstep : ∀ M : List α, a :: (A ++ B) <+ M →
        ∃ U V, M = U ++ V ∧ a :: A <+ U ∧ B <+ V := by
      intro M hM
      induction M with
      | nil => cases hM
      | cons x M ihM =>
        cases hM with
        | cons _ h' =>
          rcases ihM h' with ⟨U, V, rfl, hAU, hBV⟩
          exact ⟨x :: U, V, rfl, List.Sublist.cons x hAU, hBV⟩
        | cons_cons _ h' =>
          rcases ih h' with ⟨U, V, rfl, hAU, hBV⟩
          exact ⟨a :: U, V, rfl, List.Sublist.cons_cons a hAU, hBV⟩
    exact hstep L h

/-- Observation 4.1 (`obs:prefix-suffix-extend`): if `A ++ [σ] ++ B <+ X'`, then `X'` decomposes
as `A' ++ [σ] ++ B'` with `A <+ A'` and `B <+ B'`. -/
theorem observation_4_1_prefix_suffix_extend (A B X' : List α) (σ : α)
    (h : A ++ [σ] ++ B <+ X') :
    ∃ A' B', X' = A' ++ [σ] ++ B' ∧ A <+ A' ∧ B <+ B' := by
  rw [List.append_assoc] at h
  rcases append_sublist_split h with ⟨U, V, hUV, hAU, hσBV⟩
  have hcons : σ :: B <+ V := by simpa using hσBV
  have hsplit : ∀ L : List α, σ :: B <+ L → ∃ L₁ L₂, L = L₁ ++ [σ] ++ L₂ ∧ B <+ L₂ := by
    intro L hL
    induction L with
    | nil => cases hL
    | cons x L ih =>
      cases hL with
      | cons _ h' =>
        rcases ih h' with ⟨L₁, L₂, rfl, hBL₂⟩
        exact ⟨x :: L₁, L₂, by simp [List.append_assoc], hBL₂⟩
      | cons_cons _ h' =>
        exact ⟨[], L, by simp, h'⟩
  rcases hsplit V hcons with ⟨V₁, B', rfl, hBB'⟩
  refine ⟨U ++ V₁, B', ?_, hAU.trans (List.sublist_append_left U V₁), hBB'⟩
  rw [hUV]
  simp [List.append_assoc]

end KRepeatingAndAlignment

section GreedyMatchAndPointers

variable {α : Type*} [DecidableEq α]

/-- Ascending 0-indexed list of all positions in `S` where character `σ` occurs. -/
@[expose] def occPositions (S : List α) (σ : α) : List ℕ :=
  (List.range S.length).filter (fun i ↦ S[i]? == some σ)

theorem mem_occPositions_iff (S : List α) (σ : α) (i : ℕ) :
    i ∈ occPositions S σ ↔ i < S.length ∧ S[i]? = some σ := by
  simp [occPositions]

theorem pairwise_lt_occPositions (S : List α) (σ : α) :
    (occPositions S σ).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem nodup_occPositions (S : List α) (σ : α) : (occPositions S σ).Nodup :=
  (pairwise_lt_occPositions S σ).imp ne_of_lt

theorem length_occPositions (S : List α) (σ : α) :
    (occPositions S σ).length = S.count σ := by
  unfold occPositions
  induction S with
  | nil => simp
  | cons a S ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
    simp only [List.getElem?_cons_zero, beq_iff_eq, Option.some.injEq]
    have hmap : ((List.range S.length).map Nat.succ).filter
        (fun i ↦ (a :: S)[i]? == some σ) =
        ((List.range S.length).filter (fun i ↦ S[i]? == some σ)).map Nat.succ := by
      rw [List.filter_map]
      congr 1
    by_cases h : a = σ
    · subst h
      simp [hmap, List.length_map, ih, List.count_cons_self]
    · simp [h, hmap, List.length_map, ih]

theorem occPositions_strictMono (S : List α) (σ : α) :
    StrictMono (fun j : Fin (occPositions S σ).length ↦ (occPositions S σ)[j]) :=
  fun i j hij ↦
    List.pairwise_iff_getElem.mp (pairwise_lt_occPositions S σ) i.val j.val i.isLt j.isLt hij

theorem occPositions_getElem_lt (S : List α) (σ : α) (j : ℕ)
    (hj : j < (occPositions S σ).length) :
    (occPositions S σ)[j] < S.length :=
  ((mem_occPositions_iff S σ _).mp (List.getElem_mem hj)).1

theorem occPositions_getElem_char (S : List α) (σ : α) (j : ℕ)
    (hj : j < (occPositions S σ).length) :
    S[(occPositions S σ)[j]]? = some σ :=
  ((mem_occPositions_iff S σ _).mp (List.getElem_mem hj)).2

theorem count_slice_eq_countP_occPositions (S : List α) (σ : α) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ S.length) :
    (slice S a b).count σ =
      ((occPositions S σ).filter (fun i ↦ decide (a ≤ i ∧ i < b))).length := by
  have h1 : (slice S a b).count σ =
      ((List.range (b - a)).filter (fun k ↦ (slice S a b)[k]? == some σ)).length := by
    rw [← length_occPositions (slice S a b) σ, occPositions, length_slice_of_le S hb]
  rw [h1]
  have h2 : (occPositions S σ).filter (fun i ↦ decide (a ≤ i ∧ i < b)) =
      ((List.range (b - a)).filter (fun k ↦ (slice S a b)[k]? == some σ)).map (· + a) := by
    unfold occPositions
    rw [List.filter_filter]
    have hrange : List.range S.length =
        List.range a ++ (List.range (b - a)).map (· + a) ++
          (List.range (S.length - b)).map (· + b) := by
      have h1' : List.range b = List.range a ++ (List.range (b - a)).map (· + a) := by
        have := List.range_add (n := a) (m := b - a)
        rw [Nat.add_sub_cancel' hab] at this
        simpa [Nat.add_comm] using this
      have h2' : List.range S.length = List.range b ++ (List.range (S.length - b)).map (· + b) := by
        have := List.range_add (n := b) (m := S.length - b)
        rw [Nat.add_sub_cancel' hb] at this
        simpa [Nat.add_comm] using this
      rw [h2', h1']
    rw [hrange, List.filter_append, List.filter_append]
    have hleft : (List.range a).filter
        (fun i ↦ decide (a ≤ i ∧ i < b) && (S[i]? == some σ)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      rw [List.mem_range] at hi
      simp; omega
    have hright : ((List.range (S.length - b)).map (· + b)).filter
        (fun i ↦ decide (a ≤ i ∧ i < b) && (S[i]? == some σ)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      rw [List.mem_map] at hi
      rcases hi with ⟨k, _, rfl⟩
      simp
    rw [hleft, hright, List.nil_append, List.append_nil, List.filter_map]
    congr 1
    apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    have hka : k + a < S.length := by omega
    have hks : k < (slice S a b).length := by rw [length_slice_of_le S hb]; exact hk
    have hget : (slice S a b)[k]? = S[k + a]? := by
      rw [List.getElem?_eq_getElem hks, List.getElem?_eq_getElem hka, getElem_slice]
      congr 1
      have hcomm : a + k = k + a := Nat.add_comm a k
      simp only [hcomm]
    have hbounds : decide (a ≤ k + a ∧ k + a < b) = true := by
      simp [show k + a < b by omega]
    rw [Function.comp_apply, hbounds, Bool.true_and, hget]
  rw [h2, List.length_map]

/-- Count of occurrences of `σ` in `slice S a b` via consecutive positions in `occPositions`. -/
theorem count_slice_occPositions_between (S : List α) (σ : α) {p q : ℕ}
    (hpq : p ≤ q) (hq : q < (occPositions S σ).length) :
    (slice S (occPositions S σ)[p] (occPositions S σ)[q]).count σ = q - p := by
  have hp_lt : p < (occPositions S σ).length := lt_of_le_of_lt hpq hq
  have hle : (occPositions S σ)[p] ≤ (occPositions S σ)[q] :=
    (occPositions_strictMono S σ).monotone (show (⟨p, hp_lt⟩ : Fin _) ≤ ⟨q, hq⟩ from hpq)
  rw [count_slice_eq_countP_occPositions S σ hle (le_of_lt (occPositions_getElem_lt S σ q hq))]
  set lo := (occPositions S σ)[p]
  set hi := (occPositions S σ)[q]
  have hfilt : (occPositions S σ).filter (fun i ↦ decide (lo ≤ i ∧ i < hi)) =
      slice (occPositions S σ) p q := by
    have hsplit : occPositions S σ =
        slice (occPositions S σ) 0 p ++ slice (occPositions S σ) p q ++
        slice (occPositions S σ) q (occPositions S σ).length := by
      rw [slice_append_slice _ (Nat.zero_le p) hpq,
        slice_append_slice _ (Nat.zero_le q) (le_of_lt hq), slice_zero_length]
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_append]
    have hL : (slice (occPositions S σ) 0 p).filter (fun i ↦ decide (lo ≤ i ∧ i < hi)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [mem_slice_iff] at hx
      rcases hx with ⟨idx, _, hidx, hlt, rfl⟩
      have h1 : (occPositions S σ)[idx] < lo :=
        occPositions_strictMono S σ (show (⟨idx, hlt⟩ : Fin _) < ⟨p, hp_lt⟩ from hidx)
      simp; omega
    have hR : (slice (occPositions S σ) q (occPositions S σ).length).filter
        (fun i ↦ decide (lo ≤ i ∧ i < hi)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [mem_slice_iff] at hx
      rcases hx with ⟨idx, hidx, _, hlt, rfl⟩
      have h1 : hi ≤ (occPositions S σ)[idx] :=
        (occPositions_strictMono S σ).monotone (show (⟨q, hq⟩ : Fin _) ≤ ⟨idx, hlt⟩ from hidx)
      simp; omega
    have hM : (slice (occPositions S σ) p q).filter (fun i ↦ decide (lo ≤ i ∧ i < hi)) =
        slice (occPositions S σ) p q := by
      rw [List.filter_eq_self]
      intro x hx
      rw [mem_slice_iff] at hx
      rcases hx with ⟨idx, h1, h2, hlt, rfl⟩
      have ha : lo ≤ (occPositions S σ)[idx] :=
        (occPositions_strictMono S σ).monotone (show (⟨p, hp_lt⟩ : Fin _) ≤ ⟨idx, hlt⟩ from h1)
      have hb : (occPositions S σ)[idx] < hi :=
        occPositions_strictMono S σ (show (⟨idx, hlt⟩ : Fin _) < ⟨q, hq⟩ from h2)
      simp [ha, hb]
    rw [hL, hR, hM, List.nil_append, List.append_nil]
  rw [hfilt, length_slice_of_le _ (le_of_lt hq)]

/-- Count of occurrences of `σ` in `slice S (occPositions S σ)[p] S.length`. -/
theorem count_slice_occPositions_from (S : List α) (σ : α) {p : ℕ}
    (hp : p < (occPositions S σ).length) :
    (slice S (occPositions S σ)[p] S.length).count σ = (occPositions S σ).length - p := by
  rw [count_slice_eq_countP_occPositions S σ (le_of_lt (occPositions_getElem_lt S σ p hp)) le_rfl]
  set lo := (occPositions S σ)[p]
  have hfilt : (occPositions S σ).filter (fun i ↦ decide (lo ≤ i ∧ i < S.length)) =
      slice (occPositions S σ) p (occPositions S σ).length := by
    have hsplit : occPositions S σ =
        slice (occPositions S σ) 0 p ++ slice (occPositions S σ) p (occPositions S σ).length := by
      rw [slice_append_slice _ (Nat.zero_le p) (le_of_lt hp), slice_zero_length]
    conv_lhs => rw [hsplit]
    rw [List.filter_append]
    have hL : (slice (occPositions S σ) 0 p).filter
        (fun i ↦ decide (lo ≤ i ∧ i < S.length)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [mem_slice_iff] at hx
      rcases hx with ⟨idx, _, hidx, hlt, rfl⟩
      have h1 : (occPositions S σ)[idx] < lo :=
        occPositions_strictMono S σ (show (⟨idx, hlt⟩ : Fin _) < ⟨p, hp⟩ from hidx)
      simp; omega
    have hR : (slice (occPositions S σ) p (occPositions S σ).length).filter
        (fun i ↦ decide (lo ≤ i ∧ i < S.length)) =
        slice (occPositions S σ) p (occPositions S σ).length := by
      rw [List.filter_eq_self]
      intro x hx
      rw [mem_slice_iff] at hx
      rcases hx with ⟨idx, h1, _, hlt, rfl⟩
      have ha : lo ≤ (occPositions S σ)[idx] :=
        (occPositions_strictMono S σ).monotone (show (⟨p, hp⟩ : Fin _) ≤ ⟨idx, hlt⟩ from h1)
      have hb : (occPositions S σ)[idx] < S.length := occPositions_getElem_lt S σ idx hlt
      simp [ha, hb]
    rw [hL, hR, List.nil_append]
  rw [hfilt, length_slice_of_le _ le_rfl]

/-- Auxiliary linear scan matching `Y` greedily against `S`, returning the shortest prefix length
of `S` containing `Y`. -/
@[expose] def greedyPrefixLen : List α → List α → Option ℕ
  | _, [] => some 0
  | [], _ :: _ => none
  | s :: S, y :: Y =>
    if s = y then (greedyPrefixLen S Y).map (· + 1)
    else (greedyPrefixLen S (y :: Y)).map (· + 1)

theorem greedyPrefixLen_nil_right (S : List α) : greedyPrefixLen S [] = some 0 := by
  cases S <;> rfl

theorem greedyPrefixLen_nil_left (y : α) (Y : List α) : greedyPrefixLen [] (y :: Y) = none := rfl

theorem greedyPrefixLen_cons_cons (s y : α) (S Y : List α) :
    greedyPrefixLen (s :: S) (y :: Y) =
      if s = y then (greedyPrefixLen S Y).map (· + 1)
      else (greedyPrefixLen S (y :: Y)).map (· + 1) := rfl

theorem greedyPrefixLen_spec (S Y : List α) :
    (∀ k, greedyPrefixLen S Y = some k →
        k ≤ S.length ∧ Y <+ S.take k ∧ ∀ k' < k, ¬ (Y <+ S.take k')) ∧
    (greedyPrefixLen S Y = none → ¬ (Y <+ S)) := by
  induction S generalizing Y with
  | nil =>
    cases Y with
    | nil => simp [greedyPrefixLen]
    | cons y Y => simp [greedyPrefixLen]
  | cons s S ih =>
    cases Y with
    | nil => simp [greedyPrefixLen]
    | cons y Y =>
      constructor
      · intro k hk
        unfold greedyPrefixLen at hk
        by_cases hsy : s = y
        · subst hsy
          simp only [↓reduceIte, Option.map_eq_some_iff] at hk
          rcases hk with ⟨m, hm, rfl⟩
          rcases (ih Y).1 m hm with ⟨hmle, hsub, hmin⟩
          refine ⟨Nat.succ_le_succ hmle, by simpa using List.Sublist.cons_cons s hsub, ?_⟩
          intro k' hk' htake
          cases k' with
          | zero => cases htake
          | succ m' =>
            simp only [List.take_succ_cons] at htake
            have hsub' : Y <+ S.take m' := by
              cases htake with
              | cons _ h' => exact (List.sublist_cons_self s Y).trans h'
              | cons_cons _ h' => exact h'
            exact hmin m' (Nat.lt_of_succ_lt_succ hk') hsub'
        · simp only [hsy, ↓reduceIte, Option.map_eq_some_iff] at hk
          rcases hk with ⟨m, hm, rfl⟩
          rcases (ih (y :: Y)).1 m hm with ⟨hmle, hsub, hmin⟩
          refine ⟨Nat.succ_le_succ hmle, by simpa using List.Sublist.cons s hsub, ?_⟩
          intro k' hk' htake
          cases k' with
          | zero => cases htake
          | succ m' =>
            simp only [List.take_succ_cons] at htake
            cases htake with
            | cons _ h' => exact hmin m' (Nat.lt_of_succ_lt_succ hk') h'
            | cons_cons _ _ => exact hsy rfl
      · intro hnone hsub
        unfold greedyPrefixLen at hnone
        by_cases hsy : s = y
        · subst hsy
          simp only [↓reduceIte, Option.map_eq_none_iff] at hnone
          cases hsub with
          | cons _ h' => exact (ih Y).2 hnone ((List.sublist_cons_self s Y).trans h')
          | cons_cons _ h' => exact (ih Y).2 hnone h'
        · simp only [hsy, ↓reduceIte, Option.map_eq_none_iff] at hnone
          cases hsub with
          | cons _ h' => exact (ih (y :: Y)).2 hnone h'
          | cons_cons _ _ => exact hsy rfl

theorem greedyPrefixLen_eq_some_iff (S Y : List α) (k : ℕ) :
    greedyPrefixLen S Y = some k ↔
      k ≤ S.length ∧ Y <+ S.take k ∧ ∀ k' < k, ¬ (Y <+ S.take k') := by
  constructor
  · exact (greedyPrefixLen_spec S Y).1 k
  · rintro ⟨hk, hsub, hmin⟩
    cases h : greedyPrefixLen S Y with
    | none =>
      exact absurd (hsub.trans (List.take_sublist k S)) ((greedyPrefixLen_spec S Y).2 h)
    | some m =>
      congr 1
      rcases (greedyPrefixLen_spec S Y).1 m h with ⟨_, hsubm, hminm⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin m hlt hsubm
      · exact hminm k hgt hsub

theorem greedyPrefixLen_eq_none_iff (S Y : List α) :
    greedyPrefixLen S Y = none ↔ ¬ (Y <+ S) := by
  constructor
  · exact (greedyPrefixLen_spec S Y).2
  · intro hnot
    cases h : greedyPrefixLen S Y with
    | none => rfl
    | some k =>
      rcases (greedyPrefixLen_spec S Y).1 k h with ⟨_, hsub, _⟩
      exact absurd (hsub.trans (List.take_sublist k S)) hnot

theorem greedyPrefixLen_pos_of_ne_nil {S Y : List α} {k : ℕ}
    (hY : Y ≠ []) (hk : greedyPrefixLen S Y = some k) : 0 < k := by
  rcases (greedyPrefixLen_spec S Y).1 k hk with ⟨_, hsub, _⟩
  cases k with
  | zero =>
    rw [List.take_zero, List.sublist_nil] at hsub
    exact absurd hsub hY
  | succ _ => exact Nat.zero_lt_succ _

/-- Shortest end index `e ≥ start` (with `e ≤ S.length`) such that `Y <+ slice S start e`. -/
@[expose] def greedyMatchEnd (S Y : List α) (start : ℕ) : Option ℕ :=
  if start ≤ S.length then
    (greedyPrefixLen (S.drop start) Y).map (· + start)
  else none

theorem greedyMatchEnd_eq_some_iff (S Y : List α) {start e : ℕ} (hstart : start ≤ S.length) :
    greedyMatchEnd S Y start = some e ↔
      start ≤ e ∧ e ≤ S.length ∧ Y <+ slice S start e ∧
        ∀ e', start ≤ e' → e' < e → ¬ (Y <+ slice S start e') := by
  simp only [greedyMatchEnd, hstart, ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases (greedyPrefixLen_spec (S.drop start) Y).1 k hk with ⟨hkle, hsub, hmin⟩
    rw [List.length_drop] at hkle
    refine ⟨Nat.le_add_left start k, by omega, ?_, ?_⟩
    · simpa [slice] using hsub
    · intro e' hse' he' hsub'
      exact hmin (e' - start) (by omega) (by simpa [slice] using hsub')
  · rintro ⟨hse, he, hsub, hmin⟩
    refine ⟨e - start, ?_, Nat.sub_add_cancel hse⟩
    rw [greedyPrefixLen_eq_some_iff, List.length_drop]
    refine ⟨by omega, by simpa [slice] using hsub, ?_⟩
    intro k' hk' hsub'
    exact hmin (k' + start) (Nat.le_add_left start k') (by omega) (by simpa [slice] using hsub')

theorem greedyMatchEnd_eq_none_iff (S Y : List α) {start : ℕ} (hstart : start ≤ S.length) :
    greedyMatchEnd S Y start = none ↔ ¬ (Y <+ S.drop start) := by
  simp [greedyMatchEnd, hstart, greedyPrefixLen_eq_none_iff]

/-- Definition 3.1 (`def02`, 0-indexed): the smallest index `j` with `i ≤ j < S.length` such that
`Y <+ slice S i (j + 1)`. -/
@[expose] def leftmostAnchor (S Y : List α) (i : ℕ) : Option ℕ :=
  if i < S.length then
    (greedyMatchEnd S Y i).map (fun e ↦ max i (e - 1))
  else none

theorem leftmostAnchor_eq_some_iff (S Y : List α) {i j : ℕ} (hi : i < S.length) :
    leftmostAnchor S Y i = some j ↔
      i ≤ j ∧ j < S.length ∧ Y <+ slice S i (j + 1) ∧
        ∀ j', i ≤ j' → j' < j → ¬ (Y <+ slice S i (j' + 1)) := by
  simp only [leftmostAnchor, hi, ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases (greedyMatchEnd_eq_some_iff S Y (le_of_lt hi)).mp he with ⟨hie, heS, hsub, hmin⟩
    by_cases hY : Y = []
    · subst hY
      have heeq : e = i := by
        by_contra hne
        exact hmin i le_rfl (by omega) (List.nil_sublist _)
      rw [heeq, show max i (i - 1) = i by omega]
      exact ⟨le_rfl, hi, List.nil_sublist _, fun j' h1 h2 _ ↦ by omega⟩
    · have hgt : i < e := by
        by_contra hle
        have heq : e = i := by omega
        rw [heq, slice_self, List.sublist_nil] at hsub
        exact hY hsub
      have hmax : max i (e - 1) = e - 1 := by omega
      rw [hmax]
      have hsucc : e - 1 + 1 = e := by omega
      refine ⟨by omega, by omega, by rwa [hsucc], ?_⟩
      intro j' hj'1 hj'2
      exact hmin (j' + 1) (by omega) (by omega)
  · rintro ⟨hij, hjS, hsub, hmin⟩
    by_cases hY : Y = []
    · subst hY
      have hjeq : j = i := by
        by_contra hne
        exact hmin i le_rfl (by omega) (List.nil_sublist _)
      rw [hjeq]
      refine ⟨i, ?_, by omega⟩
      rw [greedyMatchEnd_eq_some_iff S [] (le_of_lt hi)]
      exact ⟨le_rfl, le_of_lt hi, List.nil_sublist _, fun e' h1 h2 _ ↦ by omega⟩
    · refine ⟨j + 1, ?_, by omega⟩
      rw [greedyMatchEnd_eq_some_iff S Y (le_of_lt hi)]
      refine ⟨by omega, hjS, hsub, ?_⟩
      intro e' he'1 he'2 hsub'
      by_cases he'i : e' = i
      · rw [he'i, slice_self, List.sublist_nil] at hsub'
        exact hY hsub'
      · exact hmin (e' - 1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])

theorem leftmostAnchor_eq_none_iff (S Y : List α) {i : ℕ} (hi : i < S.length) :
    leftmostAnchor S Y i = none ↔ ¬ (Y <+ S.drop i) := by
  simp [leftmostAnchor, hi, greedyMatchEnd_eq_none_iff S Y (le_of_lt hi)]

theorem leftmostAnchor_eq_of_lt (S Y : List α) {i : ℕ} (hi : i < S.length) :
    leftmostAnchor S Y i = (greedyPrefixLen (S.drop i) Y).map (fun len ↦ max i (len + i - 1)) := by
  have hle : i ≤ S.length := le_of_lt hi
  simp [leftmostAnchor, greedyMatchEnd, hi, hle, Option.map_map, Function.comp_def]

theorem leftmostAnchor_eq_none_of_ge (S Y : List α) {i : ℕ} (hi : ¬ i < S.length) :
    leftmostAnchor S Y i = none := by
  simp [leftmostAnchor, hi]

/-- Section 4.1 (`Next_S(X, i)`, 0-indexed): smallest index `j` with `i ≤ j < S.length` such that
`X <+ slice S (i + 1) (j + 1)`. Returns `some i` when `X = []`, and `none` if `X` does not occur
in `S.drop (i + 1)`. -/
@[expose] def nextPt (S X : List α) (i : ℕ) : Option ℕ :=
  if i < S.length then
    (greedyMatchEnd S X (i + 1)).map (· - 1)
  else none

theorem nextPt_eq_some_iff (S X : List α) {i j : ℕ} (hi : i < S.length) :
    nextPt S X i = some j ↔
      i ≤ j ∧ j < S.length ∧ X <+ slice S (i + 1) (j + 1) ∧
        ∀ j', i ≤ j' → j' < j → ¬ (X <+ slice S (i + 1) (j' + 1)) := by
  simp only [nextPt, hi, ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases (greedyMatchEnd_eq_some_iff S X hi).mp he with ⟨h1, h2, hsub, hmin⟩
    have hsucc : e - 1 + 1 = e := by omega
    refine ⟨by omega, by omega, by rwa [hsucc], ?_⟩
    intro j' hj'1 hj'2
    exact hmin (j' + 1) (by omega) (by omega)
  · rintro ⟨hij, hjS, hsub, hmin⟩
    refine ⟨j + 1, ?_, Nat.add_sub_cancel j 1⟩
    rw [greedyMatchEnd_eq_some_iff S X hi]
    refine ⟨by omega, hjS, hsub, ?_⟩
    intro e' he'1 he'2 hsub'
    exact hmin (e' - 1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])

theorem nextPt_eq_none_iff (S X : List α) {i : ℕ} (hi : i < S.length) :
    nextPt S X i = none ↔ ¬ (X <+ S.drop (i + 1)) := by
  simp [nextPt, hi, greedyMatchEnd_eq_none_iff S X hi]

theorem nextPt_eq_of_lt (S X : List α) {i : ℕ} (hi : i < S.length) :
    nextPt S X i = (greedyPrefixLen (S.drop (i + 1)) X).map (· + i) := by
  have hle : i + 1 ≤ S.length := hi
  simp only [nextPt, greedyMatchEnd, hi, hle, ↓reduceIte, Option.map_map]
  congr 1

theorem nextPt_eq_none_of_ge (S X : List α) {i : ℕ} (hi : ¬ i < S.length) :
    nextPt S X i = none := by
  simp [nextPt, hi]

theorem nextPt_nil (S : List α) {i : ℕ} (hi : i < S.length) :
    nextPt S [] i = some i := by
  rw [nextPt_eq_some_iff S [] hi]
  exact ⟨le_rfl, hi, List.nil_sublist _, fun j' h1 h2 _ ↦ by omega⟩

theorem nextPt_mono {S B B' : List α} {i j' : ℕ} (hi : i < S.length)
    (hBB' : B <+ B') (hj' : nextPt S B' i = some j') :
    ∃ j, nextPt S B i = some j ∧ j ≤ j' := by
  rcases (nextPt_eq_some_iff S B' hi).mp hj' with ⟨hij', hj'S, hsub', _⟩
  have hsub : B <+ slice S (i + 1) (j' + 1) := hBB'.trans hsub'
  cases h : nextPt S B i with
  | none =>
    rw [nextPt_eq_none_iff S B hi] at h
    exact absurd
      (hsub.trans (by rw [← slice_length_end]; exact slice_sublist_of_le S le_rfl hj'S)) h
  | some j =>
    refine ⟨j, rfl, ?_⟩
    rcases (nextPt_eq_some_iff S B hi).mp h with ⟨_, _, _, hmin⟩
    by_contra hlt
    exact hmin j' hij' (by omega) hsub

/-- Section 4.1 (`Prev_S(X, i)`, 0-indexed): largest index `l ≤ i` such that `X <+ slice S l i`.
Returns `some i` when `X = []`, and `none` if `X` does not occur in `S.take i`. -/
@[expose] def prevPt (S X : List α) (i : ℕ) : Option ℕ :=
  if i < S.length then
    (greedyPrefixLen (S.take i).reverse X.reverse).map (fun len ↦ i - len)
  else none

theorem prevPt_eq_some_iff (S X : List α) {i l : ℕ} (hi : i < S.length) :
    prevPt S X i = some l ↔
      l ≤ i ∧ X <+ slice S l i ∧ ∀ l', l < l' → l' ≤ i → ¬ (X <+ slice S l' i) := by
  simp only [prevPt, hi, ↓reduceIte, Option.map_eq_some_iff]
  have hlen_rev : (S.take i).reverse.length = i := by
    rw [List.length_reverse, List.length_take_of_le (le_of_lt hi)]
  constructor
  · rintro ⟨len, hlen, rfl⟩
    rcases (greedyPrefixLen_spec (S.take i).reverse X.reverse).1 len hlen with
      ⟨hle, hsub, hmin⟩
    rw [hlen_rev] at hle
    have hsub' : X <+ slice S (i - len) i := by
      rw [← List.reverse_sublist, reverse_slice S (Nat.sub_le i len) (le_of_lt hi), slice_zero]
      rwa [Nat.sub_sub_self hle]
    refine ⟨Nat.sub_le i len, hsub', ?_⟩
    intro l' hl'1 hl'2 hsubl'
    have hsubr : X.reverse <+ (S.take i).reverse.take (i - l') := by
      rw [← slice_zero, ← reverse_slice S hl'2 (le_of_lt hi)]
      exact List.reverse_sublist.mpr hsubl'
    exact hmin (i - l') (by omega) hsubr
  · rintro ⟨hli, hsub, hmax⟩
    refine ⟨i - l, ?_, Nat.sub_sub_self hli⟩
    rw [greedyPrefixLen_eq_some_iff, hlen_rev]
    refine ⟨Nat.sub_le i l, ?_, ?_⟩
    · rw [← slice_zero, ← reverse_slice S hli (le_of_lt hi)]
      exact List.reverse_sublist.mpr hsub
    · intro k' hk' hsubk'
      have hsub' : X <+ slice S (i - k') i := by
        rw [← List.reverse_sublist, reverse_slice S (Nat.sub_le i k') (le_of_lt hi), slice_zero]
        rwa [Nat.sub_sub_self (by omega)]
      exact hmax (i - k') (by omega) (Nat.sub_le i k') hsub'

theorem prevPt_eq_none_iff (S X : List α) {i : ℕ} (hi : i < S.length) :
    prevPt S X i = none ↔ ¬ (X <+ S.take i) := by
  simp [prevPt, hi, greedyPrefixLen_eq_none_iff, List.reverse_sublist]

theorem prevPt_eq_of_lt (S X : List α) {i : ℕ} (hi : i < S.length) :
    prevPt S X i = (greedyPrefixLen (S.take i).reverse X.reverse).map (fun len ↦ i - len) := by
  simp [prevPt, hi]

theorem prevPt_eq_none_of_ge (S X : List α) {i : ℕ} (hi : ¬ i < S.length) :
    prevPt S X i = none := by
  simp [prevPt, hi]

theorem prevPt_nil (S : List α) {i : ℕ} (hi : i < S.length) :
    prevPt S [] i = some i := by
  rw [prevPt_eq_some_iff S [] hi]
  exact ⟨le_rfl, List.nil_sublist _, fun l' h1 h2 _ ↦ by omega⟩

theorem prevPt_antitone {S A A' : List α} {i l' : ℕ} (hi : i < S.length)
    (hAA' : A <+ A') (hl' : prevPt S A' i = some l') :
    ∃ l, prevPt S A i = some l ∧ l' ≤ l := by
  rcases (prevPt_eq_some_iff S A' hi).mp hl' with ⟨hl'i, hsub', _⟩
  have hsub : A <+ slice S l' i := hAA'.trans hsub'
  cases h : prevPt S A i with
  | none =>
    rw [prevPt_eq_none_iff S A hi] at h
    exact absurd
      (hsub.trans (by rw [← slice_zero]; exact slice_sublist_of_le S (Nat.zero_le l') le_rfl)) h
  | some l =>
    refine ⟨l, rfl, ?_⟩
    rcases (prevPt_eq_some_iff S A hi).mp h with ⟨_, _, hmax⟩
    by_contra hlt
    exact hmax l' (by omega) hl'i hsub

/-- Definition 4.4 (`def:sigmastart`, 0-indexed): `p : Fin k → ℕ` is a `σ`-start for `σ^r` in
`S`. -/
@[expose] def IsSigmaStart (k r : ℕ) (S : List α) (σ : α) (p : Fin k → ℕ) : Prop :=
  StrictMono p ∧
  (∀ j : Fin k, p j < S.length) ∧
  (∀ j : Fin k, S[p j]? = some σ) ∧
  (∀ j : Fin k,
    List.replicate r σ <+
      slice S (p j) (if h : j.val + 1 < k then p ⟨j.val + 1, h⟩ else S.length))

/-- Definition 4.5 (`def:sigmasplitpoint`, 0-indexed): `p : Fin k → ℕ` is a `σ`-split point for
`A` and `B` in `S`. -/
@[expose] def IsSigmaSplitPoint (k : ℕ) (S A B : List α) (σ : α) (p : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, p i < S.length ∧ S[p i]? = some σ) ∧
  (∀ i : Fin k, (prevPt S A (p i)).isSome ∧ (nextPt S B (p i)).isSome) ∧
  (∀ (i : Fin k) (hi : i.val + 1 < k),
    ∃ j l, nextPt S B (p i) = some j ∧
      prevPt S A (p ⟨i.val + 1, hi⟩) = some l ∧ j < l)

theorem IsSigmaSplitPoint.strictMono {k : ℕ} {S A B : List α} {σ : α} {p : Fin k → ℕ}
    (hp : IsSigmaSplitPoint k S A B σ p) : StrictMono p := by
  intro a b hab
  have hstep : ∀ (i : ℕ) (hi : i + 1 < k), p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩ := by
    intro i hi
    rcases hp.2.2 ⟨i, by omega⟩ hi with ⟨j, l, hj, hl, hjl⟩
    have h1 := ((nextPt_eq_some_iff S B (hp.1 ⟨i, by omega⟩).1).mp hj).1
    have h2 := ((prevPt_eq_some_iff S A (hp.1 ⟨i + 1, hi⟩).1).mp hl).1
    omega
  have hgen : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < k) → d > 0 →
      p ⟨i, by omega⟩ < p ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro i hi _
      cases d with
      | zero => exact hstep i hi
      | succ d' =>
        have h1 := ih i (by omega) (Nat.zero_lt_succ _)
        have h2 := hstep (i + (d' + 1)) (by omega)
        exact lt_trans h1 h2
  have hres := hgen (b.val - a.val) a.val (by omega) (by omega)
  have hba : a.val + (b.val - a.val) = b.val := Nat.add_sub_cancel' (le_of_lt hab)
  simpa [hba] using hres

end GreedyMatchAndPointers

end Papers.arxiv_2601_12200
