module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.Patterns
import Mathlib.Data.List.Infix

/-!
# Alternating Two- and Four-Periodic Word Families

This module develops the unified alternating two- and four-periodic word families (`altWordPow`,
`TwoPeriodSwapSymm`, `FourPeriodAny`, `FourPeriodSet`, `FourPeriodSwapSymm`) and the
swap-symmetric pattern lemma corollary `four_pattern_swapSymm` used in Section 5 of Ramin Naimi,
*Swapping compatible words* (`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.altWordPow`: `n`-fold alternating concatenation `u ++ v ++ u ++ ...`.
- `Papers.arxiv_2610_31967.TwoPeriodSwapSymm`: swap-symmetric membership in `TwoPeriodAlt a b`
  and `TwoPeriodAlt a' b'`.
- `Papers.arxiv_2610_31967.FourPeriodAny`, `Papers.arxiv_2610_31967.FourPeriodSet`: unified
  alternating four-periodic predicate and
  union `FourPeriodSet a a' b b'`.
- `Papers.arxiv_2610_31967.FourPeriodSwapSymm`: swap-symmetric pair membership in
  `FourPeriodSet`.
- `Papers.arxiv_2610_31967.twoPeriodAlt_to_fourPeriod`,
  `Papers.arxiv_2610_31967.four_pattern_swapSymm`: transfer and pattern
  corollaries.

## Source correspondence

- Section 5 (`sec:bridges`): `FourPeriodSet`, `FourPeriodSwapSymm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section AlternatingPowersAndTwoPeriod

variable {A : Type*}

private lemma nat_even_or_odd (n : ℕ) : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 :=
  ⟨n / 2, by have h := Nat.div_add_mod n 2; rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;>
    omega⟩

private lemma mul_le_of_add_le {a d ku kv : ℕ} (hd : 0 < d) (h : ku * d + a ≤ kv * d + a) :
    ku ≤ kv := Nat.le_of_mul_le_mul_right (by omega) hd
private lemma mul_eq_of_add_eq {a d ku kv : ℕ} (hd : 0 < d) (h : ku * d + a = kv * d + a) :
    ku = kv := Nat.eq_of_mul_eq_mul_right hd (by omega)
private lemma dvd_sub_of_add_mul {a d ku kv : ℕ} (h : ku * d + a ≤ kv * d + a) :
    d ∣ (kv * d + a) - (ku * d + a) := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hle := mul_le_of_add_le (Nat.pos_of_ne_zero hd) h
    have hmul := Nat.mul_le_mul_right d hle
    refine ⟨kv - ku, ?_⟩; rw [Nat.mul_comm d (kv - ku), Nat.sub_mul]; omega

private lemma isPrefix_of_isPrefix_append_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have ht := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at ht; exact ha.trans ht.symm

private lemma isSuffix_of_isSuffix_append_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢
  exact isPrefix_of_isPrefix_append_of_le ha hb (by simpa using hlen)

private lemma wordPow_nil (k : ℕ) : wordPow ([] : List A) k = [] := by
  induction k with | zero => rfl | succ k ih => rw [wordPow_succ, ih, List.append_nil]

private lemma wordPow_shift (u v : List A) (k : ℕ) :
    u ++ wordPow (v ++ u) k = wordPow (u ++ v) k ++ u := by
  induction k with
  | zero => simp [wordPow_zero]
  | succ k ih =>
    calc u ++ wordPow (v ++ u) (k + 1)
      _ = (u ++ wordPow (v ++ u) k) ++ (v ++ u) := by rw [wordPow_succ, List.append_assoc]
      _ = (wordPow (u ++ v) k ++ u) ++ (v ++ u) := by rw [ih]
      _ = wordPow (u ++ v) (k + 1) ++ u := by simp only [wordPow_succ, List.append_assoc]

private lemma wordPow_two_mul (u : List A) (k : ℕ) : wordPow (u ++ u) k = wordPow u (2 * k) := by
  induction k with
  | zero => simp [wordPow_zero]
  | succ k ih =>
    rw [wordPow_succ, ih, Nat.mul_add, Nat.mul_one, wordPow_add, wordPow_succ, wordPow_one]

/-- Alternating `n`-fold concatenation `u ++ v ++ u ++ ...` with `n` factors. -/
def altWordPow (u v : List A) : ℕ → List A
  | 0 => []
  | n + 1 => u ++ altWordPow v u n

lemma altWordPow_def (u v : List A) (n : ℕ) :
    altWordPow u v n = match n with | 0 => [] | m + 1 => u ++ altWordPow v u m := by cases n <;> rfl

@[simp, grind =] lemma altWordPow_zero (u v : List A) : altWordPow u v 0 = [] := rfl
@[simp, grind =] lemma altWordPow_succ (u v : List A) (n : ℕ) :
    altWordPow u v (n + 1) = u ++ altWordPow v u n := rfl
@[grind =] lemma altWordPow_one (u v : List A) : altWordPow u v 1 = u := by simp

lemma altWordPow_two_mul (u v : List A) (k : ℕ) :
    altWordPow u v (2 * k) = wordPow (u ++ v) k := by
  induction k with
  | zero => simp [wordPow_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, altWordPow_succ, altWordPow_succ, ih,
      wordPow_succ_left, List.append_assoc]

lemma altWordPow_two_mul_add_one (u v : List A) (k : ℕ) :
    altWordPow u v (2 * k + 1) = wordPow (u ++ v) k ++ u := by
  induction k with
  | zero => simp [wordPow_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, altWordPow_succ,
      show 2 * k + 2 = (2 * k + 1) + 1 by omega, altWordPow_succ, ih, wordPow_succ_left,
      List.append_assoc, List.append_assoc]

lemma altWordPow_eq_wordPow (u v : List A) (n : ℕ) :
    altWordPow u v n = wordPow (u ++ v) (n / 2) ++ cond (decide (n % 2 = 1)) u [] := by
  obtain ⟨k, rfl | rfl⟩ := nat_even_or_odd n
  · have hm : (2 * k) % 2 = 0 := by omega
    have hd : (2 * k) / 2 = k := by omega
    rw [altWordPow_two_mul]; simp [hm, hd]
  · have hm : (2 * k + 1) % 2 = 1 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    rw [altWordPow_two_mul_add_one]; simp [hm, hd]

lemma altWordPow_add (u v : List A) (m n : ℕ) :
    altWordPow u v (m + n) =
      altWordPow u v m ++ cond (decide (m % 2 = 1)) (altWordPow v u n) (altWordPow u v n) := by
  induction m generalizing u v with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, altWordPow_succ, ih, altWordPow_succ, List.append_assoc]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · simp [hm, show (m + 1) % 2 = 1 by omega]
    · simp [hm, show (m + 1) % 2 = 0 by omega]

@[simp, grind =] lemma altWordPow_self (u : List A) (n : ℕ) :
    altWordPow u u n = wordPow u n := by
  induction n with
  | zero => simp [wordPow_zero]
  | succ n ih => rw [altWordPow_succ, ih, wordPow_succ_left]

lemma length_altWordPow {u v : List A} (h : u.length = v.length) (n : ℕ) :
    (altWordPow u v n).length = n * u.length := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    rw [altWordPow_succ, List.length_append, ih h.symm, ← h, Nat.succ_mul, Nat.add_comm]

lemma altWordPow_shift_left (a a' b b' : List A) (n : ℕ) :
    a ++ altWordPow (b' ++ a') (b ++ a) n =
      altWordPow (a ++ b') (a' ++ b) n ++ cond (decide (n % 2 = 1)) a' a := by
  induction n generalizing a a' b b' with
  | zero => simp
  | succ n ih =>
    calc a ++ altWordPow (b' ++ a') (b ++ a) (n + 1)
      _ = (a ++ b') ++ (a' ++ altWordPow (b ++ a) (b' ++ a') n) := by
          simp only [altWordPow_succ, List.append_assoc]
      _ = (a ++ b') ++
          (altWordPow (a' ++ b) (a ++ b') n ++ cond (decide (n % 2 = 1)) a a') := by
          rw [ih a' a b' b]
      _ = altWordPow (a ++ b') (a' ++ b) (n + 1) ++ cond (decide ((n + 1) % 2 = 1)) a' a := by
          rw [altWordPow_succ, List.append_assoc]
          rcases Nat.mod_two_eq_zero_or_one n with hn | hn
          · have hn1 : (n + 1) % 2 = 1 := by omega
            simp [hn, hn1]
          · have hn1 : (n + 1) % 2 = 0 := by omega
            simp [hn, hn1]

lemma altWordPow_take_blocks {u v : List A} (h : u.length = v.length) {m n : ℕ} (hmn : m ≤ n) :
    (altWordPow u v n).take (m * u.length) = altWordPow u v m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [altWordPow_add, ← length_altWordPow h m, List.take_left]

lemma altWordPow_drop_blocks {u v : List A} (h : u.length = v.length) {m n : ℕ} (hmn : m ≤ n) :
    (altWordPow u v n).drop (m * u.length) =
      cond (decide (m % 2 = 1)) (altWordPow v u (n - m)) (altWordPow u v (n - m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [altWordPow_add, ← length_altWordPow h m, List.drop_left, Nat.add_sub_cancel_left]

lemma altWordPow_take_block {u v : List A} (h : u.length = v.length) {n : ℕ} (hn : 1 ≤ n) :
    (altWordPow u v n).take u.length = u := by
  simpa using altWordPow_take_blocks h hn

lemma altWordPow_drop_last_block {u v : List A} (h : u.length = v.length) {n : ℕ} (hn : 1 ≤ n) :
    (altWordPow u v n).drop ((n - 1) * u.length) = cond (decide ((n - 1) % 2 = 1)) v u := by
  have hd := altWordPow_drop_blocks h (Nat.sub_le n 1)
  rw [show n - (n - 1) = 1 by omega] at hd
  rcases Nat.mod_two_eq_zero_or_one (n - 1) with hm | hm <;> simpa [hm] using hd

private lemma cond_altWordPow_take {u v : List A} (h : u.length = v.length) (s : Bool)
    {m n : ℕ} (hmn : m ≤ n) :
    (cond s (altWordPow v u n) (altWordPow u v n)).take (m * u.length) =
      cond s (altWordPow v u m) (altWordPow u v m) := by
  cases s
  · exact altWordPow_take_blocks h hmn
  · simpa [h] using altWordPow_take_blocks h.symm hmn

private lemma cond_altWordPow_drop {u v : List A} (h : u.length = v.length) (s : Bool)
    {m n : ℕ} (hmn : m ≤ n) :
    (cond s (altWordPow v u n) (altWordPow u v n)).drop (m * u.length) =
      cond (s ^^ decide (m % 2 = 1)) (altWordPow v u (n - m)) (altWordPow u v (n - m)) := by
  cases s
  · simp only [Bool.cond_false, Bool.false_xor]; exact altWordPow_drop_blocks h hmn
  · simp only [Bool.cond_true, Bool.true_xor]; rw [h, altWordPow_drop_blocks h.symm hmn]
    cases decide (m % 2 = 1) <;> rfl

/-- Rewrites `TwoPeriodAlt a b w` into `a ++ (b ++ a)^k` form. -/
lemma twoPeriodAlt_iff_append_wordPow {a b w : List A} :
    TwoPeriodAlt a b w ↔ ∃ k : ℕ, w = a ++ wordPow (b ++ a) k := by
  rw [twoPeriodAlt_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.trans (wordPow_shift a b k).symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, hk.trans (wordPow_shift a b k)⟩⟩

/-- Length characterization of `TwoPeriodAlt a b w`. -/
lemma TwoPeriodAlt.length_eq {a b w : List A} (h : TwoPeriodAlt a b w) :
    ∃ k : ℕ, w.length = k * (a.length + b.length) + a.length := by
  rw [twoPeriodAlt_iff] at h; rcases h with ⟨k, rfl⟩; exact ⟨k, by simp [length_wordPow]⟩

/-- Every element of `{a ·· ba}` has length at least `a.length`. -/
lemma TwoPeriodAlt.length_ge {a b w : List A} (h : TwoPeriodAlt a b w) : a.length ≤ w.length := by
  obtain ⟨k, hk⟩ := h.length_eq; omega

/-- Differences in length between elements of `{a ·· ba}` are divisible by `|a| + |b|`. -/
lemma TwoPeriodAlt.dvd_sub_length {a b u v : List A}
    (hu : TwoPeriodAlt a b u) (hv : TwoPeriodAlt a b v) (hle : u.length ≤ v.length) :
    a.length + b.length ∣ v.length - u.length := by
  obtain ⟨ku, hku⟩ := hu.length_eq; obtain ⟨kv, hkv⟩ := hv.length_eq
  rw [hku, hkv]; exact dvd_sub_of_add_mul (by omega)

/-- Equal-length elements of `{a ·· ba}` with `a ≠ []` are equal. -/
lemma TwoPeriodAlt.eq_of_length_eq {a b u v : List A} (hu : TwoPeriodAlt a b u)
    (hv : TwoPeriodAlt a b v) (ha : a ≠ []) (hlen : u.length = v.length) : u = v := by
  rw [twoPeriodAlt_iff] at hu hv; rcases hu with ⟨ku, rfl⟩; rcases hv with ⟨kv, rfl⟩
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
  simp only [List.length_append, length_wordPow] at hlen
  have hk := mul_eq_of_add_eq (a := a.length) (d := a.length + b.length) (by omega) hlen
  subst hk; rfl

/-- Appending `(b ++ a)^d` on the right preserves `TwoPeriodAlt a b`. -/
lemma TwoPeriodAlt.append_wordPow_right {a b w : List A} (h : TwoPeriodAlt a b w) (d : ℕ) :
    TwoPeriodAlt a b (w ++ wordPow (b ++ a) d) := by
  rw [twoPeriodAlt_iff_append_wordPow] at h ⊢; rcases h with ⟨k, rfl⟩
  exact ⟨k + d, by rw [wordPow_add, List.append_assoc]⟩

/-- Prepending `(a ++ b)^d` on the left preserves `TwoPeriodAlt a b`. -/
lemma TwoPeriodAlt.append_wordPow_left {a b w : List A} (h : TwoPeriodAlt a b w) (d : ℕ) :
    TwoPeriodAlt a b (wordPow (a ++ b) d ++ w) := by
  rw [twoPeriodAlt_iff] at h ⊢; rcases h with ⟨k, rfl⟩
  exact ⟨d + k, by rw [wordPow_add, List.append_assoc]⟩

/-- Prefix block decomposition for `u, v ∈ {a ·· ba}` with `u.length ≤ v.length`. -/
lemma TwoPeriodAlt.isPrefix_of_length_le {a b u v : List A} (hu : TwoPeriodAlt a b u)
    (hv : TwoPeriodAlt a b v) (ha : a ≠ []) (hle : u.length ≤ v.length) :
    u <+: v ∧ ∃ d : ℕ, v = u ++ wordPow (b ++ a) d ∧
      v.length - u.length = d * (a.length + b.length) := by
  rw [twoPeriodAlt_iff_append_wordPow] at hu hv; rcases hu with ⟨ku, rfl⟩; rcases hv with ⟨kv, rfl⟩
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
  simp only [List.length_append, length_wordPow] at hle
  have hk := mul_le_of_add_le (a := a.length) (d := a.length + b.length) (by omega)
    (by simpa [Nat.add_comm] using hle)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hv_eq : a ++ wordPow (b ++ a) (ku + d) =
      (a ++ wordPow (b ++ a) ku) ++ wordPow (b ++ a) d := by rw [wordPow_add, List.append_assoc]
  refine ⟨⟨wordPow (b ++ a) d, hv_eq.symm⟩, d, hv_eq, ?_⟩
  simp only [List.length_append, length_wordPow, Nat.add_mul]
  rw [Nat.add_comm b.length a.length]; omega

/-- Suffix block decomposition for `u, v ∈ {a ·· ba}` with `u.length ≤ v.length`. -/
lemma TwoPeriodAlt.isSuffix_of_length_le {a b u v : List A} (hu : TwoPeriodAlt a b u)
    (hv : TwoPeriodAlt a b v) (ha : a ≠ []) (hle : u.length ≤ v.length) :
    u <:+ v ∧ ∃ d : ℕ, v = wordPow (a ++ b) d ++ u ∧
      v.length - u.length = d * (a.length + b.length) := by
  rw [twoPeriodAlt_iff] at hu hv; rcases hu with ⟨ku, rfl⟩; rcases hv with ⟨kv, rfl⟩
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
  simp only [List.length_append, length_wordPow] at hle
  have hk := mul_le_of_add_le (a := a.length) (d := a.length + b.length) (by omega) hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hv_eq : wordPow (a ++ b) (ku + d) ++ a =
      wordPow (a ++ b) d ++ (wordPow (a ++ b) ku ++ a) := by
    rw [Nat.add_comm ku d, wordPow_add, List.append_assoc]
  refine ⟨⟨wordPow (a ++ b) d, hv_eq.symm⟩, d, hv_eq, ?_⟩
  simp only [List.length_append, length_wordPow, Nat.add_mul]; omega

/-- Closure of `TwoPeriodAlt` under `borderMerge y w y'`. -/
lemma TwoPeriodAlt.borderMerge {a b w y y' : List A} (hw : TwoPeriodAlt a b w)
    (hy : TwoPeriodAlt a b y) (hy' : TwoPeriodAlt a b y') (ha : a ≠ [])
    (hwy' : w.length ≤ y'.length) : TwoPeriodAlt a b (borderMerge y w y') := by
  obtain ⟨_, d, hd, _⟩ := hw.isPrefix_of_length_le hy' ha hwy'
  rw [borderMerge_def, hd, List.drop_left]; exact hy.append_wordPow_right d

/-- Extracting a prefix of `m * (|a| + |b|)` characters from `u ∈ {a ·· ba}`. -/
lemma TwoPeriodAlt.take_of_mul {a b u : List A} (hu : TwoPeriodAlt a b u) {m : ℕ}
    (hm : m * (a.length + b.length) ≤ u.length - a.length) :
    u.take (m * (a.length + b.length)) = wordPow (a ++ b) m := by
  rw [twoPeriodAlt_iff] at hu; rcases hu with ⟨k, rfl⟩
  by_cases hab : a.length + b.length = 0
  · have ha0 : a = [] := List.length_eq_zero_iff.mp (by omega)
    have hb0 : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst ha0 hb0; simp [wordPow_nil]
  · simp only [List.length_append, length_wordPow] at hm
    have hmul : m * (a.length + b.length) ≤ k * (a.length + b.length) := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
      (Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hab))
    rw [wordPow_add, List.append_assoc,
      show m * (a.length + b.length) = (wordPow (a ++ b) m).length by simp [length_wordPow],
      List.take_left]

/-- Extracting a suffix of `m * (|a| + |b|)` characters from `u ∈ {a ·· ba}`. -/
lemma TwoPeriodAlt.drop_of_mul {a b u : List A} (hu : TwoPeriodAlt a b u) {m : ℕ}
    (hm : m * (a.length + b.length) ≤ u.length - a.length) :
    u.drop (u.length - m * (a.length + b.length)) = wordPow (b ++ a) m := by
  rw [twoPeriodAlt_iff_append_wordPow] at hu; rcases hu with ⟨k, rfl⟩
  by_cases hab : a.length + b.length = 0
  · have ha0 : a = [] := List.length_eq_zero_iff.mp (by omega)
    have hb0 : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst ha0 hb0; simp [wordPow_nil]
  · simp only [List.length_append, length_wordPow] at hm ⊢
    have hmul : m * (a.length + b.length) ≤ k * (a.length + b.length) := by
      rw [Nat.add_comm b.length a.length] at hm; omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
      (Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hab))
    rw [Nat.add_comm m d, wordPow_add, ← List.append_assoc]
    have hlen1 : (a ++ wordPow (b ++ a) d).length =
        a.length + (d + m) * (b.length + a.length) - m * (a.length + b.length) := by
      simp only [List.length_append, length_wordPow, Nat.add_mul]
      rw [Nat.add_comm b.length a.length]; omega
    rw [← hlen1, List.drop_left]

/-- Swap-symmetric membership in `{a ·· ba}` and `{a' ·· b'a'}`: either `w ∈ {a ·· ba}` and
`w' ∈ {a' ·· b'a'}`, or `w ∈ {a' ·· b'a'}` and `w' ∈ {a ·· ba}`. -/
def TwoPeriodSwapSymm (a a' b b' w w' : List A) : Prop :=
  (TwoPeriodAlt a b w ∧ TwoPeriodAlt a' b' w') ∨ (TwoPeriodAlt a' b' w ∧ TwoPeriodAlt a b w')

lemma twoPeriodSwapSymm_def (a a' b b' w w' : List A) :
    TwoPeriodSwapSymm a a' b b' w w' =
      ((TwoPeriodAlt a b w ∧ TwoPeriodAlt a' b' w') ∨
        (TwoPeriodAlt a' b' w ∧ TwoPeriodAlt a b w')) := rfl

@[simp, grind =] lemma twoPeriodSwapSymm_iff {a a' b b' w w' : List A} :
    TwoPeriodSwapSymm a a' b b' w w' ↔
      (TwoPeriodAlt a b w ∧ TwoPeriodAlt a' b' w') ∨
        (TwoPeriodAlt a' b' w ∧ TwoPeriodAlt a b w') := Iff.rfl

/-- Symmetry of `TwoPeriodSwapSymm` in `(w, w')`. -/
lemma TwoPeriodSwapSymm.symm {a a' b b' w w' : List A}
    (h : TwoPeriodSwapSymm a a' b b' w w') : TwoPeriodSwapSymm a a' b b' w' w := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

/-- Length lower bound from `TwoPeriodSwapSymm`. -/
lemma TwoPeriodSwapSymm.length_ge {a a' b b' w w' : List A}
    (ha : a.length = a'.length) (h : TwoPeriodSwapSymm a a' b b' w w') :
    a.length ≤ w.length ∧ a.length ≤ w'.length := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.length_ge, ha ▸ h2.length_ge⟩
  · exact ⟨ha ▸ h1.length_ge, h2.length_ge⟩

/-- Differences in length between swap-symmetric two-periodic words are divisible by `|a| + |b|`. -/
lemma TwoPeriodSwapSymm.dvd_sub_length {a a' b b' u u' v v' : List A}
    (ha : a.length = a'.length) (hb : b.length = b'.length)
    (hu : TwoPeriodSwapSymm a a' b b' u u') (hv : TwoPeriodSwapSymm a a' b b' v v')
    (hle : u.length ≤ v.length) : a.length + b.length ∣ v.length - u.length := by
  obtain ⟨ku, hku⟩ : ∃ k : ℕ, u.length = k * (a.length + b.length) + a.length := by
    rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.length_eq
    · obtain ⟨k, hk⟩ := h1.length_eq; exact ⟨k, by rw [hk, ha, hb]⟩
  obtain ⟨kv, hkv⟩ : ∃ k : ℕ, v.length = k * (a.length + b.length) + a.length := by
    rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.length_eq
    · obtain ⟨k, hk⟩ := h1.length_eq; exact ⟨k, by rw [hk, ha, hb]⟩
  rw [hku, hkv]; exact dvd_sub_of_add_mul (by omega)

end AlternatingPowersAndTwoPeriod

section UnifiedFourPeriod

variable {A : Type*}

/-- Unified alternating four-periodic family: `startFlip = false` starts with `a`
(`FourPeriod a a' b b' endAlt w`), while `startFlip = true` starts with `a'`
(`FourPeriod a' a b' b endAlt w`). -/
def FourPeriodAny (a a' b b' : List A) (startFlip endAlt : Bool) (w : List A) : Prop :=
  cond startFlip (FourPeriod a' a b' b endAlt w) (FourPeriod a a' b b' endAlt w)

lemma fourPeriodAny_def (a a' b b' : List A) (startFlip endAlt : Bool) (w : List A) :
    FourPeriodAny a a' b b' startFlip endAlt w =
      cond startFlip (FourPeriod a' a b' b endAlt w) (FourPeriod a a' b b' endAlt w) := rfl

@[simp, grind =] lemma fourPeriodAny_iff {a a' b b' : List A} {startFlip endAlt : Bool}
    {w : List A} :
    FourPeriodAny a a' b b' startFlip endAlt w ↔
      cond startFlip (FourPeriod a' a b' b endAlt w) (FourPeriod a a' b b' endAlt w) := Iff.rfl

@[grind =] lemma fourPeriodAny_false (a a' b b' : List A) (endAlt : Bool) (w : List A) :
    FourPeriodAny a a' b b' false endAlt w ↔ FourPeriod a a' b b' endAlt w := Iff.rfl

@[grind =] lemma fourPeriodAny_true (a a' b b' : List A) (endAlt : Bool) (w : List A) :
    FourPeriodAny a a' b b' true endAlt w ↔ FourPeriod a' a b' b endAlt w := Iff.rfl

lemma fourPeriodAny_swap_params (a a' b b' : List A) (s e : Bool) (w : List A) :
    FourPeriodAny a' a b' b (!s) e w ↔ FourPeriodAny a a' b b' s e w := by cases s <;> simp

lemma fourPeriodAny_self (a a' b b' : List A) (s : Bool) :
    FourPeriodAny a a' b b' s false (cond s a' a) := by
  cases s
  · exact fourPeriod_self a a' b b'
  · exact fourPeriod_self a' a b' b

/-- Characterization of `FourPeriod` via `altWordPow`. -/
lemma fourPeriod_iff_exists_altWordPow {a a' b b' : List A} {e : Bool} {w : List A} :
    FourPeriod a a' b b' e w ↔
      ∃ n : ℕ, decide (n % 2 = 1) = e ∧ w = a ++ altWordPow (b' ++ a') (b ++ a) n := by
  rw [fourPeriod_iff]; constructor
  · rintro ⟨k, rfl⟩; refine ⟨2 * k + cond e 1 0, by cases e <;> simp [Nat.mul_mod_right], ?_⟩
    cases e
    · simp only [Bool.cond_false, Nat.add_zero, altWordPow_two_mul, List.append_assoc,
        List.append_nil]
    · simp only [Bool.cond_true, altWordPow_two_mul_add_one, List.append_assoc]
  · rintro ⟨n, hn, rfl⟩; refine ⟨n / 2, ?_⟩
    rw [altWordPow_eq_wordPow, hn]; simp only [List.append_assoc]

/-- Suffix-alternation decomposition of `FourPeriodAny`. -/
lemma fourPeriodAny_iff_exists_altWordPow {a a' b b' : List A} {s e : Bool} {w : List A} :
    FourPeriodAny a a' b b' s e w ↔
      ∃ n : ℕ, decide (n % 2 = 1) = e ∧
        w = cond s a' a ++
          cond s (altWordPow (b ++ a) (b' ++ a') n) (altWordPow (b' ++ a') (b ++ a) n) := by
  cases s
  · simpa only [fourPeriodAny_false, Bool.cond_false] using
      fourPeriod_iff_exists_altWordPow (a := a) (a' := a') (b := b) (b' := b') (e := e) (w := w)
  · simpa only [fourPeriodAny_true, Bool.cond_true] using
      fourPeriod_iff_exists_altWordPow (a := a') (a' := a) (b := b') (b' := b) (e := e) (w := w)

/-- Prefix-alternation decomposition of `FourPeriodAny`. -/
lemma fourPeriodAny_iff_exists_prefix_altWordPow {a a' b b' : List A} {s e : Bool} {w : List A} :
    FourPeriodAny a a' b b' s e w ↔
      ∃ n : ℕ, decide (n % 2 = 1) = e ∧
        w = cond s (altWordPow (a' ++ b) (a ++ b') n) (altWordPow (a ++ b') (a' ++ b) n) ++
          cond (s ^^ e) a' a := by
  rw [fourPeriodAny_iff_exists_altWordPow]
  constructor <;> rintro ⟨n, hn, rfl⟩ <;> refine ⟨n, hn, ?_⟩
  · cases s
    · simpa [← hn] using altWordPow_shift_left a a' b b' n
    · have h := altWordPow_shift_left a' a b' b n
      cases hpar : decide (n % 2 = 1) <;> simpa [hpar, ← hn] using h
  · cases s
    · simpa [← hn] using (altWordPow_shift_left a a' b b' n).symm
    · have h := (altWordPow_shift_left a' a b' b n).symm
      cases hpar : decide (n % 2 = 1) <;> simpa [hpar, ← hn] using h

private lemma length_alt_tails {a a' b b' : List A}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (s : Bool) (n : ℕ) :
    (cond s (altWordPow (b ++ a) (b' ++ a') n)
      (altWordPow (b' ++ a') (b ++ a) n)).length = n * (a.length + b.length) := by
  cases s
  · simpa [ha, hb, Nat.add_comm] using
      length_altWordPow (u := b' ++ a') (v := b ++ a) (by simp [ha, hb]) n
  · simpa [ha, hb, Nat.add_comm] using
      length_altWordPow (u := b ++ a) (v := b' ++ a') (by simp [ha, hb]) n

private lemma length_alt_heads {a a' b b' : List A}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (s : Bool) (n : ℕ) :
    (cond s (altWordPow (a' ++ b) (a ++ b') n)
      (altWordPow (a ++ b') (a' ++ b) n)).length = n * (a.length + b.length) := by
  cases s
  · simpa [ha, hb] using length_altWordPow (u := a ++ b') (v := a' ++ b) (by simp [ha, hb]) n
  · simpa [ha, hb] using length_altWordPow (u := a' ++ b) (v := a ++ b') (by simp [ha, hb]) n

/-- Length formula for `FourPeriod`. -/
lemma FourPeriod.length_eq {a a' b b' w : List A} {e : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (h : FourPeriod a a' b b' e w) :
    ∃ k : ℕ, w.length = a.length + (2 * k + cond e 1 0) * (a.length + b.length) := by
  rw [fourPeriod_iff] at h; rcases h with ⟨k, rfl⟩; refine ⟨k, ?_⟩
  cases e <;> simp only [Bool.cond_false, Bool.cond_true, List.append_nil, List.length_append,
      length_wordPow, ← ha, ← hb, Nat.add_zero]
  · rw [show b.length + a.length + b.length + a.length = 2 * (a.length + b.length) by omega,
      ← Nat.mul_assoc, Nat.mul_comm k 2]
  · rw [show b.length + a.length + b.length + a.length = 2 * (a.length + b.length) by omega,
      ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.add_mul, Nat.one_mul]; omega

/-- Length formula for `FourPeriodAny` in terms of `(k, endAlt)`. -/
lemma FourPeriodAny.length_eq {a a' b b' w : List A} {s e : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (h : FourPeriodAny a a' b b' s e w) :
    ∃ k : ℕ, w.length = a.length + (2 * k + cond e 1 0) * (a.length + b.length) := by
  cases s
  · exact FourPeriod.length_eq ha hb ((fourPeriodAny_false a a' b b' e w).mp h)
  · simpa [ha, hb] using
      FourPeriod.length_eq ha.symm hb.symm ((fourPeriodAny_true a a' b b' e w).mp h)

/-- Length formula for `FourPeriodAny` in terms of block count `n`. -/
lemma FourPeriodAny.length_eq_alt {a a' b b' w : List A} {s e : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (h : FourPeriodAny a a' b b' s e w) :
    ∃ n : ℕ, decide (n % 2 = 1) = e ∧ w.length = a.length + n * (a.length + b.length) := by
  obtain ⟨k, hk⟩ := h.length_eq ha hb
  exact ⟨2 * k + cond e 1 0, by cases e <;> simp [Nat.mul_mod_right], hk⟩

/-- Every word in `FourPeriodAny` has length at least `a.length`. -/
lemma FourPeriodAny.length_ge {a a' b b' w : List A} {s e : Bool}
    (ha : a.length = a'.length) (h : FourPeriodAny a a' b b' s e w) : a.length ≤ w.length := by
  obtain ⟨n, _, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp h; cases s <;> simp [ha]

/-- Differences in length between elements of `FourPeriodAny` are divisible by `|a| + |b|`. -/
lemma FourPeriodAny.dvd_sub_length {a a' b b' u v : List A} {s₁ e₁ s₂ e₂ : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length)
    (hu : FourPeriodAny a a' b b' s₁ e₁ u) (hv : FourPeriodAny a a' b b' s₂ e₂ v)
    (hle : u.length ≤ v.length) : a.length + b.length ∣ v.length - u.length := by
  obtain ⟨nu, _, hnu⟩ := hu.length_eq_alt ha hb; obtain ⟨nv, _, hnv⟩ := hv.length_eq_alt ha hb
  rw [hnu, hnv, Nat.add_comm a.length (nu * _), Nat.add_comm a.length (nv * _)]
  exact dvd_sub_of_add_mul (a := a.length) (d := a.length + b.length) (ku := nu) (kv := nv)
    (by omega)

/-- Equal-length elements of `FourPeriodAny` with `a ≠ []` have equal `endAlt` flags. -/
lemma FourPeriodAny.endAlt_eq_of_length_eq {a a' b b' u v : List A} {s₁ e₁ s₂ e₂ : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (ha_ne : a ≠ [])
    (hu : FourPeriodAny a a' b b' s₁ e₁ u) (hv : FourPeriodAny a a' b b' s₂ e₂ v)
    (hlen : u.length = v.length) : e₁ = e₂ := by
  obtain ⟨nu, hnu_e, hnu_l⟩ := hu.length_eq_alt ha hb
  obtain ⟨nv, hnv_e, hnv_l⟩ := hv.length_eq_alt ha hb
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
  have hn_eq := mul_eq_of_add_eq (a := a.length) (d := a.length + b.length) (by omega)
    (by omega : nu * (a.length + b.length) + a.length = nv * (a.length + b.length) + a.length)
  rw [← hnu_e, ← hnv_e, hn_eq]

/-- Equal-length elements of `FourPeriodAny` with the same `startFlip` and `a ≠ []` are equal. -/
lemma FourPeriodAny.eq_of_same_start_length_eq {a a' b b' u v : List A} {s e₁ e₂ : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (ha_ne : a ≠ [])
    (hu : FourPeriodAny a a' b b' s e₁ u) (hv : FourPeriodAny a a' b b' s e₂ v)
    (hlen : u.length = v.length) : u = v := by
  obtain ⟨nu, _, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp hu
  obtain ⟨nv, _, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp hv
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
  have hla : (cond s a' a).length = a.length := by cases s <;> simp [ha]
  simp only [List.length_append, length_alt_tails ha hb, hla] at hlen
  have hnu_eq := mul_eq_of_add_eq (a := a.length) (d := a.length + b.length) (by omega)
    (by omega : nu * (a.length + b.length) + a.length = nv * (a.length + b.length) + a.length)
  subst hnu_eq; rfl

/-- Appending the next alternating tail block preserves `FourPeriodAny` and flips `endAlt`. -/
lemma FourPeriodAny.append_tail {a a' b b' w : List A} {s e : Bool}
    (h : FourPeriodAny a a' b b' s e w) :
    FourPeriodAny a a' b b' s (!e) (w ++ fourPeriodTail a a' b b' (!(s ^^ e))) := by
  cases s
  · rw [fourPeriodAny_false] at h ⊢
    rw [Bool.false_xor, ← fourPeriodTail_not a a' b b' e]; exact FourPeriod.append_tail h
  · rw [fourPeriodAny_true] at h ⊢; rw [Bool.true_xor, Bool.not_not]; exact FourPeriod.append_tail h

/-- Prepending the matching alternating head block preserves `FourPeriodAny` and flips both
`startFlip` and `endAlt`. -/
lemma FourPeriodAny.prepend_head {a a' b b' w : List A} {s e : Bool}
    (h : FourPeriodAny a a' b b' s e w) :
    FourPeriodAny a a' b b' (!s) (!e) (cond s (a ++ b') (a' ++ b) ++ w) := by
  obtain ⟨n, hn, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp h
  rw [fourPeriodAny_iff_exists_altWordPow]; refine ⟨n + 1, ?_, ?_⟩
  · rw [← hn]; rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · simp [hm, show (n + 1) % 2 = 1 by omega]
    · simp [hm, show (n + 1) % 2 = 0 by omega]
  · cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_false, Bool.cond_true,
      altWordPow_succ, List.append_assoc]

/-- Appending `n` alternating tail blocks on the right preserves `FourPeriodAny`. -/
lemma FourPeriodAny.append_altWordPow {a a' b b' w : List A} {s e : Bool}
    (h : FourPeriodAny a a' b b' s e w) (n : ℕ) :
    FourPeriodAny a a' b b' s (e ^^ decide (n % 2 = 1))
      (w ++ cond (s ^^ e) (altWordPow (b ++ a) (b' ++ a') n)
        (altWordPow (b' ++ a') (b ++ a) n)) := by
  obtain ⟨m, hm, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp h
  rw [fourPeriodAny_iff_exists_altWordPow]; refine ⟨m + n, ?_, ?_⟩
  · rw [← hm]; rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [Nat.add_mod, h1, h2]
  · rw [List.append_assoc, ← hm]; cases s <;> cases hpar : decide (m % 2 = 1) <;>
      simp only [Bool.cond_false, Bool.cond_true, Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true, altWordPow_add, hpar]

/-- Prepending `n` alternating head blocks on the left preserves `FourPeriodAny`. -/
lemma FourPeriodAny.prepend_altWordPow {a a' b b' w : List A} {s e : Bool}
    (h : FourPeriodAny a a' b b' s e w) (n : ℕ) :
    FourPeriodAny a a' b b' (s ^^ decide (n % 2 = 1)) (e ^^ decide (n % 2 = 1))
      (cond (s ^^ decide (n % 2 = 1)) (altWordPow (a' ++ b) (a ++ b') n)
        (altWordPow (a ++ b') (a' ++ b) n) ++ w) := by
  obtain ⟨m, hm, rfl⟩ := fourPeriodAny_iff_exists_prefix_altWordPow.mp h
  rw [fourPeriodAny_iff_exists_prefix_altWordPow]; refine ⟨n + m, ?_, ?_⟩
  · rw [← hm]; rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [Nat.add_mod, h1, h2]
  · rw [← List.append_assoc]
    have hxor : ((s ^^ decide (n % 2 = 1)) ^^ (e ^^ decide (n % 2 = 1))) = (s ^^ e) := by
      cases s <;> cases e <;> cases decide (n % 2 = 1) <;> rfl
    rw [hxor]; congr 1; cases s <;> cases hn : decide (n % 2 = 1) <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.cond_false,
        Bool.cond_true, altWordPow_add, hn]

/-- Prefix block decomposition for `u, v` with the same `startFlip` and `u.length ≤ v.length`. -/
lemma FourPeriodAny.isPrefix_of_length_le {a a' b b' u v : List A} {s eu ev : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (ha_ne : a ≠ [])
    (hu : FourPeriodAny a a' b b' s eu u) (hv : FourPeriodAny a a' b b' s ev v)
    (hle : u.length ≤ v.length) :
    u <+: v ∧ ∃ d : ℕ, decide (d % 2 = 1) = (eu ^^ ev) ∧
      v = u ++ cond (s ^^ eu) (altWordPow (b ++ a) (b' ++ a') d)
        (altWordPow (b' ++ a') (b ++ a) d) := by
  obtain ⟨nu, hnu_e, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp hu
  obtain ⟨nv, hnv_e, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp hv
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
  have hla : (cond s a' a).length = a.length := by cases s <;> simp [ha]
  simp only [List.length_append, length_alt_tails ha hb, hla] at hle
  have hnu_le := mul_le_of_add_le (a := a.length) (d := a.length + b.length) (by omega)
    (by omega : nu * (a.length + b.length) + a.length ≤ nv * (a.length + b.length) + a.length)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnu_le
  have hd_par : decide (d % 2 = 1) = (eu ^^ ev) := by
    rw [← hnu_e, ← hnv_e]; rcases Nat.mod_two_eq_zero_or_one nu with hn | hn <;>
      rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;> simp [Nat.add_mod, hn, hd]
  have hv_eq : cond s a' a ++ cond s (altWordPow (b ++ a) (b' ++ a') (nu + d))
        (altWordPow (b' ++ a') (b ++ a) (nu + d)) =
      (cond s a' a ++ cond s (altWordPow (b ++ a) (b' ++ a') nu)
        (altWordPow (b' ++ a') (b ++ a) nu)) ++
      cond (s ^^ eu) (altWordPow (b ++ a) (b' ++ a') d) (altWordPow (b' ++ a') (b ++ a) d) := by
    rw [← hnu_e]; cases s <;> cases hpar : decide (nu % 2 = 1) <;>
      simp only [Bool.cond_false, Bool.cond_true, Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true, altWordPow_add, hpar, List.append_assoc]
  exact ⟨⟨_, hv_eq.symm⟩, d, hd_par, hv_eq⟩

/-- Suffix block decomposition for `u, v` with matching end-track `(su ^^ eu) = (sv ^^ ev)` and
`u.length ≤ v.length`. -/
lemma FourPeriodAny.isSuffix_of_length_le {a a' b b' u v : List A} {su eu sv ev : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (ha_ne : a ≠ [])
    (hu : FourPeriodAny a a' b b' su eu u) (hv : FourPeriodAny a a' b b' sv ev v)
    (hsame_end : (su ^^ eu) = (sv ^^ ev)) (hle : u.length ≤ v.length) :
    u <:+ v ∧ ∃ d : ℕ, decide (d % 2 = 1) = (su ^^ sv) ∧
      v = cond sv (altWordPow (a' ++ b) (a ++ b') d)
        (altWordPow (a ++ b') (a' ++ b) d) ++ u := by
  obtain ⟨nu, hnu_e, rfl⟩ := fourPeriodAny_iff_exists_prefix_altWordPow.mp hu
  obtain ⟨nv, hnv_e, rfl⟩ := fourPeriodAny_iff_exists_prefix_altWordPow.mp hv
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
  have hla1 : (cond (su ^^ eu) a' a).length = a.length := by cases (su ^^ eu) <;> simp [ha]
  have hla2 : (cond (sv ^^ ev) a' a).length = a.length := by cases (sv ^^ ev) <;> simp [ha]
  simp only [List.length_append, length_alt_heads ha hb, hla1, hla2] at hle
  have hnu_le := mul_le_of_add_le (a := a.length) (d := a.length + b.length) (by omega) hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnu_le
  have hd_par : decide (d % 2 = 1) = (su ^^ sv) := by
    have heq : (su ^^ decide (nu % 2 = 1)) = (sv ^^ decide ((d + nu) % 2 = 1)) := by
      simpa [hnu_e, hnv_e, Nat.add_comm] using hsame_end
    rcases Nat.mod_two_eq_zero_or_one nu with hn | hn <;>
      rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
      cases su <;> cases sv <;> simp [Nat.add_mod, hn, hd] at heq ⊢
  have hv_eq : cond sv (altWordPow (a' ++ b) (a ++ b') (nu + d))
      (altWordPow (a ++ b') (a' ++ b) (nu + d)) ++ cond (sv ^^ ev) a' a =
      cond sv (altWordPow (a' ++ b) (a ++ b') d) (altWordPow (a ++ b') (a' ++ b) d) ++
      (cond su (altWordPow (a' ++ b) (a ++ b') nu)
        (altWordPow (a ++ b') (a' ++ b) nu) ++ cond (su ^^ eu) a' a) := by
    rw [hsame_end, Nat.add_comm nu d, ← List.append_assoc]; congr 1
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;> cases su <;> cases sv <;>
      simp [hd] at hd_par ⊢
    all_goals simp [altWordPow_add, hd]
  exact ⟨⟨_, hv_eq.symm⟩, d, hd_par, hv_eq⟩

/-- Prefix block extraction of length `m * (|a| + |b|)` from `FourPeriodAny`. -/
lemma FourPeriodAny.take_of_mul {a a' b b' w : List A} {s e : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (h : FourPeriodAny a a' b b' s e w)
    {m : ℕ} (hm : m * (a.length + b.length) ≤ w.length - a.length) :
    w.take (m * (a.length + b.length)) =
      cond s (altWordPow (a' ++ b) (a ++ b') m) (altWordPow (a ++ b') (a' ++ b) m) := by
  obtain ⟨n, _, rfl⟩ := fourPeriodAny_iff_exists_prefix_altWordPow.mp h
  have ha_len : (cond (s ^^ e) a' a).length = a.length := by cases (s ^^ e) <;> simp [ha]
  have hlen := length_alt_heads ha hb s n
  by_cases hab : a.length + b.length = 0
  · obtain ⟨rfl, rfl⟩ : a = [] ∧ b = [] := ⟨List.length_eq_zero_iff.mp (by omega),
      List.length_eq_zero_iff.mp (by omega)⟩
    obtain ⟨rfl, rfl⟩ : a' = [] ∧ b' = [] := ⟨List.length_eq_zero_iff.mp (by simpa using ha.symm),
      List.length_eq_zero_iff.mp (by simpa using hb.symm)⟩
    cases s <;> simp [altWordPow_self, wordPow_nil]
  · simp only [List.length_append, ha_len, hlen] at hm
    have hmn := Nat.le_of_mul_le_mul_right (by omega : m * (a.length + b.length) ≤ n * _)
      (Nat.pos_of_ne_zero hab)
    rw [List.take_append_of_le_length (by rw [hlen]; exact Nat.mul_le_mul_right _ hmn)]
    have hc := cond_altWordPow_take (u := a ++ b') (v := a' ++ b) (by simp [ha, hb]) s hmn
    rwa [List.length_append, ← hb] at hc

/-- Suffix block extraction of length `m * (|a| + |b|)` from `FourPeriodAny`. -/
lemma FourPeriodAny.drop_of_mul {a a' b b' w : List A} {s e : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (h : FourPeriodAny a a' b b' s e w)
    {m : ℕ} (hm : m * (a.length + b.length) ≤ w.length - a.length) :
    w.drop (w.length - m * (a.length + b.length)) =
      cond (s ^^ e ^^ decide (m % 2 = 1)) (altWordPow (b ++ a) (b' ++ a') m)
        (altWordPow (b' ++ a') (b ++ a) m) := by
  obtain ⟨n, hn, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp h
  have ha_len : (cond s a' a).length = a.length := by cases s <;> simp [ha]
  have hlen := length_alt_tails ha hb s n
  by_cases hab : a.length + b.length = 0
  · obtain ⟨rfl, rfl⟩ : a = [] ∧ b = [] := ⟨List.length_eq_zero_iff.mp (by omega),
      List.length_eq_zero_iff.mp (by omega)⟩
    obtain ⟨rfl, rfl⟩ : a' = [] ∧ b' = [] := ⟨List.length_eq_zero_iff.mp (by simpa using ha.symm),
      List.length_eq_zero_iff.mp (by simpa using hb.symm)⟩
    cases (s ^^ e ^^ decide (m % 2 = 1)) <;> simp [altWordPow_self, wordPow_nil]
  · simp only [List.length_append, ha_len, hlen] at hm
    have hmn := Nat.le_of_mul_le_mul_right (by omega : m * (a.length + b.length) ≤ n * _)
      (Nat.pos_of_ne_zero hab)
    have hdrop_pos : (cond s a' a).length + (n - m) * (a.length + b.length) =
        (cond s a' a ++ cond s (altWordPow (b ++ a) (b' ++ a') n)
          (altWordPow (b' ++ a') (b ++ a) n)).length - m * (a.length + b.length) := by
      simp only [List.length_append, ha_len, hlen]; rw [Nat.sub_mul]; omega
    rw [← hdrop_pos, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
      List.nil_append, show (cond s a' a).length + (n - m) * (a.length + b.length) -
        (cond s a' a).length = (n - m) * (a.length + b.length) by omega]
    have hd := cond_altWordPow_drop (u := b' ++ a') (v := b ++ a) (by simp [ha, hb]) s
      (Nat.sub_le n m)
    rw [show (b' ++ a').length = a.length + b.length by simp [ha, hb, Nat.add_comm],
      show n - (n - m) = m by omega] at hd
    have hpar : (s ^^ decide ((n - m) % 2 = 1)) = (s ^^ e ^^ decide (m % 2 = 1)) := by
      rw [← hn]; obtain ⟨d, hd2⟩ := Nat.exists_eq_add_of_le hmn; rw [hd2, Nat.add_sub_cancel_left]
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
        rcases Nat.mod_two_eq_zero_or_one d with hd3 | hd3 <;>
        cases s <;> simp [Nat.add_mod, hm2, hd3]
    rwa [hpar] at hd

/-- When `a' = a` and `b' = b`, `FourPeriodAny` is independent of `startFlip`. -/
lemma fourPeriodAny_eq_params_iff (a b : List A) (s e : Bool) (w : List A) :
    FourPeriodAny a a b b s e w ↔ FourPeriod a a b b e w := by cases s <;> simp

/-- Merging overlapping `FourPeriodAny` words when start/end tracks are aligned. -/
lemma FourPeriodAny.borderMerge_of_aligned
    {a a' b b' w y y' : List A} {sw ew sy ey sy' ey' : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (ha_ne : a ≠ [])
    (hw : FourPeriodAny a a' b b' sw ew w) (hy : FourPeriodAny a a' b b' sy ey y)
    (hy' : FourPeriodAny a a' b b' sy' ey' y')
    (hstart : sw = sy') (hend : (sw ^^ ew) = (sy ^^ ey)) (hle : w.length ≤ y'.length) :
    FourPeriodAny a a' b b' sy (ey ^^ ey' ^^ ew) (borderMerge y w y') := by
  subst hstart; obtain ⟨_, d, hd, hy'_eq⟩ := hw.isPrefix_of_length_le ha hb ha_ne hy' hle
  rw [borderMerge_def, hy'_eq, List.drop_left, hend]
  have hmerge := hy.append_altWordPow d
  have hx : (ey ^^ (ey' ^^ ew)) = (ey ^^ ey' ^^ ew) := by
    cases ey <;> cases ey' <;> cases ew <;> rfl
  rwa [hd, Bool.xor_comm ew ey', hx] at hmerge

private lemma FourPeriodAny.borderMerge_of_eq_params
    {a b w y y' : List A} {sw ew sy ey sy' ey' : Bool} (ha : a ≠ [])
    (hw : FourPeriodAny a a b b sw ew w) (hy : FourPeriodAny a a b b sy ey y)
    (hy' : FourPeriodAny a a b b sy' ey' y') (hle : w.length ≤ y'.length) :
    FourPeriodAny a a b b sy (ey ^^ ey' ^^ ew) (borderMerge y w y') := by
  have hw' := (fourPeriodAny_eq_params_iff a b (sy ^^ ey ^^ ew) ew w).mpr
    ((fourPeriodAny_eq_params_iff a b sw ew w).mp hw)
  have hy'' := (fourPeriodAny_eq_params_iff a b (sy ^^ ey ^^ ew) ey' y').mpr
    ((fourPeriodAny_eq_params_iff a b sy' ey' y').mp hy')
  have hend : ((sy ^^ ey ^^ ew) ^^ ew) = (sy ^^ ey) := by
    cases sy <;> cases ey <;> cases ew <;> rfl
  exact hw'.borderMerge_of_aligned rfl rfl ha hy hy'' rfl hend hle

/-- Extracting the leading `a` or `a'` block of length `a.length` from `FourPeriodAny`. -/
lemma FourPeriodAny.take_first_a {a a' b b' w : List A} {s e : Bool}
    (ha : a.length = a'.length) (hw : FourPeriodAny a a' b b' s e w) :
    w.take a.length = cond s a' a := by
  obtain ⟨n, _, rfl⟩ := fourPeriodAny_iff_exists_altWordPow.mp hw
  have hlen : (cond s a' a).length = a.length := by cases s <;> simp [ha]
  rw [← hlen, List.take_append_of_le_length le_rfl, List.take_length]

/-- Extracting the trailing `a` or `a'` block of length `a.length` from `FourPeriodAny`. -/
lemma FourPeriodAny.drop_last_a {a a' b b' w : List A} {s e : Bool}
    (ha : a.length = a'.length) (hw : FourPeriodAny a a' b b' s e w) :
    w.drop (w.length - a.length) = cond (s ^^ e) a' a := by
  obtain ⟨n, _, rfl⟩ := fourPeriodAny_iff_exists_prefix_altWordPow.mp hw
  have hlen : (cond (s ^^ e) a' a).length = a.length := by cases (s ^^ e) <;> simp [ha]
  rw [List.length_append, hlen, Nat.add_sub_cancel, List.drop_left]

private lemma FourPeriodAny.startFlip_eq_of_isPrefix
    {a a' b b' w y' : List A} {sw ew sy' ey' : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (hne : a ≠ a' ∨ b ≠ b')
    (hw : FourPeriodAny a a' b b' sw ew w) (hy' : FourPeriodAny a a' b b' sy' ey' y')
    (hpre : w <+: y') (hlong : (b = [] ∧ b' = []) ∨ 2 * a.length + b.length ≤ w.length) :
    sw = sy' := by
  have htake_eq : ∀ k : ℕ, k ≤ w.length → w.take k = y'.take k := fun k hk ↦ by
    have h1 := congrArg (List.take k) (List.prefix_iff_eq_take.mp hpre)
    rwa [List.take_take, Nat.min_eq_left hk] at h1
  rcases eq_or_ne b [] with rfl | hb_ne
  · have hb'0 : b' = [] := List.length_eq_zero_iff.mp (by simpa using hb.symm)
    subst hb'0; have ha_ne' : a ≠ a' := by tauto
    have h := htake_eq a.length (hw.length_ge ha)
    rw [hw.take_first_a ha, hy'.take_first_a ha] at h
    cases sw <;> cases sy' <;> simp only [Bool.cond_false, Bool.cond_true] at h
    · rfl
    · exact absurd h ha_ne'
    · exact absurd h.symm ha_ne'
    · rfl
  · have hw_len : 2 * a.length + b.length ≤ w.length :=
      hlong.elim (fun ⟨hb0, _⟩ ↦ (hb_ne hb0).elim) id
    have hy'_len : 2 * a.length + b.length ≤ y'.length := hw_len.trans hpre.length_le
    have htw : w.take (a.length + b.length) = cond sw (a' ++ b) (a ++ b') := by
      simpa using hw.take_of_mul ha hb (m := 1) (by omega)
    have hty : y'.take (a.length + b.length) = cond sy' (a' ++ b) (a ++ b') := by
      simpa using hy'.take_of_mul ha hb (m := 1) (by omega)
    have h := htake_eq (a.length + b.length) (by omega); rw [htw, hty] at h
    cases sw <;> cases sy' <;> simp only [Bool.cond_false, Bool.cond_true] at h
    · rfl
    · obtain ⟨rfl, hb_eq⟩ := List.append_inj h ha
      exact False.elim (hne.elim (fun h1 ↦ h1 rfl) (fun h1 ↦ h1 hb_eq.symm))
    · obtain ⟨ha_eq, hb_eq⟩ := List.append_inj h ha.symm
      exact False.elim (hne.elim (fun h1 ↦ h1 ha_eq.symm) (fun h1 ↦ h1 hb_eq))
    · rfl

private lemma FourPeriodAny.end_xor_eq_of_isSuffix
    {a a' b b' w y : List A} {sw ew sy ey : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (hne : a ≠ a' ∨ b ≠ b')
    (hw : FourPeriodAny a a' b b' sw ew w) (hy : FourPeriodAny a a' b b' sy ey y)
    (hsuf : w <:+ y) (hlong : (b = [] ∧ b' = []) ∨ 2 * a.length + b.length ≤ w.length) :
    (sw ^^ ew) = (sy ^^ ey) := by
  have hdrop_eq : ∀ k : ℕ, k ≤ w.length → w.drop (w.length - k) = y.drop (y.length - k) :=
    fun k hk ↦ by
      have h2 := List.suffix_iff_eq_drop.mp ((List.drop_suffix (w.length - k) w).trans hsuf)
      have hlen_d : (w.drop (w.length - k)).length = k := by rw [List.length_drop]; omega
      rwa [hlen_d] at h2
  rcases eq_or_ne b [] with rfl | hb_ne
  · have hb'0 : b' = [] := List.length_eq_zero_iff.mp (by simpa using hb.symm)
    subst hb'0; have ha_ne' : a ≠ a' := by tauto
    have h := hdrop_eq a.length (hw.length_ge ha)
    rw [hw.drop_last_a ha, hy.drop_last_a ha] at h
    cases h1 : (sw ^^ ew) <;> cases h2 : (sy ^^ ey) <;>
      simp only [h1, h2, Bool.cond_false, Bool.cond_true] at h
    · rfl
    · exact absurd h ha_ne'
    · exact absurd h.symm ha_ne'
    · rfl
  · have hw_len : 2 * a.length + b.length ≤ w.length :=
      hlong.elim (fun ⟨hb0, _⟩ ↦ (hb_ne hb0).elim) id
    have hy_len : 2 * a.length + b.length ≤ y.length := hw_len.trans hsuf.length_le
    have hdw : w.drop (w.length - (a.length + b.length)) =
        cond (sw ^^ ew) (b' ++ a') (b ++ a) := by
      have hd := hw.drop_of_mul ha hb (m := 1) (by omega)
      cases h1 : (sw ^^ ew) <;> simpa [h1] using hd
    have hdy : y.drop (y.length - (a.length + b.length)) =
        cond (sy ^^ ey) (b' ++ a') (b ++ a) := by
      have hd := hy.drop_of_mul ha hb (m := 1) (by omega)
      cases h2 : (sy ^^ ey) <;> simpa [h2] using hd
    have h := hdrop_eq (a.length + b.length) (by omega); rw [hdw, hdy] at h
    cases h1 : (sw ^^ ew) <;> cases h2 : (sy ^^ ey)
    · rfl
    · simp only [h1, h2, Bool.cond_false, Bool.cond_true] at h
      obtain ⟨rfl, ha_eq⟩ := List.append_inj h hb
      exact False.elim (hne.elim (fun h3 ↦ h3 ha_eq) (fun h3 ↦ h3 rfl))
    · simp only [h1, h2, Bool.cond_true, Bool.cond_false] at h
      obtain ⟨hb_eq, ha_eq⟩ := List.append_inj h hb.symm
      exact False.elim (hne.elim (fun h3 ↦ h3 ha_eq.symm) (fun h3 ↦ h3 hb_eq.symm))
    · rfl

/-- Closure of `FourPeriodAny` under `borderMerge y w y'` when `w <:+ y`, `w <+: y'`, and
either `b = b' = []` or `2 * a.length + b.length ≤ w.length`. -/
lemma FourPeriodAny.borderMerge
    {a a' b b' w y y' : List A} {sw ew sy ey sy' ey' : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (ha_ne : a ≠ [])
    (hw : FourPeriodAny a a' b b' sw ew w) (hy : FourPeriodAny a a' b b' sy ey y)
    (hy' : FourPeriodAny a a' b b' sy' ey' y') (hw_suf : w <:+ y) (hw_pre : w <+: y')
    (hlong : (b = [] ∧ b' = []) ∨ 2 * a.length + b.length ≤ w.length) :
    FourPeriodAny a a' b b' sy (ey ^^ ey' ^^ ew) (borderMerge y w y') := by
  by_cases heq : a = a' ∧ b = b'
  · rcases heq with ⟨rfl, rfl⟩; exact hw.borderMerge_of_eq_params ha_ne hy hy' hw_pre.length_le
  · have hne : a ≠ a' ∨ b ≠ b' := not_and_or.mp heq
    exact hw.borderMerge_of_aligned ha hb ha_ne hy hy'
      (hw.startFlip_eq_of_isPrefix ha hb hne hy' hw_pre hlong)
      (hw.end_xor_eq_of_isSuffix ha hb hne hy hw_suf hlong) hw_pre.length_le

/-- Union `{a^{±1} :: (ba)^{±1}}` of all four alternating four-periodic families. -/
def FourPeriodSet (a a' b b' w : List A) : Prop :=
  ∃ s e : Bool, FourPeriodAny a a' b b' s e w

lemma fourPeriodSet_def (a a' b b' w : List A) :
    FourPeriodSet a a' b b' w = ∃ s e : Bool, FourPeriodAny a a' b b' s e w := rfl

@[simp, grind =] lemma fourPeriodSet_iff {a a' b b' w : List A} :
    FourPeriodSet a a' b b' w ↔ ∃ s e : Bool, FourPeriodAny a a' b b' s e w := Iff.rfl

lemma FourPeriodAny.mem_fourPeriodSet {a a' b b' w : List A} {s e : Bool}
    (h : FourPeriodAny a a' b b' s e w) : FourPeriodSet a a' b b' w := ⟨s, e, h⟩

lemma FourPeriod.mem_fourPeriodSet {a a' b b' w : List A} {e : Bool}
    (h : FourPeriod a a' b b' e w) : FourPeriodSet a a' b b' w := ⟨false, e, h⟩

lemma FourPeriodSet.length_ge {a a' b b' w : List A} (ha : a.length = a'.length)
    (h : FourPeriodSet a a' b b' w) : a.length ≤ w.length := by
  rcases h with ⟨_, _, hs⟩; exact hs.length_ge ha

lemma FourPeriodSet.dvd_sub_length {a a' b b' u v : List A}
    (ha : a.length = a'.length) (hb : b.length = b'.length)
    (hu : FourPeriodSet a a' b b' u) (hv : FourPeriodSet a a' b b' v) (hle : u.length ≤ v.length) :
    a.length + b.length ∣ v.length - u.length := by
  rcases hu with ⟨su, eu, hsu⟩; rcases hv with ⟨sv, ev, hsv⟩
  exact hsu.dvd_sub_length ha hb hsv hle

/-- Swap-symmetric pair membership in `{a^{±1} :: (ba)^{±1}}`: `w` and `w'` occupy opposite
starting tracks `s` and `!s` with the same ending alternation flag `e`. -/
def FourPeriodSwapSymm (a a' b b' w w' : List A) : Prop :=
  ∃ s e : Bool, FourPeriodAny a a' b b' s e w ∧ FourPeriodAny a a' b b' (!s) e w'

lemma fourPeriodSwapSymm_def (a a' b b' w w' : List A) :
    FourPeriodSwapSymm a a' b b' w w' =
      ∃ s e : Bool, FourPeriodAny a a' b b' s e w ∧ FourPeriodAny a a' b b' (!s) e w' := rfl

@[simp, grind =] lemma fourPeriodSwapSymm_iff {a a' b b' w w' : List A} :
    FourPeriodSwapSymm a a' b b' w w' ↔
      ∃ s e : Bool, FourPeriodAny a a' b b' s e w ∧ FourPeriodAny a a' b b' (!s) e w' := Iff.rfl

/-- Symmetry of `FourPeriodSwapSymm` in `(w, w')`. -/
lemma FourPeriodSwapSymm.symm {a a' b b' w w' : List A}
    (h : FourPeriodSwapSymm a a' b b' w w') : FourPeriodSwapSymm a a' b b' w' w := by
  rcases h with ⟨s, e, hw, hw'⟩; exact ⟨!s, e, hw', by simpa using hw⟩

lemma FourPeriodSwapSymm.left_mem {a a' b b' w w' : List A}
    (h : FourPeriodSwapSymm a a' b b' w w') : FourPeriodSet a a' b b' w := by
  rcases h with ⟨s, e, hw, _⟩; exact hw.mem_fourPeriodSet

lemma FourPeriodSwapSymm.right_mem {a a' b b' w w' : List A}
    (h : FourPeriodSwapSymm a a' b b' w w') : FourPeriodSet a a' b b' w' :=
  h.symm.left_mem

/-- Transfer from `TwoPeriodAlt a b` to `FourPeriod a a b b`. -/
lemma twoPeriodAlt_to_fourPeriod {a b w : List A} (h : TwoPeriodAlt a b w) :
    ∃ endAlt : Bool, FourPeriod a a b b endAlt w := by
  rw [twoPeriodAlt_iff_append_wordPow] at h; rcases h with ⟨k, rfl⟩
  have h4 : b ++ a ++ b ++ a = (b ++ a) ++ (b ++ a) := by simp [List.append_assoc]
  obtain ⟨m, rfl | rfl⟩ := nat_even_or_odd k
  · refine ⟨false, m, ?_⟩; rw [h4, wordPow_two_mul]; simp only [Bool.cond_false, List.append_nil]
  · refine ⟨true, m, ?_⟩; rw [h4, wordPow_add, wordPow_one, wordPow_two_mul]
    simp only [Bool.cond_true, List.append_assoc]

/-- Transfer from `FourPeriod a a b b` to `TwoPeriodAlt a b`. -/
lemma fourPeriod_to_twoPeriodAlt {a b w : List A} {endAlt : Bool}
    (h : FourPeriod a a b b endAlt w) : TwoPeriodAlt a b w := by
  rw [fourPeriod_iff] at h; rw [twoPeriodAlt_iff_append_wordPow]; rcases h with ⟨k, rfl⟩
  have h4 : b ++ a ++ b ++ a = (b ++ a) ++ (b ++ a) := by simp [List.append_assoc]
  cases endAlt
  · exact ⟨2 * k, by rw [h4, wordPow_two_mul]; simp only [Bool.cond_false, List.append_nil]⟩
  · exact ⟨2 * k + 1, by
      rw [h4, wordPow_add, wordPow_one, wordPow_two_mul]
      simp only [Bool.cond_true, List.append_assoc]⟩

/-- Equivalence between `TwoPeriodAlt a b` and `FourPeriod a a b b`. -/
lemma twoPeriodAlt_iff_exists_fourPeriod {a b w : List A} :
    TwoPeriodAlt a b w ↔ ∃ endAlt : Bool, FourPeriod a a b b endAlt w :=
  ⟨twoPeriodAlt_to_fourPeriod, fun ⟨_, h⟩ ↦ fourPeriod_to_twoPeriodAlt h⟩

/-- Equivalence between `TwoPeriodAlt a b` and `FourPeriodSet a a b b`. -/
lemma twoPeriodAlt_iff_fourPeriodSet {a b w : List A} :
    TwoPeriodAlt a b w ↔ FourPeriodSet a a b b w := by
  rw [twoPeriodAlt_iff_exists_fourPeriod, fourPeriodSet_iff]
  exact ⟨fun ⟨e, h⟩ ↦ ⟨false, e, h⟩,
    fun ⟨s, e, h⟩ ↦ ⟨e, (fourPeriodAny_eq_params_iff a b s e w).mp h⟩⟩

/-- Clean swap-symmetric corollary of `four_pattern_lemma` showing both `(w, flp p q w)` and
`(q, p)` satisfy `FourPeriodSwapSymm a a' b b'`. -/
theorem four_pattern_swapSymm {p q w : List A} (hpq : p.length = q.length)
    (hw_ne : w ≠ []) (hw_b : IsBorder p q w) (hw_two : IsTwoWayBorder p q w) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' w (flp p q w) ∧
      FourPeriodSwapSymm a a' b b' q p ∧
      (w.length < p.length → (b = [] ↔ p.length - w.length ∣ p.length)) := by
  obtain ⟨ε, a, a', b, b', ha, hb, ha_ne, hw_fp, hfw_fp, hlt⟩ :=
    four_pattern_lemma hpq hw_ne hw_b hw_two
  refine ⟨a, a', b, b', ha, hb, ha_ne, ⟨false, ε, hw_fp, hfw_fp⟩, ?_, fun h ↦ (hlt h).2.2.2.2⟩
  rcases Nat.lt_or_eq_of_le hw_b.length_le_left with hw_lt | hw_eq
  · obtain ⟨_, hp_eq, _, hq_eq, _⟩ := hlt hw_lt
    exact ⟨false, !ε, by rw [fourPeriodAny_false, hq_eq]; exact hw_fp.append_tail,
      by simp only [Bool.not_false]; rw [fourPeriodAny_true, hp_eq]; exact hfw_fp.append_tail⟩
  · have hw_p : w = p := hw_b.isSuffix.eq_of_length hw_eq
    have hw_q : w = q := hw_b.isPrefix.eq_of_length (hw_eq.trans hpq)
    have hflp_p : flp p q w = p := by
      rw [hw_p, flp_def, pflp_self_left, hpq, List.take_length, ← hw_q, hw_p]
    refine ⟨false, ε, ?_, ?_⟩
    · rwa [fourPeriodAny_false, ← hw_q]
    · simp only [Bool.not_false]; rwa [fourPeriodAny_true, ← hflp_p]

end UnifiedFourPeriod


end Papers.arxiv_2610_31967
