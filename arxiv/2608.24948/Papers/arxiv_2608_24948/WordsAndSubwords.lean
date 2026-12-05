module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "The equality cases
   $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures", arXiv:2608.24948,
   https://arxiv.org/abs/2608.24948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SubwordPoset
public import Mathlib.Data.Nat.Digits.Lemmas

import Mathlib.Data.List.InsertIdx
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary Digit Words, Odd Integer Encoding, and Subword Level Sets

This module formalizes the binary sum-of-digits function, the bijection between binary digit words
and odd integers $t \ge 3$, basic word statistics (letter counts, balance, reversal, complement,
and slot insertion), subword-poset bridges via `Subword (Fin 2)`, subword level sets $B_n^x(w)$,
and subword defects $\Delta^-_m(w)$ for Dawid Tarłowski's paper *The equality cases
$P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures* (`arXiv:2608.24948`).

## Main declarations

- `binDigitSum`: binary sum of digits $s(n)$ on $\mathbb{N}$.
- `oddPrefixCode`, `oddCode`, `oddCodeEquiv`: binary encoding $w \mapsto (1w1)_2$ identifying
  `List (Fin 2)` with `{t : ℕ // Odd t ∧ 3 ≤ t}`, together with the $L$/$R$ recurrence.
- `zeroCount`, `oneCount`, `wordBalance`, `wordCompl`, `insertDigit`: letter counts
  $\ell_0, \ell_1$, word balance $b(w) = \ell_1(w) - \ell_0(w)$, bitwise complement $\overline{w}$,
  and slot insertion $\iota^x_q(v)$.
- `subwords`, `levelSet`, `defect`: subword ideals $\mathrm{Sub}(w)$, subword level sets
  $B_n^x(w)$, and subword defects $\Delta^-_m(w) = 2|B_{2m-1}^{-1}(w)| - |B_{2m}^0(w)|$.

## Source correspondence

- `main2.tex`:
  - Introduction & Section 2.1 (odd integers as digit words): `binDigitSum`, `oddPrefixCode`,
    `oddCode`, `oddCodeEquiv`.
  - Section 2.2 (words, counts, balance, reversal, complement): `zeroCount`, `oneCount`,
    `wordBalance`, `wordCompl`.
  - Section 4 (subword order, prepend identities, level sets, parity/bounds, symmetries,
    defects, and insertion slots): `sublist_iff_subword`, `zero_cons_sublist_zero_cons_iff`,
    `one_cons_sublist_one_cons_iff`, `one_cons_sublist_zero_cons_iff`,
    `zero_cons_sublist_one_cons_iff`, `reverse_sublist_iff`, `wordCompl_sublist_iff`, `subwords`,
    `levelSet`, `defect`, `insertDigit`.
  - Section 5 (benchmark defect calculations on $w = 01$ and $w = 101$): `defect_zeroOne_one`,
    `defect_oneZeroOne_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped List

namespace Papers.arxiv_2608_24948

/-! ### Binary sum of digits -/

/-- Binary sum of digits $s(n)$ counting the number of ones in the base-$2$ expansion of $n$. -/
def binDigitSum (n : ℕ) : ℕ := (Nat.digits 2 n).sum
lemma binDigitSum_def (n : ℕ) : binDigitSum n = (Nat.digits 2 n).sum := rfl
@[simp] lemma binDigitSum_zero : binDigitSum 0 = 0 := by simp [binDigitSum]
@[simp] lemma binDigitSum_one : binDigitSum 1 = 1 := by simp [binDigitSum]

private lemma list_sum_eq_count_one {l : List ℕ} (hl : ∀ d ∈ l, d < 2) :
    l.sum = l.count 1 := by
  induction l with
  | nil => simp
  | cons d tl ih =>
    have hd : d < 2 := hl d List.mem_cons_self
    have htl : ∀ x ∈ tl, x < 2 := fun x hx ↦ hl x (List.mem_cons_of_mem d hx)
    rw [List.sum_cons, ih htl, List.count_cons]
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with rfl | rfl <;> simp [Nat.add_comm]

lemma binDigitSum_eq_count_one (n : ℕ) : binDigitSum n = (Nat.digits 2 n).count 1 :=
  list_sum_eq_count_one fun _ hd ↦ Nat.digits_lt_base (by decide) hd

@[simp] lemma binDigitSum_two_mul (n : ℕ) : binDigitSum (2 * n) = binDigitSum n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [binDigitSum, Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hn), List.sum_cons,
      Nat.zero_add, binDigitSum]

@[simp] lemma binDigitSum_two_mul_add_one (n : ℕ) :
    binDigitSum (2 * n + 1) = binDigitSum n + 1 := by
  rw [binDigitSum, Nat.add_comm (2 * n) 1,
    Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl one_ne_zero),
    List.sum_cons, Nat.add_comm 1, binDigitSum]

lemma binDigitSum_two_mul_add_val (n : ℕ) (a : Fin 2) :
    binDigitSum (2 * n + a.val) = binDigitSum n + a.val := by fin_cases a <;> simp

lemma binDigitSum_eq_div_two_add_mod_two (n : ℕ) :
    binDigitSum n = binDigitSum (n / 2) + n % 2 := by
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have hdiv : (2 * k) / 2 = k := by omega
    have hmod : (2 * k) % 2 = 0 := by omega
    rw [hk, hdiv, hmod, binDigitSum_two_mul, Nat.add_zero]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [hk, hdiv, hmod, binDigitSum_two_mul_add_one]

lemma binDigitSum_le_self (n : ℕ) : binDigitSum n ≤ n := Nat.digit_sum_le 2 n

lemma binDigitSum_eq_zero_iff {n : ℕ} : binDigitSum n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hn
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast_ne : (Nat.digits 2 n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 hn
  have hlast_lt : (Nat.digits 2 n).getLast hne < 2 :=
    Nat.digits_lt_base (by decide) (List.getLast_mem hne)
  have hlast_one : (Nat.digits 2 n).getLast hne = 1 := by omega
  have hmem : 1 ∈ Nat.digits 2 n := hlast_one ▸ List.getLast_mem hne
  have hpos : 0 < (Nat.digits 2 n).count 1 := List.count_pos_iff.mpr hmem
  rw [← binDigitSum_eq_count_one] at hpos
  omega

@[simp] lemma binDigitSum_two_pow (k : ℕ) : binDigitSum (2 ^ k) = 1 := by
  induction k with | zero => simp | succ k ih => rw [pow_succ', binDigitSum_two_mul, ih]

lemma binDigitSum_add_two_pow_mul {k m n : ℕ} (hn : n < 2 ^ k) :
    binDigitSum (n + 2 ^ k * m) = binDigitSum n + binDigitSum m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hlen : (Nat.digits 2 n).length ≤ k := (Nat.digits_length_le_iff (by decide) n).mpr hn
    set r := k - (Nat.digits 2 n).length
    have hk : (Nat.digits 2 n).length + r = k := Nat.add_sub_cancel' hlen
    have hdig := Nat.digits_append_zeroes_append_digits (b := 2) (k := r) (by decide)
      (Nat.pos_of_ne_zero hm) (n := n)
    rw [hk] at hdig
    rw [binDigitSum, ← hdig, List.sum_append, List.sum_append, List.sum_replicate, nsmul_zero,
      Nat.add_zero]
    rfl

/-! ### Odd integers as binary digit words -/

/-- Binary integer $(1 w)_2$ obtained by prepending a leading $1$ to $w \in \{0,1\}^\star$. -/
def oddPrefixCode (w : List (Fin 2)) : ℕ := Nat.ofDigits 2 (w.reverse.map Fin.val ++ [1])

/-- Odd integer $(1 w 1)_2 \ge 3$ encoded by a binary digit word $w \in \{0,1\}^\star$. -/
def oddCode (w : List (Fin 2)) : ℕ := Nat.ofDigits 2 (1 :: (w.reverse.map Fin.val ++ [1]))

lemma oddPrefixCode_def (w : List (Fin 2)) :
    oddPrefixCode w = Nat.ofDigits 2 (w.reverse.map Fin.val ++ [1]) := rfl
lemma oddCode_def (w : List (Fin 2)) :
    oddCode w = Nat.ofDigits 2 (1 :: (w.reverse.map Fin.val ++ [1])) := rfl
@[simp] lemma oddPrefixCode_nil : oddPrefixCode [] = 1 := by simp [oddPrefixCode]

lemma two_pow_le_oddPrefixCode (w : List (Fin 2)) : 2 ^ w.length ≤ oddPrefixCode w := by
  rw [oddPrefixCode, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.mul_one, List.length_map,
    List.length_reverse]
  exact Nat.le_add_left _ _

lemma one_le_oddPrefixCode (w : List (Fin 2)) : 1 ≤ oddPrefixCode w :=
  Nat.one_le_two_pow.trans (two_pow_le_oddPrefixCode w)

lemma oddPrefixCode_lt_two_pow (w : List (Fin 2)) : oddPrefixCode w < 2 ^ (w.length + 1) := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2)
    (l := w.reverse.map Fin.val ++ [1]) (by decide) fun d hd ↦ by
    rcases List.mem_append.mp hd with hmem | hmem
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem; exact a.isLt
    · rw [List.mem_singleton.mp hmem]; decide
  simpa [oddPrefixCode] using h

lemma oddPrefixCode_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    oddPrefixCode (w ++ [a]) = 2 * oddPrefixCode w + a.val := by
  rw [oddPrefixCode, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.cons_append, Nat.ofDigits_cons, oddPrefixCode]
  omega

@[simp] lemma oddPrefixCode_append_zero (w : List (Fin 2)) :
    oddPrefixCode (w ++ [0]) = 2 * oddPrefixCode w := by
  simpa using oddPrefixCode_append_singleton w 0
@[simp] lemma oddPrefixCode_append_one (w : List (Fin 2)) :
    oddPrefixCode (w ++ [1]) = 2 * oddPrefixCode w + 1 := by
  simpa using oddPrefixCode_append_singleton w 1

lemma oddCode_eq_two_mul_oddPrefixCode_add_one (w : List (Fin 2)) :
    oddCode w = 2 * oddPrefixCode w + 1 := by
  rw [oddCode, Nat.ofDigits_cons, oddPrefixCode]; omega

@[simp] lemma oddCode_nil : oddCode [] = 3 := by decide
lemma three_le_oddCode (w : List (Fin 2)) : 3 ≤ oddCode w := by
  have := one_le_oddPrefixCode w; rw [oddCode_eq_two_mul_oddPrefixCode_add_one]; omega
lemma odd_oddCode (w : List (Fin 2)) : Odd (oddCode w) :=
  ⟨oddPrefixCode w, oddCode_eq_two_mul_oddPrefixCode_add_one w⟩

@[simp] lemma oddCode_append_zero (w : List (Fin 2)) :
    oddCode (w ++ [0]) = 2 * oddCode w - 1 := by
  rw [oddCode_eq_two_mul_oddPrefixCode_add_one, oddPrefixCode_append_zero,
    oddCode_eq_two_mul_oddPrefixCode_add_one]; omega
@[simp] lemma oddCode_append_one (w : List (Fin 2)) :
    oddCode (w ++ [1]) = 2 * oddCode w + 1 := by
  rw [oddCode_eq_two_mul_oddPrefixCode_add_one, oddPrefixCode_append_one,
    oddCode_eq_two_mul_oddPrefixCode_add_one]

lemma oddCode_append_zero_add_one (w : List (Fin 2)) :
    oddCode (w ++ [0]) + 1 = 2 * oddCode w := by
  have := three_le_oddCode w; rw [oddCode_append_zero]; omega

lemma two_pow_le_oddCode (w : List (Fin 2)) : 2 ^ (w.length + 1) ≤ oddCode w := by
  have h := two_pow_le_oddPrefixCode w
  rw [oddCode_eq_two_mul_oddPrefixCode_add_one, pow_succ']
  omega

lemma oddCode_lt_two_pow (w : List (Fin 2)) : oddCode w < 2 ^ (w.length + 2) := by
  have h := oddPrefixCode_lt_two_pow w
  rw [oddCode_eq_two_mul_oddPrefixCode_add_one, pow_succ']
  omega

lemma digits_oddPrefixCode (w : List (Fin 2)) :
    Nat.digits 2 (oddPrefixCode w) = w.reverse.map Fin.val ++ [1] := by
  rw [oddPrefixCode]
  refine Nat.digits_ofDigits 2 (by decide) _ (fun d hd ↦ ?_) (fun hne ↦ ?_)
  · rcases List.mem_append.mp hd with hmem | hmem
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem
      exact a.isLt
    · rw [List.mem_singleton.mp hmem]
      decide
  · rw [List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _), List.getLast_singleton]
    exact one_ne_zero

lemma digits_oddCode (w : List (Fin 2)) :
    Nat.digits 2 (oddCode w) = 1 :: (w.reverse.map Fin.val ++ [1]) := by
  rw [oddCode]
  refine Nat.digits_ofDigits 2 (by decide) _ (fun d hd ↦ ?_) (fun hne ↦ ?_)
  · rcases List.mem_cons.mp hd with rfl | hd'
    · decide
    · rcases List.mem_append.mp hd' with hmem | hmem
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem
        exact a.isLt
      · rw [List.mem_singleton.mp hmem]
        decide
  · rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _), List.getLast_singleton]
    exact one_ne_zero

lemma oddCode_injective : Function.Injective oddCode := by
  intro u v h
  have hd := congrArg (Nat.digits 2) h
  rw [digits_oddCode, digits_oddCode] at hd
  injection hd with _ hd'
  exact List.reverse_injective
    (List.map_injective_iff.mpr Fin.val_injective (List.append_cancel_right hd'))

private lemma oddCode_decode_right_inv (t : {t : ℕ // Odd t ∧ 3 ≤ t}) :
    oddCode (((Nat.digits 2 (t.1 / 2)).dropLast.map
      (fun d ↦ (⟨d % 2, Nat.mod_lt d (by decide)⟩ : Fin 2))).reverse) = t.1 := by
  have ht1 : t.1 % 2 = 1 := Nat.odd_iff.mp t.2.1
  have ht3 : 3 ≤ t.1 := t.2.2
  have ht2 : t.1 / 2 ≠ 0 := by omega
  set L := Nat.digits 2 (t.1 / 2)
  have hL_ne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ht2
  have hL_lt : ∀ d ∈ L, d < 2 := fun _ hd ↦ Nat.digits_lt_base (by decide) hd
  have hL_last_ne : L.getLast hL_ne ≠ 0 := Nat.getLast_digit_ne_zero 2 ht2
  have hL_last_lt : L.getLast hL_ne < 2 := hL_lt _ (List.getLast_mem hL_ne)
  have hL_last : L.getLast hL_ne = 1 := by omega
  have hmap_drop : (L.dropLast.map (fun d ↦ (⟨d % 2, Nat.mod_lt d (by decide)⟩ : Fin 2))).map
      Fin.val = L.dropLast := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun d hd ↦
      Nat.mod_eq_of_lt (hL_lt d ((List.dropLast_sublist L).mem hd))).trans (List.map_id _)
  rw [oddCode, List.reverse_reverse, hmap_drop, ← hL_last, List.dropLast_append_getLast hL_ne,
    Nat.ofDigits_cons, Nat.ofDigits_digits]
  omega

/-- Canonical bijection between binary digit words `List (Fin 2)` and odd integers $t \ge 3$. -/
def oddCodeEquiv : List (Fin 2) ≃ {t : ℕ // Odd t ∧ 3 ≤ t} where
  toFun w := ⟨oddCode w, odd_oddCode w, three_le_oddCode w⟩
  invFun t := ((Nat.digits 2 (t.1 / 2)).dropLast.map
    (fun d ↦ ⟨d % 2, Nat.mod_lt d (by decide)⟩)).reverse
  left_inv w := by
    exact oddCode_injective (oddCode_decode_right_inv
      ⟨oddCode w, odd_oddCode w, three_le_oddCode w⟩)
  right_inv t := by
    exact Subtype.ext (oddCode_decode_right_inv t)

@[simp, grind =]
lemma oddCodeEquiv_apply (w : List (Fin 2)) : (oddCodeEquiv w : ℕ) = oddCode w :=
  rfl

@[simp, grind =]
lemma oddCode_oddCodeEquiv_symm (t : {t : ℕ // Odd t ∧ 3 ≤ t}) :
    oddCode (oddCodeEquiv.symm t) = t.1 :=
  oddCode_decode_right_inv t

@[simp]
lemma oddCodeEquiv_symm_apply (w : List (Fin 2))
    (h : Odd (oddCode w) ∧ 3 ≤ oddCode w := ⟨odd_oddCode w, three_le_oddCode w⟩) :
    oddCodeEquiv.symm ⟨oddCode w, h⟩ = w :=
  oddCode_injective (by simp)

lemma oddCodeEquiv_symm_eq (t : {t : ℕ // Odd t ∧ 3 ≤ t}) :
    oddCodeEquiv.symm t = ((Nat.digits 2 (t.1 / 2)).dropLast.map
      (fun d ↦ ⟨d % 2, Nat.mod_lt d (by decide)⟩)).reverse :=
  rfl

lemma oddCodeEquiv_symm_three (h : Odd 3 ∧ 3 ≤ 3 := ⟨⟨1, rfl⟩, le_rfl⟩) :
    oddCodeEquiv.symm ⟨3, h⟩ = [] :=
  oddCode_injective (by simp)

lemma oddCodeEquiv_symm_two_mul_sub_one {t : ℕ} (ht : Odd t ∧ 3 ≤ t)
    (h' : Odd (2 * t - 1) ∧ 3 ≤ 2 * t - 1 := ⟨⟨t - 1, by omega⟩, by omega⟩) :
    oddCodeEquiv.symm ⟨2 * t - 1, h'⟩ = oddCodeEquiv.symm ⟨t, ht⟩ ++ [0] :=
  oddCode_injective (by simp)

lemma oddCodeEquiv_symm_two_mul_add_one {t : ℕ} (ht : Odd t ∧ 3 ≤ t)
    (h' : Odd (2 * t + 1) ∧ 3 ≤ 2 * t + 1 := ⟨⟨t, rfl⟩, by omega⟩) :
    oddCodeEquiv.symm ⟨2 * t + 1, h'⟩ = oddCodeEquiv.symm ⟨t, ht⟩ ++ [1] :=
  oddCode_injective (by simp)

/-! ### Letter counts, word balance, and bitwise complement -/

/-- Number of zeros $\ell_0(w)$ in a binary word $w$. -/
def zeroCount (w : List (Fin 2)) : ℕ := w.count 0

/-- Number of ones $\ell_1(w)$ in a binary word $w$. -/
def oneCount (w : List (Fin 2)) : ℕ := w.count 1

/-- Balance $b(w) = \ell_1(w) - \ell_0(w) \in \mathbb{Z}$ of a binary word $w$. -/
def wordBalance (w : List (Fin 2)) : ℤ := (oneCount w : ℤ) - (zeroCount w : ℤ)

lemma zeroCount_def (w : List (Fin 2)) : zeroCount w = w.count 0 := rfl
lemma oneCount_def (w : List (Fin 2)) : oneCount w = w.count 1 := rfl
lemma wordBalance_def (w : List (Fin 2)) :
    wordBalance w = (oneCount w : ℤ) - (zeroCount w : ℤ) := rfl

@[simp, grind =] lemma zeroCount_nil : zeroCount [] = 0 := rfl
@[simp, grind =] lemma oneCount_nil : oneCount [] = 0 := rfl
@[simp, grind =] lemma wordBalance_nil : wordBalance [] = 0 := rfl

@[simp, grind =] lemma zeroCount_cons (a : Fin 2) (w : List (Fin 2)) :
    zeroCount (a :: w) = zeroCount w + if a = 0 then 1 else 0 := by fin_cases a <;> simp [zeroCount]
@[simp, grind =] lemma oneCount_cons (a : Fin 2) (w : List (Fin 2)) :
    oneCount (a :: w) = oneCount w + if a = 1 then 1 else 0 := by fin_cases a <;> simp [oneCount]
@[simp, grind =] lemma wordBalance_cons (a : Fin 2) (w : List (Fin 2)) :
    wordBalance (a :: w) = wordBalance w + if a = 1 then 1 else -1 := by
  fin_cases a <;> simp [wordBalance] <;> omega

lemma zeroCount_zero_cons (w : List (Fin 2)) : zeroCount (0 :: w) = zeroCount w + 1 := by simp
lemma zeroCount_one_cons (w : List (Fin 2)) : zeroCount (1 :: w) = zeroCount w := by simp
lemma oneCount_zero_cons (w : List (Fin 2)) : oneCount (0 :: w) = oneCount w := by simp
lemma oneCount_one_cons (w : List (Fin 2)) : oneCount (1 :: w) = oneCount w + 1 := by simp
lemma wordBalance_zero_cons (w : List (Fin 2)) : wordBalance (0 :: w) = wordBalance w - 1 := by
  simp; ring
lemma wordBalance_one_cons (w : List (Fin 2)) : wordBalance (1 :: w) = wordBalance w + 1 := by simp
lemma wordBalance_cons_eq (a : Fin 2) (w : List (Fin 2)) :
    wordBalance (a :: w) = wordBalance w + (2 * (a.val : ℤ) - 1) := by fin_cases a <;> simp

@[simp, grind =] lemma zeroCount_append (u v : List (Fin 2)) :
    zeroCount (u ++ v) = zeroCount u + zeroCount v := List.count_append
@[simp, grind =] lemma oneCount_append (u v : List (Fin 2)) :
    oneCount (u ++ v) = oneCount u + oneCount v := List.count_append
@[simp, grind =] lemma wordBalance_append (u v : List (Fin 2)) :
    wordBalance (u ++ v) = wordBalance u + wordBalance v := by simp [wordBalance]; ring

@[simp, grind =] lemma zeroCount_reverse (w : List (Fin 2)) : zeroCount w.reverse = zeroCount w :=
  List.count_reverse
@[simp, grind =] lemma oneCount_reverse (w : List (Fin 2)) : oneCount w.reverse = oneCount w :=
  List.count_reverse
@[simp, grind =] lemma wordBalance_reverse (w : List (Fin 2)) :
    wordBalance w.reverse = wordBalance w := by simp [wordBalance]

@[simp, grind =] lemma zeroCount_replicate (n : ℕ) (a : Fin 2) :
    zeroCount (List.replicate n a) = if a = 0 then n else 0 := by
  fin_cases a <;> simp [zeroCount, List.count_replicate]
@[simp, grind =] lemma oneCount_replicate (n : ℕ) (a : Fin 2) :
    oneCount (List.replicate n a) = if a = 1 then n else 0 := by
  fin_cases a <;> simp [oneCount, List.count_replicate]
@[simp, grind =] lemma wordBalance_replicate (n : ℕ) (a : Fin 2) :
    wordBalance (List.replicate n a) = if a = 1 then (n : ℤ) else -(n : ℤ) := by
  fin_cases a <;> simp [wordBalance]

lemma zeroCount_replicate_zero (n : ℕ) : zeroCount (List.replicate n 0) = n := by simp
lemma zeroCount_replicate_one (n : ℕ) : zeroCount (List.replicate n 1) = 0 := by simp
lemma oneCount_replicate_zero (n : ℕ) : oneCount (List.replicate n 0) = 0 := by simp
lemma oneCount_replicate_one (n : ℕ) : oneCount (List.replicate n 1) = n := by simp
lemma wordBalance_replicate_zero (n : ℕ) :
    wordBalance (List.replicate n 0) = -(n : ℤ) := by simp
lemma wordBalance_replicate_one (n : ℕ) :
    wordBalance (List.replicate n 1) = (n : ℤ) := by simp

lemma zeroCount_add_oneCount (w : List (Fin 2)) : zeroCount w + oneCount w = w.length := by
  induction w with | nil => simp | cons a w ih => fin_cases a <;> simp <;> omega

lemma zeroCount_le_length (w : List (Fin 2)) : zeroCount w ≤ w.length := by
  have := zeroCount_add_oneCount w; omega
lemma oneCount_le_length (w : List (Fin 2)) : oneCount w ≤ w.length := by
  have := zeroCount_add_oneCount w; omega
lemma abs_wordBalance_le_length (w : List (Fin 2)) : |wordBalance w| ≤ w.length := by
  have := zeroCount_add_oneCount w; rw [wordBalance, abs_le]; omega
lemma natAbs_wordBalance_le_length (w : List (Fin 2)) : (wordBalance w).natAbs ≤ w.length := by
  have h := abs_wordBalance_le_length w; rw [abs_le] at h; omega
lemma two_mul_zeroCount_add_wordBalance (w : List (Fin 2)) :
    2 * (zeroCount w : ℤ) + wordBalance w = w.length := by
  have := zeroCount_add_oneCount w; rw [wordBalance]; omega
lemma two_mul_oneCount_sub_wordBalance (w : List (Fin 2)) :
    2 * (oneCount w : ℤ) - wordBalance w = w.length := by
  have := zeroCount_add_oneCount w; rw [wordBalance]; omega
lemma even_length_add_wordBalance (w : List (Fin 2)) :
    Even ((w.length : ℤ) + wordBalance w) :=
  ⟨(oneCount w : ℤ), by have := two_mul_oneCount_sub_wordBalance w; omega⟩
lemma even_length_sub_wordBalance (w : List (Fin 2)) :
    Even ((w.length : ℤ) - wordBalance w) :=
  ⟨(zeroCount w : ℤ), by have := two_mul_zeroCount_add_wordBalance w; omega⟩
lemma length_modEq_wordBalance (w : List (Fin 2)) :
    (w.length : ℤ) ≡ wordBalance w [ZMOD 2] := by
  have := two_mul_zeroCount_add_wordBalance w; rw [Int.ModEq]; omega

lemma binDigitSum_oddCode (w : List (Fin 2)) : binDigitSum (oddCode w) = oneCount w + 2 := by
  rw [binDigitSum, digits_oddCode, List.sum_cons, List.sum_append, List.sum_singleton]
  suffices h : (w.reverse.map Fin.val).sum = oneCount w by omega
  rw [← oneCount_reverse]
  induction w.reverse with
  | nil => simp
  | cons a tl ih => fin_cases a <;> simp [oneCount, ih, Nat.add_comm]

/-- Bitwise complement $\overline{w}$ interchanging the digits $0$ and $1$ in a binary word. -/
def wordCompl (w : List (Fin 2)) : List (Fin 2) := w.map (fun a ↦ 1 - a)
lemma wordCompl_def (w : List (Fin 2)) : wordCompl w = w.map (fun a ↦ 1 - a) := rfl
@[simp, grind =] lemma wordCompl_nil : wordCompl [] = [] := rfl
@[simp, grind =] lemma wordCompl_cons (a : Fin 2) (w : List (Fin 2)) :
    wordCompl (a :: w) = (1 - a) :: wordCompl w := rfl
@[simp, grind =] lemma wordCompl_append (u v : List (Fin 2)) :
    wordCompl (u ++ v) = wordCompl u ++ wordCompl v := List.map_append
@[simp, grind =] lemma wordCompl_reverse (w : List (Fin 2)) :
    wordCompl w.reverse = (wordCompl w).reverse := List.map_reverse

@[simp, grind =] lemma wordCompl_wordCompl (w : List (Fin 2)) : wordCompl (wordCompl w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : (1 - (1 - a) : Fin 2) = a := by fin_cases a <;> decide
    simp [ha, ih]

lemma wordCompl_injective : Function.Injective wordCompl :=
  Function.LeftInverse.injective wordCompl_wordCompl
@[simp, grind =] lemma length_wordCompl (w : List (Fin 2)) : (wordCompl w).length = w.length :=
  List.length_map _
@[simp, grind =] lemma zeroCount_wordCompl (w : List (Fin 2)) :
    zeroCount (wordCompl w) = oneCount w := by
  induction w with | nil => simp | cons a w ih => fin_cases a <;> simp [ih]
@[simp, grind =] lemma oneCount_wordCompl (w : List (Fin 2)) :
    oneCount (wordCompl w) = zeroCount w := by
  induction w with | nil => simp | cons a w ih => fin_cases a <;> simp [ih]
@[simp, grind =] lemma wordBalance_wordCompl (w : List (Fin 2)) :
    wordBalance (wordCompl w) = -wordBalance w := by simp [wordBalance]
lemma wordCompl_replicate (n : ℕ) (a : Fin 2) :
    wordCompl (List.replicate n a) = List.replicate n (1 - a) := List.map_replicate

/-! ### Insertion slots -/

/-- Insert a digit `x` into slot `q` ($0 \le q \le |v|$) of a binary word $v$. -/
def insertDigit (x : Fin 2) (q : ℕ) (v : List (Fin 2)) : List (Fin 2) :=
  v.insertIdx q x

lemma insertDigit_def (x : Fin 2) (q : ℕ) (v : List (Fin 2)) :
    insertDigit x q v = v.insertIdx q x :=
  rfl

@[simp, grind =]
lemma insertDigit_zero (x : Fin 2) (v : List (Fin 2)) : insertDigit x 0 v = x :: v :=
  rfl

@[simp, grind =]
lemma insertDigit_succ_cons (x y : Fin 2) (q : ℕ) (v : List (Fin 2)) :
    insertDigit x (q + 1) (y :: v) = y :: insertDigit x q v :=
  rfl

lemma length_insertDigit {x : Fin 2} {q : ℕ} {v : List (Fin 2)} (hq : q ≤ v.length) :
    (insertDigit x q v).length = v.length + 1 :=
  List.length_insertIdx_of_le_length hq x

lemma sublist_insertDigit (x : Fin 2) (q : ℕ) (v : List (Fin 2)) :
    v <+ insertDigit x q v :=
  List.sublist_insertIdx v q x

lemma zeroCount_insertDigit {x : Fin 2} {q : ℕ} {v : List (Fin 2)} (hq : q ≤ v.length) :
    zeroCount (insertDigit x q v) = zeroCount v + if x = 0 then 1 else 0 := by
  induction q generalizing v with
  | zero => simp
  | succ q ih =>
    cases v with
    | nil => simp at hq
    | cons y v' =>
      have hq' : q ≤ v'.length := by simpa using hq
      rw [insertDigit_succ_cons, zeroCount_cons, ih hq', zeroCount_cons]
      omega

lemma oneCount_insertDigit {x : Fin 2} {q : ℕ} {v : List (Fin 2)} (hq : q ≤ v.length) :
    oneCount (insertDigit x q v) = oneCount v + if x = 1 then 1 else 0 := by
  induction q generalizing v with
  | zero => simp
  | succ q ih =>
    cases v with
    | nil => simp at hq
    | cons y v' =>
      have hq' : q ≤ v'.length := by simpa using hq
      rw [insertDigit_succ_cons, oneCount_cons, ih hq', oneCount_cons]
      omega

lemma wordBalance_insertDigit {x : Fin 2} {q : ℕ} {v : List (Fin 2)} (hq : q ≤ v.length) :
    wordBalance (insertDigit x q v) = wordBalance v + if x = 1 then 1 else -1 := by
  fin_cases x <;>
    simp [wordBalance, zeroCount_insertDigit hq, oneCount_insertDigit hq] <;>
    omega

@[simp]
lemma zeroCount_insertDigit_one {q : ℕ} {v : List (Fin 2)} (hq : q ≤ v.length) :
    zeroCount (insertDigit 1 q v) = zeroCount v := by
  simp [zeroCount_insertDigit hq]

@[simp]
lemma oneCount_insertDigit_one {q : ℕ} {v : List (Fin 2)} (hq : q ≤ v.length) :
    oneCount (insertDigit 1 q v) = oneCount v + 1 := by
  simp [oneCount_insertDigit hq]

@[simp]
lemma wordBalance_insertDigit_one {q : ℕ} {v : List (Fin 2)} (hq : q ≤ v.length) :
    wordBalance (insertDigit 1 q v) = wordBalance v + 1 := by
  simp [wordBalance_insertDigit hq]

lemma insertDigit_eq_take_append_drop {x : Fin 2} {q : ℕ} {v : List (Fin 2)}
    (hq : q ≤ v.length) : insertDigit x q v = v.take q ++ [x] ++ v.drop q := by
  induction q generalizing v with
  | zero => simp
  | succ q ih =>
    cases v with
    | nil => simp at hq
    | cons y v' =>
      have hq' : q ≤ v'.length := by simpa using hq
      simp [ih hq']

lemma getElem_insertDigit_self {x : Fin 2} {q : ℕ} {v : List (Fin 2)} (hq : q ≤ v.length) :
    (insertDigit x q v)[q]'(by rw [length_insertDigit hq]; exact Nat.lt_succ_of_le hq) = x :=
  List.getElem_insertIdx_self _

@[simp]
lemma getElem_insertDigit_self_lt {x : Fin 2} {q : ℕ} {v : List (Fin 2)}
    (hql : q < (insertDigit x q v).length) : (insertDigit x q v)[q] = x :=
  List.getElem_insertIdx_self hql

@[simp]
lemma eraseIdx_insertDigit (x : Fin 2) (q : ℕ) (v : List (Fin 2)) :
    (insertDigit x q v).eraseIdx q = v := by
  simp [insertDigit]

lemma insertDigit_eraseIdx_of_getElem {u : List (Fin 2)} {q : ℕ} (hq : q < u.length)
    {x : Fin 2} (hx : u[q] = x) : insertDigit x q (u.eraseIdx q) = u := by
  subst hx
  exact List.insertIdx_eraseIdx_getElem hq

lemma insertDigit_injective (x : Fin 2) (q : ℕ) :
    Function.Injective (insertDigit x q) :=
  List.insertIdx_injective q x

/-! ### Subword order bridges -/

/-- Equivalence between `List.Sublist` ($u \trianglelefteq w$) and the `Subword` partial order. -/
lemma sublist_iff_subword {u w : List (Fin 2)} :
    u <+ w ↔ Subword.toSubword u ≤ Subword.toSubword w :=
  Iff.rfl

lemma sublist_iff_nonempty_subwordEmbedding {u w : List (Fin 2)} :
    u <+ w ↔ Nonempty (SubwordEmbedding (Subword.toSubword u) (Subword.toSubword w)) :=
  Subword.le_iff_nonempty_embedding

lemma zeroCount_le_of_sublist {u w : List (Fin 2)} (h : u <+ w) :
    zeroCount u ≤ zeroCount w :=
  h.count_le 0

lemma oneCount_le_of_sublist {u w : List (Fin 2)} (h : u <+ w) :
    oneCount u ≤ oneCount w :=
  h.count_le 1

/-- Prepending `0` to both words preserves and reflects the subword order. -/
lemma zero_cons_sublist_zero_cons_iff {u a : List (Fin 2)} :
    0 :: u <+ 0 :: a ↔ u <+ a :=
  List.cons_sublist_cons

/-- Prepending `1` to both words preserves and reflects the subword order. -/
lemma one_cons_sublist_one_cons_iff {u a : List (Fin 2)} :
    1 :: u <+ 1 :: a ↔ u <+ a :=
  List.cons_sublist_cons

/-- A `1`-initial word is a subword of `0 :: a` iff it is a subword of `a`. -/
lemma one_cons_sublist_zero_cons_iff {u a : List (Fin 2)} :
    1 :: u <+ 0 :: a ↔ 1 :: u <+ a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.cons 0⟩
  cases h with
  | cons _ h => exact h

/-- A `0`-initial word is a subword of `1 :: a` iff it is a subword of `a`. -/
lemma zero_cons_sublist_one_cons_iff {u a : List (Fin 2)} :
    0 :: u <+ 1 :: a ↔ 0 :: u <+ a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.cons 1⟩
  cases h with
  | cons _ h => exact h

/-- Word reversal is an order automorphism of the subword order. -/
lemma reverse_sublist_iff {u w : List (Fin 2)} : u.reverse <+ w.reverse ↔ u <+ w :=
  List.reverse_sublist

/-- Bitwise complementation is an order automorphism of the subword order. -/
lemma wordCompl_sublist_iff {u w : List (Fin 2)} :
    wordCompl u <+ wordCompl w ↔ u <+ w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  have h' := h.map (fun a : Fin 2 ↦ 1 - a)
  simpa [← wordCompl_def] using h'

/-- Finset $\mathrm{Sub}(w)$ of all scattered subwords of $w$. -/
def subwords (w : List (Fin 2)) : Finset (List (Fin 2)) :=
  (Subword.toSubword w).subwordFinsetIic.image Subword.ofSubword

lemma subwords_def (w : List (Fin 2)) :
    subwords w = (Subword.toSubword w).subwordFinsetIic.image Subword.ofSubword :=
  rfl

@[simp, grind =]
lemma mem_subwords {u w : List (Fin 2)} : u ∈ subwords w ↔ u <+ w := by
  simp [subwords, Subword.mem_subwordFinsetIic]

@[simp]
lemma subwords_nil : subwords [] = {[]} := by
  ext u
  simp

lemma subwords_zero_cons (a : List (Fin 2)) :
    subwords (0 :: a) = insert [] ((subwords a).image (0 :: ·) ∪
      (subwords a).filter (fun u ↦ u.head? = some 1)) := by
  ext u
  simp only [mem_subwords, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter]
  cases u with
  | nil => simp
  | cons x v =>
    fin_cases x
    · simp
    · simp [one_cons_sublist_zero_cons_iff]

lemma subwords_one_cons (a : List (Fin 2)) :
    subwords (1 :: a) = insert [] ((subwords a).image (1 :: ·) ∪
      (subwords a).filter (fun u ↦ u.head? = some 0)) := by
  ext u
  simp only [mem_subwords, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter]
  cases u with
  | nil => simp
  | cons x v =>
    fin_cases x
    · simp [zero_cons_sublist_one_cons_iff]
    · simp

/-! ### Subword level sets and defects -/

/-- Subword level set $B_n^x(w) = \{u \trianglelefteq w : |u| = n,\, b(u) = x\}$. -/
def levelSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) : Finset (List (Fin 2)) :=
  ((Subword.toSubword w).subwordFinsetIic.image Subword.ofSubword).filter
    (fun u ↦ u.length = n ∧ wordBalance u = x)

lemma levelSet_def (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    levelSet w n x = ((Subword.toSubword w).subwordFinsetIic.image Subword.ofSubword).filter
      (fun u ↦ u.length = n ∧ wordBalance u = x) :=
  rfl

lemma levelSet_eq_subwords_filter (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    levelSet w n x = (subwords w).filter (fun u ↦ u.length = n ∧ wordBalance u = x) :=
  rfl

@[simp, grind =]
lemma mem_levelSet {w : List (Fin 2)} {n : ℕ} {x : ℤ} {u : List (Fin 2)} :
    u ∈ levelSet w n x ↔ u <+ w ∧ u.length = n ∧ wordBalance u = x := by
  simp [levelSet, Subword.mem_subwordFinsetIic]

lemma mem_levelSet_iff_counts {w : List (Fin 2)} {n : ℕ} {x : ℤ} {u : List (Fin 2)} :
    u ∈ levelSet w n x ↔
      u <+ w ∧ 2 * (zeroCount u : ℤ) = n - x ∧ 2 * (oneCount u : ℤ) = n + x := by
  rw [mem_levelSet]
  have h1 := two_mul_zeroCount_add_wordBalance u
  have h2 := two_mul_oneCount_sub_wordBalance u
  constructor
  · rintro ⟨hu, rfl, rfl⟩
    exact ⟨hu, by omega, by omega⟩
  · rintro ⟨hu, hz, ho⟩
    exact ⟨hu, by omega, by omega⟩

lemma mem_levelSet_odd_neg_one {w : List (Fin 2)} {m : ℕ} (hm : 1 ≤ m) {u : List (Fin 2)} :
    u ∈ levelSet w (2 * m - 1) (-1) ↔ u <+ w ∧ zeroCount u = m ∧ oneCount u = m - 1 := by
  rw [mem_levelSet_iff_counts]
  refine and_congr_right fun _ ↦ ?_
  rcases m with _ | m
  · omega
  · have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    push_cast
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩

lemma mem_levelSet_two_mul_zero {w : List (Fin 2)} {m : ℕ} {u : List (Fin 2)} :
    u ∈ levelSet w (2 * m) 0 ↔ u <+ w ∧ zeroCount u = m ∧ oneCount u = m := by
  rw [mem_levelSet_iff_counts]
  refine and_congr_right fun _ ↦ ?_
  push_cast
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩

lemma exists_mem_levelSet_odd_neg_one_iff {w u : List (Fin 2)} :
    (∃ m, 1 ≤ m ∧ u ∈ levelSet w (2 * m - 1) (-1)) ↔ u <+ w ∧ zeroCount u = oneCount u + 1 := by
  constructor
  · rintro ⟨m, hm, hu⟩
    obtain ⟨hw, hz, ho⟩ := (mem_levelSet_odd_neg_one hm).mp hu
    exact ⟨hw, by omega⟩
  · rintro ⟨hw, hc⟩
    refine ⟨zeroCount u, by omega, (mem_levelSet_odd_neg_one (by omega)).mpr ⟨hw, rfl, by omega⟩⟩

lemma levelSet_eq_empty_of_length_lt {w : List (Fin 2)} {n : ℕ} {x : ℤ}
    (h : w.length < n) : levelSet w n x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨hw, hn, _⟩ := mem_levelSet.mp hu
  have hle := hw.length_le
  omega

lemma levelSet_eq_empty_of_lt_natAbs {w : List (Fin 2)} {n : ℕ} {x : ℤ}
    (h : n < x.natAbs) : levelSet w n x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨_, hn, hx⟩ := mem_levelSet.mp hu
  have habs := natAbs_wordBalance_le_length u
  rw [hn, hx] at habs
  omega

lemma levelSet_eq_empty_of_not_modEq {w : List (Fin 2)} {n : ℕ} {x : ℤ}
    (h : ¬ ((n : ℤ) ≡ x [ZMOD 2])) : levelSet w n x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨_, hn, hx⟩ := mem_levelSet.mp hu
  have hmod := length_modEq_wordBalance u
  rw [hn, hx] at hmod
  exact h hmod

lemma levelSet_eq_empty_of_zeroCount_lt {w : List (Fin 2)} {n : ℕ} {x : ℤ}
    (h : 2 * (zeroCount w : ℤ) < n - x) : levelSet w n x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨hw, hz, _⟩ := mem_levelSet_iff_counts.mp hu
  have hle : zeroCount u ≤ zeroCount w := zeroCount_le_of_sublist hw
  omega

lemma levelSet_eq_empty_of_oneCount_lt {w : List (Fin 2)} {n : ℕ} {x : ℤ}
    (h : 2 * (oneCount w : ℤ) < n + x) : levelSet w n x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨hw, _, ho⟩ := mem_levelSet_iff_counts.mp hu
  have hle : oneCount u ≤ oneCount w := oneCount_le_of_sublist hw
  omega

@[simp]
lemma levelSet_zero_zero (w : List (Fin 2)) : levelSet w 0 0 = {[]} := by
  ext u
  simp only [mem_levelSet, List.length_eq_zero_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ h.2.1, fun h ↦ ?_⟩
  subst h
  simp

lemma card_levelSet_zero_zero (w : List (Fin 2)) : (levelSet w 0 0).card = 1 := by
  simp

lemma card_levelSet_reverse (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    (levelSet w.reverse n x).card = (levelSet w n x).card := by
  refine Finset.card_bij (fun u _ ↦ u.reverse) ?_ (fun _ _ _ _ h ↦ List.reverse_injective h) ?_
  · intro u hu
    obtain ⟨hw, hn, hx⟩ := mem_levelSet.mp hu
    exact mem_levelSet.mpr ⟨by simpa using reverse_sublist_iff.mp (by simpa using hw),
      by simpa using hn, by simpa using hx⟩
  · intro v hv
    obtain ⟨hw, hn, hx⟩ := mem_levelSet.mp hv
    exact ⟨v.reverse, mem_levelSet.mpr ⟨reverse_sublist_iff.mpr hw, by simpa using hn,
      by simpa using hx⟩, List.reverse_reverse v⟩

lemma card_levelSet_wordCompl (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    (levelSet (wordCompl w) n (-x)).card = (levelSet w n x).card := by
  refine Finset.card_bij (fun u _ ↦ wordCompl u) ?_
    (fun _ _ _ _ h ↦ wordCompl_injective h) ?_
  · intro u hu
    obtain ⟨hw, hn, hx⟩ := mem_levelSet.mp hu
    have hw' : wordCompl u <+ w := by
      rw [← wordCompl_wordCompl w]
      exact wordCompl_sublist_iff.mpr hw
    exact mem_levelSet.mpr ⟨hw', by simpa using hn, by simp [hx]⟩
  · intro v hv
    obtain ⟨hw, hn, hx⟩ := mem_levelSet.mp hv
    exact ⟨wordCompl v, mem_levelSet.mpr ⟨wordCompl_sublist_iff.mpr hw, by simpa using hn,
      by simp [hx]⟩, wordCompl_wordCompl v⟩

/-- Subword defect $\Delta^-_m(w) = 2|B_{2m-1}^{-1}(w)| - |B_{2m}^0(w)|$. -/
def defect (w : List (Fin 2)) (m : ℕ) : ℤ :=
  2 * ((levelSet w (2 * m - 1) (-1)).card : ℤ) - ((levelSet w (2 * m) 0).card : ℤ)

lemma defect_def (w : List (Fin 2)) (m : ℕ) :
    defect w m =
      2 * ((levelSet w (2 * m - 1) (-1)).card : ℤ) - ((levelSet w (2 * m) 0).card : ℤ) :=
  rfl

@[simp]
lemma defect_zero (w : List (Fin 2)) : defect w 0 = -1 := by
  have he : levelSet w 0 (-1) = ∅ := levelSet_eq_empty_of_lt_natAbs (by decide)
  simp [defect, he]

lemma defect_reverse (w : List (Fin 2)) (m : ℕ) : defect w.reverse m = defect w m := by
  simp [defect, card_levelSet_reverse]

lemma defect_eq_zero_of_lt {w : List (Fin 2)} {m : ℕ} (hm : w.length < 2 * m - 1) :
    defect w m = 0 := by
  have h1 : levelSet w (2 * m - 1) (-1) = ∅ := levelSet_eq_empty_of_length_lt hm
  have h2 : levelSet w (2 * m) 0 = ∅ := levelSet_eq_empty_of_length_lt (by omega)
  simp [defect, h1, h2]

lemma defect_eq_zero_of_zeroCount_lt {w : List (Fin 2)} {m : ℕ} (hm : zeroCount w < m) :
    defect w m = 0 := by
  have h1 : levelSet w (2 * m - 1) (-1) = ∅ :=
    levelSet_eq_empty_of_zeroCount_lt (by omega)
  have h2 : levelSet w (2 * m) 0 = ∅ :=
    levelSet_eq_empty_of_zeroCount_lt (by omega)
  simp [defect, h1, h2]

lemma defect_eq_zero_of_oneCount_succ_lt {w : List (Fin 2)} {m : ℕ}
    (hm : oneCount w + 1 < m) : defect w m = 0 := by
  have h1 : levelSet w (2 * m - 1) (-1) = ∅ :=
    levelSet_eq_empty_of_oneCount_lt (by omega)
  have h2 : levelSet w (2 * m) 0 = ∅ :=
    levelSet_eq_empty_of_oneCount_lt (by omega)
  simp [defect, h1, h2]

@[simp]
lemma defect_nil_of_pos {m : ℕ} (hm : 1 ≤ m) : defect [] m = 0 :=
  defect_eq_zero_of_lt (by simp; omega)

/-! ### Benchmark evaluations -/

lemma oddCode_zeroOne : oddCode [0, 1] = 11 := by
  decide

/-- Benchmark evaluation: $\Delta^-_1(01) = 1$. -/
lemma defect_zeroOne_one : defect [0, 1] 1 = 1 := by
  decide

lemma oddCode_oneZeroOne : oddCode [1, 0, 1] = 27 := by
  decide

/-- Benchmark evaluation: $\Delta^-_1(101) = 0$. -/
lemma defect_oneZeroOne_one : defect [1, 0, 1] 1 = 0 := by
  decide

lemma defect_oneZeroOne {m : ℕ} (hm : 1 ≤ m) : defect [1, 0, 1] m = 0 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact defect_oneZeroOne_one
  · have hz : zeroCount [1, 0, 1] = 1 := by decide
    exact defect_eq_zero_of_zeroCount_lt (by omega)

end Papers.arxiv_2608_24948
